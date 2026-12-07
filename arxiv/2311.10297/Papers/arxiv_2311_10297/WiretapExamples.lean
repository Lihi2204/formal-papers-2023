module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahito Hayashi, "Secure network coding
   with adaptive and active attack", arXiv:2311.10297 (v2), https://arxiv.org/abs/2311.10297v2.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_10297.WiretapAndLinearActive
public import Papers.arxiv_2311_10297.CausalLinearActive
public import Papers.arxiv_2311_10297.ConditionalShearerHan
import Mathlib.Tactic.FinCases

/-!
# Concrete $r$-Wiretap Network Examples, Separation, and Counterexamples

Formalization of the 6-node $r$-wiretap separation network (`\Label{6nodes}`, `6nodes.pdf`) and
a 6-node, 9-edge simple DAG counterexample refuting Corollary 1 (`\Label{Cor}`) and the
directed-cut form of `\Label{E9-2B}` in Section 3 (`\Label{S9}`) of Masahito Hayashi, *"Secure
network coding with adaptive and active attack"* (`arXiv:2311.10297v2`), proved under standard
Lean axioms.

## Main declarations

- `sixNodeWiretapNetwork`, `sixNodeWiretapCode`, `sixNodeWiretapNetwork_separation`:
  exact 6-node network from `6nodes.pdf` with pseudo-source `{4}`, `mincut2 = 2`, `mincut1 = 3`,
  `mincutCross = 3`, `mincutDirectedST = 2`, `wiretapCapacity2 2 = 0`, and
  `wiretapCapacity1 2 = 1`.
- `noPseudoSepNetwork`, `noPseudoSepCode`:
  simple acyclic 6-node, 9-edge network with `pseudoSources = ∅`, `mincut2 = mincut1 =
  mincutDirectedST = 2`, `mincutCross = 3`, `wiretapCapacity2 2 = 0`, and
  `wiretapCapacity1 2 = 1`.
- `not_forall_wiretapCapacity2_eq_wiretapCapacity1_of_pseudoSources_empty`,
  `not_forall_wiretapCapacity_eq_mincut1_of_pseudoSources_empty`,
  `not_forall_wiretapCapacity_eq_mincutCross_of_pseudoSources_empty`,
  `not_forall_wiretapCapacity1_le_mincut1_sub`,
  `not_forall_wiretapCapacity1_le_mincutDirectedST_sub`,
  `exists_nonvacuous_wiretapNetwork_and_code`:
  refutations of Corollary 1 (`\Label{Cor}`) and directed-cut `\Label{E9-2B}` together with an
  unconditional standing-hypothesis non-vacuity witness.
-/

public section

noncomputable section

open scoped BigOperators ENNReal NNReal
open MeasureTheory ProbabilityTheory Set

namespace Papers.arxiv_2311_10297

/-! ## Private Combinatorial and $\mathbb{F}_2$ Helpers -/

private lemma zmod2_add_self (x : ZMod 2) : x + x = 0 := by
  have h2 : (2 : ZMod 2) = 0 := rfl
  rw [← two_mul, h2, zero_mul]

private lemma zmod2_add_cancel_mid (a b c : ZMod 2) : a + b + b + c = a + c := by
  rw [add_assoc a b b, zmod2_add_self, add_zero]

private lemma zmod2_decode_sum (m l1 l3 : ZMod 2) : l1 + l3 + (m + l1 + l3) = m := by
  calc
    l1 + l3 + (m + l1 + l3) = m + (l1 + l1) + (l3 + l3) := by ring
    _ = m := by rw [zmod2_add_self, zmod2_add_self, add_zero, add_zero]

private lemma zmod2_shift_left (m₁ m₂ l1 l2 : ZMod 2) :
    m₁ + l1 + l2 = m₂ + (l1 + (m₁ + m₂)) + (l2 + 0) := by
  calc
    m₁ + l1 + l2 = m₁ + l1 + l2 + (m₂ + m₂) := by rw [zmod2_add_self, add_zero]
    _ = m₂ + (l1 + (m₁ + m₂)) + (l2 + 0) := by ring

private lemma zmod2_shift_right (m₁ m₂ l1 l2 : ZMod 2) :
    m₁ + l1 + l2 = m₂ + (l1 + 0) + (l2 + (m₁ + m₂)) := by
  calc
    m₁ + l1 + l2 = m₁ + l1 + l2 + (m₂ + m₂) := by rw [zmod2_add_self, add_zero]
    _ = m₂ + (l1 + 0) + (l2 + (m₁ + m₂)) := by ring

private lemma card_ge_two_of_mem_ne {α : Type*} {T : Finset α}
    {a b : α} (ha : a ∈ T) (hb : b ∈ T) (hab : a ≠ b) : 2 ≤ T.card :=
  Finset.one_lt_card.mpr ⟨a, ha, b, hb, hab⟩

private lemma card_ge_three_of_mem_ne {α : Type*} {T : Finset α}
    {a b c : α} (ha : a ∈ T) (hb : b ∈ T) (hc : c ∈ T)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) : 3 ≤ T.card := by
  classical
  have hsub : ({a, b, c} : Finset α) ⊆ T := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  calc
    3 = ({a, b, c} : Finset α).card := by simp [hab, hac, hbc]
    _ ≤ T.card := Finset.card_le_card hsub

private lemma rate_eq_one_of_zmod2 {V E : Type*} [Fintype V] [DecidableEq V]
    [Fintype E] [DecidableEq E] {N : WiretapNetwork V E}
    (C : WiretapCode N (ZMod 2) 1)
    (hcard : @Fintype.card C.Msg C.fintypeMsg = 2)
    (hm : let _ := C.fintypeMsg; let _ := C.nonemptyMsg
      C.msgPMF = PMF.uniformFintype C.Msg) :
    C.rate = 1 := by
  rw [C.rate_eq_of_uniform hm, hcard, ZMod.card, Nat.cast_one, one_mul]
  have hlog : Real.log (2 : ℝ) ≠ 0 := (Real.log_pos (by norm_num)).ne'
  exact div_self hlog

/-! ## Section 1: Exact 6-Node Separation Network (`6nodes.pdf`) -/

/-- Exact 6-node $r$-wiretap separation network (`\Label{6nodes}`, `6nodes.pdf`).
Vertices `0..5` represent Nodes `1..6` (with source `0`, pseudo-source `4`, terminal `5`), and
edges `0..7` are `(0,1), (1,3), (0,3), (0,2), (2,5), (4,3), (4,5), (3,5)`. -/
@[expose] def sixNodeWiretapNetwork : WiretapNetwork (Fin 6) (Fin 8) where
  src := ![0, 1, 0, 0, 2, 4, 4, 3]
  dst := ![1, 3, 3, 2, 5, 3, 5, 5]
  source := 0
  terminal := 5
  source_ne_terminal := by decide
  no_in_source := by decide
  no_out_terminal := by decide
  topo := ![0, 1, 2, 4, 3, 5]
  acyclic := by decide

/-- Vertex `4` (Node 5) is the unique pseudo-source of `sixNodeWiretapNetwork`. -/
theorem sixNodeWiretapNetwork_pseudoSources :
    sixNodeWiretapNetwork.pseudoSources = {4} := by
  ext v
  fin_cases v <;> decide

private lemma sixNodeWiretapNetwork_card_cutEdges_ge_two {U : Finset (Fin 6)}
    (h0 : (0 : Fin 6) ∈ U) (h5 : (5 : Fin 6) ∉ U) :
    2 ≤ (sixNodeWiretapNetwork.cutEdges U).card := by
  let a : Fin 8 := if (2 : Fin 6) ∈ U then 4 else 3
  let b : Fin 8 := if (3 : Fin 6) ∈ U then 7 else 2
  have ha : a ∈ sixNodeWiretapNetwork.cutEdges U := by
    dsimp [a]; split_ifs with h2
    · exact (sixNodeWiretapNetwork.mem_cutEdges U 4).mpr ⟨h2, h5⟩
    · exact (sixNodeWiretapNetwork.mem_cutEdges U 3).mpr ⟨h0, h2⟩
  have hb : b ∈ sixNodeWiretapNetwork.cutEdges U := by
    dsimp [b]; split_ifs with h3
    · exact (sixNodeWiretapNetwork.mem_cutEdges U 7).mpr ⟨h3, h5⟩
    · exact (sixNodeWiretapNetwork.mem_cutEdges U 2).mpr ⟨h0, h3⟩
  have hab : a ≠ b := by
    dsimp [a, b]; split_ifs <;> decide
  exact card_ge_two_of_mem_ne ha hb hab

/-- Second kind of minimum cut: $\mathrm{mincut}_2 = 2$ on `sixNodeWiretapNetwork`. -/
theorem sixNodeWiretapNetwork_mincut2 : sixNodeWiretapNetwork.mincut2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hU : sixNodeWiretapNetwork.IsCut2 ({0, 1, 2, 3} : Finset (Fin 6)) := by decide
    have hcard : (sixNodeWiretapNetwork.cutEdges ({0, 1, 2, 3} : Finset (Fin 6))).card = 2 := by
      decide
    exact (sixNodeWiretapNetwork.mincut2_le_card_cutEdges hU).trans_eq hcard
  · exact Finset.le_inf' _ _ fun U hU ↦ by
      have hc2 := (Finset.mem_filter.mp hU).2
      exact sixNodeWiretapNetwork_card_cutEdges_ge_two hc2.1 hc2.2.1

/-- Standard directed $s$-$t$ minimum cut: $\mathrm{mincut}_{\mathrm{dir}} = 2$ on
`sixNodeWiretapNetwork`. -/
theorem sixNodeWiretapNetwork_mincutDirectedST :
    sixNodeWiretapNetwork.mincutDirectedST = 2 := by
  refine le_antisymm ?_ ?_
  · have hU : sixNodeWiretapNetwork.IsSTCut ({0, 1, 2, 3} : Finset (Fin 6)) := by decide
    have hcard : (sixNodeWiretapNetwork.cutEdges ({0, 1, 2, 3} : Finset (Fin 6))).card = 2 := by
      decide
    exact (sixNodeWiretapNetwork.mincutDirectedST_le_card_cutEdges hU).trans_eq hcard
  · rw [← sixNodeWiretapNetwork_mincut2]
    exact sixNodeWiretapNetwork.mincut2_le_mincutDirectedST

/-- First kind of minimum cut: $\mathrm{mincut}_1 = 3$ on `sixNodeWiretapNetwork`. -/
theorem sixNodeWiretapNetwork_mincut1 : sixNodeWiretapNetwork.mincut1 = 3 := by
  refine le_antisymm ?_ ?_
  · have hU : sixNodeWiretapNetwork.IsCut1 ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by decide
    have hcard :
        (sixNodeWiretapNetwork.cutEdges ({0, 1, 2, 3, 4} : Finset (Fin 6))).card = 3 := by
      decide
    exact (sixNodeWiretapNetwork.mincut1_le_card_cutEdges hU).trans_eq hcard
  · refine Finset.le_inf' _ _ fun U hU ↦ ?_
    have hc1 := (Finset.mem_filter.mp hU).2
    have h0 : (0 : Fin 6) ∈ U := hc1.1
    have h5 : (5 : Fin 6) ∉ U := hc1.2.1
    have h4 : (4 : Fin 6) ∈ U := hc1.2.2 4 (by decide)
    let a : Fin 8 := if (2 : Fin 6) ∈ U then 4 else 3
    let b : Fin 8 := if (3 : Fin 6) ∈ U then 7 else 2
    have ha : a ∈ sixNodeWiretapNetwork.cutEdges U := by
      dsimp [a]; split_ifs with h2
      · exact (sixNodeWiretapNetwork.mem_cutEdges U 4).mpr ⟨h2, h5⟩
      · exact (sixNodeWiretapNetwork.mem_cutEdges U 3).mpr ⟨h0, h2⟩
    have hb : b ∈ sixNodeWiretapNetwork.cutEdges U := by
      dsimp [b]; split_ifs with h3
      · exact (sixNodeWiretapNetwork.mem_cutEdges U 7).mpr ⟨h3, h5⟩
      · exact (sixNodeWiretapNetwork.mem_cutEdges U 2).mpr ⟨h0, h3⟩
    have hc : (6 : Fin 8) ∈ sixNodeWiretapNetwork.cutEdges U :=
      (sixNodeWiretapNetwork.mem_cutEdges U 6).mpr ⟨h4, h5⟩
    exact card_ge_three_of_mem_ne ha hb hc (by dsimp [a, b]; split_ifs <;> decide)
      (by dsimp [a]; split_ifs <;> decide) (by dsimp [b]; split_ifs <;> decide)

/-- Bidirectional minimum cut: $\mathrm{mincut}_{\mathrm{cross}} = 3$ on
`sixNodeWiretapNetwork`. -/
theorem sixNodeWiretapNetwork_mincutCross : sixNodeWiretapNetwork.mincutCross = 3 := by
  refine le_antisymm ?_ ?_
  · have hU : sixNodeWiretapNetwork.IsSTCut ({0, 1, 2, 3, 4} : Finset (Fin 6)) := by decide
    have hcard :
        (sixNodeWiretapNetwork.crossCutEdges ({0, 1, 2, 3, 4} : Finset (Fin 6))).card = 3 := by
      decide
    exact (sixNodeWiretapNetwork.mincutCross_le_card_crossCutEdges hU).trans_eq hcard
  · refine Finset.le_inf' _ _ fun U hU ↦ ?_
    have hst := (Finset.mem_filter.mp hU).2
    have h0 : (0 : Fin 6) ∈ U := hst.1
    have h5 : (5 : Fin 6) ∉ U := hst.2
    let a : Fin 8 := if (2 : Fin 6) ∈ U then 4 else 3
    let b : Fin 8 := if (3 : Fin 6) ∈ U then 7 else 2
    let c : Fin 8 :=
      if (1 : Fin 6) ∈ U then
        if (3 : Fin 6) ∈ U then
          if (4 : Fin 6) ∈ U then 6 else 5
        else 1
      else 0
    have ha : a ∈ sixNodeWiretapNetwork.crossCutEdges U := by
      dsimp [a]; split_ifs with h2
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 4).mpr
          (by simp [sixNodeWiretapNetwork, h2, h5])
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 3).mpr
          (by simp [sixNodeWiretapNetwork, h0, h2])
    have hb : b ∈ sixNodeWiretapNetwork.crossCutEdges U := by
      dsimp [b]; split_ifs with h3
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 7).mpr
          (by simp [sixNodeWiretapNetwork, h3, h5])
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 2).mpr
          (by simp [sixNodeWiretapNetwork, h0, h3])
    have hc : c ∈ sixNodeWiretapNetwork.crossCutEdges U := by
      dsimp [c]; split_ifs with h1 h3 h4
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 6).mpr
          (by simp [sixNodeWiretapNetwork, h4, h5])
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 5).mpr
          (by simp [sixNodeWiretapNetwork, h4, h3])
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 1).mpr
          (by simp [sixNodeWiretapNetwork, h1, h3])
      · exact (sixNodeWiretapNetwork.mem_crossCutEdges U 0).mpr
          (by simp [sixNodeWiretapNetwork, h0, h1])
    exact card_ge_three_of_mem_ne ha hb hc (by dsimp [a, b]; split_ifs <;> decide)
      (by dsimp [a, c]; split_ifs <;> decide) (by dsimp [b, c]; split_ifs <;> decide)

/-- Local randomness type at each vertex of `sixNodeWiretapNetwork`: source `0` holds `(L₁, L₂)`,
pseudo-source `4` holds `L₃`, and all other nodes have trivial randomness `Unit`. -/
abbrev sixNodeRand : Fin 6 → Type
  | ⟨0, _⟩ => ZMod 2 × ZMod 2
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => Unit
  | ⟨3, _⟩ => Unit
  | ⟨4, _⟩ => ZMod 2
  | ⟨5, _⟩ => Unit

/-- Explicit 1-shot binary linear wiretap code from `6nodes.pdf` on `sixNodeWiretapNetwork`.
Edges `0..7` carry `M+L₁+L₂, M+L₁+L₂, L₂, L₁, L₁, L₃, L₃, M+L₁+L₃` over `ZMod 2`, and the
terminal decoder sums incoming edges `(2,5)`, `(4,5)`, and `(3,5)`. -/
@[expose] def sixNodeWiretapCode : WiretapCode sixNodeWiretapNetwork (ZMod 2) 1 :=
  let instF : ∀ v : Fin 6, Fintype (sixNodeRand v) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => inferInstance
      | ⟨1, _⟩ => inferInstance
      | ⟨2, _⟩ => inferInstance
      | ⟨3, _⟩ => inferInstance
      | ⟨4, _⟩ => inferInstance
      | ⟨5, _⟩ => inferInstance
  let instN : ∀ v : Fin 6, Nonempty (sixNodeRand v) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => inferInstance
      | ⟨1, _⟩ => inferInstance
      | ⟨2, _⟩ => inferInstance
      | ⟨3, _⟩ => inferInstance
      | ⟨4, _⟩ => inferInstance
      | ⟨5, _⟩ => inferInstance
  { Msg := ZMod 2
    fintypeMsg := inferInstance
    nonemptyMsg := inferInstance
    Rand := sixNodeRand
    fintypeRand := instF
    nonemptyRand := instN
    msgPMF := PMF.uniformFintype (ZMod 2)
    randPMF := fun v ↦ @PMF.uniformFintype (sixNodeRand v) (instF v) (instN v)
    encEdge := fun e ↦
      match e with
      | ⟨0, _⟩ => fun (msgOpt : ZMod 2) (rv : ZMod 2 × ZMod 2) _ _ ↦ msgOpt + rv.1 + rv.2
      | ⟨1, _⟩ => fun _ _ incoming ↦ incoming ⟨0, rfl⟩
      | ⟨2, _⟩ => fun _ (rv : ZMod 2 × ZMod 2) _ _ ↦ rv.2
      | ⟨3, _⟩ => fun _ (rv : ZMod 2 × ZMod 2) _ _ ↦ rv.1
      | ⟨4, _⟩ => fun _ _ incoming ↦ incoming ⟨3, rfl⟩
      | ⟨5, _⟩ => fun _ (rv : ZMod 2) _ _ ↦ rv
      | ⟨6, _⟩ => fun _ (rv : ZMod 2) _ _ ↦ rv
      | ⟨7, _⟩ => fun _ _ incoming j ↦
          incoming ⟨1, rfl⟩ j + incoming ⟨2, rfl⟩ j + incoming ⟨5, rfl⟩ j
    dec := fun incoming ↦ incoming ⟨4, rfl⟩ 0 + incoming ⟨6, rfl⟩ 0 + incoming ⟨7, rfl⟩ 0 }

private lemma sixNodeWiretapCode_edgeSignal_0 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 0 = fun _ ↦ m + (r 0).1 + (r 0).2 := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_source m r (e := 0) rfl]
  rfl

private lemma sixNodeWiretapCode_edgeSignal_2 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 2 = fun _ ↦ (r 0).2 := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_source m r (e := 2) rfl]
  rfl

private lemma sixNodeWiretapCode_edgeSignal_3 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 3 = fun _ ↦ (r 0).1 := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_source m r (e := 3) rfl]
  rfl

private lemma sixNodeWiretapCode_edgeSignal_1 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 1 = fun _ ↦ m + (r 0).1 + (r 0).2 := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_ne_source m r (e := 1) (by decide)]
  exact sixNodeWiretapCode_edgeSignal_0 m r

private lemma sixNodeWiretapCode_edgeSignal_4 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 4 = fun _ ↦ (r 0).1 := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_ne_source m r (e := 4) (by decide)]
  exact sixNodeWiretapCode_edgeSignal_3 m r

private lemma sixNodeWiretapCode_edgeSignal_5 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 5 = fun _ ↦ (r 4 : ZMod 2) := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_ne_source m r (e := 5) (by decide)]
  rfl

private lemma sixNodeWiretapCode_edgeSignal_6 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 6 = fun _ ↦ (r 4 : ZMod 2) := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_ne_source m r (e := 6) (by decide)]
  rfl

private lemma sixNodeWiretapCode_edgeSignal_7 (m : ZMod 2)
    (r : ∀ v, sixNodeRand v) :
    sixNodeWiretapCode.edgeSignal m r 7 = fun _ ↦ m + (r 0).1 + (r 4 : ZMod 2) := by
  rw [sixNodeWiretapCode.edgeSignal_apply_of_ne_source m r (e := 7) (by decide)]
  ext j
  change sixNodeWiretapCode.edgeSignal m r 1 j + sixNodeWiretapCode.edgeSignal m r 2 j +
      sixNodeWiretapCode.edgeSignal m r 5 j = m + (r 0).1 + (r 4 : ZMod 2)
  rw [sixNodeWiretapCode_edgeSignal_1, sixNodeWiretapCode_edgeSignal_2,
    sixNodeWiretapCode_edgeSignal_5]
  exact zmod2_add_cancel_mid (m + (r 0).1) (r 0).2 (r 4 : ZMod 2)

/-- Correctness of `sixNodeWiretapCode`: Bob decodes `M` on all realizations. -/
theorem sixNodeWiretapCode_isCorrect : sixNodeWiretapCode.IsCorrect := by
  rintro ⟨(m : ZMod 2), (r : ∀ v, sixNodeRand v)⟩ _
  change sixNodeWiretapCode.edgeSignal m r 4 0 + sixNodeWiretapCode.edgeSignal m r 6 0 +
      sixNodeWiretapCode.edgeSignal m r 7 0 = m
  rw [sixNodeWiretapCode_edgeSignal_4, sixNodeWiretapCode_edgeSignal_6,
    sixNodeWiretapCode_edgeSignal_7]
  exact zmod2_decode_sum m (r 0).1 (r 4 : ZMod 2)

private def sixNodeRandShift (d1 d2 d3 : ZMod 2) :
    (∀ v, sixNodeRand v) ≃ (∀ v, sixNodeRand v) where
  toFun r v :=
    match v with
    | ⟨0, _⟩ => (((r 0 : ZMod 2 × ZMod 2).1 + d1, (r 0 : ZMod 2 × ZMod 2).2 + d2) :
        ZMod 2 × ZMod 2)
    | ⟨4, _⟩ => ((r 4 : ZMod 2) + d3 : ZMod 2)
    | ⟨1, _⟩ => r 1
    | ⟨2, _⟩ => r 2
    | ⟨3, _⟩ => r 3
    | ⟨5, _⟩ => r 5
  invFun r v :=
    match v with
    | ⟨0, _⟩ => (((r 0 : ZMod 2 × ZMod 2).1 + d1, (r 0 : ZMod 2 × ZMod 2).2 + d2) :
        ZMod 2 × ZMod 2)
    | ⟨4, _⟩ => ((r 4 : ZMod 2) + d3 : ZMod 2)
    | ⟨1, _⟩ => r 1
    | ⟨2, _⟩ => r 2
    | ⟨3, _⟩ => r 3
    | ⟨5, _⟩ => r 5
  left_inv r := by
    funext v
    match v with
    | ⟨0, _⟩ =>
      exact Prod.ext
        (by
          change (r 0).1 + d1 + d1 = (r 0).1
          rw [add_assoc, zmod2_add_self, add_zero])
        (by
          change (r 0).2 + d2 + d2 = (r 0).2
          rw [add_assoc, zmod2_add_self, add_zero])
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ =>
      change (r 4 : ZMod 2) + d3 + d3 = (r 4 : ZMod 2)
      rw [add_assoc, zmod2_add_self, add_zero]
    | ⟨5, _⟩ => rfl
  right_inv r := by
    funext v
    match v with
    | ⟨0, _⟩ =>
      exact Prod.ext
        (by
          change (r 0).1 + d1 + d1 = (r 0).1
          rw [add_assoc, zmod2_add_self, add_zero])
        (by
          change (r 0).2 + d2 + d2 = (r 0).2
          rw [add_assoc, zmod2_add_self, add_zero])
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ => rfl
    | ⟨4, _⟩ =>
      change (r 4 : ZMod 2) + d3 + d3 = (r 4 : ZMod 2)
      rw [add_assoc, zmod2_add_self, add_zero]
    | ⟨5, _⟩ => rfl

private lemma sixNode_secret_subset_avoid {S : Finset (Fin 8)} (hS : S.card ≤ 2)
    (hC : (3 : Fin 8) ∈ S ∨ (4 : Fin 8) ∈ S)
    (hM : (0 : Fin 8) ∈ S ∨ (1 : Fin 8) ∈ S ∨ (7 : Fin 8) ∈ S)
    {e : Fin 8} (he : e ∈ S) (hbad : e = 2 ∨ e = 5 ∨ e = 6) : False := by
  have ha : ∃ a ∈ S, a = 3 ∨ a = 4 := by
    rcases hC with h | h
    · exact ⟨3, h, Or.inl rfl⟩
    · exact ⟨4, h, Or.inr rfl⟩
  have hb : ∃ b ∈ S, b = 0 ∨ b = 1 ∨ b = 7 := by
    rcases hM with h | h | h
    · exact ⟨0, h, Or.inl rfl⟩
    · exact ⟨1, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨7, h, Or.inr (Or.inr rfl)⟩
  rcases ha with ⟨a, haS, haV⟩
  rcases hb with ⟨b, hbS, hbV⟩
  have h3 : 3 ≤ S.card := card_ge_three_of_mem_ne he haS hbS
    (by rcases hbad with rfl | rfl | rfl <;> rcases haV with rfl | rfl <;> decide)
    (by rcases hbad with rfl | rfl | rfl <;> rcases hbV with rfl | rfl | rfl <;> decide)
    (by rcases haV with rfl | rfl <;> rcases hbV with rfl | rfl | rfl <;> decide)
  omega

/-- Perfect 2-wiretap secrecy of `sixNodeWiretapCode`: any 2 wiretapped edges are independent of
the message `M`. -/
theorem sixNodeWiretapCode_isPerfectlySecret : sixNodeWiretapCode.IsPerfectlySecret 2 := by
  refine sixNodeWiretapCode.isPerfectlySecret_of_uniform_randEquiv (fun _ ↦ rfl)
    fun S hS (m₁ m₂ : ZMod 2) ↦ ?_
  let δ : ZMod 2 := m₁ + m₂
  by_cases hC : (3 : Fin 8) ∉ S ∧ (4 : Fin 8) ∉ S
  · refine ⟨sixNodeRandShift δ 0 0, fun (r : ∀ v, sixNodeRand v) ↦ ?_⟩
    ext ⟨e, he⟩ j
    simp only [WiretapCode.subsetObsRV_apply]
    fin_cases e
    · change sixNodeWiretapCode.edgeSignal m₁ r 0 j =
          sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift δ 0 0 r) 0 j
      rw [sixNodeWiretapCode_edgeSignal_0, sixNodeWiretapCode_edgeSignal_0]
      exact zmod2_shift_left m₁ m₂ (r 0).1 (r 0).2
    · change sixNodeWiretapCode.edgeSignal m₁ r 1 j =
          sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift δ 0 0 r) 1 j
      rw [sixNodeWiretapCode_edgeSignal_1, sixNodeWiretapCode_edgeSignal_1]
      exact zmod2_shift_left m₁ m₂ (r 0).1 (r 0).2
    · change sixNodeWiretapCode.edgeSignal m₁ r 2 j =
          sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift δ 0 0 r) 2 j
      rw [sixNodeWiretapCode_edgeSignal_2, sixNodeWiretapCode_edgeSignal_2]
      change (r 0).2 = (r 0).2 + 0; rw [add_zero]
    · exact absurd he hC.1
    · exact absurd he hC.2
    · change sixNodeWiretapCode.edgeSignal m₁ r 5 j =
          sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift δ 0 0 r) 5 j
      rw [sixNodeWiretapCode_edgeSignal_5, sixNodeWiretapCode_edgeSignal_5]
      change (r 4 : ZMod 2) = (r 4 : ZMod 2) + 0; rw [add_zero]
    · change sixNodeWiretapCode.edgeSignal m₁ r 6 j =
          sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift δ 0 0 r) 6 j
      rw [sixNodeWiretapCode_edgeSignal_6, sixNodeWiretapCode_edgeSignal_6]
      change (r 4 : ZMod 2) = (r 4 : ZMod 2) + 0; rw [add_zero]
    · change sixNodeWiretapCode.edgeSignal m₁ r 7 j =
          sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift δ 0 0 r) 7 j
      rw [sixNodeWiretapCode_edgeSignal_7, sixNodeWiretapCode_edgeSignal_7]
      exact zmod2_shift_left m₁ m₂ (r 0).1 (r 4 : ZMod 2)
  · by_cases hM : (0 : Fin 8) ∉ S ∧ (1 : Fin 8) ∉ S ∧ (7 : Fin 8) ∉ S
    · refine ⟨Equiv.refl _, fun (r : ∀ v, sixNodeRand v) ↦ ?_⟩
      ext ⟨e, he⟩ j
      simp only [WiretapCode.subsetObsRV_apply]
      fin_cases e
      · exact absurd he hM.1
      · exact absurd he hM.2.1
      · change sixNodeWiretapCode.edgeSignal m₁ r 2 j =
            sixNodeWiretapCode.edgeSignal m₂ r 2 j
        rw [sixNodeWiretapCode_edgeSignal_2, sixNodeWiretapCode_edgeSignal_2]
      · change sixNodeWiretapCode.edgeSignal m₁ r 3 j =
            sixNodeWiretapCode.edgeSignal m₂ r 3 j
        rw [sixNodeWiretapCode_edgeSignal_3, sixNodeWiretapCode_edgeSignal_3]
      · change sixNodeWiretapCode.edgeSignal m₁ r 4 j =
            sixNodeWiretapCode.edgeSignal m₂ r 4 j
        rw [sixNodeWiretapCode_edgeSignal_4, sixNodeWiretapCode_edgeSignal_4]
      · change sixNodeWiretapCode.edgeSignal m₁ r 5 j =
            sixNodeWiretapCode.edgeSignal m₂ r 5 j
        rw [sixNodeWiretapCode_edgeSignal_5, sixNodeWiretapCode_edgeSignal_5]
      · change sixNodeWiretapCode.edgeSignal m₁ r 6 j =
            sixNodeWiretapCode.edgeSignal m₂ r 6 j
        rw [sixNodeWiretapCode_edgeSignal_6, sixNodeWiretapCode_edgeSignal_6]
      · exact absurd he hM.2.2
    · have hC' : (3 : Fin 8) ∈ S ∨ (4 : Fin 8) ∈ S := by tauto
      have hM' : (0 : Fin 8) ∈ S ∨ (1 : Fin 8) ∈ S ∨ (7 : Fin 8) ∈ S := by tauto
      refine ⟨sixNodeRandShift 0 δ δ, fun (r : ∀ v, sixNodeRand v) ↦ ?_⟩
      ext ⟨e, he⟩ j
      simp only [WiretapCode.subsetObsRV_apply]
      fin_cases e
      · change sixNodeWiretapCode.edgeSignal m₁ r 0 j =
            sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift 0 δ δ r) 0 j
        rw [sixNodeWiretapCode_edgeSignal_0, sixNodeWiretapCode_edgeSignal_0]
        exact zmod2_shift_right m₁ m₂ (r 0).1 (r 0).2
      · change sixNodeWiretapCode.edgeSignal m₁ r 1 j =
            sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift 0 δ δ r) 1 j
        rw [sixNodeWiretapCode_edgeSignal_1, sixNodeWiretapCode_edgeSignal_1]
        exact zmod2_shift_right m₁ m₂ (r 0).1 (r 0).2
      · exact False.elim (sixNode_secret_subset_avoid hS hC' hM' he (Or.inl rfl))
      · change sixNodeWiretapCode.edgeSignal m₁ r 3 j =
            sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift 0 δ δ r) 3 j
        rw [sixNodeWiretapCode_edgeSignal_3, sixNodeWiretapCode_edgeSignal_3]
        change (r 0).1 = (r 0).1 + 0; rw [add_zero]
      · change sixNodeWiretapCode.edgeSignal m₁ r 4 j =
            sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift 0 δ δ r) 4 j
        rw [sixNodeWiretapCode_edgeSignal_4, sixNodeWiretapCode_edgeSignal_4]
        change (r 0).1 = (r 0).1 + 0; rw [add_zero]
      · exact False.elim (sixNode_secret_subset_avoid hS hC' hM' he (Or.inr (Or.inl rfl)))
      · exact False.elim (sixNode_secret_subset_avoid hS hC' hM' he (Or.inr (Or.inr rfl)))
      · change sixNodeWiretapCode.edgeSignal m₁ r 7 j =
            sixNodeWiretapCode.edgeSignal m₂ (sixNodeRandShift 0 δ δ r) 7 j
        rw [sixNodeWiretapCode_edgeSignal_7, sixNodeWiretapCode_edgeSignal_7]
        exact zmod2_shift_right m₁ m₂ (r 0).1 (r 4 : ZMod 2)

/-- Every node encoding operation and the terminal decoder of `sixNodeWiretapCode` are
$\mathbb{F}_2$-linear (`ZMod 2`-linear), realizing a linear code on `sixNodeWiretapNetwork`. -/
theorem sixNodeWiretapCode_isLinear :
    (∀ (m₁ m₂ : ZMod 2) (r₁ r₂ : ZMod 2 × ZMod 2)
        (y₁ y₂ : {e' : Fin 8 // sixNodeWiretapNetwork.dst e' = 0} → Fin 1 → ZMod 2),
      sixNodeWiretapCode.encEdge 0 (m₁ + m₂) (r₁ + r₂) (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 0 m₁ r₁ y₁ + sixNodeWiretapCode.encEdge 0 m₂ r₂ y₂ ∧
      sixNodeWiretapCode.encEdge 2 (m₁ + m₂) (r₁ + r₂) (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 2 m₁ r₁ y₁ + sixNodeWiretapCode.encEdge 2 m₂ r₂ y₂ ∧
      sixNodeWiretapCode.encEdge 3 (m₁ + m₂) (r₁ + r₂) (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 3 m₁ r₁ y₁ + sixNodeWiretapCode.encEdge 3 m₂ r₂ y₂) ∧
    (∀ y₁ y₂ : {e' : Fin 8 // sixNodeWiretapNetwork.dst e' = 1} → Fin 1 → ZMod 2,
      sixNodeWiretapCode.encEdge 1 () () (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 1 () () y₁ + sixNodeWiretapCode.encEdge 1 () () y₂) ∧
    (∀ y₁ y₂ : {e' : Fin 8 // sixNodeWiretapNetwork.dst e' = 2} → Fin 1 → ZMod 2,
      sixNodeWiretapCode.encEdge 4 () () (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 4 () () y₁ + sixNodeWiretapCode.encEdge 4 () () y₂) ∧
    (∀ (r₁ r₂ : ZMod 2)
        (y₁ y₂ : {e' : Fin 8 // sixNodeWiretapNetwork.dst e' = 4} → Fin 1 → ZMod 2),
      sixNodeWiretapCode.encEdge 5 () (r₁ + r₂) (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 5 () r₁ y₁ + sixNodeWiretapCode.encEdge 5 () r₂ y₂ ∧
      sixNodeWiretapCode.encEdge 6 () (r₁ + r₂) (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 6 () r₁ y₁ + sixNodeWiretapCode.encEdge 6 () r₂ y₂) ∧
    (∀ y₁ y₂ : {e' : Fin 8 // sixNodeWiretapNetwork.dst e' = 3} → Fin 1 → ZMod 2,
      sixNodeWiretapCode.encEdge 7 () () (y₁ + y₂) =
        sixNodeWiretapCode.encEdge 7 () () y₁ + sixNodeWiretapCode.encEdge 7 () () y₂) ∧
    (∀ (y₁ y₂ : {e' : Fin 8 // sixNodeWiretapNetwork.dst e' = 5} → Fin 1 → ZMod 2)
        (d₁ d₂ : ZMod 2),
      d₁ = sixNodeWiretapCode.dec y₁ → d₂ = sixNodeWiretapCode.dec y₂ →
      sixNodeWiretapCode.dec (y₁ + y₂) = d₁ + d₂) := by
  refine ⟨fun m₁ m₂ r₁ r₂ y₁ y₂ ↦ ⟨?_, rfl, rfl⟩, fun _ _ ↦ rfl, fun _ _ ↦ rfl,
    fun _ _ _ _ ↦ ⟨rfl, rfl⟩, fun y₁ y₂ ↦ ?_, fun y₁ y₂ d₁ d₂ hd₁ hd₂ ↦ ?_⟩
  · ext j
    change (m₁ + m₂) + (r₁.1 + r₂.1) + (r₁.2 + r₂.2) =
      (m₁ + r₁.1 + r₁.2) + (m₂ + r₂.1 + r₂.2)
    ring
  · ext j
    change (y₁ ⟨1, rfl⟩ j + y₂ ⟨1, rfl⟩ j) + (y₁ ⟨2, rfl⟩ j + y₂ ⟨2, rfl⟩ j) +
        (y₁ ⟨5, rfl⟩ j + y₂ ⟨5, rfl⟩ j) =
      (y₁ ⟨1, rfl⟩ j + y₁ ⟨2, rfl⟩ j + y₁ ⟨5, rfl⟩ j) +
        (y₂ ⟨1, rfl⟩ j + y₂ ⟨2, rfl⟩ j + y₂ ⟨5, rfl⟩ j)
    ring
  · subst hd₁; subst hd₂
    change (y₁ ⟨4, rfl⟩ 0 + y₂ ⟨4, rfl⟩ 0) + (y₁ ⟨6, rfl⟩ 0 + y₂ ⟨6, rfl⟩ 0) +
        (y₁ ⟨7, rfl⟩ 0 + y₂ ⟨7, rfl⟩ 0) =
      (y₁ ⟨4, rfl⟩ 0 + y₁ ⟨6, rfl⟩ 0 + y₁ ⟨7, rfl⟩ 0) +
        (y₂ ⟨4, rfl⟩ 0 + y₂ ⟨6, rfl⟩ 0 + y₂ ⟨7, rfl⟩ 0)
    ring

/-- Normalized transmission rate of `sixNodeWiretapCode` equals `1`. -/
theorem sixNodeWiretapCode_rate : sixNodeWiretapCode.rate = 1 :=
  rate_eq_one_of_zmod2 sixNodeWiretapCode (ZMod.card 2) rfl

/-- Formulation-2 capacity of `sixNodeWiretapNetwork` at `r = 2`: $C_2 = 0$. -/
theorem sixNodeWiretapNetwork_wiretapCapacity2 :
    sixNodeWiretapNetwork.wiretapCapacity2 2 = 0 := by
  rw [sixNodeWiretapNetwork.wiretapCapacity2_eq_mincut2_sub 2, sixNodeWiretapNetwork_mincut2]
  norm_num

/-- Formulation-1 capacity of `sixNodeWiretapNetwork` at `r = 2`: $C_1 = 1$. -/
theorem sixNodeWiretapNetwork_wiretapCapacity1 :
    sixNodeWiretapNetwork.wiretapCapacity1 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := sixNodeWiretapNetwork.wiretapCapacity1_le_mincutCross_sub 2
    rw [sixNodeWiretapNetwork_mincutCross] at hle
    simpa using hle
  · refine le_csSup (sixNodeWiretapNetwork.achievableRates1_bddAbove 2) ?_
    exact ⟨ZMod 2, inferInstance, by decide, 1, one_pos, sixNodeWiretapCode,
      sixNodeWiretapCode_isCorrect, sixNodeWiretapCode_isPerfectlySecret, sixNodeWiretapCode_rate⟩

/-- Separation on `sixNodeWiretapNetwork` (`\Label{6nodes}`): equality holds in the upper bound
of `\Label{E9-2B}` with $C_2 = 0 < 1 = C_1$. -/
theorem sixNodeWiretapNetwork_separation :
    sixNodeWiretapNetwork.wiretapCapacity2 2 = 0 ∧
      sixNodeWiretapNetwork.wiretapCapacity1 2 =
        ((sixNodeWiretapNetwork.mincut1 - 2 : ℕ) : ℝ) ∧
      sixNodeWiretapNetwork.wiretapCapacity1 2 =
        ((sixNodeWiretapNetwork.mincutCross - 2 : ℕ) : ℝ) ∧
      sixNodeWiretapNetwork.wiretapCapacity2 2 < sixNodeWiretapNetwork.wiretapCapacity1 2 := by
  rw [sixNodeWiretapNetwork_wiretapCapacity2, sixNodeWiretapNetwork_wiretapCapacity1,
    sixNodeWiretapNetwork_mincut1, sixNodeWiretapNetwork_mincutCross]
  norm_num

/-! ## Section 2: Counterexample Without Pseudo-Sources and Refutations -/

/-- Simple acyclic 6-node, 9-edge wiretap network with no pseudo-source nodes.
Vertices `0..5` have source `0` and terminal `5`; every intermediate vertex `1..4` has at least
one incoming edge, yet intermediate randomness at vertex `3` achieves `C₁ = 1 > 0 = C₂` at
`r = 2` while `mincut2 = mincut1 = mincutDirectedST = 2` and `mincutCross = 3`. -/
@[expose] def noPseudoSepNetwork : WiretapNetwork (Fin 6) (Fin 9) where
  src := ![0, 0, 0, 1, 3, 2, 3, 3, 4]
  dst := ![1, 2, 3, 2, 2, 5, 5, 4, 5]
  source := 0
  terminal := 5
  source_ne_terminal := by decide
  no_in_source := by decide
  no_out_terminal := by decide
  topo := ![0, 1, 3, 2, 4, 5]
  acyclic := by decide

/-- `noPseudoSepNetwork` is a simple directed graph (distinct `(src e, dst e)` pairs). -/
theorem noPseudoSepNetwork_simple :
    Function.Injective fun e : Fin 9 ↦
      (noPseudoSepNetwork.src e, noPseudoSepNetwork.dst e) := by
  intro e₁ e₂ h
  fin_cases e₁ <;> fin_cases e₂ <;> first | rfl | exact absurd h (by decide)

/-- `noPseudoSepNetwork` has zero pseudo-source nodes. -/
theorem noPseudoSepNetwork_pseudoSources : noPseudoSepNetwork.pseudoSources = ∅ := by
  ext v
  fin_cases v <;> decide

/-- Second kind of minimum cut: $\mathrm{mincut}_2 = 2$ on `noPseudoSepNetwork`. -/
theorem noPseudoSepNetwork_mincut2 : noPseudoSepNetwork.mincut2 = 2 := by
  refine le_antisymm ?_ ?_
  · have hU : noPseudoSepNetwork.IsCut2 ({0, 1, 2} : Finset (Fin 6)) := by decide
    have hcard : (noPseudoSepNetwork.cutEdges ({0, 1, 2} : Finset (Fin 6))).card = 2 := by
      decide
    exact (noPseudoSepNetwork.mincut2_le_card_cutEdges hU).trans_eq hcard
  · refine Finset.le_inf' _ _ fun U hU ↦ ?_
    have hc2 := (Finset.mem_filter.mp hU).2
    have h0 : (0 : Fin 6) ∈ U := hc2.1
    have h5 : (5 : Fin 6) ∉ U := hc2.2.1
    let a : Fin 9 := if (2 : Fin 6) ∈ U then 5 else 1
    let b : Fin 9 := if (3 : Fin 6) ∈ U then 6 else 2
    have ha : a ∈ noPseudoSepNetwork.cutEdges U := by
      dsimp [a]; split_ifs with h2
      · exact (noPseudoSepNetwork.mem_cutEdges U 5).mpr ⟨h2, h5⟩
      · exact (noPseudoSepNetwork.mem_cutEdges U 1).mpr ⟨h0, h2⟩
    have hb : b ∈ noPseudoSepNetwork.cutEdges U := by
      dsimp [b]; split_ifs with h3
      · exact (noPseudoSepNetwork.mem_cutEdges U 6).mpr ⟨h3, h5⟩
      · exact (noPseudoSepNetwork.mem_cutEdges U 2).mpr ⟨h0, h3⟩
    exact card_ge_two_of_mem_ne ha hb (by dsimp [a, b]; split_ifs <;> decide)

/-- First kind of minimum cut: $\mathrm{mincut}_1 = 2$ on `noPseudoSepNetwork`. -/
theorem noPseudoSepNetwork_mincut1 : noPseudoSepNetwork.mincut1 = 2 :=
  (noPseudoSepNetwork.mincut2_eq_mincut1_of_pseudoSources_empty
    noPseudoSepNetwork_pseudoSources).symm.trans noPseudoSepNetwork_mincut2

/-- Standard directed $s$-$t$ minimum cut: $\mathrm{mincut}_{\mathrm{dir}} = 2$ on
`noPseudoSepNetwork`. -/
theorem noPseudoSepNetwork_mincutDirectedST : noPseudoSepNetwork.mincutDirectedST = 2 :=
  (noPseudoSepNetwork.mincutDirectedST_eq_mincut1_of_pseudoSources_empty
    noPseudoSepNetwork_pseudoSources).trans noPseudoSepNetwork_mincut1

/-- Bidirectional minimum cut: $\mathrm{mincut}_{\mathrm{cross}} = 3$ on
`noPseudoSepNetwork`. -/
theorem noPseudoSepNetwork_mincutCross : noPseudoSepNetwork.mincutCross = 3 := by
  refine le_antisymm ?_ ?_
  · have hU : noPseudoSepNetwork.IsSTCut ({0} : Finset (Fin 6)) := by decide
    have hcard : (noPseudoSepNetwork.crossCutEdges ({0} : Finset (Fin 6))).card = 3 := by
      decide
    exact (noPseudoSepNetwork.mincutCross_le_card_crossCutEdges hU).trans_eq hcard
  · refine Finset.le_inf' _ _ fun U hU ↦ ?_
    have hst := (Finset.mem_filter.mp hU).2
    have h0 : (0 : Fin 6) ∈ U := hst.1
    have h5 : (5 : Fin 6) ∉ U := hst.2
    let a : Fin 9 := if (2 : Fin 6) ∈ U then 5 else 1
    let b : Fin 9 := if (3 : Fin 6) ∈ U then 6 else 2
    let c : Fin 9 :=
      if (1 : Fin 6) ∈ U then
        if (2 : Fin 6) ∈ U then
          if (3 : Fin 6) ∈ U then
            if (4 : Fin 6) ∈ U then 8 else 7
          else 4
        else 3
      else 0
    have ha : a ∈ noPseudoSepNetwork.crossCutEdges U := by
      dsimp [a]; split_ifs with h2
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 5).mpr
          (by simp [noPseudoSepNetwork, h2, h5])
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 1).mpr
          (by simp [noPseudoSepNetwork, h0, h2])
    have hb : b ∈ noPseudoSepNetwork.crossCutEdges U := by
      dsimp [b]; split_ifs with h3
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 6).mpr
          (by simp [noPseudoSepNetwork, h3, h5])
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 2).mpr
          (by simp [noPseudoSepNetwork, h0, h3])
    have hc : c ∈ noPseudoSepNetwork.crossCutEdges U := by
      dsimp [c]; split_ifs with h1 h2 h3 h4
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 8).mpr
          (by simp [noPseudoSepNetwork, h4, h5])
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 7).mpr
          (by simp [noPseudoSepNetwork, h3, h4])
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 4).mpr
          (by simp [noPseudoSepNetwork, h3, h2])
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 3).mpr
          (by simp [noPseudoSepNetwork, h1, h2])
      · exact (noPseudoSepNetwork.mem_crossCutEdges U 0).mpr
          (by simp [noPseudoSepNetwork, h0, h1])
    exact card_ge_three_of_mem_ne ha hb hc (by dsimp [a, b]; split_ifs <;> decide)
      (by dsimp [a, c]; split_ifs <;> decide) (by dsimp [b, c]; split_ifs <;> decide)

/-- Local randomness type at each vertex of `noPseudoSepNetwork`: source `0` holds `(L₁, L₂)`,
intermediate node `3` holds `L₃`, and all other nodes have trivial randomness `Unit`. -/
abbrev noPseudoRand : Fin 6 → Type
  | ⟨0, _⟩ => ZMod 2 × ZMod 2
  | ⟨1, _⟩ => Unit
  | ⟨2, _⟩ => Unit
  | ⟨3, _⟩ => ZMod 2
  | ⟨4, _⟩ => Unit
  | ⟨5, _⟩ => Unit

/-- Explicit 1-shot binary linear wiretap code on `noPseudoSepNetwork` achieving rate `1` with
perfect 2-wiretap secrecy using intermediate randomness `L₃` at node `3`. -/
@[expose] def noPseudoSepCode : WiretapCode noPseudoSepNetwork (ZMod 2) 1 :=
  let instF : ∀ v : Fin 6, Fintype (noPseudoRand v) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => inferInstance
      | ⟨1, _⟩ => inferInstance
      | ⟨2, _⟩ => inferInstance
      | ⟨3, _⟩ => inferInstance
      | ⟨4, _⟩ => inferInstance
      | ⟨5, _⟩ => inferInstance
  let instN : ∀ v : Fin 6, Nonempty (noPseudoRand v) :=
    fun v ↦ match v with
      | ⟨0, _⟩ => inferInstance
      | ⟨1, _⟩ => inferInstance
      | ⟨2, _⟩ => inferInstance
      | ⟨3, _⟩ => inferInstance
      | ⟨4, _⟩ => inferInstance
      | ⟨5, _⟩ => inferInstance
  { Msg := ZMod 2
    fintypeMsg := inferInstance
    nonemptyMsg := inferInstance
    Rand := noPseudoRand
    fintypeRand := instF
    nonemptyRand := instN
    msgPMF := PMF.uniformFintype (ZMod 2)
    randPMF := fun v ↦ @PMF.uniformFintype (noPseudoRand v) (instF v) (instN v)
    encEdge := fun e ↦
      match e with
      | ⟨0, _⟩ => fun (msgOpt : ZMod 2) (rv : ZMod 2 × ZMod 2) _ _ ↦ msgOpt + rv.1 + rv.2
      | ⟨1, _⟩ => fun _ (rv : ZMod 2 × ZMod 2) _ _ ↦ rv.2
      | ⟨2, _⟩ => fun _ (rv : ZMod 2 × ZMod 2) _ _ ↦ rv.1
      | ⟨3, _⟩ => fun _ _ incoming ↦ incoming ⟨0, rfl⟩
      | ⟨4, _⟩ => fun _ (rv : ZMod 2) _ _ ↦ rv
      | ⟨5, _⟩ => fun _ _ incoming j ↦
          incoming ⟨3, rfl⟩ j + incoming ⟨1, rfl⟩ j + incoming ⟨4, rfl⟩ j
      | ⟨6, _⟩ => fun _ _ incoming ↦ incoming ⟨2, rfl⟩
      | ⟨7, _⟩ => fun _ (rv : ZMod 2) _ _ ↦ rv
      | ⟨8, _⟩ => fun _ _ incoming ↦ incoming ⟨7, rfl⟩
    dec := fun incoming ↦ incoming ⟨6, rfl⟩ 0 + incoming ⟨8, rfl⟩ 0 + incoming ⟨5, rfl⟩ 0 }

private lemma noPseudoSepCode_edgeSignal_0 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 0 = fun _ ↦ m + (r 0).1 + (r 0).2 := by
  rw [noPseudoSepCode.edgeSignal_apply_of_source m r (e := 0) rfl]
  rfl

private lemma noPseudoSepCode_edgeSignal_1 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 1 = fun _ ↦ (r 0).2 := by
  rw [noPseudoSepCode.edgeSignal_apply_of_source m r (e := 1) rfl]
  rfl

private lemma noPseudoSepCode_edgeSignal_2 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 2 = fun _ ↦ (r 0).1 := by
  rw [noPseudoSepCode.edgeSignal_apply_of_source m r (e := 2) rfl]
  rfl

private lemma noPseudoSepCode_edgeSignal_3 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 3 = fun _ ↦ m + (r 0).1 + (r 0).2 := by
  rw [noPseudoSepCode.edgeSignal_apply_of_ne_source m r (e := 3) (by decide)]
  exact noPseudoSepCode_edgeSignal_0 m r

private lemma noPseudoSepCode_edgeSignal_4 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 4 = fun _ ↦ (r 3 : ZMod 2) := by
  rw [noPseudoSepCode.edgeSignal_apply_of_ne_source m r (e := 4) (by decide)]
  rfl

private lemma noPseudoSepCode_edgeSignal_5 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 5 = fun _ ↦ m + (r 0).1 + (r 3 : ZMod 2) := by
  rw [noPseudoSepCode.edgeSignal_apply_of_ne_source m r (e := 5) (by decide)]
  ext j
  change noPseudoSepCode.edgeSignal m r 3 j + noPseudoSepCode.edgeSignal m r 1 j +
      noPseudoSepCode.edgeSignal m r 4 j = m + (r 0).1 + (r 3 : ZMod 2)
  rw [noPseudoSepCode_edgeSignal_3, noPseudoSepCode_edgeSignal_1, noPseudoSepCode_edgeSignal_4]
  exact zmod2_add_cancel_mid (m + (r 0).1) (r 0).2 (r 3 : ZMod 2)

private lemma noPseudoSepCode_edgeSignal_6 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 6 = fun _ ↦ (r 0).1 := by
  rw [noPseudoSepCode.edgeSignal_apply_of_ne_source m r (e := 6) (by decide)]
  exact noPseudoSepCode_edgeSignal_2 m r

private lemma noPseudoSepCode_edgeSignal_7 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 7 = fun _ ↦ (r 3 : ZMod 2) := by
  rw [noPseudoSepCode.edgeSignal_apply_of_ne_source m r (e := 7) (by decide)]
  rfl

private lemma noPseudoSepCode_edgeSignal_8 (m : ZMod 2)
    (r : ∀ v, noPseudoRand v) :
    noPseudoSepCode.edgeSignal m r 8 = fun _ ↦ (r 3 : ZMod 2) := by
  rw [noPseudoSepCode.edgeSignal_apply_of_ne_source m r (e := 8) (by decide)]
  exact noPseudoSepCode_edgeSignal_7 m r

/-- Correctness of `noPseudoSepCode`: the terminal decodes `M` on all realizations. -/
theorem noPseudoSepCode_isCorrect : noPseudoSepCode.IsCorrect := by
  rintro ⟨(m : ZMod 2), (r : ∀ v, noPseudoRand v)⟩ _
  change noPseudoSepCode.edgeSignal m r 6 0 + noPseudoSepCode.edgeSignal m r 8 0 +
      noPseudoSepCode.edgeSignal m r 5 0 = m
  rw [noPseudoSepCode_edgeSignal_6, noPseudoSepCode_edgeSignal_8, noPseudoSepCode_edgeSignal_5]
  exact zmod2_decode_sum m (r 0).1 (r 3 : ZMod 2)

private def noPseudoRandShift (d1 d2 d3 : ZMod 2) :
    (∀ v, noPseudoRand v) ≃ (∀ v, noPseudoRand v) where
  toFun r v :=
    match v with
    | ⟨0, _⟩ => (((r 0 : ZMod 2 × ZMod 2).1 + d1, (r 0 : ZMod 2 × ZMod 2).2 + d2) :
        ZMod 2 × ZMod 2)
    | ⟨3, _⟩ => ((r 3 : ZMod 2) + d3 : ZMod 2)
    | ⟨1, _⟩ => r 1
    | ⟨2, _⟩ => r 2
    | ⟨4, _⟩ => r 4
    | ⟨5, _⟩ => r 5
  invFun r v :=
    match v with
    | ⟨0, _⟩ => (((r 0 : ZMod 2 × ZMod 2).1 + d1, (r 0 : ZMod 2 × ZMod 2).2 + d2) :
        ZMod 2 × ZMod 2)
    | ⟨3, _⟩ => ((r 3 : ZMod 2) + d3 : ZMod 2)
    | ⟨1, _⟩ => r 1
    | ⟨2, _⟩ => r 2
    | ⟨4, _⟩ => r 4
    | ⟨5, _⟩ => r 5
  left_inv r := by
    funext v
    match v with
    | ⟨0, _⟩ =>
      exact Prod.ext
        (by
          change (r 0).1 + d1 + d1 = (r 0).1
          rw [add_assoc, zmod2_add_self, add_zero])
        (by
          change (r 0).2 + d2 + d2 = (r 0).2
          rw [add_assoc, zmod2_add_self, add_zero])
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change (r 3 : ZMod 2) + d3 + d3 = (r 3 : ZMod 2)
      rw [add_assoc, zmod2_add_self, add_zero]
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl
  right_inv r := by
    funext v
    match v with
    | ⟨0, _⟩ =>
      exact Prod.ext
        (by
          change (r 0).1 + d1 + d1 = (r 0).1
          rw [add_assoc, zmod2_add_self, add_zero])
        (by
          change (r 0).2 + d2 + d2 = (r 0).2
          rw [add_assoc, zmod2_add_self, add_zero])
    | ⟨1, _⟩ => rfl
    | ⟨2, _⟩ => rfl
    | ⟨3, _⟩ =>
      change (r 3 : ZMod 2) + d3 + d3 = (r 3 : ZMod 2)
      rw [add_assoc, zmod2_add_self, add_zero]
    | ⟨4, _⟩ => rfl
    | ⟨5, _⟩ => rfl

private lemma noPseudo_secret_subset_avoid {S : Finset (Fin 9)} (hS : S.card ≤ 2)
    (hC : (2 : Fin 9) ∈ S ∨ (6 : Fin 9) ∈ S)
    (hM : (0 : Fin 9) ∈ S ∨ (3 : Fin 9) ∈ S ∨ (5 : Fin 9) ∈ S)
    {e : Fin 9} (he : e ∈ S) (hbad : e = 1 ∨ e = 4 ∨ e = 7 ∨ e = 8) : False := by
  have ha : ∃ a ∈ S, a = 2 ∨ a = 6 := by
    rcases hC with h | h
    · exact ⟨2, h, Or.inl rfl⟩
    · exact ⟨6, h, Or.inr rfl⟩
  have hb : ∃ b ∈ S, b = 0 ∨ b = 3 ∨ b = 5 := by
    rcases hM with h | h | h
    · exact ⟨0, h, Or.inl rfl⟩
    · exact ⟨3, h, Or.inr (Or.inl rfl)⟩
    · exact ⟨5, h, Or.inr (Or.inr rfl)⟩
  rcases ha with ⟨a, haS, haV⟩
  rcases hb with ⟨b, hbS, hbV⟩
  have h3 : 3 ≤ S.card := card_ge_three_of_mem_ne he haS hbS
    (by rcases hbad with rfl | rfl | rfl | rfl <;> rcases haV with rfl | rfl <;> decide)
    (by rcases hbad with rfl | rfl | rfl | rfl <;> rcases hbV with rfl | rfl | rfl <;> decide)
    (by rcases haV with rfl | rfl <;> rcases hbV with rfl | rfl | rfl <;> decide)
  omega

/-- Perfect 2-wiretap secrecy of `noPseudoSepCode`: any 2 wiretapped edges are independent of
the message `M`. -/
theorem noPseudoSepCode_isPerfectlySecret : noPseudoSepCode.IsPerfectlySecret 2 := by
  refine noPseudoSepCode.isPerfectlySecret_of_uniform_randEquiv (fun _ ↦ rfl)
    fun S hS (m₁ m₂ : ZMod 2) ↦ ?_
  let δ : ZMod 2 := m₁ + m₂
  by_cases hC : (2 : Fin 9) ∉ S ∧ (6 : Fin 9) ∉ S
  · refine ⟨noPseudoRandShift δ 0 0, fun (r : ∀ v, noPseudoRand v) ↦ ?_⟩
    ext ⟨e, he⟩ j
    simp only [WiretapCode.subsetObsRV_apply]
    fin_cases e
    · change noPseudoSepCode.edgeSignal m₁ r 0 j =
          noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift δ 0 0 r) 0 j
      rw [noPseudoSepCode_edgeSignal_0, noPseudoSepCode_edgeSignal_0]
      exact zmod2_shift_left m₁ m₂ (r 0).1 (r 0).2
    · change noPseudoSepCode.edgeSignal m₁ r 1 j =
          noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift δ 0 0 r) 1 j
      rw [noPseudoSepCode_edgeSignal_1, noPseudoSepCode_edgeSignal_1]
      change (r 0).2 = (r 0).2 + 0; rw [add_zero]
    · exact absurd he hC.1
    · change noPseudoSepCode.edgeSignal m₁ r 3 j =
          noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift δ 0 0 r) 3 j
      rw [noPseudoSepCode_edgeSignal_3, noPseudoSepCode_edgeSignal_3]
      exact zmod2_shift_left m₁ m₂ (r 0).1 (r 0).2
    · change noPseudoSepCode.edgeSignal m₁ r 4 j =
          noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift δ 0 0 r) 4 j
      rw [noPseudoSepCode_edgeSignal_4, noPseudoSepCode_edgeSignal_4]
      change (r 3 : ZMod 2) = (r 3 : ZMod 2) + 0; rw [add_zero]
    · change noPseudoSepCode.edgeSignal m₁ r 5 j =
          noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift δ 0 0 r) 5 j
      rw [noPseudoSepCode_edgeSignal_5, noPseudoSepCode_edgeSignal_5]
      exact zmod2_shift_left m₁ m₂ (r 0).1 (r 3 : ZMod 2)
    · exact absurd he hC.2
    · change noPseudoSepCode.edgeSignal m₁ r 7 j =
          noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift δ 0 0 r) 7 j
      rw [noPseudoSepCode_edgeSignal_7, noPseudoSepCode_edgeSignal_7]
      change (r 3 : ZMod 2) = (r 3 : ZMod 2) + 0; rw [add_zero]
    · change noPseudoSepCode.edgeSignal m₁ r 8 j =
          noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift δ 0 0 r) 8 j
      rw [noPseudoSepCode_edgeSignal_8, noPseudoSepCode_edgeSignal_8]
      change (r 3 : ZMod 2) = (r 3 : ZMod 2) + 0; rw [add_zero]
  · by_cases hM : (0 : Fin 9) ∉ S ∧ (3 : Fin 9) ∉ S ∧ (5 : Fin 9) ∉ S
    · refine ⟨Equiv.refl _, fun (r : ∀ v, noPseudoRand v) ↦ ?_⟩
      ext ⟨e, he⟩ j
      simp only [WiretapCode.subsetObsRV_apply]
      fin_cases e
      · exact absurd he hM.1
      · change noPseudoSepCode.edgeSignal m₁ r 1 j =
            noPseudoSepCode.edgeSignal m₂ r 1 j
        rw [noPseudoSepCode_edgeSignal_1, noPseudoSepCode_edgeSignal_1]
      · change noPseudoSepCode.edgeSignal m₁ r 2 j =
            noPseudoSepCode.edgeSignal m₂ r 2 j
        rw [noPseudoSepCode_edgeSignal_2, noPseudoSepCode_edgeSignal_2]
      · exact absurd he hM.2.1
      · change noPseudoSepCode.edgeSignal m₁ r 4 j =
            noPseudoSepCode.edgeSignal m₂ r 4 j
        rw [noPseudoSepCode_edgeSignal_4, noPseudoSepCode_edgeSignal_4]
      · exact absurd he hM.2.2
      · change noPseudoSepCode.edgeSignal m₁ r 6 j =
            noPseudoSepCode.edgeSignal m₂ r 6 j
        rw [noPseudoSepCode_edgeSignal_6, noPseudoSepCode_edgeSignal_6]
      · change noPseudoSepCode.edgeSignal m₁ r 7 j =
            noPseudoSepCode.edgeSignal m₂ r 7 j
        rw [noPseudoSepCode_edgeSignal_7, noPseudoSepCode_edgeSignal_7]
      · change noPseudoSepCode.edgeSignal m₁ r 8 j =
            noPseudoSepCode.edgeSignal m₂ r 8 j
        rw [noPseudoSepCode_edgeSignal_8, noPseudoSepCode_edgeSignal_8]
    · have hC' : (2 : Fin 9) ∈ S ∨ (6 : Fin 9) ∈ S := by tauto
      have hM' : (0 : Fin 9) ∈ S ∨ (3 : Fin 9) ∈ S ∨ (5 : Fin 9) ∈ S := by tauto
      refine ⟨noPseudoRandShift 0 δ δ, fun (r : ∀ v, noPseudoRand v) ↦ ?_⟩
      ext ⟨e, he⟩ j
      simp only [WiretapCode.subsetObsRV_apply]
      fin_cases e
      · change noPseudoSepCode.edgeSignal m₁ r 0 j =
            noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift 0 δ δ r) 0 j
        rw [noPseudoSepCode_edgeSignal_0, noPseudoSepCode_edgeSignal_0]
        exact zmod2_shift_right m₁ m₂ (r 0).1 (r 0).2
      · exact False.elim (noPseudo_secret_subset_avoid hS hC' hM' he (Or.inl rfl))
      · change noPseudoSepCode.edgeSignal m₁ r 2 j =
            noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift 0 δ δ r) 2 j
        rw [noPseudoSepCode_edgeSignal_2, noPseudoSepCode_edgeSignal_2]
        change (r 0).1 = (r 0).1 + 0; rw [add_zero]
      · change noPseudoSepCode.edgeSignal m₁ r 3 j =
            noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift 0 δ δ r) 3 j
        rw [noPseudoSepCode_edgeSignal_3, noPseudoSepCode_edgeSignal_3]
        exact zmod2_shift_right m₁ m₂ (r 0).1 (r 0).2
      · exact False.elim (noPseudo_secret_subset_avoid hS hC' hM' he (Or.inr (Or.inl rfl)))
      · change noPseudoSepCode.edgeSignal m₁ r 5 j =
            noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift 0 δ δ r) 5 j
        rw [noPseudoSepCode_edgeSignal_5, noPseudoSepCode_edgeSignal_5]
        exact zmod2_shift_right m₁ m₂ (r 0).1 (r 3 : ZMod 2)
      · change noPseudoSepCode.edgeSignal m₁ r 6 j =
            noPseudoSepCode.edgeSignal m₂ (noPseudoRandShift 0 δ δ r) 6 j
        rw [noPseudoSepCode_edgeSignal_6, noPseudoSepCode_edgeSignal_6]
        change (r 0).1 = (r 0).1 + 0; rw [add_zero]
      · exact False.elim (noPseudo_secret_subset_avoid hS hC' hM' he
          (Or.inr (Or.inr (Or.inl rfl))))
      · exact False.elim (noPseudo_secret_subset_avoid hS hC' hM' he
          (Or.inr (Or.inr (Or.inr rfl))))

/-- Normalized transmission rate of `noPseudoSepCode` equals `1`. -/
theorem noPseudoSepCode_rate : noPseudoSepCode.rate = 1 :=
  rate_eq_one_of_zmod2 noPseudoSepCode (ZMod.card 2) rfl

/-- Formulation-2 capacity of `noPseudoSepNetwork` at `r = 2`: $C_2 = 0$. -/
theorem noPseudoSepNetwork_wiretapCapacity2 :
    noPseudoSepNetwork.wiretapCapacity2 2 = 0 := by
  rw [noPseudoSepNetwork.wiretapCapacity2_eq_mincut2_sub 2, noPseudoSepNetwork_mincut2]
  norm_num

/-- Formulation-1 capacity of `noPseudoSepNetwork` at `r = 2`: $C_1 = 1$. -/
theorem noPseudoSepNetwork_wiretapCapacity1 :
    noPseudoSepNetwork.wiretapCapacity1 2 = 1 := by
  refine le_antisymm ?_ ?_
  · have hle := noPseudoSepNetwork.wiretapCapacity1_le_mincutCross_sub 2
    rw [noPseudoSepNetwork_mincutCross] at hle
    simpa using hle
  · refine le_csSup (noPseudoSepNetwork.achievableRates1_bddAbove 2) ?_
    exact ⟨ZMod 2, inferInstance, by decide, 1, one_pos, noPseudoSepCode,
      noPseudoSepCode_isCorrect, noPseudoSepCode_isPerfectlySecret, noPseudoSepCode_rate⟩

/-! ## Section 3: Refutations of Corollary 1 (`\Label{Cor}`) and Directed-Cut `\Label{E9-2B}` -/

/-- Refutation of $C_2 = C_1$ whenever `N.pseudoSources = ∅` (Corollary 1 `\Label{Cor}`,
independent of the choice of minimum-cut definition): even for simple acyclic networks without
pseudo-source nodes and `r ≤ N.mincut2`, $C_2$ and $C_1$ can strictly differ. -/
theorem not_forall_wiretapCapacity2_eq_wiretapCapacity1_of_pseudoSources_empty :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (N : WiretapNetwork V E) (r : ℕ),
      Function.Injective (fun e ↦ (N.src e, N.dst e)) →
      N.pseudoSources = ∅ → r ≤ N.mincut2 →
      N.wiretapCapacity2 r = N.wiretapCapacity1 r := by
  intro hall
  have h := hall (Fin 6) (Fin 9) noPseudoSepNetwork 2 noPseudoSepNetwork_simple
    noPseudoSepNetwork_pseudoSources (by rw [noPseudoSepNetwork_mincut2])
  rw [noPseudoSepNetwork_wiretapCapacity2, noPseudoSepNetwork_wiretapCapacity1] at h
  norm_num at h

/-- Refutation of Corollary 1 (`\Label{Cor}`) with directed Formulation-1 cut `mincut1`. -/
theorem not_forall_wiretapCapacity_eq_mincut1_of_pseudoSources_empty :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (N : WiretapNetwork V E) (r : ℕ),
      Function.Injective (fun e ↦ (N.src e, N.dst e)) →
      N.pseudoSources = ∅ → r ≤ N.mincut1 →
      N.wiretapCapacity2 r = N.wiretapCapacity1 r ∧
        N.wiretapCapacity1 r = ((N.mincut1 - r : ℕ) : ℝ) := by
  intro hall
  have h := (hall (Fin 6) (Fin 9) noPseudoSepNetwork 2 noPseudoSepNetwork_simple
    noPseudoSepNetwork_pseudoSources (by rw [noPseudoSepNetwork_mincut1])).1
  rw [noPseudoSepNetwork_wiretapCapacity2, noPseudoSepNetwork_wiretapCapacity1] at h
  norm_num at h

/-- Refutation of Corollary 1 (`\Label{Cor}`) with bidirectional cut `mincutCross`. -/
theorem not_forall_wiretapCapacity_eq_mincutCross_of_pseudoSources_empty :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (N : WiretapNetwork V E) (r : ℕ),
      Function.Injective (fun e ↦ (N.src e, N.dst e)) →
      N.pseudoSources = ∅ → r ≤ N.mincut2 →
      N.wiretapCapacity2 r = N.wiretapCapacity1 r ∧
        N.wiretapCapacity1 r = ((N.mincutCross - r : ℕ) : ℝ) := by
  intro hall
  have h := (hall (Fin 6) (Fin 9) noPseudoSepNetwork 2 noPseudoSepNetwork_simple
    noPseudoSepNetwork_pseudoSources (by rw [noPseudoSepNetwork_mincut2])).1
  rw [noPseudoSepNetwork_wiretapCapacity2, noPseudoSepNetwork_wiretapCapacity1] at h
  norm_num at h

/-- Refutation of the directed-cut upper bound $C_1 \le \mathrm{mincut}_1 - r$ (`\Label{E9-2B}`),
contrasting with `WiretapNetwork.wiretapCapacity1_bounds` for `mincutCross`. -/
theorem not_forall_wiretapCapacity1_le_mincut1_sub :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (N : WiretapNetwork V E) (r : ℕ),
      Function.Injective (fun e ↦ (N.src e, N.dst e)) →
      N.pseudoSources = ∅ → r ≤ N.mincut1 →
      N.wiretapCapacity1 r ≤ ((N.mincut1 - r : ℕ) : ℝ) := by
  intro hall
  have h := hall (Fin 6) (Fin 9) noPseudoSepNetwork 2 noPseudoSepNetwork_simple
    noPseudoSepNetwork_pseudoSources (by rw [noPseudoSepNetwork_mincut1])
  rw [noPseudoSepNetwork_wiretapCapacity1, noPseudoSepNetwork_mincut1] at h
  norm_num at h

/-- Refutation of the standard directed $s$-$t$ cut upper bound
$C_1 \le \mathrm{mincut}_{\mathrm{dir}} - r$ (`\Label{E9-2B}`), contrasting with
`WiretapNetwork.wiretapCapacity1_bounds` for `mincutCross`. -/
theorem not_forall_wiretapCapacity1_le_mincutDirectedST_sub :
    ¬ ∀ (V E : Type) [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
      (N : WiretapNetwork V E) (r : ℕ),
      Function.Injective (fun e ↦ (N.src e, N.dst e)) →
      N.pseudoSources = ∅ → r ≤ N.mincutDirectedST →
      N.wiretapCapacity1 r ≤ ((N.mincutDirectedST - r : ℕ) : ℝ) := by
  intro hall
  have h := hall (Fin 6) (Fin 9) noPseudoSepNetwork 2 noPseudoSepNetwork_simple
    noPseudoSepNetwork_pseudoSources (by rw [noPseudoSepNetwork_mincutDirectedST])
  rw [noPseudoSepNetwork_wiretapCapacity1, noPseudoSepNetwork_mincutDirectedST] at h
  norm_num at h

/-- Unconditional standing-hypothesis non-vacuity witness: there exists a simple acyclic
wiretap network with no pseudo-source nodes (`N.pseudoSources = ∅`, `N.mincut2 = 2`) admitting a
correct, perfectly 2-wiretap-secret operational code of positive rate `1`. -/
theorem exists_nonvacuous_wiretapNetwork_and_code :
    ∃ (V E : Type) (_ : Fintype V) (_ : DecidableEq V) (_ : Fintype E) (_ : DecidableEq E)
      (N : WiretapNetwork V E) (C : WiretapCode N (ZMod 2) 1),
      Function.Injective (fun e ↦ (N.src e, N.dst e)) ∧
      N.pseudoSources = ∅ ∧ 2 ≤ N.mincut2 ∧
      C.IsCorrect ∧ C.IsPerfectlySecret 2 ∧ C.rate = 1 :=
  ⟨Fin 6, Fin 9, inferInstance, inferInstance, inferInstance, inferInstance,
    noPseudoSepNetwork, noPseudoSepCode, noPseudoSepNetwork_simple,
    noPseudoSepNetwork_pseudoSources, by rw [noPseudoSepNetwork_mincut2],
    noPseudoSepCode_isCorrect, noPseudoSepCode_isPerfectlySecret, noPseudoSepCode_rate⟩

end Papers.arxiv_2311_10297

end
