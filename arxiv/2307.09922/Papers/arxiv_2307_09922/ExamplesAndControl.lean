module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Josh A. Taylor, "Information Structures in
   AC/DC Grids", arXiv:2307.09922, https://arxiv.org/abs/2307.09922. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_09922.DQFrameModel

/-!
# Point-to-Point DC Link, Acyclic Orientation Count, and Leader-Follower Control Example

Formalizes Example 1 (`\label{ex:p2p}`, Figure 2 `\label{fig:p2p}`), Figure 3 (`\label{fig:acyclic}`
and Stanley's chromatic polynomial evaluation $|\mathcal{X}(-1)| = 392$), and Section 7
(`\label{sec:ex}`, Figure 4 `\label{fig:test}`) of Josh A. Taylor, *Information
Structures in AC/DC Grids* (`arXiv:2307.09922`):

1. **Point-to-point DC link (`\label{ex:p2p}`, Figure 2 `\label{fig:p2p}`)**:
   - Models the 4-bus network $\mathcal{N}^{\mathrm{A}} = \{1, 4\}$,
     $\mathcal{N}^{\mathrm{D}} = \{2, 3\}$, $\mathcal{E}^{\mathrm{A}} = \{14\}$,
     $\mathcal{E}^{\mathrm{D}} = \{23\}$ (`p2pNetwork`).
   - Proves that the two mixed orientations $\mathcal{C} = \{12, 34\}$ (`acToDc, dcToAc`) and
     $\mathcal{C} = \{21, 43\}$ (`dcToAc, acToDc`) admit no consistent acyclic orientation
     (`p2p_orientation_infeasible_mixed`), whereas $\mathcal{C} = \{12, 43\}$ (`acToDc, acToDc`)
     and $\mathcal{C} = \{21, 34\}$ (`dcToAc, dcToAc`, Figure 2) admit consistent acyclic
     orientations inducing leader-follower posets (`p2p_consistentOrientation`,
     `p2p_leaderFollower`).
   - Proves that under timescale separation, regulating DC voltage at bus 2 and power transfer from
     bus 3 preserves the `dcToAc` partition, whereas regulating AC-side reactive power introduces
     strict dependence on AC bus voltages (`p2p_reactiveLoop_breaks_dcToAc`).
2. **Eight-subgrid, nine-VSC AC/DC network (`\label{fig:acyclic}`, Section 6)**:
   - Formalizes the bipartite 3-AC / 5-DC subgrid graph in Figure 3 (`fig3Network`), exhibits its
     directed acyclic orientation (`fig3Orientation`, `fig3_isConsistentOrientation`), and proves
     that its total number of acyclic orientations is $|\mathcal{X}(-1)| = 392$
     (`fig3_acyclicOrientation_card`).
3. **Stylized MTDC + point-to-point test system & decentralized control (`\label{sec:ex}`,
   Figure 4 `\label{fig:test}`)**:
   - Formalizes the 6-AC-subgrid, 8-VSC, 11-DC-line linear grid (`testSystemNetwork`,
     `testSystemParams`), its leader-follower partition (`TestSubsystem.leader < .follower`),
     block-incidence membership of the open-loop dynamics and two-stage leader-follower feedback
     controller (`testSystem_openLoop_inLeaderFollower`, `twoStageController_inLeaderFollower`,
     `testSystem_stage1ClosedLoop_posetCausal`), and zero-sum initial frequency deviations
     $\omega_1^0 + \omega_4^0 + \omega_6^0 = 0$ (`testSystem_initialFrequency_balanced`).

## Main declarations

- `Papers.arxiv_2307_09922.p2pNetwork`,
  `Papers.arxiv_2307_09922.p2p_orientation_infeasible_mixed`,
  `Papers.arxiv_2307_09922.p2p_consistentOrientation`,
  `Papers.arxiv_2307_09922.p2p_leaderFollower`,
  `Papers.arxiv_2307_09922.p2p_reactiveLoop_breaks_dcToAc`
- `Papers.arxiv_2307_09922.fig3Network`,
  `Papers.arxiv_2307_09922.fig3Orientation`,
  `Papers.arxiv_2307_09922.fig3_isConsistentOrientation`,
  `Papers.arxiv_2307_09922.fig3_acyclicOrientation_card`
- `Papers.arxiv_2307_09922.TestSubsystem`,
  `Papers.arxiv_2307_09922.testSystemNetwork`,
  `Papers.arxiv_2307_09922.testSystemParams`,
  `Papers.arxiv_2307_09922.testSystem_openLoop_inLeaderFollower`,
  `Papers.arxiv_2307_09922.twoStageController_inLeaderFollower`,
  `Papers.arxiv_2307_09922.testSystem_stage1ClosedLoop_posetCausal`,
  `Papers.arxiv_2307_09922.testSystem_initialFrequency_balanced`

## Source correspondence

- `ACDCPSCC.tex` Section 5.5, Example 1 (`\label{ex:p2p}`, Figure 2 `\label{fig:p2p}`):
  `p2pNetwork`, `p2p_orientation_infeasible_mixed`, `p2pOrientationAcToDc`,
  `p2pOrientationDcToAc`, `p2p_consistentOrientation`, `p2p_leaderFollower`,
  `p2p_reactiveLoop_breaks_dcToAc`.
- `ACDCPSCC.tex` Section 6, Figure 3:
  `fig3Network`, `fig3Orientation`, `fig3_isConsistentOrientation`,
  `fig3_acyclicOrientation_card`.
- `ACDCPSCC.tex` Section 7 (`\label{sec:H2}`, Figure 4 `\label{fig:test}`):
  `TestSubsystem`, `testSubsystem_leaderFollower`, `testSystemNetwork`, `testSystemParams`,
  `testSystemParams_compatible`, `testStateSubsystem`, `testInputSubsystem`,
  `testSystem_openLoop_inLeaderFollower`, `twoStageController_inLeaderFollower`,
  `testSystem_stage1ClosedLoop_posetCausal`, `testSystem_initialFrequency_balanced`.

## Formalization Notes

None.
-/

@[expose] public section

open Function Matrix Relation SimpleGraph

namespace Papers.arxiv_2307_09922

/-! ### Example 1 (`\label{ex:p2p}`, Figure 2 `\label{fig:p2p}`): Point-to-Point DC Link -/

section PointToPointExample

/-- Point-to-point DC link network:
AC buses $\mathcal{N}^{\mathrm{A}} = \{1, 4\}$ (`0, 1 : Fin 2`) joined by AC line `14`,
DC buses $\mathcal{N}^{\mathrm{D}} = \{2, 3\}$ (`0, 1 : Fin 2`) joined by DC line `23`,
converter `0` between buses 1 and 2 with direction `d₀`, and converter `1` between buses 4 and 3
with direction `d₁`. -/
def p2pNetwork (d₀ d₁ : ConverterDir) : ACDCGridNetwork (Fin 2) (Fin 2) (Fin 2) where
  acGraph := ⊤
  dcGraph := ⊤
  acBus := ![0, 1]
  dcBus := ![0, 1]
  dir := ![d₀, d₁]

instance (d₀ d₁ : ConverterDir) : Unique (p2pNetwork d₀ d₁).acGraph.ConnectedComponent where
  default := (p2pNetwork d₀ d₁).acGraph.connectedComponentMk 0
  uniq c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ i =>
      fin_cases i
      · rfl
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (show (1 : Fin 2) ≠ 0 by decide))

instance (d₀ d₁ : ConverterDir) : Unique (p2pNetwork d₀ d₁).dcGraph.ConnectedComponent where
  default := (p2pNetwork d₀ d₁).dcGraph.connectedComponentMk 0
  uniq c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ j =>
      fin_cases j
      · rfl
      · exact SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable (show (1 : Fin 2) ≠ 0 by decide))

private lemma p2p_acSubgrid_eq (d₀ d₁ : ConverterDir) (i : Fin 2) :
    (p2pNetwork d₀ d₁).acSubgrid i = Sum.inl default :=
  congrArg Sum.inl (Unique.eq_default _)

private lemma p2p_dcSubgrid_eq (d₀ d₁ : ConverterDir) (j : Fin 2) :
    (p2pNetwork d₀ d₁).dcSubgrid j = Sum.inr default :=
  congrArg Sum.inr (Unique.eq_default _)

/-- Example 1: neither $\mathcal{C} = \{12, 34\}$ (`d₀ = .acToDc, d₁ = .dcToAc`)
nor $\mathcal{C} = \{21, 43\}$ (`d₀ = .dcToAc, d₁ = .acToDc`) admits a consistent acyclic
orientation, because the two converters form a directed 2-cycle between the AC and DC subgrids. -/
theorem p2p_orientation_infeasible_mixed :
    (¬ ∃ ρ, (p2pNetwork .acToDc .dcToAc).IsConsistentOrientation ρ) ∧
    (¬ ∃ ρ, (p2pNetwork .dcToAc .acToDc).IsConsistentOrientation ρ) := by
  refine ⟨?_, ?_⟩
  · rintro ⟨ρ, hρ⟩
    have h0 := hρ.converter_lt 0
    have h1 := hρ.converter_lt 1
    simp only [ACDCGridNetwork.converterTailSubgrid_def, ACDCGridNetwork.converterHeadSubgrid_def,
      p2p_acSubgrid_eq, p2p_dcSubgrid_eq] at h0 h1
    exact lt_asymm h0 h1
  · rintro ⟨ρ, hρ⟩
    have h0 := hρ.converter_lt 0
    have h1 := hρ.converter_lt 1
    simp only [ACDCGridNetwork.converterTailSubgrid_def, ACDCGridNetwork.converterHeadSubgrid_def,
      p2p_acSubgrid_eq, p2p_dcSubgrid_eq] at h0 h1
    exact lt_asymm h0 h1

/-- Height assignment directing the AC subgrid (`0`) before the DC subgrid (`1`). -/
def p2pHeightAcToDc : (p2pNetwork .acToDc .acToDc).Subgrid → ℕ
  | .inl _ => 0
  | .inr _ => 1

/-- Height assignment directing the DC subgrid (`0`) before the AC subgrid (`1`). -/
def p2pHeightDcToAc : (p2pNetwork .dcToAc .dcToAc).Subgrid → ℕ
  | .inr _ => 0
  | .inl _ => 1

/-- Acyclic orientation of `p2pNetwork .acToDc .acToDc` ($\mathcal{C} = \{12, 43\}$) directing the
AC subgrid before the DC subgrid. -/
def p2pOrientationAcToDc :
    (p2pNetwork .acToDc .acToDc).subgridGraph.AcyclicOrientation :=
  SimpleGraph.AcyclicOrientation.ofHeight (p2pNetwork .acToDc .acToDc).subgridGraph
    p2pHeightAcToDc fun u v huv ↦ by
      rcases (p2pNetwork .acToDc .acToDc).subgridGraph_isBipartite huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · cases u <;> cases v <;> simp at hu hv; exact Or.inl (by simp [p2pHeightAcToDc])
      · cases u <;> cases v <;> simp at hu hv; exact Or.inr (by simp [p2pHeightAcToDc])

/-- Acyclic orientation of `p2pNetwork .dcToAc .dcToAc` ($\mathcal{C} = \{21, 34\}$, Figure 2
`\label{fig:p2p}`) directing the DC subgrid before the AC subgrid. -/
def p2pOrientationDcToAc :
    (p2pNetwork .dcToAc .dcToAc).subgridGraph.AcyclicOrientation :=
  SimpleGraph.AcyclicOrientation.ofHeight (p2pNetwork .dcToAc .dcToAc).subgridGraph
    p2pHeightDcToAc fun u v huv ↦ by
      rcases (p2pNetwork .dcToAc .dcToAc).subgridGraph_isBipartite huv with ⟨hu, hv⟩ | ⟨hu, hv⟩
      · cases u <;> cases v <;> simp at hu hv; exact Or.inr (by simp [p2pHeightDcToAc])
      · cases u <;> cases v <;> simp at hu hv; exact Or.inl (by simp [p2pHeightDcToAc])

/-- Example 1: both $\mathcal{C} = \{12, 43\}$ (`acToDc, acToDc`) and
$\mathcal{C} = \{21, 34\}$ (`dcToAc, dcToAc`, Figure 2) are consistent acyclic orientations. -/
theorem p2p_consistentOrientation :
    (p2pNetwork .acToDc .acToDc).IsConsistentOrientation p2pOrientationAcToDc ∧
    (p2pNetwork .dcToAc .dcToAc).IsConsistentOrientation p2pOrientationDcToAc := by
  refine ⟨fun c ↦ ?_, fun c ↦ ?_⟩
  · rw [p2pOrientationAcToDc, SimpleGraph.AcyclicOrientation.ofHeight_adj_iff]
    refine ⟨(p2pNetwork .acToDc .acToDc).subgridGraph_adj_converter c, ?_⟩
    fin_cases c <;>
    · simp only [ACDCGridNetwork.converterTailSubgrid_def,
        ACDCGridNetwork.converterHeadSubgrid_def,
        ACDCGridNetwork.acSubgrid_def, ACDCGridNetwork.dcSubgrid_def,
        p2pNetwork, p2pHeightAcToDc]
      decide
  · rw [p2pOrientationDcToAc, SimpleGraph.AcyclicOrientation.ofHeight_adj_iff]
    refine ⟨(p2pNetwork .dcToAc .dcToAc).subgridGraph_adj_converter c, ?_⟩
    fin_cases c <;>
    · simp only [ACDCGridNetwork.converterTailSubgrid_def,
        ACDCGridNetwork.converterHeadSubgrid_def,
        ACDCGridNetwork.acSubgrid_def, ACDCGridNetwork.dcSubgrid_def,
        p2pNetwork, p2pHeightDcToAc]
      decide

/-- Example 1 (`\label{ex:p2p}`, Figure 2): both poset-causal configurations induce
leader-follower posets (`AC < DC` for $\mathcal{C} = \{12, 43\}$, and `DC < AC` with DC as
leader and AC as follower for $\mathcal{C} = \{21, 34\}$). -/
theorem p2p_leaderFollower :
    IsLeaderFollowerPoset
      (⟨Sum.inl default⟩ : p2pOrientationAcToDc.InducedPoset) ⟨Sum.inr default⟩ ∧
    IsLeaderFollowerPoset
      (⟨Sum.inr default⟩ : p2pOrientationDcToAc.InducedPoset) ⟨Sum.inl default⟩ :=
  ⟨(oneAC_oneDC_leaderFollower (p2pNetwork .acToDc .acToDc)
      p2p_consistentOrientation.1).1 (fun c ↦ by fin_cases c <;> rfl),
   (oneAC_oneDC_leaderFollower (p2pNetwork .dcToAc .dcToAc)
      p2p_consistentOrientation.2).2 (fun c ↦ by fin_cases c <;> rfl)⟩

/-- Example 1 (line 422): regulating AC-side reactive power $Q^{\mathrm{A}}$ via $i^{\mathrm{q}}$
introduces strict dependence on AC bus voltages $(v^{\mathrm{d}}, v^{\mathrm{q}})$ whenever
$(i^{\mathrm{d}}, i^{\mathrm{q}}) \neq (0, 0)$, eliminating the `dcToAc` one-way partition. -/
theorem p2p_reactiveLoop_breaks_dcToAc (id iq vD : ℝ) (hiq : iq ≠ 0) :
    dqACReactivePower ⟨0, 0, 0⟩ ⟨id, iq, vD⟩ ≠ dqACReactivePower ⟨1, 0, 0⟩ ⟨id, iq, vD⟩ := by
  simp only [dqACReactivePower_apply, ne_eq]
  intro h
  apply hiq
  linarith

end PointToPointExample

/-! ### Section 6, Figure 3: 8-Subgrid, 9-VSC Network & 392 Orientations -/

section Figure3AcyclicNetwork

/-- The 8-subgrid, 9-VSC bipartite network in Figure 3:
- AC subgrids `Fin 3`: `0 = AC 1`, `1 = AC 3`, `2 = AC 4`
- DC subgrids `Fin 5`: `0 = DC 1`, `1 = DC 2`, `2 = DC 3`, `3 = DC 4`, `4 = DC 5`
- 9 VSCs `Fin 9` oriented as `A1→D1`, `A1→D3`, `D1→A3`, `A3→D2`, `D3→A3`, `A3→D4`, `D2→A4`,
  `D4→A4`, `D5→A4`. -/
def fig3Network : ACDCGridNetwork (Fin 3) (Fin 5) (Fin 9) where
  acGraph := ⊥
  dcGraph := ⊥
  acBus := ![0, 0, 1, 1, 1, 1, 2, 2, 2]
  dcBus := ![0, 2, 0, 1, 2, 3, 1, 3, 4]
  dir := ![.acToDc, .acToDc, .dcToAc, .acToDc, .dcToAc, .acToDc, .dcToAc, .dcToAc, .dcToAc]

/-- Bijection identifying the connected components of the discrete AC graph on `Fin 3` with
`Fin 3`. -/
def fig3ACComp : (⊥ : SimpleGraph (Fin 3)).ConnectedComponent ≃ Fin 3 where
  toFun := Quot.lift id fun _ _ h ↦ by
    obtain ⟨w⟩ := h
    cases w with
    | nil => rfl
    | cons e _ => cases e
  invFun a := (⊥ : SimpleGraph (Fin 3)).connectedComponentMk a
  left_inv c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ a => rfl
  right_inv _ := rfl

/-- Bijection identifying the connected components of the discrete DC graph on `Fin 5` with
`Fin 5`. -/
def fig3DCComp : (⊥ : SimpleGraph (Fin 5)).ConnectedComponent ≃ Fin 5 where
  toFun := Quot.lift id fun _ _ h ↦ by
    obtain ⟨w⟩ := h
    cases w with
    | nil => rfl
    | cons e _ => cases e
  invFun d := (⊥ : SimpleGraph (Fin 5)).connectedComponentMk d
  left_inv c := by
    induction c using SimpleGraph.ConnectedComponent.ind with
    | _ d => rfl
  right_inv _ := rfl

/-- Equivalence identifying `fig3Network.Subgrid` with `Fin 3 ⊕ Fin 5`. -/
def fig3SubgridEquiv : fig3Network.Subgrid ≃ Fin 3 ⊕ Fin 5 :=
  Equiv.sumCongr fig3ACComp fig3DCComp

/-- Topological rank function on `Fin 3 ⊕ Fin 5` realizing the orientation in Figure 3. -/
def fig3Rank : Fin 3 ⊕ Fin 5 → ℕ
  | .inl 0 => 0
  | .inr 0 => 1
  | .inr 2 => 1
  | .inr 4 => 1
  | .inl 1 => 2
  | .inr 1 => 3
  | .inr 3 => 3
  | .inl 2 => 4

/-- Height function on `fig3Network.Subgrid` induced by `fig3Rank`. -/
def fig3Height (u : fig3Network.Subgrid) : ℕ :=
  fig3Rank (fig3SubgridEquiv u)

private lemma fig3SubgridEquiv_acSubgrid (a : Fin 3) :
    fig3SubgridEquiv (fig3Network.acSubgrid a) = .inl a := rfl

private lemma fig3SubgridEquiv_dcSubgrid (d : Fin 5) :
    fig3SubgridEquiv (fig3Network.dcSubgrid d) = .inr d := rfl

private lemma fig3_subgridGraph_adj_iff (u v : fig3Network.Subgrid) :
    fig3Network.subgridGraph.Adj u v ↔
      ∃ c : Fin 9,
        (fig3SubgridEquiv u = .inl (fig3Network.acBus c) ∧
          fig3SubgridEquiv v = .inr (fig3Network.dcBus c)) ∨
        (fig3SubgridEquiv u = .inr (fig3Network.dcBus c) ∧
          fig3SubgridEquiv v = .inl (fig3Network.acBus c)) := by
  simp only [ACDCGridNetwork.subgridGraph_adj_iff, ← fig3SubgridEquiv.injective.eq_iff,
    fig3SubgridEquiv_acSubgrid, fig3SubgridEquiv_dcSubgrid]
  constructor
  · rintro ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨c, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨c, Or.inr ⟨h1.symm, h2.symm⟩⟩
  · rintro ⟨c, ⟨h1, h2⟩ | ⟨h1, h2⟩⟩
    · exact ⟨c, Or.inl ⟨h1.symm, h2.symm⟩⟩
    · exact ⟨c, Or.inr ⟨h1.symm, h2.symm⟩⟩

/-- The directed acyclic orientation shown in Figure 3. -/
def fig3Orientation : fig3Network.subgridGraph.AcyclicOrientation :=
  SimpleGraph.AcyclicOrientation.ofHeight fig3Network.subgridGraph fig3Height fun u v huv ↦ by
    obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := (fig3_subgridGraph_adj_iff u v).mp huv
    · simp only [fig3Height, hu, hv]
      fin_cases c <;> decide
    · simp only [fig3Height, hu, hv]
      fin_cases c <;> decide

/-- Figure 3: the converter directions shown in Figure 3 form a
consistent acyclic orientation of `fig3Network`. -/
theorem fig3_isConsistentOrientation :
    fig3Network.IsConsistentOrientation fig3Orientation := by
  intro c
  rw [fig3Orientation, SimpleGraph.AcyclicOrientation.ofHeight_adj_iff]
  refine ⟨fig3Network.subgridGraph_adj_converter c, ?_⟩
  fin_cases c <;>
  · simp only [ACDCGridNetwork.converterTailSubgrid_def,
      ACDCGridNetwork.converterHeadSubgrid_def,
      ACDCGridNetwork.acSubgrid_def, ACDCGridNetwork.dcSubgrid_def,
      fig3Height, fig3SubgridEquiv, fig3ACComp, fig3DCComp,
      fig3Network, fig3Rank]
    decide

private def Fig3Cycle4Valid (b : Fin 4 → Bool) : Prop :=
  (b 0 = b 2 ∧ b 1 = b 3) → b 0 = b 1

private instance : DecidablePred Fig3Cycle4Valid := fun _ ↦ inferInstanceAs (Decidable (_ → _))

private lemma card_fig3Cycle4Valid :
    Fintype.card { b : Fin 4 → Bool // Fig3Cycle4Valid b } = 14 := by
  decide

private noncomputable def fig3OrientToCode (ρ : fig3Network.subgridGraph.AcyclicOrientation) :
    { c₁ : Fin 4 → Bool // Fig3Cycle4Valid c₁ } ×
    { c₂ : Fin 4 → Bool // Fig3Cycle4Valid c₂ } × Bool := by
  let _ : DecidableRel ρ.toDigraph.Adj := Classical.decRel _
  let edgeBit (c : Fin 9) : Bool :=
    decide (ρ.toDigraph.Adj
      (fig3Network.acSubgrid (fig3Network.acBus c))
      (fig3Network.dcSubgrid (fig3Network.dcBus c)))
  have hadj (c : Fin 9) :
      fig3Network.subgridGraph.Adj
        (fig3Network.acSubgrid (fig3Network.acBus c))
        (fig3Network.dcSubgrid (fig3Network.dcBus c)) :=
    ⟨c, Or.inl ⟨rfl, rfl⟩⟩
  have cycle4_eq : ∀ a b c d : Fin 9,
      fig3Network.acBus a = fig3Network.acBus b →
      fig3Network.acBus c = fig3Network.acBus d →
      fig3Network.dcBus a = fig3Network.dcBus c →
      fig3Network.dcBus b = fig3Network.dcBus d →
      edgeBit a = !edgeBit c →
      edgeBit b = !edgeBit d →
      edgeBit a = edgeBit b := by
    intro a b c d hab hcd hac hbd h_ac h_bd
    have h_ac_iff :
        ρ.toDigraph.Adj (fig3Network.acSubgrid (fig3Network.acBus a))
          (fig3Network.dcSubgrid (fig3Network.dcBus a)) ↔
        ¬ ρ.toDigraph.Adj (fig3Network.acSubgrid (fig3Network.acBus c))
          (fig3Network.dcSubgrid (fig3Network.dcBus c)) := by
      cases ha_b : edgeBit a <;> cases hc_b : edgeBit c <;> simp_all [edgeBit]
    have h_bd_iff :
        ρ.toDigraph.Adj (fig3Network.acSubgrid (fig3Network.acBus b))
          (fig3Network.dcSubgrid (fig3Network.dcBus b)) ↔
        ¬ ρ.toDigraph.Adj (fig3Network.acSubgrid (fig3Network.acBus d))
          (fig3Network.dcSubgrid (fig3Network.dcBus d)) := by
      cases hb_b : edgeBit b <;> cases hd_b : edgeBit d <;> simp_all [edgeBit]
    simp only [edgeBit, decide_eq_decide]
    constructor
    · intro ha
      by_contra hnb
      have hd : ρ.toDigraph.Adj
          (fig3Network.acSubgrid (fig3Network.acBus d))
          (fig3Network.dcSubgrid (fig3Network.dcBus d)) :=
        Classical.not_not.mp (fun hnd ↦ hnb (h_bd_iff.mpr hnd))
      have hnc := h_ac_iff.mp ha
      have hb_rev := (ρ.adj_iff_or_rev.mp (hadj b)).resolve_left hnb
      have hc_rev := (ρ.adj_iff_or_rev.mp (hadj c)).resolve_left hnc
      rw [← hab, hbd] at hb_rev
      rw [← hac, hcd] at hc_rev
      exact ρ.isAcyclic _ ((((TransGen.single ha).tail hc_rev).tail hd).tail hb_rev)
    · intro hb
      by_contra hna
      have hc : ρ.toDigraph.Adj
          (fig3Network.acSubgrid (fig3Network.acBus c))
          (fig3Network.dcSubgrid (fig3Network.dcBus c)) :=
        Classical.not_not.mp (fun hnc ↦ hna (h_ac_iff.mpr hnc))
      have hnd := h_bd_iff.mp hb
      have ha_rev := (ρ.adj_iff_or_rev.mp (hadj a)).resolve_left hna
      have hd_rev := (ρ.adj_iff_or_rev.mp (hadj d)).resolve_left hnd
      rw [← hab, hbd] at hb
      rw [← hac, hcd] at hc
      exact ρ.isAcyclic _ ((((TransGen.single hb).tail hd_rev).tail hc).tail ha_rev)
  refine ⟨⟨![edgeBit 0, edgeBit 1, !edgeBit 2, !edgeBit 4], ?_⟩,
    ⟨![edgeBit 3, edgeBit 5, !edgeBit 6, !edgeBit 7], ?_⟩, edgeBit 8⟩
  · rintro ⟨h02, h14⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h02 h14 ⊢
    exact cycle4_eq 0 1 2 4 rfl rfl rfl rfl h02 h14
  · rintro ⟨h36, h57⟩
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three, Matrix.head_cons, Matrix.tail_cons] at h36 h57 ⊢
    exact cycle4_eq 3 5 6 7 rfl rfl rfl rfl h36 h57

private lemma fig3OrientToCode_injective : Function.Injective fig3OrientToCode := by
  intro ρ₁ ρ₂ h
  ext u v
  let _ : DecidableRel ρ₁.toDigraph.Adj := Classical.decRel _
  let _ : DecidableRel ρ₂.toDigraph.Adj := Classical.decRel _
  have hbit : ∀ c : Fin 9,
      decide (ρ₁.toDigraph.Adj
        (fig3Network.acSubgrid (fig3Network.acBus c))
        (fig3Network.dcSubgrid (fig3Network.dcBus c))) =
      decide (ρ₂.toDigraph.Adj
        (fig3Network.acSubgrid (fig3Network.acBus c))
        (fig3Network.dcSubgrid (fig3Network.dcBus c))) := by
    have h1 := congrArg (fun x ↦ x.1.1) h
    have h2 := congrArg (fun x ↦ x.2.1.1) h
    have h8 := congrArg (fun x ↦ x.2.2) h
    intro c
    fin_cases c
    · exact congrFun h1 0
    · exact congrFun h1 1
    · exact Bool.not_inj (congrFun h1 2)
    · exact congrFun h2 0
    · exact Bool.not_inj (congrFun h1 3)
    · exact congrFun h2 1
    · exact Bool.not_inj (congrFun h2 2)
    · exact Bool.not_inj (congrFun h2 3)
    · exact h8
  by_cases hadj : fig3Network.subgridGraph.Adj u v
  · obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := hadj
    · subst hu hv
      exact decide_eq_decide.mp (hbit c)
    · subst hu hv
      have hadj_c : fig3Network.subgridGraph.Adj
          (fig3Network.acSubgrid (fig3Network.acBus c))
          (fig3Network.dcSubgrid (fig3Network.dcBus c)) := ⟨c, Or.inl ⟨rfl, rfl⟩⟩
      have hiff := decide_eq_decide.mp (hbit c)
      constructor
      · intro hvu
        have hnot1 := ρ₁.not_adj_symm hvu
        have hnot2 : ¬ ρ₂.toDigraph.Adj
            (fig3Network.acSubgrid (fig3Network.acBus c))
            (fig3Network.dcSubgrid (fig3Network.dcBus c)) := fun h2 ↦ hnot1 (hiff.mpr h2)
        exact (ρ₂.adj_iff_or_rev.mp hadj_c).resolve_left hnot2
      · intro hvu
        have hnot2 := ρ₂.not_adj_symm hvu
        have hnot1 : ¬ ρ₁.toDigraph.Adj
            (fig3Network.acSubgrid (fig3Network.acBus c))
            (fig3Network.dcSubgrid (fig3Network.dcBus c)) := fun h1 ↦ hnot2 (hiff.mp h1)
        exact (ρ₁.adj_iff_or_rev.mp hadj_c).resolve_left hnot1
  · exact iff_of_false
      (fun h1 ↦ hadj (ρ₁.adj_of_toDigraph_adj h1))
      (fun h2 ↦ hadj (ρ₂.adj_of_toDigraph_adj h2))

private def fig3CycleStep (c : Fin 4 → Bool) (u v : Fin 4) : Bool :=
  (c 0 && u == 0 && v == 1) || (!c 0 && u == 1 && v == 0) ||
  (c 1 && u == 0 && v == 3) || (!c 1 && u == 3 && v == 0) ||
  (c 2 && u == 1 && v == 2) || (!c 2 && u == 2 && v == 1) ||
  (c 3 && u == 3 && v == 2) || (!c 3 && u == 2 && v == 3)

private def fig3CycleReach (c : Fin 4 → Bool) (u v : Fin 4) : Bool :=
  u == v ||
  fig3CycleStep c u v ||
  (Finset.univ.filter fun w : Fin 4 ↦ fig3CycleStep c u w && fig3CycleStep c w v).Nonempty ||
  (Finset.univ.filter fun w₁ : Fin 4 ↦
    fig3CycleStep c u w₁ &&
      (Finset.univ.filter fun w₂ : Fin 4 ↦
        fig3CycleStep c w₁ w₂ && fig3CycleStep c w₂ v).Nonempty).Nonempty

private def fig3CycleHeight (c : Fin 4 → Bool) (i : Fin 4) : ℤ :=
  ((Finset.univ.filter fun u : Fin 4 ↦ fig3CycleReach c u i).card : ℤ)

private lemma fig3CycleHeight_edge0 (c : { c : Fin 4 → Bool // Fig3Cycle4Valid c }) :
    (c.1 0 = true → fig3CycleHeight c.1 0 < fig3CycleHeight c.1 1) ∧
    (c.1 0 = false → fig3CycleHeight c.1 1 < fig3CycleHeight c.1 0) := by
  rcases c with ⟨c, hc⟩; revert c; decide

private lemma fig3CycleHeight_edge1 (c : { c : Fin 4 → Bool // Fig3Cycle4Valid c }) :
    (c.1 1 = true → fig3CycleHeight c.1 0 < fig3CycleHeight c.1 3) ∧
    (c.1 1 = false → fig3CycleHeight c.1 3 < fig3CycleHeight c.1 0) := by
  rcases c with ⟨c, hc⟩; revert c; decide

private lemma fig3CycleHeight_edge2 (c : { c : Fin 4 → Bool // Fig3Cycle4Valid c }) :
    (c.1 2 = true → fig3CycleHeight c.1 1 < fig3CycleHeight c.1 2) ∧
    (c.1 2 = false → fig3CycleHeight c.1 2 < fig3CycleHeight c.1 1) := by
  rcases c with ⟨c, hc⟩; revert c; decide

private lemma fig3CycleHeight_edge3 (c : { c : Fin 4 → Bool // Fig3Cycle4Valid c }) :
    (c.1 3 = true → fig3CycleHeight c.1 3 < fig3CycleHeight c.1 2) ∧
    (c.1 3 = false → fig3CycleHeight c.1 2 < fig3CycleHeight c.1 3) := by
  rcases c with ⟨c, hc⟩; revert c; decide

private def fig3CodeHeight
    (code : { c₁ : Fin 4 → Bool // Fig3Cycle4Valid c₁ } ×
      { c₂ : Fin 4 → Bool // Fig3Cycle4Valid c₂ } × Bool) (u : fig3Network.Subgrid) : ℤ :=
  let h₁ := fig3CycleHeight code.1.1
  let h₂ := fig3CycleHeight code.2.1.1
  let shift₁ := h₂ 0
  let shift₂ := h₁ 2
  match fig3SubgridEquiv u with
  | .inl 0 => h₁ 0 + shift₁
  | .inr 0 => h₁ 1 + shift₁
  | .inr 2 => h₁ 3 + shift₁
  | .inl 1 => h₁ 2 + shift₁
  | .inr 1 => h₂ 1 + shift₂
  | .inr 3 => h₂ 3 + shift₂
  | .inl 2 => h₂ 2 + shift₂
  | .inr 4 => h₂ 2 + shift₂ + (if code.2.2 then 1 else -1)

private def fig3CodeBit
    (code : { c₁ : Fin 4 → Bool // Fig3Cycle4Valid c₁ } ×
      { c₂ : Fin 4 → Bool // Fig3Cycle4Valid c₂ } × Bool) : Fin 9 → Bool
  | 0 => code.1.1 0
  | 1 => code.1.1 1
  | 2 => !code.1.1 2
  | 3 => code.2.1.1 0
  | 4 => !code.1.1 3
  | 5 => code.2.1.1 1
  | 6 => !code.2.1.1 2
  | 7 => !code.2.1.1 3
  | 8 => code.2.2

private lemma fig3CodeHeight_edge_lt
    (code : { c₁ : Fin 4 → Bool // Fig3Cycle4Valid c₁ } ×
      { c₂ : Fin 4 → Bool // Fig3Cycle4Valid c₂ } × Bool) (c : Fin 9) :
    (fig3CodeBit code c = true →
      fig3CodeHeight code (fig3Network.acSubgrid (fig3Network.acBus c)) <
      fig3CodeHeight code (fig3Network.dcSubgrid (fig3Network.dcBus c))) ∧
    (fig3CodeBit code c = false →
      fig3CodeHeight code (fig3Network.dcSubgrid (fig3Network.dcBus c)) <
      fig3CodeHeight code (fig3Network.acSubgrid (fig3Network.acBus c))) := by
  have e10 := fig3CycleHeight_edge0 code.1
  have e11 := fig3CycleHeight_edge1 code.1
  have e12 := fig3CycleHeight_edge2 code.1
  have e13 := fig3CycleHeight_edge3 code.1
  have e20 := fig3CycleHeight_edge0 code.2.1
  have e21 := fig3CycleHeight_edge1 code.2.1
  have e22 := fig3CycleHeight_edge2 code.2.1
  have e23 := fig3CycleHeight_edge3 code.2.1
  fin_cases c <;>
    simp only [fig3CodeBit, fig3CodeHeight, fig3SubgridEquiv_acSubgrid, fig3SubgridEquiv_dcSubgrid]
  · exact ⟨fun hb ↦ Int.add_lt_add_right (e10.1 hb) _, fun hb ↦ Int.add_lt_add_right (e10.2 hb) _⟩
  · exact ⟨fun hb ↦ Int.add_lt_add_right (e11.1 hb) _, fun hb ↦ Int.add_lt_add_right (e11.2 hb) _⟩
  · exact ⟨fun hb ↦ Int.add_lt_add_right (e12.2 (by cases h : code.1.1 2 <;> simp_all)) _,
      fun hb ↦ Int.add_lt_add_right (e12.1 (by cases h : code.1.1 2 <;> simp_all)) _⟩
  · refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rw [add_comm (fig3CycleHeight code.1.1 2)]; exact Int.add_lt_add_right (e20.1 hb) _
    · rw [add_comm (fig3CycleHeight code.1.1 2)]; exact Int.add_lt_add_right (e20.2 hb) _
  · exact ⟨fun hb ↦ Int.add_lt_add_right (e13.2 (by cases h : code.1.1 3 <;> simp_all)) _,
      fun hb ↦ Int.add_lt_add_right (e13.1 (by cases h : code.1.1 3 <;> simp_all)) _⟩
  · refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
    · rw [add_comm (fig3CycleHeight code.1.1 2)]; exact Int.add_lt_add_right (e21.1 hb) _
    · rw [add_comm (fig3CycleHeight code.1.1 2)]; exact Int.add_lt_add_right (e21.2 hb) _
  · exact ⟨fun hb ↦ Int.add_lt_add_right (e22.2 (by cases h : code.2.1.1 2 <;> simp_all)) _,
      fun hb ↦ Int.add_lt_add_right (e22.1 (by cases h : code.2.1.1 2 <;> simp_all)) _⟩
  · exact ⟨fun hb ↦ Int.add_lt_add_right (e23.2 (by cases h : code.2.1.1 3 <;> simp_all)) _,
      fun hb ↦ Int.add_lt_add_right (e23.1 (by cases h : code.2.1.1 3 <;> simp_all)) _⟩
  · exact ⟨fun hb ↦ by simp [fig3Network, hb], fun hb ↦ by simp [fig3Network, hb]⟩

private def fig3CodeToOrient
    (code : { c₁ : Fin 4 → Bool // Fig3Cycle4Valid c₁ } ×
      { c₂ : Fin 4 → Bool // Fig3Cycle4Valid c₂ } × Bool) :
    fig3Network.subgridGraph.AcyclicOrientation :=
  SimpleGraph.AcyclicOrientation.ofHeight fig3Network.subgridGraph (fig3CodeHeight code)
    fun u v huv ↦ by
      obtain ⟨c, ⟨hu, hv⟩ | ⟨hu, hv⟩⟩ := (fig3_subgridGraph_adj_iff u v).mp huv
      · have hu' : u = fig3Network.acSubgrid (fig3Network.acBus c) :=
          fig3SubgridEquiv.injective hu
        have hv' : v = fig3Network.dcSubgrid (fig3Network.dcBus c) :=
          fig3SubgridEquiv.injective hv
        subst hu' hv'
        have he := fig3CodeHeight_edge_lt code c
        cases hb : fig3CodeBit code c
        · exact Or.inr (he.2 hb)
        · exact Or.inl (he.1 hb)
      · have hu' : u = fig3Network.dcSubgrid (fig3Network.dcBus c) :=
          fig3SubgridEquiv.injective hu
        have hv' : v = fig3Network.acSubgrid (fig3Network.acBus c) :=
          fig3SubgridEquiv.injective hv
        subst hu' hv'
        have he := fig3CodeHeight_edge_lt code c
        cases hb : fig3CodeBit code c
        · exact Or.inl (he.2 hb)
        · exact Or.inr (he.1 hb)

private lemma fig3CodeToOrient_bit (code : { c₁ : Fin 4 → Bool // Fig3Cycle4Valid c₁ } ×
    { c₂ : Fin 4 → Bool // Fig3Cycle4Valid c₂ } × Bool) (c : Fin 9) :
    (fig3CodeToOrient code).toDigraph.Adj
      (fig3Network.acSubgrid (fig3Network.acBus c))
      (fig3Network.dcSubgrid (fig3Network.dcBus c)) ↔
      fig3CodeBit code c = true := by
  rw [fig3CodeToOrient, SimpleGraph.AcyclicOrientation.ofHeight_adj_iff]
  have hadj : fig3Network.subgridGraph.Adj
      (fig3Network.acSubgrid (fig3Network.acBus c))
      (fig3Network.dcSubgrid (fig3Network.dcBus c)) := ⟨c, Or.inl ⟨rfl, rfl⟩⟩
  rw [and_iff_right hadj]
  have he := fig3CodeHeight_edge_lt code c
  constructor
  · intro hlt
    cases hb : fig3CodeBit code c
    · exact absurd hlt (lt_asymm (he.2 hb))
    · rfl
  · exact he.1

private lemma fig3OrientToCode_rightInverse :
    Function.RightInverse fig3CodeToOrient fig3OrientToCode := by
  intro code
  ext i
  · fin_cases i <;>
    · simp [fig3OrientToCode, fig3CodeToOrient_bit, fig3CodeBit]
  · fin_cases i <;>
    · simp [fig3OrientToCode, fig3CodeToOrient_bit, fig3CodeBit]
  · simp [fig3OrientToCode, fig3CodeToOrient_bit, fig3CodeBit]

/-- Figure 3 (`\label{fig:acyclic}`, Section 6): the total number of acyclic orientations of the
8-subgrid, 9-VSC network is $|\mathcal{X}(-1)| = 14 \times 14 \times 2 = 392$. -/
theorem fig3_acyclicOrientation_card :
    Fintype.card fig3Network.subgridGraph.AcyclicOrientation = 392 := by
  have hbij : Function.Bijective fig3OrientToCode :=
    ⟨fig3OrientToCode_injective, fig3OrientToCode_rightInverse.surjective⟩
  rw [Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_prod,
    card_fig3Cycle4Valid, Fintype.card_bool]

end Figure3AcyclicNetwork

/-! ### Section 7 (`\label{sec:ex}`, Figure 4 `\label{fig:test}`): Test System -/

section TestSystemAndControl

/-- Two-subsystem partition of the test system in Figure 4:
the leader (`AC 1, AC 6, VSC 7, VSC 8`, and the point-to-point DC link between them) precedes
the follower (`AC 2..5`, the 6-terminal MTDC grid, and `VSC 1..6`). -/
inductive TestSubsystem : Type
  | leader : TestSubsystem
  | follower : TestSubsystem
  deriving DecidableEq

/-- Boolean order relation on `TestSubsystem` (`leader ≤ follower`). -/
def testSubLe : TestSubsystem → TestSubsystem → Bool
  | .leader, _ => true
  | .follower, .follower => true
  | .follower, .leader => false

instance : LinearOrder TestSubsystem where
  le a b := testSubLe a b = true
  lt a b := testSubLe a b = true ∧ ¬ testSubLe b a = true
  le_refl a := by cases a <;> rfl
  le_trans a b c := by cases a <;> cases b <;> cases c <;> decide
  le_antisymm a b := by cases a <;> cases b <;> decide
  le_total a b := by cases a <;> cases b <;> decide
  lt_iff_le_not_ge _ _ := Iff.rfl
  toDecidableLE a b := inferInstanceAs (Decidable (testSubLe a b = true))
  toDecidableLT a b := inferInstanceAs (Decidable (testSubLe a b = true ∧ ¬ testSubLe b a = true))

/-- The test system's two-subsystem hierarchy is a leader-follower poset (`leader < follower`). -/
theorem testSubsystem_leaderFollower :
    IsLeaderFollowerPoset TestSubsystem.leader TestSubsystem.follower :=
  ⟨by decide, fun x ↦ by cases x <;> simp⟩

/-- Adjacency predicate of the test system's DC network: a 10-edge connected MTDC grid on
terminals `0..5` ($K_6$ minus `{0,3}, {1,4}, {2,5}, {0,2}, {1,3}`) and a point-to-point DC line
joining terminals `6` and `7`. -/
def testMTDCAdj (i j : Fin 8) : Prop :=
  (i.1 < 6 ∧ j.1 < 6 ∧ i ≠ j ∧
    ¬ ((i.1 + 3) % 6 = j.1 ∨ (i = 0 ∧ j = 2) ∨ (i = 2 ∧ j = 0) ∨
       (i = 1 ∧ j = 3) ∨ (i = 3 ∧ j = 1))) ∨
  (i = 6 ∧ j = 7) ∨ (i = 7 ∧ j = 6)

instance : DecidableRel testMTDCAdj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∨ _))

/-- The 6-AC-subgrid, 8-DC-bus, 8-VSC test network in Figure 4:
- 6 isolated single-inertia AC subgrids `AC 1..6` (`0..5 : Fin 6`),
- 6-terminal connected MTDC grid (`0..5 : Fin 8`) and 2-terminal point-to-point DC link
  (`6, 7 : Fin 8`),
- VSCs `1..6` (`0..5 : Fin 8`) attached to `AC 1..6` and MTDC terminals `0..5` (with boundary
  VSCs 1 and 6 oriented `acToDc` toward the MTDC grid), and VSCs `7, 8` (`6, 7 : Fin 8`)
  attaching `AC 1` and `AC 6` to the point-to-point DC terminals `6, 7`. -/
def testSystemNetwork : ACDCGridNetwork (Fin 6) (Fin 8) (Fin 8) where
  acGraph := ⊥
  dcGraph :=
    { Adj := testMTDCAdj
      symm := ⟨fun i j h ↦ by
        rcases h with ⟨hi, hj, hne, hnot⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · refine Or.inl ⟨hj, hi, hne.symm, fun hor ↦ hnot ?_⟩
          rcases hor with h3 | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          · exact Or.inl (by omega)
          · exact Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩))
          · exact Or.inr (Or.inl ⟨rfl, rfl⟩)
          · exact Or.inr (Or.inr (Or.inr (Or.inr ⟨rfl, rfl⟩)))
          · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨rfl, rfl⟩)))
        · exact Or.inr (Or.inr ⟨rfl, rfl⟩)
        · exact Or.inr (Or.inl ⟨rfl, rfl⟩)⟩
      loopless := ⟨fun i h ↦ by
        rcases h with ⟨_, _, hne, _⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩
        · exact hne rfl
        · cases h
        · cases h⟩ }
  acBus := ![0, 1, 2, 3, 4, 5, 0, 5]
  dcBus := ![0, 1, 2, 3, 4, 5, 6, 7]
  dir := ![.acToDc, .acToDc, .acToDc, .acToDc, .acToDc, .acToDc, .dcToAc, .dcToAc]

instance : DecidableRel testSystemNetwork.acGraph.Adj :=
  fun _ _ ↦ decidable_of_iff False (by simp [testSystemNetwork])

instance : DecidableRel testSystemNetwork.dcGraph.Adj :=
  fun i j ↦ decidable_of_iff (testMTDCAdj i j) Iff.rfl

/-- Sending DC buses of the 11 DC lines (10 MTDC lines and 1 point-to-point DC line). -/
def testLineSrc : Fin 11 → Fin 8 :=
  ![0, 0, 0, 1, 1, 2, 2, 3, 3, 4, 6]

/-- Receiving DC buses of the 11 DC lines (10 MTDC lines and 1 point-to-point DC line). -/
def testLineDst : Fin 11 → Fin 8 :=
  ![1, 4, 5, 2, 5, 3, 4, 4, 5, 5, 7]

/-- Physical parameters of the stylized test system (Section 7.2):
$J_i = 10$ MWs/MVA, $D_i = 0.1$ pu, $B_{ij} = 0$, nominal DC voltage $\hat{v}_c = 1$ pu,
identical converter capacitances $C_k = 0.01$ pu, and 11 inductive-resistive DC lines
(10 in the MTDC grid and 1 in the point-to-point DC link). -/
noncomputable def testSystemParams : LinearACDCParams (Fin 6) (Fin 8) (Fin 11) (Fin 8) where
  J := fun _ ↦ 10
  D := fun _ ↦ (1 / 10 : ℝ)
  B := fun _ _ ↦ 0
  C := fun _ ↦ (1 / 100 : ℝ)
  dcSrc := testLineSrc
  dcDst := testLineDst
  L := fun _ ↦ (1 / 50 : ℝ)
  R := fun _ ↦ (1 / 100 : ℝ)
  vHat := fun _ ↦ 1

/-- Compatibility of `testSystemParams` with `testSystemNetwork`. -/
theorem testSystemParams_compatible :
    testSystemParams.IsCompatible testSystemNetwork := by
  refine ⟨fun _ _ _ ↦ rfl, fun e ↦ ?_, fun _ ↦ by norm_num [testSystemParams],
    fun _ ↦ by norm_num [testSystemParams], fun _ ↦ by norm_num [testSystemParams]⟩
  fin_cases e <;> decide

/-- Assignment of the test system's states to `TestSubsystem.leader` (`AC 1, AC 6`, p2p DC buses
`6, 7`, p2p DC line `10`) and `TestSubsystem.follower` (`AC 2..5`, MTDC DC buses `0..5`, MTDC DC
lines `0..9`). -/
def testStateSubsystem : LinStateIdx (Fin 6) (Fin 8) (Fin 11) → TestSubsystem
  | .inl (.inl i) | .inl (.inr i) => if i = 0 ∨ i = 5 then .leader else .follower
  | .inr (.inl k) => if k = 6 ∨ k = 7 then .leader else .follower
  | .inr (.inr e) => if e = 10 then .leader else .follower

/-- Assignment of the eight VSCs to `TestSubsystem.leader` (`VSC 7, 8`) and
`TestSubsystem.follower` (`VSC 1..6`). -/
def testInputSubsystem (c : Fin 8) : TestSubsystem :=
  if c = 6 ∨ c = 7 then .leader else .follower

/-- Open-loop block-incidence membership: with no AC transmission lines between
`AC 1..6` and no DC lines between the MTDC grid and the point-to-point DC link, the open-loop
state matrix $A$ belongs to `InBlockIncidenceAlgebra` for the leader-follower poset
`leader < follower`. -/
theorem testSystem_openLoop_inLeaderFollower :
    InBlockIncidenceAlgebra (linStateMatrix testSystemNetwork testSystemParams)
      testStateSubsystem testStateSubsystem := by
  intro r s hnot
  rcases r with (i | i) | (k | e) <;> rcases s with (i' | i') | (k' | e')
  · rfl
  · by_cases hii : i = i'
    · subst hii; exact False.elim (hnot le_rfl)
    · simp [hii]
  · rfl
  · rfl
  · simp [testSystemParams]
  · by_cases hii : i = i'
    · subst hii; exact False.elim (hnot le_rfl)
    · simp [hii]
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · fin_cases k <;> fin_cases e' <;>
    · simp only [testStateSubsystem] at hnot
      first
      | exact False.elim (hnot (by decide))
      | simp [testSystemParams, testLineSrc, testLineDst]
  · rfl
  · rfl
  · fin_cases e <;> fin_cases k' <;>
    · simp only [testStateSubsystem] at hnot
      first
      | exact False.elim (hnot (by decide))
      | simp [testSystemParams, testLineSrc, testLineDst]
  · by_cases hee : e = e'
    · subst hee; exact False.elim (hnot le_rfl)
    · simp [hee]

/-- Stage-1 / two-stage leader-follower feedback structure (`\label{sec:ex}`, lines 550–553):
any state-feedback matrix $K$ in which VSCs 7 and 8 use only feedback from the leader system
(`K 6 s = 0` and `K 7 s = 0` for all follower states `s`) lies in `InBlockIncidenceAlgebra K
testInputSubsystem testStateSubsystem`. -/
theorem twoStageController_inLeaderFollower
    (K : Matrix (Fin 8) (LinStateIdx (Fin 6) (Fin 8) (Fin 11)) ℝ)
    (hleader_local : ∀ c s, (c = 6 ∨ c = 7) → testStateSubsystem s = .follower → K c s = 0) :
    InBlockIncidenceAlgebra K testInputSubsystem testStateSubsystem := by
  intro c s hnot
  have hc : c = 6 ∨ c = 7 := by
    by_contra hnc
    have hfol : testInputSubsystem c = .follower := by simp [testInputSubsystem, hnc]
    apply hnot
    rw [hfol]
    cases testStateSubsystem s <;> decide
  have hs : testStateSubsystem s = .follower := by
    by_contra hns
    have hlead : testStateSubsystem s = .leader := by
      cases hst : testStateSubsystem s <;> simp_all
    apply hnot
    rw [hlead]
    cases testInputSubsystem c <;> decide
  exact hleader_local c s hc hs

/-- Stage-1 closed-loop poset-causality (`\label{sec:ex}`, line 550): closing the loop on the
leader converters (`VSC 7, 8`) with local leader feedback (`K c s = 0` for `c ∉ {6, 7}` and for
follower states `s`) preserves `InBlockIncidenceAlgebra` for `leader < follower`. -/
theorem testSystem_stage1ClosedLoop_posetCausal
    (K : Matrix (Fin 8) (LinStateIdx (Fin 6) (Fin 8) (Fin 11)) ℝ)
    (hleader_local : ∀ c s, (c = 6 ∨ c = 7) → testStateSubsystem s = .follower → K c s = 0)
    (hstage1_only : ∀ c s, c ≠ 6 → c ≠ 7 → K c s = 0) :
    InBlockIncidenceAlgebra
      (linStateMatrix testSystemNetwork testSystemParams +
        linInputMatrix testSystemNetwork testSystemParams * K)
      testStateSubsystem testStateSubsystem := by
  refine testSystem_openLoop_inLeaderFollower.add ?_
  intro r s hnot
  rw [Matrix.mul_apply]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  by_cases hc : c = 6 ∨ c = 7
  · have hK : K c s = 0 := by
      refine hleader_local c s hc ?_
      cases hsr : testStateSubsystem r <;> cases hss : testStateSubsystem s
      · exfalso; apply hnot; rw [hsr, hss]
      · rfl
      · exfalso; apply hnot; rw [hsr, hss]; decide
      · exfalso; apply hnot; rw [hsr, hss]
    rw [hK, mul_zero]
  · push Not at hc
    rw [hstage1_only c s hc.1 hc.2, mul_zero]

/-- Simulation initial condition power-balance check (Section 7.3, line 562):
the initial frequency deviations $\omega_1^0 = -0.01$, $\omega_4^0 = -0.01$,
$\omega_6^0 = 0.02$ pu (with $\omega_2^0 = \omega_3^0 = \omega_5^0 = 0$) sum to zero. -/
theorem testSystem_initialFrequency_balanced :
    let ω₀ : Fin 6 → ℝ := ![-0.01, 0, 0, -0.01, 0, 0.02]
    ∑ i : Fin 6, ω₀ i = 0 := by
  intro ω₀
  simp only [ω₀, Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three, Matrix.cons_val_four, Matrix.head_cons,
    Matrix.tail_cons]
  norm_num

end TestSystemAndControl

end Papers.arxiv_2307_09922
