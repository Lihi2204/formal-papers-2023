/-
Copyright (c) 2026 The PaperLib contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The PaperLib contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted from: Abha Tripathi, S. P. Tiwari, and Sutapa Mahato, "F-transforms determined by
   overlap and grouping maps over a complete lattice", arXiv:2301.12894,
   https://arxiv.org/abs/2301.12894. Copyright (c) 2022 Abha Tripathi, S. P. Tiwari, and
   Sutapa Mahato, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/;
   legalcode: https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties
   (Section 5 of CC BY 4.0). Modifications: AI-generated Lean 4 formalization adapted from the
   source preprint; no endorsement by the original authors is implied.
-/

public import PaperLib.Logic.ManyValued.LatticeOverlap

/-!
# Residual and Co-Residual Implicators of Lattice Overlap and Grouping Maps

This module develops the Galois-connection residuation theory for overlap and grouping maps over
arbitrary complete lattices, proved unconditionally under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`):

1. **Residual implicators (`OverlapMap.resid`)**: for an overlap map `θ : OverlapMap L`, the
   residual implicator $\mathcal{I}_\theta(u, v) = \bigvee \{w \in L \mid \theta(u, w) \le v\}$,
   the Galois adjunction $\theta(u, w) \le v \iff w \le \mathcal{I}_\theta(u, v)$, boundary and
   monotonicity laws, equivalences between neutrality / deflation / exchange of `θ` and the
   ordering ($OP$), neutrality ($NP$), identity ($IP$), and exchange ($EP$) principles of
   $\mathcal{I}_\theta$, infimum/supremum preservation, and the unconditional bottom currying law
   $\mathcal{I}_\theta(\theta(u, v), \bot) = \mathcal{I}_\theta(u, \mathcal{I}_\theta(v, \bot))$.
2. **Co-residual implicators (`GroupingMap.coResid`) and duality**: for a grouping map
   `η : GroupingMap L`, the co-residual implicator
   $\mathcal{I}_\eta(u, v) = \bigwedge \{w \in L \mid v \le \eta(u, w)\}$, identified with the
   order-dual residual of `η.toOverlapMapDual`, all dual boundary, monotonicity, adjunction, $OP$/
   $NP$/$IP$/$EP$, and join/meet laws, De Morgan duality with `OverlapMap.resid` under involutive
   lattice negators, induced negators `OverlapMap.inducedNegator` and `GroupingMap.inducedNegator`
   with their sharp two-element involutivity characterization, and exact closed forms for minimum
   and maximum on complete linear orders.

## Main definitions

- `OverlapMap.resid`: residual implicator `θ.resid u v = sSup {w | θ u w ≤ v}` of an overlap map.
- `OverlapMap.inducedNegator`: lattice negator `u ↦ θ.resid u ⊥` induced by `OverlapMap.resid`.
- `GroupingMap.coResid`: co-residual implicator `η.coResid u v = sInf {w | v ≤ η u w}` of a
  grouping map.
- `GroupingMap.inducedNegator`: lattice negator `u ↦ η.coResid u ⊤` induced by
  `GroupingMap.coResid`.

## Main results

- `OverlapMap.apply_le_iff_le_resid`, `OverlapMap.le_resid_iff`,
  `OverlapMap.galoisConnection_resid`: Galois adjunction `θ u ⊣ θ.resid u` and boundary/variance
  lemmas (`OverlapMap.resid_bot_left`, `OverlapMap.resid_top_right`, `OverlapMap.resid_top_bot`,
  `OverlapMap.resid_anti_left`, `OverlapMap.resid_mono_right`).
- `OverlapMap.isOP_resid_iff`, `OverlapMap.isNP_resid_iff`, `OverlapMap.isIP_resid_iff`,
  `OverlapMap.resid_apply_eq_resid_resid_iff`, `OverlapMap.isEP_resid_iff`,
  `OverlapMap.resid_apply_bot`, `OverlapMap.resid_iInf_right`, `OverlapMap.iSup_resid_left`:
  characterizations of $OP$/$NP$/$IP$/$EP$, unconditional bottom currying, and complete-lattice
  extrema conversion.
- `GroupingMap.coResid_eq_dual_resid`, `GroupingMap.le_apply_iff_coResid_le`,
  `GroupingMap.galoisConnection_coResid`, `GroupingMap.isOP_coResid_iff`,
  `GroupingMap.isNP_coResid_iff`, `GroupingMap.isIP_coResid_iff`,
  `GroupingMap.coResid_apply_eq_coResid_coResid_iff`, `GroupingMap.isEP_coResid_iff`,
  `GroupingMap.coResid_apply_top`, `GroupingMap.coResid_iSup_right`,
  `GroupingMap.iInf_coResid_left`: order-dual identification and full dual co-residual calculus.
- `OverlapMap.isInvolutive_inducedNegator_iff`, `GroupingMap.isInvolutive_inducedNegator_iff`,
  `IsDualOverlapGrouping.coResid_neg`, `IsDualOverlapGrouping.resid_neg`: two-element involutivity
  criterion for induced negators and De Morgan duality.
- `OverlapMap.resid_ofFramePrimeBot_linear`, `GroupingMap.coResid_ofCoframeCoprimeTop_linear`:
  closed forms for meet and join on complete linear orders.

## References

- H. Bustince, J. Fernández, R. Mesiar, J. Montero, and R. Orduna-Urrutia, *Overlap functions*,
  Nonlinear Analysis (2009), `doi:10.1016/j.na.2009.08.033`.
- A. Jurío, H. Bustince, M. Pagola, A. Pradera, and R. R. Yager, *Some properties of overlap and
  grouping functions and their application to image thresholding*, Fuzzy Sets and Systems (2013),
  `doi:10.1016/j.fss.2012.12.009`.
- R. Paiva, B. Bedregal, R. H. N. Santiago, and T. Vieira, *Residuated implications derived from
  quasi-overlap functions on lattices*, International Journal of Approximate Reasoning (2021),
  `doi:10.1016/j.ijar.2021.04.008`, `arXiv:2002.12267`.
- B. A. Davey and H. A. Priestley, *Introduction to Lattices and Order*, 2nd ed., Cambridge
  University Press, New York, 2002, `doi:10.1017/cbo9780511809088`, `ISBN 0-521-78451-4`,
  `MR1902334`.
- G. Grätzer, *Lattice Theory: Foundation*, Springer, Basel, 2011,
  `doi:10.1007/978-3-0348-0018-1`, `ISBN 978-3-0348-0018-1`, `MR2768581`.

## Tags

overlap map, grouping map, residual implicator, co-residual implicator, Galois connection,
lattice negator, De Morgan duality
-/

public section

section ResidualImplicator

namespace OverlapMap

variable {L : Type*} [CompleteLattice L] (θ : OverlapMap L)

/-- Residual implicator `I_θ(u, v) = sSup {w | θ u w ≤ v}` induced by an overlap map `θ`. -/
@[expose] def resid (u v : L) : L := sSup {w : L | θ u w ≤ v}

/-- Definitional unfolding of `OverlapMap.resid`. -/
lemma resid_def : θ.resid = fun u v ↦ sSup {w : L | θ u w ≤ v} := rfl

/-- Pointwise evaluation of `OverlapMap.resid`. -/
@[grind =]
lemma resid_apply (u v : L) : θ.resid u v = sSup {w : L | θ u w ≤ v} := rfl

/-- Galois adjunction between an overlap map `θ` and its residual implicator `θ.resid`:
`θ u w ≤ v ↔ w ≤ θ.resid u v`. -/
theorem apply_le_iff_le_resid (u v w : L) : θ u w ≤ v ↔ w ≤ θ.resid u v := by
  refine ⟨fun h ↦ le_sSup h, fun h ↦ ?_⟩
  calc
    θ u w ≤ θ u (θ.resid u v) := θ.mono_right u h
    _ = sSup ((θ u) '' {z : L | θ u z ≤ v}) := θ.map_sSup_right u _
    _ ≤ v := sSup_le fun _ ⟨_, hz, hzx⟩ ↦ hzx ▸ hz

/-- Symmetric adjoint form `θ w u ≤ v ↔ w ≤ θ.resid u v`. -/
theorem le_resid_iff (u v w : L) : θ w u ≤ v ↔ w ≤ θ.resid u v := by
  rw [θ.comm w u]; exact θ.apply_le_iff_le_resid u v w

/-- Galois connection `GaloisConnection (θ u) (θ.resid u)`. -/
theorem galoisConnection_resid (u : L) : GaloisConnection (θ u) (θ.resid u) :=
  fun w v ↦ θ.apply_le_iff_le_resid u v w

/-- Counit of residual adjunction: `θ u (θ.resid u v) ≤ v`. -/
@[simp]
lemma apply_resid_le (u v : L) : θ u (θ.resid u v) ≤ v :=
  (θ.galoisConnection_resid u).l_u_le v

/-- Unit of residual adjunction: `v ≤ θ.resid u (θ u v)`. -/
lemma le_resid_apply (u v : L) : v ≤ θ.resid u (θ u v) :=
  (θ.galoisConnection_resid u).le_u_l v

/-- `θ.resid ⊥ u = ⊤`. -/
@[simp, grind =]
lemma resid_bot_left (u : L) : θ.resid ⊥ u = ⊤ :=
  le_antisymm le_top ((θ.apply_le_iff_le_resid ⊥ u ⊤).mp (by simp))

/-- `θ.resid u ⊤ = ⊤`. -/
@[simp, grind =]
lemma resid_top_right (u : L) : θ.resid u ⊤ = ⊤ :=
  le_antisymm le_top ((θ.apply_le_iff_le_resid u ⊤ ⊤).mp le_top)

/-- `θ.resid ⊥ ⊥ = ⊤`. -/
lemma resid_bot_bot : θ.resid ⊥ ⊥ = ⊤ := θ.resid_bot_left ⊥

/-- `θ.resid ⊤ ⊤ = ⊤`. -/
lemma resid_top_top : θ.resid ⊤ ⊤ = ⊤ := θ.resid_top_right ⊤

/-- `θ.resid ⊤ ⊥ = ⊥`. -/
@[simp, grind =]
lemma resid_top_bot : θ.resid ⊤ ⊥ = ⊥ := by
  refine le_antisymm (sSup_le fun w hw ↦ ?_) bot_le
  rcases (θ.eq_bot_iff).mp (le_antisymm hw bot_le) with h1 | h0
  · exact h1 ▸ le_top
  · exact h0.le

/-- `θ.resid` is antitone in its first argument. -/
lemma resid_anti_left {u v : L} (h : u ≤ v) (w : L) : θ.resid v w ≤ θ.resid u w :=
  (θ.apply_le_iff_le_resid u w _).mp ((θ.mono_left _ h).trans (θ.apply_resid_le v w))

/-- `θ.resid` is monotone in its second argument. -/
lemma resid_mono_right (u : L) {v w : L} (h : v ≤ w) : θ.resid u v ≤ θ.resid u w :=
  (θ.galoisConnection_resid u).monotone_u h

/-- Ordering property (`OP`) characterization:
`(∀ u v, u ≤ v ↔ θ.resid u v = ⊤) ↔ θ.HasNeutralOne`. -/
theorem isOP_resid_iff : (∀ u v, u ≤ v ↔ θ.resid u v = ⊤) ↔ θ.HasNeutralOne := by
  refine ⟨fun h u ↦ le_antisymm ?_ ?_, fun h u v ↦ ?_⟩
  · have h1 : θ.resid u u = ⊤ := (h u u).mp le_rfl
    have hle : ⊤ ≤ θ.resid u u := h1.ge
    rw [← θ.apply_le_iff_le_resid, θ.comm] at hle; exact hle
  · have hle : ⊤ ≤ θ.resid u (θ u ⊤) := by rw [← θ.apply_le_iff_le_resid]
    rw [θ.comm u ⊤] at hle
    exact (h u (θ ⊤ u)).mpr (le_antisymm le_top hle)
  · refine ⟨fun huv ↦ le_antisymm le_top ?_, fun heq ↦ ?_⟩
    · rw [← θ.apply_le_iff_le_resid, θ.comm, h u]; exact huv
    · have hle : ⊤ ≤ θ.resid u v := heq.ge
      rw [← θ.apply_le_iff_le_resid, θ.comm, h u] at hle; exact hle

/-- Neutrality principle (`NP`) characterization:
`(∀ u, θ.resid ⊤ u = u) ↔ θ.HasNeutralOne`. -/
theorem isNP_resid_iff : (∀ u, θ.resid ⊤ u = u) ↔ θ.HasNeutralOne := by
  refine ⟨fun h u ↦ le_antisymm ?_ ?_, fun h u ↦ le_antisymm ?_ ?_⟩
  · exact (θ.apply_le_iff_le_resid ⊤ u u).mpr (h u).ge
  · have hle := θ.le_resid_apply ⊤ u
    rwa [h] at hle
  · have hle := θ.apply_resid_le ⊤ u
    rwa [h] at hle
  · rw [← θ.apply_le_iff_le_resid, h u]

/-- Identity principle (`IP`) characterization:
`(∀ u, θ.resid u u = ⊤) ↔ θ.IsDeflation`. -/
theorem isIP_resid_iff : (∀ u, θ.resid u u = ⊤) ↔ θ.IsDeflation := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ le_antisymm le_top ?_⟩
  · have hle : ⊤ ≤ θ.resid u u := (h u).ge
    rw [← θ.apply_le_iff_le_resid, θ.comm] at hle; exact hle
  · rw [← θ.apply_le_iff_le_resid, θ.comm]; exact h u

/-- Currying equivalence: `θ.IsEP ↔ ∀ u v w, θ.resid (θ u v) w = θ.resid u (θ.resid v w)`. -/
theorem resid_apply_eq_resid_resid_iff :
    θ.IsEP ↔ ∀ u v w, θ.resid (θ u v) w = θ.resid u (θ.resid v w) := by
  refine ⟨fun hep u v w ↦ le_antisymm ?_ ?_, fun h u v w ↦ ?_⟩
  · rw [← θ.apply_le_iff_le_resid, ← θ.apply_le_iff_le_resid, hep v u _, ← hep.assoc,
      θ.apply_le_iff_le_resid]
  · rw [← θ.apply_le_iff_le_resid, hep.assoc, hep u v _,
      θ.apply_le_iff_le_resid, θ.apply_le_iff_le_resid]
  · have hassoc (a b c : L) : θ (θ a b) c = θ b (θ a c) := by
      refine le_antisymm ?_ ?_
      · rw [θ.apply_le_iff_le_resid, h a b _, ← θ.apply_le_iff_le_resid,
          ← θ.apply_le_iff_le_resid]
      · rw [θ.apply_le_iff_le_resid, θ.apply_le_iff_le_resid, ← h a b _,
          ← θ.apply_le_iff_le_resid]
    rw [← hassoc u v w, θ.comm u v, hassoc v u w]

/-- Exchange principle (`EP`) characterization:
`(∀ u v w, θ.resid u (θ.resid v w) = θ.resid v (θ.resid u w)) ↔ θ.IsEP`. -/
theorem isEP_resid_iff :
    (∀ u v w, θ.resid u (θ.resid v w) = θ.resid v (θ.resid u w)) ↔ θ.IsEP := by
  refine ⟨fun h u v w ↦ le_antisymm ?_ ?_, fun hep u v w ↦ ?_⟩
  · rw [θ.apply_le_iff_le_resid, θ.apply_le_iff_le_resid, h v u _,
      ← θ.apply_le_iff_le_resid, ← θ.apply_le_iff_le_resid]
  · rw [θ.apply_le_iff_le_resid, θ.apply_le_iff_le_resid, h u v _,
      ← θ.apply_le_iff_le_resid, ← θ.apply_le_iff_le_resid]
  · rw [← θ.resid_apply_eq_resid_resid_iff.mp hep, θ.comm u v,
      θ.resid_apply_eq_resid_resid_iff.mp hep]

/-- Unconditional bottom currying law:
`θ.resid (θ u v) ⊥ = θ.resid u (θ.resid v ⊥)`. -/
theorem resid_apply_bot (u v : L) : θ.resid (θ u v) ⊥ = θ.resid u (θ.resid v ⊥) := by
  refine le_antisymm ?_ ?_
  · rw [← θ.apply_le_iff_le_resid, ← θ.apply_le_iff_le_resid]
    have h0 : θ (θ u v) (θ.resid (θ u v) ⊥) = ⊥ := le_antisymm (θ.apply_resid_le _ _) bot_le
    rcases (θ.eq_bot_iff).mp h0 with huv | hw
    · rcases (θ.eq_bot_iff).mp huv with hu | hv
      · simp [hu]
      · simp [hv]
    · simp [hw]
  · rw [← θ.apply_le_iff_le_resid]
    have h0 : θ u (θ.resid u (θ.resid v ⊥)) ≤ θ.resid v ⊥ := θ.apply_resid_le _ _
    rw [← θ.apply_le_iff_le_resid] at h0
    have h1 : θ v (θ u (θ.resid u (θ.resid v ⊥))) = ⊥ := le_antisymm h0 bot_le
    rcases (θ.eq_bot_iff).mp h1 with hv | huw
    · simp [hv]
    · rcases (θ.eq_bot_iff).mp huw with hu | hw
      · simp [hu]
      · simp [hw]

/-- Right infimum preservation for `θ.resid`:
`θ.resid u (⨅ i, v i) = ⨅ i, θ.resid u (v i)`. -/
theorem resid_iInf_right (u : L) {ι : Sort*} (v : ι → L) :
    θ.resid u (⨅ i, v i) = ⨅ i, θ.resid u (v i) :=
  (θ.galoisConnection_resid u).u_iInf

/-- Left supremum-to-infimum conversion for `θ.resid`:
`θ.resid (⨆ i, u i) v = ⨅ i, θ.resid (u i) v`. -/
theorem iSup_resid_left {ι : Sort*} (u : ι → L) (v : L) :
    θ.resid (⨆ i, u i) v = ⨅ i, θ.resid (u i) v := by
  refine le_antisymm (le_iInf fun i ↦ θ.resid_anti_left (le_iSup u i) v) ?_
  rw [← θ.apply_le_iff_le_resid, θ.map_iSup_left]
  exact iSup_le fun i ↦ by rw [θ.apply_le_iff_le_resid]; exact iInf_le _ i

/-- Right supremum inequality for `θ.resid`:
`⨆ i, θ.resid u (v i) ≤ θ.resid u (⨆ i, v i)`. -/
theorem iSup_resid_right_le (u : L) {ι : Sort*} (v : ι → L) :
    (⨆ i, θ.resid u (v i)) ≤ θ.resid u (⨆ i, v i) :=
  iSup_le fun i ↦ θ.resid_mono_right u (le_iSup v i)

/-- Negator `N_{I_θ}(u) = θ.resid u ⊥` induced by the residual implicator of `θ`. -/
@[expose]
def inducedNegator : LatticeNegator L where
  toFun u := θ.resid u ⊥
  antitone' _ _ h := θ.resid_anti_left h ⊥
  map_bot' := θ.resid_bot_bot
  map_top' := θ.resid_top_bot

/-- Pointwise evaluation of `OverlapMap.inducedNegator`. -/
@[simp, grind =]
lemma inducedNegator_apply (u : L) : θ.inducedNegator u = θ.resid u ⊥ := rfl

/-- Explicit value of `θ.resid u ⊥` for `u ≠ ⊥`: `θ.resid u ⊥ = ⊥`. -/
lemma resid_bot_of_ne_bot {u : L} (hu : u ≠ ⊥) : θ.resid u ⊥ = ⊥ := by
  refine le_antisymm (sSup_le fun w hw ↦ ?_) bot_le
  rcases (θ.eq_bot_iff).mp (le_antisymm hw bot_le) with hu0 | hw0
  · exact absurd hu0 hu
  · exact hw0.le

/-- `θ.inducedNegator` is involutive if and only if every element of `L` is `⊥` or `⊤`. -/
theorem isInvolutive_inducedNegator_iff :
    θ.inducedNegator.IsInvolutive ↔ ∀ u : L, u = ⊥ ∨ u = ⊤ := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · by_cases hu : u = ⊥
    · exact Or.inl hu
    · right
      have h1 : θ.inducedNegator u = ⊥ := θ.resid_bot_of_ne_bot hu
      have h2 := h u
      rw [h1, θ.inducedNegator.map_bot] at h2
      exact h2.symm
  · rcases h u with rfl | rfl
    · simp
    · simp

end OverlapMap

end ResidualImplicator

section CoResidualImplicator

namespace GroupingMap

variable {L : Type*} [CompleteLattice L] (η : GroupingMap L)

/-- Co-residual implicator `I_η(u, v) = sInf {w | v ≤ η u w}` induced by a grouping map `η`. -/
@[expose]
def coResid (u v : L) : L := sInf {w : L | v ≤ η u w}

/-- Definitional unfolding of `GroupingMap.coResid`. -/
lemma coResid_def : η.coResid = fun u v ↦ sInf {w : L | v ≤ η u w} := rfl

/-- Pointwise evaluation of `GroupingMap.coResid`. -/
@[grind =]
lemma coResid_apply (u v : L) : η.coResid u v = sInf {w : L | v ≤ η u w} := rfl

/-- Identification of `η.coResid` with `OverlapMap.resid` on `Lᵒᵈ`. -/
theorem coResid_eq_dual_resid (u v : L) :
    η.coResid u v = OrderDual.ofDual (η.toOverlapMapDual.resid (OrderDual.toDual u)
      (OrderDual.toDual v)) := by
  refine le_antisymm ?_ ?_
  · have h1 : η.toOverlapMapDual.resid (OrderDual.toDual u) (OrderDual.toDual v) ≤
        OrderDual.toDual (η.coResid u v) := by
      refine sSup_le fun z hz ↦ ?_
      exact show z ≤ OrderDual.toDual (η.coResid u v) from
        sInf_le (show OrderDual.ofDual z ∈ {w : L | v ≤ η u w} from hz)
    exact OrderDual.toDual_le_toDual.mp h1
  · refine le_sInf fun w hw ↦ ?_
    have hmem : OrderDual.toDual w ∈
        {z : Lᵒᵈ | η.toOverlapMapDual (OrderDual.toDual u) z ≤ OrderDual.toDual v} := hw
    have h2 : OrderDual.toDual w ≤
        η.toOverlapMapDual.resid (OrderDual.toDual u) (OrderDual.toDual v) := le_sSup hmem
    exact OrderDual.toDual_le_toDual.mp h2

/-- Dual Galois adjunction between a grouping map `η` and its co-residual implicator `η.coResid`:
`v ≤ η u w ↔ η.coResid u v ≤ w`. -/
theorem le_apply_iff_coResid_le (u v w : L) : v ≤ η u w ↔ η.coResid u v ≤ w := by
  rw [η.coResid_eq_dual_resid]
  exact η.toOverlapMapDual.apply_le_iff_le_resid (OrderDual.toDual u) (OrderDual.toDual v)
    (OrderDual.toDual w)

/-- Symmetric adjoint form `v ≤ η w u ↔ η.coResid u v ≤ w`. -/
theorem coResid_le_iff (u v w : L) : v ≤ η w u ↔ η.coResid u v ≤ w := by
  rw [η.comm w u]; exact η.le_apply_iff_coResid_le u v w

/-- Galois connection `GaloisConnection (η.coResid u) (η u)`. -/
theorem galoisConnection_coResid (u : L) : GaloisConnection (η.coResid u) (η u) :=
  fun v w ↦ (η.le_apply_iff_coResid_le u v w).symm

/-- Unit of co-residual adjunction: `v ≤ η u (η.coResid u v)`. -/
@[simp]
lemma le_apply_coResid (u v : L) : v ≤ η u (η.coResid u v) :=
  (η.galoisConnection_coResid u).le_u_l v

/-- Counit of co-residual adjunction: `η.coResid u (η u v) ≤ v`. -/
lemma coResid_apply_le (u v : L) : η.coResid u (η u v) ≤ v :=
  (η.galoisConnection_coResid u).l_u_le v

/-- `η.coResid ⊤ u = ⊥`. -/
@[simp, grind =]
lemma coResid_top_left (u : L) : η.coResid ⊤ u = ⊥ := by
  rw [η.coResid_eq_dual_resid]
  exact congrArg OrderDual.ofDual (η.toOverlapMapDual.resid_bot_left _)

/-- `η.coResid u ⊥ = ⊥`. -/
@[simp, grind =]
lemma coResid_bot_right (u : L) : η.coResid u ⊥ = ⊥ := by
  rw [η.coResid_eq_dual_resid]
  exact congrArg OrderDual.ofDual (η.toOverlapMapDual.resid_top_right _)

/-- `η.coResid ⊥ ⊥ = ⊥`. -/
lemma coResid_bot_bot : η.coResid ⊥ ⊥ = ⊥ := η.coResid_bot_right ⊥

/-- `η.coResid ⊤ ⊤ = ⊥`. -/
lemma coResid_top_top : η.coResid ⊤ ⊤ = ⊥ := η.coResid_top_left ⊤

/-- `η.coResid ⊥ ⊤ = ⊤`. -/
@[simp, grind =]
lemma coResid_bot_top : η.coResid ⊥ ⊤ = ⊤ := by
  rw [η.coResid_eq_dual_resid]; exact congrArg OrderDual.ofDual η.toOverlapMapDual.resid_top_bot

/-- `η.coResid` is antitone in its first argument. -/
lemma coResid_anti_left {u v : L} (h : u ≤ v) (w : L) : η.coResid v w ≤ η.coResid u w := by
  rw [η.coResid_eq_dual_resid, η.coResid_eq_dual_resid]
  exact η.toOverlapMapDual.resid_anti_left (OrderDual.toDual_le_toDual.mpr h) (OrderDual.toDual w)

/-- `η.coResid` is monotone in its second argument. -/
lemma coResid_mono_right (u : L) {v w : L} (h : v ≤ w) : η.coResid u v ≤ η.coResid u w :=
  (η.galoisConnection_coResid u).monotone_l h

/-- Ordering property (`OP`) characterization for `coResid`:
`(∀ u v, v ≤ u ↔ η.coResid u v = ⊥) ↔ η.HasNeutralZero`. -/
theorem isOP_coResid_iff : (∀ u v, v ≤ u ↔ η.coResid u v = ⊥) ↔ η.HasNeutralZero := by
  rw [← hasNeutralOne_toOverlapMapDual_iff, ← η.toOverlapMapDual.isOP_resid_iff]
  refine ⟨fun h u v ↦ ?_, fun h u v ↦ ?_⟩
  · have h' := h (OrderDual.ofDual u) (OrderDual.ofDual v)
    rw [η.coResid_eq_dual_resid] at h'
    exact h'
  · have h' := h (OrderDual.toDual u) (OrderDual.toDual v)
    rw [η.coResid_eq_dual_resid]
    exact h'

/-- Neutrality principle (`NP`) characterization for `coResid`:
`(∀ u, η.coResid ⊥ u = u) ↔ η.HasNeutralZero`. -/
theorem isNP_coResid_iff : (∀ u, η.coResid ⊥ u = u) ↔ η.HasNeutralZero := by
  refine ⟨fun h u ↦ le_antisymm ?_ ?_, fun h u ↦ le_antisymm ?_ ?_⟩
  · have hle : η.coResid ⊥ (η ⊥ u) ≤ u := η.coResid_apply_le ⊥ u
    rwa [h (η ⊥ u)] at hle
  · exact (η.le_apply_iff_coResid_le ⊥ u u).mpr (h u).le
  · rw [← η.le_apply_iff_coResid_le, h u]
  · have hle := η.le_apply_coResid ⊥ u
    rwa [h] at hle

/-- Identity principle (`IP`) characterization for `coResid`:
`(∀ u, η.coResid u u = ⊥) ↔ η.IsDeflation`. -/
theorem isIP_coResid_iff : (∀ u, η.coResid u u = ⊥) ↔ η.IsDeflation := by
  rw [← isDeflation_toOverlapMapDual_iff, ← η.toOverlapMapDual.isIP_resid_iff]
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have h' := h (OrderDual.ofDual u)
    rw [η.coResid_eq_dual_resid] at h'
    exact h'
  · have h' := h (OrderDual.toDual u)
    rw [η.coResid_eq_dual_resid]
    exact h'

/-- Currying equivalence for `coResid`:
`η.IsEP ↔ ∀ u v w, η.coResid (η u v) w = η.coResid u (η.coResid v w)`. -/
theorem coResid_apply_eq_coResid_coResid_iff :
    η.IsEP ↔ ∀ u v w, η.coResid (η u v) w = η.coResid u (η.coResid v w) := by
  rw [← isEP_toOverlapMapDual_iff, η.toOverlapMapDual.resid_apply_eq_resid_resid_iff]
  refine ⟨fun h u v w ↦ ?_, fun h u v w ↦ ?_⟩
  · have h' := h (OrderDual.toDual u) (OrderDual.toDual v) (OrderDual.toDual w)
    rw [η.coResid_eq_dual_resid, η.coResid_eq_dual_resid, η.coResid_eq_dual_resid]
    exact congrArg OrderDual.ofDual h'
  · have h' := h (OrderDual.ofDual u) (OrderDual.ofDual v) (OrderDual.ofDual w)
    rw [η.coResid_eq_dual_resid, η.coResid_eq_dual_resid, η.coResid_eq_dual_resid] at h'
    exact congrArg OrderDual.toDual h'

/-- Exchange principle (`EP`) characterization for `coResid`. -/
theorem isEP_coResid_iff :
    (∀ u v w, η.coResid u (η.coResid v w) = η.coResid v (η.coResid u w)) ↔ η.IsEP := by
  rw [← isEP_toOverlapMapDual_iff, ← η.toOverlapMapDual.isEP_resid_iff]
  refine ⟨fun h u v w ↦ ?_, fun h u v w ↦ ?_⟩
  · have h' := h (OrderDual.ofDual u) (OrderDual.ofDual v) (OrderDual.ofDual w)
    rw [η.coResid_eq_dual_resid, η.coResid_eq_dual_resid, η.coResid_eq_dual_resid,
      η.coResid_eq_dual_resid] at h'
    exact congrArg OrderDual.toDual h'
  · have h' := h (OrderDual.toDual u) (OrderDual.toDual v) (OrderDual.toDual w)
    rw [η.coResid_eq_dual_resid, η.coResid_eq_dual_resid, η.coResid_eq_dual_resid,
      η.coResid_eq_dual_resid]
    exact congrArg OrderDual.ofDual h'

/-- Unconditional top currying law:
`η.coResid (η u v) ⊤ = η.coResid u (η.coResid v ⊤)`. -/
theorem coResid_apply_top (u v : L) : η.coResid (η u v) ⊤ = η.coResid u (η.coResid v ⊤) := by
  have h := η.toOverlapMapDual.resid_apply_bot (OrderDual.toDual u) (OrderDual.toDual v)
  rw [η.coResid_eq_dual_resid, η.coResid_eq_dual_resid, η.coResid_eq_dual_resid]
  exact congrArg OrderDual.ofDual h

/-- Right supremum preservation for `η.coResid`:
`η.coResid u (⨆ i, v i) = ⨆ i, η.coResid u (v i)`. -/
theorem coResid_iSup_right (u : L) {ι : Sort*} (v : ι → L) :
    η.coResid u (⨆ i, v i) = ⨆ i, η.coResid u (v i) :=
  (η.galoisConnection_coResid u).l_iSup

/-- Left infimum-to-supremum conversion for `η.coResid`:
`η.coResid (⨅ i, u i) v = ⨆ i, η.coResid (u i) v`. -/
theorem iInf_coResid_left {ι : Sort*} (u : ι → L) (v : L) :
    η.coResid (⨅ i, u i) v = ⨆ i, η.coResid (u i) v := by
  refine le_antisymm ?_ (iSup_le fun i ↦ η.coResid_anti_left (iInf_le u i) v)
  rw [← η.le_apply_iff_coResid_le, η.map_iInf_left]
  exact le_iInf fun i ↦ by
    rw [η.le_apply_iff_coResid_le]; exact le_iSup (fun j ↦ η.coResid (u j) v) i

/-- Right infimum inequality for `η.coResid`:
`η.coResid u (⨅ i, v i) ≤ ⨅ i, η.coResid u (v i)`. -/
theorem coResid_iInf_right_le (u : L) {ι : Sort*} (v : ι → L) :
    η.coResid u (⨅ i, v i) ≤ ⨅ i, η.coResid u (v i) :=
  le_iInf fun i ↦ η.coResid_mono_right u (iInf_le v i)

/-- Negator `N_{I_η}(u) = η.coResid u ⊤` induced by the co-residual implicator of `η`. -/
@[expose]
def inducedNegator : LatticeNegator L where
  toFun u := η.coResid u ⊤
  antitone' _ _ h := η.coResid_anti_left h ⊤
  map_bot' := η.coResid_bot_top
  map_top' := η.coResid_top_top

/-- Pointwise evaluation of `GroupingMap.inducedNegator`. -/
@[simp, grind =]
lemma inducedNegator_apply (u : L) : η.inducedNegator u = η.coResid u ⊤ := rfl

/-- `η.inducedNegator` is involutive if and only if every element of `L` is `⊥` or `⊤`. -/
theorem isInvolutive_inducedNegator_iff :
    η.inducedNegator.IsInvolutive ↔ ∀ u : L, u = ⊥ ∨ u = ⊤ := by
  refine ⟨fun h u ↦ ?_, fun h u ↦ ?_⟩
  · have h' : η.toOverlapMapDual.inducedNegator.IsInvolutive := fun x ↦
      congrArg OrderDual.toDual (h (OrderDual.ofDual x))
    have hall := η.toOverlapMapDual.isInvolutive_inducedNegator_iff.mp h' (OrderDual.toDual u)
    exact hall.symm
  · rcases h u with rfl | rfl
    · simp
    · simp

end GroupingMap

end CoResidualImplicator

section ImplicatorDualityAndLinearOrders

variable {L : Type*} [CompleteLattice L]

/-- De Morgan duality for co-residual implicators: when `θ` and `η` are dual with respect to an
involutive lattice negator `N`, `η.coResid (N u) (N v) = N (θ.resid u v)`. -/
theorem IsDualOverlapGrouping.coResid_neg {θ : OverlapMap L} {η : GroupingMap L}
    {N : LatticeNegator L} (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ η N) (u v : L) :
    η.coResid (N u) (N v) = N (θ.resid u v) := by
  refine le_antisymm ?_ ?_
  · rw [← η.le_apply_iff_coResid_le, hd.1 u (θ.resid u v)]
    exact N.antitone (θ.apply_resid_le u v)
  · rw [← hN.le_iff, hN _, ← θ.apply_le_iff_le_resid]
    have hle : N v ≤ η (N u) (η.coResid (N u) (N v)) := η.le_apply_coResid (N u) (N v)
    have hle' := N.antitone hle
    rw [hN v, ← hN (η.coResid (N u) (N v)), hd.1 u (N (η.coResid (N u) (N v)))] at hle'
    simpa [hN _] using hle'

/-- De Morgan duality for residual implicators: when `θ` and `η` are dual with respect to an
involutive lattice negator `N`, `θ.resid (N u) (N v) = N (η.coResid u v)`. -/
theorem IsDualOverlapGrouping.resid_neg {θ : OverlapMap L} {η : GroupingMap L}
    {N : LatticeNegator L} (hN : N.IsInvolutive) (hd : IsDualOverlapGrouping θ η N) (u v : L) :
    θ.resid (N u) (N v) = N (η.coResid u v) := by
  have heq := hd.coResid_neg hN (N u) (N v)
  rw [hN u, hN v] at heq
  simpa [hN _] using (congrArg N heq).symm

/-- Closed form for the residual implicator of meet on a complete linear order:
`(OverlapMap.ofFramePrimeBot L h).resid u v = if u ≤ v then ⊤ else v`. -/
theorem OverlapMap.resid_ofFramePrimeBot_linear {L : Type*} [CompleteLinearOrder L]
    (hprime : ∀ u v : L, u ⊓ v = ⊥ → u = ⊥ ∨ v = ⊥) (u v : L) [Decidable (u ≤ v)] :
    (OverlapMap.ofFramePrimeBot L hprime).resid u v = if u ≤ v then ⊤ else v := by
  split_ifs with h
  · refine le_antisymm le_top ?_
    rw [← (OverlapMap.ofFramePrimeBot L hprime).apply_le_iff_le_resid]
    exact inf_le_left.trans h
  · refine le_antisymm ?_ ((OverlapMap.ofFramePrimeBot L hprime).apply_le_iff_le_resid _ _ _ |>.mp
        inf_le_right)
    have hlt : v < u := lt_of_not_ge h
    have hle : (OverlapMap.ofFramePrimeBot L hprime).resid u v ⊓ u ≤ v := by
      rw [inf_comm]
      exact (OverlapMap.ofFramePrimeBot L hprime).apply_resid_le u v
    by_contra hgt
    have hvlt : v < (OverlapMap.ofFramePrimeBot L hprime).resid u v := lt_of_not_ge hgt
    exact absurd (lt_min hvlt hlt) (not_lt_of_ge hle)

/-- Closed form for the co-residual implicator of join on a complete linear order:
`(GroupingMap.ofCoframeCoprimeTop L h).coResid u v = if v ≤ u then ⊥ else v`. -/
theorem GroupingMap.coResid_ofCoframeCoprimeTop_linear {L : Type*} [CompleteLinearOrder L]
    (hcoprime : ∀ u v : L, u ⊔ v = ⊤ → u = ⊤ ∨ v = ⊤) (u v : L) [Decidable (v ≤ u)] :
    (GroupingMap.ofCoframeCoprimeTop L hcoprime).coResid u v = if v ≤ u then ⊥ else v := by
  split_ifs with h
  · refine le_antisymm ?_ bot_le
    rw [← (GroupingMap.ofCoframeCoprimeTop L hcoprime).le_apply_iff_coResid_le]
    exact h.trans le_sup_left
  · refine le_antisymm
        (((GroupingMap.ofCoframeCoprimeTop L hcoprime).le_apply_iff_coResid_le _ _ _).mp
          le_sup_right) ?_
    have hlt : u < v := lt_of_not_ge h
    have hle : v ≤ u ⊔ (GroupingMap.ofCoframeCoprimeTop L hcoprime).coResid u v :=
      (GroupingMap.ofCoframeCoprimeTop L hcoprime).le_apply_coResid u v
    by_contra hlt2
    have hcv : (GroupingMap.ofCoframeCoprimeTop L hcoprime).coResid u v < v := lt_of_not_ge hlt2
    exact absurd (max_lt hlt hcv) (not_lt_of_ge hle)

end ImplicatorDualityAndLinearOrders
