module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea I. Luppi, Eckehard Olbrich, Conor
   Finn, Laura E. Suárez, Fernando E. Rosas, Pedro A. M. Mediano, Jürgen Jost, "Quantifying
   synergy and redundancy in multiplex networks", arXiv:2306.01645 (v2),
   https://arxiv.org/abs/2306.01645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_01645.Efficiency

/-!
# Two-Layer Partial Network Decomposition and Shortest-Path Mode Classification

This module formalizes the two-layer Partial Network Decomposition (PND) of Luppi et al.,
*Quantifying synergy and redundancy in multiplex networks* (`arXiv:2306.01645v2`):

- **Pointwise two-layer atoms** (Eqs. (3)–(5)): redundant efficiency
  $r(v_1, v_2; \mathcal{M}) = \min_i f(v_1, v_2; \mathcal{E}_i)$ (`twoLayerRedundancy`),
  unique contributions
  $u_j(v_1, v_2; \mathcal{M}) = f(v_1, v_2; \mathcal{E}_j) - r(v_1, v_2; \mathcal{M})$
  (`twoLayerUnique₁`, `twoLayerUnique₂`), and synergistic contribution
  $s(v_1, v_2; \mathcal{M}) = f(v_1, v_2; \mathcal{E}_1 \cup \mathcal{E}_2) - (r + u_1 + u_2)$
  (`twoLayerSynergy`).
- **Non-negativity, complementarity, and additive decomposition** (Eq. (6)): non-negativity of
  all four atoms, vanishing of at least one unique atom per vertex pair
  (`twoLayerUnique₁_eq_zero_or_twoLayerUnique₂_eq_zero`), pointwise decomposition
  (`pairEfficiency_sup_eq_add`), and global decomposition
  $F(\mathcal{E}_1 \cup \mathcal{E}_2) = R(\mathcal{M}) + U_1(\mathcal{M}) + U_2(\mathcal{M})
    + S(\mathcal{M})$
  (`globalEfficiency_sup_eq_add`).
- **Shortest-path classification and dominant character** (Results & Materials and Methods):
  classification of vertex pairs into synergistic, unique-to-$A$, unique-to-$B$, redundant, or
  disconnected (`TwoLayerMode`, `classifyTwoLayerPair`), exact equivalence between shortest-path
  length comparisons and atom positivity, and the length-1 direct-edge non-synergy theorem
  (`not_synergistic_of_adj`, Footnote 3).

## Main declarations

- `Papers.arxiv_2306_01645.twoLayerRedundancy`, `Papers.arxiv_2306_01645.twoLayerUnique₁`,
  `Papers.arxiv_2306_01645.twoLayerUnique₂`, `Papers.arxiv_2306_01645.twoLayerSynergy`:
  pointwise two-layer redundancy, unique, and synergy efficiency atoms.
- `Papers.arxiv_2306_01645.pairEfficiency_sup_eq_add`,
  `Papers.arxiv_2306_01645.globalEfficiency_sup_eq_add`: pointwise and global two-layer efficiency
  decomposition identities.
- `Papers.arxiv_2306_01645.TwoLayerMode`, `Papers.arxiv_2306_01645.classifyTwoLayerPair`:
  discrete classification of shortest-path contributions in two-layer multiplex networks.
- `Papers.arxiv_2306_01645.not_synergistic_of_adj`: direct edges in $G_1 \sqcup G_2$ cannot be
  synergistic.

## Source correspondence

- `arXiv_version_UPDATED.tex` (`arXiv:2306.01645v2`):
  - Results, Conceptualising synergy and redundancy of networks, and Footnote 3: `TwoLayerMode`,
    `classifyTwoLayerPair`, `classifyTwoLayerPair_eq_synergistic_iff`,
    `classifyTwoLayerPair_eq_uniqueFirst_iff`, `classifyTwoLayerPair_eq_uniqueSecond_iff`,
    `classifyTwoLayerPair_eq_redundant_iff`, `not_synergistic_of_adj`.
  - Materials and Methods, Simple example: Decomposing efficiency in two-layer networks,
    Eqs. (3)–(6): `twoLayerRedundancy`, `twoLayerUnique₁`, `twoLayerUnique₂`, `twoLayerSynergy`,
    `pairEfficiency_sup_eq_add`, `globalRedundancy`, `globalUnique₁`, `globalUnique₂`,
    `globalSynergy`, `globalEfficiency_sup_eq_add`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_01645

open SimpleGraph

section TwoLayerAtoms

variable {V : Type*}

/-- **Two-layer redundant efficiency** $r(u, v; G_1, G_2) = \min(f(u, v; G_1), f(u, v; G_2))$. -/
noncomputable def twoLayerRedundancy (G₁ G₂ : SimpleGraph V) (u v : V) : ℝ :=
  min (pairEfficiency G₁ u v) (pairEfficiency G₂ u v)

/-- Definitional unfolding of `twoLayerRedundancy`. -/
lemma twoLayerRedundancy_def (G₁ G₂ : SimpleGraph V) (u v : V) :
    twoLayerRedundancy G₁ G₂ u v = min (pairEfficiency G₁ u v) (pairEfficiency G₂ u v) := rfl

/-- **Unique contribution of layer 1**
$u_1(u, v; G_1, G_2) = f(u, v; G_1) - r(u, v; G_1, G_2)$. -/
noncomputable def twoLayerUnique₁ (G₁ G₂ : SimpleGraph V) (u v : V) : ℝ :=
  pairEfficiency G₁ u v - twoLayerRedundancy G₁ G₂ u v

/-- Definitional unfolding of `twoLayerUnique₁`. -/
lemma twoLayerUnique₁_def (G₁ G₂ : SimpleGraph V) (u v : V) :
    twoLayerUnique₁ G₁ G₂ u v = pairEfficiency G₁ u v - twoLayerRedundancy G₁ G₂ u v := rfl

/-- **Unique contribution of layer 2**
$u_2(u, v; G_1, G_2) = f(u, v; G_2) - r(u, v; G_1, G_2)$. -/
noncomputable def twoLayerUnique₂ (G₁ G₂ : SimpleGraph V) (u v : V) : ℝ :=
  pairEfficiency G₂ u v - twoLayerRedundancy G₁ G₂ u v

/-- Definitional unfolding of `twoLayerUnique₂`. -/
lemma twoLayerUnique₂_def (G₁ G₂ : SimpleGraph V) (u v : V) :
    twoLayerUnique₂ G₁ G₂ u v = pairEfficiency G₂ u v - twoLayerRedundancy G₁ G₂ u v := rfl

/-- **Two-layer synergistic contribution**
$s(u, v; G_1, G_2) = f(u, v; G_1 \sqcup G_2) - (r + u_1 + u_2)$. -/
noncomputable def twoLayerSynergy (G₁ G₂ : SimpleGraph V) (u v : V) : ℝ :=
  pairEfficiency (G₁ ⊔ G₂) u v -
    (twoLayerRedundancy G₁ G₂ u v + twoLayerUnique₁ G₁ G₂ u v + twoLayerUnique₂ G₁ G₂ u v)

/-- Definitional unfolding of `twoLayerSynergy`. -/
lemma twoLayerSynergy_def (G₁ G₂ : SimpleGraph V) (u v : V) :
    twoLayerSynergy G₁ G₂ u v = pairEfficiency (G₁ ⊔ G₂) u v -
      (twoLayerRedundancy G₁ G₂ u v + twoLayerUnique₁ G₁ G₂ u v + twoLayerUnique₂ G₁ G₂ u v) := rfl

/-- Equivalent max-formulation of two-layer synergy:
$s(u, v; G_1, G_2) = f(u, v; G_1 \sqcup G_2) - \max(f(u, v; G_1), f(u, v; G_2))$. -/
theorem twoLayerSynergy_eq_sub_max (G₁ G₂ : SimpleGraph V) (u v : V) :
    twoLayerSynergy G₁ G₂ u v =
      pairEfficiency (G₁ ⊔ G₂) u v - max (pairEfficiency G₁ u v) (pairEfficiency G₂ u v) := by
  rw [twoLayerSynergy_def, twoLayerUnique₁_def, twoLayerUnique₂_def, twoLayerRedundancy_def]
  rcases le_total (pairEfficiency G₁ u v) (pairEfficiency G₂ u v) with h | h
  · rw [min_eq_left h, max_eq_right h]; ring
  · rw [min_eq_right h, max_eq_left h]; ring

/-- Non-negativity of `twoLayerRedundancy`. -/
theorem twoLayerRedundancy_nonneg (G₁ G₂ : SimpleGraph V) (u v : V) :
    0 ≤ twoLayerRedundancy G₁ G₂ u v :=
  le_min (pairEfficiency_nonneg G₁ u v) (pairEfficiency_nonneg G₂ u v)

/-- Non-negativity of `twoLayerUnique₁`. -/
theorem twoLayerUnique₁_nonneg (G₁ G₂ : SimpleGraph V) (u v : V) :
    0 ≤ twoLayerUnique₁ G₁ G₂ u v :=
  sub_nonneg.mpr (min_le_left _ _)

/-- Non-negativity of `twoLayerUnique₂`. -/
theorem twoLayerUnique₂_nonneg (G₁ G₂ : SimpleGraph V) (u v : V) :
    0 ≤ twoLayerUnique₂ G₁ G₂ u v :=
  sub_nonneg.mpr (min_le_right _ _)

/-- Non-negativity of `twoLayerSynergy`. -/
theorem twoLayerSynergy_nonneg (G₁ G₂ : SimpleGraph V) (u v : V) :
    0 ≤ twoLayerSynergy G₁ G₂ u v := by
  rw [twoLayerSynergy_eq_sub_max]
  exact sub_nonneg.mpr (max_le (pairEfficiency_mono le_sup_left u v)
    (pairEfficiency_mono le_sup_right u v))

/-- For every pair of vertices, at least one of the two layers has zero unique contribution. -/
theorem twoLayerUnique₁_eq_zero_or_twoLayerUnique₂_eq_zero (G₁ G₂ : SimpleGraph V) (u v : V) :
    twoLayerUnique₁ G₁ G₂ u v = 0 ∨ twoLayerUnique₂ G₁ G₂ u v = 0 := by
  rw [twoLayerUnique₁_def, twoLayerUnique₂_def, twoLayerRedundancy_def]
  rcases le_total (pairEfficiency G₁ u v) (pairEfficiency G₂ u v) with h | h
  · left; rw [min_eq_left h, sub_self]
  · right; rw [min_eq_right h, sub_self]

/-- Product form of unique-contribution exclusivity: $u_1(u, v) \cdot u_2(u, v) = 0$. -/
theorem twoLayerUnique₁_mul_twoLayerUnique₂_eq_zero (G₁ G₂ : SimpleGraph V) (u v : V) :
    twoLayerUnique₁ G₁ G₂ u v * twoLayerUnique₂ G₁ G₂ u v = 0 := by
  rcases twoLayerUnique₁_eq_zero_or_twoLayerUnique₂_eq_zero G₁ G₂ u v with h | h <;> simp [h]

/-- **Pointwise two-layer efficiency decomposition**:
$f(u, v; G_1 \sqcup G_2) = r(u, v) + u_1(u, v) + u_2(u, v) + s(u, v)$. -/
theorem pairEfficiency_sup_eq_add (G₁ G₂ : SimpleGraph V) (u v : V) :
    pairEfficiency (G₁ ⊔ G₂) u v =
      twoLayerRedundancy G₁ G₂ u v + twoLayerUnique₁ G₁ G₂ u v +
        twoLayerUnique₂ G₁ G₂ u v + twoLayerSynergy G₁ G₂ u v := by
  rw [twoLayerSynergy_def]
  ring

end TwoLayerAtoms

section GlobalTwoLayer

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Global redundant efficiency $R(\mathcal{M}) = \mathbb{E}[r(\Omega; \mathcal{M})]$. -/
noncomputable def globalRedundancy (G₁ G₂ : SimpleGraph V) : ℝ :=
  expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ twoLayerRedundancy G₁ G₂ ω.1 ω.2)

/-- Definitional unfolding of `globalRedundancy`. -/
lemma globalRedundancy_def (G₁ G₂ : SimpleGraph V) :
    globalRedundancy G₁ G₂ =
      expectedUtility (uniformDistinctPairWeight V)
        (fun ω ↦ twoLayerRedundancy G₁ G₂ ω.1 ω.2) := rfl

/-- Global unique efficiency of layer 1
$U_1(\mathcal{M}) = \mathbb{E}[u_1(\Omega; \mathcal{M})]$. -/
noncomputable def globalUnique₁ (G₁ G₂ : SimpleGraph V) : ℝ :=
  expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ twoLayerUnique₁ G₁ G₂ ω.1 ω.2)

/-- Definitional unfolding of `globalUnique₁`. -/
lemma globalUnique₁_def (G₁ G₂ : SimpleGraph V) :
    globalUnique₁ G₁ G₂ =
      expectedUtility (uniformDistinctPairWeight V)
        (fun ω ↦ twoLayerUnique₁ G₁ G₂ ω.1 ω.2) := rfl

/-- Global unique efficiency of layer 2
$U_2(\mathcal{M}) = \mathbb{E}[u_2(\Omega; \mathcal{M})]$. -/
noncomputable def globalUnique₂ (G₁ G₂ : SimpleGraph V) : ℝ :=
  expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ twoLayerUnique₂ G₁ G₂ ω.1 ω.2)

/-- Definitional unfolding of `globalUnique₂`. -/
lemma globalUnique₂_def (G₁ G₂ : SimpleGraph V) :
    globalUnique₂ G₁ G₂ =
      expectedUtility (uniformDistinctPairWeight V)
        (fun ω ↦ twoLayerUnique₂ G₁ G₂ ω.1 ω.2) := rfl

/-- Global synergistic efficiency $S(\mathcal{M}) = \mathbb{E}[s(\Omega; \mathcal{M})]$. -/
noncomputable def globalSynergy (G₁ G₂ : SimpleGraph V) : ℝ :=
  expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ twoLayerSynergy G₁ G₂ ω.1 ω.2)

/-- Definitional unfolding of `globalSynergy`. -/
lemma globalSynergy_def (G₁ G₂ : SimpleGraph V) :
    globalSynergy G₁ G₂ =
      expectedUtility (uniformDistinctPairWeight V)
        (fun ω ↦ twoLayerSynergy G₁ G₂ ω.1 ω.2) := rfl

/-- Non-negativity of `globalRedundancy`. -/
theorem globalRedundancy_nonneg (G₁ G₂ : SimpleGraph V) : 0 ≤ globalRedundancy G₁ G₂ :=
  expectedUtility_nonneg (uniformDistinctPairWeight_nonneg V)
    (fun ω ↦ twoLayerRedundancy_nonneg G₁ G₂ ω.1 ω.2)

/-- Non-negativity of `globalUnique₁`. -/
theorem globalUnique₁_nonneg (G₁ G₂ : SimpleGraph V) : 0 ≤ globalUnique₁ G₁ G₂ :=
  expectedUtility_nonneg (uniformDistinctPairWeight_nonneg V)
    (fun ω ↦ twoLayerUnique₁_nonneg G₁ G₂ ω.1 ω.2)

/-- Non-negativity of `globalUnique₂`. -/
theorem globalUnique₂_nonneg (G₁ G₂ : SimpleGraph V) : 0 ≤ globalUnique₂ G₁ G₂ :=
  expectedUtility_nonneg (uniformDistinctPairWeight_nonneg V)
    (fun ω ↦ twoLayerUnique₂_nonneg G₁ G₂ ω.1 ω.2)

/-- Non-negativity of `globalSynergy`. -/
theorem globalSynergy_nonneg (G₁ G₂ : SimpleGraph V) : 0 ≤ globalSynergy G₁ G₂ :=
  expectedUtility_nonneg (uniformDistinctPairWeight_nonneg V)
    (fun ω ↦ twoLayerSynergy_nonneg G₁ G₂ ω.1 ω.2)

/-- Global efficiency of the joint network decomposes into the sum of global redundant, unique,
and synergistic contributions:
$F(\mathcal{E}_1 \cup \mathcal{E}_2) = R(\mathcal{M}) + U_1(\mathcal{M}) + U_2(\mathcal{M})
  + S(\mathcal{M})$. -/
theorem globalEfficiency_sup_eq_add (G₁ G₂ : SimpleGraph V) :
    globalEfficiency (G₁ ⊔ G₂) =
      globalRedundancy G₁ G₂ + globalUnique₁ G₁ G₂ +
        globalUnique₂ G₁ G₂ + globalSynergy G₁ G₂ := by
  rw [globalEfficiency_def, globalRedundancy_def, globalUnique₁_def, globalUnique₂_def,
    globalSynergy_def]
  simp only [← expectedUtility_add]
  refine congrArg (expectedUtility (uniformDistinctPairWeight V)) ?_
  ext ω
  exact pairEfficiency_sup_eq_add G₁ G₂ ω.1 ω.2

end GlobalTwoLayer

section TwoLayerClassification

variable {V : Type*}

/-- Dominant shortest-path mode of a vertex pair in a two-layer multiplex network `(G₁, G₂)`. -/
inductive TwoLayerMode : Type
  | /-- Shortest path on $G_1 \sqcup G_2$ is strictly shorter than in either individual layer. -/
    synergistic : TwoLayerMode
  | /-- Shortest path on $G_1 \sqcup G_2$ is achieved exclusively in layer $G_1$. -/
    uniqueFirst : TwoLayerMode
  | /-- Shortest path on $G_1 \sqcup G_2$ is achieved exclusively in layer $G_2$. -/
    uniqueSecond : TwoLayerMode
  | /-- Shortest paths in $G_1$, $G_2$, and $G_1 \sqcup G_2$ have equal finite length. -/
    redundant : TwoLayerMode
  | /-- The vertices are equal or disconnected in the joint network $G_1 \sqcup G_2$. -/
    disconnected : TwoLayerMode
  deriving DecidableEq, Repr

/-- Shortest-path classification procedure for a vertex pair `(u, v)` in `(G₁, G₂)`. -/
noncomputable def classifyTwoLayerPair (G₁ G₂ : SimpleGraph V) (u v : V) : TwoLayerMode := by
  classical
  exact
    if (G₁ ⊔ G₂).edist u v < min (G₁.edist u v) (G₂.edist u v) then .synergistic
    else if (G₁ ⊔ G₂).edist u v = ⊤ ∨ u = v then .disconnected
    else if G₁.edist u v < G₂.edist u v then .uniqueFirst
    else if G₂.edist u v < G₁.edist u v then .uniqueSecond
    else .redundant

/-- A pair `(u, v)` is classified as `synergistic` if and only if
$\min\{l_A, l_B\} > l_{A \cup B}$. -/
theorem classifyTwoLayerPair_eq_synergistic_iff (G₁ G₂ : SimpleGraph V) (u v : V) :
    classifyTwoLayerPair G₁ G₂ u v = .synergistic ↔
      (G₁ ⊔ G₂).edist u v < min (G₁.edist u v) (G₂.edist u v) := by
  unfold classifyTwoLayerPair
  split_ifs with h1 h2 h3 h4 <;> simp [h1]

/-- A pair `(u, v)` is classified as `disconnected` if and only if $u = v$ or $(u, v)$ is not
reachable in the joint network $G_1 \sqcup G_2$. -/
theorem classifyTwoLayerPair_eq_disconnected_iff (G₁ G₂ : SimpleGraph V) (u v : V) :
    classifyTwoLayerPair G₁ G₂ u v = .disconnected ↔
      u = v ∨ ¬(G₁ ⊔ G₂).Reachable u v := by
  unfold classifyTwoLayerPair
  split_ifs with h1 h2 h3 h4
  · simp only [false_iff]
    rintro (rfl | hnr)
    · simp at h1
    · rw [(G₁ ⊔ G₂).edist_eq_top_of_not_reachable hnr] at h1
      exact not_top_lt h1
  · simp only [true_iff]
    rcases h2 with htop | rfl
    · right
      exact fun hr ↦ ((G₁ ⊔ G₂).edist_ne_top_iff_reachable.mpr hr) htop
    · left; rfl
  all_goals
    simp only [false_iff]
    rintro (rfl | hnr)
    · exact h2 (Or.inr rfl)
    · exact h2 (Or.inl ((G₁ ⊔ G₂).edist_eq_top_of_not_reachable hnr))

/-- For distinct vertices `u ≠ v`, `classifyTwoLayerPair` returns `synergistic` if and only if
the two-layer synergy atom $s(u, v; G_1, G_2)$ is strictly positive. -/
theorem classifyTwoLayerPair_eq_synergistic_iff_pos {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    classifyTwoLayerPair G₁ G₂ u v = .synergistic ↔ 0 < twoLayerSynergy G₁ G₂ u v := by
  rw [classifyTwoLayerPair_eq_synergistic_iff, twoLayerSynergy_eq_sub_max, sub_pos,
    max_lt_iff, lt_min_iff,
    pairEfficiency_lt_pairEfficiency_iff le_sup_left hne,
    pairEfficiency_lt_pairEfficiency_iff le_sup_right hne]

private lemma classifyTwoLayerPair_of_not_synergistic {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hr : (G₁ ⊔ G₂).Reachable u v)
    (hns : ¬(G₁ ⊔ G₂).edist u v < min (G₁.edist u v) (G₂.edist u v)) :
    classifyTwoLayerPair G₁ G₂ u v =
      if G₁.edist u v < G₂.edist u v then .uniqueFirst
      else if G₂.edist u v < G₁.edist u v then .uniqueSecond
      else .redundant := by
  have htop : (G₁ ⊔ G₂).edist u v ≠ ⊤ := (G₁ ⊔ G₂).edist_ne_top_iff_reachable.mpr hr
  have hnd : ¬((G₁ ⊔ G₂).edist u v = ⊤ ∨ u = v) := by
    rintro (ht | rfl)
    · exact htop ht
    · exact hne rfl
  unfold classifyTwoLayerPair
  simp [hns, hnd]

/-- Symmetry of layer swap on `classifyTwoLayerPair` for the `uniqueFirst` / `uniqueSecond`
branches when neither synergistic nor disconnected. -/
private lemma edist_uniqueFirst_iff {G₁ G₂ : SimpleGraph V} {u v : V} :
    (¬(G₁ ⊔ G₂).edist u v < min (G₁.edist u v) (G₂.edist u v) ∧
      G₁.edist u v < G₂.edist u v) ↔
      G₁.edist u v = (G₁ ⊔ G₂).edist u v ∧ (G₁ ⊔ G₂).edist u v < G₂.edist u v := by
  have hle1 : (G₁ ⊔ G₂).edist u v ≤ G₁.edist u v := SimpleGraph.edist_anti le_sup_left
  constructor
  · rintro ⟨hns, hlt⟩
    have hnot : min (G₁.edist u v) (G₂.edist u v) ≤ (G₁ ⊔ G₂).edist u v := le_of_not_gt hns
    rw [min_eq_left hlt.le] at hnot
    have heq : G₁.edist u v = (G₁ ⊔ G₂).edist u v := le_antisymm hnot hle1
    exact ⟨heq, heq ▸ hlt⟩
  · rintro ⟨heq, hlt⟩
    refine ⟨?_, heq.symm ▸ hlt⟩
    rw [heq, min_eq_left hlt.le]
    exact lt_irrefl _

/-- For distinct vertices `u ≠ v` reachable in $G_1 \sqcup G_2$, `classifyTwoLayerPair` returns
`uniqueFirst` if and only if $l_A = l_{A \cup B} < l_B$. -/
theorem classifyTwoLayerPair_eq_uniqueFirst_iff {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hr : (G₁ ⊔ G₂).Reachable u v) :
    classifyTwoLayerPair G₁ G₂ u v = .uniqueFirst ↔
      G₁.edist u v = (G₁ ⊔ G₂).edist u v ∧ (G₁ ⊔ G₂).edist u v < G₂.edist u v := by
  rw [← edist_uniqueFirst_iff]
  by_cases hns : (G₁ ⊔ G₂).edist u v < min (G₁.edist u v) (G₂.edist u v)
  · have hs := (classifyTwoLayerPair_eq_synergistic_iff G₁ G₂ u v).mpr hns
    simp [hs, hns]
  · rw [classifyTwoLayerPair_of_not_synergistic hne hr hns]
    simp only [hns, not_false_eq_true, true_and]
    split_ifs with h3 h4 <;> simp [h3]

/-- For distinct vertices `u ≠ v` reachable in $G_1 \sqcup G_2$, `classifyTwoLayerPair` returns
`uniqueSecond` if and only if $l_B = l_{A \cup B} < l_A$. -/
theorem classifyTwoLayerPair_eq_uniqueSecond_iff {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hr : (G₁ ⊔ G₂).Reachable u v) :
    classifyTwoLayerPair G₁ G₂ u v = .uniqueSecond ↔
      G₂.edist u v = (G₁ ⊔ G₂).edist u v ∧ (G₁ ⊔ G₂).edist u v < G₁.edist u v := by
  have hswap := edist_uniqueFirst_iff (G₁ := G₂) (G₂ := G₁) (u := u) (v := v)
  rw [sup_comm] at hswap
  rw [← hswap]
  by_cases hns : (G₁ ⊔ G₂).edist u v < min (G₁.edist u v) (G₂.edist u v)
  · have hs := (classifyTwoLayerPair_eq_synergistic_iff G₁ G₂ u v).mpr hns
    have hns' : (G₁ ⊔ G₂).edist u v < min (G₂.edist u v) (G₁.edist u v) := by
      rwa [min_comm]
    simp [hs, hns']
  · rw [classifyTwoLayerPair_of_not_synergistic hne hr hns]
    have hns' : ¬(G₁ ⊔ G₂).edist u v < min (G₂.edist u v) (G₁.edist u v) := by
      rwa [min_comm]
    simp only [hns', not_false_eq_true, true_and]
    split_ifs with h3 h4
    · simp only [false_iff, not_lt]
      exact h3.le
    · simp [h4]
    · simp [h4]

/-- For distinct vertices `u ≠ v` reachable in $G_1 \sqcup G_2$, `classifyTwoLayerPair` returns
`redundant` if and only if $\max\{l_A, l_B\} = l_{A \cup B}$. -/
theorem classifyTwoLayerPair_eq_redundant_iff {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (hr : (G₁ ⊔ G₂).Reachable u v) :
    classifyTwoLayerPair G₁ G₂ u v = .redundant ↔
      max (G₁.edist u v) (G₂.edist u v) = (G₁ ⊔ G₂).edist u v := by
  have hle1 : (G₁ ⊔ G₂).edist u v ≤ G₁.edist u v := SimpleGraph.edist_anti le_sup_left
  have hle2 : (G₁ ⊔ G₂).edist u v ≤ G₂.edist u v := SimpleGraph.edist_anti le_sup_right
  by_cases hns : (G₁ ⊔ G₂).edist u v < min (G₁.edist u v) (G₂.edist u v)
  · have hs := (classifyTwoLayerPair_eq_synergistic_iff G₁ G₂ u v).mpr hns
    simp only [hs, reduceCtorEq, false_iff]
    intro hmax
    have h1' : G₁.edist u v ≤ (G₁ ⊔ G₂).edist u v := (le_max_left _ _).trans hmax.le
    have h2' : G₂.edist u v ≤ (G₁ ⊔ G₂).edist u v := (le_max_right _ _).trans hmax.le
    have hmin_le : min (G₁.edist u v) (G₂.edist u v) ≤ (G₁ ⊔ G₂).edist u v :=
      (min_le_left _ _).trans h1'
    exact not_lt_of_ge hmin_le hns
  · rw [classifyTwoLayerPair_of_not_synergistic hne hr hns]
    split_ifs with h3 h4
    · simp only [false_iff]
      intro hmax
      have h2' : G₂.edist u v ≤ (G₁ ⊔ G₂).edist u v := (le_max_right _ _).trans hmax.le
      exact not_lt_of_ge (h2'.trans hle1) h3
    · simp only [false_iff]
      intro hmax
      have h1' : G₁.edist u v ≤ (G₁ ⊔ G₂).edist u v := (le_max_left _ _).trans hmax.le
      exact not_lt_of_ge (h1'.trans hle2) h4
    · simp only [true_iff]
      have heq12 : G₁.edist u v = G₂.edist u v :=
        le_antisymm (le_of_not_gt h4) (le_of_not_gt h3)
      have hnot : min (G₁.edist u v) (G₂.edist u v) ≤ (G₁ ⊔ G₂).edist u v := le_of_not_gt hns
      rw [heq12, min_self] at hnot
      rw [heq12, max_self]
      exact le_antisymm hnot hle2

/-- Dominant-character equivalence for `uniqueFirst`: on distinct vertices `u ≠ v`,
`classifyTwoLayerPair G₁ G₂ u v = .uniqueFirst` holds if and only if $u_1 > 0$ and $s = 0$. -/
theorem classifyTwoLayerPair_eq_uniqueFirst_iff_atoms {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    classifyTwoLayerPair G₁ G₂ u v = .uniqueFirst ↔
      0 < twoLayerUnique₁ G₁ G₂ u v ∧ twoLayerSynergy G₁ G₂ u v = 0 := by
  by_cases hr : (G₁ ⊔ G₂).Reachable u v
  · rw [classifyTwoLayerPair_eq_uniqueFirst_iff hne hr]
    constructor
    · rintro ⟨heq1, hlt2⟩
      have heff1 : pairEfficiency G₁ u v = pairEfficiency (G₁ ⊔ G₂) u v := by
        have hr1 : G₁.Reachable u v :=
          G₁.reachable_of_edist_ne_top (heq1 ▸ (G₁ ⊔ G₂).edist_ne_top_iff_reachable.mpr hr)
        rw [pairEfficiency_def, pairEfficiency_def]
        have hd : G₁.dist u v = (G₁ ⊔ G₂).dist u v := by
          have hc : (G₁.dist u v : ℕ∞) = ((G₁ ⊔ G₂).dist u v : ℕ∞) := by
            rw [hr1.coe_dist_eq_edist, hr.coe_dist_eq_edist, heq1]
          exact Nat.cast_injective hc
        rw [hd]
      have hlt_eff : pairEfficiency G₂ u v < pairEfficiency G₁ u v := by
        rw [heff1]
        exact (pairEfficiency_lt_pairEfficiency_iff le_sup_right hne).mpr hlt2
      refine ⟨?_, ?_⟩
      · rw [twoLayerUnique₁_def, twoLayerRedundancy_def, min_eq_right hlt_eff.le]
        exact sub_pos.mpr hlt_eff
      · rw [twoLayerSynergy_eq_sub_max, max_eq_left hlt_eff.le, heff1, sub_self]
    · rintro ⟨hu1, hsyn⟩
      have hmax : pairEfficiency (G₁ ⊔ G₂) u v =
          max (pairEfficiency G₁ u v) (pairEfficiency G₂ u v) := by
        rw [twoLayerSynergy_eq_sub_max] at hsyn
        exact sub_eq_zero.mp hsyn
      have hgt : pairEfficiency G₂ u v < pairEfficiency G₁ u v := by
        rw [twoLayerUnique₁_def, twoLayerRedundancy_def] at hu1
        by_contra hle
        push Not at hle
        rw [min_eq_left hle, sub_self] at hu1
        exact lt_irrefl 0 hu1
      rw [max_eq_left hgt.le] at hmax
      have hlt2 : (G₁ ⊔ G₂).edist u v < G₂.edist u v :=
        (pairEfficiency_lt_pairEfficiency_iff le_sup_right hne).mp (hmax.symm ▸ hgt)
      have heq1 : G₁.edist u v = (G₁ ⊔ G₂).edist u v := by
        apply le_antisymm _ (SimpleGraph.edist_anti le_sup_left)
        by_contra hlt1
        push Not at hlt1
        have hlt_eff1 := (pairEfficiency_lt_pairEfficiency_iff le_sup_left hne).mpr hlt1
        exact lt_irrefl _ (hmax ▸ hlt_eff1)
      exact ⟨heq1, hlt2⟩
  · have hdisc : classifyTwoLayerPair G₁ G₂ u v = .disconnected :=
      (classifyTwoLayerPair_eq_disconnected_iff G₁ G₂ u v).mpr (Or.inr hr)
    have hnr1 : ¬G₁.Reachable u v := fun h1 ↦ hr (h1.mono le_sup_left)
    have hnr2 : ¬G₂.Reachable u v := fun h2 ↦ hr (h2.mono le_sup_right)
    simp [hdisc, twoLayerUnique₁_def, twoLayerRedundancy_def, hnr1, hnr2]

/-- Dominant-character equivalence for `uniqueSecond`: on distinct vertices `u ≠ v`,
`classifyTwoLayerPair G₁ G₂ u v = .uniqueSecond` holds if and only if $u_2 > 0$ and $s = 0$. -/
theorem classifyTwoLayerPair_eq_uniqueSecond_iff_atoms {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    classifyTwoLayerPair G₁ G₂ u v = .uniqueSecond ↔
      0 < twoLayerUnique₂ G₁ G₂ u v ∧ twoLayerSynergy G₁ G₂ u v = 0 := by
  by_cases hr : (G₁ ⊔ G₂).Reachable u v
  · rw [classifyTwoLayerPair_eq_uniqueSecond_iff hne hr]
    have hr' : (G₂ ⊔ G₁).Reachable u v := by rwa [sup_comm]
    have h1 := classifyTwoLayerPair_eq_uniqueFirst_iff_atoms (G₁ := G₂) (G₂ := G₁) hne
    rw [classifyTwoLayerPair_eq_uniqueFirst_iff hne hr', sup_comm] at h1
    rw [h1]
    have hu : twoLayerUnique₁ G₂ G₁ u v = twoLayerUnique₂ G₁ G₂ u v := by
      simp [twoLayerUnique₁_def, twoLayerUnique₂_def, twoLayerRedundancy_def, min_comm]
    have hs : twoLayerSynergy G₂ G₁ u v = twoLayerSynergy G₁ G₂ u v := by
      rw [twoLayerSynergy_eq_sub_max, twoLayerSynergy_eq_sub_max, sup_comm, max_comm]
    rw [hu, hs]
  · have hdisc : classifyTwoLayerPair G₁ G₂ u v = .disconnected :=
      (classifyTwoLayerPair_eq_disconnected_iff G₁ G₂ u v).mpr (Or.inr hr)
    have hnr1 : ¬G₁.Reachable u v := fun h1 ↦ hr (h1.mono le_sup_left)
    have hnr2 : ¬G₂.Reachable u v := fun h2 ↦ hr (h2.mono le_sup_right)
    simp [hdisc, twoLayerUnique₂_def, twoLayerRedundancy_def, hnr1, hnr2]

/-- Dominant-character equivalence for `redundant`: on distinct vertices `u ≠ v`,
`classifyTwoLayerPair G₁ G₂ u v = .redundant` holds if and only if $r > 0$ and
$s = u_1 = u_2 = 0$. -/
theorem classifyTwoLayerPair_eq_redundant_iff_atoms {G₁ G₂ : SimpleGraph V} {u v : V}
    (hne : u ≠ v) :
    classifyTwoLayerPair G₁ G₂ u v = .redundant ↔
      0 < twoLayerRedundancy G₁ G₂ u v ∧ twoLayerSynergy G₁ G₂ u v = 0 ∧
        twoLayerUnique₁ G₁ G₂ u v = 0 ∧ twoLayerUnique₂ G₁ G₂ u v = 0 := by
  by_cases hr : (G₁ ⊔ G₂).Reachable u v
  · rw [classifyTwoLayerPair_eq_redundant_iff hne hr]
    have hle1 : (G₁ ⊔ G₂).edist u v ≤ G₁.edist u v := SimpleGraph.edist_anti le_sup_left
    have hle2 : (G₁ ⊔ G₂).edist u v ≤ G₂.edist u v := SimpleGraph.edist_anti le_sup_right
    constructor
    · intro hmax
      have heq1 : G₁.edist u v = (G₁ ⊔ G₂).edist u v :=
        le_antisymm ((le_max_left _ _).trans hmax.le) hle1
      have heq2 : G₂.edist u v = (G₁ ⊔ G₂).edist u v :=
        le_antisymm ((le_max_right _ _).trans hmax.le) hle2
      have hr1 : G₁.Reachable u v :=
        G₁.reachable_of_edist_ne_top (heq1 ▸ (G₁ ⊔ G₂).edist_ne_top_iff_reachable.mpr hr)
      have heff1 : pairEfficiency G₁ u v = pairEfficiency (G₁ ⊔ G₂) u v := by
        rw [pairEfficiency_def, pairEfficiency_def]
        have hc : (G₁.dist u v : ℕ∞) = ((G₁ ⊔ G₂).dist u v : ℕ∞) := by
          rw [hr1.coe_dist_eq_edist, hr.coe_dist_eq_edist, heq1]
        rw [Nat.cast_injective hc]
      have hr2 : G₂.Reachable u v :=
        G₂.reachable_of_edist_ne_top (heq2 ▸ (G₁ ⊔ G₂).edist_ne_top_iff_reachable.mpr hr)
      have heff2 : pairEfficiency G₂ u v = pairEfficiency (G₁ ⊔ G₂) u v := by
        rw [pairEfficiency_def, pairEfficiency_def]
        have hc : (G₂.dist u v : ℕ∞) = ((G₁ ⊔ G₂).dist u v : ℕ∞) := by
          rw [hr2.coe_dist_eq_edist, hr.coe_dist_eq_edist, heq2]
        rw [Nat.cast_injective hc]
      have hpos : 0 < pairEfficiency (G₁ ⊔ G₂) u v := pairEfficiency_pos_iff.mpr ⟨hne, hr⟩
      refine ⟨?_, ?_, ?_, ?_⟩
      · simp [twoLayerRedundancy_def, heff1, heff2, hpos]
      · simp [twoLayerSynergy_eq_sub_max, heff1, heff2]
      · simp [twoLayerUnique₁_def, twoLayerRedundancy_def, heff1, heff2]
      · simp [twoLayerUnique₂_def, twoLayerRedundancy_def, heff1, heff2]
    · rintro ⟨hr_pos, hsyn, hu1, hu2⟩
      have heff_eq1 : pairEfficiency G₁ u v = twoLayerRedundancy G₁ G₂ u v :=
        sub_eq_zero.mp hu1
      have heff_eq2 : pairEfficiency G₂ u v = twoLayerRedundancy G₁ G₂ u v :=
        sub_eq_zero.mp hu2
      have heff_sup : pairEfficiency (G₁ ⊔ G₂) u v = twoLayerRedundancy G₁ G₂ u v := by
        rw [pairEfficiency_sup_eq_add, hu1, hu2, hsyn]
        ring
      have heq1 : G₁.edist u v = (G₁ ⊔ G₂).edist u v := by
        apply le_antisymm _ hle1
        by_contra hlt
        push Not at hlt
        have hlt_eff := (pairEfficiency_lt_pairEfficiency_iff le_sup_left hne).mpr hlt
        linarith
      have heq2 : G₂.edist u v = (G₁ ⊔ G₂).edist u v := by
        apply le_antisymm _ hle2
        by_contra hlt
        push Not at hlt
        have hlt_eff := (pairEfficiency_lt_pairEfficiency_iff le_sup_right hne).mpr hlt
        linarith
      rw [heq1, heq2, max_self]
  · have hdisc : classifyTwoLayerPair G₁ G₂ u v = .disconnected :=
      (classifyTwoLayerPair_eq_disconnected_iff G₁ G₂ u v).mpr (Or.inr hr)
    have hnr1 : ¬G₁.Reachable u v := fun h1 ↦ hr (h1.mono le_sup_left)
    have hnr2 : ¬G₂.Reachable u v := fun h2 ↦ hr (h2.mono le_sup_right)
    simp [hdisc, twoLayerRedundancy_def, hnr1, hnr2]

/-- Direct edges in the joint network $G_1 \sqcup G_2$ (shortest paths of length 1) cannot be
synergistic. -/
theorem not_synergistic_of_adj {G₁ G₂ : SimpleGraph V} {u v : V} (hadj : (G₁ ⊔ G₂).Adj u v) :
    twoLayerSynergy G₁ G₂ u v = 0 ∧ classifyTwoLayerPair G₁ G₂ u v ≠ .synergistic := by
  have hadj12 : G₁.Adj u v ∨ G₂.Adj u v := hadj
  have hmax1 : max (pairEfficiency G₁ u v) (pairEfficiency G₂ u v) = 1 := by
    apply le_antisymm (max_le (pairEfficiency_le_one G₁ u v) (pairEfficiency_le_one G₂ u v))
    rcases hadj12 with h1 | h2
    · exact (pairEfficiency_eq_one_iff_adj.mpr h1).ge.trans (le_max_left _ _)
    · exact (pairEfficiency_eq_one_iff_adj.mpr h2).ge.trans (le_max_right _ _)
  have hsyn : twoLayerSynergy G₁ G₂ u v = 0 := by
    rw [twoLayerSynergy_eq_sub_max, pairEfficiency_eq_one_iff_adj.mpr hadj, hmax1, sub_self]
  refine ⟨hsyn, ?_⟩
  intro hc
  have hpos := (classifyTwoLayerPair_eq_synergistic_iff_pos hadj.ne).mp hc
  linarith

end TwoLayerClassification

end Papers.arxiv_2306_01645
