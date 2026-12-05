/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
Title: Interlacing Properties of Eigenvalues of Laplacian and Net-Laplacian Matrix of Signed
Graphs
Authors: Satyam Guragain, Ravi Srivastava
Source: arXiv:2310.11907 (2023-10-18), https://arxiv.org/abs/2310.11907
Copyright: Copyright (c) 2023 Satyam Guragain, Ravi Srivastava
License: Creative Commons Attribution 4.0 International (CC BY 4.0)
License URL: https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Disclaimer of warranties: Provided as-is without warranties (see Section 5 of CC BY 4.0).
Adaptation notice: AI-generated Lean 4 formalization adapted from the source preprint.
Non-endorsement: The original authors do not endorse this adapted work.
See README.md. -/

public import Papers.arxiv_2310_11907.SpectralHelpers
public import PaperLib.Combinatorics.SignedGraph.Basic
public import PaperLib.Combinatorics.SpectralGraph.NormalizedLaplacian
public import PaperLib.Combinatorics.SpectralGraph.SignlessLaplacian

/-!
# Signed Simple Graphs and Matrix Representations

This module provides signed simple graph definitions, structural operations (`negate`, `switch`,
`deleteVertex`, `deleteEdge`, `contract`, `Iso`), and matrix representations (`adjMatrix`,
`lapMatrix`, `netLapMatrix`, `normNetLapMatrix`) for formalizing Guragain and Srivastava
(`arXiv:2310.11907`).

## Main declarations

- **Edge-sign algebra (`Papers.arxiv_2310_11907.Sign`)**:
  `Papers.arxiv_2310_11907.Sign.toReal`, `Papers.arxiv_2310_11907.Sign.flip`,
  `Papers.arxiv_2310_11907.Sign.mul`.
- **Signed simple graphs and operations (`Papers.arxiv_2310_11907.SignedSimpleGraph`)**:
  `Papers.arxiv_2310_11907.SignedSimpleGraph`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.posGraph`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.negGraph`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.posDegree`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.negDegree`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.signedDegree`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.minNegDegree`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.maxNegDegree`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.IsNetRegular`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.IsCoregular`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.IsCompleteCoregular`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.negate`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.switch`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.IsSwitchingEquiv`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.deleteVertex`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.deleteEdge`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.IsAllowableContraction`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.contract`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.Iso`.
- **Signed graph matrices and quadratic forms**:
  `Papers.arxiv_2310_11907.SignedSimpleGraph.adjMatrix`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.lapMatrix`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.netLapMatrix`,
  `Papers.arxiv_2310_11907.SignedSimpleGraph.normNetLapMatrix`,
  together with their symmetry, Hermiticity, switching/isomorphism invariance, algebraic
  decompositions, and quadratic-form identities.

## Source correspondence

Corresponds to Section 1 (Preliminaries and Notations I–VI) and the normalized net-Laplacian
definition and quadratic-form identity at the start of Section 4 of `arXiv:2310.11907`
(`main.tex`).

## Formalization Notes

None in this foundational module; compiled-source discrepancies in Sections 2–4 are documented in
their respective modules and in `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2310_11907

open Finset Matrix SimpleGraph

/-- Edge sign `.pos` or `.neg` in a signed simple graph. -/
abbrev Sign := Graph.Sign

/-! ### 1. Sign Arithmetic for Signed Simple Graphs -/

namespace Sign

/-- Real value `1` for `.pos` and `-1` for `.neg`. -/
def toReal : Sign → ℝ
  | .pos => 1
  | .neg => -1

theorem toReal_def (s : Sign) : toReal s = match s with | .pos => 1 | .neg => -1 := rfl

@[simp, grind =]
theorem toReal_pos : toReal .pos = 1 := rfl

@[simp, grind =]
theorem toReal_neg : toReal .neg = -1 := rfl

@[simp, grind =]
theorem toReal_sq (s : Sign) : toReal s ^ 2 = 1 := by
  cases s <;> norm_num

@[simp, grind =]
theorem toReal_mul_self (s : Sign) : toReal s * toReal s = 1 := by
  cases s <;> norm_num

@[simp]
theorem abs_toReal (s : Sign) : |toReal s| = 1 := by
  cases s <;> norm_num

theorem toReal_ne_zero (s : Sign) : toReal s ≠ 0 := by
  cases s <;> norm_num

/-- Sign negation: flips `.pos` and `.neg`. -/
def flip : Sign → Sign
  | .pos => .neg
  | .neg => .pos

theorem flip_def (s : Sign) : flip s = match s with | .pos => .neg | .neg => .pos := rfl

@[simp, grind =]
theorem flip_pos : flip .pos = .neg := rfl

@[simp, grind =]
theorem flip_neg : flip .neg = .pos := rfl

@[simp, grind =]
theorem flip_flip (s : Sign) : flip (flip s) = s := by
  cases s <;> rfl

@[simp, grind =]
theorem toReal_flip (s : Sign) : toReal (flip s) = -toReal s := by
  cases s <;> norm_num

/-- Sign multiplication in `{+1, -1}`. -/
def mul : Sign → Sign → Sign
  | .pos, s => s
  | .neg, .pos => .neg
  | .neg, .neg => .pos

theorem mul_def (a b : Sign) : mul a b = match a, b with
  | .pos, s => s | .neg, .pos => .neg | .neg, .neg => .pos := by
  cases a <;> cases b <;> rfl

@[simp, grind =]
theorem pos_mul (s : Sign) : mul .pos s = s := rfl

@[simp, grind =]
theorem mul_pos (s : Sign) : mul s .pos = s := by
  cases s <;> rfl

@[simp, grind =]
theorem neg_mul (s : Sign) : mul .neg s = flip s := by
  cases s <;> rfl

@[simp, grind =]
theorem mul_neg (s : Sign) : mul s .neg = flip s := by
  cases s <;> rfl

@[simp, grind =]
theorem mul_self (s : Sign) : mul s s = .pos := by
  cases s <;> rfl

theorem mul_comm (a b : Sign) : mul a b = mul b a := by
  cases a <;> cases b <;> rfl

theorem mul_assoc (a b c : Sign) : mul (mul a b) c = mul a (mul b c) := by
  cases a <;> cases b <;> cases c <;> rfl

@[simp, grind =]
theorem toReal_mul (a b : Sign) : toReal (mul a b) = toReal a * toReal b := by
  cases a <;> cases b <;> norm_num

end Sign

/-! ### 2. Signed Simple Graphs, Structural Operations, and Spectral Matrices -/

/-- A signed simple graph `Γ = (G, σ)` consists of a simple graph `graph : SimpleGraph V`
and an edge-sign assignment `sign : Sym2 V → Graph.Sign`. -/
@[ext]
structure SignedSimpleGraph (V : Type*) where
  /-- The underlying undirected simple graph. -/
  graph : SimpleGraph V
  /-- The sign assigned to each unordered vertex pair. -/
  sign : Sym2 V → Graph.Sign

namespace SignedSimpleGraph

section SubgraphsAndDegrees

variable {V : Type*} (Γ : SignedSimpleGraph V)

/-- The positive subgraph of `Γ`, retaining edges with sign `.pos`. -/
def posGraph : SimpleGraph V where
  Adj u v := Γ.graph.Adj u v ∧ Γ.sign s(u, v) = .pos
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ Γ.graph.loopless.irrefl _ h.1⟩

/-- The negative subgraph of `Γ`, retaining edges with sign `.neg`. -/
def negGraph : SimpleGraph V where
  Adj u v := Γ.graph.Adj u v ∧ Γ.sign s(u, v) = .neg
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [Sym2.eq_swap]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ Γ.graph.loopless.irrefl _ h.1⟩

@[simp, grind =]
theorem posGraph_adj {u v : V} :
    Γ.posGraph.Adj u v ↔ Γ.graph.Adj u v ∧ Γ.sign s(u, v) = .pos := Iff.rfl

@[simp, grind =]
theorem negGraph_adj {u v : V} :
    Γ.negGraph.Adj u v ↔ Γ.graph.Adj u v ∧ Γ.sign s(u, v) = .neg := Iff.rfl

instance instDecidableRelPosGraphAdj [DecidableRel Γ.graph.Adj] :
    DecidableRel Γ.posGraph.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

instance instDecidableRelNegGraphAdj [DecidableRel Γ.graph.Adj] :
    DecidableRel Γ.negGraph.Adj := fun _ _ ↦ inferInstanceAs (Decidable (_ ∧ _))

theorem posGraph_le : Γ.posGraph ≤ Γ.graph := fun _ _ h ↦ h.1

theorem negGraph_le : Γ.negGraph ≤ Γ.graph := fun _ _ h ↦ h.1

variable [Fintype V] [DecidableRel Γ.graph.Adj]

/-- The positive degree `d_u^+` of a vertex `u` in `Γ`. -/
def posDegree (u : V) : ℕ := Γ.posGraph.degree u

/-- The negative degree `d_u^-` of a vertex `u` in `Γ`. -/
def negDegree (u : V) : ℕ := Γ.negGraph.degree u

/-- The signed (net) degree `sdeg(u) = d_u^+ - d_u^-` of a vertex `u` in `Γ`. -/
def signedDegree (u : V) : ℤ := (Γ.posDegree u : ℤ) - (Γ.negDegree u : ℤ)

theorem posDegree_def (u : V) : Γ.posDegree u = Γ.posGraph.degree u := rfl

theorem negDegree_def (u : V) : Γ.negDegree u = Γ.negGraph.degree u := rfl

theorem signedDegree_def (u : V) :
    Γ.signedDegree u = (Γ.posDegree u : ℤ) - (Γ.negDegree u : ℤ) := rfl

/-- At every vertex `u`, the positive and negative degrees sum to the underlying degree. -/
theorem posDegree_add_negDegree_eq_degree (u : V) :
    Γ.posDegree u + Γ.negDegree u = Γ.graph.degree u := by
  classical
  have hdisj : Disjoint (Γ.posGraph.neighborFinset u) (Γ.negGraph.neighborFinset u) := by
    rw [Finset.disjoint_left]
    intro v hv1 hv2
    have h1 := ((Γ.posGraph.mem_neighborFinset u v).mp hv1).2
    have h2 := ((Γ.negGraph.mem_neighborFinset u v).mp hv2).2
    exact Graph.Sign.pos_ne_neg (h1.symm.trans h2)
  have hunion :
      Γ.posGraph.neighborFinset u ∪ Γ.negGraph.neighborFinset u = Γ.graph.neighborFinset u := by
    ext v
    simp only [Finset.mem_union, mem_neighborFinset, posGraph_adj, negGraph_adj]
    constructor
    · rintro (h | h) <;> exact h.1
    · intro h; cases hs : Γ.sign s(u, v) <;> simp [h]
  rw [posDegree_def, negDegree_def, ← card_neighborFinset_eq_degree,
    ← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree,
    ← Finset.card_union_of_disjoint hdisj, hunion]

theorem posDegree_le_degree (u : V) : Γ.posDegree u ≤ Γ.graph.degree u := by
  have := Γ.posDegree_add_negDegree_eq_degree u; omega

theorem negDegree_le_degree (u : V) : Γ.negDegree u ≤ Γ.graph.degree u := by
  have := Γ.posDegree_add_negDegree_eq_degree u; omega

theorem posDegree_eq_zero_of_degree_eq_zero {u : V} (hu : Γ.graph.degree u = 0) :
    Γ.posDegree u = 0 := by
  have := Γ.posDegree_le_degree u; omega

theorem negDegree_eq_zero_of_degree_eq_zero {u : V} (hu : Γ.graph.degree u = 0) :
    Γ.negDegree u = 0 := by
  have := Γ.negDegree_le_degree u; omega

theorem cast_signedDegree (u : V) :
    (Γ.signedDegree u : ℝ) = (Γ.posDegree u : ℝ) - (Γ.negDegree u : ℝ) := by
  rw [signedDegree_def]; push_cast; rfl

theorem cast_degree_sub_cast_signedDegree (u : V) :
    (Γ.graph.degree u : ℝ) - (Γ.signedDegree u : ℝ) = 2 * (Γ.negDegree u : ℝ) := by
  have hsum : (Γ.posDegree u : ℝ) + (Γ.negDegree u : ℝ) = (Γ.graph.degree u : ℝ) := by
    exact_mod_cast Γ.posDegree_add_negDegree_eq_degree u
  rw [cast_signedDegree]; linarith

/-- The minimum negative vertex degree `δ⁻(Γ)`. -/
def minNegDegree [Nonempty V] : ℕ :=
  Finset.univ.inf' Finset.univ_nonempty Γ.negDegree

/-- The maximum negative vertex degree `Δ⁻(Γ)`. -/
def maxNegDegree [Nonempty V] : ℕ :=
  Finset.univ.sup' Finset.univ_nonempty Γ.negDegree

theorem minNegDegree_def [Nonempty V] :
    Γ.minNegDegree = Finset.univ.inf' Finset.univ_nonempty Γ.negDegree := rfl

theorem maxNegDegree_def [Nonempty V] :
    Γ.maxNegDegree = Finset.univ.sup' Finset.univ_nonempty Γ.negDegree := rfl

theorem minNegDegree_le [Nonempty V] (u : V) : Γ.minNegDegree ≤ Γ.negDegree u :=
  Finset.inf'_le _ (Finset.mem_univ u)

theorem le_maxNegDegree [Nonempty V] (u : V) : Γ.negDegree u ≤ Γ.maxNegDegree :=
  Finset.le_sup' _ (Finset.mem_univ u)

theorem exists_negDegree_eq_minNegDegree [Nonempty V] :
    ∃ u : V, Γ.negDegree u = Γ.minNegDegree :=
  Finset.exists_mem_eq_inf' Finset.univ_nonempty Γ.negDegree |> fun ⟨u, _, hu⟩ ↦ ⟨u, hu.symm⟩

theorem exists_negDegree_eq_maxNegDegree [Nonempty V] :
    ∃ u : V, Γ.negDegree u = Γ.maxNegDegree :=
  Finset.exists_mem_eq_sup' Finset.univ_nonempty Γ.negDegree |> fun ⟨u, _, hu⟩ ↦ ⟨u, hu.symm⟩

/-- A signed graph is net-regular with net degree `s` if every vertex has signed degree `s`. -/
def IsNetRegular (s : ℤ) : Prop := ∀ u : V, Γ.signedDegree u = s

theorem isNetRegular_def (s : ℤ) : Γ.IsNetRegular s ↔ ∀ u : V, Γ.signedDegree u = s := Iff.rfl

/-- A signed graph is `(r, s)` co-regular if `Γ.graph` is `r`-regular and `Γ` is net-regular with
net degree `s`. -/
def IsCoregular (r : ℕ) (s : ℤ) : Prop :=
  Γ.graph.IsRegularOfDegree r ∧ Γ.IsNetRegular s

theorem isCoregular_def (r : ℕ) (s : ℤ) :
    Γ.IsCoregular r s ↔ Γ.graph.IsRegularOfDegree r ∧ Γ.IsNetRegular s := Iff.rfl

/-- A signed graph is complete co-regular with net degree `s` if it is `(card V - 1, s)`
co-regular. -/
def IsCompleteCoregular (s : ℤ) : Prop :=
  Γ.IsCoregular (Fintype.card V - 1) s

theorem isCompleteCoregular_def (s : ℤ) :
    Γ.IsCompleteCoregular s ↔ Γ.IsCoregular (Fintype.card V - 1) s := Iff.rfl

theorem IsCompleteCoregular.isUniversal {s : ℤ} (h : Γ.IsCompleteCoregular s) (u : V) :
    Γ.graph.IsUniversal u :=
  (Γ.graph.degree_eq_card_sub_one u).mp (h.1.degree_eq u)

theorem IsCompleteCoregular.negDegree_eq {s : ℤ} (h : Γ.IsCompleteCoregular s) :
    ∃ k : ℕ, ∀ u : V, Γ.negDegree u = k := by
  rcases isEmpty_or_nonempty V with hV | hV
  · exact ⟨0, fun u ↦ isEmptyElim u⟩
  · obtain ⟨u₀⟩ := hV
    refine ⟨Γ.negDegree u₀, fun u ↦ ?_⟩
    have hdu := h.1.degree_eq u
    have hdu₀ := h.1.degree_eq u₀
    have hsu := h.2 u
    have hsu₀ := h.2 u₀
    have hpu := Γ.posDegree_add_negDegree_eq_degree u
    have hpu₀ := Γ.posDegree_add_negDegree_eq_degree u₀
    rw [signedDegree_def] at hsu hsu₀
    omega

end SubgraphsAndDegrees

section Operations

variable {V : Type*}

/-- Sign-negated signed graph `-Γ`, flipping the sign of every edge. -/
def negate (Γ : SignedSimpleGraph V) : SignedSimpleGraph V where
  graph := Γ.graph
  sign e := Sign.flip (Γ.sign e)

theorem negate_def (Γ : SignedSimpleGraph V) :
    Γ.negate = ⟨Γ.graph, fun e ↦ Sign.flip (Γ.sign e)⟩ := rfl

@[simp, grind =]
theorem graph_negate (Γ : SignedSimpleGraph V) : Γ.negate.graph = Γ.graph := rfl

@[simp, grind =]
theorem sign_negate (Γ : SignedSimpleGraph V) (e : Sym2 V) :
    Γ.negate.sign e = Sign.flip (Γ.sign e) := rfl

instance instDecidableRelNegateGraphAdj (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] :
    DecidableRel Γ.negate.graph.Adj := ‹DecidableRel Γ.graph.Adj›

@[simp, grind =]
theorem posGraph_negate (Γ : SignedSimpleGraph V) : Γ.negate.posGraph = Γ.negGraph := by
  ext u v; simp only [posGraph_adj, graph_negate, sign_negate, negGraph_adj, and_congr_right_iff]
  intro _; cases Γ.sign s(u, v) <;> simp

@[simp, grind =]
theorem negGraph_negate (Γ : SignedSimpleGraph V) : Γ.negate.negGraph = Γ.posGraph := by
  ext u v; simp only [negGraph_adj, graph_negate, sign_negate, posGraph_adj, and_congr_right_iff]
  intro _; cases Γ.sign s(u, v) <;> simp

@[simp]
theorem negate_negate (Γ : SignedSimpleGraph V) : Γ.negate.negate = Γ := by
  ext <;> simp [negate_def]

/-- Switching a signed graph `Γ` by a vertex sign assignment `α : V → Graph.Sign`. -/
def switch (Γ : SignedSimpleGraph V) (α : V → Graph.Sign) : SignedSimpleGraph V where
  graph := Γ.graph
  sign := Sym2.lift ⟨fun u v ↦ Sign.mul (α u) (Sign.mul (Γ.sign s(u, v)) (α v)), fun u v ↦ by
    dsimp only
    rw [Sym2.eq_swap]
    cases α u <;> cases α v <;> cases Γ.sign s(v, u) <;> rfl⟩

theorem switch_def (Γ : SignedSimpleGraph V) (α : V → Graph.Sign) :
    Γ.switch α = ⟨Γ.graph, Sym2.lift ⟨fun u v ↦ Sign.mul (α u) (Sign.mul (Γ.sign s(u, v)) (α v)),
      fun u v ↦ by
        dsimp only
        rw [Sym2.eq_swap]
        cases α u <;> cases α v <;> cases Γ.sign s(v, u) <;> rfl⟩⟩ := rfl

@[simp, grind =]
theorem graph_switch (Γ : SignedSimpleGraph V) (α : V → Graph.Sign) :
    (Γ.switch α).graph = Γ.graph := rfl

@[simp, grind =]
theorem sign_switch_apply (Γ : SignedSimpleGraph V) (α : V → Graph.Sign) (u v : V) :
    (Γ.switch α).sign s(u, v) = Sign.mul (α u) (Sign.mul (Γ.sign s(u, v)) (α v)) := rfl

instance instDecidableRelSwitchGraphAdj (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj]
    (α : V → Graph.Sign) : DecidableRel (Γ.switch α).graph.Adj := ‹DecidableRel Γ.graph.Adj›

/-- Two signed graphs on the same vertex type are switching equivalent if they have the same
underlying graph and their signatures differ by a vertex switching on all edges. -/
def IsSwitchingEquiv (Γ₁ Γ₂ : SignedSimpleGraph V) : Prop :=
  Γ₁.graph = Γ₂.graph ∧
    ∃ α : V → Graph.Sign, ∀ ⦃u v : V⦄, Γ₁.graph.Adj u v →
      Γ₂.sign s(u, v) = (Γ₁.switch α).sign s(u, v)

theorem isSwitchingEquiv_def (Γ₁ Γ₂ : SignedSimpleGraph V) :
    Γ₁.IsSwitchingEquiv Γ₂ ↔ Γ₁.graph = Γ₂.graph ∧
      ∃ α : V → Graph.Sign, ∀ ⦃u v : V⦄, Γ₁.graph.Adj u v →
        Γ₂.sign s(u, v) = (Γ₁.switch α).sign s(u, v) := Iff.rfl

theorem isSwitchingEquiv_switch (Γ : SignedSimpleGraph V) (α : V → Graph.Sign) :
    Γ.IsSwitchingEquiv (Γ.switch α) :=
  ⟨rfl, α, fun _ _ _ ↦ rfl⟩

theorem IsSwitchingEquiv.refl (Γ : SignedSimpleGraph V) : Γ.IsSwitchingEquiv Γ :=
  ⟨rfl, fun _ ↦ .pos, fun _ _ _ ↦ by simp⟩

theorem IsSwitchingEquiv.symm {Γ₁ Γ₂ : SignedSimpleGraph V} (h : Γ₁.IsSwitchingEquiv Γ₂) :
    Γ₂.IsSwitchingEquiv Γ₁ := by
  obtain ⟨hG, α, hα⟩ := h
  refine ⟨hG.symm, α, fun u v huv ↦ ?_⟩
  rw [← hG] at huv
  have hs := hα huv
  simp only [sign_switch_apply] at hs ⊢
  rw [hs]
  cases α u <;> cases α v <;> cases Γ₁.sign s(u, v) <;> rfl

theorem IsSwitchingEquiv.trans {Γ₁ Γ₂ Γ₃ : SignedSimpleGraph V}
    (h₁₂ : Γ₁.IsSwitchingEquiv Γ₂) (h₂₃ : Γ₂.IsSwitchingEquiv Γ₃) :
    Γ₁.IsSwitchingEquiv Γ₃ := by
  obtain ⟨hG₁₂, α, hα⟩ := h₁₂
  obtain ⟨hG₂₃, β, hβ⟩ := h₂₃
  refine ⟨hG₁₂.trans hG₂₃, fun u ↦ Sign.mul (α u) (β u), fun u v huv ↦ ?_⟩
  have huv₂ : Γ₂.graph.Adj u v := hG₁₂ ▸ huv
  have h1 := hα huv
  have h2 := hβ huv₂
  simp only [sign_switch_apply] at h1 h2 ⊢
  rw [h2, h1]
  cases α u <;> cases α v <;> cases β u <;> cases β v <;> cases Γ₁.sign s(u, v) <;> rfl

/-- Vertex-deleted signed graph `Γ - v` on `{w : V // w ≠ v}`. -/
def deleteVertex (Γ : SignedSimpleGraph V) (v : V) : SignedSimpleGraph {w : V // w ≠ v} where
  graph := Γ.graph.comap Subtype.val
  sign e := Γ.sign (e.map Subtype.val)

theorem deleteVertex_def (Γ : SignedSimpleGraph V) (v : V) :
    Γ.deleteVertex v = ⟨Γ.graph.comap Subtype.val, fun e ↦ Γ.sign (e.map Subtype.val)⟩ := rfl

@[simp, grind =]
theorem deleteVertex_adj (Γ : SignedSimpleGraph V) (v : V) (w₁ w₂ : {w : V // w ≠ v}) :
    (Γ.deleteVertex v).graph.Adj w₁ w₂ ↔ Γ.graph.Adj w₁.1 w₂.1 := Iff.rfl

@[simp, grind =]
theorem deleteVertex_sign (Γ : SignedSimpleGraph V) (v : V) (w₁ w₂ : {w : V // w ≠ v}) :
    (Γ.deleteVertex v).sign s(w₁, w₂) = Γ.sign s(w₁.1, w₂.1) := rfl

instance instDecidableRelDeleteVertexAdj (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj]
    (v : V) : DecidableRel (Γ.deleteVertex v).graph.Adj :=
  fun _ _ ↦ inferInstanceAs (Decidable (Γ.graph.Adj _ _))

/-- Edge-deleted signed graph `Γ - uv`. -/
def deleteEdge (Γ : SignedSimpleGraph V) (u v : V) : SignedSimpleGraph V where
  graph := Γ.graph.deleteEdges {s(u, v)}
  sign := Γ.sign

theorem deleteEdge_def (Γ : SignedSimpleGraph V) (u v : V) :
    Γ.deleteEdge u v = ⟨Γ.graph.deleteEdges {s(u, v)}, Γ.sign⟩ := rfl

@[simp, grind =]
theorem deleteEdge_adj (Γ : SignedSimpleGraph V) (u v x y : V) :
    (Γ.deleteEdge u v).graph.Adj x y ↔ Γ.graph.Adj x y ∧ s(x, y) ≠ s(u, v) := by
  simp [deleteEdge_def, SimpleGraph.deleteEdges_adj]

@[simp, grind =]
theorem deleteEdge_sign (Γ : SignedSimpleGraph V) (u v : V) :
    (Γ.deleteEdge u v).sign = Γ.sign := rfl

instance instDecidableRelDeleteEdgeAdj [DecidableEq V] (Γ : SignedSimpleGraph V)
    [DecidableRel Γ.graph.Adj] (u v : V) : DecidableRel (Γ.deleteEdge u v).graph.Adj :=
  fun x y ↦ decidable_of_iff' _ (Γ.deleteEdge_adj u v x y)

/-- Allowable contraction condition of Atay–Tuncel: `a ≠ b` and every common neighbor `t` of `a`
and `b` has `σ(ta) = σ(tb)`. -/
def IsAllowableContraction (Γ : SignedSimpleGraph V) (a b : V) : Prop :=
  a ≠ b ∧ ∀ t : V, Γ.graph.Adj t a → Γ.graph.Adj t b → Γ.sign s(t, a) = Γ.sign s(t, b)

theorem isAllowableContraction_def (Γ : SignedSimpleGraph V) (a b : V) :
    Γ.IsAllowableContraction a b ↔
      a ≠ b ∧ ∀ t : V, Γ.graph.Adj t a → Γ.graph.Adj t b → Γ.sign s(t, a) = Γ.sign s(t, b) :=
  Iff.rfl

theorem IsAllowableContraction.of_disjoint_neighborSet (Γ : SignedSimpleGraph V) {a b : V}
    (hne : a ≠ b) (hdisj : Disjoint (Γ.graph.neighborSet a) (Γ.graph.neighborSet b)) :
    Γ.IsAllowableContraction a b :=
  ⟨hne, fun t hta htb ↦
    (Set.disjoint_left.mp hdisj ((Γ.graph.mem_neighborSet a t).mpr hta.symm)
      ((Γ.graph.mem_neighborSet b t).mpr htb.symm)).elim⟩

/-- Contraction `Γ / {a, b}` replacing distinct vertices `a, b` with a new vertex `none` joined
to `(N(a) ∪ N(b)) \ {a, b}`. -/
def contract (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V) :
    SignedSimpleGraph (Option {w : V // w ≠ a ∧ w ≠ b}) where
  graph :=
    { Adj := fun x y ↦ match x, y with
        | none, none => False
        | none, some w => Γ.graph.Adj w.1 a ∨ Γ.graph.Adj w.1 b
        | some w, none => Γ.graph.Adj w.1 a ∨ Γ.graph.Adj w.1 b
        | some w₁, some w₂ => Γ.graph.Adj w₁.1 w₂.1
      symm := ⟨fun x y h ↦ by
        rcases x with _ | w₁ <;> rcases y with _ | w₂
        · exact h
        · exact h
        · exact h
        · exact h.symm⟩
      loopless := ⟨fun x h ↦ by
        rcases x with _ | w
        · exact h
        · exact Γ.graph.loopless.irrefl w.1 h⟩ }
  sign := Sym2.lift ⟨fun x y ↦ match x, y with
      | none, none => .pos
      | none, some w => if Γ.graph.Adj w.1 a then Γ.sign s(w.1, a) else Γ.sign s(w.1, b)
      | some w, none => if Γ.graph.Adj w.1 a then Γ.sign s(w.1, a) else Γ.sign s(w.1, b)
      | some w₁, some w₂ => Γ.sign s(w₁.1, w₂.1),
    fun x y ↦ by
      dsimp only
      rcases x with _ | w₁ <;> rcases y with _ | w₂ <;> simp [Sym2.eq_swap]⟩

@[grind =]
theorem contract_adj_none_none (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V) :
    (Γ.contract a b).graph.Adj none none ↔ False := Iff.rfl

@[simp, grind =]
theorem contract_adj_none_some (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (w : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).graph.Adj none (some w) ↔ Γ.graph.Adj w.1 a ∨ Γ.graph.Adj w.1 b := Iff.rfl

@[simp, grind =]
theorem contract_adj_some_none (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (w : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).graph.Adj (some w) none ↔ Γ.graph.Adj w.1 a ∨ Γ.graph.Adj w.1 b := Iff.rfl

@[simp, grind =]
theorem contract_adj_some_some (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (w₁ w₂ : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).graph.Adj (some w₁) (some w₂) ↔ Γ.graph.Adj w₁.1 w₂.1 := Iff.rfl

@[simp, grind =]
theorem contract_sign_none_some (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (w : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).sign s(none, some w) =
      if Γ.graph.Adj w.1 a then Γ.sign s(w.1, a) else Γ.sign s(w.1, b) := rfl

@[simp, grind =]
theorem contract_sign_some_none (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (w : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).sign s(some w, none) =
      if Γ.graph.Adj w.1 a then Γ.sign s(w.1, a) else Γ.sign s(w.1, b) := rfl

@[simp, grind =]
theorem contract_sign_some_some (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj] (a b : V)
    (w₁ w₂ : {w : V // w ≠ a ∧ w ≠ b}) :
    (Γ.contract a b).sign s(some w₁, some w₂) = Γ.sign s(w₁.1, w₂.1) := rfl

instance instDecidableRelContractAdj (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj]
    (a b : V) : DecidableRel (Γ.contract a b).graph.Adj
  | none, none => decidable_of_iff' _ (Γ.contract_adj_none_none a b)
  | none, some w => decidable_of_iff' _ (Γ.contract_adj_none_some a b w)
  | some w, none => decidable_of_iff' _ (Γ.contract_adj_some_none a b w)
  | some w₁, some w₂ => decidable_of_iff' _ (Γ.contract_adj_some_some a b w₁ w₂)

/-- Sign-preserving graph isomorphism between two signed simple graphs. -/
structure Iso {W : Type*} (Γ₁ : SignedSimpleGraph V) (Γ₂ : SignedSimpleGraph W) where
  /-- Underlying bijection on vertex sets. -/
  toEquiv : V ≃ W
  /-- Adjacency preservation. -/
  map_rel_iff' : ∀ {a b : V}, Γ₂.graph.Adj (toEquiv a) (toEquiv b) ↔ Γ₁.graph.Adj a b
  /-- Edge-sign preservation. -/
  map_sign' : ∀ {a b : V}, Γ₁.graph.Adj a b →
    Γ₂.sign s(toEquiv a, toEquiv b) = Γ₁.sign s(a, b)

/-- Underlying unsigned simple graph isomorphism induced by `SignedSimpleGraph.Iso`. -/
def Iso.toGraphIso {W : Type*} {Γ₁ : SignedSimpleGraph V} {Γ₂ : SignedSimpleGraph W}
    (e : Γ₁.Iso Γ₂) : Γ₁.graph ≃g Γ₂.graph where
  toEquiv := e.toEquiv
  map_rel_iff' := e.map_rel_iff'

/-- Inverse of a signed graph isomorphism. -/
def Iso.symm {W : Type*} {Γ₁ : SignedSimpleGraph V} {Γ₂ : SignedSimpleGraph W}
    (e : Γ₁.Iso Γ₂) : Γ₂.Iso Γ₁ where
  toEquiv := e.toEquiv.symm
  map_rel_iff' {a b} := by
    simpa only [Equiv.apply_symm_apply] using (e.map_rel_iff' (a := e.toEquiv.symm a)
      (b := e.toEquiv.symm b)).symm
  map_sign' {a b} hab := by
    have hab₁ : Γ₁.graph.Adj (e.toEquiv.symm a) (e.toEquiv.symm b) := by
      rw [← e.map_rel_iff']; simpa only [Equiv.apply_symm_apply] using hab
    simpa only [Equiv.apply_symm_apply] using (e.map_sign' hab₁).symm

end Operations

section AdjMatrix

variable {V : Type*} (Γ : SignedSimpleGraph V) [DecidableRel Γ.graph.Adj]

/-- The signed adjacency matrix `A(Γ)` whose `(u, v)` entry is `σ(uv)` if `u ~ v` and `0`
otherwise. -/
def adjMatrix : Matrix V V ℝ :=
  Matrix.of fun u v ↦ if Γ.graph.Adj u v then Sign.toReal (Γ.sign s(u, v)) else 0

theorem adjMatrix_def :
    Γ.adjMatrix = Matrix.of fun u v ↦ if Γ.graph.Adj u v then Sign.toReal (Γ.sign s(u, v)) else 0 :=
  rfl

@[simp, grind =]
theorem adjMatrix_apply (u v : V) :
    Γ.adjMatrix u v = if Γ.graph.Adj u v then Sign.toReal (Γ.sign s(u, v)) else 0 := rfl

theorem isSymm_adjMatrix : Γ.adjMatrix.IsSymm := by
  ext u v
  simp only [transpose_apply, adjMatrix_apply, Sym2.eq_swap]
  rw [if_congr (Γ.graph.adj_comm v u) rfl rfl]

theorem isHermitian_adjMatrix : Γ.adjMatrix.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Γ.isSymm_adjMatrix]

/-- `A(Γ) = A(G^+) - A(G^-)`. -/
theorem adjMatrix_eq_pos_sub_neg :
    Γ.adjMatrix = Γ.posGraph.adjMatrix ℝ - Γ.negGraph.adjMatrix ℝ := by
  ext u v
  simp only [adjMatrix_apply, Matrix.sub_apply, SimpleGraph.adjMatrix_apply, posGraph_adj,
    negGraph_adj]
  by_cases hadj : Γ.graph.Adj u v
  · cases Γ.sign s(u, v) <;> simp [hadj]
  · simp [hadj]

end AdjMatrix

section Matrices

variable {V : Type*} [Fintype V] [DecidableEq V] (Γ : SignedSimpleGraph V)
  [DecidableRel Γ.graph.Adj]

/-- The signed Laplacian matrix `L(Γ) = D(Γ) - A(Γ)`. -/
def lapMatrix : Matrix V V ℝ := Γ.graph.degMatrix ℝ - Γ.adjMatrix

theorem lapMatrix_def : Γ.lapMatrix = Γ.graph.degMatrix ℝ - Γ.adjMatrix := rfl

theorem isSymm_lapMatrix : Γ.lapMatrix.IsSymm :=
  (Γ.graph.isSymm_degMatrix ℝ).sub Γ.isSymm_adjMatrix

theorem isHermitian_lapMatrix : Γ.lapMatrix.IsHermitian :=
  (Γ.graph.isHermitian_degMatrix ℝ).sub Γ.isHermitian_adjMatrix

/-- `L(Γ) = L(G^+) + Q(G^-)`, where `Q(G^-)` is the signless Laplacian of the negative
subgraph. -/
theorem lapMatrix_eq_pos_add_signless_neg :
    Γ.lapMatrix = Γ.posGraph.lapMatrix ℝ + Γ.negGraph.signlessLapMatrix ℝ := by
  rw [lapMatrix_def, Γ.adjMatrix_eq_pos_sub_neg, SimpleGraph.lapMatrix,
    SimpleGraph.signlessLapMatrix_def]
  have hdeg : Γ.graph.degMatrix ℝ = Γ.posGraph.degMatrix ℝ + Γ.negGraph.degMatrix ℝ := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [degMatrix, Matrix.add_apply, Matrix.diagonal_apply_eq]
      exact_mod_cast (Γ.posDegree_add_negDegree_eq_degree u).symm
    · simp [degMatrix, huv]
  rw [hdeg]
  abel

/-- Every signed graph Laplacian matrix is positive semidefinite. -/
theorem posSemidef_lapMatrix : Γ.lapMatrix.PosSemidef := by
  rw [Γ.lapMatrix_eq_pos_add_signless_neg]
  exact (Γ.posGraph.posSemidef_lapMatrix ℝ).add Γ.negGraph.posSemidef_signlessLapMatrix

/-- Half-sum quadratic-form identity `x ⬝ᵥ L(Γ) *ᵥ x = (1/2) ∑_{u ~ v} (x_u - σ(uv) x_v)^2`. -/
theorem dotProduct_lapMatrix_mulVec_eq_half_sum (x : V → ℝ) :
    x ⬝ᵥ Γ.lapMatrix *ᵥ x =
      2⁻¹ * ∑ u : V, ∑ v : V,
        if Γ.graph.Adj u v then (x u - Sign.toReal (Γ.sign s(u, v)) * x v) ^ 2 else 0 := by
  rw [Γ.lapMatrix_eq_pos_add_signless_neg, Matrix.add_mulVec, dotProduct_add,
    Γ.posGraph.dotProduct_lapMatrix_mulVec_eq_half_sum,
    Γ.negGraph.dotProduct_signlessLapMatrix_mulVec, div_eq_inv_mul,
    ← mul_add, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun u _ ↦ ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  simp only [posGraph_adj, negGraph_adj]
  by_cases hadj : Γ.graph.Adj u v
  · cases Γ.sign s(u, v) <;> simp [hadj]
  · simp [hadj]

/-- The signed net-Laplacian matrix `N(Γ) = D^±(Γ) - A(Γ)`. -/
def netLapMatrix : Matrix V V ℝ :=
  Matrix.diagonal (fun u ↦ (Γ.signedDegree u : ℝ)) - Γ.adjMatrix

theorem netLapMatrix_def :
    Γ.netLapMatrix = Matrix.diagonal (fun u ↦ (Γ.signedDegree u : ℝ)) - Γ.adjMatrix := rfl

theorem isSymm_netLapMatrix : Γ.netLapMatrix.IsSymm :=
  (Matrix.isSymm_diagonal _).sub Γ.isSymm_adjMatrix

theorem isHermitian_netLapMatrix : Γ.netLapMatrix.IsHermitian :=
  (Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ star_trivial _).sub Γ.isHermitian_adjMatrix

/-- `N(Γ) = L(G^+) - L(G^-)`. -/
theorem netLapMatrix_eq_pos_sub_neg :
    Γ.netLapMatrix = Γ.posGraph.lapMatrix ℝ - Γ.negGraph.lapMatrix ℝ := by
  rw [netLapMatrix_def, Γ.adjMatrix_eq_pos_sub_neg, SimpleGraph.lapMatrix, SimpleGraph.lapMatrix]
  have hdeg :
      Matrix.diagonal (fun u ↦ (Γ.signedDegree u : ℝ)) =
        Γ.posGraph.degMatrix ℝ - Γ.negGraph.degMatrix ℝ := by
    ext u v
    by_cases huv : u = v
    · subst huv
      simp only [Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq]
      exact Γ.cast_signedDegree u
    · simp [degMatrix, huv]
  rw [hdeg]
  abel

/-- Fundamental relation `L(Γ) - N(Γ) = 2 D^-(Γ)`. -/
theorem lapMatrix_sub_netLapMatrix :
    Γ.lapMatrix - Γ.netLapMatrix = 2 • Matrix.diagonal (fun u ↦ (Γ.negDegree u : ℝ)) := by
  rw [lapMatrix_def, netLapMatrix_def]
  ext u v
  by_cases huv : u = v
  · subst huv
    simp only [Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq, Matrix.smul_apply,
      nsmul_eq_mul, Nat.cast_ofNat]
    have hdeg := Γ.cast_degree_sub_cast_signedDegree u
    linarith
  · simp [degMatrix, huv]

/-- `L(Γ) = N(Γ) + 2 D^-(Γ)`. -/
theorem lapMatrix_eq_netLapMatrix_add_two_negDeg :
    Γ.lapMatrix = Γ.netLapMatrix + Matrix.diagonal (fun u ↦ 2 * (Γ.negDegree u : ℝ)) := by
  have h := Γ.lapMatrix_sub_netLapMatrix
  ext u v
  have huv := congrFun (congrFun h u) v
  simp only [Matrix.sub_apply, Matrix.smul_apply, nsmul_eq_mul, Nat.cast_ofNat, Matrix.add_apply,
    Matrix.diagonal_apply] at huv ⊢
  split_ifs at huv ⊢ <;> linarith

/-- Quadratic form of the net-Laplacian:
`x ⬝ᵥ N(Γ) *ᵥ x = x ⬝ᵥ L(G^+) *ᵥ x - x ⬝ᵥ L(G^-) *ᵥ x`. -/
theorem dotProduct_netLapMatrix_mulVec_eq_pos_sub_neg (x : V → ℝ) :
    x ⬝ᵥ Γ.netLapMatrix *ᵥ x =
      x ⬝ᵥ Γ.posGraph.lapMatrix ℝ *ᵥ x - x ⬝ᵥ Γ.negGraph.lapMatrix ℝ *ᵥ x := by
  rw [Γ.netLapMatrix_eq_pos_sub_neg, Matrix.sub_mulVec, dotProduct_sub]

/-- Quadratic-form relation `x ⬝ᵥ N(Γ) *ᵥ x = x ⬝ᵥ L(Γ) *ᵥ x - 2 ∑_u d_u^- x_u^2`. -/
theorem dotProduct_netLapMatrix_mulVec_eq_lap_sub (x : V → ℝ) :
    x ⬝ᵥ Γ.netLapMatrix *ᵥ x =
      x ⬝ᵥ Γ.lapMatrix *ᵥ x - 2 * ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 := by
  have h := congrArg (fun M : Matrix V V ℝ ↦ x ⬝ᵥ M *ᵥ x) Γ.lapMatrix_sub_netLapMatrix
  rw [Matrix.sub_mulVec, dotProduct_sub, smul_mulVec, dotProduct_smul, nsmul_eq_mul,
    Nat.cast_ofNat] at h
  have hdiag : x ⬝ᵥ (Matrix.diagonal fun u ↦ (Γ.negDegree u : ℝ)) *ᵥ x =
      ∑ u : V, (Γ.negDegree u : ℝ) * x u ^ 2 := by
    simp only [dotProduct, mulVec_diagonal]
    refine Finset.sum_congr rfl fun u _ ↦ by ring
  rw [hdiag] at h
  linarith

omit [DecidableEq V] in
private lemma degree_eq_of_adj_iff {G H : SimpleGraph V} [DecidableRel G.Adj]
    [DecidableRel H.Adj] (h : ∀ a b, G.Adj a b ↔ H.Adj a b) (u : V) :
    G.degree u = H.degree u := by
  rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
  congr 1; ext v; simp [mem_neighborFinset, h u v]

omit [DecidableEq V] in
private lemma posDegree_negate (u : V) : Γ.negate.posDegree u = Γ.negDegree u := by
  rw [posDegree_def, negDegree_def]
  exact degree_eq_of_adj_iff (fun a b ↦ by
    simp only [posGraph_adj, graph_negate, sign_negate, negGraph_adj]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by cases hs : Γ.sign s(a, b) <;> simp_all⟩) u

omit [DecidableEq V] in
private lemma negDegree_negate (u : V) : Γ.negate.negDegree u = Γ.posDegree u := by
  rw [negDegree_def, posDegree_def]
  exact degree_eq_of_adj_iff (fun a b ↦ by
    simp only [negGraph_adj, graph_negate, sign_negate, posGraph_adj]
    constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by cases hs : Γ.sign s(a, b) <;> simp_all⟩) u

/-- Sign negation negates the net-Laplacian matrix: `N(-Γ) = -N(Γ)`. -/
theorem netLapMatrix_negate : Γ.negate.netLapMatrix = -Γ.netLapMatrix := by
  ext u v
  simp only [Matrix.neg_apply, netLapMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply,
    adjMatrix_apply, graph_negate, sign_negate, Sign.toReal_flip]
  by_cases huv : u = v
  · subst huv
    simp [cast_signedDegree, posDegree_negate, negDegree_negate]
  · by_cases hadj : Γ.graph.Adj u v <;> simp [huv, hadj]

/-- Universal Laplacian quadratic-form bound `x ⬝ᵥ L(H) *ᵥ x ≤ |V| (x ⬝ᵥ x)` for any simple
graph `H`. -/
theorem dotProduct_simpleGraph_lapMatrix_mulVec_le (H : SimpleGraph V) [DecidableRel H.Adj]
    (x : V → ℝ) :
    x ⬝ᵥ H.lapMatrix ℝ *ᵥ x ≤ (Fintype.card V : ℝ) * (x ⬝ᵥ x) := by
  rw [H.dotProduct_lapMatrix_mulVec_eq_half_sum]
  have h1 :
      ∑ u : V, ∑ v : V, (if H.Adj u v then (x u - x v) ^ 2 else 0) ≤
        ∑ u : V, ∑ v : V, (x u - x v) ^ 2 :=
    Finset.sum_le_sum fun u _ ↦ Finset.sum_le_sum fun v _ ↦ by
      split_ifs
      · exact le_rfl
      · exact sq_nonneg _
  have h2 : ∑ u : V, ∑ v : V, (x u - x v) ^ 2 =
      2 * (Fintype.card V : ℝ) * (x ⬝ᵥ x) - 2 * (∑ u : V, x u) ^ 2 := by
    have hexp : ∀ u v : V, (x u - x v) ^ 2 = x u * x u + x v * x v - 2 * (x u * x v) :=
      fun u v ↦ by ring
    simp_rw [hexp, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, ← Finset.mul_sum, ← Finset.sum_mul, dotProduct]
    ring
  nlinarith [sq_nonneg (∑ u : V, x u)]

/-- Universal net-Laplacian quadratic-form enclosure:
`-|V| (x ⬝ᵥ x) ≤ x ⬝ᵥ N(Γ) *ᵥ x ≤ |V| (x ⬝ᵥ x)`. -/
theorem dotProduct_netLapMatrix_mulVec_bounds (x : V → ℝ) :
    -(Fintype.card V : ℝ) * (x ⬝ᵥ x) ≤ x ⬝ᵥ Γ.netLapMatrix *ᵥ x ∧
      x ⬝ᵥ Γ.netLapMatrix *ᵥ x ≤ (Fintype.card V : ℝ) * (x ⬝ᵥ x) := by
  rw [Γ.dotProduct_netLapMatrix_mulVec_eq_pos_sub_neg]
  have hp0 : 0 ≤ x ⬝ᵥ Γ.posGraph.lapMatrix ℝ *ᵥ x := by
    simpa only [star_trivial] using (Γ.posGraph.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  have hn0 : 0 ≤ x ⬝ᵥ Γ.negGraph.lapMatrix ℝ *ᵥ x := by
    simpa only [star_trivial] using (Γ.negGraph.posSemidef_lapMatrix ℝ).dotProduct_mulVec_nonneg x
  have hp_le := dotProduct_simpleGraph_lapMatrix_mulVec_le Γ.posGraph x
  have hn_le := dotProduct_simpleGraph_lapMatrix_mulVec_le Γ.negGraph x
  exact ⟨by linarith, by linarith⟩

/-- The normalized net-Laplacian matrix `N̄(Γ) = D(Γ)^{-1/2} N(Γ) D(Γ)^{-1/2}` using the
Moore–Penrose diagonal convention at isolated vertices. -/
noncomputable def normNetLapMatrix : Matrix V V ℝ :=
  Γ.graph.invSqrtDegMatrix * Γ.netLapMatrix * Γ.graph.invSqrtDegMatrix

theorem normNetLapMatrix_def :
    Γ.normNetLapMatrix =
      Γ.graph.invSqrtDegMatrix * Γ.netLapMatrix * Γ.graph.invSqrtDegMatrix := rfl

theorem isSymm_normNetLapMatrix : Γ.normNetLapMatrix.IsSymm := by
  rw [normNetLapMatrix_def, IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Γ.graph.isSymm_invSqrtDegMatrix.eq, Γ.isSymm_netLapMatrix.eq, Matrix.mul_assoc]

theorem isHermitian_normNetLapMatrix : Γ.normNetLapMatrix.IsHermitian := by
  rw [IsHermitian, conjTranspose_eq_transpose_of_trivial, Γ.isSymm_normNetLapMatrix]

theorem normNetLapMatrix_apply_self (u : V) :
    Γ.normNetLapMatrix u u =
      if Γ.graph.degree u = 0 then 0
      else (Γ.signedDegree u : ℝ) / (Γ.graph.degree u : ℝ) := by
  rw [normNetLapMatrix_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hdeg : Γ.graph.degree u = 0
  · simp [hdeg]
  · have hpos : (0 : ℝ) < Γ.graph.degree u := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hdeg)
    have hsq : Real.sqrt (Γ.graph.degree u) * Real.sqrt (Γ.graph.degree u) = Γ.graph.degree u :=
      Real.mul_self_sqrt hpos.le
    simp only [hdeg, ↓reduceIte, netLapMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply_eq,
      adjMatrix_apply, Γ.graph.loopless.irrefl u, sub_zero]
    rw [mul_assoc, mul_left_comm _ (Γ.signedDegree u : ℝ), ← mul_inv, hsq]
    ring

theorem normNetLapMatrix_apply_of_adj {u v : V} (h : Γ.graph.Adj u v) :
    Γ.normNetLapMatrix u v =
      -Sign.toReal (Γ.sign s(u, v)) / Real.sqrt ((Γ.graph.degree u : ℝ) * Γ.graph.degree v) := by
  rw [normNetLapMatrix_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp only [netLapMatrix_def, Matrix.sub_apply, Matrix.diagonal_apply_ne _ h.ne, adjMatrix_apply,
    h, ↓reduceIte, zero_sub]
  rw [Real.sqrt_mul (Nat.cast_nonneg _)]
  ring

theorem normNetLapMatrix_apply_of_ne_not_adj {u v : V} (hne : u ≠ v) (hnadj : ¬Γ.graph.Adj u v) :
    Γ.normNetLapMatrix u v = 0 := by
  rw [normNetLapMatrix_def, invSqrtDegMatrix_def, Matrix.mul_diagonal, Matrix.diagonal_mul]
  simp [netLapMatrix_def, hne, adjMatrix_apply, hnadj]

/-- Sign negation negates the normalized net-Laplacian: `N̄(-Γ) = -N̄(Γ)`. -/
theorem normNetLapMatrix_negate : Γ.negate.normNetLapMatrix = -Γ.normNetLapMatrix := by
  have hdeg_eq : ∀ u : V, Γ.negate.graph.degree u = Γ.graph.degree u :=
    degree_eq_of_adj_iff fun _ _ ↦ Iff.rfl
  ext u v
  simp only [Matrix.neg_apply]
  by_cases huv : u = v
  · subst huv
    rw [Γ.negate.normNetLapMatrix_apply_self, Γ.normNetLapMatrix_apply_self, hdeg_eq u]
    by_cases hdeg : Γ.graph.degree u = 0
    · simp [hdeg]
    · simp only [hdeg, ↓reduceIte, cast_signedDegree, posDegree_negate, negDegree_negate]
      ring
  · by_cases hadj : Γ.graph.Adj u v
    · have hadj' : Γ.negate.graph.Adj u v := hadj
      rw [Γ.negate.normNetLapMatrix_apply_of_adj hadj', Γ.normNetLapMatrix_apply_of_adj hadj,
        hdeg_eq u, hdeg_eq v, sign_negate, Sign.toReal_flip]
      ring
    · have hadj' : ¬Γ.negate.graph.Adj u v := hadj
      rw [Γ.negate.normNetLapMatrix_apply_of_ne_not_adj huv hadj',
        Γ.normNetLapMatrix_apply_of_ne_not_adj huv hadj, neg_zero]

/-- Quadratic form of the normalized net-Laplacian:
`y ⬝ᵥ N̄(Γ) *ᵥ y = (D^{-1/2} y) ⬝ᵥ N(Γ) *ᵥ (D^{-1/2} y)`. -/
theorem dotProduct_normNetLapMatrix_mulVec (y : V → ℝ) :
    y ⬝ᵥ Γ.normNetLapMatrix *ᵥ y =
      (Γ.graph.invSqrtDegMatrix *ᵥ y) ⬝ᵥ Γ.netLapMatrix *ᵥ (Γ.graph.invSqrtDegMatrix *ᵥ y) := by
  rw [normNetLapMatrix_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec, dotProduct_mulVec,
    ← mulVec_transpose, Γ.graph.isSymm_invSqrtDegMatrix.eq]

/-- Unconditional degree-scaling congruence `D^{1/2} N̄(Γ) D^{1/2} = N(Γ)`, valid even in the
presence of isolated vertices. -/
theorem sqrtDegMatrix_mul_normNetLapMatrix_mul_sqrtDegMatrix :
    Γ.graph.sqrtDegMatrix * Γ.normNetLapMatrix * Γ.graph.sqrtDegMatrix = Γ.netLapMatrix := by
  have h1 : Γ.graph.sqrtDegMatrix * Γ.normNetLapMatrix * Γ.graph.sqrtDegMatrix =
      (Γ.graph.sqrtDegMatrix * Γ.graph.invSqrtDegMatrix) * Γ.netLapMatrix *
        (Γ.graph.invSqrtDegMatrix * Γ.graph.sqrtDegMatrix) := by
    rw [normNetLapMatrix_def]; simp only [Matrix.mul_assoc]
  rw [h1, Γ.graph.sqrtDegMatrix_mul_invSqrtDegMatrix, Γ.graph.invSqrtDegMatrix_mul_sqrtDegMatrix]
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    by_cases hdeg : Γ.graph.degree u = 0
    · have hp := Γ.posDegree_eq_zero_of_degree_eq_zero hdeg
      have hn := Γ.negDegree_eq_zero_of_degree_eq_zero hdeg
      simp [hdeg, netLapMatrix_def, signedDegree_def, hp, hn, adjMatrix_apply]
    · simp [hdeg]
  · by_cases hadj : Γ.graph.Adj u v
    · have hu : Γ.graph.degree u ≠ 0 := by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨v, (Γ.graph.mem_neighborFinset u v).mpr hadj⟩).ne'
      have hv : Γ.graph.degree v ≠ 0 := by
        rw [← card_neighborFinset_eq_degree]
        exact (Finset.card_pos.mpr ⟨u, (Γ.graph.mem_neighborFinset v u).mpr hadj.symm⟩).ne'
      simp [hu, hv]
    · simp [netLapMatrix_def, huv, adjMatrix_apply, hadj]

/-- Change-of-variables quadratic-form identity
`(D^{1/2} x) ⬝ᵥ N̄(Γ) *ᵥ (D^{1/2} x) = x ⬝ᵥ N(Γ) *ᵥ x`, valid unconditionally even when `Γ` has
isolated vertices. -/
theorem dotProduct_normNetLapMatrix_mulVec_sqrtDeg (x : V → ℝ) :
    (Γ.graph.sqrtDegMatrix *ᵥ x) ⬝ᵥ Γ.normNetLapMatrix *ᵥ (Γ.graph.sqrtDegMatrix *ᵥ x) =
      x ⬝ᵥ Γ.netLapMatrix *ᵥ x := by
  calc (Γ.graph.sqrtDegMatrix *ᵥ x) ⬝ᵥ Γ.normNetLapMatrix *ᵥ (Γ.graph.sqrtDegMatrix *ᵥ x)
      = (x ᵥ* Γ.graph.sqrtDegMatrixᵀ) ⬝ᵥ Γ.normNetLapMatrix *ᵥ (Γ.graph.sqrtDegMatrix *ᵥ x) := by
        rw [vecMul_transpose]
    _ = (x ᵥ* Γ.graph.sqrtDegMatrix) ⬝ᵥ Γ.normNetLapMatrix *ᵥ (Γ.graph.sqrtDegMatrix *ᵥ x) := by
        rw [Γ.graph.isSymm_sqrtDegMatrix.eq]
    _ = x ⬝ᵥ (Γ.graph.sqrtDegMatrix *ᵥ (Γ.normNetLapMatrix *ᵥ (Γ.graph.sqrtDegMatrix *ᵥ x))) := by
        rw [← dotProduct_mulVec]
    _ = x ⬝ᵥ ((Γ.graph.sqrtDegMatrix * Γ.normNetLapMatrix * Γ.graph.sqrtDegMatrix) *ᵥ x) := by
        rw [mulVec_mulVec, mulVec_mulVec, Matrix.mul_assoc]
    _ = x ⬝ᵥ Γ.netLapMatrix *ᵥ x := by
        rw [Γ.sqrtDegMatrix_mul_normNetLapMatrix_mul_sqrtDegMatrix]

/-- Switching by `α` conjugates `L(Γ)` by `diagonal (fun u ↦ Sign.toReal (α u))`. -/
theorem lapMatrix_switch (α : V → Graph.Sign) :
    (Γ.switch α).lapMatrix =
      Matrix.diagonal (fun u ↦ Sign.toReal (α u)) * Γ.lapMatrix *
        Matrix.diagonal (fun u ↦ Sign.toReal (α u)) := by
  have hdeg : ∀ u : V, (Γ.switch α).graph.degree u = Γ.graph.degree u :=
    degree_eq_of_adj_iff fun _ _ ↦ Iff.rfl
  ext u v
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases huv : u = v
  · subst huv
    simp only [lapMatrix_def, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_eq,
      adjMatrix_apply, (Γ.switch α).graph.loopless.irrefl u, Γ.graph.loopless.irrefl u,
      ↓reduceIte, sub_zero, hdeg u]
    rw [mul_assoc, mul_comm (Sign.toReal (α u)) _, mul_assoc, Sign.toReal_mul_self, mul_one]
  · simp only [lapMatrix_def, Matrix.sub_apply, degMatrix, Matrix.diagonal_apply_ne _ huv,
      adjMatrix_apply, zero_sub, graph_switch]
    by_cases hadj : Γ.graph.Adj u v
    · simp only [hadj, ↓reduceIte, sign_switch_apply, Sign.toReal_mul]
      ring
    · simp [hadj]

/-- Switching preserves the ascending Laplacian eigenvalues of a signed simple graph. -/
theorem eigenvaluesInc_lapMatrix_switch (α : V → Graph.Sign) (i : Fin (Fintype.card V)) :
    (Γ.switch α).isHermitian_lapMatrix.eigenvaluesInc i =
      Γ.isHermitian_lapMatrix.eigenvaluesInc i := by
  let U : Matrix V V ℝ := Matrix.diagonal fun u ↦ Sign.toReal (α u)
  have hU : Uᴴ * U = 1 := by
    rw [conjTranspose_eq_transpose_of_trivial, (isSymm_diagonal _).eq, diagonal_mul_diagonal]
    ext u v
    by_cases huv : u = v
    · subst huv; simp
    · simp [huv]
  have hmat : (Γ.switch α).lapMatrix = Uᴴ * Γ.lapMatrix * U := by
    rw [lapMatrix_switch, conjTranspose_eq_transpose_of_trivial, (isSymm_diagonal _).eq]
  rw [IsHermitian.eigenvaluesInc_congr hmat (Γ.switch α).isHermitian_lapMatrix
    (isHermitian_conjTranspose_mul_mul U Γ.isHermitian_lapMatrix)]
  exact Γ.isHermitian_lapMatrix.eigenvaluesInc_conjTranspose_mul_mul_of_unitary hU i

/-- Switching-equivalent signed simple graphs have identical ascending Laplacian eigenvalues. -/
theorem IsSwitchingEquiv.eigenvaluesInc_lapMatrix_eq {Γ₁ Γ₂ : SignedSimpleGraph V}
    [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]
    (h : Γ₁.IsSwitchingEquiv Γ₂) (i : Fin (Fintype.card V)) :
    Γ₂.isHermitian_lapMatrix.eigenvaluesInc i =
      Γ₁.isHermitian_lapMatrix.eigenvaluesInc i := by
  obtain ⟨hG, α, hα⟩ := h
  have hadj_iff : ∀ a b : V, Γ₂.graph.Adj a b ↔ (Γ₁.switch α).graph.Adj a b := fun a b ↦ by
    rw [graph_switch, hG]
  have hmat : Γ₂.lapMatrix = (Γ₁.switch α).lapMatrix := by
    ext u v
    by_cases huv : u = v
    · subst huv
      have hdeg := degree_eq_of_adj_iff hadj_iff u
      simp [lapMatrix_def, degMatrix, hdeg, adjMatrix_apply]
    · by_cases h₂ : Γ₂.graph.Adj u v
      · have h₁ : Γ₁.graph.Adj u v := hG ▸ h₂
        simp [lapMatrix_def, degMatrix, huv, adjMatrix_apply, h₂, hα h₁, h₁]
      · have h₁ : ¬Γ₁.graph.Adj u v := fun h ↦ h₂ (hG ▸ h)
        simp [lapMatrix_def, degMatrix, huv, adjMatrix_apply, h₂, h₁]
  rw [IsHermitian.eigenvaluesInc_congr hmat Γ₂.isHermitian_lapMatrix
    (Γ₁.switch α).isHermitian_lapMatrix]
  exact Γ₁.eigenvaluesInc_lapMatrix_switch α i

section IsoInvariance

variable {W : Type*} [Fintype W] [DecidableEq W] {Γ₁ : SignedSimpleGraph V}
  {Γ₂ : SignedSimpleGraph W} [DecidableRel Γ₁.graph.Adj] [DecidableRel Γ₂.graph.Adj]

omit [DecidableEq V] [DecidableEq W] in
private lemma iso_degree_eq (e : Γ₁.Iso Γ₂) (u : V) :
    Γ₂.graph.degree (e.toEquiv u) = Γ₁.graph.degree u :=
  e.toGraphIso.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦
    ⟨e.toEquiv.symm w, e.toEquiv.apply_symm_apply w⟩

omit [DecidableEq V] [DecidableEq W] in
private lemma iso_posDegree_eq (e : Γ₁.Iso Γ₂) (u : V) :
    Γ₂.posDegree (e.toEquiv u) = Γ₁.posDegree u := by
  let epos : Γ₁.posGraph ≃g Γ₂.posGraph :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [posGraph_adj, e.map_rel_iff', and_congr_right_iff]
        intro hab; rw [e.map_sign' hab] }
  exact epos.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦
    ⟨e.toEquiv.symm w, e.toEquiv.apply_symm_apply w⟩

omit [DecidableEq V] [DecidableEq W] in
private lemma iso_negDegree_eq (e : Γ₁.Iso Γ₂) (u : V) :
    Γ₂.negDegree (e.toEquiv u) = Γ₁.negDegree u := by
  let eneg : Γ₁.negGraph ≃g Γ₂.negGraph :=
    { toEquiv := e.toEquiv
      map_rel_iff' := fun {a b} ↦ by
        simp only [negGraph_adj, e.map_rel_iff', and_congr_right_iff]
        intro hab; rw [e.map_sign' hab] }
  exact eneg.toEmbedding.degree_eq_of_neighborSet_subset_range fun w _ ↦
    ⟨e.toEquiv.symm w, e.toEquiv.apply_symm_apply w⟩

omit [Fintype V] [DecidableEq V] [Fintype W] [DecidableEq W] in
private lemma iso_adjMatrix_reindex (e : Γ₁.Iso Γ₂) :
    Γ₂.adjMatrix = Γ₁.adjMatrix.reindex e.toEquiv e.toEquiv := by
  ext u v
  rw [Matrix.reindex_apply, Matrix.submatrix_apply, adjMatrix_apply, adjMatrix_apply]
  have hadj : Γ₂.graph.Adj u v ↔ Γ₁.graph.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := by
    simpa only [Equiv.apply_symm_apply] using e.map_rel_iff' (a := e.toEquiv.symm u)
      (b := e.toEquiv.symm v)
  by_cases h₂ : Γ₂.graph.Adj u v
  · have h₁ : Γ₁.graph.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) := hadj.mp h₂
    have hs : Γ₂.sign s(u, v) = Γ₁.sign s(e.toEquiv.symm u, e.toEquiv.symm v) := by
      simpa only [Equiv.apply_symm_apply] using e.map_sign' h₁
    simp [h₂, h₁, hs]
  · simp [h₂, show ¬Γ₁.graph.Adj (e.toEquiv.symm u) (e.toEquiv.symm v) from fun h ↦ h₂ (hadj.mpr h)]

/-- Isomorphic signed graphs have reindexed Laplacian matrices. -/
theorem Iso.lapMatrix_reindex (e : Γ₁.Iso Γ₂) :
    Γ₂.lapMatrix = Γ₁.lapMatrix.reindex e.toEquiv e.toEquiv := by
  ext u v
  have hdeg : Γ₂.graph.degree u = Γ₁.graph.degree (e.toEquiv.symm u) := by
    rw [← iso_degree_eq e (e.toEquiv.symm u), Equiv.apply_symm_apply]
  have ha := congrFun (congrFun (iso_adjMatrix_reindex e) u) v
  simp only [lapMatrix_def, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    degMatrix, Matrix.diagonal_apply] at ha ⊢
  simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply, hdeg, ha]

/-- Isomorphic signed graphs have identical ascending Laplacian eigenvalues. -/
theorem Iso.eigenvaluesInc_lapMatrix_eq (e : Γ₁.Iso Γ₂) (i : Fin (Fintype.card W)) :
    Γ₂.isHermitian_lapMatrix.eigenvaluesInc i =
      Γ₁.isHermitian_lapMatrix.eigenvaluesInc
        (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
  rw [IsHermitian.eigenvaluesInc_congr e.lapMatrix_reindex Γ₂.isHermitian_lapMatrix
    (Γ₁.isHermitian_lapMatrix.reindex e.toEquiv),
    Γ₁.isHermitian_lapMatrix.eigenvaluesInc_reindex e.toEquiv i]

/-- Isomorphic signed graphs have reindexed net-Laplacian matrices. -/
theorem Iso.netLapMatrix_reindex (e : Γ₁.Iso Γ₂) :
    Γ₂.netLapMatrix = Γ₁.netLapMatrix.reindex e.toEquiv e.toEquiv := by
  ext u v
  have hpos : Γ₂.posDegree u = Γ₁.posDegree (e.toEquiv.symm u) := by
    rw [← iso_posDegree_eq e (e.toEquiv.symm u), Equiv.apply_symm_apply]
  have hneg : Γ₂.negDegree u = Γ₁.negDegree (e.toEquiv.symm u) := by
    rw [← iso_negDegree_eq e (e.toEquiv.symm u), Equiv.apply_symm_apply]
  have ha := congrFun (congrFun (iso_adjMatrix_reindex e) u) v
  simp only [netLapMatrix_def, Matrix.sub_apply, Matrix.reindex_apply, Matrix.submatrix_apply,
    Matrix.diagonal_apply, signedDegree_def] at ha ⊢
  simp only [Equiv.symm_apply_eq, Equiv.apply_symm_apply, hpos, hneg, ha]

/-- Isomorphic signed graphs have identical ascending net-Laplacian eigenvalues. -/
theorem Iso.eigenvaluesInc_netLapMatrix_eq (e : Γ₁.Iso Γ₂) (i : Fin (Fintype.card W)) :
    Γ₂.isHermitian_netLapMatrix.eigenvaluesInc i =
      Γ₁.isHermitian_netLapMatrix.eigenvaluesInc
        (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
  rw [IsHermitian.eigenvaluesInc_congr e.netLapMatrix_reindex Γ₂.isHermitian_netLapMatrix
    (Γ₁.isHermitian_netLapMatrix.reindex e.toEquiv),
    Γ₁.isHermitian_netLapMatrix.eigenvaluesInc_reindex e.toEquiv i]

/-- Isomorphic signed graphs have reindexed normalized net-Laplacian matrices. -/
theorem Iso.normNetLapMatrix_reindex (e : Γ₁.Iso Γ₂) :
    Γ₂.normNetLapMatrix = Γ₁.normNetLapMatrix.reindex e.toEquiv e.toEquiv := by
  have hinv : Γ₂.graph.invSqrtDegMatrix =
      Γ₁.graph.invSqrtDegMatrix.reindex e.toEquiv e.toEquiv := by
    ext x y
    have hdeg : Γ₂.graph.degree x = Γ₁.graph.degree (e.toEquiv.symm x) := by
      rw [← iso_degree_eq e (e.toEquiv.symm x), Equiv.apply_symm_apply]
    by_cases hxy : x = y
    · subst hxy
      simp [invSqrtDegMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, hdeg]
    · simp [invSqrtDegMatrix_def, Matrix.reindex_apply, Matrix.submatrix_apply, hxy]
  rw [normNetLapMatrix_def, normNetLapMatrix_def, hinv, e.netLapMatrix_reindex]
  simp only [Matrix.reindex_apply, Matrix.submatrix_mul_equiv]

/-- Isomorphic signed graphs have identical ascending normalized net-Laplacian eigenvalues. -/
theorem Iso.eigenvaluesInc_normNetLapMatrix_eq (e : Γ₁.Iso Γ₂) (i : Fin (Fintype.card W)) :
    Γ₂.isHermitian_normNetLapMatrix.eigenvaluesInc i =
      Γ₁.isHermitian_normNetLapMatrix.eigenvaluesInc
        (Fin.cast (Fintype.card_congr e.toEquiv).symm i) := by
  rw [IsHermitian.eigenvaluesInc_congr e.normNetLapMatrix_reindex Γ₂.isHermitian_normNetLapMatrix
    (Γ₁.isHermitian_normNetLapMatrix.reindex e.toEquiv),
    Γ₁.isHermitian_normNetLapMatrix.eigenvaluesInc_reindex e.toEquiv i]

end IsoInvariance

end Matrices

end SignedSimpleGraph

end Papers.arxiv_2310_11907
