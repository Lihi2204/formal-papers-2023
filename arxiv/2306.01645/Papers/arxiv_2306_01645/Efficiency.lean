module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea I. Luppi, Eckehard Olbrich, Conor
   Finn, Laura E. Suárez, Fernando E. Rosas, Pedro A. M. Mediano, Jürgen Jost, "Quantifying
   synergy and redundancy in multiplex networks", arXiv:2306.01645 (v1),
   https://arxiv.org/abs/2306.01645. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Combinatorics.SimpleGraph.Metric

/-!
# Pairwise and Global Network Efficiency, Layer Unions, and Small-World Propensity

This module formalizes the graph-theoretic utility observables of Luppi et al.,
*Quantifying synergy and redundancy in multiplex networks* (`arXiv:2306.01645v1`):

- **Pairwise efficiency** $f((v_1, v_2); \mathcal{E})$ defined as the reciprocal of the
  shortest-path distance between distinct reachable vertices and $0$ otherwise
  (`pairEfficiency`), together with non-negativity (`pairEfficiency_nonneg`), monotonicity under
  subgraph inclusion (`pairEfficiency_mono`), strict comparison via extended shortest-path
  distance (`pairEfficiency_lt_pairEfficiency_iff`), and the direct-adjacency characterization
  (`pairEfficiency_eq_one_iff_adj`).
- **Layer unions** $\mathcal{E}^a = \bigcup_{i \in a} \mathcal{E}_i$ (`layerUnion`), their
  monotonicity (`layerUnion_mono`), and monotonicity of pairwise efficiency under layer inclusion
  (`pairEfficiency_layerUnion_mono`).
- **Expected network utility and global efficiency**
  $F(\mathcal{E}) = \mathbb{E}[f(\Omega; \mathcal{E})]$ (`expectedUtility`, `globalEfficiency`)
  and marginal efficiency gain $\Delta F(\mathcal{E}_1 \mid \mathcal{E}_2) =
  F(\mathcal{E}_1 \cup \mathcal{E}_2) - F(\mathcal{E}_2)$ (`marginalUtility`,
  `marginalGlobalEfficiency_nonneg`).
- **Small-world propensity (SWP)** (`smallWorldPropensity`) and its unit-interval bound
  $0 \le \mathrm{SWP} \le 1$ (`smallWorldPropensity_mem_Icc`).

## Main declarations

- `Papers.arxiv_2306_01645.pairEfficiency`: pairwise shortest-path efficiency $f((u, v); G)$.
- `Papers.arxiv_2306_01645.pairEfficiency_nonneg`: non-negativity of pairwise efficiency.
- `Papers.arxiv_2306_01645.pairEfficiency_mono`: monotonicity of pairwise efficiency under
  subgraph inclusion.
- `Papers.arxiv_2306_01645.layerUnion`: union graph $G^a = \bigsqcup_{i \in a} G_i$ of a finite
  subset of layers.
- `Papers.arxiv_2306_01645.pairEfficiency_layerUnion_mono`: monotonicity of pairwise efficiency
  under subset inclusion of layers.
- `Papers.arxiv_2306_01645.expectedUtility`, `Papers.arxiv_2306_01645.globalEfficiency`:
  weighted pair expectation and uniform global efficiency of a simple graph.
- `Papers.arxiv_2306_01645.marginalUtility`,
  `Papers.arxiv_2306_01645.marginalGlobalEfficiency_nonneg`: marginal utility increment
  $\Delta F(G_1 \mid G_2)$ and its non-negativity for global efficiency.
- `Papers.arxiv_2306_01645.smallWorldPropensity`,
  `Papers.arxiv_2306_01645.smallWorldPropensity_mem_Icc`: small-world propensity index and
  proof that $\mathrm{SWP} \in [0, 1]$ in the canonical regime.

## Source correspondence

- `arXiv_version_UPDATED.tex` (`arXiv:2306.01645v1`):
  - Materials and Methods, Eqs. (1)–(2): `pairEfficiency`,
    `expectedUtility`, `globalEfficiency`, `marginalUtility`, `marginalGlobalEfficiency_nonneg`.
  - Materials and Methods, Network models, Eqs. (11)–(13): `smallWorldPropensity`,
    `smallWorldPropensity_mem_Icc`.
  - Appendix Section 1, Eq. (14), unlabelled Theorem 1, and Lemma 1: `pairEfficiency_nonneg`,
    `pairEfficiency_mono`,
    `pairEfficiency_layerUnion_mono`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2306_01645

open SimpleGraph Finset

section PairwiseEfficiency

variable {V : Type*}

/-- Pairwise shortest-path efficiency $f((u, v); G)$ between vertices $u, v$ of an undirected
simple graph $G$: equals $(\mathrm{dist}_G(u, v))^{-1}$ when $u \neq v$ and $u, v$ are reachable in
$G$, and $0$ when $u = v$ or $u, v$ are disconnected (corresponding to infinite shortest-path
length). -/
noncomputable def pairEfficiency (G : SimpleGraph V) (u v : V) : ℝ :=
  ((G.dist u v : ℝ))⁻¹

/-- Definitional unfolding of `pairEfficiency`. -/
lemma pairEfficiency_def (G : SimpleGraph V) (u v : V) :
    pairEfficiency G u v = ((G.dist u v : ℝ))⁻¹ := rfl

/-- On equal vertices, pairwise efficiency vanishes. -/
@[simp] theorem pairEfficiency_self (G : SimpleGraph V) (v : V) :
    pairEfficiency G v v = 0 := by
  simp [pairEfficiency_def]

/-- When two vertices are unreachable in `G`, pairwise efficiency vanishes. -/
@[simp] theorem pairEfficiency_of_not_reachable {G : SimpleGraph V} {u v : V}
    (h : ¬G.Reachable u v) : pairEfficiency G u v = 0 := by
  have hd : G.dist u v = 0 := G.dist_eq_zero_iff_eq_or_not_reachable.mpr (Or.inr h)
  simp [pairEfficiency_def, hd]

/-- Explicit guarded branch form of `pairEfficiency`, separating the diagonal/disconnected zero
case from distinct reachable vertex pairs. -/
theorem pairEfficiency_eq_ite (G : SimpleGraph V) (u v : V) [Decidable (u = v ∨ ¬G.Reachable u v)] :
    pairEfficiency G u v = if u = v ∨ ¬G.Reachable u v then 0 else ((G.dist u v : ℝ))⁻¹ := by
  split_ifs with h
  · rcases h with rfl | hnr
    · exact pairEfficiency_self G u
    · exact pairEfficiency_of_not_reachable hnr
  · rfl

/-- Pairwise efficiency is symmetric in its two vertex arguments. -/
theorem pairEfficiency_comm (G : SimpleGraph V) (u v : V) :
    pairEfficiency G u v = pairEfficiency G v u := by
  rw [pairEfficiency_def, pairEfficiency_def, G.dist_comm]

/-- Pairwise efficiency $f(\omega; \mathcal{E})$ is non-negative for every graph and vertex
pair. -/
theorem pairEfficiency_nonneg (G : SimpleGraph V) (u v : V) :
    0 ≤ pairEfficiency G u v := by
  rw [pairEfficiency_def]
  positivity

/-- Pairwise efficiency is strictly positive if and only if the vertices are distinct and
reachable. -/
theorem pairEfficiency_pos_iff {G : SimpleGraph V} {u v : V} :
    0 < pairEfficiency G u v ↔ u ≠ v ∧ G.Reachable u v := by
  rw [pairEfficiency_def, inv_pos, Nat.cast_pos, Nat.pos_iff_ne_zero, ne_eq,
    G.dist_eq_zero_iff_eq_or_not_reachable]
  push Not
  exact Iff.rfl

/-- Pairwise efficiency is bounded above by `1`. -/
theorem pairEfficiency_le_one (G : SimpleGraph V) (u v : V) :
    pairEfficiency G u v ≤ 1 := by
  by_cases h : u = v ∨ ¬G.Reachable u v
  · rcases h with rfl | hnr
    · simp
    · simp [hnr]
  · push Not at h
    rw [pairEfficiency_def]
    have hd : (1 : ℝ) ≤ (G.dist u v : ℝ) := by
      exact_mod_cast Nat.succ_le_of_lt (h.2.pos_dist_of_ne h.1)
    exact inv_le_one_of_one_le₀ hd

/-- Pairwise efficiency equals `1` if and only if the two vertices are adjacent in `G`. -/
@[simp] theorem pairEfficiency_eq_one_iff_adj {G : SimpleGraph V} {u v : V} :
    pairEfficiency G u v = 1 ↔ G.Adj u v := by
  constructor
  · intro h1
    have hpos : 0 < pairEfficiency G u v := by linarith
    obtain ⟨_, hr⟩ := pairEfficiency_pos_iff.mp hpos
    rw [pairEfficiency_def] at h1
    have hd1 : (G.dist u v : ℝ) = 1 := inv_eq_one.mp h1
    have hdist : G.dist u v = 1 := by exact_mod_cast hd1
    have hedist : G.edist u v = 1 := by
      rw [← hr.coe_dist_eq_edist, hdist, Nat.cast_one]
    exact G.edist_eq_one_iff_adj.mp hedist
  · intro hadj
    rw [pairEfficiency_def]
    have hedist : G.edist u v = 1 := G.edist_eq_one_iff_adj.mpr hadj
    have hdist : G.dist u v = 1 := by
      have hcast : (G.dist u v : ℕ∞) = (1 : ℕ) := by
        rw [hadj.reachable.coe_dist_eq_edist]
        simpa using hedist
      exact Nat.cast_injective hcast
    simp [hdist]

/-- **Subgraph monotonicity of pairwise efficiency**: adding edges (`G₁ ≤ G₂`) can only increase or
preserve pairwise efficiency. -/
theorem pairEfficiency_mono {G₁ G₂ : SimpleGraph V} (h : G₁ ≤ G₂) (u v : V) :
    pairEfficiency G₁ u v ≤ pairEfficiency G₂ u v := by
  by_cases h1 : u = v ∨ ¬G₁.Reachable u v
  · rcases h1 with rfl | hnr
    · simp
    · simp [hnr, pairEfficiency_nonneg]
  · push Not at h1
    have hr2 : G₂.Reachable u v := h1.2.mono h
    rw [pairEfficiency_def, pairEfficiency_def]
    have hed : G₂.edist u v ≤ G₁.edist u v := SimpleGraph.edist_anti h
    rw [← hr2.coe_dist_eq_edist, ← h1.2.coe_dist_eq_edist, Nat.cast_le] at hed
    have hd2_pos : (0 : ℝ) < G₂.dist u v := Nat.cast_pos.mpr (hr2.pos_dist_of_ne h1.1)
    exact inv_anti₀ hd2_pos (Nat.cast_le.mpr hed)

/-- For distinct vertices `u ≠ v` with `G₁ ≤ G₂`, pairwise efficiency strictly increases in `G₂`
if and only if the extended shortest-path distance strictly decreases
(`G₂.edist u v < G₁.edist u v`). -/
theorem pairEfficiency_lt_pairEfficiency_iff {G₁ G₂ : SimpleGraph V} (_h : G₁ ≤ G₂)
    {u v : V} (hne : u ≠ v) :
    pairEfficiency G₁ u v < pairEfficiency G₂ u v ↔ G₂.edist u v < G₁.edist u v := by
  constructor
  · intro hlt
    have hr2 : G₂.Reachable u v := (pairEfficiency_pos_iff.mp
      ((pairEfficiency_nonneg G₁ u v).trans_lt hlt)).2
    by_cases hr1 : G₁.Reachable u v
    · rw [pairEfficiency_def, pairEfficiency_def] at hlt
      have hd1_pos : (0 : ℝ) < G₁.dist u v := Nat.cast_pos.mpr (hr1.pos_dist_of_ne hne)
      have hd2_pos : (0 : ℝ) < G₂.dist u v := Nat.cast_pos.mpr (hr2.pos_dist_of_ne hne)
      have hd_lt : (G₂.dist u v : ℝ) < G₁.dist u v :=
        (inv_lt_inv₀ hd1_pos hd2_pos).mp hlt
      rw [← hr2.coe_dist_eq_edist, ← hr1.coe_dist_eq_edist, Nat.cast_lt]
      exact_mod_cast hd_lt
    · rw [G₁.edist_eq_top_of_not_reachable hr1, ← hr2.coe_dist_eq_edist]
      exact ENat.natCast_lt_top _
  · intro hed_lt
    have h2_ne_top : G₂.edist u v ≠ ⊤ := ne_top_of_lt hed_lt
    have hr2 : G₂.Reachable u v := G₂.reachable_of_edist_ne_top h2_ne_top
    by_cases hr1 : G₁.Reachable u v
    · rw [pairEfficiency_def, pairEfficiency_def]
      rw [← hr2.coe_dist_eq_edist, ← hr1.coe_dist_eq_edist, Nat.cast_lt] at hed_lt
      have hd2_pos : (0 : ℝ) < G₂.dist u v := Nat.cast_pos.mpr (hr2.pos_dist_of_ne hne)
      exact inv_strictAnti₀ hd2_pos (Nat.cast_lt.mpr hed_lt)
    · rw [pairEfficiency_of_not_reachable hr1]
      exact pairEfficiency_pos_iff.mpr ⟨hne, hr2⟩

end PairwiseEfficiency

section LayerUnion

variable {ι V : Type*}

/-- Union graph $G^a = \bigsqcup_{i \in a} G_i$ formed by combining the edge sets of all layers
$i \in a$ on a shared vertex set `V`. -/
def layerUnion (G : ι → SimpleGraph V) (a : Finset ι) : SimpleGraph V :=
  a.sup G

/-- Definitional unfolding of `layerUnion`. -/
lemma layerUnion_def (G : ι → SimpleGraph V) (a : Finset ι) :
    layerUnion G a = a.sup G := rfl

/-- On an empty layer index set, `layerUnion` is the empty graph `⊥`. -/
@[simp] lemma layerUnion_empty (G : ι → SimpleGraph V) :
    layerUnion G ∅ = ⊥ := Finset.sup_empty

/-- On a singleton `{i}`, `layerUnion` recovers the layer graph `G i`. -/
@[simp] lemma layerUnion_singleton (G : ι → SimpleGraph V) (i : ι) :
    layerUnion G {i} = G i := Finset.sup_singleton

/-- `layerUnion` distributes over finite unions of layer index sets. -/
@[simp] lemma layerUnion_union [DecidableEq ι] (G : ι → SimpleGraph V) (a b : Finset ι) :
    layerUnion G (a ∪ b) = layerUnion G a ⊔ layerUnion G b := Finset.sup_union

/-- Subset inclusion of layer index sets implies subgraph inclusion of union graphs. -/
theorem layerUnion_mono (G : ι → SimpleGraph V) {a b : Finset ι} (hab : a ⊆ b) :
    layerUnion G a ≤ layerUnion G b :=
  Finset.sup_mono hab

/-- Pairwise efficiency $f(\omega; \mathcal{E}^a)$ increases monotonically under subset inclusion
$a \subseteq b$ of layer index sets. -/
theorem pairEfficiency_layerUnion_mono (G : ι → SimpleGraph V) {a b : Finset ι} (hab : a ⊆ b)
    (u v : V) :
    pairEfficiency (layerUnion G a) u v ≤ pairEfficiency (layerUnion G b) u v :=
  pairEfficiency_mono (layerUnion_mono G hab) u v

end LayerUnion

section GlobalEfficiency

variable {V : Type*}

/-- Expected value $\mathbb{E}_p[h(\Omega)] = \sum_{\omega \in V \times V} p(\omega) h(\omega)$ of
a pairwise observable $h : V \times V \to \mathbb{R}$ with respect to a weight distribution
$p : V \times V \to \mathbb{R}$ on a finite vertex set `V`. -/
def expectedUtility [Fintype V] (p : V × V → ℝ) (h : V × V → ℝ) : ℝ :=
  ∑ ω : V × V, p ω * h ω

/-- Definitional unfolding of `expectedUtility`. -/
lemma expectedUtility_def [Fintype V] (p : V × V → ℝ) (h : V × V → ℝ) :
    expectedUtility p h = ∑ ω : V × V, p ω * h ω := rfl

/-- Linearity of `expectedUtility` under addition of observables. -/
theorem expectedUtility_add [Fintype V] (p : V × V → ℝ) (h₁ h₂ : V × V → ℝ) :
    expectedUtility p (fun ω ↦ h₁ ω + h₂ ω) = expectedUtility p h₁ + expectedUtility p h₂ := by
  simp only [expectedUtility_def, mul_add, Finset.sum_add_distrib]

/-- Linearity of `expectedUtility` under subtraction of observables. -/
theorem expectedUtility_sub [Fintype V] (p : V × V → ℝ) (h₁ h₂ : V × V → ℝ) :
    expectedUtility p (fun ω ↦ h₁ ω - h₂ ω) = expectedUtility p h₁ - expectedUtility p h₂ := by
  simp only [expectedUtility_def, mul_sub, Finset.sum_sub_distrib]

/-- Non-negativity of `expectedUtility` when weights and observable values are non-negative. -/
theorem expectedUtility_nonneg [Fintype V] {p h : V × V → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hh : ∀ ω, 0 ≤ h ω) : 0 ≤ expectedUtility p h :=
  Finset.sum_nonneg fun ω _ ↦ mul_nonneg (hp ω) (hh ω)

/-- Monotonicity of `expectedUtility` under non-negative weights. -/
theorem expectedUtility_mono [Fintype V] {p h₁ h₂ : V × V → ℝ} (hp : ∀ ω, 0 ≤ p ω)
    (hle : ∀ ω, h₁ ω ≤ h₂ ω) : expectedUtility p h₁ ≤ expectedUtility p h₂ :=
  Finset.sum_le_sum fun ω _ ↦ mul_le_mul_of_nonneg_left (hle ω) (hp ω)

/-- Uniform probability weight $p(\omega) = \frac{1}{|V|(|V|-1)}$ over pairs of distinct vertices
$\omega = (v_1, v_2)$ with $v_1 \neq v_2$, and $0$ on the diagonal $v_1 = v_2$. -/
noncomputable def uniformDistinctPairWeight (V : Type*) [Fintype V] [DecidableEq V]
    (ω : V × V) : ℝ :=
  if ω.1 = ω.2 then 0 else ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ)⁻¹

/-- `uniformDistinctPairWeight` is everywhere non-negative. -/
theorem uniformDistinctPairWeight_nonneg (V : Type*) [Fintype V] [DecidableEq V] (ω : V × V) :
    0 ≤ uniformDistinctPairWeight V ω := by
  unfold uniformDistinctPairWeight
  split_ifs
  · exact le_rfl
  · positivity

/-- **Global efficiency** $F(G) = \mathbb{E}[f(\Omega; G)]$ of a finite simple graph $G$, defined
as the average pairwise efficiency over all ordered pairs of distinct vertices. -/
noncomputable def globalEfficiency [Fintype V] [DecidableEq V] (G : SimpleGraph V) : ℝ :=
  expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ pairEfficiency G ω.1 ω.2)

/-- Definitional unfolding of `globalEfficiency`. -/
lemma globalEfficiency_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    globalEfficiency G =
      expectedUtility (uniformDistinctPairWeight V) (fun ω ↦ pairEfficiency G ω.1 ω.2) := rfl

/-- Global efficiency is non-negative. -/
theorem globalEfficiency_nonneg [Fintype V] [DecidableEq V] (G : SimpleGraph V) :
    0 ≤ globalEfficiency G :=
  expectedUtility_nonneg (uniformDistinctPairWeight_nonneg V)
    (fun ω ↦ pairEfficiency_nonneg G ω.1 ω.2)

/-- Global efficiency is monotone under subgraph inclusion. -/
theorem globalEfficiency_mono [Fintype V] [DecidableEq V] {G₁ G₂ : SimpleGraph V}
    (h : G₁ ≤ G₂) : globalEfficiency G₁ ≤ globalEfficiency G₂ :=
  expectedUtility_mono (uniformDistinctPairWeight_nonneg V)
    (fun ω ↦ pairEfficiency_mono h ω.1 ω.2)

/-- **Marginal utility increment** $\Delta F(G_1 \mid G_2) = F(G_1 \sqcup G_2) - F(G_2)$,
quantifying the gain contributed by edges of $G_1$ over $G_2$. -/
def marginalUtility (F : SimpleGraph V → ℝ) (G₁ G₂ : SimpleGraph V) : ℝ :=
  F (G₁ ⊔ G₂) - F G₂

/-- Definitional unfolding of `marginalUtility`. -/
lemma marginalUtility_def (F : SimpleGraph V → ℝ) (G₁ G₂ : SimpleGraph V) :
    marginalUtility F G₁ G₂ = F (G₁ ⊔ G₂) - F G₂ := rfl

/-- Marginal global efficiency $\Delta F(G_1 \mid G_2)$ is non-negative. -/
theorem marginalGlobalEfficiency_nonneg [Fintype V] [DecidableEq V] (G₁ G₂ : SimpleGraph V) :
    0 ≤ marginalUtility globalEfficiency G₁ G₂ :=
  sub_nonneg.mpr (globalEfficiency_mono le_sup_right)

end GlobalEfficiency

section SmallWorldPropensity

/-- **Small-World Propensity (SWP)** (Muldoon et al. 2016):
$\mathrm{SWP} = 1 - \sqrt{(\Delta_C^2 + \Delta_L^2) / 2}$, where
$\Delta_C = (C_{\mathrm{latt}} - C_{\mathrm{obs}}) / (C_{\mathrm{latt}} - C_{\mathrm{rand}})$ and
$\Delta_L = (L_{\mathrm{obs}} - L_{\mathrm{rand}}) / (L_{\mathrm{latt}} - L_{\mathrm{rand}})$. -/
noncomputable def smallWorldPropensity (C_obs C_latt C_rand L_obs L_latt L_rand : ℝ) : ℝ :=
  let deltaC := (C_latt - C_obs) / (C_latt - C_rand)
  let deltaL := (L_obs - L_rand) / (L_latt - L_rand)
  1 - Real.sqrt ((deltaC ^ 2 + deltaL ^ 2) / 2)

/-- Definitional unfolding of `smallWorldPropensity`. -/
lemma smallWorldPropensity_def (C_obs C_latt C_rand L_obs L_latt L_rand : ℝ) :
    smallWorldPropensity C_obs C_latt C_rand L_obs L_latt L_rand =
      1 - Real.sqrt ((((C_latt - C_obs) / (C_latt - C_rand)) ^ 2 +
        ((L_obs - L_rand) / (L_latt - L_rand)) ^ 2) / 2) := rfl

/-- Whenever the observed clustering coefficient and characteristic path length lie between the
corresponding random and lattice reference values ($C_{\mathrm{rand}} \le C_{\mathrm{obs}} \le
C_{\mathrm{latt}}$ with $C_{\mathrm{rand}} < C_{\mathrm{latt}}$ and $L_{\mathrm{rand}} \le
L_{\mathrm{obs}} \le L_{\mathrm{latt}}$ with $L_{\mathrm{rand}} < L_{\mathrm{latt}}$), the
small-world propensity lies in $[0, 1]$. -/
theorem smallWorldPropensity_mem_Icc {C_obs C_latt C_rand L_obs L_latt L_rand : ℝ}
    (hC_lt : C_rand < C_latt) (hC_lo : C_rand ≤ C_obs) (hC_hi : C_obs ≤ C_latt)
    (hL_lt : L_rand < L_latt) (hL_lo : L_rand ≤ L_obs) (hL_hi : L_obs ≤ L_latt) :
    smallWorldPropensity C_obs C_latt C_rand L_obs L_latt L_rand ∈ Set.Icc (0 : ℝ) 1 := by
  rw [smallWorldPropensity_def, Set.mem_Icc]
  have hC_den : 0 < C_latt - C_rand := sub_pos.mpr hC_lt
  have hL_den : 0 < L_latt - L_rand := sub_pos.mpr hL_lt
  have hdC_nonneg : 0 ≤ (C_latt - C_obs) / (C_latt - C_rand) :=
    div_nonneg (sub_nonneg.mpr hC_hi) hC_den.le
  have hdC_le_one : (C_latt - C_obs) / (C_latt - C_rand) ≤ 1 :=
    (div_le_one hC_den).mpr (sub_le_sub_left hC_lo C_latt)
  have hdL_nonneg : 0 ≤ (L_obs - L_rand) / (L_latt - L_rand) :=
    div_nonneg (sub_nonneg.mpr hL_lo) hL_den.le
  have hdL_le_one : (L_obs - L_rand) / (L_latt - L_rand) ≤ 1 :=
    (div_le_one hL_den).mpr (sub_le_sub_right hL_hi L_rand)
  have hdC_sq : ((C_latt - C_obs) / (C_latt - C_rand)) ^ 2 ≤ 1 := by nlinarith
  have hdL_sq : ((L_obs - L_rand) / (L_latt - L_rand)) ^ 2 ≤ 1 := by nlinarith
  have havg_le_one :
      (((C_latt - C_obs) / (C_latt - C_rand)) ^ 2 +
        ((L_obs - L_rand) / (L_latt - L_rand)) ^ 2) / 2 ≤ 1 := by linarith
  have hsqrt_le_one :
      Real.sqrt ((((C_latt - C_obs) / (C_latt - C_rand)) ^ 2 +
        ((L_obs - L_rand) / (L_latt - L_rand)) ^ 2) / 2) ≤ 1 :=
    (Real.sqrt_le_one).mpr havg_le_one
  have hsqrt_nonneg :
      0 ≤ Real.sqrt ((((C_latt - C_obs) / (C_latt - C_rand)) ^ 2 +
        ((L_obs - L_rand) / (L_latt - L_rand)) ^ 2) / 2) :=
    Real.sqrt_nonneg _
  constructor <;> linarith

end SmallWorldPropensity

end Papers.arxiv_2306_01645
