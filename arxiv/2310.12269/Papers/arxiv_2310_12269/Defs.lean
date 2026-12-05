module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gergely Csáji, Frederik Glitzner,
   "Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable
   Matchings", arXiv:2310.12269, https://arxiv.org/abs/2310.12269. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Data.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Preliminaries for Weakly-Popular, $\gamma$-Popular, and Super-Popular Matchings

Formalization of Section 2 (Preliminaries) and Theorem 1 of Gergely Csáji and Frederik Glitzner,
"Weakly-Popular and Super-Popular Matchings with Ties and Their Connection to Stable Matchings"
(`arXiv:2310.12269`).

## Main definitions

* `Papers.arxiv_2310_12269.BipartiteGraph`: finite (not necessarily simple) bipartite multigraph
  $G = (U, W; E)$ with endpoint projections `uEnd : E → U` and `wEnd : E → W`.
* `Papers.arxiv_2310_12269.BipartiteGraph.IsMatching`, `IsMaximalMatching`, `partnerU`,
  `partnerW`, `unmatchedU`, `unmatchedW`.
* `Papers.arxiv_2310_12269.PrefInstance` and `GammaInstance`: cardinal preference valuations
  $p_v : E(v) \to \mathbb{R}_{\ge 0}$ with $p_v(\emptyset) \le 0$ and thresholds $\gamma_e^v > 0$.
* `PrefInstance.IsWeaklyStable`, `IsSuperStable`, `IsPopular`, `IsWeaklyPopular`,
  `IsSuperPopular`.
* `GammaInstance.IsGammaMinBlocking`, `IsGammaMinStable`, `IsGammaPopular`.

## Main results

* `Papers.arxiv_2310_12269.GammaInstance.IsGammaMinStable.isGammaPopular`: Theorem 1
  (`main.tex:231-233`), showing every $\gamma$-min stable matching is $\gamma$-popular.
* `Papers.arxiv_2310_12269.PrefInstance.IsWeaklyStable.isWeaklyPopular`: weak-popularity
  specialization of Theorem 1.
* `Papers.arxiv_2310_12269.PrefInstance.exists_small_gamma_equiv`: exact equivalence of
  $\gamma$-min stability / $\gamma$-popularity with weak stability / weak popularity for
  sufficiently small uniform $\gamma_0 > 0$.
-/

public section

namespace Papers.arxiv_2310_12269

open Finset

/-! ### Bipartite multigraphs and matchings -/

/-- A (not necessarily simple) bipartite graph $G = (U, W; E)$ represented by endpoint maps
`uEnd : E → U` and `wEnd : E → W`, allowing parallel edges as in Section 2 (`main.tex:156`). -/
@[ext]
structure BipartiteGraph (U W E : Type*) where
  /-- The $U$-endpoint of an edge. -/
  uEnd : E → U
  /-- The $W$-endpoint of an edge. -/
  wEnd : E → W

namespace BipartiteGraph

variable {U W E : Type*}

/-- An edge set $M \subseteq E$ is a matching if every vertex in $U \cup W$ is incident to at
most one edge in $M$ (`main.tex:158`). -/
structure IsMatching (G : BipartiteGraph U W E) (M : Finset E) : Prop where
  /-- Distinct edges in $M$ have distinct $U$-endpoints. -/
  uEnd_inj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, G.uEnd e₁ = G.uEnd e₂ → e₁ = e₂
  /-- Distinct edges in $M$ have distinct $W$-endpoints. -/
  wEnd_inj : ∀ e₁ ∈ M, ∀ e₂ ∈ M, G.wEnd e₁ = G.wEnd e₂ → e₁ = e₂

/-- An edge set $M$ is a maximal matching if it is a matching and no strictly larger matching
contains it (`main.tex:158`). -/
structure IsMaximalMatching (G : BipartiteGraph U W E) (M : Finset E) : Prop where
  /-- $M$ is a matching. -/
  isMatching : G.IsMatching M
  /-- No strictly larger matching extends $M$. -/
  maximal : ∀ M' : Finset E, G.IsMatching M' → M ⊆ M' → M' = M

/-- The empty edge set is always a matching. -/
theorem isMatching_empty (G : BipartiteGraph U W E) : G.IsMatching ∅ :=
  ⟨fun _ h => absurd h (notMem_empty _), fun _ h => absurd h (notMem_empty _)⟩

/-- Every subset of a matching is a matching. -/
theorem IsMatching.subset {G : BipartiteGraph U W E} {M₁ M₂ : Finset E}
    (hM₂ : G.IsMatching M₂) (hsub : M₁ ⊆ M₂) : G.IsMatching M₁ :=
  ⟨fun e₁ h₁ e₂ h₂ => hM₂.1 e₁ (hsub h₁) e₂ (hsub h₂),
   fun e₁ h₁ e₂ h₂ => hM₂.2 e₁ (hsub h₁) e₂ (hsub h₂)⟩

/-- Vertex $u \in U$ is matched by $M$ if some edge in $M$ is incident to $u$. -/
def MatchedU (G : BipartiteGraph U W E) (M : Finset E) (u : U) : Prop :=
  ∃ e ∈ M, G.uEnd e = u

/-- Vertex $w \in W$ is matched by $M$ if some edge in $M$ is incident to $w$. -/
def MatchedW (G : BipartiteGraph U W E) (M : Finset E) (w : W) : Prop :=
  ∃ e ∈ M, G.wEnd e = w

/-- Characterization of `MatchedU`. -/
theorem matchedU_iff {G : BipartiteGraph U W E} {M : Finset E} {u : U} :
    G.MatchedU M u ↔ ∃ e ∈ M, G.uEnd e = u := Iff.rfl

/-- Characterization of `MatchedW`. -/
theorem matchedW_iff {G : BipartiteGraph U W E} {M : Finset E} {w : W} :
    G.MatchedW M w ↔ ∃ e ∈ M, G.wEnd e = w := Iff.rfl

/-- Maximality characterization: a matching $M$ is maximal iff every edge has at least one
endpoint matched in $M$. -/
theorem isMaximalMatching_iff {G : BipartiteGraph U W E} {M : Finset E} :
    G.IsMaximalMatching M ↔ G.IsMatching M ∧ ∀ e : E, G.MatchedU M (G.uEnd e) ∨
      G.MatchedW M (G.wEnd e) := by
  classical
  constructor
  · rintro ⟨hM, hmax⟩
    refine ⟨hM, fun e => ?_⟩
    by_cases he : e ∈ M
    · exact Or.inl ⟨e, he, rfl⟩
    · by_contra h
      push Not at h
      obtain ⟨hu, hw⟩ := h
      have hins : G.IsMatching (insert e M) := by
        constructor
        · intro e₁ h₁ e₂ h₂ heq
          rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
          · rfl
          · exact absurd ⟨e₂, h₂', heq.symm⟩ hu
          · exact absurd ⟨e₁, h₁', heq⟩ hu
          · exact hM.1 e₁ h₁' e₂ h₂' heq
        · intro e₁ h₁ e₂ h₂ heq
          rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
          · rfl
          · exact absurd ⟨e₂, h₂', heq.symm⟩ hw
          · exact absurd ⟨e₁, h₁', heq⟩ hw
          · exact hM.2 e₁ h₁' e₂ h₂' heq
      have heq := hmax (insert e M) hins (subset_insert e M)
      exact he (heq ▸ mem_insert_self e M)
  · rintro ⟨hM, hcov⟩
    refine ⟨hM, fun M' hM' hsub => ?_⟩
    ext e
    constructor
    · intro heM'
      rcases hcov e with ⟨e', he'M, hu⟩ | ⟨e', he'M, hw⟩
      · have hEq : e = e' := hM'.1 e heM' e' (hsub he'M) hu.symm
        exact hEq ▸ he'M
      · have hEq : e = e' := hM'.2 e heM' e' (hsub he'M) hw.symm
        exact hEq ▸ he'M
    · exact fun he => hsub he

/-- The unique edge in $M$ incident to $u \in U$, or `none` if $u$ is unmatched in $M$. -/
noncomputable def partnerU (G : BipartiteGraph U W E) (M : Finset E) (u : U) : Option E := by
  classical
  exact if h : G.MatchedU M u then some h.choose else none

/-- The unique edge in $M$ incident to $w \in W$, or `none` if $w$ is unmatched in $M$. -/
noncomputable def partnerW (G : BipartiteGraph U W E) (M : Finset E) (w : W) : Option E := by
  classical
  exact if h : G.MatchedW M w then some h.choose else none

/-- Specification of `partnerU`: for a matching $M$, `G.partnerU M u = some e` iff $e \in M$
and `G.uEnd e = u`. -/
theorem partnerU_eq_some_iff {G : BipartiteGraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {u : U} {e : E} :
    G.partnerU M u = some e ↔ e ∈ M ∧ G.uEnd e = u := by
  classical
  unfold partnerU
  split_ifs with h
  · constructor
    · intro hEq
      have he : h.choose = e := Option.some.inj hEq
      rw [← he]
      exact h.choose_spec
    · rintro ⟨heM, heu⟩
      congr 1
      exact hM.1 _ h.choose_spec.1 e heM (h.choose_spec.2.trans heu.symm)
  · constructor
    · intro hEq; exact absurd hEq (by simp)
    · rintro ⟨heM, heu⟩; exact absurd ⟨e, heM, heu⟩ h

/-- Specification of `partnerW`: for a matching $M$, `G.partnerW M w = some e` iff $e \in M$
and `G.wEnd e = w`. -/
theorem partnerW_eq_some_iff {G : BipartiteGraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {w : W} {e : E} :
    G.partnerW M w = some e ↔ e ∈ M ∧ G.wEnd e = w := by
  classical
  unfold partnerW
  split_ifs with h
  · constructor
    · intro hEq
      have he : h.choose = e := Option.some.inj hEq
      rw [← he]
      exact h.choose_spec
    · rintro ⟨heM, hew⟩
      congr 1
      exact hM.2 _ h.choose_spec.1 e heM (h.choose_spec.2.trans hew.symm)
  · constructor
    · intro hEq; exact absurd hEq (by simp)
    · rintro ⟨heM, hew⟩; exact absurd ⟨e, heM, hew⟩ h

/-- `G.partnerU M u = none` iff $u$ is unmatched in $M$. -/
theorem partnerU_eq_none_iff {G : BipartiteGraph U W E} {M : Finset E} {u : U} :
    G.partnerU M u = none ↔ ¬ G.MatchedU M u := by
  classical
  unfold partnerU
  split_ifs with h <;> simp [h]

/-- `G.partnerW M w = none` iff $w$ is unmatched in $M$. -/
theorem partnerW_eq_none_iff {G : BipartiteGraph U W E} {M : Finset E} {w : W} :
    G.partnerW M w = none ↔ ¬ G.MatchedW M w := by
  classical
  unfold partnerW
  split_ifs with h <;> simp [h]

/-- For an edge $e \in M$, its $U$-endpoint has `partnerU M (G.uEnd e) = some e`. -/
theorem partnerU_of_mem {G : BipartiteGraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {e : E} (he : e ∈ M) :
    G.partnerU M (G.uEnd e) = some e :=
  (G.partnerU_eq_some_iff hM).2 ⟨he, rfl⟩

/-- For an edge $e \in M$, its $W$-endpoint has `partnerW M (G.wEnd e) = some e`. -/
theorem partnerW_of_mem {G : BipartiteGraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {e : E} (he : e ∈ M) :
    G.partnerW M (G.wEnd e) = some e :=
  (G.partnerW_eq_some_iff hM).2 ⟨he, rfl⟩

/-- If $e \notin M$, then `G.partnerU M (G.uEnd e) ≠ some e`. -/
theorem partnerU_ne_some_of_notMem {G : BipartiteGraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {e : E} (he : e ∉ M) :
    G.partnerU M (G.uEnd e) ≠ some e := by
  intro h
  exact he ((G.partnerU_eq_some_iff hM).1 h).1

/-- If $e \notin M$, then `G.partnerW M (G.wEnd e) ≠ some e`. -/
theorem partnerW_ne_some_of_notMem {G : BipartiteGraph U W E} {M : Finset E}
    (hM : G.IsMatching M) {e : E} (he : e ∉ M) :
    G.partnerW M (G.wEnd e) ≠ some e := by
  intro h
  exact he ((G.partnerW_eq_some_iff hM).1 h).1

/-- The finset of $U$-vertices unmatched by $M$. -/
noncomputable def unmatchedU [Fintype U] (G : BipartiteGraph U W E) (M : Finset E) : Finset U := by
  classical
  exact univ.filter (fun u => G.partnerU M u = none)

/-- The finset of $W$-vertices unmatched by $M$. -/
noncomputable def unmatchedW [Fintype W] (G : BipartiteGraph U W E) (M : Finset E) : Finset W := by
  classical
  exact univ.filter (fun w => G.partnerW M w = none)

/-- Membership characterization of `unmatchedU`. -/
theorem mem_unmatchedU_iff [Fintype U] {G : BipartiteGraph U W E} {M : Finset E} {u : U} :
    u ∈ G.unmatchedU M ↔ G.partnerU M u = none := by
  classical
  unfold unmatchedU
  simp

/-- Membership characterization of `unmatchedW`. -/
theorem mem_unmatchedW_iff [Fintype W] {G : BipartiteGraph U W E} {M : Finset E} {w : W} :
    w ∈ G.unmatchedW M ↔ G.partnerW M w = none := by
  classical
  unfold unmatchedW
  simp

/-- Sum over all vertices $u \in U$ splits into edges of a matching $N$ plus vertices unmatched
in $N$. -/
theorem sum_u_eq_sum_matching_add_unmatched [Fintype U]
    {G : BipartiteGraph U W E} {N : Finset E} (hN : G.IsMatching N) (f : U → ℤ) :
    ∑ u : U, f u = ∑ e ∈ N, f (G.uEnd e) + ∑ u ∈ G.unmatchedU N, f u := by
  classical
  have hdisj : Disjoint (N.image G.uEnd) (G.unmatchedU N) := by
    rw [disjoint_left]
    intro u hu1 hu2
    obtain ⟨e, heN, rfl⟩ := mem_image.mp hu1
    have hnone := G.mem_unmatchedU_iff.1 hu2
    rw [G.partnerU_of_mem hN heN] at hnone
    cases hnone
  have hunion : N.image G.uEnd ∪ G.unmatchedU N = univ := by
    ext u
    simp only [mem_union, mem_image, G.mem_unmatchedU_iff, mem_univ, iff_true]
    by_cases h : G.MatchedU N u
    · left; exact h
    · right; exact G.partnerU_eq_none_iff.2 h
  rw [← hunion, sum_union hdisj]
  congr 1
  rw [sum_image]
  intro e₁ h₁ e₂ h₂ heq
  exact hN.1 e₁ h₁ e₂ h₂ heq

/-- Sum over all vertices $w \in W$ splits into edges of a matching $N$ plus vertices unmatched
in $N$. -/
theorem sum_w_eq_sum_matching_add_unmatched [Fintype W]
    {G : BipartiteGraph U W E} {N : Finset E} (hN : G.IsMatching N) (f : W → ℤ) :
    ∑ w : W, f w = ∑ e ∈ N, f (G.wEnd e) + ∑ w ∈ G.unmatchedW N, f w := by
  classical
  have hdisj : Disjoint (N.image G.wEnd) (G.unmatchedW N) := by
    rw [disjoint_left]
    intro w hw1 hw2
    obtain ⟨e, heN, rfl⟩ := mem_image.mp hw1
    have hnone := G.mem_unmatchedW_iff.1 hw2
    rw [G.partnerW_of_mem hN heN] at hnone
    cases hnone
  have hunion : N.image G.wEnd ∪ G.unmatchedW N = univ := by
    ext w
    simp only [mem_union, mem_image, G.mem_unmatchedW_iff, mem_univ, iff_true]
    by_cases h : G.MatchedW N w
    · left; exact h
    · right; exact G.partnerW_eq_none_iff.2 h
  rw [← hunion, sum_union hdisj]
  congr 1
  rw [sum_image]
  intro e₁ h₁ e₂ h₂ heq
  exact hN.2 e₁ h₁ e₂ h₂ heq

end BipartiteGraph

/-! ### Preference valuations and $\gamma$-instances -/

/-- A bipartite matching market with cardinal preference valuations
$p_v : E(v) \to \mathbb{R}_{\ge 0}$ and unmatched valuations $p_v(\emptyset) \le 0$
(`main.tex:156`). -/
@[ext]
structure PrefInstance (U W E : Type*) where
  /-- The underlying bipartite multigraph $G = (U, W; E)$. -/
  graph : BipartiteGraph U W E
  /-- Preference valuation $p_u(e)$ of edge $e$ for its $U$-endpoint. -/
  valU : E → ℝ
  /-- Preference valuation $p_w(e)$ of edge $e$ for its $W$-endpoint. -/
  valW : E → ℝ
  /-- Unmatched valuation $p_u(\emptyset)$ for $u \in U$. -/
  emptyU : U → ℝ
  /-- Unmatched valuation $p_w(\emptyset)$ for $w \in W$. -/
  emptyW : W → ℝ
  /-- Every acceptable edge has nonnegative valuation for its $U$-endpoint. -/
  valU_nonneg : ∀ e, 0 ≤ valU e
  /-- Every acceptable edge has nonnegative valuation for its $W$-endpoint. -/
  valW_nonneg : ∀ e, 0 ≤ valW e
  /-- Being unmatched has nonpositive valuation for $u \in U$. -/
  emptyU_nonpos : ∀ u, emptyU u ≤ 0
  /-- Being unmatched has nonpositive valuation for $w \in W$. -/
  emptyW_nonpos : ∀ w, emptyW w ≤ 0

/-- An instance of $\textsc{max-}\gamma\textsc{-PM}$ (`main.tex:174, 196, 214-218`): a preference
instance equipped with positive improvement thresholds $\gamma_e^u > 0$ and $\gamma_e^w > 0$ for
each edge $e = (u, w) \in E$. -/
@[ext]
structure GammaInstance (U W E : Type*) extends PrefInstance U W E where
  /-- Required improvement threshold $\gamma_e^u > 0$ for the $U$-endpoint of $e$. -/
  gammaU : E → ℝ
  /-- Required improvement threshold $\gamma_e^w > 0$ for the $W$-endpoint of $e$. -/
  gammaW : E → ℝ
  /-- Positivity of $\gamma_e^u$. -/
  gammaU_pos : ∀ e, 0 < gammaU e
  /-- Positivity of $\gamma_e^w$. -/
  gammaW_pos : ∀ e, 0 < gammaW e

namespace PrefInstance

variable {U W E : Type*}

/-- Valuation $p_u(M(u))$ of an optional incident edge for $u \in U$. -/
def valOptU (I : PrefInstance U W E) (u : U) : Option E → ℝ
  | some e => I.valU e
  | none => I.emptyU u

/-- Valuation $p_w(M(w))$ of an optional incident edge for $w \in W$. -/
def valOptW (I : PrefInstance U W E) (w : W) : Option E → ℝ
  | some e => I.valW e
  | none => I.emptyW w

@[simp]
theorem valOptU_some (I : PrefInstance U W E) (u : U) (e : E) :
    I.valOptU u (some e) = I.valU e := by
  unfold valOptU; rfl

@[simp]
theorem valOptU_none (I : PrefInstance U W E) (u : U) :
    I.valOptU u none = I.emptyU u := by
  unfold valOptU; rfl

@[simp]
theorem valOptW_some (I : PrefInstance U W E) (w : W) (e : E) :
    I.valOptW w (some e) = I.valW e := by
  unfold valOptW; rfl

@[simp]
theorem valOptW_none (I : PrefInstance U W E) (w : W) :
    I.valOptW w none = I.emptyW w := by
  unfold valOptW; rfl

/-- An instance has strict acceptability if every agent strictly prefers any acceptable edge to
being unmatched ($p_v(\emptyset) < p_v(e)$). -/
structure StrictAcceptable (I : PrefInstance U W E) : Prop where
  /-- Every acceptable edge strictly beats $\emptyset$ for its $U$-endpoint. -/
  u_lt : ∀ e : E, I.emptyU (I.graph.uEnd e) < I.valU e
  /-- Every acceptable edge strictly beats $\emptyset$ for its $W$-endpoint. -/
  w_lt : ∀ e : E, I.emptyW (I.graph.wEnd e) < I.valW e

/-! ### Stability notions -/

/-- Edge $e \notin M$ weakly blocks $M$ if both endpoints strictly prefer $e$ over their partners
in $M$ (`main.tex:163`). -/
structure IsBlockingEdge (I : PrefInstance U W E) (M : Finset E) (e : E) : Prop where
  /-- The edge is not in $M$. -/
  notMem : e ∉ M
  /-- The $U$-endpoint strictly prefers $e$ to $M(u)$. -/
  u_prefers : I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e)) < I.valU e
  /-- The $W$-endpoint strictly prefers $e$ to $M(w)$. -/
  w_prefers : I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) < I.valW e

/-- A matching $M$ is weakly stable (or simply stable) if it has no blocking edge
(`main.tex:163`). -/
structure IsWeaklyStable (I : PrefInstance U W E) (M : Finset E) : Prop where
  /-- $M$ is a matching. -/
  isMatching : I.graph.IsMatching M
  /-- No edge weakly blocks $M$. -/
  no_blocking : ∀ e : E, ¬ I.IsBlockingEdge M e

/-- Edge $e \notin M$ super-blocks $M$ if both endpoints weakly prefer $e$ over their partners
in $M$ (`main.tex:169`). -/
structure IsSuperBlockingEdge (I : PrefInstance U W E) (M : Finset E) (e : E) : Prop where
  /-- The edge is not in $M$. -/
  notMem : e ∉ M
  /-- The $U$-endpoint weakly prefers $e$ to $M(u)$. -/
  u_prefers : I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e)) ≤ I.valU e
  /-- The $W$-endpoint weakly prefers $e$ to $M(w)$. -/
  w_prefers : I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) ≤ I.valW e

/-- A matching $M$ is super-stable if it has no super-blocking edge (`main.tex:169`). -/
structure IsSuperStable (I : PrefInstance U W E) (M : Finset E) : Prop where
  /-- $M$ is a matching. -/
  isMatching : I.graph.IsMatching M
  /-- No edge super-blocks $M$. -/
  no_blocking : ∀ e : E, ¬ I.IsSuperBlockingEdge M e

/-! ### Popularity, weak-popularity, and super-popularity -/

/-- Standard popularity vote $\mathrm{vote}_u(M, N) \in \{-1, 0, +1\}$ for $u \in U$
(`main.tex:178`). -/
noncomputable def voteU (I : PrefInstance U W E) (M N : Finset E) (u : U) : ℤ := by
  classical
  let pm := I.valOptU u (I.graph.partnerU M u)
  let pn := I.valOptU u (I.graph.partnerU N u)
  exact if pm > pn then 1 else if pm < pn then -1 else 0

/-- Standard popularity vote $\mathrm{vote}_w(M, N) \in \{-1, 0, +1\}$ for $w \in W$
(`main.tex:178`). -/
noncomputable def voteW (I : PrefInstance U W E) (M N : Finset E) (w : W) : ℤ := by
  classical
  let pm := I.valOptW w (I.graph.partnerW M w)
  let pn := I.valOptW w (I.graph.partnerW N w)
  exact if pm > pn then 1 else if pm < pn then -1 else 0

/-- Aggregate standard vote $\Delta(M, N) = \sum_{v \in U \cup W} \mathrm{vote}_v(M, N)$
(`main.tex:178`). -/
noncomputable def deltaVote [Fintype U] [Fintype W]
    (I : PrefInstance U W E) (M N : Finset E) : ℤ :=
  (∑ u : U, I.voteU M N u) + (∑ w : W, I.voteW M N w)

/-- Split `deltaVote` into its $U$-sum and $W$-sum. -/
theorem deltaVote_eq_sum_add [Fintype U] [Fintype W]
    (I : PrefInstance U W E) (M N : Finset E) :
    I.deltaVote M N = (∑ u : U, I.voteU M N u) + (∑ w : W, I.voteW M N w) := by
  unfold deltaVote; rfl

/-- A matching $M$ is popular if $\Delta(M, N) \ge 0$ for every matching $N$ (`main.tex:179`). -/
structure IsPopular [Fintype U] [Fintype W] (I : PrefInstance U W E) (M : Finset E) : Prop where
  /-- $M$ is a matching. -/
  isMatching : I.graph.IsMatching M
  /-- $M$ does not lose a head-to-head comparison to any matching $N$. -/
  delta_nonneg : ∀ N : Finset E, I.graph.IsMatching N → 0 ≤ I.deltaVote M N

/-- Weak-popularity vote $\mathrm{vote}^{\mathrm{weak}}_u(M, N) \in \{-1, 0, +1\}$ for $u \in U$:
$0$ if $M(u) = N(u)$, $-1$ if $p_u(N(u)) > p_u(M(u))$, and $+1$ otherwise (`main.tex:184`). -/
noncomputable def voteWeakU (I : PrefInstance U W E) (M N : Finset E) (u : U) : ℤ := by
  classical
  let mu := I.graph.partnerU M u
  let nu := I.graph.partnerU N u
  exact if mu = nu then 0 else if I.valOptU u mu < I.valOptU u nu then -1 else 1

/-- Weak-popularity vote $\mathrm{vote}^{\mathrm{weak}}_w(M, N) \in \{-1, 0, +1\}$ for $w \in W$
(`main.tex:184`). -/
noncomputable def voteWeakW (I : PrefInstance U W E) (M N : Finset E) (w : W) : ℤ := by
  classical
  let mw := I.graph.partnerW M w
  let nw := I.graph.partnerW N w
  exact if mw = nw then 0 else if I.valOptW w mw < I.valOptW w nw then -1 else 1

/-- Aggregate weak-popularity vote $\Delta^{\mathrm{weak}}(M, N)$ (`main.tex:189`). -/
noncomputable def deltaVoteWeak [Fintype U] [Fintype W]
    (I : PrefInstance U W E) (M N : Finset E) : ℤ :=
  (∑ u : U, I.voteWeakU M N u) + (∑ w : W, I.voteWeakW M N w)

/-- Split `deltaVoteWeak` into its $U$-sum and $W$-sum. -/
theorem deltaVoteWeak_eq_sum_add [Fintype U] [Fintype W]
    (I : PrefInstance U W E) (M N : Finset E) :
    I.deltaVoteWeak M N = (∑ u : U, I.voteWeakU M N u) + (∑ w : W, I.voteWeakW M N w) := by
  unfold deltaVoteWeak; rfl

/-- A matching $M$ is weakly-popular if $\Delta^{\mathrm{weak}}(M, N) \ge 0$ for every matching
$N$ (`main.tex:189`). -/
structure IsWeaklyPopular [Fintype U] [Fintype W] (I : PrefInstance U W E) (M : Finset E) :
    Prop where
  /-- $M$ is a matching. -/
  isMatching : I.graph.IsMatching M
  /-- $\Delta^{\mathrm{weak}}(M, N) \ge 0$ for every matching $N$. -/
  delta_nonneg : ∀ N : Finset E, I.graph.IsMatching N → 0 ≤ I.deltaVoteWeak M N

/-- Super-popularity vote $\mathrm{vote}^{\mathrm{super}}_u(M, N) \in \{-1, 0, +1\}$ for
$u \in U$: $0$ if $M(u) = N(u)$, $+1$ if $p_u(M(u)) > p_u(N(u))$, and $-1$ if
$p_u(N(u)) \ge p_u(M(u))$ and $M(u) \ne N(u)$ (`main.tex:206`). -/
noncomputable def voteSuperU (I : PrefInstance U W E) (M N : Finset E) (u : U) : ℤ := by
  classical
  let mu := I.graph.partnerU M u
  let nu := I.graph.partnerU N u
  exact if mu = nu then 0 else if I.valOptU u nu < I.valOptU u mu then 1 else -1

/-- Super-popularity vote $\mathrm{vote}^{\mathrm{super}}_w(M, N) \in \{-1, 0, +1\}$ for
$w \in W$ (`main.tex:206`). -/
noncomputable def voteSuperW (I : PrefInstance U W E) (M N : Finset E) (w : W) : ℤ := by
  classical
  let mw := I.graph.partnerW M w
  let nw := I.graph.partnerW N w
  exact if mw = nw then 0 else if I.valOptW w nw < I.valOptW w mw then 1 else -1

/-- Aggregate super-popularity vote $\Delta^{\mathrm{super}}(M, N)$ (`main.tex:208`). -/
noncomputable def deltaVoteSuper [Fintype U] [Fintype W]
    (I : PrefInstance U W E) (M N : Finset E) : ℤ :=
  (∑ u : U, I.voteSuperU M N u) + (∑ w : W, I.voteSuperW M N w)

/-- Split `deltaVoteSuper` into its $U$-sum and $W$-sum. -/
theorem deltaVoteSuper_eq_sum_add [Fintype U] [Fintype W]
    (I : PrefInstance U W E) (M N : Finset E) :
    I.deltaVoteSuper M N = (∑ u : U, I.voteSuperU M N u) + (∑ w : W, I.voteSuperW M N w) := by
  unfold deltaVoteSuper; rfl

/-- A matching $M$ is super-popular if $\Delta^{\mathrm{super}}(M, N) \ge 0$ for every matching
$N$ (`main.tex:208`). -/
structure IsSuperPopular [Fintype U] [Fintype W] (I : PrefInstance U W E) (M : Finset E) :
    Prop where
  /-- $M$ is a matching. -/
  isMatching : I.graph.IsMatching M
  /-- $\Delta^{\mathrm{super}}(M, N) \ge 0$ for every matching $N$. -/
  delta_nonneg : ∀ N : Finset E, I.graph.IsMatching N → 0 ≤ I.deltaVoteSuper M N

/-! ### Semantic evaluation lemmas for votes -/

/-- `voteU` is `0` when $M(u) = N(u)$. -/
theorem voteU_eq_zero_of_eq {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (h : I.graph.partnerU M u = I.graph.partnerU N u) :
    I.voteU M N u = 0 := by
  classical
  unfold voteU; simp [h]

/-- `voteU` is `+1` when $p_u(N(u)) < p_u(M(u))$. -/
theorem voteU_eq_one {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (hlt : I.valOptU u (I.graph.partnerU N u) < I.valOptU u (I.graph.partnerU M u)) :
    I.voteU M N u = 1 := by
  classical
  unfold voteU; simp [hlt]

/-- `voteU` is `-1` when $p_u(M(u)) < p_u(N(u))$. -/
theorem voteU_eq_neg_one {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (hlt : I.valOptU u (I.graph.partnerU M u) < I.valOptU u (I.graph.partnerU N u)) :
    I.voteU M N u = -1 := by
  classical
  unfold voteU; simp [hlt, not_lt_of_gt hlt]

/-- `voteU` is `0` when $p_u(M(u)) = p_u(N(u))$. -/
theorem voteU_eq_zero_of_val_eq {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (heq : I.valOptU u (I.graph.partnerU M u) = I.valOptU u (I.graph.partnerU N u)) :
    I.voteU M N u = 0 := by
  classical
  unfold voteU; simp [heq]

/-- Upper bound `voteU ≤ 1`. -/
theorem voteU_le_one (I : PrefInstance U W E) (M N : Finset E) (u : U) :
    I.voteU M N u ≤ 1 := by
  classical
  unfold voteU; dsimp only; split_ifs <;> omega

/-- Lower bound `-1 ≤ voteU`. -/
theorem neg_one_le_voteU (I : PrefInstance U W E) (M N : Finset E) (u : U) :
    -1 ≤ I.voteU M N u := by
  classical
  unfold voteU; dsimp only; split_ifs <;> omega

/-- `voteW` is `0` when $M(w) = N(w)$. -/
theorem voteW_eq_zero_of_eq {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (h : I.graph.partnerW M w = I.graph.partnerW N w) :
    I.voteW M N w = 0 := by
  classical
  unfold voteW; simp [h]

/-- `voteW` is `+1` when $p_w(N(w)) < p_w(M(w))$. -/
theorem voteW_eq_one {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (hlt : I.valOptW w (I.graph.partnerW N w) < I.valOptW w (I.graph.partnerW M w)) :
    I.voteW M N w = 1 := by
  classical
  unfold voteW; simp [hlt]

/-- `voteW` is `-1` when $p_w(M(w)) < p_w(N(w))$. -/
theorem voteW_eq_neg_one {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (hlt : I.valOptW w (I.graph.partnerW M w) < I.valOptW w (I.graph.partnerW N w)) :
    I.voteW M N w = -1 := by
  classical
  unfold voteW; simp [hlt, not_lt_of_gt hlt]

/-- `voteW` is `0` when $p_w(M(w)) = p_w(N(w))$. -/
theorem voteW_eq_zero_of_val_eq {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (heq : I.valOptW w (I.graph.partnerW M w) = I.valOptW w (I.graph.partnerW N w)) :
    I.voteW M N w = 0 := by
  classical
  unfold voteW; simp [heq]

/-- Upper bound `voteW ≤ 1`. -/
theorem voteW_le_one (I : PrefInstance U W E) (M N : Finset E) (w : W) :
    I.voteW M N w ≤ 1 := by
  classical
  unfold voteW; dsimp only; split_ifs <;> omega

/-- Lower bound `-1 ≤ voteW`. -/
theorem neg_one_le_voteW (I : PrefInstance U W E) (M N : Finset E) (w : W) :
    -1 ≤ I.voteW M N w := by
  classical
  unfold voteW; dsimp only; split_ifs <;> omega

/-- `voteWeakU` is `0` when $M(u) = N(u)$. -/
theorem voteWeakU_eq_zero_of_eq {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (h : I.graph.partnerU M u = I.graph.partnerU N u) :
    I.voteWeakU M N u = 0 := by
  classical
  unfold voteWeakU; simp [h]

/-- `voteWeakU` is `-1` when $M(u) \ne N(u)$ and $p_u(M(u)) < p_u(N(u))$. -/
theorem voteWeakU_eq_neg_one {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (hne : I.graph.partnerU M u ≠ I.graph.partnerU N u)
    (hlt : I.valOptU u (I.graph.partnerU M u) < I.valOptU u (I.graph.partnerU N u)) :
    I.voteWeakU M N u = -1 := by
  classical
  unfold voteWeakU; simp [hne, hlt]

/-- `voteWeakU` is `+1` when $M(u) \ne N(u)$ and $p_u(N(u)) \le p_u(M(u))$. -/
theorem voteWeakU_eq_one {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (hne : I.graph.partnerU M u ≠ I.graph.partnerU N u)
    (hle : I.valOptU u (I.graph.partnerU N u) ≤ I.valOptU u (I.graph.partnerU M u)) :
    I.voteWeakU M N u = 1 := by
  classical
  unfold voteWeakU; simp [hne, not_lt_of_ge hle]

/-- `voteWeakW` is `0` when $M(w) = N(w)$. -/
theorem voteWeakW_eq_zero_of_eq {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (h : I.graph.partnerW M w = I.graph.partnerW N w) :
    I.voteWeakW M N w = 0 := by
  classical
  unfold voteWeakW; simp [h]

/-- `voteWeakW` is `-1` when $M(w) \ne N(w)$ and $p_w(M(w)) < p_w(N(w))$. -/
theorem voteWeakW_eq_neg_one {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (hne : I.graph.partnerW M w ≠ I.graph.partnerW N w)
    (hlt : I.valOptW w (I.graph.partnerW M w) < I.valOptW w (I.graph.partnerW N w)) :
    I.voteWeakW M N w = -1 := by
  classical
  unfold voteWeakW; simp [hne, hlt]

/-- `voteWeakW` is `+1` when $M(w) \ne N(w)$ and $p_w(N(w)) \le p_w(M(w))$. -/
theorem voteWeakW_eq_one {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (hne : I.graph.partnerW M w ≠ I.graph.partnerW N w)
    (hle : I.valOptW w (I.graph.partnerW N w) ≤ I.valOptW w (I.graph.partnerW M w)) :
    I.voteWeakW M N w = 1 := by
  classical
  unfold voteWeakW; simp [hne, not_lt_of_ge hle]

/-- `voteWeakU` is `+1` when $M(u) = \text{some } e$ and $N(u) = \text{none}$. -/
theorem voteWeakU_of_some_none {I : PrefInstance U W E} {M N : Finset E} {u : U} {e : E}
    (hmu : I.graph.partnerU M u = some e) (hnu : I.graph.partnerU N u = none) :
    I.voteWeakU M N u = 1 := by
  apply I.voteWeakU_eq_one (by rw [hmu, hnu]; simp)
  rw [hmu, hnu, valOptU_none, valOptU_some]
  linarith [I.emptyU_nonpos u, I.valU_nonneg e]

/-- `voteWeakW` is `+1` when $M(w) = \text{some } e$ and $N(w) = \text{none}$. -/
theorem voteWeakW_of_some_none {I : PrefInstance U W E} {M N : Finset E} {w : W} {e : E}
    (hmw : I.graph.partnerW M w = some e) (hnw : I.graph.partnerW N w = none) :
    I.voteWeakW M N w = 1 := by
  apply I.voteWeakW_eq_one (by rw [hmw, hnw]; simp)
  rw [hmw, hnw, valOptW_none, valOptW_some]
  linarith [I.emptyW_nonpos w, I.valW_nonneg e]

/-- Lower bound `-1 ≤ voteWeakU`. -/
theorem neg_one_le_voteWeakU (I : PrefInstance U W E) (M N : Finset E) (u : U) :
    -1 ≤ I.voteWeakU M N u := by
  classical
  unfold voteWeakU; dsimp only; split_ifs <;> omega

/-- Lower bound `-1 ≤ voteWeakW`. -/
theorem neg_one_le_voteWeakW (I : PrefInstance U W E) (M N : Finset E) (w : W) :
    -1 ≤ I.voteWeakW M N w := by
  classical
  unfold voteWeakW; dsimp only; split_ifs <;> omega

/-- Upper bound `voteWeakU ≤ 1`. -/
theorem voteWeakU_le_one (I : PrefInstance U W E) (M N : Finset E) (u : U) :
    I.voteWeakU M N u ≤ 1 := by
  classical
  unfold voteWeakU; dsimp only; split_ifs <;> omega

/-- Upper bound `voteWeakW ≤ 1`. -/
theorem voteWeakW_le_one (I : PrefInstance U W E) (M N : Finset E) (w : W) :
    I.voteWeakW M N w ≤ 1 := by
  classical
  unfold voteWeakW; dsimp only; split_ifs <;> omega

/-- `voteSuperU` is `0` when $M(u) = N(u)$. -/
theorem voteSuperU_eq_zero_of_eq {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (h : I.graph.partnerU M u = I.graph.partnerU N u) :
    I.voteSuperU M N u = 0 := by
  classical
  unfold voteSuperU; simp [h]

/-- `voteSuperU` is `+1` when $M(u) \ne N(u)$ and $p_u(N(u)) < p_u(M(u))$. -/
theorem voteSuperU_eq_one {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (hne : I.graph.partnerU M u ≠ I.graph.partnerU N u)
    (hlt : I.valOptU u (I.graph.partnerU N u) < I.valOptU u (I.graph.partnerU M u)) :
    I.voteSuperU M N u = 1 := by
  classical
  unfold voteSuperU; simp [hne, hlt]

/-- `voteSuperU` is `-1` when $M(u) \ne N(u)$ and $p_u(M(u)) \le p_u(N(u))$. -/
theorem voteSuperU_eq_neg_one {I : PrefInstance U W E} {M N : Finset E} {u : U}
    (hne : I.graph.partnerU M u ≠ I.graph.partnerU N u)
    (hle : I.valOptU u (I.graph.partnerU M u) ≤ I.valOptU u (I.graph.partnerU N u)) :
    I.voteSuperU M N u = -1 := by
  classical
  unfold voteSuperU; simp [hne, not_lt_of_ge hle]

/-- `voteSuperW` is `0` when $M(w) = N(w)$. -/
theorem voteSuperW_eq_zero_of_eq {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (h : I.graph.partnerW M w = I.graph.partnerW N w) :
    I.voteSuperW M N w = 0 := by
  classical
  unfold voteSuperW; simp [h]

/-- `voteSuperW` is `+1` when $M(w) \ne N(w)$ and $p_w(N(w)) < p_w(M(w))$. -/
theorem voteSuperW_eq_one {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (hne : I.graph.partnerW M w ≠ I.graph.partnerW N w)
    (hlt : I.valOptW w (I.graph.partnerW N w) < I.valOptW w (I.graph.partnerW M w)) :
    I.voteSuperW M N w = 1 := by
  classical
  unfold voteSuperW; simp [hne, hlt]

/-- `voteSuperW` is `-1` when $M(w) \ne N(w)$ and $p_w(M(w)) \le p_w(N(w))$. -/
theorem voteSuperW_eq_neg_one {I : PrefInstance U W E} {M N : Finset E} {w : W}
    (hne : I.graph.partnerW M w ≠ I.graph.partnerW N w)
    (hle : I.valOptW w (I.graph.partnerW M w) ≤ I.valOptW w (I.graph.partnerW N w)) :
    I.voteSuperW M N w = -1 := by
  classical
  unfold voteSuperW; simp [hne, not_lt_of_ge hle]

/-- When preferences on $u$ are strict (distinct incident edges have distinct valuations and
every edge strictly beats $\emptyset$), `voteWeakU` and `voteU` coincide. -/
theorem voteWeakU_eq_voteU_of_strict {I : PrefInstance U W E} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) {u : U}
    (hacc : ∀ e : E, I.graph.uEnd e = u → I.emptyU u < I.valU e)
    (hinj : ∀ e₁ e₂ : E, I.graph.uEnd e₁ = u → I.graph.uEnd e₂ = u →
      I.valU e₁ = I.valU e₂ → e₁ = e₂) :
    I.voteWeakU M N u = I.voteU M N u := by
  classical
  unfold voteWeakU voteU
  dsimp only
  cases hmu : I.graph.partnerU M u with
  | none =>
    cases hnu : I.graph.partnerU N u with
    | none => simp
    | some e =>
      have heu := ((I.graph.partnerU_eq_some_iff hN).1 hnu).2
      have hlt : I.emptyU u < I.valU e := hacc e heu
      simp [valOptU, hlt, not_lt_of_gt hlt]
  | some e₁ =>
    have he₁u := ((I.graph.partnerU_eq_some_iff hM).1 hmu).2
    cases hnu : I.graph.partnerU N u with
    | none =>
      have hlt : I.emptyU u < I.valU e₁ := hacc e₁ he₁u
      simp [valOptU, hlt, not_lt_of_gt hlt]
    | some e₂ =>
      have he₂u := ((I.graph.partnerU_eq_some_iff hN).1 hnu).2
      by_cases heq : e₁ = e₂
      · subst heq; simp
      · have hne : I.valU e₁ ≠ I.valU e₂ := fun hv => heq (hinj e₁ e₂ he₁u he₂u hv)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [valOptU, heq, hlt, not_lt_of_gt hlt]
        · simp [valOptU, heq, hgt, not_lt_of_gt hgt]

/-- Strict-preference coincidence of `voteSuperU` and `voteU`. -/
theorem voteSuperU_eq_voteU_of_strict {I : PrefInstance U W E} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) {u : U}
    (hacc : ∀ e : E, I.graph.uEnd e = u → I.emptyU u < I.valU e)
    (hinj : ∀ e₁ e₂ : E, I.graph.uEnd e₁ = u → I.graph.uEnd e₂ = u →
      I.valU e₁ = I.valU e₂ → e₁ = e₂) :
    I.voteSuperU M N u = I.voteU M N u := by
  classical
  unfold voteSuperU voteU
  dsimp only
  cases hmu : I.graph.partnerU M u with
  | none =>
    cases hnu : I.graph.partnerU N u with
    | none => simp
    | some e =>
      have heu := ((I.graph.partnerU_eq_some_iff hN).1 hnu).2
      have hlt : I.emptyU u < I.valU e := hacc e heu
      simp [valOptU, hlt, not_lt_of_gt hlt]
  | some e₁ =>
    have he₁u := ((I.graph.partnerU_eq_some_iff hM).1 hmu).2
    cases hnu : I.graph.partnerU N u with
    | none =>
      have hlt : I.emptyU u < I.valU e₁ := hacc e₁ he₁u
      simp [valOptU, hlt]
    | some e₂ =>
      have he₂u := ((I.graph.partnerU_eq_some_iff hN).1 hnu).2
      by_cases heq : e₁ = e₂
      · subst heq; simp
      · have hne : I.valU e₁ ≠ I.valU e₂ := fun hv => heq (hinj e₁ e₂ he₁u he₂u hv)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [valOptU, heq, hlt, not_lt_of_gt hlt]
        · simp [valOptU, heq, hgt]

/-- Strict-preference coincidence of `voteWeakW` and `voteW`. -/
theorem voteWeakW_eq_voteW_of_strict {I : PrefInstance U W E} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) {w : W}
    (hacc : ∀ e : E, I.graph.wEnd e = w → I.emptyW w < I.valW e)
    (hinj : ∀ e₁ e₂ : E, I.graph.wEnd e₁ = w → I.graph.wEnd e₂ = w →
      I.valW e₁ = I.valW e₂ → e₁ = e₂) :
    I.voteWeakW M N w = I.voteW M N w := by
  classical
  unfold voteWeakW voteW
  dsimp only
  cases hmw : I.graph.partnerW M w with
  | none =>
    cases hnw : I.graph.partnerW N w with
    | none => simp
    | some e =>
      have hew := ((I.graph.partnerW_eq_some_iff hN).1 hnw).2
      have hlt : I.emptyW w < I.valW e := hacc e hew
      simp [valOptW, hlt, not_lt_of_gt hlt]
  | some e₁ =>
    have he₁w := ((I.graph.partnerW_eq_some_iff hM).1 hmw).2
    cases hnw : I.graph.partnerW N w with
    | none =>
      have hlt : I.emptyW w < I.valW e₁ := hacc e₁ he₁w
      simp [valOptW, hlt, not_lt_of_gt hlt]
    | some e₂ =>
      have he₂w := ((I.graph.partnerW_eq_some_iff hN).1 hnw).2
      by_cases heq : e₁ = e₂
      · subst heq; simp
      · have hne : I.valW e₁ ≠ I.valW e₂ := fun hv => heq (hinj e₁ e₂ he₁w he₂w hv)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [valOptW, heq, hlt, not_lt_of_gt hlt]
        · simp [valOptW, heq, hgt, not_lt_of_gt hgt]

/-- Strict-preference coincidence of `voteSuperW` and `voteW`. -/
theorem voteSuperW_eq_voteW_of_strict {I : PrefInstance U W E} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) {w : W}
    (hacc : ∀ e : E, I.graph.wEnd e = w → I.emptyW w < I.valW e)
    (hinj : ∀ e₁ e₂ : E, I.graph.wEnd e₁ = w → I.graph.wEnd e₂ = w →
      I.valW e₁ = I.valW e₂ → e₁ = e₂) :
    I.voteSuperW M N w = I.voteW M N w := by
  classical
  unfold voteSuperW voteW
  dsimp only
  cases hmw : I.graph.partnerW M w with
  | none =>
    cases hnw : I.graph.partnerW N w with
    | none => simp
    | some e =>
      have hew := ((I.graph.partnerW_eq_some_iff hN).1 hnw).2
      have hlt : I.emptyW w < I.valW e := hacc e hew
      simp [valOptW, hlt, not_lt_of_gt hlt]
  | some e₁ =>
    have he₁w := ((I.graph.partnerW_eq_some_iff hM).1 hmw).2
    cases hnw : I.graph.partnerW N w with
    | none =>
      have hlt : I.emptyW w < I.valW e₁ := hacc e₁ he₁w
      simp [valOptW, hlt]
    | some e₂ =>
      have he₂w := ((I.graph.partnerW_eq_some_iff hN).1 hnw).2
      by_cases heq : e₁ = e₂
      · subst heq; simp
      · have hne : I.valW e₁ ≠ I.valW e₂ := fun hv => heq (hinj e₁ e₂ he₁w he₂w hv)
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · simp [valOptW, heq, hlt, not_lt_of_gt hlt]
        · simp [valOptW, heq, hgt]

/-- Under strict preferences and strict acceptability, `deltaVoteWeak` coincides with
`deltaVote`. -/
theorem deltaVoteWeak_eq_deltaVote_of_strict [Fintype U] [Fintype W]
    {I : PrefInstance U W E} {M N : Finset E}
    (hinjU : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.uEnd e₁ = I.graph.uEnd e₂ → I.valU e₁ ≠ I.valU e₂)
    (hinjW : ∀ e₁ e₂ : E, e₁ ≠ e₂ → I.graph.wEnd e₁ = I.graph.wEnd e₂ → I.valW e₁ ≠ I.valW e₂)
    (hacc : I.StrictAcceptable)
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) :
    I.deltaVoteWeak M N = I.deltaVote M N := by
  rw [deltaVoteWeak_eq_sum_add, deltaVote_eq_sum_add]
  congr 1
  · apply Finset.sum_congr rfl; intro u _
    exact voteWeakU_eq_voteU_of_strict hM hN (fun e he => he ▸ hacc.1 e)
      (fun e₁ e₂ h1 h2 hv => by_contra fun hne => hinjU e₁ e₂ hne (h1.trans h2.symm) hv)
  · apply Finset.sum_congr rfl; intro w _
    exact voteWeakW_eq_voteW_of_strict hM hN (fun e he => he ▸ hacc.2 e)
      (fun e₁ e₂ h1 h2 hv => by_contra fun hne => hinjW e₁ e₂ hne (h1.trans h2.symm) hv)

/-- Every weakly-popular matching under strict acceptability is maximal (`main.tex:261, 523`). -/
theorem IsWeaklyPopular.isMaximalMatching [Fintype U] [Fintype W]
    {I : PrefInstance U W E} (hacc : I.StrictAcceptable) {M : Finset E}
    (hM : I.IsWeaklyPopular M) : I.graph.IsMaximalMatching M := by
  classical
  rw [BipartiteGraph.isMaximalMatching_iff]
  refine ⟨hM.1, fun e => ?_⟩
  by_contra hcov
  push Not at hcov
  obtain ⟨hu, hw⟩ := hcov
  let N : Finset E := insert e M
  have hN : I.graph.IsMatching N := by
    constructor
    · intro e₁ h₁ e₂ h₂ heq
      rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd ⟨e₂, h₂', heq.symm⟩ hu
      · exact absurd ⟨e₁, h₁', heq⟩ hu
      · exact hM.1.1 e₁ h₁' e₂ h₂' heq
    · intro e₁ h₁ e₂ h₂ heq
      rcases mem_insert.mp h₁ with rfl | h₁' <;> rcases mem_insert.mp h₂ with rfl | h₂'
      · rfl
      · exact absurd ⟨e₂, h₂', heq.symm⟩ hw
      · exact absurd ⟨e₁, h₁', heq⟩ hw
      · exact hM.1.2 e₁ h₁' e₂ h₂' heq
  have hge := hM.2 N hN
  have hsumU : ∑ u : U, I.voteWeakU M N u = -1 := by
    rw [Finset.sum_eq_single (I.graph.uEnd e)]
    · have hmu : I.graph.partnerU M (I.graph.uEnd e) = none :=
        I.graph.partnerU_eq_none_iff.2 hu
      have hnu : I.graph.partnerU N (I.graph.uEnd e) = some e :=
        I.graph.partnerU_of_mem hN (mem_insert_self _ _)
      exact I.voteWeakU_eq_neg_one (by rw [hmu, hnu]; simp) (by rw [hmu, hnu]; exact hacc.1 e)
    · intro u _ hne
      apply I.voteWeakU_eq_zero_of_eq
      cases h1 : I.graph.partnerU M u with
      | none =>
        symm; rw [I.graph.partnerU_eq_none_iff]
        rintro ⟨e', he'N, rfl⟩
        rcases mem_insert.mp he'N with rfl | he'M
        · exact hne rfl
        · exact (I.graph.partnerU_eq_none_iff.1 h1) ⟨e', he'M, rfl⟩
      | some e' =>
        have ⟨he'M, he'u⟩ := (I.graph.partnerU_eq_some_iff hM.1).1 h1
        symm; exact (I.graph.partnerU_eq_some_iff hN).2 ⟨mem_insert_of_mem he'M, he'u⟩
    · intro h; exact absurd (mem_univ _) h
  have hsumW : ∑ w : W, I.voteWeakW M N w = -1 := by
    rw [Finset.sum_eq_single (I.graph.wEnd e)]
    · have hmw : I.graph.partnerW M (I.graph.wEnd e) = none :=
        I.graph.partnerW_eq_none_iff.2 hw
      have hnw : I.graph.partnerW N (I.graph.wEnd e) = some e :=
        I.graph.partnerW_of_mem hN (mem_insert_self _ _)
      exact I.voteWeakW_eq_neg_one (by rw [hmw, hnw]; simp) (by rw [hmw, hnw]; exact hacc.2 e)
    · intro w _ hne
      apply I.voteWeakW_eq_zero_of_eq
      cases h1 : I.graph.partnerW M w with
      | none =>
        symm; rw [I.graph.partnerW_eq_none_iff]
        rintro ⟨e', he'N, rfl⟩
        rcases mem_insert.mp he'N with rfl | he'M
        · exact hne rfl
        · exact (I.graph.partnerW_eq_none_iff.1 h1) ⟨e', he'M, rfl⟩
      | some e' =>
        have ⟨he'M, he'w⟩ := (I.graph.partnerW_eq_some_iff hM.1).1 h1
        symm; exact (I.graph.partnerW_eq_some_iff hN).2 ⟨mem_insert_of_mem he'M, he'w⟩
    · intro h; exact absurd (mem_univ _) h
  unfold deltaVoteWeak at hge
  omega

/-- Every super-popular matching is weakly-popular. -/
theorem IsSuperPopular.isWeaklyPopular [Fintype U] [Fintype W]
    {I : PrefInstance U W E} {M : Finset E} (hM : I.IsSuperPopular M) :
    I.IsWeaklyPopular M := by
  refine ⟨hM.1, fun N hN => le_trans (hM.2 N hN) ?_⟩
  unfold deltaVoteSuper deltaVoteWeak
  apply add_le_add <;> apply sum_le_sum <;> intro v _
  · unfold voteSuperU voteWeakU
    dsimp only
    split_ifs <;> first | omega | linarith
  · unfold voteSuperW voteWeakW
    dsimp only
    split_ifs <;> first | omega | linarith

end PrefInstance

/-! ### $\gamma$-min stability and $\gamma$-popularity -/

namespace GammaInstance

variable {U W E : Type*}

/-- Edge $e = (u, w) \notin M$ $\gamma$-min blocks $M$ if $p_u(e) \ge p_u(M(u)) + \gamma_e^u$
and $p_w(e) \ge p_w(M(w)) + \gamma_e^w$ (`main.tex:174`). -/
structure IsGammaMinBlocking (I : GammaInstance U W E) (M : Finset E) (e : E) : Prop where
  /-- The edge is not in $M$. -/
  notMem : e ∉ M
  /-- The $U$-endpoint improves by at least $\gamma_e^u$. -/
  u_improves : I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e)) + I.gammaU e ≤
    I.valU e
  /-- The $W$-endpoint improves by at least $\gamma_e^w$. -/
  w_improves : I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) + I.gammaW e ≤
    I.valW e

/-- A matching $M$ is $\gamma$-min stable if it has no $\gamma$-min blocking edge
(`main.tex:174`). -/
structure IsGammaMinStable (I : GammaInstance U W E) (M : Finset E) : Prop where
  /-- $M$ is a matching. -/
  isMatching : I.graph.IsMatching M
  /-- No edge $\gamma$-min blocks $M$. -/
  no_blocking : ∀ e : E, ¬ I.IsGammaMinBlocking M e

/-- $\gamma$-popularity vote $\mathrm{vote}^\gamma_u(M, N) \in \{-1, 0, +1\}$ for $u \in U$
(`main.tex:198`):
* $0$ if $M(u) = N(u)$,
* $-1$ if $N(u) = e \in E$ and $p_u(e) \ge p_u(M(u)) + \gamma_e^u$,
* $+1$ otherwise (when $M(u) \ne N(u)$, including $N(u) = \emptyset$). -/
noncomputable def voteGammaU (I : GammaInstance U W E) (M N : Finset E) (u : U) : ℤ := by
  classical
  let mu := I.graph.partnerU M u
  let nu := I.graph.partnerU N u
  exact if mu = nu then 0 else match nu with
    | none => 1
    | some e => if I.valOptU u mu + I.gammaU e ≤ I.valU e then -1 else 1

/-- $\gamma$-popularity vote $\mathrm{vote}^\gamma_w(M, N) \in \{-1, 0, +1\}$ for $w \in W$
(`main.tex:198`). -/
noncomputable def voteGammaW (I : GammaInstance U W E) (M N : Finset E) (w : W) : ℤ := by
  classical
  let mw := I.graph.partnerW M w
  let nw := I.graph.partnerW N w
  exact if mw = nw then 0 else match nw with
    | none => 1
    | some e => if I.valOptW w mw + I.gammaW e ≤ I.valW e then -1 else 1

/-- Aggregate $\gamma$-popularity vote $\Delta^\gamma(M, N)$ (`main.tex:200`). -/
noncomputable def deltaVoteGamma [Fintype U] [Fintype W]
    (I : GammaInstance U W E) (M N : Finset E) : ℤ :=
  (∑ u : U, I.voteGammaU M N u) + (∑ w : W, I.voteGammaW M N w)

/-- Split `deltaVoteGamma` into its $U$-sum and $W$-sum. -/
theorem deltaVoteGamma_eq_sum_add [Fintype U] [Fintype W]
    (I : GammaInstance U W E) (M N : Finset E) :
    I.deltaVoteGamma M N = (∑ u : U, I.voteGammaU M N u) + (∑ w : W, I.voteGammaW M N w) := by
  unfold deltaVoteGamma; rfl

/-- A matching $M$ is $\gamma$-popular if $\Delta^\gamma(M, N) \ge 0$ for every matching $N$
(`main.tex:200`). -/
structure IsGammaPopular [Fintype U] [Fintype W] (I : GammaInstance U W E) (M : Finset E) :
    Prop where
  /-- $M$ is a matching. -/
  isMatching : I.graph.IsMatching M
  /-- $\Delta^\gamma(M, N) \ge 0$ for every matching $N$. -/
  delta_nonneg : ∀ N : Finset E, I.graph.IsMatching N → 0 ≤ I.deltaVoteGamma M N

/-- Lower bound $-1 \le \mathrm{vote}^\gamma_u(M, N)$. -/
theorem neg_one_le_voteGammaU (I : GammaInstance U W E) (M N : Finset E) (u : U) :
    -1 ≤ I.voteGammaU M N u := by
  classical
  unfold voteGammaU
  dsimp only
  split_ifs
  · omega
  · cases I.graph.partnerU N u <;> (dsimp only; try split_ifs) <;> omega

/-- Lower bound $-1 \le \mathrm{vote}^\gamma_w(M, N)$. -/
theorem neg_one_le_voteGammaW (I : GammaInstance U W E) (M N : Finset E) (w : W) :
    -1 ≤ I.voteGammaW M N w := by
  classical
  unfold voteGammaW
  dsimp only
  split_ifs
  · omega
  · cases I.graph.partnerW N w <;> (dsimp only; try split_ifs) <;> omega

/-- If $M(u) = N(u)$, then $\mathrm{vote}^\gamma_u(M, N) = 0$. -/
theorem voteGammaU_eq_zero_of_eq {I : GammaInstance U W E} {M N : Finset E} {u : U}
    (h : I.graph.partnerU M u = I.graph.partnerU N u) :
    I.voteGammaU M N u = 0 := by
  classical
  unfold voteGammaU; simp [h]

/-- If $M(w) = N(w)$, then $\mathrm{vote}^\gamma_w(M, N) = 0$. -/
theorem voteGammaW_eq_zero_of_eq {I : GammaInstance U W E} {M N : Finset E} {w : W}
    (h : I.graph.partnerW M w = I.graph.partnerW N w) :
    I.voteGammaW M N w = 0 := by
  classical
  unfold voteGammaW; simp [h]

/-- If $u$ is unmatched in both $M$ and $N$, then $\mathrm{vote}^\gamma_u(M, N) = 0$. -/
theorem voteGammaU_of_none_none {I : GammaInstance U W E} {M N : Finset E} {u : U}
    (hmu : I.graph.partnerU M u = none) (hnu : I.graph.partnerU N u = none) :
    I.voteGammaU M N u = 0 :=
  I.voteGammaU_eq_zero_of_eq (hmu.trans hnu.symm)

/-- If $u$ is matched in $M$ and unmatched in $N$, then $\mathrm{vote}^\gamma_u(M, N) = +1$. -/
theorem voteGammaU_of_some_none {I : GammaInstance U W E} {M N : Finset E} {u : U} {f : E}
    (hmu : I.graph.partnerU M u = some f) (hnu : I.graph.partnerU N u = none) :
    I.voteGammaU M N u = 1 := by
  classical
  unfold voteGammaU; simp [hmu, hnu]

/-- If $w$ is unmatched in both $M$ and $N$, then $\mathrm{vote}^\gamma_w(M, N) = 0$. -/
theorem voteGammaW_of_none_none {I : GammaInstance U W E} {M N : Finset E} {w : W}
    (hmw : I.graph.partnerW M w = none) (hnw : I.graph.partnerW N w = none) :
    I.voteGammaW M N w = 0 :=
  I.voteGammaW_eq_zero_of_eq (hmw.trans hnw.symm)

/-- If $w$ is matched in $M$ and unmatched in $N$, then $\mathrm{vote}^\gamma_w(M, N) = +1$. -/
theorem voteGammaW_of_some_none {I : GammaInstance U W E} {M N : Finset E} {w : W} {g : E}
    (hmw : I.graph.partnerW M w = some g) (hnw : I.graph.partnerW N w = none) :
    I.voteGammaW M N w = 1 := by
  classical
  unfold voteGammaW; simp [hmw, hnw]

/-- If $e \in M \cap N$, then $\mathrm{vote}^\gamma_{u}(M, N) = 0$. -/
theorem voteGammaU_of_mem_inter {I : GammaInstance U W E} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) {e : E}
    (heM : e ∈ M) (heN : e ∈ N) :
    I.voteGammaU M N (I.graph.uEnd e) = 0 :=
  I.voteGammaU_eq_zero_of_eq ((I.graph.partnerU_of_mem hM heM).trans
    (I.graph.partnerU_of_mem hN heN).symm)

/-- If $e \in M \cap N$, then $\mathrm{vote}^\gamma_{w}(M, N) = 0$. -/
theorem voteGammaW_of_mem_inter {I : GammaInstance U W E} {M N : Finset E}
    (hM : I.graph.IsMatching M) (hN : I.graph.IsMatching N) {e : E}
    (heM : e ∈ M) (heN : e ∈ N) :
    I.voteGammaW M N (I.graph.wEnd e) = 0 :=
  I.voteGammaW_eq_zero_of_eq ((I.graph.partnerW_of_mem hM heM).trans
    (I.graph.partnerW_of_mem hN heN).symm)

/-- If $N(u) = e \ne M(u)$ and $p_u(M(u)) + \gamma_e^u \le p_u(e)$, then
$\mathrm{vote}^\gamma_u(M, N) = -1$. -/
theorem voteGammaU_eq_neg_one {I : GammaInstance U W E} {M N : Finset E} {u : U} {e : E}
    (hne : I.graph.partnerU M u ≠ some e) (hnu : I.graph.partnerU N u = some e)
    (hle : I.valOptU u (I.graph.partnerU M u) + I.gammaU e ≤ I.valU e) :
    I.voteGammaU M N u = -1 := by
  classical
  unfold voteGammaU; simp [hne, hnu, hle]

/-- If $N(u) = e \ne M(u)$ and $p_u(e) < p_u(M(u)) + \gamma_e^u$, then
$\mathrm{vote}^\gamma_u(M, N) = +1$. -/
theorem voteGammaU_eq_one {I : GammaInstance U W E} {M N : Finset E} {u : U} {e : E}
    (hne : I.graph.partnerU M u ≠ some e) (hnu : I.graph.partnerU N u = some e)
    (hlt : I.valU e < I.valOptU u (I.graph.partnerU M u) + I.gammaU e) :
    I.voteGammaU M N u = 1 := by
  classical
  unfold voteGammaU; simp [hne, hnu, not_le_of_gt hlt]

/-- If $N(w) = e \ne M(w)$ and $p_w(M(w)) + \gamma_e^w \le p_w(e)$, then
$\mathrm{vote}^\gamma_w(M, N) = -1$. -/
theorem voteGammaW_eq_neg_one {I : GammaInstance U W E} {M N : Finset E} {w : W} {e : E}
    (hne : I.graph.partnerW M w ≠ some e) (hnw : I.graph.partnerW N w = some e)
    (hle : I.valOptW w (I.graph.partnerW M w) + I.gammaW e ≤ I.valW e) :
    I.voteGammaW M N w = -1 := by
  classical
  unfold voteGammaW; simp [hne, hnw, hle]

/-- If $N(w) = e \ne M(w)$ and $p_w(e) < p_w(M(w)) + \gamma_e^w$, then
$\mathrm{vote}^\gamma_w(M, N) = +1$. -/
theorem voteGammaW_eq_one {I : GammaInstance U W E} {M N : Finset E} {w : W} {e : E}
    (hne : I.graph.partnerW M w ≠ some e) (hnw : I.graph.partnerW N w = some e)
    (hlt : I.valW e < I.valOptW w (I.graph.partnerW M w) + I.gammaW e) :
    I.voteGammaW M N w = 1 := by
  classical
  unfold voteGammaW; simp [hne, hnw, not_le_of_gt hlt]

/-- **Theorem 1** (`main.tex:231-233`): Any $\gamma$-min stable matching $M$ is also
$\gamma$-popular. -/
theorem IsGammaMinStable.isGammaPopular [Fintype U] [Fintype W]
    {I : GammaInstance U W E} {M : Finset E} (hM : I.IsGammaMinStable M) :
    I.IsGammaPopular M := by
  classical
  refine ⟨hM.1, fun N hN => ?_⟩
  unfold deltaVoteGamma
  rw [I.graph.sum_u_eq_sum_matching_add_unmatched hN (I.voteGammaU M N),
      I.graph.sum_w_eq_sum_matching_add_unmatched hN (I.voteGammaW M N)]
  have hEdge : 0 ≤ ∑ e ∈ N, (I.voteGammaU M N (I.graph.uEnd e) +
      I.voteGammaW M N (I.graph.wEnd e)) := by
    apply Finset.sum_nonneg
    intro e heN
    by_cases heM : e ∈ M
    · rw [I.voteGammaU_of_mem_inter hM.1 hN heM heN, I.voteGammaW_of_mem_inter hM.1 hN heM heN]
      omega
    · have hneU := I.graph.partnerU_ne_some_of_notMem hM.1 heM
      have hneW := I.graph.partnerW_ne_some_of_notMem hM.1 heM
      have hnu := I.graph.partnerU_of_mem hN heN
      have hnw := I.graph.partnerW_of_mem hN heN
      by_cases hu : I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e)) +
          I.gammaU e ≤ I.valU e
      · have hw : ¬ (I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) +
            I.gammaW e ≤ I.valW e) := fun hw => hM.2 e ⟨heM, hu, hw⟩
        rw [I.voteGammaU_eq_neg_one hneU hnu hu,
            I.voteGammaW_eq_one hneW hnw (lt_of_not_ge hw)]
        omega
      · rw [I.voteGammaU_eq_one hneU hnu (lt_of_not_ge hu)]
        have hlo := I.neg_one_le_voteGammaW M N (I.graph.wEnd e)
        omega
  have hUnmU : 0 ≤ ∑ u ∈ I.graph.unmatchedU N, I.voteGammaU M N u := by
    apply Finset.sum_nonneg
    intro u hu
    have hnu := I.graph.mem_unmatchedU_iff.1 hu
    cases hmu : I.graph.partnerU M u with
    | none => rw [I.voteGammaU_of_none_none hmu hnu]
    | some f => rw [I.voteGammaU_of_some_none hmu hnu]; omega
  have hUnmW : 0 ≤ ∑ w ∈ I.graph.unmatchedW N, I.voteGammaW M N w := by
    apply Finset.sum_nonneg
    intro w hw
    have hnw := I.graph.mem_unmatchedW_iff.1 hw
    cases hmw : I.graph.partnerW M w with
    | none => rw [I.voteGammaW_of_none_none hmw hnw]
    | some g => rw [I.voteGammaW_of_some_none hmw hnw]; omega
  rw [Finset.sum_add_distrib] at hEdge
  linarith

end GammaInstance

/-! ### Specialization to weak stability and weak popularity -/

namespace PrefInstance

variable {U W E : Type*}

/-- Every weakly stable matching is weakly-popular (the weak-popularity specialization of
Theorem 1, `main.tex:191, 231`). -/
theorem IsWeaklyStable.isWeaklyPopular [Fintype U] [Fintype W]
    {I : PrefInstance U W E} {M : Finset E} (hM : I.IsWeaklyStable M) :
    I.IsWeaklyPopular M := by
  classical
  refine ⟨hM.1, fun N hN => ?_⟩
  unfold deltaVoteWeak
  rw [I.graph.sum_u_eq_sum_matching_add_unmatched hN (I.voteWeakU M N),
      I.graph.sum_w_eq_sum_matching_add_unmatched hN (I.voteWeakW M N)]
  have hEdge : 0 ≤ ∑ e ∈ N, (I.voteWeakU M N (I.graph.uEnd e) +
      I.voteWeakW M N (I.graph.wEnd e)) := by
    apply Finset.sum_nonneg
    intro e heN
    by_cases heM : e ∈ M
    · rw [I.voteWeakU_eq_zero_of_eq ((I.graph.partnerU_of_mem hM.1 heM).trans
            (I.graph.partnerU_of_mem hN heN).symm),
          I.voteWeakW_eq_zero_of_eq ((I.graph.partnerW_of_mem hM.1 heM).trans
            (I.graph.partnerW_of_mem hN heN).symm)]
      omega
    · have hneU := I.graph.partnerU_ne_some_of_notMem hM.1 heM
      have hneW := I.graph.partnerW_ne_some_of_notMem hM.1 heM
      have hnu := I.graph.partnerU_of_mem hN heN
      have hnw := I.graph.partnerW_of_mem hN heN
      by_cases hu : I.valOptU (I.graph.uEnd e) (I.graph.partnerU M (I.graph.uEnd e)) < I.valU e
      · have hw : ¬ (I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) < I.valW e) :=
          fun hw => hM.2 e ⟨heM, hu, hw⟩
        rw [I.voteWeakU_eq_neg_one (by rw [hnu]; exact hneU) (by rw [hnu, valOptU_some]; exact hu),
            I.voteWeakW_eq_one (by rw [hnw]; exact hneW)
              (by rw [hnw, valOptW_some]; exact le_of_not_gt hw)]
        omega
      · rw [I.voteWeakU_eq_one (by rw [hnu]; exact hneU)
              (by rw [hnu, valOptU_some]; exact le_of_not_gt hu)]
        by_cases hw : I.valOptW (I.graph.wEnd e) (I.graph.partnerW M (I.graph.wEnd e)) < I.valW e
        · rw [I.voteWeakW_eq_neg_one (by rw [hnw]; exact hneW)
            (by rw [hnw, valOptW_some]; exact hw)]
          omega
        · rw [I.voteWeakW_eq_one (by rw [hnw]; exact hneW)
            (by rw [hnw, valOptW_some]; exact le_of_not_gt hw)]
          omega
  have hUnmU : 0 ≤ ∑ u ∈ I.graph.unmatchedU N, I.voteWeakU M N u := by
    apply Finset.sum_nonneg
    intro u hu
    have hnu := I.graph.mem_unmatchedU_iff.1 hu
    cases hmu : I.graph.partnerU M u with
    | none => rw [I.voteWeakU_eq_zero_of_eq (hmu.trans hnu.symm)]
    | some e =>
      have hge : I.emptyU u ≤ I.valU e := le_trans (I.emptyU_nonpos u) (I.valU_nonneg e)
      rw [I.voteWeakU_eq_one (by rw [hmu, hnu]; simp) (by rw [hmu, hnu]; exact hge)]
      omega
  have hUnmW : 0 ≤ ∑ w ∈ I.graph.unmatchedW N, I.voteWeakW M N w := by
    apply Finset.sum_nonneg
    intro w hw
    have hnw := I.graph.mem_unmatchedW_iff.1 hw
    cases hmw : I.graph.partnerW M w with
    | none => rw [I.voteWeakW_eq_zero_of_eq (hmw.trans hnw.symm)]
    | some e =>
      have hge : I.emptyW w ≤ I.valW e := le_trans (I.emptyW_nonpos w) (I.valW_nonneg e)
      rw [I.voteWeakW_eq_one (by rw [hmw, hnw]; simp) (by rw [hmw, hnw]; exact hge)]
      omega
  rw [Finset.sum_add_distrib] at hEdge
  linarith

/-- On any finite instance, choosing uniform $\gamma_e^v = \gamma_0 > 0$ strictly smaller than
every positive valuation gap makes $\gamma$-min stability coincide with weak stability and
$\gamma$-popularity coincide with weak-popularity (`main.tex:174, 220`). -/
theorem exists_small_gamma_equiv [Fintype U] [Fintype W] [Finite E]
    (I : PrefInstance U W E) :
    ∃ (γ₀ : ℝ) (hγ₀ : 0 < γ₀),
      let Iγ : GammaInstance U W E :=
        { toPrefInstance := I
          gammaU := fun _ => γ₀
          gammaW := fun _ => γ₀
          gammaU_pos := fun _ => hγ₀
          gammaW_pos := fun _ => hγ₀ }
      (∀ M : Finset E, Iγ.IsGammaMinStable M ↔ I.IsWeaklyStable M) ∧
      (∀ M N : Finset E, I.graph.IsMatching M → I.graph.IsMatching N →
        Iγ.deltaVoteGamma M N = I.deltaVoteWeak M N) ∧
      (∀ M : Finset E, Iγ.IsGammaPopular M ↔ I.IsWeaklyPopular M) := by
  classical
  let _ : Fintype E := Fintype.ofFinite E
  let gaps : Finset ℝ :=
    ((univ : Finset (E × E)).image (fun p => I.valU p.1 - I.valU p.2) ∪
     (univ : Finset (E × E)).image (fun p => I.valW p.1 - I.valW p.2) ∪
     (univ : Finset (E × U)).image (fun p => I.valU p.1 - I.emptyU p.2) ∪
     (univ : Finset (E × W)).image (fun p => I.valW p.1 - I.emptyW p.2)).filter (0 < ·)
  let γ₀ : ℝ := if h : gaps.Nonempty then (gaps.min' h) / 2 else 1
  have hγ₀_pos : 0 < γ₀ := by
    dsimp only [γ₀]
    split_ifs with h
    · have hpos : 0 < gaps.min' h := (mem_filter.mp (Finset.min'_mem gaps h)).2
      linarith
    · norm_num
  have hγ₀_le : ∀ x ∈ gaps, γ₀ ≤ x := by
    intro x hx
    have hne : gaps.Nonempty := ⟨x, hx⟩
    dsimp only [γ₀]
    rw [dite_eq_left hne]
    have hmin : gaps.min' hne ≤ x := Finset.min'_le gaps x hx
    have hpos : 0 < gaps.min' hne := (mem_filter.mp (Finset.min'_mem gaps hne)).2
    linarith
  have hU_iff : ∀ (u : U) (opt : Option E) (e : E),
      I.valOptU u opt + γ₀ ≤ I.valU e ↔ I.valOptU u opt < I.valU e := by
    intro u opt e
    constructor
    · intro h; linarith
    · intro hlt
      have hdiff : I.valU e - I.valOptU u opt ∈ gaps := by
        rw [mem_filter]
        refine ⟨?_, sub_pos.2 hlt⟩
        cases opt with
        | none =>
          simp only [valOptU_none, mem_union, mem_image]
          left; right; exact ⟨(e, u), mem_univ _, rfl⟩
        | some f =>
          simp only [valOptU_some, mem_union, mem_image]
          left; left; left; exact ⟨(e, f), mem_univ _, rfl⟩
      linarith [hγ₀_le _ hdiff]
  have hW_iff : ∀ (w : W) (opt : Option E) (e : E),
      I.valOptW w opt + γ₀ ≤ I.valW e ↔ I.valOptW w opt < I.valW e := by
    intro w opt e
    constructor
    · intro h; linarith
    · intro hlt
      have hdiff : I.valW e - I.valOptW w opt ∈ gaps := by
        rw [mem_filter]
        refine ⟨?_, sub_pos.2 hlt⟩
        cases opt with
        | none =>
          simp only [valOptW_none, mem_union, mem_image]
          right; exact ⟨(e, w), mem_univ _, rfl⟩
        | some f =>
          simp only [valOptW_some, mem_union, mem_image]
          left; left; right; exact ⟨(e, f), mem_univ _, rfl⟩
      linarith [hγ₀_le _ hdiff]
  let Iγ : GammaInstance U W E :=
    { toPrefInstance := I
      gammaU := fun _ => γ₀
      gammaW := fun _ => γ₀
      gammaU_pos := fun _ => hγ₀_pos
      gammaW_pos := fun _ => hγ₀_pos }
  have hDelta : ∀ M N : Finset E, Iγ.deltaVoteGamma M N = I.deltaVoteWeak M N := by
    intro M N
    unfold GammaInstance.deltaVoteGamma deltaVoteWeak
    congr 1
    · apply Finset.sum_congr rfl
      intro u _
      by_cases heq : I.graph.partnerU M u = I.graph.partnerU N u
      · rw [Iγ.voteGammaU_eq_zero_of_eq heq, I.voteWeakU_eq_zero_of_eq heq]
      · cases hnu : I.graph.partnerU N u with
        | none =>
          cases hmu : I.graph.partnerU M u with
          | none => exact absurd (hmu.trans hnu.symm) heq
          | some f =>
            have hge : I.emptyU u ≤ I.valU f := le_trans (I.emptyU_nonpos u) (I.valU_nonneg f)
            rw [Iγ.voteGammaU_of_some_none hmu hnu,
                I.voteWeakU_eq_one heq (by rw [hmu, hnu]; exact hge)]
        | some e =>
          have hne : I.graph.partnerU M u ≠ some e := by rwa [← hnu]
          by_cases hlt : I.valOptU u (I.graph.partnerU M u) < I.valU e
          · rw [Iγ.voteGammaU_eq_neg_one hne hnu ((hU_iff u _ e).2 hlt),
                I.voteWeakU_eq_neg_one heq (by rw [hnu, valOptU_some]; exact hlt)]
          · rw [Iγ.voteGammaU_eq_one hne hnu (lt_of_not_ge (fun h => hlt ((hU_iff u _ e).1 h))),
                I.voteWeakU_eq_one heq (by rw [hnu, valOptU_some]; exact le_of_not_gt hlt)]
    · apply Finset.sum_congr rfl
      intro w _
      by_cases heq : I.graph.partnerW M w = I.graph.partnerW N w
      · rw [Iγ.voteGammaW_eq_zero_of_eq heq, I.voteWeakW_eq_zero_of_eq heq]
      · cases hnw : I.graph.partnerW N w with
        | none =>
          cases hmw : I.graph.partnerW M w with
          | none => exact absurd (hmw.trans hnw.symm) heq
          | some f =>
            have hge : I.emptyW w ≤ I.valW f := le_trans (I.emptyW_nonpos w) (I.valW_nonneg f)
            rw [Iγ.voteGammaW_of_some_none hmw hnw,
                I.voteWeakW_eq_one heq (by rw [hmw, hnw]; exact hge)]
        | some e =>
          have hne : I.graph.partnerW M w ≠ some e := by rwa [← hnw]
          by_cases hlt : I.valOptW w (I.graph.partnerW M w) < I.valW e
          · rw [Iγ.voteGammaW_eq_neg_one hne hnw ((hW_iff w _ e).2 hlt),
                I.voteWeakW_eq_neg_one heq (by rw [hnw, valOptW_some]; exact hlt)]
          · rw [Iγ.voteGammaW_eq_one hne hnw (lt_of_not_ge (fun h => hlt ((hW_iff w _ e).1 h))),
                I.voteWeakW_eq_one heq (by rw [hnw, valOptW_some]; exact le_of_not_gt hlt)]
  refine ⟨γ₀, hγ₀_pos, ?_, fun M N _ _ => hDelta M N, ?_⟩
  · intro M
    constructor
    · rintro ⟨hM, hno⟩
      refine ⟨hM, fun e ⟨heM, hu, hw⟩ => hno e ⟨heM, (hU_iff _ _ e).2 hu, (hW_iff _ _ e).2 hw⟩⟩
    · rintro ⟨hM, hno⟩
      refine ⟨hM, fun e ⟨heM, hu, hw⟩ => hno e ⟨heM, (hU_iff _ _ e).1 hu, (hW_iff _ _ e).1 hw⟩⟩
  · intro M
    constructor
    · rintro ⟨hM, hge⟩; exact ⟨hM, fun N hN => by rw [← hDelta M N]; exact hge N hN⟩
    · rintro ⟨hM, hge⟩; exact ⟨hM, fun N hN => by rw [hDelta M N]; exact hge N hN⟩

end PrefInstance

end Papers.arxiv_2310_12269
