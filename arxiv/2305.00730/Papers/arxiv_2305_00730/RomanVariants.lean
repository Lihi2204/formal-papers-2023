module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanath Kumar Vengaldas, Adarsh Reddy
   Muthyala, Bharath Chaitanya Konkati, P. Venkata Subba Reddy, "Integer Linear Programming
   Formulations for Triple and Quadruple Roman Domination Problems", arXiv:2305.00730 (v1),
   https://arxiv.org/abs/2305.00730v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00730.DominationDefs

/-!
# Triple and Quadruple Roman Dominating Functions and Label Rearrangements

Formalization of triple Roman dominating functions (3RDF, $\gamma_{3R}(G)$) and quadruple Roman
dominating functions (4RDF, $\gamma_{4R}(G)$) from Section 1 (, `ws-dmaa.tex:79–82`)
of Vengaldas, Muthyala, Konkati, and Reddy (`arXiv:2305.00730v1`), together with the
label-rearrangement primitives used in Lemmas 1–2 and Theorems 1 and 3.

## Main declarations

- **Triple Roman domination (3RDF and $\gamma_{3R}(G)$)**:
  `Papers.arxiv_2305_00730.IsTripleRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.isTripleRomanDominatingFunction_iff_exists_neighbors`,
  `Papers.arxiv_2305_00730.isKRomanDominatingFunction_three_iff`,
  `Papers.arxiv_2305_00730.tripleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.kRomanDominationNumber_three`,
  `Papers.arxiv_2305_00730.IsMinTripleRomanDominatingFunction`.
- **Quadruple Roman domination (4RDF and $\gamma_{4R}(G)$)**:
  `Papers.arxiv_2305_00730.IsQuadrupleRomanDominatingFunction`,
  `Papers.arxiv_2305_00730.isQuadrupleRomanDominatingFunction_iff_exists_neighbors`,
  `Papers.arxiv_2305_00730.isKRomanDominatingFunction_four_iff`,
  `Papers.arxiv_2305_00730.quadrupleRomanDominationNumber`,
  `Papers.arxiv_2305_00730.kRomanDominationNumber_four`,
  `Papers.arxiv_2305_00730.IsMinQuadrupleRomanDominatingFunction`.
- **Label-rearrangement primitives**:
  `Papers.arxiv_2305_00730.replaceOneWithZero`,
  `Papers.arxiv_2305_00730.shiftOneToNeighbor`.

## Source correspondence

-  (`ws-dmaa.tex:79–97`): triple Roman dominating functions (3RDF), triple Roman
  domination number $\gamma_{3R}(G)$, $\gamma_{3R}$-functions, quadruple Roman dominating
  functions (4RDF), quadruple Roman domination number $\gamma_{4R}(G)$,
  $\gamma_{4R}$-functions, and their identification with $[3]$- and $[4]$-Roman domination.
-  (`ws-dmaa.tex:238`, `ws-dmaa.tex:259–271`, `ws-dmaa.tex:472–501`):
  `replaceOneWithZero` and `shiftOneToNeighbor`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2305_00730

open SimpleGraph

/-! ### 1. Triple Roman Dominating Functions (3RDF) and $\gamma_{3R}(G)$ -/

section TripleRoman

variable {V : Type*} [Fintype V]

/-- A function $f : V \to \{0, 1, 2, 3, 4\}$ is a **triple Roman dominating function** (3RDF) of
$G$ if:
- $\forall v \in V$, $f(v) \le 4$;
- if $f(v) = 0$, then $v$ has at least $3$ neighbors with label $2$, or two distinct neighbors
  $u, w$ with $f(u) \ge 2$ and $f(w) = 3$, or at least $1$ neighbor with label $4$;
- if $f(v) = 1$, then $v$ has at least $2$ neighbors with label $2$ or at least $1$ neighbor with
  label $\ge 3$;
- if $f(v) = 2$, then $v$ has at least $1$ neighbor with label $\ge 2$. -/
def IsTripleRomanDominatingFunction (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 4) ∧
  (∀ v, f v = 0 →
    3 ≤ neighborCountEq G f v 2 ∨
    (1 ≤ neighborCountEq G f v 3 ∧ 2 ≤ neighborCountGe G f v 2) ∨
    1 ≤ neighborCountEq G f v 4) ∧
  (∀ v, f v = 1 →
    2 ≤ neighborCountEq G f v 2 ∨ 1 ≤ neighborCountGe G f v 3) ∧
  (∀ v, f v = 2 →
    1 ≤ neighborCountGe G f v 2)

lemma isTripleRomanDominatingFunction_def (G : SimpleGraph V) (f : V → ℕ) :
    IsTripleRomanDominatingFunction G f ↔
      (∀ v, f v ≤ 4) ∧
      (∀ v, f v = 0 →
        3 ≤ neighborCountEq G f v 2 ∨
        (1 ≤ neighborCountEq G f v 3 ∧ 2 ≤ neighborCountGe G f v 2) ∨
        1 ≤ neighborCountEq G f v 4) ∧
      (∀ v, f v = 1 →
        2 ≤ neighborCountEq G f v 2 ∨ 1 ≤ neighborCountGe G f v 3) ∧
      (∀ v, f v = 2 →
        1 ≤ neighborCountGe G f v 2) := Iff.rfl

/-- Equivalence between the neighborhood-count formulation of `IsTripleRomanDominatingFunction`
and the explicit distinct-neighbor existential characterization. -/
theorem isTripleRomanDominatingFunction_iff_exists_neighbors (G : SimpleGraph V) (f : V → ℕ) :
    IsTripleRomanDominatingFunction G f ↔
      (∀ v, f v ≤ 4) ∧
      (∀ v, f v = 0 →
        3 ≤ neighborCountEq G f v 2 ∨
        (∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ 2 ≤ f u ∧ f w = 3) ∨
        ∃ z : V, G.Adj v z ∧ f z = 4) ∧
      (∀ v, f v = 1 →
        (∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∨
        ∃ w : V, G.Adj v w ∧ 3 ≤ f w) ∧
      (∀ v, f v = 2 →
        ∃ w : V, G.Adj v w ∧ 2 ≤ f w) := by
  have h23 : ∀ v, (1 ≤ neighborCountEq G f v 3 ∧ 2 ≤ neighborCountGe G f v 2) ↔
      ∃ u w : V, G.Adj v u ∧ G.Adj v w ∧ u ≠ w ∧ 2 ≤ f u ∧ f w = 3 :=
    fun v ↦ one_le_neighborCountEq_and_two_le_neighborCountGe_iff G f v (by decide : 2 ≤ 3)
  simp only [IsTripleRomanDominatingFunction, h23]
  simp only [one_le_neighborCountEq_iff, two_le_neighborCountEq_iff, one_le_neighborCountGe_iff]

@[simp]
lemma isTripleRomanDominatingFunction_const_three (G : SimpleGraph V) :
    IsTripleRomanDominatingFunction G (fun _ ↦ 3) :=
  ⟨fun _ ↦ by norm_num, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

@[simp]
lemma isTripleRomanDominatingFunction_const_four (G : SimpleGraph V) :
    IsTripleRomanDominatingFunction G (fun _ ↦ 4) :=
  ⟨fun _ ↦ by norm_num, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- The **triple Roman domination number** $\gamma_{3R}(G)$: the minimum weight of a triple Roman
dominating function on $G$. -/
noncomputable def tripleRomanDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ f : V → ℕ, IsTripleRomanDominatingFunction G f ∧ labelingWeight f = w}

lemma tripleRomanDominationNumber_def (G : SimpleGraph V) :
    tripleRomanDominationNumber G =
      sInf {w : ℕ | ∃ f : V → ℕ, IsTripleRomanDominatingFunction G f ∧ labelingWeight f = w} := rfl

/-- Every finite graph admits a 3RDF achieving $\gamma_{3R}(G)$. -/
theorem exists_isTripleRomanDominatingFunction_eq_tripleRomanDominationNumber
    (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsTripleRomanDominatingFunction G f ∧
      labelingWeight f = tripleRomanDominationNumber G := by
  rw [tripleRomanDominationNumber_def]
  exact Nat.sInf_mem
    (s := {w : ℕ | ∃ f : V → ℕ, IsTripleRomanDominatingFunction G f ∧ labelingWeight f = w})
    ⟨Fintype.card V * 3, fun _ ↦ 3, isTripleRomanDominatingFunction_const_three G, by simp⟩

lemma tripleRomanDominationNumber_le_of_isTripleRomanDominatingFunction {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsTripleRomanDominatingFunction G f) :
    tripleRomanDominationNumber G ≤ labelingWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- A $[3]$-Roman dominating function is equivalent to a triple Roman dominating function. -/
theorem isKRomanDominatingFunction_three_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsKRomanDominatingFunction G 3 f ↔ IsTripleRomanDominatingFunction G f := by
  rw [isKRomanDominatingFunction_iff_sum_sub_one, isTripleRomanDominatingFunction_def]
  refine and_congr_right fun hf4 ↦ ?_
  have hsum (u : V) : ∑ z ∈ activeNeighborFinset G f u, (f z - 1) =
      neighborCountEq G f u 2 + 2 * neighborCountEq G f u 3 + 3 * neighborCountEq G f u 4 := by
    rw [sum_activeNeighborFinset_sub_one_eq_sum_range G hf4 u, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_one]
    simp
  have hge (u : V) :
      neighborCountEq G f u 3 + neighborCountEq G f u 4 = neighborCountGe G f u 3 ∧
      neighborCountEq G f u 2 + neighborCountEq G f u 3 + neighborCountEq G f u 4 =
        neighborCountGe G f u 2 := by
    have h2 : neighborCountEq G f u 2 + neighborCountGe G f u 3 = neighborCountGe G f u 2 :=
      neighborCountEq_add_neighborCountGe_succ G f u 2
    have h3 : neighborCountEq G f u 3 + neighborCountGe G f u 4 = neighborCountGe G f u 3 :=
      neighborCountEq_add_neighborCountGe_succ G f u 3
    have h4 : neighborCountEq G f u 4 + neighborCountGe G f u 5 = neighborCountGe G f u 4 :=
      neighborCountEq_add_neighborCountGe_succ G f u 4
    have h5 : neighborCountGe G f u 5 = 0 :=
      neighborCountGe_eq_zero_of_forall_lt G u fun z ↦ by have := hf4 z; omega
    omega
  refine ⟨fun h ↦ ⟨fun v hv0 ↦ ?_, fun v hv1 ↦ ?_, fun v hv2 ↦ ?_⟩,
    fun ⟨h0, h1, h2⟩ u hu3 ↦ ?_⟩
  · have hv := h v (by omega); rw [hv0, hsum v, zero_add] at hv
    have ⟨_, hg2⟩ := hge v; omega
  · have hv := h v (by omega); rw [hv1, hsum v] at hv
    have ⟨hg3, _⟩ := hge v; omega
  · have hv := h v (by omega); rw [hv2, hsum v] at hv
    have ⟨_, hg2⟩ := hge v; omega
  · rw [hsum u]; have ⟨hg3, hg2⟩ := hge u
    rcases (by omega : f u = 0 ∨ f u = 1 ∨ f u = 2 ∨ f u = 3) with hu0 | hu1 | hu2 | hu3'
    · rcases h0 u hu0 with h23 | ⟨h31, hg2'⟩ | h41 <;> omega
    · rcases h1 u hu1 with h22 | hg3' <;> omega
    · have := h2 u hu2; omega
    · omega

/-- $\gamma_{[3R]}(G)$ equals the triple Roman domination number $\gamma_{3R}(G)$. -/
theorem kRomanDominationNumber_three (G : SimpleGraph V) :
    kRomanDominationNumber G 3 = tripleRomanDominationNumber G := by
  simp only [kRomanDominationNumber_def, tripleRomanDominationNumber_def,
    isKRomanDominatingFunction_three_iff]

/-- A **$\gamma_{3R}$-function**: a triple Roman dominating function of minimum weight
$\gamma_{3R}(G)$. -/
def IsMinTripleRomanDominatingFunction (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsTripleRomanDominatingFunction G f ∧ labelingWeight f = tripleRomanDominationNumber G

lemma isMinTripleRomanDominatingFunction_def (G : SimpleGraph V) (f : V → ℕ) :
    IsMinTripleRomanDominatingFunction G f ↔
      IsTripleRomanDominatingFunction G f ∧ labelingWeight f = tripleRomanDominationNumber G :=
  Iff.rfl

theorem exists_isMinTripleRomanDominatingFunction (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsMinTripleRomanDominatingFunction G f :=
  exists_isTripleRomanDominatingFunction_eq_tripleRomanDominationNumber G

end TripleRoman

/-! ### 2. Quadruple Roman Dominating Functions (4RDF) and $\gamma_{4R}(G)$ -/

section QuadrupleRoman

variable {V : Type*} [Fintype V]

/-- A function $f : V \to \{0, 1, 2, 3, 4, 5\}$ is a **quadruple Roman dominating function**
(4RDF) of $G$ if:
- $\forall v \in V$, $f(v) \le 5$;
- if $f(v) = 0$, then $v$ has at least $1$ neighbor with label $5$, or two distinct neighbors
  $u, w$ with $f(u) = 4$ and $f(w) \ge 2$, or at least $2$ neighbors with label $\ge 3$, or at
  least $4$ neighbors with label $2$, or at least $2$ neighbors with label $2$ together with at
  least $1$ neighbor with label $3$;
- if $f(v) = 1$, then $v$ has at least $1$ neighbor with label $\ge 4$, or two distinct neighbors
  $u, w$ with $f(u) = 3$ and $f(w) \ge 2$, or at least $3$ neighbors with label $2$;
- if $f(v) = 2$, then $v$ has at least $1$ neighbor with label $\ge 3$ or at least $2$ neighbors
  with label $2$;
- if $f(v) = 3$, then $v$ has at least $1$ neighbor with label $\ge 2$. -/
def IsQuadrupleRomanDominatingFunction (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  (∀ v, f v ≤ 5) ∧
  (∀ v, f v = 0 →
    1 ≤ neighborCountEq G f v 5 ∨
    (1 ≤ neighborCountEq G f v 4 ∧ 2 ≤ neighborCountGe G f v 2) ∨
    2 ≤ neighborCountGe G f v 3 ∨
    4 ≤ neighborCountEq G f v 2 ∨
    (2 ≤ neighborCountEq G f v 2 ∧ 1 ≤ neighborCountEq G f v 3)) ∧
  (∀ v, f v = 1 →
    1 ≤ neighborCountGe G f v 4 ∨
    (1 ≤ neighborCountEq G f v 3 ∧ 2 ≤ neighborCountGe G f v 2) ∨
    3 ≤ neighborCountEq G f v 2) ∧
  (∀ v, f v = 2 →
    1 ≤ neighborCountGe G f v 3 ∨ 2 ≤ neighborCountEq G f v 2) ∧
  (∀ v, f v = 3 →
    1 ≤ neighborCountGe G f v 2)

lemma isQuadrupleRomanDominatingFunction_def (G : SimpleGraph V) (f : V → ℕ) :
    IsQuadrupleRomanDominatingFunction G f ↔
      (∀ v, f v ≤ 5) ∧
      (∀ v, f v = 0 →
        1 ≤ neighborCountEq G f v 5 ∨
        (1 ≤ neighborCountEq G f v 4 ∧ 2 ≤ neighborCountGe G f v 2) ∨
        2 ≤ neighborCountGe G f v 3 ∨
        4 ≤ neighborCountEq G f v 2 ∨
        (2 ≤ neighborCountEq G f v 2 ∧ 1 ≤ neighborCountEq G f v 3)) ∧
      (∀ v, f v = 1 →
        1 ≤ neighborCountGe G f v 4 ∨
        (1 ≤ neighborCountEq G f v 3 ∧ 2 ≤ neighborCountGe G f v 2) ∨
        3 ≤ neighborCountEq G f v 2) ∧
      (∀ v, f v = 2 →
        1 ≤ neighborCountGe G f v 3 ∨ 2 ≤ neighborCountEq G f v 2) ∧
      (∀ v, f v = 3 →
        1 ≤ neighborCountGe G f v 2) := Iff.rfl

/-- Equivalence between the neighborhood-count formulation of `IsQuadrupleRomanDominatingFunction`
and the explicit distinct-neighbor existential characterization. -/
theorem isQuadrupleRomanDominatingFunction_iff_exists_neighbors (G : SimpleGraph V) (f : V → ℕ) :
    IsQuadrupleRomanDominatingFunction G f ↔
      (∀ v, f v ≤ 5) ∧
      (∀ v, f v = 0 →
        (∃ u : V, G.Adj v u ∧ f u = 5) ∨
        (∃ w u : V, G.Adj v w ∧ G.Adj v u ∧ w ≠ u ∧ 2 ≤ f w ∧ f u = 4) ∨
        (∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ 3 ≤ f u₁ ∧ 3 ≤ f u₂) ∨
        4 ≤ neighborCountEq G f v 2 ∨
        ((∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∧
          ∃ w : V, G.Adj v w ∧ f w = 3)) ∧
      (∀ v, f v = 1 →
        (∃ u : V, G.Adj v u ∧ 4 ≤ f u) ∨
        (∃ w u : V, G.Adj v w ∧ G.Adj v u ∧ w ≠ u ∧ 2 ≤ f w ∧ f u = 3) ∨
        3 ≤ neighborCountEq G f v 2) ∧
      (∀ v, f v = 2 →
        (∃ u : V, G.Adj v u ∧ 3 ≤ f u) ∨
        ∃ u₁ u₂ : V, G.Adj v u₁ ∧ G.Adj v u₂ ∧ u₁ ≠ u₂ ∧ f u₁ = 2 ∧ f u₂ = 2) ∧
      (∀ v, f v = 3 →
        ∃ u : V, G.Adj v u ∧ 2 ≤ f u) := by
  have h24 : ∀ v, (1 ≤ neighborCountEq G f v 4 ∧ 2 ≤ neighborCountGe G f v 2) ↔
      ∃ w u : V, G.Adj v w ∧ G.Adj v u ∧ w ≠ u ∧ 2 ≤ f w ∧ f u = 4 :=
    fun v ↦ one_le_neighborCountEq_and_two_le_neighborCountGe_iff G f v (by decide : 2 ≤ 4)
  have h23 : ∀ v, (1 ≤ neighborCountEq G f v 3 ∧ 2 ≤ neighborCountGe G f v 2) ↔
      ∃ w u : V, G.Adj v w ∧ G.Adj v u ∧ w ≠ u ∧ 2 ≤ f w ∧ f u = 3 :=
    fun v ↦ one_le_neighborCountEq_and_two_le_neighborCountGe_iff G f v (by decide : 2 ≤ 3)
  simp only [IsQuadrupleRomanDominatingFunction, h24, h23]
  simp only [one_le_neighborCountEq_iff, two_le_neighborCountEq_iff,
    one_le_neighborCountGe_iff, two_le_neighborCountGe_iff]

@[simp]
lemma isQuadrupleRomanDominatingFunction_const_four (G : SimpleGraph V) :
    IsQuadrupleRomanDominatingFunction G (fun _ ↦ 4) :=
  ⟨fun _ ↦ by norm_num, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
    fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

@[simp]
lemma isQuadrupleRomanDominatingFunction_const_five (G : SimpleGraph V) :
    IsQuadrupleRomanDominatingFunction G (fun _ ↦ 5) :=
  ⟨fun _ ↦ by norm_num, fun _ h ↦ by simp at h, fun _ h ↦ by simp at h,
    fun _ h ↦ by simp at h, fun _ h ↦ by simp at h⟩

/-- The **quadruple Roman domination number** $\gamma_{4R}(G)$: the minimum weight of a quadruple
Roman dominating function on $G$. -/
noncomputable def quadrupleRomanDominationNumber (G : SimpleGraph V) : ℕ :=
  sInf {w : ℕ | ∃ f : V → ℕ, IsQuadrupleRomanDominatingFunction G f ∧ labelingWeight f = w}

lemma quadrupleRomanDominationNumber_def (G : SimpleGraph V) :
    quadrupleRomanDominationNumber G =
      sInf {w : ℕ | ∃ f : V → ℕ,
        IsQuadrupleRomanDominatingFunction G f ∧ labelingWeight f = w} := rfl

/-- Every finite graph admits a 4RDF achieving $\gamma_{4R}(G)$. -/
theorem exists_isQuadrupleRomanDominatingFunction_eq_quadrupleRomanDominationNumber
    (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsQuadrupleRomanDominatingFunction G f ∧
      labelingWeight f = quadrupleRomanDominationNumber G := by
  rw [quadrupleRomanDominationNumber_def]
  exact Nat.sInf_mem
    (s := {w : ℕ | ∃ f : V → ℕ,
      IsQuadrupleRomanDominatingFunction G f ∧ labelingWeight f = w})
    ⟨Fintype.card V * 4, fun _ ↦ 4, isQuadrupleRomanDominatingFunction_const_four G, by simp⟩

lemma quadrupleRomanDominationNumber_le_of_isQuadrupleRomanDominatingFunction {G : SimpleGraph V}
    {f : V → ℕ} (hf : IsQuadrupleRomanDominatingFunction G f) :
    quadrupleRomanDominationNumber G ≤ labelingWeight f :=
  Nat.sInf_le ⟨f, hf, rfl⟩

/-- A $[4]$-Roman dominating function is equivalent to a quadruple Roman dominating function. -/
theorem isKRomanDominatingFunction_four_iff (G : SimpleGraph V) (f : V → ℕ) :
    IsKRomanDominatingFunction G 4 f ↔ IsQuadrupleRomanDominatingFunction G f := by
  rw [isKRomanDominatingFunction_iff_sum_sub_one, isQuadrupleRomanDominatingFunction_def]
  refine and_congr_right fun hf5 ↦ ?_
  have hsum (u : V) : ∑ z ∈ activeNeighborFinset G f u, (f z - 1) =
      neighborCountEq G f u 2 + 2 * neighborCountEq G f u 3 +
      3 * neighborCountEq G f u 4 + 4 * neighborCountEq G f u 5 := by
    rw [sum_activeNeighborFinset_sub_one_eq_sum_range G hf5 u, Finset.sum_range_succ,
      Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ, Finset.sum_range_succ,
      Finset.sum_range_one]
    simp
  have hge (u : V) :
      neighborCountEq G f u 4 + neighborCountEq G f u 5 = neighborCountGe G f u 4 ∧
      neighborCountEq G f u 3 + neighborCountEq G f u 4 + neighborCountEq G f u 5 =
        neighborCountGe G f u 3 ∧
      neighborCountEq G f u 2 + neighborCountEq G f u 3 + neighborCountEq G f u 4 +
        neighborCountEq G f u 5 = neighborCountGe G f u 2 := by
    have h2 : neighborCountEq G f u 2 + neighborCountGe G f u 3 = neighborCountGe G f u 2 :=
      neighborCountEq_add_neighborCountGe_succ G f u 2
    have h3 : neighborCountEq G f u 3 + neighborCountGe G f u 4 = neighborCountGe G f u 3 :=
      neighborCountEq_add_neighborCountGe_succ G f u 3
    have h4 : neighborCountEq G f u 4 + neighborCountGe G f u 5 = neighborCountGe G f u 4 :=
      neighborCountEq_add_neighborCountGe_succ G f u 4
    have h5 : neighborCountEq G f u 5 + neighborCountGe G f u 6 = neighborCountGe G f u 5 :=
      neighborCountEq_add_neighborCountGe_succ G f u 5
    have h6 : neighborCountGe G f u 6 = 0 :=
      neighborCountGe_eq_zero_of_forall_lt G u fun z ↦ by have := hf5 z; omega
    omega
  refine ⟨fun h ↦ ⟨fun v hv0 ↦ ?_, fun v hv1 ↦ ?_, fun v hv2 ↦ ?_, fun v hv3 ↦ ?_⟩,
    fun ⟨h0, h1, h2, h3⟩ u hu4 ↦ ?_⟩
  · have hv := h v (by omega); rw [hv0, hsum v, zero_add] at hv
    have ⟨_, hg3, hg2⟩ := hge v; omega
  · have hv := h v (by omega); rw [hv1, hsum v] at hv
    have ⟨hg4, _, hg2⟩ := hge v; omega
  · have hv := h v (by omega); rw [hv2, hsum v] at hv
    have ⟨_, hg3, _⟩ := hge v; omega
  · have hv := h v (by omega); rw [hv3, hsum v] at hv
    have ⟨_, _, hg2⟩ := hge v; omega
  · rw [hsum u]; have ⟨hg4, hg3, hg2⟩ := hge u
    rcases (by omega : f u = 0 ∨ f u = 1 ∨ f u = 2 ∨ f u = 3 ∨ f u = 4) with
      hu0 | hu1 | hu2 | hu3 | hu4'
    · rcases h0 u hu0 with h51 | ⟨h41, hg2'⟩ | hg3' | h24 | ⟨h22, h31⟩ <;> omega
    · rcases h1 u hu1 with hg4' | ⟨h31, hg2'⟩ | h23 <;> omega
    · rcases h2 u hu2 with hg3' | h22 <;> omega
    · have := h3 u hu3; omega
    · omega

/-- $\gamma_{[4R]}(G)$ equals the quadruple Roman domination number $\gamma_{4R}(G)$. -/
theorem kRomanDominationNumber_four (G : SimpleGraph V) :
    kRomanDominationNumber G 4 = quadrupleRomanDominationNumber G := by
  simp only [kRomanDominationNumber_def, quadrupleRomanDominationNumber_def,
    isKRomanDominatingFunction_four_iff]

/-- A **$\gamma_{4R}$-function**: a quadruple Roman dominating function of minimum weight
$\gamma_{4R}(G)$. -/
def IsMinQuadrupleRomanDominatingFunction (G : SimpleGraph V) (f : V → ℕ) : Prop :=
  IsQuadrupleRomanDominatingFunction G f ∧ labelingWeight f = quadrupleRomanDominationNumber G

lemma isMinQuadrupleRomanDominatingFunction_def (G : SimpleGraph V) (f : V → ℕ) :
    IsMinQuadrupleRomanDominatingFunction G f ↔
      IsQuadrupleRomanDominatingFunction G f ∧
        labelingWeight f = quadrupleRomanDominationNumber G := Iff.rfl

theorem exists_isMinQuadrupleRomanDominatingFunction (G : SimpleGraph V) :
    ∃ f : V → ℕ, IsMinQuadrupleRomanDominatingFunction G f :=
  exists_isQuadrupleRomanDominatingFunction_eq_quadrupleRomanDominationNumber G

end QuadrupleRoman

/-! ### 3. Label-Rearrangement Primitives -/

section Rearrangement

variable {V : Type*}

/-- Replace a single vertex $s$'s label by $0$, leaving all other vertices unchanged. -/
noncomputable def replaceOneWithZero (f : V → ℕ) (s : V) : V → ℕ := by
  classical exact fun v ↦ if v = s then 0 else f v

@[simp]
lemma replaceOneWithZero_self (f : V → ℕ) (s : V) : replaceOneWithZero f s s = 0 := by
  classical simp [replaceOneWithZero]

lemma replaceOneWithZero_of_ne (f : V → ℕ) {s v : V} (h : v ≠ s) :
    replaceOneWithZero f s v = f v := by
  classical simp [replaceOneWithZero, h]

/-- Shift label $1$ from vertex $v$ to vertex $u$ by setting $g(v) = 0$, $g(u) = f(u) + 1$, and
leaving all other vertices unchanged. -/
noncomputable def shiftOneToNeighbor (f : V → ℕ) (v u : V) : V → ℕ := by
  classical exact fun x ↦ if x = v then 0 else if x = u then f u + 1 else f x

@[simp]
lemma shiftOneToNeighbor_first (f : V → ℕ) (v u : V) : shiftOneToNeighbor f v u v = 0 := by
  classical simp [shiftOneToNeighbor]

lemma shiftOneToNeighbor_second (f : V → ℕ) {v u : V} (huv : u ≠ v) :
    shiftOneToNeighbor f v u u = f u + 1 := by
  classical simp [shiftOneToNeighbor, huv]

lemma shiftOneToNeighbor_other (f : V → ℕ) {v u x : V} (hxv : x ≠ v) (hxu : x ≠ u) :
    shiftOneToNeighbor f v u x = f x := by
  classical simp [shiftOneToNeighbor, hxv, hxu]

variable [Fintype V]

lemma labelingWeight_replaceOneWithZero {f : V → ℕ} {s : V} (hs : f s = 1) :
    labelingWeight (replaceOneWithZero f s) + 1 = labelingWeight f := by
  classical
  simp only [labelingWeight_def]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ s),
    ← Finset.sum_erase_add (f := f) _ (Finset.mem_univ s)]
  rw [replaceOneWithZero_self, hs]
  have hsum :
      ∑ v ∈ (Finset.univ : Finset V).erase s, replaceOneWithZero f s v =
      ∑ v ∈ (Finset.univ : Finset V).erase s, f v := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    exact replaceOneWithZero_of_ne f (Finset.ne_of_mem_erase hv)
  rw [hsum]

lemma oneCount_replaceOneWithZero {f : V → ℕ} {s : V} (hs : f s = 1) :
    oneCount (replaceOneWithZero f s) + 1 = oneCount f := by
  classical
  have hsub : (Finset.univ.filter fun v : V ↦ replaceOneWithZero f s v = 1) =
      (Finset.univ.filter fun v : V ↦ f v = 1).erase s := by
    ext v
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hvs : v = s
    · subst hvs
      simp
    · rw [replaceOneWithZero_of_ne f hvs]
      exact ⟨fun h ↦ ⟨hvs, h⟩, fun h ↦ h.2⟩
  rw [oneCount_def, oneCount_def, hsub, Finset.card_erase_add_one]
  simp [hs]

/-- Changing a vertex $s$ with $f(s) = 1$ to $0$ leaves all neighbor counts for labels $k \ge 2$
completely unchanged at every vertex $v \in V$. -/
lemma neighborCountEq_replaceOneWithZero (G : SimpleGraph V) {f : V → ℕ} {s : V} (hs : f s = 1)
    (v : V) {k : ℕ} (hk : 2 ≤ k) :
    neighborCountEq G (replaceOneWithZero f s) v k = neighborCountEq G f v k := by
  classical
  simp only [neighborCountEq_def]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hus : u = s
  · subst hus
    rw [replaceOneWithZero_self, hs]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · rw [replaceOneWithZero_of_ne f hus]

lemma neighborCountGe_replaceOneWithZero (G : SimpleGraph V) {f : V → ℕ} {s : V} (hs : f s = 1)
    (v : V) {k : ℕ} (hk : 2 ≤ k) :
    neighborCountGe G (replaceOneWithZero f s) v k = neighborCountGe G f v k := by
  classical
  simp only [neighborCountGe_def]
  congr 1
  ext u
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hus : u = s
  · subst hus
    rw [replaceOneWithZero_self, hs]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · rw [replaceOneWithZero_of_ne f hus]

/-- Shifting $1$ from $v$ (with $f(v) = 1$) to $u \ne v$ preserves the total labeling weight
$w(g) = w(f)$. -/
lemma labelingWeight_shiftOneToNeighbor {f : V → ℕ} {v u : V} (hv : f v = 1) (huv : u ≠ v) :
    labelingWeight (shiftOneToNeighbor f v u) = labelingWeight f := by
  classical
  simp only [labelingWeight_def]
  rw [← Finset.sum_erase_add _ _ (Finset.mem_univ v),
    ← Finset.sum_erase_add (f := f) _ (Finset.mem_univ v)]
  have hu_mem : u ∈ (Finset.univ : Finset V).erase v :=
    Finset.mem_erase.mpr ⟨huv, Finset.mem_univ u⟩
  rw [← Finset.sum_erase_add _ _ hu_mem, ← Finset.sum_erase_add (f := f) _ hu_mem]
  rw [shiftOneToNeighbor_first, shiftOneToNeighbor_second f huv, hv]
  have hsum :
      ∑ x ∈ ((Finset.univ : Finset V).erase v).erase u, shiftOneToNeighbor f v u x =
      ∑ x ∈ ((Finset.univ : Finset V).erase v).erase u, f x := by
    refine Finset.sum_congr rfl fun x hx ↦ ?_
    have hxu : x ≠ u := (Finset.mem_erase.mp hx).1
    have hxv : x ≠ v := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
    exact shiftOneToNeighbor_other f hxv hxu
  rw [hsum]
  omega

/-- Shifting $1$ from $v$ (with $f(v) = 1$) to $u$ (with $f(u) \ge 2$) strictly decreases the
number of vertices with label $1$. -/
lemma oneCount_shiftOneToNeighbor {f : V → ℕ} {v u : V} (hv : f v = 1) (hu : 2 ≤ f u) :
    oneCount (shiftOneToNeighbor f v u) + 1 = oneCount f := by
  classical
  have huv : u ≠ v := by intro h; subst h; omega
  have hsub : (Finset.univ.filter fun x : V ↦ shiftOneToNeighbor f v u x = 1) =
      (Finset.univ.filter fun x : V ↦ f x = 1).erase v := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hxv : x = v
    · subst hxv
      simp
    · by_cases hxu : x = u
      · subst hxu
        rw [shiftOneToNeighbor_second f huv]
        exact ⟨fun h ↦ by omega, fun ⟨_, h⟩ ↦ by omega⟩
      · rw [shiftOneToNeighbor_other f hxv hxu]
        exact ⟨fun h ↦ ⟨hxv, h⟩, fun h ↦ h.2⟩
  rw [oneCount_def, oneCount_def, hsub, Finset.card_erase_add_one]
  simp [hv]

lemma neighborCountEq_shiftOneToNeighbor_of_not_adj (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) {x : V} (hxu : ¬ G.Adj x u) {k : ℕ} (hk : 2 ≤ k) :
    neighborCountEq G (shiftOneToNeighbor f v u) x k = neighborCountEq G f x k := by
  classical
  simp only [neighborCountEq_def]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hzv : z = v
  · subst hzv
    rw [shiftOneToNeighbor_first, hv]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · by_cases hzu : z = u
    · subst hzu
      simp [hxu]
    · rw [shiftOneToNeighbor_other f hzv hzu]

lemma neighborCountGe_shiftOneToNeighbor_of_not_adj (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) {x : V} (hxu : ¬ G.Adj x u) {k : ℕ} (hk : 2 ≤ k) :
    neighborCountGe G (shiftOneToNeighbor f v u) x k = neighborCountGe G f x k := by
  classical
  simp only [neighborCountGe_def]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hzv : z = v
  · subst hzv
    rw [shiftOneToNeighbor_first, hv]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · by_cases hzu : z = u
    · subst hzu
      simp [hxu]
    · rw [shiftOneToNeighbor_other f hzv hzu]

lemma neighborCountGe_le_shiftOneToNeighbor (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) (x : V) {k : ℕ} (hk : 2 ≤ k) :
    neighborCountGe G f x k ≤ neighborCountGe G (shiftOneToNeighbor f v u) x k := by
  classical
  have huv : u ≠ v := by intro h; subst h; omega
  refine Finset.card_le_card fun z hz ↦ ?_
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
  refine ⟨hz.1, ?_⟩
  by_cases hzv : z = v
  · subst hzv; omega
  · by_cases hzu : z = u
    · subst hzu; rw [shiftOneToNeighbor_second f huv]; omega
    · rw [shiftOneToNeighbor_other f hzv hzu]; exact hz.2

lemma one_le_neighborCountEq_shiftOneToNeighbor_succ (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) {x : V} (hxu : G.Adj x u) :
    1 ≤ neighborCountEq G (shiftOneToNeighbor f v u) x (f u + 1) := by
  have huv : u ≠ v := by intro h; subst h; omega
  rw [one_le_neighborCountEq_iff]
  exact ⟨u, hxu, shiftOneToNeighbor_second f huv⟩

lemma one_le_neighborCountGe_shiftOneToNeighbor_succ (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) {x : V} (hxu : G.Adj x u) {k : ℕ} (hk : k ≤ f u + 1) :
    1 ≤ neighborCountGe G (shiftOneToNeighbor f v u) x k :=
  (one_le_neighborCountEq_shiftOneToNeighbor_succ G hv hu hxu).trans
    (neighborCountEq_le_neighborCountGe G _ x hk)

lemma neighborCountEq_shiftOneToNeighbor_self_add_one (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) {x : V} (hxu : G.Adj x u) :
    neighborCountEq G (shiftOneToNeighbor f v u) x (f u) + 1 = neighborCountEq G f x (f u) := by
  classical
  have huv : u ≠ v := by intro h; subst h; omega
  have hsub :
      (Finset.univ.filter fun z : V ↦ G.Adj x z ∧ shiftOneToNeighbor f v u z = f u) =
      (Finset.univ.filter fun z : V ↦ G.Adj x z ∧ f z = f u).erase u := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    by_cases hzu : z = u
    · subst hzu
      rw [shiftOneToNeighbor_second f huv]
      simp
    · by_cases hzv : z = v
      · subst hzv
        rw [shiftOneToNeighbor_first, hv]
        exact ⟨fun ⟨_, h⟩ ↦ by omega, fun ⟨_, _, h⟩ ↦ by omega⟩
      · rw [shiftOneToNeighbor_other f hzv hzu]
        exact ⟨fun h ↦ ⟨hzu, h⟩, fun h ↦ h.2⟩
  rw [neighborCountEq_def, neighborCountEq_def, hsub, Finset.card_erase_add_one]
  simp [hxu]

lemma neighborCountEq_shiftOneToNeighbor_succ (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) {x : V} (hxu : G.Adj x u) :
    neighborCountEq G (shiftOneToNeighbor f v u) x (f u + 1) =
      neighborCountEq G f x (f u + 1) + 1 := by
  classical
  have huv : u ≠ v := by intro h; subst h; omega
  have hsub :
      (Finset.univ.filter fun z : V ↦ G.Adj x z ∧ shiftOneToNeighbor f v u z = f u + 1) =
      insert u (Finset.univ.filter fun z : V ↦ G.Adj x z ∧ f z = f u + 1) := by
    ext z
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hzu : z = u
    · subst hzu
      rw [shiftOneToNeighbor_second f huv]
      simp [hxu]
    · by_cases hzv : z = v
      · subst hzv
        rw [shiftOneToNeighbor_first, hv]
        simp only [hzu, false_or]
        exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
      · rw [shiftOneToNeighbor_other f hzv hzu]
        simp [hzu]
  rw [neighborCountEq_def, neighborCountEq_def, hsub, Finset.card_insert_of_notMem]
  simp

lemma neighborCountEq_shiftOneToNeighbor_of_ne (G : SimpleGraph V) {f : V → ℕ} {v u : V}
    (hv : f v = 1) (hu : 2 ≤ f u) (x : V) {k : ℕ} (hk2 : 2 ≤ k) (hk1 : k ≠ f u)
    (hk2' : k ≠ f u + 1) :
    neighborCountEq G (shiftOneToNeighbor f v u) x k = neighborCountEq G f x k := by
  classical
  have huv : u ≠ v := by intro h; subst h; omega
  simp only [neighborCountEq_def]
  congr 1
  ext z
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  by_cases hzv : z = v
  · subst hzv
    rw [shiftOneToNeighbor_first, hv]
    exact and_congr_right fun _ ↦ ⟨fun h ↦ by omega, fun h ↦ by omega⟩
  · by_cases hzu : z = u
    · subst hzu
      rw [shiftOneToNeighbor_second f huv]
      exact and_congr_right fun _ ↦ ⟨fun h ↦ absurd h.symm hk2', fun h ↦ absurd h.symm hk1⟩
    · rw [shiftOneToNeighbor_other f hzv hzu]

end Rearrangement

end Papers.arxiv_2305_00730
