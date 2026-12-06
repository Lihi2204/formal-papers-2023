module
/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima, "Some new results concerning the valences
of (super) edge-magic graphs", arXiv:2306.15986 (v1), https://arxiv.org/abs/2306.15986v1. Original
paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.EdgeMagic.Deficiency
public import Mathlib.Order.Filter.AtTopBot.Basic

/-!
# Perfect Edge-Magic Deficiencies and Valence Families

Formalization under standard Lean axioms of the novel deficiency invariants and valence-family
predicates introduced in Sections 1 and 4 of Y. Takahashi, F. A. Muntaner-Batle, and R. Ichishima,
*Some new results concerning the valences of (super) edge-magic graphs* (`arXiv:2306.15986v1`):
- perfect edge-magic deficiency $\mu_p(G) \in \mathbb{N} \cup \{\infty\}$,
- perfect super edge-magic deficiency $\mu_p^s(G) \in \mathbb{N} \cup \{\infty\}$,
- strong perfect super edge-magic deficiency
  $\widetilde{\mu}_p^s(G) \in \mathbb{N} \cup \{\infty\}$,
- isomorphism invariance, zero characterizations, comparison inequalities with $\mu(G)$ and
  $\mu_s(G)$, and edgeless graph evaluations,
- $\mathfrak{F}^k$-families and $\mathfrak{E}^k$-families of graphs with fixed realized valence
  count and unbounded valence-interval length.

## Main declarations

- **Perfect deficiency invariants**:
  `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency`,
  `Papers.arxiv_2306_15986.perfectSuperEdgeMagicDeficiency`,
  `Papers.arxiv_2306_15986.strongPerfectSuperEdgeMagicDeficiency`.
- **Isomorphism invariance, zero characterizations, and comparisons**:
  `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency_eq_of_iso`,
  `Papers.arxiv_2306_15986.perfectSuperEdgeMagicDeficiency_eq_of_iso`,
  `Papers.arxiv_2306_15986.strongPerfectSuperEdgeMagicDeficiency_eq_of_iso`,
  `Papers.arxiv_2306_15986.perfectEdgeMagicDeficiency_eq_zero_iff`,
  `Papers.arxiv_2306_15986.perfectSuperEdgeMagicDeficiency_eq_zero_iff`,
  `Papers.arxiv_2306_15986.strongPerfectSuperEdgeMagicDeficiency_eq_zero_iff`,
  `Papers.arxiv_2306_15986.edgeMagicDeficiency_le_perfectEdgeMagicDeficiency`,
  `Papers.arxiv_2306_15986.superEdgeMagicDeficiency_le_perfectSuperEdgeMagicDeficiency`,
  `Papers.arxiv_2306_15986.perfectSuperEdgeMagicDeficiency_le_strong`,
  `Papers.arxiv_2306_15986.perfectDeficiencies_of_edgeSet_eq_empty`.
- **Valence families**:
  `Papers.arxiv_2306_15986.IsSuperEdgeMagicValenceFamily`,
  `Papers.arxiv_2306_15986.IsEdgeMagicValenceFamily`.

## Source correspondence

Corresponds to `valence_6_28_2023-arxiv.tex` (`arXiv:2306.15986v1`):
- Section 1 (lines 197–200): definitions of $\mu_p(G)$ and $\mu_p^s(G)$.
- Section 1 (lines 206–208): definitions of $\mathfrak{F}^k$-family and $\mathfrak{E}^k$-family.
- Section 4 (lines 815–818): definition of strong perfect super edge-magic deficiency.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2306_15986

open SimpleGraph

/-! ### 1. Perfect and Strong Perfect Edge-Magic Deficiencies -/

section PerfectDeficiencies

variable {V W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The **perfect edge-magic deficiency** $\mu_p(G) \in \mathbb{N} \cup \{\infty\}$ of a finite
simple graph `G`: the infimum in `ℕ∞` of `n : ℕ` such that `G ⊕g (⊥ : SimpleGraph (Fin n))` is
perfect edge-magic (`⊤` if no such `n` exists). -/
@[nolint defsWithUnderscore]
noncomputable def perfectEdgeMagicDeficiency (G : SimpleGraph V) [Fintype V] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectEdgeMagic), (n : ℕ∞)

/-- The **perfect super edge-magic deficiency** $\mu_p^s(G) \in \mathbb{N} \cup \{\infty\}$ of a
finite simple graph `G`: the infimum in `ℕ∞` of `n : ℕ` such that `G ⊕g (⊥ : SimpleGraph (Fin n))`
is perfect super edge-magic (`⊤` if no such `n` exists). -/
@[nolint defsWithUnderscore]
noncomputable def perfectSuperEdgeMagicDeficiency (G : SimpleGraph V) [Fintype V] : ℕ∞ :=
  ⨅ (n : ℕ) (_ : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectSuperEdgeMagic), (n : ℕ∞)

/-- The **strong perfect super edge-magic deficiency**
$\widetilde{\mu}_p^s(G) \in \mathbb{N} \cup \{\infty\}$ of a finite simple graph `G`: the infimum
in `ℕ∞` of `t : ℕ` such that `G ⊕g (⊥ : SimpleGraph (Fin m))` is perfect super edge-magic for
every `m ≥ t` (`⊤` if no such `t` exists). -/
@[nolint defsWithUnderscore]
noncomputable def strongPerfectSuperEdgeMagicDeficiency (G : SimpleGraph V) [Fintype V] : ℕ∞ :=
  ⨅ (t : ℕ) (_ : ∀ m ≥ t, (G ⊕g (⊥ : SimpleGraph (Fin m))).IsPerfectSuperEdgeMagic), (t : ℕ∞)

lemma perfectEdgeMagicDeficiency_def (G : SimpleGraph V) [Fintype V] :
    perfectEdgeMagicDeficiency G =
      ⨅ (n : ℕ) (_ : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectEdgeMagic), (n : ℕ∞) := by
  rfl

lemma perfectSuperEdgeMagicDeficiency_def (G : SimpleGraph V) [Fintype V] :
    perfectSuperEdgeMagicDeficiency G =
      ⨅ (n : ℕ) (_ : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectSuperEdgeMagic), (n : ℕ∞) := by
  rfl

lemma strongPerfectSuperEdgeMagicDeficiency_def (G : SimpleGraph V) [Fintype V] :
    strongPerfectSuperEdgeMagicDeficiency G =
      ⨅ (t : ℕ) (_ : ∀ m ≥ t, (G ⊕g (⊥ : SimpleGraph (Fin m))).IsPerfectSuperEdgeMagic),
        (t : ℕ∞) := by
  rfl

/-- If adjoining `n` isolated vertices to `G` yields a perfect edge-magic graph, then
`perfectEdgeMagicDeficiency G ≤ n`. -/
lemma perfectEdgeMagicDeficiency_le_of_isPerfectEdgeMagic [Fintype V] {n : ℕ}
    (hn : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectEdgeMagic) :
    perfectEdgeMagicDeficiency G ≤ n :=
  iInf₂_le n hn

/-- If adjoining `n` isolated vertices to `G` yields a perfect super edge-magic graph, then
`perfectSuperEdgeMagicDeficiency G ≤ n`. -/
lemma perfectSuperEdgeMagicDeficiency_le_of_isPerfectSuperEdgeMagic [Fintype V] {n : ℕ}
    (hn : (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectSuperEdgeMagic) :
    perfectSuperEdgeMagicDeficiency G ≤ n :=
  iInf₂_le n hn

/-- If `G ⊕g (⊥ : SimpleGraph (Fin m))` is perfect super edge-magic for all `m ≥ t`, then
`strongPerfectSuperEdgeMagicDeficiency G ≤ t`. -/
lemma strongPerfectSuperEdgeMagicDeficiency_le_of_forall [Fintype V] {t : ℕ}
    (ht : ∀ m ≥ t, (G ⊕g (⊥ : SimpleGraph (Fin m))).IsPerfectSuperEdgeMagic) :
    strongPerfectSuperEdgeMagicDeficiency G ≤ t :=
  iInf₂_le t ht

/-- Lower-bound characterization for `perfectEdgeMagicDeficiency G`. -/
lemma le_perfectEdgeMagicDeficiency_iff [Fintype V] {c : ℕ∞} :
    c ≤ perfectEdgeMagicDeficiency G ↔
      ∀ n : ℕ, (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectEdgeMagic → c ≤ (n : ℕ∞) :=
  le_iInf₂_iff

/-- Lower-bound characterization for `perfectSuperEdgeMagicDeficiency G`. -/
lemma le_perfectSuperEdgeMagicDeficiency_iff [Fintype V] {c : ℕ∞} :
    c ≤ perfectSuperEdgeMagicDeficiency G ↔
      ∀ n : ℕ, (G ⊕g (⊥ : SimpleGraph (Fin n))).IsPerfectSuperEdgeMagic → c ≤ (n : ℕ∞) :=
  le_iInf₂_iff

/-- Lower-bound characterization for `strongPerfectSuperEdgeMagicDeficiency G`. -/
lemma le_strongPerfectSuperEdgeMagicDeficiency_iff [Fintype V] {c : ℕ∞} :
    c ≤ strongPerfectSuperEdgeMagicDeficiency G ↔
      ∀ t : ℕ, (∀ m ≥ t, (G ⊕g (⊥ : SimpleGraph (Fin m))).IsPerfectSuperEdgeMagic) →
        c ≤ (t : ℕ∞) :=
  le_iInf₂_iff

private def isoSumLeftEmpty (G : SimpleGraph V) (W : Type*) [IsEmpty W] :
    (G ⊕g (⊥ : SimpleGraph W)) ≃g G where
  toEquiv := Equiv.sumEmpty V W
  map_rel_iff' := by
    rintro (u | u) (v | v)
    · exact Iff.rfl
    · exact isEmptyElim v
    · exact isEmptyElim u
    · exact isEmptyElim u

private lemma iInf₂_eq_zero_iff_zero {P : ℕ → Prop} :
    (⨅ (n : ℕ) (_ : P n), (n : ℕ∞)) = 0 ↔ P 0 := by
  refine ⟨fun h ↦ ?_, fun h0 ↦ le_antisymm (iInf₂_le 0 h0) zero_le⟩
  by_contra h0
  have h1 : (1 : ℕ∞) ≤ ⨅ (n : ℕ) (_ : P n), (n : ℕ∞) := le_iInf₂ fun n hn ↦
    Nat.cast_le.mpr (Nat.pos_of_ne_zero fun hzero ↦ h0 (hzero ▸ hn))
  rw [h] at h1
  exact absurd h1 (by decide)

private lemma edgeSet_sum_bot_eq_empty_iff (G : SimpleGraph V) (W : Type*) :
    (G ⊕g (⊥ : SimpleGraph W)).edgeSet = ∅ ↔ G.edgeSet = ∅ := by
  simp only [Set.eq_empty_iff_forall_notMem]
  refine ⟨fun h e he ↦ ?_, fun h e he ↦ ?_⟩
  · induction e using Sym2.ind with | _ u v =>
      exact h s(.inl u, .inl v) (by simpa using he)
  · induction e using Sym2.ind with | _ a b =>
      rcases a with u | i <;> rcases b with v | j
      · exact h s(u, v) (by simpa using he)
      all_goals simp at he

/-- Graph isomorphisms preserve `perfectEdgeMagicDeficiency`. -/
theorem perfectEdgeMagicDeficiency_eq_of_iso [Fintype V] [Fintype W] (φ : G ≃g H) :
    perfectEdgeMagicDeficiency G = perfectEdgeMagicDeficiency H := by
  simp only [perfectEdgeMagicDeficiency_def]
  refine iInf_congr fun n ↦ ?_
  rw [(φ.sumBot n).isPerfectEdgeMagic_iff]

/-- Graph isomorphisms preserve `perfectSuperEdgeMagicDeficiency`. -/
theorem perfectSuperEdgeMagicDeficiency_eq_of_iso [Fintype V] [Fintype W] (φ : G ≃g H) :
    perfectSuperEdgeMagicDeficiency G = perfectSuperEdgeMagicDeficiency H := by
  simp only [perfectSuperEdgeMagicDeficiency_def]
  refine iInf_congr fun n ↦ ?_
  rw [(φ.sumBot n).isPerfectSuperEdgeMagic_iff]

/-- Graph isomorphisms preserve `strongPerfectSuperEdgeMagicDeficiency`. -/
theorem strongPerfectSuperEdgeMagicDeficiency_eq_of_iso [Fintype V] [Fintype W] (φ : G ≃g H) :
    strongPerfectSuperEdgeMagicDeficiency G = strongPerfectSuperEdgeMagicDeficiency H := by
  simp only [strongPerfectSuperEdgeMagicDeficiency_def]
  refine iInf_congr fun t ↦ ?_
  have hiff : (∀ m ≥ t, (G ⊕g (⊥ : SimpleGraph (Fin m))).IsPerfectSuperEdgeMagic) ↔
      (∀ m ≥ t, (H ⊕g (⊥ : SimpleGraph (Fin m))).IsPerfectSuperEdgeMagic) :=
    forall₂_congr fun m _ ↦ (φ.sumBot m).isPerfectSuperEdgeMagic_iff
  rw [hiff]

/-- `perfectEdgeMagicDeficiency G = 0` if and only if `G` is perfect edge-magic. -/
@[simp, grind =]
theorem perfectEdgeMagicDeficiency_eq_zero_iff [Fintype V] :
    perfectEdgeMagicDeficiency G = 0 ↔ G.IsPerfectEdgeMagic := by
  rw [perfectEdgeMagicDeficiency_def, iInf₂_eq_zero_iff_zero,
    (isoSumLeftEmpty G (Fin 0)).isPerfectEdgeMagic_iff]

/-- `perfectSuperEdgeMagicDeficiency G = 0` if and only if `G` is perfect super edge-magic. -/
@[simp, grind =]
theorem perfectSuperEdgeMagicDeficiency_eq_zero_iff [Fintype V] :
    perfectSuperEdgeMagicDeficiency G = 0 ↔ G.IsPerfectSuperEdgeMagic := by
  rw [perfectSuperEdgeMagicDeficiency_def, iInf₂_eq_zero_iff_zero,
    (isoSumLeftEmpty G (Fin 0)).isPerfectSuperEdgeMagic_iff]

/-- `strongPerfectSuperEdgeMagicDeficiency G = 0` if and only if adjoining any number `m` of
isolated vertices to `G` yields a perfect super edge-magic graph. -/
@[simp, grind =]
theorem strongPerfectSuperEdgeMagicDeficiency_eq_zero_iff [Fintype V] :
    strongPerfectSuperEdgeMagicDeficiency G = 0 ↔
      ∀ m : ℕ, (G ⊕g (⊥ : SimpleGraph (Fin m))).IsPerfectSuperEdgeMagic := by
  rw [strongPerfectSuperEdgeMagicDeficiency_def, iInf₂_eq_zero_iff_zero]
  simp

/-- Comparison inequality `(G.edgeMagicDeficiency : ℕ∞) ≤ perfectEdgeMagicDeficiency G`. -/
theorem edgeMagicDeficiency_le_perfectEdgeMagicDeficiency (G : SimpleGraph V) [Fintype V] :
    (G.edgeMagicDeficiency : ℕ∞) ≤ perfectEdgeMagicDeficiency G :=
  le_perfectEdgeMagicDeficiency_iff.mpr fun _n hn ↦
    Nat.cast_le.mpr (G.edgeMagicDeficiency_le_of_isEdgeMagic hn.isEdgeMagic)

/-- Comparison inequality
`G.superEdgeMagicDeficiency ≤ perfectSuperEdgeMagicDeficiency G`. -/
theorem superEdgeMagicDeficiency_le_perfectSuperEdgeMagicDeficiency
    (G : SimpleGraph V) [Fintype V] :
    G.superEdgeMagicDeficiency ≤ perfectSuperEdgeMagicDeficiency G :=
  le_perfectSuperEdgeMagicDeficiency_iff.mpr fun _n hn ↦
    G.superEdgeMagicDeficiency_le_of_isSuperEdgeMagic hn.isSuperEdgeMagic

/-- Comparison inequality
`perfectSuperEdgeMagicDeficiency G ≤ strongPerfectSuperEdgeMagicDeficiency G`. -/
theorem perfectSuperEdgeMagicDeficiency_le_strong (G : SimpleGraph V) [Fintype V] :
    perfectSuperEdgeMagicDeficiency G ≤ strongPerfectSuperEdgeMagicDeficiency G :=
  le_strongPerfectSuperEdgeMagicDeficiency_iff.mpr fun t ht ↦
    perfectSuperEdgeMagicDeficiency_le_of_isPerfectSuperEdgeMagic (ht t le_rfl)

/-- Every edgeless finite simple graph has infinite perfect edge-magic, perfect super edge-magic,
and strong perfect super edge-magic deficiencies. -/
theorem perfectDeficiencies_of_edgeSet_eq_empty [Fintype V] (he : G.edgeSet = ∅) :
    perfectEdgeMagicDeficiency G = ⊤ ∧
      perfectSuperEdgeMagicDeficiency G = ⊤ ∧
      strongPerfectSuperEdgeMagicDeficiency G = ⊤ := by
  have hpem : perfectEdgeMagicDeficiency G = ⊤ := by
    rw [perfectEdgeMagicDeficiency_def, iInf_eq_top]
    intro n; rw [iInf_eq_top]; intro hn
    have hne := hn.nonempty_edgeSet
    rw [(edgeSet_sum_bot_eq_empty_iff G (Fin n)).mpr he] at hne
    exact absurd rfl hne.ne_empty.symm
  have hpsem : perfectSuperEdgeMagicDeficiency G = ⊤ := by
    rw [perfectSuperEdgeMagicDeficiency_def, iInf_eq_top]
    intro n; rw [iInf_eq_top]; intro hn
    have hne := hn.nonempty_edgeSet
    rw [(edgeSet_sum_bot_eq_empty_iff G (Fin n)).mpr he] at hne
    exact absurd rfl hne.ne_empty.symm
  have hspsem : strongPerfectSuperEdgeMagicDeficiency G = ⊤ := by
    rw [← top_le_iff, ← hpsem]
    exact perfectSuperEdgeMagicDeficiency_le_strong G
  exact ⟨hpem, hpsem, hspsem⟩

end PerfectDeficiencies

/-! ### 2. $\mathfrak{F}^k$-Families and $\mathfrak{E}^k$-Families of Graphs -/

section ValenceFamilies

/-- An indexed sequence `F : ∀ n : ℕ, SimpleGraph (V n)` of finite simple graphs with nonempty edge
sets is an **$\mathfrak{F}^k$-family** if every `F n` admits exactly `k` distinct super edge-magic
valences and `|I_{F_n}| → +∞` as `n → +∞`. -/
@[nolint defsWithUnderscore]
def IsSuperEdgeMagicValenceFamily {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (F : ∀ n, SimpleGraph (V n)) (k : ℕ) : Prop :=
  (∀ n, (F n).edgeSet.Nonempty) ∧
    (∀ n, (F n).superEdgeMagicValences.ncard = k) ∧
    Filter.Tendsto (fun n ↦ (F n).superEdgeMagicInterval.ncard) Filter.atTop Filter.atTop

/-- An indexed sequence `F : ∀ n : ℕ, SimpleGraph (V n)` of finite simple graphs with nonempty edge
sets is an **$\mathfrak{E}^k$-family** if every `F n` admits exactly `k` distinct edge-magic
valences and `|λ_{F_n}| → +∞` as `n → +∞`. -/
@[nolint defsWithUnderscore]
def IsEdgeMagicValenceFamily {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (F : ∀ n, SimpleGraph (V n)) (k : ℕ) : Prop :=
  (∀ n, (F n).edgeSet.Nonempty) ∧
    (∀ n, (F n).edgeMagicValences.ncard = k) ∧
    Filter.Tendsto (fun n ↦ (F n).edgeMagicInterval.ncard) Filter.atTop Filter.atTop

lemma isSuperEdgeMagicValenceFamily_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (F : ∀ n, SimpleGraph (V n)) (k : ℕ) :
    IsSuperEdgeMagicValenceFamily F k =
      ((∀ n, (F n).edgeSet.Nonempty) ∧
        (∀ n, (F n).superEdgeMagicValences.ncard = k) ∧
        Filter.Tendsto (fun n ↦ (F n).superEdgeMagicInterval.ncard) Filter.atTop Filter.atTop) := by
  rfl

lemma isEdgeMagicValenceFamily_def {V : ℕ → Type*} [∀ n, Fintype (V n)]
    (F : ∀ n, SimpleGraph (V n)) (k : ℕ) :
    IsEdgeMagicValenceFamily F k =
      ((∀ n, (F n).edgeSet.Nonempty) ∧
        (∀ n, (F n).edgeMagicValences.ncard = k) ∧
        Filter.Tendsto (fun n ↦ (F n).edgeMagicInterval.ncard) Filter.atTop Filter.atTop) := by
  rfl

@[simp, grind =]
lemma isSuperEdgeMagicValenceFamily_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {F : ∀ n, SimpleGraph (V n)} {k : ℕ} :
    IsSuperEdgeMagicValenceFamily F k ↔
      (∀ n, (F n).edgeSet.Nonempty) ∧
        (∀ n, (F n).superEdgeMagicValences.ncard = k) ∧
        Filter.Tendsto (fun n ↦ (F n).superEdgeMagicInterval.ncard) Filter.atTop Filter.atTop := by
  rfl

@[simp, grind =]
lemma isEdgeMagicValenceFamily_iff {V : ℕ → Type*} [∀ n, Fintype (V n)]
    {F : ∀ n, SimpleGraph (V n)} {k : ℕ} :
    IsEdgeMagicValenceFamily F k ↔
      (∀ n, (F n).edgeSet.Nonempty) ∧
        (∀ n, (F n).edgeMagicValences.ncard = k) ∧
        Filter.Tendsto (fun n ↦ (F n).edgeMagicInterval.ncard) Filter.atTop Filter.atTop := by
  rfl

end ValenceFamilies

end Papers.arxiv_2306_15986
