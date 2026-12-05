module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Oleg Kruglov, Anna Mastikhina, Oleg Senkevich, Dmitry Sirotkin, and Stanislav Moiseev,
"Graph partition method based on finite projective planes", arXiv:2312.13861v1,
https://arxiv.org/abs/2312.13861v1. Original paper copyright (c) 2023 the authors, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by the original
authors is implied. See README.md. -/

public import Papers.arxiv_2312_13861.PartitionMetrics

/-!
# Replication Factor Lower Bounds for Constrained and Complete-Graph Partitions

Formalization of the lower bounds on the replication factor for constrained partitioning schemes
and complete-graph edge partitions, together with the large-graph asymptotic limit, from Oleg
Kruglov, Anna Mastikhina, Oleg Senkevich, Dmitry Sirotkin, and Stanislav Moiseev, *Graph partition
method based on finite projective planes* (`arXiv:2312.13861v1`).

## Main declarations

- **Constrained-partition replication lower bound**:
  - `Papers.arxiv_2312_13861.mul_pred_ge_pred_of_pairwise_inter_nonempty`
  - `Papers.arxiv_2312_13861.mul_pred_ge_pred_of_card_eq`
  - `Papers.arxiv_2312_13861.sqrt_le_of_pairwise_inter_nonempty`
  - `Papers.arxiv_2312_13861.sqrt_le_of_pairwise_inter_nonempty_of_pos`
  - `Papers.arxiv_2312_13861.counterexample_constrained_degree_n_eq_one`
- **Edge-vertex cardinality bounds**:
  - `Papers.arxiv_2312_13861.two_mul_card_le_card_edgeVerts_mul_pred`
  - `Papers.arxiv_2312_13861.sqrt_two_mul_card_le_card_edgeVerts`
- **Complete-graph replication lower bound and asymptotics**:
  - `Papers.arxiv_2312_13861.completeGraphReplicationLowerBound`
  - `Papers.arxiv_2312_13861.completeGraphReplicationLowerBound_def`
  - `Papers.arxiv_2312_13861.completeGraph_replicationFactor_ge`
  - `Papers.arxiv_2312_13861.completeGraph_fin_replicationFactor_ge`
  - `Papers.arxiv_2312_13861.tendsto_completeGraphReplicationLowerBound`

## Source correspondence

`FPP_graph_partition_article.tex` (`arXiv:2312.13861v1`):
- Section 1.3, Theorem 1.2 (lines 242–267):
  `Papers.arxiv_2312_13861.mul_pred_ge_pred_of_pairwise_inter_nonempty`,
  `Papers.arxiv_2312_13861.mul_pred_ge_pred_of_card_eq`,
  `Papers.arxiv_2312_13861.sqrt_le_of_pairwise_inter_nonempty`,
  `Papers.arxiv_2312_13861.sqrt_le_of_pairwise_inter_nonempty_of_pos`,
  `Papers.arxiv_2312_13861.counterexample_constrained_degree_n_eq_one`.
- Section 1.3, Theorem 1.3 (lines 275–318):
  `Papers.arxiv_2312_13861.two_mul_card_le_card_edgeVerts_mul_pred`,
  `Papers.arxiv_2312_13861.sqrt_two_mul_card_le_card_edgeVerts`,
  `Papers.arxiv_2312_13861.completeGraph_replicationFactor_ge`,
  `Papers.arxiv_2312_13861.completeGraph_fin_replicationFactor_ge`.
- Section 1.3, Corollary 1.3.1 (lines 320–322):
  `Papers.arxiv_2312_13861.completeGraphReplicationLowerBound`,
  `Papers.arxiv_2312_13861.completeGraphReplicationLowerBound_def`,
  `Papers.arxiv_2312_13861.tendsto_completeGraphReplicationLowerBound`.

## Formalization notes

In Section 1.3, Theorem 1.2 (lines 242–267), line 260 transitions from
$r(r - 1) \ge n - 1$ to $r^2 \ge n - 1 + r \ge n$, which implicitly uses $r \ge 1$. For $n \ge 2$,
the pairwise non-emptiness hypothesis $S_i \cap S_j \ne \emptyset$ ($i \ne j$) forces
$r \ge 2 \ge 1$, so $r \ge \sqrt{n}$ holds unconditionally for all $n \ge 2$ (as well as $n = 0$);
for the degenerate single-part case $n = 1$ with $S_1 = \emptyset$ and $r = 0$, $0 < \sqrt{1} = 1$
(`Papers.arxiv_2312_13861.counterexample_constrained_degree_n_eq_one`), while adding $1 \le r$ (or
$S_1 \ne \emptyset$) restores $r \ge \sqrt{n}$ for all $n$.
-/

@[expose] public section

namespace Papers.arxiv_2312_13861

/-! ### 1. Lower Bound for Constrained Partitioning -/

/-- Double-counting bound for a finite family `S : ι → Finset α` whose distinct members intersect
and in which every element `s : α` lies in at most `r` subsets:
`Fintype.card ι * (Fintype.card ι - 1) ≤ Fintype.card α * (r * (r - 1))`. -/
theorem mul_pred_ge_pred_of_pairwise_inter_nonempty {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {S : ι → Finset α} {r : ℕ}
    (hinter : ∀ ⦃i j : ι⦄, i ≠ j → (S i ∩ S j).Nonempty)
    (hdeg : ∀ s : α, (Finset.univ.filter (fun i : ι ↦ s ∈ S i)).card ≤ r) :
    Fintype.card ι * (Fintype.card ι - 1) ≤ Fintype.card α * (r * (r - 1)) := by
  classical
  let off : Finset (ι × ι) := (Finset.univ : Finset ι).offDiag
  have hcard_off (t : Finset ι) : t.offDiag.card = t.card * (t.card - 1) := by
    rw [Finset.offDiag_card]
    conv_rhs => rw [Nat.mul_sub_left_distrib, mul_one]
  have hoff_card : off.card = Fintype.card ι * (Fintype.card ι - 1) := by
    rw [hcard_off, Finset.card_univ]
  have hlow : off.card ≤ ∑ p ∈ off, (S p.1 ∩ S p.2).card := by
    calc
      off.card = ∑ _p ∈ off, 1 := by simp
      _ ≤ ∑ p ∈ off, (S p.1 ∩ S p.2).card := by
        refine Finset.sum_le_sum fun p hp ↦ ?_
        exact Finset.card_pos.mpr (hinter (Finset.mem_offDiag.mp hp).2.2)
  have hcard_inter (p : ι × ι) :
      (S p.1 ∩ S p.2).card = ∑ s : α, if s ∈ S p.1 ∧ s ∈ S p.2 then 1 else 0 := by
    have hfilt : Finset.univ.filter (fun s : α ↦ s ∈ S p.1 ∧ s ∈ S p.2) = S p.1 ∩ S p.2 := by
      ext s
      simp
    rw [← hfilt, Finset.card_filter]
  have hswap :
      ∑ p ∈ off, (S p.1 ∩ S p.2).card =
        ∑ s : α, (off.filter (fun p ↦ s ∈ S p.1 ∧ s ∈ S p.2)).card := by
    calc
      ∑ p ∈ off, (S p.1 ∩ S p.2).card =
          ∑ p ∈ off, ∑ s : α, if s ∈ S p.1 ∧ s ∈ S p.2 then 1 else 0 := by
        refine Finset.sum_congr rfl fun p _ ↦ hcard_inter p
      _ = ∑ s : α, ∑ p ∈ off, if s ∈ S p.1 ∧ s ∈ S p.2 then 1 else 0 := Finset.sum_comm
      _ = ∑ s : α, (off.filter (fun p ↦ s ∈ S p.1 ∧ s ∈ S p.2)).card := by
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.card_filter]
  have hhigh :
      ∑ s : α, (off.filter (fun p ↦ s ∈ S p.1 ∧ s ∈ S p.2)).card ≤
        Fintype.card α * (r * (r - 1)) := by
    calc
      ∑ s : α, (off.filter (fun p ↦ s ∈ S p.1 ∧ s ∈ S p.2)).card =
          ∑ s : α, ((Finset.univ.filter (fun i : ι ↦ s ∈ S i)).offDiag).card := by
        refine Finset.sum_congr rfl fun s _ ↦ congrArg Finset.card ?_
        ext ⟨i, j⟩
        simp [off, and_comm, and_left_comm]
      _ ≤ ∑ _s : α, r * (r - 1) := by
        refine Finset.sum_le_sum fun s _ ↦ ?_
        rw [hcard_off]
        exact Nat.mul_le_mul (hdeg s) (Nat.sub_le_sub_right (hdeg s) 1)
      _ = Fintype.card α * (r * (r - 1)) := by
        simp [Finset.sum_const, smul_eq_mul]
  exact hoff_card ▸ hlow.trans (hswap ▸ hhigh)

/-- When `Fintype.card α = n` and `Fintype.card ι = n` with `1 ≤ n`, a pairwise-intersecting
family `S : ι → Finset α` with maximum element frequency at most `r` satisfies
`n - 1 ≤ r * (r - 1)`. -/
theorem mul_pred_ge_pred_of_card_eq {α ι : Type*} [Fintype α] [DecidableEq α] [Fintype ι]
    {S : ι → Finset α} {r n : ℕ} (hn : 1 ≤ n) (hcardα : Fintype.card α = n)
    (hcardι : Fintype.card ι = n) (hinter : ∀ ⦃i j : ι⦄, i ≠ j → (S i ∩ S j).Nonempty)
    (hdeg : ∀ s : α, (Finset.univ.filter (fun i : ι ↦ s ∈ S i)).card ≤ r) :
    n - 1 ≤ r * (r - 1) := by
  have h := mul_pred_ge_pred_of_pairwise_inter_nonempty hinter hdeg
  rw [hcardα, hcardι] at h
  exact Nat.le_of_mul_le_mul_left h hn

/-- For any `n : ℕ`, if `Fintype.card α = n`, `Fintype.card ι = n`, distinct subsets
`S i` and `S j` intersect, each `s : α` lies in at most `r` subsets, and `1 ≤ r`, then
`Real.sqrt (n : ℝ) ≤ (r : ℝ)`. -/
theorem sqrt_le_of_pairwise_inter_nonempty_of_pos {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {S : ι → Finset α} {r n : ℕ} (hr : 1 ≤ r)
    (hcardα : Fintype.card α = n) (hcardι : Fintype.card ι = n)
    (hinter : ∀ ⦃i j : ι⦄, i ≠ j → (S i ∩ S j).Nonempty)
    (hdeg : ∀ s : α, (Finset.univ.filter (fun i : ι ↦ s ∈ S i)).card ≤ r) :
    Real.sqrt (n : ℝ) ≤ (r : ℝ) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp
  · have hpred : n - 1 ≤ r * (r - 1) :=
      mul_pred_ge_pred_of_card_eq hn hcardα hcardι hinter hdeg
    have hr2 : r * (r - 1) + r = r ^ 2 := by
      cases r with
      | zero => omega
      | succ k => simp [Nat.pow_two]; ring
    have hsq : n ≤ r ^ 2 := by omega
    have hsqR : (n : ℝ) ≤ (r : ℝ) ^ 2 := by exact_mod_cast hsq
    exact (Real.sqrt_le_sqrt hsqR).trans_eq (Real.sqrt_sq (Nat.cast_nonneg r))

/-- For `2 ≤ n`, if `Fintype.card α = n`, `Fintype.card ι = n`, distinct subsets `S i` and
`S j` intersect, and each `s : α` lies in at most `r` subsets, then
`Real.sqrt (n : ℝ) ≤ (r : ℝ)`. -/
theorem sqrt_le_of_pairwise_inter_nonempty {α ι : Type*} [Fintype α] [DecidableEq α]
    [Fintype ι] {S : ι → Finset α} {r n : ℕ} (hn : 2 ≤ n)
    (hcardα : Fintype.card α = n) (hcardι : Fintype.card ι = n)
    (hinter : ∀ ⦃i j : ι⦄, i ≠ j → (S i ∩ S j).Nonempty)
    (hdeg : ∀ s : α, (Finset.univ.filter (fun i : ι ↦ s ∈ S i)).card ≤ r) :
    Real.sqrt (n : ℝ) ≤ (r : ℝ) := by
  classical
  have hnt : Nontrivial ι := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨i, j, hij⟩ := exists_pair_ne ι
  obtain ⟨s, hs⟩ := hinter hij
  rcases Finset.mem_inter.mp hs with ⟨hsi, hsj⟩
  have hsub : ({i, j} : Finset ι) ⊆ Finset.univ.filter (fun k : ι ↦ s ∈ S k) := by
    intro k hk
    rcases Finset.mem_insert.mp hk with rfl | hk'
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsi⟩
    · rw [Finset.mem_singleton.mp hk']
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hsj⟩
  have hr2 : 2 ≤ r := by
    have hpair : ({i, j} : Finset ι).card = 2 := Finset.card_pair hij
    exact hpair ▸ (Finset.card_le_card hsub).trans (hdeg s)
  exact sqrt_le_of_pairwise_inter_nonempty_of_pos (by omega) hcardα hcardι hinter hdeg

/-- Counterexample showing that for `n = 1`, the pairwise-intersection and degree-`0` conditions
hold vacuously on `Fin 1` with `S _ = ∅`, while `Real.sqrt 1 ≤ 0` fails. -/
theorem counterexample_constrained_degree_n_eq_one :
    let S : Fin 1 → Finset (Fin 1) := fun _ ↦ ∅
    Fintype.card (Fin 1) = 1 ∧
      (∀ ⦃i j : Fin 1⦄, i ≠ j → (S i ∩ S j).Nonempty) ∧
      (∀ s : Fin 1, (Finset.univ.filter (fun i : Fin 1 ↦ s ∈ S i)).card ≤ 0) ∧
      ¬ (Real.sqrt (1 : ℝ) ≤ ((0 : ℕ) : ℝ)) := by
  refine ⟨Fintype.card_fin 1, ?_, ?_, ?_⟩
  · intro i j hij
    exact False.elim (hij (Subsingleton.elim i j))
  · intro s
    simp
  · norm_num

/-! ### 2. Edge-Vertex Cardinality Bounds -/

/-- Any finite subset `A` of edges of a simple graph `G` satisfies
`2 * A.card ≤ (edgeVerts A).card * ((edgeVerts A).card - 1)`. -/
theorem two_mul_card_le_card_edgeVerts_mul_pred {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {A : Finset (Sym2 V)} (hA : A ⊆ G.edgeFinset) :
    2 * A.card ≤ (edgeVerts A).card * ((edgeVerts A).card - 1) := by
  have hinj : Set.InjOn Sym2.toFinset (A : Set (Sym2 V)) := by
    intro e₁ _ e₂ _ heq
    exact Sym2.ext fun x ↦ by simp only [← Sym2.mem_toFinset, heq]
  have hsub : A.image Sym2.toFinset ⊆ (edgeVerts A).powersetCard 2 := by
    intro s hs
    rcases Finset.mem_image.mp hs with ⟨e, he, rfl⟩
    refine Finset.mem_powersetCard.mpr ⟨?_, ?_⟩
    · intro v hv
      exact mem_edgeVerts.mpr ⟨e, he, Sym2.mem_toFinset.mp hv⟩
    · exact Sym2.card_toFinset_of_not_isDiag e (G.not_isDiag_of_mem_edgeFinset (hA he))
  have hcard : A.card ≤ (edgeVerts A).card.choose 2 := by
    calc
      A.card = (A.image Sym2.toFinset).card := (Finset.card_image_of_injOn hinj).symm
      _ ≤ ((edgeVerts A).powersetCard 2).card := Finset.card_le_card hsub
      _ = (edgeVerts A).card.choose 2 := Finset.card_powersetCard 2 (edgeVerts A)
  rw [Nat.choose_two_right] at hcard
  calc
    2 * A.card ≤ 2 * ((edgeVerts A).card * ((edgeVerts A).card - 1) / 2) :=
      Nat.mul_le_mul_left 2 hcard
    _ ≤ (edgeVerts A).card * ((edgeVerts A).card - 1) := Nat.mul_div_le _ 2

/-- Any finite subset `A` of edges of a simple graph `G` satisfies
`Real.sqrt (2 * (A.card : ℝ)) ≤ ((edgeVerts A).card : ℝ)`. -/
theorem sqrt_two_mul_card_le_card_edgeVerts {V : Type*} [DecidableEq V]
    {G : SimpleGraph V} [Fintype G.edgeSet] {A : Finset (Sym2 V)} (hA : A ⊆ G.edgeFinset) :
    Real.sqrt (2 * (A.card : ℝ)) ≤ ((edgeVerts A).card : ℝ) := by
  have h1 : 2 * A.card ≤ (edgeVerts A).card ^ 2 := by
    have h := two_mul_card_le_card_edgeVerts_mul_pred hA
    have hpred : (edgeVerts A).card * ((edgeVerts A).card - 1) ≤ (edgeVerts A).card ^ 2 := by
      rw [Nat.pow_two]
      exact Nat.mul_le_mul_left _ (Nat.sub_le _ 1)
    exact h.trans hpred
  have hR : 2 * (A.card : ℝ) ≤ ((edgeVerts A).card : ℝ) ^ 2 := by exact_mod_cast h1
  calc
    Real.sqrt (2 * (A.card : ℝ)) ≤ Real.sqrt (((edgeVerts A).card : ℝ) ^ 2) :=
      Real.sqrt_le_sqrt hR
    _ = ((edgeVerts A).card : ℝ) := Real.sqrt_sq (Nat.cast_nonneg _)

/-! ### 3. Complete-Graph Replication Factor Lower Bound and Asymptotics -/

/-- The complete-graph replication-factor lower bound
`Real.sqrt α * Real.sqrt n * Real.sqrt ((m - 1) / m)` for `n` parts, minimum load balance `α`,
and `m` vertices. -/
noncomputable def completeGraphReplicationLowerBound (α : ℝ) (n m : ℕ) : ℝ :=
  Real.sqrt α * Real.sqrt (n : ℝ) * Real.sqrt (((m : ℝ) - 1) / (m : ℝ))

/-- Definitional expansion of `Papers.arxiv_2312_13861.completeGraphReplicationLowerBound`. -/
theorem completeGraphReplicationLowerBound_def (α : ℝ) (n m : ℕ) :
    completeGraphReplicationLowerBound α n m =
      Real.sqrt α * Real.sqrt (n : ℝ) * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) := rfl

/-- For any edge partition `E` of the complete graph `⊤` on `V` into a nonempty finite family
`ι` of parts, the replication factor is bounded below by
`Real.sqrt (minLoadBalance (⊤ : SimpleGraph V) E) * Real.sqrt (Fintype.card ι) *
Real.sqrt ((Fintype.card V - 1) / Fintype.card V)`. -/
theorem completeGraph_replicationFactor_ge {V : Type*} [Fintype V] [DecidableEq V]
    {ι : Type*} [Fintype ι] [Nonempty ι] {E : ι → Finset (Sym2 V)}
    (hE : IsEdgePartition (⊤ : SimpleGraph V) E) :
    Real.sqrt (minLoadBalance (⊤ : SimpleGraph V) E) * Real.sqrt (Fintype.card ι : ℝ) *
      Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) ≤
      replicationFactor V E := by
  by_cases hm : Fintype.card V ≤ 1
  · have hnonpos : (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) ≤ 0 := by
      have hm01 : Fintype.card V = 0 ∨ Fintype.card V = 1 := by omega
      rcases hm01 with h0 | h1
      · simp [h0]
      · simp [h1]
    rw [Real.sqrt_eq_zero_of_nonpos hnonpos, mul_zero, replicationFactor_def]
    exact div_nonneg (Finset.sum_nonneg fun _ _ ↦ Nat.cast_nonneg _) (Nat.cast_nonneg _)
  · have hm2 : 2 ≤ Fintype.card V := by omega
    have hm_pos : (0 : ℝ) < (Fintype.card V : ℝ) := by
      exact_mod_cast Nat.lt_of_lt_of_le Nat.zero_lt_two hm2
    have hm_sub_nonneg : 0 ≤ (Fintype.card V : ℝ) - 1 := by
      have h1 : (1 : ℝ) ≤ (Fintype.card V : ℝ) := by
        exact_mod_cast Nat.le_trans (by decide : 1 ≤ 2) hm2
      linarith
    have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := Nat.cast_pos.mpr Fintype.card_pos
    have hEcard_nat : 2 * (⊤ : SimpleGraph V).edgeFinset.card =
        Fintype.card V * (Fintype.card V - 1) := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, Nat.choose_two_right,
        mul_comm 2, Nat.div_two_mul_two_of_even (Nat.even_mul_pred_self (Fintype.card V))]
    have hEcard_pos_nat : 0 < (⊤ : SimpleGraph V).edgeFinset.card := by
      have hprod : 0 < Fintype.card V * (Fintype.card V - 1) :=
        Nat.mul_pos (by omega) (by omega)
      omega
    have hEcard_pos : (0 : ℝ) < ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) :=
      Nat.cast_pos.mpr hEcard_pos_nat
    have hEcard_real : 2 * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
        (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) := by
      have h1 : 1 ≤ Fintype.card V := by omega
      have hc : (2 * (⊤ : SimpleGraph V).edgeFinset.card : ℝ) =
          ((Fintype.card V * (Fintype.card V - 1) : ℕ) : ℝ) := by
        exact_mod_cast hEcard_nat
      simpa [Nat.cast_sub h1] using hc
    set α : ℝ := minLoadBalance (⊤ : SimpleGraph V) E
    have hα : 0 ≤ α := nonneg_minLoadBalance (⊤ : SimpleGraph V) E
    have hpart : ∀ i : ι,
        Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
            (Fintype.card ι : ℝ)) ≤
          ((edgeVerts (E i)).card : ℝ) := by
      intro i
      have hbal : α ≤ ((E i).card : ℝ) * (Fintype.card ι : ℝ) /
          ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) :=
        minLoadBalance_le_card_mul (⊤ : SimpleGraph V) E i
      have hmul : α * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) / (Fintype.card ι : ℝ) ≤
          ((E i).card : ℝ) := by
        rw [div_le_iff₀ hn_pos]
        exact (le_div_iff₀ hEcard_pos).mp hbal
      have h2 : (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
          (Fintype.card ι : ℝ) ≤ 2 * ((E i).card : ℝ) := by
        calc
          (Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α / (Fintype.card ι : ℝ) =
              2 * (α * ((⊤ : SimpleGraph V).edgeFinset.card : ℝ) / (Fintype.card ι : ℝ)) := by
            rw [← hEcard_real]
            ring
          _ ≤ 2 * ((E i).card : ℝ) := mul_le_mul_of_nonneg_left hmul (by norm_num)
      exact (Real.sqrt_le_sqrt h2).trans
        (sqrt_two_mul_card_le_card_edgeVerts (hE.subset_edgeFinset i))
    have hsum : (Fintype.card ι : ℝ) *
        Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
          (Fintype.card ι : ℝ)) ≤
        ∑ i : ι, ((edgeVerts (E i)).card : ℝ) := by
      calc
        (Fintype.card ι : ℝ) *
            Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
              (Fintype.card ι : ℝ)) =
            ∑ _i : ι, Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
              (Fintype.card ι : ℝ)) := by
          simp [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ i : ι, ((edgeVerts (E i)).card : ℝ) := Finset.sum_le_sum fun i _ ↦ hpart i
    have hdiv : ((Fintype.card ι : ℝ) / (Fintype.card V : ℝ)) *
        Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
          (Fintype.card ι : ℝ)) ≤
        replicationFactor V E := by
      rw [replicationFactor_def, div_mul_eq_mul_div]
      exact div_le_div_of_nonneg_right hsum hm_pos.le
    have hLHS : Real.sqrt α * Real.sqrt (Fintype.card ι : ℝ) *
        Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) =
        ((Fintype.card ι : ℝ) / (Fintype.card V : ℝ)) *
          Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
            (Fintype.card ι : ℝ)) := by
      have heq_inside :
          ((Fintype.card ι : ℝ) / (Fintype.card V : ℝ)) ^ 2 *
              ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
                (Fintype.card ι : ℝ)) =
            α * (Fintype.card ι : ℝ) * (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) := by
        field_simp
      calc
        Real.sqrt α * Real.sqrt (Fintype.card ι : ℝ) *
            Real.sqrt (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ)) =
            Real.sqrt (α * (Fintype.card ι : ℝ) *
              (((Fintype.card V : ℝ) - 1) / (Fintype.card V : ℝ))) := by
          rw [← Real.sqrt_mul hα, ← Real.sqrt_mul (by positivity)]
        _ = Real.sqrt (((Fintype.card ι : ℝ) / (Fintype.card V : ℝ)) ^ 2 *
              ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
                (Fintype.card ι : ℝ))) := by
          rw [heq_inside]
        _ = Real.sqrt (((Fintype.card ι : ℝ) / (Fintype.card V : ℝ)) ^ 2) *
              Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
                (Fintype.card ι : ℝ)) := by
          rw [Real.sqrt_mul (by positivity)]
        _ = ((Fintype.card ι : ℝ) / (Fintype.card V : ℝ)) *
              Real.sqrt ((Fintype.card V : ℝ) * ((Fintype.card V : ℝ) - 1) * α /
                (Fintype.card ι : ℝ)) := by
          rw [Real.sqrt_sq (by positivity)]
    exact hLHS.symm ▸ hdiv

/-- Explicit `Fin m` / `Fin n` specialization of `completeGraph_replicationFactor_ge`:
for `[NeZero n]` and an `n`-part edge partition `E` of the complete graph on `m` vertices,
`completeGraphReplicationLowerBound (minLoadBalance (⊤ : SimpleGraph (Fin m)) E) n m ≤
replicationFactor (Fin m) E`. -/
theorem completeGraph_fin_replicationFactor_ge {m n : ℕ} [NeZero n]
    {E : Fin n → Finset (Sym2 (Fin m))}
    (hE : IsEdgePartition (⊤ : SimpleGraph (Fin m)) E) :
    completeGraphReplicationLowerBound (minLoadBalance (⊤ : SimpleGraph (Fin m)) E) n m ≤
      replicationFactor (Fin m) E := by
  rw [completeGraphReplicationLowerBound_def]
  simpa only [Fintype.card_fin] using completeGraph_replicationFactor_ge hE

/-- For any `α : ℝ` and `n : ℕ`, the complete-graph replication-factor lower bound converges to
`Real.sqrt α * Real.sqrt n` as the number of vertices `m` tends to infinity. -/
theorem tendsto_completeGraphReplicationLowerBound (α : ℝ) (n : ℕ) :
    Filter.Tendsto (completeGraphReplicationLowerBound α n) Filter.atTop
      (nhds (Real.sqrt α * Real.sqrt (n : ℝ))) := by
  have hinv : Filter.Tendsto (fun m : ℕ ↦ (1 : ℝ) - ((m : ℝ))⁻¹) Filter.atTop (nhds 1) := by
    have h0 : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ))⁻¹) Filter.atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    simpa using tendsto_const_nhds.sub h0
  have hratio : Filter.Tendsto (fun m : ℕ ↦ ((m : ℝ) - 1) / (m : ℝ)) Filter.atTop (nhds 1) := by
    refine hinv.congr' ?_
    filter_upwards [Filter.eventually_ge_atTop 1] with m hm
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp
  have hsqrt :
      Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) Filter.atTop (nhds 1) := by
    have hc : Filter.Tendsto (fun m : ℕ ↦ Real.sqrt (((m : ℝ) - 1) / (m : ℝ))) Filter.atTop
        (nhds (Real.sqrt 1)) :=
      Real.continuous_sqrt.continuousAt.tendsto.comp hratio
    simpa only [Real.sqrt_one] using hc
  have hprod :
      Filter.Tendsto
        (fun m : ℕ ↦ Real.sqrt α * Real.sqrt (n : ℝ) * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)))
        Filter.atTop (nhds (Real.sqrt α * Real.sqrt (n : ℝ))) := by
    simpa only [mul_one] using tendsto_const_nhds.mul hsqrt
  have heq : completeGraphReplicationLowerBound α n =
      fun m : ℕ ↦ Real.sqrt α * Real.sqrt (n : ℝ) * Real.sqrt (((m : ℝ) - 1) / (m : ℝ)) := by
    funext m
    exact completeGraphReplicationLowerBound_def α n m
  rwa [heq]

end Papers.arxiv_2312_13861

end
