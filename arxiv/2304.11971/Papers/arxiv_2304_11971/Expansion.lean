module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Dániel Keliger, László Lovász, Tamás Móri, and Gergely Ódor,
"Switchover phenomenon for general graphs", arXiv:2304.11971v1
(https://arxiv.org/abs/2304.11971; Journal of Graph Theory, 2024-10-08,
DOI 10.1002/jgt.23184). Original paper copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Papers.arxiv_2304_11971.Basic

import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Edge-Expansion, Large Percolation Components, and Average Degree

Formalization of Claim 1 (`CLAIM:LARGE-COMP`), Lemma 3.3 (`LEM:EXPAND`), and Claim 2
(`c:degrees`) from `swtichover_2023_april.tex`.

## Main declarations

- **Largest connected component size**: `largestCompSize`, `largestCompSize_def`,
  `ncard_supp_le_largestCompSize`, `largestCompSize_le_card`,
  `exists_comp_ncard_eq_largestCompSize`, `largestCompSize_mono`.
- **Claim 1 (`CLAIM:LARGE-COMP`)**: `exists_cut_of_largestCompSize_le`,
  `exists_cut_of_largestCompSize_lt`.
- **Lemma 3.3 (`LEM:EXPAND`)**: `expandRho`, `expandRho_def`, `expandRho_nonneg`,
  `expandRho_lt_one_of_gt`, `bondMeasure_real_edgeBoundarySet_empty`,
  `bondMeasure_real_largestCompSize_lt_le_pow`, `bondMeasure_real_largestCompSize_le_le_pow`,
  `not_expand_le_of_strictEdgeExpansion`.
- **Claim 2 (`c:degrees`)**: `avgDeg_ge_of_hasEdgeExpansion`,
  `avgDeg_ge_of_hasEdgeExpansion_even`, `not_avgDeg_ge_of_hasEdgeExpansion_small_odd`.

## Source correspondence

- `swtichover_2023_april.tex`:
  - `\label{CLAIM:LARGE-COMP}` (lines 708–725): `exists_cut_of_largestCompSize_le` (non-strict)
    and `exists_cut_of_largestCompSize_lt` (strict).
  - `\label{LEM:EXPAND}` and `\label{EQ:TAU-DEF}` (lines 690–701, proof lines 727–755):
    `expandRho`, `bondMeasure_real_largestCompSize_lt_le_pow` (sharp strict-event version under
    literal `HasEdgeExpansion`), `bondMeasure_real_largestCompSize_le_le_pow` (non-strict event
    under `HasNonStrictEdgeExpansion`), and `not_expand_le_of_strictEdgeExpansion`.
  - `\label{c:degrees}` (lines 881–901): `avgDeg_ge_of_hasEdgeExpansion`,
    `avgDeg_ge_of_hasEdgeExpansion_even`, and `not_avgDeg_ge_of_hasEdgeExpansion_small_odd`.

## Formalization Notes

1. **Lemma 3.3 (`LEM:EXPAND`, `swtichover_2023_april.tex:690–701`, `arXiv:2304.11971v1`)**:
   In Section 2.3 edge-expansion $(a, q)$ is defined with the strict lower bound $qn < |X| \le n/2$
   (`HasEdgeExpansion`), whereas the proof of Lemma 3.3 applies expansion to subsets of size
   $qn \le |X| \le n/2$ to bound $\mathbb{P}(|H| \le (1 - q)n)$. When $qn \in \mathbb{N}$ this
   boundary inequality fails under literal strict edge-expansion:
   `not_expand_le_of_strictEdgeExpansion` gives a 12-vertex counterexample
   ($\overline{K}_3 \sqcup K_9$, $a = 2$, $q = 1/4$, $\beta = 3/4$). Both repairs hold cleanly:
   replacing $|H| \le (1 - q)n$ with $|H| < (1 - q)n$ under literal `HasEdgeExpansion`
   (`bondMeasure_real_largestCompSize_lt_le_pow`), or assuming `HasNonStrictEdgeExpansion` for
   $|H| \le (1 - q)n$ (`bondMeasure_real_largestCompSize_le_le_pow`).
2. **Claim 2 (`c:degrees`, `swtichover_2023_april.tex:881–901`, `arXiv:2304.11971v1`)**:
   The proof evaluates edge-expansion on subsets of size $m = \lfloor N/2 \rfloor$, which requires
   $qN < \lfloor N/2 \rfloor$. For even $N \ge 2$ this follows from $q < 1/2$
   (`avgDeg_ge_of_hasEdgeExpansion_even`), but for small odd $N$ with
   $\frac{N - 1}{2N} \le q < \frac{1}{2}$ the expansion hypothesis is vacuous;
   `not_avgDeg_ge_of_hasEdgeExpansion_small_odd` gives the 3-vertex counterexample
   $\overline{K}_3$ with $a = 1$, $q = 2/5$. Adding $qN < \lfloor N/2 \rfloor$ yields the sharp
   result `avgDeg_ge_of_hasEdgeExpansion` (which applies to all sufficiently large $N$ in the
   downstream asymptotic theorem).
-/

public section

namespace Papers.arxiv_2304_11971

open SimpleGraph MeasureTheory ProbabilityTheory

/-! ### Largest connected component size -/

section LargestComponent

variable {V : Type*} [Fintype V]

/-- Size of a largest connected component of a finite graph `G` (equal to `0` when `V` is empty). -/
noncomputable def largestCompSize (G : SimpleGraph V) : ℕ :=
  Finset.univ.sup fun v : V ↦ (G.connectedComponentMk v).supp.ncard

/-- Definitional expansion of `largestCompSize`. -/
theorem largestCompSize_def (G : SimpleGraph V) :
    largestCompSize G = Finset.univ.sup fun v : V ↦ (G.connectedComponentMk v).supp.ncard := by
  rfl

/-- Every connected component of `G` has cardinality at most `largestCompSize G`. -/
theorem ncard_supp_le_largestCompSize (G : SimpleGraph V) (c : G.ConnectedComponent) :
    c.supp.ncard ≤ largestCompSize G := by
  obtain ⟨v, rfl⟩ := c.exists_rep
  rw [largestCompSize_def]
  exact Finset.le_sup (f := fun u : V ↦ (G.connectedComponentMk u).supp.ncard) (Finset.mem_univ v)

/-- The largest connected component size is at most the total number of vertices. -/
theorem largestCompSize_le_card (G : SimpleGraph V) :
    largestCompSize G ≤ Fintype.card V := by
  rw [largestCompSize_def]
  refine Finset.sup_le fun v _ ↦ ?_
  simpa only [Set.ncard_univ, Nat.card_eq_fintype_card] using
    Set.ncard_le_ncard (Set.subset_univ (G.connectedComponentMk v).supp) Set.finite_univ

/-- On a nonempty finite vertex type, some connected component attains `largestCompSize G`. -/
theorem exists_comp_ncard_eq_largestCompSize [Nonempty V] (G : SimpleGraph V) :
    ∃ c : G.ConnectedComponent, c.supp.ncard = largestCompSize G := by
  rw [largestCompSize_def]
  obtain ⟨v, _, hv⟩ := Finset.exists_mem_eq_sup Finset.univ Finset.univ_nonempty
    fun u : V ↦ (G.connectedComponentMk u).supp.ncard
  exact ⟨G.connectedComponentMk v, hv.symm⟩

/-- `largestCompSize` is monotone with respect to the subgraph order. -/
@[gcongr]
theorem largestCompSize_mono {G H : SimpleGraph V} (hGH : G ≤ H) :
    largestCompSize G ≤ largestCompSize H := by
  rw [largestCompSize_def, largestCompSize_def]
  refine Finset.sup_mono_fun fun v _ ↦ ?_
  refine Set.ncard_le_ncard (fun u hu ↦ ?_) (Set.toFinite _)
  rw [ConnectedComponent.mem_supp_iff] at hu ⊢
  exact ConnectedComponent.sound ((ConnectedComponent.exact hu).mono hGH)

end LargestComponent

/-! ### Claim 1: empty edge-cut from upper bound on largest component -/

section ClaimLargeComp

private lemma edgeBoundarySet_eq_empty_iff {V : Type*} (H : SimpleGraph V) (X : Finset V) :
    H.edgeBoundarySet (X : Set V) = ∅ ↔ ∀ u v, H.Adj u v → u ∈ X → v ∈ X := by
  constructor
  · intro hempty u v hadj hu
    by_contra hv
    have hmem : s(u, v) ∈ H.edgeBoundarySet (X : Set V) :=
      (H.mem_edgeBoundarySet_mk (X : Set V) u v).mpr ⟨hadj, Or.inl ⟨hu, hv⟩⟩
    rw [hempty] at hmem
    exact hmem
  · intro hclosed
    ext e
    simp only [Set.mem_empty_iff_false, iff_false]
    refine Sym2.ind (fun u v hmem ↦ ?_) e
    rw [H.mem_edgeBoundarySet_mk] at hmem
    rcases hmem with ⟨hadj, ⟨hu, hv⟩ | ⟨hv, hu⟩⟩
    · exact hv (hclosed u v hadj hu)
    · exact hu (hclosed v u hadj.symm hv)

private lemma edgeBoundarySet_component_eq_empty {V : Type*} [Finite V] (H : SimpleGraph V)
    (v : V) :
    H.edgeBoundarySet (((Set.toFinite (H.connectedComponentMk v).supp).toFinset : Finset V) : Set V)
      = ∅ := by
  rw [edgeBoundarySet_eq_empty_iff]
  intro u w hadj hu
  rw [Set.Finite.mem_toFinset, ConnectedComponent.mem_supp_iff] at hu ⊢
  exact (ConnectedComponent.sound hadj.symm.reachable).trans hu

private lemma disjoint_component_of_edgeBoundarySet_empty {V : Type*} [Finite V]
    {H : SimpleGraph V} {X : Finset V} (hX : H.edgeBoundarySet (X : Set V) = ∅) {v : V}
    (hv : v ∉ X) :
    Disjoint X (Set.toFinite (H.connectedComponentMk v).supp).toFinset := by
  have hclosed := (edgeBoundarySet_eq_empty_iff H X).mp hX
  rw [Finset.disjoint_left]
  intro u hu huK
  rw [Set.Finite.mem_toFinset, ConnectedComponent.mem_supp_iff] at huK
  have hreach : H.Reachable u v := ConnectedComponent.exact huK
  obtain ⟨p⟩ := hreach
  have hwalk : ∀ {a b : V} (q : H.Walk a b), a ∈ X → b ∈ X := by
    intro a b q
    induction q with
    | nil => exact id
    | cons hadj _ ih => exact fun ha ↦ ih (hclosed _ _ hadj ha)
  exact hv (hwalk p hu)

private lemma edgeBoundarySet_union_eq_empty {V : Type*} [DecidableEq V] {H : SimpleGraph V}
    {X Y : Finset V} (hX : H.edgeBoundarySet (X : Set V) = ∅)
    (hY : H.edgeBoundarySet (Y : Set V) = ∅) :
    H.edgeBoundarySet ((X ∪ Y : Finset V) : Set V) = ∅ := by
  rw [Finset.coe_union, Set.eq_empty_iff_forall_notMem]
  intro e he
  have hsub := H.edgeBoundarySet_union_subset_union (X : Set V) (Y : Set V) he
  rw [hX, hY, Set.union_empty] at hsub
  exact hsub

private lemma edgeBoundarySet_compl_finset_eq_empty {V : Type*} [Fintype V] [DecidableEq V]
    {H : SimpleGraph V} {X : Finset V} (hX : H.edgeBoundarySet (X : Set V) = ∅) :
    H.edgeBoundarySet ((Xᶜ : Finset V) : Set V) = ∅ := by
  rw [Finset.coe_compl, H.edgeBoundarySet_compl, hX]

private lemma exists_max_half_cut_and_compl {V : Type*} [Fintype V] (H : SimpleGraph V) :
    ∃ X : Finset V, (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
      H.edgeBoundarySet (X : Set V) = ∅ ∧
      (X.card < Fintype.card V →
        (largestCompSize H : ℝ) < (Fintype.card V : ℝ) - (X.card : ℝ) →
        ∃ Y : Finset V,
          (Fintype.card V : ℝ) - 2 * (X.card : ℝ) ≤ (Y.card : ℝ) ∧
          (Y.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
          H.edgeBoundarySet (Y : Set V) = ∅) := by
  classical
  let n : ℕ := Fintype.card V
  let F : Finset (Finset V) :=
    Finset.univ.filter fun X : Finset V ↦
      (X.card : ℝ) ≤ (n : ℝ) / 2 ∧ H.edgeBoundarySet (X : Set V) = ∅
  have hFne : F.Nonempty := by
    refine ⟨∅, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩⟩
    · simp only [Finset.card_empty, Nat.cast_zero]
      positivity
    · simpa only [Finset.coe_empty] using H.edgeBoundarySet_empty
  obtain ⟨X, hXF, hXmax⟩ := Finset.exists_max_image F Finset.card hFne
  have hXle : (X.card : ℝ) ≤ (n : ℝ) / 2 := (Finset.mem_filter.mp hXF).2.1
  have hXbd : H.edgeBoundarySet (X : Set V) = ∅ := (Finset.mem_filter.mp hXF).2.2
  refine ⟨X, hXle, hXbd, fun hXlt hmax ↦ ?_⟩
  have hXne_univ : X ≠ Finset.univ := fun heq ↦ by
    rw [heq, Finset.card_univ] at hXlt
    exact lt_irrefl _ hXlt
  obtain ⟨v, hv⟩ : ∃ v : V, v ∉ X := by
    by_contra hall
    push Not at hall
    exact hXne_univ (Finset.eq_univ_iff_forall.mpr hall)
  let K : Finset V := (Set.toFinite (H.connectedComponentMk v).supp).toFinset
  have hKbd : H.edgeBoundarySet (K : Set V) = ∅ := edgeBoundarySet_component_eq_empty H v
  have hKcard_eq : K.card = (H.connectedComponentMk v).supp.ncard :=
    (Set.ncard_eq_toFinset_card _ (Set.toFinite _)).symm
  have hKle_max : (K.card : ℝ) ≤ (largestCompSize H : ℝ) := by
    rw [hKcard_eq]
    exact_mod_cast ncard_supp_le_largestCompSize H (H.connectedComponentMk v)
  have hKle_X : (K.card : ℝ) ≤ (X.card : ℝ) := by
    by_cases hKhalf : (K.card : ℝ) ≤ (n : ℝ) / 2
    · have hKF : K ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hKhalf, hKbd⟩
      exact_mod_cast hXmax K hKF
    · push Not at hKhalf
      have hKc_card : (Kᶜ.card : ℝ) = (n : ℝ) - (K.card : ℝ) := by
        rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ K)]
      have hKcF : Kᶜ ∈ F := Finset.mem_filter.mpr
        ⟨Finset.mem_univ _, by linarith, edgeBoundarySet_compl_finset_eq_empty hKbd⟩
      have hKcle : (Kᶜ.card : ℝ) ≤ (X.card : ℝ) := by exact_mod_cast hXmax Kᶜ hKcF
      linarith
  have hdisj : Disjoint X K := disjoint_component_of_edgeBoundarySet_empty hXbd hv
  have hvK : v ∈ K := by
    rw [Set.Finite.mem_toFinset, ConnectedComponent.mem_supp_iff]
  have hKpos : 0 < K.card := Finset.card_pos.mpr ⟨v, hvK⟩
  let X' : Finset V := X ∪ K
  have hX'card : X'.card = X.card + K.card := Finset.card_union_of_disjoint hdisj
  have hX'bd : H.edgeBoundarySet (X' : Set V) = ∅ := edgeBoundarySet_union_eq_empty hXbd hKbd
  have hX'gt : (n : ℝ) / 2 < (X'.card : ℝ) := by
    by_contra hle
    push Not at hle
    have hX'F : X' ∈ F := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hle, hX'bd⟩
    have hmax' := hXmax X' hX'F
    omega
  have hc : (X'ᶜ.card : ℝ) = (n : ℝ) - (X'.card : ℝ) := by
    rw [Finset.card_compl, Nat.cast_sub (Finset.card_le_univ X')]
  have hX'cast : (X'.card : ℝ) = (X.card : ℝ) + (K.card : ℝ) := by exact_mod_cast hX'card
  refine ⟨X'ᶜ, by linarith, by linarith, edgeBoundarySet_compl_finset_eq_empty hX'bd⟩

/-- Claim 1 (`CLAIM:LARGE-COMP`, non-strict version): if the largest connected component of a
finite graph `H` has at most `|V| - t` vertices with `t ≤ |V| / 3`, then there exists a vertex
subset `X` with `t ≤ |X| ≤ |V| / 2` and empty edge boundary in `H`. -/
theorem exists_cut_of_largestCompSize_le {V : Type*} [Fintype V] (H : SimpleGraph V) {t : ℝ}
    (hmax : (largestCompSize H : ℝ) ≤ (Fintype.card V : ℝ) - t)
    (ht : t ≤ (Fintype.card V : ℝ) / 3) :
    ∃ X : Finset V, t ≤ (X.card : ℝ) ∧ (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
      H.edgeBoundarySet (X : Set V) = ∅ := by
  obtain ⟨X, hXle, hXbd, hstep⟩ := exists_max_half_cut_and_compl H
  by_cases hXt : t ≤ (X.card : ℝ)
  · exact ⟨X, hXt, hXle, hXbd⟩
  · push Not at hXt
    have hXlt : X.card < Fintype.card V := by
      have : (X.card : ℝ) < (Fintype.card V : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨Y, hYlo, hYhi, hYbd⟩ := hstep hXlt (by linarith)
    exact ⟨Y, by linarith, hYhi, hYbd⟩

/-- Claim 1 (`CLAIM:LARGE-COMP`, strict version): if the largest connected component of a finite
graph `H` has strictly fewer than `|V| - t` vertices with `t < |V| / 3`, then there exists a
vertex subset `X` with `t < |X| ≤ |V| / 2` and empty edge boundary in `H`. -/
theorem exists_cut_of_largestCompSize_lt {V : Type*} [Fintype V] (H : SimpleGraph V) {t : ℝ}
    (hmax : (largestCompSize H : ℝ) < (Fintype.card V : ℝ) - t)
    (ht : t < (Fintype.card V : ℝ) / 3) :
    ∃ X : Finset V, t < (X.card : ℝ) ∧ (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2 ∧
      H.edgeBoundarySet (X : Set V) = ∅ := by
  obtain ⟨X, hXle, hXbd, hstep⟩ := exists_max_half_cut_and_compl H
  by_cases hXt : t < (X.card : ℝ)
  · exact ⟨X, hXt, hXle, hXbd⟩
  · push Not at hXt
    have hXlt : X.card < Fintype.card V := by
      have : (X.card : ℝ) < (Fintype.card V : ℝ) := by linarith
      exact_mod_cast this
    obtain ⟨Y, hYlo, hYhi, hYbd⟩ := hstep hXlt (by linarith)
    exact ⟨Y, by linarith, hYhi, hYbd⟩

end ClaimLargeComp

/-! ### Lemma 3.3: large connected component under edge-expansion -/

section LemmaExpand

/-- Exponential base $\rho = (e(1 - \beta)^a / q)^q$ appearing in Lemma 3.3 (`LEM:EXPAND`). -/
noncomputable def expandRho (a q : ℝ) (β : unitInterval) : ℝ :=
  ((Real.exp 1 * (1 - (β : ℝ)) ^ a) / q) ^ q

/-- Definitional expansion of `expandRho`. -/
theorem expandRho_def (a q : ℝ) (β : unitInterval) :
    expandRho a q β = ((Real.exp 1 * (1 - (β : ℝ)) ^ a) / q) ^ q := by
  rfl

/-- `expandRho` is nonnegative whenever `0 ≤ q`. -/
theorem expandRho_nonneg (a : ℝ) {q : ℝ} (hq : 0 ≤ q) (β : unitInterval) :
    0 ≤ expandRho a q β := by
  rw [expandRho_def]
  have h1 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
  have hbase : 0 ≤ (Real.exp 1 * (1 - (β : ℝ)) ^ a) / q :=
    div_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg h1 a)) hq
  exact Real.rpow_nonneg hbase q

/-- `expandRho a q β < 1` whenever `0 < q` and `e (1 - β)^a < q`. -/
theorem expandRho_lt_one_of_gt {a q : ℝ} {β : unitInterval} (hq : 0 < q)
    (hlt : Real.exp 1 * (1 - (β : ℝ)) ^ a < q) :
    expandRho a q β < 1 := by
  rw [expandRho_def]
  have h1 : 0 ≤ 1 - (β : ℝ) := sub_nonneg.mpr β.2.2
  have hbase0 : 0 ≤ (Real.exp 1 * (1 - (β : ℝ)) ^ a) / q :=
    div_nonneg (mul_nonneg (Real.exp_pos 1).le (Real.rpow_nonneg h1 a)) hq.le
  have hbase1 : (Real.exp 1 * (1 - (β : ℝ)) ^ a) / q < 1 := (div_lt_one hq).mpr hlt
  exact Real.rpow_lt_one hbase0 hbase1 hq

/-- Under bond percolation at parameter `β` on a finite graph `G`, the event that a vertex subset
`X` has no open boundary edges has probability `(1 - β) ^ |∂_E^G X|`. -/
theorem bondMeasure_real_edgeBoundarySet_empty {V : Type*} [Finite V] (G : SimpleGraph V)
    (β : unitInterval) (X : Finset V) :
    (G.bondMeasure β).real
        {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅} =
      (1 - (β : ℝ)) ^ (G.edgeBoundarySet (X : Set V)).ncard := by
  classical
  let _ := Fintype.ofFinite V
  let E : Finset G.edgeSet :=
    Finset.univ.filter fun e : G.edgeSet ↦ (e : Sym2 V) ∈ G.edgeBoundarySet (X : Set V)
  have hset : {ω : G.edgeSet → Bool | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅} =
      Set.univ.pi fun e : G.edgeSet ↦ if e ∈ E then ({false} : Set Bool) else Set.univ := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_const, E, Finset.mem_filter]
    constructor
    · intro hempty e
      split_ifs with he
      · simp only [Set.mem_singleton_iff]
        cases hω : ω e with
        | false => rfl
        | true =>
          exfalso
          have hcross : (e : Sym2 V).Crosses (X : Set V) :=
            ((G.mem_edgeBoundarySet (X : Set V) e).mp he.2).2
          have hmem : (e : Sym2 V) ∈ (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) := by
            rw [SimpleGraph.mem_edgeBoundarySet, G.bondOpenGraph_edgeSet]
            exact ⟨⟨e.2, hω⟩, hcross⟩
          rw [hempty] at hmem
          exact hmem
      · trivial
    · intro hpi
      ext e
      simp only [Set.mem_empty_iff_false, iff_false, SimpleGraph.mem_edgeBoundarySet,
        G.bondOpenGraph_edgeSet]
      rintro ⟨⟨he, hω⟩, hcross⟩
      have hbd : e ∈ G.edgeBoundarySet (X : Set V) :=
        (G.mem_edgeBoundarySet (X : Set V) e).mpr ⟨he, hcross⟩
      have hfalse := hpi ⟨e, he⟩
      simp only [Finset.mem_univ, hbd, and_self, ↓reduceIte, Set.mem_singleton_iff] at hfalse
      exact Bool.noConfusion (hfalse.symm.trans hω)
  have hcard : E.card = (G.edgeBoundarySet (X : Set V)).ncard := by
    rw [← Set.ncard_coe_finset E]
    refine Set.ncard_congr (fun e _ ↦ (e : Sym2 V))
      (fun e he ↦ (Finset.mem_filter.mp he).2)
      (fun _ _ _ _ h ↦ Subtype.ext h)
      (fun e he ↦ ⟨⟨e, ((G.mem_edgeBoundarySet (X : Set V) e).mp he).1⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, he⟩, rfl⟩)
  rw [hset, G.bondMeasure_def, bernoulliHomMeasure_def, bernoulliProdMeasure_eq_pi,
    measureReal_def, Measure.pi_pi]
  have hprod : (∏ e : G.edgeSet,
      bernoulliMeasure true false β (if e ∈ E then ({false} : Set Bool) else Set.univ)).toReal =
      ∏ e : G.edgeSet, if e ∈ E then (1 - (β : ℝ)) else 1 := by
    rw [ENNReal.toReal_prod]
    refine Finset.prod_congr rfl fun e _ ↦ ?_
    split_ifs with he
    · have hsingle : (bernoulliMeasure true false β ({false} : Set Bool)).toReal =
          1 - (β : ℝ) := by
        rw [← map_eval_bernoulliProdMeasure (fun _ : G.edgeSet ↦ β) e,
          Measure.map_apply (measurable_pi_apply e) (measurableSet_singleton false)]
        change ((bernoulliProdMeasure fun _ : G.edgeSet ↦ β) {ω | ω e = false}).toReal =
          1 - (β : ℝ)
        simpa only [measureReal_def] using
          bernoulliProdMeasure_real_eval_false (fun _ : G.edgeSet ↦ β) e
      exact hsingle
    · simp
  rw [hprod, Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const,
    Finset.filter_mem_eq_inter, Finset.univ_inter, hcard]

private lemma sum_choose_mul_pow_le_rpow {z q : ℝ} (hz : 0 < z) (hq0 : 0 < q) (hq1 : q < 1)
    (hzq : z / (1 + z) < q) (n : ℕ) :
    ∑ k ∈ (Finset.range (n + 1)).filter (fun k : ℕ ↦ q * (n : ℝ) ≤ (k : ℝ)),
        (n.choose k : ℝ) * z ^ k ≤
      (((Real.exp 1 * z) / q) ^ q) ^ n := by
  have h1mq_pos : 0 < 1 - q := sub_pos.mpr hq1
  have h1pz_pos : 0 < 1 + z := by linarith
  have hz1mq_lt : z * (1 - q) < q := by
    have hmul : z < q * (1 + z) := (div_lt_iff₀ h1pz_pos).mp hzq
    linarith
  let u : ℝ := q / (z * (1 - q))
  have hu_gt : 1 < u := (one_lt_div (mul_pos hz h1mq_pos)).mpr hz1mq_lt
  have hu_pos : 0 < u := zero_lt_one.trans hu_gt
  let S : Finset ℕ := (Finset.range (n + 1)).filter (fun k : ℕ ↦ q * (n : ℝ) ≤ (k : ℝ))
  have hterm : ∀ k ∈ S,
      (n.choose k : ℝ) * z ^ k ≤
        u ^ (-(q * (n : ℝ))) * ((n.choose k : ℝ) * (u * z) ^ k) := by
    intro k hk
    have hkn : q * (n : ℝ) ≤ (k : ℝ) := (Finset.mem_filter.mp hk).2
    have hpow : u ^ (q * (n : ℝ)) ≤ u ^ k := by
      rw [← Real.rpow_natCast u k]
      exact Real.rpow_le_rpow_of_exponent_le hu_gt.le hkn
    have h1le : 1 ≤ u ^ (-(q * (n : ℝ))) * u ^ k := by
      rw [Real.rpow_neg hu_pos.le, inv_mul_eq_div, one_le_div (Real.rpow_pos_of_pos hu_pos _)]
      exact hpow
    have hnn : 0 ≤ (n.choose k : ℝ) * z ^ k := by positivity
    calc
      (n.choose k : ℝ) * z ^ k
          = (n.choose k : ℝ) * z ^ k * 1 := (mul_one _).symm
      _ ≤ (n.choose k : ℝ) * z ^ k * (u ^ (-(q * (n : ℝ))) * u ^ k) :=
        mul_le_mul_of_nonneg_left h1le hnn
      _ = u ^ (-(q * (n : ℝ))) * ((n.choose k : ℝ) * (u * z) ^ k) := by
        rw [mul_pow]
        ring
  have hsum_le : ∑ k ∈ S, (n.choose k : ℝ) * z ^ k ≤
      u ^ (-(q * (n : ℝ))) * (u * z + 1) ^ n := by
    calc
      ∑ k ∈ S, (n.choose k : ℝ) * z ^ k
          ≤ ∑ k ∈ S, u ^ (-(q * (n : ℝ))) * ((n.choose k : ℝ) * (u * z) ^ k) :=
        Finset.sum_le_sum hterm
      _ = u ^ (-(q * (n : ℝ))) * ∑ k ∈ S, (n.choose k : ℝ) * (u * z) ^ k :=
        (Finset.mul_sum S _ _).symm
      _ ≤ u ^ (-(q * (n : ℝ))) *
            ∑ k ∈ Finset.range (n + 1), (n.choose k : ℝ) * (u * z) ^ k := by
        refine mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun k _ _ ↦ by
            positivity)
          (Real.rpow_nonneg hu_pos.le _)
      _ = u ^ (-(q * (n : ℝ))) * (u * z + 1) ^ n := by
        congr 1
        rw [add_pow]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        rw [one_pow, mul_one, mul_comm]
  have huz1 : u * z + 1 = (1 - q)⁻¹ := by
    dsimp [u]
    field_simp [hz.ne', h1mq_pos.ne']
    ring
  have hfactor : u ^ (-(q * (n : ℝ))) * (u * z + 1) ^ n = (u ^ (-q) * (1 - q)⁻¹) ^ n := by
    rw [huz1, mul_pow, ← Real.rpow_natCast (u ^ (-q)) n, ← Real.rpow_mul hu_pos.le, neg_mul]
  have hbase_eq : u ^ (-q) * (1 - q)⁻¹ = (z / q) ^ q * ((1 - q)⁻¹) ^ (1 - q) := by
    have hu_inv : u ^ (-q) = ((z / q) * (1 - q)) ^ q := by
      rw [Real.rpow_neg hu_pos.le, ← Real.inv_rpow hu_pos.le]
      congr 1
      dsimp [u]
      field_simp [hz.ne', hq0.ne', h1mq_pos.ne']
    rw [hu_inv, Real.mul_rpow (div_nonneg hz.le hq0.le) h1mq_pos.le, mul_assoc]
    congr 1
    have h1mq_rpow : ((1 - q)⁻¹) ^ (1 - q) = (1 - q) ^ q * (1 - q)⁻¹ := by
      rw [Real.inv_rpow h1mq_pos.le, ← Real.rpow_neg h1mq_pos.le, neg_sub,
        Real.rpow_sub h1mq_pos, Real.rpow_one, div_eq_mul_inv]
    exact h1mq_rpow.symm
  have hexp_bound : ((1 - q)⁻¹) ^ (1 - q) ≤ (Real.exp 1) ^ q := by
    have hle1 : (1 - q)⁻¹ ≤ Real.exp (q / (1 - q)) := by
      have heq : (1 - q)⁻¹ = q / (1 - q) + 1 := by
        field_simp [h1mq_pos.ne']
        ring
      rw [heq]
      exact Real.add_one_le_exp (q / (1 - q))
    calc
      ((1 - q)⁻¹) ^ (1 - q)
          ≤ (Real.exp (q / (1 - q))) ^ (1 - q) :=
        Real.rpow_le_rpow (inv_nonneg.mpr h1mq_pos.le) hle1 h1mq_pos.le
      _ = Real.exp ((q / (1 - q)) * (1 - q)) := (Real.exp_mul _ _).symm
      _ = Real.exp q := by rw [div_mul_cancel₀ q h1mq_pos.ne']
      _ = (Real.exp 1) ^ q := (Real.exp_one_rpow q).symm
  have hbase_le : u ^ (-q) * (1 - q)⁻¹ ≤ ((Real.exp 1 * z) / q) ^ q := by
    rw [hbase_eq]
    calc
      (z / q) ^ q * ((1 - q)⁻¹) ^ (1 - q)
          ≤ (z / q) ^ q * (Real.exp 1) ^ q :=
        mul_le_mul_of_nonneg_left hexp_bound (Real.rpow_nonneg (div_nonneg hz.le hq0.le) q)
      _ = ((z / q) * Real.exp 1) ^ q :=
        (Real.mul_rpow (div_nonneg hz.le hq0.le) (Real.exp_pos 1).le).symm
      _ = ((Real.exp 1 * z) / q) ^ q := by congr 1; ring
  calc
    ∑ k ∈ S, (n.choose k : ℝ) * z ^ k
        ≤ u ^ (-(q * (n : ℝ))) * (u * z + 1) ^ n := hsum_le
    _ = (u ^ (-q) * (1 - q)⁻¹) ^ n := hfactor
    _ ≤ (((Real.exp 1 * z) / q) ^ q) ^ n :=
      pow_le_pow_left₀ (mul_nonneg (Real.rpow_nonneg hu_pos.le _) (inv_nonneg.mpr h1mq_pos.le))
        hbase_le n

private lemma bondMeasure_real_exists_cut_le_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a q : ℝ} (hq0 : 0 < q) (hq1 : q < 1) (β : unitInterval) (hβ1 : (β : ℝ) < 1)
    (𝒮 : Finset (Finset V))
    (h𝒮_lo : ∀ X ∈ 𝒮, q * (Fintype.card V : ℝ) ≤ (X.card : ℝ))
    (h𝒮_exp : ∀ X ∈ 𝒮, a * (X.card : ℝ) ≤ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ)) :
    (G.bondMeasure β).real
        (⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅}) ≤
      (expandRho a q β) ^ Fintype.card V := by
  classical
  let n : ℕ := Fintype.card V
  let z : ℝ := (1 - (β : ℝ)) ^ a
  have h1mb_pos : 0 < 1 - (β : ℝ) := sub_pos.mpr hβ1
  have h1mb_le : 1 - (β : ℝ) ≤ 1 := sub_le_self 1 β.2.1
  have hz_pos : 0 < z := Real.rpow_pos_of_pos h1mb_pos a
  by_cases hzq : z / (1 + z) < q
  · have hunion : (G.bondMeasure β).real
        (⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅}) ≤
        ∑ X ∈ 𝒮, (G.bondMeasure β).real
          {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅} :=
      measureReal_biUnion_finset_le 𝒮 _
    have hterm_le : ∀ X ∈ 𝒮,
        (G.bondMeasure β).real {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅} ≤
          z ^ X.card := by
      intro X hX
      rw [bondMeasure_real_edgeBoundarySet_empty G β X,
        ← Real.rpow_natCast (1 - (β : ℝ)) (G.edgeBoundarySet (X : Set V)).ncard]
      calc
        (1 - (β : ℝ)) ^ ((G.edgeBoundarySet (X : Set V)).ncard : ℝ)
            ≤ (1 - (β : ℝ)) ^ (a * (X.card : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_ge h1mb_pos h1mb_le (h𝒮_exp X hX)
        _ = ((1 - (β : ℝ)) ^ a) ^ (X.card : ℝ) := Real.rpow_mul h1mb_pos.le a _
        _ = z ^ X.card := Real.rpow_natCast z X.card
    let K : Finset ℕ := (Finset.range (n + 1)).filter (fun k : ℕ ↦ q * (n : ℝ) ≤ (k : ℝ))
    have hsub : 𝒮 ⊆ K.biUnion fun k ↦ (Finset.univ : Finset V).powersetCard k := by
      intro X hX
      rw [Finset.mem_biUnion]
      refine ⟨X.card, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr
        (Nat.lt_succ_of_le (Finset.card_le_univ X)), h𝒮_lo X hX⟩,
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ X, rfl⟩⟩
    have hdisj : Set.PairwiseDisjoint (K : Set ℕ)
        fun k ↦ (Finset.univ : Finset V).powersetCard k := by
      intro k₁ _ k₂ _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro X h₁ h₂
      exact hne ((Finset.mem_powersetCard.mp h₁).2.symm.trans (Finset.mem_powersetCard.mp h₂).2)
    have hsum_group : ∑ X ∈ 𝒮, z ^ X.card ≤ ∑ k ∈ K, (n.choose k : ℝ) * z ^ k := by
      calc
        ∑ X ∈ 𝒮, z ^ X.card
            ≤ ∑ X ∈ K.biUnion (fun k ↦ (Finset.univ : Finset V).powersetCard k), z ^ X.card :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ pow_nonneg hz_pos.le _
        _ = ∑ k ∈ K, ∑ X ∈ (Finset.univ : Finset V).powersetCard k, z ^ X.card :=
          Finset.sum_biUnion hdisj
        _ = ∑ k ∈ K, (n.choose k : ℝ) * z ^ k := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          have hconst : ∑ X ∈ (Finset.univ : Finset V).powersetCard k, z ^ X.card =
              ∑ _X ∈ (Finset.univ : Finset V).powersetCard k, z ^ k :=
            Finset.sum_congr rfl fun X hX ↦ by rw [(Finset.mem_powersetCard.mp hX).2]
          rw [hconst, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, nsmul_eq_mul]
    calc
      (G.bondMeasure β).real
          (⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅})
          ≤ ∑ X ∈ 𝒮, (G.bondMeasure β).real
              {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅} := hunion
      _ ≤ ∑ X ∈ 𝒮, z ^ X.card := Finset.sum_le_sum hterm_le
      _ ≤ ∑ k ∈ K, (n.choose k : ℝ) * z ^ k := hsum_group
      _ ≤ (((Real.exp 1 * z) / q) ^ q) ^ n := sum_choose_mul_pow_le_rpow hz_pos hq0 hq1 hzq n
      _ = (expandRho a q β) ^ n := rfl
  · push Not at hzq
    have hq_lt_z : q < z := by
      have h1pz : 0 < 1 + z := by linarith
      have hmul : q * (1 + z) ≤ z := (le_div_iff₀ h1pz).mp hzq
      nlinarith
    have hbase_ge : 1 ≤ (Real.exp 1 * z) / q := by
      rw [one_le_div hq0]
      have he : (1 : ℝ) ≤ Real.exp 1 := by
        linarith [Real.add_one_le_exp (1 : ℝ)]
      nlinarith
    have hrho_ge : 1 ≤ expandRho a q β := by
      rw [expandRho_def]
      exact Real.one_le_rpow hbase_ge hq0.le
    calc
      (G.bondMeasure β).real
          (⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅})
          ≤ 1 := measureReal_le_one
      _ ≤ (expandRho a q β) ^ n := one_le_pow₀ hrho_ge

/-- Lemma 3.3 (`LEM:EXPAND`, strict-event version under literal `HasEdgeExpansion`): if `G` has
edge-expansion `(a, q)` with `0 < q < 1 / 3` and `β < 1`, then the probability that the largest
connected component of `G^β` has size strictly less than `(1 - q)|V|` is at most
`(expandRho a q β) ^ |V|`. -/
theorem bondMeasure_real_largestCompSize_lt_le_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a q : ℝ} (hexp : HasEdgeExpansion G a q) (hq0 : 0 < q) (hq3 : q < 1 / 3)
    (β : unitInterval) (hβ1 : (β : ℝ) < 1) :
    (G.bondMeasure β).real
        {ω | (largestCompSize (G.bondOpenGraph ω) : ℝ) < (1 - q) * (Fintype.card V : ℝ)} ≤
      (expandRho a q β) ^ Fintype.card V := by
  classical
  by_cases hn0 : Fintype.card V = 0
  · rw [hn0, pow_zero]
    exact measureReal_le_one
  · have hn_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn0)
    let 𝒮 : Finset (Finset V) :=
      Finset.univ.filter fun X : Finset V ↦
        q * (Fintype.card V : ℝ) < (X.card : ℝ) ∧ (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2
    have hsub :
        {ω | (largestCompSize (G.bondOpenGraph ω) : ℝ) < (1 - q) * (Fintype.card V : ℝ)} ⊆
          ⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅} := by
      intro ω hω
      have hmax : (largestCompSize (G.bondOpenGraph ω) : ℝ) <
          (Fintype.card V : ℝ) - q * (Fintype.card V : ℝ) := by
        simpa [sub_mul] using hω
      have ht : q * (Fintype.card V : ℝ) < (Fintype.card V : ℝ) / 3 := by nlinarith
      obtain ⟨X, hXlo, hXhi, hXbd⟩ :=
        exists_cut_of_largestCompSize_lt (G.bondOpenGraph ω) hmax ht
      exact Set.mem_iUnion₂.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXlo, hXhi⟩, hXbd⟩
    calc
      (G.bondMeasure β).real
          {ω | (largestCompSize (G.bondOpenGraph ω) : ℝ) < (1 - q) * (Fintype.card V : ℝ)}
          ≤ (G.bondMeasure β).real
              (⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅}) :=
        measureReal_mono hsub (measure_ne_top _ _)
      _ ≤ (expandRho a q β) ^ Fintype.card V :=
        bondMeasure_real_exists_cut_le_pow G hq0 (by linarith) β hβ1 𝒮
          (fun X hX ↦ (Finset.mem_filter.mp hX).2.1.le)
          (fun X hX ↦ hexp.2.2.2 X (Finset.mem_filter.mp hX).2.1 (Finset.mem_filter.mp hX).2.2)

/-- Lemma 3.3 (`LEM:EXPAND`, non-strict-event version under `HasNonStrictEdgeExpansion`): if `G`
has non-strict edge-expansion `(a, q)` with `0 < q < 1 / 3` and `β < 1`, then the probability
that the largest connected component of `G^β` has size at most `(1 - q)|V|` is at most
`(expandRho a q β) ^ |V|`. -/
theorem bondMeasure_real_largestCompSize_le_le_pow {V : Type*} [Fintype V] (G : SimpleGraph V)
    {a q : ℝ} (hexp : HasNonStrictEdgeExpansion G a q) (hq0 : 0 < q) (hq3 : q < 1 / 3)
    (β : unitInterval) (hβ1 : (β : ℝ) < 1) :
    (G.bondMeasure β).real
        {ω | (largestCompSize (G.bondOpenGraph ω) : ℝ) ≤ (1 - q) * (Fintype.card V : ℝ)} ≤
      (expandRho a q β) ^ Fintype.card V := by
  classical
  let 𝒮 : Finset (Finset V) :=
    Finset.univ.filter fun X : Finset V ↦
      q * (Fintype.card V : ℝ) ≤ (X.card : ℝ) ∧ (X.card : ℝ) ≤ (Fintype.card V : ℝ) / 2
  have hsub :
      {ω | (largestCompSize (G.bondOpenGraph ω) : ℝ) ≤ (1 - q) * (Fintype.card V : ℝ)} ⊆
        ⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅} := by
    intro ω hω
    have hmax : (largestCompSize (G.bondOpenGraph ω) : ℝ) ≤
        (Fintype.card V : ℝ) - q * (Fintype.card V : ℝ) := by
      simpa [sub_mul] using hω
    have ht : q * (Fintype.card V : ℝ) ≤ (Fintype.card V : ℝ) / 3 := by
      have hn : (0 : ℝ) ≤ (Fintype.card V : ℝ) := Nat.cast_nonneg _
      nlinarith
    obtain ⟨X, hXlo, hXhi, hXbd⟩ :=
      exists_cut_of_largestCompSize_le (G.bondOpenGraph ω) hmax ht
    exact Set.mem_iUnion₂.mpr ⟨X, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hXlo, hXhi⟩, hXbd⟩
  calc
    (G.bondMeasure β).real
        {ω | (largestCompSize (G.bondOpenGraph ω) : ℝ) ≤ (1 - q) * (Fintype.card V : ℝ)}
        ≤ (G.bondMeasure β).real
            (⋃ X ∈ 𝒮, {ω | (G.bondOpenGraph ω).edgeBoundarySet (X : Set V) = ∅}) :=
      measureReal_mono hsub (measure_ne_top _ _)
    _ ≤ (expandRho a q β) ^ Fintype.card V :=
      bondMeasure_real_exists_cut_le_pow G hq0 (by linarith) β hβ1 𝒮
        (fun X hX ↦ (Finset.mem_filter.mp hX).2.1)
        (fun X hX ↦ hexp.2.2.2 X (Finset.mem_filter.mp hX).2.1 (Finset.mem_filter.mp hX).2.2)

private def iso3Clique9 : SimpleGraph (Fin 12) where
  Adj u v := u ≠ v ∧ 3 ≤ u.val ∧ 3 ≤ v.val
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, h.2.2, h.2.1⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

private lemma iso3Clique9_edgeBoundarySet_ncard (X : Finset (Fin 12)) :
    (iso3Clique9.edgeBoundarySet (X : Set (Fin 12))).ncard =
      (X.filter fun v : Fin 12 ↦ 3 ≤ v.val).card *
        (9 - (X.filter fun v : Fin 12 ↦ 3 ≤ v.val).card) := by
  classical
  rw [← interedgesCount_compl_eq_ncard_edgeBoundarySet iso3Clique9 X,
    interedgesCount_eq_card_interedges iso3Clique9]
  let A : Finset (Fin 12) := X.filter fun v : Fin 12 ↦ 3 ≤ v.val
  let B : Finset (Fin 12) := Xᶜ.filter fun v : Fin 12 ↦ 3 ≤ v.val
  have hinter : iso3Clique9.interedges X Xᶜ = A ×ˢ B := by
    ext ⟨u, v⟩
    rw [SimpleGraph.mk_mem_interedges_iff]
    simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_compl, A, B, iso3Clique9]
    constructor
    · rintro ⟨hu, hv, _, hu3, hv3⟩
      exact ⟨⟨hu, hu3⟩, ⟨hv, hv3⟩⟩
    · rintro ⟨⟨hu, hu3⟩, ⟨hv, hv3⟩⟩
      exact ⟨hu, hv, fun heq ↦ hv (heq ▸ hu), hu3, hv3⟩
  have hB : B.card = 9 - A.card := by
    have hdisj : Disjoint A B := by
      rw [Finset.disjoint_left]
      intro v hvA hvB
      exact (Finset.mem_compl.mp (Finset.mem_filter.mp hvB).1) (Finset.mem_filter.mp hvA).1
    have hunion : A ∪ B = (Finset.univ : Finset (Fin 12)).filter fun v : Fin 12 ↦ 3 ≤ v.val := by
      ext v
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ, true_and,
        A, B]
      tauto
    have h9 : ((Finset.univ : Finset (Fin 12)).filter fun v : Fin 12 ↦ 3 ≤ v.val).card = 9 := by
      decide
    have hsum : A.card + B.card = 9 := by
      rw [← Finset.card_union_of_disjoint hdisj, hunion, h9]
    omega
  rw [hinter, Finset.card_product, hB]

private lemma largestCompSize_iso3Clique9_le : largestCompSize iso3Clique9 ≤ 9 := by
  rw [largestCompSize_def]
  refine Finset.sup_le fun v _ ↦ ?_
  by_cases hv : 3 ≤ v.val
  · have hsub : (iso3Clique9.connectedComponentMk v).supp ⊆ {u : Fin 12 | 3 ≤ u.val} := by
      intro u hu
      rw [ConnectedComponent.mem_supp_iff] at hu
      obtain ⟨p⟩ := ConnectedComponent.exact hu
      cases p with
      | nil => exact hv
      | cons hadj _ => exact hadj.2.1
    have hcard : ({u : Fin 12 | 3 ≤ u.val} : Set (Fin 12)).ncard = 9 := by
      have heq : ({u : Fin 12 | 3 ≤ u.val} : Set (Fin 12)) =
          ↑((Finset.univ : Finset (Fin 12)).filter fun u : Fin 12 ↦ 3 ≤ u.val) := by
        ext u
        simp
      rw [heq, Set.ncard_coe_finset]
      decide
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans_eq hcard
  · have hsub : (iso3Clique9.connectedComponentMk v).supp ⊆ {v} := by
      intro u hu
      rw [ConnectedComponent.mem_supp_iff] at hu
      obtain ⟨p⟩ := (ConnectedComponent.exact hu).symm
      cases p with
      | nil => exact Set.mem_singleton v
      | cons hadj _ => exact False.elim (hv hadj.2.1)
    exact (Set.ncard_le_ncard hsub (Set.toFinite _)).trans (by simp)

/-- Concrete 12-vertex counterexample showing that literal strict edge-expansion `(a, q)` with
`a > 1` and `q < 1 / 3` does not imply the non-strict bound
`ℙ(|H| ≤ (1 - q)|V|) ≤ (expandRho a q β)^|V|`: on $\overline{K}_3 \sqcup K_9$ with $a = 2$,
$q = 1/4$, and $\beta = 3/4$, `HasEdgeExpansion` holds while the event has probability
$1 > \rho^{12}$. -/
theorem not_expand_le_of_strictEdgeExpansion :
    ∃ (G : SimpleGraph (Fin 12)) (a q : ℝ) (β : unitInterval),
      1 < a ∧ 0 < q ∧ q < 1 / 3 ∧ (β : ℝ) ∈ Set.Ioo 0 1 ∧
      HasEdgeExpansion G a q ∧
      (expandRho a q β) ^ Fintype.card (Fin 12) <
        (G.bondMeasure β).real
          {ω | (largestCompSize (G.bondOpenGraph ω) : ℝ) ≤
            (1 - q) * (Fintype.card (Fin 12) : ℝ)} := by
  let β : unitInterval := ⟨3 / 4, by norm_num, by norm_num⟩
  refine ⟨iso3Clique9, 2, 1 / 4, β, by norm_num, by norm_num, by norm_num,
    ⟨by norm_num [β], by norm_num [β]⟩, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, fun X hlo hhi ↦ ?_⟩
    have hcard_gt : 3 < X.card := by
      have : (3 : ℝ) < (X.card : ℝ) := by
        simp only [Fintype.card_fin] at hlo
        linarith
      exact_mod_cast this
    have hcard_le : X.card ≤ 6 := by
      have : (X.card : ℝ) ≤ 6 := by
        simp only [Fintype.card_fin] at hhi
        linarith
      exact_mod_cast this
    let A := X.filter fun v : Fin 12 ↦ 3 ≤ v.val
    let R := X.filter fun v : Fin 12 ↦ ¬(3 ≤ v.val)
    have hsplit : A.card + R.card = X.card := by
      have hdisj : Disjoint A R := by
        rw [Finset.disjoint_left]
        intro v hvA hvR
        exact (Finset.mem_filter.mp hvR).2 (Finset.mem_filter.mp hvA).2
      have hunion : A ∪ R = X := by
        ext v
        simp only [Finset.mem_union, Finset.mem_filter, A, R]
        tauto
      rw [← Finset.card_union_of_disjoint hdisj, hunion]
    have hRle : R.card ≤ 3 := by
      have hsub : R ⊆ (Finset.univ : Finset (Fin 12)).filter fun v : Fin 12 ↦ ¬(3 ≤ v.val) :=
        Finset.filter_subset_filter _ (Finset.subset_univ X)
      have h3 : ((Finset.univ : Finset (Fin 12)).filter fun v : Fin 12 ↦ ¬(3 ≤ v.val)).card = 3 :=
        by decide
      exact (Finset.card_le_card hsub).trans_eq h3
    have hnat : 2 * X.card ≤ A.card * (9 - A.card) := by
      have hAlo : X.card - 3 ≤ A.card := by omega
      have hAhi : A.card ≤ X.card := by omega
      interval_cases hXc : X.card <;> interval_cases hAc : A.card <;> omega
    rw [iso3Clique9_edgeBoundarySet_ncard X]
    exact_mod_cast hnat
  · have huniv :
        {ω : iso3Clique9.edgeSet → Bool |
          (largestCompSize (iso3Clique9.bondOpenGraph ω) : ℝ) ≤
            (1 - 1 / 4) * (Fintype.card (Fin 12) : ℝ)} = Set.univ := by
      ext ω
      simp only [Set.mem_ofPred_eq, Set.mem_univ, iff_true, Fintype.card_fin]
      have hle : largestCompSize (iso3Clique9.bondOpenGraph ω) ≤ 9 :=
        (largestCompSize_mono (iso3Clique9.bondOpenGraph_le ω)).trans largestCompSize_iso3Clique9_le
      have hle' : (largestCompSize (iso3Clique9.bondOpenGraph ω) : ℝ) ≤ 9 := by exact_mod_cast hle
      linarith
    rw [huniv, measureReal_def, measure_univ, ENNReal.toReal_one]
    have hrho_lt : expandRho 2 (1 / 4) β < 1 := by
      refine expandRho_lt_one_of_gt (by norm_num) ?_
      have he : Real.exp 1 < 3 := by linarith [Real.exp_one_lt_d9]
      have hβval : (1 - (β : ℝ)) ^ (2 : ℝ) = 1 / 16 := by
        change (1 - (3 / 4 : ℝ)) ^ (2 : ℝ) = 1 / 16
        rw [show (2 : ℝ) = ((2 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        norm_num
      rw [hβval]
      linarith
    exact pow_lt_one₀ (expandRho_nonneg 2 (by norm_num) β) hrho_lt (by norm_num)

end LemmaExpand

/-! ### Claim 2: average degree lower bound from edge-expansion -/

section ClaimDegrees

/-- Claim 2 (`c:degrees`): if a finite graph `H` on `N ≥ 2` vertices has edge-expansion `(a, q)`
with `q * N < ⌊N / 2⌋`, then its average degree is at least `2 * a * (N - 1) / (N + 1)`. -/
theorem avgDeg_ge_of_hasEdgeExpansion {V : Type*} [Fintype V] (H : SimpleGraph V) {a q : ℝ}
    (hexp : HasEdgeExpansion H a q) (hN : 2 ≤ Fintype.card V)
    (hqm : q * (Fintype.card V : ℝ) < ((Fintype.card V / 2 : ℕ) : ℝ)) :
    avgDeg H Finset.univ ≥
      2 * a * ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) + 1) := by
  classical
  let N : ℕ := Fintype.card V
  let m : ℕ := N / 2
  have hm_pos : 1 ≤ m := by omega
  have hm_le : m ≤ N := Nat.div_le_self N 2
  have hm_cast_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hNm1_pos : (0 : ℝ) < (N : ℝ) - 1 := by
    have : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
    linarith
  have hNp1_pos : (0 : ℝ) < (N : ℝ) + 1 := by linarith
  have hN_pos : (0 : ℝ) < (N : ℝ) := by linarith
  have hNm_pos : (0 : ℝ) < (N : ℝ) - (m : ℝ) := by
    have : m < N := by omega
    have : (m : ℝ) < (N : ℝ) := by exact_mod_cast this
    linarith
  have h2Nm : 2 * ((N : ℝ) - (m : ℝ)) ≤ (N : ℝ) + 1 := by
    have : N ≤ 2 * m + 1 := by omega
    have : (N : ℝ) ≤ 2 * (m : ℝ) + 1 := by exact_mod_cast this
    linarith
  have hexpect :
      ∫ S, ((H.edgeBoundarySet (S : Set V)).ncard : ℝ)
        ∂uniSubsetMeasure (Finset.univ : Finset V) m =
      (m : ℝ) * (((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) * avgDeg H Finset.univ := by
    have hL : 2 ≤ (Finset.univ : Finset V).card := by simpa only [Finset.card_univ] using hN
    have hk : m ≤ (Finset.univ : Finset V).card := by simpa only [Finset.card_univ] using hm_le
    rw [integral_ncard_edgeBoundarySet_uniSubsetMeasure H hL hk, Finset.card_univ,
      interedgesCount_univ_eq_card_mul_avgDeg H Finset.univ, Finset.card_univ,
      mul_div_cancel_left₀ _ hN_pos.ne']
    change (m : ℝ) * (avgDeg H Finset.univ - ((m : ℝ) - 1) / ((N : ℝ) - 1) * avgDeg H Finset.univ) =
      (m : ℝ) * (((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) * avgDeg H Finset.univ
    field_simp [hNm1_pos.ne']
    ring
  have hlower :
      a * (m : ℝ) ≤
        ∫ S, ((H.edgeBoundarySet (S : Set V)).ncard : ℝ)
          ∂uniSubsetMeasure (Finset.univ : Finset V) m := by
    rw [integral_uniSubsetMeasure]
    have hcard_pos : (0 : ℝ) < (((Finset.univ : Finset V).powersetCard m).card : ℝ) := by
      rw [Finset.card_powersetCard, Finset.card_univ]
      exact Nat.cast_pos.mpr (Nat.choose_pos hm_le)
    rw [le_div_iff₀ hcard_pos]
    calc
      a * (m : ℝ) * (((Finset.univ : Finset V).powersetCard m).card : ℝ)
          = ∑ _S ∈ (Finset.univ : Finset V).powersetCard m, a * (m : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ ∑ S ∈ (Finset.univ : Finset V).powersetCard m,
            ((H.edgeBoundarySet (S : Set V)).ncard : ℝ) := by
        refine Finset.sum_le_sum fun S hS ↦ ?_
        have hScard : S.card = m := (Finset.mem_powersetCard.mp hS).2
        have hSlo : q * (N : ℝ) < (S.card : ℝ) := by simpa only [hScard] using hqm
        have hShi : (S.card : ℝ) ≤ (N : ℝ) / 2 := by
          rw [hScard]
          have : 2 * m ≤ N := Nat.mul_div_le N 2
          have : (2 : ℝ) * (m : ℝ) ≤ (N : ℝ) := by exact_mod_cast this
          linarith
        simpa only [hScard] using hexp.2.2.2 S hSlo hShi
  rw [hexpect] at hlower
  have ha_le : a ≤ (((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) * avgDeg H Finset.univ := by
    have hmul : (m : ℝ) * a ≤
        (m : ℝ) * ((((N : ℝ) - (m : ℝ)) / ((N : ℝ) - 1)) * avgDeg H Finset.univ) := by
      linarith
    exact le_of_mul_le_mul_left hmul hm_cast_pos
  have hstep : a * ((N : ℝ) - 1) ≤ ((N : ℝ) - (m : ℝ)) * avgDeg H Finset.univ := by
    rwa [div_mul_eq_mul_div, le_div_iff₀ hNm1_pos] at ha_le
  rw [ge_iff_le, div_le_iff₀ hNp1_pos]
  have hdeg_nn : 0 ≤ avgDeg H Finset.univ := avgDeg_nonneg H Finset.univ
  nlinarith

/-- Even-order corollary of Claim 2 (`c:degrees`): when `N = Fintype.card V` is even and
`2 ≤ N`, the condition `q < 1 / 2` from `HasEdgeExpansion H a q` already guarantees
`q * N < N / 2`. -/
theorem avgDeg_ge_of_hasEdgeExpansion_even {V : Type*} [Fintype V] (H : SimpleGraph V) {a q : ℝ}
    (hexp : HasEdgeExpansion H a q) (hN : 2 ≤ Fintype.card V)
    (heven : Even (Fintype.card V)) :
    avgDeg H Finset.univ ≥
      2 * a * ((Fintype.card V : ℝ) - 1) / ((Fintype.card V : ℝ) + 1) := by
  refine avgDeg_ge_of_hasEdgeExpansion H hexp hN ?_
  obtain ⟨m, hm⟩ := heven
  have hdiv : Fintype.card V / 2 = m := by omega
  have hNpos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (by omega)
  have hhalf : ((Fintype.card V / 2 : ℕ) : ℝ) = (Fintype.card V : ℝ) / 2 := by
    rw [hdiv, hm]
    push_cast
    ring
  rw [hhalf]
  have hq : q < 1 / 2 := hexp.2.2.1
  nlinarith

/-- Concrete 3-vertex counterexample showing that Claim 2 (`c:degrees`) requires `q * N < ⌊N / 2⌋`
for odd `N`: the empty graph on `Fin 3` satisfies `HasEdgeExpansion ⊥ 1 (2 / 5)` with `1 ≤ 1` and
`0 < 2 / 5 < 1 / 2`, yet has average degree `0 < 2 * 1 * (3 - 1) / (3 + 1) = 1`. -/
theorem not_avgDeg_ge_of_hasEdgeExpansion_small_odd :
    ∃ (H : SimpleGraph (Fin 3)) (a q : ℝ),
      1 ≤ a ∧ 0 < q ∧ q < 1 / 2 ∧
      HasEdgeExpansion H a q ∧
      avgDeg H Finset.univ <
        2 * a * ((Fintype.card (Fin 3) : ℝ) - 1) / ((Fintype.card (Fin 3) : ℝ) + 1) := by
  refine ⟨⊥, 1, 2 / 5, le_rfl, by norm_num, by norm_num, ?_, ?_⟩
  · refine ⟨by norm_num, by norm_num, by norm_num, fun X hlo hhi ↦ ?_⟩
    simp only [Fintype.card_fin] at hlo hhi
    have hgt : 1 < X.card := by
      have : (1 : ℝ) < (X.card : ℝ) := by linarith
      exact_mod_cast this
    have hle : X.card ≤ 1 := by
      have : (X.card : ℝ) < 2 := by linarith
      have : X.card < 2 := by exact_mod_cast this
      omega
    omega
  · have hdeg : avgDeg (⊥ : SimpleGraph (Fin 3)) Finset.univ = 0 := by
      rw [avgDeg_def]
      simp
    rw [hdeg]
    norm_num

end ClaimDegrees

end Papers.arxiv_2304_11971
