module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Deepak Sehrawat, Anil Kumar, and Sweta Ahlawat,
"On the rna number of powers of cycles", arXiv:2309.08514 (v1), https://arxiv.org/abs/2309.08514
(Indian J. Discret. Math. Vol. 10, No. 2, (2024) pp. 93-103). Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Combinatorics.SimpleGraph.CyclePower
public import Papers.arxiv_2309_08514.Preliminaries

/-!
# General Bounds on $\sigma^-(C_n^d)$ and the Exact *rna* Number of $C_n^2$

This module formalizes Section 3 (circulant regularity and Mader edge-connectivity of $C_n^d$,
vertex-to-set cut formulas, and general bounds on $\sigma^-(C_n^d)$) and Section 3.1 (the exact
*rna* number of $C_n^2$) of Deepak Sehrawat, Anil Kumar, and Sweta Ahlawat, *"On the rna number of
powers of cycles"* (`arXiv:2309.08514v1`):

1. **Circulant regularity, Mader edge-connectivity, and lower bound**: for $1 \le d$ and
   $2d < n$, $C_n^d$ is connected, vertex-transitive, and $2d$-regular, so Mader's theorem gives
   $\lambda(C_n^d) = 2d$ and hence $2d \le \sigma^-(C_n^d)$.
2. **Canonical half-cycle arc and step-cut evaluation**: defines
   $X = \{u_0, \dots, u_{\lfloor n/2 \rfloor - 1}\}$ as `SimpleGraph.canonicalHalfArc`, evaluates
   its boundary size in each single-jump graph `SimpleGraph.stepGraph n j`
   ($1 \le j < \lfloor n/2 \rfloor$) to $2j$ (as well as for every translated half-cycle arc
   `stepArc 1 a (n / 2)`), and sums over $1 \le j \le d$ to obtain
   $|\partial_{C_n^d}(X)| = d(d + 1)$.
3. **Vertex-to-set cut cardinalities and midpoint-reflection equations**: defines
   `SimpleGraph.vertexCutCard` for $|(v, Y)|$, proves the general vertex-cut formula for
   `canonicalHalfArc n` and its reflection symmetry, and establishes all five piecewise/symmetry
   equations for odd and even $\lfloor n / 2 \rfloor$.
4. **General bounds for $C_n^d$ and exact evaluation $\sigma^-(C_n^2) = 6$**: proves
   $2d \le \sigma^-(C_n^d) \le d(d + 1)$ for $2 \le d < \lfloor n / 2 \rfloor$ and proves
   $\sigma^-(C_n^2) = 6$ for all $n \ge 6$ via step-cycle coset and arc decomposition in both the
   even-$n$ and odd-$n$ regimes, together with concrete witnesses on $C_6^2$ and $C_7^2$.

## Main declarations

* **Edge-connectivity and lower bound on $\sigma^-(C_n^d)$**:
  `SimpleGraph.edgeConnectivity_cycleGraph_graphPower_eq`,
  `SimpleGraph.two_mul_le_rnaNumber_cycleGraph_graphPower`.
* **Canonical half-cycle arc and step-graph cut formulas**:
  `SimpleGraph.canonicalHalfArc`, `SimpleGraph.card_canonicalHalfArc`,
  `SimpleGraph.canonicalHalfArc_eq_stepArc_zero`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_canonicalHalfArc`,
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_stepArc_one_half`,
  `SimpleGraph.card_edgeBoundaryFinset_cycleGraph_graphPower_canonicalHalfArc`.
* **Vertex-to-set cut notation and midpoint-symmetry equations**:
  `SimpleGraph.vertexCutCard`, `SimpleGraph.card_edgeBoundaryFinset_eq_sum_vertexCutCard_compl`,
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl`,
  `SimpleGraph.card_edgeBoundaryFinset_canonicalHalfArc_odd_half`,
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl_mid_odd_half`,
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl_lt_odd_half`,
  `SimpleGraph.card_edgeBoundaryFinset_canonicalHalfArc_even_half`,
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl_lt_even_half`.
* **Main bounds and exact *rna* number of $C_n^2$**:
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_le`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_bounds`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_two`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_six_two`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_seven_two`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2309.08514v1`), Section 3
(`\label{Sec: main results}`, lines 150–269):

* **Section 3, circulant regularity, Mader edge-connectivity, and vertex-cut notation**
  (lines 150–163):
  `SimpleGraph.cycleGraph_graphPower_eq_circulantGraph`,
  `SimpleGraph.degree_circulantGraph_fin`, `SimpleGraph.degree_cycleGraph_graphPower`,
  `SimpleGraph.isVertexTransitive_cycleGraph_graphPower`,
  `SimpleGraph.connected_cycleGraph_graphPower`,
  `SimpleGraph.edgeConnectivity_cycleGraph_graphPower_eq`,
  `SimpleGraph.two_mul_le_rnaNumber_cycleGraph_graphPower`,
  `SimpleGraph.canonicalHalfArc`, `SimpleGraph.canonicalHalfArc_def`,
  `SimpleGraph.mem_canonicalHalfArc_iff`, `SimpleGraph.card_canonicalHalfArc`,
  `SimpleGraph.canonicalHalfArc_eq_stepArc_zero`,
  `SimpleGraph.vertexCutCard`, `SimpleGraph.vertexCutCard_def`,
  `SimpleGraph.card_edgeBoundaryFinset_eq_sum_vertexCutCard_compl`,
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl`.
* **Section 3, Equation (1)** (`\label{equa-1-case:1}`, Case 1 midpoint symmetry):
  `SimpleGraph.card_edgeBoundaryFinset_canonicalHalfArc_odd_half`.
* **Section 3, Equation (2)** (`\label{equa-2-case:1}`, Case 1 mid-vertex cut count):
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl_mid_odd_half`.
* **Section 3, Equation (3)** (`\label{equa-3-case:1}`, Case 1 vertex cut counts for $j < k$):
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl_lt_odd_half`.
* **Section 3, Equation (4)** (`\label{equa-1-case:2}`, Case 2 midpoint symmetry):
  `SimpleGraph.card_edgeBoundaryFinset_canonicalHalfArc_even_half`.
* **Section 3, Equation (5)** (`\label{equa-2-case:2}`, Case 2 vertex cut counts for $j < k$):
  `SimpleGraph.vertexCutCard_canonicalHalfArc_compl_lt_even_half`.
* **Section 3, Theorem 2** (`\label{Thm-upper bound on rna no}`,
  $2d \le \sigma^-(C_n^d) \le d(d + 1)$ for $2 \le d < \lfloor n / 2 \rfloor$):
  `SimpleGraph.card_edgeBoundaryFinset_stepGraph_canonicalHalfArc`,
  `SimpleGraph.card_edgeBoundaryFinset_cycleGraph_graphPower_canonicalHalfArc`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_le`,
  `SimpleGraph.rnaNumber_cycleGraph_graphPower_bounds`.
* **Section 3.1, Theorem 3** (`\label{Thm: rna no of C_n^2}`, $\sigma^-(C_n^2) = 6$ for $n \ge 6$):
  `Papers.arxiv_2309_08514.card_edgeBoundaryFinset_stepGraph_stepArc_one_half`,
  `Papers.arxiv_2309_08514.rnaNumber_cycleGraph_graphPower_two`,
  `Papers.arxiv_2309_08514.rnaNumber_cycleGraph_graphPower_six_two`,
  `Papers.arxiv_2309_08514.rnaNumber_cycleGraph_graphPower_seven_two`.
-/

@[expose] public section

namespace Papers.arxiv_2309_08514

open SimpleGraph

/-! ### 1. Mader Edge-Connectivity and General Lower Bound for $C_n^d$ -/

section ConnectivityLowerBound

/-- For `1 ≤ d` and `2 * d < n`, the `d`-th distance power `(cycleGraph n).graphPower d` has edge
connectivity `2 * d`. -/
theorem edgeConnectivity_cycleGraph_graphPower_eq {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : 2 * d < n) :
    ((cycleGraph n).graphPower d).edgeConnectivity = (2 * d : ℕ) := by
  have : Nontrivial (Fin n) := Fin.nontrivial_iff_two_le.mpr (by omega)
  have hconn := connected_cycleGraph_graphPower (n := n) (d := d) (by omega) hd1
  have hvt := isVertexTransitive_cycleGraph_graphPower n d
  rw [hvt.edgeConnectivity_eq_degree hconn ⟨0, by omega⟩]
  congr 1
  convert degree_cycleGraph_graphPower hd2 ⟨0, by omega⟩

/-- **Degree / edge-connectivity lower bound for $C_n^d$**: whenever `1 ≤ d` and `2 * d < n`,
`2 * d ≤ ((cycleGraph n).graphPower d).rnaNumber`. -/
theorem two_mul_le_rnaNumber_cycleGraph_graphPower {n d : ℕ} (hd1 : 1 ≤ d) (hd2 : 2 * d < n) :
    2 * d ≤ ((cycleGraph n).graphPower d).rnaNumber :=
  le_rnaNumber_of_edgeConnectivity_eq_nat (edgeConnectivity_cycleGraph_graphPower_eq hd1 hd2)

end ConnectivityLowerBound

/-! ### 2. Canonical Half-Cycle Arc and Exact Step-Graph Cut Sizes -/

section CanonicalHalfArc

/-- The canonical half-cycle vertex set $X = \{u_0, u_1, \dots, u_{\lfloor n/2 \rfloor - 1}\}$ in
`Fin n`, consisting of all vertices `v` with `v.val < n / 2`. -/
def canonicalHalfArc (n : ℕ) : Finset (Fin n) :=
  Finset.univ.filter fun v : Fin n ↦ v.val < n / 2

/-- Definitional expansion of `SimpleGraph.canonicalHalfArc`. -/
theorem canonicalHalfArc_def (n : ℕ) :
    canonicalHalfArc n = Finset.univ.filter fun v : Fin n ↦ v.val < n / 2 := rfl

/-- Membership characterization for `SimpleGraph.canonicalHalfArc`. -/
@[simp, grind =]
theorem mem_canonicalHalfArc_iff {n : ℕ} {v : Fin n} :
    v ∈ canonicalHalfArc n ↔ v.val < n / 2 := by
  simp [canonicalHalfArc_def]

/-- The canonical half-cycle arc `canonicalHalfArc n` has cardinality `n / 2`. -/
@[simp, grind =]
theorem card_canonicalHalfArc (n : ℕ) : (canonicalHalfArc n).card = n / 2 := by
  rw [← Finset.card_range (n / 2)]
  refine Finset.card_bij (fun v _ ↦ v.val)
    (fun v hv ↦ Finset.mem_range.mpr (mem_canonicalHalfArc_iff.mp hv))
    (fun _ _ _ _ h ↦ Fin.ext h) fun i hi ↦ ?_
  have hi' : i < n / 2 := Finset.mem_range.mp hi
  exact ⟨⟨i, by omega⟩, mem_canonicalHalfArc_iff.mpr hi', rfl⟩

/-- When `NeZero n`, `canonicalHalfArc n` coincides with the unit-step arc `stepArc 1 0 (n / 2)`. -/
theorem canonicalHalfArc_eq_stepArc_zero {n : ℕ} [NeZero n] :
    canonicalHalfArc n = stepArc 1 0 (n / 2) := by
  have hn : 0 < n := NeZero.pos n
  ext v
  rw [mem_canonicalHalfArc_iff, mem_stepArc_iff]
  constructor
  · intro hv
    refine ⟨v.val, hv, Fin.ext ?_⟩
    simp [stepAdvance_def, Nat.mod_eq_of_lt v.isLt]
  · rintro ⟨t, ht, rfl⟩
    simp only [stepAdvance_def, Fin.val_zero, zero_add, mul_one]
    rw [Nat.mod_eq_of_lt (by omega)]
    exact ht

/-- For `1 ≤ j < n / 2`, the canonical half-cycle arc `canonicalHalfArc n` crosses exactly `2 * j`
edges of the single-jump graph `stepGraph n j`. -/
theorem card_edgeBoundaryFinset_stepGraph_canonicalHalfArc {n j : ℕ}
    (hj1 : 1 ≤ j) (hjn : j < n / 2) :
    ((stepGraph n j).edgeBoundaryFinset (canonicalHalfArc n)).card = 2 * j := by
  rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits hj1 (by omega)]
  congr 1
  have hcard : (Finset.Ico (n / 2 - j) (n / 2)).card = j := by
    rw [Nat.card_Ico]
    omega
  refine Eq.trans ?_ hcard
  refine Finset.card_bij (fun v _ ↦ v.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro v hv
    rw [mem_stepExitFinset_iff, mem_canonicalHalfArc_iff, mem_canonicalHalfArc_iff] at hv
    have hadd : (v + ⟨j, by omega⟩).val = v.val + j := by
      simp only [Fin.val_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hadd] at hv
    exact Finset.mem_Ico.mpr ⟨by omega, hv.1⟩
  · intro i hi
    obtain ⟨hi1, hi2⟩ := Finset.mem_Ico.mp hi
    refine ⟨⟨i, by omega⟩, ?_, rfl⟩
    rw [mem_stepExitFinset_iff, mem_canonicalHalfArc_iff, mem_canonicalHalfArc_iff]
    have hadd : ((⟨i, by omega⟩ : Fin n) + ⟨j, by omega⟩).val = i + j := by
      simp only [Fin.val_add]
      exact Nat.mod_eq_of_lt (by omega)
    rw [hadd]
    exact ⟨hi2, by omega⟩

/-- Every contiguous unit-step arc `stepArc 1 a (n / 2)` of length `⌊n / 2⌋` crosses `2 * j` edges
of `stepGraph n j` whenever `1 ≤ j < n / 2`. -/
theorem card_edgeBoundaryFinset_stepGraph_stepArc_one_half {n j : ℕ} [NeZero n]
    (hj1 : 1 ≤ j) (hjn : j < n / 2) (a : Fin n) :
    ((stepGraph n j).edgeBoundaryFinset (stepArc 1 a (n / 2))).card = 2 * j := by
  rw [← stepArc_zero_map_addRight 1 a (n / 2), ← canonicalHalfArc_eq_stepArc_zero,
    card_edgeBoundaryFinset_stepGraph_map_addRight,
    card_edgeBoundaryFinset_stepGraph_canonicalHalfArc hj1 hjn]

private lemma sum_range_succ_two_mul (d : ℕ) :
    ∑ j ∈ Finset.range (d + 1), 2 * j = d * (d + 1) := by
  induction d with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, ih]
    ring

private lemma sum_icc_one_two_mul (d : ℕ) :
    ∑ j ∈ Finset.Icc 1 d, 2 * j = d * (d + 1) := by
  rw [← sum_range_succ_two_mul d]
  refine Finset.sum_subset (fun j hj ↦ ?_) (fun j hj hnot ↦ ?_)
  · have hj' := Finset.mem_Icc.mp hj
    exact Finset.mem_range.mpr (by omega)
  · have hj1 : j < d + 1 := Finset.mem_range.mp hj
    have hj0 : j = 0 := by
      rw [Finset.mem_Icc] at hnot
      omega
    simp [hj0]

/-- For `d < n / 2`, the canonical half-cycle arc `canonicalHalfArc n` has edge-boundary size
`d * (d + 1)` in `(cycleGraph n).graphPower d`. -/
theorem card_edgeBoundaryFinset_cycleGraph_graphPower_canonicalHalfArc {n d : ℕ}
    (hdn : d < n / 2) :
    (((cycleGraph n).graphPower d).edgeBoundaryFinset (canonicalHalfArc n)).card =
      d * (d + 1) := by
  rw [card_edgeBoundaryFinset_cycleGraph_graphPower_eq_sum (by omega), ← sum_icc_one_two_mul d]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  obtain ⟨hj1, hjd⟩ := Finset.mem_Icc.mp hj
  exact card_edgeBoundaryFinset_stepGraph_canonicalHalfArc hj1 (by omega)

end CanonicalHalfArc

/-! ### 3. Vertex-to-Set Cut Cardinalities and Midpoint-Symmetry Equations -/

section VertexCutEquations

variable {V : Type*}

/-- The number of edges `|(v, Y)|` joining a single vertex `v` to a vertex subset `Y` in `G`,
equal to `(G.neighborFinset v ∩ Y).card`. -/
def vertexCutCard [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (Y : Finset V) : ℕ :=
  (G.neighborFinset v ∩ Y).card

/-- Definitional expansion of `Papers.arxiv_2309_08514.vertexCutCard`. -/
theorem vertexCutCard_def [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (v : V) (Y : Finset V) :
    vertexCutCard G v Y = (G.neighborFinset v ∩ Y).card := rfl

/-- The size of the edge boundary of `X` equals the sum of `vertexCutCard G v Xᶜ` over `v ∈ X`. -/
theorem card_edgeBoundaryFinset_eq_sum_vertexCutCard_compl [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (X : Finset V) :
    (G.edgeBoundaryFinset X).card = ∑ v ∈ X, vertexCutCard G v Xᶜ := by
  rw [card_edgeBoundaryFinset_eq_sum_card_neighborFinset_sdiff]
  refine Finset.sum_congr rfl fun v _ ↦ ?_
  rw [vertexCutCard_def]
  congr 1
  ext w
  simp [Finset.mem_sdiff, Finset.mem_inter, Finset.mem_compl]

private lemma vertexCutCard_canonicalHalfArc_compl_symm {n : ℕ} (d : ℕ) {j : ℕ}
    (hj : j < n / 2) :
    vertexCutCard ((cycleGraph n).graphPower d) ⟨n / 2 - 1 - j, by omega⟩ (canonicalHalfArc n)ᶜ =
      vertexCutCard ((cycleGraph n).graphPower d) ⟨j, by omega⟩ (canonicalHalfArc n)ᶜ := by
  have : NeZero n := ⟨by omega⟩
  let c : Fin n := ⟨n / 2 - 1, by omega⟩
  let u : Fin n := ⟨j, by omega⟩
  have hcu : c - u = ⟨n / 2 - 1 - j, by omega⟩ := by
    apply Fin.ext
    have hle : u ≤ c := Fin.le_def.mpr (by dsimp [u, c]; omega)
    rw [Fin.coe_sub_iff_le.mpr hle]
  have himp : ∀ z : Fin n, z ∈ canonicalHalfArc n → c - z ∈ canonicalHalfArc n := fun z hz ↦ by
    have hz' : z.val < n / 2 := mem_canonicalHalfArc_iff.mp hz
    have hle : z ≤ c := Fin.le_def.mpr (by dsimp [c]; omega)
    have hsub : (c - z).val = n / 2 - 1 - z.val := Fin.coe_sub_iff_le.mpr hle
    exact mem_canonicalHalfArc_iff.mpr (by omega)
  have hmem : ∀ z : Fin n, c - z ∈ canonicalHalfArc n ↔ z ∈ canonicalHalfArc n :=
    fun z ↦ ⟨fun h ↦ by simpa only [sub_sub_cancel] using himp (c - z) h, himp z⟩
  have hadj : ∀ x y : Fin n, ((cycleGraph n).graphPower d).Adj (c - x) (c - y) ↔
      ((cycleGraph n).graphPower d).Adj x y := fun x y ↦ by
    simp only [cycleGraph_graphPower_adj_iff, cycleDist_def, sub_sub_sub_cancel_left]
    rw [min_comm]
    exact and_congr_left' ⟨fun h heq ↦ h (heq ▸ rfl), fun h heq ↦ h (by
      have := congrArg (fun z ↦ c - z) heq
      simpa only [sub_sub_cancel] using this)⟩
  rw [← hcu, vertexCutCard_def, vertexCutCard_def]
  symm
  refine Finset.card_bij (fun w _ ↦ c - w) ?_
    (fun w₁ _ w₂ _ h ↦ by
      have := congrArg (fun z ↦ c - z) h
      simpa only [sub_sub_cancel] using this) ?_
  · intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl, hadj, hmem] at hw ⊢
    exact hw
  · intro w hw
    refine ⟨c - w, ?_, sub_sub_cancel c w⟩
    simp only [Finset.mem_inter, mem_neighborFinset, Finset.mem_compl] at hw ⊢
    have hadj' : ((cycleGraph n).graphPower d).Adj u (c - w) := by
      rw [← hadj u (c - w), sub_sub_cancel]
      exact hw.1
    exact ⟨hadj', fun hc ↦ hw.2 ((hmem w).mp hc)⟩

private lemma sum_canonicalHalfArc_eq_sum_fin {n : ℕ} (f : Fin n → ℕ) :
    ∑ v ∈ canonicalHalfArc n, f v = ∑ i : Fin (n / 2), f ⟨i.val, by omega⟩ := by
  symm
  refine Finset.sum_bij (fun (i : Fin (n / 2)) _ ↦ (⟨i.val, by omega⟩ : Fin n))
    (fun i _ ↦ mem_canonicalHalfArc_iff.mpr i.isLt)
    (fun _ _ _ _ h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    (fun v hv ↦ ⟨⟨v.val, mem_canonicalHalfArc_iff.mp hv⟩, Finset.mem_univ _, Fin.ext rfl⟩)
    (fun _ _ ↦ rfl)

/-- **Midpoint-symmetry decomposition for odd $\lfloor n / 2 \rfloor = 2k + 1$**: for
$X = \{u_0, \dots, u_{2k}\}$, reflection about the mid-vertex $u_k$ yields
$|\partial_{C_n^d}(X)| = 2 \sum_{j=0}^{k-1} |(u_j, X^c)| + |(u_k, X^c)|$. -/
theorem card_edgeBoundaryFinset_canonicalHalfArc_odd_half {n k : ℕ} (d : ℕ)
    (hodd : n / 2 = 2 * k + 1) :
    (((cycleGraph n).graphPower d).edgeBoundaryFinset (canonicalHalfArc n)).card =
      2 * ∑ j : Fin k,
        vertexCutCard ((cycleGraph n).graphPower d) ⟨j.val, by omega⟩ (canonicalHalfArc n)ᶜ +
      vertexCutCard ((cycleGraph n).graphPower d) ⟨k, by omega⟩ (canonicalHalfArc n)ᶜ := by
  let F : ℕ → ℕ := fun i ↦
    if hi : i < n then vertexCutCard ((cycleGraph n).graphPower d) ⟨i, hi⟩ (canonicalHalfArc n)ᶜ
    else 0
  have hF : ∀ i, (hi : i < n) →
      F i = vertexCutCard ((cycleGraph n).graphPower d) ⟨i, hi⟩ (canonicalHalfArc n)ᶜ :=
    fun i hi ↦ by simp [F, hi]
  rw [card_edgeBoundaryFinset_eq_sum_vertexCutCard_compl, sum_canonicalHalfArc_eq_sum_fin]
  have h1 : (∑ i : Fin (n / 2),
      vertexCutCard ((cycleGraph n).graphPower d) ⟨i.val, by omega⟩ (canonicalHalfArc n)ᶜ) =
      ∑ i ∈ Finset.range (2 * k + 1), F i := by
    rw [← hodd, ← Fin.sum_univ_eq_sum_range F (n / 2)]
    refine Finset.sum_congr rfl fun i _ ↦ (hF i.val (by omega)).symm
  have h2 : (∑ j : Fin k,
      vertexCutCard ((cycleGraph n).graphPower d) ⟨j.val, by omega⟩ (canonicalHalfArc n)ᶜ) =
      ∑ j ∈ Finset.range k, F j := by
    rw [← Fin.sum_univ_eq_sum_range F k]
    refine Finset.sum_congr rfl fun j _ ↦ (hF j.val (by omega)).symm
  rw [h1, h2, ← hF k (by omega)]
  have hsplit : ∑ i ∈ Finset.range (2 * k + 1), F i =
      (∑ j ∈ Finset.range k, F j) + F k + ∑ j ∈ Finset.range k, F (k + 1 + j) := by
    rw [show 2 * k + 1 = (k + 1) + k by omega, Finset.sum_range_add, Finset.sum_range_succ]
  have htail : ∑ j ∈ Finset.range k, F (k + 1 + j) = ∑ j ∈ Finset.range k, F j := by
    refine Finset.sum_bij (fun j _ ↦ k - 1 - j)
      (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
      (fun j₁ hj₁ j₂ hj₂ h ↦ by
        have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
      (fun j hj ↦ ⟨k - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
        by have := Finset.mem_range.mp hj; omega⟩) fun j hj ↦ ?_
    have hjk : j < k := Finset.mem_range.mp hj
    have hij : k + 1 + j = n / 2 - 1 - (k - 1 - j) := by omega
    rw [hF (k + 1 + j) (by omega), hF (k - 1 - j) (by omega)]
    have hsym := vertexCutCard_canonicalHalfArc_compl_symm (n := n) d
      (j := k - 1 - j) (by omega)
    simpa [hij] using hsym
  rw [hsplit, htail]
  omega

/-- **Midpoint-symmetry decomposition for even $\lfloor n / 2 \rfloor = 2k$**: for
$X = \{u_0, \dots, u_{2k - 1}\}$, reflection about the midpoint between $u_{k - 1}$ and $u_k$
yields $|\partial_{C_n^d}(X)| = 2 \sum_{j=0}^{k-1} |(u_j, X^c)|$. -/
theorem card_edgeBoundaryFinset_canonicalHalfArc_even_half {n k : ℕ} (d : ℕ)
    (heven : n / 2 = 2 * k) :
    (((cycleGraph n).graphPower d).edgeBoundaryFinset (canonicalHalfArc n)).card =
      2 * ∑ j : Fin k,
        vertexCutCard ((cycleGraph n).graphPower d) ⟨j.val, by omega⟩ (canonicalHalfArc n)ᶜ := by
  by_cases hk0 : k = 0
  · subst hk0
    have h0 : canonicalHalfArc n = ∅ := by
      ext v
      simp [mem_canonicalHalfArc_iff, heven]
    simp [h0]
  · let F : ℕ → ℕ := fun i ↦
      if hi : i < n then vertexCutCard ((cycleGraph n).graphPower d) ⟨i, hi⟩ (canonicalHalfArc n)ᶜ
      else 0
    have hF : ∀ i, (hi : i < n) →
        F i = vertexCutCard ((cycleGraph n).graphPower d) ⟨i, hi⟩ (canonicalHalfArc n)ᶜ :=
      fun i hi ↦ by simp [F, hi]
    rw [card_edgeBoundaryFinset_eq_sum_vertexCutCard_compl, sum_canonicalHalfArc_eq_sum_fin]
    have h1 : (∑ i : Fin (n / 2),
        vertexCutCard ((cycleGraph n).graphPower d) ⟨i.val, by omega⟩ (canonicalHalfArc n)ᶜ) =
        ∑ i ∈ Finset.range (2 * k), F i := by
      rw [← heven, ← Fin.sum_univ_eq_sum_range F (n / 2)]
      refine Finset.sum_congr rfl fun i _ ↦ (hF i.val (by omega)).symm
    have h2 : (∑ j : Fin k,
        vertexCutCard ((cycleGraph n).graphPower d) ⟨j.val, by omega⟩ (canonicalHalfArc n)ᶜ) =
        ∑ j ∈ Finset.range k, F j := by
      rw [← Fin.sum_univ_eq_sum_range F k]
      refine Finset.sum_congr rfl fun j _ ↦ (hF j.val (by omega)).symm
    rw [h1, h2]
    have hsplit : ∑ i ∈ Finset.range (2 * k), F i =
        (∑ j ∈ Finset.range k, F j) + ∑ j ∈ Finset.range k, F (k + j) := by
      rw [show 2 * k = k + k by omega, Finset.sum_range_add]
    have htail : ∑ j ∈ Finset.range k, F (k + j) = ∑ j ∈ Finset.range k, F j := by
      refine Finset.sum_bij (fun j _ ↦ k - 1 - j)
        (fun j hj ↦ Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega))
        (fun j₁ hj₁ j₂ hj₂ h ↦ by
          have := Finset.mem_range.mp hj₁; have := Finset.mem_range.mp hj₂; omega)
        (fun j hj ↦ ⟨k - 1 - j, Finset.mem_range.mpr (by have := Finset.mem_range.mp hj; omega),
          by have := Finset.mem_range.mp hj; omega⟩) fun j hj ↦ ?_
      have hjk : j < k := Finset.mem_range.mp hj
      have hij : k + j = n / 2 - 1 - (k - 1 - j) := by omega
      rw [hF (k + j) (by omega), hF (k - 1 - j) (by omega)]
      have hsym := vertexCutCard_canonicalHalfArc_compl_symm (n := n) d
        (j := k - 1 - j) (by omega)
      simpa [hij] using hsym
    rw [hsplit, htail, two_mul]

/-- Exact closed form for the number of edges from `u_j` (`j < n / 2`) to `(canonicalHalfArc n)ᶜ`
in `(cycleGraph n).graphPower d` when `d < n / 2`: forward jumps contribute `j + d + 1 - n / 2`
edges and backward jumps contribute `d - j` edges. -/
theorem vertexCutCard_canonicalHalfArc_compl {n d j : ℕ}
    (hd : d < n / 2) (hj : j < n / 2) :
    vertexCutCard ((cycleGraph n).graphPower d) ⟨j, by omega⟩ (canonicalHalfArc n)ᶜ =
      (j + d + 1 - n / 2) + (d - j) := by
  let u : Fin n := ⟨j, by omega⟩
  let A : Finset ℕ := Finset.Icc (n / 2) (j + d)
  let B : Finset ℕ := Finset.Ico (n + j - d) n
  have hdisj : Disjoint A B := by
    rw [Finset.disjoint_left]
    intro x hxA hxB
    have h1 := Finset.mem_Icc.mp hxA
    have h2 := Finset.mem_Ico.mp hxB
    omega
  have hcard : (A ∪ B).card = (j + d + 1 - n / 2) + (d - j) := by
    rw [Finset.card_union_of_disjoint hdisj, Nat.card_Icc, Nat.card_Ico]
    omega
  rw [vertexCutCard_def]
  refine Eq.trans ?_ hcard
  refine Finset.card_bij (fun w _ ↦ w.val) ?_ (fun _ _ _ _ h ↦ Fin.ext h) ?_
  · intro w hw
    simp only [Finset.mem_inter, mem_neighborFinset, cycleGraph_graphPower_adj_iff,
      Finset.mem_compl, mem_canonicalHalfArc_iff, not_lt] at hw
    have hwu_le : u ≤ w := Fin.le_def.mpr (by dsimp [u]; omega)
    have hwu_lt : u < w := Fin.lt_def.mpr (by dsimp [u]; omega)
    have hsub1 : (w - u).val = w.val - j := Fin.coe_sub_iff_le.mpr hwu_le
    have hsub2 : (u - w).val = n + j - w.val := Fin.coe_sub_iff_lt.mpr hwu_lt
    have hdist : min (w.val - j) (n + j - w.val) ≤ d := by
      have hd0 := hw.1.2
      rw [cycleDist_def, hsub1, hsub2] at hd0
      exact hd0
    have hw_lt : w.val < n := w.isLt
    simp only [A, B, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico]
    omega
  · intro x hx
    simp only [A, B, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ico] at hx
    have hx_lt : x < n := by omega
    have hx_ge : n / 2 ≤ x := by omega
    let w : Fin n := ⟨x, hx_lt⟩
    refine ⟨w, ?_, rfl⟩
    simp only [Finset.mem_inter, mem_neighborFinset, cycleGraph_graphPower_adj_iff,
      Finset.mem_compl, mem_canonicalHalfArc_iff, not_lt]
    have hwu_le : u ≤ w := Fin.le_def.mpr (by dsimp [u, w]; omega)
    have hwu_lt : u < w := Fin.lt_def.mpr (by dsimp [u, w]; omega)
    have hsub1 : (w - u).val = x - j := Fin.coe_sub_iff_le.mpr hwu_le
    have hsub2 : (u - w).val = n + j - x := Fin.coe_sub_iff_lt.mpr hwu_lt
    refine ⟨⟨ne_of_lt hwu_lt, ?_⟩, hx_ge⟩
    rw [cycleDist_def, hsub1, hsub2]
    omega

/-- **Mid-vertex cut count for odd $\lfloor n / 2 \rfloor = 2k + 1$**: for $d \le 2k$,
$|(u_k, X^c)| = 0$ if $d \le k$, and $2(d - k)$ if $d > k$. -/
theorem vertexCutCard_canonicalHalfArc_compl_mid_odd_half {n d k : ℕ}
    (hodd : n / 2 = 2 * k + 1) (hd : d ≤ 2 * k) :
    vertexCutCard ((cycleGraph n).graphPower d) ⟨k, by omega⟩ (canonicalHalfArc n)ᶜ =
      if d ≤ k then 0 else 2 * (d - k) := by
  rw [vertexCutCard_canonicalHalfArc_compl (by omega) (by omega)]
  split_ifs <;> omega

/-- **Vertex cut counts for odd $\lfloor n / 2 \rfloor = 2k + 1$ and $j < k$**: for $d \le 2k$,
$|(u_j, X^c)|$ equals $d - j$ (for $d \le k, j \le d$ or $d > k, j + d \le 2k$), $0$ (for
$d \le k, j > d$), and $2(d - k)$ (for $d > k, j + d \ge 2k + 1$). -/
theorem vertexCutCard_canonicalHalfArc_compl_lt_odd_half {n d k j : ℕ}
    (hodd : n / 2 = 2 * k + 1) (hd : d ≤ 2 * k) (hj : j < k) :
    vertexCutCard ((cycleGraph n).graphPower d) ⟨j, by omega⟩ (canonicalHalfArc n)ᶜ =
      if d ≤ k then (if j ≤ d then d - j else 0)
      else (if j + d ≤ 2 * k then d - j else 2 * (d - k)) := by
  rw [vertexCutCard_canonicalHalfArc_compl (by omega) (by omega)]
  split_ifs <;> omega

/-- **Vertex cut counts for even $\lfloor n / 2 \rfloor = 2k$ and $j < k$**: for $d \le 2k - 1$,
$|(u_j, X^c)|$ equals $d - j$ (for $d \le k - 1, j < d$ or $d > k - 1, j + d \le 2k - 1$), $0$
(for $d \le k - 1, j \ge d$), and $2(d - (k - 1)) - 1$ (for $d > k - 1, j + d \ge 2k$). -/
theorem vertexCutCard_canonicalHalfArc_compl_lt_even_half {n d k j : ℕ}
    (heven : n / 2 = 2 * k) (hd : d ≤ 2 * k - 1) (hj : j < k) :
    vertexCutCard ((cycleGraph n).graphPower d) ⟨j, by omega⟩ (canonicalHalfArc n)ᶜ =
      if d ≤ k - 1 then (if j < d then d - j else 0)
      else (if j + d ≤ 2 * k - 1 then d - j else 2 * (d - (k - 1)) - 1) := by
  rw [vertexCutCard_canonicalHalfArc_compl (by omega) (by omega)]
  split_ifs <;> omega

end VertexCutEquations

/-! ### 4. General Bounds on $\sigma^-(C_n^d)$ and the Exact *rna* Number of $C_n^2$ -/

section MainBoundsAndSquare

/-- **General equicut upper bound for $C_n^d$**: whenever `d < n / 2`,
`((cycleGraph n).graphPower d).rnaNumber ≤ d * (d + 1)`. -/
theorem rnaNumber_cycleGraph_graphPower_le {n d : ℕ} (hdn : d < n / 2) :
    ((cycleGraph n).graphPower d).rnaNumber ≤ d * (d + 1) := by
  have hcard : (canonicalHalfArc n).card = Fintype.card (Fin n) / 2 := by
    rw [card_canonicalHalfArc, Fintype.card_fin]
  exact (rnaNumber_le_card_edgeBoundaryFinset ((cycleGraph n).graphPower d) hcard).trans_eq
    (card_edgeBoundaryFinset_cycleGraph_graphPower_canonicalHalfArc hdn)

/-- **Two-sided bounds on the *rna* number of powers of cycles** (Sehrawat–Kumar–Ahlawat): if
`2 ≤ d < n / 2`, then
`2 * d ≤ ((cycleGraph n).graphPower d).rnaNumber ∧
  ((cycleGraph n).graphPower d).rnaNumber ≤ d * (d + 1)`. -/
theorem rnaNumber_cycleGraph_graphPower_bounds {n d : ℕ} (hd : 2 ≤ d) (hdn : d < n / 2) :
    2 * d ≤ ((cycleGraph n).graphPower d).rnaNumber ∧
      ((cycleGraph n).graphPower d).rnaNumber ≤ d * (d + 1) :=
  ⟨two_mul_le_rnaNumber_cycleGraph_graphPower (Nat.one_le_of_lt hd) (by omega),
    rnaNumber_cycleGraph_graphPower_le hdn⟩

private lemma card_stepCoset_two_zero_of_even {n : ℕ} (heven : n % 2 = 0) :
    (stepCoset n 2 0).card = n / 2 := by
  by_cases hn0 : n = 0
  · subst hn0
    have h0 : stepCoset 0 2 0 = ∅ := by ext v; exact Fin.elim0 v
    simp [h0]
  · have hgcd : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
    rw [← Finset.card_range (n / 2)]
    symm
    refine Finset.card_bij (fun i hi ↦ (⟨2 * i, by
        have := Finset.mem_range.mp hi; omega⟩ : Fin n)) ?_
      (fun _ _ _ _ h ↦ by have := congrArg Fin.val h; dsimp only at this; omega) ?_
    · intro i _
      simp [mem_stepCoset_iff, hgcd]
    · intro v hv
      rw [mem_stepCoset_iff, hgcd] at hv
      refine ⟨v.val / 2, Finset.mem_range.mpr (by omega), Fin.ext (by dsimp only; omega)⟩

private lemma compl_stepCoset_two_zero_of_even {n : ℕ} (heven : n % 2 = 0) :
    (stepCoset n 2 0)ᶜ = stepCoset n 2 1 := by
  by_cases hn0 : n = 0
  · subst hn0; ext v; exact Fin.elim0 v
  · have hgcd : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
    ext v
    simp only [Finset.mem_compl, mem_stepCoset_iff, hgcd]
    omega

private lemma card_edgeBoundaryFinset_stepGraph_one_stepCoset_two {n r : ℕ}
    (hn : 4 ≤ n) (heven : n % 2 = 0) (hr : r < 2) :
    ((stepGraph n 1).edgeBoundaryFinset (stepCoset n 2 r)).card = n := by
  have hgcd : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
  rw [card_edgeBoundaryFinset_stepGraph_eq_two_mul_exits (by omega) (by omega)]
  have hexit : stepExitFinset n 1 (by omega) (stepCoset n 2 r) = stepCoset n 2 r := by
    ext v
    rw [mem_stepExitFinset_iff]
    refine ⟨fun h ↦ h.1, fun hv ↦ ⟨hv, ?_⟩⟩
    rw [mem_stepCoset_iff, hgcd] at hv ⊢
    simp only [Fin.val_add]
    have hmod : ((v.val + 1) % n) % 2 = (v.val + 1) % 2 :=
      Nat.mod_mod_of_dvd _ (Nat.dvd_of_mod_eq_zero heven)
    rw [hmod]
    omega
  rw [hexit]
  have hcard0 := card_stepCoset_two_zero_of_even heven
  rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
  · omega
  · rw [← compl_stepCoset_two_zero_of_even heven, Finset.card_compl, Fintype.card_fin, hcard0]
    omega

/-- **Exact *rna* number of the square of a cycle** (Sehrawat–Kumar–Ahlawat): for every `n ≥ 6`,
`((cycleGraph n).graphPower 2).rnaNumber = 6`. -/
theorem rnaNumber_cycleGraph_graphPower_two {n : ℕ} (hn : 6 ≤ n) :
    ((cycleGraph n).graphPower 2).rnaNumber = 6 := by
  refine le_antisymm ?_ ?_
  · simpa using rnaNumber_cycleGraph_graphPower_le (n := n) (d := 2) (by omega)
  · rw [le_rnaNumber_iff]
    intro X hX
    rw [Fintype.card_fin] at hX
    have hX_ne : X.Nonempty := Finset.card_pos.mp (by omega)
    have hXc_ne : Xᶜ.Nonempty :=
      Finset.card_pos.mp (by rw [Finset.card_compl, Fintype.card_fin]; omega)
    rw [card_edgeBoundaryFinset_cycleGraph_graphPower_eq_sum (by omega) X,
      show Finset.Icc 1 2 = ({1, 2} : Finset ℕ) by decide, Finset.sum_pair (by decide)]
    have h1_ge2 : 2 ≤ ((stepGraph n 1).edgeBoundaryFinset X).card :=
      two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega)
        (Nat.gcd_one_right n) hX_ne hXc_ne
    rcases Nat.mod_two_eq_zero_or_one n with heven | hodd
    · have hgcd : Nat.gcd n 2 = 2 := Nat.gcd_eq_right (Nat.dvd_of_mod_eq_zero heven)
      by_cases hsplit : ∀ r < Nat.gcd n 2,
          (X ∩ stepCoset n 2 r).Nonempty ∧ (Xᶜ ∩ stepCoset n 2 r).Nonempty
      · have h2_ge4 : 4 ≤ ((stepGraph n 2).edgeBoundaryFinset X).card := by
          simpa [hgcd] using
            two_mul_gcd_le_card_edgeBoundaryFinset_stepGraph (n := n) (j := 2)
              (by omega) (by omega) hsplit
        omega
      · push Not at hsplit
        obtain ⟨r, hr, hnsplit⟩ := hsplit
        rw [hgcd] at hr
        have hC_card : (stepCoset n 2 r).card = n / 2 := by
          have h0 := card_stepCoset_two_zero_of_even heven
          rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
          · exact h0
          · rw [← compl_stepCoset_two_zero_of_even heven, Finset.card_compl, Fintype.card_fin, h0]
            omega
        have hX_coset : X = stepCoset n 2 0 ∨ X = stepCoset n 2 1 := by
          by_cases hXC : (X ∩ stepCoset n 2 r).Nonempty
          · have hXcC_emp : Xᶜ ∩ stepCoset n 2 r = ∅ := hnsplit hXC
            have hsub : stepCoset n 2 r ⊆ X := by
              intro v hv
              by_contra hvX
              have hmem : v ∈ Xᶜ ∩ stepCoset n 2 r :=
                Finset.mem_inter.mpr ⟨Finset.mem_compl.mpr hvX, hv⟩
              rw [hXcC_emp] at hmem
              exact Finset.notMem_empty v hmem
            have heq : stepCoset n 2 r = X :=
              Finset.eq_of_subset_of_card_le hsub (by omega)
            rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
            · exact Or.inl heq.symm
            · exact Or.inr heq.symm
          · have hXC_emp : X ∩ stepCoset n 2 r = ∅ := Finset.not_nonempty_iff_eq_empty.mp hXC
            have hsub : X ⊆ (stepCoset n 2 r)ᶜ := by
              intro v hv
              rw [Finset.mem_compl]
              intro hvC
              have hmem : v ∈ X ∩ stepCoset n 2 r := Finset.mem_inter.mpr ⟨hv, hvC⟩
              rw [hXC_emp] at hmem
              exact Finset.notMem_empty v hmem
            have hCc_card : (stepCoset n 2 r)ᶜ.card = n / 2 := by
              rw [Finset.card_compl, Fintype.card_fin, hC_card]; omega
            have heq : X = (stepCoset n 2 r)ᶜ :=
              Finset.eq_of_subset_of_card_le hsub (by omega)
            rcases (show r = 0 ∨ r = 1 by omega) with rfl | rfl
            · exact Or.inr (heq.trans (compl_stepCoset_two_zero_of_even heven))
            · have hc1 : (stepCoset n 2 1)ᶜ = stepCoset n 2 0 := by
                rw [← compl_stepCoset_two_zero_of_even heven, compl_compl]
              exact Or.inl (heq.trans hc1)
        rcases hX_coset with rfl | rfl
        · have h1 := card_edgeBoundaryFinset_stepGraph_one_stepCoset_two
            (by omega) heven (r := 0) (by omega)
          omega
        · have h1 := card_edgeBoundaryFinset_stepGraph_one_stepCoset_two
            (by omega) heven (r := 1) (by omega)
          omega
    · have hcop2 : Nat.gcd n 2 = 1 := by
        have hgpos : 0 < Nat.gcd n 2 := Nat.gcd_pos_of_pos_right n (by omega)
        have hgle : Nat.gcd n 2 ≤ 2 := Nat.le_of_dvd (by omega) (Nat.gcd_dvd_right n 2)
        by_contra hne1
        have hg2 : Nat.gcd n 2 = 2 := by omega
        have hdvd : 2 ∣ n := hg2 ▸ Nat.gcd_dvd_left n 2
        omega
      have h2_ge2 : 2 ≤ ((stepGraph n 2).edgeBoundaryFinset X).card :=
        two_le_card_edgeBoundaryFinset_stepGraph_of_coprime (by omega) (by omega) hcop2 hX_ne hXc_ne
      by_cases h1_eq2 : ((stepGraph n 1).edgeBoundaryFinset X).card = 2
      · have : NeZero n := ⟨by omega⟩
        obtain ⟨a, hXa⟩ := exists_eq_stepArc_of_card_edgeBoundaryFinset_stepGraph_eq_two
          (by omega) (by omega) (Nat.gcd_one_right n) h1_eq2
        rw [hX] at hXa
        have h2_eq4 : ((stepGraph n 2).edgeBoundaryFinset X).card = 4 := by
          rw [hXa, card_edgeBoundaryFinset_stepGraph_stepArc_one_half (by omega) (by omega) a]
        omega
      · have h1_ge4 : 4 ≤ ((stepGraph n 1).edgeBoundaryFinset X).card :=
          four_le_card_edgeBoundaryFinset_stepGraph_of_ne_two (by omega) (by omega)
            (Nat.gcd_one_right n) hX_ne hXc_ne h1_eq2
        omega

/-- Concrete evaluation (even order): the *rna* number of `C₆²` is `6`. -/
theorem rnaNumber_cycleGraph_graphPower_six_two :
    ((cycleGraph 6).graphPower 2).rnaNumber = 6 :=
  rnaNumber_cycleGraph_graphPower_two (by omega)

/-- Concrete evaluation (odd order): the *rna* number of `C₇²` is `6`. -/
theorem rnaNumber_cycleGraph_graphPower_seven_two :
    ((cycleGraph 7).graphPower 2).rnaNumber = 6 :=
  rnaNumber_cycleGraph_graphPower_two (by omega)

end MainBoundsAndSquare

end Papers.arxiv_2309_08514
