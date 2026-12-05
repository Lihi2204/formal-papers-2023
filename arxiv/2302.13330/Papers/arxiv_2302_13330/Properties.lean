module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Paweł Prałat, Harjas Singh, "Power of $k$
   Choices in the Semi-Random Graph Process", arXiv:2302.13330,
   https://arxiv.org/abs/2302.13330, DOI: https://doi.org/10.37236/11909. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Combinatorics.SimpleGraph.Hamiltonian
public import Papers.arxiv_2302_13330.Defs
public import TauCeti.Combinatorics.Graph.Matching.Basic

import TauCeti.Combinatorics.Graph.Connectivity.Walk.OfSimpleGraph

/-!
# Canonical Monotone Multigraph Properties, Deterministic Lower Bounds, and Parity Analysis

Canonical monotone properties (`minDegreeProp`, `perfectMatchingProp`, `nearPerfectMatchingProp`,
`hamiltonianProp`), equivalence with `SimpleGraph.IsHamiltonian` for `3 ≤ n`, deterministic
edge-density lower bounds, and odd-order parity analysis under standard Lean axioms for *Power of
$k$ Choices in the Semi-Random Graph Process* by Paweł Prałat and Harjas Singh
(`arXiv:2302.13330`).

## Main declarations

* `minDegreeProp`, `minDegreeProp_mul_le_two_mul_ncard_edgeSet`, `le_semiRandomTau_minDegreeProp`:
  minimum-valency property $\mathcal{P}_\ell$, Euler handshaking bound, and threshold lower bound
  $\ell / 2$.
* `perfectMatchingProp`, `nearPerfectMatchingProp`, `le_evenSemiRandomTau_perfectMatchingProp`,
  `le_semiRandomTau_nearPerfectMatchingProp`: perfect and near-perfect matching properties and
  lower bound $1 / 2$.
* `not_perfectMatchingProp_of_odd`, `hatTau_perfectMatchingProp_odd_eq_top`,
  `semiRandomTau_perfectMatchingProp_eq_top`,
  `nearPerfectMatchingProp_iff_perfectMatchingProp_of_even`: odd-order parity analysis and
  even-order equivalence.
* `hamiltonianProp`, `hamiltonianProp_iff_toSimpleGraph_isHamiltonian`,
  `hamiltonianProp.minDegreeProp_two`, `one_le_semiRandomTau_hamiltonianProp`: Hamiltonian cycle
  property, simple-graph equivalence for `3 ≤ n`, minimum-degree-`2` implication, and lower bound
  `1`.

## Source correspondence

Source file: `main.tex`:
* Section 1.2 & Section 3 (lines 166--175, 245--250): `minDegreeProp`,
  `minDegreeProp_mul_le_two_mul_ncard_edgeSet`, `le_semiRandomTau_minDegreeProp`.
* Section 4 (lines 405--415, 510--515): `perfectMatchingProp`, `nearPerfectMatchingProp`,
  `le_evenSemiRandomTau_perfectMatchingProp`.
* Section 5 (lines 531--542, 664--672): `hamiltonianProp`,
  `hamiltonianProp_iff_toSimpleGraph_isHamiltonian`,
  `semiRandomTau_minDegreeProp_two_le_hamiltonianProp`, `one_le_semiRandomTau_hamiltonianProp`.

## Formalization Notes

* **Unrestricted parity in $\tau_{\mathtt{PM}}(k)$ (`main.tex`,
  line 161 and Section 4, lines 408--413, 446--449, 504--509)**: On odd $n = 2m + 1$, no multigraph
  has a perfect matching (`not_perfectMatchingProp_of_odd`), so
  $\hat{\tau}_{\mathtt{PM}}(q, 2m + 1, k) = \infty$ for $q > 0$
  (`hatTau_perfectMatchingProp_odd_eq_top`) and $\tau_{\mathtt{PM}}(k) = \infty$ under the
  full-$n$ $\limsup$ (`semiRandomTau_perfectMatchingProp_eq_top`). Finite bounds hold along even
  orders (`evenSemiRandomTau`) or for `nearPerfectMatchingProp` (equivalent on even $n$ via
  `nearPerfectMatchingProp_iff_perfectMatchingProp_of_even`).
-/

public section

namespace Papers.arxiv_2302_13330

open Filter Graph MeasureTheory Preorder ProbabilityTheory Set
open scoped ENNReal Graph NNReal Sym2 Topology

/-! ### Section 4: Minimum Degree, Perfect Matchings, and Hamiltonian Cycles -/

section CanonicalProperties

/-- Multigraph property `𝒫_ℓ`: every actual vertex of `G` has valency at least `ℓ`. -/
def minDegreeProp (ℓ : ℕ) ⦃n : ℕ⦄ (G : Graph (Fin n) ℕ) : Prop := ∀ v ∈ V(G), ℓ ≤ G.degree v
/-- Unfolding characterization of `minDegreeProp`. -/
theorem minDegreeProp_def (ℓ : ℕ) {n : ℕ} (G : Graph (Fin n) ℕ) :
    minDegreeProp ℓ G ↔ ∀ v ∈ V(G), ℓ ≤ G.degree v := (Iff.rfl)
@[simp] theorem minDegreeProp_zero {n : ℕ} (G : Graph (Fin n) ℕ) : minDegreeProp 0 G :=
  fun _ _ ↦ Nat.zero_le _
/-- Decreasing the target minimum degree weakens `minDegreeProp`. -/
theorem minDegreeProp_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) {n : ℕ} {G : Graph (Fin n) ℕ}
    (hG : minDegreeProp ℓ₂ G) : minDegreeProp ℓ₁ G := fun v hv ↦ hℓ.trans (hG v hv)
/-- `minDegreeProp ℓ` is a monotone multigraph property on finite-edge multigraphs. -/
theorem isMonotoneGraphProp_minDegreeProp (ℓ : ℕ) : IsMonotoneGraphProp (minDegreeProp ℓ) :=
  (isMonotoneGraphProp_def _).mpr fun _ _ _ _ hGH hG v hv ↦
    (hG v (hGH.vertexSet_eq ▸ hv)).trans (degree_le_of_isSubgraph hGH.le v)
/-- Monotonicity of `hatTau (minDegreeProp ℓ)` in `ℓ`. -/
theorem hatTau_minDegreeProp_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (q : ℝ) (n k : ℕ) [NeZero n] :
    hatTau (minDegreeProp ℓ₁) q n k ≤ hatTau (minDegreeProp ℓ₂) q n k :=
  hatTau_anti_prop (fun _ hG ↦ minDegreeProp_mono hℓ hG) q n k
/-- Monotonicity of `semiRandomTau (minDegreeProp ℓ)` in `ℓ`. -/
theorem semiRandomTau_minDegreeProp_mono {ℓ₁ ℓ₂ : ℕ} (hℓ : ℓ₁ ≤ ℓ₂) (k : ℕ) :
    semiRandomTau (minDegreeProp ℓ₁) k ≤ semiRandomTau (minDegreeProp ℓ₂) k :=
  semiRandomTau_anti_prop (fun _ hG ↦ minDegreeProp_mono hℓ hG) k

/-- By Euler's handshaking theorem, `minDegreeProp ℓ G` and `V(G) = Set.univ` imply
`ℓ * n ≤ 2 * E(G).ncard`. -/
theorem minDegreeProp_mul_le_two_mul_ncard_edgeSet {ℓ n : ℕ} {G : Graph (Fin n) ℕ}
    (hG : minDegreeProp ℓ G) (hV : V(G) = Set.univ) : ℓ * n ≤ 2 * E(G).ncard := by
  rcases Nat.eq_zero_or_pos ℓ with rfl | hℓ; · simp
  have hfin_inc : ∀ v : Fin n, (G.incidenceSet v).Finite := fun v ↦ by
    rw [G.finite_incidenceSet_iff_eDegree_ne_top]; intro htop
    have hv := hG v (hV ▸ Set.mem_univ v); rw [G.degree_def, htop, ENat.toNat_top] at hv; omega
  have hfinE : E(G).Finite := (Set.finite_iUnion hfin_inc).subset fun e he ↦ by
    obtain ⟨x, _, hxy⟩ := G.exists_isLink_of_mem_edgeSet he
    exact Set.mem_iUnion.mpr ⟨x, hxy.inc_left⟩
  let _ : Finite E(G) := hfinE; let _ : Fintype V(G) := Fintype.ofFinite V(G)
  have hcardV : Fintype.card V(G) = n := by
    rw [Fintype.card_eq_nat_card, hV, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  calc
    ℓ * n = ∑ _ : V(G), ℓ := by
      rw [Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_comm, hcardV]
    _ ≤ ∑ x : V(G), G.degree x.1 := Finset.sum_le_sum fun x _ ↦ hG x.1 x.2
    _ = 2 * E(G).ncard := G.sum_degree_eq_two_mul_ncard_edgeSet

/-- Deterministic finite-horizon lower bound `⌈ℓ n / 2⌉ ≤ hatTau (minDegreeProp ℓ) q n k`. -/
theorem le_hatTau_minDegreeProp {ℓ n k : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q) :
    (((ℓ * n + 1) / 2 : ℕ) : ℕ∞) ≤ hatTau (minDegreeProp ℓ) q n k :=
  le_hatTau_of_ncard_edgeSet_ge hq fun _ _ hV hG ↦ by
    have h := minDegreeProp_mul_le_two_mul_ncard_edgeSet hG hV; omega
/-- Deterministic asymptotic lower bound `ℓ / 2 ≤ evenSemiRandomTau (minDegreeProp ℓ) k`. -/
theorem le_evenSemiRandomTau_minDegreeProp (ℓ k : ℕ) :
    ENNReal.ofReal ((ℓ : ℝ) / 2) ≤ evenSemiRandomTau (minDegreeProp ℓ) k := by
  refine ofReal_le_evenSemiRandomTau_of_edge_density k fun m _ G _ hV hG ↦ ?_
  have h : ((ℓ * (2 * m) : ℕ) : ℝ) ≤ ((2 * E(G).ncard : ℕ) : ℝ) :=
    Nat.cast_le.mpr (minDegreeProp_mul_le_two_mul_ncard_edgeSet hG hV)
  push_cast at h ⊢; linarith
/-- Deterministic asymptotic lower bound `ℓ / 2 ≤ semiRandomTau (minDegreeProp ℓ) k`. -/
theorem le_semiRandomTau_minDegreeProp (ℓ k : ℕ) :
    ENNReal.ofReal ((ℓ : ℝ) / 2) ≤ semiRandomTau (minDegreeProp ℓ) k :=
  (le_evenSemiRandomTau_minDegreeProp ℓ k).trans
    (evenSemiRandomTau_le_semiRandomTau (minDegreeProp ℓ) k)

/-- Multigraph property `PM`: existence of a perfect matching `M : Set E(G)`. -/
def perfectMatchingProp ⦃n : ℕ⦄ (G : Graph (Fin n) ℕ) : Prop :=
  ∃ M : Set E(G), G.IsPerfectMatching M
/-- Unfolding characterization of `perfectMatchingProp`. -/
theorem perfectMatchingProp_def {n : ℕ} (G : Graph (Fin n) ℕ) :
    perfectMatchingProp G ↔ ∃ M : Set E(G), G.IsPerfectMatching M := (Iff.rfl)
/-- Near-perfect matching property: matching saturating at least `2 * (n / 2)` vertices. -/
def nearPerfectMatchingProp ⦃n : ℕ⦄ (G : Graph (Fin n) ℕ) : Prop :=
  ∃ M : Set E(G), G.IsMatching M ∧ 2 * (n / 2) ≤ (G.matchingSupport M).ncard
/-- Unfolding characterization of `nearPerfectMatchingProp`. -/
theorem nearPerfectMatchingProp_def {n : ℕ} (G : Graph (Fin n) ℕ) :
    nearPerfectMatchingProp G ↔
      ∃ M : Set E(G), G.IsMatching M ∧ 2 * (n / 2) ≤ (G.matchingSupport M).ncard := (Iff.rfl)

/-- On `Graph (Fin n) ℕ`, every matching `M` saturates `2 * M.ncard` vertices. -/
theorem ncard_matchingSupport_of_isMatching {n : ℕ} {G : Graph (Fin n) ℕ} {M : Set E(G)}
    (hM : G.IsMatching M) : (G.matchingSupport M).ncard = 2 * M.ncard := by
  have hfinM : M.Finite := by
    have hex : ∀ x : G.matchingSupport M, ∃ e : E(G), e ∈ M ∧ G.Inc e.1 x.1 :=
      fun x ↦ mem_matchingSupport.mp x.2
    let pick : G.matchingSupport M → M := fun x ↦
      ⟨Classical.choose (hex x), (Classical.choose_spec (hex x)).1⟩
    refine Set.finite_coe_iff.mp (Finite.of_surjective pick fun ⟨e, heM⟩ ↦ ?_)
    obtain ⟨u, _, huv⟩ := G.exists_isLink_of_mem_edgeSet e.2
    have hu : u ∈ G.matchingSupport M := mem_matchingSupport.mpr ⟨e, heM, huv.inc_left⟩
    exact ⟨⟨u, hu⟩, Subtype.ext (hM.eq_of_inc (Classical.choose_spec (hex ⟨u, hu⟩)).1 heM
      (Classical.choose_spec (hex ⟨u, hu⟩)).2 huv.inc_left)⟩
  let H := G.matchingSubgraph M
  have hfinVH : V(H).Finite := Set.toFinite V(H)
  have hfinEH : Finite E(H) := by
    change Finite E(G.matchingSubgraph M); rw [edgeSet_matchingSubgraph]
    exact hfinM.image Subtype.val
  have hdeg1 : ∀ x ∈ hfinVH.toFinset, H.degree x = 1 := fun x hx ↦ by
    rw [Set.Finite.mem_toFinset] at hx; let _ : H.Loopless := hM.matchingSubgraph_loopless
    rw [H.degree_eq_incidenceCount, H.incidenceCount_def, Set.ncard_eq_one]
    obtain ⟨e, hex, hu⟩ := hM.matchingSubgraph_existsUnique_inc hx
    exact ⟨e, Set.eq_singleton_iff_unique_mem.mpr ⟨hex, fun f hf ↦ hu f hf⟩⟩
  have hhand := H.sum_degree_toFinset_vertexSet_eq_two_mul_ncard_edgeSet
  have hfin_eq : (toFinite V(H)).toFinset = hfinVH.toFinset := rfl
  rw [hfin_eq, Finset.sum_congr rfl hdeg1, Finset.sum_const, smul_eq_mul, mul_one] at hhand
  have hVcard : hfinVH.toFinset.card = (G.matchingSupport M).ncard := by
    rw [← Set.ncard_coe_finset, Set.Finite.coe_toFinset]
    exact congrArg Set.ncard (vertexSet_matchingSubgraph (G := G) (M := M))
  have hEcard : E(H).ncard = M.ncard := by
    change E(G.matchingSubgraph M).ncard = M.ncard
    rw [edgeSet_matchingSubgraph, Set.ncard_image_of_injective _ Subtype.val_injective]
  omega

/-- Spanning-subgraph monotonicity of `perfectMatchingProp`. -/
theorem perfectMatchingProp.mono {n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤s H)
    (hG : perfectMatchingProp G) : perfectMatchingProp H :=
  let ⟨_, hM⟩ := hG; ⟨_, hM.image_inclusion hGH⟩
/-- `perfectMatchingProp` is a monotone multigraph property. -/
theorem isMonotoneGraphProp_perfectMatchingProp : IsMonotoneGraphProp perfectMatchingProp :=
  (isMonotoneGraphProp_def _).mpr fun _ _ _ _ hGH hG ↦ hG.mono hGH
/-- Spanning-subgraph monotonicity of `nearPerfectMatchingProp`. -/
theorem nearPerfectMatchingProp.mono {n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤s H)
    (hG : nearPerfectMatchingProp G) : nearPerfectMatchingProp H := by
  obtain ⟨M, hM, hcard⟩ := hG
  refine ⟨Set.inclusion hGH.le.edgeSet_mono '' M, hM.image_inclusion hGH.le, hcard.trans ?_⟩
  refine Set.ncard_le_ncard (fun x hx ↦ ?_) (Set.toFinite _)
  obtain ⟨e, heM, hex⟩ := mem_matchingSupport.mp hx
  exact mem_matchingSupport.mpr ⟨⟨e.1, hGH.le.edgeSet_mono e.2⟩, ⟨e, heM, rfl⟩, hex.mono hGH.le⟩
/-- `nearPerfectMatchingProp` is a monotone multigraph property. -/
theorem isMonotoneGraphProp_nearPerfectMatchingProp :
    IsMonotoneGraphProp nearPerfectMatchingProp :=
  (isMonotoneGraphProp_def _).mpr fun _ _ _ _ hGH hG ↦ hG.mono hGH

/-- Every multigraph on `Set.univ : Set (Fin n)` with a perfect matching has `Even n`. -/
theorem perfectMatchingProp.even_of_vertexSet_eq_univ {n : ℕ} {G : Graph (Fin n) ℕ}
    (hG : perfectMatchingProp G) (hV : V(G) = Set.univ) : Even n := by
  obtain ⟨M, hM⟩ := hG
  have hM' := (isPerfectMatching_def.mp hM).1
  have hspan := (hM'.isPerfectMatching_iff_matchingSubgraph_spanning).mp hM
  have hsupp : G.matchingSupport M = Set.univ := by
    rw [← vertexSet_matchingSubgraph, hspan.vertexSet_eq, hV]
  have hcard : (G.matchingSupport M).ncard = n := by rw [hsupp, Set.ncard_univ, Nat.card_fin]
  have h2 := ncard_matchingSupport_of_isMatching hM'; exact ⟨M.ncard, by omega⟩

/-- Every perfect matching on a finite-edge multigraph forces minimum degree at least `1`. -/
theorem perfectMatchingProp.minDegreeProp_one {n : ℕ} {G : Graph (Fin n) ℕ} [Finite E(G)]
    (hG : perfectMatchingProp G) : minDegreeProp 1 G := by
  obtain ⟨M, hM⟩ := hG; intro v hv
  obtain ⟨e, _, hev⟩ := (isPerfectMatching_def.mp hM).2 ⟨v, hv⟩
  rw [G.degree_eq_ncard_add_ncard_of_finite]
  have h1 : 1 ≤ (G.incidenceSet v).ncard :=
    Nat.succ_le_of_lt ((Set.ncard_pos (G.finite_incidenceSet v)).mpr ⟨e.1, hev⟩)
  omega
/-- On a finite-edge multigraph with `V(G) = Set.univ`, `perfectMatchingProp G` implies
`n ≤ 2 * E(G).ncard`. -/
theorem perfectMatchingProp.le_two_mul_ncard_edgeSet {n : ℕ} {G : Graph (Fin n) ℕ}
    [Finite E(G)] (hG : perfectMatchingProp G) (hV : V(G) = Set.univ) : n ≤ 2 * E(G).ncard := by
  simpa only [one_mul] using minDegreeProp_mul_le_two_mul_ncard_edgeSet hG.minDegreeProp_one hV
/-- On a finite-edge multigraph, `nearPerfectMatchingProp G` implies `n / 2 ≤ E(G).ncard`. -/
theorem nearPerfectMatchingProp.div_two_le_ncard_edgeSet {n : ℕ} {G : Graph (Fin n) ℕ}
    [Finite E(G)] (hG : nearPerfectMatchingProp G) : n / 2 ≤ E(G).ncard := by
  obtain ⟨M, hM, hcard⟩ := hG; rw [ncard_matchingSupport_of_isMatching hM] at hcard
  have hMle : M.ncard ≤ E(G).ncard := by
    rw [← Set.ncard_image_of_injective M Subtype.val_injective]
    exact Set.ncard_le_ncard ((Set.image_subset_range _ _).trans (by simp))
      (Set.finite_coe_iff.mp inferInstance)
  omega

/-- When `Even n` and `V(G) = Set.univ`, `nearPerfectMatchingProp G ↔ perfectMatchingProp G`. -/
theorem nearPerfectMatchingProp_iff_perfectMatchingProp_of_even {n : ℕ} {G : Graph (Fin n) ℕ}
    (hn : Even n) (hV : V(G) = Set.univ) :
    nearPerfectMatchingProp G ↔ perfectMatchingProp G := by
  have h2n : 2 * (n / 2) = n := by obtain ⟨m, rfl⟩ := hn; omega
  refine ⟨fun ⟨M, hM, hcard⟩ ↦ ?_, fun ⟨M, hM⟩ ↦ ?_⟩
  · rw [h2n] at hcard
    have huniv : G.matchingSupport M = Set.univ :=
      Set.eq_of_subset_of_ncard_le (Set.subset_univ _)
        (by simpa [Set.ncard_univ, Nat.card_fin] using hcard) (Set.toFinite _)
    exact ⟨M, isPerfectMatching_def.mpr
      ⟨hM, fun x ↦ mem_matchingSupport.mp (huniv ▸ Set.mem_univ x.1)⟩⟩
  · have hM' := (isPerfectMatching_def.mp hM).1
    have hspan := (hM'.isPerfectMatching_iff_matchingSubgraph_spanning).mp hM
    have hsupp : G.matchingSupport M = Set.univ := by
      rw [← vertexSet_matchingSubgraph, hspan.vertexSet_eq, hV]
    refine ⟨M, hM', ?_⟩; rw [h2n, hsupp, Set.ncard_univ, Nat.card_fin]

/-- **Odd-Order Impossibility**: when `Odd n` and `V(G) = Set.univ`, `G` has no perfect matching. -/
theorem not_perfectMatchingProp_of_odd {n : ℕ} {G : Graph (Fin n) ℕ} (hn : Odd n)
    (hV : V(G) = Set.univ) : ¬perfectMatchingProp G :=
  fun hG ↦ Nat.not_even_iff_odd.mpr hn (hG.even_of_vertexSet_eq_univ hV)
/-- **Erratum 2 (Finite-Horizon)**: when `Odd n` and `q > 0`,
`hatTau perfectMatchingProp q n k = ⊤`. -/
theorem hatTau_perfectMatchingProp_odd_eq_top {n : ℕ} [NeZero n] (hn : Odd n) (k : ℕ) {q : ℝ}
    (hq : 0 < q) : hatTau perfectMatchingProp q n k = ⊤ := by
  rw [hatTau_eq_top_iff]; intro S t
  have hemp : {hist : Fin t → Fin n × Fin n |
      perfectMatchingProp (semiRandomGraphOfHist hist)} = ∅ := by
    ext hist; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    exact not_perfectMatchingProp_of_odd hn (vertexSet_semiRandomGraphOfHist hist)
  rw [SemiRandomStrategy.probGraph_def, hemp, measureReal_empty]; exact hq
/-- **Erratum 2 (Asymptotic Disproof)**: `semiRandomTau perfectMatchingProp k = ⊤` for all `k`. -/
theorem semiRandomTau_perfectMatchingProp_eq_top (k : ℕ) :
    semiRandomTau perfectMatchingProp k = ⊤ := by
  rw [semiRandomTau_def, eq_top_iff]
  have hhalf : (1 / 2 : ℝ) ∈ Set.Ioo (0 : ℝ) 1 := by norm_num
  refine le_trans ?_ (le_biSup (fun q ↦
    Filter.limsup (fun n ↦ normHatTau perfectMatchingProp q n k) Filter.atTop) hhalf)
  refine le_limsup_of_frequently_le ?_; rw [Filter.frequently_atTop]; intro N
  refine ⟨2 * N + 1, by omega, ?_⟩; let _ : NeZero (2 * N + 1) := ⟨by omega⟩
  rw [normHatTau_eq, hatTau_perfectMatchingProp_odd_eq_top ⟨N, rfl⟩ k (by norm_num),
    ENat.toENNReal_top, ENNReal.top_div_of_ne_top (ENNReal.natCast_ne_top _)]

/-- On even orders `2 * m`, `normHatTau` of `nearPerfectMatchingProp` and `perfectMatchingProp`
coincide. -/
theorem normHatTau_nearPerfectMatchingProp_even (q : ℝ) (m k : ℕ) :
    normHatTau nearPerfectMatchingProp q (2 * m) k =
      normHatTau perfectMatchingProp q (2 * m) k := by
  rcases Nat.eq_zero_or_pos m with rfl | hm; · simp
  let _ : NeZero (2 * m) := ⟨by omega⟩; have heven : Even (2 * m) := ⟨m, by omega⟩
  have hprob : ∀ (S : SemiRandomStrategy (2 * m) k) (t : ℕ),
      S.probGraph nearPerfectMatchingProp t = S.probGraph perfectMatchingProp t := fun S t ↦ by
    rw [SemiRandomStrategy.probGraph_def, SemiRandomStrategy.probGraph_def]; congr 2; ext hist
    exact nearPerfectMatchingProp_iff_perfectMatchingProp_of_even heven
      (vertexSet_semiRandomGraphOfHist hist)
  have hhat : hatTau nearPerfectMatchingProp q (2 * m) k =
      hatTau perfectMatchingProp q (2 * m) k := by simp_rw [hatTau_def, strategyHatTau_def, hprob]
  rw [normHatTau_eq, normHatTau_eq, hhat]
/-- Along even orders, `evenSemiRandomTau nearPerfectMatchingProp k` equals
`evenSemiRandomTau perfectMatchingProp k`. -/
theorem evenSemiRandomTau_nearPerfectMatchingProp_eq (k : ℕ) :
    evenSemiRandomTau nearPerfectMatchingProp k = evenSemiRandomTau perfectMatchingProp k := by
  simp_rw [evenSemiRandomTau_def, normHatTau_nearPerfectMatchingProp_even]
/-- `evenSemiRandomTau (minDegreeProp 1) k ≤ evenSemiRandomTau perfectMatchingProp k`. -/
theorem evenSemiRandomTau_minDegreeProp_one_le_perfectMatchingProp (k : ℕ) :
    evenSemiRandomTau (minDegreeProp 1) k ≤ evenSemiRandomTau perfectMatchingProp k :=
  evenSemiRandomTau_anti_prop_of_spanning (fun _ _ _ hG ↦ hG.minDegreeProp_one) k
/-- Deterministic finite-horizon lower bound `n / 2 ≤ hatTau nearPerfectMatchingProp q n k`. -/
theorem le_hatTau_nearPerfectMatchingProp {n k : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q) :
    ((n / 2 : ℕ) : ℕ∞) ≤ hatTau nearPerfectMatchingProp q n k :=
  le_hatTau_of_ncard_edgeSet_ge hq fun _ _ _ hG ↦ hG.div_two_le_ncard_edgeSet
/-- Deterministic asymptotic lower bound `1 / 2 ≤ evenSemiRandomTau perfectMatchingProp k`. -/
theorem le_evenSemiRandomTau_perfectMatchingProp (k : ℕ) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ evenSemiRandomTau perfectMatchingProp k := by
  simpa only [Nat.cast_one, one_div] using (le_evenSemiRandomTau_minDegreeProp 1 k).trans
    (evenSemiRandomTau_minDegreeProp_one_le_perfectMatchingProp k)
/-- Deterministic asymptotic lower bound `1 / 2 ≤ semiRandomTau nearPerfectMatchingProp k`. -/
theorem le_semiRandomTau_nearPerfectMatchingProp (k : ℕ) :
    ENNReal.ofReal (1 / 2 : ℝ) ≤ semiRandomTau nearPerfectMatchingProp k :=
  (le_evenSemiRandomTau_perfectMatchingProp k).trans
    ((evenSemiRandomTau_nearPerfectMatchingProp_eq k).symm.trans_le
      (evenSemiRandomTau_le_semiRandomTau nearPerfectMatchingProp k))

/-- Multigraph property `HAM`: existence of a cycle visiting every actual vertex of `G`. -/
def hamiltonianProp ⦃n : ℕ⦄ (G : Graph (Fin n) ℕ) : Prop :=
  ∃ x ∈ V(G), ∃ p : G.Walk x x, p.IsCycle ∧ ∀ v ∈ V(G), v ∈ p.support
/-- Unfolding characterization of `hamiltonianProp`. -/
theorem hamiltonianProp_def {n : ℕ} (G : Graph (Fin n) ℕ) :
    hamiltonianProp G ↔
      ∃ x ∈ V(G), ∃ p : G.Walk x x, p.IsCycle ∧ ∀ v ∈ V(G), v ∈ p.support := (Iff.rfl)
/-- Spanning-subgraph monotonicity of `hamiltonianProp`. -/
theorem hamiltonianProp.mono {n : ℕ} {G H : Graph (Fin n) ℕ} (hGH : G ≤s H)
    (hG : hamiltonianProp G) : hamiltonianProp H := by
  obtain ⟨x, hx, p, hp, hsupp⟩ := hG
  refine ⟨x, hGH.vertexSet_eq ▸ hx, p.mapLe hGH.le, (Walk.isCycle_mapLe hGH.le p).mpr hp, ?_⟩
  intro v hv; rw [Walk.support_mapLe_eq_support]; exact hsupp v (hGH.vertexSet_eq.symm ▸ hv)
/-- `hamiltonianProp` is a monotone multigraph property. -/
theorem isMonotoneGraphProp_hamiltonianProp : IsMonotoneGraphProp hamiltonianProp :=
  (isMonotoneGraphProp_def _).mpr fun _ _ _ _ hGH hG ↦ hG.mono hGH

private theorem exists_mem_edges_mem_edgeCut_of_support {n : ℕ} {G : Graph (Fin n) ℕ}
    {a b : Fin n} (w : G.Walk a b) (S : Set (Fin n))
    (h₁ : ∃ z₁ ∈ w.support, z₁ ∈ S) (h₂ : ∃ z₂ ∈ w.support, z₂ ∉ S) :
    ∃ f ∈ w.edges, f ∈ G.edgeCut S := by
  induction w with
  | nil =>
    obtain ⟨z₁, hz₁, hz₁S⟩ := h₁; obtain ⟨z₂, hz₂, hz₂S⟩ := h₂
    simp only [Walk.support_nil, List.mem_singleton] at hz₁ hz₂
    subst hz₁; subst hz₂; exact (hz₂S hz₁S).elim
  | @cons a c b e he w' ih =>
    by_cases hiff : a ∈ S ↔ c ∈ S
    · obtain ⟨f, hf_edges, hf_cut⟩ := ih
        (by
          obtain ⟨z₁, hz₁, hz₁S⟩ := h₁
          rw [Walk.support_cons, List.mem_cons] at hz₁
          rcases hz₁ with rfl | hz₁
          exacts [⟨c, w'.start_mem_support, hiff.mp hz₁S⟩, ⟨z₁, hz₁, hz₁S⟩])
        (by
          obtain ⟨z₂, hz₂, hz₂S⟩ := h₂
          rw [Walk.support_cons, List.mem_cons] at hz₂
          rcases hz₂ with rfl | hz₂
          exacts [⟨c, w'.start_mem_support, fun hcS ↦ hz₂S (hiff.mpr hcS)⟩, ⟨z₂, hz₂, hz₂S⟩])
      exact ⟨f, by rw [Walk.edges_cons]; exact List.mem_cons_of_mem _ hf_edges, hf_cut⟩
    · exact ⟨e, by simp, he.mem_edgeCut_iff.mpr (by tauto)⟩

/-- Every Hamiltonian multigraph with finitely many edges has minimum valency at least `2`. -/
theorem hamiltonianProp.minDegreeProp_two {n : ℕ} {G : Graph (Fin n) ℕ} [Finite E(G)]
    (hG : hamiltonianProp G) : minDegreeProp 2 G := by
  obtain ⟨x, _, p, hp, hsupp⟩ := hG
  intro v hv
  have hvp : v ∈ p.support := hsupp v hv
  by_cases hall : ∀ u ∈ p.support, u = v
  · cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | @cons _ y _ e he r =>
      have hxv : x = v := hall x (by simp)
      have hyv : y = v := hall y (by
        rw [Walk.support_cons]; exact List.mem_cons_of_mem _ r.start_mem_support)
      have heloop : G.IsLoopAt e v := by rw [hxv, hyv] at he; exact he
      have h1 : 1 ≤ (G.incidenceSet v).ncard :=
        Nat.succ_le_of_lt ((Set.ncard_pos (G.finite_incidenceSet v)).mpr ⟨e, heloop.inc_left⟩)
      have h2 : 1 ≤ (G.loopSet v).ncard :=
        Nat.succ_le_of_lt ((Set.ncard_pos (G.finite_loopSet v)).mpr ⟨e, heloop⟩)
      rw [G.degree_eq_ncard_add_ncard_of_finite]; omega
  · simp only [not_forall] at hall
    obtain ⟨u, hu_supp, huv⟩ := hall
    obtain ⟨f₀, hf₀_edges, hf₀_cut⟩ :=
      exists_mem_edges_mem_edgeCut_of_support p {v} ⟨v, hvp, rfl⟩ ⟨u, hu_supp, huv⟩
    have hpos : 1 ≤ ({f | f ∈ p.edges} ∩ G.edgeCut {v}).ncard :=
      Nat.succ_le_of_lt ((Set.ncard_pos (p.finite_setOf_mem_edges_inter_edgeCut {v})).mpr
        ⟨f₀, hf₀_edges, hf₀_cut⟩)
    have hne1 := hp.ncard_setOf_mem_edges_inter_edgeCut_ne_one {v}
    have hsub : {f | f ∈ p.edges} ∩ G.edgeCut {v} ⊆ G.incidenceSet v := by
      rintro f ⟨_, hfcut⟩
      obtain ⟨u₁, _, hlink, hu₁, _⟩ := G.mem_edgeCut_iff.mp hfcut
      rw [Set.mem_singleton_iff] at hu₁; subst hu₁; exact hlink.inc_left
    have hinc2 : 2 ≤ (G.incidenceSet v).ncard :=
      (by omega : 2 ≤ ({f | f ∈ p.edges} ∩ G.edgeCut {v}).ncard).trans
        (Set.ncard_le_ncard hsub (G.finite_incidenceSet v))
    rw [G.degree_eq_ncard_add_ncard_of_finite]; omega

/-- Every finite-edge Hamiltonian multigraph on `Set.univ : Set (Fin n)` has at least `n` edges. -/
theorem hamiltonianProp.le_ncard_edgeSet {n : ℕ} {G : Graph (Fin n) ℕ} [Finite E(G)]
    (hG : hamiltonianProp G) (hV : V(G) = Set.univ) : n ≤ E(G).ncard := by
  have h := minDegreeProp_mul_le_two_mul_ncard_edgeSet hG.minDegreeProp_two hV; omega
/-- Deterministic finite-horizon lower bound `n ≤ hatTau hamiltonianProp q n k` for `q > 0`. -/
theorem le_hatTau_hamiltonianProp {n k : ℕ} [NeZero n] {q : ℝ} (hq : 0 < q) :
    (n : ℕ∞) ≤ hatTau hamiltonianProp q n k :=
  le_hatTau_of_ncard_edgeSet_ge hq fun _ _ hV hG ↦ hG.le_ncard_edgeSet hV
/-- Lower bound `hatTau (minDegreeProp 2) q n k ≤ hatTau hamiltonianProp q n k`. -/
theorem hatTau_minDegreeProp_two_le_hamiltonianProp (q : ℝ) (n k : ℕ) [NeZero n] :
    hatTau (minDegreeProp 2) q n k ≤ hatTau hamiltonianProp q n k :=
  hatTau_anti_prop_of_spanning (fun _ _ _ hG ↦ hG.minDegreeProp_two) q n k
/-- Lower bound `semiRandomTau (minDegreeProp 2) k ≤ semiRandomTau hamiltonianProp k`. -/
theorem semiRandomTau_minDegreeProp_two_le_hamiltonianProp (k : ℕ) :
    semiRandomTau (minDegreeProp 2) k ≤ semiRandomTau hamiltonianProp k :=
  semiRandomTau_anti_prop_of_spanning (fun _ _ _ hG ↦ hG.minDegreeProp_two) k
/-- Lower bound `evenSemiRandomTau (minDegreeProp 2) k ≤ evenSemiRandomTau hamiltonianProp k`. -/
theorem evenSemiRandomTau_minDegreeProp_two_le_hamiltonianProp (k : ℕ) :
    evenSemiRandomTau (minDegreeProp 2) k ≤ evenSemiRandomTau hamiltonianProp k :=
  evenSemiRandomTau_anti_prop_of_spanning (fun _ _ _ hG ↦ hG.minDegreeProp_two) k
/-- Trivial asymptotic lower bound `1 ≤ evenSemiRandomTau hamiltonianProp k`. -/
theorem one_le_evenSemiRandomTau_hamiltonianProp (k : ℕ) :
    (1 : ℝ≥0∞) ≤ evenSemiRandomTau hamiltonianProp k := by
  have h2 := (le_evenSemiRandomTau_minDegreeProp 2 k).trans
    (evenSemiRandomTau_minDegreeProp_two_le_hamiltonianProp k)
  norm_num at h2; exact h2
/-- Trivial asymptotic lower bound `1 ≤ semiRandomTau hamiltonianProp k`. -/
theorem one_le_semiRandomTau_hamiltonianProp (k : ℕ) :
    (1 : ℝ≥0∞) ≤ semiRandomTau hamiltonianProp k :=
  (one_le_evenSemiRandomTau_hamiltonianProp k).trans
    (evenSemiRandomTau_le_semiRandomTau hamiltonianProp k)

private def toSimpleGraphWalkOfIsPath {n : ℕ} {G : Graph (Fin n) ℕ} :
    {u w : Fin n} → (r : G.Walk u w) → r.IsPath → (hu : u ∈ V(G)) → (hw : w ∈ V(G)) →
      G.toSimpleGraph.Walk ⟨u, hu⟩ ⟨w, hw⟩
  | _, _, .nil, _, _, _ => .nil
  | _, _, @Walk.cons _ _ _ a y _ e he r', hr, hu, hw =>
      have hr' := (Walk.isPath_cons e he r').mp hr
      have hne : (⟨a, hu⟩ : V(G)) ≠ ⟨y, he.right_mem⟩ := fun h ↦ by
        have hay : a = y := congrArg Subtype.val h
        subst hay; exact hr'.2 r'.start_mem_support
      .cons (Eq.mpr (G.toSimpleGraph_adj _ _) ⟨hne, e, he⟩)
        (toSimpleGraphWalkOfIsPath r' hr'.1 he.right_mem hw)

private theorem support_toSimpleGraphWalkOfIsPath {n : ℕ} {G : Graph (Fin n) ℕ} {u w : Fin n}
    (r : G.Walk u w) (hr : r.IsPath) (hu : u ∈ V(G)) (hw : w ∈ V(G)) :
    (toSimpleGraphWalkOfIsPath r hr hu hw).support.map Subtype.val = r.support := by
  induction r with
  | nil => rw [toSimpleGraphWalkOfIsPath, SimpleGraph.Walk.support_nil, Walk.support_nil]; rfl
  | cons e he r' ih =>
    rw [toSimpleGraphWalkOfIsPath, SimpleGraph.Walk.support_cons, List.map_cons, Walk.support_cons,
      ih ((Walk.isPath_cons e he r').mp hr).1 he.right_mem hw]

private theorem length_toSimpleGraphWalkOfIsPath {n : ℕ} {G : Graph (Fin n) ℕ} {u w : Fin n}
    (r : G.Walk u w) (hr : r.IsPath) (hu : u ∈ V(G)) (hw : w ∈ V(G)) :
    (toSimpleGraphWalkOfIsPath r hr hu hw).length = r.length := by
  induction r with
  | nil => rw [toSimpleGraphWalkOfIsPath, SimpleGraph.Walk.length_nil, Walk.length_nil]
  | cons e he r' ih =>
    rw [toSimpleGraphWalkOfIsPath, SimpleGraph.Walk.length_cons, Walk.length_cons,
      ih ((Walk.isPath_cons e he r').mp hr).1 he.right_mem hw]

private theorem not_mem_edges_of_isPath_of_two_le_length {V : Type*} {H : SimpleGraph V}
    {a b : V} (hab : a ≠ b) (qr : H.Walk b a) (hpath : qr.IsPath) (hlen : 2 ≤ qr.length) :
    s(a, b) ∉ qr.edges := by
  cases qr with
  | nil => simp only [SimpleGraph.Walk.length_nil] at hlen; omega
  | @cons _ z _ h₁ qr' =>
    simp only [SimpleGraph.Walk.edges_cons, List.mem_cons, not_or]
    have hcons := (SimpleGraph.Walk.cons_isPath_iff h₁ qr').mp hpath
    refine ⟨fun hsym ↦ ?_, fun hmem ↦
      hcons.2 (qr'.fst_mem_support_of_mem_edges (Sym2.eq_swap ▸ hmem))⟩
    rcases Sym2.eq_iff.mp hsym with ⟨hab', _⟩ | ⟨haz, _⟩
    · exact hab hab'
    · subst haz; have hnil := (SimpleGraph.Walk.isPath_iff_nil.mp hcons.1).eq_nil; subst hnil
      simp only [SimpleGraph.Walk.length_cons, SimpleGraph.Walk.length_nil] at hlen; omega

private theorem mem_edges_of_mem_liftToGraph_edges {n : ℕ} {G : Graph (Fin n) ℕ} {u w : V(G)}
    (q : G.toSimpleGraph.Walk u w) {e : ℕ} {a b : V(G)}
    (he : e ∈ q.liftToGraph.edges) (hab : G.IsLink e a.1 b.1) : s(a, b) ∈ q.edges := by
  induction q with
  | nil => simp at he
  | @cons u z _ h q' ih =>
    simp only [SimpleGraph.Walk.liftToGraph_cons, Walk.edges_cons, List.mem_cons,
      SimpleGraph.Walk.edges_cons] at he ⊢
    rcases he with rfl | he'
    · left
      rcases hab.eq_and_eq_or_eq_and_eq (Classical.choose_spec h.2) with ⟨hx, hy⟩ | ⟨hx, hy⟩
      exacts [Sym2.eq_iff.mpr (Or.inl ⟨Subtype.ext hx, Subtype.ext hy⟩),
        Sym2.eq_iff.mpr (Or.inr ⟨Subtype.ext hx, Subtype.ext hy⟩)]
    · exact Or.inr (ih he')

/-- **Multigraph--SimpleGraph Hamiltonian Equivalence**: for `3 ≤ n` and `V(G) = Set.univ`,
`hamiltonianProp G` holds iff `G.toSimpleGraph.IsHamiltonian`. -/
theorem hamiltonianProp_iff_toSimpleGraph_isHamiltonian {n : ℕ} {G : Graph (Fin n) ℕ}
    [Fintype V(G)] (hn : 3 ≤ n) (hV : V(G) = Set.univ) :
    hamiltonianProp G ↔ G.toSimpleGraph.IsHamiltonian := by
  have hcardV : Fintype.card V(G) = n := by
    rw [Fintype.card_eq_nat_card, hV, Nat.card_coe_set_eq, Set.ncard_univ, Nat.card_fin]
  refine ⟨?_, fun hHam ↦ ?_⟩
  · rintro ⟨x, hx, p, hp, hsupp⟩
    cases p with
    | nil => exact (hp.ne_nil rfl).elim
    | @cons _ y _ e he r =>
      obtain ⟨hr, _⟩ := (Walk.cons_isCycle_iff e he r).mp hp
      have hmem_r : ∀ v : Fin n, v ∈ r.support := fun v ↦ by
        have hvp := hsupp v (hV ▸ Set.mem_univ v); rw [Walk.support_cons, List.mem_cons] at hvp
        rcases hvp with rfl | hv'; exacts [r.end_mem_support, hv']
      have htoFin : r.support.toFinset = Finset.univ :=
        Finset.eq_univ_iff_forall.mpr fun v ↦ List.mem_toFinset.mpr (hmem_r v)
      have hlen_supp : r.support.length = n := by
        rw [← List.toFinset_card_of_nodup ((Walk.isPath_def r).mp hr), htoFin, Finset.card_univ,
          Fintype.card_fin]
      have hlen_r : r.length = n - 1 := by have := r.length_support; omega
      have hxy : x ≠ y := by
        rintro rfl; have := Walk.length_eq_zero_iff.mpr ((Walk.isPath_iff_nil).mp hr); omega
      let x' : V(G) := ⟨x, hx⟩; let y' : V(G) := ⟨y, he.right_mem⟩
      have hadj : G.toSimpleGraph.Adj x' y' :=
        Eq.mpr (G.toSimpleGraph_adj _ _) ⟨fun h ↦ hxy (congrArg Subtype.val h), e, he⟩
      let qr : G.toSimpleGraph.Walk y' x' := toSimpleGraphWalkOfIsPath r hr he.right_mem hx
      have hqr_supp : qr.support.map Subtype.val = r.support :=
        support_toSimpleGraphWalkOfIsPath r hr he.right_mem hx
      have hqr_path : qr.IsPath :=
        SimpleGraph.Walk.IsPath.mk' ((hqr_supp ▸ (Walk.isPath_def r).mp hr).of_map _)
      have hqr_len : qr.length = n - 1 :=
        (length_toSimpleGraphWalkOfIsPath r hr he.right_mem hx).trans hlen_r
      have hnot_mem : s(x', y') ∉ qr.edges :=
        not_mem_edges_of_isPath_of_two_le_length hadj.ne qr hqr_path (by omega)
      have hq_cycle : (SimpleGraph.Walk.cons hadj qr).IsCycle :=
        (SimpleGraph.Walk.cons_isCycle_iff qr hadj).mpr ⟨hqr_path, hnot_mem⟩
      have hq_len : (SimpleGraph.Walk.cons hadj qr).length = Fintype.card V(G) := by
        simp only [SimpleGraph.Walk.length_cons, hqr_len, hcardV]; omega
      exact (SimpleGraph.Walk.isHamiltonianCycle_iff_isCycle_and_length_eq.mpr
        ⟨hq_cycle, hq_len⟩).isHamiltonian
  · obtain ⟨a, q, hq⟩ := hHam (by omega)
    refine ⟨a.1, a.2, q.liftToGraph, ?_, fun v hv ↦ ?_⟩
    · cases q with
      | nil => exact (hq.ne_nil rfl).elim
      | @cons _ b _ hadj r =>
        obtain ⟨hr_path, hnot_edges⟩ := (SimpleGraph.Walk.cons_isCycle_iff r hadj).mp hq.isCycle
        rw [SimpleGraph.Walk.liftToGraph_cons, Walk.cons_isCycle_iff]
        exact ⟨(SimpleGraph.Walk.isPath_liftToGraph_iff r).mpr hr_path, fun he_mem ↦
          hnot_edges (mem_edges_of_mem_liftToGraph_edges r he_mem (Classical.choose_spec hadj.2))⟩
    · rw [SimpleGraph.Walk.support_liftToGraph, List.mem_map]
      exact ⟨⟨v, hv⟩, hq.mem_support ⟨v, hv⟩, rfl⟩

end CanonicalProperties

/-! ### Non-Vacuity Benchmark Examples -/

section Benchmarks

/-- Concrete non-vacuity witness on `Fin 2`: a single nonloop edge `fun _ ↦ (0, 1)` simultaneously
satisfies `minDegreeProp 1`, `perfectMatchingProp`, and `nearPerfectMatchingProp`. -/
theorem semiRandomGraphOfHist_fin_two_benchmark :
    let hist : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
    let G := semiRandomGraphOfHist hist
    minDegreeProp 1 G ∧ perfectMatchingProp G ∧ nearPerfectMatchingProp G := by
  dsimp only
  let hist : Fin 1 → Fin 2 × Fin 2 := fun _ ↦ (0, 1)
  have hpm : perfectMatchingProp (semiRandomGraphOfHist hist) := by
    refine ⟨Set.univ, isPerfectMatching_def.mpr ⟨isMatching_def.mpr ⟨?_, ?_⟩, ?_⟩⟩
    · intro e _ x hloop
      obtain ⟨_, hsym⟩ := (isLink_semiRandomGraphOfHist hist).mp hloop
      rcases Sym2.eq_iff.mp hsym with ⟨h0, h1⟩ | ⟨h0, h1⟩ <;>
        (simp only [hist] at h0 h1; rw [← h0] at h1; exact Fin.zero_ne_one h1.symm)
    · intro e _ f _ hef _ _
      exact hef (Subtype.ext (by
        have he := e.2; have hf := f.2
        simp only [edgeSet_semiRandomGraphOfHist, Set.mem_ofPred_eq] at he hf; omega))
    · rintro ⟨v, _⟩
      refine ⟨⟨0, by simp⟩, Set.mem_univ _, ?_⟩
      fin_cases v
      · exact ⟨1, (isLink_semiRandomGraphOfHist hist).mpr ⟨Nat.zero_lt_one, by simp [hist]⟩⟩
      · exact ⟨0, (isLink_semiRandomGraphOfHist hist).mpr
          ⟨Nat.zero_lt_one, by simp [hist, Sym2.eq_swap]⟩⟩
  exact ⟨hpm.minDegreeProp_one, hpm,
    (nearPerfectMatchingProp_iff_perfectMatchingProp_of_even ⟨1, rfl⟩
      (vertexSet_semiRandomGraphOfHist hist)).mpr hpm⟩

/-- Concrete non-vacuity witness on `Fin 3`: the 3-cycle history `![(0, 1), (1, 2), (2, 0)]`
satisfies `hamiltonianProp`, `minDegreeProp 2`, and `G.toSimpleGraph.IsHamiltonian`. -/
theorem semiRandomGraphOfHist_fin_three_hamiltonian_benchmark :
    let hist : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)]
    let G := semiRandomGraphOfHist hist
    hamiltonianProp G ∧ minDegreeProp 2 G ∧ G.toSimpleGraph.IsHamiltonian := by
  dsimp only
  let hist : Fin 3 → Fin 3 × Fin 3 := ![(0, 1), (1, 2), (2, 0)]
  let G := semiRandomGraphOfHist hist
  have h01 : G.IsLink 0 0 1 := (isLink_semiRandomGraphOfHist hist).mpr ⟨by omega, by simp [hist]⟩
  have h12 : G.IsLink 1 1 2 := (isLink_semiRandomGraphOfHist hist).mpr ⟨by omega, by simp [hist]⟩
  have h20 : G.IsLink 2 2 0 := (isLink_semiRandomGraphOfHist hist).mpr ⟨by omega, by simp [hist]⟩
  let p : G.Walk 0 0 := .cons 0 h01 (.cons 1 h12 (.cons 2 h20 .nil))
  have hham : hamiltonianProp G := by
    refine ⟨0, by simp [G], p, ?_, fun v _ ↦ ?_⟩
    · rw [Walk.cons_isCycle_iff]
      refine ⟨?_, by simp [Walk.edges_cons, Walk.edges_nil]⟩
      rw [Walk.isPath_def]; simp [Walk.support_cons, Walk.support_nil]
    · fin_cases v <;> simp [p, Walk.support_cons]
  exact ⟨hham, hham.minDegreeProp_two,
    (hamiltonianProp_iff_toSimpleGraph_isHamiltonian (by omega)
      (vertexSet_semiRandomGraphOfHist hist)).mp hham⟩

end Benchmarks


end Papers.arxiv_2302_13330
