module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu
   Besançon, Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic
   Abstract Branching Model", arXiv:2312.07041 (v1), https://arxiv.org/abs/2312.07041v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2312_07041.Assumptions
public import Papers.arxiv_2312_07041.PandoraMVB

/-!
# Minimum Known Depth and Proposition 1 (Nodes Used)

This module formalizes the first part of Section 4.2 of Mexi, Shamsi,
Besançon, and Le Bodic (`arXiv:2312.07041v1`) on top of `Papers.arxiv_2312_07041.Assumptions`
and `Papers.arxiv_2312_07041.PandoraMVB` under standard Lean axioms:

- **Minimum known depth**: `minKnownSymDepth` (`ℕ∞`) and `minKnownDepthNat` (`ℕ`), set
  monotone/insertion laws, finiteness and positivity when a positive-gain variable is known,
  attainment by a variable in `S`, equivalence between minimizing depth and maximizing geometric
  mean dual gain, and finite-candidate attainment (`exists_mem_finset_maximizing_geomMeanGain`).
- **Proposition 1 (minimum nodes used after `i` SB iterations)**: `nodesUsedFormula`
  (`2 ^ (d* + 1) - 1 + 2 * i`), exact `ℕ∞` and `ℕ`-infimum identities under `AssumptionA0` and
  `AssumptionA1`, direct `PVBStrategy.sbRestartThen` lower bounds and optimal SVB-tree attainment,
  and strict dominance over blind branching at `i = 0` when `0 < i`.

## Main declarations

- **Minimum known depth**: `minKnownSymDepth`, `minKnownDepthNat`, `minKnownSymDepth_empty`,
  `minKnownSymDepth_singleton`, `minKnownSymDepth_le_of_mem`, `le_minKnownSymDepth_iff`,
  `minKnownSymDepth_anti_set`, `minKnownSymDepth_insert`,
  `minKnownSymDepth_ne_top_of_exists_pos`, `coe_minKnownDepthNat_eq`, `one_le_minKnownDepthNat`,
  `minKnownDepthNat_of_nonpos`, `minKnownDepthNat_anti_set`,
  `minKnownDepthNat_le_svbDepthNat_of_mem`,
  `minKnownSymDepth_eq_of_forall_geomMeanGain_le`,
  `minKnownDepthNat_eq_svbDepthNat_of_forall_geomMeanGain_le`,
  `exists_mem_svbDepthNat_eq_minKnownDepthNat`, `exists_mem_finset_maximizing_geomMeanGain`.
- **Minimum nodes used (Proposition 1)**: `nodesUsedFormula`, `nodesUsedFormula_mono_depth`,
  `nodesUsedFormula_strictMono_iter`, `one_le_nodesUsedFormula`,
  `minMVBSize_add_two_mul_eq_nodesUsedFormula`,
  `nonempty_nodesUsed_set_of_assumptionA0_of_assumptionA1`, `sInf_nodesUsed_eq_nodesUsedFormula`,
  `nodesUsedFormula_le_nodesUsed_sbRestartThen`,
  `exists_optimal_svbTree_sbRestartThen_closesWithin`, `nodesUsed_ofTree_lt_sbRestartThen_of_pos`.

## Source correspondence

Corresponds to `arXiv:2312.07041v1` (`dynamiclookahead.tex`),
Section 4.2:
- Minimum known depth `d^*_i` and gain-depth equivalence: `minKnownSymDepth`, `minKnownDepthNat`,
  `minKnownDepthNat_eq_svbDepthNat_of_forall_geomMeanGain_le`.
- Proposition 1 (`t_i(G) = 2^{d^*_i + 1} - 1 + 2i`): `nodesUsedFormula`,
  `minMVBSize_add_two_mul_eq_nodesUsedFormula`, `sInf_nodesUsed_eq_nodesUsedFormula`,
  `exists_optimal_svbTree_sbRestartThen_closesWithin`, `nodesUsed_ofTree_lt_sbRestartThen_of_pos`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

/-! ### Minimum Known Depth at Iteration `i` -/

section MinKnownDepth

variable {V : Type*}

/-- Minimum extended symmetric SVB depth `⨅ j ∈ S, svbSymDepth G (geomMeanGain l r j)` over the
set `S` of variables with revealed dual gains (`⊤` if `S = ∅`, or if `G > 0` and no variable in
`S` has positive geometric mean dual gain). -/
def minKnownSymDepth (l r : V → ℝ) (G : ℝ) (S : Set V) : ℕ∞ :=
  ⨅ j ∈ S, svbSymDepth G (geomMeanGain l r j)

/-- Definitional unfolding of `minKnownSymDepth`. -/
theorem minKnownSymDepth_def (l r : V → ℝ) (G : ℝ) (S : Set V) :
    minKnownSymDepth l r G S = ⨅ j ∈ S, svbSymDepth G (geomMeanGain l r j) := by
  rfl

/-- Natural-number minimum known depth `d*` over `S` (`0` when `minKnownSymDepth = ⊤`). -/
def minKnownDepthNat (l r : V → ℝ) (G : ℝ) (S : Set V) : ℕ :=
  (minKnownSymDepth l r G S).toNat

/-- Definitional unfolding of `minKnownDepthNat`. -/
theorem minKnownDepthNat_def (l r : V → ℝ) (G : ℝ) (S : Set V) :
    minKnownDepthNat l r G S = (minKnownSymDepth l r G S).toNat := by
  rfl

/-- On the empty set of revealed variables, `minKnownSymDepth` is `⊤`. -/
@[simp, grind =]
theorem minKnownSymDepth_empty (l r : V → ℝ) (G : ℝ) :
    minKnownSymDepth l r G ∅ = ⊤ := by
  simp [minKnownSymDepth_def]

/-- On a singleton `{j}`, `minKnownSymDepth` equals `svbSymDepth G (geomMeanGain l r j)`. -/
@[simp, grind =]
theorem minKnownSymDepth_singleton (l r : V → ℝ) (G : ℝ) (j : V) :
    minKnownSymDepth l r G {j} = svbSymDepth G (geomMeanGain l r j) := by
  simp [minKnownSymDepth_def]

/-- Any candidate `j ∈ S` upper-bounds `minKnownSymDepth l r G S`. -/
theorem minKnownSymDepth_le_of_mem {l r : V → ℝ} {G : ℝ} {S : Set V} {j : V} (hj : j ∈ S) :
    minKnownSymDepth l r G S ≤ svbSymDepth G (geomMeanGain l r j) := by
  rw [minKnownSymDepth_def]
  exact iInf₂_le j hj

/-- Universal lower-bound characterization of `minKnownSymDepth`. -/
theorem le_minKnownSymDepth_iff {l r : V → ℝ} {G : ℝ} {S : Set V} {m : ℕ∞} :
    m ≤ minKnownSymDepth l r G S ↔ ∀ j ∈ S, m ≤ svbSymDepth G (geomMeanGain l r j) := by
  simp [minKnownSymDepth_def]

/-- Enlarging the set of revealed variables can only decrease `minKnownSymDepth`. -/
theorem minKnownSymDepth_anti_set (l r : V → ℝ) (G : ℝ) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂) :
    minKnownSymDepth l r G S₂ ≤ minKnownSymDepth l r G S₁ :=
  le_minKnownSymDepth_iff.mpr fun _ hj ↦ minKnownSymDepth_le_of_mem (h hj)

/-- Inserting a newly revealed variable `j` into `S` takes the minimum of its symmetric SVB depth
with the prior `minKnownSymDepth`. -/
@[simp, grind =]
theorem minKnownSymDepth_insert (l r : V → ℝ) (G : ℝ) (j : V) (S : Set V) :
    minKnownSymDepth l r G (insert j S) =
      min (svbSymDepth G (geomMeanGain l r j)) (minKnownSymDepth l r G S) := by
  rw [minKnownSymDepth_def, minKnownSymDepth_def, iInf_insert]

/-- When at least one variable in `S` has strictly positive geometric mean dual gain,
`minKnownSymDepth l r G S` is finite (not `⊤`). -/
theorem minKnownSymDepth_ne_top_of_exists_pos {l r : V → ℝ} {G : ℝ} {S : Set V}
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    minKnownSymDepth l r G S ≠ ⊤ := by
  obtain ⟨j, hjS, hjpos⟩ := hpos
  refine ne_top_of_le_ne_top ?_ (minKnownSymDepth_le_of_mem hjS)
  by_cases hG : G ≤ 0
  · rw [svbSymDepth_of_nonpos hG]
    simp
  · push Not at hG
    rw [svbSymDepth_of_pos hG hjpos]
    exact ENat.natCast_ne_top _

/-- Coercing `minKnownDepthNat l r G S` back to `ℕ∞` recovers `minKnownSymDepth l r G S` whenever
a positive-gain candidate is known. -/
theorem coe_minKnownDepthNat_eq {l r : V → ℝ} {G : ℝ} {S : Set V}
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    ((minKnownDepthNat l r G S : ℕ) : ℕ∞) = minKnownSymDepth l r G S := by
  rw [minKnownDepthNat_def, ENat.natCast_toNat (minKnownSymDepth_ne_top_of_exists_pos hpos)]

/-- For strictly positive target gap `0 < G`, if `S` contains a positive-gain variable, then
`1 ≤ minKnownDepthNat l r G S`. -/
theorem one_le_minKnownDepthNat {l r : V → ℝ} {G : ℝ} (hG : 0 < G) {S : Set V}
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    1 ≤ minKnownDepthNat l r G S := by
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_one, coe_minKnownDepthNat_eq hpos,
    le_minKnownSymDepth_iff]
  exact fun j _ ↦ one_le_svbSymDepth hG (geomMeanGain l r j)

/-- For nonpositive target gap `G ≤ 0`, `minKnownDepthNat l r G S = 0` for every `S`. -/
theorem minKnownDepthNat_of_nonpos (l r : V → ℝ) {G : ℝ} (hG : G ≤ 0) (S : Set V) :
    minKnownDepthNat l r G S = 0 := by
  by_cases hS : S.Nonempty
  · obtain ⟨j, hj⟩ := hS
    have hsym0 : minKnownSymDepth l r G S = 0 :=
      le_antisymm ((minKnownSymDepth_le_of_mem hj).trans_eq (svbSymDepth_of_nonpos hG _)) zero_le
    rw [minKnownDepthNat_def, hsym0]
    rfl
  · rw [Set.not_nonempty_iff_eq_empty.mp hS, minKnownDepthNat_def, minKnownSymDepth_empty]
    rfl

/-- Enlarging the set of revealed variables can only decrease `minKnownDepthNat` once at least one
positive-gain candidate is already known in `S₁`. -/
theorem minKnownDepthNat_anti_set (l r : V → ℝ) (G : ℝ) {S₁ S₂ : Set V} (h : S₁ ⊆ S₂)
    (hpos : ∃ j ∈ S₁, 0 < geomMeanGain l r j) :
    minKnownDepthNat l r G S₂ ≤ minKnownDepthNat l r G S₁ := by
  have ⟨j, hjS₁, hjpos⟩ := hpos
  have hpos₂ : ∃ k ∈ S₂, 0 < geomMeanGain l r k := ⟨j, h hjS₁, hjpos⟩
  rw [← Nat.cast_le (α := ℕ∞), coe_minKnownDepthNat_eq hpos₂, coe_minKnownDepthNat_eq hpos]
  exact minKnownSymDepth_anti_set l r G h

/-- Any positive-gain candidate `j ∈ S` gives `minKnownDepthNat l r G S ≤ svbDepthNat G ...`. -/
theorem minKnownDepthNat_le_svbDepthNat_of_mem {l r : V → ℝ} {G : ℝ} {S : Set V} {j : V}
    (hj : j ∈ S) (hg : 0 < geomMeanGain l r j) :
    minKnownDepthNat l r G S ≤ svbDepthNat G (geomMeanGain l r j) := by
  by_cases hG : 0 < G
  · rw [← Nat.cast_le (α := ℕ∞), coe_minKnownDepthNat_eq ⟨j, hj, hg⟩, ← svbSymDepth_of_pos hG hg]
    exact minKnownSymDepth_le_of_mem hj
  · rw [minKnownDepthNat_of_nonpos l r (le_of_not_gt hG) S]
    exact Nat.zero_le _

/-- Minimizing symmetric SVB depth over `S` is attained by any variable `jStar ∈ S` maximizing
the geometric mean dual gain on `S` when `0 ≤ G`. -/
theorem minKnownSymDepth_eq_of_forall_geomMeanGain_le {l r : V → ℝ} {G : ℝ} {S : Set V}
    {jStar : V} (hjStar : jStar ∈ S) (hG : 0 ≤ G)
    (hmax : ∀ j ∈ S, geomMeanGain l r j ≤ geomMeanGain l r jStar) :
    minKnownSymDepth l r G S = svbSymDepth G (geomMeanGain l r jStar) :=
  le_antisymm (minKnownSymDepth_le_of_mem hjStar)
    (le_minKnownSymDepth_iff.mpr fun j hj ↦ svbSymDepth_anti_gain hG (hmax j hj))

/-- Equivalence of minimizing depth and maximizing geometric mean dual gain in `ℕ` for `0 < G`
and positive maximum gain. -/
theorem minKnownDepthNat_eq_svbDepthNat_of_forall_geomMeanGain_le {l r : V → ℝ} {G : ℝ}
    {S : Set V} {jStar : V} (hjStar : jStar ∈ S) (hG : 0 < G)
    (hg : 0 < geomMeanGain l r jStar)
    (hmax : ∀ j ∈ S, geomMeanGain l r j ≤ geomMeanGain l r jStar) :
    minKnownDepthNat l r G S = svbDepthNat G (geomMeanGain l r jStar) := by
  rw [minKnownDepthNat_def, minKnownSymDepth_eq_of_forall_geomMeanGain_le hjStar hG.le hmax,
    svbSymDepth_of_pos hG hg, ENat.toNat_natCast]

/-- Whenever `S` contains a positive-gain variable, some `jStar ∈ S` attains
`minKnownDepthNat l r G S` in `ℕ∞`. -/
theorem exists_mem_eq_minKnownSymDepth {l r : V → ℝ} {G : ℝ} {S : Set V}
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    ∃ jStar ∈ S, svbSymDepth G (geomMeanGain l r jStar) =
      ((minKnownDepthNat l r G S : ℕ) : ℕ∞) := by
  have hsym : minKnownSymDepth l r G S = ((minKnownDepthNat l r G S : ℕ) : ℕ∞) :=
    (coe_minKnownDepthNat_eq hpos).symm
  by_contra hne
  push Not at hne
  have hge : ((minKnownDepthNat l r G S + 1 : ℕ) : ℕ∞) ≤ minKnownSymDepth l r G S :=
    le_minKnownSymDepth_iff.mpr fun j hj ↦ Order.add_one_le_of_lt
      (lt_of_le_of_ne (hsym ▸ minKnownSymDepth_le_of_mem hj) (hne j hj).symm)
  have hlt := hge.trans_eq hsym
  rw [Nat.cast_le] at hlt
  omega

/-- Whenever `0 < G` and `S` contains a positive-gain variable, some `jStar ∈ S` with
`0 < geomMeanGain l r jStar` attains `svbDepthNat G (geomMeanGain l r jStar) = minKnownDepthNat`
in `ℕ`. -/
theorem exists_mem_svbDepthNat_eq_minKnownDepthNat {l r : V → ℝ} {G : ℝ} (hG : 0 < G) {S : Set V}
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    ∃ jStar ∈ S, 0 < geomMeanGain l r jStar ∧
      svbDepthNat G (geomMeanGain l r jStar) = minKnownDepthNat l r G S := by
  obtain ⟨jStar, hjStarS, hjStarEq⟩ := exists_mem_eq_minKnownSymDepth hpos
  have hgpos : 0 < geomMeanGain l r jStar := by
    by_contra hg
    push Not at hg
    rw [svbSymDepth_of_gain_nonpos hG hg] at hjStarEq
    exact ENat.top_ne_natCast _ hjStarEq
  refine ⟨jStar, hjStarS, hgpos,
    Nat.cast_injective ((svbSymDepth_of_pos hG hgpos).symm.trans hjStarEq)⟩

/-- On any finite set `S : Finset V` containing at least one positive-gain candidate, there
exists `jStar ∈ S` maximizing `geomMeanGain l r` on `S`, with `0 < geomMeanGain l r jStar` and
`minKnownDepthNat l r G (S : Set V) = svbDepthNat G (geomMeanGain l r jStar)`. -/
theorem exists_mem_finset_maximizing_geomMeanGain (l r : V → ℝ) (G : ℝ) {S : Finset V}
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    ∃ jStar ∈ S, 0 < geomMeanGain l r jStar ∧
      (∀ j ∈ S, geomMeanGain l r j ≤ geomMeanGain l r jStar) ∧
      minKnownDepthNat l r G (S : Set V) = svbDepthNat G (geomMeanGain l r jStar) := by
  obtain ⟨j₀, hj₀S, hj₀pos⟩ := hpos
  obtain ⟨jStar, hjStarS, hmax⟩ := S.exists_max_image (geomMeanGain l r) ⟨j₀, hj₀S⟩
  have hjStar_pos : 0 < geomMeanGain l r jStar := hj₀pos.trans_le (hmax j₀ hj₀S)
  refine ⟨jStar, hjStarS, hjStar_pos, hmax, ?_⟩
  by_cases hG : 0 < G
  · exact minKnownDepthNat_eq_svbDepthNat_of_forall_geomMeanGain_le hjStarS hG hjStar_pos hmax
  · have hGle : G ≤ 0 := le_of_not_gt hG
    have hceil0 : svbDepthNat G (geomMeanGain l r jStar) = 0 := by
      rw [svbDepthNat_def, Nat.ceil_eq_zero]
      exact div_nonpos_of_nonpos_of_nonneg hGle hjStar_pos.le
    rw [minKnownDepthNat_of_nonpos l r hGle, hceil0]

end MinKnownDepth

/-! ### Proposition 1: Minimum Nodes Used When Stopping SB at Iteration `i` -/

section Proposition1

variable {V : Type*}

/-- Closed-form node count `2 ^ (dStar + 1) - 1 + 2 * i` for a perfect binary tree of depth
`dStar` together with `i` two-node strong-branching restarts. -/
def nodesUsedFormula (dStar i : ℕ) : ℕ :=
  2 ^ (dStar + 1) - 1 + 2 * i

/-- Definitional unfolding of `nodesUsedFormula`. -/
theorem nodesUsedFormula_def (dStar i : ℕ) :
    nodesUsedFormula dStar i = 2 ^ (dStar + 1) - 1 + 2 * i := by
  rfl

/-- `nodesUsedFormula` is monotone in the tree depth `dStar`. -/
theorem nodesUsedFormula_mono_depth {d₁ d₂ : ℕ} (hd : d₁ ≤ d₂) (i : ℕ) :
    nodesUsedFormula d₁ i ≤ nodesUsedFormula d₂ i := by
  rw [nodesUsedFormula_def, nodesUsedFormula_def]
  have hpow : 2 ^ (d₁ + 1) ≤ 2 ^ (d₂ + 1) :=
    Nat.pow_le_pow_right (by omega : 0 < 2) (Nat.add_le_add_right hd 1)
  omega

/-- `nodesUsedFormula` is strictly monotone in the strong-branching iteration count `i`. -/
theorem nodesUsedFormula_strictMono_iter (dStar : ℕ) {i₁ i₂ : ℕ} (hi : i₁ < i₂) :
    nodesUsedFormula dStar i₁ < nodesUsedFormula dStar i₂ := by
  rw [nodesUsedFormula_def, nodesUsedFormula_def]
  omega

/-- Every `nodesUsedFormula dStar i` is at least `1`. -/
theorem one_le_nodesUsedFormula (dStar i : ℕ) : 1 ≤ nodesUsedFormula dStar i := by
  rw [nodesUsedFormula_def]
  have hpow : 2 ≤ 2 ^ (dStar + 1) := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < 2) (by omega : 1 ≤ dStar + 1)
  omega

private lemma exists_optimal_svbTree_of_svbSize_eq {l r : V → ℝ} {G : ℝ} {j : V} {m : ℕ}
    (hsize : svbSize l r G j = (m : ℕ∞)) :
    ∃ T : BranchingTree V, T.IsSVBTree j ∧ T.ClosesGap l r G ∧ T.nodeCount = m := by
  by_contra hnone
  push Not at hnone
  have hge : ((m + 1 : ℕ) : ℕ∞) ≤ svbSize l r G j := by
    rw [le_svbSize_iff]
    intro T hT hclose
    have hle : (m : ℕ∞) ≤ (T.nodeCount : ℕ∞) :=
      hsize ▸ svbSize_le_of_closesGap hT hclose
    rw [Nat.cast_le] at hle ⊢
    exact Nat.succ_le_of_lt (lt_of_le_of_ne hle (Ne.symm (hnone T hT hclose)))
  have hlt := hge.trans_eq hsize
  rw [Nat.cast_le] at hlt
  omega

private lemma minMVBSize_and_optimal_svbTree_of_assumptions {l r : V → ℝ} {G : ℝ} {S : Set V}
    (h0 : AssumptionA0 l r G S) (h1 : AssumptionA1 l r G S) (hG : 0 ≤ G)
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    minMVBSize l r G S = ((2 ^ (minKnownDepthNat l r G S + 1) - 1 : ℕ) : ℕ∞) ∧
      ∃ jStar ∈ S, ∃ T : BranchingTree V, T.IsSVBTree jStar ∧ T.ClosesGap l r G ∧
        T.nodeCount = 2 ^ (minKnownDepthNat l r G S + 1) - 1 := by
  let dStar := minKnownDepthNat l r G S
  have hmvb : minMVBSize l r G S = ((2 ^ (dStar + 1) - 1 : ℕ) : ℕ∞) := by
    rw [minMVBSize_eq_iInf_geomMeanGain_of_assumptionA0_of_assumptionA1 h0 h1]
    exact iInf_svbSize_symm_eq_of_iInf_svbSymDepth_eq (coe_minKnownDepthNat_eq hpos).symm
  rcases eq_or_lt_of_le hG with rfl | hGpos
  · obtain ⟨j₀, hj₀S, _⟩ := hpos
    have hd0 : dStar = 0 := minKnownDepthNat_of_nonpos l r le_rfl S
    have hT0 : (.leaf : BranchingTree V).IsSVBTree j₀ ∧
        (.leaf : BranchingTree V).ClosesGap l r 0 ∧
        (.leaf : BranchingTree V).nodeCount = 2 ^ (dStar + 1) - 1 := by
      simp [hd0]
    exact ⟨hmvb, j₀, hj₀S, .leaf, hT0⟩
  · obtain ⟨jStar, hjStarS, hgpos, hdepth⟩ :=
      exists_mem_svbDepthNat_eq_minKnownDepthNat hGpos hpos
    have hsvb : svbSize l r G jStar = ((2 ^ (dStar + 1) - 1 : ℕ) : ℕ∞) := by
      rw [assumptionA1_iff.mp h1 jStar hjStarS, svbSize_symm_of_pos hG hgpos, hdepth]
    obtain ⟨T, hTsvb, hTclose, hTcnt⟩ := exists_optimal_svbTree_of_svbSize_eq hsvb
    exact ⟨hmvb, jStar, hjStarS, T, hTsvb, hTclose, hTcnt⟩

/-- Extended-natural minimum MVB node count plus `2 * i` strong-branching nodes: under
Assumptions A0 and A1, `0 ≤ G`, and a known positive-gain variable in `S`, the minimum MVB size plus
`2 * i` equals `nodesUsedFormula (minKnownDepthNat l r G S) i`. -/
theorem minMVBSize_add_two_mul_eq_nodesUsedFormula {l r : V → ℝ} {G : ℝ} {S : Set V} (i : ℕ)
    (h0 : AssumptionA0 l r G S) (h1 : AssumptionA1 l r G S) (hG : 0 ≤ G)
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    minMVBSize l r G S + ((2 * i : ℕ) : ℕ∞) =
      ((nodesUsedFormula (minKnownDepthNat l r G S) i : ℕ) : ℕ∞) := by
  rw [(minMVBSize_and_optimal_svbTree_of_assumptions h0 h1 hG hpos).1, ← Nat.cast_add,
    nodesUsedFormula_def]

/-- Under Assumptions A0 and A1, `0 ≤ G`, and a known positive-gain variable in `S`, there exists
a tree using variables in `S` that closes gap `G`, making the set of achievable total node counts
nonempty. -/
theorem nonempty_nodesUsed_set_of_assumptionA0_of_assumptionA1 {l r : V → ℝ} {G : ℝ} {S : Set V}
    (i : ℕ) (h0 : AssumptionA0 l r G S) (h1 : AssumptionA1 l r G S) (hG : 0 ≤ G)
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    {k : ℕ | ∃ T : BranchingTree V, T.branchVars ⊆ S ∧ T.ClosesGap l r G ∧
      k = T.nodeCount + 2 * i}.Nonempty := by
  obtain ⟨_, jStar, hjStarS, T, hTsvb, hTclose, _⟩ :=
    minMVBSize_and_optimal_svbTree_of_assumptions h0 h1 hG hpos
  refine ⟨T.nodeCount + 2 * i, T, ?_, hTclose, rfl⟩
  exact (isSVBTree_iff.mp hTsvb).trans (Set.singleton_subset_iff.mpr hjStarS)

/-- Under Assumptions A0 and A1, `0 ≤ G`, and a known positive-gain variable in `S`, the minimum of
`T.nodeCount + 2 * i` over all gap-closing trees `T` branching on variables in `S` equals
`nodesUsedFormula (minKnownDepthNat l r G S) i`. -/
theorem sInf_nodesUsed_eq_nodesUsedFormula {l r : V → ℝ} {G : ℝ} {S : Set V} (i : ℕ)
    (h0 : AssumptionA0 l r G S) (h1 : AssumptionA1 l r G S) (hG : 0 ≤ G)
    (hpos : ∃ j ∈ S, 0 < geomMeanGain l r j) :
    sInf {k : ℕ | ∃ T : BranchingTree V, T.branchVars ⊆ S ∧ T.ClosesGap l r G ∧
      k = T.nodeCount + 2 * i} = nodesUsedFormula (minKnownDepthNat l r G S) i := by
  obtain ⟨hmvb, jStar, hjStarS, T, hTsvb, hTclose, hTcnt⟩ :=
    minMVBSize_and_optimal_svbTree_of_assumptions h0 h1 hG hpos
  refine le_antisymm ?_ ?_
  · refine Nat.sInf_le ⟨T, ?_, hTclose, ?_⟩
    · exact (isSVBTree_iff.mp hTsvb).trans (Set.singleton_subset_iff.mpr hjStarS)
    · rw [nodesUsedFormula_def, hTcnt]
  · refine le_csInf (nonempty_nodesUsed_set_of_assumptionA0_of_assumptionA1 i h0 h1 hG hpos) ?_
    rintro k ⟨T', hT'S, hT'close, rfl⟩
    have hle : ((2 ^ (minKnownDepthNat l r G S + 1) - 1 : ℕ) : ℕ∞) ≤ (T'.nodeCount : ℕ∞) := by
      rw [← hmvb]
      exact minMVBSize_le_of_closesGap hT'S hT'close
    rw [Nat.cast_le] at hle
    rw [nodesUsedFormula_def]
    omega

/-- Any tree `T` with `T.branchVars ⊆ {j | j ∈ cands}` closing gap `G` after probing `cands` via
`PVBStrategy.sbRestartThen` uses at least
`nodesUsedFormula (minKnownDepthNat l r G {j | j ∈ cands}) cands.length` nodes. -/
theorem nodesUsedFormula_le_nodesUsed_sbRestartThen {l r : V → ℝ} {G : ℝ} (cands : List V)
    (h0 : AssumptionA0 l r G {j | j ∈ cands}) (h1 : AssumptionA1 l r G {j | j ∈ cands})
    (hG : 0 ≤ G) (hpos : ∃ j ∈ cands, 0 < geomMeanGain l r j)
    {T : BranchingTree V} (hT : T.branchVars ⊆ {j | j ∈ cands})
    (hclose : T.ClosesGap l r G) :
    nodesUsedFormula (minKnownDepthNat l r G {j | j ∈ cands}) cands.length ≤
      (PVBStrategy.sbRestartThen cands (fun _ ↦ PVBStrategy.ofTree T)).nodesUsed l r := by
  have hpos' : ∃ j ∈ ({j | j ∈ cands} : Set V), 0 < geomMeanGain l r j := by
    obtain ⟨j, hj, hjp⟩ := hpos
    exact ⟨j, hj, hjp⟩
  have hmvb := (minMVBSize_and_optimal_svbTree_of_assumptions h0 h1 hG hpos').1
  have hle : ((2 ^ (minKnownDepthNat l r G {j | j ∈ cands} + 1) - 1 : ℕ) : ℕ∞) ≤
      (T.nodeCount : ℕ∞) := by
    rw [← hmvb]
    exact minMVBSize_le_of_closesGap hT hclose
  rw [Nat.cast_le] at hle
  rw [PVBStrategy.nodesUsed_sbRestartThen_ofTree, nodesUsedFormula_def]
  exact Nat.add_le_add_right hle _

/-- There exist a candidate `jStar ∈ cands` and an optimal SVB tree `T` for `jStar` such that
`PVBStrategy.sbRestartThen cands (fun _ ↦ ofTree T)` closes gap `G` within
`nodesUsedFormula (minKnownDepthNat l r G {j | j ∈ cands}) cands.length` nodes and achieves exact
equality of `nodesUsed`. -/
theorem exists_optimal_svbTree_sbRestartThen_closesWithin {l r : V → ℝ} {G : ℝ} (cands : List V)
    (h0 : AssumptionA0 l r G {j | j ∈ cands}) (h1 : AssumptionA1 l r G {j | j ∈ cands})
    (hG : 0 ≤ G) (hpos : ∃ j ∈ cands, 0 < geomMeanGain l r j) :
    ∃ jStar ∈ cands, ∃ T : BranchingTree V, T.IsSVBTree jStar ∧ T.ClosesGap l r G ∧
      (PVBStrategy.sbRestartThen cands (fun _ ↦ PVBStrategy.ofTree T)).ClosesWithin l r G
        (nodesUsedFormula (minKnownDepthNat l r G {j | j ∈ cands}) cands.length) ∧
      (PVBStrategy.sbRestartThen cands (fun _ ↦ PVBStrategy.ofTree T)).nodesUsed l r =
        nodesUsedFormula (minKnownDepthNat l r G {j | j ∈ cands}) cands.length := by
  have hpos' : ∃ j ∈ ({j | j ∈ cands} : Set V), 0 < geomMeanGain l r j := by
    obtain ⟨j, hj, hjp⟩ := hpos
    exact ⟨j, hj, hjp⟩
  obtain ⟨_, jStar, hjStarS, T, hTsvb, hTclose, hTcnt⟩ :=
    minMVBSize_and_optimal_svbTree_of_assumptions h0 h1 hG hpos'
  have hnodes :
      (PVBStrategy.sbRestartThen cands (fun _ ↦ PVBStrategy.ofTree T)).nodesUsed l r =
        nodesUsedFormula (minKnownDepthNat l r G {j | j ∈ cands}) cands.length := by
    rw [PVBStrategy.nodesUsed_sbRestartThen_ofTree, nodesUsedFormula_def, hTcnt]
  refine ⟨jStar, hjStarS, T, hTsvb, hTclose, ?_, hnodes⟩
  rw [PVBStrategy.closesWithin_iff, PVBStrategy.finalTree_sbRestartThen_ofTree]
  exact ⟨hTclose, hnodes.le⟩

/-- **Dominance over blind branching when `i > 0`**: if `cands ≠ []` (`0 < cands.length`), then
any gap-closing tree `T` executed directly via `PVBStrategy.ofTree T` (at `i = 0`) produces
final tree `T` closing gap `G` while using strictly fewer nodes than performing `cands`
strong-branching restarts followed by `T`. -/
theorem nodesUsed_ofTree_lt_sbRestartThen_of_pos {l r : V → ℝ} {G : ℝ} {cands : List V}
    (hcands : cands ≠ []) {T : BranchingTree V} (hclose : T.ClosesGap l r G) :
    ((PVBStrategy.ofTree T).finalTree l r).ClosesGap l r G ∧
      (PVBStrategy.ofTree T).nodesUsed l r <
        (PVBStrategy.sbRestartThen cands (fun _ ↦ PVBStrategy.ofTree T)).nodesUsed l r := by
  have hlen : 0 < cands.length := List.length_pos_iff.mpr hcands
  rw [PVBStrategy.finalTree_ofTree, PVBStrategy.nodesUsed_ofTree,
    PVBStrategy.nodesUsed_sbRestartThen_ofTree]
  exact ⟨hclose, by omega⟩

end Proposition1

end Papers.arxiv_2312_07041
