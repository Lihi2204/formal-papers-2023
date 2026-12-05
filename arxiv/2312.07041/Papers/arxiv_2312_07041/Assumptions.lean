module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gioni Mexi, Somayeh Shamsi, Mathieu Besançon,
Pierre Le Bodic, "Probabilistic Lookahead Strong Branching via a Stochastic Abstract Branching
Model", arXiv:2312.07041 (v1), https://arxiv.org/abs/2312.07041v1. Original paper copyright (c) 2023
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Papers.arxiv_2312_07041.BranchingTree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Probability.HasLaw

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Geometric Mean Dual Gain, Symmetric SVB Depth, and Assumptions A0–A2

This module formalizes Section 4.1 ("Necessary Assumptions") of Mexi, Shamsi, Besançon, and
Le Bodic (`arXiv:2312.07041v1`) on top of `Papers.arxiv_2312_07041.BranchingTree` under
standard Lean axioms:

- **Geometric mean dual gain & SVB depth**: `geomMeanGain`, `svbDepthNat`, and guarded extended
  depth `svbSymDepth` in `ℕ∞`, together with exact symmetric SVB tree size formulas
  (`svbSize_symm_of_pos`, `iInf_svbSize_symm_eq_of_iInf_svbSymDepth_eq`).
- **Assumptions A0, A1, and A2**:
  - `AssumptionA0`: minimum MVB tree size equals the minimum SVB tree size (`\textbf{A0}`).
  - `AssumptionA1`: SVB tree size of `(l j, r j)` equals that of symmetric geometric mean gain
    `(g j, g j)` with `g j = √(l j * r j)` (`\textbf{A1}`).
  - `AssumptionA2`: the geometric mean dual gain of every variable follows a common distribution
    `μ` under `P` (`\textbf{A2}`).
- **Symmetric characterization & witnesses**: symmetric dual gains unconditionally satisfy A0
  when `S.Nonempty ∨ 0 < G` (`assumptionA0_symm_iff`) and A1 when nonnegative
  (`assumptionA1_symm`), while concrete strictly asymmetric witnesses establish joint
  satisfiability (`exists_asymmetric_assumptionA0_and_assumptionA1`) and counterexamples show
  neither A0 nor A1 holds in general (`exists_not_assumptionA0`, `exists_not_assumptionA1`).

## Main declarations

- `geomMeanGain`, `svbDepthNat`, `svbSymDepth`
- `svbSize_symm_of_pos`, `svbSize_symm_le_svbSize_symm_iff`
- `iInf_svbSize_symm_eq_of_iInf_svbSymDepth_eq`
- `AssumptionA0`, `AssumptionA1`, `AssumptionA2`
- `minMVBSize_eq_iInf_geomMeanGain_of_assumptionA0_of_assumptionA1`
- `assumptionA0_symm_of_pos`, `assumptionA0_symm`, `assumptionA0_symm_iff`, `assumptionA1_symm`
- `exists_asymmetric_assumptionA0_and_assumptionA1`, `exists_not_assumptionA0`,
  `exists_not_assumptionA1`

## Source correspondence

Corresponds to `arXiv:2312.07041v1` (`dynamiclookahead.tex`):
- Section 4.1 ("Necessary Assumptions"): `AssumptionA0`,
  `AssumptionA1`, `AssumptionA2`, geometric mean gain `geomMeanGain`, and SVB depth
  `svbDepthNat` / `svbSymDepth`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2312_07041

/-! ### Geometric mean dual gain, symmetric SVB size, and Assumptions A0–A2 -/

section Assumptions

variable {V : Type*}

/-- Geometric mean dual gain `√(l j * r j)` of variable `j`. -/
def geomMeanGain (l r : V → ℝ) (j : V) : ℝ := Real.sqrt (l j * r j)

/-- Definitional unfolding of `geomMeanGain`. -/
theorem geomMeanGain_def (l r : V → ℝ) (j : V) :
    geomMeanGain l r j = Real.sqrt (l j * r j) := by rfl

/-- The geometric mean dual gain is always nonnegative. -/
theorem geomMeanGain_nonneg (l r : V → ℝ) (j : V) : 0 ≤ geomMeanGain l r j := by
  rw [geomMeanGain_def]; exact Real.sqrt_nonneg _

/-- Symmetry of `geomMeanGain` under swapping left and right dual gains. -/
theorem geomMeanGain_symm (l r : V → ℝ) (j : V) :
    geomMeanGain l r j = geomMeanGain r l j := by
  rw [geomMeanGain_def, geomMeanGain_def, mul_comm]

/-- For a nonnegative symmetric dual gain `g j ≥ 0`, `geomMeanGain g g j = g j`. -/
theorem geomMeanGain_self {g : V → ℝ} {j : V} (hg : 0 ≤ g j) : geomMeanGain g g j = g j := by
  rw [geomMeanGain_def, Real.sqrt_mul_self hg]

/-- Natural-number ceiling depth `⌈G / g⌉₊` of a symmetric SVB tree for positive gain `g`. -/
def svbDepthNat (G g : ℝ) : ℕ := Nat.ceil (G / g)

/-- Definitional unfolding of `svbDepthNat`. -/
theorem svbDepthNat_def (G g : ℝ) : svbDepthNat G g = Nat.ceil (G / g) := by rfl

/-- Guarded extended-natural depth of a symmetric SVB tree closing gap `G` with gain `g`:
`0` when `G ≤ 0`, `⌈G / g⌉₊` when `G > 0` and `g > 0`, and `⊤` when `G > 0` and `g ≤ 0`. -/
def svbSymDepth (G g : ℝ) : ℕ∞ :=
  if G ≤ 0 then 0 else if 0 < g then (svbDepthNat G g : ℕ∞) else ⊤

/-- Definitional unfolding of `svbSymDepth`. -/
theorem svbSymDepth_def (G g : ℝ) :
    svbSymDepth G g =
      if G ≤ 0 then 0 else if 0 < g then (svbDepthNat G g : ℕ∞) else ⊤ := by rfl

/-- When `G ≤ 0`, `svbSymDepth G g = 0`. -/
theorem svbSymDepth_of_nonpos {G : ℝ} (hG : G ≤ 0) (g : ℝ) : svbSymDepth G g = 0 := by
  simp [svbSymDepth_def, hG]

/-- When `G > 0` and `g > 0`, `svbSymDepth G g` equals `(svbDepthNat G g : ℕ∞)`. -/
theorem svbSymDepth_of_pos {G g : ℝ} (hG : 0 < G) (hg : 0 < g) :
    svbSymDepth G g = (svbDepthNat G g : ℕ∞) := by
  simp [svbSymDepth_def, not_le.mpr hG, hg]

/-- When `G > 0` and `g ≤ 0`, no symmetric SVB tree can close `G`, so `svbSymDepth G g = ⊤`. -/
theorem svbSymDepth_of_gain_nonpos {G g : ℝ} (hG : 0 < G) (hg : g ≤ 0) :
    svbSymDepth G g = ⊤ := by
  simp [svbSymDepth_def, not_le.mpr hG, not_lt.mpr hg]

/-- When `G > 0` and `g > 0`, `svbDepthNat G g ≥ 1`. -/
theorem one_le_svbDepthNat {G g : ℝ} (hG : 0 < G) (hg : 0 < g) : 1 ≤ svbDepthNat G g := by
  rw [svbDepthNat_def]; exact Nat.ceil_pos.mpr (div_pos hG hg)

/-- When `G > 0`, `svbSymDepth G g ≥ 1` for every real gain `g`. -/
theorem one_le_svbSymDepth {G : ℝ} (hG : 0 < G) (g : ℝ) : 1 ≤ svbSymDepth G g := by
  by_cases hg : 0 < g
  · rw [svbSymDepth_of_pos hG hg]; exact Nat.one_le_cast.mpr (one_le_svbDepthNat hG hg)
  · rw [svbSymDepth_of_gain_nonpos hG (le_of_not_gt hg)]; exact le_top

/-- Larger symmetric gain requires no greater SVB depth when `G ≥ 0`. -/
theorem svbSymDepth_anti_gain {G : ℝ} (hG : 0 ≤ G) {g₁ g₂ : ℝ} (hle : g₁ ≤ g₂) :
    svbSymDepth G g₂ ≤ svbSymDepth G g₁ := by
  rcases eq_or_lt_of_le hG with rfl | hGpos
  · simp [svbSymDepth_of_nonpos]
  · by_cases hg₁ : 0 < g₁
    · rw [svbSymDepth_of_pos hGpos hg₁, svbSymDepth_of_pos hGpos (hg₁.trans_le hle),
        svbDepthNat_def, svbDepthNat_def]
      exact Nat.cast_le.mpr (Nat.ceil_mono (div_le_div_of_nonneg_left hG hg₁ hle))
    · rw [svbSymDepth_of_gain_nonpos hGpos (le_of_not_gt hg₁)]; exact le_top

/-- Ceiling-inversion characterization for `svbDepthNat` when `0 < g` and `1 ≤ k`. -/
theorem svbDepthNat_le_iff {G g : ℝ} (hg : 0 < g) {k : ℕ} (hk : 1 ≤ k) :
    svbDepthNat G g ≤ k ↔ G / (k : ℝ) ≤ g := by
  rw [svbDepthNat_def, Nat.ceil_le, div_le_iff₀ hg,
    div_le_iff₀ (Nat.cast_pos.mpr hk), mul_comm]

/-- Ceiling-inversion equivalence for `svbSymDepth`: for `G > 0`, `k ≥ 1`, and arbitrary `g : ℝ`
(including `g ≤ 0`), `svbSymDepth G g ≤ k` holds if and only if `G / k ≤ g`. -/
theorem svbSymDepth_le_nat_iff {G : ℝ} (hG : 0 < G) {k : ℕ} (hk : 1 ≤ k) (g : ℝ) :
    svbSymDepth G g ≤ (k : ℕ∞) ↔ G / (k : ℝ) ≤ g := by
  by_cases hg : 0 < g
  · rw [svbSymDepth_of_pos hG hg, Nat.cast_le, svbDepthNat_le_iff hg hk]
  · rw [svbSymDepth_of_gain_nonpos hG (le_of_not_gt hg)]
    refine ⟨fun h ↦ absurd h (by simp), fun h ↦ ?_⟩
    linarith [div_pos hG (Nat.cast_pos.mpr hk), le_of_not_gt hg]

/-- When `G ≤ 0`, the symmetric SVB tree size is `1` (the single root leaf). -/
theorem svbSize_symm_of_nonpos_gap {g : V → ℝ} {G : ℝ} {j : V} (hG : G ≤ 0) :
    svbSize g g G j = 1 := by
  rw [svbSize_def]; exact minMVBSize_eq_one_of_nonpos hG {j}

/-- When `G > 0` and `g j ≤ 0`, no SVB tree on `j` can close `G`, so `svbSize g g G j = ⊤`. -/
theorem svbSize_symm_of_gain_nonpos {g : V → ℝ} {G : ℝ} {j : V} (hG : 0 < G) (hg : g j ≤ 0) :
    svbSize g g G j = ⊤ := by
  rw [eq_top_iff, le_svbSize_iff]; intro T hT hclose
  obtain ⟨p, hp⟩ := exists_isLeaf T
  have hgap :=
    (closesGap_iff.mp hclose p hp).trans_eq (nodeGap_symm_of_isSVBTree hT hp.isNode)
  linarith [mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg p.length) hg]

private lemma svbSize_symm_of_svbSymDepth_eq_nat {g : V → ℝ} {G : ℝ} {j : V} {d : ℕ}
    (hd : svbSymDepth G (g j) = (d : ℕ∞)) :
    svbSize g g G j = ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) := by
  by_cases hG : G ≤ 0
  · rw [svbSymDepth_of_nonpos hG] at hd
    have hd0 : d = 0 := by exact_mod_cast hd.symm
    subst hd0; simpa using svbSize_symm_of_nonpos_gap hG
  · push Not at hG
    by_cases hg : 0 < g j
    · rw [svbSymDepth_of_pos hG hg] at hd
      obtain rfl : svbDepthNat G (g j) = d := Nat.cast_injective hd
      refine le_antisymm ?_ (le_svbSize_iff.mpr fun T hT hclose ↦ ?_)
      · have hclose : (perfectTree j (svbDepthNat G (g j))).ClosesGap g g G := by
          rw [perfectTree_closesGap_symm_iff, ← div_le_iff₀ hg, svbDepthNat_def]
          exact Nat.le_ceil (G / g j)
        simpa [nodeCount_perfectTree] using
          svbSize_le_of_closesGap (isSVBTree_perfectTree j (svbDepthNat G (g j))) hclose
      · refine Nat.cast_le.mpr
          (two_pow_succ_sub_one_le_nodeCount_of_forall_isLeaf_length fun p hp ↦ ?_)
        rw [svbDepthNat_def, Nat.ceil_le, div_le_iff₀ hg]
        exact (closesGap_iff.mp hclose p hp).trans_eq (nodeGap_symm_of_isSVBTree hT hp.isNode)
    · rw [svbSymDepth_of_gain_nonpos hG (le_of_not_gt hg)] at hd
      exact False.elim (ENat.natCast_ne_top d hd.symm)

/-- Exact symmetric SVB tree size for nonnegative gap `G ≥ 0` and positive gain `g j > 0`:
`svbSize g g G j = 2 ^ (⌈G / g j⌉₊ + 1) - 1`. -/
theorem svbSize_symm_of_pos {g : V → ℝ} {G : ℝ} {j : V} (hG : 0 ≤ G) (hg : 0 < g j) :
    svbSize g g G j = ((2 ^ (svbDepthNat G (g j) + 1) - 1 : ℕ) : ℕ∞) := by
  rcases eq_or_lt_of_le hG with rfl | hGpos
  · simp [svbSize_symm_of_nonpos_gap le_rfl, svbDepthNat_def]
  · exact svbSize_symm_of_svbSymDepth_eq_nat (svbSymDepth_of_pos hGpos hg)

/-- Order-preservation equivalence relating symmetric SVB tree size to `svbSymDepth`. -/
theorem svbSize_symm_le_svbSize_symm_iff {g₁ g₂ : V → ℝ} {G : ℝ} {j₁ j₂ : V} :
    svbSize g₁ g₁ G j₁ ≤ svbSize g₂ g₂ G j₂ ↔
      svbSymDepth G (g₁ j₁) ≤ svbSymDepth G (g₂ j₂) := by
  by_cases hG : G ≤ 0
  · simp [svbSize_symm_of_nonpos_gap hG, svbSymDepth_of_nonpos hG]
  · push Not at hG
    by_cases hg₂ : 0 < g₂ j₂
    · by_cases hg₁ : 0 < g₁ j₁
      · rw [svbSize_symm_of_pos hG.le hg₁, svbSize_symm_of_pos hG.le hg₂,
          svbSymDepth_of_pos hG hg₁, svbSymDepth_of_pos hG hg₂, Nat.cast_le, Nat.cast_le,
          tsub_le_tsub_iff_right Nat.one_le_two_pow,
          Nat.pow_le_pow_iff_right (by omega : 1 < 2), Nat.add_le_add_iff_right]
      · simp [svbSize_symm_of_gain_nonpos hG (le_of_not_gt hg₁),
          svbSize_symm_of_pos hG.le hg₂,
          svbSymDepth_of_gain_nonpos hG (le_of_not_gt hg₁), svbSymDepth_of_pos hG hg₂]
    · simp [svbSize_symm_of_gain_nonpos hG (le_of_not_gt hg₂),
        svbSymDepth_of_gain_nonpos hG (le_of_not_gt hg₂)]

/-- If the minimum symmetric SVB depth across `S` equals a finite natural `d`, then the infimum
of symmetric SVB tree sizes across `S` equals `2 ^ (d + 1) - 1`. -/
theorem iInf_svbSize_symm_eq_of_iInf_svbSymDepth_eq {g : V → ℝ} {G : ℝ} {S : Set V} {d : ℕ}
    (hd : (⨅ j ∈ S, svbSymDepth G (g j)) = (d : ℕ∞)) :
    (⨅ j ∈ S, svbSize g g G j) = ((2 ^ (d + 1) - 1 : ℕ) : ℕ∞) := by
  have hex : ∃ j ∈ S, svbSymDepth G (g j) = (d : ℕ∞) := by
    by_contra hne; push Not at hne
    have hge : ((d + 1 : ℕ) : ℕ∞) ≤ ⨅ j ∈ S, svbSymDepth G (g j) :=
      le_iInf₂ fun j hj ↦ Order.add_one_le_of_lt
        (lt_of_le_of_ne (hd ▸ iInf₂_le j hj) (hne j hj).symm)
    have h1 := hge.trans_eq hd; rw [Nat.cast_le] at h1; omega
  obtain ⟨j₀, hj₀S, hj₀d⟩ := hex
  have hsize_j₀ := svbSize_symm_of_svbSymDepth_eq_nat hj₀d
  refine le_antisymm ((iInf₂_le j₀ hj₀S).trans_eq hsize_j₀) (le_iInf₂ fun j hj ↦ ?_)
  rw [← hsize_j₀, svbSize_symm_le_svbSize_symm_iff, hj₀d, ← hd]; exact iInf₂_le j hj

/-- Assumption A0: the minimum MVB tree size over candidate set `S` equals the minimum SVB tree
size among individual candidates `j ∈ S`. -/
def AssumptionA0 (l r : V → ℝ) (G : ℝ) (S : Set V) : Prop :=
  minMVBSize l r G S = ⨅ j ∈ S, svbSize l r G j

/-- Definitional unfolding of `AssumptionA0`. -/
theorem assumptionA0_def (l r : V → ℝ) (G : ℝ) (S : Set V) :
    AssumptionA0 l r G S = (minMVBSize l r G S = ⨅ j ∈ S, svbSize l r G j) := by rfl

/-- Characterization of `AssumptionA0`. -/
@[simp, grind =] theorem assumptionA0_iff {l r : V → ℝ} {G : ℝ} {S : Set V} :
    AssumptionA0 l r G S ↔ minMVBSize l r G S = ⨅ j ∈ S, svbSize l r G j := Iff.rfl

/-- Assumption A1: for every candidate `j ∈ S`, its SVB tree size closing gap `G` under
`(l, r)` equals the SVB tree size of a symmetric variable with gain `geomMeanGain l r j`. -/
def AssumptionA1 (l r : V → ℝ) (G : ℝ) (S : Set V) : Prop :=
  ∀ j ∈ S, svbSize l r G j = svbSize (geomMeanGain l r) (geomMeanGain l r) G j

/-- Definitional unfolding of `AssumptionA1`. -/
theorem assumptionA1_def (l r : V → ℝ) (G : ℝ) (S : Set V) :
    AssumptionA1 l r G S =
      ∀ j ∈ S, svbSize l r G j = svbSize (geomMeanGain l r) (geomMeanGain l r) G j := by rfl

/-- Characterization of `AssumptionA1`. -/
@[simp, grind =] theorem assumptionA1_iff {l r : V → ℝ} {G : ℝ} {S : Set V} :
    AssumptionA1 l r G S ↔
      ∀ j ∈ S, svbSize l r G j = svbSize (geomMeanGain l r) (geomMeanGain l r) G j := Iff.rfl

/-- Combined reduction under `AssumptionA0` and `AssumptionA1`: `minMVBSize l r G S` equals the
infimum of symmetric geometric-mean SVB tree sizes across `j ∈ S`. -/
theorem minMVBSize_eq_iInf_geomMeanGain_of_assumptionA0_of_assumptionA1
    {l r : V → ℝ} {G : ℝ} {S : Set V}
    (h0 : AssumptionA0 l r G S) (h1 : AssumptionA1 l r G S) :
    minMVBSize l r G S = ⨅ j ∈ S, svbSize (geomMeanGain l r) (geomMeanGain l r) G j := by
  rw [assumptionA0_iff.mp h0]
  exact iInf_congr fun j ↦ iInf_congr fun hj ↦ assumptionA1_iff.mp h1 j hj

/-- Assumption A2: under probability/measure `P`, the geometric mean dual gain of every variable
`j : V` follows the common distribution `μ`. -/
def AssumptionA2 {Ω : Type*} [MeasurableSpace Ω]
    (L R : V → Ω → ℝ) (P : MeasureTheory.Measure Ω) (μ : MeasureTheory.Measure ℝ) : Prop :=
  ∀ j : V,
    ProbabilityTheory.HasLaw (fun ω ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) j) μ P

/-- Definitional unfolding of `AssumptionA2`. -/
theorem assumptionA2_def {Ω : Type*} [MeasurableSpace Ω]
    (L R : V → Ω → ℝ) (P : MeasureTheory.Measure Ω) (μ : MeasureTheory.Measure ℝ) :
    AssumptionA2 L R P μ = ∀ j : V,
      ProbabilityTheory.HasLaw
        (fun ω ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) j) μ P := by
  rfl

/-- Characterization of `AssumptionA2`. -/
@[simp, grind =] theorem assumptionA2_iff {Ω : Type*} [MeasurableSpace Ω]
    {L R : V → Ω → ℝ} {P : MeasureTheory.Measure Ω} {μ : MeasureTheory.Measure ℝ} :
    AssumptionA2 L R P μ ↔ ∀ j : V,
      ProbabilityTheory.HasLaw
        (fun ω ↦ geomMeanGain (fun v ↦ L v ω) (fun v ↦ R v ω) j) μ P :=
  Iff.rfl

/-- For any strictly positive gap `G > 0`, arbitrary gain profile `g : V → ℝ`, and arbitrary
candidate set `S : Set V` (even infinite or empty), `AssumptionA0 g g G S` holds
unconditionally. -/
theorem assumptionA0_symm_of_pos {g : V → ℝ} {G : ℝ} {S : Set V} (hG : 0 < G) :
    AssumptionA0 g g G S := by
  rw [assumptionA0_iff]
  refine le_antisymm (minMVBSize_le_iInf_svbSize g g G S) (le_minMVBSize_iff.mpr ?_)
  intro T hS hclose
  have hTne : T ≠ .leaf := fun h ↦ by subst h; linarith [closesGap_leaf_iff.mp hclose]
  obtain ⟨v, hv⟩ := Set.nonempty_iff_ne_empty.mpr (mt branchVars_eq_empty_iff.mp hTne)
  obtain ⟨jStar, hjStarF, hjStarMax⟩ :=
    (finite_branchVars T).toFinset.exists_max_image g
      ⟨v, (finite_branchVars T).mem_toFinset.mpr hv⟩
  have hjStarS : jStar ∈ S := hS ((finite_branchVars T).mem_toFinset.mp hjStarF)
  have hbound : ∀ u ∈ T.branchVars, g u ≤ g jStar := fun u hu ↦
    hjStarMax u ((finite_branchVars T).mem_toFinset.mpr hu)
  obtain ⟨p₀, hp₀⟩ := exists_isLeaf T
  have hp₀_ne : p₀ ≠ [] := by
    rintro rfl; cases T with
    | leaf => exact hTne rfl
    | branch k L R => exact isLeaf_branch_nil k L R hp₀
  have hp₀_gap : G ≤ (p₀.length : ℝ) * g jStar :=
    (closesGap_iff.mp hclose p₀ hp₀).trans
      (nodeGap_le_length_mul_of_forall_branchVars hbound hbound hp₀.isNode)
  have hg_pos : 0 < g jStar := pos_of_mul_pos_right (hG.trans_le hp₀_gap)
    (Nat.cast_pos.mpr (List.length_pos_iff.mpr hp₀_ne)).le
  refine (iInf₂_le jStar hjStarS).trans ?_
  rw [svbSize_symm_of_pos hG.le hg_pos]
  refine Nat.cast_le.mpr
    (two_pow_succ_sub_one_le_nodeCount_of_forall_isLeaf_length fun p hp ↦ ?_)
  rw [svbDepthNat_def, Nat.ceil_le, div_le_iff₀ hg_pos]
  exact (closesGap_iff.mp hclose p hp).trans
    (nodeGap_le_length_mul_of_forall_branchVars hbound hbound hp.isNode)

/-- For any nonempty candidate set `S` and arbitrary `g : V → ℝ` and `G : ℝ`, symmetric dual
gains `(g, g)` satisfy `AssumptionA0 g g G S` unconditionally. -/
theorem assumptionA0_symm {g : V → ℝ} {G : ℝ} {S : Set V} (hS : S.Nonempty) :
    AssumptionA0 g g G S := by
  by_cases hG : 0 < G
  · exact assumptionA0_symm_of_pos hG
  · have hGle : G ≤ 0 := le_of_not_gt hG
    rw [assumptionA0_iff, minMVBSize_eq_one_of_nonpos hGle]
    obtain ⟨j₀, hj₀⟩ := hS
    refine le_antisymm (le_iInf₂ fun j _ ↦ ?_)
      ((iInf₂_le j₀ hj₀).trans_eq (svbSize_symm_of_nonpos_gap hGle))
    rw [svbSize_symm_of_nonpos_gap hGle]

/-- Exact characterization of `AssumptionA0 g g G S` for symmetric dual gains: it holds if and
only if `S` is nonempty or `0 < G`. -/
theorem assumptionA0_symm_iff {g : V → ℝ} {G : ℝ} {S : Set V} :
    AssumptionA0 g g G S ↔ S.Nonempty ∨ 0 < G := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim assumptionA0_symm assumptionA0_symm_of_pos⟩
  by_contra hnot; push Not at hnot; obtain ⟨rfl, hGle⟩ := hnot
  rw [assumptionA0_iff, minMVBSize_eq_one_of_nonpos hGle] at h; simp at h

/-- For any gain profile `g : V → ℝ` nonnegative on `S` and any `G : ℝ`, symmetric dual gains
`(g, g)` satisfy `AssumptionA1 g g G S` unconditionally. -/
theorem assumptionA1_symm {g : V → ℝ} {G : ℝ} {S : Set V} (hg : ∀ j ∈ S, 0 ≤ g j) :
    AssumptionA1 g g G S := fun j hj ↦
  svbSize_congr (geomMeanGain_self (hg j hj)).symm (geomMeanGain_self (hg j hj)).symm

private lemma sqrt_eq_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x = y ^ 2) : Real.sqrt x = y := by
  rw [h, Real.sqrt_sq hy]

private lemma svbDepthNat_eq_of_bounds {G g : ℝ} {d m : ℕ}
    (hm : m + 1 = d) (hlo : (m : ℝ) < G / g) (hhi : G / g ≤ (d : ℝ)) :
    svbDepthNat G g = d := by
  rw [svbDepthNat_def]
  have := Nat.lt_ceil.mpr hlo; have := Nat.ceil_le.mpr hhi; omega

private lemma three_le_nodeCount_of_closesGap_pos {V : Type*} {l r : V → ℝ} {G : ℝ}
    (hG : 0 < G) {T : BranchingTree V} (hclose : T.ClosesGap l r G) :
    (3 : ℕ∞) ≤ (T.nodeCount : ℕ∞) := by
  cases T with
  | leaf => linarith [closesGap_leaf_iff.mp hclose]
  | branch _ L R =>
    have := one_le_nodeCount L; have := one_le_nodeCount R
    simp only [nodeCount_branch]
    exact_mod_cast (by omega : 3 ≤ 1 + L.nodeCount + R.nodeCount)

private lemma succ_le_branchCount_of_closesGap_left {V : Type*} {l r : V → ℝ} {j : V}
    (hl : 0 ≤ l j) : ∀ (m : ℕ) {G : ℝ} {T : BranchingTree V},
    (m : ℝ) * l j < G → T.IsSVBTree j → T.ClosesGap l r G → m + 1 ≤ T.branchCount
  | m, _, .leaf, hG, _, hc => by
    linarith [closesGap_leaf_iff.mp hc, mul_nonneg (Nat.cast_nonneg m) hl]
  | 0, _, .branch _ _ _, _, _, _ => by simp only [branchCount_branch]; omega
  | m + 1, _, .branch _ L _, hG, hT, hc => by
    obtain ⟨rfl, hL, _⟩ := isSVBTree_branch_iff.mp hT
    have ih := succ_le_branchCount_of_closesGap_left hl m
      (by push_cast at hG; linarith) hL (closesGap_branch_iff.mp hc).1
    simp only [branchCount_branch]; omega

private lemma succ_le_branchCount_of_closesGap_right {V : Type*} {l r : V → ℝ} {j : V}
    (hr : 0 ≤ r j) : ∀ (m : ℕ) {G : ℝ} {T : BranchingTree V},
    (m : ℝ) * r j < G → T.IsSVBTree j → T.ClosesGap l r G → m + 1 ≤ T.branchCount
  | m, _, .leaf, hG, _, hc => by
    linarith [closesGap_leaf_iff.mp hc, mul_nonneg (Nat.cast_nonneg m) hr]
  | 0, _, .branch _ _ _, _, _, _ => by simp only [branchCount_branch]; omega
  | m + 1, _, .branch _ _ R, hG, hT, hc => by
    obtain ⟨rfl, _, hR⟩ := isSVBTree_branch_iff.mp hT
    have ih := succ_le_branchCount_of_closesGap_right hr m
      (by push_cast at hG; linarith) hR (closesGap_branch_iff.mp hc).2
    simp only [branchCount_branch]; omega

/-- Strictly asymmetric two-variable positive benchmark witness (`(l 0, r 0) = (2, 8)` and
`(l 1, r 1) = (5, 20)` at gap `G = 5`) simultaneously satisfying both `AssumptionA0` and
`AssumptionA1` on `Set.univ`. -/
theorem exists_asymmetric_assumptionA0_and_assumptionA1 :
    ∃ l r : Fin 2 → ℝ, l 0 ≠ r 0 ∧ l 1 ≠ r 1 ∧
      AssumptionA0 l r 5 Set.univ ∧ AssumptionA1 l r 5 Set.univ := by
  let l : Fin 2 → ℝ := fun i ↦ if i = 0 then 2 else 5
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 8 else 20
  have hgm0 : geomMeanGain l r 0 = 4 := by
    rw [geomMeanGain_def]; exact sqrt_eq_of_sq (by norm_num) (by norm_num [l, r])
  have hgm1 : geomMeanGain l r 1 = 10 := by
    rw [geomMeanGain_def]; exact sqrt_eq_of_sq (by norm_num) (by norm_num [l, r])
  have hsvb1 : svbSize l r 5 1 = 3 := by
    refine le_antisymm ?_ (le_svbSize_iff.mpr fun _ _ hc ↦
      three_le_nodeCount_of_closesGap_pos (by norm_num) hc)
    let T₁ : BranchingTree (Fin 2) := .branch 1 .leaf .leaf
    have hT₁G : T₁.ClosesGap l r 5 := by simp [T₁, l, r]; norm_num
    simpa [T₁] using svbSize_le_of_closesGap (by simp [T₁]) hT₁G
  have hsvb0 : svbSize l r 5 0 = 7 := by
    refine le_antisymm ?_ (le_svbSize_iff.mpr fun T hT hclose ↦ ?_)
    · let T₀ : BranchingTree (Fin 2) :=
        .branch 0 (.branch 0 (.branch 0 .leaf .leaf) .leaf) .leaf
      have hT₀G : T₀.ClosesGap l r 5 := by simp [T₀, l, r]; norm_num
      simpa [T₀] using svbSize_le_of_closesGap (by simp [T₀]) hT₀G
    · have hb := succ_le_branchCount_of_closesGap_left (by norm_num [l]) 2
        (by norm_num [l]) hT hclose
      have hn := nodeCount_eq_two_mul_branchCount_add_one T
      exact_mod_cast (by omega : 7 ≤ T.nodeCount)
  refine ⟨l, r, by norm_num [l, r], by norm_num [l, r], ?_, ?_⟩
  · rw [assumptionA0_iff]
    have hmvb : minMVBSize l r 5 Set.univ = 3 :=
      le_antisymm ((minMVBSize_le_svbSize_of_mem (Set.mem_univ 1)).trans_eq hsvb1)
        (le_minMVBSize_iff.mpr fun _ _ hc ↦
          three_le_nodeCount_of_closesGap_pos (by norm_num) hc)
    rw [hmvb]; refine (le_antisymm ?_ ?_).symm
    · exact (iInf₂_le (f := fun j _ ↦ svbSize l r 5 j) 1 (Set.mem_univ 1)).trans_eq hsvb1
    · refine le_iInf₂ fun i _ ↦ ?_; fin_cases i
      · change (3 : ℕ∞) ≤ svbSize l r 5 0; rw [hsvb0]; norm_num
      · change (3 : ℕ∞) ≤ svbSize l r 5 1; rw [hsvb1]
  · rw [assumptionA1_iff]; intro i _; fin_cases i
    · change svbSize l r 5 0 = svbSize (geomMeanGain l r) (geomMeanGain l r) 5 0
      rw [hsvb0, svbSize_symm_of_pos (by norm_num) (by linarith), hgm0,
        svbDepthNat_eq_of_bounds (m := 1) rfl (by norm_num) (by norm_num)]; norm_num
    · change svbSize l r 5 1 = svbSize (geomMeanGain l r) (geomMeanGain l r) 5 1
      rw [hsvb1, svbSize_symm_of_pos (by norm_num) (by linarith), hgm1,
        svbDepthNat_eq_of_bounds (m := 0) rfl (by norm_num) (by norm_num)]; norm_num

/-- Concrete two-variable counterexample (`(4, 1)` and `(3, 3)` at `G = 4`) refuting
`AssumptionA0`: combining variable `0` at the root with variable `1` on the right child closes
gap `4` in `5` nodes, whereas every single-variable tree requires at least `7` nodes. -/
theorem exists_not_assumptionA0 : ∃ l r : Fin 2 → ℝ, ¬ AssumptionA0 l r 4 Set.univ := by
  let l : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 3
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  refine ⟨l, r, ?_⟩; rw [assumptionA0_iff]
  have hmvb_le : minMVBSize l r 4 Set.univ ≤ 5 := by
    let T : BranchingTree (Fin 2) := .branch 0 .leaf (.branch 1 .leaf .leaf)
    have hclose : T.ClosesGap l r 4 := by simp [T, l, r]; norm_num
    simpa [T] using minMVBSize_le_of_closesGap (Set.subset_univ _) hclose
  have hsvb_ge : (7 : ℕ∞) ≤ ⨅ i ∈ (Set.univ : Set (Fin 2)), svbSize l r 4 i := by
    refine le_iInf₂ fun i _ ↦ ?_; fin_cases i
    · change (7 : ℕ∞) ≤ svbSize l r 4 0; rw [le_svbSize_iff]; intro T hT hclose
      have hb := succ_le_branchCount_of_closesGap_right (by norm_num [r]) 3
        (by norm_num [r]) hT hclose
      have hn := nodeCount_eq_two_mul_branchCount_add_one T
      exact_mod_cast (by omega : 7 ≤ T.nodeCount)
    · change (7 : ℕ∞) ≤ svbSize l r 4 1
      have h1 : svbSize l r 4 1 = svbSize (fun _ : Fin 2 ↦ (3 : ℝ)) (fun _ ↦ 3) 4 1 :=
        svbSize_congr (by simp [l]) (by simp [r])
      rw [h1, svbSize_symm_of_pos (by norm_num) (by norm_num),
        svbDepthNat_eq_of_bounds (m := 1) rfl (by norm_num) (by norm_num)]; norm_num
  intro heq; rw [heq] at hmvb_le
  have h75 : (7 : ℕ∞) ≤ 5 := hsvb_ge.trans hmvb_le; norm_num at h75

/-- Concrete two-variable counterexample (`(4, 1)` and `(3, 3)` at `G = 4`) refuting
`AssumptionA1`: variable `0` has actual SVB size at least `9`, whereas its geometric mean gain
`√(4 * 1) = 2` has symmetric SVB size `7`. -/
theorem exists_not_assumptionA1 : ∃ l r : Fin 2 → ℝ, ¬ AssumptionA1 l r 4 Set.univ := by
  let l : Fin 2 → ℝ := fun i ↦ if i = 0 then 4 else 3
  let r : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 3
  refine ⟨l, r, ?_⟩; rw [assumptionA1_iff]; intro h1
  have h0 := h1 0 (Set.mem_univ 0)
  have hge9 : (9 : ℕ∞) ≤ svbSize l r 4 0 := by
    rw [le_svbSize_iff]; intro T hT hclose
    have hb := succ_le_branchCount_of_closesGap_right (by norm_num [r]) 3
      (by norm_num [r]) hT hclose
    have hn := nodeCount_eq_two_mul_branchCount_add_one T
    exact_mod_cast (by omega : 9 ≤ T.nodeCount)
  have hgm0 : geomMeanGain l r 0 = 2 := by
    rw [geomMeanGain_def]; exact sqrt_eq_of_sq (by norm_num) (by norm_num [l, r])
  have hsym7 : svbSize (geomMeanGain l r) (geomMeanGain l r) 4 0 = 7 := by
    rw [svbSize_symm_of_pos (by norm_num) (by linarith), hgm0,
      svbDepthNat_eq_of_bounds (m := 1) rfl (by norm_num) (by norm_num)]; norm_num
  rw [h0, hsym7] at hge9; norm_num at hge9

end Assumptions

end Papers.arxiv_2312_07041
