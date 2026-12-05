/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Takuya Inoue, Yusuke Nakamura, "Ehrhart
   theory on periodic graphs II: Stratified Ehrhart ring theory", arXiv:2310.19569,
   https://arxiv.org/abs/2310.19569, DOI: https://doi.org/10.5802/alco.445. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_19569.FacetCutDefs
public import Papers.arxiv_2310_19569.GradedMonoidSeries
public import Papers.arxiv_2310_19569.QuasiPolynomialThreshold

/-!
# Stratified Ehrhart Invariants, Cone Strata, and Graded Submonoids

Defines the cycle-multiplicity conditions `(R)` and `(S)`, separating half-space condition `(A)`,
threshold invariants (`StratifiedInvariants`), stratified cone decompositions, and free graded
submonoids $M_{\sigma, \Delta'}$ of Inoue–Nakamura (`arXiv:2310.19569`, Sections 4.1.3–4.1.5 and
4.3):

- **Section 4.1.3**: cycle-multiplicity conditions `(R)` and `(S)` (`SatisfiesCondR`,
  `SatisfiesCondS`) together with canonical constructions (`constructedCpx`, `constructedM`,
  `constructedR`, `constructedS`).
- **Section 4.1.4–4.1.5**: condition `(A)` (`SatisfiesCondA`), scale `h^F` (`halfspaceScaleH`),
  linear step function `alphaStepF` (`f^F`), and the Section 4.1.5 invariant package
  `StratifiedInvariants` (`\alpha`, `\alpha'`, `\beta_{\Delta, v}`, `\beta'_{\Delta, v}`,
  `\beta_{\Delta, \Delta'}`, `\beta`, `\mathrm{cpx}_\sigma(\Delta')`, `\mathrm{cpx}_\Gamma`,
  `\beta'`).
- **Section 4.3 (`\label{defi:M}`)**: graded distance epigraph `epigraphSet` (`B`), cone
  restrictions `epigraphCone` (`B(F)`) and `graphSurfaceCone` (`S(F)`), coordinate strata
  `coneStratum` (`L_{\Delta, \Delta', \Delta''}`), `coneFundDomain`
  (`\overline{L}_{\Delta, \Delta', \Delta''}`), `coneTruncated` (`L_\Delta^{\le \beta'}`), and
  free graded monoids `stratifiedSubmonoid` (`M_{\sigma, \Delta'}`).

## Main declarations

- `WeightedDirectedGraph.SatisfiesCondR`, `WeightedDirectedGraph.SatisfiesCondS`,
  `WeightedDirectedGraph.constructedCpx`, `WeightedDirectedGraph.constructedM`,
  `WeightedDirectedGraph.constructedR`, `WeightedDirectedGraph.constructedS`
- `WeightedDirectedGraph.SatisfiesCondA`, `WeightedDirectedGraph.halfspaceScaleH`,
  `WeightedDirectedGraph.alphaStepF`, `WeightedDirectedGraph.StratifiedInvariants`
- `WeightedDirectedGraph.epigraphSet`, `WeightedDirectedGraph.epigraphCone`,
  `WeightedDirectedGraph.graphSurfaceCone`, `WeightedDirectedGraph.coneStratum`,
  `WeightedDirectedGraph.coneFundDomain`, `WeightedDirectedGraph.coneTruncated`,
  `WeightedDirectedGraph.scaledCpxVec`, `WeightedDirectedGraph.stratifiedSubmonoid`

## Source correspondence

- `bound_v12.tex` Section 4.1.3–4.1.5 (lines 910–1364).
- `bound_v12.tex` Section 4.3, `\label{defi:M}` (lines 1873–1936) and `\label{thm:C2}` definitions
  (lines 2180–2210).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2310_19569

open Set Finset Filter Topology Convex
open scoped BigOperators Pointwise NNReal ENNReal Polynomial

namespace WeightedDirectedGraph

/-! ### 1. Cycle-Multiplicity Conditions `(R)`, `(S)` and Canonical Constructions (Sec 4.1.3) -/

section ConstructedRDef

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*) [AddCommGroup L]

/-- Canonical $r^F_{\sigma, v} := 0$ constructed in the proof of Lemma 4.5
(`bound_v12.tex` line 1129). -/
def constructedR : Set (LatticeReal L) → ℕ :=
  let _ := G
  fun _ ↦ 0

@[simp]
theorem constructedR_apply (F : Set (LatticeReal L)) : G.constructedR L F = 0 := by rfl

end ConstructedRDef

section CycleMultiplicityDefs

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Condition `(R)` (`bound_v12.tex` lines 921–935) for $\mathrm{cpx}_\sigma(v) \in \mathbb{N}_{>0}$
and $r^F_{\sigma, v} \in \mathbb{N}$: whenever $a \colon \mathrm{Cyc}_{\Gamma / L} \to \mathbb{N}$
satisfies $\sum_{q \in \mathrm{Cyc}(F)} a(q) w(q) > r^F_{\sigma, v}$ for all
$F \in \mathcal{H}''_{\sigma, v}$, there exists $b \colon \mathrm{Cyc}_{\Gamma / L} \to \mathbb{N}$
supported inside $a^{-1}(\mathbb{Z}_{>0}) \cap \mathrm{Cyc}_{\Gamma / L}(\sigma)$ with
$\sum_{q \in \mathrm{Cyc}(\sigma)} b(q) \mu(\langle q \rangle) = \mathrm{cpx}_\sigma(v) v$. -/
def SatisfiesCondR (σ : Set (LatticeReal L)) (v : LatticeReal L) (cpx_v : ℕ)
    (r : Set (LatticeReal L) → ℕ) : Prop :=
  0 < cpx_v ∧ ∀ a : (G.quotientGraph L).cycles → ℕ,
    (∀ F ∈ G.minFacetHalfspaceCuts L σ v,
      r F < ∑ q ∈ G.cyclesInFinset L F, a q * q.1.weight) →
    ∃ b : (G.quotientGraph L).cycles → ℕ,
      (∀ q, 0 < b q → q ∈ G.cyclesIn L σ ∧ 0 < a q) ∧
      LatticeReal.coeLattice L
        (∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2) =
        (cpx_v : ℝ) • v

theorem satisfiesCondR_def (σ : Set (LatticeReal L)) (v : LatticeReal L) (cpx_v : ℕ)
    (r : Set (LatticeReal L) → ℕ) :
    G.SatisfiesCondR L σ v cpx_v r ↔
      0 < cpx_v ∧ ∀ a : (G.quotientGraph L).cycles → ℕ,
        (∀ F ∈ G.minFacetHalfspaceCuts L σ v,
          r F < ∑ q ∈ G.cyclesInFinset L F, a q * q.1.weight) →
        ∃ b : (G.quotientGraph L).cycles → ℕ,
          (∀ q, 0 < b q → q ∈ G.cyclesIn L σ ∧ 0 < a q) ∧
          LatticeReal.coeLattice L
            (∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2) =
            (cpx_v : ℝ) • v := Iff.rfl

/-- Condition `(S)` (`bound_v12.tex` lines 937–956) for $\mathrm{cpx}_\sigma(v) \in \mathbb{N}_{>0}$
and $s^F_{\sigma, v} \in \mathbb{N}$. -/
def SatisfiesCondS (σ : Set (LatticeReal L)) (v : LatticeReal L) (cpx_v : ℕ)
    (s : Set (LatticeReal L) → ℕ) : Prop :=
  0 < cpx_v ∧ ∀ a : (G.quotientGraph L).cycles → ℕ,
    (∀ F ∈ G.minFacetHalfspaceCuts L σ v,
      s F < ∑ q ∈ G.cyclesInFinset L F, a q * q.1.weight) →
    ∃ b : (G.quotientGraph L).cycles → ℕ,
      (∀ q, 0 < b q → q ∈ G.cyclesIn L σ) ∧
      (∀ q ∈ G.cyclesIn L σ, b q ≤ a q) ∧
      LatticeReal.coeLattice L
        (∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2) =
        (cpx_v : ℝ) • v ∧
      ∀ q ∈ G.cyclesIn L σ, 0 < b q →
        ∃ q' ∈ G.cyclesIn L σ, b q' < a q' ∧ q.1.support ⊆ q'.1.support

theorem satisfiesCondS_def (σ : Set (LatticeReal L)) (v : LatticeReal L) (cpx_v : ℕ)
    (s : Set (LatticeReal L) → ℕ) :
    G.SatisfiesCondS L σ v cpx_v s ↔
      0 < cpx_v ∧ ∀ a : (G.quotientGraph L).cycles → ℕ,
        (∀ F ∈ G.minFacetHalfspaceCuts L σ v,
          s F < ∑ q ∈ G.cyclesInFinset L F, a q * q.1.weight) →
        ∃ b : (G.quotientGraph L).cycles → ℕ,
          (∀ q, 0 < b q → q ∈ G.cyclesIn L σ) ∧
          (∀ q ∈ G.cyclesIn L σ, b q ≤ a q) ∧
          LatticeReal.coeLattice L
            (∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2) =
            (cpx_v : ℝ) • v ∧
          ∀ q ∈ G.cyclesIn L σ, 0 < b q →
            ∃ q' ∈ G.cyclesIn L σ, b q' < a q' ∧ q.1.support ⊆ q'.1.support := Iff.rfl

/-- Union $S_{\sigma, v} := \bigcup_{F \in \mathcal{H}''_{\sigma, v}} F \subseteq
\mathrm{Im}(\nu) \cap \sigma$ (`bound_v12.tex` line 970). -/
def unionMinHalfspaceCuts (σ : Set (LatticeReal L)) (v : LatticeReal L) :
    Set (LatticeReal L) :=
  ⋃ F ∈ G.minFacetHalfspaceCuts L σ v, F

theorem unionMinHalfspaceCuts_def (σ : Set (LatticeReal L)) (v : LatticeReal L) :
    G.unionMinHalfspaceCuts L σ v = ⋃ F ∈ G.minFacetHalfspaceCuts L σ v, F := by rfl

@[simp]
theorem mem_unionMinHalfspaceCuts_iff {σ : Set (LatticeReal L)} {v z : LatticeReal L} :
    z ∈ G.unionMinHalfspaceCuts L σ v ↔
      ∃ F ∈ G.minFacetHalfspaceCuts L σ v, z ∈ F := by
  rw [unionMinHalfspaceCuts_def, Set.mem_iUnion₂]
  simp only [exists_prop]

/-- Defining scale predicate for $\mathrm{cpx}_\sigma(v)$ in the proof of Lemma 4.5
(`bound_v12.tex` lines 972–980). -/
def IsCpxScale (σ : Set (LatticeReal L)) (v : LatticeReal L) (k : ℕ) : Prop :=
  0 < k ∧ ∀ Gc : Finset (G.quotientGraph L).cycles,
    (∀ q ∈ Gc, G.cycleNormMap L q ∈ G.unionMinHalfspaceCuts L σ v) →
    v ∈ convexHull ℝ ((Gc : Set (G.quotientGraph L).cycles).image (G.cycleNormMap L)) →
    ∃ c : (G.quotientGraph L).cycles → ℕ,
      LatticeReal.coeLattice L (∑ q ∈ Gc, c q • G.cycleDisplacement L q.1 q.2) = (k : ℝ) • v

theorem isCpxScale_def (σ : Set (LatticeReal L)) (v : LatticeReal L) (k : ℕ) :
    G.IsCpxScale L σ v k ↔
      0 < k ∧ ∀ Gc : Finset (G.quotientGraph L).cycles,
        (∀ q ∈ Gc, G.cycleNormMap L q ∈ G.unionMinHalfspaceCuts L σ v) →
        v ∈ convexHull ℝ ((Gc : Set (G.quotientGraph L).cycles).image (G.cycleNormMap L)) →
        ∃ c : (G.quotientGraph L).cycles → ℕ,
          LatticeReal.coeLattice L (∑ q ∈ Gc, c q • G.cycleDisplacement L q.1 q.2) =
            (k : ℝ) • v := Iff.rfl

/-- Canonical $\mathrm{cpx}_\sigma(v) \in \mathbb{N}_{>0}$ constructed as the minimum `k`
satisfying `IsCpxScale` (`bound_v12.tex` line 972). -/
noncomputable def constructedCpx (σ : Set (LatticeReal L)) (v : LatticeReal L) : ℕ := by
  classical exact if h : ∃ k : ℕ, G.IsCpxScale L σ v k then Nat.find h else 1

theorem constructedCpx_pos (σ : Set (LatticeReal L)) (v : LatticeReal L) :
    0 < G.constructedCpx L σ v := by
  classical
  dsimp only [constructedCpx]
  split_ifs with h
  · exact (Nat.find_spec h).1
  · exact zero_lt_one

theorem constructedCpx_spec {σ : Set (LatticeReal L)} {v : LatticeReal L}
    (h : ∃ k : ℕ, G.IsCpxScale L σ v k) :
    G.IsCpxScale L σ v (G.constructedCpx L σ v) := by
  classical
  dsimp only [constructedCpx]
  simp only [h, ↓reduceDIte]
  exact Nat.find_spec h

theorem constructedCpx_min {σ : Set (LatticeReal L)} {v : LatticeReal L} {k : ℕ}
    (hk : G.IsCpxScale L σ v k) :
    G.constructedCpx L σ v ≤ k := by
  classical
  have h : ∃ k' : ℕ, G.IsCpxScale L σ v k' := ⟨k, hk⟩
  dsimp only [constructedCpx]
  simp only [h, ↓reduceDIte]
  exact Nat.find_min' h hk

/-- Defining bound predicate for $m_{\sigma, v}(u)$ in the proof of Lemma 4.5
(`bound_v12.tex` lines 986–995). -/
def IsMScale (σ : Set (LatticeReal L)) (v u : LatticeReal L) (ℓ : ℕ) : Prop :=
  0 < ℓ ∧ ∀ (Gu : Finset (LatticeReal L)) (w : LatticeReal L → ℝ),
    (Gu : Set (LatticeReal L)) ⊆ G.unionMinHalfspaceCuts L σ v →
    LinearIndependent ℝ ((↑) : Gu → LatticeReal L) →
    u ∈ Gu → (∀ x ∈ Gu, 0 ≤ w x) → ∑ x ∈ Gu, w x = 1 → ∑ x ∈ Gu, w x • x = v →
    (G.constructedCpx L σ v : ℝ) * w u ≤ (ℓ : ℝ)

theorem isMScale_def (σ : Set (LatticeReal L)) (v u : LatticeReal L) (ℓ : ℕ) :
    G.IsMScale L σ v u ℓ ↔
      0 < ℓ ∧ ∀ (Gu : Finset (LatticeReal L)) (w : LatticeReal L → ℝ),
        (Gu : Set (LatticeReal L)) ⊆ G.unionMinHalfspaceCuts L σ v →
        LinearIndependent ℝ ((↑) : Gu → LatticeReal L) →
        u ∈ Gu → (∀ x ∈ Gu, 0 ≤ w x) → ∑ x ∈ Gu, w x = 1 → ∑ x ∈ Gu, w x • x = v →
        (G.constructedCpx L σ v : ℝ) * w u ≤ (ℓ : ℝ) := Iff.rfl

theorem exists_isMScale (σ : Set (LatticeReal L)) (v u : LatticeReal L) :
    ∃ ℓ : ℕ, G.IsMScale L σ v u ℓ := by
  refine ⟨G.constructedCpx L σ v, G.constructedCpx_pos L σ v,
    fun Gu w _ _ hu hw_nn hw_sum _ ↦ ?_⟩
  have hwu_le : w u ≤ 1 := by
    rw [← hw_sum]
    exact Finset.single_le_sum hw_nn hu
  nlinarith [Nat.cast_nonneg (α := ℝ) (G.constructedCpx L σ v)]

/-- Canonical $m_{\sigma, v}(u) \in \mathbb{N}_{>0}$ constructed as the minimum `ℓ` satisfying
`IsMScale` (`bound_v12.tex` line 987). -/
noncomputable def constructedM (σ : Set (LatticeReal L)) (v u : LatticeReal L) : ℕ := by
  classical exact Nat.find (G.exists_isMScale L σ v u)

theorem constructedM_spec (σ : Set (LatticeReal L)) (v u : LatticeReal L) :
    G.IsMScale L σ v u (G.constructedM L σ v u) := by
  classical exact Nat.find_spec (G.exists_isMScale L σ v u)

theorem constructedM_min {σ : Set (LatticeReal L)} {v u : LatticeReal L} {ℓ : ℕ}
    (hℓ : G.IsMScale L σ v u ℓ) : G.constructedM L σ v u ≤ ℓ := by
  classical exact Nat.find_min' (G.exists_isMScale L σ v u) hℓ

/-- Set $\mathrm{Len}(\{u\}) := \{w(q) \mid q \in \mathrm{Cyc}_{\Gamma / L}(\{u\})\}$
(`bound_v12.tex` line 999). -/
noncomputable def cycleWeightsAt (u : LatticeReal L) : Finset ℕ :=
  (G.cyclesInFinset L {u}).image fun q ↦ q.1.weight

theorem cycleWeightsAt_def (u : LatticeReal L) :
    G.cycleWeightsAt L u = (G.cyclesInFinset L {u}).image fun q ↦ q.1.weight := by rfl

@[simp]
theorem mem_cycleWeightsAt_iff {u : LatticeReal L} {d : ℕ} :
    d ∈ G.cycleWeightsAt L u ↔
      ∃ q : (G.quotientGraph L).cycles, G.cycleNormMap L q = u ∧ q.1.weight = d := by
  simp [cycleWeightsAt_def]

/-- Set $\mathrm{Cyc}^d_{\Gamma / L}(\{u\}) := \{q \in \mathrm{Cyc}_{\Gamma / L}(\{u\}) \mid
w(q) = d\}$ (`bound_v12.tex` line 1001). -/
noncomputable def cyclesAtWeight (u : LatticeReal L) (d : ℕ) :
    Finset (G.quotientGraph L).cycles :=
  (G.cyclesInFinset L {u}).filter fun q ↦ q.1.weight = d

theorem cyclesAtWeight_def (u : LatticeReal L) (d : ℕ) :
    G.cyclesAtWeight L u d = (G.cyclesInFinset L {u}).filter fun q ↦ q.1.weight = d := by rfl

@[simp]
theorem mem_cyclesAtWeight_iff {u : LatticeReal L} {d : ℕ} {q : (G.quotientGraph L).cycles} :
    q ∈ G.cyclesAtWeight L u d ↔ G.cycleNormMap L q = u ∧ q.1.weight = d := by
  simp [cyclesAtWeight_def]

/-- Support count $\mathrm{num}(u, d) := \#\{\mathrm{supp}(q) \mid q \in
\mathrm{Cyc}^d_{\Gamma / L}(\{u\})\}$ (`bound_v12.tex` line 1003). -/
noncomputable def cycleSupportCount (u : LatticeReal L) (d : ℕ) : ℕ :=
  ((fun q : (G.quotientGraph L).cycles ↦ q.1.support) ''
    (G.cyclesAtWeight L u d : Set (G.quotientGraph L).cycles)).ncard

theorem cycleSupportCount_def (u : LatticeReal L) (d : ℕ) :
    G.cycleSupportCount L u d =
      ((fun q : (G.quotientGraph L).cycles ↦ q.1.support) ''
        (G.cyclesAtWeight L u d : Set (G.quotientGraph L).cycles)).ncard := by rfl

/-- Canonical $s^F_{\sigma, v} \in \mathbb{N}$ constructed in the proof of Lemma 4.5
(`bound_v12.tex` lines 1007–1012). -/
noncomputable def constructedS (σ : Set (LatticeReal L)) (v : LatticeReal L)
    (F : Set (LatticeReal L)) : ℕ := by
  classical
  let U := ((G.cyclesFinset L).image (G.cycleNormMap L)).filter (· ∈ F)
  exact ∑ u ∈ U, ∑ d ∈ G.cycleWeightsAt L u,
    (G.constructedM L σ v u + d * (G.cycleSupportCount L u d - 1))

theorem constructedS_def (σ : Set (LatticeReal L)) (v : LatticeReal L)
    (F : Set (LatticeReal L)) [DecidableEq (LatticeReal L)] [DecidablePred (· ∈ F)] :
    G.constructedS L σ v F =
      ∑ u ∈ ((G.cyclesFinset L).image (G.cycleNormMap L)).filter (· ∈ F),
        ∑ d ∈ G.cycleWeightsAt L u,
          (G.constructedM L σ v u + d * (G.cycleSupportCount L u d - 1)) := by
  classical
  dsimp only [constructedS]
  congr 1
  ext u
  simp

end CycleMultiplicityDefs

/-! ### 2. Condition `(A)`, Scale `h^F`, and `StratifiedInvariants` (Sec 4.1.4–4.1.5) -/

section InvariantPackage

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Conditions `(A1)` and `(A2)` (`bound_v12.tex` lines 1146–1153) on vertex weights
$a \colon V(\Delta) \to \mathbb{R}$ for $v \in V(\Delta)$ and $F \in \mathcal{H}''_{\sigma, v}$. -/
def SatisfiesCondA {Δ : Set (LatticeReal L)} (v : Δ.extremePoints ℝ) (F : Set (LatticeReal L))
    (a : Δ.extremePoints ℝ → ℝ) : Prop :=
  (∀ v' : Δ.extremePoints ℝ, a v' ∈ Set.Ioc 0 1) ∧
    a v ∈ Set.Ioo 0 1 ∧
    Set.range (G.cycleNormMap L) \ F ⊆
      basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1)

theorem satisfiesCondA_def {Δ : Set (LatticeReal L)} (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)) (a : Δ.extremePoints ℝ → ℝ) :
    G.SatisfiesCondA L v F a ↔
      (∀ v' : Δ.extremePoints ℝ, a v' ∈ Set.Ioc 0 1) ∧
        a v ∈ Set.Ioo 0 1 ∧
        Set.range (G.cycleNormMap L) \ F ⊆
          basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1) := Iff.rfl

/-- Maximum scale $h^F_{\Delta, v} := \sup\{\alpha \ge 0 \mid \alpha P_\Gamma \subseteq
H(\{a(v') v' \mid v' \in V(\Delta)\})\}$ (`bound_v12.tex` equation `(H)`, line 1158). -/
noncomputable def halfspaceScaleH {Δ : Set (LatticeReal L)} (a : Δ.extremePoints ℝ → ℝ) : ℝ :=
  sSup {α : ℝ | 0 ≤ α ∧ α • G.growthPolytope L ⊆
    basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1)}

theorem halfspaceScaleH_def {Δ : Set (LatticeReal L)} (a : Δ.extremePoints ℝ → ℝ) :
    G.halfspaceScaleH L a = sSup {α : ℝ | 0 ≤ α ∧ α • G.growthPolytope L ⊆
      basisHalfspace (Set.range fun v' : Δ.extremePoints ℝ ↦ a v' • v'.1)} := by rfl

/-- Linear threshold function $f^F(t)$ of Lemma 4.13(1) (`bound_v12.tex` line 1606), unifying
$\alpha^F_{\Delta, v} = f^F(r^F_{\sigma, v})$ and $\alpha'^{F}_{\Delta, v} = f^F(s^F_{\sigma, v})$
(lines 1327–1333). -/
noncomputable def alphaStepF (Φ : V → LatticeReal L) (x₀ : V) (C'₂ a_v h_val t : ℝ) : ℝ :=
  have : Finite (QuotVertex L V) := hG_per.finite_quotient_vertex
  (a_v / (1 - a_v)) * (G.distDiffLower L Φ x₀ / h_val + C'₂ +
    ((1 - h_val) / h_val) *
      (t + (G.maxEdgeWeight L : ℝ) * ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ)))

theorem alphaStepF_def (Φ : V → LatticeReal L) (x₀ : V) (C'₂ a_v h_val t : ℝ) :
    G.alphaStepF L Φ x₀ C'₂ a_v h_val t =
      (a_v / (1 - a_v)) * (G.distDiffLower L Φ x₀ / h_val + C'₂ +
        ((1 - h_val) / h_val) *
          (t + (G.maxEdgeWeight L : ℝ) * ((Nat.card (QuotVertex L V) - 1 : ℕ) : ℝ))) := by rfl

/-- Complete choice of Section 4.1 invariants $(T_\sigma, \mathrm{cpx}, r, s, a, C'_2)$ on a
strongly connected $n$-dimensional periodic graph $(\Gamma, L)$ with basepoint $x_0$ and periodic
realization $\Phi$ (`\Phi(x_0) = 0`), satisfying $(\diamondsuit)_1$, $(\diamondsuit)_2$, `(R)`,
`(S)`, `(A1)`, `(A2)`, and $C_2 \le C'_2$. -/
structure StratifiedInvariants (Φ : V → LatticeReal L) (x₀ : V) where
  /-- Facet triangulation $T_\sigma$ for each $\sigma \in \mathrm{Facet}(P_\Gamma)$. -/
  tri : ∀ σ : Set (LatticeReal L), IsFacet (G.growthPolytope L) σ → Set (Set (LatticeReal L))
  /-- Rationality $(\diamondsuit)_1$ of each facet triangulation $T_\sigma$. -/
  rational_tri : ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ),
    IsRationalTriangulation L σ (tri σ hσ)
  /-- Cycle-adapted face property $(\diamondsuit)_2$ of each facet triangulation $T_\sigma$. -/
  adapted_tri : ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ),
    G.IsCycleAdaptedTriangulation L σ (tri σ hσ)
  /-- Vertex period $\mathrm{cpx}_\sigma(v) \in \mathbb{N}_{>0}$. -/
  cpx : Set (LatticeReal L) → LatticeReal L → ℕ
  /-- Cycle threshold $r^F_{\sigma, v} \in \mathbb{N}$. -/
  rVal : Set (LatticeReal L) → LatticeReal L → Set (LatticeReal L) → ℕ
  /-- Cycle threshold $s^F_{\sigma, v} \in \mathbb{N}$. -/
  sVal : Set (LatticeReal L) → LatticeReal L → Set (LatticeReal L) → ℕ
  /-- Condition `(R)` for every facet $\sigma$, $\Delta \in T_\sigma$, and $v \in V(\Delta)$. -/
  condR : ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    (Δ : Set (LatticeReal L)), Δ ∈ tri σ hσ → ∀ v ∈ Δ.extremePoints ℝ,
    G.SatisfiesCondR L σ v (cpx σ v) (rVal σ v)
  /-- Condition `(S)` for every facet $\sigma$, $\Delta \in T_\sigma$, and $v \in V(\Delta)$. -/
  condS : ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    (Δ : Set (LatticeReal L)), Δ ∈ tri σ hσ → ∀ v ∈ Δ.extremePoints ℝ,
    G.SatisfiesCondS L σ v (cpx σ v) (sVal σ v)
  /-- Half-space vertex weights $a^F_{\Delta, v}(v')$ for $\Delta \in T_\sigma$, $v \in V(\Delta)$,
  and $F \in \mathcal{H}''_{\sigma, v}$. -/
  aVal : ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    (Δ : Set (LatticeReal L)), Δ ∈ tri σ hσ →
    Δ.extremePoints ℝ → Set (LatticeReal L) → Δ.extremePoints ℝ → ℝ
  /-- Conditions `(A1)` and `(A2)` on `aVal`. -/
  condA : ∀ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    (Δ : Set (LatticeReal L)) (hΔ : Δ ∈ tri σ hσ) (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)), F ∈ G.minFacetHalfspaceCuts L σ v.1 →
    G.SatisfiesCondA L v F (aVal σ hσ Δ hΔ v F)
  /-- Upper bound $C'_2 \ge 0$ on $C_2(\Gamma, \Phi, x_0)$. -/
  c2Bound : ℝ
  /-- Nonnegativity $0 \le C'_2$. -/
  c2Bound_nonneg : 0 ≤ c2Bound
  /-- Upper-bound condition $C_2(\Gamma, \Phi, x_0) \le C'_2$. -/
  distDiffUpper_le : G.distDiffUpper L Φ x₀ ≤ c2Bound

namespace StratifiedInvariants

variable {G L} {Φ : V → LatticeReal L} {x₀ : V} (inv : G.StratifiedInvariants L Φ x₀)

/-- Scale $h^F_{\Delta, v}$ attached to `inv.aVal` (`bound_v12.tex` line 1158). -/
noncomputable def hVal (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)) : ℝ :=
  G.halfspaceScaleH L (inv.aVal σ hσ Δ hΔ v F)

theorem hVal_def (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)) :
    inv.hVal σ hσ hΔ v F = G.halfspaceScaleH L (inv.aVal σ hσ Δ hΔ v F) := by rfl

/-- Threshold $\alpha^F_{\Delta, v}$ (`bound_v12.tex` line 1327). -/
noncomputable def alphaF (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)) : ℝ :=
  G.alphaStepF L Φ x₀ inv.c2Bound (inv.aVal σ hσ Δ hΔ v F v) (inv.hVal σ hσ hΔ v F)
    (inv.rVal σ v.1 F : ℝ)

theorem alphaF_def (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)) :
    inv.alphaF σ hσ hΔ v F =
      G.alphaStepF L Φ x₀ inv.c2Bound (inv.aVal σ hσ Δ hΔ v F v) (inv.hVal σ hσ hΔ v F)
        (inv.rVal σ v.1 F : ℝ) := by rfl

/-- Threshold $\alpha'^{F}_{\Delta, v}$ (`bound_v12.tex` line 1330). -/
noncomputable def alphaPrimeF (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)) : ℝ :=
  G.alphaStepF L Φ x₀ inv.c2Bound (inv.aVal σ hσ Δ hΔ v F v) (inv.hVal σ hσ hΔ v F)
    (inv.sVal σ v.1 F : ℝ)

theorem alphaPrimeF_def (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    (F : Set (LatticeReal L)) :
    inv.alphaPrimeF σ hσ hΔ v F =
      G.alphaStepF L Φ x₀ inv.c2Bound (inv.aVal σ hσ Δ hΔ v F v) (inv.hVal σ hσ hΔ v F)
        (inv.sVal σ v.1 F : ℝ) := by rfl

/-- Threshold $\alpha_{\Delta, v} := \max_{F \in \mathcal{H}''_{\sigma, v}} \alpha^F_{\Delta, v}$
(`bound_v12.tex` line 1336). -/
noncomputable def alphaVal (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) : ℝ := by
  classical
  exact (G.finite_minFacetHalfspaceCuts σ v.1).toFinset.sup'
    ((G.finite_minFacetHalfspaceCuts σ v.1).toFinset_nonempty.mpr
      (G.nonempty_minFacetHalfspaceCuts σ v.1))
    (inv.alphaF σ hσ hΔ v)

theorem alphaF_le_alphaVal (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ)
    {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.alphaF σ hσ hΔ v F ≤ inv.alphaVal σ hσ hΔ v := by
  classical
  exact Finset.le_sup' (inv.alphaF σ hσ hΔ v)
    ((G.finite_minFacetHalfspaceCuts σ v.1).mem_toFinset.mpr hF)

theorem alphaVal_le_iff (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) {c : ℝ} :
    inv.alphaVal σ hσ hΔ v ≤ c ↔
      ∀ F ∈ G.minFacetHalfspaceCuts L σ v.1, inv.alphaF σ hσ hΔ v F ≤ c := by
  classical
  dsimp only [alphaVal]
  rw [Finset.sup'_le_iff]
  simp

theorem exists_alphaF_eq_alphaVal (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) :
    ∃ F ∈ G.minFacetHalfspaceCuts L σ v.1, inv.alphaF σ hσ hΔ v F = inv.alphaVal σ hσ hΔ v := by
  classical
  dsimp only [alphaVal]
  obtain ⟨F, hF, heq⟩ := Finset.exists_mem_eq_sup'
    ((G.finite_minFacetHalfspaceCuts σ v.1).toFinset_nonempty.mpr
      (G.nonempty_minFacetHalfspaceCuts σ v.1))
    (inv.alphaF σ hσ hΔ v)
  exact ⟨F, (G.finite_minFacetHalfspaceCuts σ v.1).mem_toFinset.mp hF, heq.symm⟩

/-- Threshold $\alpha'_{\Delta, v} := \max_{F \in \mathcal{H}''_{\sigma, v}}
\alpha'^{F}_{\Delta, v}$ (`bound_v12.tex` line 1337). -/
noncomputable def alphaPrimeVal (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) : ℝ := by
  classical
  exact (G.finite_minFacetHalfspaceCuts σ v.1).toFinset.sup'
    ((G.finite_minFacetHalfspaceCuts σ v.1).toFinset_nonempty.mpr
      (G.nonempty_minFacetHalfspaceCuts σ v.1))
    (inv.alphaPrimeF σ hσ hΔ v)

theorem alphaPrimeF_le_alphaPrimeVal (σ : Set (LatticeReal L))
    (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (v : Δ.extremePoints ℝ) {F : Set (LatticeReal L)} (hF : F ∈ G.minFacetHalfspaceCuts L σ v.1) :
    inv.alphaPrimeF σ hσ hΔ v F ≤ inv.alphaPrimeVal σ hσ hΔ v := by
  classical
  exact Finset.le_sup' (inv.alphaPrimeF σ hσ hΔ v)
    ((G.finite_minFacetHalfspaceCuts σ v.1).mem_toFinset.mpr hF)

theorem alphaPrimeVal_le_iff (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) {c : ℝ} :
    inv.alphaPrimeVal σ hσ hΔ v ≤ c ↔
      ∀ F ∈ G.minFacetHalfspaceCuts L σ v.1, inv.alphaPrimeF σ hσ hΔ v F ≤ c := by
  classical
  dsimp only [alphaPrimeVal]
  rw [Finset.sup'_le_iff]
  simp

theorem exists_alphaPrimeF_eq_alphaPrimeVal (σ : Set (LatticeReal L))
    (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (v : Δ.extremePoints ℝ) :
    ∃ F ∈ G.minFacetHalfspaceCuts L σ v.1,
      inv.alphaPrimeF σ hσ hΔ v F = inv.alphaPrimeVal σ hσ hΔ v := by
  classical
  dsimp only [alphaPrimeVal]
  obtain ⟨F, hF, heq⟩ := Finset.exists_mem_eq_sup'
    ((G.finite_minFacetHalfspaceCuts σ v.1).toFinset_nonempty.mpr
      (G.nonempty_minFacetHalfspaceCuts σ v.1))
    (inv.alphaPrimeF σ hσ hΔ v)
  exact ⟨F, (G.finite_minFacetHalfspaceCuts σ v.1).mem_toFinset.mp hF, heq.symm⟩

/-- Threshold $\beta_{\Delta, v} := \max\{\alpha_{\Delta, v},
\alpha'_{\Delta, v} - \mathrm{cpx}_\sigma(v)\}$ (`bound_v12.tex` line 1341). -/
noncomputable def betaVertex (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) : ℝ :=
  max (inv.alphaVal σ hσ hΔ v) (inv.alphaPrimeVal σ hσ hΔ v - (inv.cpx σ v.1 : ℝ))

theorem betaVertex_def (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) :
    inv.betaVertex σ hσ hΔ v =
      max (inv.alphaVal σ hσ hΔ v) (inv.alphaPrimeVal σ hσ hΔ v - (inv.cpx σ v.1 : ℝ)) := by rfl

/-- Upper band bound $\beta'_{\Delta, v} := \beta_{\Delta, v} + \mathrm{cpx}_\sigma(v)$
(`bound_v12.tex` line 1342). -/
noncomputable def betaPrimeVertex (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) : ℝ :=
  inv.betaVertex σ hσ hΔ v + (inv.cpx σ v.1 : ℝ)

theorem betaPrimeVertex_def (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (v : Δ.extremePoints ℝ) :
    inv.betaPrimeVertex σ hσ hΔ v = inv.betaVertex σ hσ hΔ v + (inv.cpx σ v.1 : ℝ) := by rfl

/-- Face sum $\beta_{\Delta, \Delta'} := \sum_{v \in V(\Delta')} \beta_{\Delta, v}$
(`bound_v12.tex` line 1346). -/
noncomputable def betaFace (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (Δ' : Set (LatticeReal L)) : ℝ := by
  classical
  have hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  exact ∑ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)).filter
      (fun v ↦ v.1 ∈ Δ'.extremePoints ℝ),
    inv.betaVertex σ hσ hΔ v

theorem betaFace_eq_sum (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) (Δ' : Set (LatticeReal L))
    [Fintype (Δ.extremePoints ℝ)]
    [DecidablePred (fun v : Δ.extremePoints ℝ ↦ v.1 ∈ Δ'.extremePoints ℝ)] :
    inv.betaFace σ hσ hΔ Δ' =
      ∑ v ∈ (Finset.univ : Finset (Δ.extremePoints ℝ)).filter
          (fun v ↦ v.1 ∈ Δ'.extremePoints ℝ),
        inv.betaVertex σ hσ hΔ v := by
  classical
  dsimp only [betaFace]
  congr 1
  ext v
  simp

/-- Finite set of all $(\sigma, \Delta)$ with $\sigma \in \mathrm{Facet}(P_\Gamma)$ and
$\Delta \in T_\sigma$. -/
noncomputable def facetSimplexFinset : Finset (Set (LatticeReal L) × Set (LatticeReal L)) := by
  classical
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  let hF_fin := finite_facets_of_isModuleTopology (G.isPolytope_growthPolytope (L := L))
  exact hF_fin.toFinset.attach.biUnion fun σ ↦
    let hσ : IsFacet (G.growthPolytope L) σ.1 := hF_fin.mem_toFinset.mp σ.2
    ((inv.rational_tri σ.1 hσ).isPolytopeTriangulation.finite.toFinset).image fun Δ ↦ (σ.1, Δ)

@[simp]
theorem mem_facetSimplexFinset_iff {p : Set (LatticeReal L) × Set (LatticeReal L)} :
    p ∈ inv.facetSimplexFinset ↔
      ∃ hσ : IsFacet (G.growthPolytope L) p.1, p.2 ∈ inv.tri p.1 hσ := by
  classical
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  dsimp only [facetSimplexFinset]
  rcases p with ⟨σ, Δ⟩
  simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Subtype.exists,
    Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_image, Prod.mk.injEq]
  constructor
  · rintro ⟨σ', hσ', Δ', hΔ', rfl, rfl⟩
    exact ⟨hσ', hΔ'⟩
  · rintro ⟨hσ, hΔ⟩
    exact ⟨σ, hσ, Δ, hΔ, rfl, rfl⟩

theorem nonempty_facetSimplexFinset (hG : G.IsStronglyConnected) [Nonempty V] :
    inv.facetSimplexFinset.Nonempty := by
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  have h0_int := G.zero_mem_interior_growthPolytope (L := L) hG
  have hn_pos : 1 ≤ Module.finrank ℝ (LatticeReal L) := by
    rw [G.finrank_latticeReal (L := L)]; exact hG_per.pos_dim
  obtain ⟨σ, hσ, _⟩ := exists_isFacet_mem_coneOver (G.isPolytope_growthPolytope (L := L))
    h0_int hn_pos 0
  have hσ_ne : σ.Nonempty := hσ.nonempty
  rw [(inv.rational_tri σ hσ).isPolytopeTriangulation.2.2.1] at hσ_ne
  obtain ⟨_, hx⟩ := hσ_ne
  obtain ⟨Δ, hΔ, _⟩ := Set.mem_iUnion₂.mp hx
  exact ⟨(σ, Δ), inv.mem_facetSimplexFinset_iff.mpr ⟨hσ, hΔ⟩⟩

/-- Global threshold $\beta := C'_2 + \max\{\beta_{\Delta, \Delta} \mid \sigma \in
\mathrm{Facet}(P_\Gamma),\ \Delta \in T_\sigma\}$ (`bound_v12.tex` line 1350). -/
noncomputable def betaTotal : ℝ := by
  classical
  exact if hne : inv.facetSimplexFinset.attach.Nonempty then
    inv.c2Bound + inv.facetSimplexFinset.attach.sup' hne fun p ↦
      let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
      inv.betaFace p.1.1 hmem.choose hmem.choose_spec p.1.2
  else inv.c2Bound

theorem c2Bound_add_betaFace_le_betaTotal (σ : Set (LatticeReal L))
    (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) :
    inv.c2Bound + inv.betaFace σ hσ hΔ Δ ≤ inv.betaTotal := by
  classical
  have hp : (σ, Δ) ∈ inv.facetSimplexFinset := inv.mem_facetSimplexFinset_iff.mpr ⟨hσ, hΔ⟩
  have hne : inv.facetSimplexFinset.attach.Nonempty := ⟨⟨(σ, Δ), hp⟩, Finset.mem_attach _ _⟩
  dsimp only [betaTotal]
  simp only [hne, ↓reduceDIte]
  have hle := Finset.le_sup' (s := inv.facetSimplexFinset.attach)
    (f := fun p ↦
      let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
      inv.betaFace p.1.1 hmem.choose hmem.choose_spec p.1.2)
    (b := ⟨(σ, Δ), hp⟩) (Finset.mem_attach _ _)
  linarith

theorem exists_betaTotal_eq (hG : G.IsStronglyConnected) [Nonempty V] :
    ∃ (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
      (Δ : Set (LatticeReal L)) (hΔ : Δ ∈ inv.tri σ hσ),
      inv.betaTotal = inv.c2Bound + inv.betaFace σ hσ hΔ Δ := by
  classical
  have hne : inv.facetSimplexFinset.attach.Nonempty :=
    Finset.attach_nonempty_iff.mpr (inv.nonempty_facetSimplexFinset hG)
  dsimp only [betaTotal]
  simp only [hne, ↓reduceDIte]
  obtain ⟨⟨⟨σ, Δ⟩, hp⟩, _, heq⟩ := Finset.exists_mem_eq_sup' hne fun p ↦
    let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
    inv.betaFace p.1.1 hmem.choose hmem.choose_spec p.1.2
  let hmem := inv.mem_facetSimplexFinset_iff.mp hp
  exact ⟨σ, hmem.choose, Δ, hmem.choose_spec, by linarith⟩

/-- Face least common multiple $\mathrm{cpx}_\sigma(\Delta') := \mathrm{LCM}\{\mathrm{cpx}_\sigma(v)
\mid v \in V(\Delta')\}$ (`bound_v12.tex` line 1356). -/
noncomputable def cpxFace (σ Δ' : Set (LatticeReal L)) (hΔ'_fin : (Δ'.extremePoints ℝ).Finite) :
    ℕ :=
  natFinsetLcm (hΔ'_fin.toFinset.image (inv.cpx σ))

theorem cpxFace_def (σ Δ' : Set (LatticeReal L)) (hΔ'_fin : (Δ'.extremePoints ℝ).Finite) :
    inv.cpxFace σ Δ' hΔ'_fin = natFinsetLcm (hΔ'_fin.toFinset.image (inv.cpx σ)) := by
  rfl

theorem cpx_dvd_cpxFace {σ Δ' : Set (LatticeReal L)} (hΔ'_fin : (Δ'.extremePoints ℝ).Finite)
    {v : LatticeReal L} (hv : v ∈ Δ'.extremePoints ℝ) :
    inv.cpx σ v ∣ inv.cpxFace σ Δ' hΔ'_fin := by
  classical
  exact dvd_natFinsetLcm (Finset.mem_image.mpr ⟨v, hΔ'_fin.mem_toFinset.mpr hv, rfl⟩)

theorem cpxFace_pos {σ : Set (LatticeReal L)} (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    {Δ' : Set (LatticeReal L)} (hΔ'_sub : Δ'.extremePoints ℝ ⊆ Δ.extremePoints ℝ)
    (hΔ'_fin : (Δ'.extremePoints ℝ).Finite) :
    0 < inv.cpxFace σ Δ' hΔ'_fin := by
  classical
  refine natFinsetLcm_pos fun k hk ↦ ?_
  obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hk
  exact (inv.condR σ hσ Δ hΔ v (hΔ'_sub (hΔ'_fin.mem_toFinset.mp hv))).1

/-- Global quasi-period $\mathrm{cpx}_\Gamma := \mathrm{LCM}\{\mathrm{cpx}_\sigma(\Delta) \mid
\sigma \in \mathrm{Facet}(P_\Gamma),\ \Delta \in T_\sigma\}$ (`bound_v12.tex` line 1361). -/
noncomputable def cpxTotal : ℕ := by
  classical
  exact natFinsetLcm <| inv.facetSimplexFinset.attach.image fun p ↦
    let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
    let hfin := ((inv.rational_tri p.1.1 hmem.choose).isPolytopeTriangulation.isAffineSimplexOfDim
      hmem.choose_spec).extremePoints_finite
    inv.cpxFace p.1.1 p.1.2 hfin

theorem cpxFace_dvd_cpxTotal (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) :
    inv.cpxFace σ Δ
        ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim
          hΔ).extremePoints_finite ∣
      inv.cpxTotal := by
  classical
  have hp : (σ, Δ) ∈ inv.facetSimplexFinset := inv.mem_facetSimplexFinset_iff.mpr ⟨hσ, hΔ⟩
  exact dvd_natFinsetLcm (Finset.mem_image.mpr ⟨⟨(σ, Δ), hp⟩, Finset.mem_attach _ _, rfl⟩)

theorem cpx_dvd_cpxTotal (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) {v : LatticeReal L}
    (hv : v ∈ Δ.extremePoints ℝ) :
    inv.cpx σ v ∣ inv.cpxTotal :=
  dvd_trans
    (inv.cpx_dvd_cpxFace
      ((inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim
        hΔ).extremePoints_finite hv)
    (inv.cpxFace_dvd_cpxTotal σ hσ hΔ)

theorem cpxTotal_pos : 0 < inv.cpxTotal := by
  classical
  refine natFinsetLcm_pos fun k hk ↦ ?_
  obtain ⟨p, _, rfl⟩ := Finset.mem_image.mp hk
  let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
  exact inv.cpxFace_pos hmem.choose hmem.choose_spec Set.Subset.rfl _

/-- Sum $\sum_{v \in V(\Delta)} \beta'_{\Delta, v}$ on a facet simplex $\Delta \in T_\sigma$. -/
noncomputable def sumBetaPrimeVertex (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) : ℝ := by
  classical
  have hΔ_simp := (inv.rational_tri σ hσ).isPolytopeTriangulation.isAffineSimplexOfDim hΔ
  let _ : Fintype (Δ.extremePoints ℝ) := hΔ_simp.extremePoints_finite.fintype
  exact ∑ v : Δ.extremePoints ℝ, inv.betaPrimeVertex σ hσ hΔ v

theorem sumBetaPrimeVertex_eq (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) [Fintype (Δ.extremePoints ℝ)] :
    inv.sumBetaPrimeVertex σ hσ hΔ = ∑ v : Δ.extremePoints ℝ, inv.betaPrimeVertex σ hσ hΔ v := by
  classical
  dsimp only [sumBetaPrimeVertex]
  congr 1
  ext v
  simp

/-- Global upper threshold $\beta' := C'_2 + \max\{\sum_{v \in V(\Delta)} \beta'_{\Delta, v} \mid
\sigma \in \mathrm{Facet}(P_\Gamma),\ \Delta \in T_\sigma\}$ (`bound_v12.tex` Theorem 4.24,
`\label{thm:C2}`, line 2207). -/
noncomputable def betaPrimeTotal : ℝ := by
  classical
  exact if hne : inv.facetSimplexFinset.attach.Nonempty then
    inv.c2Bound + inv.facetSimplexFinset.attach.sup' hne fun p ↦
      let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
      inv.sumBetaPrimeVertex p.1.1 hmem.choose hmem.choose_spec
  else inv.c2Bound

theorem c2Bound_add_sumBetaPrimeVertex_le_betaPrimeTotal (σ : Set (LatticeReal L))
    (hσ : IsFacet (G.growthPolytope L) σ) {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ) :
    inv.c2Bound + inv.sumBetaPrimeVertex σ hσ hΔ ≤ inv.betaPrimeTotal := by
  classical
  have hp : (σ, Δ) ∈ inv.facetSimplexFinset := inv.mem_facetSimplexFinset_iff.mpr ⟨hσ, hΔ⟩
  have hne : inv.facetSimplexFinset.attach.Nonempty := ⟨⟨(σ, Δ), hp⟩, Finset.mem_attach _ _⟩
  dsimp only [betaPrimeTotal]
  simp only [hne, ↓reduceDIte]
  have hle := Finset.le_sup' (s := inv.facetSimplexFinset.attach)
    (f := fun p ↦
      let hmem := inv.mem_facetSimplexFinset_iff.mp p.2
      inv.sumBetaPrimeVertex p.1.1 hmem.choose hmem.choose_spec)
    (b := ⟨(σ, Δ), hp⟩) (Finset.mem_attach _ _)
  linarith

end StratifiedInvariants

end InvariantPackage

/-! ### 3. Stratified Epigraph, Cone Strata, and Graded Submonoids (`\label{defi:M}`) -/

section EpigraphBasicDefs

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*) [AddCommGroup L]

/-- Graded distance epigraph $B := \{(d, y) \in \mathbb{N} \times V_\Gamma \mid
d_\Gamma(x_0, y) \le d\}$ (`bound_v12.tex` Definition 4.17(1), `\label{defi:M}`). -/
def epigraphSet (x₀ : V) : Set (ℕ × V) :=
  {dy : ℕ × V | G.edist x₀ dy.2 ≤ (dy.1 : ℕ∞)}

theorem epigraphSet_def (x₀ : V) :
    G.epigraphSet x₀ = {dy : ℕ × V | G.edist x₀ dy.2 ≤ (dy.1 : ℕ∞)} := by rfl

@[simp, grind =]
theorem mem_epigraphSet_iff {x₀ y : V} {d : ℕ} :
    (d, y) ∈ G.epigraphSet x₀ ↔ G.edist x₀ y ≤ (d : ℕ∞) := Iff.rfl

/-- Subset restriction $B(F) := B \cap (\mathbb{N} \times \Phi^{-1}(F))$
(`bound_v12.tex` Definition 4.17(2), `\label{defi:M}`). -/
def epigraphCone (Φ : V → LatticeReal L) (x₀ : V) (F : Set (LatticeReal L)) : Set (ℕ × V) :=
  {dy : ℕ × V | G.edist x₀ dy.2 ≤ (dy.1 : ℕ∞) ∧ Φ dy.2 ∈ F}

theorem epigraphCone_def (Φ : V → LatticeReal L) (x₀ : V) (F : Set (LatticeReal L)) :
    G.epigraphCone L Φ x₀ F =
      {dy : ℕ × V | G.edist x₀ dy.2 ≤ (dy.1 : ℕ∞) ∧ Φ dy.2 ∈ F} := by rfl

@[simp, grind =]
theorem mem_epigraphCone_iff {Φ : V → LatticeReal L} {x₀ y : V} {F : Set (LatticeReal L)} {d : ℕ} :
    (d, y) ∈ G.epigraphCone L Φ x₀ F ↔ G.edist x₀ y ≤ (d : ℕ∞) ∧ Φ y ∈ F := Iff.rfl

/-- Minimal-distance surface $S(F) := \{(d_\Gamma(x_0, y), y) \mid y \in V_\Gamma \cap
\Phi^{-1}(F)\}$ (`bound_v12.tex` Definition 4.17(2), `\label{defi:M}`). -/
def graphSurfaceCone (Φ : V → LatticeReal L) (x₀ : V) (F : Set (LatticeReal L)) : Set (ℕ × V) :=
  {dy : ℕ × V | dy.1 = G.dist x₀ dy.2 ∧ Φ dy.2 ∈ F}

theorem graphSurfaceCone_def (Φ : V → LatticeReal L) (x₀ : V) (F : Set (LatticeReal L)) :
    G.graphSurfaceCone L Φ x₀ F = {dy : ℕ × V | dy.1 = G.dist x₀ dy.2 ∧ Φ dy.2 ∈ F} := by rfl

@[simp, grind =]
theorem mem_graphSurfaceCone_iff {Φ : V → LatticeReal L} {x₀ y : V} {F : Set (LatticeReal L)}
    {d : ℕ} :
    (d, y) ∈ G.graphSurfaceCone L Φ x₀ F ↔ d = G.dist x₀ y ∧ Φ y ∈ F := Iff.rfl

end EpigraphBasicDefs

section StratifiedEpigraphDefs

variable {V E : Type*} (G : WeightedDirectedGraph V E) (L : Type*)
  [AddCommGroup L] [AddAction L V] [AddAction L E] {n : ℕ} [hG_per : G.IsPeriodicGraph L n]

/-- Stratum $L_{\Delta, \Delta', \Delta''} \subseteq L_{\Delta'}$ associated to faces
$\Delta'' \subseteq \Delta' \subseteq \Delta \subseteq \sigma$ (`bound_v12.tex` Definition 4.17(3),
lines 1909–1913). -/
def coneStratum {σ Δ : Set (LatticeReal L)} (hG : G.IsStronglyConnected) [Nonempty V]
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ)
    (β_v : Δ.extremePoints ℝ → ℝ) (Δ' Δ'' : Set (LatticeReal L)) : Set (LatticeReal L) :=
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  {z ∈ coneOver Δ' |
    (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ'.extremePoints ℝ \ Δ''.extremePoints ℝ →
      simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β_v v) ∧
    (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ''.extremePoints ℝ →
      β_v v < simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z)}

theorem mem_coneStratum_iff {σ Δ : Set (LatticeReal L)} (hG : G.IsStronglyConnected) [Nonempty V]
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ)
    (β_v : Δ.extremePoints ℝ → ℝ) (Δ' Δ'' : Set (LatticeReal L)) {z : LatticeReal L} :
    have : Module.Free ℤ L := hG_per.free_lattice
    have : Module.Finite ℤ L := hG_per.finite_lattice
    z ∈ G.coneStratum L hG hσ hΔsub hΔ β_v Δ' Δ'' ↔
      z ∈ coneOver Δ' ∧
      (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ'.extremePoints ℝ \ Δ''.extremePoints ℝ →
        simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β_v v) ∧
      (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ''.extremePoints ℝ →
        β_v v < simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z) := Iff.rfl

/-- Fundamental domain $\overline{L}_{\Delta, \Delta', \Delta''} \subseteq
L_{\Delta, \Delta', \Delta''}$ (`bound_v12.tex` Definition 4.17(3), lines 1914–1918). -/
def coneFundDomain {σ Δ : Set (LatticeReal L)} (hG : G.IsStronglyConnected) [Nonempty V]
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ)
    (β_v β'_v : Δ.extremePoints ℝ → ℝ) (Δ' Δ'' : Set (LatticeReal L)) : Set (LatticeReal L) :=
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  {z ∈ coneOver Δ' |
    (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ'.extremePoints ℝ \ Δ''.extremePoints ℝ →
      simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β_v v) ∧
    (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ''.extremePoints ℝ →
      β_v v < simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ∧
      simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
        (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β'_v v)}

theorem mem_coneFundDomain_iff {σ Δ : Set (LatticeReal L)} (hG : G.IsStronglyConnected) [Nonempty V]
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ)
    (β_v β'_v : Δ.extremePoints ℝ → ℝ) (Δ' Δ'' : Set (LatticeReal L)) {z : LatticeReal L} :
    have : Module.Free ℤ L := hG_per.free_lattice
    have : Module.Finite ℤ L := hG_per.finite_lattice
    z ∈ G.coneFundDomain L hG hσ hΔsub hΔ β_v β'_v Δ' Δ'' ↔
      z ∈ coneOver Δ' ∧
      (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ'.extremePoints ℝ \ Δ''.extremePoints ℝ →
        simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β_v v) ∧
      (∀ v : Δ.extremePoints ℝ, v.1 ∈ Δ''.extremePoints ℝ →
        β_v v < simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ∧
        simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β'_v v) := Iff.rfl

/-- Truncated simplex cone $L_\Delta^{\le \beta'} := \{z \in L_\Delta \mid \forall v \in V(\Delta),\
\mathrm{proj}_{\Delta, v}(z) \le \beta'_{\Delta, v}\}$ (`bound_v12.tex` Theorem 4.24,
`\label{thm:C2}`, line 2184). -/
def coneTruncated {σ Δ : Set (LatticeReal L)} (hG : G.IsStronglyConnected) [Nonempty V]
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ)
    (β'_v : Δ.extremePoints ℝ → ℝ) : Set (LatticeReal L) :=
  have : Module.Free ℤ L := hG_per.free_lattice
  have : Module.Finite ℤ L := hG_per.finite_lattice
  {z ∈ coneOver Δ | ∀ v : Δ.extremePoints ℝ,
    simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
      (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β'_v v}

theorem mem_coneTruncated_iff {σ Δ : Set (LatticeReal L)} (hG : G.IsStronglyConnected) [Nonempty V]
    (hσ : IsFacet (G.growthPolytope L) σ) (hΔsub : Δ ⊆ σ)
    (hΔ : IsAffineSimplexOfDim (affineDim σ) Δ)
    (β'_v : Δ.extremePoints ℝ → ℝ) {z : LatticeReal L} :
    have : Module.Free ℤ L := hG_per.free_lattice
    have : Module.Finite ℤ L := hG_per.finite_lattice
    z ∈ G.coneTruncated L hG hσ hΔsub hΔ β'_v ↔
      z ∈ coneOver Δ ∧ ∀ v : Δ.extremePoints ℝ,
        simplexCoord (G.growthPolytope L) (G.isPolytope_growthPolytope (L := L))
          (G.zero_mem_interior_growthPolytope (L := L) hG) hσ hΔsub hΔ v z ≤ β'_v v := Iff.rfl

/-- Under Condition `(R)`, $\mathrm{cpx}_\sigma(v) \cdot v \in \mathrm{Im}(\mathrm{coeLattice})$
whenever $\sigma$ is a facet of $P_\Gamma$ and $v \in V(\Delta)$. -/
theorem cpx_smul_mem_range_coeLattice {σ : Set (LatticeReal L)} {v : LatticeReal L}
    {cpx_v : ℕ} {r : Set (LatticeReal L) → ℕ} (hR : G.SatisfiesCondR L σ v cpx_v r)
    (hG : G.IsStronglyConnected) [Nonempty V] (hσ : IsFacet (G.growthPolytope L) σ)
    (hv : v ∈ σ) :
    (cpx_v : ℝ) • v ∈ Set.range (LatticeReal.coeLattice L) := by
  classical
  let R_max : ℕ := (G.finite_minFacetHalfspaceCuts σ v).toFinset.sup r + 1
  obtain ⟨b, _, hb_eq⟩ := hR.2 (fun _ ↦ R_max) fun F hF ↦ by
    obtain ⟨z, hz⟩ := G.nonempty_of_mem_minFacetHalfspaceCuts hG hσ hv hF
    have hz_in : z ∈ Set.range (G.cycleNormMap L) :=
      (G.facetHalfspaceCuts_subset_powerset (G.minFacetHalfspaceCuts_subset σ v hF) hz).1
    obtain ⟨q₀, hq₀⟩ := hz_in
    have hq₀_mem : q₀ ∈ G.cyclesInFinset L F :=
      (G.mem_cyclesInFinset_iff L).mpr (hq₀ ▸ hz)
    have hterm : R_max * q₀.1.weight ≤ ∑ q ∈ G.cyclesInFinset L F, R_max * q.1.weight :=
      Finset.single_le_sum (f := fun q : (G.quotientGraph L).cycles ↦ R_max * q.1.weight)
        (fun _ _ ↦ Nat.zero_le _) hq₀_mem
    have hr_le : r F < R_max := Nat.lt_succ_of_le <|
      Finset.le_sup (f := r) ((G.finite_minFacetHalfspaceCuts σ v).mem_toFinset.mpr hF)
    have hw_pos : 0 < q₀.1.weight := G.cycle_weight_pos (L := L) q₀
    exact lt_of_lt_of_le hr_le ((Nat.le_mul_of_pos_right R_max hw_pos).trans hterm)
  exact ⟨∑ q ∈ G.cyclesInFinset L σ, b q • G.cycleDisplacement L q.1 q.2, hb_eq⟩

/-- Lattice vector $\mathrm{cpx}_\sigma(v) v \in L$ from `cpx_smul_mem_range_coeLattice`. -/
noncomputable def scaledCpxVec {σ : Set (LatticeReal L)} {v : LatticeReal L} {cpx_v : ℕ}
    {r : Set (LatticeReal L) → ℕ} (hR : G.SatisfiesCondR L σ v cpx_v r)
    (hG : G.IsStronglyConnected) [Nonempty V] (hσ : IsFacet (G.growthPolytope L) σ)
    (hv : v ∈ σ) : L :=
  (G.cpx_smul_mem_range_coeLattice L hR hG hσ hv).choose

@[simp]
theorem coeLattice_scaledCpxVec {σ : Set (LatticeReal L)} {v : LatticeReal L} {cpx_v : ℕ}
    {r : Set (LatticeReal L) → ℕ} (hR : G.SatisfiesCondR L σ v cpx_v r)
    (hG : G.IsStronglyConnected) [Nonempty V] (hσ : IsFacet (G.growthPolytope L) σ)
    (hv : v ∈ σ) :
    LatticeReal.coeLattice L (G.scaledCpxVec L hR hG hσ hv) = (cpx_v : ℝ) • v :=
  (G.cpx_smul_mem_range_coeLattice L hR hG hσ hv).choose_spec

/-- Uniqueness of `scaledCpxVec` (independent of `r` and proof witnesses). -/
theorem scaledCpxVec_eq_of_coeLattice_eq {σ : Set (LatticeReal L)} {v : LatticeReal L} {cpx_v : ℕ}
    {r : Set (LatticeReal L) → ℕ} (hR : G.SatisfiesCondR L σ v cpx_v r)
    (hG : G.IsStronglyConnected) [Nonempty V] (hσ : IsFacet (G.growthPolytope L) σ)
    (hv : v ∈ σ) {u : L} (hu : LatticeReal.coeLattice L u = (cpx_v : ℝ) • v) :
    G.scaledCpxVec L hR hG hσ hv = u := by
  have : Module.Free ℤ L := hG_per.free_lattice
  exact LatticeReal.coeLattice_injective (L := L)
    ((G.coeLattice_scaledCpxVec L hR hG hσ hv).trans hu.symm)

/-- Free graded submonoid $M_{\sigma, \Delta'} := \mathbb{N}(1, 0) + \sum_{v \in V(\Delta')}
\mathbb{N}(\mathrm{cpx}_\sigma(v), \mathrm{cpx}_\sigma(v) v) \subseteq \mathbb{N} \times L$
(`bound_v12.tex` Definition 4.17(4), `\label{defi:M}`, lines 1929–1932). -/
noncomputable def stratifiedSubmonoid {Φ : V → LatticeReal L} {x₀ : V}
    (inv : G.StratifiedInvariants L Φ x₀) (hG : G.IsStronglyConnected) [Nonempty V]
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ' : Set (LatticeReal L)) (hΔ' : IsFace Δ Δ') : AddSubmonoid (ℕ × L) :=
  gradedSubmonoid fun v : Δ'.extremePoints ℝ ↦
    have hvΔ : v.1 ∈ Δ.extremePoints ℝ :=
      ((Set.ext_iff.mp hΔ'.extremePoints_eq v.1).mp v.2).1
    have hvσ : v.1 ∈ σ :=
      (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ (extremePoints_subset hvΔ)
    (inv.cpx σ v.1, G.scaledCpxVec L (inv.condR σ hσ Δ hΔ v.1 hvΔ) hG hσ hvσ)

theorem stratifiedSubmonoid_def {Φ : V → LatticeReal L} {x₀ : V}
    (inv : G.StratifiedInvariants L Φ x₀) (hG : G.IsStronglyConnected) [Nonempty V]
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ : Set (LatticeReal L)} (hΔ : Δ ∈ inv.tri σ hσ)
    (Δ' : Set (LatticeReal L)) (hΔ' : IsFace Δ Δ') :
    G.stratifiedSubmonoid L inv hG σ hσ hΔ Δ' hΔ' =
      gradedSubmonoid fun v : Δ'.extremePoints ℝ ↦
        have hvΔ : v.1 ∈ Δ.extremePoints ℝ :=
          ((Set.ext_iff.mp hΔ'.extremePoints_eq v.1).mp v.2).1
        have hvσ : v.1 ∈ σ :=
          (inv.rational_tri σ hσ).isPolytopeTriangulation.subset hΔ (extremePoints_subset hvΔ)
        (inv.cpx σ v.1, G.scaledCpxVec L (inv.condR σ hσ Δ hΔ v.1 hvΔ) hG hσ hvσ) := by rfl

/-- `stratifiedSubmonoid` depends only on the facet `σ` and the face `Δ'` (not on the ambient
simplex `Δ ∈ T_σ` containing `Δ'`). -/
theorem stratifiedSubmonoid_congr {Φ : V → LatticeReal L} {x₀ : V}
    (inv : G.StratifiedInvariants L Φ x₀) (hG : G.IsStronglyConnected) [Nonempty V]
    (σ : Set (LatticeReal L)) (hσ : IsFacet (G.growthPolytope L) σ)
    {Δ₁ Δ₂ : Set (LatticeReal L)} (hΔ₁ : Δ₁ ∈ inv.tri σ hσ) (hΔ₂ : Δ₂ ∈ inv.tri σ hσ)
    (Δ' : Set (LatticeReal L)) (hΔ'₁ : IsFace Δ₁ Δ') (hΔ'₂ : IsFace Δ₂ Δ') :
    G.stratifiedSubmonoid L inv hG σ hσ hΔ₁ Δ' hΔ'₁ =
      G.stratifiedSubmonoid L inv hG σ hσ hΔ₂ Δ' hΔ'₂ := by
  rw [stratifiedSubmonoid_def, stratifiedSubmonoid_def]

end StratifiedEpigraphDefs

end WeightedDirectedGraph

end Papers.arxiv_2310_19569
