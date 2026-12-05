module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luciano Vinas, Arash A. Amini, "Step and
   Smooth Decompositions as Topological Clustering", arXiv:2311.05756,
   https://arxiv.org/abs/2311.05756. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Clustering.KMeans
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Topology.MetricSpace.Pseudo.Defs

import Mathlib.Data.Finset.Max
import Mathlib.Topology.Order.Basic

/-!
# Step and Smooth Decompositions as Topological Clustering: Core Definitions

Core mathematical definitions and foundational API for *Step and Smooth Decompositions as
Topological Clustering* (`arXiv:2311.05756`).

## Main declarations

* `IsModulusOfContinuity`, `ModulusClass`: nonnegative monotone modulus of continuity $\omega$ and
  the corresponding uniform continuity class $\mathcal{F}_\omega(\mathcal{X})$.
* `thresholdGraph`, `connectivityRadius`: symmetric threshold graph on finite indexed sets and its
  minimum connectivity radius.
* `neighborGraph`, `pointCloudConnectivity`: $\rho$-neighbor graph $G_\rho(X)$ and point-cloud
  connectivity $\rho_{\min}(X)$.
* `clusterSet`, `clusterDist`, `clusterGraph`, `labelDistance`: label-induced clusters
  $\mathcal{C}_k$, pairwise cluster distances $d(\mathcal{C}_k, \mathcal{C}_\ell)$, cluster
  graph $G_\delta(\mathcal{C})$, and label distance $\delta_{\mathrm{lbl}}(X, \bm z^*)$.
* `recoveryObj`, `IsRecoverySolution`, `IsMeanRecoverySolution`, `IsZeroMeanRecoverySolution`:
  the step-and-smooth least-squares recovery objective and its constrained variants.
* `minLevelGap`, `ZeroMisclassificationUpToPerm`: minimum separation among distinct levels and
  permutation-invariant zero misclassification error.
* `spectralFilter`, `spectralSurvival`, `HasSpectralTailBound`: KRR spectral filter
  $h(\lambda; \tau)$ and spectral survival function $S_{g^*}(t)$.

## Source correspondence

* `arxiv.tex`:
  - `\label{eq:Fc:omega:def}`: `ModulusClass`.
  - `\label{opt:recovery}`: `recoveryObj`, `IsRecoverySolution`, `IsZeroMeanRecoverySolution`.
  - Neighbor Graph & Connectivity definitions (`arxiv.tex:260-282`): `neighborGraph`,
    `pointCloudConnectivity`.
  - `\label{eq:pairwise_clust}` & Label distance (`arxiv.tex:328-342`): `clusterSet`,
    `clusterDist`, `clusterGraph`, `labelDistance`.
  - `\label{eq:spec:surv}`, `\label{eq:tail_bnd}`: `spectralFilter`, `spectralSurvival`,
    `HasSpectralTailBound`.
-/

public section

namespace Papers.arxiv_2311_05756

open scoped BigOperators

section Modulus

/-- A modulus of continuity $\omega : \mathbb{R} \to \mathbb{R}$ (restricted to $[0, \infty)$) is
nonnegative and monotone nondecreasing on $[0, \infty)$. -/
def IsModulusOfContinuity (ω : ℝ → ℝ) : Prop :=
  (∀ t : ℝ, 0 ≤ t → 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0)

/-- Definitional unfolding of `IsModulusOfContinuity`. -/
theorem isModulusOfContinuity_def (ω : ℝ → ℝ) :
    IsModulusOfContinuity ω =
      ((∀ t : ℝ, 0 ≤ t → 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0)) := by rfl

/-- Characterization of `IsModulusOfContinuity`. -/
@[simp, grind =]
theorem isModulusOfContinuity_iff (ω : ℝ → ℝ) :
    IsModulusOfContinuity ω ↔
      (∀ t : ℝ, 0 ≤ t → 0 ≤ ω t) ∧ MonotoneOn ω (Set.Ici 0) := by exact Iff.rfl

/-- Nonnegativity on `[0, ∞)` for a modulus of continuity. -/
theorem IsModulusOfContinuity.nonneg {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ ω t :=
  hω.1 t ht

/-- Monotonicity on `[0, ∞)` for a modulus of continuity. -/
theorem IsModulusOfContinuity.mono {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {s t : ℝ} (hs : 0 ≤ s) (hst : s ≤ t) : ω s ≤ ω t :=
  hω.2 hs (hs.trans hst) hst

/-- A scaled modulus `t ↦ c * ω t` for `0 ≤ c` is again a modulus of continuity. -/
theorem IsModulusOfContinuity.const_mul {ω : ℝ → ℝ} (hω : IsModulusOfContinuity ω)
    {c : ℝ} (hc : 0 ≤ c) : IsModulusOfContinuity (fun t ↦ c * ω t) :=
  ⟨fun _ ht ↦ mul_nonneg hc (hω.nonneg ht),
    fun _ hs _ ht hst ↦ mul_le_mul_of_nonneg_left (hω.2 hs ht hst) hc⟩

/-- Linear modulus `t ↦ L * t` for `0 ≤ L` is a modulus of continuity. -/
theorem isModulusOfContinuity_mul {L : ℝ} (hL : 0 ≤ L) :
    IsModulusOfContinuity (fun t ↦ L * t) :=
  ⟨fun _ ht ↦ mul_nonneg hL ht, fun _ _ _ _ hst ↦ mul_le_mul_of_nonneg_left hst hL⟩

/-- Function class $\mathcal{F}_\omega(\mathcal{X})$ of maps $f : X \to Y$ satisfying
$\|f(x) - f(x')\| \le \omega(d(x, x'))$ for all $x, x' \in X$. -/
def ModulusClass (X Y : Type*) [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (ω : ℝ → ℝ) : Set (X → Y) :=
  {f : X → Y | ∀ x x' : X, ‖f x - f x'‖ ≤ ω (dist x x')}

/-- Definitional unfolding of `ModulusClass`. -/
theorem modulusClass_def (X Y : Type*) [PseudoMetricSpace X] [NormedAddCommGroup Y]
    (ω : ℝ → ℝ) :
    ModulusClass X Y ω = {f : X → Y | ∀ x x' : X, ‖f x - f x'‖ ≤ ω (dist x x')} := by rfl

/-- Membership characterization for `ModulusClass`. -/
@[simp, grind =]
theorem mem_modulusClass_iff {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {ω : ℝ → ℝ} {f : X → Y} :
    f ∈ ModulusClass X Y ω ↔ ∀ x x' : X, ‖f x - f x'‖ ≤ ω (dist x x') := by exact Iff.rfl

/-- Difference of two functions in `ModulusClass X Y ω` lies in `ModulusClass X Y (2 * ω)`. -/
theorem sub_mem_modulusClass_two_mul {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {ω : ℝ → ℝ} {f g : X → Y}
    (hf : f ∈ ModulusClass X Y ω) (hg : g ∈ ModulusClass X Y ω) :
    (fun x ↦ f x - g x) ∈ ModulusClass X Y (fun t ↦ 2 * ω t) := by
  intro x x'
  calc ‖(f x - g x) - (f x' - g x')‖
      = ‖(f x - f x') - (g x - g x')‖ := by rw [sub_sub_sub_comm]
    _ ≤ ‖f x - f x'‖ + ‖g x - g x'‖ := norm_sub_le _ _
    _ ≤ ω (dist x x') + ω (dist x x') := add_le_add (hf x x') (hg x x')
    _ = 2 * ω (dist x x') := by ring

/-- Adding a constant vector preserves `ModulusClass X Y ω`. -/
theorem add_const_mem_modulusClass {X Y : Type*} [PseudoMetricSpace X] [NormedAddCommGroup Y]
    {ω : ℝ → ℝ} {f : X → Y} (hf : f ∈ ModulusClass X Y ω) (c : Y) :
    (fun x ↦ f x + c) ∈ ModulusClass X Y ω := by
  intro x x'
  simpa only [add_sub_add_right_eq_sub] using hf x x'

end Modulus

section ThresholdGraph

/-- Symmetric threshold graph on `Fin m` with edges `{i ≠ j | w i j ≤ ρ}` (assuming `w` is
symmetric). -/
def thresholdGraph {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw : ∀ i j : Fin m, w i j = w j i) (ρ : ℝ) : SimpleGraph (Fin m) where
  Adj i j := i ≠ j ∧ w i j ≤ ρ
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hw _ _).trans_le h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

/-- Definitional unfolding of `thresholdGraph`. -/
theorem thresholdGraph_def {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw : ∀ i j : Fin m, w i j = w j i) (ρ : ℝ) :
    thresholdGraph w hw ρ =
      { Adj := fun i j ↦ i ≠ j ∧ w i j ≤ ρ
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, (hw _ _).trans_le h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := by rfl

/-- Adjacency characterization for `thresholdGraph`. -/
@[simp, grind =]
theorem thresholdGraph_adj {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hw : ∀ i j : Fin m, w i j = w j i) {ρ : ℝ} {i j : Fin m} :
    (thresholdGraph w hw ρ).Adj i j ↔ i ≠ j ∧ w i j ≤ ρ := by exact Iff.rfl

/-- Monotonicity of `thresholdGraph` in the threshold parameter `ρ`. -/
theorem thresholdGraph_mono {m : ℕ} {w : Fin m → Fin m → ℝ}
    (hw : ∀ i j : Fin m, w i j = w j i) {ρ₁ ρ₂ : ℝ} (hρ : ρ₁ ≤ ρ₂) :
    thresholdGraph w hw ρ₁ ≤ thresholdGraph w hw ρ₂ := by
  intro i j hij
  rw [thresholdGraph_adj hw] at hij ⊢
  exact ⟨hij.1, hij.2.trans hρ⟩

/-- Minimum connectivity threshold $\inf \{\rho > 0 : G_\rho \text{ is connected}\}$ for a
symmetric weight function `w : Fin m → Fin m → ℝ`. -/
noncomputable def connectivityRadius {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw : ∀ i j : Fin m, w i j = w j i) : ℝ :=
  sInf {ρ : ℝ | 0 < ρ ∧ (thresholdGraph w hw ρ).Connected}

/-- Definitional unfolding of `connectivityRadius`. -/
theorem connectivityRadius_def {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw : ∀ i j : Fin m, w i j = w j i) :
    connectivityRadius w hw =
      sInf {ρ : ℝ | 0 < ρ ∧ (thresholdGraph w hw ρ).Connected} := by rfl

private lemma thresholdGraph_complete_of_forall_le {m : ℕ} [NeZero m]
    {w : Fin m → Fin m → ℝ} (hw : ∀ i j : Fin m, w i j = w j i) {ρ : ℝ}
    (hbound : ∀ i j : Fin m, w i j ≤ ρ) :
    (thresholdGraph w hw ρ).Connected := by
  refine { preconnected := fun u v ↦ ?_, nonempty := ⟨0⟩ }
  by_cases huv : u = v
  · subst huv; exact SimpleGraph.Reachable.rfl
  · exact SimpleGraph.Adj.reachable ((thresholdGraph_adj hw).mpr ⟨huv, hbound u v⟩)

private lemma connectivityRadius_nonempty {m : ℕ} [NeZero m]
    (w : Fin m → Fin m → ℝ) (hw : ∀ i j : Fin m, w i j = w j i) :
    {ρ : ℝ | 0 < ρ ∧ (thresholdGraph w hw ρ).Connected}.Nonempty := by
  classical
  let f : Fin m × Fin m → ℝ := fun p ↦ max 0 (w p.1 p.2)
  let M : ℝ := 1 + Finset.univ.sum f
  have hMpos : 0 < M := by
    have hsum : 0 ≤ Finset.univ.sum f :=
      Finset.sum_nonneg fun _ _ ↦ le_max_left _ _
    linarith
  have hbound : ∀ i j : Fin m, w i j ≤ M := fun i j ↦ by
    have hle : f (i, j) ≤ Finset.univ.sum f :=
      Finset.single_le_sum (fun p _ ↦ le_max_left (0 : ℝ) (w p.1 p.2)) (Finset.mem_univ (i, j))
    have hwle : w i j ≤ f (i, j) := le_max_right (0 : ℝ) (w i j)
    linarith
  exact ⟨M, hMpos, thresholdGraph_complete_of_forall_le hw hbound⟩

private lemma connectivityRadius_bddBelow {m : ℕ}
    (w : Fin m → Fin m → ℝ) (hw : ∀ i j : Fin m, w i j = w j i) :
    BddBelow {ρ : ℝ | 0 < ρ ∧ (thresholdGraph w hw ρ).Connected} :=
  ⟨0, fun _ h ↦ h.1.le⟩

/-- `connectivityRadius` is always nonnegative. -/
theorem connectivityRadius_nonneg {m : ℕ} (w : Fin m → Fin m → ℝ)
    (hw : ∀ i j : Fin m, w i j = w j i) :
    0 ≤ connectivityRadius w hw := by
  rw [connectivityRadius_def]
  exact Real.sInf_nonneg fun _ h ↦ h.1.le

/-- Any nonnegative threshold `ρ` making `thresholdGraph w hw ρ` connected is at least
`connectivityRadius w hw`. -/
theorem connectivityRadius_le_of_connected {m : ℕ}
    {w : Fin m → Fin m → ℝ} (hw : ∀ i j : Fin m, w i j = w j i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hconn : (thresholdGraph w hw ρ).Connected) :
    connectivityRadius w hw ≤ ρ := by
  rw [connectivityRadius_def]
  rcases eq_or_lt_of_le hρ with rfl | hpos
  · apply le_of_forall_pos_le_add
    intro ε hε
    rw [zero_add]
    refine csInf_le (connectivityRadius_bddBelow w hw) ⟨hε, ?_⟩
    exact hconn.mono (thresholdGraph_mono hw hε.le)
  · exact csInf_le (connectivityRadius_bddBelow w hw) ⟨hpos, hconn⟩

/-- For nonempty finite vertex set `Fin m` (`[NeZero m]`), the threshold graph at the critical
radius `connectivityRadius w hw` is itself connected. -/
theorem connected_thresholdGraph_connectivityRadius {m : ℕ} [NeZero m]
    (w : Fin m → Fin m → ℝ) (hw : ∀ i j : Fin m, w i j = w j i) :
    (thresholdGraph w hw (connectivityRadius w hw)).Connected := by
  classical
  let ρstar := connectivityRadius w hw
  let Dgt : Finset ℝ :=
    (Finset.univ.image (fun p : Fin m × Fin m ↦ w p.1 p.2)).filter (fun d ↦ ρstar < d)
  by_cases hD : Dgt.Nonempty
  · let δ₁ : ℝ := Dgt.min' hD
    have hδ₁_mem : δ₁ ∈ Dgt := Finset.min'_mem Dgt hD
    have hρlt : ρstar < δ₁ := (Finset.mem_filter.mp hδ₁_mem).2
    obtain ⟨ρ, hρmem, hρltδ⟩ :=
      exists_lt_of_csInf_lt (connectivityRadius_nonempty w hw) hρlt
    refine hρmem.2.mono fun i j hij ↦ ?_
    rw [thresholdGraph_adj hw] at hij ⊢
    refine ⟨hij.1, ?_⟩
    by_contra hnot
    push Not at hnot
    have hmemDgt : w i j ∈ Dgt :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)), hnot⟩
    have hle : δ₁ ≤ w i j := Finset.min'_le Dgt (w i j) hmemDgt
    linarith [hij.2]
  · rw [Finset.not_nonempty_iff_eq_empty] at hD
    refine thresholdGraph_complete_of_forall_le hw fun i j ↦ ?_
    by_contra hlt
    push Not at hlt
    have hmem : w i j ∈ Dgt :=
      Finset.mem_filter.mpr ⟨Finset.mem_image_of_mem _ (Finset.mem_univ (i, j)), hlt⟩
    simp [hD] at hmem

/-- For `ρ ≥ connectivityRadius w hw` on nonempty `Fin m`, `thresholdGraph w hw ρ` is connected. -/
theorem connected_thresholdGraph_of_le {m : ℕ} [NeZero m]
    {w : Fin m → Fin m → ℝ} (hw : ∀ i j : Fin m, w i j = w j i)
    {ρ : ℝ} (hρ : connectivityRadius w hw ≤ ρ) :
    (thresholdGraph w hw ρ).Connected :=
  (connected_thresholdGraph_connectivityRadius w hw).mono (thresholdGraph_mono hw hρ)

end ThresholdGraph

section PointCloudAndClusters

variable {X : Type*} [PseudoMetricSpace X]

/-- The $\rho$-neighbor graph $G_\rho(X)$ on vertex set `Fin n` with edges
$\{(i, j) : i \ne j \text{ and } d(x_i, x_j) \le \rho\}$. -/
def neighborGraph {n : ℕ} (x : Fin n → X) (ρ : ℝ) : SimpleGraph (Fin n) :=
  thresholdGraph (fun i j ↦ dist (x i) (x j)) (fun i j ↦ dist_comm (x i) (x j)) ρ

/-- Definitional unfolding of `neighborGraph`. -/
theorem neighborGraph_def {n : ℕ} (x : Fin n → X) (ρ : ℝ) :
    neighborGraph x ρ =
      thresholdGraph (fun i j ↦ dist (x i) (x j)) (fun i j ↦ dist_comm (x i) (x j)) ρ := by
  rfl

/-- Adjacency characterization for `neighborGraph`. -/
@[simp, grind =]
theorem neighborGraph_adj {n : ℕ} {x : Fin n → X} {ρ : ℝ} {i j : Fin n} :
    (neighborGraph x ρ).Adj i j ↔ i ≠ j ∧ dist (x i) (x j) ≤ ρ := by
  rw [neighborGraph_def, thresholdGraph_adj]

/-- Point-cloud connectivity $\rho_{\min}(X) = \inf \{\rho > 0 : G_\rho(X) \text{ is connected}\}$.
-/
noncomputable def pointCloudConnectivity {n : ℕ} (x : Fin n → X) : ℝ :=
  connectivityRadius (fun i j ↦ dist (x i) (x j)) (fun i j ↦ dist_comm (x i) (x j))

/-- Definitional unfolding of `pointCloudConnectivity`. -/
theorem pointCloudConnectivity_def {n : ℕ} (x : Fin n → X) :
    pointCloudConnectivity x =
      connectivityRadius (fun i j ↦ dist (x i) (x j)) (fun i j ↦ dist_comm (x i) (x j)) := by
  rfl

/-- Nonnegativity of `pointCloudConnectivity`. -/
theorem pointCloudConnectivity_nonneg {n : ℕ} (x : Fin n → X) :
    0 ≤ pointCloudConnectivity x := by
  rw [pointCloudConnectivity_def]
  exact connectivityRadius_nonneg _ _

/-- Any nonnegative threshold `ρ` making `neighborGraph x ρ` connected bounds
`pointCloudConnectivity x` from above. -/
theorem pointCloudConnectivity_le_of_connected {n : ℕ} {x : Fin n → X}
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hconn : (neighborGraph x ρ).Connected) :
    pointCloudConnectivity x ≤ ρ := by
  rw [pointCloudConnectivity_def]
  exact connectivityRadius_le_of_connected _ hρ hconn

/-- For `0 < n`, `neighborGraph x (pointCloudConnectivity x)` is connected. -/
theorem connected_neighborGraph_connectivity {n : ℕ} [NeZero n] (x : Fin n → X) :
    (neighborGraph x (pointCloudConnectivity x)).Connected := by
  rw [neighborGraph_def, pointCloudConnectivity_def]
  exact connected_thresholdGraph_connectivityRadius _ _

/-- For `0 < n` and `pointCloudConnectivity x ≤ ρ`, `neighborGraph x ρ` is connected. -/
theorem connected_neighborGraph_of_le {n : ℕ} [NeZero n] {x : Fin n → X}
    {ρ : ℝ} (hρ : pointCloudConnectivity x ≤ ρ) :
    (neighborGraph x ρ).Connected := by
  rw [neighborGraph_def]
  rw [pointCloudConnectivity_def] at hρ
  exact connected_thresholdGraph_of_le _ hρ

/-- Cluster index set $\mathcal{C}_k = \{i \in \mathrm{Fin}\, n : z_i = k\}$ induced by labels
`z : Fin n → Fin M`. -/
def clusterSet {n M : ℕ} (z : Fin n → Fin M) (k : Fin M) : Finset (Fin n) :=
  Finset.univ.filter (fun i ↦ z i = k)

/-- Definitional unfolding of `clusterSet`. -/
theorem clusterSet_def {n M : ℕ} (z : Fin n → Fin M) (k : Fin M) :
    clusterSet z k = Finset.univ.filter (fun i ↦ z i = k) := by rfl

/-- Membership characterization for `clusterSet`. -/
@[simp, grind =]
theorem mem_clusterSet_iff {n M : ℕ} {z : Fin n → Fin M} {k : Fin M} {i : Fin n} :
    i ∈ clusterSet z k ↔ z i = k := by
  rw [clusterSet_def]
  simp

/-- Surjectivity of `z` implies nonemptiness of every `clusterSet z k`. -/
theorem clusterSet_nonempty_of_surjective {n M : ℕ} {z : Fin n → Fin M}
    (hz : Function.Surjective z) (k : Fin M) : (clusterSet z k).Nonempty := by
  obtain ⟨i, hi⟩ := hz k
  exact ⟨i, mem_clusterSet_iff.mpr hi⟩

/-- The cluster sets form a valid `ProbabilityTheory.IsClusterPartition` of `Finset.univ`. -/
theorem isClusterPartition_clusterSet {n M : ℕ} (z : Fin n → Fin M) :
    ProbabilityTheory.IsClusterPartition (Finset.univ : Finset (Fin n))
      (Finset.univ : Finset (Fin M)) (clusterSet z) := by
  rw [ProbabilityTheory.isClusterPartition_iff]
  refine ⟨Finset.ext fun i ↦ ?_, fun k₁ _ k₂ _ hne ↦ ?_⟩
  · simp
  · dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro i hi₁ hi₂
    rw [mem_clusterSet_iff] at hi₁ hi₂
    exact hne (hi₁.symm.trans hi₂)

/-- Pairwise cluster distance
$d(\mathcal{C}_k, \mathcal{C}_\ell) = \min_{i \in \mathcal{C}_k,\, j \in \mathcal{C}_\ell}
d(x_i, x_j)$ when both clusters are nonempty, and `0` otherwise. -/
noncomputable def clusterDist {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M)
    (k ℓ : Fin M) : ℝ :=
  if h : (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty then
    (clusterSet z k ×ˢ clusterSet z ℓ).inf' h (fun p ↦ dist (x p.1) (x p.2))
  else 0

/-- Definitional unfolding of `clusterDist`. -/
theorem clusterDist_def {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M) (k ℓ : Fin M) :
    clusterDist x z k ℓ =
      if h : (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty then
        (clusterSet z k ×ˢ clusterSet z ℓ).inf' h (fun p ↦ dist (x p.1) (x p.2))
      else 0 := by rfl

/-- Symmetry of `clusterDist`. -/
theorem clusterDist_symm {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M)
    (k ℓ : Fin M) : clusterDist x z k ℓ = clusterDist x z ℓ k := by
  classical
  by_cases hk : (clusterSet z k).Nonempty <;> by_cases hℓ : (clusterSet z ℓ).Nonempty
  · have hkl : (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty := hk.product hℓ
    have hlk : (clusterSet z ℓ ×ˢ clusterSet z k).Nonempty := hℓ.product hk
    rw [clusterDist_def, clusterDist_def]
    split_ifs
    refine le_antisymm ?_ ?_
    · refine Finset.le_inf' _ _ fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have hp' : (p.2, p.1) ∈ clusterSet z k ×ˢ clusterSet z ℓ :=
        Finset.mem_product.mpr ⟨hp.2, hp.1⟩
      have hle :
          (clusterSet z k ×ˢ clusterSet z ℓ).inf' hkl (fun q ↦ dist (x q.1) (x q.2)) ≤
            dist (x p.2) (x p.1) :=
        Finset.inf'_le (fun q : Fin n × Fin n ↦ dist (x q.1) (x q.2)) hp'
      exact hle.trans_eq (dist_comm (x p.2) (x p.1))
    · refine Finset.le_inf' _ _ fun p hp ↦ ?_
      rw [Finset.mem_product] at hp
      have hp' : (p.2, p.1) ∈ clusterSet z ℓ ×ˢ clusterSet z k :=
        Finset.mem_product.mpr ⟨hp.2, hp.1⟩
      have hle :
          (clusterSet z ℓ ×ˢ clusterSet z k).inf' hlk (fun q ↦ dist (x q.1) (x q.2)) ≤
            dist (x p.2) (x p.1) :=
        Finset.inf'_le (fun q : Fin n × Fin n ↦ dist (x q.1) (x q.2)) hp'
      exact hle.trans_eq (dist_comm (x p.2) (x p.1))
  · have hkl : ¬ (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty := fun ⟨p, hp⟩ ↦
      hℓ ⟨p.2, (Finset.mem_product.mp hp).2⟩
    have hlk : ¬ (clusterSet z ℓ ×ˢ clusterSet z k).Nonempty := fun ⟨p, hp⟩ ↦
      hℓ ⟨p.1, (Finset.mem_product.mp hp).1⟩
    rw [clusterDist_def, clusterDist_def]
    split_ifs
    rfl
  · have hkl : ¬ (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty := fun ⟨p, hp⟩ ↦
      hk ⟨p.1, (Finset.mem_product.mp hp).1⟩
    have hlk : ¬ (clusterSet z ℓ ×ˢ clusterSet z k).Nonempty := fun ⟨p, hp⟩ ↦
      hk ⟨p.2, (Finset.mem_product.mp hp).2⟩
    rw [clusterDist_def, clusterDist_def]
    split_ifs
    rfl
  · have hkl : ¬ (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty := fun ⟨p, hp⟩ ↦
      hk ⟨p.1, (Finset.mem_product.mp hp).1⟩
    have hlk : ¬ (clusterSet z ℓ ×ˢ clusterSet z k).Nonempty := fun ⟨p, hp⟩ ↦
      hℓ ⟨p.1, (Finset.mem_product.mp hp).1⟩
    rw [clusterDist_def, clusterDist_def]
    split_ifs
    rfl

/-- Upper bound on `clusterDist` from any pair of representatives in clusters `k` and `ℓ`. -/
theorem clusterDist_le_dist {n M : ℕ} {x : Fin n → X} {z : Fin n → Fin M}
    {k ℓ : Fin M} {i j : Fin n} (hi : z i = k) (hj : z j = ℓ) :
    clusterDist x z k ℓ ≤ dist (x i) (x j) := by
  have hmem : (i, j) ∈ clusterSet z k ×ˢ clusterSet z ℓ :=
    Finset.mem_product.mpr ⟨mem_clusterSet_iff.mpr hi, mem_clusterSet_iff.mpr hj⟩
  have hne : (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty := ⟨(i, j), hmem⟩
  rw [clusterDist_def]
  split_ifs
  exact Finset.inf'_le (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2)) hmem

/-- When both clusters are nonempty, `clusterDist` is attained by a pair `(i, j)`. -/
theorem exists_mem_clusterSet_dist_eq_clusterDist {n M : ℕ}
    {x : Fin n → X} {z : Fin n → Fin M} {k ℓ : Fin M}
    (hk : (clusterSet z k).Nonempty) (hℓ : (clusterSet z ℓ).Nonempty) :
    ∃ i ∈ clusterSet z k, ∃ j ∈ clusterSet z ℓ, dist (x i) (x j) = clusterDist x z k ℓ := by
  have hne : (clusterSet z k ×ˢ clusterSet z ℓ).Nonempty := hk.product hℓ
  obtain ⟨⟨i, j⟩, hij, hmin⟩ :=
    Finset.exists_mem_eq_inf' hne (fun p : Fin n × Fin n ↦ dist (x p.1) (x p.2))
  rw [Finset.mem_product] at hij
  refine ⟨i, hij.1, j, hij.2, ?_⟩
  rw [clusterDist_def]
  split_ifs
  exact hmin.symm

/-- The $\delta$-cluster neighbor graph $G_\delta(\mathcal{C})$ on vertex set `Fin M` with edges
$\{(k, \ell) : k \ne \ell \text{ and } d(\mathcal{C}_k, \mathcal{C}_\ell) \le \delta\}$. -/
noncomputable def clusterGraph {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M) (δ : ℝ) :
    SimpleGraph (Fin M) :=
  thresholdGraph (clusterDist x z) (clusterDist_symm x z) δ

/-- Definitional unfolding of `clusterGraph`. -/
theorem clusterGraph_def {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M) (δ : ℝ) :
    clusterGraph x z δ = thresholdGraph (clusterDist x z) (clusterDist_symm x z) δ := by rfl

/-- Adjacency characterization for `clusterGraph`. -/
@[simp, grind =]
theorem clusterGraph_adj {n M : ℕ} {x : Fin n → X} {z : Fin n → Fin M}
    {δ : ℝ} {k ℓ : Fin M} :
    (clusterGraph x z δ).Adj k ℓ ↔ k ≠ ℓ ∧ clusterDist x z k ℓ ≤ δ := by
  rw [clusterGraph_def, thresholdGraph_adj]

/-- Label distance $\delta_{\mathrm{lbl}}(X, \bm z^*) =
\inf\{\delta > 0 : G_\delta(\mathcal{C}) \text{ is connected}\}$. -/
noncomputable def labelDistance {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M) : ℝ :=
  connectivityRadius (clusterDist x z) (clusterDist_symm x z)

/-- Definitional unfolding of `labelDistance`. -/
theorem labelDistance_def {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M) :
    labelDistance x z = connectivityRadius (clusterDist x z) (clusterDist_symm x z) := by rfl

/-- Nonnegativity of `labelDistance`. -/
theorem labelDistance_nonneg {n M : ℕ} (x : Fin n → X) (z : Fin n → Fin M) :
    0 ≤ labelDistance x z := by
  rw [labelDistance_def]
  exact connectivityRadius_nonneg _ _

/-- For `0 < M`, `clusterGraph x z (labelDistance x z)` is connected. -/
theorem connected_clusterGraph_labelDistance {n M : ℕ} [NeZero M]
    (x : Fin n → X) (z : Fin n → Fin M) :
    (clusterGraph x z (labelDistance x z)).Connected := by
  rw [clusterGraph_def, labelDistance_def]
  exact connected_thresholdGraph_connectivityRadius _ _

/-- Any connected `neighborGraph x ρ` induces a connected `clusterGraph x z ρ` when `z` is
surjective onto `Fin M`. -/
theorem connected_clusterGraph_of_connected_neighborGraph {n M : ℕ} [NeZero M]
    {x : Fin n → X} {z : Fin n → Fin M} (hz : Function.Surjective z) {ρ : ℝ}
    (hconn : (neighborGraph x ρ).Connected) :
    (clusterGraph x z ρ).Connected := by
  refine { preconnected := fun k ℓ ↦ ?_, nonempty := ⟨0⟩ }
  obtain ⟨i, rfl⟩ := hz k
  obtain ⟨j, rfl⟩ := hz ℓ
  obtain ⟨w⟩ := hconn i j
  induction w with
  | nil => exact SimpleGraph.Reachable.rfl
  | @cons u v j' huv _ ih =>
    rw [neighborGraph_adj] at huv
    by_cases hzu : z u = z v
    · rwa [hzu]
    · have hadj : (clusterGraph x z ρ).Adj (z u) (z v) :=
        (clusterGraph_adj).mpr ⟨hzu, (clusterDist_le_dist rfl rfl).trans huv.2⟩
      exact hadj.reachable.trans ih

/-- Remark (`arxiv.tex:369`): under surjectivity of `z`, $\delta_{\mathrm{lbl}}(X, \bm z^*) \le
\rho_{\min}(X)$. -/
theorem labelDistance_le_pointCloudConnectivity {n M : ℕ} [NeZero n] [NeZero M]
    {x : Fin n → X} {z : Fin n → Fin M} (hz : Function.Surjective z) :
    labelDistance x z ≤ pointCloudConnectivity x := by
  rw [labelDistance_def]
  exact connectivityRadius_le_of_connected _ (pointCloudConnectivity_nonneg x)
    (connected_clusterGraph_of_connected_neighborGraph hz
      (connected_neighborGraph_connectivity x))

end PointCloudAndClusters

section RecoveryProblem

variable {X Y : Type*}

/-- Least-squares objective $\frac{1}{n} \sum_{i=1}^n \|y_i - \mu_{z_i} - f(x_i)\|^2$ of the
recovery optimization problem. -/
noncomputable def recoveryObj [NormedAddCommGroup Y] {n M : ℕ} (x : Fin n → X)
    (y : Fin n → Y) (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ‖y i - μ (z i) - f (x i)‖ ^ 2

/-- Definitional unfolding of `recoveryObj`. -/
theorem recoveryObj_def [NormedAddCommGroup Y] {n M : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M) :
    recoveryObj x y f μ z =
      (n : ℝ)⁻¹ * ∑ i : Fin n, ‖y i - μ (z i) - f (x i)‖ ^ 2 := by rfl

/-- Nonnegativity of `recoveryObj`. -/
theorem recoveryObj_nonneg [NormedAddCommGroup Y] {n M : ℕ} (x : Fin n → X)
    (y : Fin n → Y) (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M) :
    0 ≤ recoveryObj x y f μ z := by
  rw [recoveryObj_def]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n))
    (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- `recoveryObj` vanishes at `(f, μ, z)` under the generative model
`y i = f (x i) + μ (z i)`. -/
theorem recoveryObj_eq_zero_of_model [NormedAddCommGroup Y] {n M : ℕ} (x : Fin n → X)
    (y : Fin n → Y) (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M)
    (hmodel : ∀ i : Fin n, y i = f (x i) + μ (z i)) :
    recoveryObj x y f μ z = 0 := by
  rw [recoveryObj_def]
  simp [hmodel]

section WithMetric
variable [PseudoMetricSpace X] [NormedAddCommGroup Y]

/-- Global optimality predicate for the unconstrained step-and-smooth recovery problem. -/
def IsRecoverySolution {n M : ℕ} (x : Fin n → X) (y : Fin n → Y) (ω : ℝ → ℝ)
    (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) : Prop :=
  fhat ∈ ModulusClass X Y ω ∧
    ∀ (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M),
      f ∈ ModulusClass X Y ω →
        recoveryObj x y fhat μhat zhat ≤ recoveryObj x y f μ z

/-- Definitional unfolding of `IsRecoverySolution`. -/
theorem isRecoverySolution_def {n M : ℕ} (x : Fin n → X) (y : Fin n → Y) (ω : ℝ → ℝ)
    (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) :
    IsRecoverySolution x y ω fhat μhat zhat =
      (fhat ∈ ModulusClass X Y ω ∧
        ∀ (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M),
          f ∈ ModulusClass X Y ω →
            recoveryObj x y fhat μhat zhat ≤ recoveryObj x y f μ z) := by rfl

/-- Characterization of `IsRecoverySolution`. -/
@[simp, grind =]
theorem isRecoverySolution_iff {n M : ℕ} (x : Fin n → X) (y : Fin n → Y) (ω : ℝ → ℝ)
    (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) :
    IsRecoverySolution x y ω fhat μhat zhat ↔
      fhat ∈ ModulusClass X Y ω ∧
        ∀ (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M),
          f ∈ ModulusClass X Y ω →
            recoveryObj x y fhat μhat zhat ≤ recoveryObj x y f μ z := by exact Iff.rfl

/-- Under the noiseless model `y i = fstar (x i) + μstar (zstar i)` with `fstar ∈ F_ω(X)` and
`0 < n`, any optimal solution `(fhat, μhat, zhat)` fits the observations exactly at all sample
points. -/
theorem eq_of_isRecoverySolution {n M : ℕ} [NeZero n] {x : Fin n → X} {y : Fin n → Y}
    {ω : ℝ → ℝ} {fstar : X → Y} {μstar : Fin M → Y} {zstar : Fin n → Fin M}
    (hfstar : fstar ∈ ModulusClass X Y ω)
    (hmodel : ∀ i : Fin n, y i = fstar (x i) + μstar (zstar i))
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M}
    (hsol : IsRecoverySolution x y ω fhat μhat zhat) :
    ∀ i : Fin n, fhat (x i) + μhat (zhat i) = fstar (x i) + μstar (zstar i) := by
  have hle : recoveryObj x y fhat μhat zhat ≤ recoveryObj x y fstar μstar zstar :=
    hsol.2 fstar μstar zstar hfstar
  rw [recoveryObj_eq_zero_of_model x y fstar μstar zstar hmodel, recoveryObj_def] at hle
  have hn : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_le : ∑ i : Fin n, ‖y i - μhat (zhat i) - fhat (x i)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (inv_pos.mpr hn)
  have hsum_eq : ∑ i : Fin n, ‖y i - μhat (zhat i) - fhat (x i)‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_eq
  intro i
  have hi := sq_eq_zero_iff.mp (hsum_eq i (Finset.mem_univ i))
  rw [norm_eq_zero, sub_eq_zero] at hi
  rw [← hmodel i]
  calc fhat (x i) + μhat (zhat i)
      = (y i - μhat (zhat i)) + μhat (zhat i) := by rw [← hi]
    _ = y i := sub_add_cancel _ _

/-- Global optimality predicate for the recovery problem with prescribed sample average
$\frac{1}{n} \sum_{i=1}^n f(x_i) = \bar f$. -/
def IsMeanRecoverySolution [Module ℝ Y] {n M : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (ω : ℝ → ℝ) (fbar : Y) (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) : Prop :=
  fhat ∈ ModulusClass X Y ω ∧
    (n : ℝ)⁻¹ • ∑ i : Fin n, fhat (x i) = fbar ∧
    ∀ (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M),
      f ∈ ModulusClass X Y ω → (n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) = fbar →
        recoveryObj x y fhat μhat zhat ≤ recoveryObj x y f μ z

/-- Definitional unfolding of `IsMeanRecoverySolution`. -/
theorem isMeanRecoverySolution_def [Module ℝ Y] {n M : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (ω : ℝ → ℝ) (fbar : Y) (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) :
    IsMeanRecoverySolution x y ω fbar fhat μhat zhat =
      (fhat ∈ ModulusClass X Y ω ∧
        (n : ℝ)⁻¹ • ∑ i : Fin n, fhat (x i) = fbar ∧
        ∀ (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M),
          f ∈ ModulusClass X Y ω → (n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) = fbar →
            recoveryObj x y fhat μhat zhat ≤ recoveryObj x y f μ z) := by rfl

/-- Characterization of `IsMeanRecoverySolution`. -/
@[simp, grind =]
theorem isMeanRecoverySolution_iff [Module ℝ Y] {n M : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (ω : ℝ → ℝ) (fbar : Y) (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) :
    IsMeanRecoverySolution x y ω fbar fhat μhat zhat ↔
      fhat ∈ ModulusClass X Y ω ∧
        (n : ℝ)⁻¹ • ∑ i : Fin n, fhat (x i) = fbar ∧
        ∀ (f : X → Y) (μ : Fin M → Y) (z : Fin n → Fin M),
          f ∈ ModulusClass X Y ω → (n : ℝ)⁻¹ • ∑ i : Fin n, f (x i) = fbar →
            recoveryObj x y fhat μhat zhat ≤ recoveryObj x y f μ z := by exact Iff.rfl

/-- Zero-mean recovery solution (`fbar = 0`), corresponding to the constraint
$\sum_{i=1}^n f(x_i) = 0$. -/
def IsZeroMeanRecoverySolution [Module ℝ Y] {n M : ℕ} (x : Fin n → X) (y : Fin n → Y)
    (ω : ℝ → ℝ) (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) : Prop :=
  IsMeanRecoverySolution x y ω 0 fhat μhat zhat

/-- Definitional unfolding of `IsZeroMeanRecoverySolution`. -/
theorem isZeroMeanRecoverySolution_def [Module ℝ Y] {n M : ℕ} (x : Fin n → X)
    (y : Fin n → Y) (ω : ℝ → ℝ) (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) :
    IsZeroMeanRecoverySolution x y ω fhat μhat zhat =
      IsMeanRecoverySolution x y ω 0 fhat μhat zhat := by rfl

/-- Characterization of `IsZeroMeanRecoverySolution`. -/
@[simp, grind =]
theorem isZeroMeanRecoverySolution_iff [Module ℝ Y] {n M : ℕ} (x : Fin n → X)
    (y : Fin n → Y) (ω : ℝ → ℝ) (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M) :
    IsZeroMeanRecoverySolution x y ω fhat μhat zhat ↔
      IsMeanRecoverySolution x y ω 0 fhat μhat zhat := by exact Iff.rfl

/-- Shifting `(fstar, μstar)` by `δ = fbar - n⁻¹ • ∑ i, fstar (x i)` produces a feasible
prescribed-mean zero-objective minimizer, proving exact fit of any `IsMeanRecoverySolution` and
joint inhabitation of the optimization constraint. -/
theorem eq_of_isMeanRecoverySolution [Module ℝ Y] {n M : ℕ} [NeZero n]
    {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ} {fbar : Y}
    {fstar : X → Y} {μstar : Fin M → Y} {zstar : Fin n → Fin M}
    (hfstar : fstar ∈ ModulusClass X Y ω)
    (hmodel : ∀ i : Fin n, y i = fstar (x i) + μstar (zstar i))
    {fhat : X → Y} {μhat : Fin M → Y} {zhat : Fin n → Fin M}
    (hsol : IsMeanRecoverySolution x y ω fbar fhat μhat zhat) :
    ∀ i : Fin n, fhat (x i) + μhat (zhat i) = fstar (x i) + μstar (zstar i) := by
  let δ : Y := fbar - (n : ℝ)⁻¹ • ∑ i : Fin n, fstar (x i)
  let f' : X → Y := fun u ↦ fstar u + δ
  let μ' : Fin M → Y := fun k ↦ μstar k - δ
  have hf' : f' ∈ ModulusClass X Y ω := add_const_mem_modulusClass hfstar δ
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  have hmean' : (n : ℝ)⁻¹ • ∑ i : Fin n, f' (x i) = fbar := by
    have hsum : ∑ i : Fin n, f' (x i) = (∑ i : Fin n, fstar (x i)) + (n : ℝ) • δ := by
      simp only [f', Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
      rw [Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul]
    simp [δ]
  have hmod' : ∀ i : Fin n, y i = f' (x i) + μ' (zstar i) := fun i ↦ by
    simp only [f', μ', hmodel i]
    abel
  have hle : recoveryObj x y fhat μhat zhat ≤ recoveryObj x y f' μ' zstar :=
    hsol.2.2 f' μ' zstar hf' hmean'
  rw [recoveryObj_eq_zero_of_model x y f' μ' zstar hmod', recoveryObj_def] at hle
  have hpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hsum_le : ∑ i : Fin n, ‖y i - μhat (zhat i) - fhat (x i)‖ ^ 2 ≤ 0 :=
    nonpos_of_mul_nonpos_right hle (inv_pos.mpr hpos)
  have hsum_eq : ∑ i : Fin n, ‖y i - μhat (zhat i) - fhat (x i)‖ ^ 2 = 0 :=
    le_antisymm hsum_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  rw [Finset.sum_eq_zero_iff_of_nonneg (fun _ _ ↦ sq_nonneg _)] at hsum_eq
  intro i
  have hi := sq_eq_zero_iff.mp (hsum_eq i (Finset.mem_univ i))
  rw [norm_eq_zero, sub_eq_zero] at hi
  rw [← hmodel i]
  calc fhat (x i) + μhat (zhat i)
      = (y i - μhat (zhat i)) + μhat (zhat i) := by rw [← hi]
    _ = y i := sub_add_cancel _ _

/-- Existence of a prescribed-mean recovery solution under `y i = fstar (x i) + μstar (zstar i)`.
-/
theorem exists_isMeanRecoverySolution [Module ℝ Y] {n M : ℕ} [NeZero n]
    {x : Fin n → X} {y : Fin n → Y} {ω : ℝ → ℝ} (fbar : Y)
    {fstar : X → Y} {μstar : Fin M → Y} {zstar : Fin n → Fin M}
    (hfstar : fstar ∈ ModulusClass X Y ω)
    (hmodel : ∀ i : Fin n, y i = fstar (x i) + μstar (zstar i)) :
    ∃ (fhat : X → Y) (μhat : Fin M → Y) (zhat : Fin n → Fin M),
      IsMeanRecoverySolution x y ω fbar fhat μhat zhat := by
  let δ : Y := fbar - (n : ℝ)⁻¹ • ∑ i : Fin n, fstar (x i)
  let f' : X → Y := fun u ↦ fstar u + δ
  let μ' : Fin M → Y := fun k ↦ μstar k - δ
  have hn : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  refine ⟨f', μ', zstar, add_const_mem_modulusClass hfstar δ, ?_, fun f μ z _ _ ↦ ?_⟩
  · have hsum : ∑ i : Fin n, f' (x i) = (∑ i : Fin n, fstar (x i)) + (n : ℝ) • δ := by
      simp only [f', Finset.sum_add_distrib, Finset.sum_const, Finset.card_fin]
      rw [Nat.cast_smul_eq_nsmul]
    rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hn, one_smul]
    simp [δ]
  · rw [recoveryObj_eq_zero_of_model x y f' μ' zstar (fun i ↦ by simp [f', μ', hmodel i])]
    exact recoveryObj_nonneg x y f μ z

end WithMetric

/-- Minimum pairwise gap $\min_{k \ne \ell} \|\mu_k - \mu_\ell\|$ among `M` levels (`0` if `M ≤ 1`).
-/
noncomputable def minLevelGap [NormedAddCommGroup Y] {M : ℕ} (μ : Fin M → Y) : ℝ :=
  if h : (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)).Nonempty then
    (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)).inf' h (fun p ↦ ‖μ p.1 - μ p.2‖)
  else 0

/-- Definitional unfolding of `minLevelGap`. -/
theorem minLevelGap_def [NormedAddCommGroup Y] {M : ℕ} (μ : Fin M → Y) :
    minLevelGap μ =
      if h : (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)).Nonempty then
        (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)).inf' h
          (fun p ↦ ‖μ p.1 - μ p.2‖)
      else 0 := by rfl

/-- When `2 ≤ M`, `minLevelGap μ ≤ ‖μ k - μ ℓ‖` for all `k ≠ ℓ`. -/
theorem minLevelGap_le [NormedAddCommGroup Y] {M : ℕ} (μ : Fin M → Y)
    {k ℓ : Fin M} (hkl : k ≠ ℓ) : minLevelGap μ ≤ ‖μ k - μ ℓ‖ := by
  have hmem : (k, ℓ) ∈ Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2) :=
    Finset.mem_filter.mpr ⟨Finset.mem_univ _, hkl⟩
  have hne : (Finset.univ.filter (fun p : Fin M × Fin M ↦ p.1 ≠ p.2)).Nonempty := ⟨(k, ℓ), hmem⟩
  rw [minLevelGap_def]
  split_ifs
  exact Finset.inf'_le (fun p : Fin M × Fin M ↦ ‖μ p.1 - μ p.2‖) hmem

/-- `minLevelGap μ` is always nonnegative. -/
theorem minLevelGap_nonneg [NormedAddCommGroup Y] {M : ℕ} (μ : Fin M → Y) :
    0 ≤ minLevelGap μ := by
  rw [minLevelGap_def]
  split_ifs with h
  · exact Finset.le_inf' _ _ fun _ _ ↦ norm_nonneg _
  · exact le_rfl

/-- Two labelings `zhat` and `zstar` have zero misclassification error up to label permutation if
there exists a permutation `σ : Equiv.Perm (Fin M)` with `σ (zhat i) = zstar i` for all `i`. -/
def ZeroMisclassificationUpToPerm {n M : ℕ} (zhat zstar : Fin n → Fin M) : Prop :=
  ∃ σ : Equiv.Perm (Fin M), ∀ i : Fin n, σ (zhat i) = zstar i

/-- Definitional unfolding of `ZeroMisclassificationUpToPerm`. -/
theorem zeroMisclassificationUpToPerm_def {n M : ℕ} (zhat zstar : Fin n → Fin M) :
    ZeroMisclassificationUpToPerm zhat zstar =
      (∃ σ : Equiv.Perm (Fin M), ∀ i : Fin n, σ (zhat i) = zstar i) := by rfl

/-- Characterization of `ZeroMisclassificationUpToPerm`. -/
@[simp, grind =]
theorem zeroMisclassificationUpToPerm_iff {n M : ℕ} (zhat zstar : Fin n → Fin M) :
    ZeroMisclassificationUpToPerm zhat zstar ↔
      ∃ σ : Equiv.Perm (Fin M), ∀ i : Fin n, σ (zhat i) = zstar i := by exact Iff.rfl

/-- Characterization of `ZeroMisclassificationUpToPerm` in terms of
`ProbabilityTheory.classificationErrorRate`. -/
theorem zeroMisclassificationUpToPerm_iff_classificationErrorRate {n M : ℕ} [NeZero n]
    (zhat zstar : Fin n → Fin M) :
    ZeroMisclassificationUpToPerm zhat zstar ↔
      ∃ σ : Equiv.Perm (Fin M),
        ProbabilityTheory.classificationErrorRate Finset.univ (σ ∘ zhat) zstar = 0 := by
  refine exists_congr fun σ ↦ ?_
  rw [ProbabilityTheory.classificationErrorRate_eq_zero_iff Finset.univ_nonempty]
  simp [Function.comp_apply]

end RecoveryProblem

section SpectralFilter

/-- KRR spectral filter $h(\lambda; \tau) = \lambda^2 / (\lambda + \tau)^2$ (`arxiv.tex:546`). -/
noncomputable def spectralFilter (lam tau : ℝ) : ℝ :=
  lam ^ 2 / (lam + tau) ^ 2

/-- Definitional unfolding of `spectralFilter`. -/
theorem spectralFilter_def (lam tau : ℝ) :
    spectralFilter lam tau = lam ^ 2 / (lam + tau) ^ 2 := by rfl

/-- At `lam = 0`, `spectralFilter 0 tau = 0`. -/
@[simp]
theorem spectralFilter_zero (tau : ℝ) : spectralFilter 0 tau = 0 := by
  rw [spectralFilter_def]
  simp

/-- Nonnegativity of `spectralFilter`. -/
theorem spectralFilter_nonneg (lam tau : ℝ) : 0 ≤ spectralFilter lam tau := by
  rw [spectralFilter_def]
  positivity

/-- Upper bound `spectralFilter lam tau ≤ (lam / tau) ^ 2` for `0 ≤ lam` and `0 < tau`. -/
theorem spectralFilter_le_sq_div {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : 0 < tau) :
    spectralFilter lam tau ≤ (lam / tau) ^ 2 := by
  rw [spectralFilter_def, div_pow]
  exact div_le_div_of_nonneg_left (sq_nonneg lam) (sq_pos_of_pos htau)
    (pow_le_pow_left₀ htau.le (le_add_of_nonneg_left hlam) 2)

/-- Upper bound `spectralFilter lam tau ≤ 1` for `0 ≤ lam` and `0 ≤ tau`. -/
theorem spectralFilter_le_one {lam tau : ℝ} (hlam : 0 ≤ lam) (htau : 0 ≤ tau) :
    spectralFilter lam tau ≤ 1 := by
  rw [spectralFilter_def]
  rcases eq_or_lt_of_le (add_nonneg hlam htau) with h0 | hpos
  · rw [← h0]; simp
  · rw [div_le_one (sq_pos_of_pos hpos)]
    exact pow_le_pow_left₀ hlam (le_add_of_nonneg_right htau) 2

/-- Spectral survival function
$S_{g^*}(t) = \frac{1}{n} \sum_{i=1}^n \breve{g}_i^2 \mathbf{1}\{\lambda_i > t\}$
(`arxiv.tex:590`). -/
noncomputable def spectralSurvival {n : ℕ} (lam gbreve : Fin n → ℝ) (t : ℝ) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, if t < lam i then gbreve i ^ 2 else 0

/-- Definitional unfolding of `spectralSurvival`. -/
theorem spectralSurvival_def {n : ℕ} (lam gbreve : Fin n → ℝ) (t : ℝ) :
    spectralSurvival lam gbreve t =
      (n : ℝ)⁻¹ * ∑ i : Fin n, if t < lam i then gbreve i ^ 2 else 0 := by rfl

/-- Nonnegativity of `spectralSurvival`. -/
theorem spectralSurvival_nonneg {n : ℕ} (lam gbreve : Fin n → ℝ) (t : ℝ) :
    0 ≤ spectralSurvival lam gbreve t := by
  rw [spectralSurvival_def]
  refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) ?_
  refine Finset.sum_nonneg fun i _ ↦ ?_
  split_ifs <;> positivity

/-- Spectral tail decay predicate (`arxiv.tex:593-595`):
$S_{g^*}(t) \le B^2 (\lambda_r / t)^\beta$ for all $t > 0$. -/
def HasSpectralTailBound {n : ℕ} (lam gbreve : Fin n → ℝ) (r : Fin n)
    (B β : ℝ) : Prop :=
  ∀ t : ℝ, 0 < t → spectralSurvival lam gbreve t ≤ B ^ 2 * (lam r / t) ^ β

/-- Characterization of `HasSpectralTailBound`. -/
@[simp, grind =]
theorem hasSpectralTailBound_iff {n : ℕ} (lam gbreve : Fin n → ℝ) (r : Fin n) (B β : ℝ) :
    HasSpectralTailBound lam gbreve r B β ↔
      ∀ t : ℝ, 0 < t → spectralSurvival lam gbreve t ≤ B ^ 2 * (lam r / t) ^ β := by
  exact Iff.rfl

end SpectralFilter

end Papers.arxiv_2311_05756

end
