module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muzaffar M. Rahmatullaev, Bunyod U. Abraev,
   "A new set of Gibbs measures for the SOS model on a Cayley tree", arXiv:2310.15824 (v1),
   https://arxiv.org/abs/2310.15824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SimpleGraph.TreeBoundary
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Solid-on-Solid (SOS) Model on a Cayley Tree: Finite-Volume Gibbs Distributions

Formalizes the finite-volume setup of Section 1 of Muzaffar M. Rahmatullaev and Bunyod U. Abraev,
*"A new set of Gibbs measures for the SOS model on a Cayley tree"* (`arXiv:2310.15824v1`):

1. **Cayley tree geometry (`IsCayleyTree`, `sphereFinset_subset_ballFinset`,
   `ballFinset_succ_eq_union`, `sphereFinset_succ_eq_biUnion_childrenFinset`)**: a locally finite
   tree `G : SimpleGraph V` regular of degree `k + 1` (`k ≥ 1`) with root `root : V`, using
   `hG.ballFinset root n` for $V_n$, `hG.sphereFinset root n` for $W_n$, and
   `hG.childrenFinset root x` for the direct descendants $S(x)$, together with the disjoint
   decomposition $V_{n+1} = V_n \sqcup W_{n+1}$ and configuration gluing
   $\sigma_n \vee \omega_{n+1} \in \Omega_{V_{n+1}}$.
2. **SOS Hamiltonian and finite-volume Gibbs distributions (`sosHamiltonian`, `boltzmannWeight`,
   `partitionFunction`, `finiteVolumeGibbsPMF`, `finiteVolumeGibbsMeasure`)**: for spin state space
   $\Phi = \{0, 1, \dots, m\}$ (`Fin (m + 1)`), coupling constant $J \in \mathbb{R}$, inverse
   temperature $\beta \in \mathbb{R}$, and boundary field $h : V \to \mathbb{R}^{m+1}$, defines the
   finite-volume Hamiltonian $H_n(\sigma_n) = -J \sum_{y \in V_n \setminus \{x^0\}}
   |\sigma_n(\mathrm{parent}(y)) - \sigma_n(y)|$ and probability measure $\mu^{(n)}$ on
   $\Omega_{V_n}$ (Equation (1)).
3. **Boundary-field recursion map (`reducedField`, `sosStepMap`, `sosStepMapExt`)**: defines the
   reduced field $h^*_x = (h_{0,x} - h_{m,x}, \dots, h_{m-1,x} - h_{m,x}) \in \mathbb{R}^m$ and the
   nonlinear vector map $F(h, m, \theta) : \mathbb{R}^m \to \mathbb{R}^m$ (Equation (2)) together
   with its $m$-th component extension $F_m = 0$.

## Main declarations

- `Papers.«arxiv-2310.15824».IsCayleyTree`
- `Papers.«arxiv-2310.15824».SpinState`, `Papers.«arxiv-2310.15824».BallConfig`,
  `Papers.«arxiv-2310.15824».SphereConfig`, `Papers.«arxiv-2310.15824».FullConfig`
- `Papers.«arxiv-2310.15824».glueBallSphere`, `Papers.«arxiv-2310.15824».ballConfigEquivProd`
- `Papers.«arxiv-2310.15824».sosHamiltonian`, `Papers.«arxiv-2310.15824».boltzmannWeight`,
  `Papers.«arxiv-2310.15824».partitionFunction`, `Papers.«arxiv-2310.15824».finiteVolumeGibbsPMF`,
  `Papers.«arxiv-2310.15824».finiteVolumeGibbsMeasure`
- `Papers.«arxiv-2310.15824».reducedField`, `Papers.«arxiv-2310.15824».sosStepMap`,
  `Papers.«arxiv-2310.15824».sosStepMapExt`

## Source correspondence

Corresponds to `Abraev_B.U.tex` (`arXiv:2310.15824v1`), Section 1
(`\label{sec1}`), lines 83–144 (Equations (1) and (2)).
-/

@[expose] public section

open SimpleGraph Finset MeasureTheory
open scoped ENNReal BigOperators

namespace Papers.arxiv_2310_15824

/-! ### Cayley Tree Structure and Sphere/Ball Decomposition -/

/-- A simple graph `G` on `V` is a Cayley tree of order `k` (`k ≥ 1`) if it is a locally finite
tree regular of degree `k + 1`. -/
def IsCayleyTree {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) : Prop :=
  1 ≤ k ∧ G.IsTree ∧ G.IsRegularOfDegree (k + 1)

theorem isCayleyTree_def {V : Type*} (G : SimpleGraph V) [G.LocallyFinite] (k : ℕ) :
    IsCayleyTree G k ↔ 1 ≤ k ∧ G.IsTree ∧ G.IsRegularOfDegree (k + 1) := Iff.rfl

section TreeGeometry

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (root : V)

/-- Every vertex in $W_n$ belongs to $V_n$. -/
theorem sphereFinset_subset_ballFinset (n : ℕ) :
    hG.sphereFinset root n ⊆ hG.ballFinset root n := by
  intro x hx
  rw [hG.mem_sphereFinset_iff] at hx
  rw [hG.mem_ballFinset_iff]
  exact le_of_eq hx

/-- $V_n \subseteq V_{n+1}$. -/
theorem ballFinset_subset_succ (n : ℕ) :
    hG.ballFinset root n ⊆ hG.ballFinset root (n + 1) := by
  intro x hx
  rw [hG.mem_ballFinset_iff] at hx ⊢
  omega

/-- $W_{n+1} \subseteq V_{n+1}$. -/
theorem sphereFinset_succ_subset_ballFinset_succ (n : ℕ) :
    hG.sphereFinset root (n + 1) ⊆ hG.ballFinset root (n + 1) :=
  sphereFinset_subset_ballFinset hG root (n + 1)

/-- $V_n$ and $W_{n+1}$ are disjoint. -/
theorem disjoint_ballFinset_sphereFinset_succ (n : ℕ) :
    Disjoint (hG.ballFinset root n) (hG.sphereFinset root (n + 1)) := by
  rw [Finset.disjoint_left]
  intro x hxn hxs
  rw [hG.mem_ballFinset_iff] at hxn
  rw [hG.mem_sphereFinset_iff] at hxs
  omega

/-- $V_{n+1} = V_n \cup W_{n+1}$. -/
theorem ballFinset_succ_eq_union [DecidableEq V] (n : ℕ) :
    hG.ballFinset root (n + 1) = hG.ballFinset root n ∪ hG.sphereFinset root (n + 1) := by
  ext x
  simp only [hG.mem_ballFinset_iff, Finset.mem_union, hG.mem_sphereFinset_iff]
  omega

/-- Every non-root vertex $y \in V_{n+1} \setminus \{x^0\}$ has its unique parent in $V_n$. -/
theorem treeParent_mem_ballFinset_of_mem_ballFinset_succ {n : ℕ} {y : V}
    (hy : y ∈ hG.ballFinset root (n + 1)) (hy0 : y ≠ root) :
    hG.treeParent root y ∈ hG.ballFinset root n := by
  rw [hG.mem_ballFinset_iff] at hy ⊢
  have hlen := hG.vertexLength_treeParent_add_one hy0
  omega

/-- Every vertex $y \in W_{n+1}$ is non-root and has its unique parent in $V_n$. -/
theorem treeParent_mem_ballFinset_of_mem_sphereFinset_succ {n : ℕ} {y : V}
    (hy : y ∈ hG.sphereFinset root (n + 1)) :
    hG.treeParent root y ∈ hG.ballFinset root n := by
  refine treeParent_mem_ballFinset_of_mem_ballFinset_succ hG root
    (sphereFinset_succ_subset_ballFinset_succ hG root n hy) ?_
  intro hroot
  have hlen := (hG.mem_sphereFinset_iff).mp hy
  rw [hroot, G.vertexLength_self] at hlen
  omega

/-- For any $x \in W_n$, $S(x) = \{y \in W_{n+1} : d(y, x) = 1\}$ coincides with
`hG.childrenFinset root x`. -/
theorem mem_childrenFinset_iff_mem_sphere_succ_and_dist_one {n : ℕ} {x y : V}
    (hx : x ∈ hG.sphereFinset root n) :
    y ∈ hG.childrenFinset root x ↔ y ∈ hG.sphereFinset root (n + 1) ∧ G.dist y x = 1 := by
  rw [hG.mem_sphereFinset_iff, G.vertexLength_def] at hx
  rw [hG.mem_childrenFinset_iff, hG.isChild_iff_adj_and_dist_eq, hG.mem_sphereFinset_iff,
    G.vertexLength_def, hx, dist_comm, G.dist_eq_one_iff_adj]
  tauto

/-- $W_{n+1}$ is partitioned by the child finsets $S(x)$ for $x \in W_n$. -/
theorem sphereFinset_succ_eq_biUnion_childrenFinset [DecidableEq V] (n : ℕ) :
    hG.sphereFinset root (n + 1) =
      (hG.sphereFinset root n).biUnion (hG.childrenFinset root) := by
  ext y
  simp only [hG.mem_sphereFinset_iff, Finset.mem_biUnion, hG.mem_childrenFinset_iff]
  constructor
  · intro hy
    have hy0 : y ≠ root := by
      rintro rfl
      rw [G.vertexLength_self] at hy
      omega
    refine ⟨hG.treeParent root y, ?_, hG.isChild_treeParent hy0⟩
    have hlen := hG.vertexLength_treeParent_add_one hy0
    omega
  · rintro ⟨x, hx, hxy⟩
    rw [hxy.vertexLength_eq, hx]

/-- Distinct vertices on $W_n$ have pairwise disjoint child finsets. -/
theorem pairwiseDisjoint_childrenFinset_sphereFinset (n : ℕ) :
    Set.PairwiseDisjoint (hG.sphereFinset root n : Set V) (hG.childrenFinset root) := by
  intro x₁ _ x₂ _ hne
  exact Finset.disjoint_left.mpr fun y hy₁ hy₂ ↦
    hne (((hG.mem_childrenFinset_iff).mp hy₁).unique_parent ((hG.mem_childrenFinset_iff).mp hy₂))

end TreeGeometry

/-! ### Spin Configurations and Ball/Sphere Gluing -/

/-- The finite spin state space $\Phi = \{0, 1, \dots, m\}$ (`Fin (m + 1)`). -/
abbrev SpinState (m : ℕ) : Type := Fin (m + 1)

/-- The space $\Omega_{V_n}$ of spin configurations on the closed ball $V_n$. -/
abbrev BallConfig {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (m : ℕ) (root : V) (n : ℕ) : Type _ :=
  {x : V // x ∈ hG.ballFinset root n} → SpinState m

/-- The space $\Omega_{W_n}$ of spin configurations on the sphere $W_n$. -/
abbrev SphereConfig {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    (hG : G.IsTree) (m : ℕ) (root : V) (n : ℕ) : Type _ :=
  {x : V // x ∈ hG.sphereFinset root n} → SpinState m

/-- The space $\Omega = \Phi^V$ of infinite-volume spin configurations on $V$. -/
abbrev FullConfig (V : Type*) (m : ℕ) : Type _ :=
  V → SpinState m

section ConfigGluing

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (m : ℕ) (root : V)

/-- Restrict a configuration on $V_{n+1}$ to $V_n$. -/
def restrictBallSucc {n : ℕ} (σ : BallConfig hG m root (n + 1)) : BallConfig hG m root n :=
  fun x ↦ σ ⟨x.1, ballFinset_subset_succ hG root n x.2⟩

/-- Restrict a configuration on $V_{n+1}$ to $W_{n+1}$. -/
def restrictSphereSucc {n : ℕ} (σ : BallConfig hG m root (n + 1)) :
    SphereConfig hG m root (n + 1) :=
  fun x ↦ σ ⟨x.1, sphereFinset_succ_subset_ballFinset_succ hG root n x.2⟩

theorem mem_sphereFinset_succ_of_mem_ball_notMem {n : ℕ} {x : V}
    (hx_succ : x ∈ hG.ballFinset root (n + 1)) (hx : x ∉ hG.ballFinset root n) :
    x ∈ hG.sphereFinset root (n + 1) := by
  rw [hG.mem_ballFinset_iff] at hx_succ hx
  rw [hG.mem_sphereFinset_iff]
  omega

/-- Gluing $\sigma_n \vee \omega_{n+1} \in \Omega_{V_{n+1}}$ of a ball configuration
$\sigma_n \in \Omega_{V_n}$ and a sphere configuration $\omega_{n+1} \in \Omega_{W_{n+1}}$. -/
noncomputable def glueBallSphere {n : ℕ}
    (σ : BallConfig hG m root n) (ω : SphereConfig hG m root (n + 1)) :
    BallConfig hG m root (n + 1) := by
  classical
  exact fun x ↦
    if hx : x.1 ∈ hG.ballFinset root n then σ ⟨x.1, hx⟩
    else ω ⟨x.1, mem_sphereFinset_succ_of_mem_ball_notMem hG root x.2 hx⟩

@[simp]
theorem glueBallSphere_of_mem_ball {n : ℕ}
    (σ : BallConfig hG m root n) (ω : SphereConfig hG m root (n + 1))
    {x : V} (hx : x ∈ hG.ballFinset root n) :
    glueBallSphere hG m root σ ω ⟨x, ballFinset_subset_succ hG root n hx⟩ = σ ⟨x, hx⟩ := by
  classical
  simp [glueBallSphere, hx]

@[simp]
theorem glueBallSphere_of_mem_sphere {n : ℕ}
    (σ : BallConfig hG m root n) (ω : SphereConfig hG m root (n + 1))
    {x : V} (hx : x ∈ hG.sphereFinset root (n + 1)) :
    glueBallSphere hG m root σ ω ⟨x, sphereFinset_succ_subset_ballFinset_succ hG root n hx⟩ =
      ω ⟨x, hx⟩ := by
  classical
  have hnot : x ∉ hG.ballFinset root n :=
    Finset.disjoint_right.mp (disjoint_ballFinset_sphereFinset_succ hG root n) hx
  simp [glueBallSphere, hnot]

@[simp]
theorem restrictBallSucc_glueBallSphere {n : ℕ}
    (σ : BallConfig hG m root n) (ω : SphereConfig hG m root (n + 1)) :
    restrictBallSucc hG m root (glueBallSphere hG m root σ ω) = σ := by
  funext x
  exact glueBallSphere_of_mem_ball hG m root σ ω x.2

@[simp]
theorem restrictSphereSucc_glueBallSphere {n : ℕ}
    (σ : BallConfig hG m root n) (ω : SphereConfig hG m root (n + 1)) :
    restrictSphereSucc hG m root (glueBallSphere hG m root σ ω) = ω := by
  funext x
  exact glueBallSphere_of_mem_sphere hG m root σ ω x.2

/-- Canonical product equivalence $\Omega_{V_{n+1}} \simeq \Omega_{V_n} \times \Omega_{W_{n+1}}$. -/
noncomputable def ballConfigEquivProd (n : ℕ) :
    BallConfig hG m root (n + 1) ≃ BallConfig hG m root n × SphereConfig hG m root (n + 1) where
  toFun σ := (restrictBallSucc hG m root σ, restrictSphereSucc hG m root σ)
  invFun p := glueBallSphere hG m root p.1 p.2
  left_inv σ := by
    classical
    funext x
    by_cases hx : x.1 ∈ hG.ballFinset root n
    · exact glueBallSphere_of_mem_ball hG m root _ _ hx
    · exact glueBallSphere_of_mem_sphere hG m root _ _
        (mem_sphereFinset_succ_of_mem_ball_notMem hG root x.2 hx)
  right_inv p := by
    ext <;> simp

end ConfigGluing

/-! ### Finite-Volume SOS Hamiltonian and Gibbs Distribution (Equation (1)) -/

section HamiltonianAndGibbs

variable {V : Type*} {G : SimpleGraph V} [G.LocallyFinite] (hG : G.IsTree) (m : ℕ) (root : V)

theorem treeParent_mem_ballFinset_of_mem_erase [DecidableEq V] {n : ℕ} {y : V}
    (hy : y ∈ (hG.ballFinset root n).erase root) :
    hG.treeParent root y ∈ hG.ballFinset root n := by
  have hyb : y ∈ hG.ballFinset root n := Finset.mem_of_mem_erase hy
  have hy0 : y ≠ root := Finset.ne_of_mem_erase hy
  rw [hG.mem_ballFinset_iff] at hyb ⊢
  have hlen := hG.vertexLength_treeParent_add_one hy0
  omega

/-- Finite-volume SOS Hamiltonian on $V_n$:
$$H_n(\sigma_n) = -J \sum_{y \in V_n \setminus \{x^0\}}
|\sigma_n(\mathrm{parent}(y)) - \sigma_n(y)|.$$ -/
noncomputable def sosHamiltonian (J : ℝ) {n : ℕ} (σ : BallConfig hG m root n) : ℝ := by
  classical
  exact -J * ∑ y : {y : V // y ∈ (hG.ballFinset root n).erase root},
    |((σ ⟨hG.treeParent root y.1,
        treeParent_mem_ballFinset_of_mem_erase hG root y.2⟩ : ℕ) : ℝ) -
      ((σ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ : ℕ) : ℝ)|

/-- On $V_0 = \{x^0\}$, the SOS Hamiltonian vanishes identically. -/
@[simp]
theorem sosHamiltonian_zero (J : ℝ) (σ : BallConfig hG m root 0) :
    sosHamiltonian hG m root J σ = 0 := by
  classical
  unfold sosHamiltonian
  have hemp : IsEmpty {y : V // y ∈ (hG.ballFinset root 0).erase root} := by
    refine ⟨fun y ↦ ?_⟩
    have hy0 : y.1 ≠ root := Finset.ne_of_mem_erase y.2
    have hyb : y.1 ∈ hG.ballFinset root 0 := Finset.mem_of_mem_erase y.2
    rw [hG.mem_ballFinset_iff] at hyb
    exact hy0 ((hG.vertexLength_eq_zero_iff).mp (Nat.le_zero.mp hyb))
  simp

/-- Recursive decomposition of the SOS Hamiltonian from $V_n$ to $V_{n+1}$:
$$H_{n+1}(\sigma_n \vee \omega_{n+1}) = H_n(\sigma_n) - J \sum_{y \in W_{n+1}}
|\sigma_n(\mathrm{parent}(y)) - \omega_{n+1}(y)|.$$ -/
theorem sosHamiltonian_glueBallSphere (J : ℝ) {n : ℕ}
    (σ : BallConfig hG m root n) (ω : SphereConfig hG m root (n + 1)) :
    sosHamiltonian hG m root J (glueBallSphere hG m root σ ω) =
      sosHamiltonian hG m root J σ -
        J * ∑ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
          |((σ ⟨hG.treeParent root y.1,
              treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩ : ℕ) : ℝ) -
            ((ω y : ℕ) : ℝ)| := by
  classical
  unfold sosHamiltonian
  have hpart :
      ((hG.ballFinset root (n + 1)).erase root) =
        ((hG.ballFinset root n).erase root) ∪ hG.sphereFinset root (n + 1) := by
    ext v
    simp only [Finset.mem_erase, hG.mem_ballFinset_iff, Finset.mem_union,
      hG.mem_sphereFinset_iff]
    constructor
    · rintro ⟨hv0, hv⟩
      by_cases hvn : G.vertexLength root v ≤ n
      · exact Or.inl ⟨hv0, hvn⟩
      · exact Or.inr (by omega)
    · rintro (⟨hv0, hvn⟩ | hvs)
      · exact ⟨hv0, by omega⟩
      · refine ⟨?_, by omega⟩
        rintro rfl
        rw [G.vertexLength_self] at hvs
        omega
  have hdisj : Disjoint ((hG.ballFinset root n).erase root) (hG.sphereFinset root (n + 1)) :=
    Finset.disjoint_left.mpr fun v hv1 hv2 ↦
      Finset.disjoint_left.mp (disjoint_ballFinset_sphereFinset_succ hG root n)
        (Finset.mem_of_mem_erase hv1) hv2
  let term : V → ℝ := fun y ↦
    if hy : y ∈ (hG.ballFinset root (n + 1)).erase root then
      |((glueBallSphere hG m root σ ω ⟨hG.treeParent root y,
          treeParent_mem_ballFinset_of_mem_erase hG root hy⟩ : ℕ) : ℝ) -
        ((glueBallSphere hG m root σ ω ⟨y, Finset.mem_of_mem_erase hy⟩ : ℕ) : ℝ)|
    else 0
  have hsum1 :
      (∑ y : {y : V // y ∈ (hG.ballFinset root (n + 1)).erase root},
        |((glueBallSphere hG m root σ ω ⟨hG.treeParent root y.1,
            treeParent_mem_ballFinset_of_mem_erase hG root y.2⟩ : ℕ) : ℝ) -
          ((glueBallSphere hG m root σ ω ⟨y.1, Finset.mem_of_mem_erase y.2⟩ : ℕ) : ℝ)|) =
      ∑ y ∈ (hG.ballFinset root (n + 1)).erase root, term y := by
    rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl) term]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    simp only [term, y.2, ↓reduceDIte]
  rw [hsum1, hpart, Finset.sum_union hdisj]
  have hleft :
      (∑ y ∈ (hG.ballFinset root n).erase root, term y) =
      ∑ y : {y : V // y ∈ (hG.ballFinset root n).erase root},
        |((σ ⟨hG.treeParent root y.1,
            treeParent_mem_ballFinset_of_mem_erase hG root y.2⟩ : ℕ) : ℝ) -
          ((σ ⟨y.1, Finset.mem_of_mem_erase y.2⟩ : ℕ) : ℝ)| := by
    rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl) term]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy' : y.1 ∈ (hG.ballFinset root (n + 1)).erase root := by
      rw [hpart, Finset.mem_union]; exact Or.inl y.2
    have hyb : y.1 ∈ hG.ballFinset root n := Finset.mem_of_mem_erase y.2
    have hpb : hG.treeParent root y.1 ∈ hG.ballFinset root n :=
      treeParent_mem_ballFinset_of_mem_erase hG root y.2
    simp only [term, hy', ↓reduceDIte]
    rw [glueBallSphere_of_mem_ball hG m root σ ω hpb,
      glueBallSphere_of_mem_ball hG m root σ ω hyb]
  have hright :
      (∑ y ∈ hG.sphereFinset root (n + 1), term y) =
      ∑ y : {y : V // y ∈ hG.sphereFinset root (n + 1)},
        |((σ ⟨hG.treeParent root y.1,
            treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2⟩ : ℕ) : ℝ) -
          ((ω y : ℕ) : ℝ)| := by
    rw [Finset.sum_subtype _ (fun _ ↦ Iff.rfl) term]
    refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hy' : y.1 ∈ (hG.ballFinset root (n + 1)).erase root := by
      rw [hpart, Finset.mem_union]; exact Or.inr y.2
    have hpb : hG.treeParent root y.1 ∈ hG.ballFinset root n :=
      treeParent_mem_ballFinset_of_mem_sphereFinset_succ hG root y.2
    simp only [term, hy', ↓reduceDIte]
    rw [glueBallSphere_of_mem_ball hG m root σ ω hpb,
      glueBallSphere_of_mem_sphere hG m root σ ω y.2]
  rw [hleft, hright]
  ring

/-- Unnormalized Boltzmann-boundary weight
$$\exp\!\left(-\beta H_n(\sigma_n) + \sum_{x \in W_n} h_{\sigma_n(x), x}\right)$$
from Equation (1). -/
noncomputable def boltzmannWeight (J β : ℝ) (h : V → SpinState m → ℝ) {n : ℕ}
    (σ : BallConfig hG m root n) : ℝ :=
  Real.exp (-β * sosHamiltonian hG m root J σ +
    ∑ x : {x : V // x ∈ hG.sphereFinset root n},
      h x.1 (σ ⟨x.1, sphereFinset_subset_ballFinset hG root n x.2⟩))

theorem boltzmannWeight_def (J β : ℝ) (h : V → SpinState m → ℝ) {n : ℕ}
    (σ : BallConfig hG m root n) :
    boltzmannWeight hG m root J β h σ =
      Real.exp (-β * sosHamiltonian hG m root J σ +
        ∑ x : {x : V // x ∈ hG.sphereFinset root n},
          h x.1 (σ ⟨x.1, sphereFinset_subset_ballFinset hG root n x.2⟩)) := rfl

theorem boltzmannWeight_pos (J β : ℝ) (h : V → SpinState m → ℝ) {n : ℕ}
    (σ : BallConfig hG m root n) :
    0 < boltzmannWeight hG m root J β h σ :=
  Real.exp_pos _

/-- Finite-volume partition function $Z_n$ from Equation (1). -/
noncomputable def partitionFunction (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ σ : BallConfig hG m root n, boltzmannWeight hG m root J β h σ

theorem partitionFunction_def [DecidableEq V] (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) :
    partitionFunction hG m root J β h n =
      ∑ σ : BallConfig hG m root n, boltzmannWeight hG m root J β h σ := by
  classical
  dsimp only [partitionFunction]
  congr!

theorem partitionFunction_pos (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) :
    0 < partitionFunction hG m root J β h n := by
  classical
  exact Finset.sum_pos (fun σ _ ↦ boltzmannWeight_pos hG m root J β h σ) Finset.univ_nonempty

/-- Finite-volume Gibbs probability mass function $\mu^{(n)}$ on $\Omega_{V_n}$ (Equation (1)). -/
noncomputable def finiteVolumeGibbsPMF (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) :
    PMF (BallConfig hG m root n) := by
  classical
  refine PMF.ofFintype
    (fun σ ↦ ENNReal.ofReal
      (boltzmannWeight hG m root J β h σ / partitionFunction hG m root J β h n)) ?_
  have hZ : 0 < partitionFunction hG m root J β h n := partitionFunction_pos hG m root J β h n
  have hnonneg : ∀ σ : BallConfig hG m root n,
      0 ≤ boltzmannWeight hG m root J β h σ / partitionFunction hG m root J β h n :=
    fun σ ↦ div_nonneg (le_of_lt (boltzmannWeight_pos hG m root J β h σ)) (le_of_lt hZ)
  rw [← ENNReal.ofReal_sum_of_nonneg fun σ _ ↦ hnonneg σ]
  have hsum :
      (∑ σ : BallConfig hG m root n,
        boltzmannWeight hG m root J β h σ / partitionFunction hG m root J β h n) = 1 := by
    rw [← Finset.sum_div]
    exact div_self (ne_of_gt hZ)
  rw [hsum, ENNReal.ofReal_one]

/-- Finite-volume Gibbs probability measure $\mu^{(n)}$ on $\Omega_{V_n}$ (Equation (1)). -/
noncomputable def finiteVolumeGibbsMeasure (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) :
    Measure (BallConfig hG m root n) :=
  (finiteVolumeGibbsPMF hG m root J β h n).toMeasure

theorem finiteVolumeGibbsMeasure_def (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) :
    finiteVolumeGibbsMeasure hG m root J β h n =
      (finiteVolumeGibbsPMF hG m root J β h n).toMeasure := rfl

instance instIsProbabilityMeasureFiniteVolumeGibbsMeasure
    (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ) :
    IsProbabilityMeasure (finiteVolumeGibbsMeasure hG m root J β h n) :=
  PMF.toMeasure.isProbabilityMeasure _

theorem finiteVolumeGibbsPMF_apply (J β : ℝ) (h : V → SpinState m → ℝ) (n : ℕ)
    (σ : BallConfig hG m root n) :
    finiteVolumeGibbsPMF hG m root J β h n σ =
      ENNReal.ofReal (boltzmannWeight hG m root J β h σ / partitionFunction hG m root J β h n) := by
  classical
  simp [finiteVolumeGibbsPMF]

/-! ### Boundary-Field Recursion Map $F(h, m, \theta)$ (Equation (2)) -/

/-- Reduced boundary vector $h^* = (h_0 - h_m, \dots, h_{m-1} - h_m) \in \mathbb{R}^m$. -/
def reducedField {m : ℕ} (v : SpinState m → ℝ) : Fin m → ℝ :=
  fun i ↦ v (Fin.castSucc i) - v (Fin.last m)

theorem reducedField_def {m : ℕ} (v : SpinState m → ℝ) (i : Fin m) :
    reducedField v i = v (Fin.castSucc i) - v (Fin.last m) := rfl

/-- The nonlinear SOS recursion map $F(\cdot, m, \theta) : \mathbb{R}^m \to \mathbb{R}^m$ from
Equation (2):
$$F_i(u, m, \theta) = \ln \frac{\sum_{j=0}^{m-1} \theta^{|i - j|} e^{u_j} + \theta^{m - i}}
{\sum_{j=0}^{m-1} \theta^{m - j} e^{u_j} + 1}, \quad i = 0, \dots, m - 1.$$ -/
noncomputable def sosStepMap (m : ℕ) (θ : ℝ) (u : Fin m → ℝ) : Fin m → ℝ :=
  fun i ↦ Real.log
    ((∑ j : Fin m, θ ^ ((i.1 : ℤ) - (j.1 : ℤ)).natAbs * Real.exp (u j) + θ ^ (m - i.1)) /
      (∑ j : Fin m, θ ^ (m - j.1) * Real.exp (u j) + 1))

theorem sosStepMap_def (m : ℕ) (θ : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    sosStepMap m θ u i = Real.log
      ((∑ j : Fin m, θ ^ ((i.1 : ℤ) - (j.1 : ℤ)).natAbs * Real.exp (u j) + θ ^ (m - i.1)) /
        (∑ j : Fin m, θ ^ (m - j.1) * Real.exp (u j) + 1)) := rfl

/-- Extended SOS recursion map $F_{\mathrm{ext}}(u, m, \theta) : \mathbb{R}^m \to \mathbb{R}^{m+1}$
with $F_{\mathrm{ext}, m}(u, m, \theta) = 0$. -/
noncomputable def sosStepMapExt (m : ℕ) (θ : ℝ) (u : Fin m → ℝ) : SpinState m → ℝ :=
  Fin.lastCases 0 (sosStepMap m θ u)

@[simp]
theorem sosStepMapExt_castSucc (m : ℕ) (θ : ℝ) (u : Fin m → ℝ) (i : Fin m) :
    sosStepMapExt m θ u (Fin.castSucc i) = sosStepMap m θ u i :=
  Fin.lastCases_castSucc i

@[simp]
theorem sosStepMapExt_last (m : ℕ) (θ : ℝ) (u : Fin m → ℝ) :
    sosStepMapExt m θ u (Fin.last m) = 0 :=
  Fin.lastCases_last

/-- Key algebraic identity connecting $F_{\mathrm{ext}, s}(h^*_y, m, \theta)$ to the child
partition sum $\sum_{j=0}^m \theta^{|s - j|} e^{h_{j, y}}$ for all $s \in \{0, \dots, m\}$ and
$\theta > 0$. -/
theorem exp_sosStepMapExt_mul_denom {m : ℕ} {θ : ℝ} (hθ : 0 < θ)
    (v : SpinState m → ℝ) (s : SpinState m) :
    (Real.exp (v (Fin.last m)) *
      (∑ j : Fin m, θ ^ (m - j.1) * Real.exp (reducedField v j) + 1)) *
      Real.exp (sosStepMapExt m θ (reducedField v) s) =
      ∑ j : SpinState m, θ ^ ((s.1 : ℤ) - (j.1 : ℤ)).natAbs * Real.exp (v j) := by
  have hden_pos : 0 < ∑ j : Fin m, θ ^ (m - j.1) * Real.exp (reducedField v j) + 1 := by
    refine add_pos_of_nonneg_of_pos ?_ zero_lt_one
    exact Finset.sum_nonneg fun j _ ↦
      mul_nonneg (pow_nonneg (le_of_lt hθ) _) (Real.exp_nonneg _)
  have hden_eq :
      Real.exp (v (Fin.last m)) *
        (∑ j : Fin m, θ ^ (m - j.1) * Real.exp (reducedField v j) + 1) =
        ∑ j : SpinState m, θ ^ (m - j.1) * Real.exp (v j) := by
    rw [mul_add, mul_one, Finset.mul_sum, Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last, Nat.sub_self, pow_zero, one_mul]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [reducedField_def, Real.exp_sub, mul_left_comm,
      mul_div_cancel₀ _ (Real.exp_ne_zero _)]
  refine Fin.lastCases ?_ ?_ s
  · rw [sosStepMapExt_last, Real.exp_zero, mul_one, hden_eq]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have habs : ((m : ℤ) - (j.1 : ℤ)).natAbs = m - j.1 := by
      have hj : j.1 ≤ m := Nat.le_of_lt_succ j.2
      omega
    rw [Fin.val_last, habs]
  · intro i
    have hnum_pos :
        0 < ∑ j : Fin m, θ ^ ((i.1 : ℤ) - (j.1 : ℤ)).natAbs * Real.exp (reducedField v j) +
          θ ^ (m - i.1) := by
      refine add_pos_of_nonneg_of_pos ?_ (pow_pos hθ _)
      exact Finset.sum_nonneg fun j _ ↦
        mul_nonneg (pow_nonneg (le_of_lt hθ) _) (Real.exp_nonneg _)
    rw [sosStepMapExt_castSucc, sosStepMap, Real.exp_log (div_pos hnum_pos hden_pos),
      mul_assoc, mul_div_cancel₀ _ (ne_of_gt hden_pos), mul_add, Finset.mul_sum,
      Fin.sum_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    congr 1
    · refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [reducedField_def, Real.exp_sub, mul_left_comm,
        mul_div_cancel₀ _ (Real.exp_ne_zero _)]
    · have habs : ((i.1 : ℤ) - (m : ℤ)).natAbs = m - i.1 := by
        have hi : i.1 ≤ m := Nat.le_of_lt i.2
        omega
      rw [habs, mul_comm]

end HamiltonianAndGibbs

end Papers.arxiv_2310_15824
