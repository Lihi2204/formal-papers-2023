module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arthur Braida, Simon Martiel, Ioan Todinca,
   "Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing",
   arXiv:2304.12872, https://arxiv.org/abs/2304.12872, DOI:
   https://doi.org/10.1103/PhysRevA.109.022415. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Matrix.Basic
public import PaperLib.Combinatorics.SimpleGraph.HammingGraph
public import PaperLib.Combinatorics.SpectralGraph.SpectralRadius

import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import PaperLib.Combinatorics.SpectralGraph.BipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.MultipartiteSpectrum
import PaperLib.Combinatorics.SpectralGraph.PrincipalRatio

/-!
# First-Order Perturbative Analysis of Quantum Annealing and Anti-Crossings

This module formalizes Section 2 and Section 3 of
arXiv:2304.12872, *"Anti-crossings occurrence as exponentially closing gaps in Quantum Annealing"*
by Arthur Braida, Simon Martiel, and Ioan Todinca.

## Main definitions

- `Papers.arxiv_2304_12872.initialHamiltonian`, `targetHamiltonian`, `annealingHamiltonian`:
  the standard `n`-qubit linear-schedule quantum annealing Hamiltonians `H₀ = -A(Q_ι)`,
  `H₁ = diag(E_x)`, and `H(s) = (1 - s) H₀ + s H₁` on Boolean bitstrings `ι → Bool`.
- `Papers.arxiv_2304_12872.initialGroundState`, `meanEnergy`:
  the uniform superposition `|ψ₀⟩` and mean energy `⟨H₁⟩₀ = ⟨ψ₀|H₁|ψ₀⟩`.
- `Papers.arxiv_2304_12872.locSet`, `locGraph`, `lambdaLoc`, `locAvgDegree`, `locMaxDegree`:
  the first excited subspace `Loc = {y | E y = E_fs}`, the induced hypercube subgraph `G_loc`,
  its largest adjacency eigenvalue `λ₀(loc)`, average degree `d_avg(loc)`, and maximum degree
  `d_max(loc)`.
- `Papers.arxiv_2304_12872.IsUniqueGroundAndFirstExcited`:
  the Section 3 spectral hypothesis that `H₁` has a unique ground state `x_gs` and a degenerate
  first excited subspace at energy `E_fs > E x_gs`.
- `Papers.arxiv_2304_12872.eDeloc`, `eGlob`, `eLoc`, `eLocLower`, `eLocUpper`:
  the first-order perturbative energy curves (Equations (1)–(5)) and degree-based envelopes.
- `Papers.arxiv_2304_12872.deltaH1`, `alphaT`, `sDG`, `sDL`, `sLG`, `sLGPlus`, `sLGMinus`:
  the spectral gap `ΔH₁`, problem parameter `α_T`, crossing times `s_dg`, `s_dl`, `s_lg`, and
  degree-bound interval endpoints `s_lg⁺`, `s_lg⁻`.

## Main results

- `Papers.arxiv_2304_12872.initialHamiltonian_mulVec_initialGroundState`,
  `rayleigh_initialHamiltonian_initialGroundState`,
  `rayleigh_targetHamiltonian_initialGroundState`,
  `rayleigh_initialHamiltonian_basisVec`,
  `exists_firstExcited_eigenstate`:
  exact matrix-level derivations of the first-order perturbative expansions in Sections 3.1–3.2.
- `Papers.arxiv_2304_12872.theorem_main_crossing`:
  the exact anti-crossing / no-anti-crossing characterization `λ₀(loc) > n · α_T` vs.
  `λ₀(loc) < n · α_T`, together with strict ordering `0 < s_dl < s_dg < s_lg < 1` in the AC regime
  and `s_lg < s_dg` in the NO-AC regime.
- `Papers.arxiv_2304_12872.corollary_degree_regimes` (Section 3 Corollary):
  the three practical degree-based regimes (`d_avg(loc) > n · α_T`, `d_max(loc) < n · α_T`, and
  the undefined regime) and the bracket `s_lg ∈ [s_lg⁺, s_lg⁻]`.
- `Papers.arxiv_2304_12872.witness_main_crossing_ac` and
  `witness_main_crossing_no_ac`:
  non-degenerate joint-hypothesis witnesses in the AC and NO-AC regimes.
-/

public section

namespace Papers.arxiv_2304_12872

open scoped BigOperators Matrix
open SimpleGraph

section CoreDefs

variable {ι : Type*}

/-- The standard transverse-field initial Hamiltonian `H₀ = -∑_i σ_x^(i)`, realized as the
negative adjacency matrix of the binary hypercube `Q_ι` on bitstrings `ι → Bool`. -/
noncomputable def initialHamiltonian (ι : Type*) : Matrix (ι → Bool) (ι → Bool) ℝ := by
  classical exact -((indexedHypercubeGraph ι).adjMatrix ℝ)

/-- The diagonal problem Hamiltonian `H₁ = diag(E_x)_{x ∈ {0, 1}^ι}` encoding a classical cost
function `E : (ι → Bool) → ℝ`. -/
noncomputable def targetHamiltonian (E : (ι → Bool) → ℝ) : Matrix (ι → Bool) (ι → Bool) ℝ := by
  classical exact Matrix.diagonal E

/-- The linear-schedule quantum annealing Hamiltonian `H(s) = (1 - s) H₀ + s H₁` for `s ∈ [0, 1]`.
-/
noncomputable def annealingHamiltonian (E : (ι → Bool) → ℝ) (s : ℝ) :
    Matrix (ι → Bool) (ι → Bool) ℝ :=
  (1 - s) • initialHamiltonian ι + s • targetHamiltonian E

/-- The canonical basis vector `|x⟩` in `ℝ^{{0, 1}^ι}`. -/
noncomputable def basisVec (x : ι → Bool) : (ι → Bool) → ℝ := by
  classical exact fun y ↦ if y = x then 1 else 0

/-- The first excited subspace `Loc = {y ∈ {0, 1}^ι | E y = E_fs}` at energy `E_fs`. -/
def locSet (E : (ι → Bool) → ℝ) (E_fs : ℝ) : Set (ι → Bool) :=
  {y | E y = E_fs}

/-- Membership characterization of `locSet`: `y ∈ locSet E E_fs ↔ E y = E_fs`. -/
theorem mem_locSet_iff (E : (ι → Bool) → ℝ) (E_fs : ℝ) (y : ι → Bool) :
    y ∈ locSet E E_fs ↔ E y = E_fs := by rfl

/-- The local-minima subgraph `G_loc`, defined as the subgraph of the hypercube `Q_ι = -H₀`
induced by `Loc = {y | E y = E_fs}`. -/
def locGraph (E : (ι → Bool) → ℝ) (E_fs : ℝ) : SimpleGraph (locSet E E_fs) :=
  (indexedHypercubeGraph ι).induce (locSet E E_fs)

/-- Adjacency characterization of `locGraph`: two first excited states are adjacent iff they are
adjacent in the hypercube `Q_ι`. -/
theorem locGraph_adj (E : (ι → Bool) → ℝ) (E_fs : ℝ) (a b : locSet E E_fs) :
    (locGraph E E_fs).Adj a b ↔ (indexedHypercubeGraph ι).Adj a.1 b.1 := by rfl

/-- Spectral hypothesis of Section 3: `H₁ = diag(E)` has a unique ground state
`x_gs` at energy `E x_gs`, and a degenerate first excited subspace at energy `E_fs > E x_gs`
containing at least two distinct bitstrings. -/
structure IsUniqueGroundAndFirstExcited (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) :
    Prop where
  /-- The first excited energy strictly exceeds the ground-state energy. -/
  ground_lt_first : E x_gs < E_fs
  /-- Every non-ground configuration has energy at least `E_fs`. -/
  first_le_of_ne : ∀ x : ι → Bool, x ≠ x_gs → E_fs ≤ E x
  /-- The first excited eigenspace is degenerate (at least two distinct bitstrings). -/
  degenerate : ∃ x y : ι → Bool, x ≠ y ∧ E x = E_fs ∧ E y = E_fs

/-- Non-emptiness of `Loc` under `IsUniqueGroundAndFirstExcited`. -/
theorem IsUniqueGroundAndFirstExcited.locSet_nonempty {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    (locSet E E_fs).Nonempty := by
  obtain ⟨x, _, _, hx, _⟩ := h.degenerate
  exact ⟨x, hx⟩

/-- The ground state does not belong to the first excited subspace `Loc`. -/
theorem IsUniqueGroundAndFirstExcited.ground_not_mem_locSet {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    x_gs ∉ locSet E E_fs :=
  ne_of_lt h.ground_lt_first

/-- Every non-ground configuration has strictly higher energy than the unique ground state. -/
theorem IsUniqueGroundAndFirstExcited.ground_lt_of_ne {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) {x : ι → Bool} (hx : x ≠ x_gs) :
    E x_gs < E x :=
  lt_of_lt_of_le h.ground_lt_first (h.first_le_of_ne x hx)

/-- Target-Hamiltonian gap `ΔH₁ = E_fs - E_gs`. -/
def deltaH1 (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) : ℝ :=
  E_fs - E x_gs

/-- Semantic expansion of `deltaH1`: `deltaH1 E x_gs E_fs = E_fs - E x_gs`. -/
theorem deltaH1_eq (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) :
    deltaH1 E x_gs E_fs = E_fs - E x_gs := by rfl

/-- Positivity of `ΔH₁` under `IsUniqueGroundAndFirstExcited`. -/
theorem IsUniqueGroundAndFirstExcited.deltaH1_pos {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    0 < deltaH1 E x_gs E_fs :=
  sub_pos.mpr h.ground_lt_first

/-- First-order perturbative global-minimum energy curve (Equation (2), Section 3.2):
`E_glob(s) = s E_gs`. -/
def eGlob (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (s : ℝ) : ℝ :=
  s * E x_gs

end CoreDefs

section FintypeOnly

/-- The uniform superposition `|ψ₀⟩ = 2^{-n/2} ∑_x |x⟩`, which is the ground state of `H₀`. -/
noncomputable def initialGroundState (ι : Type*) [Fintype ι] : (ι → Bool) → ℝ :=
  fun _ ↦ 1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι)

variable {ι : Type*} [Fintype ι]

/-- Coordinate evaluation of `initialGroundState`. -/
theorem initialGroundState_apply (x : ι → Bool) :
    initialGroundState ι x = 1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι) := by rfl

/-- Coordinate evaluation of the canonical basis vector `|x⟩`. -/
theorem basisVec_apply (x y : ι → Bool) :
    basisVec x y = if y = x then 1 else 0 := by
  classical
  unfold basisVec
  by_cases h : y = x <;> simp [h]

/-- The mean energy `⟨H₁⟩₀ = 2^{-n} ∑_x E_x` of the target Hamiltonian `H₁` in the uniform
superposition `|ψ₀⟩`. -/
noncomputable def meanEnergy (E : (ι → Bool) → ℝ) : ℝ := by
  classical exact (∑ x : ι → Bool, E x) / ((2 : ℝ) ^ Fintype.card ι)

/-- The largest adjacency eigenvalue `λ₀(loc)` of `G_loc`, coinciding with its adjacency spectral
radius. -/
noncomputable def lambdaLoc (E : (ι → Bool) → ℝ) (E_fs : ℝ) : ℝ := by
  classical exact (locGraph E E_fs).adjSpectralRadius

/-- The maximum degree `d_max(loc)` of the induced subgraph `G_loc`. -/
noncomputable def locMaxDegree (E : (ι → Bool) → ℝ) (E_fs : ℝ) : ℕ := by
  classical exact (locGraph E E_fs).maxDegree

/-- The average degree `d_avg(loc) = (∑ v, deg_{G_loc}(v)) / |V(G_loc)|` of the induced subgraph
`G_loc`. -/
noncomputable def locAvgDegree (E : (ι → Bool) → ℝ) (E_fs : ℝ) : ℝ := by
  classical
  exact (∑ v : locSet E E_fs, ((locGraph E E_fs).degree v : ℝ)) /
    (Fintype.card (locSet E E_fs) : ℝ)

/-- Every vertex of `indexedHypercubeGraph ι` has degree `Fintype.card ι`. -/
theorem degree_indexedHypercubeGraph (x : ι → Bool)
    [inst : Fintype ((indexedHypercubeGraph ι).neighborSet x)] :
    (indexedHypercubeGraph ι).degree x = Fintype.card ι := by
  classical
  have h := degree_hammingGraph (ι := ι) (α := Bool) x
  rw [Fintype.card_bool] at h
  have hcongr : (indexedHypercubeGraph ι).degree x = (hammingGraph ι Bool).degree x := by
    rw [← card_neighborFinset_eq_degree, ← card_neighborFinset_eq_degree]
    congr 1; ext y
    rw [mem_neighborFinset, mem_neighborFinset, indexedHypercubeGraph_eq_hammingGraph]
  rw [hcongr, h]
  simp

/-- Under `IsUniqueGroundAndFirstExcited`, the system has at least `2` qubits (`2 ≤ |ι|`), since
there are at least `3` distinct bitstrings (`x_gs` and two in `Loc`). -/
theorem IsUniqueGroundAndFirstExcited.two_le_card {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    2 ≤ Fintype.card ι := by
  classical
  obtain ⟨x, y, hxy, hx, hy⟩ := h.degenerate
  have hxg : x ≠ x_gs := fun hEq ↦ (ne_of_lt h.ground_lt_first) (hEq ▸ hx)
  have hyg : y ≠ x_gs := fun hEq ↦ (ne_of_lt h.ground_lt_first) (hEq ▸ hy)
  have h3 : 3 ≤ Fintype.card (ι → Bool) := by
    have hsub : ({x_gs, x, y} : Finset (ι → Bool)) ⊆ Finset.univ := Finset.subset_univ _
    have hcard : ({x_gs, x, y} : Finset (ι → Bool)).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hxy]
      · simp [hxg.symm, hyg.symm]
    simpa [hcard] using Finset.card_le_card hsub
  rw [Fintype.card_fun, Fintype.card_bool] at h3
  by_contra hlt
  push Not at hlt
  have hle : 2 ^ Fintype.card ι ≤ 2 := by
    interval_cases Fintype.card ι <;> norm_num
  omega

/-- Under `IsUniqueGroundAndFirstExcited`, the mean energy strictly exceeds the ground-state energy:
`E x_gs < ⟨H₁⟩₀`. -/
theorem IsUniqueGroundAndFirstExcited.ground_lt_meanEnergy {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    E x_gs < meanEnergy E := by
  classical
  obtain ⟨x₁, _, _, hx₁, _⟩ := h.degenerate
  have hx₁_ne : x₁ ≠ x_gs := fun hEq ↦ (ne_of_lt h.ground_lt_first) (hEq ▸ hx₁)
  have hpos : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [meanEnergy, lt_div_iff₀ hpos]
  have hcard : ((2 : ℝ) ^ Fintype.card ι) = ∑ _x : ι → Bool, (1 : ℝ) := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_bool, nsmul_eq_mul,
      mul_one, Nat.cast_pow, Nat.cast_ofNat]
  rw [hcard, Finset.mul_sum]
  simp only [mul_one]
  refine Finset.sum_lt_sum (fun x _ ↦ ?_) ⟨x₁, Finset.mem_univ x₁, h.ground_lt_of_ne hx₁_ne⟩
  by_cases hx : x = x_gs
  · subst hx; exact le_rfl
  · exact (h.ground_lt_of_ne hx).le

/-- Bridge lemma: `meanEnergy E` equals `(∑ x, E x) / 2 ^ |ι|` for any `[DecidableEq ι]`. -/
theorem meanEnergy_eq_sum_div [DecidableEq ι] (E : (ι → Bool) → ℝ) :
    meanEnergy E = (∑ x : ι → Bool, E x) / ((2 : ℝ) ^ Fintype.card ι) := by
  classical
  unfold meanEnergy
  congr!

/-- Bridge lemma: `lambdaLoc` agrees with `SimpleGraph.adjSpectralRadius` for any `[Fintype]` and
`[DecidableRel]` instances on `locSet E E_fs`. -/
theorem lambdaLoc_eq_adjSpectralRadius (E : (ι → Bool) → ℝ) (E_fs : ℝ)
    [Fintype (locSet E E_fs)] [DecidableRel (locGraph E E_fs).Adj] :
    lambdaLoc E E_fs = (locGraph E E_fs).adjSpectralRadius := by
  classical
  unfold lambdaLoc
  have hf : (inferInstance : Fintype (locSet E E_fs)) =
      @Subtype.fintype (ι → Bool) (fun y ↦ y ∈ locSet E E_fs)
        (Classical.decPred _) inferInstance := Subsingleton.elim _ _
  subst hf
  exact adjSpectralRadius_congr _ _

/-- Bridge lemma: `locMaxDegree` agrees with `SimpleGraph.maxDegree` for any `[Fintype]` and
`[DecidableRel]` instances on `locSet E E_fs`. -/
theorem locMaxDegree_eq_maxDegree (E : (ι → Bool) → ℝ) (E_fs : ℝ)
    [Fintype (locSet E E_fs)] [DecidableRel (locGraph E E_fs).Adj] :
    locMaxDegree E E_fs = (locGraph E E_fs).maxDegree := by
  classical
  unfold locMaxDegree
  congr!

/-- Bridge lemma: `locAvgDegree` equals `(∑ v, deg_{G_loc}(v)) / |V(G_loc)|` for any `[Fintype]`
and `[DecidableRel]` instances on `locSet E E_fs`. -/
theorem locAvgDegree_eq_sum_degree_div (E : (ι → Bool) → ℝ) (E_fs : ℝ)
    [Fintype (locSet E E_fs)] [DecidableRel (locGraph E E_fs).Adj] :
    locAvgDegree E E_fs =
      (∑ v : locSet E E_fs, ((locGraph E E_fs).degree v : ℝ)) /
        (Fintype.card (locSet E E_fs) : ℝ) := by
  classical
  unfold locAvgDegree
  congr!

/-- Twice-edge-count formula for `locAvgDegree`:
`d_avg(loc) = 2 * |E(G_loc)| / |V(G_loc)|`. -/
theorem locAvgDegree_eq_two_mul_card_edges_div (E : (ι → Bool) → ℝ) (E_fs : ℝ)
    [Fintype (locSet E E_fs)] [DecidableRel (locGraph E E_fs).Adj] :
    locAvgDegree E E_fs =
      2 * ((locGraph E E_fs).edgeFinset.card : ℝ) / (Fintype.card (locSet E E_fs) : ℝ) := by
  rw [locAvgDegree_eq_sum_degree_div, ← Nat.cast_sum, sum_degrees_eq_twice_card_edges,
    Nat.cast_mul, Nat.cast_ofNat]

/-- Non-negativity of `lambdaLoc`: `0 ≤ λ₀(loc)`. -/
theorem lambdaLoc_nonneg (E : (ι → Bool) → ℝ) (E_fs : ℝ) : 0 ≤ lambdaLoc E E_fs := by
  classical
  rw [lambdaLoc_eq_adjSpectralRadius]
  exact adjSpectralRadius_nonneg _

/-- Degree bounds on `λ₀(loc)` (Section 3, citing graph spectral theory): for nonempty `Loc`,
`d_avg(loc) ≤ λ₀(loc) ≤ d_max(loc)`. -/
theorem locAvgDegree_le_lambdaLoc_le_locMaxDegree {E : (ι → Bool) → ℝ} {E_fs : ℝ}
    (hne : (locSet E E_fs).Nonempty) :
    locAvgDegree E E_fs ≤ lambdaLoc E E_fs ∧ lambdaLoc E E_fs ≤ (locMaxDegree E E_fs : ℝ) := by
  classical
  have : Nonempty (locSet E E_fs) := hne.to_subtype
  rw [locAvgDegree_eq_sum_degree_div, lambdaLoc_eq_adjSpectralRadius, locMaxDegree_eq_maxDegree]
  exact ⟨avgDegree_le_adjSpectralRadius (locGraph E E_fs),
    adjSpectralRadius_le_maxDegree (locGraph E E_fs)⟩

/-- Strict hypercube spectral bound: when `Loc` is nonempty and omits the ground state `x_gs`,
`G_loc` is a proper induced subgraph of the connected `n`-regular hypercube `Q_ι`, so
`λ₀(loc) < |ι|`. -/
theorem lambdaLoc_lt_card {E : (ι → Bool) → ℝ} {x_gs : ι → Bool} {E_fs : ℝ}
    (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    lambdaLoc E E_fs < (Fintype.card ι : ℝ) := by
  classical
  have hne : Nonempty (locSet E E_fs) := h.locSet_nonempty.to_subtype
  rw [lambdaLoc_eq_adjSpectralRadius]
  have hconn : (indexedHypercubeGraph ι).Connected := connected_hammingGraph
  let H : (indexedHypercubeGraph ι).Subgraph :=
    (⊤ : (indexedHypercubeGraph ι).Subgraph).induce (locSet E E_fs)
  have : Nonempty H.verts := hne
  have hH_ne_top : H ≠ ⊤ := by
    intro htop
    have hmem : x_gs ∈ H.verts := by rw [htop]; trivial
    exact h.ground_not_mem_locSet hmem
  have hlt : H.coe.adjSpectralRadius < (indexedHypercubeGraph ι).adjSpectralRadius :=
    hconn.adjSpectralRadius_coe_lt_of_ne_top hH_ne_top
  have hiso : locGraph E E_fs ≃g H.coe :=
    { toEquiv := Equiv.refl _
      map_rel_iff' := by
        intro a b
        change H.Adj a.1 b.1 ↔ (indexedHypercubeGraph ι).Adj a.1 b.1
        simp only [H, Subgraph.induce_adj, Subgraph.top_adj, a.2, b.2, true_and] }
  have hreg : (indexedHypercubeGraph ι).IsRegularOfDegree (Fintype.card ι) :=
    fun x ↦ degree_indexedHypercubeGraph x
  have hspecQ : (indexedHypercubeGraph ι).adjSpectralRadius = (Fintype.card ι : ℝ) :=
    adjSpectralRadius_eq_of_isRegularOfDegree hreg
  rw [hiso.adjSpectralRadius_eq, ← hspecQ]
  exact hlt

end FintypeOnly

section FirstOrderExpansions

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Coordinate action of the transverse-field Hamiltonian `H₀ = -∑_i σ_x^(i)`:
`(H₀ v)(x) = -∑_i v(x[i ↦ ¬x_i])`. -/
theorem initialHamiltonian_mulVec_apply (v : (ι → Bool) → ℝ) (x : ι → Bool) :
    (initialHamiltonian ι *ᵥ v) x = - ∑ i : ι, v (Function.update x i (!x i)) := by
  classical
  unfold initialHamiltonian
  rw [Matrix.neg_mulVec, Pi.neg_apply, adjMatrix_mulVec_apply, neg_inj]
  symm
  refine Finset.sum_bij (fun i _ ↦ Function.update x i (!x i)) ?_ ?_ ?_ (fun _ _ ↦ rfl)
  · intro i _
    exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
      (indexedHypercubeGraph_adj_iff_exists_update_not.mpr ⟨i, rfl⟩)
  · intro i _ j _ heq
    by_contra hne
    have hc := congrFun heq i
    rw [Function.update_self, Function.update_of_ne hne] at hc
    exact Bool.not_ne_self _ hc
  · intro y hy
    obtain ⟨i, hi⟩ := indexedHypercubeGraph_adj_iff_exists_update_not.mp
      ((SimpleGraph.mem_neighborFinset _ _ _).mp hy)
    exact ⟨i, Finset.mem_univ i, hi.symm⟩

/-- Coordinate action of the diagonal problem Hamiltonian `H₁ = diag(E)`:
`(H₁ v)(x) = E x * v x`. -/
theorem targetHamiltonian_mulVec_apply (E : (ι → Bool) → ℝ) (v : (ι → Bool) → ℝ) (x : ι → Bool) :
    (targetHamiltonian E *ᵥ v) x = E x * v x := by
  classical
  unfold targetHamiltonian
  simp [Matrix.mulVec_diagonal]

/-- The uniform superposition `|ψ₀⟩` is a unit vector: `⟨ψ₀ | ψ₀⟩ = 1`. -/
theorem dotProduct_initialGroundState_self :
    initialGroundState ι ⬝ᵥ initialGroundState ι = 1 := by
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  simp only [dotProduct, initialGroundState, one_div, ← mul_inv,
    Real.mul_self_sqrt hpow.le, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
    Fintype.card_bool, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
  exact mul_inv_cancel₀ hpow.ne'

/-- Eigenvalue equation for the initial ground state (Section 3.1): `H₀ |ψ₀⟩ = -n |ψ₀⟩`. -/
theorem initialHamiltonian_mulVec_initialGroundState :
    initialHamiltonian ι *ᵥ initialGroundState ι =
      (-(Fintype.card ι : ℝ)) • initialGroundState ι := by
  classical
  ext x
  unfold initialHamiltonian
  simp only [Matrix.neg_mulVec, Pi.neg_apply, Pi.smul_apply, smul_eq_mul, neg_mul, neg_inj]
  rw [adjMatrix_mulVec_apply]
  simp only [initialGroundState, Finset.sum_const, card_neighborFinset_eq_degree,
    degree_indexedHypercubeGraph, nsmul_eq_mul]

/-- Zeroth-order energy of the initial state (Section 3.1): `⟨ψ₀ | H₀ | ψ₀⟩ = -n`. -/
theorem rayleigh_initialHamiltonian_initialGroundState :
    initialGroundState ι ⬝ᵥ (initialHamiltonian ι *ᵥ initialGroundState ι) =
      -(Fintype.card ι : ℝ) := by
  rw [initialHamiltonian_mulVec_initialGroundState, dotProduct_smul,
    dotProduct_initialGroundState_self, smul_eq_mul, mul_one]

/-- First-order perturbative shift of the initial state (Section 3.1):
`⟨ψ₀ | H₁ | ψ₀⟩ = ⟨H₁⟩₀`. -/
theorem rayleigh_targetHamiltonian_initialGroundState (E : (ι → Bool) → ℝ) :
    initialGroundState ι ⬝ᵥ (targetHamiltonian E *ᵥ initialGroundState ι) = meanEnergy E := by
  classical
  have hpow : (0 : ℝ) < (2 : ℝ) ^ Fintype.card ι := by positivity
  rw [meanEnergy_eq_sum_div]
  unfold targetHamiltonian
  simp only [dotProduct, Matrix.mulVec_diagonal, initialGroundState]
  calc
    ∑ x : ι → Bool, (1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι)) *
        (E x * (1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι)))
      = ∑ x : ι → Bool, E x * ((1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι)) *
          (1 / Real.sqrt ((2 : ℝ) ^ Fintype.card ι))) := by
        refine Finset.sum_congr rfl fun x _ ↦ by ring
    _ = (∑ x : ι → Bool, E x) * ((2 : ℝ) ^ Fintype.card ι)⁻¹ := by
        rw [← Finset.sum_mul, one_div_mul_one_div, Real.mul_self_sqrt hpow.le, one_div]
    _ = (∑ x : ι → Bool, E x) / ((2 : ℝ) ^ Fintype.card ι) := by rw [div_eq_mul_inv]

/-- Any canonical basis vector `|x⟩` is an eigenvector of `H₁` with eigenvalue `E x`. -/
theorem targetHamiltonian_mulVec_basisVec (E : (ι → Bool) → ℝ) (x : ι → Bool) :
    targetHamiltonian E *ᵥ basisVec x = E x • basisVec x := by
  classical
  ext y
  unfold targetHamiltonian basisVec
  by_cases hy : y = x
  · subst hy; simp [Matrix.mulVec_diagonal]
  · simp [Matrix.mulVec_diagonal, hy]

/-- Zeroth-order energy of any computational basis state `|x⟩`: `⟨x | H₁ | x⟩ = E x`. -/
theorem rayleigh_targetHamiltonian_basisVec (E : (ι → Bool) → ℝ) (x : ι → Bool) :
    basisVec x ⬝ᵥ (targetHamiltonian E *ᵥ basisVec x) = E x := by
  classical
  unfold targetHamiltonian basisVec
  simp [dotProduct, Matrix.mulVec_diagonal]

/-- First-order perturbative shift of any computational basis state `|x⟩` vanishes (Section 3.2):
`⟨x | H₀ | x⟩ = 0` since the hypercube is loopless. -/
theorem rayleigh_initialHamiltonian_basisVec (x : ι → Bool) :
    basisVec x ⬝ᵥ (initialHamiltonian ι *ᵥ basisVec x) = 0 := by
  classical
  unfold initialHamiltonian basisVec
  rw [Matrix.neg_mulVec, dotProduct_neg, neg_eq_zero]
  simp only [dotProduct, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
    ↓reduceIte, Matrix.mulVec]
  refine Finset.sum_eq_zero fun y _ ↦ ?_
  by_cases hy : y = x
  · subst hy; simp
  · simp [hy]

/-- Degenerate first-order perturbation lifting in the first excited subspace (Section 3.2):
there exists a unit vector `|FS, 0⟩` supported on `Loc` satisfying `H₁ |FS, 0⟩ = E_fs |FS, 0⟩`
and `⟨FS, 0 | H₀ | FS, 0⟩ = -λ₀(loc)`. -/
theorem exists_firstExcited_eigenstate {E : (ι → Bool) → ℝ} {E_fs : ℝ}
    (hne : (locSet E E_fs).Nonempty) :
    ∃ ψ : (ι → Bool) → ℝ,
      (∀ x, x ∉ locSet E E_fs → ψ x = 0) ∧
      ψ ⬝ᵥ ψ = 1 ∧
      targetHamiltonian E *ᵥ ψ = E_fs • ψ ∧
      ψ ⬝ᵥ (initialHamiltonian ι *ᵥ ψ) = -lambdaLoc E E_fs := by
  classical
  have : Nonempty (locSet E E_fs) := hne.to_subtype
  obtain ⟨v, _, hv1, heig⟩ := (locGraph E E_fs).exists_unit_nonneg_eigenvector_adjSpectralRadius
  let ψ : (ι → Bool) → ℝ := fun x ↦ if hx : x ∈ locSet E E_fs then v ⟨x, hx⟩ else 0
  let S : Finset (ι → Bool) := Finset.univ.filter (fun x ↦ x ∈ locSet E E_fs)
  have hS_iff : ∀ x : ι → Bool, x ∈ S ↔ x ∈ locSet E E_fs := fun x ↦ by simp [S]
  refine ⟨ψ, ?_, ?_, ?_, ?_⟩
  · intro x hx
    simp [ψ, hx]
  · calc
      ψ ⬝ᵥ ψ = ∑ x ∈ S, ψ x * ψ x := by
        rw [dotProduct, ← Finset.sum_filter_add_sum_filter_not Finset.univ
          (fun x ↦ x ∈ locSet E E_fs)]
        have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ locSet E E_fs), ψ x * ψ x = 0 :=
          Finset.sum_eq_zero fun x hx ↦ by
            simp only [Finset.mem_filter] at hx
            simp [ψ, hx.2]
        rw [hzero, add_zero]
      _ = v ⬝ᵥ v := by
        rw [dotProduct, Finset.sum_subtype S hS_iff (fun x ↦ ψ x * ψ x)]
        refine Finset.sum_congr rfl fun a _ ↦ ?_
        simp [ψ, a.2]
      _ = 1 := hv1
  · ext x
    unfold targetHamiltonian
    simp only [Matrix.mulVec_diagonal, Pi.smul_apply, smul_eq_mul]
    by_cases hx : x ∈ locSet E E_fs
    · have hEx : E x = E_fs := hx
      simp [ψ, hx, hEx]
    · simp [ψ, hx]
  · rw [lambdaLoc_eq_adjSpectralRadius]
    have hdot :
        ψ ⬝ᵥ (initialHamiltonian ι *ᵥ ψ) = -(v ⬝ᵥ ((locGraph E E_fs).adjMatrix ℝ *ᵥ v)) := by
      unfold initialHamiltonian
      rw [Matrix.neg_mulVec, dotProduct_neg, neg_inj]
      rw [dotProduct, dotProduct]
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun x ↦ x ∈ locSet E E_fs)]
      have hzero : ∑ x ∈ Finset.univ.filter (fun x ↦ x ∉ locSet E E_fs),
          ψ x * ((indexedHypercubeGraph ι).adjMatrix ℝ *ᵥ ψ) x = 0 :=
        Finset.sum_eq_zero fun x hx ↦ by
          simp only [Finset.mem_filter] at hx
          simp [ψ, hx.2]
      rw [hzero, add_zero]
      rw [Finset.sum_subtype S hS_iff]
      refine Finset.sum_congr rfl fun a _ ↦ ?_
      have hrow : ((indexedHypercubeGraph ι).adjMatrix ℝ *ᵥ ψ) a.1 =
          ((locGraph E E_fs).adjMatrix ℝ *ᵥ v) a := by
        rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct]
        rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun y ↦ y ∈ locSet E E_fs)]
        have hz : ∑ y ∈ Finset.univ.filter (fun y ↦ y ∉ locSet E E_fs),
            (indexedHypercubeGraph ι).adjMatrix ℝ a.1 y * ψ y = 0 :=
          Finset.sum_eq_zero fun y hy ↦ by
            simp only [Finset.mem_filter] at hy
            simp [ψ, hy.2]
        rw [hz, add_zero]
        rw [Finset.sum_subtype S hS_iff]
        refine Finset.sum_congr rfl fun b _ ↦ ?_
        simp only [ψ, b.2, ↓reduceDIte]
        congr 1
      simp [ψ, a.2, hrow]
    rw [hdot, heig, dotProduct_smul, hv1, smul_eq_mul, mul_one]

/-- First-order perturbative delocalized energy curve (Equation (1), Section 3.1):
`E_deloc(s) = -(1 - s) n + s ⟨H₁⟩₀`. -/
noncomputable def eDeloc (E : (ι → Bool) → ℝ) (s : ℝ) : ℝ :=
  -(1 - s) * (Fintype.card ι : ℝ) + s * meanEnergy E

/-- First-order perturbative local-minima energy curve (Equation (3), Section 3.2):
`E_loc(s) = s E_fs - (1 - s) λ₀(loc)`. -/
noncomputable def eLoc (E : (ι → Bool) → ℝ) (E_fs : ℝ) (s : ℝ) : ℝ :=
  s * E_fs - (1 - s) * lambdaLoc E E_fs

/-- Lower envelope `E_loc⁻(s) = s E_fs - (1 - s) d_max(loc)` (Equation (4)). -/
noncomputable def eLocLower (E : (ι → Bool) → ℝ) (E_fs : ℝ) (s : ℝ) : ℝ :=
  s * E_fs - (1 - s) * (locMaxDegree E E_fs : ℝ)

/-- Upper envelope `E_loc⁺(s) = s E_fs - (1 - s) d_avg(loc)` (Equation (5)). -/
noncomputable def eLocUpper (E : (ι → Bool) → ℝ) (E_fs : ℝ) (s : ℝ) : ℝ :=
  s * E_fs - (1 - s) * locAvgDegree E E_fs

/-- Matrix Rayleigh identity for `eDeloc`: `⟨ψ₀ | H(s) | ψ₀⟩ = E_deloc(s)`. -/
theorem rayleigh_annealingHamiltonian_initialGroundState (E : (ι → Bool) → ℝ) (s : ℝ) :
    initialGroundState ι ⬝ᵥ (annealingHamiltonian E s *ᵥ initialGroundState ι) = eDeloc E s := by
  unfold annealingHamiltonian
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul,
    rayleigh_initialHamiltonian_initialGroundState, rayleigh_targetHamiltonian_initialGroundState]
  simp only [smul_eq_mul, eDeloc]
  ring

/-- Matrix Rayleigh identity for `eGlob`: `⟨GS | H(s) | GS⟩ = E_glob(s)`. -/
theorem rayleigh_annealingHamiltonian_basisVec (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (s : ℝ) :
    basisVec x_gs ⬝ᵥ (annealingHamiltonian E s *ᵥ basisVec x_gs) = eGlob E x_gs s := by
  unfold annealingHamiltonian
  rw [Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
    dotProduct_add, dotProduct_smul, dotProduct_smul,
    rayleigh_initialHamiltonian_basisVec, rayleigh_targetHamiltonian_basisVec]
  simp [eGlob]

omit [DecidableEq ι] in
/-- Envelope inequalities (Equations (4)–(5)): for nonempty `Loc` and `s ≤ 1`,
`E_loc⁻(s) ≤ E_loc(s) ≤ E_loc⁺(s)`. -/
theorem eLocLower_le_eLoc_le_eLocUpper {E : (ι → Bool) → ℝ} {E_fs : ℝ}
    (hne : (locSet E E_fs).Nonempty) {s : ℝ} (hs : s ≤ 1) :
    eLocLower E E_fs s ≤ eLoc E E_fs s ∧ eLoc E E_fs s ≤ eLocUpper E E_fs s := by
  have ⟨havg, hmax⟩ := locAvgDegree_le_lambdaLoc_le_locMaxDegree hne
  have h1s : 0 ≤ 1 - s := sub_nonneg.mpr hs
  constructor <;> simp only [eLocLower, eLoc, eLocUpper] <;> nlinarith

end FirstOrderExpansions

section CrossingTheorem

variable {ι : Type*} [Fintype ι]

/-- Target-Hamiltonian parameter `α_T = ΔH₁ / (⟨H₁⟩₀ - E_gs)` (Theorem 3.1). -/
noncomputable def alphaT (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) : ℝ :=
  deltaH1 E x_gs E_fs / (meanEnergy E - E x_gs)

/-- Semantic expansion of `alphaT`: `alphaT E x_gs E_fs = (E_fs - E x_gs) / (⟨H₁⟩₀ - E x_gs)`. -/
theorem alphaT_eq (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) :
    alphaT E x_gs E_fs = (E_fs - E x_gs) / (meanEnergy E - E x_gs) := by rfl

/-- Crossing instant `s_dg = n / (n + ⟨H₁⟩₀ - E_gs)` where `E_deloc` meets `E_glob`. -/
noncomputable def sDG (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) : ℝ :=
  (Fintype.card ι : ℝ) / ((Fintype.card ι : ℝ) + meanEnergy E - E x_gs)

/-- Crossing instant `s_dl = (n - λ₀) / (n - λ₀ + ⟨H₁⟩₀ - E_fs)` where `E_deloc` meets `E_loc`. -/
noncomputable def sDL (E : (ι → Bool) → ℝ) (E_fs : ℝ) : ℝ :=
  ((Fintype.card ι : ℝ) - lambdaLoc E E_fs) /
    ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs)

/-- Crossing instant `s_lg = λ₀ / (ΔH₁ + λ₀)` where `E_loc` meets `E_glob` (Theorem 3.1). -/
noncomputable def sLG (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) : ℝ :=
  lambdaLoc E E_fs / (deltaH1 E x_gs E_fs + lambdaLoc E E_fs)

/-- Lower endpoint `s_lg⁺ = d_avg(loc) / (ΔH₁ + d_avg(loc))` of the Corollary AC interval. -/
noncomputable def sLGPlus (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) : ℝ :=
  locAvgDegree E E_fs / (deltaH1 E x_gs E_fs + locAvgDegree E E_fs)

/-- Upper endpoint `s_lg⁻ = d_max(loc) / (ΔH₁ + d_max(loc))` of the Corollary AC interval. -/
noncomputable def sLGMinus (E : (ι → Bool) → ℝ) (x_gs : ι → Bool) (E_fs : ℝ) : ℝ :=
  (locMaxDegree E E_fs : ℝ) / (deltaH1 E x_gs E_fs + (locMaxDegree E E_fs : ℝ))

/-- Positivity of `α_T` under `IsUniqueGroundAndFirstExcited`. -/
theorem IsUniqueGroundAndFirstExcited.alphaT_pos {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    0 < alphaT E x_gs E_fs :=
  div_pos h.deltaH1_pos (sub_pos.mpr h.ground_lt_meanEnergy)

/-- `s_dg` lies strictly inside `(0, 1)` under `IsUniqueGroundAndFirstExcited`. -/
theorem IsUniqueGroundAndFirstExcited.sDG_mem_Ioo {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    0 < sDG E x_gs ∧ sDG E x_gs < 1 := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := by
    have := h.two_le_card; positivity
  have hm : 0 < meanEnergy E - E x_gs := sub_pos.mpr h.ground_lt_meanEnergy
  have hden : 0 < (Fintype.card ι : ℝ) + meanEnergy E - E x_gs := by linarith
  refine ⟨div_pos hn hden, ?_⟩
  rw [sDG, div_lt_one hden]
  linarith

/-- Crossing equation for `s_dg`: `E_deloc(s_dg) = E_glob(s_dg)`. -/
theorem IsUniqueGroundAndFirstExcited.eDeloc_sDG_eq_eGlob {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    eDeloc E (sDG E x_gs) = eGlob E x_gs (sDG E x_gs) := by
  have hn : (0 : ℝ) < (Fintype.card ι : ℝ) := by have := h.two_le_card; positivity
  have hm : 0 < meanEnergy E - E x_gs := sub_pos.mpr h.ground_lt_meanEnergy
  have hden : (Fintype.card ι : ℝ) + meanEnergy E - E x_gs ≠ 0 := by linarith
  simp only [eDeloc, eGlob, sDG]
  field_simp [hden]
  ring

/-- Crossing equation for `s_lg`: `E_loc(s_lg) = E_glob(s_lg)`. -/
theorem IsUniqueGroundAndFirstExcited.eLoc_sLG_eq_eGlob {E : (ι → Bool) → ℝ} {x_gs : ι → Bool}
    {E_fs : ℝ} (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    eLoc E E_fs (sLG E x_gs E_fs) = eGlob E x_gs (sLG E x_gs E_fs) := by
  have hΔ : 0 < deltaH1 E x_gs E_fs := h.deltaH1_pos
  have hlam : 0 ≤ lambdaLoc E E_fs := lambdaLoc_nonneg E E_fs
  have hden : deltaH1 E x_gs E_fs + lambdaLoc E E_fs ≠ 0 := by linarith
  simp only [eLoc, eGlob, sLG, deltaH1] at hden ⊢
  field_simp [hden]
  ring

/-- Alternate form of `s_lg` (Theorem 3.1): when `λ₀(loc) > 0`,
`s_lg = 1 / (1 + ΔH₁ / λ₀(loc))`. -/
theorem sLG_eq_inv_one_add_div {E : (ι → Bool) → ℝ} {x_gs : ι → Bool} {E_fs : ℝ}
    (hΔ : 0 < deltaH1 E x_gs E_fs) (hlam : 0 < lambdaLoc E E_fs) :
    sLG E x_gs E_fs = 1 / (1 + deltaH1 E x_gs E_fs / lambdaLoc E E_fs) := by
  have hden : deltaH1 E x_gs E_fs + lambdaLoc E E_fs ≠ 0 := by linarith
  simp only [sLG]
  field_simp [hlam.ne', hden]
  ring

/-- Crossing equation for `s_dl`: whenever `n - λ₀ + ⟨H₁⟩₀ - E_fs ≠ 0`,
`E_deloc(s_dl) = E_loc(s_dl)`. -/
theorem eDeloc_sDL_eq_eLoc {E : (ι → Bool) → ℝ} {E_fs : ℝ}
    (hden : (Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs ≠ 0) :
    eDeloc E (sDL E E_fs) = eLoc E E_fs (sDL E E_fs) := by
  simp only [eDeloc, eLoc, sDL]
  field_simp [hden]
  ring

/-- **Theorem 3.1 — Perturbative Anti-Crossing Criterion**:
Under `IsUniqueGroundAndFirstExcited`:
1. **(AC regime)** `λ₀(loc) > n · α_T` is equivalent to `s_dg < s_lg`, equivalent to
   `E_loc(s_dg) < E_glob(s_dg)`, and equivalent to `E_deloc` crossing `E_loc` strictly before
   `s_dg` (i.e. `∃ s ∈ (0, s_dg), E_deloc(s) = E_loc(s)`). Moreover, in this regime `E_fs < ⟨H₁⟩₀`
   holds automatically, `0 < s_dl < s_dg < s_lg < 1`, `E_deloc(s_dl) = E_loc(s_dl)`, and
   `E_loc(s_lg) = E_glob(s_lg)`.
2. **(NO-AC regime)** `λ₀(loc) < n · α_T` is equivalent to `s_lg < s_dg`, equivalent to
   `E_glob(s_dg) < E_loc(s_dg)`, and implies `∀ s ∈ [0, s_dg], E_deloc(s) < E_loc(s)` (so
   `E_deloc` reaches `E_glob` strictly before any crossing with `E_loc`; and whenever
   `0 < n - λ₀ + ⟨H₁⟩₀ - E_fs`, `s_dg < s_dl`). -/
theorem theorem_main_crossing {E : (ι → Bool) → ℝ} {x_gs : ι → Bool} {E_fs : ℝ}
    (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    ((lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        sDG E x_gs < sLG E x_gs E_fs) ∧
      (lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        eLoc E E_fs (sDG E x_gs) < eGlob E x_gs (sDG E x_gs)) ∧
      (lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        ∃ s ∈ Set.Ioo 0 (sDG E x_gs), eDeloc E s = eLoc E E_fs s) ∧
      (lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs →
        E_fs < meanEnergy E ∧
        0 < sDL E E_fs ∧ sDL E E_fs < sDG E x_gs ∧ sDG E x_gs < sLG E x_gs E_fs ∧
        sLG E x_gs E_fs < 1 ∧
        eDeloc E (sDL E E_fs) = eLoc E E_fs (sDL E E_fs) ∧
        eLoc E E_fs (sLG E x_gs E_fs) = eGlob E x_gs (sLG E x_gs E_fs))) ∧
    ((lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        sLG E x_gs E_fs < sDG E x_gs) ∧
      (lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        eGlob E x_gs (sDG E x_gs) < eLoc E E_fs (sDG E x_gs)) ∧
      (lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs →
        ∀ s ∈ Set.Icc 0 (sDG E x_gs), eDeloc E s < eLoc E E_fs s) ∧
      (lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs →
        0 < (Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs →
        sDG E x_gs < sDL E E_fs)) := by
  have hn_pos : (0 : ℝ) < (Fintype.card ι : ℝ) := by have := h.two_le_card; positivity
  have hm_pos : 0 < meanEnergy E - E x_gs := sub_pos.mpr h.ground_lt_meanEnergy
  have hΔ_pos : 0 < deltaH1 E x_gs E_fs := h.deltaH1_pos
  have hlam_nn : 0 ≤ lambdaLoc E E_fs := lambdaLoc_nonneg E E_fs
  have hlam_lt_n : lambdaLoc E E_fs < (Fintype.card ι : ℝ) := lambdaLoc_lt_card h
  have hDg_pos : 0 < (Fintype.card ι : ℝ) + meanEnergy E - E x_gs := by linarith
  have hDlg_pos : 0 < deltaH1 E x_gs E_fs + lambdaLoc E E_fs := by linarith
  have hsDG_pos : 0 < sDG E x_gs := h.sDG_mem_Ioo.1
  have hcrit_mul :
      lambdaLoc E E_fs * (meanEnergy E - E x_gs) - (Fintype.card ι : ℝ) * deltaH1 E x_gs E_fs =
        (meanEnergy E - E x_gs) *
          (lambdaLoc E E_fs - (Fintype.card ι : ℝ) * alphaT E x_gs E_fs) := by
    simp only [alphaT]
    field_simp [hm_pos.ne']
  have hsLG_sub_sDG :
      sLG E x_gs E_fs - sDG E x_gs =
        (meanEnergy E - E x_gs) * (lambdaLoc E E_fs - (Fintype.card ι : ℝ) * alphaT E x_gs E_fs) /
          ((deltaH1 E x_gs E_fs + lambdaLoc E E_fs) *
            ((Fintype.card ι : ℝ) + meanEnergy E - E x_gs)) := by
    rw [← hcrit_mul]
    simp only [sLG, sDG]
    field_simp [hDlg_pos.ne', hDg_pos.ne']
    ring
  have heLoc_sub_eGlob :
      eGlob E x_gs (sDG E x_gs) - eLoc E E_fs (sDG E x_gs) =
        (meanEnergy E - E x_gs) * (lambdaLoc E E_fs - (Fintype.card ι : ℝ) * alphaT E x_gs E_fs) /
          ((Fintype.card ι : ℝ) + meanEnergy E - E x_gs) := by
    rw [← hcrit_mul]
    simp only [eGlob, eLoc, sDG, deltaH1]
    field_simp [hDg_pos.ne']
    ring
  have hac_sLG :
      lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        sDG E x_gs < sLG E x_gs E_fs := by
    have hprod : 0 < (deltaH1 E x_gs E_fs + lambdaLoc E E_fs) *
        ((Fintype.card ι : ℝ) + meanEnergy E - E x_gs) := mul_pos hDlg_pos hDg_pos
    rw [gt_iff_lt, ← sub_pos, ← sub_pos (a := sLG E x_gs E_fs) (b := sDG E x_gs), hsLG_sub_sDG,
      div_pos_iff_of_pos_right hprod, mul_pos_iff_of_pos_left hm_pos]
  have hac_eLoc :
      lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        eLoc E E_fs (sDG E x_gs) < eGlob E x_gs (sDG E x_gs) := by
    rw [gt_iff_lt, ← sub_pos,
      ← sub_pos (a := eGlob E x_gs (sDG E x_gs)) (b := eLoc E E_fs (sDG E x_gs)),
      heLoc_sub_eGlob, div_pos_iff_of_pos_right hDg_pos, mul_pos_iff_of_pos_left hm_pos]
  have hac_details :
      lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs →
        E_fs < meanEnergy E ∧
        0 < sDL E E_fs ∧ sDL E E_fs < sDG E x_gs ∧ sDG E x_gs < sLG E x_gs E_fs ∧
        sLG E x_gs E_fs < 1 ∧
        eDeloc E (sDL E E_fs) = eLoc E E_fs (sDL E E_fs) ∧
        eLoc E E_fs (sLG E x_gs E_fs) = eGlob E x_gs (sLG E x_gs E_fs) := by
    intro hac
    have hnum_pos : 0 < lambdaLoc E E_fs * (meanEnergy E - E x_gs) -
        (Fintype.card ι : ℝ) * deltaH1 E x_gs E_fs := by
      rw [hcrit_mul]; exact mul_pos hm_pos (sub_pos.mpr hac)
    have hEfs_lt : E_fs < meanEnergy E := by
      have h1 : (Fintype.card ι : ℝ) * deltaH1 E x_gs E_fs <
          (Fintype.card ι : ℝ) * (meanEnergy E - E x_gs) := by
        calc
          (Fintype.card ι : ℝ) * deltaH1 E x_gs E_fs <
              lambdaLoc E E_fs * (meanEnergy E - E x_gs) := by linarith
          _ < (Fintype.card ι : ℝ) * (meanEnergy E - E x_gs) :=
              mul_lt_mul_of_pos_right hlam_lt_n hm_pos
      have h2 : deltaH1 E x_gs E_fs < meanEnergy E - E x_gs :=
        lt_of_mul_lt_mul_left h1 hn_pos.le
      simp only [deltaH1] at h2
      linarith
    have hDl_pos : 0 < (Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs := by
      linarith
    have hsDL_pos : 0 < sDL E E_fs := div_pos (sub_pos.mpr hlam_lt_n) hDl_pos
    have hsDL_lt_sDG : sDL E E_fs < sDG E x_gs := by
      rw [← sub_pos]
      have hdiff : sDG E x_gs - sDL E E_fs =
          (lambdaLoc E E_fs * (meanEnergy E - E x_gs) -
            (Fintype.card ι : ℝ) * deltaH1 E x_gs E_fs) /
          (((Fintype.card ι : ℝ) + meanEnergy E - E x_gs) *
            ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs)) := by
        simp only [sDG, sDL, deltaH1]
        field_simp [hDg_pos.ne', hDl_pos.ne']
        ring
      rw [hdiff]
      exact div_pos hnum_pos (mul_pos hDg_pos hDl_pos)
    have hsLG_lt_one : sLG E x_gs E_fs < 1 := by
      rw [sLG, div_lt_one hDlg_pos]; linarith
    exact ⟨hEfs_lt, hsDL_pos, hsDL_lt_sDG, hac_sLG.mp hac, hsLG_lt_one,
      eDeloc_sDL_eq_eLoc hDl_pos.ne', h.eLoc_sLG_eq_eGlob⟩
  have hac_exists :
      lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        ∃ s ∈ Set.Ioo 0 (sDG E x_gs), eDeloc E s = eLoc E E_fs s := by
    refine ⟨fun hac ↦ ?_, fun ⟨s, ⟨hs0, hsdg⟩, heq⟩ ↦ ?_⟩
    · obtain ⟨_, hsDL_pos, hsDL_lt, _, _, heq, _⟩ := hac_details hac
      exact ⟨sDL E E_fs, ⟨hsDL_pos, hsDL_lt⟩, heq⟩
    · rw [hac_eLoc, ← h.eDeloc_sDG_eq_eGlob]
      have haff : ∀ t : ℝ, eLoc E E_fs t - eDeloc E t =
          ((Fintype.card ι : ℝ) - lambdaLoc E E_fs) -
            t * ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs) := by
        intro t; simp only [eLoc, eDeloc]; ring
      have hs_eq : s * ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs) =
          (Fintype.card ι : ℝ) - lambdaLoc E E_fs := by
        have := haff s; linarith
      have hslope : 0 < (Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs := by
        by_contra hle; push Not at hle
        have : s * ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos hs0.le hle
        linarith
      have hsdg_val := haff (sDG E x_gs)
      have hmul : s * ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs) <
          sDG E x_gs * ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs) :=
        mul_lt_mul_of_pos_right hsdg hslope
      linarith
  have hnoac_sLG :
      lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        sLG E x_gs E_fs < sDG E x_gs := by
    have hprod : 0 < (deltaH1 E x_gs E_fs + lambdaLoc E E_fs) *
        ((Fintype.card ι : ℝ) + meanEnergy E - E x_gs) := mul_pos hDlg_pos hDg_pos
    have hneg : sDG E x_gs - sLG E x_gs E_fs =
        (meanEnergy E - E x_gs) * ((Fintype.card ι : ℝ) * alphaT E x_gs E_fs - lambdaLoc E E_fs) /
          ((deltaH1 E x_gs E_fs + lambdaLoc E E_fs) *
            ((Fintype.card ι : ℝ) + meanEnergy E - E x_gs)) := by
      rw [← neg_sub (sLG E x_gs E_fs), hsLG_sub_sDG]; ring
    rw [← sub_pos (a := (Fintype.card ι : ℝ) * alphaT E x_gs E_fs) (b := lambdaLoc E E_fs),
      ← sub_pos (a := sDG E x_gs) (b := sLG E x_gs E_fs), hneg,
      div_pos_iff_of_pos_right hprod, mul_pos_iff_of_pos_left hm_pos]
  have hnoac_eLoc :
      lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ↔
        eGlob E x_gs (sDG E x_gs) < eLoc E E_fs (sDG E x_gs) := by
    have hneg : eLoc E E_fs (sDG E x_gs) - eGlob E x_gs (sDG E x_gs) =
        (meanEnergy E - E x_gs) * ((Fintype.card ι : ℝ) * alphaT E x_gs E_fs - lambdaLoc E E_fs) /
          ((Fintype.card ι : ℝ) + meanEnergy E - E x_gs) := by
      rw [← neg_sub (eGlob E x_gs (sDG E x_gs)), heLoc_sub_eGlob]; ring
    rw [← sub_pos (a := (Fintype.card ι : ℝ) * alphaT E x_gs E_fs) (b := lambdaLoc E E_fs),
      ← sub_pos (a := eLoc E E_fs (sDG E x_gs)) (b := eGlob E x_gs (sDG E x_gs)), hneg,
      div_pos_iff_of_pos_right hDg_pos, mul_pos_iff_of_pos_left hm_pos]
  refine ⟨⟨hac_sLG, hac_eLoc, hac_exists, hac_details⟩,
    ⟨hnoac_sLG, hnoac_eLoc, ?_, ?_⟩⟩
  · intro hnoac s ⟨hs0, hsdg⟩
    have he0 : eDeloc E 0 < eLoc E E_fs 0 := by simp only [eDeloc, eLoc]; linarith
    have he1 : eDeloc E (sDG E x_gs) < eLoc E E_fs (sDG E x_gs) := by
      rw [h.eDeloc_sDG_eq_eGlob]; exact hnoac_eLoc.mp hnoac
    have hconv :
        sDG E x_gs * (eLoc E E_fs s - eDeloc E s) =
          (sDG E x_gs - s) * (eLoc E E_fs 0 - eDeloc E 0) +
            s * (eLoc E E_fs (sDG E x_gs) - eDeloc E (sDG E x_gs)) := by
      simp only [eLoc, eDeloc]; ring
    have hpos_rhs : 0 < (sDG E x_gs - s) * (eLoc E E_fs 0 - eDeloc E 0) +
        s * (eLoc E E_fs (sDG E x_gs) - eDeloc E (sDG E x_gs)) := by
      rcases eq_or_lt_of_le hs0 with rfl | hs_pos
      · simp only [sub_zero, zero_mul, add_zero]
        exact mul_pos hsDG_pos (sub_pos.mpr he0)
      · have h1 : 0 ≤ (sDG E x_gs - s) * (eLoc E E_fs 0 - eDeloc E 0) :=
          mul_nonneg (sub_nonneg.mpr hsdg) (sub_pos.mpr he0).le
        have h2 : 0 < s * (eLoc E E_fs (sDG E x_gs) - eDeloc E (sDG E x_gs)) :=
          mul_pos hs_pos (sub_pos.mpr he1)
        linarith
    have hpos_lhs : 0 < sDG E x_gs * (eLoc E E_fs s - eDeloc E s) := hconv ▸ hpos_rhs
    have hsub : 0 < eLoc E E_fs s - eDeloc E s :=
      pos_of_mul_pos_right hpos_lhs hsDG_pos.le
    linarith
  · intro hnoac hDl_pos
    rw [← sub_pos]
    have hnum_pos : 0 < (Fintype.card ι : ℝ) * deltaH1 E x_gs E_fs -
        lambdaLoc E E_fs * (meanEnergy E - E x_gs) := by
      have : (meanEnergy E - E x_gs) *
          ((Fintype.card ι : ℝ) * alphaT E x_gs E_fs - lambdaLoc E E_fs) > 0 :=
        mul_pos hm_pos (sub_pos.mpr hnoac)
      linarith [hcrit_mul]
    have hdiff : sDL E E_fs - sDG E x_gs =
        ((Fintype.card ι : ℝ) * deltaH1 E x_gs E_fs -
          lambdaLoc E E_fs * (meanEnergy E - E x_gs)) /
        (((Fintype.card ι : ℝ) + meanEnergy E - E x_gs) *
          ((Fintype.card ι : ℝ) - lambdaLoc E E_fs + meanEnergy E - E_fs)) := by
      simp only [sDG, sDL, deltaH1]
      field_simp [hDg_pos.ne', hDl_pos.ne']
      ring
    rw [hdiff]
    exact div_pos hnum_pos (mul_pos hDg_pos hDl_pos)

/-- **Section 3 Corollary — Degree-Based Regimes and Crossing-Time Bracket**:
Under `IsUniqueGroundAndFirstExcited`:
1. `s_lg` lies in `[s_lg⁺, s_lg⁻]`.
2. **(AC regime)** If `d_avg(loc) > n · α_T`, then `λ₀(loc) > n · α_T` and an anti-crossing occurs
   at `s_lg ∈ [s_lg⁺, s_lg⁻]` with `s_dl < s_dg < s_lg`.
3. **(NO-AC regime)** If `d_max(loc) < n · α_T`, then `λ₀(loc) < n · α_T` and no anti-crossing
   occurs (`s_lg < s_dg` and `∀ s ∈ [0, s_dg], E_deloc(s) < E_loc(s)`). -/
theorem corollary_degree_regimes {E : (ι → Bool) → ℝ} {x_gs : ι → Bool} {E_fs : ℝ}
    (h : IsUniqueGroundAndFirstExcited E x_gs E_fs) :
    sLG E x_gs E_fs ∈ Set.Icc (sLGPlus E x_gs E_fs) (sLGMinus E x_gs E_fs) ∧
    (locAvgDegree E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs →
      lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ∧
      sDL E E_fs < sDG E x_gs ∧ sDG E x_gs < sLG E x_gs E_fs ∧
      sLG E x_gs E_fs ∈ Set.Icc (sLGPlus E x_gs E_fs) (sLGMinus E x_gs E_fs)) ∧
    ((locMaxDegree E E_fs : ℝ) < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs →
      lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs ∧
      sLG E x_gs E_fs < sDG E x_gs ∧
      ∀ s ∈ Set.Icc 0 (sDG E x_gs), eDeloc E s < eLoc E E_fs s) := by
  have hΔ_pos : 0 < deltaH1 E x_gs E_fs := h.deltaH1_pos
  have ⟨havg_le, hle_max⟩ := locAvgDegree_le_lambdaLoc_le_locMaxDegree h.locSet_nonempty
  have havg_nn : 0 ≤ locAvgDegree E E_fs := by
    classical
    rw [locAvgDegree_eq_two_mul_card_edges_div]
    positivity
  have hlam_nn : 0 ≤ lambdaLoc E E_fs := lambdaLoc_nonneg E E_fs
  have hmono : ∀ a b : ℝ, 0 ≤ a → a ≤ b →
      a / (deltaH1 E x_gs E_fs + a) ≤ b / (deltaH1 E x_gs E_fs + b) := by
    intro a b ha hab
    have hda : 0 < deltaH1 E x_gs E_fs + a := by linarith
    have hdb : 0 < deltaH1 E x_gs E_fs + b := by linarith
    rw [div_le_div_iff₀ hda hdb]
    nlinarith
  have hbracket : sLG E x_gs E_fs ∈ Set.Icc (sLGPlus E x_gs E_fs) (sLGMinus E x_gs E_fs) :=
    ⟨hmono _ _ havg_nn havg_le, hmono _ _ hlam_nn hle_max⟩
  have hmain := theorem_main_crossing h
  refine ⟨hbracket, ?_, ?_⟩
  · intro havg
    have hac : lambdaLoc E E_fs > (Fintype.card ι : ℝ) * alphaT E x_gs E_fs :=
      lt_of_lt_of_le havg havg_le
    obtain ⟨_, _, hsDL_lt, hsDG_lt, _, _, _⟩ := hmain.1.2.2.2 hac
    exact ⟨hac, hsDL_lt, hsDG_lt, hbracket⟩
  · intro hmax
    have hnoac : lambdaLoc E E_fs < (Fintype.card ι : ℝ) * alphaT E x_gs E_fs :=
      lt_of_le_of_lt hle_max hmax
    exact ⟨hnoac, hmain.2.1.mp hnoac, hmain.2.2.2.1 hnoac⟩

end CrossingTheorem

section Witnesses

/-- Concrete `3`-qubit cost function witnessing the **AC** regime of Theorem 3.1 and Corollary 3.2:
`E(000) = 0`, `E = 1` on the `6`-cycle of Hamming weights `1` and `2` (`d_avg = d_max = λ₀ = 2`),
and `E(111) = 42` (`⟨H₁⟩₀ = 6`, `3 · α_T = 3 / 6 = 1 / 2 < 2`). -/
def acWitnessEnergy : (Fin 3 → Bool) → ℝ :=
  fun x ↦
    if x = fun _ ↦ false then 0
    else if x = fun _ ↦ true then 42
    else 1

/-- Non-degenerate joint-hypothesis witness inhabiting the **AC** regime of Theorem 3.1 and
Corollary 3.2 (`d_avg(loc) = 2 > 1 / 2 = 3 · α_T`). -/
theorem witness_main_crossing_ac :
    IsUniqueGroundAndFirstExcited acWitnessEnergy (fun _ ↦ false) 1 ∧
    locAvgDegree acWitnessEnergy 1 > (Fintype.card (Fin 3) : ℝ) *
      alphaT acWitnessEnergy (fun _ ↦ false) 1 ∧
    sDL acWitnessEnergy 1 < sDG acWitnessEnergy (fun _ ↦ false) ∧
    sDG acWitnessEnergy (fun _ ↦ false) < sLG acWitnessEnergy (fun _ ↦ false) 1 := by
  have hspec : IsUniqueGroundAndFirstExcited acWitnessEnergy (fun _ ↦ false) 1 := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [acWitnessEnergy]
    · intro x hx
      simp only [acWitnessEnergy, hx, ↓reduceIte]
      split_ifs <;> norm_num
    · refine ⟨![true, false, false], ![false, true, false], ?_, ?_, ?_⟩
      · decide
      · have h1 : (![true, false, false] : Fin 3 → Bool) ≠ fun _ ↦ false := by decide
        have h2 : (![true, false, false] : Fin 3 → Bool) ≠ fun _ ↦ true := by decide
        simp [acWitnessEnergy, h1, h2]
      · have h1 : (![false, true, false] : Fin 3 → Bool) ≠ fun _ ↦ false := by decide
        have h2 : (![false, true, false] : Fin 3 → Bool) ≠ fun _ ↦ true := by decide
        simp [acWitnessEnergy, h1, h2]
  have hmean : meanEnergy acWitnessEnergy = 6 := by
    rw [meanEnergy_eq_sum_div]
    let ends : Finset (Fin 3 → Bool) := {(fun _ ↦ false), (fun _ ↦ true)}
    have hsum : ∑ x : Fin 3 → Bool, acWitnessEnergy x = 48 := by
      have hsplit : ∑ x : Fin 3 → Bool, acWitnessEnergy x =
          ∑ x ∈ ends, acWitnessEnergy x + ∑ x ∈ Finset.univ \ ends, acWitnessEnergy x := by
        rw [add_comm, Finset.sum_sdiff (Finset.subset_univ ends)]
      have hne01 : (fun _ : Fin 3 ↦ false) ≠ (fun _ : Fin 3 ↦ true) := by decide
      have h1 : ∑ x ∈ ends, acWitnessEnergy x = 42 := by
        rw [Finset.sum_pair hne01]
        simp only [acWitnessEnergy, ↓reduceIte, hne01.symm]
        norm_num
      have h2 : ∑ x ∈ Finset.univ \ ends, acWitnessEnergy x = 6 := by
        have hval : ∀ x ∈ Finset.univ \ ends, acWitnessEnergy x = 1 := by
          intro x hx
          simp only [ends, Finset.mem_sdiff, Finset.mem_univ, Finset.mem_insert,
            Finset.mem_singleton, true_and, not_or] at hx
          simp [acWitnessEnergy, hx.1, hx.2]
        have hcard : (Finset.univ \ ends).card = 6 := by decide
        rw [Finset.sum_congr rfl hval, Finset.sum_const, hcard]
        norm_num
      linarith
    rw [hsum]
    norm_num
  have halpha : (Fintype.card (Fin 3) : ℝ) * alphaT acWitnessEnergy (fun _ ↦ false) 1 = 1 / 2 := by
    have h0 : acWitnessEnergy (fun _ ↦ false) = 0 := by simp [acWitnessEnergy]
    simp only [alphaT, deltaH1, hmean, h0, Fintype.card_fin]
    norm_num
  have havg : locAvgDegree acWitnessEnergy 1 = 2 := by
    classical
    rw [locAvgDegree_eq_sum_degree_div]
    have hne01 : (fun _ : Fin 3 ↦ true) ≠ (fun _ : Fin 3 ↦ false) := by decide
    have hloc_iff : ∀ x : Fin 3 → Bool,
        x ∈ locSet acWitnessEnergy 1 ↔ x ≠ (fun _ ↦ false) ∧ x ≠ (fun _ ↦ true) := by
      intro x
      simp only [locSet, Set.mem_ofPred_eq, acWitnessEnergy]
      by_cases h0 : x = fun _ ↦ false
      · simp [h0]
      · by_cases h1 : x = fun _ ↦ true
        · simp only [h1, hne01, ↓reduceIte]
          constructor
          · intro h42; norm_num at h42
          · rintro ⟨_, hft⟩; exact (hft rfl).elim
        · simp [h0, h1]
    have hdeg_all : ∀ v : locSet acWitnessEnergy 1, (locGraph acWitnessEnergy 1).degree v = 2 := by
      intro v
      have hv_ne : v.1 ≠ (fun _ ↦ false) ∧ v.1 ≠ (fun _ ↦ true) := (hloc_iff v.1).mp v.2
      rw [← card_neighborFinset_eq_degree]
      have hadj_iff : ∀ w : locSet acWitnessEnergy 1,
          (locGraph acWitnessEnergy 1).Adj v w ↔
            ∃ i : Fin 3, w.1 = Function.update v.1 i (!v.1 i) := fun w ↦ by
        exact indexedHypercubeGraph_adj_iff_exists_update_not
      have hcard_eq : ((locGraph acWitnessEnergy 1).neighborFinset v).card =
          (Finset.univ.filter fun i : Fin 3 ↦
            Function.update v.1 i (!v.1 i) ≠ (fun _ ↦ false) ∧
            Function.update v.1 i (!v.1 i) ≠ (fun _ ↦ true)).card := by
        refine Finset.card_bij
          (fun w hw ↦ Classical.choose ((hadj_iff w).mp
            ((mem_neighborFinset (locGraph acWitnessEnergy 1) v w).mp hw))) ?_ ?_ ?_
        · intro w hw
          have hspec_w : w.1 = Function.update v.1
              (Classical.choose ((hadj_iff w).mp
                ((mem_neighborFinset (locGraph acWitnessEnergy 1) v w).mp hw)))
              (!v.1 (Classical.choose ((hadj_iff w).mp
                ((mem_neighborFinset (locGraph acWitnessEnergy 1) v w).mp hw)))) :=
            Classical.choose_spec ((hadj_iff w).mp
              ((mem_neighborFinset (locGraph acWitnessEnergy 1) v w).mp hw))
          rw [Finset.mem_filter]
          refine ⟨Finset.mem_univ _, ?_⟩
          rw [← hspec_w]
          exact (hloc_iff w.1).mp w.2
        · intro w₁ hw₁ w₂ hw₂ heq
          have h1 := Classical.choose_spec ((hadj_iff w₁).mp
            ((mem_neighborFinset (locGraph acWitnessEnergy 1) v w₁).mp hw₁))
          have h2 := Classical.choose_spec ((hadj_iff w₂).mp
            ((mem_neighborFinset (locGraph acWitnessEnergy 1) v w₂).mp hw₂))
          exact Subtype.ext (h1.trans (by rw [heq]; exact h2.symm))
        · intro i hi
          rw [Finset.mem_filter] at hi
          have hw_mem : Function.update v.1 i (!v.1 i) ∈ locSet acWitnessEnergy 1 :=
            (hloc_iff _).mpr hi.2
          let w : locSet acWitnessEnergy 1 := ⟨Function.update v.1 i (!v.1 i), hw_mem⟩
          have hadj : (locGraph acWitnessEnergy 1).Adj v w := (hadj_iff w).mpr ⟨i, rfl⟩
          refine ⟨w, (mem_neighborFinset _ _ _).mpr hadj, ?_⟩
          have hsp : Function.update v.1 i (!v.1 i) =
              Function.update v.1 (Classical.choose ((hadj_iff w).mp hadj))
                (!v.1 (Classical.choose ((hadj_iff w).mp hadj))) :=
            Classical.choose_spec ((hadj_iff w).mp hadj)
          by_contra hne
          have hc := congrFun hsp i
          rw [Function.update_self, Function.update_of_ne (Ne.symm hne)] at hc
          exact Bool.not_ne_self _ hc
      rw [hcard_eq]
      have hdec : ∀ u : Fin 3 → Bool,
          (u ≠ (fun _ ↦ false) ∧ u ≠ (fun _ ↦ true)) →
          (Finset.univ.filter fun i : Fin 3 ↦
            Function.update u i (!u i) ≠ (fun _ ↦ false) ∧
            Function.update u i (!u i) ≠ (fun _ ↦ true)).card = 2 := by decide
      exact hdec v.1 hv_ne
    have hne : Nonempty (locSet acWitnessEnergy 1) := hspec.locSet_nonempty.to_subtype
    have hcard_ne : (Fintype.card (locSet acWitnessEnergy 1) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    simp only [hdeg_all, Nat.cast_ofNat, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hcard_ne]
  have hgt : locAvgDegree acWitnessEnergy 1 >
      (Fintype.card (Fin 3) : ℝ) * alphaT acWitnessEnergy (fun _ ↦ false) 1 := by
    rw [havg, halpha]; norm_num
  have hcor := (corollary_degree_regimes hspec).2.1 hgt
  exact ⟨hspec, hgt, hcor.2.1, hcor.2.2.1⟩

/-- Concrete `3`-qubit cost function witnessing the **NO-AC** regime of Theorem 3.1 and
Corollary 3.2: `E(000) = 0`, `E = 4` on the `3` weight-`1` bitstrings (an independent set, so
`d_max(loc) = λ₀ = 0`), and `E = 5` elsewhere (`3 · α_T > 0 = d_max(loc)`). -/
def noAcWitnessEnergy : (Fin 3 → Bool) → ℝ :=
  fun x ↦
    if x = fun _ ↦ false then 0
    else if (Finset.univ.filter fun i : Fin 3 ↦ x i = true).card = 1 then 4
    else 5

/-- Non-degenerate joint-hypothesis witness inhabiting the **NO-AC** regime of Theorem 3.1 and
Corollary 3.2 (`d_max(loc) = 0 < 3 · α_T`). -/
theorem witness_main_crossing_no_ac :
    IsUniqueGroundAndFirstExcited noAcWitnessEnergy (fun _ ↦ false) 4 ∧
    (locMaxDegree noAcWitnessEnergy 4 : ℝ) <
      (Fintype.card (Fin 3) : ℝ) * alphaT noAcWitnessEnergy (fun _ ↦ false) 4 ∧
    sLG noAcWitnessEnergy (fun _ ↦ false) 4 < sDG noAcWitnessEnergy (fun _ ↦ false) := by
  have hspec : IsUniqueGroundAndFirstExcited noAcWitnessEnergy (fun _ ↦ false) 4 := by
    refine ⟨?_, ?_, ?_⟩
    · norm_num [noAcWitnessEnergy]
    · intro x hx
      simp only [noAcWitnessEnergy, hx, ↓reduceIte]
      split_ifs <;> norm_num
    · refine ⟨![true, false, false], ![false, true, false], by decide, ?_, ?_⟩
      · have h1 : (![true, false, false] : Fin 3 → Bool) ≠ fun _ ↦ false := by decide
        have h2 : (Finset.univ.filter fun i : Fin 3 ↦
            (![true, false, false] : Fin 3 → Bool) i = true).card = 1 := by decide
        simp [noAcWitnessEnergy, h1, h2]
      · have h1 : (![false, true, false] : Fin 3 → Bool) ≠ fun _ ↦ false := by decide
        have h2 : (Finset.univ.filter fun i : Fin 3 ↦
            (![false, true, false] : Fin 3 → Bool) i = true).card = 1 := by decide
        simp [noAcWitnessEnergy, h1, h2]
  have hmax : locMaxDegree noAcWitnessEnergy 4 = 0 := by
    classical
    rw [locMaxDegree_eq_maxDegree, maxDegree_eq_zero_iff]
    ext a b
    simp only [bot_adj, iff_false]
    intro hadj
    have ha : (Finset.univ.filter fun i : Fin 3 ↦ a.1 i = true).card = 1 := by
      have ha_eq : noAcWitnessEnergy a.1 = 4 := a.2
      simp only [noAcWitnessEnergy] at ha_eq
      split_ifs at ha_eq with h0 h1
      · norm_num at ha_eq
      · exact h1
      · norm_num at ha_eq
    have hb : (Finset.univ.filter fun i : Fin 3 ↦ b.1 i = true).card = 1 := by
      have hb_eq : noAcWitnessEnergy b.1 = 4 := b.2
      simp only [noAcWitnessEnergy] at hb_eq
      split_ifs at hb_eq with h0 h1
      · norm_num at hb_eq
      · exact h1
      · norm_num at hb_eq
    obtain ⟨i, hupd⟩ := indexedHypercubeGraph_adj_iff_exists_update_not.mp hadj
    have hpar : ∀ (u : Fin 3 → Bool) (j : Fin 3),
        (Finset.univ.filter fun k : Fin 3 ↦ u k = true).card = 1 →
        (Finset.univ.filter fun k : Fin 3 ↦ Function.update u j (!u j) k = true).card ≠ 1 := by
      decide
    exact hpar a.1 i ha (hupd ▸ hb)
  have hlt : (locMaxDegree noAcWitnessEnergy 4 : ℝ) <
      (Fintype.card (Fin 3) : ℝ) * alphaT noAcWitnessEnergy (fun _ ↦ false) 4 := by
    rw [hmax, Nat.cast_zero]
    have hpos : (0 : ℝ) < (Fintype.card (Fin 3) : ℝ) := by norm_num
    exact mul_pos hpos hspec.alphaT_pos
  have hcor := (corollary_degree_regimes hspec).2.2 hlt
  exact ⟨hspec, hlt, hcor.2.1⟩

end Witnesses

end Papers.arxiv_2304_12872
