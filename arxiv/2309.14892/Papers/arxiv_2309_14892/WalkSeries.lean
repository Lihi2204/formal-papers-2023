module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Antoine Legat, Julien M. Hendrickx,
   "Combinatorial Characterization for Global Identifiability of Separable Networks with Partial
   Excitation and Measurement", arXiv:2309.14892 (v1), https://arxiv.org/abs/2309.14892v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Digraph.WalkCounting
public import Mathlib.Data.Finsupp.Defs
public import Mathlib.Data.Finsupp.Single
public import Papers.arxiv_2309_14892.Network

import Mathlib.Algebra.BigOperators.Finsupp.Basic
import Mathlib.Analysis.Analytic.OfScalars
import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Data.Finsupp.Fin
import Mathlib.Topology.Algebra.InfiniteSum.Real
import TauCeti.Analysis.Matrix.Normed

/-!
# Neumann Series, Walk Expansions, Polydisc Convergence, and Power-Series Uniqueness

This module develops the convergent power-series and directed-walk expansions of the closed-loop
transfer matrix `T(G) = (I - G)⁻¹`, together with the multivariate analytic uniqueness principle
needed for combinatorial identifiability characterizations, under standard Lean axioms.

## Main declarations

* `summable_pow_of_isStableMatrix`, `hasSum_pow_closedLoopMatrix`,
  `closedLoopMatrix_eq_tsum_pow`, `closedLoopMatrix_eq_one_add_tsum_pow_succ`,
  `closedLoopMatrix_apply_eq_tsum_pow_apply`: Neumann series expansion of `T(G)` for Schur-stable
  matrices `G`.
* `DynamicalNetwork.toDigraph`, `DynamicalNetwork.NetworkWalk`, `DynamicalNetwork.walkWeight`,
  `DynamicalNetwork.walkEdgeCount`, `DynamicalNetwork.walkWeight_matrixOfParam`: directed digraph
  model of a dynamical network, walk weights, and edge-multiplicity monomial exponents.
* `DynamicalNetwork.pow_apply_eq_sum_walkWeight`,
  `DynamicalNetwork.closedLoopMatrix_apply_eq_zero_of_isEmpty_walk`,
  `DynamicalNetwork.closedLoopMatrix_apply_eq_tsum_walkWeight_by_length`: matrix-power walk sums
  and the length-grouped walk expansion of `T(G)_{ji}`.
* `polydiscRadius`, `DynamicalNetwork.mem_stableParamSet_of_bound`,
  `DynamicalNetwork.summable_norm_walkWeight_matrixOfParam_of_bound`,
  `DynamicalNetwork.hasSum_walkWeight_matrixOfParam_of_bound`,
  `DynamicalNetwork.finsetWalkEdgeCount`: open polydisc ensuring Schur stability, absolute
  summability over all walks, and unconditional monomial regrouping.
* `mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero`,
  `mvPowerSeries_coeff_eq_of_tsum_eq`,
  `exists_mvPowerSeries_tsum_ne_zero_of_coeff_ne_zero`: coefficient uniqueness for convergent
  multivariate power series on an open polydisc around the origin.

## Source correspondence

From `arXiv:2309.14892v1`:

* Section IV (`4-combi.tex`), Neumann series expansion (`eq:Taylor_T`):
  `summable_pow_of_isStableMatrix`, `hasSum_pow_closedLoopMatrix`,
  `closedLoopMatrix_eq_tsum_pow`, `closedLoopMatrix_eq_one_add_tsum_pow_succ`,
  `closedLoopMatrix_apply_eq_tsum_pow_apply`.
* Section IV (`4-combi.tex`), matrix powers as walk sums (`eq:power_of_G`):
  `DynamicalNetwork.toDigraph`, `DynamicalNetwork.NetworkWalk`, `DynamicalNetwork.walkWeight`,
  `DynamicalNetwork.walkEdgeCount`, `DynamicalNetwork.pow_apply_eq_sum_walkWeight`.
* Section IV (`4-combi.tex`), Lemma IV.1 (`eq:Tji`):
  `DynamicalNetwork.closedLoopMatrix_apply_eq_zero_of_isEmpty_walk`,
  `DynamicalNetwork.closedLoopMatrix_apply_eq_tsum_walkWeight_by_length`,
  `DynamicalNetwork.hasSum_walkWeight_matrixOfParam_of_bound`.
* Section IV (`4-combi.tex`), Theorem 4.1 analytic core (multivariate power-series uniqueness):
  `polydiscRadius`, `mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero`,
  `mvPowerSeries_coeff_eq_of_tsum_eq`, `exists_mvPowerSeries_tsum_ne_zero_of_coeff_ne_zero`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Matrix Metric Set Topology

namespace Papers.arxiv_2309_14892

/-! ### 1. Neumann Series Expansion -/

section NeumannSeries

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- For a Schur-stable square complex matrix `G`, the matrix power series `∑' k, G ^ k` is
summable in `Matrix V V ℂ`. -/
theorem summable_pow_of_isStableMatrix {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    Summable (fun k : ℕ ↦ G ^ k) := by
  open scoped Matrix.Norms.Operator in
  have hspec : spectralRadius ℂ G < 1 :=
    (isStableMatrix_iff_spectralRadius_lt_one G).mp hG
  have hgf : ENNReal.ofReal (gelfandRadius G) < 1 := by
    rwa [← spectrum.spectralRadius_eq_gelfandRadius G]
  have hr_lt : gelfandRadius G < 1 := by
    by_contra! hge
    have h1 : (1 : ENNReal) ≤ ENNReal.ofReal (gelfandRadius G) := by
      simpa using ENNReal.ofReal_le_ofReal hge
    exact (not_le_of_gt hgf) h1
  let r : ℝ := (gelfandRadius G + 1) / 2
  have hr_nn : 0 ≤ r := by
    have hnn := gelfandRadius_nonneg G
    dsimp [r]
    linarith
  have hr_gt : gelfandRadius G < r := by
    dsimp [r]
    linarith
  have hr_lt1 : r < 1 := by
    dsimp [r]
    linarith
  obtain ⟨C, _, hC⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt G hr_gt
  have hgeom : Summable (fun k : ℕ ↦ C * r ^ k) :=
    (summable_geometric_of_lt_one hr_nn hr_lt1).mul_left C
  exact Summable.of_norm_bounded hgeom hC

/-- For a Schur-stable matrix `G`, the Neumann series `∑' k, G ^ k` has sum
`closedLoopMatrix G`. -/
theorem hasSum_pow_closedLoopMatrix {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    HasSum (fun k : ℕ ↦ G ^ k) (closedLoopMatrix G) := by
  have hs := summable_pow_of_isStableMatrix hG
  have hmul : (1 - G) * ∑' k : ℕ, G ^ k = 1 := Summable.one_sub_mul_tsum_pow hs
  have hsum_eq : ∑' k : ℕ, G ^ k = closedLoopMatrix G := by
    calc ∑' k : ℕ, G ^ k
        = 1 * ∑' k : ℕ, G ^ k := (Matrix.one_mul _).symm
      _ = (closedLoopMatrix G * (1 - G)) * ∑' k : ℕ, G ^ k := by
          rw [hG.closedLoopMatrix_mul_one_sub]
      _ = closedLoopMatrix G * ((1 - G) * ∑' k : ℕ, G ^ k) := Matrix.mul_assoc _ _ _
      _ = closedLoopMatrix G := by rw [hmul, Matrix.mul_one]
  exact hsum_eq ▸ hs.hasSum

/-- Neumann series representation `closedLoopMatrix G = ∑' k, G ^ k` for Schur-stable `G`. -/
theorem closedLoopMatrix_eq_tsum_pow {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    closedLoopMatrix G = ∑' k : ℕ, G ^ k :=
  (hasSum_pow_closedLoopMatrix hG).tsum_eq.symm

/-- Separated identity-plus-tail Neumann expansion
`closedLoopMatrix G = 1 + ∑' k, G ^ (k + 1)` for Schur-stable `G`. -/
theorem closedLoopMatrix_eq_one_add_tsum_pow_succ {G : Matrix V V ℂ} (hG : IsStableMatrix G) :
    closedLoopMatrix G = 1 + ∑' k : ℕ, G ^ (k + 1) := by
  have hs := summable_pow_of_isStableMatrix hG
  rw [closedLoopMatrix_eq_tsum_pow hG, hs.tsum_eq_zero_add, pow_zero]

/-- Entrywise Neumann `HasSum` for `closedLoopMatrix G j i`. -/
theorem hasSum_pow_apply_closedLoopMatrix {G : Matrix V V ℂ} (hG : IsStableMatrix G)
    (j i : V) :
    HasSum (fun k : ℕ ↦ (G ^ k) j i) (closedLoopMatrix G j i) := by
  let evalJI : Matrix V V ℂ →+ ℂ :=
    { toFun := fun M ↦ M j i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous evalJI := (continuous_apply i).comp (continuous_apply j)
  exact (hasSum_pow_closedLoopMatrix hG).map evalJI hcont

/-- Entrywise power summability for Schur-stable matrices `G`. -/
theorem summable_pow_apply_of_isStableMatrix {G : Matrix V V ℂ} (hG : IsStableMatrix G)
    (j i : V) :
    Summable (fun k : ℕ ↦ (G ^ k) j i) :=
  (hasSum_pow_apply_closedLoopMatrix hG j i).summable

/-- Entrywise Neumann series `closedLoopMatrix G j i = ∑' k, (G ^ k) j i`. -/
theorem closedLoopMatrix_apply_eq_tsum_pow_apply {G : Matrix V V ℂ} (hG : IsStableMatrix G)
    (j i : V) :
    closedLoopMatrix G j i = ∑' k : ℕ, (G ^ k) j i :=
  (hasSum_pow_apply_closedLoopMatrix hG j i).tsum_eq.symm

/-- Entrywise Neumann series separating the length-zero term `δ_{ji}`. -/
theorem closedLoopMatrix_apply_eq_ite_add_tsum_pow_succ {G : Matrix V V ℂ}
    (hG : IsStableMatrix G) (j i : V) :
    closedLoopMatrix G j i = (if j = i then 1 else 0) + ∑' k : ℕ, (G ^ (k + 1)) j i := by
  rw [closedLoopMatrix_eq_one_add_tsum_pow_succ hG, Matrix.add_apply, Matrix.one_apply]
  have hs : Summable (fun k : ℕ ↦ G ^ (k + 1)) :=
    (summable_nat_add_iff 1).mpr (summable_pow_of_isStableMatrix hG)
  let evalJI : Matrix V V ℂ →+ ℂ :=
    { toFun := fun M ↦ M j i
      map_zero' := rfl
      map_add' := fun _ _ ↦ rfl }
  have hcont : Continuous evalJI := (continuous_apply i).comp (continuous_apply j)
  congr 1
  exact (hs.hasSum.map evalJI hcont).tsum_eq.symm

end NeumannSeries

/-! ### 2. Directed Walks, Edge Multiplicities, and Matrix-Power Walk Sums -/

namespace DynamicalNetwork

section WalksAndPowers

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

/-- The directed graph underlying `net`, with an arc `u → v` whenever `(u, v) ∈ net.allEdges`. -/
def toDigraph : Digraph V where
  Adj u v := (u, v) ∈ net.allEdges

theorem toDigraph_def : net.toDigraph = ⟨fun u v ↦ (u, v) ∈ net.allEdges⟩ := rfl

@[simp, grind =]
theorem toDigraph_adj (u v : V) : net.toDigraph.Adj u v ↔ (u, v) ∈ net.allEdges :=
  Iff.rfl

/-- Directed walks from `u` to `v` in `net`. -/
abbrev NetworkWalk (u v : V) : Type _ :=
  TauCeti.ArrowWalk net.toDigraph.AdjHom u v

/-- The product of matrix entries `G v w` along each directed edge `(w, v)` traversed by a
walk `p` in `net`. -/
def walkWeight (G : Matrix V V ℂ) {u : V} :
    ∀ {v : V}, net.NetworkWalk u v → ℂ
  | _, @Quiver.Path.nil _ .(_) _ => 1
  | _, @Quiver.Path.cons _ .(_) _ w v p _ => G v w * walkWeight G p

@[simp, grind =]
theorem walkWeight_nil (G : Matrix V V ℂ) (u : V) :
    net.walkWeight G (TauCeti.ArrowWalk.nil u) = 1 := rfl

@[simp, grind =]
theorem walkWeight_cons (G : Matrix V V ℂ) {u w v : V}
    (p : net.NetworkWalk u w) (e : net.toDigraph.AdjHom w v) :
    net.walkWeight G (TauCeti.ArrowWalk.cons p e) = G v w * net.walkWeight G p := rfl

theorem walkWeight_single (G : Matrix V V ℂ) {u v : V} (e : net.toDigraph.AdjHom u v) :
    net.walkWeight G (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.nil u) e) = G v u := by
  simp

@[simp]
theorem walkWeight_comp (G : Matrix V V ℂ) {u w v : V}
    (p : net.NetworkWalk u w) (q : net.NetworkWalk w v) :
    net.walkWeight G (TauCeti.ArrowWalk.comp p q) = net.walkWeight G p * net.walkWeight G q := by
  induction q with
  | nil =>
    change net.walkWeight G p = net.walkWeight G p * net.walkWeight G (TauCeti.ArrowWalk.nil w)
    simp
  | cons q e ih =>
    change net.walkWeight G (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp p q) e) = _
    rw [walkWeight_cons, ih]
    change _ = net.walkWeight G p * net.walkWeight G (TauCeti.ArrowWalk.cons q e)
    rw [walkWeight_cons]
    ring

theorem norm_walkWeight_le (G : Matrix V V ℂ) {r : ℝ} (hr : 0 ≤ r)
    (hG : ∀ {w v : V}, net.toDigraph.Adj w v → ‖G v w‖ ≤ r)
    {u v : V} (p : net.NetworkWalk u v) :
    ‖net.walkWeight G p‖ ≤ r ^ p.length := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change ‖net.walkWeight G (TauCeti.ArrowWalk.cons p e)‖ ≤ r ^ (TauCeti.ArrowWalk.length p + 1)
    rw [walkWeight_cons, norm_mul, pow_succ']
    exact mul_le_mul (hG e.down) ih (norm_nonneg _) hr

/-- The finitely supported multiset `net.allEdges →₀ ℕ` recording how many times each directed
edge of `net` is traversed by a walk `p`. -/
noncomputable def walkEdgeCount {u : V} : ∀ {v : V}, net.NetworkWalk u v → (net.allEdges →₀ ℕ)
  | _, @Quiver.Path.nil _ .(_) _ => 0
  | _, @Quiver.Path.cons _ .(_) _ w v p e =>
      walkEdgeCount p + Finsupp.single ⟨(w, v), e.down⟩ 1

@[simp, grind =]
theorem walkEdgeCount_nil (u : V) :
    net.walkEdgeCount (TauCeti.ArrowWalk.nil u) = 0 := rfl

@[simp, grind =]
theorem walkEdgeCount_cons {u w v : V}
    (p : net.NetworkWalk u w) (e : net.toDigraph.AdjHom w v) :
    net.walkEdgeCount (TauCeti.ArrowWalk.cons p e) =
      net.walkEdgeCount p + Finsupp.single ⟨(w, v), e.down⟩ 1 := rfl

@[simp]
theorem walkEdgeCount_comp {u w v : V}
    (p : net.NetworkWalk u w) (q : net.NetworkWalk w v) :
    net.walkEdgeCount (TauCeti.ArrowWalk.comp p q) =
      net.walkEdgeCount p + net.walkEdgeCount q := by
  induction q with
  | nil =>
    change net.walkEdgeCount p = net.walkEdgeCount p + net.walkEdgeCount (TauCeti.ArrowWalk.nil w)
    simp
  | cons q e ih =>
    change net.walkEdgeCount (TauCeti.ArrowWalk.cons (TauCeti.ArrowWalk.comp p q) e) = _
    rw [walkEdgeCount_cons, ih]
    change _ = net.walkEdgeCount p + net.walkEdgeCount (TauCeti.ArrowWalk.cons q e)
    rw [walkEdgeCount_cons, add_assoc]

theorem sum_walkEdgeCount {u v : V} (p : net.NetworkWalk u v) :
    ∑ e : net.allEdges, net.walkEdgeCount p e = p.length := by
  induction p with
  | nil => simp
  | cons p e ih =>
    change ∑ x : net.allEdges, net.walkEdgeCount (TauCeti.ArrowWalk.cons p e) x =
      TauCeti.ArrowWalk.length p + 1
    simp only [walkEdgeCount_cons, Finsupp.coe_add, Pi.add_apply, Finset.sum_add_distrib, ih,
      Finsupp.single_apply]
    have h1 : (∑ x : net.allEdges, if (⟨(_, _), e.down⟩ : net.allEdges) = x then 1 else 0) =
        1 := by
      simp
    linarith

/-- For a matrix `net.matrixOfParam par`, the walk weight equals the monomial in `par` with
exponents given by `net.walkEdgeCount p`. -/
@[simp]
theorem walkWeight_matrixOfParam {u v : V} (p : net.NetworkWalk u v)
    (par : net.allEdges → ℂ) :
    net.walkWeight (net.matrixOfParam par) p =
      ∏ e : net.allEdges, par e ^ net.walkEdgeCount p e := by
  induction p with
  | nil => simp
  | @cons w x p e ih =>
    change net.walkWeight (net.matrixOfParam par) (TauCeti.ArrowWalk.cons p e) = _
    rw [walkWeight_cons, ih]
    change _ = ∏ e' : net.allEdges, par e' ^ net.walkEdgeCount (TauCeti.ArrowWalk.cons p e) e'
    rw [walkEdgeCount_cons]
    have hmem : (w, x) ∈ net.allEdges := e.down
    have hm : net.matrixOfParam par x w = par ⟨(w, x), hmem⟩ := by
      simp only [matrixOfParam_apply, hmem, ↓reduceDIte]
    rw [hm]
    simp only [Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [mul_comm]
    congr 1
    rw [Finset.prod_eq_single ⟨(w, x), hmem⟩]
    · simp
    · intro b _ hb
      simp [hb.symm]
    · simp

theorem walkWeight_matrixOfParam_eq_finsupp_prod {u v : V} (p : net.NetworkWalk u v)
    (par : net.allEdges → ℂ) :
    net.walkWeight (net.matrixOfParam par) p =
      (net.walkEdgeCount p).prod fun e k ↦ par e ^ k := by
  rw [walkWeight_matrixOfParam, Finsupp.prod_pow]

theorem walkWeight_matrixOfParam_eq_prod_support {u v : V} (p : net.NetworkWalk u v)
    (par : net.allEdges → ℂ) :
    net.walkWeight (net.matrixOfParam par) p =
      ∏ e ∈ (net.walkEdgeCount p).support, par e ^ net.walkEdgeCount p e :=
  walkWeight_matrixOfParam_eq_finsupp_prod net p par

theorem norm_walkWeight_matrixOfParam_le {u v : V} (p : net.NetworkWalk u v)
    {par : net.allEdges → ℂ} {r : ℝ} (hr : 0 ≤ r) (hpar : ∀ e, ‖par e‖ ≤ r) :
    ‖net.walkWeight (net.matrixOfParam par) p‖ ≤ r ^ p.length := by
  refine net.norm_walkWeight_le (net.matrixOfParam par) hr (fun {w x} hwx ↦ ?_) p
  have hmem : (w, x) ∈ net.allEdges := hwx
  simp only [matrixOfParam_apply, hmem, ↓reduceDIte]
  exact hpar ⟨(w, x), hmem⟩

/-- Matrix-power entry `(G ^ k) j i` equals the sum of walk weights over all length-`k` directed
walks from `i` to `j` in `net`, whenever `G` is supported on `net`. -/
theorem pow_apply_eq_sum_walkWeight {G : Matrix V V ℂ} (hG : net.IsSupported G)
    (k : ℕ) (j i : V) :
    (G ^ k) j i = ∑ p ∈ net.toDigraph.finsetWalkLength k i j, net.walkWeight G p := by
  classical
  induction k generalizing j with
  | zero =>
    rw [pow_zero, Matrix.one_apply]
    by_cases hij : i = j
    · subst hij; simp
    · have hji : j ≠ i := Ne.symm hij
      simp [hji, net.toDigraph.finsetWalkLength_zero_of_ne hij]
  | succ k ih =>
    let t : V → Finset (net.NetworkWalk i j) := fun w ↦
      if hw : net.toDigraph.Adj w j then
        (net.toDigraph.finsetWalkLength k i w).map
          ⟨fun p ↦ TauCeti.ArrowWalk.cons p ⟨hw⟩,
            fun p q hpq ↦ TauCeti.ArrowWalk.vertices_injective <| by
              have hv := congrArg TauCeti.ArrowWalk.vertices hpq
              simp only [TauCeti.ArrowWalk.vertices_cons, List.concat_eq_append,
                List.append_cancel_right_eq] at hv
              exact hv⟩
      else ∅
    have hset : net.toDigraph.finsetWalkLength (k + 1) i j = Finset.univ.biUnion t := by
      ext p
      rw [Digraph.finsetWalkLength_succ]
      simp only [Finset.mem_biUnion, Finset.mem_univ, true_and]
      refine exists_congr fun w ↦ ?_
      by_cases hw : net.toDigraph.Adj w j
      · simp [t]
      · simp [t]
    have hdisj : ((Finset.univ : Finset V) : Set V).PairwiseDisjoint t := by
      intro w₁ _ w₂ _ hne
      dsimp only [Function.onFun, t]
      rw [Finset.disjoint_left]
      intro p hp₁ hp₂
      split_ifs at hp₁ with hw₁
      · split_ifs at hp₂ with hw₂
        · simp only [Finset.mem_map] at hp₁ hp₂
          rcases hp₁ with ⟨q₁, _, hq₁⟩
          rcases hp₂ with ⟨q₂, _, hq₂⟩
          have htl := congrArg (@Quiver.Path.toList V ⟨net.toDigraph.AdjHom⟩ i j)
            (hq₁.trans hq₂.symm)
          change w₁ :: @Quiver.Path.toList V ⟨net.toDigraph.AdjHom⟩ i w₁ q₁ =
            w₂ :: @Quiver.Path.toList V ⟨net.toDigraph.AdjHom⟩ i w₂ q₂ at htl
          exact hne (List.cons_eq_cons.mp htl).1
        · exact (Finset.notMem_empty p hp₂).elim
      · exact (Finset.notMem_empty p hp₁).elim
    rw [pow_succ', Matrix.mul_apply, hset, Finset.sum_biUnion hdisj]
    refine Finset.sum_congr rfl fun w _ ↦ ?_
    dsimp only [t]
    split_ifs with hw
    · simp only [Finset.sum_map]
      rw [ih w, Finset.mul_sum]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      change G j w * net.walkWeight G p = net.walkWeight G (TauCeti.ArrowWalk.cons p ⟨hw⟩)
      rw [walkWeight_cons]
    · have hzero : G j w = 0 := hG j w hw
      simp [hzero]

theorem pow_apply_eq_zero_of_isEmpty_walk {G : Matrix V V ℂ} (hG : net.IsSupported G)
    {i j : V} (hempty : IsEmpty (net.NetworkWalk i j)) (k : ℕ) :
    (G ^ k) j i = 0 := by
  rw [net.pow_apply_eq_sum_walkWeight hG k j i]
  refine Finset.sum_eq_zero fun p _ ↦ ?_
  exact (hempty.false p).elim

/-- If no directed walk exists from `i` to `j` in `net`, then the `(j, i)` closed-loop transfer
entry vanishes for every supported Schur-stable matrix `G`. -/
theorem closedLoopMatrix_apply_eq_zero_of_isEmpty_walk {G : Matrix V V ℂ}
    (hG : net.IsSupported G) (hstab : IsStableMatrix G) {i j : V}
    (hempty : IsEmpty (net.NetworkWalk i j)) :
    closedLoopMatrix G j i = 0 := by
  rw [closedLoopMatrix_apply_eq_tsum_pow_apply hstab j i]
  simp [net.pow_apply_eq_zero_of_isEmpty_walk hG hempty]

/-- Length-grouped `HasSum` walk expansion for `closedLoopMatrix G j i`. -/
theorem hasSum_walkWeight_by_length_closedLoopMatrix {G : Matrix V V ℂ}
    (hG : net.IsSupported G) (hstab : IsStableMatrix G) (i j : V) :
    HasSum
      (fun k : ℕ ↦ ∑ p ∈ net.toDigraph.finsetWalkLength k i j, net.walkWeight G p)
      (closedLoopMatrix G j i) := by
  simpa only [← net.pow_apply_eq_sum_walkWeight hG] using
    hasSum_pow_apply_closedLoopMatrix hstab j i

/-- Length-grouped summability of walk weights for supported Schur-stable matrices. -/
theorem summable_walkWeight_by_length {G : Matrix V V ℂ}
    (hG : net.IsSupported G) (hstab : IsStableMatrix G) (i j : V) :
    Summable (fun k : ℕ ↦ ∑ p ∈ net.toDigraph.finsetWalkLength k i j, net.walkWeight G p) :=
  (net.hasSum_walkWeight_by_length_closedLoopMatrix hG hstab i j).summable

/-- Length-grouped closed-loop transfer expansion: `closedLoopMatrix G j i` equals the sum over
all walk lengths `k` of the sum of `net.walkWeight G p` over length-`k` walks from `i` to `j`. -/
theorem closedLoopMatrix_apply_eq_tsum_walkWeight_by_length {G : Matrix V V ℂ}
    (hG : net.IsSupported G) (hstab : IsStableMatrix G) (i j : V) :
    closedLoopMatrix G j i =
      ∑' k : ℕ, ∑ p ∈ net.toDigraph.finsetWalkLength k i j, net.walkWeight G p :=
  (net.hasSum_walkWeight_by_length_closedLoopMatrix hG hstab i j).tsum_eq.symm

theorem closedLoopMatrix_matrixOfParam_apply_eq_tsum_walkWeight_by_length
    {par : net.allEdges → ℂ} (hpar : par ∈ net.stableParamSet) (i j : V) :
    closedLoopMatrix (net.matrixOfParam par) j i =
      ∑' k : ℕ, ∑ p ∈ net.toDigraph.finsetWalkLength k i j,
        ∏ e : net.allEdges, par e ^ net.walkEdgeCount p e := by
  rw [net.closedLoopMatrix_apply_eq_tsum_walkWeight_by_length
    (net.isSupported_matrixOfParam par) ((net.mem_stableParamSet_iff).mp hpar) i j]
  refine tsum_congr fun k ↦ Finset.sum_congr rfl fun p _ ↦ ?_
  exact net.walkWeight_matrixOfParam p par

end WalksAndPowers

end DynamicalNetwork

/-! ### 3. Polydisc Stability and Absolute Walk-Series Convergence -/

section PolydiscConvergence

/-- A uniform open polydisc radius `1 / (2 * |V| + 2)` guaranteeing Schur stability and absolute
walk-series convergence for edge parameters on `V`. -/
noncomputable def polydiscRadius (V : Type*) [Fintype V] : ℝ :=
  1 / (2 * (Fintype.card V : ℝ) + 2)

theorem polydiscRadius_def (V : Type*) [Fintype V] :
    polydiscRadius V = 1 / (2 * (Fintype.card V : ℝ) + 2) := rfl

theorem polydiscRadius_pos (V : Type*) [Fintype V] : 0 < polydiscRadius V := by
  rw [polydiscRadius_def]
  positivity

theorem card_mul_polydiscRadius_lt_one (V : Type*) [Fintype V] :
    (Fintype.card V : ℝ) * polydiscRadius V < 1 := by
  rw [polydiscRadius_def, mul_one_div, div_lt_one] <;>
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]

theorem polydiscRadius_lt_inv_card_add_one (V : Type*) [Fintype V] :
    polydiscRadius V < 1 / ((Fintype.card V : ℝ) + 1) := by
  rw [polydiscRadius_def]
  have h1 : 0 < (Fintype.card V : ℝ) + 1 := by positivity
  have h2 : (Fintype.card V : ℝ) + 1 < 2 * (Fintype.card V : ℝ) + 2 := by
    linarith [Nat.cast_nonneg (α := ℝ) (Fintype.card V)]
  exact one_div_lt_one_div_of_lt h1 h2

private lemma card_mul_lt_one_of_lt_inv_card_add_one {V : Type*} [Fintype V] {r : ℝ}
    (hr : r < 1 / ((Fintype.card V : ℝ) + 1)) :
    (Fintype.card V : ℝ) * r < 1 := by
  rcases eq_or_ne (Fintype.card V) 0 with h0 | hpos
  · simp [h0]
  · have hc_pos : (0 : ℝ) < (Fintype.card V : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpos)
    have hc1_pos : (0 : ℝ) < (Fintype.card V : ℝ) + 1 := by linarith
    calc (Fintype.card V : ℝ) * r
        < (Fintype.card V : ℝ) * (1 / ((Fintype.card V : ℝ) + 1)) :=
          mul_lt_mul_of_pos_left hr hc_pos
      _ < 1 := by rw [mul_one_div, div_lt_one hc1_pos]; linarith

section OperatorNormStability

open scoped Matrix.Norms.Operator

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- Any matrix with `ℓ_∞` operator norm strictly less than `1` is Schur stable. -/
theorem isStableMatrix_of_linftyOpNorm_lt_one {G : Matrix V V ℂ} (hG : ‖G‖ < 1) :
    IsStableMatrix G := by
  by_cases hV : IsEmpty V
  · intro μ hμ
    have : Subsingleton (Matrix V V ℂ) := inferInstance
    have hunit : IsUnit (algebraMap ℂ (Matrix V V ℂ) μ - G) :=
      ⟨⟨0, 0, Subsingleton.elim _ _, Subsingleton.elim _ _⟩, Subsingleton.elim _ _⟩
    exact (hμ hunit).elim
  · rw [not_isEmpty_iff] at hV
    intro μ hμ
    exact lt_of_le_of_lt (spectrum.norm_le_norm_of_mem hμ) hG

/-- The `ℓ_∞` operator norm of `net.matrixOfParam par` is bounded by `|V| * r` whenever every
edge parameter has norm at most `r`. -/
theorem linftyOpNorm_matrixOfParam_le (net : DynamicalNetwork V)
    {par : net.allEdges → ℂ} {r : ℝ} (hr : 0 ≤ r) (hpar : ∀ e, ‖par e‖ ≤ r) :
    ‖net.matrixOfParam par‖ ≤ (Fintype.card V : ℝ) * r := by
  rw [Matrix.linfty_opNorm_def]
  let r₀ : NNReal := ⟨r, hr⟩
  have hnn : (Finset.univ : Finset V).sup (fun i : V ↦ ∑ j : V, ‖net.matrixOfParam par i j‖₊) ≤
      (Fintype.card V : NNReal) * r₀ := by
    refine Finset.sup_le fun i _ ↦ ?_
    have hrow : (∑ j : V, ‖net.matrixOfParam par i j‖₊) ≤ ∑ _j : V, r₀ := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      by_cases hmem : (j, i) ∈ net.allEdges
      · simp only [DynamicalNetwork.matrixOfParam_apply, hmem, ↓reduceDIte]
        exact hpar ⟨(j, i), hmem⟩
      · simp [hmem]
    simpa [Finset.sum_const, nsmul_eq_mul] using hrow
  exact_mod_cast hnn

theorem linftyOpNorm_matrixOfParam_le_mul_norm (net : DynamicalNetwork V)
    (par : net.allEdges → ℂ) :
    ‖net.matrixOfParam par‖ ≤ (Fintype.card V : ℝ) * ‖par‖ :=
  linftyOpNorm_matrixOfParam_le net (norm_nonneg par) fun e ↦ norm_le_pi_norm par e

end OperatorNormStability

namespace DynamicalNetwork

variable {V : Type*} [Fintype V] [DecidableEq V] (net : DynamicalNetwork V)

theorem mem_stableParamSet_of_bound {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r)
    (hr : (Fintype.card V : ℝ) * r < 1) (hpar : ∀ e, ‖par e‖ ≤ r) :
    par ∈ net.stableParamSet := by
  open scoped Matrix.Norms.Operator in
  rw [mem_stableParamSet_iff]
  exact isStableMatrix_of_linftyOpNorm_lt_one
    ((linftyOpNorm_matrixOfParam_le net hr0 hpar).trans_lt hr)

theorem mem_stableParamSet_of_lt_inv_card_add_one {par : net.allEdges → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : r < 1 / ((Fintype.card V : ℝ) + 1)) (hpar : ∀ e, ‖par e‖ ≤ r) :
    par ∈ net.stableParamSet :=
  net.mem_stableParamSet_of_bound hr0 (card_mul_lt_one_of_lt_inv_card_add_one hr) hpar

theorem mem_stableParamSet_of_norm_le_polydiscRadius {par : net.allEdges → ℂ}
    (hpar : ∀ e, ‖par e‖ ≤ polydiscRadius V) :
    par ∈ net.stableParamSet :=
  net.mem_stableParamSet_of_bound (polydiscRadius_pos V).le
    (card_mul_polydiscRadius_lt_one V) hpar

theorem mem_stableParamSet_of_norm_lt_polydiscRadius {par : net.allEdges → ℂ}
    (hpar : ∀ e, ‖par e‖ < polydiscRadius V) :
    par ∈ net.stableParamSet :=
  net.mem_stableParamSet_of_norm_le_polydiscRadius fun e ↦ (hpar e).le

theorem mem_stableParamSet_of_pi_norm_le {par : net.allEdges → ℂ}
    (hpar : ‖par‖ ≤ polydiscRadius V) :
    par ∈ net.stableParamSet :=
  net.mem_stableParamSet_of_norm_le_polydiscRadius fun e ↦ (norm_le_pi_norm par e).trans hpar

/-- The number of length-`k` directed walks from `i` to `j` in `net` is at most `|V| ^ k`. -/
theorem card_finsetWalkLength_le (k : ℕ) (i j : V) :
    (net.toDigraph.finsetWalkLength k i j).card ≤ Fintype.card V ^ k := by
  classical
  induction k generalizing j with
  | zero =>
    by_cases hij : i = j
    · subst hij; simp
    · simp [net.toDigraph.card_finsetWalkLength_zero_of_ne hij]
  | succ k ih =>
    rw [Digraph.card_finsetWalkLength_succ, pow_succ']
    calc ∑ w : V,
            (if net.toDigraph.Adj w j then (net.toDigraph.finsetWalkLength k i w).card else 0)
        ≤ ∑ _w : V, Fintype.card V ^ k := by
          refine Finset.sum_le_sum fun w _ ↦ ?_
          split_ifs
          · exact ih w
          · exact Nat.zero_le _
      _ = Fintype.card V * Fintype.card V ^ k := by simp

/-- On any bounded box `∀ e, ‖par e‖ ≤ r` with `|V| * r < 1`, the walk weights of
`net.matrixOfParam par` are absolutely summable over all directed walks from `i` to `j`. -/
theorem summable_norm_walkWeight_matrixOfParam_of_bound {par : net.allEdges → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1) (hpar : ∀ e, ‖par e‖ ≤ r) (i j : V) :
    Summable (fun p : net.NetworkWalk i j ↦ ‖net.walkWeight (net.matrixOfParam par) p‖) := by
  let s : ℕ → Set (net.NetworkWalk i j) := fun k ↦ {p | p.length = k}
  have hs_part : ∀ p : net.NetworkWalk i j, ∃! k : ℕ, p ∈ s k :=
    fun p ↦ ⟨p.length, rfl, fun k hk ↦ hk.symm⟩
  rw [summable_partition (fun p ↦ norm_nonneg _) hs_part]
  refine ⟨fun k ↦ (hasSum_fintype _).summable, ?_⟩
  have hbound : ∀ k : ℕ,
      (∑' p : s k, ‖net.walkWeight (net.matrixOfParam par) p.1‖) ≤
        ((Fintype.card V : ℝ) * r) ^ k := by
    intro k
    rw [tsum_fintype]
    let e : s k ≃ ↥(net.toDigraph.finsetWalkLength k i j) :=
      { toFun := fun p ↦ ⟨p.1, (net.toDigraph.mem_finsetWalkLength_iff).mpr p.2⟩
        invFun := fun p ↦ ⟨p.1, (net.toDigraph.mem_finsetWalkLength_iff).mp p.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
    have hcoe : (∑ p : s k, ‖net.walkWeight (net.matrixOfParam par) p.1‖) =
        ∑ p ∈ net.toDigraph.finsetWalkLength k i j,
          ‖net.walkWeight (net.matrixOfParam par) p‖ := by
      rw [← Finset.sum_coe_sort (net.toDigraph.finsetWalkLength k i j)]
      exact Fintype.sum_equiv e (fun p ↦ ‖net.walkWeight (net.matrixOfParam par) p.1‖)
        (fun p ↦ ‖net.walkWeight (net.matrixOfParam par) p.1‖) fun _ ↦ rfl
    rw [hcoe]
    calc (∑ p ∈ net.toDigraph.finsetWalkLength k i j,
            ‖net.walkWeight (net.matrixOfParam par) p‖)
        ≤ ∑ _p ∈ net.toDigraph.finsetWalkLength k i j, r ^ k := by
          refine Finset.sum_le_sum fun p hp ↦ ?_
          have hlen : p.length = k := Digraph.mem_finsetWalkLength_iff.mp hp
          simpa [hlen] using net.norm_walkWeight_matrixOfParam_le p hr0 hpar
      _ = ((net.toDigraph.finsetWalkLength k i j).card : ℝ) * r ^ k := by
          simp [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((Fintype.card V : ℝ) ^ k) * r ^ k := by
          gcongr
          exact_mod_cast net.card_finsetWalkLength_le k i j
      _ = ((Fintype.card V : ℝ) * r) ^ k := (mul_pow _ _ _).symm
  have hgeom : Summable (fun k : ℕ ↦ ((Fintype.card V : ℝ) * r) ^ k) :=
    summable_geometric_of_lt_one (by positivity) hr
  exact Summable.of_nonneg_of_le (fun k ↦ tsum_nonneg fun _ ↦ norm_nonneg _) hbound hgeom

theorem summable_walkWeight_matrixOfParam_of_bound {par : net.allEdges → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1) (hpar : ∀ e, ‖par e‖ ≤ r) (i j : V) :
    Summable (fun p : net.NetworkWalk i j ↦ net.walkWeight (net.matrixOfParam par) p) :=
  (net.summable_norm_walkWeight_matrixOfParam_of_bound hr0 hr hpar i j).of_norm

/-- On any bounded box `∀ e, ‖par e‖ ≤ r` with `|V| * r < 1`, the unconditional sum of walk
weights over all directed walks from `i` to `j` converges to
`closedLoopMatrix (net.matrixOfParam par) j i`. -/
theorem hasSum_walkWeight_matrixOfParam_of_bound {par : net.allEdges → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1) (hpar : ∀ e, ‖par e‖ ≤ r) (i j : V) :
    HasSum (fun p : net.NetworkWalk i j ↦ net.walkWeight (net.matrixOfParam par) p)
      (closedLoopMatrix (net.matrixOfParam par) j i) := by
  have hs := net.summable_walkWeight_matrixOfParam_of_bound hr0 hr hpar i j
  let g : net.NetworkWalk i j → ℕ := fun p ↦ p.length
  let eFib : (Σ k : ℕ, g ⁻¹' {k}) ≃ net.NetworkWalk i j := Equiv.sigmaFiberEquiv g
  have hs_fib : Summable (fun x : Σ k : ℕ, g ⁻¹' {k} ↦
      net.walkWeight (net.matrixOfParam par) x.2.1) :=
    eFib.summable_iff.mpr hs
  have htsum_eq :
      (∑' p : net.NetworkWalk i j, net.walkWeight (net.matrixOfParam par) p) =
        closedLoopMatrix (net.matrixOfParam par) j i := by
    rw [← eFib.tsum_eq]
    change (∑' x : Σ k : ℕ, g ⁻¹' {k}, net.walkWeight (net.matrixOfParam par) x.2.1) = _
    rw [hs_fib.tsum_sigma' fun k ↦ hs_fib.sigma_factor k]
    have hinner : ∀ k : ℕ,
        (∑' p : g ⁻¹' {k}, net.walkWeight (net.matrixOfParam par) p.1) =
          ∑ p ∈ net.toDigraph.finsetWalkLength k i j,
            net.walkWeight (net.matrixOfParam par) p := by
      intro k
      let eSet : g ⁻¹' {k} ≃ ↥(net.toDigraph.finsetWalkLength k i j) :=
        { toFun := fun p ↦ ⟨p.1, (net.toDigraph.mem_finsetWalkLength_iff).mpr
            (Set.mem_singleton_iff.mp p.2)⟩
          invFun := fun p ↦ ⟨p.1, Set.mem_preimage.mpr <| Set.mem_singleton_iff.mpr <|
            (net.toDigraph.mem_finsetWalkLength_iff).mp p.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [← eSet.symm.tsum_eq, tsum_fintype]
      dsimp only [eSet, Equiv.coe_fn_symm_mk]
      rw [Finset.sum_coe_sort]
    simp_rw [hinner]
    have hstab : IsStableMatrix (net.matrixOfParam par) :=
      (net.mem_stableParamSet_iff).mp (net.mem_stableParamSet_of_bound hr0 hr hpar)
    exact (net.closedLoopMatrix_apply_eq_tsum_walkWeight_by_length
      (net.isSupported_matrixOfParam par) hstab i j).symm
  exact htsum_eq ▸ hs.hasSum

theorem closedLoopMatrix_matrixOfParam_apply_eq_tsum_walkWeight_of_bound
    {par : net.allEdges → ℂ} {r : ℝ} (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1)
    (hpar : ∀ e, ‖par e‖ ≤ r) (i j : V) :
    closedLoopMatrix (net.matrixOfParam par) j i =
      ∑' p : net.NetworkWalk i j, net.walkWeight (net.matrixOfParam par) p :=
  (net.hasSum_walkWeight_matrixOfParam_of_bound hr0 hr hpar i j).tsum_eq.symm

theorem summable_norm_walkWeight_matrixOfParam_of_norm_le {par : net.allEdges → ℂ}
    (hpar : ∀ e, ‖par e‖ ≤ polydiscRadius V) (i j : V) :
    Summable (fun p : net.NetworkWalk i j ↦ ‖net.walkWeight (net.matrixOfParam par) p‖) :=
  net.summable_norm_walkWeight_matrixOfParam_of_bound (polydiscRadius_pos V).le
    (card_mul_polydiscRadius_lt_one V) hpar i j

theorem hasSum_walkWeight_matrixOfParam_of_norm_le {par : net.allEdges → ℂ}
    (hpar : ∀ e, ‖par e‖ ≤ polydiscRadius V) (i j : V) :
    HasSum (fun p : net.NetworkWalk i j ↦ net.walkWeight (net.matrixOfParam par) p)
      (closedLoopMatrix (net.matrixOfParam par) j i) :=
  net.hasSum_walkWeight_matrixOfParam_of_bound (polydiscRadius_pos V).le
    (card_mul_polydiscRadius_lt_one V) hpar i j

theorem closedLoopMatrix_matrixOfParam_apply_eq_tsum_walkWeight_of_norm_le
    {par : net.allEdges → ℂ} (hpar : ∀ e, ‖par e‖ ≤ polydiscRadius V) (i j : V) :
    closedLoopMatrix (net.matrixOfParam par) j i =
      ∑' p : net.NetworkWalk i j, net.walkWeight (net.matrixOfParam par) p :=
  (net.hasSum_walkWeight_matrixOfParam_of_norm_le hpar i j).tsum_eq.symm

theorem summable_norm_walkWeight_matrixOfParam_of_norm_lt {par : net.allEdges → ℂ}
    (hpar : ∀ e, ‖par e‖ < polydiscRadius V) (i j : V) :
    Summable (fun p : net.NetworkWalk i j ↦ ‖net.walkWeight (net.matrixOfParam par) p‖) :=
  net.summable_norm_walkWeight_matrixOfParam_of_norm_le (fun e ↦ (hpar e).le) i j

theorem hasSum_walkWeight_matrixOfParam_of_norm_lt {par : net.allEdges → ℂ}
    (hpar : ∀ e, ‖par e‖ < polydiscRadius V) (i j : V) :
    HasSum (fun p : net.NetworkWalk i j ↦ net.walkWeight (net.matrixOfParam par) p)
      (closedLoopMatrix (net.matrixOfParam par) j i) :=
  net.hasSum_walkWeight_matrixOfParam_of_norm_le (fun e ↦ (hpar e).le) i j

theorem closedLoopMatrix_matrixOfParam_apply_eq_tsum_walkWeight_of_norm_lt
    {par : net.allEdges → ℂ} (hpar : ∀ e, ‖par e‖ < polydiscRadius V) (i j : V) :
    closedLoopMatrix (net.matrixOfParam par) j i =
      ∑' p : net.NetworkWalk i j, net.walkWeight (net.matrixOfParam par) p :=
  (net.hasSum_walkWeight_matrixOfParam_of_norm_lt hpar i j).tsum_eq.symm

theorem summable_norm_walkWeight_matrixOfParam_of_pi_norm_le {par : net.allEdges → ℂ}
    (hpar : ‖par‖ ≤ polydiscRadius V) (i j : V) :
    Summable (fun p : net.NetworkWalk i j ↦ ‖net.walkWeight (net.matrixOfParam par) p‖) :=
  net.summable_norm_walkWeight_matrixOfParam_of_norm_le
    (fun e ↦ (norm_le_pi_norm par e).trans hpar) i j

theorem hasSum_walkWeight_matrixOfParam_of_pi_norm_le {par : net.allEdges → ℂ}
    (hpar : ‖par‖ ≤ polydiscRadius V) (i j : V) :
    HasSum (fun p : net.NetworkWalk i j ↦ net.walkWeight (net.matrixOfParam par) p)
      (closedLoopMatrix (net.matrixOfParam par) j i) :=
  net.hasSum_walkWeight_matrixOfParam_of_norm_le
    (fun e ↦ (norm_le_pi_norm par e).trans hpar) i j

/-- Finite set of directed walks from `i` to `j` in `net` having prescribed edge-multiplicity
vector `d : net.allEdges →₀ ℕ`. -/
noncomputable def finsetWalkEdgeCount (i j : V) (d : net.allEdges →₀ ℕ) :
    Finset (net.NetworkWalk i j) := by
  classical
  exact (net.toDigraph.finsetWalkLength (∑ e : net.allEdges, d e) i j).filter
    (fun p ↦ net.walkEdgeCount p = d)

@[simp, grind =]
theorem mem_finsetWalkEdgeCount_iff {i j : V} {d : net.allEdges →₀ ℕ}
    {p : net.NetworkWalk i j} :
    p ∈ net.finsetWalkEdgeCount i j d ↔ net.walkEdgeCount p = d := by
  classical
  simp only [finsetWalkEdgeCount, Finset.mem_filter, Digraph.mem_finsetWalkLength_iff]
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  rw [← net.sum_walkEdgeCount p, h]

/-- Regrouped multivariate power-series `HasSum` for `closedLoopMatrix (net.matrixOfParam par) j i`
over monomial exponents `d : net.allEdges →₀ ℕ` on the polydisc. -/
theorem hasSum_closedLoopMatrix_matrixOfParam_monomial {par : net.allEdges → ℂ} {r : ℝ}
    (hr0 : 0 ≤ r) (hr : (Fintype.card V : ℝ) * r < 1) (hpar : ∀ e, ‖par e‖ ≤ r) (i j : V) :
    HasSum
      (fun d : net.allEdges →₀ ℕ ↦
        ((net.finsetWalkEdgeCount i j d).card : ℂ) * ∏ e : net.allEdges, par e ^ d e)
      (closedLoopMatrix (net.matrixOfParam par) j i) := by
  classical
  have hwalk := net.hasSum_walkWeight_matrixOfParam_of_bound hr0 hr hpar i j
  let f : net.NetworkWalk i j → ℂ := fun p ↦ net.walkWeight (net.matrixOfParam par) p
  let g : net.NetworkWalk i j → (net.allEdges →₀ ℕ) := net.walkEdgeCount
  have hfib : HasSum (fun d : net.allEdges →₀ ℕ ↦ ∑' p : g ⁻¹' {d}, f p)
      (closedLoopMatrix (net.matrixOfParam par) j i) :=
    hwalk.tsum_fiberwise g
  refine hfib.congr_fun fun d ↦ ?_
  let eSet : g ⁻¹' {d} ≃ ↥(net.finsetWalkEdgeCount i j d) :=
    { toFun := fun p ↦ ⟨p.1, (net.mem_finsetWalkEdgeCount_iff).mpr
        (Set.mem_singleton_iff.mp p.2)⟩
      invFun := fun p ↦ ⟨p.1, Set.mem_preimage.mpr <| Set.mem_singleton_iff.mpr <|
        (net.mem_finsetWalkEdgeCount_iff).mp p.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  rw [← eSet.symm.tsum_eq, tsum_fintype]
  dsimp only [eSet, Equiv.coe_fn_symm_mk]
  rw [Finset.sum_coe_sort (net.finsetWalkEdgeCount i j d)]
  have hconst : ∀ p ∈ net.finsetWalkEdgeCount i j d,
      f p = ∏ e : net.allEdges, par e ^ d e := by
    intro p hp
    have hd : net.walkEdgeCount p = d := (net.mem_finsetWalkEdgeCount_iff).mp hp
    simp [f, net.walkWeight_matrixOfParam, hd]
  rw [Finset.sum_congr rfl hconst, Finset.sum_const, nsmul_eq_mul]

end DynamicalNetwork

end PolydiscConvergence

/-! ### 4. Convergent Multivariate Power-Series Coefficient Uniqueness -/

section MultivariatePowerSeries

private lemma powerSeries_coeff_eq_zero_of_tsum_eq_zero {a : ℕ → ℂ} {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ t : ℂ, ‖t‖ < R → Summable (fun k : ℕ ↦ a k * t ^ k))
    (hzero : ∀ t : ℂ, ‖t‖ < R → ∑' k : ℕ, a k * t ^ k = 0) :
    ∀ k : ℕ, a k = 0 := by
  let p := FormalMultilinearSeries.ofScalars ℂ a
  have hball : Metric.ball (0 : ℂ) R ∈ 𝓝 (0 : ℂ) := Metric.ball_mem_nhds 0 hR
  have hev : ∀ᶠ t : ℂ in 𝓝 (0 : ℂ),
      HasSum (fun k : ℕ ↦ t ^ k • p.coeff k) ((0 : ℂ → ℂ) (0 + t)) := by
    filter_upwards [hball] with t ht
    have hnorm : ‖t‖ < R := by simpa [Metric.mem_ball, dist_zero_right] using ht
    have hst : HasSum (fun k : ℕ ↦ a k * t ^ k) 0 := by
      simpa [hzero t hnorm] using (hsumm t hnorm).hasSum
    simpa [p, smul_eq_mul, mul_comm] using hst
  have hp : HasFPowerSeriesAt (0 : ℂ → ℂ) p 0 := hasFPowerSeriesAt_iff.mpr hev
  have hp0 : p = 0 := hp.eq_zero
  have ha0 : a = 0 := (FormalMultilinearSeries.ofScalars_series_eq_zero (𝕜 := ℂ) ℂ).mp hp0
  exact fun k ↦ congrFun ha0 k

private lemma mvPowerSeries_coeff_eq_zero_fin :
    ∀ (m : ℕ) {c : (Fin m →₀ ℕ) → ℂ} {R : ℝ}, 0 < R →
      (∀ z : Fin m → ℂ, (∀ i, ‖z i‖ < R) →
        Summable (fun d : Fin m →₀ ℕ ↦ c d * ∏ i : Fin m, z i ^ d i)) →
      (∀ z : Fin m → ℂ, (∀ i, ‖z i‖ < R) →
        ∑' d : Fin m →₀ ℕ, c d * ∏ i : Fin m, z i ^ d i = 0) →
      ∀ d : Fin m →₀ ℕ, c d = 0
  | 0, c, R, hR, _, hzero, d => by
    have hz : ∀ i : Fin 0, ‖(0 : Fin 0 → ℂ) i‖ < R := fun i ↦ i.elim0
    have h0 := hzero 0 hz
    have htsum : (∑' d' : Fin 0 →₀ ℕ, c d' * ∏ i : Fin 0, (0 : Fin 0 → ℂ) i ^ d' i) = c d := by
      rw [tsum_eq_single d fun d' hd' ↦ absurd (Finsupp.ext fun i ↦ i.elim0) hd']
      simp
    exact htsum.symm.trans h0
  | m + 1, c, R, hR, hsumm, hzero, d => by
    let eSplit : ℕ × (Fin m →₀ ℕ) ≃ (Fin (m + 1) →₀ ℕ) :=
      { toFun := fun p ↦ Finsupp.cons p.1 p.2
        invFun := fun d' ↦ (d' 0, Finsupp.tail d')
        left_inv := fun ⟨k, d'⟩ ↦ Prod.ext (Finsupp.cons_zero k d') (Finsupp.tail_cons k d')
        right_inv := fun d' ↦ Finsupp.cons_tail d' }
    have hprod_cons : ∀ (t : ℂ) (w : Fin m → ℂ) (k : ℕ) (d' : Fin m →₀ ℕ),
        (∏ i : Fin (m + 1), (Fin.cons (α := fun _ ↦ ℂ) t w i) ^ (Finsupp.cons k d' i)) =
          t ^ k * ∏ j : Fin m, w j ^ d' j := by
      intro t w k d'
      rw [Fin.prod_univ_succ]
      simp [Fin.cons_zero, Fin.cons_succ, Finsupp.cons_zero, Finsupp.cons_succ]
    have hinner : ∀ (k : ℕ) (w : Fin m → ℂ), (∀ j, ‖w j‖ < R) →
        Summable (fun d' : Fin m →₀ ℕ ↦ c (Finsupp.cons k d') * ∏ j : Fin m, w j ^ d' j) := by
      intro k w hw
      let t₀ : ℂ := ((R / 2 : ℝ) : ℂ)
      have ht₀_norm : ‖t₀‖ < R := by
        rw [Complex.norm_real, Real.norm_of_nonneg (by positivity)]
        linarith
      have ht₀_ne : t₀ ≠ 0 := Complex.ofReal_ne_zero.mpr (by linarith)
      have hz₀ : ∀ i : Fin (m + 1), ‖Fin.cons (α := fun _ ↦ ℂ) t₀ w i‖ < R :=
        Fin.forall_fin_succ.mpr ⟨ht₀_norm, hw⟩
      have hsum₀ := (eSplit.summable_iff).mpr (hsumm (Fin.cons (α := fun _ ↦ ℂ) t₀ w) hz₀)
      have hfac := hsum₀.prod_factor k
      have hfac' : Summable (fun d' : Fin m →₀ ℕ ↦
          (c (Finsupp.cons k d') * ∏ j : Fin m, w j ^ d' j) * t₀ ^ k) := by
        refine hfac.congr fun d' ↦ ?_
        dsimp only [Function.comp_apply, eSplit, Equiv.coe_fn_mk]
        rw [hprod_cons]
        ring
      exact (summable_mul_right_iff (pow_ne_zero k ht₀_ne)).mp hfac'
    have hslice_zero : ∀ (k : ℕ) (w : Fin m → ℂ), (∀ j, ‖w j‖ < R) →
        ∑' d' : Fin m →₀ ℕ, c (Finsupp.cons k d') * ∏ j : Fin m, w j ^ d' j = 0 := by
      intro k w hw
      let a : ℕ → ℂ := fun k' ↦
        ∑' d' : Fin m →₀ ℕ, c (Finsupp.cons k' d') * ∏ j : Fin m, w j ^ d' j
      have ha_summ : ∀ t : ℂ, ‖t‖ < R → Summable (fun k' : ℕ ↦ a k' * t ^ k') := by
        intro t ht
        have hz : ∀ i : Fin (m + 1), ‖Fin.cons (α := fun _ ↦ ℂ) t w i‖ < R :=
          Fin.forall_fin_succ.mpr ⟨ht, hw⟩
        have hp := (eSplit.summable_iff).mpr (hsumm (Fin.cons (α := fun _ ↦ ℂ) t w) hz)
        have hp' : Summable (fun p : ℕ × (Fin m →₀ ℕ) ↦
            (c (Finsupp.cons p.1 p.2) * ∏ j : Fin m, w j ^ p.2 j) * t ^ p.1) := by
          refine hp.congr fun ⟨k', d'⟩ ↦ ?_
          dsimp only [Function.comp_apply, eSplit, Equiv.coe_fn_mk]
          rw [hprod_cons]
          ring
        refine hp'.prod.congr fun k' ↦ ?_
        exact (hinner k' w hw).tsum_mul_right (t ^ k')
      have ha_zero : ∀ t : ℂ, ‖t‖ < R → ∑' k' : ℕ, a k' * t ^ k' = 0 := by
        intro t ht
        have hz : ∀ i : Fin (m + 1), ‖Fin.cons (α := fun _ ↦ ℂ) t w i‖ < R :=
          Fin.forall_fin_succ.mpr ⟨ht, hw⟩
        have hp := (eSplit.summable_iff).mpr (hsumm (Fin.cons (α := fun _ ↦ ℂ) t w) hz)
        have h0 := hzero (Fin.cons (α := fun _ ↦ ℂ) t w) hz
        rw [← eSplit.tsum_eq] at h0
        have hprod := hp.tsum_prod
        dsimp only [Function.comp_apply] at hprod
        rw [hprod] at h0
        have hrew : (fun k' : ℕ ↦ ∑' d' : Fin m →₀ ℕ,
            c (eSplit (k', d')) *
              ∏ i : Fin (m + 1), Fin.cons (α := fun _ ↦ ℂ) t w i ^ eSplit (k', d') i) =
            fun k' : ℕ ↦ a k' * t ^ k' := by
          ext k'
          have hterm : (fun d' : Fin m →₀ ℕ ↦
              c (eSplit (k', d')) *
                ∏ i : Fin (m + 1), Fin.cons (α := fun _ ↦ ℂ) t w i ^ eSplit (k', d') i) =
              fun d' : Fin m →₀ ℕ ↦
                (c (Finsupp.cons k' d') * ∏ j : Fin m, w j ^ d' j) * t ^ k' := by
            ext d'
            dsimp only [eSplit, Equiv.coe_fn_mk]
            rw [hprod_cons]
            ring
          rw [hterm, (hinner k' w hw).tsum_mul_right]
        rw [hrew] at h0
        exact h0
      exact powerSeries_coeff_eq_zero_of_tsum_eq_zero hR ha_summ ha_zero k
    have hc_cons : ∀ k : ℕ, ∀ d' : Fin m →₀ ℕ, c (Finsupp.cons k d') = 0 := fun k ↦
      mvPowerSeries_coeff_eq_zero_fin m hR (hinner k) (hslice_zero k)
    rw [← Finsupp.cons_tail d]
    exact hc_cons (d 0) (Finsupp.tail d)

/-- **Multivariate convergent power-series coefficient uniqueness**: if a convergent multivariate
power series `∑' d, c d * ∏ i, z i ^ d i` vanishes identically on an open polydisc around `0`
of positive radius `R`, then every coefficient `c d` equals `0`. -/
theorem mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero {ι : Type*} [Fintype ι]
    {c : (ι →₀ ℕ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      Summable (fun d : ι →₀ ℕ ↦ c d * ∏ i : ι, z i ^ d i))
    (hzero : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      ∑' d : ι →₀ ℕ, c d * ∏ i : ι, z i ^ d i = 0) :
    ∀ d : ι →₀ ℕ, c d = 0 := by
  let e : Fin (Fintype.card ι) ≃ ι := (Fintype.equivFin ι).symm
  let Φ : (Fin (Fintype.card ι) →₀ ℕ) ≃ (ι →₀ ℕ) := Finsupp.equivCongrLeft e
  let c' : (Fin (Fintype.card ι) →₀ ℕ) → ℂ := c ∘ Φ
  have hprod : ∀ (w : Fin (Fintype.card ι) → ℂ) (d' : Fin (Fintype.card ι) →₀ ℕ),
      (∏ i : ι, w (e.symm i) ^ (Φ d') i) = ∏ j : Fin (Fintype.card ι), w j ^ d' j := by
    intro w d'
    refine Fintype.prod_equiv e.symm _ _ fun i ↦ ?_
    simp [Φ, Finsupp.equivCongrLeft_apply]
  have hsumm' : ∀ w : Fin (Fintype.card ι) → ℂ, (∀ j, ‖w j‖ < R) →
      Summable (fun d' : Fin (Fintype.card ι) →₀ ℕ ↦
        c' d' * ∏ j : Fin (Fintype.card ι), w j ^ d' j) := by
    intro w hw
    have hw' : ∀ i : ι, ‖w (e.symm i)‖ < R := fun i ↦ hw (e.symm i)
    have hs := (Φ.summable_iff).mpr (hsumm (fun i ↦ w (e.symm i)) hw')
    refine hs.congr fun d' ↦ ?_
    simp only [Function.comp_apply, c']
    rw [hprod]
  have hzero' : ∀ w : Fin (Fintype.card ι) → ℂ, (∀ j, ‖w j‖ < R) →
      ∑' d' : Fin (Fintype.card ι) →₀ ℕ,
        c' d' * ∏ j : Fin (Fintype.card ι), w j ^ d' j = 0 := by
    intro w hw
    have hw' : ∀ i : ι, ‖w (e.symm i)‖ < R := fun i ↦ hw (e.symm i)
    have hz := hzero (fun i ↦ w (e.symm i)) hw'
    rw [← Φ.tsum_eq] at hz
    have hcongr : (fun d' : Fin (Fintype.card ι) →₀ ℕ ↦
        c' d' * ∏ j : Fin (Fintype.card ι), w j ^ d' j) =
        fun d' ↦ c (Φ d') * ∏ i : ι, w (e.symm i) ^ (Φ d') i := by
      ext d'
      simp only [c', Function.comp_apply]
      rw [hprod]
    rw [hcongr]
    exact hz
  intro d
  have hc' := mvPowerSeries_coeff_eq_zero_fin (Fintype.card ι) hR hsumm' hzero' (Φ.symm d)
  simpa [c'] using hc'

/-- Variant of `mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero` assuming norm summability on the
open polydisc. -/
theorem mvPowerSeries_coeff_eq_zero_of_summable_norm_of_tsum_eq_zero
    {ι : Type*} [Fintype ι] {c : (ι →₀ ℕ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      Summable (fun d : ι →₀ ℕ ↦ ‖c d * ∏ i : ι, z i ^ d i‖))
    (hzero : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      ∑' d : ι →₀ ℕ, c d * ∏ i : ι, z i ^ d i = 0) :
    ∀ d : ι →₀ ℕ, c d = 0 :=
  mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero hR (fun z hz ↦ (hsumm z hz).of_norm) hzero

/-- Two convergent multivariate power series with equal sums on an open polydisc around `0` have
identical coefficients. -/
theorem mvPowerSeries_coeff_eq_of_tsum_eq {ι : Type*} [Fintype ι]
    {c₁ c₂ : (ι →₀ ℕ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hsumm₁ : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      Summable (fun d : ι →₀ ℕ ↦ c₁ d * ∏ i : ι, z i ^ d i))
    (hsumm₂ : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      Summable (fun d : ι →₀ ℕ ↦ c₂ d * ∏ i : ι, z i ^ d i))
    (heq : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      ∑' d : ι →₀ ℕ, c₁ d * ∏ i : ι, z i ^ d i =
        ∑' d : ι →₀ ℕ, c₂ d * ∏ i : ι, z i ^ d i) :
    ∀ d : ι →₀ ℕ, c₁ d = c₂ d := by
  have hsub : ∀ d : ι →₀ ℕ, (c₁ d - c₂ d) = 0 := by
    refine mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero hR (fun z hz ↦ ?_) (fun z hz ↦ ?_)
    · simpa [sub_mul] using (hsumm₁ z hz).sub (hsumm₂ z hz)
    · have hts : (∑' d : ι →₀ ℕ, (c₁ d - c₂ d) * ∏ i : ι, z i ^ d i) =
          (∑' d : ι →₀ ℕ, c₁ d * ∏ i : ι, z i ^ d i) -
            ∑' d : ι →₀ ℕ, c₂ d * ∏ i : ι, z i ^ d i := by
        simpa [sub_mul] using (hsumm₁ z hz).tsum_sub (hsumm₂ z hz)
      rw [hts, heq z hz, sub_self]
  exact fun d ↦ sub_eq_zero.mp (hsub d)

/-- If a convergent multivariate power series has at least one nonzero coefficient, then it is
nonzero at some point of every open polydisc around `0` on which it converges. -/
theorem exists_mvPowerSeries_tsum_ne_zero_of_coeff_ne_zero {ι : Type*} [Fintype ι]
    {c : (ι →₀ ℕ) → ℂ} {R : ℝ} (hR : 0 < R)
    (hsumm : ∀ z : ι → ℂ, (∀ i, ‖z i‖ < R) →
      Summable (fun d : ι →₀ ℕ ↦ c d * ∏ i : ι, z i ^ d i))
    (hne : ∃ d : ι →₀ ℕ, c d ≠ 0) :
    ∃ z : ι → ℂ, (∀ i, ‖z i‖ < R) ∧ ∑' d : ι →₀ ℕ, c d * ∏ i : ι, z i ^ d i ≠ 0 := by
  by_contra! hzero
  obtain ⟨d, hd⟩ := hne
  exact hd (mvPowerSeries_coeff_eq_zero_of_tsum_eq_zero hR hsumm hzero d)

end MultivariatePowerSeries

end Papers.arxiv_2309_14892
