module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyu Jing, Markus Meister, "A fast
   algorithm for All-Pairs-Shortest-Paths suitable for neural networks", arXiv:2308.07403,
   https://arxiv.org/abs/2308.07403. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Papers.arxiv_2308_07403.Defs

import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Algebra.GelfandFormula
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Instances.Matrix
import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Unweighted Directed Graphs, Critical Gain, and Exact R-Distance Recovery (`arXiv:2308.07403`)

This module formalizes the unweighted directed graph theory of Zeyu Jing and Markus Meister
(`arXiv:2308.07403`, Abstract, Section 2.1, Section 3.1.1, and Section 3.1.3):

* Combinatorial walk counts `(A^k)_{ij} = N_{ij}^{(k)}` (`paperAdjMatrix_pow_apply`) and bridge to
  `Cslib.Algorithms.ShortestPaths.IsShortestDistances` (`isShortestDistances_unweighted`,
  `unweightedDist_eq_coe_iff`).
* Spectral-radius / critical-gain characterization (`exists_eigenvalue_norm_eq_perronRoot`,
  `summable_smul_pow_iff_lt_criticalGain`, Eq. (18) / `eq:critical-gain`) and Neumann series
  expansion of `Y(γ) = (1 - γ A)⁻¹` (`resolventMatrix_hasSum_of_mul_perronRoot_lt_one`,
  `resolventMatrix_apply_hasSum_walkCount`, Eqs. (4)–(6)).
* Exact global recovery `⌈R_{ij}(γ)⌉ = D_{ij}` for all suitably small `γ > 0`
  (`resolventMatrix_brackets_of_bound`, `exists_gamma_globallyCorrect_unweighted`, Abstract and
  Eqs. (8)–(10)), plus the necessary redundant-path bound `γ < 1 / N_{ij}^{(D_{ij})}`
  (`lt_inv_shortestWalkCount_of_roundedRDist_eq`, Section 3.1.3) and unique-walk exactness
  (`rDist_eq_unweightedDist_of_unique_walk`).
* Formalization-notes counterexamples establishing that literal Eq. (7) (`eq:gamma-max`) is
  insufficient on a 3-vertex acyclic digraph (`counterexample_eq_gamma_max_insufficient`) and
  unsatisfiable on graphs with spectral radius `> 1` (`counterexample_eq_gamma_max_unsatisfiable`),
  and that the strict lower inequality in Eq. (8) (`eq:Y-brackets`) becomes equality on a single
  edge (`counterexample_eq_Y_brackets_strict_lower`).
-/

public section

namespace Papers.arxiv_2308_07403

open Matrix MinTropical Filter

variable {V : Type*}

/-! ### 1. Powers of the adjacency matrix and walk counts (`main.tex:144-167`) -/

/-- Powers of the paper's adjacency matrix count directed walks: `(A ^ k)_{ij} = N_{ij}^{(k)}`,
the number of directed walks of length `k` from `j` to `i` (`main.tex:147`). -/
theorem paperAdjMatrix_pow_apply [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) (i j : V) :
    (paperAdjMatrix G ^ k) i j = (walkCount G k i j : ℝ) := by
  induction k generalizing i j with
  | zero =>
    rw [pow_zero, Matrix.one_apply, walkCount_zero]
    by_cases h : i = j
    · subst h; simp
    · have h' : j ≠ i := Ne.symm h
      simp [h, h']
  | succ k ih =>
    rw [pow_succ, Matrix.mul_apply, walkCount_succ, Nat.cast_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [ih i v, paperAdjMatrix_apply, Nat.cast_mul]
    split_ifs <;> simp

/-- A walk of length `k` from `j` to `i` exists iff `walkCount G k i j > 0`. -/
theorem walkCount_pos_iff_exists_walk [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (k : ℕ) (i j : V) :
    0 < walkCount G k i j ↔
      ∃ l : List V, l.length = k ∧ IsDirectedWalk G j l ∧ l.getLastD j = i := by
  rw [walkCount_eq_card, Finset.card_pos]
  constructor
  · rintro ⟨l, hl⟩
    exact ⟨l, (mem_walksOfLen_iff G).mp hl⟩
  · rintro ⟨l, hlen, hwalk, hlast⟩
    exact ⟨l, (mem_walksOfLen_iff G).mpr ⟨hlen, hwalk, hlast⟩⟩

/-- In the unweighted weight matrix, a valid directed walk has weight equal to its length. -/
theorem intWalkWeight_unweighted_of_isDirectedWalk (G : Digraph V) [DecidableRel G.Adj] :
    ∀ {j : V} {l : List V}, IsDirectedWalk G j l →
      intWalkWeight (unweightedWeightMatrix G) j l = (l.length : WithTop ℕ)
  | j, [], _ => by simp
  | j, v :: l, h => by
    obtain ⟨hstep, hrest⟩ := (isDirectedWalk_cons G j v l).mp h
    rw [intWalkWeight_cons, unweightedWeightMatrix_apply]
    simp only [hstep, ↓reduceIte]
    rw [intWalkWeight_unweighted_of_isDirectedWalk G hrest, List.length_cons]
    norm_cast
    omega

/-- In the unweighted weight matrix, an invalid walk has weight `⊤`. -/
theorem intWalkWeight_unweighted_of_not_isDirectedWalk (G : Digraph V) [DecidableRel G.Adj] :
    ∀ {j : V} {l : List V}, ¬ IsDirectedWalk G j l →
      intWalkWeight (unweightedWeightMatrix G) j l = ⊤
  | j, [], h => absurd ((isDirectedWalk_nil G j).mpr trivial) h
  | j, v :: l, h => by
    rw [isDirectedWalk_cons] at h
    rw [intWalkWeight_cons, unweightedWeightMatrix_apply]
    by_cases hstep : G.Adj j v
    · simp only [hstep, ↓reduceIte]
      have hrest : ¬ IsDirectedWalk G v l := fun hr => h ⟨hstep, hr⟩
      rw [intWalkWeight_unweighted_of_not_isDirectedWalk G hrest]
      exact WithTop.add_top _
    · simp only [hstep, ↓reduceIte]
      exact WithTop.top_add _

/-- Bridge to `Cslib.Algorithms.ShortestPaths.IsShortestDistances` for unweighted digraphs. -/
theorem isShortestDistances_unweighted [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    Cslib.Algorithms.ShortestPaths.IsShortestDistances
      (intTropMatrix (unweightedWeightMatrix G))
      (Matrix.of fun j i => MinTropical.trop (unweightedDist G i j)) := by
  have h := Cslib.Algorithms.ShortestPaths.isShortestDistances_one_add_pow
    (noNegCycle_intTropMatrix (unweightedWeightMatrix G)) le_rfl
  have heq : (Matrix.of fun j i => MinTropical.trop (unweightedDist G i j)) =
      (1 + intTropMatrix (unweightedWeightMatrix G)) ^ (Fintype.card V - 1) := by
    ext j i
    simp [unweightedDist_eq_intDist, intDist_eq_untrop]
  rwa [heq]

/-- Shortest-path distance characterization (`main.tex:166`): `D_{ij} = d` iff there is a walk of
length `d` from `j` to `i` and no shorter walk exists. -/
theorem unweightedDist_eq_coe_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (i j : V) (d : ℕ) :
    unweightedDist G i j = (d : WithTop ℕ) ↔
      0 < walkCount G d i j ∧ ∀ k < d, walkCount G k i j = 0 := by
  have hsd := isShortestDistances_unweighted G j i
  constructor
  · intro hd
    have hpow_ne :
        ((1 + intTropMatrix (unweightedWeightMatrix G)) ^ (Fintype.card V - 1)) j i ≠ 0 := by
      intro h0
      have htop : unweightedDist G i j = ⊤ := by
        rw [unweightedDist_eq_intDist, intDist_eq_untrop, h0, MinTropical.untrop_zero]
      rw [hd] at htop
      exact WithTop.coe_ne_top htop
    rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
        (intTropMatrix (unweightedWeightMatrix G)) (Fintype.card V - 1) j i with
        h0 | ⟨l, _, hlast, hw⟩
    · exact absurd h0 hpow_ne
    · have hwt : intWalkWeight (unweightedWeightMatrix G) j l = (d : WithTop ℕ) := by
        rw [intWalkWeight_eq_untrop, hw, ← intDist_eq_untrop, ← unweightedDist_eq_intDist, hd]
      have hwalk : IsDirectedWalk G j l := by
        by_contra hnot
        rw [intWalkWeight_unweighted_of_not_isDirectedWalk G hnot] at hwt
        exact WithTop.top_ne_coe hwt
      have hlen : l.length = d := by
        rw [intWalkWeight_unweighted_of_isDirectedWalk G hwalk] at hwt
        exact WithTop.coe_injective hwt
      refine ⟨(walkCount_pos_iff_exists_walk G d i j).mpr ⟨l, hlen, hwalk, hlast⟩, ?_⟩
      intro k hk
      by_contra hne
      have hpos : 0 < walkCount G k i j := Nat.pos_of_ne_zero hne
      obtain ⟨l', hl'len, hl'walk, hl'last⟩ :=
        (walkCount_pos_iff_exists_walk G k i j).mp hpos
      have hle : MinTropical.trop (unweightedDist G i j) ≤
          Cslib.Algorithms.ShortestPaths.walkWeight
            (intTropMatrix (unweightedWeightMatrix G)) j l' :=
        hsd.1 ⟨l', hl'last, rfl⟩
      rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, ← intWalkWeight_eq_untrop,
        intWalkWeight_unweighted_of_isDirectedWalk G hl'walk, hl'len, hd] at hle
      exact not_le_of_gt hk (WithTop.coe_le_coe.mp hle)
  · rintro ⟨hpos, hmin⟩
    obtain ⟨l, hlen, hwalk, hlast⟩ := (walkCount_pos_iff_exists_walk G d i j).mp hpos
    have hle : MinTropical.trop (unweightedDist G i j) ≤
        Cslib.Algorithms.ShortestPaths.walkWeight
          (intTropMatrix (unweightedWeightMatrix G)) j l :=
      hsd.1 ⟨l, hlast, rfl⟩
    rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, ← intWalkWeight_eq_untrop,
      intWalkWeight_unweighted_of_isDirectedWalk G hwalk, hlen] at hle
    cases hdist : unweightedDist G i j with
    | top =>
      rw [hdist] at hle
      exact absurd hle (not_le_of_gt (WithTop.coe_lt_top d))
    | coe d' =>
      rw [hdist] at hle
      have hd'_le : d' ≤ d := WithTop.coe_le_coe.mp hle
      have hd'_pos : 0 < walkCount G d' i j := by
        have hpow_ne :
            ((1 + intTropMatrix (unweightedWeightMatrix G)) ^ (Fintype.card V - 1)) j i ≠ 0 := by
          intro h0
          have htop : unweightedDist G i j = ⊤ := by
            rw [unweightedDist_eq_intDist, intDist_eq_untrop, h0, MinTropical.untrop_zero]
          rw [hdist] at htop
          exact WithTop.coe_ne_top htop
        rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
            (intTropMatrix (unweightedWeightMatrix G)) (Fintype.card V - 1) j i with
            h0 | ⟨l', _, hl'last, hw'⟩
        · exact absurd h0 hpow_ne
        · have hwt' : intWalkWeight (unweightedWeightMatrix G) j l' = (d' : WithTop ℕ) := by
            rw [intWalkWeight_eq_untrop, hw', ← intDist_eq_untrop, ← unweightedDist_eq_intDist,
              hdist]
            rfl
          have hl'walk : IsDirectedWalk G j l' := by
            by_contra hnot
            rw [intWalkWeight_unweighted_of_not_isDirectedWalk G hnot] at hwt'
            exact WithTop.top_ne_coe hwt'
          have hl'len : l'.length = d' := by
            rw [intWalkWeight_unweighted_of_isDirectedWalk G hl'walk] at hwt'
            exact WithTop.coe_injective hwt'
          exact (walkCount_pos_iff_exists_walk G d' i j).mpr ⟨l', hl'len, hl'walk, hl'last⟩
      have hd_eq : d' = d := by
        by_contra hne
        have hlt : d' < d := lt_of_le_of_ne hd'_le hne
        exact (Nat.ne_of_gt hd'_pos) (hmin d' hlt)
      rw [hd_eq]
      rfl

/-- A pair `(j, i)` has infinite unweighted distance iff there is no walk of any length from
`j` to `i`. -/
theorem unweightedDist_eq_top_iff [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (i j : V) :
    unweightedDist G i j = ⊤ ↔ ∀ k : ℕ, walkCount G k i j = 0 := by
  constructor
  · intro htop k
    by_contra hne
    have hpos : 0 < walkCount G k i j := Nat.pos_of_ne_zero hne
    obtain ⟨l, hlen, hwalk, hlast⟩ := (walkCount_pos_iff_exists_walk G k i j).mp hpos
    have hsd := isShortestDistances_unweighted G j i
    have hle : MinTropical.trop (unweightedDist G i j) ≤
        Cslib.Algorithms.ShortestPaths.walkWeight
          (intTropMatrix (unweightedWeightMatrix G)) j l :=
      hsd.1 ⟨l, hlast, rfl⟩
    rw [← MinTropical.untrop_le_iff, MinTropical.untrop_trop, ← intWalkWeight_eq_untrop,
      intWalkWeight_unweighted_of_isDirectedWalk G hwalk, hlen, htop] at hle
    exact not_le_of_gt (WithTop.coe_lt_top k) hle
  · intro hall
    cases hdist : unweightedDist G i j with
    | top => rfl
    | coe d =>
      have hpos := ((unweightedDist_eq_coe_iff G i j d).mp hdist).1
      exact absurd (hall d) (Nat.ne_of_gt hpos)

/-- Every finite unweighted shortest-path distance is at most `|V| - 1`. -/
theorem unweightedDist_le_card_sub_one [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {i j : V} {d : ℕ}
    (hd : unweightedDist G i j = (d : WithTop ℕ)) :
    d ≤ Fintype.card V - 1 := by
  have hpow_ne :
      ((1 + intTropMatrix (unweightedWeightMatrix G)) ^ (Fintype.card V - 1)) j i ≠ 0 := by
    intro h0
    have htop : unweightedDist G i j = ⊤ := by
      rw [unweightedDist_eq_intDist, intDist_eq_untrop, h0, MinTropical.untrop_zero]
    rw [hd] at htop
    exact WithTop.coe_ne_top htop
  rcases Cslib.Algorithms.ShortestPaths.exists_walk_of_one_add_pow
      (intTropMatrix (unweightedWeightMatrix G)) (Fintype.card V - 1) j i with
      h0 | ⟨l, hlen, _, hw⟩
  · exact absurd h0 hpow_ne
  · have hwt : intWalkWeight (unweightedWeightMatrix G) j l = (d : WithTop ℕ) := by
      rw [intWalkWeight_eq_untrop, hw, ← intDist_eq_untrop, ← unweightedDist_eq_intDist, hd]
    have hwalk : IsDirectedWalk G j l := by
      by_contra hnot
      rw [intWalkWeight_unweighted_of_not_isDirectedWalk G hnot] at hwt
      exact WithTop.top_ne_coe hwt
    rw [intWalkWeight_unweighted_of_isDirectedWalk G hwalk] at hwt
    exact (WithTop.coe_injective hwt).symm.trans_le hlen

/-- Every vertex has distance `0` to itself. -/
@[simp]
theorem unweightedDist_self [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (i : V) :
    unweightedDist G i i = (0 : WithTop ℕ) := by
  change unweightedDist G i i = ((0 : ℕ) : WithTop ℕ)
  rw [unweightedDist_eq_coe_iff]
  exact ⟨by simp, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- If `maxOutDeg G = 0`, then `G` has no edges and `maxFiniteUnweightedDist G = 0`. -/
theorem maxFiniteUnweightedDist_eq_zero_of_maxOutDeg_eq_zero [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] (hΔ : maxOutDeg G = 0) :
    maxFiniteUnweightedDist G = 0 := by
  have hnoedge : ∀ u v, ¬ G.Adj u v := by
    intro u v huv
    have hcard := outDeg_le_maxOutDeg G u
    rw [hΔ] at hcard
    have hpos : 0 < (Finset.univ.filter fun w => G.Adj u w).card :=
      Finset.card_pos.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ v, huv⟩⟩
    omega
  rw [maxFiniteUnweightedDist_eq_sup]
  apply Nat.eq_zero_of_le_zero
  refine Finset.sup_le fun p _ => ?_
  cases hdist : unweightedDist G p.1 p.2 with
  | top => simp
  | coe d =>
    obtain ⟨hpos, _⟩ := (unweightedDist_eq_coe_iff G p.1 p.2 d).mp hdist
    obtain ⟨l, hlen, hwalk, _⟩ := (walkCount_pos_iff_exists_walk G d p.1 p.2).mp hpos
    cases l with
    | nil =>
      have hd0 : d = 0 := hlen.symm
      subst hd0
      simp
    | cons v l' =>
      exact absurd ((isDirectedWalk_cons G p.2 v l').mp hwalk).1 (hnoedge p.2 v)

/-! ### 2. Spectral radius, critical gain, and Neumann series (Eqs. (4)–(6), (18)) -/

/-- Transposition preserves `Matrix.perronRoot`. -/
theorem perronRoot_transpose_eq [Fintype V] (A : Matrix V V ℝ) :
    Matrix.perronRoot Aᵀ = Matrix.perronRoot A := by
  classical
  have hspec : spectrum ℂ (Aᵀ.map Complex.ofReal : Matrix V V ℂ) =
      spectrum ℂ (A.map Complex.ofReal : Matrix V V ℂ) := by
    ext z
    simp only [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det]
    have htr : (algebraMap ℂ (Matrix V V ℂ) z - Aᵀ.map Complex.ofReal) =
        (algebraMap ℂ (Matrix V V ℂ) z - A.map Complex.ofReal)ᵀ := by
      ext i j
      simp only [Matrix.sub_apply, Matrix.transpose_apply, Matrix.map_apply,
        Matrix.algebraMap_eq_diagonal, Matrix.diagonal_apply]
      by_cases h : i = j
      · subst h; simp
      · have h' : j ≠ i := Ne.symm h
        simp [h, h']
    rw [htr, Matrix.det_transpose]
  rw [Matrix.perronRoot_def, Matrix.perronRoot_def,
    spectralRadius_eq_of_unital, spectralRadius_eq_of_unital, hspec]

/-- Scaling homogeneity of `Matrix.perronRoot` for nonnegative scalars `γ ≥ 0`. -/
theorem perronRoot_smul_of_nonneg [Fintype V] (A : Matrix V V ℝ) {γ : ℝ} (hγ : 0 ≤ γ) :
    Matrix.perronRoot (γ • A) = γ * Matrix.perronRoot A := by
  classical
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius, Matrix.perronRoot_eq_gelfandRadius]
  have hmap : ((γ • A).map Complex.ofReal : Matrix V V ℂ) =
      (γ : ℂ) • (A.map Complex.ofReal : Matrix V V ℂ) := by
    ext i j
    simp
  rw [hmap, gelfandRadius_smul, Complex.norm_real, Real.norm_of_nonneg hγ]

/-- Every complex eigenvalue `μ` of `A` satisfies `‖μ‖ ≤ Matrix.perronRoot A`. -/
theorem norm_le_perronRoot_of_hasEigenvalue [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ) :
    ‖μ‖ ≤ Matrix.perronRoot A := by
  have hspec_lin : μ ∈ spectrum ℂ (Matrix.toLin' (A.map Complex.ofReal)) :=
    (Module.End.hasEigenvalue_iff_mem_spectrum).mp hμ
  have hspec : μ ∈ spectrum ℂ (A.map Complex.ofReal : Matrix V V ℂ) := by
    have heq : spectrum ℂ (Matrix.toLinAlgEquiv' (A.map Complex.ofReal)) =
        spectrum ℂ (A.map Complex.ofReal : Matrix V V ℂ) :=
      AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := V)) (A.map Complex.ofReal)
    rw [← heq]
    exact hspec_lin
  have hle : (‖μ‖₊ : ENNReal) ≤ spectralRadius ℂ (A.map Complex.ofReal : Matrix V V ℂ) := by
    rw [spectralRadius_eq_of_unital]
    exact le_iSup₂ (f := fun k (_ : k ∈ spectrum ℂ (A.map Complex.ofReal : Matrix V V ℂ)) =>
      (‖k‖₊ : ENNReal)) μ hspec
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hle
  have hreal := ENNReal.toReal_mono ENNReal.ofReal_ne_top hle
  simpa [ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg A)] using hreal

/-- On a nonempty finite vertex set, `Matrix.perronRoot A` is attained as `‖μ‖` for an actual
complex eigenvalue `μ` of `A` (`main.tex:316`). -/
theorem exists_eigenvalue_norm_eq_perronRoot [Fintype V] [DecidableEq V] [Nonempty V]
    (A : Matrix V V ℝ) :
    ∃ μ : ℂ, Module.End.HasEigenvalue (Matrix.toLin' (A.map Complex.ofReal)) μ ∧
      ‖μ‖ = Matrix.perronRoot A := by
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  obtain ⟨μ, hμ, hnorm⟩ := spectrum.exists_nnNorm_eq_spectralRadius (A.map Complex.ofReal)
  have hspec_lin : μ ∈ spectrum ℂ (Matrix.toLin' (A.map Complex.ofReal)) := by
    have heq : spectrum ℂ (Matrix.toLinAlgEquiv' (A.map Complex.ofReal)) =
        spectrum ℂ (A.map Complex.ofReal : Matrix V V ℂ) :=
      AlgEquiv.spectrum_eq (Matrix.toLinAlgEquiv' (R := ℂ) (n := V)) (A.map Complex.ofReal)
    change μ ∈ spectrum ℂ (Matrix.toLinAlgEquiv' (A.map Complex.ofReal))
    rwa [heq]
  refine ⟨μ, (Module.End.hasEigenvalue_iff_mem_spectrum).mpr hspec_lin, ?_⟩
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hnorm
  have hreal := congrArg ENNReal.toReal hnorm
  simpa [ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg A)] using hreal

/-- For an entrywise nonnegative matrix `A` on a nonempty vertex set, `Matrix.perronRoot A` is
itself a real nonnegative eigenvalue with a nonzero nonnegative eigenvector (Perron–Frobenius). -/
theorem exists_nonneg_eigenvector_perronRoot [Fintype V] [Nonempty V]
    {A : Matrix V V ℝ} (hA : ∀ i j, 0 ≤ A i j) :
    ∃ v : V → ℝ, 0 ≤ v ∧ v ≠ 0 ∧ A *ᵥ v = Matrix.perronRoot A • v := by
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hAv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hA
  have hr : r = Matrix.perronRoot A := by
    rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot] at hspec
    have hreal := congrArg ENNReal.toReal hspec
    simpa [ENNReal.toReal_ofReal hr0, ENNReal.toReal_ofReal (Matrix.perronRoot_nonneg A)] using
      hreal.symm
  exact ⟨v, hv0, hvne, hr ▸ hAv⟩

/-- Complexification commutes with matrix powers. -/
private lemma map_ofReal_pow [Fintype V] [DecidableEq V] (M : Matrix V V ℝ) (k : ℕ) :
    (M.map Complex.ofReal : Matrix V V ℂ) ^ k = (M ^ k).map Complex.ofReal := by
  induction k with
  | zero =>
    ext i j
    by_cases h : i = j <;> simp [h]
  | succ k ih =>
    rw [pow_succ, pow_succ, ih]
    ext i j
    simp [Matrix.mul_apply]

/-- General Neumann series theorem: whenever `Matrix.perronRoot M < 1`, `1 - M` is invertible and
`∑' k, M ^ k = (1 - M)⁻¹`. -/
theorem neumann_hasSum_of_perronRoot_lt_one [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (hρ : Matrix.perronRoot M < 1) :
    IsUnit (1 - M) ∧ HasSum (fun k : ℕ => M ^ k) (1 - M)⁻¹ := by
  obtain ⟨C, _, ρ, ⟨hρ0, hρ1⟩, hbound⟩ := Matrix.exists_norm_pow_le_of_perronRoot_lt hρ
  have hsummable_entry : ∀ i j : V, Summable (fun k : ℕ => (M ^ k) i j) := by
    intro i j
    have hdom : Summable (fun k : ℕ => C * ρ ^ k) :=
      (summable_geometric_of_lt_one hρ0.le hρ1).mul_left C
    exact Summable.of_norm_bounded hdom fun k => by
      simpa [Real.norm_eq_abs] using hbound k i j
  have hsummable : Summable (fun k : ℕ => M ^ k) :=
    Pi.summable.mpr fun i => Pi.summable.mpr fun j => hsummable_entry i j
  let S : Matrix V V ℝ := ∑' k : ℕ, M ^ k
  have hS_hasSum : HasSum (fun k : ℕ => M ^ k) S := hsummable.hasSum
  have hMS : M * S = ∑' k : ℕ, M ^ (k + 1) := by
    have hcont : Continuous (fun X : Matrix V V ℝ => M * X) := continuous_const.mul continuous_id
    have hmap := hS_hasSum.map (AddMonoidHom.mulLeft M) hcont
    exact (hmap.congr_fun fun k => by
      change M ^ (k + 1) = M * M ^ k
      exact pow_succ' M k).tsum_eq.symm
  have hS_split : S = 1 + M * S := by
    have h := hsummable.tsum_eq_zero_add
    rw [pow_zero, ← hMS] at h
    exact h
  have hmul_left : (1 - M) * S = 1 := by
    rw [sub_mul, one_mul]
    calc S - M * S = (1 + M * S) - M * S := by rw [← hS_split]
      _ = 1 := add_sub_cancel_right 1 (M * S)
  have hSM : S * M = ∑' k : ℕ, M ^ (k + 1) := by
    have hcont : Continuous (fun X : Matrix V V ℝ => X * M) := continuous_id.mul continuous_const
    have hmap := hS_hasSum.map (AddMonoidHom.mulRight M) hcont
    exact (hmap.congr_fun fun k => by
      change M ^ (k + 1) = M ^ k * M
      exact pow_succ M k).tsum_eq.symm
  have hmul_right : S * (1 - M) = 1 := by
    rw [mul_sub, mul_one, hSM, ← hMS]
    calc S - M * S = (1 + M * S) - M * S := by rw [← hS_split]
      _ = 1 := add_sub_cancel_right 1 (M * S)
  have hunit : IsUnit (1 - M) := ⟨⟨1 - M, S, hmul_left, hmul_right⟩, rfl⟩
  have hinv : (1 - M)⁻¹ = S := Matrix.inv_eq_right_inv hmul_left
  exact ⟨hunit, hinv ▸ hS_hasSum⟩

/-- Conversely, if `M ^ k → 0` as `k → ∞`, then `Matrix.perronRoot M < 1`. -/
theorem perronRoot_lt_one_of_tendsto_pow_zero [Fintype V] [DecidableEq V]
    {M : Matrix V V ℝ} (htend : Tendsto (fun k : ℕ => M ^ k) atTop (nhds 0)) :
    Matrix.perronRoot M < 1 := by
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  let ε : ℝ := ((Fintype.card V : ℝ) + 1)⁻¹
  have hε : 0 < ε := inv_pos.mpr (by positivity)
  have hentry : ∀ p : V × V, ∀ᶠ k : ℕ in atTop, |(M ^ k) p.1 p.2| < ε := by
    intro p
    have hlim : Tendsto (fun k : ℕ => (M ^ k) p.1 p.2) atTop (nhds 0) :=
      (tendsto_pi_nhds.mp (tendsto_pi_nhds.mp htend p.1) p.2)
    simpa [Real.dist_eq, sub_zero] using Metric.tendsto_nhds.mp hlim ε hε
  obtain ⟨N, hN⟩ := eventually_atTop.mp (eventually_all.mpr hentry)
  have hnorm_lt : ‖(M.map Complex.ofReal : Matrix V V ℂ) ^ (N + 1)‖ < 1 := by
    have hbound : (Fintype.card V : ℝ) * ε < 1 := by
      dsimp [ε]
      rw [← div_eq_mul_inv, div_lt_one (by positivity)]
      linarith
    refine lt_of_le_of_lt ?_ hbound
    rw [map_ofReal_pow, Matrix.linfty_opNorm_def]
    have hnn : (0 : ℝ) ≤ (Fintype.card V : ℝ) * ε := by positivity
    have hsup :
        (Finset.univ.sup fun i : V =>
          ∑ j : V, ‖(((M ^ (N + 1)).map Complex.ofReal : Matrix V V ℂ) i j)‖₊) ≤
        ((Fintype.card V : ℝ) * ε).toNNReal := by
      refine Finset.sup_le fun i _ => ?_
      rw [← NNReal.coe_le_coe, NNReal.coe_sum, Real.coe_toNNReal _ hnn]
      calc ∑ j : V, ‖(((M ^ (N + 1)).map Complex.ofReal : Matrix V V ℂ) i j)‖
          = ∑ j : V, |(M ^ (N + 1)) i j| := by
            refine Finset.sum_congr rfl fun j _ => ?_
            simp [Complex.norm_real, Real.norm_eq_abs]
        _ ≤ ∑ _j : V, ε :=
            Finset.sum_le_sum fun j _ => (hN (N + 1) (Nat.le_succ N) (i, j)).le
        _ = (Fintype.card V : ℝ) * ε := by simp [Finset.sum_const, nsmul_eq_mul]
    calc ↑(Finset.univ.sup fun i : V =>
            ∑ j : V, ‖(((M ^ (N + 1)).map Complex.ofReal : Matrix V V ℂ) i j)‖₊)
        ≤ (((Fintype.card V : ℝ) * ε).toNNReal : ℝ) := NNReal.coe_le_coe.mpr hsup
      _ = (Fintype.card V : ℝ) * ε := Real.coe_toNNReal _ hnn
  rw [Matrix.perronRoot_eq_gelfandRadius]
  calc gelfandRadius (M.map Complex.ofReal : Matrix V V ℂ)
      ≤ ‖(M.map Complex.ofReal : Matrix V V ℂ) ^ (N + 1)‖ ^ ((N + 1 : ℕ) : ℝ)⁻¹ :=
        gelfandRadius_le_norm_pow _ (Nat.succ_ne_zero N)
    _ < 1 :=
        Real.rpow_lt_one (norm_nonneg _) hnorm_lt
          (inv_pos.mpr (Nat.cast_pos.mpr (Nat.succ_pos N)))

/-- Exact critical-gain threshold (Section 3.1.1, Eq. (18) / `eq:critical-gain`,
`main.tex:307-311`): for any real square matrix `A` with positive spectral radius `λ_max > 0` and
`γ > 0`, the Neumann series `∑ (γ A)^k` converges iff `γ < γ_c = 1 / λ_max`. -/
theorem summable_smul_pow_iff_lt_criticalGain [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) (hρ : 0 < Matrix.perronRoot A) {γ : ℝ} (hγ : 0 < γ) :
    Summable (fun k : ℕ => (γ • A) ^ k) ↔ γ < criticalGain A := by
  have hlt_iff : Matrix.perronRoot (γ • A) < 1 ↔ γ < criticalGain A := by
    rw [perronRoot_smul_of_nonneg A hγ.le, criticalGain_eq_inv_perronRoot, ← one_div,
      lt_div_iff₀ hρ]
  rw [← hlt_iff]
  constructor
  · intro hsum
    exact perronRoot_lt_one_of_tendsto_pow_zero hsum.tendsto_atTop_zero
  · intro hlt
    exact (neumann_hasSum_of_perronRoot_lt_one hlt).2.summable

/-- Neumann series expansion (Eqs. (4)–(5), `main.tex:152-155`): whenever `0 ≤ γ` and
`γ * perronRoot A < 1`, the matrix `1 - γ A` is invertible and `∑' k, γ^k A^k = (1 - γ A)⁻¹`. -/
theorem resolventMatrix_hasSum_of_mul_perronRoot_lt_one [Fintype V] [DecidableEq V]
    (A : Matrix V V ℝ) {γ : ℝ} (hγ : 0 ≤ γ) (hbound : γ * Matrix.perronRoot A < 1) :
    IsUnit (1 - γ • A) ∧ HasSum (fun k : ℕ => γ ^ k • A ^ k) (resolventMatrix A γ) := by
  have hρ : Matrix.perronRoot (γ • A) < 1 := by
    rwa [perronRoot_smul_of_nonneg A hγ]
  obtain ⟨hunit, hsum⟩ := neumann_hasSum_of_perronRoot_lt_one hρ
  refine ⟨hunit, ?_⟩
  rw [resolventMatrix_eq_inv]
  simpa [smul_pow] using hsum

/-- Entrywise walk-count series expansion (Eq. (6) / `eq:Y-series`, `main.tex:160`):
`Y_{ij}(γ) = ∑' k, N_{ij}^{(k)} γ^k`. -/
theorem resolventMatrix_apply_hasSum_walkCount [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ : 0 ≤ γ)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1) (i j : V) :
    HasSum (fun k : ℕ => (walkCount G k i j : ℝ) * γ ^ k)
      (resolventMatrix (paperAdjMatrix G) γ i j) := by
  have hsum := (resolventMatrix_hasSum_of_mul_perronRoot_lt_one (paperAdjMatrix G) hγ hbound).2
  have hentry := Pi.hasSum.mp (Pi.hasSum.mp hsum i) j
  refine hentry.congr_fun fun k => ?_
  simp only [Matrix.smul_apply, smul_eq_mul, paperAdjMatrix_pow_apply]
  ring

/-- Unreachable pairs have zero resolvent entry `Y_{ij}(γ) = 0`. -/
theorem resolventMatrix_apply_eq_zero_of_unweightedDist_eq_top [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ : 0 ≤ γ)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1)
    {i j : V} (htop : unweightedDist G i j = ⊤) :
    resolventMatrix (paperAdjMatrix G) γ i j = 0 := by
  have hsum := resolventMatrix_apply_hasSum_walkCount G hγ hbound i j
  have hall := (unweightedDist_eq_top_iff G i j).mp htop
  have hzero : HasSum (fun k : ℕ => (walkCount G k i j : ℝ) * γ ^ k) 0 := by
    have hf : (fun k : ℕ => (walkCount G k i j : ℝ) * γ ^ k) = fun _ => (0 : ℝ) := by
      ext k; simp [hall k]
    rw [hf]
    exact hasSum_zero
  exact hsum.unique hzero

/-- Spectral radius bound by maximum out-degree: `λ_max(A) ≤ Δ_out(G)` (`main.tex:319`). -/
theorem perronRoot_paperAdjMatrix_le_maxOutDeg [Fintype V]
    (G : Digraph V) [DecidableRel G.Adj] :
    Matrix.perronRoot (paperAdjMatrix G) ≤ (maxOutDeg G : ℝ) := by
  classical
  rw [paperAdjMatrix_eq_transpose, perronRoot_transpose_eq]
  let _ : NormedRing (Matrix V V ℂ) := Matrix.linftyOpNormedRing
  let _ : NormedAlgebra ℂ (Matrix V V ℂ) := Matrix.linftyOpNormedAlgebra
  rw [Matrix.perronRoot_eq_gelfandRadius]
  refine (gelfandRadius_le_norm _).trans ?_
  rw [Matrix.linfty_opNorm_def]
  have hsup :
      (Finset.univ.sup fun i : V =>
        ∑ j : V, ‖((G.adjMatrix ℝ).map Complex.ofReal : Matrix V V ℂ) i j‖₊) ≤
      (maxOutDeg G : NNReal) := by
    refine Finset.sup_le fun i _ => ?_
    have hsum_eq :
        (∑ j : V, ‖((G.adjMatrix ℝ).map Complex.ofReal : Matrix V V ℂ) i j‖₊) =
        ((Finset.univ.filter fun j => G.Adj i j).card : NNReal) := by
      rw [Finset.card_filter, Nat.cast_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Matrix.map_apply, Digraph.adjMatrix_apply]
      split_ifs <;> simp
    rw [hsum_eq]
    exact_mod_cast outDeg_le_maxOutDeg G i
  exact_mod_cast hsup

/-! ### 3. Main unweighted APSP recovery theorem (Abstract, Eqs. (8)–(10), Section 3.1.3) -/

/-- Pure real-analysis ceiling lemma: if `0 < γ < 1` and `γ^d ≤ y < γ^{d - 1}`, then
`⌈log y / log γ⌉ = d` (holds for all `d : ℕ`, including `d = 0`). -/
theorem ceil_div_log_eq_of_brackets {γ y : ℝ} {d : ℕ}
    (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hlo : γ ^ (d : ℤ) ≤ y) (hhi : y < γ ^ ((d : ℤ) - 1)) :
    ⌈Real.log y / Real.log γ⌉ = (d : ℤ) := by
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hy_pos : 0 < y := lt_of_lt_of_le (zpow_pos hγ0 _) hlo
  have hlog_lo : (d : ℝ) * Real.log γ ≤ Real.log y := by
    have h := Real.log_le_log (zpow_pos hγ0 _) hlo
    simpa [Real.log_zpow] using h
  have hlog_hi : Real.log y < ((d : ℝ) - 1) * Real.log γ := by
    have h := Real.log_lt_log hy_pos hhi
    simpa [Real.log_zpow] using h
  rw [Int.ceil_eq_iff]
  constructor
  · rw [lt_div_iff_of_neg hlogγ_neg]
    simpa using hlog_hi
  · rw [div_le_iff_of_neg hlogγ_neg]
    simpa using hlog_lo

/-- Sharp explicit recovery theorem for unweighted directed graphs (Abstract, Eqs. (8)–(10),
`main.tex:83,178,190`): for every `γ > 0` satisfying `γ * (Δ^{d_max} + Δ) < 1`, the resolvent
`Y(γ) = (1 - γ A)⁻¹` exists and satisfies `γ^{D_{ij}} ≤ Y_{ij}(γ) < γ^{D_{ij} - 1}` and
`⌈R_{ij}(γ)⌉ = D_{ij}` for every reachable pair `(j, i)`. -/
theorem resolventMatrix_brackets_of_bound [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ}
    (hγ0 : 0 < γ)
    (hγ_bound :
      γ * ((maxOutDeg G : ℝ) ^ maxFiniteUnweightedDist G + (maxOutDeg G : ℝ)) < 1) :
    IsUnit (1 - γ • paperAdjMatrix G) ∧
      (∀ i j : V, ∀ d : ℕ, unweightedDist G i j = (d : WithTop ℕ) →
        γ ^ (d : ℤ) ≤ resolventMatrix (paperAdjMatrix G) γ i j ∧
          resolventMatrix (paperAdjMatrix G) γ i j < γ ^ ((d : ℤ) - 1) ∧
          roundedRDist (paperAdjMatrix G) γ i j = (d : ℤ)) := by
  set Δ : ℕ := maxOutDeg G
  set Dmax : ℕ := maxFiniteUnweightedDist G
  have hγ1 : γ < 1 := by
    rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
    · have hD0 : Dmax = 0 := maxFiniteUnweightedDist_eq_zero_of_maxOutDeg_eq_zero G hΔ0
      rw [hΔ0, hD0] at hγ_bound
      simpa using hγ_bound
    · have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
      have hpow1 : (1 : ℝ) ≤ (Δ : ℝ) ^ Dmax := one_le_pow₀ hΔ1
      nlinarith
  have hγΔ : (Δ : ℝ) * γ < 1 := by
    rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
    · simp [hΔ0]
    · have hΔ1 : (1 : ℝ) ≤ (Δ : ℝ) := by exact_mod_cast hΔpos
      have hpow1 : (1 : ℝ) ≤ (Δ : ℝ) ^ Dmax := one_le_pow₀ hΔ1
      nlinarith
  have hρ_bound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1 := by
    have hle := perronRoot_paperAdjMatrix_le_maxOutDeg G
    nlinarith
  refine ⟨(resolventMatrix_hasSum_of_mul_perronRoot_lt_one (paperAdjMatrix G) hγ0.le hρ_bound).1,
    ?_⟩
  intro i j d hd
  have hsum := resolventMatrix_apply_hasSum_walkCount G hγ0.le hρ_bound i j
  obtain ⟨hpos_d, hzero_lt⟩ := (unweightedDist_eq_coe_iff G i j d).mp hd
  have hnonneg_term : ∀ k : ℕ, 0 ≤ (walkCount G k i j : ℝ) * γ ^ k :=
    fun k => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le k)
  -- Step 1: Lower bound γ ^ d ≤ Y_{ij}(γ).
  have hlo : γ ^ (d : ℤ) ≤ resolventMatrix (paperAdjMatrix G) γ i j := by
    have h1 : (1 : ℝ) ≤ (walkCount G d i j : ℝ) := by exact_mod_cast hpos_d
    calc γ ^ (d : ℤ) = γ ^ d := zpow_natCast γ d
      _ = 1 * γ ^ d := (one_mul _).symm
      _ ≤ (walkCount G d i j : ℝ) * γ ^ d := mul_le_mul_of_nonneg_right h1 (pow_nonneg hγ0.le d)
      _ ≤ ∑' k : ℕ, (walkCount G k i j : ℝ) * γ ^ k :=
          hsum.summable.le_tsum d (fun k _ => hnonneg_term k)
      _ = resolventMatrix (paperAdjMatrix G) γ i j := hsum.tsum_eq
  -- Step 2: Upper bound Y_{ij}(γ) < γ ^ (d - 1).
  have hhi : resolventMatrix (paperAdjMatrix G) γ i j < γ ^ ((d : ℤ) - 1) := by
    have hsplit : ∑' k : ℕ, (walkCount G k i j : ℝ) * γ ^ k =
        ∑' m : ℕ, (walkCount G (m + d) i j : ℝ) * γ ^ (m + d) := by
      have h := hsum.summable.sum_add_tsum_nat_add d
      have hpre : ∑ k ∈ Finset.range d, (walkCount G k i j : ℝ) * γ ^ k = 0 := by
        refine Finset.sum_eq_zero fun k hk => ?_
        rw [hzero_lt k (Finset.mem_range.mp hk)]
        simp
      rw [hpre, zero_add] at h
      exact h.symm
    have hgeom : HasSum (fun m : ℕ => ((Δ : ℝ) * γ) ^ d * ((Δ : ℝ) * γ) ^ m)
        (((Δ : ℝ) * γ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹) :=
      (hasSum_geometric_of_lt_one (by positivity) hγΔ).mul_left _
    have hshift_summable :
        Summable (fun m : ℕ => (walkCount G (m + d) i j : ℝ) * γ ^ (m + d)) :=
      (summable_nat_add_iff d).mpr hsum.summable
    have hle_geom : resolventMatrix (paperAdjMatrix G) γ i j ≤
        ((Δ : ℝ) * γ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ := by
      rw [← hsum.tsum_eq, hsplit, ← hgeom.tsum_eq]
      refine hshift_summable.tsum_le_tsum (fun m => ?_) hgeom.summable
      have hwc : (walkCount G (m + d) i j : ℝ) ≤ (Δ : ℝ) ^ (m + d) := by
        exact_mod_cast walkCount_le_maxOutDeg_pow G (m + d) i j
      calc (walkCount G (m + d) i j : ℝ) * γ ^ (m + d)
          ≤ (Δ : ℝ) ^ (m + d) * γ ^ (m + d) :=
            mul_le_mul_of_nonneg_right hwc (pow_nonneg hγ0.le _)
        _ = ((Δ : ℝ) * γ) ^ (m + d) := (mul_pow _ _ _).symm
        _ = ((Δ : ℝ) * γ) ^ d * ((Δ : ℝ) * γ) ^ m := by rw [pow_add, mul_comm]
    have hΔd_le : (Δ : ℝ) ^ d ≤ (Δ : ℝ) ^ Dmax := by
      have hd_le : d ≤ Dmax := le_maxFiniteUnweightedDist G hd
      rcases Nat.eq_zero_or_pos Δ with hΔ0 | hΔpos
      · have hD0 : Dmax = 0 := maxFiniteUnweightedDist_eq_zero_of_maxOutDeg_eq_zero G hΔ0
        have hd0 : d = 0 := Nat.eq_zero_of_le_zero (hD0 ▸ hd_le)
        simp [hΔ0, hD0, hd0]
      · exact pow_le_pow_right₀ (by exact_mod_cast hΔpos) hd_le
    have hstrict : ((Δ : ℝ) * γ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ < γ ^ ((d : ℤ) - 1) := by
      have h1m : 0 < 1 - (Δ : ℝ) * γ := sub_pos.mpr hγΔ
      have hγd : 0 < γ ^ d := pow_pos hγ0 d
      have hzpow : γ ^ ((d : ℤ) - 1) = γ ^ d * γ⁻¹ := by
        rw [zpow_sub₀ hγ0.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
      rw [hzpow, mul_pow, mul_assoc]
      have hkey : (Δ : ℝ) ^ d * γ < 1 - (Δ : ℝ) * γ := by
        have h1 : γ * ((Δ : ℝ) ^ d + (Δ : ℝ)) < 1 := by
          have hle : γ * ((Δ : ℝ) ^ d + (Δ : ℝ)) ≤ γ * ((Δ : ℝ) ^ Dmax + (Δ : ℝ)) := by
            gcongr
          exact lt_of_le_of_lt hle hγ_bound
        linarith
      have hdiv : (Δ : ℝ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ < γ⁻¹ := by
        rw [show γ⁻¹ = 1 / γ from (one_div γ).symm, lt_div_iff₀ hγ0]
        calc (Δ : ℝ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹ * γ
            = ((Δ : ℝ) ^ d * γ) / (1 - (Δ : ℝ) * γ) := by ring
          _ < 1 := (div_lt_one h1m).mpr hkey
      calc (Δ : ℝ) ^ d * (γ ^ d * (1 - (Δ : ℝ) * γ)⁻¹)
          = γ ^ d * ((Δ : ℝ) ^ d * (1 - (Δ : ℝ) * γ)⁻¹) := by ring
        _ < γ ^ d * γ⁻¹ := mul_lt_mul_of_pos_left hdiv hγd
    exact lt_of_le_of_lt hle_geom hstrict
  refine ⟨hlo, hhi, ?_⟩
  rw [roundedRDist_eq_ceil, rDist_eq_div_log]
  exact ceil_div_log_eq_of_brackets hγ0 hγ1 hlo hhi

/-- **Abstract Main Theorem (`main.tex:83,190`)**: for every finite directed graph `G`, there exists
a threshold `γ₀ > 0` such that for all `γ ∈ (0, γ₀)`, `1 - γ A` is invertible and the rounded
R-distance equals the exact all-pairs shortest-path distance matrix globally across `G`. -/
theorem exists_gamma_globallyCorrect_unweighted [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] :
    ∃ γ₀ : ℝ, 0 < γ₀ ∧ ∀ γ ∈ Set.Ioo (0 : ℝ) γ₀,
      IsUnit (1 - γ • paperAdjMatrix G) ∧ IsGloballyCorrectUnweighted G γ := by
  let B : ℝ := (maxOutDeg G : ℝ) ^ maxFiniteUnweightedDist G + (maxOutDeg G : ℝ) + 1
  have hB_pos : 0 < B := by positivity
  refine ⟨B⁻¹, inv_pos.mpr hB_pos, fun γ ⟨hγ0, hγ_lt⟩ => ?_⟩
  have hγ_bound :
      γ * ((maxOutDeg G : ℝ) ^ maxFiniteUnweightedDist G + (maxOutDeg G : ℝ)) < 1 := by
    have h1 : γ * B < 1 := by
      rw [← one_div, lt_div_iff₀ hB_pos] at hγ_lt
      exact hγ_lt
    have hle : (maxOutDeg G : ℝ) ^ maxFiniteUnweightedDist G + (maxOutDeg G : ℝ) ≤ B := by
      dsimp [B]; linarith
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left hle hγ0.le) h1
  obtain ⟨hunit, hbr⟩ := resolventMatrix_brackets_of_bound G hγ0 hγ_bound
  exact ⟨hunit, (isGloballyCorrectUnweighted_iff G γ).mpr fun i j d hd => (hbr i j d hd).2.2⟩

/-- **Necessary redundant-path bound (Section 3.1.3, `main.tex:339-341`)**: if `0 < γ < 1` is below
the critical gain and `⌈R_{ij}(γ)⌉ = D_{ij}`, then `γ < 1 / N_{ij}^{(D_{ij})}`. -/
theorem lt_inv_shortestWalkCount_of_roundedRDist_eq [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1)
    {i j : V} {d : ℕ} (hd : unweightedDist G i j = (d : WithTop ℕ))
    (hceil : roundedRDist (paperAdjMatrix G) γ i j = (d : ℤ)) :
    γ < ((walkCount G d i j : ℝ))⁻¹ := by
  have hsum := resolventMatrix_apply_hasSum_walkCount G hγ0.le hbound i j
  have hpos_d : 0 < walkCount G d i j := ((unweightedDist_eq_coe_iff G i j d).mp hd).1
  have hwc_pos : (0 : ℝ) < (walkCount G d i j : ℝ) := by exact_mod_cast hpos_d
  have hY_ge : (walkCount G d i j : ℝ) * γ ^ d ≤ resolventMatrix (paperAdjMatrix G) γ i j := by
    rw [← hsum.tsum_eq]
    exact hsum.summable.le_tsum d fun k _ => mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hγ0.le k)
  have hY_pos : 0 < resolventMatrix (paperAdjMatrix G) γ i j :=
    lt_of_lt_of_le (mul_pos hwc_pos (pow_pos hγ0 d)) hY_ge
  rw [roundedRDist_eq_ceil, Int.ceil_eq_iff, rDist_eq_div_log] at hceil
  have hlogγ_neg : Real.log γ < 0 := Real.log_neg hγ0 hγ1
  have hlog_lt : Real.log (resolventMatrix (paperAdjMatrix G) γ i j) <
      ((d : ℝ) - 1) * Real.log γ := by
    have h1 := hceil.1
    rw [lt_div_iff_of_neg hlogγ_neg] at h1
    simpa using h1
  have hY_lt : resolventMatrix (paperAdjMatrix G) γ i j < γ ^ ((d : ℤ) - 1) := by
    have hlog_eq : Real.log (γ ^ ((d : ℤ) - 1)) = ((d : ℝ) - 1) * Real.log γ := by
      simp [Real.log_zpow]
    rw [← hlog_eq] at hlog_lt
    exact (Real.log_lt_log_iff hY_pos (zpow_pos hγ0 _)).mp hlog_lt
  have hprod_lt : (walkCount G d i j : ℝ) * γ ^ d < γ ^ d * γ⁻¹ := by
    have hzpow : γ ^ ((d : ℤ) - 1) = γ ^ d * γ⁻¹ := by
      rw [zpow_sub₀ hγ0.ne', zpow_natCast, zpow_one, div_eq_mul_inv]
    exact lt_of_le_of_lt hY_ge (hzpow ▸ hY_lt)
  have hlt : γ * (walkCount G d i j : ℝ) < 1 := by
    have h1 : (walkCount G d i j : ℝ) < γ⁻¹ := by
      have hγd : 0 < γ ^ d := pow_pos hγ0 d
      nlinarith
    have h2 := mul_lt_mul_of_pos_left h1 hγ0
    simpa [mul_inv_cancel₀ hγ0.ne'] using h2
  rw [← one_div, lt_div_iff₀ hwc_pos]
  exact hlt

/-- Exact R-distance on unique-walk pairs (e.g., directed trees, Section 3.1.3): if there is
exactly one walk of any length from `j` to `i`, namely of length `d`, then `Y_{ij}(γ) = γ^d` and
`R_{ij}(γ) = d` identically for every `γ ∈ (0, 1)` below the critical gain. -/
theorem rDist_eq_unweightedDist_of_unique_walk [Fintype V] [DecidableEq V]
    (G : Digraph V) [DecidableRel G.Adj] {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hbound : γ * Matrix.perronRoot (paperAdjMatrix G) < 1)
    {i j : V} {d : ℕ}
    (hone : walkCount G d i j = 1) (hother : ∀ k ≠ d, walkCount G k i j = 0) :
    resolventMatrix (paperAdjMatrix G) γ i j = γ ^ d ∧
      rDist (paperAdjMatrix G) γ i j = (d : ℝ) := by
  have hsum := resolventMatrix_apply_hasSum_walkCount G hγ0.le hbound i j
  have hsingle : HasSum (fun k : ℕ => (walkCount G k i j : ℝ) * γ ^ k) (γ ^ d) := by
    have h := hasSum_ite_eq d (γ ^ d)
    refine h.congr_fun fun k => ?_
    by_cases hk : k = d
    · subst hk; simp [hone]
    · simp [hk, hother k hk]
  have hY : resolventMatrix (paperAdjMatrix G) γ i j = γ ^ d := hsum.unique hsingle
  refine ⟨hY, ?_⟩
  rw [rDist_eq_div_log, hY, Real.log_pow]
  have hlog_ne : Real.log γ ≠ 0 := (Real.log_neg hγ0 hγ1).ne
  field_simp [hlog_ne]

/-! ### 4. Formalization-notes counterexamples for literal Eqs. (7)–(8) (`main.tex:172,178`) -/

/-- The 3-vertex acyclic directed graph `0 → 1`, `1 → 2`, `0 → 2` used to test Eq. (7)
(`eq:gamma-max`). -/
def dagThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)

instance instDecidableRelDagThree : DecidableRel dagThreeDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 2) ∨ (u = 0 ∧ v = 2)))

private lemma paperAdjMatrix_dagThree_apply (i j : Fin 3) :
    paperAdjMatrix dagThreeDigraph i j =
      if (j = 0 ∧ i = 1) ∨ (j = 1 ∧ i = 2) ∨ (j = 0 ∧ i = 2) then 1 else 0 := by
  rw [paperAdjMatrix_apply]
  rfl

/-- **Formalization note counterexample (Eq. (7) / `eq:gamma-max`, `main.tex:172,178,190`)**:
on the 3-vertex acyclic digraph `0 → 1`, `1 → 2`, `0 → 2` at `γ = 3 / 4`, we have `0 < γ < 1`,
`λ_max(A) = 0`, and `γ < 1 / N_{ij}^{(k)}` for all `i, j, k` with `N_{ij}^{(k)} > 0` (since
`N_{ij}^{(k)} ≤ 1` everywhere), yet `D_{2,0} = 1`, `Y_{2,0}(3/4) = 21/16 ≥ (3/4)^{1-1}`, and
`⌈R_{2,0}(3/4)⌉ ≠ 1`. -/
theorem counterexample_eq_gamma_max_insufficient :
    let G := dagThreeDigraph
    let A := paperAdjMatrix G
    let γ : ℝ := 3 / 4
    0 < γ ∧ γ < 1 ∧ Matrix.perronRoot A = 0 ∧
      (∀ i j : Fin 3, ∀ k : ℕ, 0 < walkCount G k i j → γ < (walkCount G k i j : ℝ)⁻¹) ∧
      unweightedDist G 2 0 = (1 : WithTop ℕ) ∧
      resolventMatrix A γ 2 0 = 21 / 16 ∧
      γ ^ ((1 : ℤ) - 1) ≤ resolventMatrix A γ 2 0 ∧
      roundedRDist A γ 2 0 ≠ (1 : ℤ) := by
  intro G A γ
  have hA3 : A ^ 3 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, pow_succ, Matrix.mul_apply, Fin.sum_univ_three, paperAdjMatrix_dagThree_apply]
  have hA_pow_zero : ∀ k ≥ 3, A ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hA3, zero_mul]
  have hρ0 : Matrix.perronRoot A = 0 := by
    let _ : NormedRing (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin 3) (Fin 3) ℂ) := Matrix.linftyOpNormedAlgebra
    rw [Matrix.perronRoot_eq_gelfandRadius]
    apply le_antisymm _ (gelfandRadius_nonneg _)
    have hmap3 : (A.map Complex.ofReal : Matrix (Fin 3) (Fin 3) ℂ) ^ 3 = 0 := by
      rw [map_ofReal_pow, hA3]
      ext i j; simp
    calc gelfandRadius (A.map Complex.ofReal : Matrix (Fin 3) (Fin 3) ℂ)
        ≤ ‖(A.map Complex.ofReal : Matrix (Fin 3) (Fin 3) ℂ) ^ 3‖ ^ ((3 : ℕ) : ℝ)⁻¹ :=
          gelfandRadius_le_norm_pow _ (by norm_num)
      _ = 0 := by rw [hmap3, norm_zero, Real.zero_rpow (by norm_num)]
  have hwc_le_one : ∀ i j : Fin 3, ∀ k : ℕ, walkCount G k i j ≤ 1 := by
    intro i j k
    by_cases hk : k ≥ 3
    · have h0 : (walkCount G k i j : ℝ) = 0 := by
        rw [← paperAdjMatrix_pow_apply, hA_pow_zero k hk, Matrix.zero_apply]
      have h0' : walkCount G k i j = 0 := by exact_mod_cast h0
      omega
    · interval_cases k
      · rw [walkCount_zero]; split_ifs <;> omega
      · have h1 : (walkCount G 1 i j : ℝ) ≤ 1 := by
          rw [← paperAdjMatrix_pow_apply, pow_one]
          fin_cases i <;> fin_cases j <;> simp [G, paperAdjMatrix_dagThree_apply]
        exact_mod_cast h1
      · have h2 : (walkCount G 2 i j : ℝ) ≤ 1 := by
          rw [← paperAdjMatrix_pow_apply]
          fin_cases i <;> fin_cases j <;>
            simp [G, pow_two, Matrix.mul_apply, Fin.sum_univ_three, paperAdjMatrix_dagThree_apply]
        exact_mod_cast h2
  have hY20 : resolventMatrix A γ 2 0 = 21 / 16 := by
    have hsum := (resolventMatrix_hasSum_of_mul_perronRoot_lt_one A (γ := γ) (by norm_num [γ])
      (by rw [hρ0]; norm_num)).2
    have hfin : HasSum (fun k : ℕ => γ ^ k • A ^ k) (1 + γ • A + γ ^ 2 • A ^ 2) := by
      have h : HasSum (fun k : ℕ => γ ^ k • A ^ k) (∑ k ∈ Finset.range 3, γ ^ k • A ^ k) :=
        hasSum_sum_of_ne_finset_zero fun k hk => by
          rw [Finset.mem_range, not_lt] at hk
          rw [hA_pow_zero k hk, smul_zero]
      simpa [Finset.sum_range_succ] using h
    have hYeq : resolventMatrix A γ = 1 + γ • A + γ ^ 2 • A ^ 2 := hsum.unique hfin
    rw [hYeq]
    simp [A, G, γ, pow_two, Matrix.mul_apply, Fin.sum_univ_three, paperAdjMatrix_dagThree_apply]
    norm_num
  have hdist20 : unweightedDist G 2 0 = (1 : WithTop ℕ) := by
    change unweightedDist G 2 0 = ((1 : ℕ) : WithTop ℕ)
    rw [unweightedDist_eq_coe_iff]
    refine ⟨?_, fun k hk => ?_⟩
    · have h1 : (walkCount G 1 2 0 : ℝ) = 1 := by
        rw [← paperAdjMatrix_pow_apply, pow_one, paperAdjMatrix_dagThree_apply]
        simp
      have h1' : walkCount G 1 2 0 = 1 := by exact_mod_cast h1
      omega
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [walkCount_zero]
  have hceil_ne : roundedRDist A γ 2 0 ≠ (1 : ℤ) := by
    intro hceil
    rw [roundedRDist_eq_ceil, Int.ceil_eq_iff, rDist_eq_div_log, hY20] at hceil
    have hlogγ_neg : Real.log γ < 0 := Real.log_neg (by norm_num) (by norm_num)
    have hlog21_pos : 0 < Real.log (21 / 16 : ℝ) := Real.log_pos (by norm_num)
    have hdiv_neg : Real.log (21 / 16 : ℝ) / Real.log γ < 0 :=
      div_neg_of_pos_of_neg hlog21_pos hlogγ_neg
    have hgt0 : (0 : ℝ) < Real.log (21 / 16 : ℝ) / Real.log γ := by simpa using hceil.1
    linarith
  refine ⟨by norm_num, by norm_num, hρ0, ?_, hdist20, hY20, ?_, hceil_ne⟩
  · intro i j k hpos
    have hle := hwc_le_one i j k
    have heq1 : walkCount G k i j = 1 := by omega
    rw [heq1]
    norm_num [γ]
  · rw [hY20]
    norm_num [γ]

/-- The 2-vertex single-edge directed graph `0 → 1`. -/
def singleEdgeDigraph : Digraph (Fin 2) where
  Adj u v := u = 0 ∧ v = 1

instance instDecidableRelSingleEdge : DecidableRel singleEdgeDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable (u = 0 ∧ v = 1))

private lemma paperAdjMatrix_singleEdge_apply (i j : Fin 2) :
    paperAdjMatrix singleEdgeDigraph i j = if j = 0 ∧ i = 1 then 1 else 0 := by
  rw [paperAdjMatrix_apply]
  rfl

/-- **Formalization note counterexample (strict lower bound in Eq. (8) / `eq:Y-brackets`,
`main.tex:178`)**: on the 2-vertex directed edge `0 → 1`, for every `γ ∈ (0, 1)`, `D_{1,0} = 1`
and `Y_{1,0}(γ) = γ^1` identically, so the strict lower inequality `γ^{D_{1,0}} < Y_{1,0}(γ)`
fails (while the non-strict bracket and rounded identity `⌈R_{1,0}(γ)⌉ = 1` still hold). -/
theorem counterexample_eq_Y_brackets_strict_lower {γ : ℝ} (hγ0 : 0 < γ) (hγ1 : γ < 1) :
    let G := singleEdgeDigraph
    let A := paperAdjMatrix G
    unweightedDist G 1 0 = (1 : WithTop ℕ) ∧
      resolventMatrix A γ 1 0 = γ ^ (1 : ℤ) ∧
      ¬ (γ ^ (1 : ℤ) < resolventMatrix A γ 1 0) ∧
      roundedRDist A γ 1 0 = (1 : ℤ) := by
  intro G A
  have hA2 : A ^ 2 = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, G, pow_two, Matrix.mul_apply, paperAdjMatrix_singleEdge_apply]
  have hA_pow_zero : ∀ k ≥ 2, A ^ k = 0 := by
    intro k hk
    obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hk
    rw [pow_add, hA2, zero_mul]
  have hρ0 : Matrix.perronRoot A = 0 := by
    let _ : NormedRing (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedRing
    let _ : NormedAlgebra ℂ (Matrix (Fin 2) (Fin 2) ℂ) := Matrix.linftyOpNormedAlgebra
    rw [Matrix.perronRoot_eq_gelfandRadius]
    apply le_antisymm _ (gelfandRadius_nonneg _)
    have hmap2 : (A.map Complex.ofReal : Matrix (Fin 2) (Fin 2) ℂ) ^ 2 = 0 := by
      rw [map_ofReal_pow, hA2]
      ext i j; simp
    calc gelfandRadius (A.map Complex.ofReal : Matrix (Fin 2) (Fin 2) ℂ)
        ≤ ‖(A.map Complex.ofReal : Matrix (Fin 2) (Fin 2) ℂ) ^ 2‖ ^ ((2 : ℕ) : ℝ)⁻¹ :=
          gelfandRadius_le_norm_pow _ (by norm_num)
      _ = 0 := by rw [hmap2, norm_zero, Real.zero_rpow (by norm_num)]
  have hY10 : resolventMatrix A γ 1 0 = γ ^ (1 : ℤ) := by
    have hsum := (resolventMatrix_hasSum_of_mul_perronRoot_lt_one A (γ := γ) hγ0.le
      (by rw [hρ0]; norm_num)).2
    have hfin : HasSum (fun k : ℕ => γ ^ k • A ^ k) (1 + γ • A) := by
      have h : HasSum (fun k : ℕ => γ ^ k • A ^ k) (∑ k ∈ Finset.range 2, γ ^ k • A ^ k) :=
        hasSum_sum_of_ne_finset_zero fun k hk => by
          rw [Finset.mem_range, not_lt] at hk
          rw [hA_pow_zero k hk, smul_zero]
      simpa [Finset.sum_range_succ] using h
    have hYeq : resolventMatrix A γ = 1 + γ • A := hsum.unique hfin
    rw [hYeq]
    simp [A, G, paperAdjMatrix_singleEdge_apply]
  have hdist10 : unweightedDist G 1 0 = (1 : WithTop ℕ) := by
    change unweightedDist G 1 0 = ((1 : ℕ) : WithTop ℕ)
    rw [unweightedDist_eq_coe_iff]
    refine ⟨?_, fun k hk => ?_⟩
    · have h1 : (walkCount G 1 1 0 : ℝ) = 1 := by
        rw [← paperAdjMatrix_pow_apply, pow_one, paperAdjMatrix_singleEdge_apply]
        simp
      have h1' : walkCount G 1 1 0 = 1 := by exact_mod_cast h1
      omega
    · have hk0 : k = 0 := by omega
      subst hk0
      simp [walkCount_zero]
  have hceil : roundedRDist A γ 1 0 = (1 : ℤ) := by
    rw [roundedRDist_eq_ceil, rDist_eq_div_log, hY10, zpow_one]
    have hlog_ne : Real.log γ ≠ 0 := (Real.log_neg hγ0 hγ1).ne
    rw [div_self hlog_ne]
    norm_num
  exact ⟨hdist10, hY10, by rw [hY10]; exact lt_irrefl _, hceil⟩

/-- The 3-vertex undirected path graph `0 ↔ 1 ↔ 2` (`λ_max = √2 > 1`). -/
def pathThreeDigraph : Digraph (Fin 3) where
  Adj u v := (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)

instance instDecidableRelPathThree : DecidableRel pathThreeDigraph.Adj :=
  fun u v => inferInstanceAs (Decidable
    ((u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1)))

private lemma pathThree_adj_iff (u v : Fin 3) :
    pathThreeDigraph.Adj u v ↔
      (u = 0 ∧ v = 1) ∨ (u = 1 ∧ v = 0) ∨ (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) :=
  Iff.rfl

/-- **Formalization note counterexample (unsatisfiability of literal Eq. (7) / `eq:gamma-max`,
`main.tex:172`)**: on the 3-vertex undirected path `0 ↔ 1 ↔ 2`, `N_{1,1}^{(2m)} = 2^m` grows
exponentially, so no `γ > 0` satisfies `γ < 1 / N_{ij}^{(k)}` for all `i, j, k` (whereas
`exists_gamma_globallyCorrect_unweighted` still yields exact global recovery on this graph). -/
theorem counterexample_eq_gamma_max_unsatisfiable :
    (∀ m : ℕ, walkCount pathThreeDigraph (2 * m) 1 1 = 2 ^ m) ∧
      ¬ ∃ γ : ℝ, 0 < γ ∧
        ∀ i j : Fin 3, ∀ k : ℕ,
          0 < walkCount pathThreeDigraph k i j → γ < (walkCount pathThreeDigraph k i j : ℝ)⁻¹ := by
  have hcount : ∀ m : ℕ, walkCount pathThreeDigraph (2 * m) 1 1 = 2 ^ m := by
    intro m
    induction m with
    | zero => simp [walkCount_zero]
    | succ m ih =>
      have hstep : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      rw [hstep, walkCount_succ, Fin.sum_univ_three]
      have h0 : walkCount pathThreeDigraph (2 * m + 1) 1 0 =
          walkCount pathThreeDigraph (2 * m) 1 1 := by
        rw [walkCount_succ, Fin.sum_univ_three]
        simp [pathThree_adj_iff]
      have h2 : walkCount pathThreeDigraph (2 * m + 1) 1 2 =
          walkCount pathThreeDigraph (2 * m) 1 1 := by
        rw [walkCount_succ, Fin.sum_univ_three]
        simp [pathThree_adj_iff]
      simp only [pathThree_adj_iff, Fin.isValue]
      norm_num
      rw [h0, h2, ih, pow_succ]
      ring
  refine ⟨hcount, ?_⟩
  rintro ⟨γ, hγ0, hall⟩
  obtain ⟨m, hm⟩ := exists_nat_gt γ⁻¹
  have h2m : (m : ℝ) < (2 : ℝ) ^ m := by
    have : m < 2 ^ m := Nat.lt_two_pow_self
    exact_mod_cast this
  have hbound : γ < ((2 : ℝ) ^ m)⁻¹ := by
    have hpos : 0 < walkCount pathThreeDigraph (2 * m) 1 1 := by
      rw [hcount m]; positivity
    have h := hall 1 1 (2 * m) hpos
    rw [hcount m] at h
    simpa using h
  have h2pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hmul : γ * (2 : ℝ) ^ m < 1 := by
    rw [← one_div, lt_div_iff₀ h2pos] at hbound
    exact hbound
  have hinv_lt : (2 : ℝ) ^ m < γ⁻¹ := by
    rw [← one_div, lt_div_iff₀ hγ0, mul_comm]
    exact hmul
  linarith

end Papers.arxiv_2308_07403
