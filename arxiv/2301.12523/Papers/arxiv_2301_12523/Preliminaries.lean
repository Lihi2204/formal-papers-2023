module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Ousmane Ndiaye, Peter Arnaud Kidoudou, and Hervé Tale Kalachi, "Generalized Subspace Subcodes in
the Rank Metric", arXiv:2301.12523 (v2), https://arxiv.org/abs/2301.12523. Original paper
copyright (c) 2023 the authors, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.InformationTheory.Coding.Gabidulin
public import PaperLib.InformationTheory.Coding.LinearizedGabidulin
public import Mathlib.Topology.MetricSpace.Defs
public import TauCeti.InformationTheory.Coding.EuclideanDual
public import TauCeti.InformationTheory.Coding.MinimumDistance.Basic
public import TauCeti.InformationTheory.Coding.Puncture.Basic

import PaperLib.InformationTheory.Coding.GabidulinDual
import PaperLib.InformationTheory.Coding.SingletonBound
import Mathlib.LinearAlgebra.Dimension.Domain
import TauCeti.InformationTheory.Coding.Duality
import TauCeti.InformationTheory.Coding.Elementary.Basic
import TauCeti.InformationTheory.Coding.Elementary.MinimumDistance
import TauCeti.InformationTheory.Coding.MinimumDistance.Operations

/-!
# Preliminaries on Rank-Metric Codes, Puncturing, Shortening, and Duality

This module formalizes Section 2 of Ndiaye--Kidoudou--Kalachi (*Generalized
Subspace Subcodes in the Rank Metric*, `arXiv:2301.12523v2`) on canonical `PaperLib`
(`RankMetric.*`) and `TauCeti` (`TauCeti.LinearCode`, `TauCeti.puncture`, `TauCeti.shorten`,
`Set.hammingMinDist`) carriers:

1. **Rank metric space and minimum rank distance**:
   - `rankMetricSpace`: explicit `MetricSpace (ι → L)` induced by `RankMetric.vectorRankDist`.
   - `rankWeight_eq_rank_extMatrix`: coordinate-matrix characterization of `RankMetric.rankWeight`
     with respect to any `F`-basis of `L`.
   - `setRankMinDist`: minimum rank distance of an arbitrary code `C : Set (ι → L)` built on
     `RankMetric.vectorRankDist`, proved equal to `RankMetric.rankMinDist` on `L`-linear codes
     (`setRankMinDist_coe_linearCode`) and to `RankMetric.minRankDist` under basis coordinate
     expansion (`setRankMinDist_eq_minRankDist_basisCoordMatrix`).
2. **Rank Singleton bound and Maximum Rank Distance (MRD) codes**:
   - `natCard_le_pow_min_setRankMinDist` and `natCard_linearCode_le_pow_min_rankMinDist`:
     the nonlinear and linear rank Singleton bounds
     $|C| \le |F|^{\min(m(n - d + 1),\, n(m - d + 1))}$.
   - `IsMRD`, `isMRD_linear_iff_of_le`, `isMRD_iff_matrix_isMRD`: vector MRD codes, linear
     characterization $k + d = n + 1$ for $n \le m$, bridge to matrix `RankMetric.IsMRD`, and
     positive/negative witnesses (`isMRD_top_fin_one`, `not_isMRD_span_single_fin_two`).
3. **Punctured and shortened codes and duality**:
   - `card_compl_eq_sub`, `finrank_puncture_compl_bounds`,
     `hammingMinDist_le_hammingMinDist_puncture_compl_add`, `finrank_puncture_compl_eq`,
     `hammingMinDist_puncture_compl_le`, `hammingMinDist_puncture_compl_le_of_finrank_eq`,
     and `exists_hammingMinDist_lt_hammingMinDist_puncture_compl`.
   - `finrank_shorten_compl_bounds`, `hammingMinDist_le_hammingMinDist_shorten_compl`.
   - `euclideanDual_puncture_compl`, `euclideanDual_shorten_compl`.
   - `exists_puncture_shorten_witness`: joint non-vacuity witness on a `[3, 2, 2]`
     single-parity-check code.

## Main declarations

* `rankMetricSpace`, `rankMetricSpace_dist`, `rankWeight_eq_rank_extMatrix`
* `setRankMinDist`, `setRankMinDist_coe_linearCode`, `setRankMinDist_submodule_eq_sInf_rankWeight`
* `natCard_le_pow_min_setRankMinDist`, `natCard_linearCode_le_pow_min_rankMinDist`, `IsMRD`,
  `isMRD_linear_iff_of_le`, `isMRD_iff_matrix_isMRD`
* `finrank_puncture_compl_bounds`, `hammingMinDist_le_hammingMinDist_puncture_compl_add`,
  `hammingMinDist_puncture_compl_le`, `exists_hammingMinDist_lt_hammingMinDist_puncture_compl`,
  `finrank_shorten_compl_bounds`, `hammingMinDist_le_hammingMinDist_shorten_compl`,
  `euclideanDual_puncture_compl`, `euclideanDual_shorten_compl`,
  `exists_puncture_shorten_witness`

## Source correspondence

* `Geralized_suspace_subcode.tex` (`arXiv:2301.12523v2`),
  Section 2, lines 161–219, including `\label{shorpunct}`.

## Formalization notes

* In Section 2.2 (lines 195–199), the proposition for puncturing states $d - |\mathcal{I}| \le d'
  \le d$ without restricting $|\mathcal{I}|$. When $|\mathcal{I}| \ge d$, $d'$ can strictly exceed
  $d$ (counterexample `exists_hammingMinDist_lt_hammingMinDist_puncture_compl`); the repaired upper
  bound holds under $|\mathcal{I}| < d$ (`hammingMinDist_puncture_compl_le`) or dimension
  preservation (`hammingMinDist_puncture_compl_le_of_finrank_eq`).
* In Section 2.2 (lines 207–211), $d \le d'$ for shortening requires the shortened code to be
  nonzero (`hammingMinDist_le_hammingMinDist_shorten_compl`).
-/

public section

namespace Papers.arxiv_2301_12523

/-! ### 1. Rank Metric Space and Set-Level Minimum Rank Distance -/

section RankMetricSpace

/-- Explicit `MetricSpace` structure on `ι → L` induced by `RankMetric.vectorRankDist F L`
(non-instance witness so it does not conflict with other metrics on `ι → L`). -/
@[instance_reducible]
noncomputable def rankMetricSpace (F : Type*) [Field F] (L : Type*) [Field L] [Algebra F L]
    (ι : Type*) [Finite ι] : MetricSpace (ι → L) :=
  @MetricSpace.ofDistTopology (ι → L) ⊥ (fun x y ↦ (RankMetric.vectorRankDist F L x y : ℝ))
    (fun x ↦ by simp)
    (fun x y ↦ by rw [RankMetric.vectorRankDist_comm])
    (fun x y z ↦ by exact_mod_cast RankMetric.vectorRankDist_triangle F L x y z)
    (fun s ↦ by
      refine ⟨fun _ x hx ↦ ⟨1, zero_lt_one, fun y hy ↦ ?_⟩, fun _ ↦ trivial⟩
      have h0 : RankMetric.vectorRankDist F L x y = 0 := Nat.lt_one_iff.mp (by exact_mod_cast hy)
      exact (RankMetric.vectorRankDist_eq_zero_iff F L x y).mp h0 ▸ hx)
    (fun x y h ↦ (RankMetric.vectorRankDist_eq_zero_iff F L x y).mp (by exact_mod_cast h))

/-- Evaluation of the distance function of `rankMetricSpace`. -/
theorem rankMetricSpace_dist (F : Type*) [Field F] (L : Type*) [Field L] [Algebra F L]
    (ι : Type*) [Finite ι] (x y : ι → L) :
    (rankMetricSpace F L ι).dist x y = RankMetric.vectorRankDist F L x y := by
  unfold rankMetricSpace; rfl

/-- Coordinate-matrix characterization of rank weight (Section 2.1 Definition, lines 164–165):
with respect to any `F`-basis `B` of `L`, `RankMetric.rankWeight F L x` equals the matrix rank
of `RankMetric.extMatrix F L B x`. -/
theorem rankWeight_eq_rank_extMatrix {F L ι κ : Type*} [Field F] [Field L] [Algebra F L]
    [Fintype ι] [Finite κ] (B : Module.Basis κ F L) (x : ι → L) :
    RankMetric.rankWeight F L x = (RankMetric.extMatrix F L B x).rank :=
  RankMetric.rankWeight_eq_rank_extMatrix F L B x

end RankMetricSpace

section SetRankMinDist

variable (F L : Type*) [Field F] [Field L] [Algebra F L] {ι : Type*}

/-- The minimum rank distance of an arbitrary code `C : Set (ι → L)` over `F` is the least
`RankMetric.vectorRankDist F L` between two distinct codewords, or `0` if `C` is a subsingleton.
This extends `RankMetric.rankMinDist` to nonlinear and `F`-linear codes (such as RGSS codes). -/
noncomputable def setRankMinDist (C : Set (ι → L)) : ℕ :=
  sInf {d | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ RankMetric.vectorRankDist F L c₁ c₂ = d}

/-- Unfolding characterization of `setRankMinDist`. -/
theorem setRankMinDist_def (C : Set (ι → L)) :
    setRankMinDist F L C =
      sInf {d | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ RankMetric.vectorRankDist F L c₁ c₂ = d} := by
  unfold setRankMinDist; rfl

variable {C D : Set (ι → L)}

/-- A code with at most one word has minimum rank distance `0`. -/
theorem setRankMinDist_eq_zero_of_subsingleton (hC : C.Subsingleton) :
    setRankMinDist F L C = 0 :=
  Nat.sInf_eq_zero.2 <| .inr <| Set.eq_empty_of_forall_notMem
    fun _ ⟨_, hx, _, hy, hxy, _⟩ ↦ hxy (hC hx hy)

/-- Minimum rank distance is bounded above by the rank distance of any distinct pair. -/
theorem setRankMinDist_le {c₁ c₂ : ι → L} (hc₁ : c₁ ∈ C) (hc₂ : c₂ ∈ C) (hne : c₁ ≠ c₂) :
    setRankMinDist F L C ≤ RankMetric.vectorRankDist F L c₁ c₂ :=
  Nat.sInf_le ⟨c₁, hc₁, c₂, hc₂, hne, rfl⟩

/-- Every code with at least two distinct codewords attains its minimum rank distance. -/
theorem exists_vectorRankDist_eq_setRankMinDist (hC : C.Nontrivial) :
    ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ RankMetric.vectorRankDist F L c₁ c₂ = setRankMinDist F L C := by
  obtain ⟨c₁, hc₁, c₂, hc₂, hne⟩ := hC
  exact Nat.sInf_mem
    (s := {d | ∃ c₁ ∈ C, ∃ c₂ ∈ C, c₁ ≠ c₂ ∧ RankMetric.vectorRankDist F L c₁ c₂ = d})
    ⟨_, c₁, hc₁, c₂, hc₂, hne, rfl⟩

/-- Lower bounds on `setRankMinDist` are equivalent to uniform pairwise rank-distance bounds. -/
theorem le_setRankMinDist_iff (hC : C.Nontrivial) {d : ℕ} :
    d ≤ setRankMinDist F L C ↔
      ∀ c₁ ∈ C, ∀ c₂ ∈ C, c₁ ≠ c₂ → d ≤ RankMetric.vectorRankDist F L c₁ c₂ := by
  refine ⟨fun hd c₁ hc₁ c₂ hc₂ hne ↦ hd.trans (setRankMinDist_le F L hc₁ hc₂ hne), fun hd ↦ ?_⟩
  obtain ⟨c₁, hc₁, c₂, hc₂, hne, hdist⟩ := exists_vectorRankDist_eq_setRankMinDist F L hC
  exact hdist ▸ hd c₁ hc₁ c₂ hc₂ hne

/-- Over a finite coordinate index type, `setRankMinDist` is positive iff `C` is nontrivial. -/
@[simp] theorem setRankMinDist_pos_iff [Finite ι] : 0 < setRankMinDist F L C ↔ C.Nontrivial :=
  ⟨fun h ↦ Set.not_subsingleton_iff.1 fun hC ↦
      h.ne' (setRankMinDist_eq_zero_of_subsingleton F L hC),
    fun hC ↦ (le_setRankMinDist_iff F L hC).2 fun _ _ _ _ hne ↦
      Nat.pos_of_ne_zero fun h0 ↦ hne ((RankMetric.vectorRankDist_eq_zero_iff F L _ _).mp h0)⟩

/-- `setRankMinDist` never exceeds the block length `Fintype.card ι`. -/
theorem setRankMinDist_le_card [Fintype ι] (C : Set (ι → L)) :
    setRankMinDist F L C ≤ Fintype.card ι := by
  rcases C.subsingleton_or_nontrivial with hC | ⟨c₁, hc₁, c₂, hc₂, hne⟩
  · exact (setRankMinDist_eq_zero_of_subsingleton F L hC).trans_le (Nat.zero_le _)
  · exact (setRankMinDist_le F L hc₁ hc₂ hne).trans (RankMetric.rankWeight_le_card F L _)

/-- Over a finite extension `L / F`, `setRankMinDist` never exceeds `[L : F]`. -/
theorem setRankMinDist_le_finrank [FiniteDimensional F L] (C : Set (ι → L)) :
    setRankMinDist F L C ≤ Module.finrank F L := by
  rcases C.subsingleton_or_nontrivial with hC | ⟨c₁, hc₁, c₂, hc₂, hne⟩
  · exact (setRankMinDist_eq_zero_of_subsingleton F L hC).trans_le (Nat.zero_le _)
  · exact (setRankMinDist_le F L hc₁ hc₂ hne).trans (RankMetric.rankWeight_le_finrank F L _)

/-- The minimum rank distance of any code is at most its minimum Hamming distance. -/
theorem setRankMinDist_le_hammingMinDist [Fintype ι] [DecidableEq L] (C : Set (ι → L)) :
    setRankMinDist F L C ≤ Set.hammingMinDist C := by
  rcases C.subsingleton_or_nontrivial with hC | hC
  · exact (setRankMinDist_eq_zero_of_subsingleton F L hC).trans_le (Nat.zero_le _)
  · obtain ⟨c₁, hc₁, c₂, hc₂, hne, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist hC
    refine hdist ▸ (setRankMinDist_le F L hc₁ hc₂ hne).trans ?_
    rw [RankMetric.vectorRankDist_def, hammingDist_eq_hammingNorm,
      show c₁ - c₂ = -(-c₁ + c₂) by abel, RankMetric.rankWeight_neg,
      TauCeti.hammingNorm_eq_ncard_support]
    exact RankMetric.rankWeight_le_card_support F (-c₁ + c₂)

/-- In a code containing `0`, any nonzero codeword bounds `setRankMinDist` from above. -/
theorem setRankMinDist_le_rankWeight {x : ι → L} (h0 : 0 ∈ C) (hx : x ∈ C) (hx0 : x ≠ 0) :
    setRankMinDist F L C ≤ RankMetric.rankWeight F L x := by
  simpa [RankMetric.vectorRankDist_def] using setRankMinDist_le F L hx h0 hx0

/-- For an `R`-submodule `C ≤ ι → L`, `setRankMinDist` equals the infimum of the rank weights of
its nonzero elements. -/
theorem setRankMinDist_submodule_eq_sInf_rankWeight {R : Type*} [Ring R] [Module R (ι → L)]
    (C : Submodule R (ι → L)) :
    setRankMinDist F L (C : Set (ι → L)) =
      sInf {d | ∃ x ∈ C, x ≠ 0 ∧ RankMetric.rankWeight F L x = d} := by
  rw [setRankMinDist_def]; congr 1; ext d
  exact ⟨fun ⟨c₁, hc₁, c₂, hc₂, hne, h⟩ ↦
      ⟨c₁ - c₂, C.sub_mem hc₁ hc₂, sub_ne_zero.mpr hne, h⟩,
    fun ⟨x, hx, hx0, h⟩ ↦ ⟨x, hx, 0, C.zero_mem, hx0, by simp [RankMetric.vectorRankDist_def, h]⟩⟩

/-- On any `L`-linear code `C : TauCeti.LinearCode L ι`, `setRankMinDist` agrees with canonical
`RankMetric.rankMinDist`. -/
@[simp] theorem setRankMinDist_coe_linearCode (C : TauCeti.LinearCode L ι) :
    setRankMinDist F L (C : Set (ι → L)) = RankMetric.rankMinDist F L C :=
  setRankMinDist_submodule_eq_sInf_rankWeight F L C

/-- A nonzero `R`-submodule `C ≤ ι → L` attains `setRankMinDist` at a nonzero codeword. -/
theorem exists_rankWeight_eq_setRankMinDist_submodule {R : Type*} [Ring R] [Module R (ι → L)]
    {C : Submodule R (ι → L)} (hC : C ≠ ⊥) :
    ∃ x ∈ C, x ≠ 0 ∧ RankMetric.rankWeight F L x = setRankMinDist F L (C : Set (ι → L)) := by
  rw [setRankMinDist_submodule_eq_sInf_rankWeight]
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hC
  exact Nat.sInf_mem (s := {d | ∃ x ∈ C, x ≠ 0 ∧ RankMetric.rankWeight F L x = d})
    ⟨_, x, hx, hx0, rfl⟩

/-- Lower-bound characterization of `setRankMinDist` for a nonzero `R`-submodule `C ≤ ι → L`. -/
theorem le_setRankMinDist_iff_rankWeight_submodule {R : Type*} [Ring R] [Module R (ι → L)]
    {C : Submodule R (ι → L)} (hC : C ≠ ⊥) {d : ℕ} :
    d ≤ setRankMinDist F L (C : Set (ι → L)) ↔
      ∀ x ∈ C, x ≠ 0 → d ≤ RankMetric.rankWeight F L x := by
  refine ⟨fun hd x hx hx0 ↦ hd.trans (setRankMinDist_le_rankWeight F L C.zero_mem hx hx0),
    fun hd ↦ ?_⟩
  obtain ⟨x, hx, hx0, hwt⟩ := exists_rankWeight_eq_setRankMinDist_submodule F L hC
  exact hwt ▸ hd x hx hx0

/-- Basis coordinate expansion preserves minimum rank distance, identifying `setRankMinDist` with
`RankMetric.minRankDist` on the image matrix code. -/
theorem setRankMinDist_eq_minRankDist_basisCoordMatrix {μ : Type*} [Fintype μ] [Fintype ι]
    (B : Module.Basis μ F L) (C : Set (ι → L)) :
    setRankMinDist F L C =
      RankMetric.minRankDist (RankMetric.basisCoordMatrixLinearEquiv B '' C) := by
  rw [setRankMinDist_def, RankMetric.minRankDist_def]
  congr 1; ext d
  constructor
  · rintro ⟨c₁, hc₁, c₂, hc₂, hne, rfl⟩
    refine ⟨RankMetric.basisCoordMatrixLinearEquiv B c₁, ⟨c₁, hc₁, rfl⟩,
      RankMetric.basisCoordMatrixLinearEquiv B c₂, ⟨c₂, hc₂, rfl⟩,
      fun h ↦ hne ((RankMetric.basisCoordMatrixLinearEquiv B).injective h), ?_⟩
    rw [← map_sub, RankMetric.basisCoordMatrixLinearEquiv_apply,
      RankMetric.rank_basisCoordMatrix, ← RankMetric.rankWeight_eq_vectorRankWeight,
      ← RankMetric.vectorRankDist_def]
  · rintro ⟨_, ⟨c₁, hc₁, rfl⟩, _, ⟨c₂, hc₂, rfl⟩, hne, rfl⟩
    refine ⟨c₁, hc₁, c₂, hc₂, fun h ↦ hne (congrArg _ h), ?_⟩
    rw [← map_sub, RankMetric.basisCoordMatrixLinearEquiv_apply,
      RankMetric.rank_basisCoordMatrix, ← RankMetric.rankWeight_eq_vectorRankWeight,
      ← RankMetric.vectorRankDist_def]

end SetRankMinDist

/-! ### 2. Rank Singleton Bound and Maximum Rank Distance (MRD) Codes -/

section SingletonAndMRD

private lemma natCard_le_pow_finrank_mul_rank_bound
    {F L ι : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Fintype ι] {C : Set (ι → L)} (hC : C.Nontrivial) :
    Nat.card C ≤
      Nat.card F ^ (Module.finrank F L * (Fintype.card ι - setRankMinDist F L C + 1)) := by
  classical
  have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
  let _ := Fintype.ofFinite L
  have hS := Set.natCard_le_pow_card_sub_hammingMinDist_add_one (ι := ι) (α := L) hC
  have hcardL : Fintype.card L = Nat.card F ^ Module.finrank F L := by
    rw [Fintype.card_eq_nat_card, Module.natCard_eq_pow_finrank (K := F) (V := L)]
  have hr_le_h : setRankMinDist F L C ≤ Set.hammingMinDist C :=
    setRankMinDist_le_hammingMinDist F L C
  have hpos_r : 1 ≤ setRankMinDist F L C := (setRankMinDist_pos_iff F L).mpr hC
  have hle_n : Set.hammingMinDist C ≤ Fintype.card ι := Set.hammingMinDist_le_card
  have hexp : Fintype.card ι - Set.hammingMinDist C + 1 ≤
      Fintype.card ι - setRankMinDist F L C + 1 := by omega
  calc Nat.card C
      ≤ Fintype.card L ^ (Fintype.card ι - Set.hammingMinDist C + 1) := hS
    _ = Nat.card F ^ (Module.finrank F L * (Fintype.card ι - Set.hammingMinDist C + 1)) := by
        rw [hcardL, ← pow_mul]
    _ ≤ Nat.card F ^ (Module.finrank F L * (Fintype.card ι - setRankMinDist F L C + 1)) :=
        Nat.pow_le_pow_right Nat.card_pos (Nat.mul_le_mul_left _ hexp)

private lemma natCard_le_pow_card_mul_finrank_bound
    {F L ι : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Fintype ι] {C : Set (ι → L)} (hC : C.Nontrivial) :
    Nat.card C ≤
      Nat.card F ^ (Fintype.card ι * (Module.finrank F L - setRankMinDist F L C + 1)) := by
  classical
  let m := Module.finrank F L; let d := setRankMinDist F L C; let k := m - d + 1
  have hd_pos : 1 ≤ d := (setRankMinDist_pos_iff F L).mpr hC
  have hd_le : d ≤ m := setRankMinDist_le_finrank F L C
  have hk_le : k ≤ m := by dsimp [k]; omega
  let B : Module.Basis (Fin m) F L := Module.finBasis F L
  let π : C → Matrix (Fin k) ι F :=
    fun x ↦ (RankMetric.extMatrix F L B x.1).submatrix (Fin.castLE hk_le) id
  have hinj : Function.Injective π := by
    intro x y hxy; by_contra hne
    have hne_val : x.1 ≠ y.1 := fun h ↦ hne (Subtype.ext h)
    let M : Matrix (Fin m) ι F := RankMetric.extMatrix F L B (x.1 - y.1)
    have hM_rank : d ≤ M.rank := by
      rw [← RankMetric.rankWeight_eq_rank_extMatrix F L B]
      exact setRankMinDist_le F L x.2 y.2 hne_val
    let s : Finset (Fin m) := Finset.univ.filter (fun r : Fin m ↦ k ≤ r.val)
    have hsupp : Function.support M.row ⊆ s := by
      intro r hr; rw [Function.mem_support] at hr
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ r, ?_⟩
      by_contra hr_lt; push Not at hr_lt; apply hr; ext j; change M r j = 0
      have h0 := congr_fun (congr_fun hxy ⟨r.val, hr_lt⟩) j
      simp only [π, Matrix.submatrix_apply, Fin.castLE_mk, id_eq, RankMetric.extMatrix_apply] at h0
      simpa [M, RankMetric.extMatrix_apply, sub_eq_zero] using h0
    have hM_le : M.rank ≤ s.card := Matrix.rank_le_card_of_support_subset M s hsupp
    have hscard : s.card = m - k := by
      refine (Finset.card_bij (fun r _ ↦ r.val - k) ?_ ?_ ?_).trans (Finset.card_range (m - k))
      · intro r hr; have hrk : k ≤ r.val := (Finset.mem_filter.mp hr).2
        exact Finset.mem_range.mpr (by omega)
      · intro a ha b hb hab
        have hak : k ≤ a.val := (Finset.mem_filter.mp ha).2
        have hbk : k ≤ b.val := (Finset.mem_filter.mp hb).2; exact Fin.ext (by omega)
      · intro t ht; have ht_lt : t < m - k := Finset.mem_range.mp ht
        exact ⟨⟨t + k, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩,
          by dsimp; omega⟩
    have hdk : m - k = d - 1 := by dsimp [k]; omega
    omega
  calc Nat.card C ≤ Nat.card (Matrix (Fin k) ι F) := Nat.card_le_card_of_injective π hinj
    _ = Nat.card F ^ (Fintype.card ι * k) := by
        change Nat.card (Fin k → ι → F) = _
        rw [Nat.card_fun, Nat.card_fun, Nat.card_fin, Fintype.card_eq_nat_card,
          ← pow_mul, mul_comm]

/-- **Rank Singleton bound**: for any finite field extension `L / F` over a finite field `F` and
any nontrivial code `C ⊆ ι → L`,
`|C| ≤ |F| ^ min ([L : F] * (|ι| - d_R(C) + 1), |ι| * ([L : F] - d_R(C) + 1))`. -/
theorem natCard_le_pow_min_setRankMinDist
    {F L ι : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Fintype ι] {C : Set (ι → L)} (hC : C.Nontrivial) :
    Nat.card C ≤
      Nat.card F ^ min (Module.finrank F L * (Fintype.card ι - setRankMinDist F L C + 1))
        (Fintype.card ι * (Module.finrank F L - setRankMinDist F L C + 1)) := by
  by_cases hle : Module.finrank F L * (Fintype.card ι - setRankMinDist F L C + 1) ≤
      Fintype.card ι * (Module.finrank F L - setRankMinDist F L C + 1)
  · rw [min_eq_left hle]
    exact natCard_le_pow_finrank_mul_rank_bound hC
  · rw [min_eq_right (le_of_not_ge hle)]
    exact natCard_le_pow_card_mul_finrank_bound hC

/-- **Rank Singleton bound for linear codes** (using canonical `RankMetric.rankMinDist`). -/
theorem natCard_linearCode_le_pow_min_rankMinDist
    {F L ι : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Fintype ι] {C : TauCeti.LinearCode L ι} (hC : C ≠ ⊥) :
    Nat.card C ≤
      Nat.card F ^
        min (Module.finrank F L * (Fintype.card ι - RankMetric.rankMinDist F L C + 1))
          (Fintype.card ι * (Module.finrank F L - RankMetric.rankMinDist F L C + 1)) := by
  have hnt : (C : Set (ι → L)).Nontrivial :=
    Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hC)
  simpa [setRankMinDist_coe_linearCode] using
    natCard_le_pow_min_setRankMinDist (F := F) (L := L) hnt

/-- **Linear Rank Singleton bound (`L`-dimension form)**, recalled from
`RankMetric.finrank_add_rankMinDist_le`. -/
theorem finrank_add_rankMinDist_le_card_add_one
    (F : Type*) [Field F] {L ι : Type*} [Field L] [Algebra F L] [Fintype ι]
    {C : TauCeti.LinearCode L ι} (hC : C ≠ ⊥) :
    Module.finrank L C + RankMetric.rankMinDist F L C ≤ Fintype.card ι + 1 :=
  RankMetric.finrank_add_rankMinDist_le F hC

/-- A code `C ⊆ ι → L` is **Maximum Rank Distance** (`IsMRD`) over `F` if it has at least two
distinct codewords and attains equality in the rank Singleton bound:
`|C| = |F| ^ min ([L : F] * (|ι| - d_R(C) + 1), |ι| * ([L : F] - d_R(C) + 1))`. -/
def IsMRD (F L : Type*) [Field F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
    (C : Set (ι → L)) : Prop :=
  Finite F ∧ FiniteDimensional F L ∧ C.Nontrivial ∧
    Nat.card C =
      Nat.card F ^ min (Module.finrank F L * (Fintype.card ι - setRankMinDist F L C + 1))
        (Fintype.card ι * (Module.finrank F L - setRankMinDist F L C + 1))

/-- Unfolding characterization of `IsMRD`. -/
theorem isMRD_def (F L : Type*) [Field F] [Field L] [Algebra F L] {ι : Type*} [Fintype ι]
    (C : Set (ι → L)) :
    IsMRD F L C ↔
      Finite F ∧ FiniteDimensional F L ∧ C.Nontrivial ∧
        Nat.card C =
          Nat.card F ^ min (Module.finrank F L * (Fintype.card ι - setRankMinDist F L C + 1))
            (Fintype.card ι * (Module.finrank F L - setRankMinDist F L C + 1)) := by
  unfold IsMRD; rfl

/-- Unfolding characterization of `IsMRD` for nontrivial codes over finite fields. -/
@[simp, grind =]
theorem isMRD_iff_of_nontrivial {F L ι : Type*} [Field F] [Finite F] [Field L] [Algebra F L]
    [FiniteDimensional F L] [Fintype ι] {C : Set (ι → L)} (hC : C.Nontrivial) :
    IsMRD F L C ↔
      Nat.card C =
        Nat.card F ^ min (Module.finrank F L * (Fintype.card ι - setRankMinDist F L C + 1))
          (Fintype.card ι * (Module.finrank F L - setRankMinDist F L C + 1)) := by
  rw [isMRD_def]
  exact ⟨fun h ↦ h.2.2.2, fun h ↦ ⟨‹_›, ‹_›, hC, h⟩⟩

/-- Every MRD code is nontrivial. -/
theorem IsMRD.nontrivial {F L ι : Type*} [Field F] [Field L] [Algebra F L] [Fintype ι]
    {C : Set (ι → L)} (h : IsMRD F L C) : C.Nontrivial :=
  h.2.2.1

/-- Linear specialization of `IsMRD` when `|ι| ≤ [L : F]`: an `L`-linear code `C : LinearCode L ι`
is MRD if and only if `C ≠ ⊥` and `finrank L C + RankMetric.rankMinDist F L C = card ι + 1`. -/
theorem isMRD_linear_iff_of_le
    {F L ι : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Fintype ι] {C : TauCeti.LinearCode L ι} (hle : Fintype.card ι ≤ Module.finrank F L) :
    IsMRD F L (C : Set (ι → L)) ↔
      C ≠ ⊥ ∧ Module.finrank L C + RankMetric.rankMinDist F L C = Fintype.card ι + 1 := by
  have hnt_iff : (C : Set (ι → L)).Nontrivial ↔ C ≠ ⊥ := by
    rw [← Set.nontrivial_coe_sort]
    exact Submodule.nontrivial_iff_ne_bot
  have hfin : ∀ P : Prop, (Finite F ∧ FiniteDimensional F L ∧ P ↔ P) :=
    fun _ ↦ ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩
  rw [isMRD_def, hfin, hnt_iff, setRankMinDist_coe_linearCode]
  refine and_congr_right fun hC ↦ ?_
  let m := Module.finrank F L
  let n := Fintype.card ι
  let k := Module.finrank L C
  let d := RankMetric.rankMinDist F L C
  have hd_pos : 1 ≤ d := RankMetric.rankMinDist_pos_of_ne_bot F hC
  have hd_le : d ≤ n := by
    change RankMetric.rankMinDist F L C ≤ n
    rw [← setRankMinDist_coe_linearCode]
    exact setRankMinDist_le_card F L (C : Set (ι → L))
  have hm_pos : 0 < m := Module.finrank_pos
  have hmin : min (m * (n - d + 1)) (n * (m - d + 1)) = m * (n - d + 1) := by
    apply min_eq_left
    have hdm : d ≤ m := hd_le.trans hle
    have hnm : n ≤ m := hle
    have hdiff : m * (n - d + 1) + (m - n) * (d - 1) = n * (m - d + 1) := by
      zify [hd_pos, hd_le, hdm, hnm]
      ring
    omega
  have hcardC : Nat.card (C : Set (ι → L)) = Nat.card F ^ (m * k) := by
    have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
    change Nat.card C = Nat.card F ^ (m * k)
    rw [Module.natCard_eq_pow_finrank (K := L) (V := C),
      Module.natCard_eq_pow_finrank (K := F) (V := L), ← pow_mul]
  have hq : 2 ≤ Nat.card F := Finite.one_lt_card
  rw [hmin, hcardC, (Nat.pow_right_injective hq).eq_iff, mul_right_inj' hm_pos.ne']
  omega

/-- Bridge between vector-code `IsMRD` and canonical matrix-code `RankMetric.IsMRD` via
`RankMetric.basisCoordMatrixLinearEquiv`. -/
theorem isMRD_iff_matrix_isMRD
    {F L μ ι : Type*} [Field F] [Finite F] [Field L] [Algebra F L] [FiniteDimensional F L]
    [Fintype μ] [Fintype ι] (B : Module.Basis μ F L) (C : Submodule F (ι → L)) :
    IsMRD F L (C : Set (ι → L)) ↔
      RankMetric.IsMRD (C.map (RankMetric.basisCoordMatrixLinearEquiv B).toLinearMap) := by
  have hfinL' : Finite L := Finite.of_equiv _ B.equivFun.toEquiv.symm
  have hm : Module.finrank F L = Fintype.card μ := Module.finrank_eq_card_basis B
  let M := C.map (RankMetric.basisCoordMatrixLinearEquiv B).toLinearMap
  have hC_nt : (C : Set (ι → L)).Nontrivial ↔ C ≠ ⊥ := by
    rw [← Set.nontrivial_coe_sort]
    exact Submodule.nontrivial_iff_ne_bot
  have hne_iff : (C : Set (ι → L)).Nontrivial ↔ M ≠ ⊥ := by
    rw [hC_nt]
    constructor <;> intro h h0
    · apply h
      rw [eq_bot_iff]
      intro x hx
      have hx0 : RankMetric.basisCoordMatrixLinearEquiv B x = 0 := by
        have : RankMetric.basisCoordMatrixLinearEquiv B x ∈ M := ⟨x, hx, rfl⟩
        rw [h0] at this
        exact (Submodule.mem_bot _).mp this
      exact (Submodule.mem_bot _).mpr
        ((RankMetric.basisCoordMatrixLinearEquiv B).map_eq_zero_iff.mp hx0)
    · exact h (by simp [M, h0])
  have hfin : ∀ P : Prop, (Finite F ∧ FiniteDimensional F L ∧ P ↔ P) :=
    fun _ ↦ ⟨fun h ↦ h.2.2, fun h ↦ ⟨inferInstance, inferInstance, h⟩⟩
  rw [isMRD_def, hfin, RankMetric.isMRD_iff, hne_iff]
  refine and_congr_right fun hM ↦ ?_
  have hC : C ≠ ⊥ := by
    intro h0; exact hM (by simp [M, h0])
  have hnt : (C : Set (ι → L)).Nontrivial := hne_iff.mpr hM
  have hd_eq : setRankMinDist F L (C : Set (ι → L)) =
      RankMetric.minRankDist (M : Set (Matrix μ ι F)) := by
    rw [setRankMinDist_eq_minRankDist_basisCoordMatrix F L B (C : Set (ι → L))]
    rfl
  have hfinM : Module.finrank F M = Module.finrank F C :=
    LinearEquiv.finrank_map_eq (RankMetric.basisCoordMatrixLinearEquiv B) C
  have hcardC : Nat.card (C : Set (ι → L)) = Nat.card F ^ Module.finrank F C :=
    Module.natCard_eq_pow_finrank (K := F) (V := C)
  have hd_pos : 1 ≤ setRankMinDist F L (C : Set (ι → L)) := (setRankMinDist_pos_iff F L).mpr hnt
  have hd_le_m : setRankMinDist F L (C : Set (ι → L)) ≤ Fintype.card μ :=
    hm ▸ setRankMinDist_le_finrank F L (C : Set (ι → L))
  have hd_le_n : setRankMinDist F L (C : Set (ι → L)) ≤ Fintype.card ι :=
    setRankMinDist_le_card F L (C : Set (ι → L))
  have hexp :
      min (Fintype.card μ * (Fintype.card ι - setRankMinDist F L (C : Set (ι → L)) + 1))
        (Fintype.card ι * (Fintype.card μ - setRankMinDist F L (C : Set (ι → L)) + 1)) =
      max (Fintype.card μ) (Fintype.card ι) *
        (min (Fintype.card μ) (Fintype.card ι) - setRankMinDist F L (C : Set (ι → L)) + 1) := by
    set a := Fintype.card μ
    set b := Fintype.card ι
    set d := setRankMinDist F L (C : Set (ι → L))
    rcases le_total a b with hab | hba
    · rw [max_eq_right hab, min_eq_left hab]
      apply min_eq_right
      have hdiff : b * (a - d + 1) + (b - a) * (d - 1) = a * (b - d + 1) := by
        zify [hd_pos, hd_le_m, hd_le_n, hab]; ring
      omega
    · rw [max_eq_left hba, min_eq_right hba]
      apply min_eq_left
      have hdiff : a * (b - d + 1) + (a - b) * (d - 1) = b * (a - d + 1) := by
        zify [hd_pos, hd_le_m, hd_le_n, hba]; ring
      omega
  rw [hcardC, hm, hexp, hd_eq, hfinM,
    (Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card F)).eq_iff]

/-- Positive MRD witness: `⊤ : LinearCode L (Fin 1)` is MRD. -/
theorem isMRD_top_fin_one (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
    [FiniteDimensional F L] :
    IsMRD F L ((⊤ : TauCeti.LinearCode L (Fin 1)) : Set (Fin 1 → L)) := by
  have hle : Fintype.card (Fin 1) ≤ Module.finrank F L := by
    rw [Fintype.card_fin]; exact Module.finrank_pos
  rw [isMRD_linear_iff_of_le hle]
  refine ⟨top_ne_bot, ?_⟩
  have hfin : Module.finrank L (⊤ : TauCeti.LinearCode L (Fin 1)) = 1 := by
    rw [finrank_top, Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
  have hd_pos : 1 ≤ RankMetric.rankMinDist F L (⊤ : TauCeti.LinearCode L (Fin 1)) :=
    RankMetric.rankMinDist_pos_of_ne_bot F top_ne_bot
  have hd_le : RankMetric.rankMinDist F L (⊤ : TauCeti.LinearCode L (Fin 1)) ≤ 1 := by
    rw [← setRankMinDist_coe_linearCode]
    simpa only [Fintype.card_fin] using
      setRankMinDist_le_card F L ((⊤ : TauCeti.LinearCode L (Fin 1)) : Set (Fin 1 → L))
  rw [hfin, Fintype.card_fin]
  omega

/-- Negative MRD witness: the `1`-dimensional code spanned by `Pi.single 0 1` in `Fin 2 → L`
is not MRD. -/
theorem not_isMRD_span_single_fin_two (F L : Type*) [Field F] [Finite F] [Field L] [Algebra F L]
    [FiniteDimensional F L] :
    ¬ IsMRD F L ((Submodule.span L {Pi.single (0 : Fin 2) (1 : L)} :
      TauCeti.LinearCode L (Fin 2)) : Set (Fin 2 → L)) := by
  let x₀ : Fin 2 → L := Pi.single (0 : Fin 2) (1 : L)
  let C : TauCeti.LinearCode L (Fin 2) := Submodule.span L {x₀}
  have hx₀ : x₀ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : L) ≠ 0) (by simpa [x₀] using congr_fun h (0 : Fin 2))
  have hC : C ≠ ⊥ := fun h ↦ hx₀ <| by
    have hmem : x₀ ∈ C := Submodule.subset_span (Set.mem_singleton x₀)
    rw [h] at hmem
    exact (Submodule.mem_bot _).mp hmem
  have hwt : RankMetric.rankWeight F L x₀ = 1 := by
    have hpos : 1 ≤ RankMetric.rankWeight F L x₀ :=
      (RankMetric.rankWeight_pos_iff F).mpr hx₀
    have hle : RankMetric.rankWeight F L x₀ ≤ 1 := by
      refine (RankMetric.rankWeight_le_card_support F x₀).trans_eq ?_
      have hsupp : Function.support x₀ = {(0 : Fin 2)} := by
        ext i; simp [x₀]
      rw [hsupp, Set.ncard_singleton]
    omega
  have hd : setRankMinDist F L (C : Set (Fin 2 → L)) = 1 := by
    rw [setRankMinDist_coe_linearCode]
    have hpos : 1 ≤ RankMetric.rankMinDist F L C := RankMetric.rankMinDist_pos_of_ne_bot F hC
    have hle : RankMetric.rankMinDist F L C ≤ 1 :=
      hwt ▸ RankMetric.rankMinDist_le_rankWeight F L
        (Submodule.subset_span (Set.mem_singleton x₀)) hx₀
    omega
  intro hmrd
  rw [isMRD_def, hd] at hmrd
  have hm_pos : 0 < Module.finrank F L := Module.finrank_pos
  have hcardC : Nat.card (C : Set (Fin 2 → L)) = Nat.card F ^ Module.finrank F L := by
    have hfinL : Finite L := Finite.of_equiv _ (Module.finBasis F L).equivFun.toEquiv.symm
    change Nat.card C = Nat.card F ^ Module.finrank F L
    rw [Module.natCard_eq_pow_finrank (K := L) (V := C),
      Module.natCard_eq_pow_finrank (K := F) (V := L), finrank_span_singleton hx₀, pow_one]
  have hmin : min (Module.finrank F L * (Fintype.card (Fin 2) - 1 + 1))
      (Fintype.card (Fin 2) * (Module.finrank F L - 1 + 1)) = 2 * Module.finrank F L := by
    rw [Fintype.card_fin]
    have hm1 : Module.finrank F L - 1 + 1 = Module.finrank F L := by omega
    rw [hm1, mul_comm (Module.finrank F L) 2, min_self]
  have heq := hmrd.2.2.2
  rw [hcardC, hmin] at heq
  have hexp := Nat.pow_right_injective (Finite.one_lt_card : 2 ≤ Nat.card F) heq
  omega

end SingletonAndMRD

/-! ### 3. Punctured and Shortened Codes, and Duality -/

section PunctureAndShorten

variable {F ι : Type*} [Field F]

/-- Puncturing or shortening a code of length `n = Fintype.card ι` on a coordinate subset `I`
yields a code of length `n - |I|`. -/
theorem card_compl_eq_sub [Fintype ι] (I : Set ι) [Fintype ↥Iᶜ] :
    Fintype.card ↥Iᶜ = Fintype.card ι - I.ncard := by
  rw [Set.fintypeCard_eq_ncard, Set.ncard_compl, Nat.card_eq_fintype_card]

/-- Dimension bounds for puncturing a linear code on `I` (retaining `Iᶜ`):
`finrank F C - I.ncard ≤ finrank F (puncture C Iᶜ) ≤ finrank F C`. -/
theorem finrank_puncture_compl_bounds [Finite ι] (C : TauCeti.LinearCode F ι) (I : Set ι) :
    Module.finrank F C - I.ncard ≤ Module.finrank F (TauCeti.puncture C Iᶜ) ∧
      Module.finrank F (TauCeti.puncture C Iᶜ) ≤ Module.finrank F C := by
  have h1 := TauCeti.finrank_le_finrank_puncture_add_ncard_compl C Iᶜ
  rw [compl_compl] at h1
  exact ⟨by omega, TauCeti.finrank_puncture_le C Iᶜ⟩

/-- Puncturing on `I` (retaining `Iᶜ`) lowers minimum Hamming distance by at most `I.ncard`. -/
theorem hammingMinDist_le_hammingMinDist_puncture_compl_add [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (I : Set ι) [Fintype ↥Iᶜ] :
    Set.hammingMinDist (C : Set (ι → F)) - I.ncard ≤
      Set.hammingMinDist (TauCeti.puncture C Iᶜ : Set (↥Iᶜ → F)) := by
  classical
  have h := TauCeti.hammingMinDist_le_hammingMinDist_puncture_add_card_compl C Iᶜ
  have hcard : Fintype.card ↥(Iᶜ : Set ι)ᶜ = I.ncard := by
    rw [Set.fintypeCard_eq_ncard, compl_compl]
  have heq : Set.hammingMinDist (TauCeti.puncture C Iᶜ : Set (↥Iᶜ → F)) =
      @Set.hammingMinDist ↥Iᶜ (fun _ ↦ F) (Subtype.fintype _) _
        (TauCeti.puncture C Iᶜ : Set (↥Iᶜ → F)) := by
    congr 1; exact Subsingleton.elim _ _
  rw [heq]
  omega

private lemma hammingNorm_le_ncard_of_compl_zero {F ι : Type*} [Zero F] [DecidableEq F]
    [Fintype ι] {I : Set ι} {x : ι → F} (hx : ∀ j : ↥Iᶜ, x j.1 = 0) :
    hammingNorm x ≤ I.ncard := by
  rw [TauCeti.hammingNorm_eq_ncard_support]
  exact Set.ncard_le_ncard fun i hi ↦ by by_contra hni; exact hi (hx ⟨i, hni⟩)

/-- Deleting strictly fewer than `hammingMinDist C` coordinates preserves the dimension of a
linear code. -/
theorem finrank_puncture_compl_eq [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) {I : Set ι}
    (hI : I.ncard < Set.hammingMinDist (C : Set (ι → F))) :
    Module.finrank F (TauCeti.puncture C Iᶜ) = Module.finrank F C := by
  refine TauCeti.finrank_puncture_eq C Iᶜ fun x hx hx0 ↦ ?_
  by_contra hne
  have hwt := hammingNorm_le_ncard_of_compl_zero hx0
  have hd := Set.hammingMinDist_le_hammingNorm C.zero_mem hx hne
  omega

private lemma hammingNorm_restrict_le {F ι : Type*} [Zero F] [DecidableEq F] [Fintype ι]
    (s : Set ι) [Fintype ↥s] (x : ι → F) :
    hammingNorm (fun j : ↥s ↦ x j.1) ≤ hammingNorm x := by
  classical
  have hcard : (Finset.univ.filter fun j : ↥s ↦ x j.1 ≠ 0).card ≤
      (Finset.univ.filter fun i : ι ↦ x i ≠ 0).card := by
    refine Finset.card_le_card_of_injOn Subtype.val
      (fun j hj ↦ by simpa only [Finset.mem_coe, Finset.mem_filter, Finset.mem_univ,
        true_and] using hj)
      (fun _ _ _ _ hab ↦ Subtype.ext hab)
  simpa only [hammingNorm] using hcard

/-- If puncturing on `I` preserves the dimension of `C`, then the minimum Hamming distance of the
punctured code cannot exceed that of `C`. -/
theorem hammingMinDist_puncture_compl_le_of_finrank_eq [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {I : Set ι} [Fintype ↥Iᶜ]
    (hfin : Module.finrank F (TauCeti.puncture C Iᶜ) = Module.finrank F C) :
    Set.hammingMinDist (TauCeti.puncture C Iᶜ : Set (↥Iᶜ → F)) ≤
      Set.hammingMinDist (C : Set (ι → F)) := by
  by_cases hC : C = ⊥
  · subst hC; simp
  · have hC' : C.toAddSubgroup ≠ ⊥ := fun h ↦ hC (Submodule.toAddSubgroup_injective h)
    obtain ⟨x, hxC, hx0, hxw⟩ := Set.exists_hammingNorm_eq_hammingMinDist hC'
    rw [Submodule.coe_toAddSubgroup] at hxw
    let res : C →ₗ[F] TauCeti.puncture C Iᶜ :=
      ((LinearMap.funLeft F F (Subtype.val : ↥Iᶜ → ι)).domRestrict C).codRestrict
        (TauCeti.puncture C Iᶜ) (fun c ↦ TauCeti.mem_puncture.mpr ⟨c.1, c.2, fun _ ↦ rfl⟩)
    have hsurj : Function.Surjective res := by
      rintro ⟨y, hy⟩; obtain ⟨c, hcC, hcy⟩ := TauCeti.mem_puncture.mp hy
      exact ⟨⟨c, hcC⟩, Subtype.ext (funext hcy)⟩
    have hinj : Function.Injective res :=
      (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hfin.symm).mpr hsurj
    let y : ↥Iᶜ → F := fun j ↦ x j.1
    have hy_mem : y ∈ TauCeti.puncture C Iᶜ := TauCeti.mem_puncture.mpr ⟨x, hxC, fun _ ↦ rfl⟩
    have hy0 : y ≠ 0 := fun hy ↦ hx0 <| congrArg Subtype.val <| @hinj ⟨x, hxC⟩ 0 <|
      Subtype.ext <| funext fun j ↦ by simpa [res, LinearMap.funLeft_apply, y] using congr_fun hy j
    exact (Set.hammingMinDist_le_hammingNorm (TauCeti.puncture C Iᶜ).zero_mem hy_mem hy0).trans
      (hxw ▸ hammingNorm_restrict_le Iᶜ x)

/-- **Repaired punctured minimum-distance upper bound**: if `I.ncard < hammingMinDist C`
(which automatically forces `C ≠ ⊥`), then the minimum Hamming distance of `puncture C Iᶜ` is at
most that of `C`. -/
theorem hammingMinDist_puncture_compl_le [DecidableEq F] [Fintype ι]
    {C : TauCeti.LinearCode F ι} {I : Set ι} [Fintype ↥Iᶜ]
    (hI : I.ncard < Set.hammingMinDist (C : Set (ι → F))) :
    Set.hammingMinDist (TauCeti.puncture C Iᶜ : Set (↥Iᶜ → F)) ≤
      Set.hammingMinDist (C : Set (ι → F)) :=
  hammingMinDist_puncture_compl_le_of_finrank_eq (finrank_puncture_compl_eq C hI)

/-- Dimension bounds for shortening a linear code on `I` (retaining `Iᶜ`):
`finrank F C - I.ncard ≤ finrank F (shorten C Iᶜ) ≤ finrank F C`. -/
theorem finrank_shorten_compl_bounds [Finite ι] (C : TauCeti.LinearCode F ι) (I : Set ι) :
    Module.finrank F C - I.ncard ≤ Module.finrank F (TauCeti.shorten C Iᶜ) ∧
      Module.finrank F (TauCeti.shorten C Iᶜ) ≤ Module.finrank F C := by
  have h1 := TauCeti.finrank_le_finrank_shorten_add_ncard_compl C Iᶜ
  rw [compl_compl] at h1
  exact ⟨by omega, TauCeti.finrank_shorten_le C Iᶜ⟩

/-- Shortening on `I` (retaining `Iᶜ`) does not decrease minimum Hamming distance provided the
shortened code is nonzero. -/
theorem hammingMinDist_le_hammingMinDist_shorten_compl [DecidableEq F] [Fintype ι]
    (C : TauCeti.LinearCode F ι) (I : Set ι) [Fintype ↥Iᶜ]
    (hS : TauCeti.shorten C Iᶜ ≠ ⊥) :
    Set.hammingMinDist (C : Set (ι → F)) ≤
      Set.hammingMinDist (TauCeti.shorten C Iᶜ : Set (↥Iᶜ → F)) := by
  classical
  have h := TauCeti.hammingMinDist_le_hammingMinDist_shorten C Iᶜ hS
  have heq : Set.hammingMinDist (TauCeti.shorten C Iᶜ : Set (↥Iᶜ → F)) =
      @Set.hammingMinDist ↥Iᶜ (fun _ ↦ F) (Subtype.fintype _) _
        (TauCeti.shorten C Iᶜ : Set (↥Iᶜ → F)) := by
    congr 1; exact Subsingleton.elim _ _
  simpa only [heq] using h

/-- **Theorem `\ref{shorpunct}` (part 1)**: `(puncture C Iᶜ)^⊥ = shorten C^⊥ Iᶜ`. -/
theorem euclideanDual_puncture_compl [Fintype ι] (C : TauCeti.LinearCode F ι) (I : Set ι)
    [Fintype ↥Iᶜ] :
    (TauCeti.puncture C Iᶜ).euclideanDual = TauCeti.shorten C.euclideanDual Iᶜ :=
  TauCeti.euclideanDual_puncture Iᶜ C

/-- **Theorem `\ref{shorpunct}` (part 2)**: `(shorten C Iᶜ)^⊥ = puncture C^⊥ Iᶜ`. -/
theorem euclideanDual_shorten_compl [Fintype ι] (C : TauCeti.LinearCode F ι) (I : Set ι)
    [Fintype ↥Iᶜ] :
    (TauCeti.shorten C Iᶜ).euclideanDual = TauCeti.puncture C.euclideanDual Iᶜ :=
  TauCeti.euclideanDual_shorten Iᶜ C

end PunctureAndShorten

/-- **Counterexample to unguarded punctured upper bound (Section 2.2, lines 195–199)**: when
`I.ncard = hammingMinDist C`, puncturing a `[3, 2, 1]`-code yields the `[2, 1, 2]` repetition code
with strictly larger minimum Hamming distance (`1 < 2`). -/
theorem exists_hammingMinDist_lt_hammingMinDist_puncture_compl
    (F : Type*) [Field F] [DecidableEq F] :
    ∃ (C : TauCeti.LinearCode F (Fin 3)) (I : Set (Fin 3)) (_ : Fintype ↥Iᶜ),
      C ≠ ⊥ ∧ TauCeti.puncture C Iᶜ ≠ ⊥ ∧
        I.ncard = Set.hammingMinDist (C : Set (Fin 3 → F)) ∧
        Set.hammingMinDist (C : Set (Fin 3 → F)) <
          Set.hammingMinDist (TauCeti.puncture C Iᶜ : Set (↥Iᶜ → F)) := by
  classical
  let e₀ : Fin 3 → F := Pi.single (0 : Fin 3) (1 : F)
  let v : Fin 3 → F := fun i ↦ if i = 0 then 0 else 1
  let C : TauCeti.LinearCode F (Fin 3) := Submodule.span F {e₀, v}
  let I : Set (Fin 3) := {(0 : Fin 3)}
  have he₀_mem : e₀ ∈ C := Submodule.subset_span (by simp)
  have hv_mem : v ∈ C := Submodule.subset_span (by simp)
  have he₀_ne : e₀ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa [e₀] using congr_fun h (0 : Fin 3))
  have hC_ne : C ≠ ⊥ := fun h ↦ he₀_ne (by simpa [h] using he₀_mem)
  have hwt_e₀ : hammingNorm e₀ = 1 := by
    rw [hammingNorm, Finset.card_eq_one]
    exact ⟨(0 : Fin 3), by ext i; simp [e₀, Pi.single_apply]⟩
  have hdC : Set.hammingMinDist (C : Set (Fin 3 → F)) = 1 := by
    have hnt : (C : Set (Fin 3 → F)).Nontrivial :=
      Set.nontrivial_coe_sort.mp (Submodule.nontrivial_iff_ne_bot.mpr hC_ne)
    have hpos : 1 ≤ Set.hammingMinDist (C : Set (Fin 3 → F)) := Set.hammingMinDist_pos_iff.mpr hnt
    have hle : Set.hammingMinDist (C : Set (Fin 3 → F)) ≤ 1 :=
      hwt_e₀ ▸ Set.hammingMinDist_le_hammingNorm C.zero_mem he₀_mem he₀_ne
    omega
  have hpunc_eq : TauCeti.puncture C Iᶜ = TauCeti.repetitionCode F ↥Iᶜ := by
    ext y
    rw [TauCeti.mem_puncture, TauCeti.mem_repetitionCode]
    constructor
    · rintro ⟨x, hxC, hxy⟩
      obtain ⟨a, b, rfl⟩ := Submodule.mem_span_pair.mp hxC
      refine ⟨b, funext fun j ↦ ?_⟩
      have hj0 : j.1 ≠ (0 : Fin 3) := j.2
      simpa [e₀, v, hj0, Pi.single_apply] using hxy j
    · rintro ⟨a, rfl⟩
      refine ⟨a • v, C.smul_mem a hv_mem, fun j ↦ ?_⟩
      have hj0 : j.1 ≠ (0 : Fin 3) := j.2
      simp [v, hj0]
  have hcard_Ic : Fintype.card ↥Iᶜ = 2 := by
    rw [Set.fintypeCard_eq_ncard, Set.ncard_compl, Set.ncard_singleton, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  have hpunc_ne : TauCeti.puncture C Iᶜ ≠ ⊥ := by
    rw [hpunc_eq]; intro h
    have h1 : Function.const ↥Iᶜ (1 : F) ∈ TauCeti.repetitionCode F ↥Iᶜ :=
      (TauCeti.mem_repetitionCode F ↥Iᶜ).mpr ⟨1, rfl⟩
    rw [h, Submodule.mem_bot] at h1
    exact one_ne_zero (congr_fun h1 ⟨(1 : Fin 3), by simp [I]⟩)
  have hd_punc : Set.hammingMinDist (TauCeti.puncture C Iᶜ : Set (↥Iᶜ → F)) = 2 := by
    rw [hpunc_eq, TauCeti.hammingMinDist_repetitionCode, hcard_Ic]
  refine ⟨C, I, inferInstance, hC_ne, hpunc_ne, ?_, ?_⟩
  · rw [Set.ncard_singleton, hdC]
  · rw [hdC, hd_punc]; omega

/-- Joint non-vacuity witness for puncturing, shortening, and duality (Section 2.2): on the
`[3, 2, 2]` single-parity-check code `C` over `F` and coordinate subset `I = {0}`, `C`,
`puncture C Iᶜ`, and `shorten C Iᶜ` are all nonzero and `I.ncard < Set.hammingMinDist C`. -/
theorem exists_puncture_shorten_witness
    (F : Type*) [Field F] [DecidableEq F] :
    ∃ (C : TauCeti.LinearCode F (Fin 3)) (I : Set (Fin 3)) (_ : Fintype ↥Iᶜ),
      C ≠ ⊥ ∧ TauCeti.puncture C Iᶜ ≠ ⊥ ∧ TauCeti.shorten C Iᶜ ≠ ⊥ ∧
        I.ncard < Set.hammingMinDist (C : Set (Fin 3 → F)) := by
  let C : TauCeti.LinearCode F (Fin 3) := TauCeti.singleParityCheckCode F (Fin 3)
  let I : Set (Fin 3) := {(0 : Fin 3)}
  let v₀ : Fin 3 → F := fun i ↦ if i = 0 then 1 else if i = 1 then -1 else 0
  let v₁ : Fin 3 → F := fun i ↦ if i = 1 then 1 else if i = 2 then -1 else 0
  have hv₀_mem : v₀ ∈ C := by
    rw [TauCeti.mem_singleParityCheckCode, Fin.sum_univ_three]
    simp [v₀]
  have hv₀_ne : v₀ ≠ 0 := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0) (by simpa [v₀] using congr_fun h (0 : Fin 3))
  have hC_ne : C ≠ ⊥ := fun h ↦ hv₀_ne (by simpa [h] using hv₀_mem)
  have hv₁_mem : v₁ ∈ C := by
    rw [TauCeti.mem_singleParityCheckCode, Fin.sum_univ_three]
    simp [v₁]
  let y : ↥Iᶜ → F := fun j ↦ v₁ j.1
  have hy_short : y ∈ TauCeti.shorten C Iᶜ := by
    rw [TauCeti.mem_shorten]
    refine ⟨v₁, hv₁_mem, fun i hi ↦ ?_, fun _ ↦ rfl⟩
    have hi0 : i = (0 : Fin 3) := by simpa [I] using hi
    simp [v₁, hi0]
  have hy_ne : y ≠ 0 := fun h ↦
    (one_ne_zero : (1 : F) ≠ 0)
      (by simpa [y, v₁] using congr_fun h ⟨(1 : Fin 3), by simp [I]⟩)
  have hpunc_ne : TauCeti.puncture C Iᶜ ≠ ⊥ :=
    fun h ↦ hy_ne (by simpa [h] using TauCeti.shorten_le_puncture C Iᶜ hy_short)
  have hshort_ne : TauCeti.shorten C Iᶜ ≠ ⊥ :=
    fun h ↦ hy_ne (by simpa [h] using hy_short)
  have hdC : Set.hammingMinDist (C : Set (Fin 3 → F)) = 2 :=
    TauCeti.hammingMinDist_singleParityCheckCode (by simp)
  classical
  refine ⟨C, I, inferInstance, hC_ne, hpunc_ne, hshort_ne, ?_⟩
  rw [Set.ncard_singleton, hdC]
  omega

end Papers.arxiv_2301_12523
