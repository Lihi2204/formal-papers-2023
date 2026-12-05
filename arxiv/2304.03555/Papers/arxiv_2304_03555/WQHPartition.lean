/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aida Abiad, Francesco Belardo, Antonina P.
   Khramova, "A switching method for constructing cospectral gain graphs", arXiv:2304.03555,
   https://arxiv.org/abs/2304.03555, DOI: https://doi.org/10.1016/j.disc.2023.113838. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.SpectralGraph.GainRepresentation

/-!
# WQH Partitions and Neighborhood Gain Sums

Zero-extended group-algebra elements, optional edge gains, neighborhood gain sums, vertex block
partitions, and `G`-WQH / `π`-WQH partition predicates for `G`-gain graphs:

1. **Zero-extended group-algebra elements (`optionSingle`)**:
   - `optionSingle R : Option G → MonoidAlgebra R G` sending `none ↦ 0` and `some g ↦ single g 1`,
     with injectivity, `nsmul` injectivity in characteristic zero, `star` interaction, and
     `MonoidAlgebra.liftUnitary` evaluation.
2. **Optional edge gains and extraction (`edgeOpt`)**:
   - `edgeOpt Γ u v : Option G` unifying adjacent gains and non-adjacency (`none`), together with
     `eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle` extracting constant entries from a
     sum identity in `MonoidAlgebra ℂ G`.
3. **Neighborhood gain sums (`neighborhoodGainSum`, `pairNeighborhoodGainSum`)**:
   - `Ψ_S(v)` and `Ψ_{i,i+1}(v)` with column-transpose identities, `liftUnitary` compatibility,
     and the trivial-representation degree count (`trivialUnitary_neighborhoodGainSum`).
4. **Vertex block partitions (`wqhBlockPart`, `IsVertexPartition`)**:
   - Disjointness, membership exhaustion, and block sum decompositions (`sum_eq_sum_blocks`,
     `sum_blocks_mul`) for partitions `(C₀, C)` indexed by `Unit ⊕ Fin k × Fin 2`.
5. **`G`-WQH and `π`-WQH partitions (`IsWQHPartitionCond4`, `IsGWQHPartition`,
   `IsPiWQHPartition`)**:
   - Shared condition 4 on `C₀`, full `G`-WQH and `π`-WQH predicates, component accessors, and
     `IsGWQHPartition.isPiWQHPartition`.

## Main declarations

* `Papers.arxiv_2304_03555.optionSingle`,
  `Papers.arxiv_2304_03555.optionSingle_injective`,
  `Papers.arxiv_2304_03555.nsmul_optionSingle_injective`,
  `Papers.arxiv_2304_03555.nsmul_optionSingle_eq_nsmul_iff`.
* `Papers.arxiv_2304_03555.edgeOpt`,
  `Papers.arxiv_2304_03555.optionSingle_edgeOpt_eq_adjMatrix`,
  `Papers.arxiv_2304_03555.eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle`.
* `Papers.arxiv_2304_03555.neighborhoodGainSum`,
  `Papers.arxiv_2304_03555.pairNeighborhoodGainSum`,
  `Papers.arxiv_2304_03555.sum_adjMatrix_col_eq_star`,
  `Papers.arxiv_2304_03555.sum_liftUnitary_adjMatrix_col_eq_conjTranspose`,
  `Papers.arxiv_2304_03555.trivialUnitary_neighborhoodGainSum`.
* `Papers.arxiv_2304_03555.wqhBlockPart`, `Papers.arxiv_2304_03555.IsVertexPartition`,
  `Papers.arxiv_2304_03555.IsVertexPartition.sum_eq_sum_blocks`,
  `Papers.arxiv_2304_03555.IsVertexPartition.sum_blocks_mul`.
* `Papers.arxiv_2304_03555.IsWQHPartitionCond4`,
  `Papers.arxiv_2304_03555.IsGWQHPartition`, `Papers.arxiv_2304_03555.IsPiWQHPartition`,
  `Papers.arxiv_2304_03555.IsGWQHPartition.isPiWQHPartition`.

## Source correspondence

* `main.tex` (lines 147–168, 308–335):
  `\label{d:GWQH}`, Remark 8, and `\label{d:piWQH}`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2304_03555

open SimpleGraph SimpleGraph.GainGraph
open scoped Matrix GroupStarAlgebra

/-! ### 1. Zero-Extended Group-Algebra Elements -/

section OptionSingle

variable (R : Type*) [Semiring R] {G : Type*}

/-- Embed `Option G` into `MonoidAlgebra R G` by sending `none ↦ 0` and `some g ↦ single g 1`. -/
noncomputable def optionSingle : Option G → MonoidAlgebra R G
  | none => 0
  | some g => MonoidAlgebra.single g 1

/-- Definitional characterization of `optionSingle`. -/
theorem optionSingle_def (x : Option G) :
    optionSingle R x = match x with | none => 0 | some g => MonoidAlgebra.single g 1 := rfl

/-- `optionSingle R` sends `none` to `0`. -/
@[simp]
theorem optionSingle_none : optionSingle R (none : Option G) = 0 := rfl

/-- `optionSingle R` sends `some g` to `MonoidAlgebra.single g 1`. -/
@[simp]
theorem optionSingle_some (g : G) : optionSingle R (some g) = MonoidAlgebra.single g 1 := rfl

/-- Over a nontrivial semiring `R`, `optionSingle R` is injective. -/
theorem optionSingle_injective [Nontrivial R] :
    Function.Injective (optionSingle R (G := G)) := by
  rintro (_ | g) (_ | h) hEq
  · rfl
  · exact False.elim (one_ne_zero (MonoidAlgebra.single_eq_zero.mp hEq.symm))
  · exact False.elim (one_ne_zero (MonoidAlgebra.single_eq_zero.mp hEq))
  · exact congrArg some (MonoidAlgebra.single_left_injective one_ne_zero hEq)

/-- Over a characteristic-zero semiring `R`, `x ↦ n • optionSingle R x` is injective for
`n ≠ 0`. -/
theorem nsmul_optionSingle_injective [CharZero R] {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (fun x : Option G ↦ n • optionSingle R x) := by
  have hnR : (n : R) ≠ 0 := Nat.cast_ne_zero.mpr hn
  rintro (_ | g) (_ | h) hEq
  · rfl
  · simp only [optionSingle_none, smul_zero, optionSingle_some, MonoidAlgebra.smul_single,
      nsmul_one] at hEq
    exact False.elim (hnR (MonoidAlgebra.single_eq_zero.mp hEq.symm))
  · simp only [optionSingle_some, MonoidAlgebra.smul_single, nsmul_one, optionSingle_none,
      smul_zero] at hEq
    exact False.elim (hnR (MonoidAlgebra.single_eq_zero.mp hEq))
  · simp only [optionSingle_some, MonoidAlgebra.smul_single, nsmul_one] at hEq
    exact congrArg some (MonoidAlgebra.single_left_injective hnR hEq)

/-- Over a characteristic-zero semiring `R` and for `n ≠ 0`, `n • optionSingle R x =
n • optionSingle R y` if and only if `x = y`. -/
theorem nsmul_optionSingle_eq_nsmul_iff [CharZero R] {n : ℕ} (hn : n ≠ 0) (x y : Option G) :
    n • optionSingle R x = n • optionSingle R y ↔ x = y :=
  (nsmul_optionSingle_injective R hn).eq_iff

/-- Group-algebra `star` on `optionSingle R x` maps the optional group element by `·⁻¹`. -/
@[simp]
theorem star_optionSingle [StarRing R] [Group G] (x : Option G) :
    star (optionSingle R x) = optionSingle R (x.map (·⁻¹)) := by
  rcases x with _ | g <;> simp [MonoidAlgebra.star_single_of_group]

end OptionSingle

section LiftUnitaryOptionSingle

variable {R G A : Type*} [CommRing R] [StarRing R] [Group G] [Semiring A] [Algebra R A]
  [StarRing A] [StarModule R A]

/-- `MonoidAlgebra.liftUnitary R ρ` sends `optionSingle R none` to `0`. -/
theorem liftUnitary_optionSingle_none (ρ : G →* unitary A) :
    MonoidAlgebra.liftUnitary R ρ (optionSingle R (none : Option G)) = 0 := by
  rw [optionSingle_none, map_zero]

/-- `MonoidAlgebra.liftUnitary R ρ` sends `optionSingle R (some g)` to `(ρ g : A)`. -/
theorem liftUnitary_optionSingle_some (ρ : G →* unitary A) (g : G) :
    MonoidAlgebra.liftUnitary R ρ (optionSingle R (some g)) = (ρ g : A) := by
  rw [optionSingle_some, MonoidAlgebra.liftUnitary_apply_single, one_smul]

end LiftUnitaryOptionSingle

/-! ### 2. Optional Edge Gains and Extraction Lemma -/

section EdgeOpt

variable {V G : Type*} [Group G]

/-- Optional group gain of `(u, v)` in `Γ`: `some (Γ.gain ⟨(u, v), h⟩)` if `Γ.graph.Adj u v`,
and `none` otherwise. -/
def edgeOpt (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (u v : V) : Option G :=
  if h : Γ.graph.Adj u v then some (Γ.gain ⟨(u, v), h⟩) else none

/-- Definitional formula for `edgeOpt`. -/
theorem edgeOpt_def (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (u v : V) :
    edgeOpt Γ u v = if h : Γ.graph.Adj u v then some (Γ.gain ⟨(u, v), h⟩) else none := rfl

/-- Self-pairs have `none` optional edge gain. -/
@[simp]
theorem edgeOpt_self (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (u : V) :
    edgeOpt Γ u u = none := by
  simp [edgeOpt_def]

/-- Reversing the vertices inverts the optional edge gain. -/
theorem edgeOpt_symm (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (u v : V) :
    edgeOpt Γ v u = (edgeOpt Γ u v).map (·⁻¹) := by
  by_cases h : Γ.graph.Adj u v
  · have h' : Γ.graph.Adj v u := h.symm
    simp only [edgeOpt_def, h, h', ↓reduceDIte, Option.map_some]
    congr 1
    exact Γ.gain_symm ⟨(u, v), h⟩
  · have h' : ¬ Γ.graph.Adj v u := fun hvu ↦ h hvu.symm
    simp only [edgeOpt_def, h, h', ↓reduceDIte, Option.map_none]

/-- Embedding `edgeOpt Γ u v` via `optionSingle R` recovers `Γ.adjMatrix R u v`. -/
@[simp]
theorem optionSingle_edgeOpt_eq_adjMatrix (R : Type*) [Semiring R] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (u v : V) :
    optionSingle R (edgeOpt Γ u v) = Γ.adjMatrix R u v := by
  by_cases h : Γ.graph.Adj u v
  · simp [edgeOpt_def, h]
  · simp [edgeOpt_def, h]

private lemma coeff_re_adjMatrix_le_one (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (g : G) (v w : V) : ((Γ.adjMatrix ℂ v w).coeff g).re ≤ 1 := by
  classical
  by_cases h : Γ.graph.Adj v w
  · rw [adjMatrix_apply_of_adj ℂ Γ h, MonoidAlgebra.coeff_single, Finsupp.single_apply]
    split_ifs <;> norm_num
  · rw [adjMatrix_apply_of_not_adj ℂ Γ h, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
      Pi.zero_apply, Complex.zero_re]; norm_num

private lemma aug_re_adjMatrix_eq (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (v w : V) :
    (MonoidAlgebra.augmentation ℂ G (Γ.adjMatrix ℂ v w)).re =
      if Γ.graph.Adj v w then (1 : ℝ) else 0 := by
  by_cases h : Γ.graph.Adj v w
  · rw [adjMatrix_apply_of_adj ℂ Γ h, MonoidAlgebra.augmentation_single,
      Complex.one_re, ite_eq_left h]
  · rw [adjMatrix_apply_of_not_adj ℂ Γ h, map_zero, Complex.zero_re, ite_eq_right h]

/-- If the sum of row entries `∑ w ∈ S, Γ.adjMatrix ℂ v w` equals `S.card • optionSingle ℂ g`,
then every `w ∈ S` has `Γ.adjMatrix ℂ v w = optionSingle ℂ g`. -/
theorem eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {S : Finset V} {v : V} {g : Option G}
    (hsum : (∑ w ∈ S, Γ.adjMatrix ℂ v w) = S.card • optionSingle ℂ g) :
    ∀ w ∈ S, Γ.adjMatrix ℂ v w = optionSingle ℂ g := by
  classical
  rcases g with _ | g₀
  · simp only [optionSingle_none, smul_zero] at hsum
    have haug : (∑ w ∈ S, if Γ.graph.Adj v w then (1 : ℝ) else 0) = 0 := by
      have hre := congrArg (fun x ↦ (MonoidAlgebra.augmentation ℂ G x).re) hsum
      simp only [map_sum, Complex.re_sum, map_zero, Complex.zero_re] at hre
      simpa only [aug_re_adjMatrix_eq] using hre
    have hzero := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦ by split_ifs <;> norm_num).mp haug
    intro w hw
    have hadj : ¬ Γ.graph.Adj v w := fun hadj ↦ by have := hzero w hw; simp [hadj] at this
    rw [adjMatrix_apply_of_not_adj ℂ Γ hadj, optionSingle_none]
  · simp only [optionSingle_some, MonoidAlgebra.smul_single, nsmul_one] at hsum
    have hcoeff : (∑ w ∈ S, (1 - ((Γ.adjMatrix ℂ v w).coeff g₀).re)) = 0 := by
      have hre := congrArg (fun x : MonoidAlgebra ℂ G ↦ (x.coeff g₀).re) hsum
      rw [MonoidAlgebra.coeff_sum, Finsupp.finsetSum_apply, Complex.re_sum,
        MonoidAlgebra.coeff_single, Finsupp.single_eq_same, Complex.natCast_re] at hre
      rw [Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul, mul_one, hre, sub_self]
    have hones := (Finset.sum_eq_zero_iff_of_nonneg fun w _ ↦
      sub_nonneg.mpr (coeff_re_adjMatrix_le_one Γ g₀ v w)).mp hcoeff
    intro w hw
    have hw1 : ((Γ.adjMatrix ℂ v w).coeff g₀).re = 1 := (sub_eq_zero.mp (hones w hw)).symm
    have hadj : Γ.graph.Adj v w := by
      by_contra hnot
      rw [adjMatrix_apply_of_not_adj ℂ Γ hnot, MonoidAlgebra.coeff_zero, Finsupp.coe_zero,
        Pi.zero_apply, Complex.zero_re] at hw1; norm_num at hw1
    rw [adjMatrix_apply_of_adj ℂ Γ hadj] at hw1 ⊢
    rw [MonoidAlgebra.coeff_single, Finsupp.single_apply] at hw1
    by_cases hgain : Γ.gain ⟨(v, w), hadj⟩ = g₀
    · rw [hgain, optionSingle_some]
    · simp [hgain] at hw1

/-- Symmetric column version of `eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle`:
if `∑ w ∈ S, Γ.adjMatrix ℂ v w = S.card • optionSingle ℂ g`, then every `w ∈ S` has
`Γ.adjMatrix ℂ w v = optionSingle ℂ (g.map (·⁻¹))`. -/
theorem adjMatrix_col_eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {S : Finset V} {v : V} {g : Option G}
    (hsum : (∑ w ∈ S, Γ.adjMatrix ℂ v w) = S.card • optionSingle ℂ g) :
    ∀ w ∈ S, Γ.adjMatrix ℂ w v = optionSingle ℂ (g.map (·⁻¹)) := by
  intro w hw
  have hrow := eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ hsum w hw
  have hher := congrArg (fun M : Matrix V V (MonoidAlgebra ℂ G) ↦ M w v)
    (Γ.isHermitian_adjMatrix ℂ).eq
  rw [Matrix.conjTranspose_apply, hrow, star_optionSingle] at hher
  exact hher.symm

/-- Edge-option version of `eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle`. -/
theorem edgeOpt_eq_of_sum_adjMatrix_eq_nsmul_optionSingle (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {S : Finset V} {v : V} {g : Option G}
    (hsum : (∑ w ∈ S, Γ.adjMatrix ℂ v w) = S.card • optionSingle ℂ g) :
    ∀ w ∈ S, edgeOpt Γ v w = g := fun w hw ↦ by
  apply optionSingle_injective ℂ
  rw [optionSingle_edgeOpt_eq_adjMatrix]
  exact eq_optionSingle_of_sum_adjMatrix_eq_nsmul_optionSingle Γ hsum w hw

end EdgeOpt

/-! ### 3. Neighborhood Gain Sums (`Ψ_S(v)` and `Ψ_{i,i+1}(v)`) -/

section NeighborhoodGainSum

variable {V G : Type*} [Group G]

/-- Total gain `Ψ_S(v) := ∑_{w ∈ S, w ∼ v} ψ(v, w)` from vertex `v` into `S : Finset V`. -/
noncomputable def neighborhoodGainSum (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (S : Finset V) (v : V) : MonoidAlgebra ℂ G :=
  ∑ w ∈ S, Γ.adjMatrix ℂ v w

/-- Definitional formula for `neighborhoodGainSum`. -/
theorem neighborhoodGainSum_def (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (S : Finset V) (v : V) :
    neighborhoodGainSum Γ S v = ∑ w ∈ S, Γ.adjMatrix ℂ v w := rfl

/-- Row-sum formula for `neighborhoodGainSum`. -/
theorem neighborhoodGainSum_eq_sum_adjMatrix (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (S : Finset V) (v : V) :
    neighborhoodGainSum Γ S v = ∑ w ∈ S, Γ.adjMatrix ℂ v w := rfl

/-- Filtered neighbor sum formula `Ψ_S(v) = ∑_{w ∈ S, w ∼ v} single (ψ(v, w)) 1`. -/
theorem neighborhoodGainSum_eq_sum_filter (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (S : Finset V) (v : V) :
    neighborhoodGainSum Γ S v =
      ∑ w ∈ (S.filter fun w ↦ Γ.graph.Adj v w).attach,
        MonoidAlgebra.single (Γ.gain ⟨(v, w.1), (Finset.mem_filter.mp w.2).2⟩) (1 : ℂ) := by
  rw [neighborhoodGainSum_def, ← Finset.sum_filter_add_sum_filter_not S (fun w ↦ Γ.graph.Adj v w)]
  have h0 : (∑ w ∈ S with ¬ Γ.graph.Adj v w, Γ.adjMatrix ℂ v w) = 0 :=
    Finset.sum_eq_zero fun w hw ↦ adjMatrix_apply_of_not_adj ℂ Γ (Finset.mem_filter.mp hw).2
  rw [h0, add_zero, ← Finset.sum_coe_sort, Finset.univ_eq_attach]
  exact Finset.sum_congr rfl fun w _ ↦ adjMatrix_apply_of_adj ℂ Γ (Finset.mem_filter.mp w.2).2

/-- Neighborhood gain sum over an empty vertex subset is `0`. -/
@[simp]
theorem neighborhoodGainSum_empty (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (v : V) :
    neighborhoodGainSum Γ ∅ v = 0 := by simp [neighborhoodGainSum_def]

/-- Column sum `∑ w ∈ S, Γ.adjMatrix ℂ w v` equals `star (neighborhoodGainSum Γ S v)`. -/
theorem sum_adjMatrix_col_eq_star (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (S : Finset V) (v : V) :
    (∑ w ∈ S, Γ.adjMatrix ℂ w v) = star (neighborhoodGainSum Γ S v) := by
  rw [neighborhoodGainSum_def, star_sum]
  exact Finset.sum_congr rfl fun w _ ↦
    (congrArg (fun M : Matrix V V (MonoidAlgebra ℂ G) ↦ M w v) (Γ.isHermitian_adjMatrix ℂ).eq).symm

/-- Represented column sum `∑ w ∈ S, liftUnitary ℂ π (Γ.adjMatrix ℂ w v)` equals
`(liftUnitary ℂ π (neighborhoodGainSum Γ S v))ᴴ`. -/
theorem sum_liftUnitary_adjMatrix_col_eq_conjTranspose {κ : Type*} [Fintype κ] [DecidableEq κ]
    (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj] (π : G →* Matrix.unitaryGroup κ ℂ)
    (S : Finset V) (v : V) :
    (∑ w ∈ S, MonoidAlgebra.liftUnitary ℂ π (Γ.adjMatrix ℂ w v)) =
      (MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ S v))ᴴ := by
  rw [← map_sum, sum_adjMatrix_col_eq_star, map_star, Matrix.star_eq_conjTranspose]

/-- Under the trivial 1-dimensional unitary representation `Matrix.trivialUnitary G (Fin 1) ℂ`,
`neighborhoodGainSum Γ S v` evaluates to the number of neighbors of `v` in `S`. -/
theorem trivialUnitary_neighborhoodGainSum (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (S : Finset V) (v : V) :
    MonoidAlgebra.liftUnitary ℂ (Matrix.trivialUnitary G (Fin 1) ℂ)
        (neighborhoodGainSum Γ S v) 0 0 = ((S.filter fun w ↦ Γ.graph.Adj v w).card : ℂ) := by
  rw [MonoidAlgebra.liftUnitary_trivialUnitary_fin_one, neighborhoodGainSum_def, map_sum]
  have hterm :
      (∑ w ∈ S, MonoidAlgebra.augmentation ℂ G (Γ.adjMatrix ℂ v w)) =
        ∑ w ∈ S, (if Γ.graph.Adj v w then (1 : ℂ) else 0) :=
    Finset.sum_congr rfl fun w _ ↦ by
      by_cases h : Γ.graph.Adj v w
      · rw [adjMatrix_apply_of_adj ℂ Γ h, MonoidAlgebra.augmentation_single, ite_eq_left h]
      · rw [adjMatrix_apply_of_not_adj ℂ Γ h, map_zero, ite_eq_right h]
  rw [hterm, Finset.sum_boole]

/-- Pair neighborhood gain sum `Ψ_{i,i+1}(v) := Ψ_{C i 0}(v) + Ψ_{C i 1}(v)` on a block pair. -/
noncomputable def pairNeighborhoodGainSum (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    {k : ℕ} (C : Fin k → Fin 2 → Finset V) (i : Fin k) (v : V) : MonoidAlgebra ℂ G :=
  neighborhoodGainSum Γ (C i 0) v + neighborhoodGainSum Γ (C i 1) v

/-- Definitional formula for `pairNeighborhoodGainSum`. -/
theorem pairNeighborhoodGainSum_def (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    {k : ℕ} (C : Fin k → Fin 2 → Finset V) (i : Fin k) (v : V) :
    pairNeighborhoodGainSum Γ C i v =
      neighborhoodGainSum Γ (C i 0) v + neighborhoodGainSum Γ (C i 1) v := rfl

/-- When `C i 0` and `C i 1` are disjoint, `pairNeighborhoodGainSum` equals the neighborhood
gain sum over `C i 0 ∪ C i 1`. -/
theorem pairNeighborhoodGainSum_eq_sum_union [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {k : ℕ} (C : Fin k → Fin 2 → Finset V) (i : Fin k)
    (hdisj : Disjoint (C i 0) (C i 1)) (v : V) :
    pairNeighborhoodGainSum Γ C i v = neighborhoodGainSum Γ (C i 0 ∪ C i 1) v := by
  rw [pairNeighborhoodGainSum_def, neighborhoodGainSum_def, neighborhoodGainSum_def,
    neighborhoodGainSum_def, Finset.sum_union hdisj]

end NeighborhoodGainSum

/-! ### 4. Vertex Block Partitions -/

section VertexPartition

/-- Block family `Unit ⊕ Fin k × Fin 2 → Finset V` associated to `(C₀, C)`. -/
def wqhBlockPart {V : Type*} {k : ℕ} (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    Unit ⊕ Fin k × Fin 2 → Finset V
  | Sum.inl () => C₀
  | Sum.inr (i, a) => C i a

/-- Definitional characterization of `wqhBlockPart`. -/
theorem wqhBlockPart_def {V : Type*} {k : ℕ} (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V)
    (x : Unit ⊕ Fin k × Fin 2) :
    wqhBlockPart C₀ C x = match x with | Sum.inl () => C₀ | Sum.inr (i, a) => C i a := rfl

/-- Evaluating `wqhBlockPart` on `Sum.inl ()` gives `C₀`. -/
@[simp]
theorem wqhBlockPart_inl {V : Type*} {k : ℕ} (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    wqhBlockPart C₀ C (Sum.inl ()) = C₀ := rfl

/-- Evaluating `wqhBlockPart` on `Sum.inr (i, a)` gives `C i a`. -/
@[simp]
theorem wqhBlockPart_inr {V : Type*} {k : ℕ} (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V)
    (i : Fin k) (a : Fin 2) :
    wqhBlockPart C₀ C (Sum.inr (i, a)) = C i a := rfl

/-- `(C₀, C)` forms a partition of the finite vertex type `V` if the blocks `wqhBlockPart C₀ C`
are pairwise disjoint on `Set.univ` and their union equals `Finset.univ`. -/
def IsVertexPartition {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) : Prop :=
  (Set.univ : Set (Unit ⊕ Fin k × Fin 2)).PairwiseDisjoint (wqhBlockPart C₀ C) ∧
    Finset.univ.biUnion (wqhBlockPart C₀ C) = Finset.univ

/-- Definitional characterization of `IsVertexPartition`. -/
theorem isVertexPartition_def {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
    (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    IsVertexPartition C₀ C ↔
      (Set.univ : Set (Unit ⊕ Fin k × Fin 2)).PairwiseDisjoint (wqhBlockPart C₀ C) ∧
        Finset.univ.biUnion (wqhBlockPart C₀ C) = Finset.univ := Iff.rfl

variable {V : Type*} [Fintype V] [DecidableEq V] {k : ℕ}
  {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}

/-- Pairwise disjointness of all blocks in a vertex partition. -/
theorem IsVertexPartition.pairwiseDisjoint (h : IsVertexPartition C₀ C) :
    (Set.univ : Set (Unit ⊕ Fin k × Fin 2)).PairwiseDisjoint (wqhBlockPart C₀ C) :=
  h.1

/-- Union of all blocks in a vertex partition equals `Finset.univ`. -/
theorem IsVertexPartition.biUnion_eq_univ (h : IsVertexPartition C₀ C) :
    Finset.univ.biUnion (wqhBlockPart C₀ C) = Finset.univ :=
  h.2

/-- `C₀` is disjoint from every block `C i a`. -/
theorem IsVertexPartition.disjoint_C₀_C (h : IsVertexPartition C₀ C) (i : Fin k) (a : Fin 2) :
    Disjoint C₀ (C i a) := by
  change Disjoint (wqhBlockPart C₀ C (Sum.inl ())) (wqhBlockPart C₀ C (Sum.inr (i, a)))
  exact h.pairwiseDisjoint trivial trivial Sum.inl_ne_inr

/-- Every block `C i a` is disjoint from `C₀`. -/
theorem IsVertexPartition.disjoint_C_C₀ (h : IsVertexPartition C₀ C) (i : Fin k) (a : Fin 2) :
    Disjoint (C i a) C₀ :=
  (h.disjoint_C₀_C i a).symm

/-- Distinct blocks `C i a` and `C j b` are disjoint. -/
theorem IsVertexPartition.disjoint_C (h : IsVertexPartition C₀ C) {i j : Fin k} {a b : Fin 2}
    (hne : (i, a) ≠ (j, b)) : Disjoint (C i a) (C j b) := by
  change Disjoint (wqhBlockPart C₀ C (Sum.inr (i, a))) (wqhBlockPart C₀ C (Sum.inr (j, b)))
  exact h.pairwiseDisjoint trivial trivial (fun heq ↦ hne (Sum.inr.inj heq))

/-- A vertex in `C₀` does not belong to `C i a`. -/
theorem IsVertexPartition.notMem_C_of_mem_C₀ (h : IsVertexPartition C₀ C) {v : V}
    (hv : v ∈ C₀) (i : Fin k) (a : Fin 2) : v ∉ C i a :=
  Finset.disjoint_left.mp (h.disjoint_C₀_C i a) hv

/-- A vertex in `C i a` does not belong to `C₀`. -/
theorem IsVertexPartition.notMem_C₀_of_mem_C (h : IsVertexPartition C₀ C) {v : V} {i : Fin k}
    {a : Fin 2} (hv : v ∈ C i a) : v ∉ C₀ :=
  Finset.disjoint_right.mp (h.disjoint_C₀_C i a) hv

/-- A vertex in `C i a` does not belong to any distinct block `C j b`. -/
theorem IsVertexPartition.notMem_C_of_mem_C (h : IsVertexPartition C₀ C) {v : V} {i j : Fin k}
    {a b : Fin 2} (hv : v ∈ C i a) (hne : (i, a) ≠ (j, b)) : v ∉ C j b :=
  Finset.disjoint_left.mp (h.disjoint_C hne) hv

/-- Membership in two blocks `C i a` and `C j b` forces `(i, a) = (j, b)`. -/
theorem IsVertexPartition.eq_of_mem_C (h : IsVertexPartition C₀ C) {v : V} {i j : Fin k}
    {a b : Fin 2} (h₁ : v ∈ C i a) (h₂ : v ∈ C j b) : i = j ∧ a = b := by
  by_contra hne
  have hne' : (i, a) ≠ (j, b) := fun hp ↦ hne (Prod.mk.inj hp)
  exact h.notMem_C_of_mem_C h₁ hne' h₂

/-- Every vertex belongs either to `C₀` or to some `C i a`. -/
theorem IsVertexPartition.mem_or_exists_mem (h : IsVertexPartition C₀ C) (v : V) :
    v ∈ C₀ ∨ ∃ (i : Fin k) (a : Fin 2), v ∈ C i a := by
  have hv : v ∈ Finset.univ.biUnion (wqhBlockPart C₀ C) := by
    rw [h.biUnion_eq_univ]
    exact Finset.mem_univ v
  rcases Finset.mem_biUnion.mp hv with ⟨x, -, hx⟩
  rcases x with _ | ⟨i, a⟩
  · exact Or.inl hx
  · exact Or.inr ⟨i, a, hx⟩

/-- Block sum decomposition over a vertex partition. -/
theorem IsVertexPartition.sum_eq_sum_blocks {M : Type*} [AddCommMonoid M]
    (h : IsVertexPartition C₀ C) (f : V → M) :
    (∑ v : V, f v) =
      (∑ v ∈ C₀, f v) + ∑ i : Fin k, ((∑ v ∈ C i 0, f v) + ∑ v ∈ C i 1, f v) := by
  have hsum : (∑ v : V, f v) = ∑ x : Unit ⊕ Fin k × Fin 2, ∑ v ∈ wqhBlockPart C₀ C x, f v := by
    rw [← Finset.sum_biUnion (fun x _ y _ hxy ↦ h.pairwiseDisjoint trivial trivial hxy),
      h.biUnion_eq_univ]
  rw [hsum, Fintype.sum_sum_type, Fintype.sum_unique, wqhBlockPart_inl, Fintype.sum_prod_type]
  congr 1
  exact Finset.sum_congr rfl fun i _ ↦ Fin.sum_univ_two (fun a ↦ ∑ v ∈ C i a, f v)

/-- Block decomposition of a product sum `∑ w : V, g w * h' w` over a vertex partition. -/
theorem IsVertexPartition.sum_blocks_mul {α : Type*} [NonUnitalNonAssocSemiring α]
    (h : IsVertexPartition C₀ C) (g h' : V → α) :
    (∑ w : V, g w * h' w) =
      (∑ w ∈ C₀, g w * h' w) +
        ∑ i : Fin k, ((∑ w ∈ C i 0, g w * h' w) + ∑ w ∈ C i 1, g w * h' w) :=
  h.sum_eq_sum_blocks fun w ↦ g w * h' w

/-- If `f` vanishes outside `C₀`, summing over `V` reduces to summing over `C₀`. -/
theorem IsVertexPartition.sum_eq_sum_C₀_of_not_mem {M : Type*} [AddCommMonoid M]
    (h : IsVertexPartition C₀ C) (f : V → M) (hf : ∀ w ∉ C₀, f w = 0) :
    (∑ w : V, f w) = ∑ w ∈ C₀, f w := by
  rw [h.sum_eq_sum_blocks]
  have hrest : (∑ i : Fin k, ((∑ w ∈ C i 0, f w) + ∑ w ∈ C i 1, f w)) = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [Finset.sum_eq_zero fun w hw ↦ hf w (h.notMem_C₀_of_mem_C hw),
      Finset.sum_eq_zero fun w hw ↦ hf w (h.notMem_C₀_of_mem_C hw), add_zero]
  rw [hrest, add_zero]

/-- If `f` vanishes outside `C i 0 ∪ C i 1`, summing over `V` reduces to `C i 0` plus `C i 1`. -/
theorem IsVertexPartition.sum_eq_sum_C_pair_of_not_mem {M : Type*} [AddCommMonoid M]
    (h : IsVertexPartition C₀ C) (i : Fin k) (f : V → M)
    (hf : ∀ w, w ∉ C i 0 → w ∉ C i 1 → f w = 0) :
    (∑ w : V, f w) = (∑ w ∈ C i 0, f w) + ∑ w ∈ C i 1, f w := by
  rw [h.sum_eq_sum_blocks]
  have hC₀ : (∑ w ∈ C₀, f w) = 0 := Finset.sum_eq_zero fun w hw ↦
    hf w (h.notMem_C_of_mem_C₀ hw i 0) (h.notMem_C_of_mem_C₀ hw i 1)
  have hsum :
      (∑ j : Fin k, ((∑ w ∈ C j 0, f w) + ∑ w ∈ C j 1, f w)) =
        (∑ w ∈ C i 0, f w) + ∑ w ∈ C i 1, f w := by
    refine Finset.sum_eq_single i (fun j _ hji ↦ ?_) (fun hi ↦ absurd (Finset.mem_univ i) hi)
    have hne : ∀ c d : Fin 2, (j, c) ≠ (i, d) := fun _ _ hp ↦ hji (Prod.mk.inj hp).1
    rw [Finset.sum_eq_zero fun w hw ↦ hf w (h.notMem_C_of_mem_C hw (hne 0 0))
        (h.notMem_C_of_mem_C hw (hne 0 1)),
      Finset.sum_eq_zero fun w hw ↦ hf w (h.notMem_C_of_mem_C hw (hne 1 0))
        (h.notMem_C_of_mem_C hw (hne 1 1)), add_zero]
  rw [hC₀, zero_add, hsum]

end VertexPartition

/-! ### 5. `G`-WQH and `π`-WQH Partitions -/

section WQHConditions

variable {V G : Type*} [Group G]

/-- Condition 4 of `G`-WQH and `π`-WQH partitions (`main.tex` lines 156–160, 325–329):
for every `v ∈ C₀` and `i : Fin k`, either `Ψ_{i,0}(v) = Ψ_{i,1}(v)`, or there exist distinct
`g₁, g₂ : Option G` with `Ψ_{i,0}(v) = |C i 0| • optionSingle ℂ g₁` and
`Ψ_{i,1}(v) = |C i 1| • optionSingle ℂ g₂`. -/
def IsWQHPartitionCond4 (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) : Prop :=
  ∀ v ∈ C₀, ∀ i : Fin k,
    neighborhoodGainSum Γ (C i 0) v = neighborhoodGainSum Γ (C i 1) v ∨
      ∃ g₁ g₂ : Option G, g₁ ≠ g₂ ∧
        neighborhoodGainSum Γ (C i 0) v = (C i 0).card • optionSingle ℂ g₁ ∧
        neighborhoodGainSum Γ (C i 1) v = (C i 1).card • optionSingle ℂ g₂

/-- Definitional characterization of `IsWQHPartitionCond4`. -/
theorem isWQHPartitionCond4_def (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    IsWQHPartitionCond4 Γ k C₀ C ↔
      ∀ v ∈ C₀, ∀ i : Fin k,
        neighborhoodGainSum Γ (C i 0) v = neighborhoodGainSum Γ (C i 1) v ∨
          ∃ g₁ g₂ : Option G, g₁ ≠ g₂ ∧
            neighborhoodGainSum Γ (C i 0) v = (C i 0).card • optionSingle ℂ g₁ ∧
            neighborhoodGainSum Γ (C i 1) v = (C i 1).card • optionSingle ℂ g₂ :=
  Iff.rfl

/-- A `G`-WQH partition (`d:GWQH`, `main.tex` lines 150–162) of the vertex set of `Γ`. -/
def IsGWQHPartition [Fintype V] [DecidableEq V] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) : Prop :=
  IsVertexPartition C₀ C ∧
    (∀ i : Fin k, (C i 0).card = (C i 1).card) ∧
    (∀ (i j : Fin k) (a b : Fin 2) ⦃v v' : V⦄, v ∈ C i a → v' ∈ C i a →
      neighborhoodGainSum Γ (C j b) v = neighborhoodGainSum Γ (C j b) v') ∧
    (∀ (i j : Fin k) ⦃v v' : V⦄, v ∈ C i 0 → v' ∈ C i 1 →
      neighborhoodGainSum Γ (C j 0) v = neighborhoodGainSum Γ (C j 1) v' ∧
      neighborhoodGainSum Γ (C j 1) v = neighborhoodGainSum Γ (C j 0) v') ∧
    IsWQHPartitionCond4 Γ k C₀ C

/-- Definitional characterization of `IsGWQHPartition`. -/
theorem isGWQHPartition_def [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    IsGWQHPartition Γ k C₀ C ↔
      IsVertexPartition C₀ C ∧
        (∀ i : Fin k, (C i 0).card = (C i 1).card) ∧
        (∀ (i j : Fin k) (a b : Fin 2) ⦃v v' : V⦄, v ∈ C i a → v' ∈ C i a →
          neighborhoodGainSum Γ (C j b) v = neighborhoodGainSum Γ (C j b) v') ∧
        (∀ (i j : Fin k) ⦃v v' : V⦄, v ∈ C i 0 → v' ∈ C i 1 →
          neighborhoodGainSum Γ (C j 0) v = neighborhoodGainSum Γ (C j 1) v' ∧
          neighborhoodGainSum Γ (C j 1) v = neighborhoodGainSum Γ (C j 0) v') ∧
        IsWQHPartitionCond4 Γ k C₀ C :=
  Iff.rfl

/-- A `π`-WQH partition (`d:piWQH`, `main.tex` lines 319–331) with respect to a unitary matrix
representation `π : G →* Matrix.unitaryGroup κ ℂ`. -/
def IsPiWQHPartition [Fintype V] [DecidableEq V] (Γ : GainGraph V G) [DecidableRel Γ.graph.Adj]
    {κ : Type*} [Fintype κ] [DecidableEq κ] (π : G →* Matrix.unitaryGroup κ ℂ)
    (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) : Prop :=
  IsVertexPartition C₀ C ∧
    (∀ i : Fin k, (C i 0).card = (C i 1).card) ∧
    (∀ (i j : Fin k) (a b : Fin 2) ⦃v v' : V⦄, v ∈ C i a → v' ∈ C i a →
      MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j b) v) =
        MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j b) v')) ∧
    (∀ (i j : Fin k) ⦃v v' : V⦄, v ∈ C i 0 → v' ∈ C i 1 →
      MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 0) v) =
        MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 1) v') ∧
      MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 1) v) =
        MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 0) v')) ∧
    IsWQHPartitionCond4 Γ k C₀ C

/-- Definitional characterization of `IsPiWQHPartition`. -/
theorem isPiWQHPartition_def [Fintype V] [DecidableEq V] (Γ : GainGraph V G)
    [DecidableRel Γ.graph.Adj] {κ : Type*} [Fintype κ] [DecidableEq κ]
    (π : G →* Matrix.unitaryGroup κ ℂ) (k : ℕ) (C₀ : Finset V) (C : Fin k → Fin 2 → Finset V) :
    IsPiWQHPartition Γ π k C₀ C ↔
      IsVertexPartition C₀ C ∧
        (∀ i : Fin k, (C i 0).card = (C i 1).card) ∧
        (∀ (i j : Fin k) (a b : Fin 2) ⦃v v' : V⦄, v ∈ C i a → v' ∈ C i a →
          MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j b) v) =
            MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j b) v')) ∧
        (∀ (i j : Fin k) ⦃v v' : V⦄, v ∈ C i 0 → v' ∈ C i 1 →
          MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 0) v) =
            MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 1) v') ∧
          MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 1) v) =
            MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 0) v')) ∧
        IsWQHPartitionCond4 Γ k C₀ C :=
  Iff.rfl

section Accessors

variable [Fintype V] [DecidableEq V] {Γ : GainGraph V G} [DecidableRel Γ.graph.Adj]
  {k : ℕ} {C₀ : Finset V} {C : Fin k → Fin 2 → Finset V}

/-- Underlying vertex partition of a `G`-WQH partition. -/
theorem IsGWQHPartition.isVertexPartition (h : IsGWQHPartition Γ k C₀ C) :
    IsVertexPartition C₀ C := h.1

/-- Paired blocks in a `G`-WQH partition have equal cardinality. -/
theorem IsGWQHPartition.card_eq (h : IsGWQHPartition Γ k C₀ C) (i : Fin k) :
    (C i 0).card = (C i 1).card := h.2.1 i

/-- Constant block-row sum condition of a `G`-WQH partition. -/
theorem IsGWQHPartition.same_block_const (h : IsGWQHPartition Γ k C₀ C) (i j : Fin k)
    (a b : Fin 2) {v v' : V} (hv : v ∈ C i a) (hv' : v' ∈ C i a) :
    neighborhoodGainSum Γ (C j b) v = neighborhoodGainSum Γ (C j b) v' := h.2.2.1 i j a b hv hv'

/-- Paired-block swap equality of a `G`-WQH partition. -/
theorem IsGWQHPartition.swap_block_eq (h : IsGWQHPartition Γ k C₀ C) (i j : Fin k) {v v' : V}
    (hv : v ∈ C i 0) (hv' : v' ∈ C i 1) :
    neighborhoodGainSum Γ (C j 0) v = neighborhoodGainSum Γ (C j 1) v' ∧
      neighborhoodGainSum Γ (C j 1) v = neighborhoodGainSum Γ (C j 0) v' := h.2.2.2.1 i j hv hv'

/-- Condition 4 on `C₀` for a `G`-WQH partition. -/
theorem IsGWQHPartition.cond4 (h : IsGWQHPartition Γ k C₀ C) :
    IsWQHPartitionCond4 Γ k C₀ C := h.2.2.2.2

/-- Every `G`-WQH partition is a `π`-WQH partition for every unitary matrix representation `π`. -/
theorem IsGWQHPartition.isPiWQHPartition (h : IsGWQHPartition Γ k C₀ C) {κ : Type*}
    [Fintype κ] [DecidableEq κ] (π : G →* Matrix.unitaryGroup κ ℂ) :
    IsPiWQHPartition Γ π k C₀ C :=
  ⟨h.isVertexPartition, h.card_eq,
    fun i j a b _ _ hv hv' ↦ congrArg _ (h.same_block_const i j a b hv hv'),
    fun i j _ _ hv hv' ↦ ⟨congrArg _ (h.swap_block_eq i j hv hv').1,
      congrArg _ (h.swap_block_eq i j hv hv').2⟩, h.cond4⟩

/-- Underlying vertex partition of a `π`-WQH partition. -/
theorem IsPiWQHPartition.isVertexPartition {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : IsPiWQHPartition Γ π k C₀ C) :
    IsVertexPartition C₀ C := h.1

/-- Paired blocks in a `π`-WQH partition have equal cardinality. -/
theorem IsPiWQHPartition.card_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : IsPiWQHPartition Γ π k C₀ C) (i : Fin k) :
    (C i 0).card = (C i 1).card := h.2.1 i

/-- Constant represented block-row sum condition of a `π`-WQH partition. -/
theorem IsPiWQHPartition.same_block_const {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : IsPiWQHPartition Γ π k C₀ C)
    (i j : Fin k) (a b : Fin 2) {v v' : V} (hv : v ∈ C i a) (hv' : v' ∈ C i a) :
    MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j b) v) =
      MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j b) v') := h.2.2.1 i j a b hv hv'

/-- Paired-block swap equality of a `π`-WQH partition. -/
theorem IsPiWQHPartition.swap_block_eq {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : IsPiWQHPartition Γ π k C₀ C)
    (i j : Fin k) {v v' : V} (hv : v ∈ C i 0) (hv' : v' ∈ C i 1) :
    MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 0) v) =
        MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 1) v') ∧
      MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 1) v) =
        MonoidAlgebra.liftUnitary ℂ π (neighborhoodGainSum Γ (C j 0) v') := h.2.2.2.1 i j hv hv'

/-- Condition 4 on `C₀` for a `π`-WQH partition. -/
theorem IsPiWQHPartition.cond4 {κ : Type*} [Fintype κ] [DecidableEq κ]
    {π : G →* Matrix.unitaryGroup κ ℂ} (h : IsPiWQHPartition Γ π k C₀ C) :
    IsWQHPartitionCond4 Γ k C₀ C := h.2.2.2.2

end Accessors

end WQHConditions

end Papers.arxiv_2304_03555
