module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Antal Joós,
"Covering the Crosspolytope with Crosspolytopes", arXiv:2305.00569 (v1),
https://arxiv.org/abs/2305.00569v1. Original paper copyright (c) 2023 Antal Joós,
licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original author is implied. See Papers/arxiv_2305_00569/README.md.
-/

public import PaperLib.Geometry.Convex.HomotheticCovering.Basic
public import PaperLib.Geometry.Convex.HomotheticCovering.ChordDistance
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytope
public import PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytopeFacets
public import Papers.arxiv_2305_00569.TwoDPlusFourUpper
public import Papers.arxiv_2305_00569.TwoDPlusFourLower

/-!
# Theorem 5, Four-Node Witness, and $(2d + 4)$-Covering Conjecture Unification

Lean 4 formalization of Theorem 5 ($\gamma_{2d + 4}^d(K^d) = (2d - 3)/(2d - 1)$ for $d = 4$ and
$\le (2d - 3)/(2d - 1)$ for $d \ge 5$), the four named facet node points $n_{1,1}$, $n_{10,3}$,
$n_{12,3}$, $n_{14,1}$, and the conditional unification with Conjecture 3 for all $d \ge 4$ from
Antal Joós, *Covering the Crosspolytope with Crosspolytopes* (`arXiv:2305.00569v1`, lines 472–523).

## Main declarations

- **Theorem 5 ($d = 4$ and $d \ge 5$)**:
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_four`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_le_of_five_le`.
- **Named four-node witness ($n_{1,1}, n_{10,3}, n_{12,3}, n_{14,1}$)**:
  `Papers.arxiv_2305_00569.joosNodeOneOne`,
  `Papers.arxiv_2305_00569.joosNodeOneOne_def`,
  `Papers.arxiv_2305_00569.joosNodeOneOne_apply`,
  `Papers.arxiv_2305_00569.joosNodeTenThree`,
  `Papers.arxiv_2305_00569.joosNodeTenThree_def`,
  `Papers.arxiv_2305_00569.joosNodeTenThree_apply`,
  `Papers.arxiv_2305_00569.joosNodeTwelveThree`,
  `Papers.arxiv_2305_00569.joosNodeTwelveThree_def`,
  `Papers.arxiv_2305_00569.joosNodeTwelveThree_apply`,
  `Papers.arxiv_2305_00569.joosNodeFourteenOne`,
  `Papers.arxiv_2305_00569.joosNodeFourteenOne_def`,
  `Papers.arxiv_2305_00569.joosNodeFourteenOne_apply`,
  `Papers.arxiv_2305_00569.joosFourNodes`,
  `Papers.arxiv_2305_00569.joosFourNodes_def`,
  `Papers.arxiv_2305_00569.mem_joosFourNodes_iff`,
  `Papers.arxiv_2305_00569.card_joosFourNodes`,
  `Papers.arxiv_2305_00569.l1Norm_joosFourNodes_pairwise_eq_ten_sevenths`,
  `Papers.arxiv_2305_00569.joosFourNodes_covered_by_four_half`.
- **Conditional unification with Conjecture 3 ($4 \le d$)**:
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_of_conjecture`.

## Source correspondence (`arXiv:2305.00569v1`, `main.tex`)

- Lines 472–474 (Theorem 5):
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_four`,
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_le_of_five_le`.
- Lines 496–518 (four-node witness):
  `Papers.arxiv_2305_00569.joosNodeOneOne`, `Papers.arxiv_2305_00569.joosNodeTenThree`,
  `Papers.arxiv_2305_00569.joosNodeTwelveThree`, `Papers.arxiv_2305_00569.joosNodeFourteenOne`,
  `Papers.arxiv_2305_00569.joosFourNodes`,
  `Papers.arxiv_2305_00569.l1Norm_joosFourNodes_pairwise_eq_ten_sevenths`,
  `Papers.arxiv_2305_00569.joosFourNodes_covered_by_four_half`.
- Lines 521–523 (Conjecture 3):
  `Convex.CrossPolytopeCoveringConjectureTwoMulAddFour` (from
  `PaperLib.Geometry.Convex.HomotheticCovering.CrossPolytopeFacets`) and
  `Papers.arxiv_2305_00569.coveringFunctional_unitCrossPolytope_two_mul_add_four_of_conjecture`.

## Formalization Notes

- **Formalization note (`main.tex`, lines 511–518)**: In the $d = 4$ lower-bound argument for
  Theorem 5, the source verifies that the four named facet node points $n_{1,1}$, $n_{10,3}$,
  $n_{12,3}$, and $n_{14,1}$ satisfy $\|p - q\|_1 = 10/7 = 2 \cdot (5/7)$ pairwise
  (`Papers.arxiv_2305_00569.l1Norm_joosFourNodes_pairwise_eq_ten_sevenths`), and then concludes
  directly that these four points cannot be covered by four homothetic copies of $K^4$ of ratio
  $\mu < 5/7$. However, any four points can be covered by four homothetic copies of arbitrarily
  small positive ratio centred at the points themselves—in particular ratio $1/2 < 5/7$
  (`Papers.arxiv_2305_00569.joosFourNodes_covered_by_four_half`). Theorem 5 itself remains true
  and is proved unconditionally via the full $64$-node-point counting bound in `TwoDPlusFourLower`.
-/

@[expose] public section

namespace Papers.arxiv_2305_00569

open Convex Set

/-! ### 1. Theorem 5, four-node formalization note witness, and Conjecture 3 -/

section TheoremFiveAndConjectureThree

/-- Exact `(2 * d + 4)`-covering functional in dimension `d = 4`:
`coveringFunctional (unitCrossPolytope d) m = (2 * d - 3) / (2 * d - 1)` when `m = 2 * d + 4`
and `d = 4`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_four_four {d m : ℕ}
    (hm : m = 2 * d + 4) (hd : d = 4) :
    coveringFunctional (unitCrossPolytope d) m = (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) := by
  subst hd; subst hm
  rw [coveringFunctional_unitCrossPolytope_twelve_four]
  norm_num

/-- Upper bound `coveringFunctional (unitCrossPolytope d) m ≤ (2 * d - 3) / (2 * d - 1)` when
`m = 2 * d + 4` and `5 ≤ d`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_four_le_of_five_le {d m : ℕ}
    (hm : m = 2 * d + 4) (hd : 5 ≤ d) :
    coveringFunctional (unitCrossPolytope d) m ≤ (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) := by
  subst hm
  exact coveringFunctional_unitCrossPolytope_two_mul_add_four_le (by omega)

/-- Facet node point `(1 / 7, 2 / 7, 2 / 7, 2 / 7)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def joosNodeOneOne : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![1 / 7, 2 / 7, 2 / 7, 2 / 7]
theorem joosNodeOneOne_def :
    joosNodeOneOne = WithLp.toLp 2 ![1 / 7, 2 / 7, 2 / 7, 2 / 7] := rfl
@[simp, grind =] theorem joosNodeOneOne_apply (j : Fin 4) :
    joosNodeOneOne j = (![1 / 7, 2 / 7, 2 / 7, 2 / 7] : Fin 4 → ℝ) j := rfl

/-- Facet node point `(2 / 7, -2 / 7, 1 / 7, -2 / 7)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def joosNodeTenThree : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![2 / 7, -2 / 7, 1 / 7, -2 / 7]
theorem joosNodeTenThree_def :
    joosNodeTenThree = WithLp.toLp 2 ![2 / 7, -2 / 7, 1 / 7, -2 / 7] := rfl
@[simp, grind =] theorem joosNodeTenThree_apply (j : Fin 4) :
    joosNodeTenThree j = (![2 / 7, -2 / 7, 1 / 7, -2 / 7] : Fin 4 → ℝ) j := rfl

/-- Facet node point `(-2 / 7, -2 / 7, -1 / 7, 2 / 7)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def joosNodeTwelveThree : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![-2 / 7, -2 / 7, -1 / 7, 2 / 7]
theorem joosNodeTwelveThree_def :
    joosNodeTwelveThree = WithLp.toLp 2 ![-2 / 7, -2 / 7, -1 / 7, 2 / 7] := rfl
@[simp, grind =] theorem joosNodeTwelveThree_apply (j : Fin 4) :
    joosNodeTwelveThree j = (![-2 / 7, -2 / 7, -1 / 7, 2 / 7] : Fin 4 → ℝ) j := rfl

/-- Facet node point `(-1 / 7, 2 / 7, -2 / 7, -2 / 7)` in `EuclideanSpace ℝ (Fin 4)`. -/
noncomputable def joosNodeFourteenOne : EuclideanSpace ℝ (Fin 4) :=
  WithLp.toLp 2 ![-1 / 7, 2 / 7, -2 / 7, -2 / 7]
theorem joosNodeFourteenOne_def :
    joosNodeFourteenOne = WithLp.toLp 2 ![-1 / 7, 2 / 7, -2 / 7, -2 / 7] := rfl
@[simp, grind =] theorem joosNodeFourteenOne_apply (j : Fin 4) :
    joosNodeFourteenOne j = (![-1 / 7, 2 / 7, -2 / 7, -2 / 7] : Fin 4 → ℝ) j := rfl

/-- The `4`-element `Finset` `{joosNodeOneOne, joosNodeTenThree, joosNodeTwelveThree,
joosNodeFourteenOne}` of equidistant facet node points in `unitCrossPolytope 4`. -/
noncomputable def joosFourNodes : Finset (EuclideanSpace ℝ (Fin 4)) :=
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
  Finset.univ.image ![joosNodeOneOne, joosNodeTenThree, joosNodeTwelveThree, joosNodeFourteenOne]

theorem joosFourNodes_def :
    joosFourNodes =
      (let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
      Finset.univ.image
        ![joosNodeOneOne, joosNodeTenThree, joosNodeTwelveThree, joosNodeFourteenOne]) := rfl

@[simp, grind =] theorem mem_joosFourNodes_iff {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ joosFourNodes ↔
      x = joosNodeOneOne ∨ x = joosNodeTenThree ∨
        x = joosNodeTwelveThree ∨ x = joosNodeFourteenOne := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
  rw [joosFourNodes_def, Finset.mem_image]
  constructor
  · rintro ⟨a, -, rfl⟩
    fin_cases a <;> simp
  · rintro (rfl | rfl | rfl | rfl)
    · exact ⟨0, Finset.mem_univ _, rfl⟩
    · exact ⟨1, Finset.mem_univ _, rfl⟩
    · exact ⟨2, Finset.mem_univ _, rfl⟩
    · exact ⟨3, Finset.mem_univ _, rfl⟩

/-- All `6` pairwise $\ell_1$-distances among `joosNodeOneOne`, `joosNodeTenThree`,
`joosNodeTwelveThree`, and `joosNodeFourteenOne` equal `10 / 7`. -/
theorem l1Norm_joosFourNodes_pairwise_eq_ten_sevenths :
    l1Norm (joosNodeOneOne - joosNodeTenThree) = 10 / 7 ∧
    l1Norm (joosNodeOneOne - joosNodeTwelveThree) = 10 / 7 ∧
    l1Norm (joosNodeOneOne - joosNodeFourteenOne) = 10 / 7 ∧
    l1Norm (joosNodeTenThree - joosNodeTwelveThree) = 10 / 7 ∧
    l1Norm (joosNodeTenThree - joosNodeFourteenOne) = 10 / 7 ∧
    l1Norm (joosNodeTwelveThree - joosNodeFourteenOne) = 10 / 7 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (rw [l1Norm_def, Fin.sum_univ_four]; simp [PiLp.sub_apply]; norm_num)

/-- The `4` named node points in `joosFourNodes` are pairwise distinct, so
`joosFourNodes.card = 4`. -/
theorem card_joosFourNodes : joosFourNodes.card = 4 := by
  let _ := Classical.decEq (EuclideanSpace ℝ (Fin 4))
  rw [joosFourNodes_def]
  have hinj : Function.Injective
      ![joosNodeOneOne, joosNodeTenThree, joosNodeTwelveThree, joosNodeFourteenOne] := by
    intro a b hab
    have h0 : l1Norm ((![joosNodeOneOne, joosNodeTenThree,
          joosNodeTwelveThree, joosNodeFourteenOne] a) -
        (![joosNodeOneOne, joosNodeTenThree,
          joosNodeTwelveThree, joosNodeFourteenOne] b)) = 0 := by
      rw [hab, sub_self, l1Norm_zero]
    obtain ⟨h12, h13, h14, h23, h24, h34⟩ := l1Norm_joosFourNodes_pairwise_eq_ten_sevenths
    by_contra hne
    fin_cases a <;> fin_cases b <;> simp at hne <;> dsimp at h0 <;>
      first | linarith | (rw [l1Norm_sub_comm] at h0; linarith)
  rw [Finset.card_image_of_injective Finset.univ hinj]; simp

/-- Covering witness showing that the `4`-point set
`{joosNodeOneOne, joosNodeTenThree, joosNodeTwelveThree, joosNodeFourteenOne}` is covered by `4`
homothetic translates `homotheticTranslate (unitCrossPolytope 4) (1 / 2) u` centred at the `4`
points of `joosFourNodes`, even though `1 / 2 < 5 / 7`. -/
theorem joosFourNodes_covered_by_four_half :
    joosFourNodes.card = 4 ∧ (1 / 2 : ℝ) < 5 / 7 ∧
      ({joosNodeOneOne, joosNodeTenThree, joosNodeTwelveThree, joosNodeFourteenOne} :
        Set (EuclideanSpace ℝ (Fin 4))) ⊆
        ⋃ u ∈ joosFourNodes, homotheticTranslate (unitCrossPolytope 4) (1 / 2) u := by
  refine ⟨card_joosFourNodes, by norm_num, fun x hx ↦ ?_⟩
  have hx' : x ∈ joosFourNodes := by
    rw [mem_joosFourNodes_iff]
    simpa [Set.mem_insert_iff, Set.mem_singleton_iff] using hx
  exact mem_iUnion₂.mpr ⟨x, hx', mem_homotheticTranslate_iff.mpr
    ⟨0, zero_mem_unitCrossPolytope 4, by simp⟩⟩

/-- Conditional exact evaluation of `coveringFunctional (unitCrossPolytope d) (2 * d + 4)`:
assuming `Convex.CrossPolytopeCoveringConjectureTwoMulAddFour`, for every `4 ≤ d` and
`m = 2 * d + 4`, `coveringFunctional (unitCrossPolytope d) m = (2 * d - 3) / (2 * d - 1)`. -/
theorem coveringFunctional_unitCrossPolytope_two_mul_add_four_of_conjecture
    (hconj : CrossPolytopeCoveringConjectureTwoMulAddFour) {d m : ℕ}
    (hd : 4 ≤ d) (hm : m = 2 * d + 4) :
    coveringFunctional (unitCrossPolytope d) m = (2 * (d : ℝ) - 3) / (2 * (d : ℝ) - 1) := by
  subst hm
  rcases eq_or_lt_of_le hd with rfl | hlt
  · exact coveringFunctional_unitCrossPolytope_two_mul_add_four_four rfl rfl
  · exact (crossPolytopeCoveringConjectureTwoMulAddFour_iff.mp hconj) d (by omega)

end TheoremFiveAndConjectureThree

end Papers.arxiv_2305_00569
