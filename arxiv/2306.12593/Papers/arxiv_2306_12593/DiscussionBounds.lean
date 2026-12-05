module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jason Vander Woude, Peter Dixon, A. Pavan,
   Jamie Radcliffe, N. V. Vinodchandran, "Neighborhood Variants of the KKM Lemma, Lebesgue
   Covering Theorem, and Sperner's Lemma on the Cube", arXiv:2306.12593v1,
   https://arxiv.org/abs/2306.12593v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_12593.NeighborhoodKKM
public import Papers.arxiv_2306_12593.Equivalence
public import Papers.arxiv_2306_12593.SecludedPartitions
import Mathlib.Order.Lattice.Nat
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic.Linarith

/-!
# Discussion Bounds, Secluded Partitions, Hamming Coloring, and Continuity

This module formalizes Section 4 (`4_discussion.tex:1-131`, `4_table.tex:1-19`, `4_figure.tex`)
of Vander Woude, Dixon, Pavan, Radcliffe, and Vinodchandran, *Neighborhood Variants of the KKM
Lemma, Lebesgue Covering Theorem, and Sperner's Lemma on the Cube* (`arXiv:2306.12593`).

## Main declarations

- `optimalOpenBallColors`, `optimalClosedBallColors`, `collapseColoring`,
  `optimalOpenBallColors_spec`, `optimalClosedBallColors_spec`: the ideal color-multiplicity
  functions $K^\circ(d, \varepsilon)$ and $\overline{K}(d, \varepsilon)$, together with the
  universal color-collapse lemma showing the threshold over `Fin d → Bool` governs all types.
- `optimalOpenBallColors_le_optimalClosedBallColors`, `optimalOpenBallColors_mono`,
  `optimalClosedBallColors_mono`, `dim_add_one_le_optimalOpenBallColors`,
  `optimalOpenBallColors_eq_two_pow_of_half_lt`, `optimalClosedBallColors_eq_two_pow_of_half_le`,
  `ceil_pow_le_optimalOpenBallColors`, `ceil_pow_half_le_optimalOpenBallColors`: basic bounds and
  monotonicity from Table 1.
- `secludedTileColoring`, `secludedTileBoolColoring`, `optimalClosedBallColors_le_dim_add_one`,
  `optimalOpenBallColors_eq_dim_add_one`, `optimalClosedBallColors_eq_dim_add_one`,
  `secludedBlockTileColoring`, `secludedBlockBoolColoring`,
  `optimalClosedBallColors_le_block_bound`: tight `d + 1` bounds for `0 < ε ≤ 1 / (2 * d)` and
  general block upper bounds.
- `hammingWeight`, `hammingColoring`, `isSLKKMColoring_hammingColoring`,
  `optimalOpenBallColors_half_le`, `optimalClosedBallColors_lt_half_le`: the parity-based Hamming
  coloring separating `K^\circ(d, 1 / 2) ≤ 2 ^ (d - 1) + 1` from
  `\overline{K}(d, 1 / 2) = 2 ^ d`.
- `not_mem_range_optimalOpenBallColors_between`,
  `not_mem_range_optimalClosedBallColors_between`, `optimalOpenBallColors_eventually_eq_nhdsLT`,
  `tendsto_optimalOpenBallColors_nhdsLT`, `tendsto_optimalClosedBallColors_nhdsLT`,
  `optimalClosedBallColors_const_on_Ioo`: range gaps, left-continuity via compactness on
  `unitCube d → (Fin d → Bool)`, and interval constancy.
- `const_lt_of_ceil_one_add_mul_le`, `kkm_lebesgue_of_forall_eps_openBall`: upper bound
  `c < 1.42` on linear base improvements and recovery of the classical KKM-Lebesgue theorem.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2306_12593

open MeasureTheory Set Filter CubicalKKM
open scoped Topology

section OptimalColorFunctions

/-- The ideal open-ball threshold $K^\circ(d, \varepsilon)$: the largest `κ : ℕ` such that every
SLKKM coloring of `[0, 1]^d` admits a point `p ∈ [0, 1]^d` whose open `ℓ_∞` `ε`-ball
intersects at least `κ` colors. -/
noncomputable def optimalOpenBallColors (d : ℕ) (ε : ℝ) : ℕ :=
  sSup {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
    ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors χ p ε).encard}

/-- Unfolding identity for `optimalOpenBallColors`. -/
theorem optimalOpenBallColors_def (d : ℕ) (ε : ℝ) :
    optimalOpenBallColors d ε =
      sSup {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors χ p ε).encard} := (rfl)

/-- The ideal closed-ball threshold $\overline{K}(d, \varepsilon)$: the largest `κ : ℕ` such that
every SLKKM coloring of `[0, 1]^d` admits a point `p ∈ [0, 1]^d` whose closed `ℓ_∞` `ε`-ball
intersects at least `κ` colors. -/
noncomputable def optimalClosedBallColors (d : ℕ) (ε : ℝ) : ℕ :=
  sSup {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
    ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors χ p ε).encard}

/-- Unfolding identity for `optimalClosedBallColors`. -/
theorem optimalClosedBallColors_def (d : ℕ) (ε : ℝ) :
    optimalClosedBallColors d ε =
      sSup {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors χ p ε).encard} := (rfl)

private lemma optimalOpenBallColors_nonempty (d : ℕ) (ε : ℝ) :
    {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors χ p ε).encard}.Nonempty :=
  ⟨0, fun _ _ ↦ ⟨0, zero_mem_unitCube d, by simp⟩⟩

private lemma optimalClosedBallColors_nonempty (d : ℕ) (ε : ℝ) :
    {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors χ p ε).encard}.Nonempty :=
  ⟨0, fun _ _ ↦ ⟨0, zero_mem_unitCube d, by simp⟩⟩

private lemma optimalOpenBallColors_upper (d : ℕ) (ε : ℝ) :
    2 ^ d ∈ upperBounds
      {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors χ p ε).encard} := by
  intro κ hκ
  obtain ⟨p, _, hcard⟩ :=
    hκ (orthantColoring d) (isFiniteSLKKMColoring_orthantColoring d).isSLKKMColoring
  have hle : (κ : ℕ∞) ≤ ((2 ^ d : ℕ) : ℕ∞) := by
    calc
      (κ : ℕ∞) ≤ (openBallColors (orthantColoring d) p ε).encard := hcard
      _ ≤ (Set.range (orthantColoring d)).encard :=
          Set.encard_le_encard (openBallColors_subset_range (orthantColoring d) p ε)
      _ = 2 ^ d := encard_range_orthantColoring d
      _ = ((2 ^ d : ℕ) : ℕ∞) := by norm_cast
  exact Nat.cast_le.mp hle

private lemma optimalClosedBallColors_upper (d : ℕ) (ε : ℝ) :
    2 ^ d ∈ upperBounds
      {κ : ℕ | ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors χ p ε).encard} := by
  intro κ hκ
  obtain ⟨p, _, hcard⟩ :=
    hκ (orthantColoring d) (isFiniteSLKKMColoring_orthantColoring d).isSLKKMColoring
  have hle : (κ : ℕ∞) ≤ ((2 ^ d : ℕ) : ℕ∞) := by
    calc
      (κ : ℕ∞) ≤ (closedBallColors (orthantColoring d) p ε).encard := hcard
      _ ≤ (Set.range (orthantColoring d)).encard :=
          Set.encard_le_encard (closedBallColors_subset_range (orthantColoring d) p ε)
      _ = 2 ^ d := encard_range_orthantColoring d
      _ = ((2 ^ d : ℕ) : ℕ∞) := by norm_cast
  exact Nat.cast_le.mp hle

/-- Every value of `optimalOpenBallColors d ε` is at most `2 ^ d`, witnessed by
`orthantColoring d`. -/
theorem optimalOpenBallColors_le_two_pow (d : ℕ) (ε : ℝ) :
    optimalOpenBallColors d ε ≤ 2 ^ d := by
  rw [optimalOpenBallColors_def]
  exact csSup_le (optimalOpenBallColors_nonempty d ε) (optimalOpenBallColors_upper d ε)

/-- Every value of `optimalClosedBallColors d ε` is at most `2 ^ d`, witnessed by
`orthantColoring d`. -/
theorem optimalClosedBallColors_le_two_pow (d : ℕ) (ε : ℝ) :
    optimalClosedBallColors d ε ≤ 2 ^ d := by
  rw [optimalClosedBallColors_def]
  exact csSup_le (optimalClosedBallColors_nonempty d ε) (optimalClosedBallColors_upper d ε)

/-- Collapse an arbitrary coloring `χ : unitCube d → C` into `Fin d → Bool`, setting coordinate `i`
to `true` iff some point of the same `χ`-color lies on the `x i = 1` facet. -/
noncomputable def collapseColoring {d : ℕ} {C : Type*} (χ : unitCube d → C) :
    unitCube d → (Fin d → Bool) :=
  fun x i ↦ by classical exact decide (∃ y : unitCube d, y.1 i = 1 ∧ χ y = χ x)

/-- Unfolding identity for `collapseColoring`. -/
theorem collapseColoring_def {d : ℕ} {C : Type*} (χ : unitCube d → C) :
    collapseColoring χ =
      fun x i ↦ by classical exact decide (∃ y : unitCube d, y.1 i = 1 ∧ χ y = χ x) := (rfl)

/-- Coordinatewise evaluation of `collapseColoring`. -/
@[simp, grind =]
theorem collapseColoring_apply {d : ℕ} {C : Type*} (χ : unitCube d → C)
    (x : unitCube d) (i : Fin d) :
    collapseColoring χ x i =
      by classical exact decide (∃ y : unitCube d, y.1 i = 1 ∧ χ y = χ x) := (rfl)

/-- Collapsing an SLKKM coloring preserves the SLKKM condition. -/
theorem isSLKKMColoring_collapseColoring {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) :
    IsSLKKMColoring (unitCube d) (collapseColoring χ) := by
  classical
  refine isSLKKMColoring_iff.mpr fun x y hxy hEq ↦ ?_
  obtain ⟨hx, hy, i, ⟨h0, h1⟩ | ⟨h1, h0⟩⟩ := onOppositeFaces_iff.mp hxy
  · have hy_true : collapseColoring χ y i = true := by
      rw [collapseColoring_apply, decide_eq_true_eq]
      exact ⟨y, h1, rfl⟩
    have hx_true : collapseColoring χ x i = true := (congrFun hEq i).trans hy_true
    rw [collapseColoring_apply, decide_eq_true_eq] at hx_true
    obtain ⟨z, hz1, hzx⟩ := hx_true
    exact hχ.ne_of_coord_zero_one hx z.2 h0 hz1 hzx.symm
  · have hx_true : collapseColoring χ x i = true := by
      rw [collapseColoring_apply, decide_eq_true_eq]
      exact ⟨x, h1, rfl⟩
    have hy_true : collapseColoring χ y i = true := (congrFun hEq.symm i).trans hx_true
    rw [collapseColoring_apply, decide_eq_true_eq] at hy_true
    obtain ⟨z, hz1, hzy⟩ := hy_true
    exact hχ.ne_of_coord_zero_one hy z.2 h0 hz1 hzy.symm

/-- Collapsing colors cannot increase the number of colors in any open `ℓ_∞` ball. -/
theorem encard_openBallColors_collapseColoring_le {d : ℕ} {C : Type*} (χ : unitCube d → C)
    (p : Fin d → ℝ) (ε : ℝ) :
    (openBallColors (collapseColoring χ) p ε).encard ≤ (openBallColors χ p ε).encard := by
  let f : C → (Fin d → Bool) := fun c i ↦
    by classical exact decide (∃ y : unitCube d, y.1 i = 1 ∧ χ y = c)
  have hsub : openBallColors (collapseColoring χ) p ε ⊆ f '' openBallColors χ p ε := by
    rintro v hv
    obtain ⟨x, hx_ball, rfl⟩ := (mem_openBallColors_iff (collapseColoring χ) p ε v).mp hv
    exact ⟨χ x, (mem_openBallColors_iff χ p ε (χ x)).mpr ⟨x, hx_ball, rfl⟩, rfl⟩
  exact (Set.encard_le_encard hsub).trans (Set.encard_image_le f _)

/-- Collapsing colors cannot increase the number of colors in any closed `ℓ_∞` ball. -/
theorem encard_closedBallColors_collapseColoring_le {d : ℕ} {C : Type*} (χ : unitCube d → C)
    (p : Fin d → ℝ) (ε : ℝ) :
    (closedBallColors (collapseColoring χ) p ε).encard ≤ (closedBallColors χ p ε).encard := by
  let f : C → (Fin d → Bool) := fun c i ↦
    by classical exact decide (∃ y : unitCube d, y.1 i = 1 ∧ χ y = c)
  have hsub : closedBallColors (collapseColoring χ) p ε ⊆ f '' closedBallColors χ p ε := by
    rintro v hv
    obtain ⟨x, hx_ball, rfl⟩ := (mem_closedBallColors_iff (collapseColoring χ) p ε v).mp hv
    exact ⟨χ x, (mem_closedBallColors_iff χ p ε (χ x)).mpr ⟨x, hx_ball, rfl⟩, rfl⟩
  exact (Set.encard_le_encard hsub).trans (Set.encard_image_le f _)

/-- `optimalOpenBallColors d ε` is achieved as a guaranteed open-ball color count for every
SLKKM coloring `χ : unitCube d → C` over any color type `C`. -/
theorem optimalOpenBallColors_spec {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) (ε : ℝ) :
    ∃ p ∈ unitCube d, (optimalOpenBallColors d ε : ℕ∞) ≤ (openBallColors χ p ε).encard := by
  have hmem : optimalOpenBallColors d ε ∈
      {κ : ℕ | ∀ ζ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) ζ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors ζ p ε).encard} := by
    rw [optimalOpenBallColors_def]
    exact Nat.sSup_mem (optimalOpenBallColors_nonempty d ε)
      ⟨2 ^ d, optimalOpenBallColors_upper d ε⟩
  obtain ⟨p, hp, hcard⟩ := hmem (collapseColoring χ) (isSLKKMColoring_collapseColoring hχ)
  exact ⟨p, hp, hcard.trans (encard_openBallColors_collapseColoring_le χ p ε)⟩

/-- Maximality of `optimalOpenBallColors d ε`: any threshold valid across `Fin d → Bool`-valued
SLKKM colorings is at most `optimalOpenBallColors d ε`. -/
theorem optimalOpenBallColors_maximal {d κ : ℕ} {ε : ℝ}
    (hκ : ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors χ p ε).encard) :
    κ ≤ optimalOpenBallColors d ε := by
  rw [optimalOpenBallColors_def]
  exact le_csSup ⟨2 ^ d, optimalOpenBallColors_upper d ε⟩ hκ

/-- Equivalence between quantifying over all SLKKM colorings into any type `C : Type u` and
quantifying over `Fin d → Bool`-valued SLKKM colorings for open-ball thresholds. -/
theorem optimalOpenBallColors_iff_all_types.{u} (d κ : ℕ) (ε : ℝ) :
    (∀ {C : Type u} (χ : unitCube d → C), IsSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors χ p ε).encard) ↔
      (∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (openBallColors χ p ε).encard) := by
  constructor
  · intro h χ hχ
    let χ' : unitCube d → ULift.{u} (Fin d → Bool) := Equiv.ulift.symm ∘ χ
    obtain ⟨p, hp, hcard⟩ := h χ' (hχ.comp_inj Equiv.ulift.symm.injective)
    refine ⟨p, hp, hcard.trans ?_⟩
    have himg : openBallColors χ' p ε = Equiv.ulift.symm '' openBallColors χ p ε := by
      ext v
      simp only [mem_openBallColors_iff, Set.mem_image, χ', Function.comp_apply]
      constructor
      · rintro ⟨x, hx_ball, rfl⟩
        exact ⟨χ x, ⟨x, hx_ball, rfl⟩, rfl⟩
      · rintro ⟨c, ⟨x, hx_ball, rfl⟩, rfl⟩
        exact ⟨x, hx_ball, rfl⟩
    rw [himg, Equiv.ulift.symm.injective.encard_image]
  · intro h C χ hχ
    obtain ⟨p, hp, hcard⟩ := h (collapseColoring χ) (isSLKKMColoring_collapseColoring hχ)
    exact ⟨p, hp, hcard.trans (encard_openBallColors_collapseColoring_le χ p ε)⟩

/-- `optimalClosedBallColors d ε` is achieved as a guaranteed closed-ball color count for every
SLKKM coloring `χ : unitCube d → C` over any color type `C`. -/
theorem optimalClosedBallColors_spec {d : ℕ} {C : Type*} {χ : unitCube d → C}
    (hχ : IsSLKKMColoring (unitCube d) χ) (ε : ℝ) :
    ∃ p ∈ unitCube d, (optimalClosedBallColors d ε : ℕ∞) ≤ (closedBallColors χ p ε).encard := by
  have hmem : optimalClosedBallColors d ε ∈
      {κ : ℕ | ∀ ζ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) ζ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors ζ p ε).encard} := by
    rw [optimalClosedBallColors_def]
    exact Nat.sSup_mem (optimalClosedBallColors_nonempty d ε)
      ⟨2 ^ d, optimalClosedBallColors_upper d ε⟩
  obtain ⟨p, hp, hcard⟩ := hmem (collapseColoring χ) (isSLKKMColoring_collapseColoring hχ)
  exact ⟨p, hp, hcard.trans (encard_closedBallColors_collapseColoring_le χ p ε)⟩

/-- Maximality of `optimalClosedBallColors d ε`: any threshold valid across `Fin d → Bool`-valued
SLKKM colorings is at most `optimalClosedBallColors d ε`. -/
theorem optimalClosedBallColors_maximal {d κ : ℕ} {ε : ℝ}
    (hκ : ∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors χ p ε).encard) :
    κ ≤ optimalClosedBallColors d ε := by
  rw [optimalClosedBallColors_def]
  exact le_csSup ⟨2 ^ d, optimalClosedBallColors_upper d ε⟩ hκ

/-- Equivalence between quantifying over all SLKKM colorings into any type `C : Type u` and
quantifying over `Fin d → Bool`-valued SLKKM colorings for closed-ball thresholds. -/
theorem optimalClosedBallColors_iff_all_types.{u} (d κ : ℕ) (ε : ℝ) :
    (∀ {C : Type u} (χ : unitCube d → C), IsSLKKMColoring (unitCube d) χ →
      ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors χ p ε).encard) ↔
      (∀ χ : unitCube d → (Fin d → Bool), IsSLKKMColoring (unitCube d) χ →
        ∃ p ∈ unitCube d, (κ : ℕ∞) ≤ (closedBallColors χ p ε).encard) := by
  constructor
  · intro h χ hχ
    let χ' : unitCube d → ULift.{u} (Fin d → Bool) := Equiv.ulift.symm ∘ χ
    obtain ⟨p, hp, hcard⟩ := h χ' (hχ.comp_inj Equiv.ulift.symm.injective)
    refine ⟨p, hp, hcard.trans ?_⟩
    have himg : closedBallColors χ' p ε = Equiv.ulift.symm '' closedBallColors χ p ε := by
      ext v
      simp only [mem_closedBallColors_iff, Set.mem_image, χ', Function.comp_apply]
      constructor
      · rintro ⟨x, hx_ball, rfl⟩
        exact ⟨χ x, ⟨x, hx_ball, rfl⟩, rfl⟩
      · rintro ⟨c, ⟨x, hx_ball, rfl⟩, rfl⟩
        exact ⟨x, hx_ball, rfl⟩
    rw [himg, Equiv.ulift.symm.injective.encard_image]
  · intro h C χ hχ
    obtain ⟨p, hp, hcard⟩ := h (collapseColoring χ) (isSLKKMColoring_collapseColoring hχ)
    exact ⟨p, hp, hcard.trans (encard_closedBallColors_collapseColoring_le χ p ε)⟩

end OptimalColorFunctions

section BasicBoundsAndMonotonicity

/-- For all `d` and `ε`, `K^\circ(d, ε) ≤ \overline{K}(d, ε)`. -/
theorem optimalOpenBallColors_le_optimalClosedBallColors (d : ℕ) (ε : ℝ) :
    optimalOpenBallColors d ε ≤ optimalClosedBallColors d ε := by
  refine optimalClosedBallColors_maximal fun χ hχ ↦ ?_
  obtain ⟨p, hp, hcard⟩ := optimalOpenBallColors_spec hχ ε
  exact ⟨p, hp, hcard.trans (Set.encard_le_encard (openBallColors_subset_closedBallColors χ p ε))⟩

/-- `optimalOpenBallColors d` is monotone non-decreasing in `ε`. -/
theorem optimalOpenBallColors_mono {d : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    optimalOpenBallColors d ε₁ ≤ optimalOpenBallColors d ε₂ := by
  refine optimalOpenBallColors_maximal fun χ hχ ↦ ?_
  obtain ⟨p, hp, hcard⟩ := optimalOpenBallColors_spec hχ ε₁
  exact ⟨p, hp, hcard.trans (Set.encard_le_encard (openBallColors_mono χ p hε))⟩

/-- `optimalClosedBallColors d` is monotone non-decreasing in `ε`. -/
theorem optimalClosedBallColors_mono {d : ℕ} {ε₁ ε₂ : ℝ} (hε : ε₁ ≤ ε₂) :
    optimalClosedBallColors d ε₁ ≤ optimalClosedBallColors d ε₂ := by
  refine optimalClosedBallColors_maximal fun χ hχ ↦ ?_
  obtain ⟨p, hp, hcard⟩ := optimalClosedBallColors_spec hχ ε₁
  exact ⟨p, hp, hcard.trans (Set.encard_le_encard (closedBallColors_mono χ p hε))⟩

/-- `optimalOpenBallColors d` is monotone as a function of `ε`. -/
theorem monotone_optimalOpenBallColors (d : ℕ) : Monotone (optimalOpenBallColors d) :=
  fun _ _ h ↦ optimalOpenBallColors_mono h

/-- `optimalClosedBallColors d` is monotone as a function of `ε`. -/
theorem monotone_optimalClosedBallColors (d : ℕ) : Monotone (optimalClosedBallColors d) :=
  fun _ _ h ↦ optimalClosedBallColors_mono h

/-- Whenever `ε₁ < ε₂`, `\overline{K}(d, ε₁) ≤ K^\circ(d, ε₂)`. -/
theorem optimalClosedBallColors_le_optimalOpenBallColors_of_lt {d : ℕ} {ε₁ ε₂ : ℝ}
    (hε : ε₁ < ε₂) :
    optimalClosedBallColors d ε₁ ≤ optimalOpenBallColors d ε₂ := by
  refine optimalOpenBallColors_maximal fun χ hχ ↦ ?_
  obtain ⟨p, hp, hcard⟩ := optimalClosedBallColors_spec hχ ε₁
  exact ⟨p, hp, hcard.trans
    (Set.encard_le_encard (closedBallColors_subset_openBallColors_of_lt χ p hε))⟩

/-- Classical lower bound: `d + 1 ≤ K^\circ(d, ε)` for all `ε > 0`. -/
theorem dim_add_one_le_optimalOpenBallColors {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    d + 1 ≤ optimalOpenBallColors d ε := by
  refine optimalOpenBallColors_maximal fun χ hχ ↦ ?_
  obtain ⟨p, hp, hmul⟩ := exists_point_open_nhd_multiplicity hχ
  refine ⟨p, hp, ?_⟩
  have hcard := hmul (Metric.ball p ε) Metric.isOpen_ball (Metric.mem_ball_self hε)
  simpa [openBallColors_def] using hcard

/-- Classical lower bound: `d + 1 ≤ \overline{K}(d, ε)` for all `ε > 0`. -/
theorem dim_add_one_le_optimalClosedBallColors {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    d + 1 ≤ optimalClosedBallColors d ε :=
  (dim_add_one_le_optimalOpenBallColors hε).trans
    (optimalOpenBallColors_le_optimalClosedBallColors d ε)

/-- For `1 / 2 < ε`, `K^\circ(d, ε) = 2 ^ d`. -/
theorem optimalOpenBallColors_eq_two_pow_of_half_lt {d : ℕ} {ε : ℝ} (hε : 1 / 2 < ε) :
    optimalOpenBallColors d ε = 2 ^ d := by
  refine le_antisymm (optimalOpenBallColors_le_two_pow d ε) ?_
  refine optimalOpenBallColors_maximal fun χ hχ ↦ ?_
  obtain ⟨hp, hcard⟩ := neighborhood_kkm_lebesgue_two_pow hχ hε
  exact ⟨fun _ ↦ 1 / 2, hp, hcard⟩

/-- For `1 / 2 ≤ ε`, `\overline{K}(d, ε) = 2 ^ d`. -/
theorem optimalClosedBallColors_eq_two_pow_of_half_le {d : ℕ} {ε : ℝ} (hε : 1 / 2 ≤ ε) :
    optimalClosedBallColors d ε = 2 ^ d := by
  refine le_antisymm (optimalClosedBallColors_le_two_pow d ε) ?_
  refine optimalClosedBallColors_maximal fun χ hχ ↦ ?_
  let p : Fin d → ℝ := fun _ ↦ 1 / 2
  have hp_mem : p ∈ unitCube d := mem_unitCube_iff.mpr fun _ ↦ ⟨by norm_num, by norm_num⟩
  refine ⟨p, hp_mem, ?_⟩
  let f : (Fin d → Bool) → (Fin d → Bool) := fun v ↦ χ ⟨vertexVec v, vertexVec_mem_unitCube v⟩
  have hf_inj : Function.Injective f := by
    intro u v huv
    by_contra hne
    exact hχ.ne_of_onOppositeFaces (onOppositeFaces_vertexVec_of_ne hne) huv
  have hsub : Set.range f ⊆ closedBallColors χ p ε := by
    rintro c ⟨v, rfl⟩
    refine (mem_closedBallColors_iff χ p ε _).mpr ⟨⟨vertexVec v, vertexVec_mem_unitCube v⟩, ?_, rfl⟩
    rw [Metric.mem_closedBall, dist_pi_le_iff (by linarith)]
    intro i
    change |vertexVec v i - 1 / 2| ≤ ε
    rw [vertexVec_apply]
    cases v i <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> norm_num <;> exact hε
  have henc : (Set.range f).encard = ((2 ^ d : ℕ) : ℕ∞) := by
    rw [← Set.image_univ, hf_inj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [← henc]
  exact Set.encard_le_encard hsub

/-- Main-theorem lower bound on `K^\circ(d, ε)` for all `ε > 0`. -/
theorem ceil_pow_le_optimalOpenBallColors {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Nat.ceil ((1 + ε / (1 + ε)) ^ d) ≤ optimalOpenBallColors d ε :=
  optimalOpenBallColors_maximal fun _ hχ ↦ neighborhood_kkm_lebesgue_theorem hχ hε

/-- Main-theorem lower bound on `K^\circ(d, ε)` for `0 < ε ≤ 1 / 2`. -/
theorem ceil_pow_half_le_optimalOpenBallColors {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    Nat.ceil ((1 + 2 / 3 * ε) ^ d) ≤ optimalOpenBallColors d ε :=
  optimalOpenBallColors_maximal fun _ hχ ↦ neighborhood_kkm_lebesgue_theorem_half hχ hε hε_half

/-- Main-theorem lower bound on `\overline{K}(d, ε)` for all `ε > 0`. -/
theorem ceil_pow_le_optimalClosedBallColors {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Nat.ceil ((1 + ε / (1 + ε)) ^ d) ≤ optimalClosedBallColors d ε :=
  (ceil_pow_le_optimalOpenBallColors hε).trans
    (optimalOpenBallColors_le_optimalClosedBallColors d ε)

/-- Main-theorem lower bound on `\overline{K}(d, ε)` for `0 < ε ≤ 1 / 2`. -/
theorem ceil_pow_half_le_optimalClosedBallColors {d : ℕ} {ε : ℝ} (hε : 0 < ε)
    (hε_half : ε ≤ 1 / 2) :
    Nat.ceil ((1 + 2 / 3 * ε) ^ d) ≤ optimalClosedBallColors d ε :=
  (ceil_pow_half_le_optimalOpenBallColors hε hε_half).trans
    (optimalOpenBallColors_le_optimalClosedBallColors d ε)

end BasicBoundsAndMonotonicity

section SecludedUpperBounds

/-- The SLKKM coloring on `unitCube d` induced by the `(d + 1, 1 / (2 * d))`-secluded
half-open unit cube partition `secludedTile`. -/
noncomputable def secludedTileColoring (d : ℕ) : unitCube d → (Fin d → ℤ) :=
  fun x ↦ secludedTileIndex x.1

/-- Unfolding identity for `secludedTileColoring`. -/
theorem secludedTileColoring_def (d : ℕ) :
    secludedTileColoring d = fun x ↦ secludedTileIndex x.1 := (rfl)

/-- Pointwise evaluation of `secludedTileColoring`. -/
@[simp, grind =]
theorem secludedTileColoring_apply {d : ℕ} (x : unitCube d) :
    secludedTileColoring d x = secludedTileIndex x.1 := (rfl)

/-- `secludedTileColoring d` is an SLKKM coloring of `unitCube d`. -/
theorem isSLKKMColoring_secludedTileColoring (d : ℕ) :
    IsSLKKMColoring (unitCube d) (secludedTileColoring d) := by
  refine isSLKKMColoring_iff.mpr fun x y hxy ↦ ?_
  obtain ⟨_, _, i, hcoord⟩ := onOppositeFaces_iff.mp hxy
  exact secludedTileIndex_ne_of_opposite_faces ⟨i, hcoord⟩

/-- `secludedTileColoring d` uses exactly `2 ^ d` colors (`4_discussion.tex`, Footnote 6). -/
theorem encard_range_secludedTileColoring (d : ℕ) :
    (Set.range (secludedTileColoring d)).encard = (2 ^ d : ℕ∞) := by
  have hrange : Set.range (secludedTileColoring d) =
      secludedTileIndex '' Set.Icc (0 : Fin d → ℝ) 1 := by
    ext k
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, (unitCube_def d ▸ x.2), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, unitCube_def d ▸ hx⟩, rfl⟩
  rw [hrange]
  exact (secludedTile_cube_inter_cards d).2.1

/-- Each color class of `secludedTileColoring d` is a coordinatewise product box
(`4_discussion.tex`, Footnote 7). -/
theorem secludedTileColoring_preimage_eq_pi (d : ℕ) (k : Fin d → ℤ) :
    Subtype.val '' (secludedTileColoring d ⁻¹' {k}) =
      Set.pi Set.univ
        fun i ↦ Set.Icc (0 : ℝ) 1 ∩ Set.Ico (secludedShift k i) (secludedShift k i + 1) := by
  have hpre : Subtype.val '' (secludedTileColoring d ⁻¹' {k}) =
      {x ∈ Set.Icc (0 : Fin d → ℝ) 1 | secludedTileIndex x = k} := by
    ext x
    constructor
    · rintro ⟨y, hy, rfl⟩
      exact ⟨unitCube_def d ▸ y.2, hy⟩
    · rintro ⟨hx, hxk⟩
      exact ⟨⟨x, unitCube_def d ▸ hx⟩, hxk, rfl⟩
  rw [hpre]
  exact (secludedTile_cube_inter_cards d).2.2 k

/-- For `1 ≤ d` and `0 ≤ ε ≤ 1 / (2 * d)`, every closed `ε`-ball hits at most `d + 1` colors of
`secludedTileColoring d`. -/
theorem encard_closedBallColors_secludedTileColoring_le {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ)
    {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (d : ℝ))) :
    (closedBallColors (secludedTileColoring d) p ε).encard ≤ (d + 1 : ℕ∞) := by
  have hsub : closedBallColors (secludedTileColoring d) p ε ⊆
      {k : Fin d → ℤ | (Metric.closedBall p ε ∩ secludedTile k).Nonempty} := by
    rintro k hk
    obtain ⟨x, hx_ball, rfl⟩ := (mem_closedBallColors_iff (secludedTileColoring d) p ε k).mp hk
    exact ⟨x.1, hx_ball, mem_secludedTile_secludedTileIndex x.1⟩
  exact (Set.encard_le_encard hsub).trans (secludedTile_ball_encard_le hd p hε₀ hε)

private noncomputable def rangeEquivBool {d : ℕ} {C : Type*} (f : unitCube d → C)
    (hcard : (Set.range f).encard = (2 ^ d : ℕ∞)) :
    Set.range f ≃ (Fin d → Bool) := by
  classical
  have hfin : (Set.range f).Finite := Set.finite_of_encard_eq_coe hcard
  have : Fintype (Set.range f) := hfin.fintype
  refine Fintype.equivOfCardEq ?_
  have h1 : (Fintype.card (Set.range f) : ℕ∞) = (2 ^ d : ℕ∞) := by
    rw [← Nat.card_eq_fintype_card, ← ENat.card_eq_coe_natCard, ENat.card_coe_set_eq, hcard]
  have h2 : Fintype.card (Fin d → Bool) = 2 ^ d := by
    rw [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]
  exact (Nat.cast_injective h1).trans h2.symm

/-- Bijective `(Fin d → Bool)`-valued relabeling of `secludedTileColoring d`. -/
noncomputable def secludedTileBoolColoring (d : ℕ) : unitCube d → (Fin d → Bool) :=
  rangeEquivBool (secludedTileColoring d) (encard_range_secludedTileColoring d) ∘
    Set.rangeFactorization (secludedTileColoring d)

/-- `secludedTileBoolColoring d` is an SLKKM coloring of `unitCube d`. -/
theorem isSLKKMColoring_secludedTileBoolColoring (d : ℕ) :
    IsSLKKMColoring (unitCube d) (secludedTileBoolColoring d) :=
  (isSLKKMColoring_secludedTileColoring d).rangeRestrict.comp_inj
    (rangeEquivBool (secludedTileColoring d) (encard_range_secludedTileColoring d)).injective

/-- Two points receive the same `secludedTileBoolColoring d` color iff they lie in the same
secluded tile. -/
theorem secludedTileBoolColoring_eq_iff (d : ℕ) (x y : unitCube d) :
    secludedTileBoolColoring d x = secludedTileBoolColoring d y ↔
      secludedTileColoring d x = secludedTileColoring d y := by
  dsimp only [secludedTileBoolColoring, Function.comp_apply]
  rw [(rangeEquivBool (secludedTileColoring d)
    (encard_range_secludedTileColoring d)).apply_eq_iff_eq, Subtype.ext_iff]
  rfl

/-- For `1 ≤ d` and `0 ≤ ε ≤ 1 / (2 * d)`, every closed `ε`-ball hits at most `d + 1` colors of
`secludedTileBoolColoring d`. -/
theorem encard_closedBallColors_secludedTileBoolColoring_le {d : ℕ} (hd : 1 ≤ d)
    (p : Fin d → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (d : ℝ))) :
    (closedBallColors (secludedTileBoolColoring d) p ε).encard ≤ (d + 1 : ℕ∞) := by
  classical
  let e := rangeEquivBool (secludedTileColoring d) (encard_range_secludedTileColoring d)
  let g : (Fin d → ℤ) → (Fin d → Bool) :=
    fun k ↦ if hk : k ∈ Set.range (secludedTileColoring d) then e ⟨k, hk⟩ else fun _ ↦ false
  have hsub : closedBallColors (secludedTileBoolColoring d) p ε ⊆
      g '' closedBallColors (secludedTileColoring d) p ε := by
    rintro v hv
    obtain ⟨x, hx_ball, rfl⟩ :=
      (mem_closedBallColors_iff (secludedTileBoolColoring d) p ε v).mp hv
    refine ⟨secludedTileColoring d x,
      (mem_closedBallColors_iff (secludedTileColoring d) p ε _).mpr ⟨x, hx_ball, rfl⟩, ?_⟩
    have hx_mem : secludedTileColoring d x ∈ Set.range (secludedTileColoring d) := ⟨x, rfl⟩
    dsimp only [g]
    split_ifs
    · rfl
  calc
    (closedBallColors (secludedTileBoolColoring d) p ε).encard
      ≤ (g '' closedBallColors (secludedTileColoring d) p ε).encard :=
        Set.encard_le_encard hsub
    _ ≤ (closedBallColors (secludedTileColoring d) p ε).encard := Set.encard_image_le g _
    _ ≤ (d + 1 : ℕ∞) := encard_closedBallColors_secludedTileColoring_le hd p hε₀ hε

/-- For `1 ≤ d` and `0 ≤ ε ≤ 1 / (2 * d)`, `\overline{K}(d, ε) ≤ d + 1`. -/
theorem optimalClosedBallColors_le_dim_add_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (d : ℝ))) :
    optimalClosedBallColors d ε ≤ d + 1 := by
  obtain ⟨p, _, hcard⟩ :=
    optimalClosedBallColors_spec (isSLKKMColoring_secludedTileBoolColoring d) ε
  have hle := hcard.trans (encard_closedBallColors_secludedTileBoolColoring_le hd p hε₀ hε)
  exact_mod_cast hle

/-- Exact value for small `ε`: for `1 ≤ d` and `0 < ε ≤ 1 / (2 * d)`, `K^\circ(d, ε) = d + 1`. -/
theorem optimalOpenBallColors_eq_dim_add_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1 / (2 * (d : ℝ))) :
    optimalOpenBallColors d ε = d + 1 :=
  le_antisymm
    ((optimalOpenBallColors_le_optimalClosedBallColors d ε).trans
      (optimalClosedBallColors_le_dim_add_one hd hε₀.le hε))
    (dim_add_one_le_optimalOpenBallColors hε₀)

/-- Exact value for small `ε`: for `1 ≤ d` and `0 < ε ≤ 1 / (2 * d)`,
`\overline{K}(d, ε) = d + 1`. -/
theorem optimalClosedBallColors_eq_dim_add_one {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (hε₀ : 0 < ε) (hε : ε ≤ 1 / (2 * (d : ℝ))) :
    optimalClosedBallColors d ε = d + 1 :=
  le_antisymm
    (optimalClosedBallColors_le_dim_add_one hd hε₀.le hε)
    (dim_add_one_le_optimalClosedBallColors hε₀)

/-- The SLKKM coloring on `unitCube d` induced by the blockwise secluded unit-cube partition
`secludedBlockTile hn`. -/
noncomputable def secludedBlockTileColoring (d n : ℕ) (hn : 1 ≤ n) :
    unitCube d → (Fin d → ℤ) :=
  fun x ↦ secludedBlockTileIndex hn x.1

/-- Unfolding identity for `secludedBlockTileColoring`. -/
theorem secludedBlockTileColoring_def (d n : ℕ) (hn : 1 ≤ n) :
    secludedBlockTileColoring d n hn = fun x ↦ secludedBlockTileIndex hn x.1 := (rfl)

/-- Pointwise evaluation of `secludedBlockTileColoring`. -/
@[simp, grind =]
theorem secludedBlockTileColoring_apply {d n : ℕ} (hn : 1 ≤ n) (x : unitCube d) :
    secludedBlockTileColoring d n hn x = secludedBlockTileIndex hn x.1 := (rfl)

/-- `secludedBlockTileColoring d n hn` is an SLKKM coloring of `unitCube d`. -/
theorem isSLKKMColoring_secludedBlockTileColoring (d n : ℕ) (hn : 1 ≤ n) :
    IsSLKKMColoring (unitCube d) (secludedBlockTileColoring d n hn) := by
  refine isSLKKMColoring_iff.mpr fun x y hxy ↦ ?_
  obtain ⟨_, _, i, hcoord⟩ := onOppositeFaces_iff.mp hxy
  exact secludedBlockTileIndex_ne_of_opposite_faces hn ⟨i, hcoord⟩

/-- `secludedBlockTileColoring d n hn` uses exactly `2 ^ d` colors. -/
theorem encard_range_secludedBlockTileColoring (d n : ℕ) (hn : 1 ≤ n) :
    (Set.range (secludedBlockTileColoring d n hn)).encard = (2 ^ d : ℕ∞) := by
  have hrange : Set.range (secludedBlockTileColoring d n hn) =
      secludedBlockTileIndex hn '' Set.Icc (0 : Fin d → ℝ) 1 := by
    ext k
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, (unitCube_def d ▸ x.2), rfl⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨⟨x, unitCube_def d ▸ hx⟩, rfl⟩
  rw [hrange]
  exact (secludedBlockTile_cube_inter_cards d hn).2.1

/-- For `1 ≤ n` and `0 ≤ ε ≤ 1 / (2 * n)`, every closed `ε`-ball hits at most
`(n + 1) ^ ((d + n - 1) / n)` colors of `secludedBlockTileColoring d n hn`. -/
theorem encard_closedBallColors_secludedBlockTileColoring_le {d n : ℕ} (hn : 1 ≤ n)
    (p : Fin d → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (n : ℝ))) :
    (closedBallColors (secludedBlockTileColoring d n hn) p ε).encard ≤
      ((n + 1 : ℕ) ^ ((d + n - 1) / n) : ℕ∞) := by
  have hsub : closedBallColors (secludedBlockTileColoring d n hn) p ε ⊆
      {k : Fin d → ℤ | (Metric.closedBall p ε ∩ secludedBlockTile hn k).Nonempty} := by
    rintro k hk
    obtain ⟨x, hx_ball, rfl⟩ :=
      (mem_closedBallColors_iff (secludedBlockTileColoring d n hn) p ε k).mp hk
    exact ⟨x.1, hx_ball, mem_secludedBlockTile_secludedBlockTileIndex hn x.1⟩
  exact (Set.encard_le_encard hsub).trans (secludedBlockTile_ball_encard_le hn p hε₀ hε)

/-- Bijective `(Fin d → Bool)`-valued relabeling of `secludedBlockTileColoring d n hn`. -/
noncomputable def secludedBlockBoolColoring (d n : ℕ) (hn : 1 ≤ n) :
    unitCube d → (Fin d → Bool) :=
  rangeEquivBool (secludedBlockTileColoring d n hn)
    (encard_range_secludedBlockTileColoring d n hn) ∘
    Set.rangeFactorization (secludedBlockTileColoring d n hn)

/-- `secludedBlockBoolColoring d n hn` is an SLKKM coloring of `unitCube d`. -/
theorem isSLKKMColoring_secludedBlockBoolColoring (d n : ℕ) (hn : 1 ≤ n) :
    IsSLKKMColoring (unitCube d) (secludedBlockBoolColoring d n hn) :=
  (isSLKKMColoring_secludedBlockTileColoring d n hn).rangeRestrict.comp_inj
    (rangeEquivBool (secludedBlockTileColoring d n hn)
      (encard_range_secludedBlockTileColoring d n hn)).injective

/-- Two points receive the same `secludedBlockBoolColoring d n hn` color iff they lie in the
same blockwise secluded tile. -/
theorem secludedBlockBoolColoring_eq_iff (d n : ℕ) (hn : 1 ≤ n) (x y : unitCube d) :
    secludedBlockBoolColoring d n hn x = secludedBlockBoolColoring d n hn y ↔
      secludedBlockTileColoring d n hn x = secludedBlockTileColoring d n hn y := by
  dsimp only [secludedBlockBoolColoring, Function.comp_apply]
  rw [(rangeEquivBool (secludedBlockTileColoring d n hn)
    (encard_range_secludedBlockTileColoring d n hn)).apply_eq_iff_eq, Subtype.ext_iff]
  rfl

/-- For `1 ≤ n` and `0 ≤ ε ≤ 1 / (2 * n)`, every closed `ε`-ball hits at most
`(n + 1) ^ ((d + n - 1) / n)` colors of `secludedBlockBoolColoring d n hn`. -/
theorem encard_closedBallColors_secludedBlockBoolColoring_le {d n : ℕ} (hn : 1 ≤ n)
    (p : Fin d → ℝ) {ε : ℝ} (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (n : ℝ))) :
    (closedBallColors (secludedBlockBoolColoring d n hn) p ε).encard ≤
      ((n + 1 : ℕ) ^ ((d + n - 1) / n) : ℕ∞) := by
  classical
  let e := rangeEquivBool (secludedBlockTileColoring d n hn)
    (encard_range_secludedBlockTileColoring d n hn)
  let g : (Fin d → ℤ) → (Fin d → Bool) := fun k ↦
    if hk : k ∈ Set.range (secludedBlockTileColoring d n hn) then e ⟨k, hk⟩ else fun _ ↦ false
  have hsub : closedBallColors (secludedBlockBoolColoring d n hn) p ε ⊆
      g '' closedBallColors (secludedBlockTileColoring d n hn) p ε := by
    rintro v hv
    obtain ⟨x, hx_ball, rfl⟩ :=
      (mem_closedBallColors_iff (secludedBlockBoolColoring d n hn) p ε v).mp hv
    refine ⟨secludedBlockTileColoring d n hn x,
      (mem_closedBallColors_iff (secludedBlockTileColoring d n hn) p ε _).mpr
        ⟨x, hx_ball, rfl⟩, ?_⟩
    have hx_mem :
        secludedBlockTileColoring d n hn x ∈ Set.range (secludedBlockTileColoring d n hn) :=
      ⟨x, rfl⟩
    dsimp only [g]
    split_ifs
    · rfl
  calc
    (closedBallColors (secludedBlockBoolColoring d n hn) p ε).encard
      ≤ (g '' closedBallColors (secludedBlockTileColoring d n hn) p ε).encard :=
        Set.encard_le_encard hsub
    _ ≤ (closedBallColors (secludedBlockTileColoring d n hn) p ε).encard :=
        Set.encard_image_le g _
    _ ≤ ((n + 1 : ℕ) ^ ((d + n - 1) / n) : ℕ∞) :=
        encard_closedBallColors_secludedBlockTileColoring_le hn p hε₀ hε

/-- Blockwise secluded-partition upper bound on `\overline{K}(d, ε)`: for `1 ≤ d`, `1 ≤ n`, and
`0 ≤ ε ≤ 1 / (2 * n)`, `\overline{K}(d, ε) ≤ (n + 1) ^ ((d + n - 1) / n)`. -/
theorem optimalClosedBallColors_le_block_bound {d n : ℕ} (_hd : 1 ≤ d) (hn : 1 ≤ n) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (n : ℝ))) :
    optimalClosedBallColors d ε ≤ (n + 1) ^ ((d + n - 1) / n) := by
  obtain ⟨p, _, hcard⟩ :=
    optimalClosedBallColors_spec (isSLKKMColoring_secludedBlockBoolColoring d n hn) ε
  have hle := hcard.trans (encard_closedBallColors_secludedBlockBoolColoring_le hn p hε₀ hε)
  exact_mod_cast hle

/-- Blockwise secluded-partition upper bound on `K^\circ(d, ε)`: for `1 ≤ d`, `1 ≤ n`, and
`0 ≤ ε ≤ 1 / (2 * n)`, `K^\circ(d, ε) ≤ (n + 1) ^ ((d + n - 1) / n)`. -/
theorem optimalOpenBallColors_le_block_bound {d n : ℕ} (hd : 1 ≤ d) (hn : 1 ≤ n) {ε : ℝ}
    (hε₀ : 0 ≤ ε) (hε : ε ≤ 1 / (2 * (n : ℝ))) :
    optimalOpenBallColors d ε ≤ (n + 1) ^ ((d + n - 1) / n) :=
  (optimalOpenBallColors_le_optimalClosedBallColors d ε).trans
    (optimalClosedBallColors_le_block_bound hd hn hε₀ hε)

/-- For `1 ≤ d < n`, the blockwise upper bound `(n + 1) ^ ((d + n - 1) / n)` exceeds `d + 1`,
showing no new upper bound is obtained beyond `n = d`. -/
theorem dim_add_one_lt_block_bound_of_lt {d n : ℕ} (hd : 1 ≤ d) (hdn : d < n) :
    d + 1 < (n + 1) ^ ((d + n - 1) / n) := by
  have hdiv : (d + n - 1) / n = 1 := by
    apply Nat.div_eq_of_lt_le
    · omega
    · omega
  rw [hdiv, pow_one]
  omega

end SecludedUpperBounds

section HammingColoringBound

/-- The Hamming weight of a Boolean vector `v : Fin d → Bool`, counting coordinates equal to
`true`. -/
def hammingWeight {d : ℕ} (v : Fin d → Bool) : ℕ :=
  (Finset.univ.filter fun i ↦ v i = true).card

/-- Unfolding identity for `hammingWeight`. -/
theorem hammingWeight_def {d : ℕ} (v : Fin d → Bool) :
    hammingWeight v = (Finset.univ.filter fun i ↦ v i = true).card := (rfl)

private lemma hammingWeight_update_flip {d : ℕ} (v : Fin d → Bool) (j : Fin d) :
    hammingWeight (Function.update v j (!v j)) % 2 ≠ hammingWeight v % 2 := by
  have hfilt : ∀ hv : v j = true,
      (Finset.univ.filter fun i ↦ Function.update v j (!v j) i = true) =
        (Finset.univ.filter fun i ↦ v i = true).erase j := by
    intro hv
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, ne_eq]
    by_cases hij : i = j
    · subst hij
      simp [hv]
    · simp [hij]
  have hfilt' : ∀ hv : v j = false,
      (Finset.univ.filter fun i ↦ Function.update v j (!v j) i = true) =
        insert j (Finset.univ.filter fun i ↦ v i = true) := by
    intro hv
    ext i
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert]
    by_cases hij : i = j
    · subst hij
      simp [hv]
    · simp [hij]
  by_cases hv : v j = true
  · have hmem : j ∈ Finset.univ.filter (fun i ↦ v i = true) := by simp [hv]
    have hcard : hammingWeight (Function.update v j (!v j)) + 1 = hammingWeight v := by
      rw [hammingWeight_def, hammingWeight_def, hfilt hv, Finset.card_erase_add_one hmem]
    omega
  · have hv_false : v j = false := Bool.eq_false_iff.mpr hv
    have hnot : j ∉ Finset.univ.filter (fun i ↦ v i = true) := by simp [hv_false]
    have hcard : hammingWeight (Function.update v j (!v j)) = hammingWeight v + 1 := by
      rw [hammingWeight_def, hammingWeight_def, hfilt' hv_false,
        Finset.card_insert_of_notMem hnot]
    omega

/-- The Hamming SLKKM coloring `unitCube d → (Fin d → Bool)` (`4_discussion.tex:37-44`,
`4_figure.tex`): each Boolean vertex `vertexVec v` receives color `v`, while every non-vertex
point selects an odd-Hamming-weight vertex on its smallest enclosing face. -/
noncomputable def hammingColoring (d : ℕ) (x : unitCube d) : Fin d → Bool := by
  classical
  let v₀ : Fin d → Bool := fun i ↦ decide (x.1 i = 1)
  exact if h : ∃ i : Fin d, x.1 i ≠ 0 ∧ x.1 i ≠ 1 then
    if hammingWeight v₀ % 2 = 0 then
      Function.update v₀ (Classical.choose h) (!(v₀ (Classical.choose h)))
    else v₀
  else v₀

/-- At any Boolean vertex `vertexVec v`, `hammingColoring d` returns `v`. -/
@[simp]
theorem hammingColoring_vertexVec {d : ℕ} (v : Fin d → Bool) :
    hammingColoring d ⟨vertexVec v, vertexVec_mem_unitCube v⟩ = v := by
  classical
  have hnot : ¬ ∃ i : Fin d, vertexVec v i ≠ 0 ∧ vertexVec v i ≠ 1 := by
    rintro ⟨i, hi0, hi1⟩
    cases hvi : v i <;> simp [vertexVec_apply, hvi] at hi0 hi1
  dsimp only [hammingColoring]
  rw [dite_eq_right_iff.mpr fun h ↦ absurd h hnot]
  ext i
  cases hvi : v i <;> simp [vertexVec_apply, hvi]

/-- Every point `x ∈ unitCube d` is colored by a vertex belonging to `smallestFace x.1`. -/
theorem vertexVec_hammingColoring_mem_smallestFace {d : ℕ} (x : unitCube d) :
    vertexVec (hammingColoring d x) ∈ smallestFace x.1 := by
  classical
  refine vertexVec_mem_smallestFace_iff.mpr fun i ↦ ?_
  dsimp only [hammingColoring]
  split_ifs with h heven
  · have hi₀ := Classical.choose_spec h
    constructor
    · intro h0
      have hne : i ≠ Classical.choose h := fun hEq ↦ hi₀.1 (hEq ▸ h0)
      rw [Function.update_of_ne hne]
      simp [h0]
    · intro h1
      have hne : i ≠ Classical.choose h := fun hEq ↦ hi₀.2 (hEq ▸ h1)
      rw [Function.update_of_ne hne]
      simp [h1]
  · exact ⟨fun h0 ↦ by simp [h0], fun h1 ↦ by simp [h1]⟩
  · exact ⟨fun h0 ↦ by simp [h0], fun h1 ↦ by simp [h1]⟩

/-- `hammingColoring d` is an SLKKM coloring of `unitCube d`. -/
theorem isSLKKMColoring_hammingColoring (d : ℕ) :
    IsSLKKMColoring (unitCube d) (hammingColoring d) := by
  refine isSLKKMColoring_iff.mpr fun x y hxy hEq ↦ ?_
  obtain ⟨F₀, F₁, hOpp, hxF₀, hyF₁⟩ := onOppositeFaces_iff_exists_oppositeFaces.mp hxy
  have hsub₀ : smallestFace x.1 ⊆ F₀ :=
    smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_left hOpp) hxF₀
  have hsub₁ : smallestFace y.1 ⊆ F₁ :=
    smallestFace_subset_of_mem (isCubeFace_of_oppositeFaces_right hOpp) hyF₁
  have hv₀ : vertexVec (hammingColoring d x) ∈ F₀ :=
    hsub₀ (vertexVec_hammingColoring_mem_smallestFace x)
  have hv₁ : vertexVec (hammingColoring d x) ∈ F₁ :=
    hEq ▸ hsub₁ (vertexVec_hammingColoring_mem_smallestFace y)
  exact Set.disjoint_left.mp (disjoint_of_oppositeFaces hOpp) hv₀ hv₁

/-- Any point assigned an even-Hamming-weight color by `hammingColoring d` must be that exact
Boolean vertex. -/
theorem eq_vertexVec_of_hammingColoring_even {d : ℕ} {x : unitCube d}
    (heven : hammingWeight (hammingColoring d x) % 2 = 0) :
    x.1 = vertexVec (hammingColoring d x) := by
  classical
  dsimp only [hammingColoring] at heven ⊢
  by_cases h : ∃ i : Fin d, x.1 i ≠ 0 ∧ x.1 i ≠ 1
  · exfalso
    split_ifs at heven
    · have hneq := hammingWeight_update_flip (fun i ↦ decide (x.1 i = 1)) (Classical.choose h)
      omega
    · omega
  · rw [dite_eq_right_iff.mpr fun h' ↦ absurd h' h]
    push Not at h
    ext i
    by_cases hx0 : x.1 i = 0
    · simp [hx0, vertexVec_apply]
    · have hx1 : x.1 i = 1 := h i hx0
      simp [hx1, vertexVec_apply]

/-- For `1 ≤ d`, exactly `2 ^ (d - 1)` Boolean vectors in `Fin d → Bool` have odd Hamming
weight. -/
theorem encard_odd_hammingWeight {d : ℕ} (hd : 1 ≤ d) :
    {v : Fin d → Bool | hammingWeight v % 2 = 1}.encard = (2 ^ (d - 1) : ℕ∞) := by
  let i₀ : Fin d := ⟨0, hd⟩
  let flip0 : (Fin d → Bool) → (Fin d → Bool) := fun v ↦ Function.update v i₀ (!v i₀)
  have hflip_inv : Function.Involutive flip0 := by
    intro v
    ext i
    by_cases hi : i = i₀
    · subst hi
      simp [flip0]
    · simp [flip0, Function.update_of_ne hi]
  let S_odd : Set (Fin d → Bool) := {v | hammingWeight v % 2 = 1}
  let S_even : Set (Fin d → Bool) := {v | hammingWeight v % 2 = 0}
  have himg : flip0 '' S_even = S_odd := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      have hne := hammingWeight_update_flip w i₀
      have hmod0 : hammingWeight w % 2 = 0 := hw
      change hammingWeight (Function.update w i₀ (!w i₀)) % 2 = 1
      omega
    · intro hv
      refine ⟨flip0 v, ?_, hflip_inv v⟩
      have hne := hammingWeight_update_flip v i₀
      have hmod1 : hammingWeight v % 2 = 1 := hv
      change hammingWeight (Function.update v i₀ (!v i₀)) % 2 = 0
      omega
  have heq_card : S_even.encard = S_odd.encard := by
    rw [← himg, hflip_inv.injective.encard_image]
  have hunion : S_even ∪ S_odd = Set.univ := by
    ext v
    simp only [Set.mem_union, Set.mem_ofPred_eq, Set.mem_univ, iff_true, S_even, S_odd]
    omega
  have hdisj : Disjoint S_even S_odd := by
    rw [Set.disjoint_left]
    intro v hve hvo
    change hammingWeight v % 2 = 0 at hve
    change hammingWeight v % 2 = 1 at hvo
    omega
  have hsum : S_even.encard + S_odd.encard = (2 ^ d : ℕ∞) := by
    rw [← Set.encard_union_eq hdisj, hunion, Set.encard_univ, ENat.card_eq_coe_natCard,
      Nat.card_fun, Nat.card_eq_fintype_card, Fintype.card_bool, Nat.card_eq_fintype_card,
      Fintype.card_fin, Nat.cast_pow, Nat.cast_ofNat]
  have hpow : (2 ^ d : ℕ∞) = (2 ^ (d - 1) : ℕ∞) + (2 ^ (d - 1) : ℕ∞) := by
    have hnat : 2 ^ d = 2 ^ (d - 1) + 2 ^ (d - 1) := by
      calc
        2 ^ d = 2 ^ (d - 1 + 1) := congrArg (2 ^ ·) (Nat.sub_add_cancel hd).symm
        _ = 2 ^ (d - 1) * 2 := pow_succ 2 (d - 1)
        _ = 2 ^ (d - 1) + 2 ^ (d - 1) := mul_two _
    exact_mod_cast hnat
  rw [heq_card, hpow] at hsum
  have hfin : S_odd.encard ≠ ⊤ := (Set.toFinite S_odd).encard_lt_top.ne
  have hcast : ((S_odd.encard).toNat : ℕ∞) = S_odd.encard := ENat.natCast_toNat hfin
  rw [← hcast] at hsum ⊢
  have hnat_eq : S_odd.encard.toNat + S_odd.encard.toNat = 2 ^ (d - 1) + 2 ^ (d - 1) := by
    exact_mod_cast hsum
  have hnat_val : S_odd.encard.toNat = 2 ^ (d - 1) := by omega
  rw [hnat_val]
  norm_cast

/-- For `1 ≤ d`, every open `(1 / 2)`-ball intersects at most `2 ^ (d - 1) + 1` colors of
`hammingColoring d`. -/
theorem encard_openBallColors_hammingColoring_le {d : ℕ} (hd : 1 ≤ d) (p : Fin d → ℝ) :
    (openBallColors (hammingColoring d) p (1 / 2)).encard ≤ (2 ^ (d - 1) + 1 : ℕ∞) := by
  let S_odd : Set (Fin d → Bool) :=
    {v ∈ openBallColors (hammingColoring d) p (1 / 2) | hammingWeight v % 2 = 1}
  let S_even : Set (Fin d → Bool) :=
    {v ∈ openBallColors (hammingColoring d) p (1 / 2) | hammingWeight v % 2 = 0}
  have hunion : openBallColors (hammingColoring d) p (1 / 2) ⊆ S_odd ∪ S_even := by
    intro v hv
    by_cases hmod : hammingWeight v % 2 = 1
    · exact Or.inl ⟨hv, hmod⟩
    · exact Or.inr ⟨hv, by omega⟩
  have hodd_le : S_odd.encard ≤ (2 ^ (d - 1) : ℕ∞) := by
    calc
      S_odd.encard ≤ {v : Fin d → Bool | hammingWeight v % 2 = 1}.encard :=
          Set.encard_le_encard fun _ hv ↦ hv.2
      _ = (2 ^ (d - 1) : ℕ∞) := encard_odd_hammingWeight hd
  have heven_sub : S_even.Subsingleton := by
    intro v₁ hv₁ v₂ hv₂
    by_contra hne
    obtain ⟨x₁, hx₁_ball, rfl⟩ :=
      (mem_openBallColors_iff (hammingColoring d) p (1 / 2) v₁).mp hv₁.1
    obtain ⟨x₂, hx₂_ball, rfl⟩ :=
      (mem_openBallColors_iff (hammingColoring d) p (1 / 2) v₂).mp hv₂.1
    have hx₁_eq : x₁.1 = vertexVec (hammingColoring d x₁) :=
      eq_vertexVec_of_hammingColoring_even hv₁.2
    have hx₂_eq : x₂.1 = vertexVec (hammingColoring d x₂) :=
      eq_vertexVec_of_hammingColoring_even hv₂.2
    have hdist1 : dist x₁.1 x₂.1 = 1 := by
      rw [hx₁_eq, hx₂_eq]
      exact dist_eq_one_of_onOppositeFaces (onOppositeFaces_vertexVec_of_ne hne)
    have hlt : dist x₁.1 x₂.1 < 1 := by
      have h1 := Metric.mem_ball.mp hx₁_ball
      have h2 := Metric.mem_ball.mp hx₂_ball
      calc
        dist x₁.1 x₂.1 ≤ dist x₁.1 p + dist p x₂.1 := dist_triangle _ _ _
        _ = dist x₁.1 p + dist x₂.1 p := by rw [dist_comm p x₂.1]
        _ < 1 / 2 + 1 / 2 := add_lt_add h1 h2
        _ = 1 := by norm_num
    linarith
  have heven_le : S_even.encard ≤ 1 := Set.encard_le_one_iff_subsingleton.mpr heven_sub
  calc
    (openBallColors (hammingColoring d) p (1 / 2)).encard
      ≤ (S_odd ∪ S_even).encard := Set.encard_le_encard hunion
    _ ≤ S_odd.encard + S_even.encard := Set.encard_union_le S_odd S_even
    _ ≤ (2 ^ (d - 1) : ℕ∞) + 1 := add_le_add hodd_le heven_le

/-- At `ε = 1 / 2`, `K^\circ(d, 1 / 2) ≤ 2 ^ (d - 1) + 1` for every `1 ≤ d`
(contrasting with `\overline{K}(d, 1 / 2) = 2 ^ d`). -/
theorem optimalOpenBallColors_half_le {d : ℕ} (hd : 1 ≤ d) :
    optimalOpenBallColors d (1 / 2) ≤ 2 ^ (d - 1) + 1 := by
  obtain ⟨p, _, hcard⟩ :=
    optimalOpenBallColors_spec (isSLKKMColoring_hammingColoring d) (1 / 2)
  have hle := hcard.trans (encard_openBallColors_hammingColoring_le hd p)
  exact_mod_cast hle

/-- For `1 ≤ d` and `ε < 1 / 2`, `\overline{K}(d, ε) ≤ 2 ^ (d - 1) + 1`. -/
theorem optimalClosedBallColors_lt_half_le {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (hε : ε < 1 / 2) :
    optimalClosedBallColors d ε ≤ 2 ^ (d - 1) + 1 :=
  (optimalClosedBallColors_le_optimalOpenBallColors_of_lt hε).trans
    (optimalOpenBallColors_half_le hd)

end HammingColoringBound

section RangeGapsAndContinuity

/-- Range enclosure (`4_discussion.tex:50`): for `ε > 0`, `K^\circ(d, ε) ∈ [d + 1, 2 ^ d]`. -/
theorem optimalOpenBallColors_mem_Icc_of_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    optimalOpenBallColors d ε ∈ Set.Icc (d + 1) (2 ^ d) :=
  ⟨dim_add_one_le_optimalOpenBallColors hε, optimalOpenBallColors_le_two_pow d ε⟩

/-- Range enclosure (`4_discussion.tex:50`): for `ε > 0`, `\overline{K}(d, ε) ∈ [d + 1, 2 ^ d]`. -/
theorem optimalClosedBallColors_mem_Icc_of_pos {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    optimalClosedBallColors d ε ∈ Set.Icc (d + 1) (2 ^ d) :=
  ⟨dim_add_one_le_optimalClosedBallColors hε, optimalClosedBallColors_le_two_pow d ε⟩

/-- Range gap (`4_discussion.tex:50`): for `1 ≤ d`, `K^\circ(d, ε)` never takes any value
strictly between `2 ^ (d - 1) + 1` and `2 ^ d`. -/
theorem not_mem_range_optimalOpenBallColors_between {d : ℕ} (hd : 1 ≤ d) {ε : ℝ} (_hε : 0 < ε) :
    ¬ (2 ^ (d - 1) + 1 < optimalOpenBallColors d ε ∧ optimalOpenBallColors d ε < 2 ^ d) := by
  rintro ⟨hlt1, hlt2⟩
  rcases lt_or_ge (1 / 2 : ℝ) ε with hgt | hle
  · rw [optimalOpenBallColors_eq_two_pow_of_half_lt hgt] at hlt2
    exact lt_irrefl _ hlt2
  · have hbd := (optimalOpenBallColors_mono (d := d) hle).trans (optimalOpenBallColors_half_le hd)
    omega

/-- Range gap (`4_discussion.tex:50`): for `1 ≤ d`, `\overline{K}(d, ε)` never takes any value
strictly between `2 ^ (d - 1) + 1` and `2 ^ d`. -/
theorem not_mem_range_optimalClosedBallColors_between {d : ℕ} (hd : 1 ≤ d) {ε : ℝ}
    (_hε : 0 < ε) :
    ¬ (2 ^ (d - 1) + 1 < optimalClosedBallColors d ε ∧ optimalClosedBallColors d ε < 2 ^ d) := by
  rintro ⟨hlt1, hlt2⟩
  rcases le_or_gt (1 / 2 : ℝ) ε with hge | hlt
  · rw [optimalClosedBallColors_eq_two_pow_of_half_le hge] at hlt2
    exact lt_irrefl _ hlt2
  · have hbd := optimalClosedBallColors_lt_half_le hd hlt
    omega

private lemma isOpen_apply_eq {d : ℕ} (x : unitCube d) (a : Fin d → Bool) :
    IsOpen {χ : unitCube d → (Fin d → Bool) | χ x = a} := by
  change IsOpen ((fun χ : unitCube d → (Fin d → Bool) ↦ χ x) ⁻¹' ({a} : Set (Fin d → Bool)))
  exact (isOpen_discrete ({a} : Set (Fin d → Bool))).preimage (continuous_apply x)

private lemma isOpen_apply_ne {d : ℕ} (x y : unitCube d) :
    IsOpen {χ : unitCube d → (Fin d → Bool) | χ x ≠ χ y} := by
  have heq : {χ : unitCube d → (Fin d → Bool) | χ x ≠ χ y} =
      ⋃ (a : Fin d → Bool) (b : Fin d → Bool) (_ : a ≠ b),
        ({χ : unitCube d → (Fin d → Bool) | χ x = a} ∩
          {χ : unitCube d → (Fin d → Bool) | χ y = b}) := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, exists_prop]
    exact ⟨fun hne ↦ ⟨χ x, χ y, hne, rfl, rfl⟩, fun ⟨_, _, hne, ha, hb⟩ ↦ ha ▸ hb ▸ hne⟩
  rw [heq]
  exact isOpen_iUnion fun a ↦ isOpen_iUnion fun b ↦ isOpen_iUnion fun _ ↦
    (isOpen_apply_eq x a).inter (isOpen_apply_eq y b)

private lemma isClosed_apply_ne {d : ℕ} (x y : unitCube d) :
    IsClosed {χ : unitCube d → (Fin d → Bool) | χ x ≠ χ y} := by
  have heq : {χ : unitCube d → (Fin d → Bool) | χ x ≠ χ y} =
      (⋃ a : Fin d → Bool,
        ({χ : unitCube d → (Fin d → Bool) | χ x = a} ∩
          {χ : unitCube d → (Fin d → Bool) | χ y = a}))ᶜ := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_iUnion, Set.mem_inter_iff, not_exists,
      not_and]
    exact ⟨fun hne a ha hb ↦ hne (ha.trans hb.symm), fun h hEq ↦ h (χ x) rfl hEq.symm⟩
  rw [heq]
  exact (isOpen_iUnion fun a ↦ (isOpen_apply_eq x a).inter (isOpen_apply_eq y a)).isClosed_compl

private lemma isOpen_encard_openBallColors_ge (d κ : ℕ) (p : Fin d → ℝ) (r : ℝ) :
    IsOpen {χ : unitCube d → (Fin d → Bool) | (κ : ℕ∞) ≤ (openBallColors χ p r).encard} := by
  have heq : {χ : unitCube d → (Fin d → Bool) | (κ : ℕ∞) ≤ (openBallColors χ p r).encard} =
      ⋃ (f : Fin κ → unitCube d) (_ : ∀ i : Fin κ, (f i).1 ∈ Metric.ball p r),
        ⋂ (i : Fin κ) (j : Fin κ) (_ : i ≠ j),
          {χ : unitCube d → (Fin d → Bool) | χ (f i) ≠ χ (f j)} := by
    ext χ
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_iInter, exists_prop]
    constructor
    · intro hcard
      obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq hcard
      have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
      have : Fintype t := ht_fin.fintype
      have hcard_t : Fintype.card t = κ := by
        have h1 : (Fintype.card t : ℕ∞) = (κ : ℕ∞) := by
          rw [← Nat.card_eq_fintype_card, ← ENat.card_eq_coe_natCard, ENat.card_coe_set_eq,
            ht_card]
        exact Nat.cast_injective h1
      let e : Fin κ ≃ t := Fintype.equivOfCardEq (by simp [hcard_t])
      have hex : ∀ i : Fin κ, ∃ x : unitCube d, x.1 ∈ Metric.ball p r ∧ χ x = (e i).1 :=
        fun i ↦ (mem_openBallColors_iff χ p r (e i).1).mp (ht_sub (e i).2)
      refine ⟨fun i ↦ Classical.choose (hex i),
        fun i ↦ (Classical.choose_spec (hex i)).1, fun i j hij hEq ↦ ?_⟩
      have h1 : χ (Classical.choose (hex i)) = (e i).1 := (Classical.choose_spec (hex i)).2
      have h2 : χ (Classical.choose (hex j)) = (e j).1 := (Classical.choose_spec (hex j)).2
      exact hij (e.injective (Subtype.ext (h1.symm.trans (hEq.trans h2))))
    · rintro ⟨f, hf_ball, hf_inj⟩
      have hsub : Set.range (χ ∘ f) ⊆ openBallColors χ p r := by
        rintro c ⟨i, rfl⟩
        exact (mem_openBallColors_iff χ p r _).mpr ⟨f i, hf_ball i, rfl⟩
      have hinj : Function.Injective (χ ∘ f) := fun i j hEq ↦ by
        by_contra hne
        exact hf_inj i j hne hEq
      have henc : (Set.range (χ ∘ f)).encard = (κ : ℕ∞) := by
        rw [← Set.image_univ, hinj.encard_image, Set.encard_univ, ENat.card_eq_coe_natCard,
          Nat.card_eq_fintype_card, Fintype.card_fin]
      exact henc ▸ Set.encard_le_encard hsub
  rw [heq]
  exact isOpen_iUnion fun f ↦ isOpen_iUnion fun _ ↦
    isOpen_iInter_of_finite fun i ↦ isOpen_iInter_of_finite fun j ↦
      isOpen_iInter_of_finite fun _ ↦ isOpen_apply_ne (f i) (f j)

private lemma isClosed_isSLKKMColoring (d : ℕ) :
    IsClosed {χ : unitCube d → (Fin d → Bool) | IsSLKKMColoring (unitCube d) χ} := by
  have heq : {χ : unitCube d → (Fin d → Bool) | IsSLKKMColoring (unitCube d) χ} =
      ⋂ (x : unitCube d) (y : unitCube d) (_ : OnOppositeFaces x.1 y.1),
        {χ : unitCube d → (Fin d → Bool) | χ x ≠ χ y} := by
    ext χ
    simp only [Set.mem_ofPred_eq, isSLKKMColoring_iff, Set.mem_iInter]
  rw [heq]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun _ ↦
    isClosed_apply_ne x y

/-- Left-stabilization of `optimalOpenBallColors` (`4_discussion.tex:62-64`): for every `ε > 0`,
there exists `δ ∈ (0, ε)` such that `K^\circ(d, ε') = K^\circ(d, ε)` for all `ε' ∈ [δ, ε)`. -/
theorem optimalOpenBallColors_eventually_eq_nhdsLT {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ε, ∀ ε' ∈ Set.Ico δ ε,
      optimalOpenBallColors d ε' = optimalOpenBallColors d ε := by
  let κ := optimalOpenBallColors d ε
  let r : ℕ → ℝ := fun n ↦ ε * (1 - 1 / ((n : ℝ) + 2))
  have hr_pos : ∀ n : ℕ, 0 < r n := fun n ↦ by
    have hn : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hn
    exact mul_pos hε (by linarith)
  have hr_lt : ∀ n : ℕ, r n < ε := fun n ↦ by
    have hn : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have h1 : 1 - 1 / ((n : ℝ) + 2) < 1 := by
      have : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn
      linarith
    exact mul_lt_of_lt_one_right hε h1
  have hr_mono : Monotone r := fun m n hmn ↦ by
    have hm : (0 : ℝ) < (m : ℝ) + 2 := by positivity
    have hmn_r : (m : ℝ) + 2 ≤ (n : ℝ) + 2 := by
      have : (m : ℝ) ≤ (n : ℝ) := Nat.cast_le.mpr hmn
      linarith
    have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / ((m : ℝ) + 2) := one_div_le_one_div_of_le hm hmn_r
    exact mul_le_mul_of_nonneg_left (by linarith) hε.le
  let F : ℕ → Set (unitCube d → (Fin d → Bool)) := fun n ↦
    {χ | IsSLKKMColoring (unitCube d) χ ∧
      ∀ p ∈ unitCube d, (openBallColors χ p (r n)).encard < (κ : ℕ∞)}
  have hF_empty : ∃ N : ℕ, F N = ∅ := by
    by_contra hne_all
    push Not at hne_all
    have hF_nonempty : ∀ n : ℕ, (F n).Nonempty := hne_all
    have hF_anti : ∀ n : ℕ, F (n + 1) ⊆ F n := by
      rintro n χ ⟨hχ, hlt⟩
      refine ⟨hχ, fun p hp ↦ ?_⟩
      have hsub := openBallColors_mono χ p (hr_mono (Nat.le_succ n))
      exact (Set.encard_le_encard hsub).trans_lt (hlt p hp)
    have hF_closed : ∀ n : ℕ, IsClosed (F n) := by
      intro n
      have hpart2 : IsClosed {χ : unitCube d → (Fin d → Bool) |
          ∀ p ∈ unitCube d, (openBallColors χ p (r n)).encard < (κ : ℕ∞)} := by
        have heq : {χ : unitCube d → (Fin d → Bool) |
            ∀ p ∈ unitCube d, (openBallColors χ p (r n)).encard < (κ : ℕ∞)} =
            ⋂ (p : unitCube d),
              ({χ : unitCube d → (Fin d → Bool) |
                (κ : ℕ∞) ≤ (openBallColors χ p.1 (r n)).encard}ᶜ) := by
          ext χ
          simp only [Set.mem_ofPred_eq, Set.mem_iInter, Set.mem_compl_iff, not_le, Subtype.forall]
        rw [heq]
        exact isClosed_iInter fun p ↦ (isOpen_encard_openBallColors_ge d κ p.1 (r n)).isClosed_compl
      exact (isClosed_isSLKKMColoring d).inter hpart2
    obtain ⟨χ, hχ_inter⟩ :=
      IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed
        F hF_anti hF_nonempty (hF_closed 0).isCompact hF_closed
    have hχ_sl : IsSLKKMColoring (unitCube d) χ := (Set.mem_iInter.mp hχ_inter 0).1
    obtain ⟨p, hp, hcard⟩ := optimalOpenBallColors_spec hχ_sl ε
    obtain ⟨t, ht_sub, ht_card⟩ := Set.exists_subset_encard_eq hcard
    have ht_fin : t.Finite := Set.finite_of_encard_eq_coe ht_card
    have hex_ball : ∀ c ∈ t, ∃ x : unitCube d, x.1 ∈ Metric.ball p ε ∧ χ x = c :=
      fun c hc ↦ (mem_openBallColors_iff χ p ε c).mp (ht_sub hc)
    let pts : t → unitCube d := fun c ↦ Classical.choose (hex_ball c.1 c.2)
    have hpts_ball : ∀ c : t, (pts c).1 ∈ Metric.ball p ε :=
      fun c ↦ (Classical.choose_spec (hex_ball c.1 c.2)).1
    have hpts_col : ∀ c : t, χ (pts c) = c.1 :=
      fun c ↦ (Classical.choose_spec (hex_ball c.1 c.2)).2
    have hpts_r : ∀ c : t, ∃ n : ℕ, dist (pts c).1 p < r n := by
      intro c
      have hdist : dist (pts c).1 p < ε := Metric.mem_ball.mp (hpts_ball c)
      obtain ⟨n, hn⟩ := exists_nat_gt (ε / (ε - dist (pts c).1 p))
      refine ⟨n, ?_⟩
      have hdiff_pos : 0 < ε - dist (pts c).1 p := sub_pos.mpr hdist
      have hn2 : ε / (ε - dist (pts c).1 p) < (n : ℝ) + 2 := by linarith
      have hden_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
      have h1 : 1 / ((n : ℝ) + 2) < (ε - dist (pts c).1 p) / ε := by
        rw [div_lt_div_iff₀ hden_pos hε]
        have := (div_lt_iff₀ hdiff_pos).mp hn2
        linarith
      have h2 : dist (pts c).1 p / ε < 1 - 1 / ((n : ℝ) + 2) := by
        have hrew : (ε - dist (pts c).1 p) / ε = 1 - dist (pts c).1 p / ε := by
          field_simp [hε.ne']
        linarith
      have h3 := mul_lt_mul_of_pos_left h2 hε
      rwa [mul_div_cancel₀ _ hε.ne'] at h3
    have : Fintype t := ht_fin.fintype
    let g : t → ℕ := fun c ↦ Classical.choose (hpts_r c)
    let N : ℕ := Finset.univ.sup g
    have ht_sub_N : t ⊆ openBallColors χ p (r N) := by
      intro c hc
      have hle_N : g ⟨c, hc⟩ ≤ N := Finset.le_sup (Finset.mem_univ (⟨c, hc⟩ : t))
      have hlt_rN : dist (pts ⟨c, hc⟩).1 p < r N :=
        (Classical.choose_spec (hpts_r ⟨c, hc⟩)).trans_le (hr_mono hle_N)
      exact (mem_openBallColors_iff χ p (r N) c).mpr
        ⟨pts ⟨c, hc⟩, Metric.mem_ball.mpr hlt_rN, hpts_col ⟨c, hc⟩⟩
    have hcard_N : (κ : ℕ∞) ≤ (openBallColors χ p (r N)).encard :=
      ht_card ▸ Set.encard_le_encard ht_sub_N
    have hlt_N := (Set.mem_iInter.mp hχ_inter N).2 p hp
    exact not_le_of_gt hlt_N hcard_N
  obtain ⟨N, hFN⟩ := hF_empty
  refine ⟨r N, ⟨hr_pos N, hr_lt N⟩, fun ε' hε' ↦ ?_⟩
  refine le_antisymm (optimalOpenBallColors_mono hε'.2.le) ?_
  refine optimalOpenBallColors_maximal fun χ hχ ↦ ?_
  have hnot : χ ∉ F N := by
    rw [hFN]
    exact Set.notMem_empty χ
  have hnot_all : ¬ ∀ p ∈ unitCube d, (openBallColors χ p (r N)).encard < (κ : ℕ∞) :=
    fun hall ↦ hnot ⟨hχ, hall⟩
  push Not at hnot_all
  obtain ⟨p, hp, hcard⟩ := hnot_all
  exact ⟨p, hp, hcard.trans (Set.encard_le_encard (openBallColors_mono χ p hε'.1))⟩

/-- Left-stabilization of `optimalClosedBallColors` (`4_discussion.tex:66-68`): for every `ε > 0`,
there exists `δ ∈ (0, ε)` such that `\overline{K}(d, ε') = K^\circ(d, ε)` for all
`ε' ∈ [δ, ε)`. -/
theorem optimalClosedBallColors_eventually_eq_nhdsLT {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    ∃ δ ∈ Set.Ioo (0 : ℝ) ε, ∀ ε' ∈ Set.Ico δ ε,
      optimalClosedBallColors d ε' = optimalOpenBallColors d ε := by
  obtain ⟨δ, hδ, hconst⟩ := optimalOpenBallColors_eventually_eq_nhdsLT (d := d) hε
  refine ⟨δ, hδ, fun ε' hε' ↦ ?_⟩
  have h1 : optimalOpenBallColors d ε ≤ optimalClosedBallColors d ε' := by
    rw [← hconst ε' hε']
    exact optimalOpenBallColors_le_optimalClosedBallColors d ε'
  have h2 : optimalClosedBallColors d ε' ≤ optimalOpenBallColors d ε :=
    optimalClosedBallColors_le_optimalOpenBallColors_of_lt hε'.2
  exact le_antisymm h2 h1

/-- Left-continuity of `K^\circ(d, ·)` (`4_discussion.tex:62-64`): as `ε' ↑ ε`,
`K^\circ(d, ε') → K^\circ(d, ε)`. -/
theorem tendsto_optimalOpenBallColors_nhdsLT {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ε' ↦ (optimalOpenBallColors d ε' : ℝ)) (𝓝[<] ε)
      (𝓝 (optimalOpenBallColors d ε : ℝ)) := by
  obtain ⟨δ, hδ, hconst⟩ := optimalOpenBallColors_eventually_eq_nhdsLT (d := d) hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hδ.2] with ε' hε'
  simp [hconst ε' hε']

/-- Left-limit of `\overline{K}(d, ·)` (`4_discussion.tex:66-68`): as `ε' ↑ ε`,
`\overline{K}(d, ε') → K^\circ(d, ε)`. -/
theorem tendsto_optimalClosedBallColors_nhdsLT {d : ℕ} {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun ε' ↦ (optimalClosedBallColors d ε' : ℝ)) (𝓝[<] ε)
      (𝓝 (optimalOpenBallColors d ε : ℝ)) := by
  obtain ⟨δ, hδ, hconst⟩ := optimalClosedBallColors_eventually_eq_nhdsLT (d := d) hε
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Ico_mem_nhdsLT hδ.2] with ε' hε'
  simp [hconst ε' hε']

/-- Interval constancy (`4_discussion.tex:70`): if `K^\circ(d, ·)` takes constant value `k` on
`(ε₁, ε₂]`, then `\overline{K}(d, ·)` takes the same constant value `k` on `(ε₁, ε₂)`. -/
theorem optimalClosedBallColors_const_on_Ioo {d k : ℕ} {ε₁ ε₂ : ℝ}
    (hconst : ∀ ε ∈ Set.Ioc ε₁ ε₂, optimalOpenBallColors d ε = k) :
    ∀ ε ∈ Set.Ioo ε₁ ε₂, optimalClosedBallColors d ε = k := by
  intro ε hε
  have hε_ioc : ε ∈ Set.Ioc ε₁ ε₂ := ⟨hε.1, hε.2.le⟩
  have hε₂_ioc : ε₂ ∈ Set.Ioc ε₁ ε₂ := ⟨hε.1.trans hε.2, le_rfl⟩
  have h1 : k ≤ optimalClosedBallColors d ε := by
    rw [← hconst ε hε_ioc]
    exact optimalOpenBallColors_le_optimalClosedBallColors d ε
  have h2 : optimalClosedBallColors d ε ≤ k := by
    rw [← hconst ε₂ hε₂_ioc]
    exact optimalClosedBallColors_le_optimalOpenBallColors_of_lt hε.2
  exact le_antisymm h2 h1

end RangeGapsAndContinuity

section LinearConstantAndKKMRecovery

/-- Linear constant upper bound (`4_discussion.tex:84`): any constant `c` satisfying
`⌈(1 + c * ε) ^ d⌉₊ ≤ K^\circ(d, ε)` for all `d ≥ 1` and `ε ∈ (0, 1 / 2]` must satisfy
`c < 1.42` (evaluated at `d = 3`, `ε = 1 / 2`, where `1.71 ^ 3 = 5.000211 > 5`). -/
theorem const_lt_of_ceil_one_add_mul_le {c : ℝ}
    (hbound : ∀ d : ℕ, 1 ≤ d → ∀ ε ∈ Set.Ioc (0 : ℝ) (1 / 2),
      Nat.ceil ((1 + c * ε) ^ d) ≤ optimalOpenBallColors d ε) :
    c < 1.42 := by
  by_contra hle
  push Not at hle
  have hceil := hbound 3 (by omega) (1 / 2) ⟨by norm_num, le_rfl⟩
  have hopt : optimalOpenBallColors 3 (1 / 2) ≤ 5 := by
    have h := optimalOpenBallColors_half_le (d := 3) (by omega)
    norm_num at h
    exact h
  have hceil_le : Nat.ceil ((1 + c * (1 / 2)) ^ 3) ≤ 5 := hceil.trans hopt
  have hreal_le : (1 + c * (1 / 2)) ^ 3 ≤ (5 : ℝ) := by
    have hle_cast : ((Nat.ceil ((1 + c * (1 / 2)) ^ 3) : ℕ) : ℝ) ≤ (5 : ℝ) := by
      exact_mod_cast hceil_le
    exact (Nat.le_ceil _).trans hle_cast
  have hbase : (1.71 : ℝ) ≤ 1 + c * (1 / 2) := by linarith
  have hpow : (1.71 : ℝ) ^ 3 ≤ (1 + c * (1 / 2)) ^ 3 :=
    pow_le_pow_left₀ (by norm_num) hbase 3
  have hnum : (5 : ℝ) < (1.71 : ℝ) ^ 3 := by norm_num
  linarith

/-- Recovery of the classical KKM-Lebesgue theorem from the open-ball neighborhood property
(`4_discussion.tex:122-130`, Footnote 11): any finite coloring `χ : unitCube d → C` satisfying
`∀ ε > 0, ∃ p ∈ unitCube d, d + 1 ≤ (openBallColors χ p ε).encard` has a point in the closure
of at least `d + 1` color classes. -/
theorem kkm_lebesgue_of_forall_eps_openBall {d : ℕ} {C : Type*} [Finite C]
    {χ : unitCube d → C}
    (hball : ∀ ε : ℝ, 0 < ε → ∃ p ∈ unitCube d, (d + 1 : ℕ∞) ≤ (openBallColors χ p ε).encard) :
    ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard := by
  classical
  let ε : ℕ → ℝ := fun n ↦ 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n ↦ by positivity
  have hchoice : ∀ n : ℕ,
      ∃ p : Fin d → ℝ, p ∈ unitCube d ∧ (d + 1 : ℕ∞) ≤ (openBallColors χ p (ε n)).encard :=
    fun n ↦ hball (ε n) (hε_pos n)
  let pseq : ℕ → Fin d → ℝ := fun n ↦ Classical.choose (hchoice n)
  have hpseq_mem : ∀ n : ℕ, pseq n ∈ unitCube d := fun n ↦ (Classical.choose_spec (hchoice n)).1
  have hpseq_card : ∀ n : ℕ, (d + 1 : ℕ∞) ≤ (openBallColors χ (pseq n) (ε n)).encard :=
    fun n ↦ (Classical.choose_spec (hchoice n)).2
  obtain ⟨p, hp, φ, hφ_mono, hφ_tendsto⟩ := (isCompact_unitCube d).isSeqCompact hpseq_mem
  have hball_p : ∀ δ : ℝ, 0 < δ → (d + 1 : ℕ∞) ≤ (openBallColors χ p δ).encard := by
    intro δ hδ
    rw [Metric.tendsto_atTop] at hφ_tendsto
    obtain ⟨M₁, hM₁⟩ := hφ_tendsto (δ / 2) (by linarith)
    obtain ⟨M₂, hM₂⟩ := exists_nat_gt (2 / δ)
    let m : ℕ := max M₁ M₂
    have hm₁ : M₁ ≤ m := le_max_left M₁ M₂
    have hm₂ : (M₂ : ℝ) ≤ (φ m : ℝ) := by
      have hm_le : M₂ ≤ m := le_max_right M₁ M₂
      have hm_φ : m ≤ φ m := hφ_mono.id_le m
      exact_mod_cast hm_le.trans hm_φ
    have hdist_p : dist (pseq (φ m)) p < δ / 2 := hM₁ m hm₁
    have hε_lt : ε (φ m) < δ / 2 := by
      change 1 / ((φ m : ℝ) + 1) < δ / 2
      have hpos_den : (0 : ℝ) < (φ m : ℝ) + 1 := by positivity
      rw [div_lt_div_iff₀ hpos_den (by norm_num)]
      have hlt_φ : 2 / δ < (φ m : ℝ) + 1 := lt_of_lt_of_le hM₂ (by linarith)
      have := (div_lt_iff₀ hδ).mp hlt_φ
      linarith
    have hsub : openBallColors χ (pseq (φ m)) (ε (φ m)) ⊆ openBallColors χ p δ := by
      rintro c hc
      obtain ⟨x, hx_ball, rfl⟩ := (mem_openBallColors_iff χ (pseq (φ m)) (ε (φ m)) c).mp hc
      refine (mem_openBallColors_iff χ p δ _).mpr ⟨x, ?_, rfl⟩
      rw [Metric.mem_ball] at hx_ball ⊢
      exact (dist_triangle x.1 (pseq (φ m)) p).trans_lt (by linarith)
    exact (hpseq_card (φ m)).trans (Set.encard_le_encard hsub)
  let Cseq : ℕ → Set C := fun k ↦ openBallColors χ p (ε k)
  obtain ⟨S, hS_inf⟩ := Finite.exists_infinite_fiber Cseq
  have hS_set_inf : (Cseq ⁻¹' {S}).Infinite := Set.infinite_coe_iff.mp hS_inf
  obtain ⟨k₀, hk₀⟩ := hS_set_inf.nonempty
  have hk₀_eq : Cseq k₀ = S := hk₀
  have hS_card : (d + 1 : ℕ∞) ≤ S.encard := hk₀_eq ▸ hball_p (ε k₀) (hε_pos k₀)
  refine ⟨p, hp, hS_card.trans (Set.encard_le_encard fun c hc ↦ ?_)⟩
  rw [Set.mem_ofPred_eq, Metric.mem_closure_iff]
  intro r hr
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / r)
  obtain ⟨k, hk_mem, hk_gt⟩ := hS_set_inf.exists_gt N
  have hk_eq : openBallColors χ p (ε k) = S := hk_mem
  have hc_ball : c ∈ openBallColors χ p (ε k) := hk_eq ▸ hc
  obtain ⟨x, hx_ball, hxc⟩ := (mem_openBallColors_iff χ p (ε k) c).mp hc_ball
  have hε_k_lt : ε k < r := by
    change 1 / ((k : ℝ) + 1) < r
    have hpos_den : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    rw [div_lt_iff₀ hpos_den]
    have hN_lt : (N : ℝ) < (k : ℝ) := Nat.cast_lt.mpr hk_gt
    have h1r : 1 / r < (k : ℝ) + 1 := lt_trans hN (by linarith)
    have := (div_lt_iff₀ hr).mp h1r
    linarith
  refine ⟨x.1, ⟨x, hxc, rfl⟩, ?_⟩
  rw [dist_comm]
  exact (Metric.mem_ball.mp hx_ball).trans hε_k_lt

/-- Corollary recovering `kkm_lebesgue_theorem` for any finite SLKKM coloring directly via
`dim_add_one_le_optimalOpenBallColors` and `kkm_lebesgue_of_forall_eps_openBall`. -/
theorem kkm_lebesgue_from_optimalOpenBallColors {d : ℕ} {C : Type*} [Finite C]
    {χ : unitCube d → C} (hχ : IsSLKKMColoring (unitCube d) χ) :
    ∃ p ∈ unitCube d,
      (d + 1 : ℕ∞) ≤ {c : C | p ∈ closure (Subtype.val '' (χ ⁻¹' {c}))}.encard :=
  kkm_lebesgue_of_forall_eps_openBall fun ε hε ↦ by
    obtain ⟨p, hp, hcard⟩ := optimalOpenBallColors_spec hχ ε
    exact ⟨p, hp,
      (Nat.cast_le.mpr (dim_add_one_le_optimalOpenBallColors hε)).trans hcard⟩

end LinearConstantAndKKMRecovery

end Papers.arxiv_2306_12593
