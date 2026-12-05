module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgi Khimshiashvili, Dirk Siersma, "Hooke
   and Coulomn Energy of Tripod Spiders", arXiv:2301.09314 (v1),
   https://arxiv.org/abs/2301.09314. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_09314.Basic
public import Papers.arxiv_2301_09314.HookeWorkspace
public import TauCeti.AlgebraicTopology.Singular.BettiNumber
import TauCeti.AlgebraicTopology.Singular.Contractible
import TauCeti.AlgebraicTopology.Singular.MayerVietoris.Finrank
import TauCeti.AlgebraicTopology.Singular.Sphere
import TauCeti.LinearAlgebra.Exact
import TauCeti.Topology.Homotopy.PuncturedStarConvex

/-!
# Workspace Homology and Morse Perfection (Remark 2, `arXiv:2301.09314v1`)

Formalizes Remark 2 of Section 2.3 in Giorgi Khimshiashvili and Dirk Siersma (*"Hooke and Coulomb
Energy of Tripod Spiders"*, `arXiv:2301.09314v1`), computing rational singular Betti numbers and
proving Morse perfection across Cases 2.1 (`Plane`), 2.2 (`maxDiscWorkspace`), and 2.3
(`threeHoleWorkspace` under `ThreeHoleHypothesis`).

## Source correspondence & errata

- Section 2.3, Remark 2 (`Spider3Leg_Jan12.tex`, lines 206–212): repairs compiled typos
  $\mu_1 = 1 \to \mu_0 = 1$ (Cases 2.1–2.3) and $b_2 = 3 \to b_1 = 3$ (Case 2.3).
-/

public section

namespace Papers.arxiv_2301_09314

open CategoryTheory Limits Metric Set
open scoped unitInterval RealInnerProductSpace

/-! ### Section 1: Homology and Path-Connectedness Helpers -/

private noncomputable abbrev ratHomObj (X : Type) [TopologicalSpace X] (j : ℕ) :
    ModuleCat.{0} ℚ :=
  ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
    (ModuleCat.of ℚ ℚ)).obj (TopCat.of X)

private lemma bettiNumber_of_contractible (X : Type) [TopologicalSpace X] [ContractibleSpace X]
    (j : ℕ) : TauCeti.bettiNumber ℚ X j = if j = 0 then 1 else 0 := by
  rw [TauCeti.bettiNumber_def,
    ModuleCat.finrank_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ) (TopCat.of X) j,
    Module.finrank_self]

private noncomputable def singularHomologyZeroIsoOfPathConnected (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : ratHomObj X 0 ≅ ModuleCat.of ℚ ℚ where
  hom := (TopCat.of X).singularHomology₀ε (ModuleCat.of ℚ ℚ)
  inv := TauCeti.singularHomology₀Section (ModuleCat.of ℚ ℚ) (Classical.arbitrary X)
  hom_inv_id := TauCeti.singularHomology₀ε_singularHomology₀Section (ModuleCat.of ℚ ℚ) _
  inv_hom_id := TauCeti.singularHomology₀Section_singularHomology₀ε (ModuleCat.of ℚ ℚ) _

private lemma finite_singularHomology_zero_of_pathConnected (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : Module.Finite ℚ (ratHomObj X 0) :=
  Module.Finite.equiv (singularHomologyZeroIsoOfPathConnected X).symm.toLinearEquiv

private lemma bettiNumber_zero_of_pathConnected (X : Type) [TopologicalSpace X]
    [PathConnectedSpace X] : TauCeti.bettiNumber ℚ X 0 = 1 := by
  rw [TauCeti.bettiNumber_def]
  change Module.finrank ℚ (ratHomObj X 0) = 1
  rw [(singularHomologyZeroIsoOfPathConnected X).toLinearEquiv.finrank_eq, Module.finrank_self]

private lemma pathConnectedSpace_of_homotopyEquiv {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] [PathConnectedSpace X] (e : ContinuousMap.HomotopyEquiv X Y) :
    PathConnectedSpace Y where
  nonempty := (PathConnectedSpace.nonempty (X := X)).map e.toFun
  joined y₀ y₁ :=
    have tr : ∀ y : Y, Joined (e.toFun (e.invFun y)) y := fun y ↦ ⟨e.right_inv.some.evalAt y⟩
    ((tr y₀).symm.trans (Joined.map ⟨PathConnectedSpace.somePath (e.invFun y₀) (e.invFun y₁)⟩
      e.toFun.continuous)).trans (tr y₁)

private noncomputable def homologyIsoOfHomeomorph {X Y : Type} [TopologicalSpace X]
    [TopologicalSpace Y] (h : X ≃ₜ Y) (j : ℕ) : ratHomObj X j ≅ ratHomObj Y j :=
  h.toHomotopyEquiv.singularHomologyIso (ModuleCat.of ℚ ℚ) j

/-! ### Section 2: Cases 2.1 and 2.2 — Plane and Maximal-Length Disc Workspace -/

private lemma hooke_crit_set_eq_zero {A B C : Plane} {S : Set Plane} (hZ : centroid A B C ∈ S) :
    {x : ↥S | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 0} =
      {(⟨centroid A B C, hZ⟩ : ↥S)} := by
  ext x
  simp only [Set.mem_ofPred_eq, fderiv_hookeEnergy_eq_zero_iff, Set.mem_singleton_iff,
    Subtype.ext_iff]
  exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, by rw [hx, hookeEnergy_morseIndex_centroid]⟩⟩

private lemma hooke_crit_set_eq_empty {A B C : Plane} (S : Set Plane) {j : ℕ} (hj : 1 ≤ j) :
    {x : ↥S | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = j} = ∅ := by
  ext x
  simp only [Set.mem_ofPred_eq, fderiv_hookeEnergy_eq_zero_iff, Set.mem_empty_iff_false,
    iff_false, not_and]
  intro hx
  rw [hx, hookeEnergy_morseIndex_centroid]
  omega

/-- `Plane` ($\mathbb{R}^2$) is contractible. -/
theorem contractibleSpace_plane : ContractibleSpace Plane :=
  (Homeomorph.Set.univ Plane).contractibleSpace_iff.mp
    ((convex_univ : Convex ℝ (Set.univ : Set Plane)).contractibleSpace ⟨0, Set.mem_univ _⟩)

/-- Case 2.1 Betti numbers of `Plane`: $b_0 = 1$ and $b_j = 0$ for all $j \ge 1$. -/
theorem bettiNumber_plane :
    TauCeti.bettiNumber ℚ Plane 0 = 1 ∧ ∀ j ≥ 1, TauCeti.bettiNumber ℚ Plane j = 0 := by
  have := contractibleSpace_plane
  exact ⟨by simp [bettiNumber_of_contractible],
    fun j hj ↦ by simp [bettiNumber_of_contractible, show j ≠ 0 by omega]⟩

/-- Remark 2 (Case 2.1): on `Plane`, $H$ is a perfect Morse function with $b_0 = 1$,
$b_j = 0$ ($j \ge 1$) matching the unique nondegenerate critical point `centroid A B C` of Morse
index $0$ ($\mu_0 = 1$, $\mu_{\ge 1} = 0$; repairing Remark 2's $\mu_1 = 1$ typo). -/
theorem remark2_plane (A B C : Plane) :
    TauCeti.bettiNumber ℚ Plane 0 = 1 ∧
    (∀ j ≥ 1, TauCeti.bettiNumber ℚ Plane j = 0) ∧
    (∀ x : Plane, fderiv ℝ (hookeEnergy A B C) x = 0 ↔ x = centroid A B C) ∧
    TauCeti.IsNondegenerateCriticalPoint (hookeEnergy A B C) (centroid A B C) ∧
    TauCeti.morseIndex (hookeEnergy A B C) (centroid A B C) = 0 ∧
    (∀ j : ℕ,
      Set.ncard {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
        TauCeti.morseIndex (hookeEnergy A B C) x = j} = TauCeti.bettiNumber ℚ Plane j) := by
  have hb := bettiNumber_plane
  refine ⟨hb.1, hb.2, fderiv_hookeEnergy_eq_zero_iff A B C,
    hookeEnergy_isNondegenerateCriticalPoint_centroid A B C,
    hookeEnergy_morseIndex_centroid A B C, fun j ↦ ?_⟩
  cases j with
  | zero =>
    have hset : {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
        TauCeti.morseIndex (hookeEnergy A B C) x = 0} = {centroid A B C} := by
      ext x; simp only [Set.mem_ofPred_eq, fderiv_hookeEnergy_eq_zero_iff, Set.mem_singleton_iff]
      exact ⟨fun ⟨hx, _⟩ ↦ hx, fun hx ↦ ⟨hx, by rw [hx, hookeEnergy_morseIndex_centroid]⟩⟩
    rw [hset, Set.ncard_singleton, hb.1]
  | succ k =>
    have hset : {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
        TauCeti.morseIndex (hookeEnergy A B C) x = k + 1} = ∅ := by
      ext x; simp only [Set.mem_ofPred_eq, fderiv_hookeEnergy_eq_zero_iff, Set.mem_empty_iff_false,
        iff_false, not_and]
      rintro rfl; rw [hookeEnergy_morseIndex_centroid]; exact Nat.zero_ne_add_one k
    rw [hset, Set.ncard_empty, hb.2 (k + 1) (by omega)]

/-- Any nonempty `maxDiscWorkspace` is contractible by convexity. -/
theorem contractibleSpace_maxDiscWorkspace {A B C : Plane} {R_A R_B R_C : ℝ}
    (hW : (maxDiscWorkspace A B C R_A R_B R_C).Nonempty) :
    ContractibleSpace ↥(maxDiscWorkspace A B C R_A R_B R_C) :=
  (convex_maxDiscWorkspace A B C R_A R_B R_C).contractibleSpace hW

/-- Case 2.2 Betti numbers when `Z ∈ maxDiscWorkspace A B C R_A R_B R_C`:
$b_0 = 1$ and $b_j = 0$ for all $j \ge 1$. -/
theorem bettiNumber_maxDiscWorkspace {A B C Z : Plane} {R_A R_B R_C : ℝ}
    (hZ : Z ∈ maxDiscWorkspace A B C R_A R_B R_C) :
    TauCeti.bettiNumber ℚ ↥(maxDiscWorkspace A B C R_A R_B R_C) 0 = 1 ∧
      ∀ j ≥ 1, TauCeti.bettiNumber ℚ ↥(maxDiscWorkspace A B C R_A R_B R_C) j = 0 := by
  have := contractibleSpace_maxDiscWorkspace ⟨Z, hZ⟩
  exact ⟨by simp [bettiNumber_of_contractible],
    fun j hj ↦ by simp [bettiNumber_of_contractible, show j ≠ 0 by omega]⟩

/-- Remark 2 (Case 2.2): when `centroid A B C ∈ interior (maxDiscWorkspace A B C R_A R_B R_C)`,
$W$ is contractible ($b_0 = 1$, $b_j = 0$ for $j \ge 1$) and $H$ is a perfect Morse function
with unique index-$0$ minimum `centroid A B C` ($\mu_0 = 1$, $\mu_{\ge 1} = 0$, Proposition 1;
repairing Remark 2's $\mu_1 = 1$ typo). -/
theorem remark2_maxDiscWorkspace {A B C : Plane} {R_A R_B R_C : ℝ}
    (hZ : centroid A B C ∈ interior (maxDiscWorkspace A B C R_A R_B R_C)) :
    let W := maxDiscWorkspace A B C R_A R_B R_C
    ContractibleSpace ↥W ∧
    TauCeti.bettiNumber ℚ ↥W 0 = 1 ∧
    (∀ j ≥ 1, TauCeti.bettiNumber ℚ ↥W j = 0) ∧
    TauCeti.IsNondegenerateCriticalPoint (hookeEnergy A B C) (centroid A B C) ∧
    TauCeti.morseIndex (hookeEnergy A B C) (centroid A B C) = 0 ∧
    (∀ x ∈ W, x ≠ centroid A B C →
      fderiv ℝ (hookeEnergy A B C) x (centroid A B C - x) < 0) ∧
    (∀ j : ℕ,
      Set.ncard {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
        TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = j} =
        TauCeti.bettiNumber ℚ ↥W j) := by
  intro W
  have hZW : centroid A B C ∈ W := interior_subset hZ
  have hb := bettiNumber_maxDiscWorkspace hZW
  refine ⟨contractibleSpace_maxDiscWorkspace ⟨_, hZW⟩, hb.1, hb.2,
    hookeEnergy_isNondegenerateCriticalPoint_centroid A B C,
    hookeEnergy_morseIndex_centroid A B C,
    fun x hx hne ↦ ((prop1_maxDiscWorkspace hZ).2.2.1 x hx hne).2, fun j ↦ ?_⟩
  cases j with
  | zero => rw [hooke_crit_set_eq_zero hZW, Set.ncard_singleton, hb.1]
  | succ k => rw [hooke_crit_set_eq_empty W (by omega), Set.ncard_empty, hb.2 (k + 1) (by omega)]

/-! ### Section 3: Radial Push-Out Homotopy Equivalence `W₂ ≃ₕ V \ {A, B, C}` -/

private lemma threeHoleHypothesis_distinct_centers {A B C Z : Plane}
    {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    A ≠ B ∧ B ≠ C ∧ C ≠ A :=
  ⟨dist_pos.mp (by linarith [hH.rA_pos, hH.rB_pos, hH.holes_disjoint_AB]),
   dist_pos.mp (by linarith [hH.rB_pos, hH.rC_pos, hH.holes_disjoint_BC]),
   dist_pos.mp (by linarith [hH.rC_pos, hH.rA_pos, hH.holes_disjoint_CA])⟩

private lemma threeHoleHypothesis_centers_mem_interior {A B C Z : Plane}
    {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    A ∈ interior (maxDiscWorkspace A B C R_A R_B R_C) ∧
    B ∈ interior (maxDiscWorkspace A B C R_A R_B R_C) ∧
    C ∈ interior (maxDiscWorkspace A B C R_A R_B R_C) := by
  simp only [mem_interior_maxDiscWorkspace_iff, dist_self]
  exact ⟨⟨by linarith [hH.rA_pos, hH.rA_lt_dist_ZA, hH.dist_ZA_lt],
      by linarith [hH.rA_pos, hH.holeA_in_B], by linarith [hH.rA_pos, hH.holeA_in_C]⟩,
    ⟨by linarith [hH.rB_pos, hH.holeB_in_A],
      by linarith [hH.rB_pos, hH.rB_lt_dist_ZB, hH.dist_ZB_lt],
      by linarith [hH.rB_pos, hH.holeB_in_C]⟩,
    ⟨by linarith [hH.rC_pos, hH.holeC_in_A], by linarith [hH.rC_pos, hH.holeC_in_B],
      by linarith [hH.rC_pos, hH.rC_lt_dist_ZC, hH.dist_ZC_lt]⟩⟩

private lemma threeHoleWorkspace_subset_diff {A B C Z : Plane}
    {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C ⊆
      maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C} := fun x hx ↦ by
  rw [mem_threeHoleWorkspace_iff] at hx
  refine ⟨mem_maxDiscWorkspace_iff.mpr ⟨hx.2.1, hx.2.2.2.1, hx.2.2.2.2.2⟩, ?_⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
  rintro (rfl | rfl | rfl) <;> simp only [dist_self] at hx <;>
    linarith [hH.rA_pos, hH.rB_pos, hH.rC_pos]

private noncomputable def threeHoleMarginRaw (A B C : Plane)
    (R_A R_B R_C r_A r_B r_C : ℝ) : ℝ :=
  min (min (min (R_A - r_A) (min (R_B - (dist A B + r_A)) (R_C - (dist A C + r_A))))
      (min (R_B - r_B) (min (R_A - (dist B A + r_B)) (R_C - (dist B C + r_B)))))
    (min (min (R_C - r_C) (min (R_A - (dist C A + r_C)) (R_B - (dist C B + r_C))))
      (min (dist A B - (r_A + r_B)) (min (dist B C - (r_B + r_C)) (dist C A - (r_C + r_A)))))

private noncomputable def threeHoleMargin (A B C : Plane) (R_A R_B R_C r_A r_B r_C : ℝ) : ℝ :=
  threeHoleMarginRaw A B C R_A R_B R_C r_A r_B r_C / 4

private lemma threeHoleMargin_spec {A B C Z : Plane} {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    let ε := threeHoleMargin A B C R_A R_B R_C r_A r_B r_C
    let R_A' := r_A + ε; let R_B' := r_B + ε; let R_C' := r_C + ε
    0 < ε ∧ r_A < R_A' ∧ r_B < R_B' ∧ r_C < R_C' ∧
    R_A' < R_A ∧ dist A B + R_A' < R_B ∧ dist A C + R_A' < R_C ∧
    dist B A + R_B' < R_A ∧ R_B' < R_B ∧ dist B C + R_B' < R_C ∧
    dist C A + R_C' < R_A ∧ dist C B + R_C' < R_B ∧ R_C' < R_C ∧
    R_A' + R_B' < dist A B ∧ R_B' + R_C' < dist B C ∧ R_C' + R_A' < dist C A := by
  intro ε R_A' R_B' R_C'
  set m := threeHoleMarginRaw A B C R_A R_B R_C r_A r_B r_C
  have hm_pos : 0 < m := by
    simp only [m, threeHoleMarginRaw, lt_min_iff, sub_pos]
    exact ⟨⟨⟨hH.rA_lt_dist_ZA.trans hH.dist_ZA_lt, hH.holeA_in_B, hH.holeA_in_C⟩,
        ⟨hH.rB_lt_dist_ZB.trans hH.dist_ZB_lt, hH.holeB_in_A, hH.holeB_in_C⟩⟩,
      ⟨⟨hH.rC_lt_dist_ZC.trans hH.dist_ZC_lt, hH.holeC_in_A, hH.holeC_in_B⟩,
        ⟨hH.holes_disjoint_AB, hH.holes_disjoint_BC, hH.holes_disjoint_CA⟩⟩⟩
  have hm_le : m ≤ R_A - r_A ∧ m ≤ R_B - (dist A B + r_A) ∧ m ≤ R_C - (dist A C + r_A) ∧
      m ≤ R_B - r_B ∧ m ≤ R_A - (dist B A + r_B) ∧ m ≤ R_C - (dist B C + r_B) ∧
      m ≤ R_C - r_C ∧ m ≤ R_A - (dist C A + r_C) ∧ m ≤ R_B - (dist C B + r_C) ∧
      m ≤ dist A B - (r_A + r_B) ∧ m ≤ dist B C - (r_B + r_C) ∧
      m ≤ dist C A - (r_C + r_A) := by simp [m, threeHoleMarginRaw]
  have hε_pos : 0 < ε := by dsimp [ε, threeHoleMargin]; linarith
  have hε_lt : 2 * ε < m := by dsimp [ε, threeHoleMargin]; linarith
  exact ⟨hε_pos, by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith, by linarith, by linarith, by linarith,
    by linarith, by linarith, by linarith⟩

private noncomputable def radialPushCoeff (P : Plane) (r R' : ℝ) (x : Plane) : ℝ :=
  max 0 (r / dist x P - r / R')

private lemma radialPushCoeff_eq_zero_of_le {P x : Plane} {r R' : ℝ}
    (hr : 0 ≤ r) (hR' : 0 < R') (hx : R' ≤ dist x P) : radialPushCoeff P r R' x = 0 :=
  max_eq_left (sub_nonpos.mpr (div_le_div_of_nonneg_left hr hR' hx))

private noncomputable def threeHolePush (A B C : Plane) (r_A r_B r_C R_A' R_B' R_C' : ℝ)
    (t : ℝ) (x : Plane) : Plane :=
  x + t • (radialPushCoeff A r_A R_A' x • (x - A) +
    radialPushCoeff B r_B R_B' x • (x - B) + radialPushCoeff C r_C R_C' x • (x - C))

private lemma threeHolePush_branch {A B C P Q₁ Q₂ x y : Plane}
    {R_A R_B R_C r_A r_B r_C r_P r₁ r₂ R_P' R₁' R₂' t : ℝ}
    (hrP : 0 < r_P) (hr1 : 0 < r₁) (hr2 : 0 < r₂)
    (hR_P' : r_P < R_P') (hR1' : r₁ < R₁') (hR2' : r₂ < R₂')
    (hPA : dist P A + R_P' < R_A) (hPB : dist P B + R_P' < R_B) (hPC : dist P C + R_P' < R_C)
    (hsep1 : R_P' + R₁' < dist P Q₁) (hsep2 : R_P' + R₂' < dist P Q₂)
    (ht : t ∈ I) (hxP_ne : x ≠ P) (hxP_lt : dist x P < R_P')
    (hset : ({P, Q₁, Q₂} : Set Plane) = {A, B, C})
    (hW_iff : ∀ z : Plane, z ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C ↔
      r_P ≤ dist z P ∧ r₁ ≤ dist z Q₁ ∧ r₂ ≤ dist z Q₂ ∧
        dist z A ≤ R_A ∧ dist z B ≤ R_B ∧ dist z C ≤ R_C)
    (hy_eq : y = x + (t * radialPushCoeff P r_P R_P' x) • (x - P)) :
    y ∈ maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C} ∧
    (x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C →
      y ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) ∧
    (t = 1 → y ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) := by
  have hR_P'_pos : 0 < R_P' := hrP.trans hR_P'
  have hd_pos : 0 < dist x P := dist_pos.mpr hxP_ne
  set s := radialPushCoeff P r_P R_P' x
  have hs_nonneg : 0 ≤ s := le_max_left _ _
  have hs_eq : s = r_P / dist x P - r_P / R_P' :=
    max_eq_right (sub_nonneg.mpr (div_le_div_of_nonneg_left hrP.le hd_pos hxP_lt.le))
  have hy_sub : y - P = (1 + t * s) • (x - P) := by rw [hy_eq]; dsimp [s]; module
  have hdist_yP : dist y P = (1 + t * s) * dist x P := by
    rw [dist_eq_norm, hy_sub, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (by nlinarith [ht.1]), ← dist_eq_norm]
  have hge_x : dist x P ≤ dist y P :=
    hdist_yP ▸ le_mul_of_one_le_left hd_pos.le (by linarith [mul_nonneg ht.1 hs_nonneg])
  have h1s_eq : (1 + s) * dist x P = r_P + (1 - r_P / R_P') * dist x P := by
    rw [hs_eq]; field_simp [hd_pos.ne', hR_P'_pos.ne']; ring
  have hcoeff_pos : 0 < 1 - r_P / R_P' := sub_pos.mpr ((div_lt_one hR_P'_pos).mpr hR_P')
  have hlt_R : dist y P < R_P' := by
    have hle_full : (1 + t * s) * dist x P ≤ (1 + s) * dist x P :=
      mul_le_mul_of_nonneg_right (by linarith [mul_le_of_le_one_left hs_nonneg ht.2]) hd_pos.le
    have hmul := mul_lt_mul_of_pos_left hxP_lt hcoeff_pos
    have hR_eq : r_P + (1 - r_P / R_P') * R_P' = R_P' := by field_simp [hR_P'_pos.ne']; ring
    exact hdist_yP ▸ lt_of_le_of_lt hle_full (by linarith)
  have hr1_lt : r₁ < dist y Q₁ := by linarith [dist_triangle P y Q₁, dist_comm P y, hR1']
  have hr2_lt : r₂ < dist y Q₂ := by linarith [dist_triangle P y Q₂, dist_comm P y, hR2']
  have hyV : y ∈ maxDiscWorkspace A B C R_A R_B R_C := mem_maxDiscWorkspace_iff.mpr
    ⟨by linarith [dist_triangle y P A], by linarith [dist_triangle y P B],
      by linarith [dist_triangle y P C]⟩
  have hyM := mem_maxDiscWorkspace_iff.mp hyV
  have hy_not : y ∉ ({A, B, C} : Set Plane) := by
    rw [← hset]
    simp [dist_pos.mp (lt_of_lt_of_le hd_pos hge_x), dist_pos.mp (hr1.trans hr1_lt),
      dist_pos.mp (hr2.trans hr2_lt)]
  refine ⟨⟨hyV, hy_not⟩, fun hxW ↦ (hW_iff y).mpr
      ⟨((hW_iff x).mp hxW).1.trans hge_x, hr1_lt.le, hr2_lt.le, hyM.1, hyM.2.1, hyM.2.2⟩,
    fun ht1 ↦ (hW_iff y).mpr ⟨by subst ht1; rw [hdist_yP, one_mul, h1s_eq]; nlinarith,
      hr1_lt.le, hr2_lt.le, hyM.1, hyM.2.1, hyM.2.2⟩⟩

private lemma threeHolePush_mem_and_at_one {A B C Z : Plane} {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    let ε := threeHoleMargin A B C R_A R_B R_C r_A r_B r_C
    let R_A' := r_A + ε; let R_B' := r_B + ε; let R_C' := r_C + ε
    (∀ t ∈ I, ∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C},
      threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' t x ∈
        maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C}) ∧
    (∀ t ∈ I, ∀ x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C,
      threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' t x ∈
        threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) ∧
    (∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C},
      threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' 1 x ∈
        threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) := by
  intro ε R_A' R_B' R_C'
  have ⟨_, hRA', hRB', hRC', hA_A, hA_B, hA_C, hB_A, hB_B, hB_C, hC_A, hC_B, hC_C,
      hAB_sep, hBC_sep, hCA_sep⟩ := threeHoleMargin_spec hH
  have hRA'_pos : 0 < R_A' := hH.rA_pos.trans hRA'
  have hRB'_pos : 0 < R_B' := hH.rB_pos.trans hRB'
  have hRC'_pos : 0 < R_C' := hH.rC_pos.trans hRC'
  have hcore : ∀ t ∈ I, ∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C},
      threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' t x ∈
        maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C} ∧
      (x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C →
        threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' t x ∈
          threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) ∧
      (t = 1 → threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' t x ∈
        threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) := by
    intro t ht x hx
    have hx_ne : x ≠ A ∧ x ≠ B ∧ x ≠ C := by
      simpa only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx.2
    by_cases hxA : dist x A < R_A'
    · have hB0 := radialPushCoeff_eq_zero_of_le (P := B) (x := x) hH.rB_pos.le hRB'_pos
        (by linarith [dist_triangle A x B, dist_comm A x, hRB'])
      have hC0 := radialPushCoeff_eq_zero_of_le (P := C) (x := x) hH.rC_pos.le hRC'_pos
        (by linarith [dist_triangle C x A, dist_comm C x, hRC'])
      refine threeHolePush_branch hH.rA_pos hH.rB_pos hH.rC_pos hRA' hRB' hRC'
        (by simpa [dist_self] using hA_A) hA_B hA_C hAB_sep
        (by rw [add_comm, dist_comm]; exact hCA_sep) ht hx_ne.1 hxA rfl
        (fun z ↦ by rw [mem_threeHoleWorkspace_iff]; tauto) ?_
      dsimp [threeHolePush]; rw [hB0, hC0, zero_smul, zero_smul, add_zero, add_zero, smul_smul]
    · by_cases hxB : dist x B < R_B'
      · have hA0 := radialPushCoeff_eq_zero_of_le (P := A) (x := x) hH.rA_pos.le hRA'_pos
          (le_of_not_gt hxA)
        have hC0 := radialPushCoeff_eq_zero_of_le (P := C) (x := x) hH.rC_pos.le hRC'_pos
          (by linarith [dist_triangle B x C, dist_comm B x, hRC'])
        refine threeHolePush_branch hH.rB_pos hH.rA_pos hH.rC_pos hRB' hRA' hRC' hB_A
          (by simpa [dist_self] using hB_B) hB_C (by rw [add_comm, dist_comm]; exact hAB_sep)
          hBC_sep ht hx_ne.2.1 hxB
          (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
          (fun z ↦ by rw [mem_threeHoleWorkspace_iff]; tauto) ?_
        dsimp [threeHolePush]; rw [hA0, hC0, zero_smul, zero_smul, zero_add, add_zero, smul_smul]
      · by_cases hxC : dist x C < R_C'
        · have hA0 := radialPushCoeff_eq_zero_of_le (P := A) (x := x) hH.rA_pos.le hRA'_pos
            (le_of_not_gt hxA)
          have hB0 := radialPushCoeff_eq_zero_of_le (P := B) (x := x) hH.rB_pos.le hRB'_pos
            (le_of_not_gt hxB)
          refine threeHolePush_branch hH.rC_pos hH.rA_pos hH.rB_pos hRC' hRA' hRB' hC_A hC_B
            (by simpa [dist_self] using hC_C) hCA_sep
            (by rw [add_comm, dist_comm]; exact hBC_sep) ht hx_ne.2.2 hxC
            (by ext z; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]; tauto)
            (fun z ↦ by rw [mem_threeHoleWorkspace_iff]; tauto) ?_
          dsimp [threeHolePush]; rw [hA0, hB0, zero_smul, zero_smul, zero_add, zero_add, smul_smul]
        · have hpush_eq : threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' t x = x := by
            dsimp [threeHolePush]
            rw [radialPushCoeff_eq_zero_of_le hH.rA_pos.le hRA'_pos (le_of_not_gt hxA),
              radialPushCoeff_eq_zero_of_le hH.rB_pos.le hRB'_pos (le_of_not_gt hxB),
              radialPushCoeff_eq_zero_of_le hH.rC_pos.le hRC'_pos (le_of_not_gt hxC),
              zero_smul, zero_smul, zero_smul, add_zero, add_zero, smul_zero, add_zero]
          have hxM := mem_maxDiscWorkspace_iff.mp hx.1
          have hxW : x ∈ threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C :=
            mem_threeHoleWorkspace_iff.mpr
              ⟨by linarith, hxM.1, by linarith, hxM.2.1, by linarith, hxM.2.2⟩
          rw [hpush_eq]; exact ⟨hx, fun _ ↦ hxW, fun _ ↦ hxW⟩
  exact ⟨fun t ht x hx ↦ (hcore t ht x hx).1,
    fun t ht x hx ↦ (hcore t ht x (threeHoleWorkspace_subset_diff hH hx)).2.1 hx,
    fun x hx ↦ (hcore 1 unitInterval.one_mem x hx).2.2 rfl⟩

private noncomputable def threeHolePushContinuous {A B C : Plane}
    (r_A r_B r_C R_A' R_B' R_C' : ℝ) (S : Set Plane)
    (hS : ∀ x ∈ S, x ≠ A ∧ x ≠ B ∧ x ≠ C) : C(I × ↥S, Plane) where
  toFun q := threeHolePush A B C r_A r_B r_C R_A' R_B' R_C' (q.1 : ℝ) (q.2 : Plane)
  continuous_toFun := by
    have hc : ∀ (P : Plane) (r R' : ℝ) (hP : ∀ x ∈ S, x ≠ P),
        Continuous fun q : I × ↥S ↦ radialPushCoeff P r R' (q.2 : Plane) := fun P r R' hP ↦
      continuous_const.max ((continuous_const.div
        ((continuous_subtype_val.comp continuous_snd).dist continuous_const)
        fun q ↦ dist_ne_zero.mpr (hP q.2.1 q.2.2)).sub continuous_const)
    have hx : Continuous fun q : I × ↥S ↦ (q.2 : Plane) :=
      continuous_subtype_val.comp continuous_snd
    have ht : Continuous fun q : I × ↥S ↦ (q.1 : ℝ) := continuous_subtype_val.comp continuous_fst
    exact hx.add (ht.smul ((((hc A r_A R_A' fun x hx ↦ (hS x hx).1).smul
        (hx.sub continuous_const)).add ((hc B r_B R_B' fun x hx ↦ (hS x hx).2.1).smul
        (hx.sub continuous_const))).add ((hc C r_C R_C' fun x hx ↦ (hS x hx).2.2).smul
        (hx.sub continuous_const))))

/-- Explicit radial push-out homotopy equivalence between `threeHoleWorkspace` and the triply
punctured convex workspace `maxDiscWorkspace \ {A, B, C}` under `ThreeHoleHypothesis`. -/
noncomputable def threeHoleWorkspaceHomotopyEquiv {A B C Z : Plane}
    {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    ContinuousMap.HomotopyEquiv ↥(threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C)
      ↥(maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C}) :=
  let ε := threeHoleMargin A B C R_A R_B R_C r_A r_B r_C
  let hdiff : ∀ x ∈ maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C},
      x ≠ A ∧ x ≠ B ∧ x ≠ C := fun x hx ↦ by
    simpa only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] using hx.2
  let Fdiff := threeHolePushContinuous r_A r_B r_C (r_A + ε) (r_B + ε) (r_C + ε) _ hdiff
  let FW := threeHolePushContinuous r_A r_B r_C (r_A + ε) (r_B + ε) (r_C + ε) _
    fun x hx ↦ hdiff x (threeHoleWorkspace_subset_diff hH hx)
  { toFun := ContinuousMap.inclusion (threeHoleWorkspace_subset_diff hH)
    invFun :=
      { toFun x := ⟨Fdiff (1, x), (threeHolePush_mem_and_at_one hH).2.2 x.1 x.2⟩
        continuous_toFun :=
          (Fdiff.continuous.comp
            ((continuous_const (y := (1 : I))).prodMk continuous_id)).subtype_mk _ }
    left_inv := ⟨ContinuousMap.Homotopy.symm
      { toFun q := ⟨FW q, (threeHolePush_mem_and_at_one hH).2.1 q.1.1 q.1.2 q.2.1 q.2.2⟩
        continuous_toFun := FW.continuous.subtype_mk _
        map_zero_left x := by ext; simp [FW, threeHolePushContinuous, threeHolePush]
        map_one_left x := rfl }⟩
    right_inv := ⟨ContinuousMap.Homotopy.symm
      { toFun q := ⟨Fdiff q, (threeHolePush_mem_and_at_one hH).1 q.1.1 q.1.2 q.2.1 q.2.2⟩
        continuous_toFun := Fdiff.continuous.subtype_mk _
        map_zero_left x := by ext; simp [Fdiff, threeHolePushContinuous, threeHolePush]
        map_one_left x := rfl }⟩ }

/-- The forward map of `threeHoleWorkspaceHomotopyEquiv` is the subspace inclusion. -/
@[simp]
theorem coe_threeHoleWorkspaceHomotopyEquiv_apply {A B C Z : Plane}
    {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C)
    (x : ↥(threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C)) :
    (threeHoleWorkspaceHomotopyEquiv hH x : Plane) = x := by
  rfl

/-! ### Section 4: Path Connectedness and Inductive Mayer–Vietoris Puncturing -/

private lemma finite_quad_roots {a b c : ℝ} (hab : a ≠ 0 ∨ b ≠ 0) :
    {t : ℝ | a * t ^ 2 + b * t + c = 0}.Finite := by
  by_cases ha : a = 0
  · refine Set.Subsingleton.finite fun t₁ ht₁ t₂ ht₂ ↦ ?_
    simp only [Set.mem_ofPred_eq, ha, zero_mul, zero_add] at ht₁ ht₂
    exact mul_left_cancel₀ (hab.resolve_left (not_not.mpr ha)) (by linarith)
  · let d := (b / (2 * a)) ^ 2 - c / a
    refine ((Set.finite_singleton (-b / (2 * a) + Real.sqrt d)).union
      (Set.finite_singleton (-b / (2 * a) - Real.sqrt d))).subset fun t ht ↦ ?_
    have hmul : a * ((t + b / (2 * a)) ^ 2 - d) = a * t ^ 2 + b * t + c := by
      dsimp [d]; field_simp [ha]; ring
    rw [Set.mem_ofPred_eq.mp ht] at hmul
    have hsq : (t + b / (2 * a)) ^ 2 = d :=
      sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left ha)
    have hd0 : 0 ≤ d := hsq ▸ sq_nonneg _
    rw [← Real.sq_sqrt hd0, sq_eq_sq_iff_eq_or_eq_neg] at hsq
    rcases hsq with h | h <;> [left; right] <;>
      · rw [Set.mem_singleton_iff, eq_sub_iff_add_eq.mpr h]; ring

/-- Any convex planar set with nonempty interior remains path connected after removing a finite
subset. -/
theorem pathConnectedSpace_convex_sdiff_finite {V : Set Plane} (hV : Convex ℝ V)
    (hInt : (interior V).Nonempty) {F : Set Plane} (hF : F.Finite) :
    PathConnectedSpace ↥(V \ F) := by
  obtain ⟨z₀, hz₀⟩ := hInt
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hz₀)
  let δ := min (r / 2) 1
  have hδ : 0 < δ := lt_min (half_pos hr) one_pos
  let e₀ : Plane := WithLp.toLp 2 ![1, 0]; let e₁ : Plane := WithLp.toLp 2 ![0, 1]
  have hin : ∀ u : Plane, ⟪e₀, u⟫ = u 0 ∧ ⟪e₁, u⟫ = u 1 := fun u ↦ by
    rw [PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
    simp [e₀, e₁, mul_comm]
  have he0 : ‖e₀‖ = 1 := by
    have hsq : ‖e₀‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, (hin e₀).1]; simp [e₀]
    nlinarith [norm_nonneg e₀]
  have he1 : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by rw [← real_inner_self_eq_norm_sq, (hin e₁).2]; simp [e₁]
    nlinarith [norm_nonneg e₁]
  let γ : ℝ → Plane := fun t ↦ z₀ + t • e₀ + (t ^ 2) • e₁
  have hγ_ball : ∀ t ∈ Ioo (0 : ℝ) δ, γ t ∈ V := fun t ht ↦ by
    apply hball; rw [Metric.mem_ball, dist_eq_norm,
      show γ t - z₀ = t • e₀ + (t ^ 2) • e₁ by dsimp [γ]; abel]
    have hle := norm_add_le (t • e₀) ((t ^ 2) • e₁)
    rw [norm_smul, norm_smul, he0, he1, mul_one, mul_one,
      Real.norm_of_nonneg ht.1.le, Real.norm_of_nonneg (sq_nonneg t)] at hle
    have : t ^ 2 < t := by nlinarith [ht.1, ht.2.trans_le (min_le_right _ _)]
    linarith [ht.2.trans_le (min_le_left _ _)]
  have hγ_inj : Function.Injective γ := fun t₁ t₂ h ↦ by
    simpa [γ, e₀, e₁] using congrArg (fun v : Plane ↦ (v - z₀) 0) h
  have hne : Nonempty ↥(V \ F) := by
    obtain ⟨t₀, ht₀⟩ := ((Set.Ioo_infinite hδ).sdiff
      (hF.preimage (Set.injOn_of_injective hγ_inj))).nonempty
    exact ⟨⟨γ t₀, hγ_ball t₀ ht₀.1, ht₀.2⟩⟩
  have hbad_fin : ∀ p : Plane, p ∉ F →
      (⋃ f ∈ F, {t : ℝ | ⟪γ t - p, planePerp (f - p)⟫ = 0}).Finite := fun p hp ↦
    hF.biUnion fun f hf ↦ by
      have hperp : planePerp (f - p) ≠ 0 := norm_ne_zero_iff.mp (by
        rw [norm_planePerp]; exact norm_ne_zero_iff.mpr (sub_ne_zero.mpr fun h ↦ hp (h ▸ hf)))
      have hab : ⟪e₁, planePerp (f - p)⟫ ≠ 0 ∨ ⟪e₀, planePerp (f - p)⟫ ≠ 0 := by
        rw [(hin _).2, (hin _).1]; by_contra h0; push Not at h0
        exact hperp (by ext i; fin_cases i <;> simp [h0.1, h0.2])
      rw [show {t : ℝ | ⟪γ t - p, planePerp (f - p)⟫ = 0} =
          {t : ℝ | ⟪e₁, planePerp (f - p)⟫ * t ^ 2 + ⟪e₀, planePerp (f - p)⟫ * t +
            ⟪z₀ - p, planePerp (f - p)⟫ = 0} from by
        ext t; simp only [Set.mem_ofPred_eq]
        rw [show γ t - p = (z₀ - p) + t • e₀ + (t ^ 2) • e₁ by dsimp [γ]; abel,
          inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left]
        ring_nf]
      exact finite_quad_roots hab
  refine ⟨hne, fun x y ↦ ?_⟩
  obtain ⟨t₀, ht₀_mem, ht₀_nmem⟩ := ((Set.Ioo_infinite hδ).sdiff
    ((hbad_fin x.1 x.2.2).union (hbad_fin y.1 y.2.2))).nonempty
  set m := γ t₀
  have hseg : ∀ (p : ↥(V \ F)), (∀ f ∈ F, ⟪m - p.1, planePerp (f - p.1)⟫ ≠ 0) →
      ∀ u ∈ I, (1 - (u : ℝ)) • p.1 + (u : ℝ) • m ∈ V \ F := fun p havoid u hu ↦ by
    refine ⟨hV p.2.1 (hγ_ball t₀ ht₀_mem) (sub_nonneg.mpr hu.2) hu.1 (by ring), fun hf ↦ ?_⟩
    set q := (1 - (u : ℝ)) • p.1 + (u : ℝ) • m
    by_cases hu0 : (u : ℝ) = 0
    · simp only [q, hu0, sub_zero, one_smul, zero_smul, add_zero] at hf; exact p.2.2 hf
    · have hin := congrArg (⟪·, planePerp (q - p.1)⟫) (show (u : ℝ) • (m - p.1) = q - p.1 by
        dsimp [q]; module)
      rw [real_inner_smul_left, inner_planePerp_self, mul_eq_zero] at hin
      exact havoid q hf (hin.resolve_left hu0)
  have hx_av : ∀ f ∈ F, ⟪m - x.1, planePerp (f - x.1)⟫ ≠ 0 :=
    fun f hf h ↦ ht₀_nmem (Or.inl (Set.mem_biUnion hf h))
  have hy_av : ∀ f ∈ F, ⟪m - y.1, planePerp (f - y.1)⟫ ≠ 0 :=
    fun f hf h ↦ ht₀_nmem (Or.inr (Set.mem_biUnion hf h))
  have hm_mem : m ∈ V \ F := by simpa using hseg x hx_av 1 unitInterval.one_mem
  have hjoin : ∀ (p : ↥(V \ F)), (∀ f ∈ F, ⟪m - p.1, planePerp (f - p.1)⟫ ≠ 0) →
      Joined p ⟨m, hm_mem⟩ := fun p hav ↦
    ⟨{ toFun u := ⟨(1 - (u : ℝ)) • p.1 + (u : ℝ) • m, hseg p hav u u.2⟩
       continuous_toFun := Continuous.subtype_mk (by fun_prop) _
       source' := by ext; simp
       target' := by ext; simp }⟩
  exact (hjoin x hx_av).trans (hjoin y hy_av).symm

private noncomputable def sphereTranslateScaleHomeo (P : Plane) {r : ℝ} (hr : 0 < r) :
    Metric.sphere P r ≃ₜ Metric.sphere (0 : Plane) 1 where
  toFun x := ⟨r⁻¹ • ((x : Plane) - P), by
    rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hr), ← dist_eq_norm, Metric.mem_sphere.mp x.2,
      inv_mul_cancel₀ hr.ne']⟩
  invFun y := ⟨P + r • (y : Plane), by
    rw [Metric.mem_sphere, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
      abs_of_pos hr, ← dist_zero_right, Metric.mem_sphere.mp y.2, mul_one]⟩
  left_inv x := by ext; simp [smul_smul, mul_inv_cancel₀ hr.ne']
  right_inv y := by ext; simp [smul_smul, inv_mul_cancel₀ hr.ne']
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

private noncomputable def puncturedBallHomotopyEquivSphere (P : Plane) {δ : ℝ} (hδ : 0 < δ) :
    ContinuousMap.HomotopyEquiv ↥(Metric.ball P δ \ {P}) (Metric.sphere (0 : Plane) 1) :=
  (((convex_ball P δ).starConvex (Metric.mem_ball_self hδ)).sphereHomotopyEquiv (half_pos hδ)
    fun _ hx ↦ by rw [Metric.mem_ball, Metric.mem_sphere.mp hx]; linarith).symm.trans
    (sphereTranslateScaleHomeo P (half_pos hδ)).toHomotopyEquiv

private lemma pathConnectedSpace_puncturedBall (P : Plane) {δ : ℝ} (hδ : 0 < δ) :
    PathConnectedSpace ↥(Metric.ball P δ \ {P}) :=
  ((convex_ball P δ).starConvex (Metric.mem_ball_self hδ)).pathConnectedSpace_diff_singleton
    (by rw [← Module.finrank_eq_rank, finrank_euclideanSpace_fin]; norm_num) (half_pos hδ)
    fun _ hx ↦ by rw [Metric.mem_ball, Metric.mem_sphere.mp hx]; linarith

private lemma isZero_singularHomology_puncturedBall (P : Plane) {δ : ℝ} (hδ : 0 < δ)
    {j : ℕ} (hj : 2 ≤ j) : IsZero (ratHomObj ↥(Metric.ball P δ \ {P}) j) := by
  obtain ⟨q, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : j ≠ 0)
  have hred := TauCeti.isZero_reducedSingularHomologyFunctor_sphere_of_ne (ModuleCat.of ℚ ℚ)
    (n := 1) (k := q + 1) (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) (by omega)
  exact (hred.of_iso
      ((TauCeti.reducedSingularHomologySuccIso (ModuleCat.of ℚ ℚ) q).app _).symm).of_iso
    ((puncturedBallHomotopyEquivSphere P hδ).singularHomologyIso (ModuleCat.of ℚ ℚ) (q + 1))

private lemma finrank_singularHomology_puncturedBall (P : Plane) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    Module.finrank ℚ (ratHomObj ↥(Metric.ball P δ \ {P}) j) =
      if j = 0 then 1 else if j = 1 then 1 else 0 := by
  rw [((puncturedBallHomotopyEquivSphere P hδ).singularHomologyIso (ModuleCat.of ℚ ℚ)
      j).toLinearEquiv.finrank_eq,
    ModuleCat.finrank_singularHomology_sphere_of_finrank_eq_succ (ModuleCat.of ℚ ℚ) (d := 1)
      (finrank_euclideanSpace_fin (𝕜 := ℝ) (n := 2)) j]
  change (if j = 1 then Module.finrank ℚ ℚ else 0) +
      (if j = 0 then Module.finrank ℚ ℚ else 0) = _
  rw [Module.finrank_self]; rcases j with _ | _ | j <;> simp

private lemma finite_singularHomology_puncturedBall (P : Plane) {δ : ℝ} (hδ : 0 < δ) (j : ℕ) :
    Module.Finite ℚ (ratHomObj ↥(Metric.ball P δ \ {P}) j) := by
  rcases Nat.lt_trichotomy j 1 with hj0 | rfl | hj2
  · obtain rfl : j = 0 := by omega
    have := pathConnectedSpace_puncturedBall P hδ
    exact finite_singularHomology_zero_of_pathConnected _
  · refine Module.finite_of_finrank_pos ?_
    rw [finrank_singularHomology_puncturedBall P hδ 1]; norm_num
  · have : Subsingleton (ratHomObj ↥(Metric.ball P δ \ {P}) j) :=
      ModuleCat.isZero_iff_subsingleton.mp (isZero_singularHomology_puncturedBall P hδ (by omega))
    infer_instance

private lemma finite_all_of_pc_fin1_zero {X : Type} [TopologicalSpace X] [PathConnectedSpace X]
    (h1 : Module.Finite ℚ (ratHomObj X 1)) (hz : ∀ j ≥ 2, IsZero (ratHomObj X j)) :
    ∀ n, Module.Finite ℚ (ratHomObj X n)
  | 0 => finite_singularHomology_zero_of_pathConnected X
  | 1 => h1
  | n + 2 =>
    have : Subsingleton (ratHomObj X (n + 2)) :=
      ModuleCat.isZero_iff_subsingleton.mp (hz (n + 2) (by omega))
    inferInstance

private lemma biprod_fst_inl_hom {X Y : ModuleCat.{0} ℚ} (x : X) :
    (biprod.fst (X := X) (Y := Y)).hom ((biprod.inl (X := X) (Y := Y)).hom x) = x := by
  have h := congrArg (fun φ : X ⟶ X ↦ φ.hom x) (biprod.inl_fst (X := X) (Y := Y))
  simpa only [ModuleCat.hom_comp, ModuleCat.hom_id, LinearMap.comp_apply, LinearMap.id_apply]
    using h

private lemma exact_mayerVietoris₂ (S : Set Plane) {U₀ B₀ : Set (TopCat.of ↥S)}
    (hU₀ : IsOpen U₀) (hB₀ : IsOpen B₀) (hU₀B₀ : U₀ ∪ B₀ = Set.univ) (j : ℕ) :
    ∃ (f : ↥(ratHomObj ↥(U₀ ∩ B₀) j) →ₗ[ℚ] ↥(ratHomObj ↥U₀ j ⊞ ratHomObj ↥B₀ j))
      (g : ↥(ratHomObj ↥U₀ j ⊞ ratHomObj ↥B₀ j) →ₗ[ℚ] ↥(ratHomObj ↥S j)),
      Function.Exact f g :=
  ⟨_, _, (ShortComplex.ShortExact.moduleCat_exact_iff_function_exact _).1
    (TopCat.mayerVietoris_exact₂ (ModuleCat.of ℚ ℚ) hU₀ hB₀ hU₀B₀ j)⟩

/-- Inductive Mayer–Vietoris puncturing step in $\mathbb{R}^2$: puncturing a path-connected
set $S \subseteq \mathbb{R}^2$ with finite-dimensional $H_1(S)$ and $H_j(S) = 0$ ($j \ge 2$) at
an interior point $P \in S$ yields $H_j(S \setminus \{P\}) = 0$ ($j \ge 2$), finite-dimensional
$H_1(S \setminus \{P\})$, and $b_1(S \setminus \{P\}) = b_1(S) + 1$. -/
theorem bettiNumber_sdiff_singleton_of_mem_interior {S : Set Plane} {P : Plane}
    (hS_pc : PathConnectedSpace ↥S)
    (hS_fin1 : Module.Finite ℚ
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥S)))
    (hS_zero : ∀ j ≥ 2,
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥S)))
    (hP_nhds : ∃ δ > 0, Metric.ball P δ ⊆ S) (hU_pc : PathConnectedSpace ↥(S \ {P})) :
    Module.Finite ℚ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) 1).obj
      (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(S \ {P}))) ∧
    (∀ j ≥ 2,
      IsZero (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) j).obj
        (ModuleCat.of ℚ ℚ)).obj (TopCat.of ↥(S \ {P})))) ∧
    TauCeti.bettiNumber ℚ ↥(S \ {P}) 0 = 1 ∧
    TauCeti.bettiNumber ℚ ↥(S \ {P}) 1 = TauCeti.bettiNumber ℚ ↥S 1 + 1 ∧
    (∀ j ≥ 2, TauCeti.bettiNumber ℚ ↥(S \ {P}) j = 0) := by
  obtain ⟨δ, hδ, hball⟩ := hP_nhds
  let pS : ↥S := ⟨P, hball (Metric.mem_ball_self hδ)⟩
  let U₀ : Set (TopCat.of ↥S) := ({pS}ᶜ : Set ↥S)
  let B₀ : Set (TopCat.of ↥S) := Subtype.val ⁻¹' Metric.ball P δ
  have hU₀ : IsOpen U₀ := isOpen_compl_singleton
  have hB₀ : IsOpen B₀ := Metric.isOpen_ball.preimage continuous_subtype_val
  have hU₀B₀ : U₀ ∪ B₀ = Set.univ := by
    ext x; simp only [Set.mem_union, Set.mem_univ, iff_true]
    by_cases hx : x = pS
    · right; change (x : Plane) ∈ Metric.ball P δ; rw [hx]; exact Metric.mem_ball_self hδ
    · exact Or.inl hx
  let eU : ↥U₀ ≃ₜ ↥(S \ {P}) :=
    { toFun x := ⟨x.1.1, x.1.2, fun h ↦ x.2 (Subtype.ext h)⟩
      invFun x := ⟨⟨x.1, x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h)⟩
      left_inv _ := rfl, right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eB : ↥B₀ ≃ₜ ↥(Metric.ball P δ) :=
    { toFun x := ⟨x.1.1, x.2⟩, invFun x := ⟨⟨x.1, hball x.2⟩, x.2⟩
      left_inv _ := rfl, right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  let eI : ↥(U₀ ∩ B₀) ≃ₜ ↥(Metric.ball P δ \ {P}) :=
    { toFun x := ⟨x.1.1, x.2.2, fun h ↦ x.2.1 (Subtype.ext h)⟩
      invFun x := ⟨⟨x.1, hball x.2.1⟩, fun h ↦ x.2.2 (congrArg Subtype.val h), x.2.1⟩
      left_inv _ := rfl, right_inv _ := rfl
      continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
      continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _ }
  have hB_contr : ContractibleSpace ↥B₀ :=
    eB.contractibleSpace_iff.mpr ((convex_ball P δ).contractibleSpace ⟨P, Metric.mem_ball_self hδ⟩)
  have hU₀_pc : PathConnectedSpace ↥U₀ := eU.symm.pathConnectedSpace
  have hI_pc : PathConnectedSpace ↥(U₀ ∩ B₀) :=
    have := pathConnectedSpace_puncturedBall P hδ; eI.symm.pathConnectedSpace
  have hB_fin : ∀ n, Module.Finite ℚ (ratHomObj ↥B₀ n) := fun n ↦
    ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ) (TopCat.of ↥B₀) n
  have hI_fin : ∀ n, Module.Finite ℚ (ratHomObj ↥(U₀ ∩ B₀) n) := fun n ↦
    have := finite_singularHomology_puncturedBall P hδ n
    Module.Finite.equiv (homologyIsoOfHomeomorph eI n).symm.toLinearEquiv
  have hU₀_zero : ∀ j ≥ 2, IsZero (ratHomObj ↥U₀ j) := fun j hj ↦ by
    obtain ⟨f, g, hex⟩ := exact_mayerVietoris₂ S hU₀ hB₀ hU₀B₀ j
    have : Subsingleton (ratHomObj ↥(U₀ ∩ B₀) j) := ModuleCat.isZero_iff_subsingleton.mp
      ((isZero_singularHomology_puncturedBall P hδ hj).of_iso (homologyIsoOfHomeomorph eI j))
    have : Subsingleton (ratHomObj ↥S j) := ModuleCat.isZero_iff_subsingleton.mp (hS_zero j hj)
    have hsub := TauCeti.subsingleton_of_exact hex
    refine ModuleCat.isZero_iff_subsingleton.mpr ⟨fun x y ↦ ?_⟩
    simpa only [biprod_fst_inl_hom] using congrArg
      (biprod.fst (X := ratHomObj ↥U₀ j) (Y := ratHomObj ↥B₀ j)).hom
      (Subsingleton.elim ((biprod.inl (X := ratHomObj ↥U₀ j) (Y := ratHomObj ↥B₀ j)).hom x)
        ((biprod.inl (X := ratHomObj ↥U₀ j) (Y := ratHomObj ↥B₀ j)).hom y))
  have hU_zero : ∀ j ≥ 2, IsZero (ratHomObj ↥(S \ {P}) j) := fun j hj ↦
    (hU₀_zero j hj).of_iso (homologyIsoOfHomeomorph eU j).symm
  have hU₀_fin1 : Module.Finite ℚ (ratHomObj ↥U₀ 1) := by
    obtain ⟨f, g, hex⟩ := exact_mayerVietoris₂ S hU₀ hB₀ hU₀B₀ 1
    have : Module.Finite ℚ (ratHomObj ↥(U₀ ∩ B₀) 1) := hI_fin 1
    have : FiniteDimensional ℚ ↥(ratHomObj ↥U₀ 1 ⊞ ratHomObj ↥B₀ 1) :=
      TauCeti.finiteDimensional_of_exact hex
    exact Module.Finite.of_surjective
      (biprod.fst (X := ratHomObj ↥U₀ 1) (Y := ratHomObj ↥B₀ 1)).hom fun x ↦
        ⟨(biprod.inl (X := ratHomObj ↥U₀ 1) (Y := ratHomObj ↥B₀ 1)).hom x, biprod_fst_inl_hom x⟩
  have hU₀_fin := finite_all_of_pc_fin1_zero hU₀_fin1 hU₀_zero
  have hS_fin := finite_all_of_pc_fin1_zero hS_fin1 hS_zero
  have hfin_supp : (Function.support fun n ↦
      Module.finrank ℚ (ratHomObj ↥(U₀ ∩ B₀) n)).Finite :=
    (Finset.finite_toSet (Finset.range 2)).subset fun n hn ↦ by
      by_contra hge; rw [Finset.mem_coe, Finset.mem_range, not_lt] at hge
      exact hn (ModuleCat.finrank_eq_zero_of_isZero
        ((isZero_singularHomology_puncturedBall P hδ hge).of_iso (homologyIsoOfHomeomorph eI n)))
  have hMV := TauCeti.finsum_finrank_singularHomology_mayerVietoris hU₀ hB₀ hU₀B₀ ℚ hfin_supp
  rw [finsum_eq_sum_of_support_subset _ fun n hn ↦ by
    by_contra hge; rw [Finset.mem_coe, Finset.mem_range, not_lt] at hge
    have hI0 := ModuleCat.finrank_eq_zero_of_isZero
      ((isZero_singularHomology_puncturedBall P hδ hge).of_iso (homologyIsoOfHomeomorph eI n))
    have hU0 := ModuleCat.finrank_eq_zero_of_isZero (hU₀_zero n hge)
    have hB0 : Module.finrank ℚ (ratHomObj ↥B₀ n) = 0 := by
      rw [ModuleCat.finrank_singularHomology_of_contractibleSpace, ite_eq_right (by omega)]
    have hS0 := ModuleCat.finrank_eq_zero_of_isZero (hS_zero n hge)
    exact hn (by simp [hI0, hU0, hB0, hS0]),
    Finset.sum_range_succ, Finset.sum_range_one] at hMV
  have fin0 : ∀ (X : Type) [TopologicalSpace X] [PathConnectedSpace X],
      Module.finrank ℚ (ratHomObj X 0) = 1 := fun X _ _ ↦
    (TauCeti.bettiNumber_def ℚ X 0).symm ▸ bettiNumber_zero_of_pathConnected X
  have hB0 : Module.finrank ℚ (ratHomObj ↥B₀ 0) = 1 := by
    rw [ModuleCat.finrank_singularHomology_of_contractibleSpace]; simp [Module.finrank_self]
  have hI1 : Module.finrank ℚ (ratHomObj ↥(U₀ ∩ B₀) 1) = 1 := by
    rw [(homologyIsoOfHomeomorph eI 1).toLinearEquiv.finrank_eq,
      finrank_singularHomology_puncturedBall P hδ 1]; norm_num
  have hB1 : Module.finrank ℚ (ratHomObj ↥B₀ 1) = 0 := by
    rw [ModuleCat.finrank_singularHomology_of_contractibleSpace]; simp
  rw [fin0 ↥(U₀ ∩ B₀), fin0 ↥U₀, fin0 ↥S, hB0, hI1, hB1] at hMV
  refine ⟨Module.Finite.equiv (homologyIsoOfHomeomorph eU 1).toLinearEquiv, hU_zero,
    bettiNumber_zero_of_pathConnected _, ?_, fun j hj ↦ ?_⟩
  · rw [eU.symm.toHomotopyEquiv.bettiNumber_eq ℚ 1,
      TauCeti.bettiNumber_def, TauCeti.bettiNumber_def]
    dsimp only [ratHomObj] at hMV
    norm_num at hMV
    omega
  · rw [TauCeti.bettiNumber_def]; exact ModuleCat.finrank_eq_zero_of_isZero (hU_zero j hj)

private lemma bettiNumber_convex_sdiff_finset_aux {V : Set Plane} (hV : Convex ℝ V)
    (hInt : (interior V).Nonempty) (F : Finset Plane) (hF : (F : Set Plane) ⊆ interior V) :
    PathConnectedSpace ↥(V \ (F : Set Plane)) ∧
    Module.Finite ℚ (ratHomObj ↥(V \ (F : Set Plane)) 1) ∧
    (∀ j ≥ 2, IsZero (ratHomObj ↥(V \ (F : Set Plane)) j)) ∧
    TauCeti.bettiNumber ℚ ↥(V \ (F : Set Plane)) 0 = 1 ∧
    TauCeti.bettiNumber ℚ ↥(V \ (F : Set Plane)) 1 = F.card ∧
    (∀ j ≥ 2, TauCeti.bettiNumber ℚ ↥(V \ (F : Set Plane)) j = 0) := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    have he : ↥(V \ ((∅ : Finset Plane) : Set Plane)) ≃ₜ ↥V :=
      { toFun x := ⟨x.1, x.2.1⟩, invFun x := ⟨x.1, x.2, by simp⟩
        left_inv _ := rfl, right_inv _ := rfl
        continuous_toFun := continuous_subtype_val.subtype_mk _
        continuous_invFun := continuous_subtype_val.subtype_mk _ }
    have : ContractibleSpace ↥(V \ ((∅ : Finset Plane) : Set Plane)) :=
      he.contractibleSpace_iff.mpr (hV.contractibleSpace ⟨_, interior_subset hInt.some_mem⟩)
    refine ⟨pathConnectedSpace_convex_sdiff_finite hV hInt (Finset.finite_toSet ∅),
      ModuleCat.finite_singularHomology_of_contractibleSpace (ModuleCat.of ℚ ℚ) _ 1,
      fun j hj ↦ TauCeti.isZero_singularHomologyFunctor_of_contractibleSpace (ModuleCat.of ℚ ℚ) _
        (by omega),
      by simp [bettiNumber_of_contractible], by simp [bettiNumber_of_contractible],
      fun j hj ↦ by simp [bettiNumber_of_contractible, show j ≠ 0 by omega]⟩
  | @insert P F hP_nmem ih =>
    obtain ⟨ih_pc, ih_fin1, ih_zero, _, ih_b1, _⟩ := ih fun x hx ↦
      hF (Finset.mem_coe.mpr (Finset.mem_insert_of_mem hx))
    obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.mp
      ((isOpen_interior.sdiff (Finset.finite_toSet F).isClosed).mem_nhds
        ⟨hF (Finset.mem_coe.mpr (Finset.mem_insert_self P F)), hP_nmem⟩)
    have hpc_ins : PathConnectedSpace ↥(V \ ((insert P F : Finset Plane) : Set Plane)) :=
      pathConnectedSpace_convex_sdiff_finite hV hInt (Finset.finite_toSet _)
    have hset_eq : (V \ (F : Set Plane)) \ {P} =
        V \ ((insert P F : Finset Plane) : Set Plane) := by
      ext x; simp [Finset.coe_insert, not_or, and_comm, and_assoc]
    have hstep := bettiNumber_sdiff_singleton_of_mem_interior ih_pc ih_fin1 ih_zero
      ⟨δ, hδ, fun y hy ↦ ⟨interior_subset (hball hy).1, (hball hy).2⟩⟩
      (by rw [hset_eq]; exact hpc_ins)
    rw [hset_eq] at hstep
    exact ⟨hpc_ins, hstep.1, hstep.2.1, hstep.2.2.1,
      by rw [hstep.2.2.2.1, ih_b1, Finset.card_insert_of_notMem hP_nmem], hstep.2.2.2.2⟩

/-- Inductive Betti-number formula for a convex planar domain with nonempty interior punctured
at finitely many interior points: `V \ F` is path connected with $b_0 = 1$, $b_1 = |F|$, and
$b_j = 0$ for all $j \ge 2$. -/
theorem bettiNumber_convex_sdiff_finset {V : Set Plane} (hV : Convex ℝ V)
    (hInt : (interior V).Nonempty) (F : Finset Plane) (hF : (F : Set Plane) ⊆ interior V) :
    PathConnectedSpace ↥(V \ (F : Set Plane)) ∧
    TauCeti.bettiNumber ℚ ↥(V \ (F : Set Plane)) 0 = 1 ∧
    TauCeti.bettiNumber ℚ ↥(V \ (F : Set Plane)) 1 = F.card ∧
    (∀ j ≥ 2, TauCeti.bettiNumber ℚ ↥(V \ (F : Set Plane)) j = 0) :=
  let h := bettiNumber_convex_sdiff_finset_aux hV hInt F hF
  ⟨h.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩

/-! ### Section 5: Case 2.3 (`threeHoleWorkspace`), Remark 2, and Rational Witness -/

/-- Under `ThreeHoleHypothesis`, `threeHoleWorkspace` is path connected. -/
theorem pathConnectedSpace_threeHoleWorkspace {A B C Z : Plane}
    {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    PathConnectedSpace ↥(threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) := by
  have : PathConnectedSpace ↥(maxDiscWorkspace A B C R_A R_B R_C \ {A, B, C}) :=
    pathConnectedSpace_convex_sdiff_finite (convex_maxDiscWorkspace A B C R_A R_B R_C)
      ⟨A, (threeHoleHypothesis_centers_mem_interior hH).1⟩ (by simp)
  exact pathConnectedSpace_of_homotopyEquiv (threeHoleWorkspaceHomotopyEquiv hH).symm

/-- Case 2.3 Betti numbers: under `ThreeHoleHypothesis`, `threeHoleWorkspace` has
$b_0 = 1$, $b_1 = 3$, and $b_j = 0$ for all $j \ge 2$ (repairing Remark 2's $b_2 = 3$ typo). -/
theorem bettiNumber_threeHoleWorkspace {A B C Z : Plane}
    {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C Z R_A R_B R_C r_A r_B r_C) :
    TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) 0 = 1 ∧
    TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) 1 = 3 ∧
    (∀ j ≥ 2, TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C) j = 0) := by
  classical
  have ⟨hAB, hBC, hCA⟩ := threeHoleHypothesis_distinct_centers hH
  have ⟨hA_int, hB_int, hC_int⟩ := threeHoleHypothesis_centers_mem_interior hH
  let F : Finset Plane := {A, B, C}
  have hF_set : (F : Set Plane) = {A, B, C} := by simp [F]
  have hbetti := bettiNumber_convex_sdiff_finset (convex_maxDiscWorkspace A B C R_A R_B R_C)
    ⟨A, hA_int⟩ F (by rw [hF_set]; rintro x (rfl | rfl | rfl) <;> assumption)
  have he : ContinuousMap.HomotopyEquiv
      ↥(threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C)
      ↥(maxDiscWorkspace A B C R_A R_B R_C \ (F : Set Plane)) :=
    (threeHoleWorkspaceHomotopyEquiv hH).trans
      ((Homeomorph.setCongr (congrArg (maxDiscWorkspace A B C R_A R_B R_C \ ·)
        hF_set.symm)).toHomotopyEquiv)
  exact ⟨(he.bettiNumber_eq ℚ 0).trans hbetti.2.1,
    (he.bettiNumber_eq ℚ 1).trans (hbetti.2.2.1.trans (by simp [F, hAB, hBC, hCA.symm])),
    fun j hj ↦ (he.bettiNumber_eq ℚ j).trans (hbetti.2.2.2 j hj)⟩

/-- Remark 2 (Case 2.3): under `ThreeHoleHypothesis` at `Z = centroid A B C`,
`threeHoleWorkspace` is path connected with $b_0 = 1$, $b_1 = 3$, $b_j = 0$ ($j \ge 2$), matching
the unique interior minimum `Z` ($\mu_0 = 1$) and three pairwise-distinct boundary saddles
`circleOppRayPoint P Z r_P` ($\mu_1 = 3$, Proposition 2; repairing Remark 2's $b_2 = 3$ and
$\mu_1 = 1, \mu_1 = 3$ typos). -/
theorem remark2_threeHoleWorkspace {A B C : Plane} {R_A R_B R_C r_A r_B r_C : ℝ}
    (hH : ThreeHoleHypothesis A B C (centroid A B C) R_A R_B R_C r_A r_B r_C) :
    let Z := centroid A B C; let W₂ := threeHoleWorkspace A B C R_A R_B R_C r_A r_B r_C
    let S_A := circleOppRayPoint A Z r_A; let S_B := circleOppRayPoint B Z r_B
    let S_C := circleOppRayPoint C Z r_C
    PathConnectedSpace ↥W₂ ∧
    TauCeti.bettiNumber ℚ ↥W₂ 0 = 1 ∧ TauCeti.bettiNumber ℚ ↥W₂ 1 = 3 ∧
    (∀ j ≥ 2, TauCeti.bettiNumber ℚ ↥W₂ j = 0) ∧
    (Z ∈ interior W₂ ∧ TauCeti.IsNondegenerateCriticalPoint (hookeEnergy A B C) Z ∧
      TauCeti.morseIndex (hookeEnergy A B C) Z = 0 ∧
      {x : ↥W₂ | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
        TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 0} =
        {(⟨Z, hH.center_mem_workspace⟩ : ↥W₂)} ∧
      Set.ncard {x : ↥W₂ | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
        TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 0} =
        TauCeti.bettiNumber ℚ ↥W₂ 0) ∧
    (S_A ∈ boundaryCircle A r_A ∩ W₂ ∧ S_B ∈ boundaryCircle B r_B ∩ W₂ ∧
      S_C ∈ boundaryCircle C r_C ∩ W₂ ∧
      S_A ≠ S_B ∧ S_B ≠ S_C ∧ S_C ≠ S_A ∧ S_A ≠ Z ∧ S_B ≠ Z ∧ S_C ≠ Z ∧
      ({S_A, S_B, S_C} : Set Plane).ncard = TauCeti.bettiNumber ℚ ↥W₂ 1 ∧
      (∀ (P : Plane) (r_P : ℝ),
        (P = A ∧ r_P = r_A) ∨ (P = B ∧ r_P = r_B) ∨ (P = C ∧ r_P = r_C) →
        let S := circleOppRayPoint P Z r_P; let u := (dist Z P)⁻¹ • (Z - P)
        (∀ Y ∈ boundaryCircle P r_P,
          (∀ v : Plane, ⟪Y - P, v⟫ = 0 → fderiv ℝ (hookeEnergy A B C) Y v = 0) ↔
            Y = circleRayPoint P Z r_P ∨ Y = S) ∧
        deriv (deriv (fun t ↦ hookeEnergy A B C (circleParam P u r_P t))) Real.pi < 0 ∧
        0 < fderiv ℝ (hookeEnergy A B C) S (-u) ∧
        (∀ c : ℝ,
          hookeEnergy A B C (circleParam P u r_P (3 * Real.pi / 4)) ≤ c →
          c < hookeEnergy A B C S →
          ¬ _root_.IsPreconnected
            {x : Plane | x ∈ W₂ ∧ ⟪x - P, u⟫ < 0 ∧ hookeEnergy A B C x ≤ c}))) ∧
    (∀ j ≥ 2,
      Set.ncard {x : ↥W₂ | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
        TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = j} =
        TauCeti.bettiNumber ℚ ↥W₂ j) := by
  intro Z W₂ S_A S_B S_C
  have hbetti := bettiNumber_threeHoleWorkspace hH
  have hprop2 := prop2_threeHoleWorkspace hH
  have hA := (hprop2.2.2.2 A r_A (Or.inl ⟨rfl, rfl⟩)).1
  have hB := (hprop2.2.2.2 B r_B (Or.inr (Or.inl ⟨rfl, rfl⟩))).1
  have hC := (hprop2.2.2.2 C r_C (Or.inr (Or.inr ⟨rfl, rfl⟩))).1
  have hsep : ∀ {P Q S₁ S₂ : Plane} {r₁ r₂ : ℝ}, S₁ ∈ boundaryCircle P r₁ →
      S₂ ∈ boundaryCircle Q r₂ → r₁ + r₂ < dist P Q → S₁ ≠ S₂ :=
    fun {P Q S₁ S₂ r₁ r₂} hs1 hs2 hlt heq ↦ by
      rw [mem_boundaryCircle_iff] at hs1 hs2; rw [heq] at hs1
      linarith [dist_triangle P S₂ Q, dist_comm P S₂]
  have hneZ : ∀ {P S : Plane} {r : ℝ}, S ∈ boundaryCircle P r → r < dist Z P → S ≠ Z :=
    fun hs hlt heq ↦ by rw [mem_boundaryCircle_iff, heq] at hs; linarith
  have hS_AB : S_A ≠ S_B := hsep hA.1 hB.1 hH.holes_disjoint_AB
  have hS_BC : S_B ≠ S_C := hsep hB.1 hC.1 hH.holes_disjoint_BC
  have hS_CA : S_C ≠ S_A := hsep hC.1 hA.1 hH.holes_disjoint_CA
  have hcard_S : ({S_A, S_B, S_C} : Set Plane).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem (by simp [hS_AB, hS_CA.symm]),
      Set.ncard_insert_of_notMem (by simp [hS_BC]), Set.ncard_singleton]
  have hset0 := hooke_crit_set_eq_zero (A := A) (B := B) (C := C) hH.center_mem_workspace
  refine ⟨pathConnectedSpace_threeHoleWorkspace hH, hbetti.1, hbetti.2.1, hbetti.2.2,
    ⟨hH.center_mem_interior_workspace, hookeEnergy_isNondegenerateCriticalPoint_centroid A B C,
      hookeEnergy_morseIndex_centroid A B C, hset0,
      by rw [hset0, Set.ncard_singleton, hbetti.1]⟩,
    ⟨hA, hB, hC, hS_AB, hS_BC, hS_CA, hneZ hA.1 hH.rA_lt_dist_ZA,
      hneZ hB.1 hH.rB_lt_dist_ZB, hneZ hC.1 hH.rC_lt_dist_ZC,
      hcard_S.trans hbetti.2.1.symm, fun P r_P hP ↦ ?_⟩, fun j hj ↦ ?_⟩
  · have hp := hprop2.2.2.2 P r_P hP
    have ⟨hr_pos, hZP⟩ : 0 < r_P ∧ Z ≠ P := by
      rcases hP with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      · exact ⟨hH.rA_pos, dist_pos.mp (hH.rA_pos.trans hH.rA_lt_dist_ZA)⟩
      · exact ⟨hH.rB_pos, dist_pos.mp (hH.rB_pos.trans hH.rB_lt_dist_ZB)⟩
      · exact ⟨hH.rC_pos, dist_pos.mp (hH.rC_pos.trans hH.rC_lt_dist_ZC)⟩
    exact ⟨fun Y hY ↦ hookeEnergy_circle_critical_iff A B C P Y hr_pos hZP hY,
      hp.2.1, hp.2.2.1, hp.2.2.2.1⟩
  · rw [hooke_crit_set_eq_empty W₂ (by omega), Set.ncard_empty, hbetti.2.2 j hj]

/-- Non-vacuity witness for Case 2.2: `maxDiscWorkspace witnessA witnessB witnessC 10 10 10`
has $b_0 = 1$ and $b_j = 0$ ($j \ge 1$). -/
theorem witness_bettiNumber_maxDiscWorkspace :
    TauCeti.bettiNumber ℚ ↥(maxDiscWorkspace witnessA witnessB witnessC 10 10 10) 0 = 1 ∧
    ∀ j ≥ 1, TauCeti.bettiNumber ℚ ↥(maxDiscWorkspace witnessA witnessB witnessC 10 10 10) j = 0 :=
  bettiNumber_maxDiscWorkspace (threeHoleWorkspace_subset_diff witness_threeHoleHypothesis
    witness_threeHoleHypothesis.center_mem_workspace).1

/-- Non-vacuity witness for Case 2.3 Betti numbers:
`threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1` has
$b_0 = 1$, $b_1 = 3$, and $b_j = 0$ ($j \ge 2$). -/
theorem witness_bettiNumber_threeHoleWorkspace :
    TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1) 0 = 1 ∧
    TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1) 1 = 3 ∧
    ∀ j ≥ 2,
      TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1) j = 0 :=
  bettiNumber_threeHoleWorkspace witness_threeHoleHypothesis

/-- Non-vacuity witness for Remark 2 Case 2.3: instantiates `remark2_threeHoleWorkspace` on
`witness_threeHoleHypothesis`. -/
theorem witness_remark2_threeHoleWorkspace :
    PathConnectedSpace ↥(threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1) ∧
    TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1) 0 = 1 ∧
    TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1) 1 = 3 ∧
    (∀ j ≥ 2,
      TauCeti.bettiNumber ℚ ↥(threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1) j =
        0) :=
  let h := remark2_threeHoleWorkspace witness_threeHoleHypothesis
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩

end Papers.arxiv_2301_09314
