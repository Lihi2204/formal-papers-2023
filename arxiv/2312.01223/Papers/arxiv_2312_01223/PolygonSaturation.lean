module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gábor Damásdi, Zichao Dong, Manfred
   Scheucher, Ji Zeng, "Saturation results around the Erdős–Szekeres problem", arXiv:2312.01223,
   https://arxiv.org/abs/2312.01223, DOI: https://doi.org/10.1016/j.ejc.2025.104236. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_01223.PolygonDisk
public import Papers.arxiv_2312_01223.PolygonTubes
public import Papers.arxiv_2312_01223.PolygonOuter
public import Papers.arxiv_2312_01223.CupCapUpperBounds
public import Papers.arxiv_2312_01223.HypergraphSaturation

/-!
# Convex Polygon Saturation (`thm:gconstruction`, `thm:sat_g`) and Final Remarks

Formalizes Sections 1.3, 5, and 6 of Damásdi, Dong, Scheucher,
and Zeng, *Saturation results around the Erdős–Szekeres problem* (`arXiv:2312.01223`,
`main.tex`), all under standard Lean axioms.

## Main declarations

- **Convex polygon Ramsey & saturation numbers (`main.tex:120-137`)**:
  `Papers.arxiv_2312_01223.ramGon`,
  `Papers.arxiv_2312_01223.IsGonSaturated`,
  `Papers.arxiv_2312_01223.satGon`,
  `Papers.arxiv_2312_01223.satGon_le_ramGon`,
  `Papers.arxiv_2312_01223.sub_one_le_satGon`.
- **Main polygon saturation theorems**:
  `Papers.arxiv_2312_01223.exists_isGonSaturated_card_eq_sum`,
  `Papers.arxiv_2312_01223.es1961_isGonSaturated` (saturation of the 1961 construction),
  `Papers.arxiv_2312_01223.satGon_le_seven_eighths_pow`,
  `Papers.arxiv_2312_01223.satGon_le_seven_eighths_ramGon`,
  `Papers.arxiv_2312_01223.satGon_lt_ramGon`.
- **Section 6 open problems (`main.tex:1138-1152`)**:
  `Papers.arxiv_2312_01223.IsTransThreeColoring`,
  `Papers.arxiv_2312_01223.IsTransThreePathSaturated`,
  `Papers.arxiv_2312_01223.sInf_isTransThreePathSaturated_comm`,
  `Papers.arxiv_2312_01223.TransThreePathSaturationProblem`,
  `Papers.arxiv_2312_01223.transThreePathSaturation_two_left`,
  `Papers.arxiv_2312_01223.transThreePathSaturation_two_right`,
  `Papers.arxiv_2312_01223.transThreePathSaturation_three_left`,
  `Papers.arxiv_2312_01223.HasNHole`,
  `Papers.arxiv_2312_01223.IsHoleFree`,
  `Papers.arxiv_2312_01223.IsHoleSaturated`,
  `Papers.arxiv_2312_01223.satHole`,
  `Papers.arxiv_2312_01223.HoleSaturationFiniteProblem`.
-/

public section

namespace Papers.arxiv_2312_01223

open EuclideanGeometry Set
open scoped Affine EuclideanSpace

/-! ### 1. Convex Polygon Ramsey and Saturation Definitions (`main.tex:120-137`) -/

section PolygonDefs

/-- The Erdős–Szekeres convex polygon Ramsey number $\mathrm{ram}_{\mathsf{g}}(n)$
(`main.tex:120`), defined on `EuclideanGeometry.planarPolygonRamsey`. -/
noncomputable def ramGon (n : ℕ) : ℕ :=
  planarPolygonRamsey n

theorem ramGon_def (n : ℕ) : ramGon n = planarPolygonRamsey n := by rfl

theorem ramGon_le_ramCupCap {n : ℕ} (hn : 2 ≤ n) : ramGon n ≤ ramCupCap n n := by
  rw [ramGon_def, ramCupCap_def]
  exact planarPolygonRamsey_le_planarCupCapRamsey hn

theorem pow_sub_two_le_ramGon {n : ℕ} (hn : 2 ≤ n) : 2 ^ (n - 2) ≤ ramGon n :=
  pow_sub_two_le_planarPolygonRamsey hn

@[simp] theorem ramGon_zero : ramGon 0 = 0 := planarPolygonRamsey_zero
@[simp] theorem ramGon_one : ramGon 1 = 0 := planarPolygonRamsey_one
@[simp] theorem ramGon_two : ramGon 2 = 1 := planarPolygonRamsey_two
@[simp] theorem ramGon_three : ramGon 3 = 2 := planarPolygonRamsey_three
@[simp] theorem ramGon_four : ramGon 4 = 4 := planarPolygonRamsey_four

/-- A finite planar point set `P` is **$n$-gon-saturated** (`main.tex:130`) if `P` is in affine
general position, $n$-gon-free, and for every new point `q ∉ P` such that `insert q P` is in
affine general position, `q` lies in a convex $n$-gon inside `insert q P` (equivalently
`HasConvexNGon (insert q P) n`). -/
def IsGonSaturated (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n ∧
    ∀ q : EuclideanSpace ℝ (Fin 2), q ∉ P →
      EuclideanSpace.InAffineGeneralPosition (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) →
      HasConvexNGon (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) n

theorem isGonSaturated_def (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) :
    IsGonSaturated n P =
      (EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n ∧
        ∀ q : EuclideanSpace ℝ (Fin 2), q ∉ P →
          EuclideanSpace.InAffineGeneralPosition (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) →
          HasConvexNGon (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) n) := by
  rfl

@[grind =]
theorem isGonSaturated_iff {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))} :
    IsGonSaturated n P ↔
      EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n ∧
        ∀ q : EuclideanSpace ℝ (Fin 2), q ∉ P →
          EuclideanSpace.InAffineGeneralPosition (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) →
          HasConvexNGon (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) n := by
  rfl

theorem IsGonSaturated.inAffineGeneralPosition {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGonSaturated n P) :
    EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) :=
  h.1

theorem IsGonSaturated.isPolygonFree {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGonSaturated n P) : IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n :=
  h.2.1

theorem IsGonSaturated.hasConvexNGon_insert {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGonSaturated n P) {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ P)
    (hqgen : EuclideanSpace.InAffineGeneralPosition
      (insert q (P : Set (EuclideanSpace ℝ (Fin 2))))) :
    HasConvexNGon (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) n :=
  h.2.2 q hqP hqgen

theorem IsGonSaturated.isGoodPoint_insert {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGonSaturated n P) {q : EuclideanSpace ℝ (Fin 2)} (hqP : q ∉ P)
    (hqgen : EuclideanSpace.InAffineGeneralPosition
      (insert q (P : Set (EuclideanSpace ℝ (Fin 2))))) :
    IsGoodPoint P n q := by
  obtain ⟨G, hGsub, hGcard, hGconv⟩ := hasConvexNGon_iff.mp (h.hasConvexNGon_insert hqP hqgen)
  have hqG : q ∈ G := by
    by_contra hnot
    have hG_P : (G : Set (EuclideanSpace ℝ (Fin 2))) ⊆ (P : Set _) := fun z hz ↦
      (Set.mem_insert_iff.mp (hGsub hz)).resolve_left fun hzq ↦ hnot (hzq ▸ hz)
    exact (isPolygonFree_iff.mp h.isPolygonFree)
      (hasConvexNGon_iff.mpr ⟨G, hG_P, hGcard, hGconv⟩)
  exact isGoodPoint_iff.mpr ⟨G, hqG, hGsub, hGcard, hGconv⟩

/-- Every `n`-gon-free planar set in general position of maximum cardinality `ramGon n` (`1 ≤ n`)
is `n`-gon-saturated. -/
theorem isGonSaturated_of_card_eq_ramGon {n : ℕ} (hn : 1 ≤ n)
    {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hgen : EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))))
    (hfree : IsPolygonFree (P : Set (EuclideanSpace ℝ (Fin 2))) n) (hcard : P.card = ramGon n) :
    IsGonSaturated n P := by
  classical
  rcases eq_or_lt_of_le hn with rfl | hn2
  · refine ⟨hgen, hfree, fun q _ _ ↦ ?_⟩
    exact hasConvexNGon_one_iff.mpr ⟨q, Set.mem_insert _ _⟩
  · refine ⟨hgen, hfree, fun q hqP hqgen ↦ ?_⟩
    by_contra hnot
    have hmem : (insert q P).card ∈
        {m : ℕ | ∃ Q : Finset (EuclideanSpace ℝ (Fin 2)),
          Q.card = m ∧
            EuclideanSpace.InAffineGeneralPosition (Q : Set (EuclideanSpace ℝ (Fin 2))) ∧
            IsPolygonFree (Q : Set (EuclideanSpace ℝ (Fin 2))) n} :=
      ⟨insert q P, rfl, by rw [Finset.coe_insert]; exact hqgen, by
        rw [isPolygonFree_iff, Finset.coe_insert]; exact hnot⟩
    have hle : (insert q P).card ≤ ramGon n := by
      rw [ramGon_def, planarPolygonRamsey_def]
      exact le_csSup (planarPolygonRamsey_set_bddAbove hn2) hmem
    rw [Finset.card_insert_of_notMem hqP, hcard] at hle
    omega

/-- Existence of an `n`-gon-saturated set of cardinality `ramGon n` for every `1 ≤ n`. -/
theorem exists_isGonSaturated_card_eq_ramGon {n : ℕ} (hn : 1 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = ramGon n ∧ IsGonSaturated n P := by
  obtain ⟨P, hcard, hgen, hfree⟩ := exists_isPolygonFree_card_eq_planarPolygonRamsey hn
  exact ⟨P, hcard, isGonSaturated_of_card_eq_ramGon hn hgen hfree hcard⟩

/-- Nonemptiness of the set of cardinalities of `n`-gon-saturated sets (`1 ≤ n`). -/
theorem nonempty_setOf_isGonSaturated {n : ℕ} (hn : 1 ≤ n) :
    {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = m ∧ IsGonSaturated n P}.Nonempty :=
  let ⟨P, hcard, hsat⟩ := exists_isGonSaturated_card_eq_ramGon hn
  ⟨P.card, P, hcard ▸ rfl, hsat⟩

/-- The Erdős–Szekeres convex polygon saturation number $\mathrm{sat}_{\mathsf{g}}(n)$
(`main.tex:130`), defined as the minimum cardinality of an `n`-gon-saturated finite planar point
set (totalized to `0` at `n = 0`). -/
noncomputable def satGon (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = m ∧ IsGonSaturated n P}

theorem satGon_def (n : ℕ) :
    satGon n = sInf {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = m ∧ IsGonSaturated n P} := by
  rfl

theorem IsGonSaturated.satGon_le_card {n : ℕ} {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (h : IsGonSaturated n P) : satGon n ≤ P.card :=
  Nat.sInf_le ⟨P, rfl, h⟩

/-- For every `n ≥ 1`, $\mathrm{sat}_{\mathsf{g}}(n) \le \mathrm{ram}_{\mathsf{g}}(n)$. -/
theorem satGon_le_ramGon {n : ℕ} (hn : 1 ≤ n) : satGon n ≤ ramGon n := by
  obtain ⟨P, hcard, hsat⟩ := exists_isGonSaturated_card_eq_ramGon hn
  exact hcard ▸ hsat.satGon_le_card

end PolygonDefs

/-! ### 2. Construction Proposition (`\label{thm:gconstruction}`, `main.tex:648-650, 1122-1131`) -/

section GonConstructionThm

private lemma card_eq_two_of_isCupCapSaturated_three_three
    {P : Finset (EuclideanSpace ℝ (Fin 2))} (h : IsCupCapSaturated 3 3 P) : P.card = 2 := by
  have hge : 2 ≤ P.card := by
    have hsat := satCupCap_three_left (l := 3) (by omega)
    have hle := h.satCupCap_le_card
    omega
  have hle : P.card ≤ 2 := by
    by_contra! hgt
    have hge3 : (3 + 3 - 4).choose (3 - 2) + 1 ≤ P.card := by
      have h2 : (3 + 3 - 4).choose (3 - 2) + 1 = 3 := by decide
      omega
    rcases hasCup_or_hasCap_of_card_ge 6 3 3 (by omega) (by omega) rfl P h.isPlanarGeneric
        hge3 with hcup | hcap
    exacts [h.isCupCapFree.1 hcup, h.isCupCapFree.2 hcap]
  omega

private noncomputable def nonConvexFourSet : Finset (EuclideanSpace ℝ (Fin 2)) :=
  {planarPoint 0 0, planarPoint 3 0, planarPoint 0 3, planarPoint 1 1}

private lemma card_nonConvexFourSet : nonConvexFourSet.card = 4 := by
  classical
  have h01 : planarPoint 0 0 ≠ planarPoint 3 0 := fun h ↦ by
    have := congrArg (· 0) h; norm_num at this
  have h02 : planarPoint 0 0 ≠ planarPoint 0 3 := fun h ↦ by
    have := congrArg (· 1) h; norm_num at this
  have h03 : planarPoint 0 0 ≠ planarPoint 1 1 := fun h ↦ by
    have := congrArg (· 0) h; norm_num at this
  have h12 : planarPoint 3 0 ≠ planarPoint 0 3 := fun h ↦ by
    have := congrArg (· 0) h; norm_num at this
  have h13 : planarPoint 3 0 ≠ planarPoint 1 1 := fun h ↦ by
    have := congrArg (· 0) h; norm_num at this
  have h23 : planarPoint 0 3 ≠ planarPoint 1 1 := fun h ↦ by
    have := congrArg (· 0) h; norm_num at this
  dsimp [nonConvexFourSet]
  rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03]),
    Finset.card_insert_of_notMem (by simp [h12, h13]),
    Finset.card_insert_of_notMem (by simp [h23]), Finset.card_singleton]

private lemma inAffineGeneralPosition_nonConvexFourSet :
    EuclideanSpace.InAffineGeneralPosition (nonConvexFourSet : Set (EuclideanSpace ℝ (Fin 2))) := by
  rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
  have habc : stdPlaneOrientation.areaForm
      (planarPoint 3 0 - planarPoint 0 0) (planarPoint 0 3 - planarPoint 0 0) ≠ 0 := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      planarPoint_apply_zero, planarPoint_apply_one]; norm_num
  have habd : stdPlaneOrientation.areaForm
      (planarPoint 3 0 - planarPoint 0 0) (planarPoint 1 1 - planarPoint 0 0) ≠ 0 := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      planarPoint_apply_zero, planarPoint_apply_one]; norm_num
  have hacd : stdPlaneOrientation.areaForm
      (planarPoint 0 3 - planarPoint 0 0) (planarPoint 1 1 - planarPoint 0 0) ≠ 0 := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      planarPoint_apply_zero, planarPoint_apply_one]; norm_num
  have hbcd : stdPlaneOrientation.areaForm
      (planarPoint 0 3 - planarPoint 3 0) (planarPoint 1 1 - planarPoint 3 0) ≠ 0 := by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply,
      planarPoint_apply_zero, planarPoint_apply_one]; norm_num
  have hswap : ∀ u v : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm u v ≠ 0 → stdPlaneOrientation.areaForm v u ≠ 0 := by
    intro u v huv; rwa [stdPlaneOrientation.areaForm_swap, neg_ne_zero]
  have hcyc : ∀ x y z : EuclideanSpace ℝ (Fin 2),
      stdPlaneOrientation.areaForm (y - x) (z - x) =
        stdPlaneOrientation.areaForm (z - y) (x - y) := fun x y z ↦ by
    simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
  intro p hp q hq r hr hpq hpr hqr
  simp only [nonConvexFourSet, Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at hp hq hr
  rcases hp with rfl | rfl | rfl | rfl <;>
    rcases hq with rfl | rfl | rfl | rfl <;>
    rcases hr with rfl | rfl | rfl | rfl
  all_goals first
    | exact absurd rfl hpq | exact absurd rfl hpr | exact absurd rfl hqr
    | exact habc | exact habd | exact hacd | exact hbcd
    | exact hswap _ _ habc | exact hswap _ _ habd | exact hswap _ _ hacd
    | exact hswap _ _ hbcd
    | (rw [hcyc]; exact habc) | (rw [hcyc]; exact habd) | (rw [hcyc]; exact hacd)
    | (rw [hcyc]; exact hbcd) | (rw [hcyc]; exact hswap _ _ habc)
    | (rw [hcyc]; exact hswap _ _ habd) | (rw [hcyc]; exact hswap _ _ hacd)
    | (rw [hcyc]; exact hswap _ _ hbcd)
    | (rw [hcyc, hcyc]; exact habc) | (rw [hcyc, hcyc]; exact habd)
    | (rw [hcyc, hcyc]; exact hacd) | (rw [hcyc, hcyc]; exact hbcd)
    | (rw [hcyc, hcyc]; exact hswap _ _ habc) | (rw [hcyc, hcyc]; exact hswap _ _ habd)
    | (rw [hcyc, hcyc]; exact hswap _ _ hacd) | (rw [hcyc, hcyc]; exact hswap _ _ hbcd)

private lemma isGonSaturated_nonConvexFourSet : IsGonSaturated 4 nonConvexFourSet := by
  classical
  refine ⟨inAffineGeneralPosition_nonConvexFourSet, ?_, fun q hqP hqgen ↦ ?_⟩
  · rw [isPolygonFree_iff, hasConvexNGon_iff]
    rintro ⟨G, hGsub, hGcard, hGconv⟩
    have hGeq : G = nonConvexFourSet := Finset.eq_of_subset_of_card_le
      (Finset.coe_subset.mp hGsub) (by rw [hGcard, card_nonConvexFourSet])
    rw [hGeq] at hGconv
    let a := planarPoint 0 0
    let b := planarPoint 3 0
    let c := planarPoint 0 3
    let d := planarPoint 1 1
    have hD : 0 < stdPlaneOrientation.areaForm (b - a) (c - a) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, a, b, c,
        planarPoint_apply_zero, planarPoint_apply_one]; norm_num
    have h1 : 0 < stdPlaneOrientation.areaForm (c - b) (d - b) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, b, c, d,
        planarPoint_apply_zero, planarPoint_apply_one]; norm_num
    have h2 : 0 < stdPlaneOrientation.areaForm (a - c) (d - c) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, a, c, d,
        planarPoint_apply_zero, planarPoint_apply_one]; norm_num
    have h3 : 0 < stdPlaneOrientation.areaForm (b - a) (d - a) := by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply, a, b, d,
        planarPoint_apply_zero, planarPoint_apply_one]; norm_num
    have hind : AffineIndependent ℝ ![a, b, c] :=
      (stdPlaneOrientation.areaForm_ne_zero_iff_affineIndependent a b c).mp hD.ne'
    have hint : d ∈ interior (convexHull ℝ ({a, b, c} : Set (EuclideanSpace ℝ (Fin 2)))) :=
      (mem_interior_convexHull_triple_iff_areaForm hind).mpr (Or.inl ⟨hD, h1, h2, h3⟩)
    have hnot := (not_isInPlanarConvexPosition_iff_exists_mem_interior_convexHull_triple
      inAffineGeneralPosition_nonConvexFourSet).mpr
    exact absurd hGconv (hnot
      ⟨d, by simp [nonConvexFourSet, d], a, by simp [nonConvexFourSet, a],
        b, by simp [nonConvexFourSet, b], c, by simp [nonConvexFourSet, c],
        fun h ↦ by have := congrArg (· 0) h; norm_num [d, a] at this,
        fun h ↦ by have := congrArg (· 0) h; norm_num [d, b] at this,
        fun h ↦ by have := congrArg (· 0) h; norm_num [d, c] at this,
        fun h ↦ by have := congrArg (· 0) h; norm_num [a, b] at this,
        fun h ↦ by have := congrArg (· 1) h; norm_num [a, c] at this,
        fun h ↦ by have := congrArg (· 0) h; norm_num [b, c] at this, hint⟩)
  · rw [← Finset.coe_insert]
    refine hasConvexNGon_four_of_five_le (P := insert q nonConvexFourSet)
      (by rw [Finset.coe_insert]; exact hqgen) ?_
    rw [Finset.card_insert_of_notMem hqP, card_nonConvexFourSet]

/-- **Construction Proposition (`\label{thm:gconstruction}`, `main.tex:648-650, 658, 1122-1131`)**:
for any integer `3 ≤ n`, given very generic `(i.1 + 2, n - i.1)`-cup-cap-saturated finite point
sets `P₀ i` for `i : Fin (n - 1)`, there exists an `n`-gon-saturated finite planar point set `P`
of cardinality `∑ i : Fin (n - 1), (P₀ i).card`. -/
theorem exists_isGonSaturated_card_eq_sum {n : ℕ} (hn : 3 ≤ n)
    {P₀ : Fin (n - 1) → Finset (EuclideanSpace ℝ (Fin 2))}
    (hvery : ∀ i : Fin (n - 1), IsVeryGeneric (P₀ i : Set (EuclideanSpace ℝ (Fin 2))))
    (hsat : ∀ i : Fin (n - 1), IsCupCapSaturated (i.1 + 2) (n - i.1) (P₀ i)) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
      P.card = ∑ i : Fin (n - 1), (P₀ i).card ∧ IsGonSaturated n P := by
  classical
  by_cases hn3 : n = 3
  · subst hn3
    have hc0 := card_eq_one_of_isCupCapSaturated_two_left (l := 3) (by omega) (hsat 0)
    have hc1 := card_eq_one_of_isCupCapSaturated_two_right (k := 3) (by omega) (hsat 1)
    have hsum : ∑ i : Fin 2, (P₀ i).card = 2 := by
      rw [Fin.sum_univ_two, hc0, hc1]
    obtain ⟨P, hPcard, hPsat⟩ := exists_isGonSaturated_card_eq_ramGon (n := 3) (by omega)
    rw [ramGon_three] at hPcard
    exact ⟨P, hPcard.trans hsum.symm, hPsat⟩
  · by_cases hn4 : n = 4
    · subst hn4
      have hc0 := card_eq_one_of_isCupCapSaturated_two_left (l := 4) (by omega) (hsat 0)
      have hc1 := card_eq_two_of_isCupCapSaturated_three_three (hsat 1)
      have hc2 := card_eq_one_of_isCupCapSaturated_two_right (k := 4) (by omega) (hsat 2)
      have hsum : ∑ i : Fin 3, (P₀ i).card = 4 := by
        rw [Fin.sum_univ_three, hc0, hc1, hc2]
      exact ⟨nonConvexFourSet, card_nonConvexFourSet.trans hsum.symm,
        isGonSaturated_nonConvexFourSet⟩
    · have hn5 : 5 ≤ n := by omega
      obtain ⟨cfg, _, hcards⟩ := exists_gonConfig hn5 hvery hsat one_pos
      refine ⟨cfg.blocksUnion, ?_, ?_⟩
      · rw [cfg.card_blocksUnion]; exact Finset.sum_congr rfl fun i _ ↦ hcards i
      · refine ⟨cfg.isPlanarGeneric_blocksUnion.inAffineGeneralPosition,
          cfg.isPolygonFree_blocksUnion, fun q hqP hqgen ↦ ?_⟩
        obtain ⟨q', hq'P, hq'gen, _, _, hconv_iff⟩ :=
          exists_perturbation_isPlanarGeneric_insert cfg.isPlanarGeneric_blocksUnion hqP hqgen
        rw [← hconv_iff n]
        have hq'gen' : IsGenericWithRespectTo (cfg.blocksUnion : Set _) q' :=
          isGenericWithRespectTo_iff.mpr hq'gen
        by_cases hD : q' ∈ gonDisksUnion cfg
        · obtain ⟨i, hi1, hi3, hqi⟩ := (mem_gonDisksUnion_iff cfg).mp hD
          exact (prop_disk_good cfg i hi1 hi3 hq'P hqi hq'gen').hasConvexNGon
        · by_cases hT : q' ∈ gonTubesUnion cfg
          · exact (prop_tube_good cfg hq'P hT hq'gen').hasConvexNGon
          · have hO : q' ∈ gonOuter cfg := (mem_gonOuter_iff cfg).mpr ⟨hD, hT⟩
            exact (prop_outer_good cfg hq'P hO hq'gen').hasConvexNGon

end GonConstructionThm

/-! ### 3. Saturation of the 1961 Construction and Main Theorem -/

section MainPolygonBounds

/-- **Saturation of the original 1961 Erdős–Szekeres construction (`main.tex:136, 658`)**:
for every `2 ≤ n`, there exists an `n`-gon-saturated finite planar point set of cardinality
$2^{n-2}$. -/
theorem es1961_isGonSaturated {n : ℕ} (hn : 2 ≤ n) :
    ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = 2 ^ (n - 2) ∧ IsGonSaturated n P := by
  rcases eq_or_lt_of_le hn with rfl | hn3
  · obtain ⟨P, hcard, hsat⟩ := exists_isGonSaturated_card_eq_ramGon (n := 2) (by omega)
    rw [ramGon_two] at hcard
    exact ⟨P, by simpa using hcard, hsat⟩
  · have hstep : ∀ i : Fin (n - 1),
        ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
          P.card = ramCupCap (i.1 + 2) (n - i.1) ∧
          IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
          IsCupCapSaturated (i.1 + 2) (n - i.1) P := fun i ↦
      exists_isVeryGeneric_isCupCapSaturated_card_eq_ramCupCap
        (by omega : 1 ≤ i.1 + 2) (by have := i.2; omega : 1 ≤ n - i.1)
    choose P₀ hcard₀ hvery₀ hsat₀ using hstep
    obtain ⟨P, hPcard, hPsat⟩ := exists_isGonSaturated_card_eq_sum hn3 hvery₀ hsat₀
    refine ⟨P, ?_, hPsat⟩
    rw [hPcard]
    have hch : ∀ i : Fin (n - 1), (P₀ i).card = (n - 2).choose i.1 := fun i ↦ by
      rw [hcard₀ i, ramCupCap_eq (by omega) (by have := i.2; omega)]
      congr 1; omega
    calc ∑ i : Fin (n - 1), (P₀ i).card
        = ∑ i : Fin (n - 1), (n - 2).choose i.1 := Finset.sum_congr rfl fun i _ ↦ hch i
      _ = ∑ k ∈ Finset.range (n - 1), (n - 2).choose k := Fin.sum_univ_eq_sum_range _ (n - 1)
      _ = 2 ^ (n - 2) := by
        rw [show n - 1 = (n - 2) + 1 by omega]
        exact Nat.sum_range_choose (n - 2)

private lemma two_mul_choose_le_choose_add_four' (m j : ℕ) :
    2 * m.choose j ≤ (m + 4).choose (j + 2) := by
  have h1 : m.choose j ≤ (m + 2).choose (j + 1) := by
    have h0 := Nat.choose_succ_succ m j
    have hle := Nat.choose_le_choose (j + 1) (by omega : m + 1 ≤ m + 2)
    simp only [Nat.succ_eq_add_one] at h0
    omega
  have h2 : (m + 4).choose (j + 2) =
      (m + 2).choose j + 2 * (m + 2).choose (j + 1) + (m + 2).choose (j + 2) := by
    have hc1 := Nat.choose_succ_succ (m + 3) (j + 1)
    have hc2 := Nat.choose_succ_succ (m + 2) j
    have hc3 := Nat.choose_succ_succ (m + 2) (j + 1)
    simp only [Nat.succ_eq_add_one] at hc1 hc2 hc3
    rw [show m + 3 + 1 = m + 4 by omega] at hc1
    rw [show m + 2 + 1 = m + 3 by omega] at hc2 hc3
    rw [show j + 1 + 1 = j + 2 by omega] at hc1 hc3
    omega
  omega

/-- **Integer upper bound of Theorem `\label{thm:sat_g}` (`main.tex:132-134, 652-656`)**:
for every `7 ≤ n`, $\mathrm{sat}_{\mathsf{g}}(n) \le 2^{n-2} - 2^{n-5} = 7 \cdot 2^{n-5}$. -/
theorem satGon_le_seven_mul_pow {n : ℕ} (hn : 7 ≤ n) :
    satGon n ≤ 7 * 2 ^ (n - 5) := by
  classical
  have hstep : ∀ i : Fin (n - 1),
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card ≤ (n - 2).choose i.1 -
          (if 2 ≤ i.1 ∧ i.1 ≤ n - 4 then 2 * (n - 6).choose (i.1 - 2) else 0) ∧
        IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapSaturated (i.1 + 2) (n - i.1) P := fun i ↦ by
    by_cases hmid : 2 ≤ i.1 ∧ i.1 ≤ n - 4
    · obtain ⟨P, hcard, hvery, hsat⟩ :=
        exists_isVeryGeneric_isCupCapSaturated_le_binom_sub (n + 2) (i.1 + 2) (n - i.1)
          (by omega) (by omega) (by omega) (by have := i.2; omega)
      refine ⟨P, ?_, hvery, hsat⟩
      split_ifs
      have heq1 : (i.1 + 2 + (n - i.1) - 4).choose (i.1 + 2 - 2) = (n - 2).choose i.1 := by
        congr 1; omega
      have heq2 : (i.1 + 2 + (n - i.1) - 8).choose (i.1 + 2 - 4) = (n - 6).choose (i.1 - 2) := by
        congr 1; omega
      rwa [heq1, heq2] at hcard
    · obtain ⟨P, hcard, hvery, hsat⟩ :=
        exists_isVeryGeneric_isCupCapSaturated_small (k := i.1 + 2) (l := n - i.1)
          (by omega) (by have := i.2; omega) (by have := i.2; omega)
      refine ⟨P, ?_, hvery, hsat⟩
      split_ifs
      rw [Nat.sub_zero, hcard,
        satCupCap_eq_ramCupCap_small (by omega)
          (by have := i.2; omega) (by have := i.2; omega),
        ramCupCap_eq (by omega) (by have := i.2; omega)]
      exact le_of_eq (by congr 1; omega)
  choose P₀ hcard₀ hvery₀ hsat₀ using hstep
  obtain ⟨P, hPcard, hPsat⟩ := exists_isGonSaturated_card_eq_sum (by omega : 3 ≤ n) hvery₀ hsat₀
  refine hPsat.satGon_le_card.trans (hPcard ▸ ?_)
  let f : Fin (n - 1) → ℕ := fun i ↦ (n - 2).choose i.1
  let g : Fin (n - 1) → ℕ := fun i ↦
    if 2 ≤ i.1 ∧ i.1 ≤ n - 4 then 2 * (n - 6).choose (i.1 - 2) else 0
  have hgf : ∀ i : Fin (n - 1), g i ≤ f i := fun i ↦ by
    dsimp [f, g]; split_ifs with hmid
    · rw [show n - 2 = (n - 6) + 4 by omega, show i.1 = (i.1 - 2) + 2 by omega]
      exact two_mul_choose_le_choose_add_four' (n - 6) (i.1 - 2)
    · exact Nat.zero_le _
  have hsum_P : ∑ i : Fin (n - 1), (P₀ i).card ≤ ∑ i : Fin (n - 1), (f i - g i) :=
    Finset.sum_le_sum fun i _ ↦ hcard₀ i
  have hsum_add : (∑ i : Fin (n - 1), (f i - g i)) + ∑ i : Fin (n - 1), g i =
      ∑ i : Fin (n - 1), f i := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ ↦ Nat.sub_add_cancel (hgf i)
  have hsum_f : ∑ i : Fin (n - 1), f i = 2 ^ (n - 2) := by
    rw [Fin.sum_univ_eq_sum_range (fun k ↦ (n - 2).choose k) (n - 1),
      show n - 1 = (n - 2) + 1 by omega]
    exact Nat.sum_range_choose (n - 2)
  let φ : Fin (n - 5) ↪ Fin (n - 1) :=
    ⟨fun r ↦ ⟨r.1 + 2, by omega⟩, fun a b h ↦ Fin.ext (by
      have hv := congrArg Fin.val h; exact Nat.add_right_cancel hv)⟩
  have hfilt : (Finset.univ.map φ) =
      Finset.univ.filter (fun i : Fin (n - 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ n - 4) := by
    ext i
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
    constructor
    · rintro ⟨r, rfl⟩
      exact ⟨by change 2 ≤ r.1 + 2; omega, by change r.1 + 2 ≤ n - 4; omega⟩
    · rintro ⟨h1, h2⟩
      exact ⟨⟨i.1 - 2, by omega⟩, Fin.ext (by change i.1 - 2 + 2 = i.1; omega)⟩
  have hsum_g : ∑ i : Fin (n - 1), g i = 2 ^ (n - 5) := by
    calc ∑ i : Fin (n - 1), g i
        = ∑ i ∈ Finset.univ.filter (fun i : Fin (n - 1) ↦ 2 ≤ i.1 ∧ i.1 ≤ n - 4),
            2 * (n - 6).choose (i.1 - 2) := by
          rw [Finset.sum_filter]
      _ = ∑ i ∈ Finset.univ.map φ, 2 * (n - 6).choose (i.1 - 2) := by rw [hfilt]
      _ = ∑ r : Fin (n - 5), 2 * (n - 6).choose r.1 := by
          rw [Finset.sum_map]; rfl
      _ = 2 * ∑ r : Fin (n - 5), (n - 6).choose r.1 := (Finset.mul_sum _ _ _).symm
      _ = 2 * 2 ^ (n - 6) := by
          rw [Fin.sum_univ_eq_sum_range (fun k ↦ (n - 6).choose k) (n - 5),
            show n - 5 = (n - 6) + 1 by omega, Nat.sum_range_choose (n - 6)]
      _ = 2 ^ (n - 5) := by
          rw [show n - 5 = (n - 6) + 1 by omega, pow_succ']
  have hpow8 : 2 ^ (n - 2) = 8 * 2 ^ (n - 5) := by
    rw [show n - 2 = 3 + (n - 5) by omega, pow_add]; norm_num
  omega

/-- **First inequality of Theorem `\label{thm:sat_g}` (`main.tex:132-134`)**:
for any integer $n \ge 7$, $\mathrm{sat}_{\mathsf{g}}(n) \le \frac{7}{8} \cdot 2^{n-2}$. -/
theorem satGon_le_seven_eighths_pow {n : ℕ} (hn : 7 ≤ n) :
    (satGon n : ℝ) ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ (n - 2) := by
  have hnat : (satGon n : ℝ) ≤ ((7 * 2 ^ (n - 5) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (satGon_le_seven_mul_pow hn)
  have hpow : (2 : ℝ) ^ (n - 2) = 8 * (2 : ℝ) ^ (n - 5) := by
    rw [show n - 2 = 3 + (n - 5) by omega, pow_add]; norm_num
  push_cast at hnat
  linarith only [hnat, hpow]

/-- **Main Theorem `\label{thm:sat_g}` (`main.tex:132-134`)**:
for any integer $n \ge 7$,
$\mathrm{sat}_{\mathsf{g}}(n) \le \frac{7}{8} \cdot 2^{n-2}$ and
$\frac{7}{8} \cdot 2^{n-2} \le \frac{7}{8} \cdot \mathrm{ram}_{\mathsf{g}}(n)$. -/
theorem satGon_le_seven_eighths_ramGon {n : ℕ} (hn : 7 ≤ n) :
    (satGon n : ℝ) ≤ (7 / 8 : ℝ) * (2 : ℝ) ^ (n - 2) ∧
      (7 / 8 : ℝ) * (2 : ℝ) ^ (n - 2) ≤ (7 / 8 : ℝ) * (ramGon n : ℝ) := by
  refine ⟨satGon_le_seven_eighths_pow hn, ?_⟩
  have hle : (2 : ℝ) ^ (n - 2) ≤ (ramGon n : ℝ) := by
    exact_mod_cast pow_sub_two_le_ramGon (by omega)
  linarith only [hle]

/-- Strict separation $\mathrm{sat}_{\mathsf{g}}(n) < \mathrm{ram}_{\mathsf{g}}(n)$ for `7 ≤ n`. -/
theorem satGon_lt_ramGon {n : ℕ} (hn : 7 ≤ n) : satGon n < ramGon n := by
  have h1 := satGon_le_seven_mul_pow hn
  have h2 := pow_sub_two_le_ramGon (by omega : 2 ≤ n)
  have hpow : 2 ^ (n - 2) = 8 * 2 ^ (n - 5) := by
    rw [show n - 2 = 3 + (n - 5) by omega, pow_add]; norm_num
  have hpos : 0 < 2 ^ (n - 5) := pow_pos (by omega) _
  omega

end MainPolygonBounds

/-! ### 4. Section 6 Remarks and Open Problems (`main.tex:1134-1152`) -/

section FinalRemarks

private lemma exists_inAffineGeneralPosition_insert {P : Finset (EuclideanSpace ℝ (Fin 2))}
    (hP : EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2)))) :
    ∃ q : EuclideanSpace ℝ (Fin 2), q ∉ P ∧
      EuclideanSpace.InAffineGeneralPosition (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) := by
  classical
  obtain ⟨θ, _, hQgen, _, _⟩ :=
    exists_planarRotate_isPlanarGeneric_of_inAffineGeneralPosition hP
  let Q : Finset (EuclideanSpace ℝ (Fin 2)) := P.image (EuclideanGeometry.planarRotate θ)
  let x : ℝ := if hQ : Q.Nonempty then (Q.image (fun p ↦ p 0)).max' (hQ.image _) + 1 else 0
  have hx : ∀ p ∈ Q, p 0 < x := fun p hp ↦ by
    have hQ : Q.Nonempty := ⟨p, hp⟩
    have hle := Finset.le_max' (Q.image (fun z ↦ z 0)) (p 0) (Finset.mem_image_of_mem _ hp)
    dsimp [x]; split_ifs; linarith
  let S : Finset ℝ :=
    ((Q ×ˢ Q).filter (fun uv ↦ uv.1 ≠ uv.2)).image
      (fun uv ↦ uv.1 1 + planarSlope uv.1 uv.2 * (x - uv.1 0))
  let y : ℝ := if hS : S.Nonempty then S.max' hS + 1 else 0
  let q' : EuclideanSpace ℝ (Fin 2) := planarPoint x y
  have hq'Q : q' ∉ Q := fun hmem ↦ (hx q' hmem).ne (by simp [q'])
  have habove : ∀ p₁ ∈ Q, ∀ p₂ ∈ Q, p₁ ≠ p₂ → StrictAboveLine p₁ p₂ q' := by
    intro p₁ hp₁ p₂ hp₂ hne
    have hmemS : p₁ 1 + planarSlope p₁ p₂ * (x - p₁ 0) ∈ S := Finset.mem_image.mpr
      ⟨(p₁, p₂), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hp₁, hp₂⟩, hne⟩, rfl⟩
    have hS : S.Nonempty := ⟨_, hmemS⟩
    have hy_gt : p₁ 1 + planarSlope p₁ p₂ * (x - p₁ 0) < y := by
      have hle := Finset.le_max' S _ hmemS
      dsimp [y]; split_ifs; linarith
    refine strictAboveLine_iff.mpr ⟨hQgen.fst_ne hp₁ hp₂ hne, ?_⟩
    rwa [planarPoint_apply_zero, planarPoint_apply_one]
  have hq'gen : EuclideanSpace.InAffineGeneralPosition (insert q' (Q : Set _)) := by
    rw [inAffineGeneralPosition_fin_two_iff_areaForm_ne_zero]
    have harea_swap : ∀ u v : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm u v ≠ 0 ↔ stdPlaneOrientation.areaForm v u ≠ 0 := by
      intro u v; rw [stdPlaneOrientation.areaForm_swap, neg_ne_zero]
    have harea_cyc : ∀ u v w : EuclideanSpace ℝ (Fin 2),
        stdPlaneOrientation.areaForm (v - u) (w - u) =
          stdPlaneOrientation.areaForm (w - v) (u - v) := fun u v w ↦ by
      simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
    have harea_q' : ∀ p₁ ∈ Q, ∀ p₂ ∈ Q, p₁ ≠ p₂ →
        stdPlaneOrientation.areaForm (p₂ - p₁) (q' - p₁) ≠ 0 := by
      intro p₁ hp₁ p₂ hp₂ h12
      rcases lt_or_gt_of_ne (hQgen.fst_ne hp₁ hp₂ h12) with hlt | hlt
      · exact ((strictAboveLine_iff_areaForm_pos hlt).mp (habove p₁ hp₁ p₂ hp₂ h12)).ne'
      · have hgt := (strictAboveLine_iff_areaForm_pos hlt).mp (habove p₂ hp₂ p₁ hp₁ h12.symm)
        have heq : stdPlaneOrientation.areaForm (p₁ - p₂) (q' - p₂) =
            -stdPlaneOrientation.areaForm (p₂ - p₁) (q' - p₁) := by
          simp only [stdPlaneOrientation_areaForm_apply, PiLp.sub_apply]; ring
        linarith
    intro a ha b hb c hc hab hac hbc
    rcases Set.mem_insert_iff.mp ha with rfl | haQ <;>
      rcases Set.mem_insert_iff.mp hb with rfl | hbQ <;>
      rcases Set.mem_insert_iff.mp hc with rfl | hcQ
    exacts [absurd rfl hab, absurd rfl hab, absurd rfl hac,
      (by rw [harea_cyc _ b c]; exact harea_q' b hbQ c hcQ hbc),
      absurd rfl hbc,
      (harea_swap _ _).mpr (harea_q' a haQ c hcQ hac),
      harea_q' a haQ b hbQ hab,
      hQgen.areaForm_ne_zero haQ hbQ hcQ hab hac hbc]
  refine ⟨EuclideanGeometry.planarRotate (-θ) q', ?_, ?_⟩
  · intro hmem
    apply hq'Q
    have himg := Finset.mem_image_of_mem (EuclideanGeometry.planarRotate θ) hmem
    rwa [planarRotate_apply_neg] at himg
  · have himg : insert q' (Q : Set (EuclideanSpace ℝ (Fin 2))) =
        EuclideanGeometry.planarRotate θ ''
          insert (EuclideanGeometry.planarRotate (-θ) q') (P : Set _) := by
      rw [Set.image_insert_eq, planarRotate_apply_neg]; simp [Q, Finset.coe_image]
    rwa [himg, inAffineGeneralPosition_image_planarRotate_iff] at hq'gen

/-- **Trivial linear lower bound (`main.tex:1136`)**: for every `1 ≤ n`,
$n - 1 \le \mathrm{sat}_{\mathsf{g}}(n)$. -/
theorem sub_one_le_satGon {n : ℕ} (hn : 1 ≤ n) : n - 1 ≤ satGon n := by
  classical
  rw [satGon_def]
  refine le_csInf (nonempty_setOf_isGonSaturated hn) fun m ⟨P, hcard, hsat⟩ ↦ ?_
  obtain ⟨q, hqP, hqgen⟩ := exists_inAffineGeneralPosition_insert hsat.inAffineGeneralPosition
  obtain ⟨G, hGsub, hGcard, _⟩ := hasConvexNGon_iff.mp (hsat.hasConvexNGon_insert hqP hqgen)
  have hle : G.card ≤ (insert q P).card :=
    Finset.card_le_card (Finset.coe_subset.mp (by simpa [Finset.coe_insert] using hGsub))
  rw [hGcard, Finset.card_insert_of_notMem hqP, hcard] at hle
  omega

/-- A `2`-coloring `χ` of $3$-element subsets of a linearly ordered vertex type `V` is
**transitive** (`main.tex:1142-1146`, after Moshkovitz–Shapira) if whenever two overlapping triples
`a < b < c` and `b < c < d` share a color, the triples `{a, b, d}` and `{a, c, d}` receive the
same color. -/
def IsTransThreeColoring {V : Type*} [LinearOrder V] (χ : Finset V → Bool) : Prop :=
  ∀ {a b c d : V}, a < b → b < c → c < d → ∀ col : Bool,
    χ {a, b, c} = col → χ {b, c, d} = col → χ {a, b, d} = col ∧ χ {a, c, d} = col

theorem isTransThreeColoring_def {V : Type*} [LinearOrder V] (χ : Finset V → Bool) :
    IsTransThreeColoring χ =
      (∀ {a b c d : V}, a < b → b < c → c < d → ∀ col : Bool,
        χ {a, b, c} = col → χ {b, c, d} = col → χ {a, b, d} = col ∧ χ {a, c, d} = col) := by
  rfl

/-- A `2`-coloring `χ` on a finite linearly ordered vertex type `V` is **`(k, l)`-path-saturated**
within transitive `2`-colorings of complete `3`-uniform ordered hypergraphs (`main.tex:1144-1146`),
where `k` and `l` measure monotone path length in hyperedges (`IsMonotonePathFree₂ 3 k l χ`). -/
def IsTransThreePathSaturated (k l : ℕ) {V : Type*} [LinearOrder V] [Fintype V]
    (χ : Finset V → Bool) : Prop :=
  IsTransThreeColoring χ ∧ Hypergraph.IsMonotonePathFree₂ 3 k l χ ∧
    ∀ ⦃M : ℕ⦄, Fintype.card V < M → ∀ (emb : V ↪o Fin M) (χ' : Finset (Fin M) → Bool),
      IsTransThreeColoring χ' →
      (∀ e : Finset V, e.card = 3 → χ' (e.map emb.toEmbedding) = χ e) →
      ¬ Hypergraph.IsMonotonePathFree₂ 3 k l χ'

private lemma isTransThreeColoring_not_iff {V : Type*} [LinearOrder V] (χ : Finset V → Bool) :
    IsTransThreeColoring (fun e ↦ !χ e) ↔ IsTransThreeColoring χ := by
  have hgen : ∀ (ψ : Finset V → Bool),
      IsTransThreeColoring ψ → IsTransThreeColoring (fun e ↦ !ψ e) := by
    intro ψ hψ a b c d hab hbc hcd col h1 h2
    have h1' : ψ {a, b, c} = !col := by cases col <;> simp_all
    have h2' : ψ {b, c, d} = !col := by cases col <;> simp_all
    obtain ⟨ha1, ha2⟩ := hψ hab hbc hcd (!col) h1' h2'
    exact ⟨by simp [ha1], by simp [ha2]⟩
  refine ⟨fun h a b c d hab hbc hcd col h1 h2 ↦ ?_, hgen χ⟩
  simpa using hgen (fun e ↦ !χ e) h hab hbc hcd col (by simp [h1]) (by simp [h2])

private lemma isMonotonePathFree₂_not_iff {r k l : ℕ} {V : Type*} [LinearOrder V]
    (χ : Finset V → Bool) :
    Hypergraph.IsMonotonePathFree₂ r l k (fun e ↦ !χ e) ↔
      Hypergraph.IsMonotonePathFree₂ r k l χ := by
  simp only [Hypergraph.isMonotonePathFree₂_iff, Hypergraph.hasMonotonePathOfColor_iff,
    Hypergraph.isMonotonePathOfColor_iff]
  refine and_comm.trans (and_congr (not_congr ?_) (not_congr ?_)) <;>
  · refine exists_congr fun v ↦ forall₂_congr fun i _ ↦ ?_
    cases χ ((TauCeti.UniformHypergraph.tightPathEdge r _ i).map v.toEmbedding) <;> simp

private lemma isTransThreePathSaturated_not_iff {k l : ℕ} {V : Type*} [LinearOrder V] [Fintype V]
    (χ : Finset V → Bool) :
    IsTransThreePathSaturated l k (fun e ↦ !χ e) ↔ IsTransThreePathSaturated k l χ := by
  simp only [IsTransThreePathSaturated, isTransThreeColoring_not_iff, isMonotonePathFree₂_not_iff]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  constructor
  · intro h M hlt emb χ' hχ' hagree hfree
    refine h hlt emb (fun e ↦ !χ' e) ((isTransThreeColoring_not_iff χ').mpr hχ')
      (fun e he ↦ by simp [hagree e he]) ((isMonotonePathFree₂_not_iff χ').mpr hfree)
  · intro h M hlt emb χ' hχ' hagree hfree
    refine h hlt emb (fun e ↦ !χ' e) ((isTransThreeColoring_not_iff χ').mpr hχ')
      (fun e he ↦ by rw [hagree e he, Bool.not_not])
      ((isMonotonePathFree₂_not_iff χ').mpr hfree)

/-- Color negation yields symmetry of the transitive `3`-uniform path-saturation minimum. -/
theorem sInf_isTransThreePathSaturated_comm (k l : ℕ) :
    sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsTransThreePathSaturated k l χ} =
      sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsTransThreePathSaturated l k χ} := by
  congr 1; ext N
  exact ⟨fun ⟨χ, h⟩ ↦ ⟨fun e ↦ !χ e, (isTransThreePathSaturated_not_iff (k := k) (l := l) χ).mpr h⟩,
    fun ⟨χ, h⟩ ↦ ⟨fun e ↦ !χ e, (isTransThreePathSaturated_not_iff (k := l) (l := k) χ).mpr h⟩⟩

/-- **Open Problem 2 (`main.tex:1144-1146`)**: whether for all vertex-length parameters
$k, \ell \ge 2$ (corresponding to $(k - 2, \ell - 2)$-edge monotone paths per `main.tex:143`),
the saturation number for monotone paths in $3$-uniform complete ordered hypergraphs with
transitive $2$-colorings equals Moshkovitz–Shapira's Ramsey number $\binom{k+\ell-4}{k-2}$. -/
def TransThreePathSaturationProblem : Prop :=
  ∀ k l : ℕ, 2 ≤ k → 2 ≤ l →
    sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsTransThreePathSaturated (k - 2) (l - 2) χ} =
      (k + l - 4).choose (k - 2)

private lemma isTransThreePathSaturated_zero_left (b : ℕ) :
    IsTransThreePathSaturated 0 b (fun _ : Finset (Fin 1) ↦ false) := by
  refine ⟨fun {x y _ _} hxy ↦ absurd hxy (by omega), ⟨?_, ?_⟩, fun M hlt _ _ _ _ hfree ↦ ?_⟩
  · rintro ⟨v, _⟩
    have h01 := Fin.lt_def.mp (v.strictMono (by decide : (0 : Fin 2) < 1))
    omega
  · rintro ⟨v, _⟩
    have h01 := Fin.lt_def.mp (v.strictMono (Fin.mk_lt_mk.mpr (by omega : 0 < 1) :
      (⟨0, by omega⟩ : Fin (b + 3 - 1)) < ⟨1, by omega⟩))
    omega
  · rw [Fintype.card_fin] at hlt
    let v : Fin (0 + 3 - 1) ↪o Fin M :=
      OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, by omega⟩) (fun _ _ h ↦ h)
    exact hfree.1 ⟨v, fun i hi ↦ by omega⟩

/-- Boundary verification of `TransThreePathSaturationProblem` at `k = 2`, `2 ≤ l`:
`sInf {N | ...} = 1 = (2 + l - 4).choose 0`. -/
theorem transThreePathSaturation_two_left {l : ℕ} (_hl : 2 ≤ l) :
    sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsTransThreePathSaturated (2 - 2) (l - 2) χ} =
      (2 + l - 4).choose (2 - 2) := by
  have hrhs : (2 + l - 4).choose (2 - 2) = 1 := by simp
  rw [Nat.sub_self, hrhs]
  refine le_antisymm (Nat.sInf_le ⟨_, isTransThreePathSaturated_zero_left (l - 2)⟩) ?_
  refine le_csInf ⟨1, _, isTransThreePathSaturated_zero_left (l - 2)⟩ fun N ⟨χ, hsat⟩ ↦ ?_
  by_contra! hlt
  have hN0 : N = 0 := by omega
  subst hN0
  let emb : Fin 0 ↪o Fin 1 := ⟨⟨Fin.elim0, fun a ↦ Fin.elim0 a⟩, fun {a} ↦ Fin.elim0 a⟩
  exact hsat.2.2 (M := 1) (by simp) emb (fun _ ↦ false)
    (fun {x y _ _} hxy ↦ absurd hxy (by omega))
    (fun e he ↦ by rw [Finset.eq_empty_of_isEmpty e] at he; simp at he)
    (isTransThreePathSaturated_zero_left (l - 2)).2.1

/-- Symmetric boundary verification of `TransThreePathSaturationProblem` at `2 ≤ k`, `l = 2`:
`sInf {N | ...} = 1 = (k + 2 - 4).choose (k - 2)`. -/
theorem transThreePathSaturation_two_right {k : ℕ} (hk : 2 ≤ k) :
    sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsTransThreePathSaturated (k - 2) (2 - 2) χ} =
      (k + 2 - 4).choose (k - 2) := by
  have hrhs : (k + 2 - 4).choose (k - 2) = 1 := by
    rw [show k + 2 - 4 = k - 2 by omega, Nat.choose_self]
  rw [sInf_isTransThreePathSaturated_comm, hrhs]
  have h2 := transThreePathSaturation_two_left hk
  have hrhs2 : (2 + k - 4).choose (2 - 2) = 1 := by simp
  rwa [hrhs2] at h2

/-- Boundary verification of `TransThreePathSaturationProblem` at `k = 3`, `2 ≤ l`:
`sInf {N | ...} = l - 1 = (3 + l - 4).choose 1`. -/
theorem transThreePathSaturation_three_left {l : ℕ} (hl : 2 ≤ l) :
    sInf {N : ℕ | ∃ χ : Finset (Fin N) → Bool, IsTransThreePathSaturated (3 - 2) (l - 2) χ} =
      (3 + l - 4).choose (3 - 2) := by
  have hrhs : (3 + l - 4).choose (3 - 2) = l - 1 := by
    rw [show 3 - 2 = 1 by omega, show 3 + l - 4 = l - 1 by omega, Nat.choose_one_right]
  rw [hrhs]
  rcases eq_or_lt_of_le hl with rfl | hl3
  · have h2 := transThreePathSaturation_two_right (k := 3) (by omega)
    have hrhs2 : (3 + 2 - 4).choose (3 - 2) = 1 := by decide
    rwa [hrhs2] at h2
  · let b := l - 2
    have hb : 1 ≤ b := by dsimp [b]; omega
    have hl1 : l - 1 = b + 1 := by dsimp [b]; omega
    rw [show 3 - 2 = 1 by omega, show l - 2 = b by rfl, hl1]
    have hsat_const : IsTransThreePathSaturated 1 b (fun _ : Finset (Fin (b + 1)) ↦ true) := by
      refine ⟨fun _ _ _ col h1 _ ↦ ⟨by simp_all, by simp_all⟩, ⟨?_, ?_⟩, ?_⟩
      · rintro ⟨v, hv⟩
        have h0 := hv 0 (by omega)
        simp only at h0
        exact Bool.noConfusion h0
      · rintro ⟨v, _⟩
        have hle := Fintype.card_le_of_injective v v.injective
        simp only [Fintype.card_fin] at hle
        omega
      · intro M hlt emb χ' hχ' hagree hfree
        rw [Fintype.card_fin] at hlt
        let v : Fin (b + 3 - 1) ↪o Fin M :=
          OrderEmbedding.ofStrictMono (fun i ↦ ⟨i.1, by omega⟩) (fun _ _ h ↦ h)
        refine hfree.2 ⟨v, fun i hi ↦ ?_⟩
        let w : Fin (1 + 3 - 1) ↪o Fin M :=
          OrderEmbedding.ofStrictMono (fun j ↦ v ⟨i + j.1, by have := j.2; omega⟩)
            (fun _ _ hj ↦
              v.strictMono (Fin.mk_lt_mk.mpr (Nat.add_lt_add_left (Fin.lt_def.mp hj) i)))
        have hedge : (TauCeti.UniformHypergraph.tightPathEdge 3 (1 + 3 - 1) 0).map
            w.toEmbedding =
            (TauCeti.UniformHypergraph.tightPathEdge 3 (b + 3 - 1) i).map v.toEmbedding := by
          ext x
          simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
            TauCeti.UniformHypergraph.mem_tightPathEdge_iff]
          constructor
          · rintro ⟨j, hj, rfl⟩
            have hj2 : j.1 < 3 := by have := j.2; omega
            exact ⟨⟨i + j.1, by omega⟩, ⟨by dsimp; omega, by dsimp; omega⟩, rfl⟩
          · rintro ⟨j, ⟨hj1, hj2⟩, rfl⟩
            exact ⟨⟨j.1 - i, by omega⟩, ⟨Nat.zero_le _, by dsimp; omega⟩,
              congrArg v (Fin.ext (by dsimp [w]; omega))⟩
        have hnotf : χ' ((TauCeti.UniformHypergraph.tightPathEdge 3 (b + 3 - 1) i).map
            v.toEmbedding) ≠ false := fun hf ↦ hfree.1 ⟨w, fun j hj ↦ by
          have hj0 : j = 0 := by omega
          subst hj0
          exact hedge.symm ▸ hf⟩
        exact Bool.eq_true_of_not_eq_false hnotf
    refine le_antisymm (Nat.sInf_le ⟨_, hsat_const⟩) ?_
    refine le_csInf ⟨b + 1, _, hsat_const⟩ fun N ⟨χ, hsat⟩ ↦ ?_
    by_contra! hlt
    refine hsat.2.2 (M := N + 1) (by simp) Fin.castSuccOrderEmb (fun _ ↦ true)
      (fun _ _ _ col h1 _ ↦ ⟨by simp_all, by simp_all⟩) (fun e he ↦ ?_) ⟨?_, ?_⟩
    · let iso : Fin (1 + 3 - 1) ≃o e := e.orderIsoOfFin he
      let w : Fin (1 + 3 - 1) ↪o Fin N := iso.toOrderEmbedding.trans (OrderEmbedding.subtype _)
      have hedge : (TauCeti.UniformHypergraph.tightPathEdge 3 (1 + 3 - 1) 0).map
          w.toEmbedding = e := by
        ext x
        simp only [Finset.mem_map, RelEmbedding.coe_toEmbedding,
          TauCeti.UniformHypergraph.mem_tightPathEdge_iff]
        constructor
        · rintro ⟨j, _, rfl⟩
          exact (iso j).2
        · intro hx
          refine ⟨iso.symm ⟨x, hx⟩, ⟨Nat.zero_le _, ?_⟩, ?_⟩
          · exact (iso.symm ⟨x, hx⟩).2
          · simp [w]
      have hnotf : χ e ≠ false := fun hf ↦ hsat.2.1.1 ⟨w, fun j hj ↦ by
        have hj0 : j = 0 := by omega
        subst hj0
        exact hedge.symm ▸ hf⟩
      exact (Bool.eq_true_of_not_eq_false hnotf).symm
    · rintro ⟨v, hv⟩
      have h0 := hv 0 (by omega)
      simp only at h0
      exact Bool.noConfusion h0
    · rintro ⟨v, _⟩
      have hle := Fintype.card_le_of_injective v v.injective
      simp only [Fintype.card_fin] at hle
      omega

/-- Inside a planar set `P`, a finite subset `S ⊆ P` forms an **$n$-hole** (`main.tex:1148`) if
`S` has cardinality `n`, is in convex position, and `interior (convexHull ℝ S)` contains no points
of `P`. -/
def HasNHole (P : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : Prop :=
  ∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
    (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P ∧ S.card = n ∧
      IsInPlanarConvexPosition (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ∀ p ∈ P, p ∉ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))

theorem hasNHole_def (P : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) :
    HasNHole P n =
      (∃ S : Finset (EuclideanSpace ℝ (Fin 2)),
        (S : Set (EuclideanSpace ℝ (Fin 2))) ⊆ P ∧ S.card = n ∧
          IsInPlanarConvexPosition (S : Set (EuclideanSpace ℝ (Fin 2))) ∧
          ∀ p ∈ P, p ∉ interior (convexHull ℝ (S : Set (EuclideanSpace ℝ (Fin 2))))) := by
  rfl

/-- A planar point set `P` is **$n$-hole-free** (`main.tex:1148-1152`) if it contains no
$n$-hole. -/
def IsHoleFree (P : Set (EuclideanSpace ℝ (Fin 2))) (n : ℕ) : Prop :=
  ¬ HasNHole P n

/-- A finite planar point set `P` is **$n$-hole-saturated** (`main.tex:1148-1152`) if `P` is in
affine general position, $n$-hole-free, and adding any new point `q ∉ P` in affine general
position yields an $n$-hole in `insert q P`. -/
def IsHoleSaturated (n : ℕ) (P : Finset (EuclideanSpace ℝ (Fin 2))) : Prop :=
  EuclideanSpace.InAffineGeneralPosition (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
    IsHoleFree (P : Set (EuclideanSpace ℝ (Fin 2))) n ∧
    ∀ q : EuclideanSpace ℝ (Fin 2), q ∉ P →
      EuclideanSpace.InAffineGeneralPosition (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) →
      HasNHole (insert q (P : Set (EuclideanSpace ℝ (Fin 2)))) n

/-- The $n$-hole saturation number (`main.tex:1150-1152`), when an $n$-hole-saturated set exists
(defaulting to `0` by Lean totalization if none exists). -/
noncomputable def satHole (n : ℕ) : ℕ :=
  sInf {m : ℕ | ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), P.card = m ∧ IsHoleSaturated n P}

/-- **Open Problem 3 (`main.tex:1150-1152`)**: whether for every $n \ge 7$, there exists a finite
$n$-hole-saturated planar point set (so the saturation number for $n$-holes is finite). -/
def HoleSaturationFiniteProblem (n : ℕ) : Prop :=
  ∃ P : Finset (EuclideanSpace ℝ (Fin 2)), IsHoleSaturated n P

end FinalRemarks

/-! ### 5. Source Erratum Witness for Property V (`main.tex:812`) -/

section PropertyVCounterexample

/-- For any `GonConfig n`, any index `i` with `i + 2 < n - 1`, and any points `x ∈ P_i`,
`y, z ∈ P_{i+1}`, `w ∈ P_{i+2}`, the lines `line[ℝ, x, y]` and `line[ℝ, z, w]` intersect in a
unique point `u` which lies in $\mathbf{B}(p_{i+1}, \varepsilon)$ and **outside**
$\mathbf{B}(p_i, \varepsilon)$ (disproving the typo $\mathbf{B}(p_i, \varepsilon)$ at
`main.tex:812`). -/
theorem gonConfig_inter_exists_and_notMem_ball_left {n : ℕ} (cfg : GonConfig n)
    (i : ℕ) (hi : i + 2 < n - 1)
    {x y z w : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ cfg.blocks ⟨i, by have := cfg.hn; omega⟩)
    (hy : y ∈ cfg.blocks ⟨i + 1, by have := cfg.hn; omega⟩)
    (hz : z ∈ cfg.blocks ⟨i + 1, by have := cfg.hn; omega⟩)
    (hw : w ∈ cfg.blocks ⟨i + 2, hi⟩) :
    ∃ u : EuclideanSpace ℝ (Fin 2),
      u ∈ line[ℝ, x, y] ∧ u ∈ line[ℝ, z, w] ∧
      u ∈ Metric.ball (gonCenter (n := n) ⟨i + 1, by have := cfg.hn; omega⟩) cfg.eps ∧
      u ∉ Metric.ball (gonCenter (n := n) ⟨i, by have := cfg.hn; omega⟩) cfg.eps := by
  have hn := cfg.hn
  let i₀ : Fin (n - 1) := ⟨i, by omega⟩
  let i₁ : Fin (n - 1) := ⟨i + 1, by omega⟩
  let i₂ : Fin (n - 1) := ⟨i + 2, hi⟩
  have hx_ball : dist x (gonCenter i₀) < cfg.eps := lt_trans (cfg.in_ball i₀ x hx) cfg.hdelta_lt
  have hy_ball : dist y (gonCenter i₁) < cfg.eps := lt_trans (cfg.in_ball i₁ y hy) cfg.hdelta_lt
  have hz_ball : dist z (gonCenter i₁) < cfg.eps := lt_trans (cfg.in_ball i₁ z hz) cfg.hdelta_lt
  have hw_ball : dist w (gonCenter i₂) < cfg.eps := lt_trans (cfg.in_ball i₂ w hw) cfg.hdelta_lt
  have hxy_lt : x 0 < y 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hx_ball hy_ball
  have hzw_lt : z 0 < w 0 := ball_fst_lt cfg (Fin.mk_lt_mk.mpr (by omega)) hz_ball hw_ball
  have h1 := abs_lt.mp (planarSlope_ball_near cfg i₀ i₁
    (Fin.mk_lt_mk.mpr (by omega)) hx_ball hy_ball)
  have h2 := abs_lt.mp (planarSlope_ball_near cfg i₁ i₂
    (Fin.mk_lt_mk.mpr (by omega)) hz_ball hw_ball)
  have hslp_lt : planarSlope x y < planarSlope z w := by
    have hgap : (((i : ℝ) + 1) + (((i + 1 : ℕ) : ℝ) + 1)) + 1 ≤
        (((i + 1 : ℕ) : ℝ) + 1) + (((i + 2 : ℕ) : ℝ) + 1) := by
      exact_mod_cast (by omega : (i + 1) + ((i + 1) + 1) + 1 ≤ (i + 1 + 1) + (i + 2 + 1))
    linarith only [h1.2, h2.1, hgap]
  have hm_ne : planarSlope z w - planarSlope x y ≠ 0 := (sub_pos.mpr hslp_lt).ne'
  let u₀ : ℝ := (x 1 - z 1 + planarSlope z w * z 0 - planarSlope x y * x 0) /
    (planarSlope z w - planarSlope x y)
  let u₁ : ℝ := x 1 + planarSlope x y * (u₀ - x 0)
  let u : EuclideanSpace ℝ (Fin 2) := planarPoint u₀ u₁
  have huxy : u ∈ line[ℝ, x, y] := by
    rw [mem_spannedLine_iff_of_ne hxy_lt.ne]
    simp only [u, planarPoint_apply_zero, planarPoint_apply_one, u₁]
  have huzw : u ∈ line[ℝ, z, w] := by
    rw [mem_spannedLine_iff_of_ne hzw_lt.ne]
    simp only [u, planarPoint_apply_zero, planarPoint_apply_one, u₁, u₀]
    field_simp [hm_ne]; ring
  have hin : dist u (gonCenter i₁) < cfg.eps :=
    cfg.inter_in_ball i hi x hx y hy z hz w hw u huxy huzw
  have hcenter_ge : (1 : ℝ) ≤ dist (gonCenter i₀) (gonCenter i₁) := by
    have hsq1 : (1 : ℝ) ≤ dist (gonCenter i₀) (gonCenter i₁) ^ 2 := by
      rw [dist_sq_eq, gonCenter_apply_zero, gonCenter_apply_zero,
        gonCenter_apply_one, gonCenter_apply_one]
      have hfst : (((i₁.1 + 1 : ℕ) : ℝ) - ((i₀.1 + 1 : ℕ) : ℝ)) = 1 := by
        dsimp [i₀, i₁]; push_cast; ring
      have hsq_fst : (((i₀.1 + 1 : ℕ) : ℝ) - ((i₁.1 + 1 : ℕ) : ℝ)) ^ 2 = 1 := by
        rw [show (((i₀.1 + 1 : ℕ) : ℝ) - ((i₁.1 + 1 : ℕ) : ℝ)) = -1 by linarith only [hfst]]
        norm_num
      rw [hsq_fst]
      exact le_add_of_nonneg_right (sq_nonneg _)
    have h1 : Real.sqrt 1 ≤ Real.sqrt (dist (gonCenter i₀) (gonCenter i₁) ^ 2) :=
      Real.sqrt_le_sqrt hsq1
    rwa [Real.sqrt_one, Real.sqrt_sq dist_nonneg] at h1
  have hout : ¬ dist u (gonCenter i₀) < cfg.eps := by
    have htri := dist_triangle (gonCenter i₀) u (gonCenter i₁)
    rw [dist_comm (gonCenter i₀) u] at htri
    have heps_q := eps_lt_quarter cfg
    linarith only [htri, hin, hcenter_ge, heps_q]
  exact ⟨u, huxy, huzw, hin, hout⟩

/-- Concrete inhabited counterexample (`n = 5`, `i = 0`, distinct `y ≠ z ∈ P₁`) witnessing that
the intersection of $\mathsf{line}(x, y)$ and $\mathsf{line}(z, w)$ lies outside
$\mathbf{B}(p_0, \varepsilon)$ (`main.tex:812`) while lying inside $\mathbf{B}(p_1, \varepsilon)$.
-/
theorem gonConfig_propertyV_ball_pi_counterexample :
    ∃ cfg : GonConfig 5,
      ∃ x ∈ cfg.blocks ⟨0, by omega⟩,
      ∃ y ∈ cfg.blocks ⟨1, by omega⟩,
      ∃ z ∈ cfg.blocks ⟨1, by omega⟩,
      ∃ w ∈ cfg.blocks ⟨2, by omega⟩,
      y ≠ z ∧
      ∃ u : EuclideanSpace ℝ (Fin 2),
        u ∈ line[ℝ, x, y] ∧ u ∈ line[ℝ, z, w] ∧
        u ∈ Metric.ball (gonCenter (n := 5) ⟨1, by omega⟩) cfg.eps ∧
        u ∉ Metric.ball (gonCenter (n := 5) ⟨0, by omega⟩) cfg.eps := by
  have hstep : ∀ j : Fin 4,
      ∃ P : Finset (EuclideanSpace ℝ (Fin 2)),
        P.card = ramCupCap (j.1 + 2) (5 - j.1) ∧
        IsVeryGeneric (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
        IsCupCapSaturated (j.1 + 2) (5 - j.1) P := fun j ↦
    exists_isVeryGeneric_isCupCapSaturated_card_eq_ramCupCap
      (by omega : 1 ≤ j.1 + 2) (by have := j.2; omega : 1 ≤ 5 - j.1)
  choose P₀ _ hvery hsat using hstep
  obtain ⟨cfg, _, _⟩ := exists_gonConfig (n := 5) (by omega) hvery hsat one_pos
  obtain ⟨x, hx⟩ := block_nonempty cfg ⟨0, by omega⟩
  obtain ⟨w, hw⟩ := block_nonempty cfg ⟨2, by omega⟩
  obtain ⟨p, hp_range, hp_cap, _, _⟩ := cfg.cap_open_down
  have hy_mem : p ⟨0, by omega⟩ ∈ cfg.blocks ⟨1, by omega⟩ := by
    have h := Set.mem_range_self (f := p) ⟨0, by omega⟩
    rwa [hp_range, Finset.mem_coe] at h
  have hz_mem : p ⟨1, by omega⟩ ∈ cfg.blocks ⟨1, by omega⟩ := by
    have h := Set.mem_range_self (f := p) ⟨1, by omega⟩
    rwa [hp_range, Finset.mem_coe] at h
  have hyz_ne : p ⟨0, by omega⟩ ≠ p ⟨1, by omega⟩ :=
    hp_cap.injective.ne (by intro h; have := congrArg Fin.val h; norm_num at this)
  obtain ⟨u, huxy, huzw, hin, hout⟩ :=
    gonConfig_inter_exists_and_notMem_ball_left cfg 0 (by omega) hx hy_mem hz_mem hw
  exact ⟨cfg, x, hx, p ⟨0, by omega⟩, hy_mem, p ⟨1, by omega⟩, hz_mem, w, hw,
    hyz_ne, u, huxy, huzw, hin, hout⟩

end PropertyVCounterexample

end Papers.arxiv_2312_01223
