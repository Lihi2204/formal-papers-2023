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
public import Papers.arxiv_2301_09314.WorkspaceTopology
public import Papers.arxiv_2301_09314.CoulombControl
import PaperLib.Geometry.Euclidean.EquilateralTriangle

/-!
# Errata Counterexamples (`arXiv:2301.09314v1`)

Explicit standard-Lean-axiom counterexamples refuting the four literal compiled discrepancies in
Giorgi Khimshiashvili and Dirk Siersma (*"Hooke and Coulomb Energy of Tripod Spiders"*,
`arXiv:2301.09314v1`, `Spider3Leg_Jan12.tex`), paired with the sharp repaired statements proved in
`Basic`, `WorkspaceTopology`, and `CoulombControl`.

## Main declarations

- `Papers.arxiv_2301_09314.printedHookeExpansion`,
  `Papers.arxiv_2301_09314.erratum_hookeExpansion_counterexample`: refutes the missing factor of
  `3` on $\|x - z\|^2$ and $\|z\|^2$ in the Hooke completion-of-squares expansion
  (`Spider3Leg_Jan12.tex:141`).
- `Papers.arxiv_2301_09314.erratum_remark2_maxDisc_morseIndex_counterexample`: refutes the
  printed $\mu_1 = 1$ index typo in Remark 2 Cases 2.1 and 2.2 (`Spider3Leg_Jan12.tex:208–209`).
- `Papers.arxiv_2301_09314.erratum_remark2_threeHole_betti_counterexample`: refutes the printed
  $b_2 = 3$ and $\mu_1 = 1, \mu_1 = 3$ typos in Remark 2 Case 2.3 (`Spider3Leg_Jan12.tex:210`).
- `Papers.arxiv_2301_09314.printedStationaryCharge3`,
  `Papers.arxiv_2301_09314.erratum_stationaryCharge3_exponent_counterexample`: refutes the
  $d_3^2$ exponent typo in the stationary charge ratio (`Spider3Leg_Jan12.tex:285`).
- `Papers.arxiv_2301_09314.printedTrappingHessian`,
  `Papers.arxiv_2301_09314.erratum_trappingHessian_counterexample`: refutes the $-2\mathcal{A}$
  term in the trapping Hessian formula (`Spider3Leg_Jan12.tex:293`) on the unit equilateral
  incenter.

## Source correspondence

- `Spider3Leg_Jan12.tex:141`: Hooke expansion `H(X) = ||x - z||^2 + K`.
- `Spider3Leg_Jan12.tex:208–210`: Remark 2 Betti numbers and Morse critical-point counts.
- `Spider3Leg_Jan12.tex:285`: Stationary Coulomb charge ratio `d_1^3 A_1 : d_2^3 A_2 : d_3^2 A_3`.
- `Spider3Leg_Jan12.tex:293`: Trapping Hessian formula `-2A + 9 (prod sin alpha_i)(sum d_i^2 A_i)`.
-/

public section

namespace Papers.arxiv_2301_09314

open scoped RealInnerProductSpace

/-! ### Section 1: Erratum 1 (`Spider3Leg_Jan12.tex:141`) — Hooke Expansion -/

/-- Literal printed Hooke energy expansion from `Spider3Leg_Jan12.tex` line 141:
$\|x - z\|^2 + (\|a\|^2 + \|b\|^2 + \|c\|^2 - \|z\|^2)$ where $z = \frac{1}{3}(a + b + c)$. -/
noncomputable def printedHookeExpansion (A B C x : Plane) : ℝ :=
  ‖x - centroid A B C‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖centroid A B C‖ ^ 2)

/-- Exact defining formula for `printedHookeExpansion`. -/
theorem printedHookeExpansion_def (A B C x : Plane) :
    printedHookeExpansion A B C x =
      ‖x - centroid A B C‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖centroid A B C‖ ^ 2) := by
  rfl

/-- Exact discrepancy between `hookeEnergy A B C x` and `printedHookeExpansion A B C x`:
$H(x) - h_{\mathrm{printed}}(x) = 2(\|x - z\|^2 - \|z\|^2)$. -/
theorem hookeEnergy_sub_printedHookeExpansion (A B C x : Plane) :
    hookeEnergy A B C x - printedHookeExpansion A B C x =
      2 * (‖x - centroid A B C‖ ^ 2 - ‖centroid A B C‖ ^ 2) := by
  rw [hookeEnergy_eq_three_norm_sq_add, hookeEnergy_centroid_eq, printedHookeExpansion_def]
  ring

private lemma witness_not_collinear :
    ¬Collinear ℝ ({witnessA, witnessB, witnessC} : Set Plane) := by
  rw [not_collinear_iff_triangleArea_pos, triangleArea_def]
  have hA : witnessA = WithLp.toLp 2 ![-4, 0] := rfl
  have hB : witnessB = WithLp.toLp 2 ![4, 0] := rfl
  have hC : witnessC = WithLp.toLp 2 ![0, 3] := rfl
  have hdet : det2 (witnessB - witnessA) (witnessC - witnessA) = 24 := by
    rw [det2_def, hA, hB, hC]
    simp only [PiLp.sub_apply]
    norm_num
  rw [hdet]
  norm_num

/-- **Erratum 1 counterexample** (`Spider3Leg_Jan12.tex:141`): on the non-collinear triangle
`witnessA = (-4, 0)`, `witnessB = (4, 0)`, `witnessC = (0, 3)` with centroid `z = (0, 1)`, the
printed Hooke expansion disagrees at `z` (`38 ≠ 40`) and `x = (2, 1)` (`50 ≠ 44`), whereas
`hookeEnergy_eq_three_norm_sq_add` and `hookeEnergy_centroid_eq` hold. -/
theorem erratum_hookeExpansion_counterexample :
    let A := witnessA; let B := witnessB; let C := witnessC
    let z := centroid A B C; let x : Plane := WithLp.toLp 2 ![2, 1]
    ¬Collinear ℝ ({A, B, C} : Set Plane) ∧
    z = WithLp.toLp 2 ![0, 1] ∧
    hookeEnergy A B C z = 38 ∧
    ‖z - z‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖z‖ ^ 2) = 40 ∧
    hookeEnergy A B C z ≠ ‖z - z‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖z‖ ^ 2) ∧
    hookeEnergy A B C x = 50 ∧
    ‖x - z‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖z‖ ^ 2) = 44 ∧
    hookeEnergy A B C x ≠ ‖x - z‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖z‖ ^ 2) ∧
    hookeEnergy A B C x = 3 * ‖x - z‖ ^ 2 + hookeEnergy A B C z ∧
    hookeEnergy A B C z = ‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - 3 * ‖z‖ ^ 2 := by
  intro A B C z x
  have hz : z = WithLp.toLp 2 ![0, 1] := centroid_witness_eq
  have hA : A = WithLp.toLp 2 ![-4, 0] := rfl
  have hB : B = WithLp.toLp 2 ![4, 0] := rfl
  have hC : C = WithLp.toLp 2 ![0, 3] := rfl
  have hnormA : ‖A‖ ^ 2 = 16 := by
    rw [hA, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hnormB : ‖B‖ ^ 2 = 16 := by
    rw [hB, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hnormC : ‖C‖ ^ 2 = 9 := by
    rw [hC, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp; norm_num
  have hnormz : ‖z‖ ^ 2 = 1 := by
    rw [hz, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp
  have hnormxz : ‖x - z‖ ^ 2 = 4 := by
    rw [hz, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp [x]; norm_num
  have hHz_eq := hookeEnergy_centroid_eq A B C
  have hHx_eq := hookeEnergy_eq_three_norm_sq_add A B C x
  have hHz : hookeEnergy A B C z = 38 := by
    rw [hHz_eq, hnormA, hnormB, hnormC, hnormz]; norm_num
  have hHx : hookeEnergy A B C x = 50 := by
    rw [hHx_eq, hHz, hnormxz]; norm_num
  have hpr_z : ‖z - z‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖z‖ ^ 2) = 40 := by
    rw [sub_self, norm_zero, hnormA, hnormB, hnormC, hnormz]; norm_num
  have hpr_x : ‖x - z‖ ^ 2 + (‖A‖ ^ 2 + ‖B‖ ^ 2 + ‖C‖ ^ 2 - ‖z‖ ^ 2) = 44 := by
    rw [hnormxz, hnormA, hnormB, hnormC, hnormz]; norm_num
  exact ⟨witness_not_collinear, hz, hHz, hpr_z, by rw [hHz, hpr_z]; norm_num, hHx, hpr_x,
    by rw [hHx, hpr_x]; norm_num, hHx_eq, hHz_eq⟩

/-! ### Section 2: Erratum 2 (`Spider3Leg_Jan12.tex:208–210`) — Remark 2 Betti & Morse Numbers -/

/-- **Erratum 2 counterexample (Cases 2.1 and 2.2)** (`Spider3Leg_Jan12.tex:208–209`): on both
`Plane` and `W := maxDiscWorkspace witnessA witnessB witnessC 10 10 10`, there are zero critical
points of Morse index `1` (`μ₁ = 0 ≠ 1`), while the unique critical point `centroid witnessA
witnessB witnessC` has Morse index `0 ≠ 1` (`μ₀ = 1`). -/
theorem erratum_remark2_maxDisc_morseIndex_counterexample :
    let A := witnessA; let B := witnessB; let C := witnessC
    let Z := centroid A B C
    let W := maxDiscWorkspace A B C 10 10 10
    Z ∈ interior W ∧
    {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) x = 1} = ∅ ∧
    Set.ncard {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) x = 1} = 0 ∧
    Set.ncard {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) x = 1} ≠ 1 ∧
    Set.ncard {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) x = 0} = 1 ∧
    TauCeti.morseIndex (hookeEnergy A B C) Z = 0 ∧
    TauCeti.morseIndex (hookeEnergy A B C) Z ≠ 1 ∧
    {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 1} = ∅ ∧
    Set.ncard {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 1} = 0 ∧
    Set.ncard {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 1} ≠ 1 ∧
    Set.ncard {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 0} = 1 ∧
    TauCeti.bettiNumber ℚ ↥W 0 = 1 ∧
    (∀ j ≥ 1, TauCeti.bettiNumber ℚ ↥W j = 0) := by
  intro A B C Z W
  have hH := witness_threeHoleHypothesis
  have hZ_int : Z ∈ interior W :=
    mem_interior_maxDiscWorkspace_iff.mpr ⟨hH.dist_ZA_lt, hH.dist_ZB_lt, hH.dist_ZC_lt⟩
  have hr1 := remark2_plane A B C
  have hr2 := remark2_maxDiscWorkspace hZ_int
  have hplane_set1 : {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) x = 1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, fderiv_hookeEnergy_eq_zero_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    rintro rfl; rw [hookeEnergy_morseIndex_centroid]; decide
  have hW_set1 : {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 1} = ∅ := by
    ext x
    simp only [Set.mem_ofPred_eq, fderiv_hookeEnergy_eq_zero_iff, Set.mem_empty_iff_false,
      iff_false, not_and]
    intro hx; rw [hx, hookeEnergy_morseIndex_centroid]; decide
  have hplane_nc1 : Set.ncard {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) x = 1} = 0 := by rw [hplane_set1, Set.ncard_empty]
  have hW_nc1 : Set.ncard {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 1} = 0 := by
    rw [hW_set1, Set.ncard_empty]
  have hplane_nc0 : Set.ncard {x : Plane | fderiv ℝ (hookeEnergy A B C) x = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) x = 0} = 1 := by rw [hr1.2.2.2.2.2 0, hr1.1]
  have hW_nc0 : Set.ncard {x : ↥W | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 0} = 1 := by
    rw [hr2.2.2.2.2.2.2 0, hr2.2.1]
  exact ⟨hZ_int, hplane_set1, hplane_nc1, by omega, hplane_nc0, hr1.2.2.2.2.1,
    by rw [hr1.2.2.2.2.1]; decide, hW_set1, hW_nc1, by omega, hW_nc0, hr2.2.1, hr2.2.2.1⟩

/-- **Erratum 2 counterexample (Case 2.3)** (`Spider3Leg_Jan12.tex:210`): on
`W₂ := threeHoleWorkspace witnessA witnessB witnessC 10 10 10 1 1 1`, the rational Betti
numbers are $b_0 = 1, b_1 = 3$, and $b_2 = 0 \ne 3$, matching the single interior index-`0` minimum
at `Z = centroid witnessA witnessB witnessC` ($\mu_0 = 1$), the three distinct boundary saddles on
the inner hole circles ($\mu_1 = 3$), and $\mu_2 = 0$. -/
theorem erratum_remark2_threeHole_betti_counterexample :
    let A := witnessA; let B := witnessB; let C := witnessC
    let Z := centroid A B C
    let W₂ := threeHoleWorkspace A B C 10 10 10 1 1 1
    let S_A := circleOppRayPoint A Z 1
    let S_B := circleOppRayPoint B Z 1
    let S_C := circleOppRayPoint C Z 1
    PathConnectedSpace ↥W₂ ∧
    TauCeti.bettiNumber ℚ ↥W₂ 0 = 1 ∧
    TauCeti.bettiNumber ℚ ↥W₂ 1 = 3 ∧
    TauCeti.bettiNumber ℚ ↥W₂ 2 = 0 ∧
    TauCeti.bettiNumber ℚ ↥W₂ 2 ≠ 3 ∧
    (∀ j ≥ 2, TauCeti.bettiNumber ℚ ↥W₂ j = 0) ∧
    Z ∈ interior W₂ ∧
    TauCeti.morseIndex (hookeEnergy A B C) Z = 0 ∧
    Set.ncard {x : ↥W₂ | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 0} = 1 ∧
    ({S_A, S_B, S_C} : Set Plane).ncard = 3 ∧
    S_A ∈ boundaryCircle A 1 ∩ W₂ ∧
    S_B ∈ boundaryCircle B 1 ∩ W₂ ∧
    S_C ∈ boundaryCircle C 1 ∩ W₂ ∧
    Set.ncard {x : ↥W₂ | fderiv ℝ (hookeEnergy A B C) (x : Plane) = 0 ∧
      TauCeti.morseIndex (hookeEnergy A B C) (x : Plane) = 2} = 0 := by
  intro A B C Z W₂ S_A S_B S_C
  have hb := witness_bettiNumber_threeHoleWorkspace
  rcases remark2_threeHoleWorkspace witness_threeHoleHypothesis with
    ⟨hpc, -, -, -, ⟨hZ_int, _, hZ_morse, _, hnc0⟩, ⟨hSA, hSB, hSC, _, _, _, _, _, _, hncS, _⟩, hge2⟩
  exact ⟨hpc, hb.1, hb.2.1, hb.2.2 2 (by omega), by rw [hb.2.2 2 (by omega)]; decide, hb.2.2,
    hZ_int, hZ_morse, hnc0.trans hb.1, hncS.trans hb.2.1, hSA, hSB, hSC,
    (hge2 2 (by omega)).trans (hb.2.2 2 (by omega))⟩

/-! ### Section 3: Erratum 3 (`Spider3Leg_Jan12.tex:285`) — Stationary Charge Exponent -/

/-- Literal printed third stationary charge $d_3^2 \mathcal{A}(\triangle ABX)$ from
`Spider3Leg_Jan12.tex` line 285 (exponent `2` instead of `3` on $d_3 = d(X, C)$). -/
noncomputable def printedStationaryCharge3 (A B C X : Plane) : ℝ :=
  dist X C ^ 2 * triangleArea A B X

/-- Exact defining formula for `printedStationaryCharge3`. -/
theorem printedStationaryCharge3_def (A B C X : Plane) :
    printedStationaryCharge3 A B C X = dist X C ^ 2 * triangleArea A B X := by
  rfl

/-- At any interior point $X$ of a planar triangle $\triangle ABC$ with $d(X, C) \ne 1$, replacing
$q_3^0 = d_3^3 \mathcal{A}_3$ by `printedStationaryCharge3 A B C X` ($d_3^2 \mathcal{A}_3$) yields
a nonzero Coulomb gradient and nonzero Fréchet derivative at $X$. -/
theorem coulombGradient_printedStationaryCharge3_ne_zero {A B C X : Plane}
    (tri : Affine.Triangle ℝ Plane) (htri : tri.points = ![A, B, C])
    (hX : X ∈ tri.interior) (hdC : dist X C ≠ 1) :
    coulombGradient A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
      (printedStationaryCharge3 A B C X) X ≠ 0 ∧
    fderiv ℝ (coulombPotential A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
      (printedStationaryCharge3 A B C X)) X ≠ 0 := by
  obtain ⟨_, _, hA3, _, hxA, hxB, hxC⟩ := subtriangle_areas_of_mem_interior tri htri hX
  have hgrad0 := coulombGradient_stationaryCharges tri htri hX
  have hne : coulombGradient A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
      (printedStationaryCharge3 A B C X) X ≠ 0 := by
    intro hgrad
    have hdiff :
        coulombGradient A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
            (printedStationaryCharge3 A B C X) X -
          coulombGradient A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
            (stationaryCharge3 A B C X) X =
          -((printedStationaryCharge3 A B C X - stationaryCharge3 A B C X) / dist X C ^ 3) •
            (X - C) := by
      simp only [coulombGradient_def, sub_div]; module
    rw [hgrad, hgrad0, sub_self, eq_comm, smul_eq_zero, neg_eq_zero, div_eq_zero_iff,
      sub_eq_zero, sub_eq_zero] at hdiff
    have hd_pos : 0 < dist X C := dist_pos.mpr hxC
    rcases hdiff with (hq | hpow) | hXC
    · rw [printedStationaryCharge3_def, stationaryCharge3_def] at hq
      have hsq : dist X C ^ 2 * 1 = dist X C ^ 2 * dist X C := by
        have h3 : dist X C ^ 3 = dist X C ^ 2 * dist X C := by ring
        nlinarith [hA3]
      exact hdC ((mul_left_cancel₀ (pow_ne_zero 2 hd_pos.ne') hsq).symm)
    · exact pow_ne_zero 3 hd_pos.ne' hpow
    · exact hxC hXC
  exact ⟨hne, by simpa [ne_eq, fderiv_coulombPotential_eq_zero_iff _ _ _ hxA hxB hxC] using hne⟩

private lemma unitModelEquilateral_spec :
    ∃ (A B C : Plane) (tri : Affine.Triangle ℝ Plane),
      IsRegularTriangle A B C 1 ∧ tri.points = ![A, B, C] := by
  let tri := EuclideanGeometry.modelEquilateralTriangle 1 one_pos
  have hd : ∀ {i j : Fin 3}, i ≠ j → dist (tri.points i) (tri.points j) = 1 :=
    fun hij ↦ EuclideanGeometry.dist_modelEquilateralTriangle_points one_pos hij
  exact ⟨tri.points 0, tri.points 1, tri.points 2, tri,
    isRegularTriangle_iff.mpr ⟨one_pos, hd (by decide), hd (by decide), hd (by decide)⟩,
    by ext i c; fin_cases i <;> rfl⟩

/-- **Erratum 3 counterexample** (`Spider3Leg_Jan12.tex:285`): on the unit equilateral triangle
`EuclideanGeometry.modelEquilateralTriangle 1 one_pos` at its incenter/centroid `X`, the printed
positive charges `(q₁⁰, q₂⁰, d₃² A₃)` fail to be stationary (`coulombGradient ≠ 0` and
`fderiv ≠ 0`), whereas `(q₁⁰, q₂⁰, q₃⁰)` with exponent `3` on `d₃` is stationary. -/
theorem erratum_stationaryCharge3_exponent_counterexample :
    ∃ (A B C X : Plane) (tri : Affine.Triangle ℝ Plane),
      IsRegularTriangle A B C 1 ∧
      tri.points = ![A, B, C] ∧
      X = centroid A B C ∧
      X = tri.incenter ∧
      X ∈ tri.interior ∧
      dist X A = 1 / Real.sqrt 3 ∧
      dist X B = 1 / Real.sqrt 3 ∧
      dist X C = 1 / Real.sqrt 3 ∧
      dist X C ≠ 1 ∧
      0 < triangleArea B C X ∧
      0 < triangleArea C A X ∧
      0 < triangleArea A B X ∧
      0 < stationaryCharge1 A B C X ∧
      0 < stationaryCharge2 A B C X ∧
      0 < printedStationaryCharge3 A B C X ∧
      0 < stationaryCharge3 A B C X ∧
      coulombGradient A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
        (printedStationaryCharge3 A B C X) X ≠ 0 ∧
      fderiv ℝ (coulombPotential A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
        (printedStationaryCharge3 A B C X)) X ≠ 0 ∧
      coulombGradient A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
        (stationaryCharge3 A B C X) X = 0 ∧
      fderiv ℝ (coulombPotential A B C (stationaryCharge1 A B C X) (stationaryCharge2 A B C X)
        (stationaryCharge3 A B C X)) X = 0 := by
  obtain ⟨A, B, C, tri, hreg, htri⟩ := unitModelEquilateral_spec
  let X := centroid A B C
  have hinc := hreg.centroid_eq_incenter tri htri
  have hint := hreg.centroid_mem_interior tri htri
  obtain ⟨hdA, hdB, hdC⟩ := hreg.dist_centroid
  have hdC_ne1 : dist X C ≠ 1 := by
    intro h1
    have hsq : (1 / Real.sqrt 3) ^ 2 = (1 : ℝ) ^ 2 := by rw [← hdC, h1]
    rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)] at hsq; norm_num at hsq
  obtain ⟨hA1, hA2, hA3, _, hxA, hxB, hxC⟩ := subtriangle_areas_of_mem_interior tri htri hint
  obtain ⟨hq1, hq2, hq3_true⟩ := stationaryCharge_pos_of_mem_interior tri htri hint
  have hq3_pr : 0 < printedStationaryCharge3 A B C X := by
    rw [printedStationaryCharge3_def]; exact mul_pos (pow_pos (dist_pos.mpr hxC) 2) hA3
  obtain ⟨hgrad_ne, hfd_ne⟩ :=
    coulombGradient_printedStationaryCharge3_ne_zero tri htri hint hdC_ne1
  have hgrad0 := coulombGradient_stationaryCharges tri htri hint
  have hfd0 : fderiv ℝ (coulombPotential A B C (stationaryCharge1 A B C X)
      (stationaryCharge2 A B C X) (stationaryCharge3 A B C X)) X = 0 :=
    (fderiv_coulombPotential_eq_zero_iff _ _ _ hxA hxB hxC).mpr hgrad0
  exact ⟨A, B, C, X, tri, hreg, htri, rfl, hinc, hint, hdA, hdB, hdC, hdC_ne1, hA1, hA2, hA3,
    hq1, hq2, hq3_pr, hq3_true, hgrad_ne, hfd_ne, hgrad0, hfd0⟩

/-! ### Section 4: Erratum 4 (`Spider3Leg_Jan12.tex:293`) — Trapping Hessian Formula -/

/-- Literal printed trapping Hessian formula from `Spider3Leg_Jan12.tex` line 293:
$-2\mathcal{A} + 9(\prod_{i=1}^3 \sin \alpha_i)(\sum_{i=1}^3 d_i^2 \mathcal{A}_i)$. -/
noncomputable def printedTrappingHessian (A B C X : Plane) : ℝ :=
  -2 * triangleArea A B C +
    9 * (Real.sin (EuclideanGeometry.angle B X C) *
      Real.sin (EuclideanGeometry.angle C X A) *
      Real.sin (EuclideanGeometry.angle A X B)) *
      (dist X A ^ 2 * triangleArea B C X +
        dist X B ^ 2 * triangleArea C A X +
        dist X C ^ 2 * triangleArea A B X)

/-- Exact defining formula for `printedTrappingHessian`. -/
theorem printedTrappingHessian_def (A B C X : Plane) :
    printedTrappingHessian A B C X =
      -2 * triangleArea A B C +
        9 * (Real.sin (EuclideanGeometry.angle B X C) *
          Real.sin (EuclideanGeometry.angle C X A) *
          Real.sin (EuclideanGeometry.angle A X B)) *
          (dist X A ^ 2 * triangleArea B C X +
            dist X B ^ 2 * triangleArea C A X +
            dist X C ^ 2 * triangleArea A B X) := by
  rfl

/-- Exact discrepancy between `printedTrappingHessian` and `trappingHessian`:
$h_{\mathrm{printed}}(X) = h(X) + 4\mathcal{A}^2 - 2\mathcal{A}$. -/
theorem printedTrappingHessian_eq_trappingHessian_add (A B C X : Plane) :
    printedTrappingHessian A B C X =
      trappingHessian A B C X + 4 * triangleArea A B C ^ 2 - 2 * triangleArea A B C := by
  rw [printedTrappingHessian_def, trappingHessian_def]
  ring

/-- Closed-form comparison of `printedTrappingHessian` and `trappingHessian` at the centroid of any
regular planar triangle of side $s > 0$. -/
theorem isRegularTriangle_printedTrappingHessian_centroid {A B C : Plane} {s : ℝ}
    (hreg : IsRegularTriangle A B C s) :
    printedTrappingHessian A B C (centroid A B C) =
        27 / 32 * s ^ 4 - Real.sqrt 3 / 2 * s ^ 2 ∧
      trappingHessian A B C (centroid A B C) = 3 / 32 * s ^ 4 := by
  have htrue := hreg.trappingHessian_centroid
  have hAtot := hreg.triangleArea_eq
  have hsqrt : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
  refine ⟨?_, htrue⟩
  rw [printedTrappingHessian_eq_trappingHessian_add, htrue, hAtot]
  calc
    3 / 32 * s ^ 4 + 4 * (Real.sqrt 3 / 4 * s ^ 2) ^ 2 - 2 * (Real.sqrt 3 / 4 * s ^ 2)
        = 3 / 32 * s ^ 4 + 1 / 4 * s ^ 4 * Real.sqrt 3 ^ 2 - Real.sqrt 3 / 2 * s ^ 2 := by ring
    _ = 27 / 32 * s ^ 4 - Real.sqrt 3 / 2 * s ^ 2 := by rw [hsqrt]; ring

/-- **Erratum 4 counterexample** (`Spider3Leg_Jan12.tex:293`): on the unit equilateral triangle
`EuclideanGeometry.modelEquilateralTriangle 1 one_pos` (`s = 1`) at its incenter/centroid `X`, the
printed trapping Hessian equals `27 / 32 - Real.sqrt 3 / 2 < 0`, whereas
`trappingHessian = 3 / 32 > 0`, `X ∈ trappingDomain A B C`, `X` is a nondegenerate Morse index-`0`
minimum with positive definite Hessian quadratic form, and twice the Hessian determinant equals
`3 / 32 ≠ printedTrappingHessian A B C X`. -/
theorem erratum_trappingHessian_counterexample :
    ∃ (A B C X : Plane) (tri : Affine.Triangle ℝ Plane),
      IsRegularTriangle A B C 1 ∧
      tri.points = ![A, B, C] ∧
      X = centroid A B C ∧
      X = tri.incenter ∧
      X ∈ tri.interior ∧
      printedTrappingHessian A B C X = 27 / 32 - Real.sqrt 3 / 2 ∧
      printedTrappingHessian A B C X < 0 ∧
      trappingHessian A B C X = 3 / 32 ∧
      0 < trappingHessian A B C X ∧
      X ∈ trappingDomain A B C ∧
      (let E₀ := coulombPotential A B C (stationaryCharge1 A B C X)
        (stationaryCharge2 A B C X) (stationaryCharge3 A B C X)
       TauCeti.IsNondegenerateCriticalPoint E₀ X ∧
       TauCeti.morseIndex E₀ X = 0 ∧
       (∀ v : Plane, v ≠ 0 → 0 < TauCeti.hessianQuadraticForm E₀ X v) ∧
       2 * LinearMap.det (TauCeti.hessianOperator E₀ X).toLinearMap = 3 / 32 ∧
       2 * LinearMap.det (TauCeti.hessianOperator E₀ X).toLinearMap ≠
         printedTrappingHessian A B C X) := by
  obtain ⟨A, B, C, tri, hreg, htri⟩ := unitModelEquilateral_spec
  let X := centroid A B C
  let E₀ := coulombPotential A B C (stationaryCharge1 A B C X)
    (stationaryCharge2 A B C X) (stationaryCharge3 A B C X)
  have hinc := hreg.centroid_eq_incenter tri htri
  have hint := hreg.centroid_mem_interior tri htri
  obtain ⟨hpr_eq, htrue_eq⟩ := isRegularTriangle_printedTrappingHessian_centroid hreg
  have hpr_eq1 : printedTrappingHessian A B C X = 27 / 32 - Real.sqrt 3 / 2 := by
    simpa [X] using hpr_eq
  have htrue_eq1 : trappingHessian A B C X = 3 / 32 := by simpa [X] using htrue_eq
  have hpr_neg : printedTrappingHessian A B C X < 0 := by
    rw [hpr_eq1, sub_neg]
    have hsq : (27 / 32 : ℝ) ^ 2 < (Real.sqrt 3 / 2) ^ 2 := by
      rw [div_pow, div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    exact (sq_lt_sq₀ (by norm_num) (by positivity)).mp hsq
  have htrue_pos : 0 < trappingHessian A B C X := by rw [htrue_eq1]; norm_num
  obtain ⟨hnd, hm0⟩ :=
    (trappingHessian_pos_iff_nondegenerate_morseIndex_zero tri htri hint).mp htrue_pos
  have hposDef := (trappingHessian_pos_iff_posDef tri htri hint).mp htrue_pos
  have hdet_eq : 2 * LinearMap.det (TauCeti.hessianOperator E₀ X).toLinearMap =
      trappingHessian A B C X := two_mul_det_hessianOperator_stationary tri htri hint
  have hdet_val : 2 * LinearMap.det (TauCeti.hessianOperator E₀ X).toLinearMap = 3 / 32 :=
    hdet_eq.trans htrue_eq1
  have hdet_ne : 2 * LinearMap.det (TauCeti.hessianOperator E₀ X).toLinearMap ≠
      printedTrappingHessian A B C X := by rw [hdet_eq]; linarith
  exact ⟨A, B, C, X, tri, hreg, htri, rfl, hinc, hint, hpr_eq1, hpr_neg, htrue_eq1, htrue_pos,
    hreg.centroid_mem_trappingDomain, hnd, hm0, hposDef, hdet_val, hdet_ne⟩

end Papers.arxiv_2301_09314
