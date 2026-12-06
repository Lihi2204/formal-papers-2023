module

/- Source paper attribution (adapted work):
   Adapted from: Swastik Kopparty and Vishvajeet N, "Extracting Mergers and Projections of
   Partitions", arXiv:2306.16915v1, https://arxiv.org/abs/2306.16915v1. Copyright (c) 2023
   Swastik Kopparty and Vishvajeet N, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without warranties (CC BY 4.0
   Section 5). Modifications: AI-generated Lean 4 formalization adapted from the preprint;
   no endorsement by the original authors is implied.
-/

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Tactic.Positivity

/-!
# Partitioning the Three-Dimensional Cube into Three Parts

Formalization of Section 6 (`partition-multiple.tex`) of Kopparty
and Vishvajeet N, *Extracting Mergers and Projections of Partitions* (`arXiv:2306.16915v1`).

## Main declarations

- `unitCube3`, `projXY`, `projYZ`, `projXZ`, `finProjXY`, `finProjYZ`, `finProjXZ`, `goldenRatioU`.
- `gr3Raw`, `gr3Raw_projXY_part2_gt`, `gr3Repaired`, `gr3Repaired_proj_volume_le` (`lem-gold-proj`).
- `set_intersection_identity`, `set_intersection_inequality`.
- `etaStar`, `etaStar_spec`, `etaStar_unique`, `exists_paper_eta_equation_gt_three_fourths`,
  `paper_opt_claim_counterexample`.
- `threePartSupport` (`3partsupport`), `slice_proj_X_lower`, `slice_proj_Y_lower`, `lambda_avg_le`,
  `qX_add_lambdaY_le_one`, `thm_three_part_cube_proj` (`thm-3-2-3parts`),
  `open_cover_three_part_cube_proj_subspace`, `open_cover_three_part_cube_proj`.

## Source correspondence

- Lines 18–36 (`defn-maj-GR`, `lem-gold-proj`, Figure 2): `gr3Raw`, `gr3Repaired`,
  `gr3Repaired_proj_volume_le`.
- Lines 43–357 (`3partsupport`, slice/optimization bounds, `thm-3-2-3parts`): `threePartSupport`,
  `slice_proj_X_lower`, `lambda_avg_le`, `qX_add_lambdaY_le_one`, `thm_three_part_cube_proj`.
- Lines 380–386 (open 3-cover corollary): `open_cover_three_part_cube_proj_subspace`,
  `open_cover_three_part_cube_proj`.
-/

public section

namespace Papers.arxiv_2306_16915.CubePartitionThree

section CubesAndGoldenRatio

/-- The three-dimensional unit cube `[0, 1]^3` in `Fin 3 → ℝ`. -/
@[expose, nolint defsWithUnderscore]
def unitCube3 : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Icc (0 : ℝ) 1)
/-- The axis-parallel `XY`-projection of a subset of `Fin 3 → ℝ`. -/
@[nolint defsWithUnderscore]
def projXY (S : Set (Fin 3 → ℝ)) : Set (Fin 2 → ℝ) := (fun x i ↦ if i = 0 then x 0 else x 1) '' S
/-- The axis-parallel `YZ`-projection of a subset of `Fin 3 → ℝ`. -/
@[nolint defsWithUnderscore]
def projYZ (S : Set (Fin 3 → ℝ)) : Set (Fin 2 → ℝ) := (fun x i ↦ if i = 0 then x 1 else x 2) '' S
/-- The axis-parallel `XZ`-projection of a subset of `Fin 3 → ℝ`. -/
@[nolint defsWithUnderscore]
def projXZ (S : Set (Fin 3 → ℝ)) : Set (Fin 2 → ℝ) := (fun x i ↦ if i = 0 then x 0 else x 2) '' S
private lemma mem_proj_aux {S : Set (Fin 3 → ℝ)} {i j : Fin 3} {p : Fin 2 → ℝ} :
    p ∈ (fun x k ↦ if k = 0 then x i else x j) '' S ↔ ∃ x ∈ S, x i = p 0 ∧ x j = p 1 :=
  ⟨fun ⟨x, hx, he⟩ ↦ ⟨x, hx, by simpa using congrFun he 0, by simpa using congrFun he 1⟩,
    fun ⟨x, hx, h0, h1⟩ ↦ ⟨x, hx, funext fun k ↦ by fin_cases k <;> simp [h0, h1]⟩⟩

/-- Membership characterization for `projXY`. -/
@[simp] lemma mem_projXY_iff {S : Set (Fin 3 → ℝ)} {p : Fin 2 → ℝ} :
    p ∈ projXY S ↔ ∃ x ∈ S, x 0 = p 0 ∧ x 1 = p 1 := mem_proj_aux
/-- Membership characterization for `projYZ`. -/
@[simp] lemma mem_projYZ_iff {S : Set (Fin 3 → ℝ)} {p : Fin 2 → ℝ} :
    p ∈ projYZ S ↔ ∃ x ∈ S, x 1 = p 0 ∧ x 2 = p 1 := mem_proj_aux
/-- Membership characterization for `projXZ`. -/
@[simp] lemma mem_projXZ_iff {S : Set (Fin 3 → ℝ)} {p : Fin 2 → ℝ} :
    p ∈ projXZ S ↔ ∃ x ∈ S, x 0 = p 0 ∧ x 2 = p 1 := mem_proj_aux
/-- The discrete `XY`-projection of a subset of `Fin N × Fin N × Fin N`. -/
@[nolint defsWithUnderscore]
def finProjXY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  S.image (fun p ↦ (p.1, p.2.1))
/-- The discrete `YZ`-projection of a subset of `Fin N × Fin N × Fin N`. -/
@[nolint defsWithUnderscore]
def finProjYZ {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  S.image (fun p ↦ (p.2.1, p.2.2))
/-- The discrete `XZ`-projection of a subset of `Fin N × Fin N × Fin N`. -/
@[nolint defsWithUnderscore]
def finProjXZ {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) : Finset (Fin N × Fin N) :=
  S.image (fun p ↦ (p.1, p.2.2))
/-- Membership characterization for `finProjXY`. -/
@[simp] lemma mem_finProjXY {N : ℕ} {S : Finset (Fin N × Fin N × Fin N)} {x y : Fin N} :
    (x, y) ∈ finProjXY S ↔ ∃ z : Fin N, (x, y, z) ∈ S := by simp [finProjXY]
/-- Membership characterization for `finProjYZ`. -/
@[simp] lemma mem_finProjYZ {N : ℕ} {S : Finset (Fin N × Fin N × Fin N)} {y z : Fin N} :
    (y, z) ∈ finProjYZ S ↔ ∃ x : Fin N, (x, y, z) ∈ S := by simp [finProjYZ]
/-- Membership characterization for `finProjXZ`. -/
@[simp] lemma mem_finProjXZ {N : ℕ} {S : Finset (Fin N × Fin N × Fin N)} {x z : Fin N} :
    (x, z) ∈ finProjXZ S ↔ ∃ y : Fin N, (x, y, z) ∈ S := by simp [finProjXZ]
/-- The reciprocal golden ratio `u = (sqrt 5 - 1) / 2`, the positive root of `u^2 + u = 1`. -/
@[expose, nolint defsWithUnderscore] noncomputable def goldenRatioU : ℝ := (Real.sqrt 5 - 1) / 2
/-- The golden ratio satisfies `goldenRatioU^2 + goldenRatioU = 1`. -/
theorem goldenRatioU_sq_add : goldenRatioU ^ 2 + goldenRatioU = 1 := by
  rw [goldenRatioU]; have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num); nlinarith

/-- The golden ratio `goldenRatioU` is strictly positive. -/
theorem goldenRatioU_pos : 0 < goldenRatioU := by
  have := Real.sqrt_one ▸ Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (1 : ℝ) < 5)
  rw [goldenRatioU]; linarith
/-- The golden ratio `goldenRatioU` is strictly less than `1`. -/
theorem goldenRatioU_lt_one : goldenRatioU < 1 := by
  have := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3) ▸
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (5 : ℝ) < 3 ^ 2)
  rw [goldenRatioU]; linarith
/-- `1 / 2 < goldenRatioU`. -/
theorem half_lt_goldenRatioU : (1 / 2 : ℝ) < goldenRatioU := by
  have := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2) ▸
    Real.sqrt_lt_sqrt (by norm_num) (by norm_num : (2 : ℝ) ^ 2 < 5)
  rw [goldenRatioU]; linarith
/-- Upper bound `goldenRatioU ≤ 0.619`. -/
theorem goldenRatioU_le : goldenRatioU ≤ (0.619 : ℝ) := by
  have := Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2.238) ▸
    Real.sqrt_le_sqrt (by norm_num : (5 : ℝ) ≤ 2.238 ^ 2)
  rw [goldenRatioU]; linarith

end CubesAndGoldenRatio

section GoldenRatioScheme

private def box2 (s0 s1 : Set ℝ) : Set (Fin 2 → ℝ) :=
  Set.pi Set.univ (fun i ↦ if i = 0 then s0 else s1)
@[simp] private lemma mem_box2_iff {s0 s1 : Set ℝ} {p : Fin 2 → ℝ} :
    p ∈ box2 s0 s1 ↔ p 0 ∈ s0 ∧ p 1 ∈ s1 := by simp [box2, Fin.forall_fin_two]
private lemma volume_box2_ofReal {s0 s1 : Set ℝ} {l0 l1 : ℝ}
    (hs0 : MeasureTheory.volume s0 = ENNReal.ofReal l0)
    (hs1 : MeasureTheory.volume s1 = ENNReal.ofReal l1) (hl0 : 0 ≤ l0) :
    MeasureTheory.volume (box2 s0 s1) = ENNReal.ofReal (l0 * l1) := by
  rw [box2, MeasureTheory.volume_pi_pi, Fin.prod_univ_two]
  simp [hs0, hs1, ← ENNReal.ofReal_mul hl0]
private lemma measurableSet_box2 {s0 s1 : Set ℝ}
    (hs0 : MeasurableSet s0) (hs1 : MeasurableSet s1) : MeasurableSet (box2 s0 s1) := by
  refine MeasurableSet.univ_pi fun i ↦ ?_; fin_cases i <;> simp [hs0, hs1]
private lemma volume_box2_sdiff {s0 s1 t0 t1 : Set ℝ} {A B : ℝ}
    (hsub : box2 s0 s1 ⊆ box2 t0 t1) (hs0 : MeasurableSet s0) (hs1 : MeasurableSet s1)
    (hvt : MeasureTheory.volume (box2 t0 t1) = ENNReal.ofReal A)
    (hvs : MeasureTheory.volume (box2 s0 s1) = ENNReal.ofReal B) (hB : 0 ≤ B) :
    MeasureTheory.volume (box2 t0 t1 \ box2 s0 s1) = ENNReal.ofReal (A - B) := by
  have hfin : MeasureTheory.volume (box2 s0 s1) ≠ ⊤ := by rw [hvs]; exact ENNReal.ofReal_ne_top
  rw [MeasureTheory.measure_sdiff hsub (measurableSet_box2 hs0 hs1).nullMeasurableSet hfin,
    hvt, hvs, ENNReal.ofReal_sub A hB]

/-- Literal piecewise formula for `GR_3` as written in `defn-maj-GR` (`partition-multiple.tex`). -/
@[expose, nolint defsWithUnderscore] noncomputable def gr3Raw (x : Fin 3 → ℝ) : Fin 3 :=
  if |x 0| > goldenRatioU ∧ |x 1| > goldenRatioU then 0
  else if |x 0| ≤ goldenRatioU ∧ |x 1| ≤ goldenRatioU ∧ |x 2| ≤ (1 / 2 : ℝ) then 1
  else 2

/-- Disproof of `lem-gold-proj` for `gr3Raw`: the `XY`-projection of part `2` on `[0, 1]^3`
has area `1 - (1 - u)^2 > 0.619`. -/
theorem gr3Raw_projXY_part2_gt :
    MeasureTheory.volume (projXY {x ∈ unitCube3 | gr3Raw x = 2}) =
      ENNReal.ofReal (1 - (1 - goldenRatioU) ^ 2) ∧
    (0.619 : ℝ) < 1 - (1 - goldenRatioU) ^ 2 := by
  have hu0 := goldenRatioU_pos; have hu1 := goldenRatioU_lt_one
  have heq : projXY {x ∈ unitCube3 | gr3Raw x = 2} = box2 (Set.Icc 0 1) (Set.Icc 0 1) \
      box2 (Set.Ioc goldenRatioU 1) (Set.Ioc goldenRatioU 1) := by
    ext p; simp only [mem_projXY_iff, Set.mem_sdiff, mem_box2_iff, Set.mem_Icc, Set.mem_Ioc,
      Set.mem_ofPred_eq, unitCube3, Set.mem_pi, Set.mem_univ, forall_true_left]
    constructor
    · rintro ⟨x, ⟨hx, hraw⟩, hx0, hx1⟩; rw [← hx0, ← hx1]; refine ⟨⟨hx 0, hx 1⟩, fun ⟨h0, h1⟩ ↦ ?_⟩
      simp [gr3Raw, abs_of_nonneg (hx 0).1, abs_of_nonneg (hx 1).1, h0.1, h1.1] at hraw
    · rintro ⟨⟨hp0, hp1⟩, hnot⟩
      refine ⟨fun i ↦ if i = 0 then p 0 else if i = 1 then p 1 else 1, ⟨?_, ?_⟩, rfl, rfl⟩
      · intro i; fin_cases i <;> simp [hp0, hp1]
      · have hnot01 : ¬(goldenRatioU < |p 0| ∧ goldenRatioU < |p 1|) := by
          rw [abs_of_nonneg hp0.1, abs_of_nonneg hp1.1]
          exact fun ⟨h0, h1⟩ ↦ hnot ⟨⟨h0, hp0.2⟩, ⟨h1, hp1.2⟩⟩
        simp only [gr3Raw, gt_iff_lt, Fin.reduceEq, ↓reduceIte, hnot01]
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2.2 (by norm_num)]
  refine ⟨heq ▸ volume_box2_sdiff (fun p hp ↦ by
      simp only [mem_box2_iff, Set.mem_Ioc, Set.mem_Icc] at hp ⊢
      exact ⟨⟨(hu0.trans hp.1.1).le, hp.1.2⟩, ⟨(hu0.trans hp.2.1).le, hp.2.2⟩⟩)
    measurableSet_Ioc measurableSet_Ioc
    (volume_box2_ofReal (l0 := 1) (l1 := 1) (by simp) (by simp) (by norm_num) |>.trans
      (by norm_num))
    (volume_box2_ofReal (l0 := 1 - goldenRatioU) (l1 := 1 - goldenRatioU) Real.volume_Ioc
      Real.volume_Ioc (sub_nonneg.mpr hu1.le) |>.trans (by rw [sq])) (sq_nonneg _), ?_⟩
  have hle := goldenRatioU_le; have hsq := goldenRatioU_sq_add; nlinarith

/-- Repaired golden-ratio partition of `[0, 1]^3` corresponding to Figure 2 of Section 6. -/
@[expose, nolint defsWithUnderscore] noncomputable def gr3Repaired (x : Fin 3 → ℝ) : Fin 3 :=
  if 1 - goldenRatioU < x 0 ∧ x 2 ≤ goldenRatioU then 0
  else if ¬(1 - goldenRatioU < x 0 ∧ x 2 ≤ goldenRatioU) ∧ x 1 ≤ (1 / 2 : ℝ) then 1
  else 2

private lemma gr3Repaired_spec (x : Fin 3 → ℝ) :
    (gr3Repaired x = 0 → 1 - goldenRatioU < x 0 ∧ x 2 ≤ goldenRatioU) ∧
    (gr3Repaired x = 1 → ¬(1 - goldenRatioU < x 0 ∧ x 2 ≤ goldenRatioU) ∧ x 1 ≤ (1 / 2 : ℝ)) ∧
    (gr3Repaired x = 2 → ¬(1 - goldenRatioU < x 0 ∧ x 2 ≤ goldenRatioU) ∧ (1 / 2 : ℝ) < x 1) := by
  simp only [gr3Repaired]; split_ifs with h0 h1
  · exact ⟨fun _ ↦ h0, fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun _ ↦ h1, fun h ↦ absurd h (by decide)⟩
  · exact ⟨fun h ↦ absurd h (by decide), fun h ↦ absurd h (by decide),
      fun _ ↦ ⟨h0, lt_of_not_ge fun hle ↦ h1 ⟨h0, hle⟩⟩⟩

private lemma volume_proj_le_of_subset_box2 {S : Set (Fin 2 → ℝ)} {s0 s1 : Set ℝ} {l0 l1 u : ℝ}
    (hsub : S ⊆ box2 s0 s1) (hs0 : MeasureTheory.volume s0 = ENNReal.ofReal l0)
    (hs1 : MeasureTheory.volume s1 = ENNReal.ofReal l1) (hl0 : 0 ≤ l0) (hle : l0 * l1 ≤ u) :
    MeasureTheory.volume S ≤ ENNReal.ofReal u := (MeasureTheory.measure_mono hsub).trans
    ((volume_box2_ofReal hs0 hs1 hl0).trans_le (ENNReal.ofReal_le_ofReal hle))

/-- Repaired `lem-gold-proj`: every `2`-dimensional axis-parallel projection of every part of
`gr3Repaired` on `[0, 1]^3` has area at most `goldenRatioU ≤ 0.619`. -/
theorem gr3Repaired_proj_volume_le (k : Fin 3) :
    MeasureTheory.volume (projXY {x ∈ unitCube3 | gr3Repaired x = k}) ≤
      ENNReal.ofReal goldenRatioU ∧
    MeasureTheory.volume (projYZ {x ∈ unitCube3 | gr3Repaired x = k}) ≤
      ENNReal.ofReal goldenRatioU ∧
    MeasureTheory.volume (projXZ {x ∈ unitCube3 | gr3Repaired x = k}) ≤
      ENNReal.ofReal goldenRatioU ∧ goldenRatioU ≤ (0.619 : ℝ) := by
  have hu0 := goldenRatioU_pos; have hu1 := goldenRatioU_lt_one; have hu_sq := goldenRatioU_sq_add
  have hvIcc : ∀ b : ℝ, MeasureTheory.volume (Set.Icc (0 : ℝ) b) = ENNReal.ofReal b :=
    fun b ↦ by rw [Real.volume_Icc, sub_zero]
  have hv1u : MeasureTheory.volume (Set.Ioc (1 - goldenRatioU) 1) = ENNReal.ofReal goldenRatioU :=
    by rw [Real.volume_Ioc, show (1 : ℝ) - (1 - goldenRatioU) = goldenRatioU by ring]
  have hvh2 : MeasureTheory.volume (Set.Ioc (1 / 2 : ℝ) 1) = ENNReal.ofReal (1 / 2) := by
    rw [Real.volume_Ioc]; norm_num
  have hmem : ∀ {x : Fin 3 → ℝ}, x ∈ unitCube3 → ∀ i, x i ∈ Set.Icc (0 : ℝ) 1 :=
    fun hx i ↦ hx i (Set.mem_univ _)
  have hxy_le : ∀ {m : Fin 3} {s0 s1 : Set ℝ} {l0 l1 : ℝ},
      MeasureTheory.volume s0 = ENNReal.ofReal l0 →
      MeasureTheory.volume s1 = ENNReal.ofReal l1 → 0 ≤ l0 → l0 * l1 ≤ goldenRatioU →
      (∀ x ∈ unitCube3, gr3Repaired x = m → x 0 ∈ s0 ∧ x 1 ∈ s1) →
      MeasureTheory.volume (projXY {x ∈ unitCube3 | gr3Repaired x = m}) ≤
        ENNReal.ofReal goldenRatioU := fun hs0 hs1 hl0 hle h ↦
    volume_proj_le_of_subset_box2 (fun _ hp ↦ by
      rw [mem_projXY_iff] at hp; rcases hp with ⟨x, ⟨hx, hr⟩, hx0, hx1⟩
      rw [mem_box2_iff, ← hx0, ← hx1]; exact h x hx hr) hs0 hs1 hl0 hle
  have hyz_le : ∀ {m : Fin 3} {s0 s1 : Set ℝ} {l0 l1 : ℝ},
      MeasureTheory.volume s0 = ENNReal.ofReal l0 →
      MeasureTheory.volume s1 = ENNReal.ofReal l1 → 0 ≤ l0 → l0 * l1 ≤ goldenRatioU →
      (∀ x ∈ unitCube3, gr3Repaired x = m → x 1 ∈ s0 ∧ x 2 ∈ s1) →
      MeasureTheory.volume (projYZ {x ∈ unitCube3 | gr3Repaired x = m}) ≤
        ENNReal.ofReal goldenRatioU := fun hs0 hs1 hl0 hle h ↦
    volume_proj_le_of_subset_box2 (fun _ hp ↦ by
      rw [mem_projYZ_iff] at hp; rcases hp with ⟨x, ⟨hx, hr⟩, hx1, hx2⟩
      rw [mem_box2_iff, ← hx1, ← hx2]; exact h x hx hr) hs0 hs1 hl0 hle
  have hxz_not : ∀ m : Fin 3,
      (∀ x, gr3Repaired x = m → ¬(1 - goldenRatioU < x 0 ∧ x 2 ≤ goldenRatioU)) →
      MeasureTheory.volume (projXZ {x ∈ unitCube3 | gr3Repaired x = m}) ≤
        ENNReal.ofReal goldenRatioU := fun m hm ↦ by
    have hv := volume_box2_sdiff (s0 := Set.Ioc (1 - goldenRatioU) 1) (s1 := Set.Icc 0 goldenRatioU)
      (t0 := Set.Icc 0 1) (t1 := Set.Icc 0 1) (A := 1) (B := goldenRatioU * goldenRatioU)
      (fun p hp ↦ by
        simp only [mem_box2_iff, Set.mem_Ioc, Set.mem_Icc] at hp ⊢
        exact ⟨⟨by linarith, hp.1.2⟩, ⟨hp.2.1, hp.2.2.trans hu1.le⟩⟩)
      measurableSet_Ioc measurableSet_Icc
      (volume_box2_ofReal (hvIcc 1) (hvIcc 1) (by norm_num) |>.trans (by norm_num))
      (volume_box2_ofReal hv1u (hvIcc goldenRatioU) hu0.le) (mul_nonneg hu0.le hu0.le)
    rw [show 1 - goldenRatioU * goldenRatioU = goldenRatioU by nlinarith] at hv
    rw [← hv]; refine MeasureTheory.measure_mono fun _ hp ↦ ?_
    rw [mem_projXZ_iff] at hp; rcases hp with ⟨x, ⟨hx, hrep⟩, hx0, hx2⟩
    rw [Set.mem_sdiff, mem_box2_iff, mem_box2_iff, ← hx0, ← hx2]
    exact ⟨⟨hmem hx 0, hmem hx 2⟩, fun ⟨⟨h0, _⟩, ⟨_, h2⟩⟩ ↦ hm x hrep ⟨h0, h2⟩⟩
  have hu_half := half_lt_goldenRatioU
  fin_cases k
  · exact ⟨hxy_le hv1u (hvIcc 1) hu0.le (by nlinarith) fun x hx h ↦
        ⟨⟨((gr3Repaired_spec x).1 h).1, (hmem hx 0).2⟩, hmem hx 1⟩,
      hyz_le (hvIcc 1) (hvIcc goldenRatioU) (by norm_num) (by nlinarith) fun x hx h ↦
        ⟨hmem hx 1, ⟨(hmem hx 2).1, ((gr3Repaired_spec x).1 h).2⟩⟩,
      volume_proj_le_of_subset_box2 (fun _ hp ↦ by
        rw [mem_projXZ_iff] at hp; rcases hp with ⟨x, ⟨hx, hr⟩, hx0, hx2⟩
        rw [mem_box2_iff, ← hx0, ← hx2]; have hs := (gr3Repaired_spec x).1 hr
        exact ⟨⟨hs.1, (hmem hx 0).2⟩, ⟨(hmem hx 2).1, hs.2⟩⟩)
        hv1u (hvIcc goldenRatioU) hu0.le (by nlinarith), goldenRatioU_le⟩
  · exact ⟨hxy_le (hvIcc 1) (hvIcc (1 / 2)) (by norm_num) (by linarith) fun x hx h ↦
        ⟨hmem hx 0, ⟨(hmem hx 1).1, ((gr3Repaired_spec x).2.1 h).2⟩⟩,
      hyz_le (hvIcc (1 / 2)) (hvIcc 1) (by norm_num) (by linarith) fun x hx h ↦
        ⟨⟨(hmem hx 1).1, ((gr3Repaired_spec x).2.1 h).2⟩, hmem hx 2⟩,
      hxz_not 1 fun x h ↦ ((gr3Repaired_spec x).2.1 h).1, goldenRatioU_le⟩
  · exact ⟨hxy_le (hvIcc 1) hvh2 (by norm_num) (by linarith) fun x hx h ↦
        ⟨hmem hx 0, ⟨((gr3Repaired_spec x).2.2 h).2, (hmem hx 1).2⟩⟩,
      hyz_le hvh2 (hvIcc 1) (by norm_num) (by linarith) fun x hx h ↦
        ⟨⟨((gr3Repaired_spec x).2.2 h).2, (hmem hx 1).2⟩, hmem hx 2⟩,
      hxz_not 2 fun x h ↦ ((gr3Repaired_spec x).2.2 h).1, goldenRatioU_le⟩

end GoldenRatioScheme

section SetIntersection

/-- Exact identity underlying the set intersection inequality for three sets covering `T`. -/
theorem set_intersection_identity {α : Type*} [DecidableEq α] (U V W T : Finset α)
    (hT : U ∪ V ∪ W = T) :
    U.card + V.card + W.card + ((U \ (V ∪ W)).card + (V \ (W ∪ U)).card + (W \ (U ∪ V)).card) =
    2 * T.card + (U ∩ V ∩ W).card := by
  have cs : ∀ S : Finset α, S ⊆ T → S.card = ∑ x ∈ T, if x ∈ S then (1 : ℕ) else 0 := fun S h ↦
    by rw [← Finset.sum_filter, Finset.filter_mem_eq_inter, Finset.inter_eq_right.mpr h,
      Finset.card_eq_sum_ones]
  have hU : U ⊆ T := hT ▸ Finset.subset_union_left.trans Finset.subset_union_left
  have hV : V ⊆ T := hT ▸ Finset.subset_union_right.trans Finset.subset_union_left
  have hW : W ⊆ T := hT ▸ Finset.subset_union_right
  rw [cs U hU, cs V hV, cs W hW, cs _ (Finset.sdiff_subset.trans hU),
    cs _ (Finset.sdiff_subset.trans hV), cs _ (Finset.sdiff_subset.trans hW),
    cs _ (Finset.inter_subset_left.trans (Finset.inter_subset_left.trans hU)),
    Finset.card_eq_sum_ones, Finset.mul_sum]; simp only [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun x hx ↦ ?_
  have hx' : x ∈ U ∨ x ∈ V ∨ x ∈ W := by simpa only [← hT, Finset.mem_union, or_assoc] using hx
  by_cases hxU : x ∈ U <;> by_cases hxV : x ∈ V <;> by_cases hxW : x ∈ W <;>
    simp [hxU, hxV, hxW] at hx' ⊢

/-- Set intersection inequality of Section 6 for `U ∪ V ∪ W = T`. -/
theorem set_intersection_inequality {α : Type*} [DecidableEq α] (U V W T : Finset α)
    (hT : U ∪ V ∪ W = T) :
    2 * T.card - ((U \ (V ∪ W)).card + (V \ (W ∪ U)).card + (W \ (U ∪ V)).card) +
      (U ∩ V ∩ W).card ≤ U.card + V.card + W.card := by
  have hid := set_intersection_identity U V W T hT
  have hd : ∀ A B C : Finset α, Disjoint (A \ (B ∪ C)) (B \ (C ∪ A)) := fun A B C ↦
    Finset.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [Finset.mem_sdiff, Finset.mem_union] at h1 h2; exact h2.2 (Or.inr h1.1)
  have hle : (U \ (V ∪ W)).card + (V \ (W ∪ U)).card + (W \ (U ∪ V)).card ≤ T.card := by
    rw [← Finset.card_union_of_disjoint (hd U V W), ← Finset.card_union_of_disjoint
      (Finset.disjoint_union_left.2 ⟨(hd W U V).symm, hd V W U⟩)]
    exact Finset.card_le_card fun _ hx ↦ by
      rw [← hT]; simp only [Finset.mem_union, Finset.mem_sdiff] at hx ⊢; tauto
  omega

end SetIntersection

section ThresholdAndCounterexamples

private noncomputable def etaObj (η : ℝ) : ℝ :=
  (3 * η - 1) + (2 - 3 * η) * (2 * η + (2 - 2 * Real.sqrt (1 - η)) - 1) - (4 - 6 * η)

private lemma etaObj_strictMonoOn : StrictMonoOn etaObj (Set.Icc (0.5 : ℝ) 0.6) := by
  intro x hx y hy hxy
  have hprod := mul_lt_mul' (by linarith : 2 - 3 * y ≤ 2 - 3 * x)
    (Real.sqrt_lt_sqrt (by linarith [hy.2] : 0 ≤ 1 - y) (by linarith : 1 - y < 1 - x))
    (Real.sqrt_nonneg (1 - y)) (by linarith [hx.2] : 0 < 2 - 3 * x)
  have hfx : etaObj x = (-6 * x ^ 2 + 10 * x - 3) - 2 * ((2 - 3 * x) * Real.sqrt (1 - x)) := by
    simp only [etaObj]; ring
  have hfy : etaObj y = (-6 * y ^ 2 + 10 * y - 3) - 2 * ((2 - 3 * y) * Real.sqrt (1 - y)) := by
    simp only [etaObj]; ring
  nlinarith [hx.1, hy.2]

/-- Existence of a root in `[0.5237, 0.524]` of the repaired threshold equation. -/
theorem exists_etaStar :
    ∃ η ∈ Set.Icc (0.5237 : ℝ) 0.524,
      (3 * η - 1) + (2 - 3 * η) * (2 * η + (2 - 2 * Real.sqrt (1 - η)) - 1) = 4 - 6 * η := by
  have hlt : etaObj (0.5237 : ℝ) < 0 := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 0.5237)
    have hp := Real.sqrt_nonneg (1 - (0.5237 : ℝ))
    have hb : 0.6901 < Real.sqrt (1 - (0.5237 : ℝ)) := by nlinarith
    simp only [etaObj]; nlinarith
  have hgt : 0 < etaObj (0.524 : ℝ) := by
    have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 0.524)
    have hp := Real.sqrt_nonneg (1 - (0.524 : ℝ))
    have hb : Real.sqrt (1 - (0.524 : ℝ)) < 0.69 := by nlinarith
    simp only [etaObj]; nlinarith
  obtain ⟨η, hη, heq⟩ := intermediate_value_Icc (by norm_num : (0.5237 : ℝ) ≤ 0.524)
    (Continuous.continuousOn (by unfold etaObj; fun_prop)) ⟨hlt.le, hgt.le⟩
  exact ⟨η, hη, by simp only [etaObj] at heq; linarith⟩

/-- Repaired three-part cube-projection threshold `etaStar`, the unique root in `[0.5, 0.6]` of
`(3 * η - 1) + (2 - 3 * η) * (2 * η + (2 - 2 * sqrt (1 - η)) - 1) = 4 - 6 * η`. -/
@[expose, nolint defsWithUnderscore]
noncomputable def etaStar : ℝ := Classical.choose exists_etaStar
/-- Lower bound `0.5237 ≤ etaStar`. -/
theorem etaStar_ge : (0.5237 : ℝ) ≤ etaStar := (Classical.choose_spec exists_etaStar).1.1
/-- Upper bound `etaStar ≤ 0.524`. -/
theorem etaStar_le : etaStar ≤ (0.524 : ℝ) := (Classical.choose_spec exists_etaStar).1.2
/-- Membership `etaStar ∈ [0.5, 0.6]`. -/
theorem etaStar_mem_Icc : etaStar ∈ Set.Icc (0.5 : ℝ) 0.6 :=
  ⟨by linarith [etaStar_ge], by linarith [etaStar_le]⟩
/-- Defining equation for `etaStar`. -/
theorem etaStar_spec :
    (3 * etaStar - 1) +
      (2 - 3 * etaStar) * (2 * etaStar + (2 - 2 * Real.sqrt (1 - etaStar)) - 1) =
    4 - 6 * etaStar := (Classical.choose_spec exists_etaStar).2
/-- Uniqueness of `etaStar` as a root in `[0.5, 0.6]`. -/
theorem etaStar_unique {η : ℝ} (hη : η ∈ Set.Icc (0.5 : ℝ) 0.6)
    (heq : (3 * η - 1) +
      (2 - 3 * η) * (2 * η + (2 - 2 * Real.sqrt (1 - η)) - 1) = 4 - 6 * η) :
    η = etaStar :=
  etaObj_strictMonoOn.injOn hη etaStar_mem_Icc (by simp only [etaObj]; linarith [etaStar_spec])

private lemma open_cover_counterexample_lt075 :
    ∃ A B C : Set (Fin 3 → ℝ), IsOpen A ∧ IsOpen B ∧ IsOpen C ∧ unitCube3 ⊆ A ∪ B ∪ C ∧
      (∀ S ∈ ([A, B, C] : List (Set (Fin 3 → ℝ))),
        MeasureTheory.volume (projXY S) < ENNReal.ofReal (0.75 : ℝ) ∧
        MeasureTheory.volume (projYZ S) < ENNReal.ofReal (0.75 : ℝ) ∧
        MeasureTheory.volume (projXZ S) < ENNReal.ofReal (0.75 : ℝ)) := by
  let cubeBox : Set (Fin 3 → ℝ) := Set.pi Set.univ (fun _ : Fin 3 ↦ Set.Ioo (-0.01 : ℝ) 1.01)
  let A : Set (Fin 3 → ℝ) :=
    cubeBox ∩ {x : Fin 3 → ℝ | 1 - goldenRatioU - 0.01 < x 0 ∧ x 2 < goldenRatioU + 0.01}
  let B : Set (Fin 3 → ℝ) := cubeBox ∩
    ({x : Fin 3 → ℝ | x 0 < 1 - goldenRatioU ∨ goldenRatioU < x 2} ∩ {x : Fin 3 → ℝ | x 1 < 0.51})
  let C : Set (Fin 3 → ℝ) := cubeBox ∩
    ({x : Fin 3 → ℝ | x 0 < 1 - goldenRatioU ∨ goldenRatioU < x 2} ∩ {x : Fin 3 → ℝ | 0.49 < x 1})
  have hopen_or : IsOpen {x : Fin 3 → ℝ | x 0 < 1 - goldenRatioU ∨ goldenRatioU < x 2} :=
    (isOpen_lt (continuous_apply 0) continuous_const).union
      (isOpen_lt continuous_const (continuous_apply 2))
  have hcube_open : IsOpen cubeBox := isOpen_set_pi Set.finite_univ fun _ _ ↦ isOpen_Ioo
  have hcover : unitCube3 ⊆ A ∪ B ∪ C := fun x hx ↦ by
    simp only [unitCube3, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc] at hx
    have hxb : x ∈ cubeBox := fun i _ ↦ ⟨by linarith [(hx i).1], by linarith [(hx i).2]⟩
    by_cases hxz : x 0 < 1 - goldenRatioU ∨ goldenRatioU < x 2
    · by_cases hx1 : x 1 < 0.51
      · exact Or.inl (Or.inr ⟨hxb, hxz, hx1⟩)
      · exact Or.inr ⟨hxb, hxz, (show (0.49 : ℝ) < 0.51 by norm_num).trans_le (le_of_not_gt hx1)⟩
    · push Not at hxz; exact Or.inl (Or.inl ⟨hxb, by linarith [hxz.1], by linarith [hxz.2]⟩)
  have hu0 := goldenRatioU_pos; have hu_le := goldenRatioU_le; have hu_sq := goldenRatioU_sq_add
  have hbox : ∀ {S : Set (Fin 3 → ℝ)} {f : (Fin 3 → ℝ) → Fin 2 → ℝ} (a0 b0 a1 b1 : ℝ),
      (∀ x ∈ S, f x 0 ∈ Set.Ioo a0 b0 ∧ f x 1 ∈ Set.Ioo a1 b1) → 0 ≤ b0 - a0 →
      (b0 - a0) * (b1 - a1) < 0.75 → MeasureTheory.volume (f '' S) < ENNReal.ofReal (0.75 : ℝ) :=
    fun {S f} a0 b0 a1 b1 hS h0 hm ↦ lt_of_le_of_lt (MeasureTheory.measure_mono fun _ ⟨x, hx, he⟩ ↦
        he ▸ mem_box2_iff.mpr (hS x hx)) <| by
      rw [volume_box2_ofReal (l0 := b0 - a0) (l1 := b1 - a1) Real.volume_Ioo Real.volume_Ioo h0]
      exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr hm
  have hxz_vol : MeasureTheory.volume (box2 (Set.Ioo (-0.01 : ℝ) 1.01) (Set.Ioo (-0.01 : ℝ) 1.01) \
      box2 (Set.Icc (1 - goldenRatioU) 1) (Set.Icc 0 goldenRatioU)) <
      ENNReal.ofReal (0.75 : ℝ) := by
    rw [volume_box2_sdiff (A := 1.02 * 1.02) (B := goldenRatioU * goldenRatioU) (fun p hp ↦ by
        simp only [mem_box2_iff, Set.mem_Icc, Set.mem_Ioo] at hp ⊢
        exact ⟨⟨by linarith, by linarith⟩, ⟨by linarith, by linarith⟩⟩)
      measurableSet_Icc measurableSet_Icc
      (volume_box2_ofReal (l0 := 1.02) (l1 := 1.02) (by rw [Real.volume_Ioo]; norm_num)
        (by rw [Real.volume_Ioo]; norm_num) (by norm_num))
      (volume_box2_ofReal (l0 := goldenRatioU) (l1 := goldenRatioU)
        (by rw [Real.volume_Icc]; ring_nf) (by rw [Real.volume_Icc, sub_zero]) hu0.le)
      (mul_nonneg hu0.le hu0.le)]
    exact (ENNReal.ofReal_lt_ofReal_iff (by norm_num)).mpr (by nlinarith)
  have hBC : ∀ (S : Set (Fin 3 → ℝ)) (a1 b1 : ℝ),
      (∀ x ∈ S, x ∈ cubeBox ∧ (x 0 < 1 - goldenRatioU ∨ goldenRatioU < x 2) ∧
        a1 < x 1 ∧ x 1 < b1) → 0 ≤ b1 - a1 → 1.02 * (b1 - a1) < 0.75 →
      MeasureTheory.volume (projXY S) < ENNReal.ofReal (0.75 : ℝ) ∧
      MeasureTheory.volume (projYZ S) < ENNReal.ofReal (0.75 : ℝ) ∧
      MeasureTheory.volume (projXZ S) < ENNReal.ofReal (0.75 : ℝ) := fun S a1 b1 hS h1 hm ↦
    ⟨hbox (-0.01) 1.01 a1 b1 (fun x hx ↦ ⟨(hS x hx).1 0 (Set.mem_univ _), (hS x hx).2.2⟩)
        (by norm_num) (by linarith),
      hbox a1 b1 (-0.01) 1.01 (fun x hx ↦ ⟨(hS x hx).2.2, (hS x hx).1 2 (Set.mem_univ _)⟩)
        h1 (by linarith),
      lt_of_le_of_lt (MeasureTheory.measure_mono fun _ hp ↦ by
        rw [mem_projXZ_iff] at hp; rcases hp with ⟨x, hx, hx0, hx2⟩
        rw [Set.mem_sdiff, mem_box2_iff, mem_box2_iff, ← hx0, ← hx2]
        obtain ⟨hxb, hxz, _⟩ := hS x hx
        exact ⟨⟨hxb 0 (Set.mem_univ _), hxb 2 (Set.mem_univ _)⟩, fun ⟨⟨h0, _⟩, ⟨_, h2⟩⟩ ↦ by
          rcases hxz with h0' | h2' <;> linarith⟩) hxz_vol⟩
  refine ⟨A, B, C, hcube_open.inter ((isOpen_lt continuous_const (continuous_apply 0)).inter
    (isOpen_lt (continuous_apply 2) continuous_const)),
    hcube_open.inter (hopen_or.inter (isOpen_lt (continuous_apply 1) continuous_const)),
    hcube_open.inter (hopen_or.inter (isOpen_lt continuous_const (continuous_apply 1))),
    hcover, fun S hS ↦ ?_⟩
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
  rcases hS with rfl | rfl | rfl
  · refine ⟨hbox (1 - goldenRatioU - 0.01) 1.01 (-0.01) 1.01 (fun x ⟨hxb, hx0, _⟩ ↦
        ⟨⟨hx0, (hxb 0 (Set.mem_univ _)).2⟩, hxb 1 (Set.mem_univ _)⟩) (by linarith) (by nlinarith),
      hbox (-0.01) 1.01 (-0.01) (goldenRatioU + 0.01) (fun x ⟨hxb, _, hx2⟩ ↦
        ⟨hxb 1 (Set.mem_univ _), ⟨(hxb 2 (Set.mem_univ _)).1, hx2⟩⟩) (by norm_num) (by nlinarith),
      hbox (1 - goldenRatioU - 0.01) 1.01 (-0.01) (goldenRatioU + 0.01) (fun x ⟨hxb, hx0, hx2⟩ ↦
        ⟨⟨hx0, (hxb 0 (Set.mem_univ _)).2⟩, ⟨(hxb 2 (Set.mem_univ _)).1, hx2⟩⟩)
        (by linarith) (by nlinarith)⟩
  · exact hBC B (-0.01) 0.51 (fun x ⟨hxb, hxz, hx1⟩ ↦ ⟨hxb, hxz, (hxb 1 (Set.mem_univ _)).1, hx1⟩)
      (by norm_num) (by norm_num)
  · exact hBC C 0.49 1.01 (fun x ⟨hxb, hxz, hx1⟩ ↦ ⟨hxb, hxz, hx1, (hxb 1 (Set.mem_univ _)).2⟩)
      (by norm_num) (by norm_num)

/-- Counterexample for `partition-multiple.tex`, lines 107 & 369: the literal equation
`(2 - 3 * η) * (2 - 2 * sqrt (1 - η)) + (3 * η - 1) = (1 / 6) * (4 - η)` has a solution
`η ∈ [0.5, 1]` with `3 / 4 < η`, whereas for every `η > 3 / 4`, both the discrete 3-partition
theorem on `(Fin 2)^3` (via majority + empty part) and the continuous open 3-cover corollary on
`[0, 1]^3` (via a slight thickening of `gr3Repaired`) fail. -/
theorem exists_paper_eta_equation_gt_three_fourths :
    (∃ η ∈ Set.Icc (0.5 : ℝ) 1,
      (2 - 3 * η) * (2 - 2 * Real.sqrt (1 - η)) + (3 * η - 1) = (1 / 6 : ℝ) * (4 - η) ∧
      (3 / 4 : ℝ) < η) ∧
    (∀ η : ℝ, (3 / 4 : ℝ) < η →
      ∃ A B C : Finset (Fin 2 × Fin 2 × Fin 2),
        Disjoint A B ∧ Disjoint B C ∧ Disjoint C A ∧ A ∪ B ∪ C = Finset.univ ∧
        (∀ S ∈ ([A, B, C] : List (Finset (Fin 2 × Fin 2 × Fin 2))),
          ((finProjXY S).card : ℝ) ≤ 3 ∧ ((finProjXY S).card : ℝ) < η * (2 : ℝ) ^ 2 ∧
          ((finProjYZ S).card : ℝ) ≤ 3 ∧ ((finProjYZ S).card : ℝ) < η * (2 : ℝ) ^ 2 ∧
          ((finProjXZ S).card : ℝ) ≤ 3 ∧ ((finProjXZ S).card : ℝ) < η * (2 : ℝ) ^ 2)) ∧
    (∀ η : ℝ, (3 / 4 : ℝ) < η →
      ∃ A B C : Set (Fin 3 → ℝ),
        IsOpen A ∧ IsOpen B ∧ IsOpen C ∧ unitCube3 ⊆ A ∪ B ∪ C ∧
        (∀ S ∈ ([A, B, C] : List (Set (Fin 3 → ℝ))),
          MeasureTheory.volume (projXY S) < ENNReal.ofReal (0.75 : ℝ) ∧
          MeasureTheory.volume (projXY S) < ENNReal.ofReal η ∧
          MeasureTheory.volume (projYZ S) < ENNReal.ofReal (0.75 : ℝ) ∧
          MeasureTheory.volume (projYZ S) < ENNReal.ofReal η ∧
          MeasureTheory.volume (projXZ S) < ENNReal.ofReal (0.75 : ℝ) ∧
          MeasureTheory.volume (projXZ S) < ENNReal.ofReal η)) := by
  refine ⟨?_, ?_, ?_⟩
  · let g : ℝ → ℝ := fun η ↦
      (2 - 3 * η) * (2 - 2 * Real.sqrt (1 - η)) + (3 * η - 1) - (1 / 6 : ℝ) * (4 - η)
    have hcont : ContinuousOn g (Set.Icc (3 / 4 : ℝ) 1) := by dsimp only [g]; fun_prop
    have hg1 : g 1 = -1 / 2 := by dsimp only [g]; norm_num
    have hg34 : g (3 / 4) = 11 / 24 := by
      dsimp only [g]; rw [show (1 - (3 / 4 : ℝ)) = (1 / 2) ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]; norm_num
    obtain ⟨η, hη_oo, hη_eq⟩ := intermediate_value_Ioo' (by norm_num : (3 / 4 : ℝ) ≤ 1)
      hcont (show (0 : ℝ) ∈ Set.Ioo (g 1) (g (3 / 4)) by rw [hg1, hg34]; constructor <;> norm_num)
    exact ⟨η, ⟨by linarith [hη_oo.1], hη_oo.2.le⟩, by dsimp only [g] at hη_eq; linarith, hη_oo.1⟩
  · intro η hη
    let A : Finset (Fin 2 × Fin 2 × Fin 2) := Finset.univ.filter fun p ↦
      (if p.1 = 1 then (1 : ℕ) else 0) + (if p.2.1 = 1 then 1 else 0) +
        (if p.2.2 = 1 then 1 else 0) ≥ 2
    have htri : ∀ S : Finset (Fin 2 × Fin 2 × Fin 2),
        (finProjXY S).card ≤ 3 → (finProjYZ S).card ≤ 3 → (finProjXZ S).card ≤ 3 →
        ((finProjXY S).card : ℝ) ≤ 3 ∧ ((finProjXY S).card : ℝ) < η * (2 : ℝ) ^ 2 ∧
        ((finProjYZ S).card : ℝ) ≤ 3 ∧ ((finProjYZ S).card : ℝ) < η * (2 : ℝ) ^ 2 ∧
        ((finProjXZ S).card : ℝ) ≤ 3 ∧ ((finProjXZ S).card : ℝ) < η * (2 : ℝ) ^ 2 :=
      fun S h1 h2 h3 ↦
        ⟨by exact_mod_cast h1, by linarith [show ((finProjXY S).card : ℝ) ≤ 3 by exact_mod_cast h1],
         by exact_mod_cast h2, by linarith [show ((finProjYZ S).card : ℝ) ≤ 3 by exact_mod_cast h2],
         by exact_mod_cast h3, by linarith [show ((finProjXZ S).card : ℝ) ≤ 3 by exact_mod_cast h3]⟩
    refine ⟨A, Finset.univ \ A, ∅, by decide, by decide, by decide, by decide, fun S hS ↦ ?_⟩
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hS
    rcases hS with rfl | rfl | rfl <;> exact htri _ (by decide) (by decide) (by decide)
  · intro η hη; obtain ⟨A, B, C, hA, hB, hC, hcov, hvol⟩ := open_cover_counterexample_lt075
    have hlt : ENNReal.ofReal (0.75 : ℝ) < ENNReal.ofReal η :=
      (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr (by linarith)
    refine ⟨A, B, C, hA, hB, hC, hcov, fun S hS ↦ ?_⟩
    obtain ⟨h1, h2, h3⟩ := hvol S hS; exact ⟨h1, h1.trans hlt, h2, h2.trans hlt, h3, h3.trans hlt⟩

/-- Counterexample for `partition-multiple.tex`, lines 364–370: at `η = 0.5264`, the feasible
choice `q = 0, q_X = 3η - 1, q_Y = 2 - 3η, g_X = 1, g_Y = 2η + u(η) - 1` satisfies all stated
constraints while giving an objective value strictly exceeding `4 - 6η`. -/
theorem paper_opt_claim_counterexample :
    let η : ℝ := 0.5264; let uη : ℝ := 2 - 2 * Real.sqrt (1 - η)
    let q : ℝ := 0; let qX : ℝ := 3 * η - 1; let qY : ℝ := 2 - 3 * η
    let gX : ℝ := 1; let gY : ℝ := 2 * η + uη - 1
    0 ≤ q ∧ 0 ≤ qX ∧ 0 ≤ qY ∧ 0 ≤ gX ∧ 0 ≤ gY ∧
    gX + gY ≤ 2 * η + uη ∧ qX ≤ 3 * η - 1 ∧ qY ≤ 3 * η - 1 ∧ q + qX + qY ≤ 1 ∧
    4 - 6 * η < q * uη + qX * min gX 1 + qY * min gY 1 := by
  dsimp only
  have hsq := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 1 - 0.5264)
  have hpos := Real.sqrt_nonneg (1 - (0.5264 : ℝ))
  have hlt1 : Real.sqrt (1 - (0.5264 : ℝ)) < 1 := by nlinarith
  have hgt06 : (0.6 : ℝ) < Real.sqrt (1 - (0.5264 : ℝ)) := by nlinarith
  have hlt069 : Real.sqrt (1 - (0.5264 : ℝ)) < 0.69 := by nlinarith
  have hgY_le1 : 2 * (0.5264 : ℝ) + (2 - 2 * Real.sqrt (1 - 0.5264)) - 1 ≤ 1 := by linarith
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by linarith,
    by linarith, by norm_num, by norm_num, by norm_num, ?_⟩
  rw [min_eq_left le_rfl, min_eq_left hgY_le1]; nlinarith

end ThresholdAndCounterexamples

section SliceMachinery

/-- `X`-projection of the slice `S ∩ ([N]^2 × {z})`. -/
@[nolint defsWithUnderscore]
def sliceProjX {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : Finset (Fin N) :=
  (S.filter (fun p ↦ p.2.2 = z)).image (fun p ↦ p.1)
/-- `Y`-projection of the slice `S ∩ ([N]^2 × {z})`. -/
@[nolint defsWithUnderscore]
def sliceProjY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : Finset (Fin N) :=
  (S.filter (fun p ↦ p.2.2 = z)).image (fun p ↦ p.2.1)
/-- Membership characterization for `sliceProjX`. -/
@[simp] lemma mem_sliceProjX {N : ℕ} {S : Finset (Fin N × Fin N × Fin N)} {z x : Fin N} :
    x ∈ sliceProjX S z ↔ ∃ y : Fin N, (x, y, z) ∈ S := by
  simp only [sliceProjX, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨_, b, _, ⟨h, rfl⟩, rfl⟩ ↦ ⟨b, h⟩, fun ⟨y, h⟩ ↦ ⟨x, y, z, ⟨h, rfl⟩, rfl⟩⟩
/-- Membership characterization for `sliceProjY`. -/
@[simp] lemma mem_sliceProjY {N : ℕ} {S : Finset (Fin N × Fin N × Fin N)} {z y : Fin N} :
    y ∈ sliceProjY S z ↔ ∃ x : Fin N, (x, y, z) ∈ S := by
  simp only [sliceProjY, Finset.mem_image, Finset.mem_filter, Prod.exists]
  exact ⟨fun ⟨a, _, _, ⟨h, rfl⟩, rfl⟩ ↦ ⟨a, h⟩, fun ⟨x, h⟩ ↦ ⟨x, y, z, ⟨h, rfl⟩, rfl⟩⟩
private def swapXY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) :
    Finset (Fin N × Fin N × Fin N) := S.image (fun p ↦ (p.2.1, p.1, p.2.2))
@[simp] private lemma mem_swapXY {N : ℕ} {S : Finset (Fin N × Fin N × Fin N)} {x y z : Fin N} :
    (x, y, z) ∈ swapXY S ↔ (y, x, z) ∈ S := by simp [swapXY]
@[simp] private lemma sliceProjX_swapXY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    sliceProjX (swapXY S) z = sliceProjY S z := by ext y; simp
@[simp] private lemma sliceProjY_swapXY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    sliceProjY (swapXY S) z = sliceProjX S z := by ext x; simp
private lemma swapXY_union_univ {N : ℕ} {A B C : Finset (Fin N × Fin N × Fin N)}
    (hABC : A ∪ B ∪ C = Finset.univ) : swapXY A ∪ swapXY B ∪ swapXY C = Finset.univ := by
  ext ⟨x, y, z⟩; have hm : (y, x, z) ∈ A ∪ B ∪ C := hABC ▸ Finset.mem_univ _
  simpa only [Finset.mem_union, mem_swapXY, Finset.mem_univ, iff_true] using hm
private lemma union_cyc {α : Type*} [DecidableEq α] [Fintype α] {A B C : Finset α}
    (h : A ∪ B ∪ C = Finset.univ) : B ∪ C ∪ A = Finset.univ := by
  ext p; have hm := h ▸ Finset.mem_univ p
  simp only [Finset.mem_union, Finset.mem_univ, iff_true] at hm ⊢; tauto
private lemma card_finProjXZ_eq_sum {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) :
    (finProjXZ S).card = ∑ z : Fin N, (sliceProjX S z).card := by
  let emb (z : Fin N) : Fin N ↪ Fin N × Fin N := ⟨fun x ↦ (x, z), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  rw [show finProjXZ S = (Finset.univ : Finset (Fin N)).biUnion fun z ↦
      (sliceProjX S z).map (emb z) from by
    ext ⟨x, z⟩; simp only [mem_finProjXZ, Finset.mem_biUnion, Finset.mem_univ, true_and,
      Finset.mem_map, mem_sliceProjX, emb, Prod.ext_iff]
    exact ⟨fun ⟨y, h⟩ ↦ ⟨z, x, ⟨y, h⟩, rfl, rfl⟩,
      fun ⟨_, a, ha, ⟨h1, h2⟩⟩ ↦ by subst h1 h2; exact ha⟩, Finset.card_biUnion]
  · simp [Finset.card_map]
  · intro z1 _ z2 _ hne; rw [Function.onFun, Finset.disjoint_left]; intro p hp1 hp2
    simp only [Finset.mem_map, emb] at hp1 hp2
    rcases hp1 with ⟨_, _, rfl⟩; rcases hp2 with ⟨_, _, hp⟩; exact hne ((Prod.ext_iff.mp hp).2.symm)
private lemma card_finProjYZ_eq_sum {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) :
    (finProjYZ S).card = ∑ z : Fin N, (sliceProjY S z).card := by
  rw [show finProjYZ S = finProjXZ (swapXY S) from by ext ⟨y, z⟩; simp, card_finProjXZ_eq_sum]; simp
/-- Pure `X`-slice of `A` relative to `(B, C)` at height `z`. -/
@[nolint defsWithUnderscore]
def pureSliceX {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : Finset (Fin N) :=
  sliceProjX A z \ (sliceProjX B z ∪ sliceProjX C z)
/-- Pure `Y`-slice of `A` relative to `(B, C)` at height `z`. -/
@[nolint defsWithUnderscore]
def pureSliceY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : Finset (Fin N) :=
  sliceProjY A z \ (sliceProjY B z ∪ sliceProjY C z)
@[simp] private lemma pureSliceX_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N))
    (z : Fin N) : pureSliceX (swapXY A) (swapXY B) (swapXY C) z = pureSliceY A B C z := by
  simp [pureSliceX, pureSliceY]
@[simp] private lemma pureSliceY_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N))
    (z : Fin N) : pureSliceY (swapXY A) (swapXY B) (swapXY C) z = pureSliceX A B C z := by
  simp [pureSliceX, pureSliceY]
private lemma pureSliceX_sum_le {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    (pureSliceX A B C z).card + (pureSliceX B C A z).card + (pureSliceX C A B z).card ≤ N := by
  have hd : ∀ U V W, Disjoint (pureSliceX U V W z) (pureSliceX V W U z) := fun U V W ↦
    Finset.disjoint_left.2 fun _ h1 h2 ↦ by
      simp only [pureSliceX, Finset.mem_sdiff, Finset.mem_union] at h1 h2; exact h2.2 (Or.inr h1.1)
  rw [← Finset.card_union_of_disjoint (hd A B C), ← Finset.card_union_of_disjoint
    (Finset.disjoint_union_left.2 ⟨(hd C A B).symm, hd B C A⟩)]
  exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
private lemma pureSliceX_forall_mem {N : ℕ} {U V W : Finset (Fin N × Fin N × Fin N)}
    (hUVW : U ∪ V ∪ W = Finset.univ) {z x : Fin N} (hx : x ∈ pureSliceX U V W z) (y : Fin N) :
    (x, y, z) ∈ U := by
  have hmem : (x, y, z) ∈ U ∪ V ∪ W := hUVW ▸ Finset.mem_univ _
  simp only [pureSliceX, Finset.mem_sdiff, Finset.mem_union, mem_sliceProjX, not_or,
    not_exists] at hx
  rcases Finset.mem_union.mp hmem with h | h
  · rcases Finset.mem_union.mp h with h | h <;> [exact h; exact absurd h (hx.2.1 y)]
  · exact absurd h (hx.2.2 y)
private lemma pureSliceY_forall_mem {N : ℕ} {U V W : Finset (Fin N × Fin N × Fin N)}
    (hUVW : U ∪ V ∪ W = Finset.univ) {z y : Fin N} (hy : y ∈ pureSliceY U V W z) (x : Fin N) :
    (x, y, z) ∈ U := by
  rw [← pureSliceX_swapXY] at hy
  exact mem_swapXY.mp (pureSliceX_forall_mem (swapXY_union_univ hUVW) hy x)
/-- Cardinality of the pure slice indexed by direction `Fin 2` and part `Fin 3`. -/
@[nolint defsWithUnderscore]
def pureCard {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : Fin 2 × Fin 3 → ℕ
  | (0, 0) => (pureSliceX A B C z).card | (0, 1) => (pureSliceX B C A z).card
  | (0, 2) => (pureSliceX C A B z).card | (1, 0) => (pureSliceY A B C z).card
  | (1, 1) => (pureSliceY B C A z).card | (1, 2) => (pureSliceY C A B z).card
/-- Set of nonzero pure-slice coordinates at height `z`, indexed by `Fin 2 × Fin 3`. -/
@[nolint defsWithUnderscore]
def pureSupport {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    Finset (Fin 2 × Fin 3) := Finset.univ.filter fun p ↦ 0 < pureCard A B C z p
@[simp] private lemma mem_pureSupport_iff {N : ℕ} {A B C : Finset (Fin N × Fin N × Fin N)}
    {z : Fin N} {p : Fin 2 × Fin 3} : p ∈ pureSupport A B C z ↔ 0 < pureCard A B C z p := by
  simp only [pureSupport, Finset.mem_filter, Finset.mem_univ, true_and]
private lemma mem_pureSupport_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N)
    (d : Fin 2) (c : Fin 3) :
    (d, c) ∈ pureSupport (swapXY A) (swapXY B) (swapXY C) z ↔ (1 - d, c) ∈ pureSupport A B C z := by
  fin_cases d <;> fin_cases c <;> simp [pureCard, pureSliceX, pureSliceY]
private lemma pureSupport_pair_conflict {N : ℕ} {A B C : Finset (Fin N × Fin N × Fin N)}
    (hABC : A ∪ B ∪ C = Finset.univ) {z : Fin N} {cX cY : Fin 3}
    (hX : (0, cX) ∈ pureSupport A B C z) (hY : (1, cY) ∈ pureSupport A B C z) : cX = cY := by
  by_contra hne
  fin_cases cX <;> fin_cases cY <;> simp at hne <;>
    simp only [mem_pureSupport_iff, pureCard, Finset.card_pos] at hX hY <;>
    obtain ⟨x, hx⟩ := hX <;> obtain ⟨y, hy⟩ := hY <;>
    simp only [pureSliceY, Finset.mem_sdiff, Finset.mem_union, mem_sliceProjY, not_or,
      not_exists] at hy
  · exact hy.2.2 x (pureSliceX_forall_mem hABC hx y)
  · exact hy.2.1 x (pureSliceX_forall_mem hABC hx y)
  · exact hy.2.1 x (pureSliceX_forall_mem (union_cyc hABC) hx y)
  · exact hy.2.2 x (pureSliceX_forall_mem (union_cyc hABC) hx y)
  · exact hy.2.2 x (pureSliceX_forall_mem (union_cyc (union_cyc hABC)) hx y)
  · exact hy.2.1 x (pureSliceX_forall_mem (union_cyc (union_cyc hABC)) hx y)

/-- Lemma 6 (`partition-multiple.tex`, lines 196–206): for every `z`, the support of nonzero
pure-slice fractions is a subset of `{α_Xz, α_Yz}`, `{β_Xz, β_Yz}`, `{γ_Xz, γ_Yz}`,
`{α_Xz, β_Xz, γ_Xz}`, or `{α_Yz, β_Yz, γ_Yz}`. -/
theorem threePartSupport {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N))
    (hABC : A ∪ B ∪ C = Finset.univ) (z : Fin N) :
    pureSupport A B C z ⊆ {(0, 0), (1, 0)} ∨ pureSupport A B C z ⊆ {(0, 1), (1, 1)} ∨
    pureSupport A B C z ⊆ {(0, 2), (1, 2)} ∨ pureSupport A B C z ⊆ {(0, 0), (0, 1), (0, 2)} ∨
    pureSupport A B C z ⊆ {(1, 0), (1, 1), (1, 2)} := by
  by_cases hX : ∃ c : Fin 3, (0, c) ∈ pureSupport A B C z
  · by_cases hY : ∃ c : Fin 3, (1, c) ∈ pureSupport A B C z
    · rcases hX with ⟨cX, hcX⟩; rcases hY with ⟨cY, hcY⟩
      obtain rfl := pureSupport_pair_conflict hABC hcX hcY
      have hsub : pureSupport A B C z ⊆ {(0, cX), (1, cX)} := fun ⟨d, c⟩ hdc ↦ by
        fin_cases d
        · dsimp; rw [pureSupport_pair_conflict hABC hdc hcY]; simp
        · dsimp; rw [← pureSupport_pair_conflict hABC hcX hdc]; simp
      fin_cases cX
      · exact Or.inl hsub
      · exact Or.inr (Or.inl hsub)
      · exact Or.inr (Or.inr (Or.inl hsub))
    · refine Or.inr (Or.inr (Or.inr (Or.inl fun ⟨d, c⟩ hdc ↦ ?_)))
      fin_cases d
      · fin_cases c <;> simp
      · exact absurd ⟨c, hdc⟩ hY
  · refine Or.inr (Or.inr (Or.inr (Or.inr fun ⟨d, c⟩ hdc ↦ ?_)))
    fin_cases d
    · exact absurd ⟨c, hdc⟩ hX
    · fin_cases c <;> simp

/-- `delta_{Xz}` indicator: `1` if all three `Y`-direction pure slices at `z` are nonempty. -/
@[nolint defsWithUnderscore]
noncomputable def deltaX {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : ℝ :=
  if (pureSliceY A B C z).Nonempty ∧ (pureSliceY B C A z).Nonempty ∧
    (pureSliceY C A B z).Nonempty then 1 else 0
/-- `delta_{Yz}` indicator: `1` if all three `X`-direction pure slices at `z` are nonempty. -/
@[nolint defsWithUnderscore]
noncomputable def deltaY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : ℝ :=
  if (pureSliceX A B C z).Nonempty ∧ (pureSliceX B C A z).Nonempty ∧
    (pureSliceX C A B z).Nonempty then 1 else 0
/-- Slice excess `lambda_{Xz} = alpha_{Xz} + beta_{Xz} + gamma_{Xz} - delta_{Xz}`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaX {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : ℝ :=
  ((pureSliceX A B C z).card + (pureSliceX B C A z).card + (pureSliceX C A B z).card : ℝ) / N -
    deltaX A B C z
/-- Slice excess `lambda_{Yz} = alpha_{Yz} + beta_{Yz} + gamma_{Yz} - delta_{Yz}`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : ℝ :=
  ((pureSliceY A B C z).card + (pureSliceY B C A z).card + (pureSliceY C A B z).card : ℝ) / N -
    deltaY A B C z
/-- Total slice excess `lambda_z = lambda_{Xz} + lambda_{Yz}`. -/
@[nolint defsWithUnderscore]
noncomputable def lambdaZ {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : ℝ :=
  lambdaX A B C z + lambdaY A B C z

@[simp] private lemma deltaX_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    deltaX (swapXY A) (swapXY B) (swapXY C) z = deltaY A B C z := by
  simp only [deltaX, deltaY, pureSliceY_swapXY]
@[simp] private lemma deltaY_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    deltaY (swapXY A) (swapXY B) (swapXY C) z = deltaX A B C z := by
  simp only [deltaX, deltaY, pureSliceX_swapXY]
@[simp] private lemma lambdaX_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    lambdaX (swapXY A) (swapXY B) (swapXY C) z = lambdaY A B C z := by
  simp [lambdaX, lambdaY, pureSliceX, pureSliceY]
@[simp] private lemma lambdaY_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    lambdaY (swapXY A) (swapXY B) (swapXY C) z = lambdaX A B C z := by
  simp [lambdaX, lambdaY, pureSliceX, pureSliceY]
@[simp] private lemma lambdaZ_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    lambdaZ (swapXY A) (swapXY B) (swapXY C) z = lambdaZ A B C z := by
  simp [lambdaZ, add_comm]
private lemma lambdaX_le_one {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : lambdaX A B C z ≤ 1 := by
  have hsum : ((pureSliceX A B C z).card + (pureSliceX B C A z).card +
      (pureSliceX C A B z).card : ℝ) ≤ N := by exact_mod_cast pureSliceX_sum_le A B C z
  have hd : 0 ≤ deltaX A B C z := by simp only [deltaX]; split_ifs <;> norm_num
  rw [lambdaX]; linarith [(div_le_one (Nat.cast_pos.mpr hN)).mpr hsum]
private lemma lambdaY_le_one {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : lambdaY A B C z ≤ 1 := by
  simpa using lambdaX_le_one hN (swapXY A) (swapXY B) (swapXY C) z

/-- Lower bound for `X`-projections of slice `z`:
`|A_{Xz}| + |B_{Xz}| + |C_{Xz}| ≥ (2 - lambda_{Xz}) * N`. -/
theorem slice_proj_X_lower {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ) (z : Fin N) :
    (2 - lambdaX A B C z) * (N : ℝ) ≤
      ((sliceProjX A z).card + (sliceProjX B z).card + (sliceProjX C z).card : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hineq := set_intersection_inequality (sliceProjX A z) (sliceProjX B z) (sliceProjX C z)
    Finset.univ (by
      ext x; obtain ⟨y0⟩ : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
      have hm : (x, y0, z) ∈ A ∪ B ∪ C := hABC ▸ Finset.mem_univ _
      simp only [Finset.mem_union, mem_sliceProjX, Finset.mem_univ, iff_true] at hm ⊢; tauto)
  rw [Finset.card_univ, Fintype.card_fin] at hineq
  have hd_inter : deltaX A B C z * N ≤
      ((sliceProjX A z ∩ sliceProjX B z ∩ sliceProjX C z).card : ℝ) := by
    simp only [deltaX]; split_ifs with hd
    · rcases hd with ⟨⟨yA, hyA⟩, ⟨yB, hyB⟩, ⟨yC, hyC⟩⟩
      rw [show sliceProjX A z ∩ sliceProjX B z ∩ sliceProjX C z = Finset.univ from by
        ext x; simp only [Finset.mem_inter, mem_sliceProjX, Finset.mem_univ, iff_true]
        exact ⟨⟨⟨yA, pureSliceY_forall_mem hABC hyA x⟩,
          ⟨yB, pureSliceY_forall_mem (union_cyc hABC) hyB x⟩⟩,
          ⟨yC, pureSliceY_forall_mem (union_cyc (union_cyc hABC)) hyC x⟩⟩,
        Finset.card_univ, Fintype.card_fin, one_mul]
    · rw [zero_mul]; exact Nat.cast_nonneg _
  have hsub_le : (pureSliceX A B C z).card + (pureSliceX B C A z).card +
      (pureSliceX C A B z).card ≤ 2 * N := (pureSliceX_sum_le A B C z).trans (by omega)
  have hr : ((2 * N - ((pureSliceX A B C z).card + (pureSliceX B C A z).card +
      (pureSliceX C A B z).card) + (sliceProjX A z ∩ sliceProjX B z ∩
      sliceProjX C z).card : ℕ) : ℝ) ≤
      ((sliceProjX A z).card + (sliceProjX B z).card + (sliceProjX C z).card : ℝ) := by
    exact_mod_cast hineq
  rw [Nat.cast_add, Nat.cast_sub hsub_le] at hr; push_cast at hr; rw [lambdaX]
  have : (2 - (((pureSliceX A B C z).card + (pureSliceX B C A z).card +
      (pureSliceX C A B z).card : ℝ) / N - deltaX A B C z)) * N = 2 * N -
      ((pureSliceX A B C z).card + (pureSliceX B C A z).card + (pureSliceX C A B z).card : ℝ) +
      deltaX A B C z * N := by field_simp [hNpos.ne']; ring
  linarith

/-- Lower bound for `Y`-projections of slice `z`:
`|A_{Yz}| + |B_{Yz}| + |C_{Yz}| ≥ (2 - lambda_{Yz}) * N`. -/
theorem slice_proj_Y_lower {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ) (z : Fin N) :
    (2 - lambdaY A B C z) * (N : ℝ) ≤
      ((sliceProjY A z).card + (sliceProjY B z).card + (sliceProjY C z).card : ℝ) := by
  simpa using slice_proj_X_lower hN (swapXY A) (swapXY B) (swapXY C) (swapXY_union_univ hABC) z

/-- Full `X`-columns of a 2D set `P ⊆ Fin N × Fin N`. -/
@[nolint defsWithUnderscore] def fullLineX {N : ℕ} (P : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun x ↦ ∀ y : Fin N, (x, y) ∈ P
/-- Full `Y`-rows of a 2D set `P ⊆ Fin N × Fin N`. -/
@[nolint defsWithUnderscore] def fullLineY {N : ℕ} (P : Finset (Fin N × Fin N)) : Finset (Fin N) :=
  Finset.univ.filter fun y ↦ ∀ x : Fin N, (x, y) ∈ P
/-- Fraction of full `X`-columns in `finProjXY S`. -/
@[nolint defsWithUnderscore]
noncomputable def alphaX {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) : ℝ :=
  ((fullLineX (finProjXY S)).card : ℝ) / N
/-- Fraction of full `Y`-rows in `finProjXY S`. -/
@[nolint defsWithUnderscore]
noncomputable def alphaY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) : ℝ :=
  ((fullLineY (finProjXY S)).card : ℝ) / N
/-- Maximum pairwise sum of full `X`-column fractions among `{A, B, C}`. -/
@[nolint defsWithUnderscore]
noncomputable def gX {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) : ℝ :=
  max (alphaX A + alphaX B) (max (alphaX B + alphaX C) (alphaX A + alphaX C))
/-- Maximum pairwise sum of full `Y`-row fractions among `{A, B, C}`. -/
@[nolint defsWithUnderscore]
noncomputable def gY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) : ℝ :=
  max (alphaY A + alphaY B) (max (alphaY B + alphaY C) (alphaY A + alphaY C))
/-- Number of nonzero `X`-direction pure slices at height `z`. -/
@[nolint defsWithUnderscore]
def cntPureX {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : ℕ :=
  ((pureSupport A B C z).filter (fun p ↦ p.1 = 0)).card
/-- Number of nonzero `Y`-direction pure slices at height `z`. -/
@[nolint defsWithUnderscore]
def cntPureY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) : ℕ :=
  ((pureSupport A B C z).filter (fun p ↦ p.1 = 1)).card
/-- Fraction of slices `z` where exactly two of `{α_Xz, β_Xz, γ_Xz}` are nonzero. -/
@[nolint defsWithUnderscore]
noncomputable def qX {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) : ℝ :=
  ((Finset.univ.filter (fun z : Fin N ↦ cntPureX A B C z = 2)).card : ℝ) / N
/-- Fraction of slices `z` where exactly two of `{α_Yz, β_Yz, γ_Yz}` are nonzero. -/
@[nolint defsWithUnderscore]
noncomputable def qY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) : ℝ :=
  ((Finset.univ.filter (fun z : Fin N ↦ cntPureY A B C z = 2)).card : ℝ) / N
/-- Fraction of slices `z` where at most one `X`-direction and at most one `Y`-direction pure
slice is nonzero. -/
@[nolint defsWithUnderscore]
noncomputable def qXY0 {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) : ℝ :=
  ((Finset.univ.filter (fun z : Fin N ↦ cntPureX A B C z ≤ 1 ∧ cntPureY A B C z ≤ 1)).card : ℝ) / N

@[simp] private lemma alphaX_swapXY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) :
    alphaX (swapXY S) = alphaY S := by
  rw [alphaX, alphaY, show fullLineX (finProjXY (swapXY S)) = fullLineY (finProjXY S) from by
    ext y; simp [fullLineX, fullLineY]]
@[simp] private lemma gX_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) :
    gX (swapXY A) (swapXY B) (swapXY C) = gY A B C := by simp [gX, gY]
@[simp] private lemma cntPureX_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    cntPureX (swapXY A) (swapXY B) (swapXY C) z = cntPureY A B C z := by
  simp only [cntPureX, cntPureY]
  refine Finset.card_bij (fun p _ ↦ (1 - p.1, p.2))
    (fun ⟨d, c⟩ hp ↦ by
      simp only [Finset.mem_filter, mem_pureSupport_swapXY] at hp ⊢
      fin_cases d
      · exact ⟨hp.1, rfl⟩
      · simp at hp)
    (fun ⟨d1, c1⟩ hp1 ⟨d2, c2⟩ hp2 h ↦ by
      simp only [Finset.mem_filter] at hp1 hp2; rcases hp1 with ⟨_, h1⟩; rcases hp2 with ⟨_, h2⟩
      subst h1 h2; exact Prod.ext rfl (Prod.ext_iff.mp h).2)
    (fun ⟨d, c⟩ hp ↦ by
      simp only [Finset.mem_filter] at hp; rcases hp with ⟨hm, rfl⟩
      exact ⟨(0, c), by rw [Finset.mem_filter, mem_pureSupport_swapXY]; exact ⟨hm, rfl⟩, rfl⟩)
@[simp] private lemma qX_swapXY {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) :
    qX (swapXY A) (swapXY B) (swapXY C) = qY A B C := by simp [qX, qY]
private lemma emptyY_of_cntPureX_ge_two {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N))
    (hABC : A ∪ B ∪ C = Finset.univ) (z : Fin N) (h : 2 ≤ cntPureX A B C z) :
    ¬(pureSliceY A B C z).Nonempty ∧ ¬(pureSliceY B C A z).Nonempty ∧
      ¬(pureSliceY C A B z).Nonempty := by
  have hno : ∀ cY : Fin 3, (1, cY) ∉ pureSupport A B C z := fun cY hY ↦ by
    have hc := (Finset.card_le_card (show (pureSupport A B C z).filter (fun p ↦ p.1 = 0) ⊆
      {(0, cY)} from fun ⟨d, c⟩ hp ↦ by
        simp only [Finset.mem_filter] at hp; rcases hp with ⟨hdc, rfl⟩
        exact Finset.mem_singleton.mpr
          (Prod.ext rfl (pureSupport_pair_conflict hABC hdc hY)))).trans
      (by rw [Finset.card_singleton])
    change cntPureX A B C z ≤ 1 at hc; omega
  exact ⟨fun hy ↦ hno 0 (mem_pureSupport_iff.mpr (Finset.card_pos.mpr hy)),
    fun hy ↦ hno 1 (mem_pureSupport_iff.mpr (Finset.card_pos.mpr hy)),
    fun hy ↦ hno 2 (mem_pureSupport_iff.mpr (Finset.card_pos.mpr hy))⟩
private lemma cntPureX_eq_three_iff {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    cntPureX A B C z = 3 ↔ (pureSliceX A B C z).Nonempty ∧
      (pureSliceX B C A z).Nonempty ∧ (pureSliceX C A B z).Nonempty := by
  refine ⟨fun h3 ↦ ?_, fun ⟨hA, hB, hC⟩ ↦ by
    have heq : (pureSupport A B C z).filter (fun p ↦ p.1 = 0) = {(0, 0), (0, 1), (0, 2)} := by
      ext p; fin_cases p <;> simp [pureCard, Finset.card_pos, hA, hB, hC]
    simp [cntPureX, heq]⟩
  have hm : ∀ c : Fin 3, (0, c) ∈ pureSupport A B C z := fun c ↦ by
    by_contra hnc
    have hsub : (pureSupport A B C z).filter (fun p ↦ p.1 = 0) ⊆
        Finset.erase ({(0, 0), (0, 1), (0, 2)} : Finset (Fin 2 × Fin 3)) (0, c) :=
      fun ⟨d, c'⟩ hp ↦ by
        simp only [Finset.mem_filter] at hp; rcases hp with ⟨hdc, rfl⟩
        rw [Finset.mem_erase, ne_eq, Prod.ext_iff]
        refine ⟨fun ⟨_, hcc⟩ ↦ hnc ?_, by fin_cases c' <;> simp⟩
        have hcc' : c' = c := hcc; rw [← hcc']; exact hdc
    have hc : (Finset.erase ({(0, 0), (0, 1), (0, 2)} :
        Finset (Fin 2 × Fin 3)) (0, c)).card ≤ 2 := by fin_cases c <;> decide
    have hle := (Finset.card_le_card hsub).trans hc; change cntPureX A B C z ≤ 2 at hle; omega
  exact ⟨Finset.card_pos.mp (mem_pureSupport_iff.mp (hm 0)),
    Finset.card_pos.mp (mem_pureSupport_iff.mp (hm 1)),
    Finset.card_pos.mp (mem_pureSupport_iff.mp (hm 2))⟩
private lemma cntPureX_le_3 {N : ℕ} (A B C : Finset (Fin N × Fin N × Fin N)) (z : Fin N) :
    cntPureX A B C z ≤ 3 := by
  have hsub : (pureSupport A B C z).filter (fun p ↦ p.1 = 0) ⊆ {(0, 0), (0, 1), (0, 2)} := by
    intro p hp; simp only [Finset.mem_filter] at hp; fin_cases p <;> simp at hp ⊢
  exact (Finset.card_le_card hsub).trans (by decide)
private lemma am_gm_projXY {N : ℕ} (hN : 0 < N) (S T : Finset (Fin N)) (P : Finset (Fin N × Fin N))
    (hsub : ∀ x y : Fin N, x ∈ S ∨ y ∈ T → (x, y) ∈ P) {η : ℝ} (hη : η ≤ 1)
    (hP : (P.card : ℝ) ≤ η * (N : ℝ) ^ 2) :
    (S.card : ℝ) / N + (T.card : ℝ) / N ≤ 2 - 2 * Real.sqrt (1 - η) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hcard_le : N ^ 2 - P.card ≤ (N - S.card) * (N - T.card) := by
    have hc := Finset.card_le_card (show Finset.univ \ P ⊆ (Finset.univ \ S) ×ˢ (Finset.univ \ T)
      from fun ⟨x, y⟩ h ↦ by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_product] at h ⊢
        exact ⟨fun hx ↦ h (hsub x y (Or.inl hx)), fun hy ↦ h (hsub x y (Or.inr hy))⟩)
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_product,
      Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_prod,
      Fintype.card_fin] at hc; simpa [sq] using hc
  have hP_le : P.card ≤ N ^ 2 := by
    simpa [Fintype.card_prod, Fintype.card_fin, sq] using P.card_le_univ
  have hS_le : S.card ≤ N := by simpa [Fintype.card_fin] using S.card_le_univ
  have hT_le : T.card ≤ N := by simpa [Fintype.card_fin] using T.card_le_univ
  have hcard_r : (N : ℝ) ^ 2 - P.card ≤ ((N : ℝ) - S.card) * ((N : ℝ) - T.card) := by
    have hr : ((N ^ 2 - P.card : ℕ) : ℝ) ≤ (((N - S.card) * (N - T.card) : ℕ) : ℝ) := by
      exact_mod_cast hcard_le
    rw [Nat.cast_sub hP_le, Nat.cast_mul, Nat.cast_sub hS_le, Nat.cast_sub hT_le] at hr
    simpa using hr
  have hS_r : (S.card : ℝ) ≤ N := by exact_mod_cast hS_le
  have hT_r : (T.card : ℝ) ≤ N := by exact_mod_cast hT_le
  have hsq_r := Real.sq_sqrt (sub_nonneg.mpr hη); have hnn := Real.sqrt_nonneg (1 - η)
  have hsqN : (2 * Real.sqrt (1 - η) * N) ^ 2 = 4 * (1 - η) * (N : ℝ) ^ 2 := by
    rw [mul_pow, mul_pow, hsq_r]; ring
  have hlin : 2 * Real.sqrt (1 - η) * N ≤ ((N : ℝ) - S.card) + ((N : ℝ) - T.card) := by
    nlinarith [sq_nonneg ((N : ℝ) - S.card - ((N : ℝ) - T.card)),
      sq_nonneg (2 * Real.sqrt (1 - η) * N - (((N : ℝ) - S.card) + ((N : ℝ) - T.card)))]
  have hdiv : 2 * Real.sqrt (1 - η) ≤ (2 * N - (S.card + T.card : ℝ)) / N := by
    rw [le_div_iff₀ hNpos]; linarith
  rw [show (2 * N - (S.card + T.card : ℝ)) / N = 2 - ((S.card : ℝ) / N + (T.card : ℝ) / N) by
    field_simp [hNpos.ne']] at hdiv; linarith
private lemma pureSlice_XY_am_gm {N : ℕ} (hN : 0 < N)
    (U V W : Finset (Fin N × Fin N × Fin N)) (hUVW : U ∪ V ∪ W = Finset.univ)
    {η : ℝ} (hη : η ≤ 1) (hU : ((finProjXY U).card : ℝ) ≤ η * (N : ℝ) ^ 2) (z : Fin N) :
    ((pureSliceX U V W z).card : ℝ) / N + ((pureSliceY U V W z).card : ℝ) / N ≤
      2 - 2 * Real.sqrt (1 - η) := am_gm_projXY hN _ _ (finProjXY U) (fun x y hxy ↦ by
    rw [mem_finProjXY]; rcases hxy with hx | hy
    · exact ⟨z, pureSliceX_forall_mem hUVW hx y⟩
    · exact ⟨z, pureSliceY_forall_mem hUVW hy x⟩) hη hU
private lemma cntPureX_eq_two_sum_le {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ)
    {z : Fin N} (h2 : cntPureX A B C z = 2) : lambdaZ A B C z ≤ min (gX A B C) 1 := by
  have he := emptyY_of_cntPureX_ge_two A B C hABC z (by omega)
  have hlY0 : lambdaY A B C z = 0 := by
    simp [lambdaY, deltaY, ← cntPureX_eq_three_iff, h2, Finset.not_nonempty_iff_eq_empty.mp he.1,
      Finset.not_nonempty_iff_eq_empty.mp he.2.1, Finset.not_nonempty_iff_eq_empty.mp he.2.2]
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsub : ∀ U V W, U ∪ V ∪ W = Finset.univ → ((pureSliceX U V W z).card : ℝ) / N ≤ alphaX U :=
    fun U V W hU ↦ by
      dsimp only [alphaX]; gcongr; intro x hx
      simp only [fullLineX, Finset.mem_filter, Finset.mem_univ, true_and, mem_finProjXY]
      exact fun y ↦ ⟨z, pureSliceX_forall_mem hU hx y⟩
  have haA := hsub A B C hABC; have haB := hsub B C A (union_cyc hABC)
  have haC := hsub C A B (union_cyc (union_cyc hABC))
  have hc0 : ∀ U V W, ¬(pureSliceX U V W z).Nonempty →
      ((pureSliceX U V W z).card : ℝ) / N = 0 := fun _ _ _ h ↦ by
    simp [Finset.not_nonempty_iff_eq_empty.mp h]
  have hle_gX : lambdaX A B C z ≤ gX A B C := by
    rw [lambdaX, show deltaX A B C z = 0 from by simp [deltaX, he.1], sub_zero, add_div, add_div]
    have hc : ¬(pureSliceX A B C z).Nonempty ∨ ¬(pureSliceX B C A z).Nonempty ∨
        ¬(pureSliceX C A B z).Nonempty := by
      by_contra h; push Not at h; have h3 := (cntPureX_eq_three_iff A B C z).mpr h; omega
    dsimp only [gX]; rcases hc with hne | hne | hne
    · rw [hc0 _ _ _ hne, zero_add]; linarith [le_max_left (alphaX B + alphaX C)
        (alphaX A + alphaX C), le_max_right (alphaX A + alphaX B)
        (max (alphaX B + alphaX C) (alphaX A + alphaX C))]
    · rw [hc0 _ _ _ hne, add_zero]; linarith [le_max_right (alphaX B + alphaX C)
        (alphaX A + alphaX C), le_max_right (alphaX A + alphaX B)
        (max (alphaX B + alphaX C) (alphaX A + alphaX C))]
    · rw [hc0 _ _ _ hne, add_zero]; linarith [le_max_left (alphaX A + alphaX B)
        (max (alphaX B + alphaX C) (alphaX A + alphaX C))]
  rw [lambdaZ, hlY0, add_zero]; exact le_min hle_gX (lambdaX_le_one hN A B C z)
private lemma finProjXY_card_swapXY {N : ℕ} (S : Finset (Fin N × Fin N × Fin N)) :
    (finProjXY (swapXY S)).card = (finProjXY S).card := Finset.card_bij (fun p _ ↦ (p.2, p.1))
    (fun ⟨x, y⟩ h ↦ by rw [mem_finProjXY] at h ⊢; simpa [mem_swapXY] using h)
    (fun _ _ _ _ h ↦ by simp only [Prod.ext_iff] at h; exact Prod.ext h.2 h.1)
    (fun ⟨x, y⟩ h ↦ ⟨(y, x), by rw [mem_finProjXY] at h ⊢; simpa [mem_swapXY] using h, rfl⟩)
private lemma lambdaZ_le_u_of_X_only {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ)
    {η : ℝ} (hη : η ≤ 1) (hA : ((finProjXY A).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    (hB : ((finProjXY B).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    (hC : ((finProjXY C).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    {z : Fin N} (h1X : cntPureX A B C z ≤ 1) :
    ((pureSliceX A B C z).card : ℝ) / N + ((pureSliceX B C A z).card : ℝ) / N +
      ((pureSliceX C A B z).card : ℝ) / N ≤ 2 - 2 * Real.sqrt (1 - η) := by
  have hle1 : ∀ c1 c2 : Fin 3, c1 ≠ c2 → (0, c1) ∈ pureSupport A B C z →
      (0, c2) ∉ pureSupport A B C z := fun c1 c2 hne hc1 hc2 ↦ by
    have hc := (Finset.card_le_card (show {(0, c1), (0, c2)} ⊆
      (pureSupport A B C z).filter (fun p ↦ p.1 = 0) from fun p hp ↦ by
        rcases Finset.mem_insert.mp hp with rfl | hp' <;>
          [simp [hc1]; (rw [Finset.mem_singleton.mp hp']; simp [hc2])])).trans h1X
    rw [Finset.card_pair (by simp [hne])] at hc; omega
  have hle_at : ∀ U V W, U ∪ V ∪ W = Finset.univ → ((finProjXY U).card : ℝ) ≤ η * (N : ℝ) ^ 2 →
      ((pureSliceX U V W z).card : ℝ) / N ≤ 2 - 2 * Real.sqrt (1 - η) := fun U V W hU hP ↦ by
    have : (0 : ℝ) ≤ ((pureSliceY U V W z).card : ℝ) / N := by positivity
    linarith [pureSlice_XY_am_gm hN U V W hU hη hP z]
  by_cases hnA : (0, 0) ∈ pureSupport A B C z
  · have hB0 : (pureSliceX B C A z).card = 0 := by simpa [pureCard] using hle1 0 1 (by decide) hnA
    have hC0 : (pureSliceX C A B z).card = 0 := by simpa [pureCard] using hle1 0 2 (by decide) hnA
    rw [hB0, hC0]; simp only [Nat.cast_zero, zero_div, add_zero]; exact hle_at A B C hABC hA
  · have hA0 : (pureSliceX A B C z).card = 0 := by simpa [pureCard] using hnA
    rw [hA0]; simp only [Nat.cast_zero, zero_div, zero_add]
    by_cases hnB : (0, 1) ∈ pureSupport A B C z
    · have hC0 : (pureSliceX C A B z).card = 0 := by simpa [pureCard] using hle1 1 2 (by decide) hnB
      rw [hC0]; simp only [Nat.cast_zero, zero_div, add_zero]
      exact hle_at B C A (union_cyc hABC) hB
    · have hB0 : (pureSliceX B C A z).card = 0 := by simpa [pureCard] using hnB
      rw [hB0]; simp only [Nat.cast_zero, zero_div, zero_add]
      exact hle_at C A B (union_cyc (union_cyc hABC)) hC
private lemma color_only_le_u {N : ℕ} (hN : 0 < N)
    {U V W : Finset (Fin N × Fin N × Fin N)} (hUVW : U ∪ V ∪ W = Finset.univ)
    {η : ℝ} (hη : η ≤ 1) (hU : ((finProjXY U).card : ℝ) ≤ η * (N : ℝ) ^ 2) {z : Fin N}
    (hV0 : (pureSliceX V W U z).card = 0) (hW0 : (pureSliceX W U V z).card = 0)
    (hV1 : (pureSliceY V W U z).card = 0) (hW1 : (pureSliceY W U V z).card = 0) :
    ((pureSliceX U V W z).card + (pureSliceY U V W z).card : ℝ) / N +
    ((pureSliceX V W U z).card + (pureSliceY V W U z).card : ℝ) / N +
    ((pureSliceX W U V z).card + (pureSliceY W U V z).card : ℝ) / N ≤
      2 - 2 * Real.sqrt (1 - η) := by
  rw [hV0, hW0, hV1, hW1]; simp only [Nat.cast_zero, add_zero, zero_div]
  simpa [add_div] using pureSlice_XY_am_gm hN U V W hUVW hη hU z
private lemma lambdaZ_le_u_of_le_one {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ)
    {η : ℝ} (hη : η ≤ 1) (hA : ((finProjXY A).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    (hB : ((finProjXY B).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    (hC : ((finProjXY C).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    {z : Fin N} (h1X : cntPureX A B C z ≤ 1) (h1Y : cntPureY A B C z ≤ 1) :
    lambdaZ A B C z ≤ 2 - 2 * Real.sqrt (1 - η) := by
  have hdY0 : deltaY A B C z = 0 := by
    have h3 : cntPureX A B C z ≠ 3 := by omega
    simp only [deltaY, ← cntPureX_eq_three_iff, h3]; simp
  have hdX0 : deltaX A B C z = 0 := by
    have h3 : cntPureX (swapXY A) (swapXY B) (swapXY C) z ≠ 3 := by rw [cntPureX_swapXY]; omega
    rw [← deltaY_swapXY]; simp only [deltaY, ← cntPureX_eq_three_iff, h3]; simp
  have hn : ∀ {s : Finset (Fin 2 × Fin 3)} (p : Fin 2 × Fin 3),
      pureSupport A B C z ⊆ s → p ∉ s → pureCard A B C z p = 0 := fun p hs hp ↦
    Nat.eq_zero_of_not_pos fun h ↦ hp (hs (mem_pureSupport_iff.mpr h))
  rw [show lambdaZ A B C z =
      ((pureSliceX A B C z).card + (pureSliceY A B C z).card : ℝ) / N +
      ((pureSliceX B C A z).card + (pureSliceY B C A z).card : ℝ) / N +
      ((pureSliceX C A B z).card + (pureSliceY C A B z).card : ℝ) / N by
    simp only [lambdaZ, lambdaX, lambdaY, hdX0, hdY0, sub_zero]; ring]
  rcases threePartSupport A B C hABC z with h0 | h1 | h2 | hX | hY
  · exact color_only_le_u hN hABC hη hA
      (hn (0, 1) h0 (by decide)) (hn (0, 2) h0 (by decide))
      (hn (1, 1) h0 (by decide)) (hn (1, 2) h0 (by decide))
  · have := color_only_le_u hN (union_cyc hABC) hη hB
      (hn (0, 2) h1 (by decide)) (hn (0, 0) h1 (by decide))
      (hn (1, 2) h1 (by decide)) (hn (1, 0) h1 (by decide)); linarith
  · have := color_only_le_u hN (union_cyc (union_cyc hABC)) hη hC
      (hn (0, 0) h2 (by decide)) (hn (0, 1) h2 (by decide))
      (hn (1, 0) h2 (by decide)) (hn (1, 1) h2 (by decide)); linarith
  · rw [show (pureSliceY A B C z).card = 0 from hn (1, 0) hX (by decide),
      show (pureSliceY B C A z).card = 0 from hn (1, 1) hX (by decide),
      show (pureSliceY C A B z).card = 0 from hn (1, 2) hX (by decide)]
    simpa [add_div] using lambdaZ_le_u_of_X_only hN A B C hABC hη hA hB hC h1X
  · rw [show (pureSliceX A B C z).card = 0 from hn (0, 0) hY (by decide),
      show (pureSliceX B C A z).card = 0 from hn (0, 1) hY (by decide),
      show (pureSliceX C A B z).card = 0 from hn (0, 2) hY (by decide)]
    simpa [add_div] using lambdaZ_le_u_of_X_only hN (swapXY A) (swapXY B) (swapXY C)
      (swapXY_union_univ hABC) hη (by simpa [finProjXY_card_swapXY] using hA)
      (by simpa [finProjXY_card_swapXY] using hB)
      (by simpa [finProjXY_card_swapXY] using hC) (by simpa using h1Y)

/-- Upper bound `E_z[lambda_z] ≤ q * u(eta) + q_X * min(g_X, 1) + q_Y * min(g_Y, 1)`. -/
theorem lambda_avg_le {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ)
    {η : ℝ} (hη : η ≤ 1) (hA : ((finProjXY A).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    (hB : ((finProjXY B).card : ℝ) ≤ η * (N : ℝ) ^ 2)
    (hC : ((finProjXY C).card : ℝ) ≤ η * (N : ℝ) ^ 2) :
    (∑ z : Fin N, lambdaZ A B C z) / N ≤
      qXY0 A B C * (2 - 2 * Real.sqrt (1 - η)) +
      qX A B C * min (gX A B C) 1 + qY A B C * min (gY A B C) 1 := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; let u := 2 - 2 * Real.sqrt (1 - η)
  have hη0 : 0 ≤ η := nonneg_of_mul_nonneg_left ((by positivity :
    (0 : ℝ) ≤ ((finProjXY A).card : ℝ)).trans hA) (pow_pos hNpos 2)
  have hu0 : 0 ≤ u := by dsimp [u]; linarith [Real.sqrt_le_one.mpr (by linarith : 1 - η ≤ 1)]
  have hgX0 : 0 ≤ min (gX A B C) 1 :=
    le_min (le_max_of_le_left (by dsimp only [alphaX]; positivity)) zero_le_one
  have hgY0 : 0 ≤ min (gY A B C) 1 :=
    le_min (le_max_of_le_left (by dsimp only [alphaY]; positivity)) zero_le_one
  have h_lam3 : ∀ U V W : Finset (Fin N × Fin N × Fin N), U ∪ V ∪ W = Finset.univ →
      ∀ z, cntPureX U V W z = 3 → lambdaZ U V W z ≤ 0 := fun U V W hUVW z h3X ↦ by
    have he := emptyY_of_cntPureX_ge_two U V W hUVW z (by omega)
    have hlY : lambdaY U V W z = -1 := by
      simp [lambdaY, deltaY, (cntPureX_eq_three_iff U V W z).mp h3X,
        Finset.not_nonempty_iff_eq_empty.mp he.1, Finset.not_nonempty_iff_eq_empty.mp he.2.1,
        Finset.not_nonempty_iff_eq_empty.mp he.2.2]
    have := lambdaX_le_one hN U V W z; rw [lambdaZ]; linarith
  have hpoint : ∀ z : Fin N, lambdaZ A B C z ≤
      (if cntPureX A B C z ≤ 1 ∧ cntPureY A B C z ≤ 1 then u else 0) +
      (if cntPureX A B C z = 2 then min (gX A B C) 1 else 0) +
      (if cntPureY A B C z = 2 then min (gY A B C) 1 else 0) := fun z ↦ by
    by_cases h3X : cntPureX A B C z = 3
    · have := h_lam3 A B C hABC z h3X; split_ifs <;> linarith [hgX0, hgY0, hu0]
    · by_cases h3Y : cntPureY A B C z = 3
      · have hlZ : lambdaZ A B C z ≤ 0 := by
          simpa using h_lam3 (swapXY A) (swapXY B) (swapXY C) (swapXY_union_univ hABC) z
            (by simpa using h3Y)
        split_ifs <;> linarith [hgX0, hgY0, hu0]
      · by_cases h2X : cntPureX A B C z = 2
        · have hle := cntPureX_eq_two_sum_le hN A B C hABC h2X
          have he := emptyY_of_cntPureX_ge_two A B C hABC z (by omega)
          have hY0 : cntPureY A B C z = 0 := by
            rw [cntPureY, show (pureSupport A B C z).filter (fun p ↦ p.1 = 1) = ∅ from by
              rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
              fin_cases p <;> simp [pureCard, Finset.card_pos, he.1, he.2.1, he.2.2] at hp]
            simp
          split_ifs <;> first | omega | linarith
        · by_cases h2Y : cntPureY A B C z = 2
          · have hle : lambdaZ A B C z ≤ min (gY A B C) 1 := by
              simpa using cntPureX_eq_two_sum_le hN (swapXY A) (swapXY B) (swapXY C)
                (swapXY_union_univ hABC) (by simpa using h2Y)
            split_ifs <;> first | omega | linarith
          · have h1X : cntPureX A B C z ≤ 1 := by have := cntPureX_le_3 A B C z; omega
            have h1Y : cntPureY A B C z ≤ 1 := by
              have : cntPureY A B C z ≤ 3 := by
                simpa using cntPureX_le_3 (swapXY A) (swapXY B) (swapXY C) z
              omega
            have hle := lambdaZ_le_u_of_le_one hN A B C hABC hη hA hB hC h1X h1Y
            split_ifs <;> first | omega | (simp only [add_zero]; exact hle)
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ hpoint z
  simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul] at hsum
  refine (div_le_div_of_nonneg_right hsum hNpos.le).trans_eq ?_; simp only [qXY0, qX, qY, u]; ring

/-- Coupling bounds `q_X + E_z[lambda_{Yz}] ≤ 1` and `q_Y + E_z[lambda_{Xz}] ≤ 1`. -/
theorem qX_add_lambdaY_le_one {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ) :
    qX A B C + (∑ z : Fin N, lambdaY A B C z) / N ≤ 1 ∧
    qY A B C + (∑ z : Fin N, lambdaX A B C z) / N ≤ 1 := by
  have hmain : ∀ U V W : Finset (Fin N × Fin N × Fin N), U ∪ V ∪ W = Finset.univ →
      qX U V W + (∑ z : Fin N, lambdaY U V W z) / N ≤ 1 := fun U V W hUVW ↦ by
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
    have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ show
        (if cntPureX U V W z = 2 then (1 : ℝ) else 0) + lambdaY U V W z ≤ 1 from by
      by_cases h2 : cntPureX U V W z = 2
      · have he := emptyY_of_cntPureX_ge_two U V W hUVW z (by omega)
        simp [h2, lambdaY, deltaY, ← cntPureX_eq_three_iff,
          Finset.not_nonempty_iff_eq_empty.mp he.1, Finset.not_nonempty_iff_eq_empty.mp he.2.1,
          Finset.not_nonempty_iff_eq_empty.mp he.2.2]
      · simp [h2, lambdaY_le_one hN U V W z]
    simp only [Finset.sum_add_distrib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_one, Finset.card_univ, Fintype.card_fin] at hsum
    have hdiv := div_le_div_of_nonneg_right hsum hNpos.le
    rwa [add_div, div_self hNpos.ne'] at hdiv
  exact ⟨hmain A B C hABC,
    by simpa using hmain (swapXY A) (swapXY B) (swapXY C) (swapXY_union_univ hABC)⟩

private lemma opt_core {q q1 q2 a b : ℝ} (hq : 0 ≤ q) (hq1 : 0 ≤ q1) (hq2 : 0 ≤ q2)
    (hsumq : q + q1 + q2 ≤ 1) (hq1_le : q1 ≤ 3 * etaStar - 1) (ha_le : a ≤ 1) (hb_le_a : b ≤ a)
    (hab : a + b ≤ 2 * etaStar + (2 - 2 * Real.sqrt (1 - etaStar))) :
    q * (2 - 2 * Real.sqrt (1 - etaStar)) + q1 * a + q2 * b ≤ 4 - 6 * etaStar := by
  let u := 2 - 2 * Real.sqrt (1 - etaStar); let r := 3 * etaStar - 1; let S := 2 * etaStar + u
  have hge := etaStar_ge; have hle := etaStar_le
  have hsq := Real.sq_sqrt (by linarith : 0 ≤ 1 - etaStar)
  have hsp := Real.sqrt_nonneg (1 - etaStar)
  have hlo : (0.6 : ℝ) < Real.sqrt (1 - etaStar) := by nlinarith
  have hhi : Real.sqrt (1 - etaStar) < (0.7 : ℝ) := by nlinarith
  have hu1 : u ≤ 1 := by dsimp [u]; linarith
  have huS : u ≤ S - 1 := by dsimp [S]; linarith
  have hrg : 1 - r ≤ r := by dsimp [r]; linarith
  have hr1 : 0 ≤ 1 - r := by dsimp [r]; linarith
  have heq : r + (1 - r) * (S - 1) = 4 - 6 * etaStar := by dsimp [r, S, u]; linarith [etaStar_spec]
  by_cases hbu : b ≤ u
  · have h1 : q * u + q1 * a + q2 * b ≤ (q + q2) * u + q1 := by
      linarith [mul_le_of_le_one_right hq1 ha_le, mul_le_mul_of_nonneg_left hbu hq2]
    have h2 : (q + q2) * u + q1 ≤ (1 - q1) * u + q1 := by
      linarith [mul_le_mul_of_nonneg_right (show q + q2 ≤ 1 - q1 by linarith) (by linarith : 0 ≤ u)]
    have h3 : (1 - q1) * u + q1 ≤ (1 - r) * u + r := by
      linarith [mul_le_mul_of_nonneg_right hq1_le (by linarith : 0 ≤ 1 - u)]
    linarith [mul_le_mul_of_nonneg_left huS hr1]
  · have hub : u < b := lt_of_not_ge hbu
    have h1 : q * u + q1 * a + q2 * b ≤ (q + q2) * b + q1 * a := by
      linarith [mul_le_mul_of_nonneg_left hub.le hq]
    have h2 : (q + q2) * b + q1 * a ≤ (1 - q1) * b + q1 * a := by
      linarith [mul_le_mul_of_nonneg_right (show q + q2 ≤ 1 - q1 by linarith) (by linarith : 0 ≤ b)]
    have h3 : (1 - q1) * b + q1 * a ≤ (1 - r) * b + r * a := by
      linarith [mul_le_mul_of_nonneg_right hq1_le (by linarith : 0 ≤ a - b)]
    linarith [mul_le_of_le_one_right (by linarith : 0 ≤ 2 * r - 1) ha_le,
      mul_le_mul_of_nonneg_left hab hr1,
      show (1 - r) * b + r * a = (2 * r - 1) * a + (1 - r) * (a + b) by ring]

private lemma sum_finProjXZ_ge {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ) :
    (2 - (∑ z : Fin N, lambdaX A B C z) / N) * (N : ℝ) ^ 2 ≤
      ((finProjXZ A).card + (finProjXZ B).card + (finProjXZ C).card : ℝ) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hsum := Finset.sum_le_sum fun z (_ : z ∈ Finset.univ) ↦ slice_proj_X_lower hN A B C hABC z
  rw [← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul,
    Finset.card_univ, Fintype.card_fin, Finset.sum_add_distrib, Finset.sum_add_distrib,
    ← Nat.cast_sum, ← Nat.cast_sum, ← Nat.cast_sum, ← card_finProjXZ_eq_sum,
    ← card_finProjXZ_eq_sum, ← card_finProjXZ_eq_sum] at hsum
  refine le_trans (le_of_eq ?_) hsum; field_simp [hNpos.ne']
private lemma q_sum_le_one {N : ℕ} (hN : 0 < N)
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ) :
    qXY0 A B C + qX A B C + qY A B C ≤ 1 := by
  let S0 := Finset.univ.filter fun z : Fin N ↦ cntPureX A B C z ≤ 1 ∧ cntPureY A B C z ≤ 1
  let SX := Finset.univ.filter fun z : Fin N ↦ cntPureX A B C z = 2
  let SY := Finset.univ.filter fun z : Fin N ↦ cntPureY A B C z = 2
  have d0X : Disjoint S0 SX := Finset.disjoint_left.2 fun z h0 hX ↦ by
    simp only [S0, SX, Finset.mem_filter] at h0 hX; omega
  have d0Y : Disjoint S0 SY := Finset.disjoint_left.2 fun z h0 hY ↦ by
    simp only [S0, SY, Finset.mem_filter] at h0 hY; omega
  have dXY : Disjoint SX SY := Finset.disjoint_left.2 fun z hX hY ↦ by
    simp only [SX, SY, Finset.mem_filter] at hX hY
    have he := emptyY_of_cntPureX_ge_two A B C hABC z (by omega)
    have : cntPureY A B C z = 0 := by
      rw [cntPureY, show (pureSupport A B C z).filter (fun p ↦ p.1 = 1) = ∅ from by
        rw [Finset.eq_empty_iff_forall_notMem]; intro p hp
        fin_cases p <;> simp [pureCard, Finset.card_pos, he.1, he.2.1, he.2.2] at hp]; simp
    omega
  have hcard : S0.card + SX.card + SY.card ≤ N := by
    rw [← Finset.card_union_of_disjoint d0X,
      ← Finset.card_union_of_disjoint (Finset.disjoint_union_left.2 ⟨d0Y, dXY⟩)]
    exact (Finset.card_le_univ _).trans_eq (Fintype.card_fin N)
  change (S0.card : ℝ) / N + (SX.card : ℝ) / N + (SY.card : ℝ) / N ≤ 1
  rw [← add_div, ← add_div, div_le_one (Nat.cast_pos.mpr hN)]; exact_mod_cast hcard
private lemma gX_add_gY_le {N : ℕ} (hN : 0 < N) (A B C : Finset (Fin N × Fin N × Fin N))
    (hA : ((finProjXY A).card : ℝ) ≤ etaStar * (N : ℝ) ^ 2)
    (hB : ((finProjXY B).card : ℝ) ≤ etaStar * (N : ℝ) ^ 2)
    (hC : ((finProjXY C).card : ℝ) ≤ etaStar * (N : ℝ) ^ 2) :
    gX A B C + gY A B C ≤ 2 * etaStar + (2 - 2 * Real.sqrt (1 - etaStar)) := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hη : etaStar ≤ 1 := by linarith [etaStar_le]
  have ha_am : ∀ S, ((finProjXY S).card : ℝ) ≤ etaStar * (N : ℝ) ^ 2 →
      alphaX S + alphaY S ≤ 2 - 2 * Real.sqrt (1 - etaStar) := fun S hS ↦
    am_gm_projXY hN _ _ (finProjXY S) (fun x y hxy ↦ by
      simp only [fullLineX, fullLineY, Finset.mem_filter, Finset.mem_univ, true_and] at hxy
      rcases hxy with hx | hy <;> [exact hx y; exact hy x]) hη hS
  have h_aux : ∀ U, ((finProjXY U).card : ℝ) ≤ etaStar * (N : ℝ) ^ 2 → alphaX U ≤ etaStar :=
    fun U hU ↦ le_of_mul_le_mul_right (by
      have hcr : ((fullLineX (finProjXY U)).card : ℝ) * N ≤ (finProjXY U).card := by
        exact_mod_cast (by
          simpa [Finset.card_product, Fintype.card_fin] using Finset.card_le_card
            (show fullLineX (finProjXY U) ×ˢ Finset.univ ⊆ finProjXY U from fun ⟨x, y⟩ hxy ↦ by
              simp only [Finset.mem_product, fullLineX, Finset.mem_filter, Finset.mem_univ,
                true_and, and_true] at hxy; exact hxy y))
      calc alphaX U * (N : ℝ) ^ 2 = ((fullLineX (finProjXY U)).card : ℝ) * N := by
            dsimp only [alphaX]; field_simp [hNpos.ne']
        _ ≤ (finProjXY U).card := hcr
        _ ≤ etaStar * (N : ℝ) ^ 2 := hU) (pow_pos hNpos 2)
  have hal : ∀ S, ((finProjXY S).card : ℝ) ≤ etaStar * (N : ℝ) ^ 2 →
      alphaX S ≤ etaStar ∧ alphaY S ≤ etaStar := fun S hS ↦ ⟨h_aux S hS, by
    rw [← alphaX_swapXY]; exact h_aux (swapXY S) (by simpa [finProjXY_card_swapXY] using hS)⟩
  have hu2 : 2 - 2 * Real.sqrt (1 - etaStar) ≤ 2 * etaStar := by
    have hsq := Real.sq_sqrt (by linarith [etaStar_le] : 0 ≤ 1 - etaStar)
    have := Real.sqrt_nonneg (1 - etaStar); nlinarith [etaStar_ge, etaStar_le]
  have hgX_mem : ∀ U V W : Finset (Fin N × Fin N × Fin N), gX U V W = alphaX U + alphaX V ∨
      gX U V W = alphaX V + alphaX W ∨ gX U V W = alphaX U + alphaX W := fun U V W ↦ by
    dsimp only [gX]; rcases max_choice (alphaX U + alphaX V)
        (max (alphaX V + alphaX W) (alphaX U + alphaX W)) with h1 | h1
    · exact Or.inl h1
    · rcases max_choice (alphaX V + alphaX W) (alphaX U + alphaX W) with h2 | h2
      · exact Or.inr (Or.inl (h1.trans h2))
      · exact Or.inr (Or.inr (h1.trans h2))
  have hY := hgX_mem (swapXY A) (swapXY B) (swapXY C); simp only [gX_swapXY, alphaX_swapXY] at hY
  rcases hgX_mem A B C with hX | hX | hX <;> rcases hY with hY | hY | hY <;>
    linarith [ha_am A hA, ha_am B hB, ha_am C hC, (hal A hA).1, (hal A hA).2,
      (hal B hB).1, (hal B hB).2, (hal C hC).1, (hal C hC).2, hu2]
/-- Theorem 7 (`partition-multiple.tex`, lines 110–115, repaired to `etaStar ∈ [0.5237, 0.524]`
and generalized to any 3-cover `A ∪ B ∪ C = Finset.univ`, hence in particular any 3-partition):
at least one of the nine `2`-dimensional axis-parallel projections of `A, B, C` has size at least
`etaStar * N^2`. -/
theorem thm_three_part_cube_proj {N : ℕ}
    (A B C : Finset (Fin N × Fin N × Fin N)) (hABC : A ∪ B ∪ C = Finset.univ) :
    ∃ S ∈ ([A, B, C] : List (Finset (Fin N × Fin N × Fin N))),
      etaStar * (N : ℝ) ^ 2 ≤ ((finProjXY S).card : ℝ) ∨
      etaStar * (N : ℝ) ^ 2 ≤ ((finProjYZ S).card : ℝ) ∨
      etaStar * (N : ℝ) ^ 2 ≤ ((finProjXZ S).card : ℝ) := by
  by_cases hN0 : N = 0
  · subst hN0; exact ⟨A, by simp, Or.inl (by simp)⟩
  have hN : 0 < N := Nat.pos_of_ne_zero hN0; have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  by_contra hcontra; push Not at hcontra
  have hA := hcontra A (by simp); have hB := hcontra B (by simp); have hC := hcontra C (by simp)
  have h_avg := lambda_avg_le hN A B C hABC (by linarith [etaStar_le]) hA.1.le hB.1.le hC.1.le
  have h_XZ := sum_finProjXZ_ge hN A B C hABC
  have h_YZ : (2 - (∑ z : Fin N, lambdaY A B C z) / N) * (N : ℝ) ^ 2 ≤
      ((finProjYZ A).card + (finProjYZ B).card + (finProjYZ C).card : ℝ) := by
    have hcard : ∀ S : Finset (Fin N × Fin N × Fin N),
        (finProjXZ (swapXY S)).card = (finProjYZ S).card := fun S ↦ by
      rw [card_finProjXZ_eq_sum, card_finProjYZ_eq_sum]; simp
    simpa [hcard] using sum_finProjXZ_ge hN (swapXY A) (swapXY B) (swapXY C)
      (swapXY_union_univ hABC)
  have h_lamX_gt : 2 - 3 * etaStar < (∑ z : Fin N, lambdaX A B C z) / N := by
    linarith [lt_of_mul_lt_mul_right (h_XZ.trans_lt (show _ < 3 * etaStar * (N : ℝ) ^ 2 by
      linarith [hA.2.2, hB.2.2, hC.2.2])) (pow_nonneg hNpos.le 2)]
  have h_lamY_gt : 2 - 3 * etaStar < (∑ z : Fin N, lambdaY A B C z) / N := by
    linarith [lt_of_mul_lt_mul_right (h_YZ.trans_lt (show _ < 3 * etaStar * (N : ℝ) ^ 2 by
      linarith [hA.2.1, hB.2.1, hC.2.1])) (pow_nonneg hNpos.le 2)]
  have hq_coup := qX_add_lambdaY_le_one hN A B C hABC
  have hmin_sum := (add_le_add (min_le_left (gX A B C) 1) (min_le_left (gY A B C) 1)).trans
    (gX_add_gY_le hN A B C hA.1.le hB.1.le hC.1.le)
  have hopt : qXY0 A B C * (2 - 2 * Real.sqrt (1 - etaStar)) +
      qX A B C * min (gX A B C) 1 + qY A B C * min (gY A B C) 1 ≤ 4 - 6 * etaStar := by
    have hq0 : 0 ≤ qXY0 A B C := by dsimp only [qXY0]; positivity
    have hq1 : 0 ≤ qX A B C := by dsimp only [qX]; positivity
    have hq2 : 0 ≤ qY A B C := by dsimp only [qY]; positivity
    rcases le_total (min (gY A B C) 1) (min (gX A B C) 1) with hba | hab
    · exact opt_core hq0 hq1 hq2 (q_sum_le_one hN A B C hABC) (by linarith)
        (min_le_right _ _) hba hmin_sum
    · have := opt_core hq0 hq2 hq1 (by linarith [q_sum_le_one hN A B C hABC]) (by linarith)
        (min_le_right _ _) hab (by linarith); linarith
  have hlamZ_le := h_avg.trans hopt
  have h4 : 6 * etaStar ≤ (2 - (∑ z : Fin N, lambdaX A B C z) / N) +
      (2 - (∑ z : Fin N, lambdaY A B C z) / N) := by
    simp only [lambdaZ, Finset.sum_add_distrib, add_div] at hlamZ_le; linarith
  have h5 : 6 * etaStar * (N : ℝ) ^ 2 ≤ (2 - (∑ z : Fin N, lambdaX A B C z) / N) * (N : ℝ) ^ 2 +
      (2 - (∑ z : Fin N, lambdaY A B C z) / N) * (N : ℝ) ^ 2 := by nlinarith [pow_nonneg hNpos.le 2]
  linarith [hA.2.1, hA.2.2, hB.2.1, hB.2.2, hC.2.1, hC.2.2]
end SliceMachinery
section OpenCoverCorollary
private noncomputable def gridSubcube (N : ℕ) (i j k : Fin N) : Set (Fin 3 → ℝ) :=
  Set.pi Set.univ fun m : Fin 3 ↦
    let c : ℕ := if m = 0 then i.val else if m = 1 then j.val else k.val
    Set.Icc ((c : ℝ) / N) (((c : ℝ) + 1) / N)
private noncomputable def gridCenter (N : ℕ) (i j k : Fin N) : Fin 3 → ℝ := fun m : Fin 3 ↦
  let c : ℕ := if m = 0 then i.val else if m = 1 then j.val else k.val
  ((c : ℝ) + 1 / 2) / N
private lemma grid_props {N : ℕ} (hN : 0 < N) {δ : ℝ} (hδ : (1 : ℝ) / N < δ) (i j k : Fin N) :
    gridCenter N i j k ∈ unitCube3 ∧ gridSubcube N i j k ⊆ unitCube3 ∧
      gridSubcube N i j k ⊆ Metric.ball (gridCenter N i j k) δ := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  have hmr : ∀ m : Fin 3, ((if m = 0 then i.val else if m = 1 then j.val else k.val : ℕ) : ℝ) +
      1 ≤ N := fun m ↦ by exact_mod_cast (by fin_cases m <;> simp :
    (if m = 0 then i.val else if m = 1 then j.val else k.val) + 1 ≤ N)
  refine ⟨fun m _ ↦ ⟨div_nonneg (by positivity) hNpos.le,
      (div_le_one hNpos).mpr (by linarith [hmr m])⟩,
    fun x hx m _ ↦ ⟨le_trans (div_nonneg (Nat.cast_nonneg _) hNpos.le) (hx m (Set.mem_univ _)).1,
      (hx m (Set.mem_univ _)).2.trans ((div_le_one hNpos).mpr (hmr m))⟩,
    fun x hx ↦ Metric.mem_ball.mpr <| (dist_pi_le_iff (by positivity) |>.mpr fun m ↦ by
      have hm := hx m (Set.mem_univ _); dsimp only [gridCenter, gridSubcube] at hm ⊢
      rw [Real.dist_eq, abs_sub_le_iff, add_div]
      have hh : (1 / 2 : ℝ) / N = 1 / (2 * (N : ℝ)) := by ring
      have ho : (1 : ℝ) / N = (1 / 2 : ℝ) / N + (1 / 2 : ℝ) / N := by ring
      rw [add_div] at hm; exact ⟨by linarith [hm.2], by linarith [hm.1]⟩).trans_lt
      ((show (1 : ℝ) / (2 * N) < 1 / N by
        rw [one_div_lt_one_div (by positivity) hNpos]; linarith).trans hδ)⟩
private lemma volume_ge_of_openSquares {N : ℕ} (hN : 0 < N)
    (P : Finset (Fin N × Fin N)) (T : Set (Fin 2 → ℝ))
    (hsub : ∀ p ∈ P, box2 (Set.Ioo ((p.1.val : ℝ) / N) (((p.1.val : ℝ) + 1) / N))
      (Set.Ioo ((p.2.val : ℝ) / N) (((p.2.val : ℝ) + 1) / N)) ⊆ T)
    (hcard : etaStar * (N : ℝ) ^ 2 ≤ (P.card : ℝ)) :
    ENNReal.ofReal etaStar ≤ MeasureTheory.volume T := by
  have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  let sqSet (p : Fin N × Fin N) : Set (Fin 2 → ℝ) :=
    box2 (Set.Ioo ((p.1.val : ℝ) / N) (((p.1.val : ℝ) + 1) / N))
         (Set.Ioo ((p.2.val : ℝ) / N) (((p.2.val : ℝ) + 1) / N))
  have hsep : ∀ a b : Fin N, a ≠ b → Disjoint (Set.Ioo ((a.val : ℝ) / N) (((a.val : ℝ) + 1) / N))
      (Set.Ioo ((b.val : ℝ) / N) (((b.val : ℝ) + 1) / N)) := fun a b hne ↦
    Set.disjoint_left.mpr fun _ h1 h2 ↦ by
      rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hlt
      · have : ((a.val : ℝ) + 1) / N ≤ (b.val : ℝ) / N := by gcongr; exact_mod_cast hlt
        linarith [h1.2, h2.1]
      · have : ((b.val : ℝ) + 1) / N ≤ (a.val : ℝ) / N := by gcongr; exact_mod_cast hlt
        linarith [h2.2, h1.1]
  have hdisj : Set.PairwiseDisjoint (↑P) sqSet := fun p1 _ p2 _ hne ↦ by
    rw [Function.onFun, Set.disjoint_left]; intro q h1 h2; simp only [sqSet, mem_box2_iff] at h1 h2
    by_cases he : p1.1 = p2.1
    · exact (Set.disjoint_left.mp (hsep p1.2 p2.2 fun h ↦ hne (Prod.ext he h))) h1.2 h2.2
    · exact (Set.disjoint_left.mp (hsep p1.1 p2.1 he)) h1.1 h2.1
  have hvol_U : MeasureTheory.volume (⋃ p ∈ P, sqSet p) =
      (P.card : ENNReal) * ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
    rw [MeasureTheory.measure_biUnion_finset hdisj fun _ _ ↦
      measurableSet_box2 measurableSet_Ioo measurableSet_Ioo]
    have hsq : ∀ p : Fin N × Fin N, MeasureTheory.volume (sqSet p) =
        ENNReal.ofReal (1 / (N : ℝ) ^ 2) := fun p ↦ by
      dsimp only [sqSet]; rw [volume_box2_ofReal (l0 := 1 / N) (l1 := 1 / N)
        (by rw [Real.volume_Ioo]; congr 1; field_simp [hNpos.ne']; ring)
        (by rw [Real.volume_Ioo]; congr 1; field_simp [hNpos.ne']; ring) (by positivity)]
      congr 1; ring
    simp [hsq, Finset.sum_const, nsmul_eq_mul]
  have hle : ENNReal.ofReal etaStar ≤ (P.card : ENNReal) * ENNReal.ofReal (1 / (N : ℝ) ^ 2) := by
    rw [show etaStar = (etaStar * (N : ℝ) ^ 2) * (1 / (N : ℝ) ^ 2) by field_simp [hNpos.ne'],
      ENNReal.ofReal_mul (mul_nonneg (by linarith [etaStar_ge]) (pow_nonneg hNpos.le 2)),
      ← ENNReal.ofReal_natCast]
    gcongr
  exact hle.trans (hvol_U ▸ MeasureTheory.measure_mono (Set.iUnion₂_subset hsub))
/-- Subspace-topology open-cover corollary (lines 380–386): for any cover of `unitCube3` by three
relatively open sets `A, B, C`, at least one of the nine `2`-dimensional axis-parallel projections
of `A ∩ unitCube3`, `B ∩ unitCube3`, `C ∩ unitCube3` has Lebesgue area at least `etaStar`. -/
theorem open_cover_three_part_cube_proj_subspace
    (A B C : Set (Fin 3 → ℝ))
    (hA : IsOpen ((Subtype.val : unitCube3 → Fin 3 → ℝ) ⁻¹' A))
    (hB : IsOpen ((Subtype.val : unitCube3 → Fin 3 → ℝ) ⁻¹' B))
    (hC : IsOpen ((Subtype.val : unitCube3 → Fin 3 → ℝ) ⁻¹' C))
    (hcover : unitCube3 ⊆ A ∪ B ∪ C) :
    ∃ S ∈ ([A ∩ unitCube3, B ∩ unitCube3, C ∩ unitCube3] : List (Set (Fin 3 → ℝ))),
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projXY S) ∨
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projYZ S) ∨
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projXZ S) := by
  classical
  have hinter : ∀ X : Set (Fin 3 → ℝ), IsOpen ((Subtype.val : unitCube3 → Fin 3 → ℝ) ⁻¹' X) →
      ∃ U : Set (Fin 3 → ℝ), IsOpen U ∧ U ∩ unitCube3 = X ∩ unitCube3 := fun X hX ↦ by
    rw [isOpen_induced_iff] at hX; rcases hX with ⟨U, hUo, hUe⟩
    refine ⟨U, hUo, Set.ext fun x ↦ ⟨fun ⟨hU, hK⟩ ↦ ?_, fun ⟨hX, hK⟩ ↦ ?_⟩⟩
    · have : (⟨x, hK⟩ : unitCube3) ∈ Subtype.val ⁻¹' U := hU; rw [hUe] at this; exact ⟨this, hK⟩
    · have : (⟨x, hK⟩ : unitCube3) ∈ Subtype.val ⁻¹' X := hX; rw [← hUe] at this; exact ⟨this, hK⟩
  rcases hinter A hA with ⟨UA, hUAo, hUA⟩; rcases hinter B hB with ⟨UB, hUBo, hUB⟩
  rcases hinter C hC with ⟨UC, hUCo, hUC⟩
  let cov : Fin 3 → Set (Fin 3 → ℝ) := fun k ↦ if k = 0 then UA else if k = 1 then UB else UC
  obtain ⟨δ, hδ, hleb⟩ := lebesgue_number_lemma_of_metric (c := cov)
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)
    (fun k ↦ by fin_cases k <;> simp [cov, hUAo, hUBo, hUCo])
    (fun x hx ↦ by
      rw [Set.mem_iUnion]; rcases hcover hx with (h | h) | h
      · exact ⟨0, (show x ∈ UA ∩ unitCube3 from hUA.symm ▸ (⟨h, hx⟩ : x ∈ A ∩ unitCube3)).1⟩
      · exact ⟨1, (show x ∈ UB ∩ unitCube3 from hUB.symm ▸ (⟨h, hx⟩ : x ∈ B ∩ unitCube3)).1⟩
      · exact ⟨2, (show x ∈ UC ∩ unitCube3 from hUC.symm ▸ (⟨h, hx⟩ : x ∈ C ∩ unitCube3)).1⟩)
  obtain ⟨M, hM⟩ := exists_nat_one_div_lt hδ; let N : ℕ := M + 1; have hN : 0 < N := Nat.succ_pos M
  have hN_lt : (1 : ℝ) / N < δ := by simpa [N, Nat.cast_add, Nat.cast_one] using hM
  let mk (S : Set (Fin 3 → ℝ)) := Finset.univ.filter fun p : Fin N × Fin N × Fin N ↦
    gridSubcube N p.1 p.2.1 p.2.2 ⊆ S ∩ unitCube3
  let A' := mk A; let B' := mk B; let C' := mk C
  have hABC' : A' ∪ B' ∪ C' = Finset.univ := by
    ext ⟨i, j, k⟩
    simp only [A', B', C', mk, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      iff_true]
    have hp := grid_props hN hN_lt i j k; obtain ⟨m, hm⟩ := hleb (gridCenter N i j k) hp.1
    fin_cases m
    · exact Or.inl (Or.inl (hUA ▸ Set.subset_inter (hp.2.2.trans hm) hp.2.1))
    · exact Or.inl (Or.inr (hUB ▸ Set.subset_inter (hp.2.2.trans hm) hp.2.1))
    · exact Or.inr (hUC ▸ Set.subset_inter (hp.2.2.trans hm) hp.2.1)
  have hmid : ∀ a : Fin N, ((a.val : ℝ) + 1 / 2) / N ∈
      Set.Icc ((a.val : ℝ) / N) (((a.val : ℝ) + 1) / N) := fun a ↦
    ⟨by gcongr; linarith, by gcongr; linarith⟩
  have hmem_g : ∀ {i j k : Fin N} {x : Fin 3 → ℝ},
      x 0 ∈ Set.Icc ((i.val : ℝ) / N) (((i.val : ℝ) + 1) / N) →
      x 1 ∈ Set.Icc ((j.val : ℝ) / N) (((j.val : ℝ) + 1) / N) →
      x 2 ∈ Set.Icc ((k.val : ℝ) / N) (((k.val : ℝ) + 1) / N) → x ∈ gridSubcube N i j k :=
    fun h0 h1 h2 m _ ↦ by fin_cases m <;> simp [h0, h1, h2]
  have hlift : ∀ (S : Set (Fin 3 → ℝ)) (S' : Finset (Fin N × Fin N × Fin N)),
      (∀ p ∈ S', gridSubcube N p.1 p.2.1 p.2.2 ⊆ S) →
      (etaStar * (N : ℝ) ^ 2 ≤ ((finProjXY S').card : ℝ) ∨
       etaStar * (N : ℝ) ^ 2 ≤ ((finProjYZ S').card : ℝ) ∨
       etaStar * (N : ℝ) ^ 2 ≤ ((finProjXZ S').card : ℝ)) →
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projXY S) ∨
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projYZ S) ∨
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projXZ S) := fun S S' hS' hcard ↦ by
    rcases hcard with hxy | hyz | hxz
    · refine Or.inl (volume_ge_of_openSquares hN _ _ (fun p hp q hq ↦ ?_) hxy)
      obtain ⟨k, hk⟩ := mem_finProjXY.mp hp; simp only [mem_box2_iff, Set.mem_Ioo] at hq
      exact mem_projXY_iff.mpr
        ⟨fun m ↦ if m = 0 then q 0 else if m = 1 then q 1 else ((k.val : ℝ) + 1 / 2) / N,
          hS' _ hk (hmem_g ⟨hq.1.1.le, hq.1.2.le⟩ ⟨hq.2.1.le, hq.2.2.le⟩ (hmid k)), rfl, rfl⟩
    · refine Or.inr (Or.inl (volume_ge_of_openSquares hN _ _ (fun p hp q hq ↦ ?_) hyz))
      obtain ⟨i, hi⟩ := mem_finProjYZ.mp hp; simp only [mem_box2_iff, Set.mem_Ioo] at hq
      exact mem_projYZ_iff.mpr
        ⟨fun m ↦ if m = 0 then ((i.val : ℝ) + 1 / 2) / N else if m = 1 then q 0 else q 1,
          hS' _ hi (hmem_g (hmid i) ⟨hq.1.1.le, hq.1.2.le⟩ ⟨hq.2.1.le, hq.2.2.le⟩), rfl, rfl⟩
    · refine Or.inr (Or.inr (volume_ge_of_openSquares hN _ _ (fun p hp q hq ↦ ?_) hxz))
      obtain ⟨j, hj⟩ := mem_finProjXZ.mp hp; simp only [mem_box2_iff, Set.mem_Ioo] at hq
      exact mem_projXZ_iff.mpr
        ⟨fun m ↦ if m = 0 then q 0 else if m = 1 then ((j.val : ℝ) + 1 / 2) / N else q 1,
          hS' _ hj (hmem_g ⟨hq.1.1.le, hq.1.2.le⟩ (hmid j) ⟨hq.2.1.le, hq.2.2.le⟩), rfl, rfl⟩
  obtain ⟨S', hS'_mem, hS'_card⟩ := thm_three_part_cube_proj A' B' C' hABC'
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hS'_mem
  rcases hS'_mem with rfl | rfl | rfl
  · exact ⟨A ∩ unitCube3, by simp, hlift _ A' (fun p hp ↦ (Finset.mem_filter.mp hp).2) hS'_card⟩
  · exact ⟨B ∩ unitCube3, by simp, hlift _ B' (fun p hp ↦ (Finset.mem_filter.mp hp).2) hS'_card⟩
  · exact ⟨C ∩ unitCube3, by simp, hlift _ C' (fun p hp ↦ (Finset.mem_filter.mp hp).2) hS'_card⟩

/-- Open-cover corollary (lines 380–386): any cover of `[0, 1]^3` by three open sets `A, B, C`
in `Fin 3 → ℝ` has some `2`-dimensional axis-parallel projection of `S ∩ unitCube3` with
Lebesgue area at least `etaStar`. -/
theorem open_cover_three_part_cube_proj
    (A B C : Set (Fin 3 → ℝ)) (hA : IsOpen A) (hB : IsOpen B) (hC : IsOpen C)
    (hcover : unitCube3 ⊆ A ∪ B ∪ C) :
    ∃ S ∈ ([A, B, C] : List (Set (Fin 3 → ℝ))),
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projXY (S ∩ unitCube3)) ∨
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projYZ (S ∩ unitCube3)) ∨
      ENNReal.ofReal etaStar ≤ MeasureTheory.volume (projXZ (S ∩ unitCube3)) := by
  obtain ⟨T, hT_mem, hT_vol⟩ := open_cover_three_part_cube_proj_subspace A B C
    (hA.preimage continuous_subtype_val) (hB.preimage continuous_subtype_val)
    (hC.preimage continuous_subtype_val) hcover
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hT_mem
  rcases hT_mem with rfl | rfl | rfl <;> simp [hT_vol]
end OpenCoverCorollary
end Papers.arxiv_2306_16915.CubePartitionThree
