module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: John C. Mayer, Michael J. Moorman, Gabriel
   B. Quijano, Matthew C. Williams, "Counting Rotational Sets for Laminations of the Unit Disk
   from First Principles", arXiv:2309.11660, https://arxiv.org/abs/2309.11660v1. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Dynamics.Circle.RotationalSet.Basic
public import PaperLib.Dynamics.Circle.RotationalSet.Itinerary
public import PaperLib.Dynamics.Circle.RotationalSet.Orbit

/-!
# Orbits, Angle $d$-tupling, Itineraries, and Rotational Collections (`arXiv:2309.11660`)

Section 1.2 and Section 2 setup for Mayer–Moorman–Quijano–Williams, *Counting Rotational Sets for
Laminations of the Unit Disk from First Principles* (`arXiv:2309.11660`), built on the canonical
`PaperLib.Dynamics.Circle.RotationalSet` and `Dynamics.forwardOrbit` carriers:

- Integer-degree angle multiplication `angleMulInt` and itineraries of the zero-preimages `j / d`
  (`_0`, `1_0`, ..., `(d-1)_0`).
- Expanding bijectivity and monotonicity of `Dynamics.circleMulMap d` on each base arc
  `Dynamics.baseArc d j`.
- Spatial vs. temporal orderings (`temporalPoint`), periodic points `periodicPts d q`, and the
  decidable finite collection `rotationalSets d p q k : Finset (Finset UnitAddCircle)`.
- Group-boundary characterization of the principal zero-preimage gap
  (`principalGapIndex_pos_and_lt`, `principalGap_leftEndpoint_rotationalGroup`,
  `principalGap_rightEndpoint_rotationalGroup`,
  `isPrincipalPreimageZero_iff_between_rotationalGroups`) and the preimage-gap index bridge
  `baseDigit_spatialPoint_eq_card_filter_gapIndexOf` connecting the base-$d$ digits of a rotational
  set directly to the gap positions of `{1/d, ..., (d-1)/d}`.

## Source correspondence

- `main.tex` (`arXiv:2309.11660v1`):
  - Section 1.2–1.4 (Definitions 1–3 `\label{d-map}`, Proposition 4, Definition 5
    `\label{preimage0}`, Proposition 6 `\label{itin}`, Definitions 7–10): `Function.iterate`,
    `Dynamics.forwardOrbit`, `angleMulInt`, `baseItinerary_div_nat_coe`,
    `bijOn_circleMulMap_baseArc`, `temporalPoint`.
  - Section 2 (Definition 11, Remark 12 `\label{itinToPreimage}`, Definitions 13–15, Remark 16,
    Definition 17, Remark 18 `\label{principal}`): `periodicPts`, `rotationalSets`,
    `nonzeroPreimage_notMem_rotationalSet`, `principalGap_leftEndpoint_rotationalGroup`,
    `principalGap_rightEndpoint_rotationalGroup`,
    `isPrincipalPreimageZero_iff_between_rotationalGroups`,
    `baseDigit_spatialPoint_eq_card_filter_gapIndexOf`.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2309_11660

open Dynamics Filter Function Set

section OrbitsAndMaps

/-- Angle multiplication by an integer $d \in \mathbb{Z}$ on `UnitAddCircle`. -/
def angleMulInt (d : ℤ) (z : UnitAddCircle) : UnitAddCircle := d • z

/-- Definitional unfolding of `angleMulInt`. -/
lemma angleMulInt_def (d : ℤ) (z : UnitAddCircle) : angleMulInt d z = d • z := by rfl

/-- For integers $d > 1$, `angleMulInt d` agrees with `Dynamics.circleMulMap d.toNat`. -/
@[simp, grind =] theorem angleMulInt_eq_circleMulMap {d : ℤ} (hd : 1 < d) (z : UnitAddCircle) :
    angleMulInt d z = circleMulMap d.toNat z :=
  zsmul_eq_circleMulMap_toNat (by omega) z

/-- Fundamental-domain coordinate of `(j : ℝ) / d` on `UnitAddCircle` for `j < d`. -/
theorem coord_div_nat_coe {d j : ℕ} (hj : j < d) :
    UnitAddCircle.coord (((j : ℝ) / d : ℝ) : UnitAddCircle) = (j : ℝ) / d := by
  have hd : (0 : ℝ) < d := Nat.cast_pos.mpr (Nat.zero_lt_of_lt hj)
  exact UnitAddCircle.coord_coe_of_mem_Ico ⟨by positivity, (div_lt_one hd).mpr (Nat.cast_lt.mpr hj)⟩

/-- Base-$d$ digit of `(j : ℝ) / d` on `UnitAddCircle` for `j < d`. -/
@[simp] theorem baseDigit_div_nat_coe {d j : ℕ} (hj : j < d) :
    baseDigit d (((j : ℝ) / d : ℝ) : UnitAddCircle) = j := by
  have hd_pos : 0 < d := Nat.zero_lt_of_lt hj
  exact (mem_baseArc_iff_baseDigit_eq hd_pos hj _).mp
    ((mem_baseArc_iff_coord hd_pos hj _).mpr ⟨by rw [coord_div_nat_coe hj], by
      rw [coord_div_nat_coe hj]
      exact div_lt_div_of_pos_right (by linarith) (Nat.cast_pos.mpr hd_pos)⟩)

/-- Base-$d$ itinerary of the zero-preimage `j / d` (`j < d`): leading digit `j`, followed by
zeros (`j_0` in symbolic base-$d$ notation). -/
theorem baseItinerary_div_nat_coe {d j : ℕ} (hj : j < d) (n : ℕ) :
    baseItinerary d (((j : ℝ) / d : ℝ) : UnitAddCircle) n = if n = 0 then j else 0 := by
  have hd_pos : 0 < d := Nat.zero_lt_of_lt hj
  cases n with
  | zero => simp [baseItinerary_zero, baseDigit_div_nat_coe hj]
  | succ n =>
    simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [baseItinerary_def]
    dsimp only
    rw [Function.iterate_succ_apply]
    have h0 : circleMulMap d (((j : ℝ) / d : ℝ) : UnitAddCircle) = 0 :=
      (circleMulMap_eq_zero_iff hd_pos _).mpr ⟨⟨j, hj⟩, rfl⟩
    have hiter : ∀ m : ℕ, (circleMulMap d)^[m] (0 : UnitAddCircle) = 0 := fun m ↦ by
      induction m with
      | zero => rfl
      | succ m ih => rw [Function.iterate_succ_apply', ih, circleMulMap_zero]
    rw [h0, hiter n, baseDigit_zero]

/-- On each half-open arc `baseArc d j` (`j < d`, `0 < d`), `circleMulMap d` maps bijectively onto
`Set.univ`. -/
theorem bijOn_circleMulMap_baseArc {d j : ℕ} (hd : 0 < d) (hj : j < d) :
    Set.BijOn (circleMulMap d) (baseArc d j) Set.univ := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  refine ⟨fun _ _ ↦ trivial, ?_, ?_⟩
  · intro x hx y hy hxy
    have hstep_x := coord_mul_eq_baseDigit_add d x
    have hstep_y := coord_mul_eq_baseDigit_add d y
    have hdx : baseDigit d x = j := (mem_baseArc_iff_baseDigit_eq hd hj x).mp hx
    have hdy : baseDigit d y = j := (mem_baseArc_iff_baseDigit_eq hd hj y).mp hy
    rw [hdx] at hstep_x
    rw [hdy] at hstep_y
    rw [hxy] at hstep_x
    have hcoord : UnitAddCircle.coord x = UnitAddCircle.coord y :=
      mul_left_cancel₀ hd_pos.ne' (by linarith)
    exact UnitAddCircle.coord_injective hcoord
  · intro w _
    let x : ℝ := ((j : ℝ) + UnitAddCircle.coord w) / d
    have hx_mem : x ∈ Ico ((j : ℝ) / d) (((j : ℝ) + 1) / d) := by
      refine ⟨div_le_div_of_nonneg_right (by linarith [UnitAddCircle.coord_nonneg w]) hd_pos.le,
        div_lt_div_of_pos_right (by linarith [UnitAddCircle.coord_lt_one w]) hd_pos⟩
    have hx_coord : UnitAddCircle.coord (x : UnitAddCircle) = x :=
      UnitAddCircle.coord_coe_of_mem_Ico ⟨le_trans (by positivity) hx_mem.1,
        hx_mem.2.trans_le ((div_le_one hd_pos).mpr (by exact_mod_cast hj))⟩
    refine ⟨(x : UnitAddCircle),
      (mem_baseArc_iff_coord hd hj _).mpr (hx_coord.symm ▸ hx_mem), ?_⟩
    rw [circleMulMap_coe]
    have hmul : (d : ℝ) * x = (j : ℝ) + UnitAddCircle.coord w := by
      dsimp only [x]; field_simp
    have hj0 : ((j : ℝ) : UnitAddCircle) = 0 :=
      (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(j : ℤ), by simp⟩
    rw [hmul, AddCircle.coe_add, hj0, zero_add, UnitAddCircle.coe_coord]

/-- On `Ico ((j : ℝ) / d) (((j : ℝ) + 1) / d)`, the fundamental-domain coordinate of
`circleMulMap d (x : UnitAddCircle)` is strictly increasing. -/
theorem strictMonoOn_coord_circleMulMap_Ico {d j : ℕ} (hd : 0 < d) :
    StrictMonoOn (fun x : ℝ ↦ UnitAddCircle.coord (circleMulMap d (x : UnitAddCircle)))
      (Ico ((j : ℝ) / d) (((j : ℝ) + 1) / d)) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  have hj0 : ((j : ℝ) : UnitAddCircle) = 0 :=
    (AddCircle.coe_eq_zero_iff (p := (1 : ℝ))).mpr ⟨(j : ℤ), by simp⟩
  intro x hx y hy hxy
  have hx_mul : (d : ℝ) * x - j ∈ Ico (0 : ℝ) 1 := by
    rw [mem_Ico, div_le_iff₀' hd_pos, lt_div_iff₀' hd_pos] at hx
    exact ⟨by linarith, by linarith⟩
  have hy_mul : (d : ℝ) * y - j ∈ Ico (0 : ℝ) 1 := by
    rw [mem_Ico, div_le_iff₀' hd_pos, lt_div_iff₀' hd_pos] at hy
    exact ⟨by linarith, by linarith⟩
  have hcx : UnitAddCircle.coord (circleMulMap d (x : UnitAddCircle)) = (d : ℝ) * x - j := by
    rw [circleMulMap_coe, ← UnitAddCircle.coord_coe_of_mem_Ico hx_mul]
    congr 1
    rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, hj0, neg_zero, add_zero]
  have hcy : UnitAddCircle.coord (circleMulMap d (y : UnitAddCircle)) = (d : ℝ) * y - j := by
    rw [circleMulMap_coe, ← UnitAddCircle.coord_coe_of_mem_Ico hy_mul]
    congr 1
    rw [sub_eq_add_neg, AddCircle.coe_add, AddCircle.coe_neg, hj0, neg_zero, add_zero]
  dsimp only
  rw [hcx, hcy]
  nlinarith

end OrbitsAndMaps

section TemporalAndRotationalCollections

/-- The `n`-th point in temporal order of a nonempty set `O`, starting at the spatially minimal
point `spatialPoint O ⟨0, hO.card_pos⟩` and iterating `circleMulMap d`. -/
noncomputable def temporalPoint (d : ℕ) (O : Finset UnitAddCircle) (hO : O.Nonempty)
    (n : ℕ) : UnitAddCircle :=
  (circleMulMap d)^[n] (spatialPoint O ⟨0, hO.card_pos⟩)

/-- Definitional unfolding of `temporalPoint`. -/
lemma temporalPoint_def (d : ℕ) (O : Finset UnitAddCircle) (hO : O.Nonempty) (n : ℕ) :
    temporalPoint d O hO n = (circleMulMap d)^[n] (spatialPoint O ⟨0, hO.card_pos⟩) := by rfl

/-- Temporal order at step `n` for a rotational periodic orbit coincides with spatial index
`(n * p) % O.card`. -/
theorem temporalPoint_eq_spatialPoint {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) (n : ℕ) :
    temporalPoint d O hO.2.2.2.1.nonempty n =
      spatialPoint O ⟨(n * p) % O.card, Nat.mod_lt _ hO.2.2.2.1.nonempty.card_pos⟩ := by
  rw [temporalPoint_def, hO.iterate_eq]
  simp only [Nat.zero_add]

/-- The first `q` temporal points enumerate the full rotational periodic orbit `O`. -/
theorem image_temporalPoint_range {d p q : ℕ} {O : Finset UnitAddCircle}
    (hO : IsRotationalOrbit d p q O) :
    (Finset.range q).image (temporalPoint d O hO.2.2.2.1.nonempty) = O := by
  ext x
  simp only [Finset.mem_image, Finset.mem_range]
  have hne := hO.2.2.2.1.nonempty
  constructor
  · rintro ⟨n, _, rfl⟩
    rw [temporalPoint_eq_spatialPoint hO n]
    exact spatialPoint_mem O _
  · intro hx
    have hx_mem : x ∈ forwardOrbit (circleMulMap d) (spatialPoint O ⟨0, hne.card_pos⟩) := by
      rw [← hO.2.2.2.1.2 _ (spatialPoint_mem O ⟨0, hne.card_pos⟩)]
      exact hx
    obtain ⟨n, hn⟩ := mem_forwardOrbit_iff.mp hx_mem
    refine ⟨n % q, Nat.mod_lt n hO.2.1, ?_⟩
    rw [temporalPoint_def, ← hn]
    have hiter : ∀ t : ℕ, (circleMulMap d)^[t * q] (spatialPoint O ⟨0, hne.card_pos⟩) =
        spatialPoint O ⟨0, hne.card_pos⟩ := fun t ↦ by
      induction t with
      | zero => simp
      | succ t ih =>
        rw [Nat.succ_mul, add_comm, Function.iterate_add_apply, ih,
          ← hO.2.2.2.2.1, hO.2.2.2.1.iterate_card_eq_self (spatialPoint_mem O _)]
    conv_rhs => rw [← Nat.div_add_mod n q, add_comm, Function.iterate_add_apply,
      mul_comm q (n / q), hiter (n / q)]

/-- Finite set of all `q`-periodic points of `circleMulMap d` (`{m / (d^q - 1)}`). -/
noncomputable def periodicPts (d q : ℕ) : Finset UnitAddCircle :=
  Finset.univ.image (fun m : Fin (d ^ q - 1) ↦ (((m : ℝ) / (d ^ q - 1 : ℕ) : ℝ) : UnitAddCircle))

/-- Definitional unfolding of `periodicPts`. -/
lemma periodicPts_def (d q : ℕ) :
    periodicPts d q = Finset.univ.image
      (fun m : Fin (d ^ q - 1) ↦ (((m : ℝ) / (d ^ q - 1 : ℕ) : ℝ) : UnitAddCircle)) := by rfl

/-- Membership in `periodicPts d q` characterizes `(circleMulMap d)^[q] z = z` when `1 < d` and
`0 < q`. -/
theorem mem_periodicPts_iff {d q : ℕ} (hd : 1 < d) (hq : 0 < q) (z : UnitAddCircle) :
    z ∈ periodicPts d q ↔ (circleMulMap d)^[q] z = z := by
  rw [periodicPts_def, Finset.mem_image, iterate_circleMulMap_eq_self_iff hd hq z]
  exact ⟨fun ⟨m, _, hm⟩ ↦ ⟨m, hm.symm⟩, fun ⟨m, hm⟩ ↦ ⟨m, Finset.mem_univ m, hm.symm⟩⟩

/-- Cardinality of `periodicPts d q` for `1 < d` and `0 < q`. -/
theorem card_periodicPts {d q : ℕ} (hd : 1 < d) (hq : 0 < q) :
    (periodicPts d q).card = d ^ q - 1 := by
  rw [periodicPts_def, Finset.card_image_of_injective _ (injective_div_pow_sub_one_coe hd hq),
    Finset.card_fin]

/-- Finite collection $\mathcal{B}(d, p/q, k)$ of all rotational sets for `circleMulMap d` with
`k` orbits and rotation number `p / q`. -/
noncomputable def rotationalSets (d p q k : ℕ) : Finset (Finset UnitAddCircle) :=
  let := Classical.decPred (IsRotationalSet d p q k)
  if 1 < d ∧ 0 < q then (periodicPts d q).powerset.filter (fun P ↦ IsRotationalSet d p q k P)
  else ∅

/-- Definitional unfolding of `rotationalSets`. -/
lemma rotationalSets_def (d p q k : ℕ) :
    rotationalSets d p q k =
      let := Classical.decPred (IsRotationalSet d p q k)
      if 1 < d ∧ 0 < q then (periodicPts d q).powerset.filter (fun P ↦ IsRotationalSet d p q k P)
      else ∅ := by rfl

/-- Membership in `rotationalSets d p q k` is unconditionally equivalent to
`IsRotationalSet d p q k P`. -/
@[simp, grind =] theorem mem_rotationalSets_iff (d p q k : ℕ) (P : Finset UnitAddCircle) :
    P ∈ rotationalSets d p q k ↔ IsRotationalSet d p q k P := by
  classical
  rw [rotationalSets_def]
  split_ifs with h
  · simp only [Finset.mem_filter, Finset.mem_powerset]
    refine ⟨fun ⟨_, hP⟩ ↦ hP, fun hP ↦ ⟨fun x hx ↦ ?_, hP⟩⟩
    exact (mem_periodicPts_iff h.1 h.2 x).mpr (hP.iterate_period_eq_self hx)
  · simp only [Finset.notMem_empty, false_iff]
    intro hP
    exact h ⟨hP.one_lt_degree, hP.period_pos⟩

/-- Replacing `p` with `p % q` preserves `rotationalSets d p q k`. -/
theorem rotationalSets_mod (d p q k : ℕ) :
    rotationalSets d (p % q) q k = rotationalSets d p q k := by
  ext P
  simp only [mem_rotationalSets_iff, isRotationalSet_mod_iff]

/-- By Goldberg's bound, `rotationalSets d p q k = ∅` whenever `d - 1 < k`. -/
theorem rotationalSets_eq_empty_of_orbits_gt {d p q k : ℕ} (hk : d - 1 < k) :
    rotationalSets d p q k = ∅ := by
  rw [Finset.eq_empty_iff_forall_notMem]
  intro P hP
  have hk_le := ((mem_rotationalSets_iff d p q k P).mp hP).orbits_le_pred_degree
  omega

/-- For `k = 1`, `rotationalSets d p q 1` consists precisely of rotational periodic orbits. -/
theorem mem_rotationalSets_one_iff (d p q : ℕ) (P : Finset UnitAddCircle) :
    P ∈ rotationalSets d p q 1 ↔ IsRotationalOrbit d p q P := by
  rw [mem_rotationalSets_iff, isRotationalSet_one_iff_isRotationalOrbit]

/-- No nonzero preimage `m / d` (`0 < m < d`) can belong to any rotational set `P`
(whether `q = 1` or `1 < q`). -/
theorem nonzeroPreimage_notMem_rotationalSet {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) {m : ℕ} (hm0 : 0 < m) (hmd : m < d) :
    (((m : ℝ) / d : ℝ) : UnitAddCircle) ∉ P := by
  intro hmP
  have hd_pos : 0 < d := zero_lt_one.trans hP.one_lt_degree
  have hmul0 : circleMulMap d (((m : ℝ) / d : ℝ) : UnitAddCircle) = 0 :=
    (circleMulMap_eq_zero_iff hd_pos _).mpr ⟨⟨m, hmd⟩, rfl⟩
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hP.period_pos) with hq1 | hq
  · have hfix : circleMulMap d (((m : ℝ) / d : ℝ) : UnitAddCircle) =
        (((m : ℝ) / d : ℝ) : UnitAddCircle) := by
      simpa [← hq1] using hP.iterate_period_eq_self hmP
    rw [hmul0] at hfix
    have h0eq : (0 : UnitAddCircle) =
        (((((⟨0, hd_pos⟩ : Fin d) : ℕ) : ℝ) / d : ℝ) : UnitAddCircle) := by
      simp only [Nat.cast_zero, zero_div, AddCircle.coe_zero]
    have hinj := injective_div_nat_coe hd_pos (a₁ := ⟨m, hmd⟩) (a₂ := ⟨0, hd_pos⟩)
      (hfix.symm.trans h0eq)
    have hval := congrArg Fin.val hinj
    dsimp only at hval
    omega
  · have h0P : (0 : UnitAddCircle) ∈ P := by
      rw [← hmul0, ← hP.image_eq]
      exact Finset.mem_image_of_mem _ hmP
    exact hP.zero_notMem_of_one_lt hq h0P

/-- Gap index bridge: for `0 < m < d`, `gapIndexOf P (m / d) ≤ j.1` holds if and only if
`m ≤ baseDigit d (spatialPoint P j)`. -/
theorem gapIndexOf_div_nat_coe_le_iff {d : ℕ} (hd : 0 < d) (P : Finset UnitAddCircle)
    {m : ℕ} (hmd : m < d) (j : Fin P.card) :
    gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) ≤ j.1 ↔
      m ≤ baseDigit d (spatialPoint P j) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  rw [gapIndexOf_le_iff P j, coord_div_nat_coe hmd, div_le_iff₀ hd_pos, mul_comm, baseDigit_def,
    Nat.le_floor_iff (mul_nonneg hd_pos.le (UnitAddCircle.coord_nonneg _))]

/-- Exact formula expressing every base-$d$ digit of `P` via the gap indices of
`{1/d, ..., (d-1)/d}`. -/
theorem baseDigit_spatialPoint_eq_card_filter_gapIndexOf {d : ℕ} (hd : 0 < d)
    (P : Finset UnitAddCircle) (j : Fin P.card) :
    baseDigit d (spatialPoint P j) =
      ((Finset.Ico 1 d).filter
        (fun m : ℕ ↦ gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) ≤ j.1)).card := by
  have hlt : baseDigit d (spatialPoint P j) < d := baseDigit_lt hd _
  have hset : (Finset.Ico 1 d).filter
      (fun m : ℕ ↦ gapIndexOf P (((m : ℝ) / d : ℝ) : UnitAddCircle) ≤ j.1) =
      Finset.Ico 1 (baseDigit d (spatialPoint P j) + 1) := by
    ext m
    simp only [Finset.mem_filter, Finset.mem_Ico]
    constructor
    · rintro ⟨⟨hm1, hmd⟩, hgap⟩
      exact ⟨hm1, Nat.lt_succ_of_le ((gapIndexOf_div_nat_coe_le_iff hd P hmd j).mp hgap)⟩
    · rintro ⟨hm1, hmb⟩
      have hmd : m < d := lt_of_lt_of_le hmb hlt
      exact ⟨⟨hm1, hmd⟩, (gapIndexOf_div_nat_coe_le_iff hd P hmd j).mpr (Nat.lt_succ_iff.mp hmb)⟩
  rw [hset, Nat.card_Ico]
  omega

/-- For a rotational set with period `1 < q`, the principal gap index `(q - p % q) * k` lies
strictly between `0` and `P.card`. -/
theorem principalGapIndex_pos_and_lt {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (hq : 1 < q) :
    0 < principalGapIndex p q k ∧ principalGapIndex p q k < P.card := by
  have hpmod_pos : 0 < p % q := by
    refine Nat.pos_of_ne_zero fun h0 ↦ ?_
    have hdvd : q ∣ p := Nat.dvd_of_mod_eq_zero h0
    have hq1 : q = 1 := Nat.eq_one_of_dvd_one (hP.coprime.symm ▸ Nat.dvd_gcd dvd_rfl hdvd)
    omega
  have hpmod_lt : p % q < q := Nat.mod_lt p (zero_lt_one.trans hq)
  rw [principalGapIndex_def, hP.card_eq]
  exact ⟨Nat.mul_pos (Nat.sub_pos_of_lt hpmod_lt) hP.orbits_pos,
    (Nat.mul_lt_mul_right hP.orbits_pos).mpr (by omega)⟩

/-- For `1 < q`, the left endpoint `spatialPoint P ⟨principalGapIndex p q k - 1, _⟩` of the
principal gap is the spatially maximal point of `rotationalGroup P k (q - p % q - 1)`, and maps
under `circleMulMap d` to `spatialPoint P ⟨P.card - 1, _⟩ ∈ rotationalGroup P k (q - 1)`. -/
theorem principalGap_leftEndpoint_rotationalGroup {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (hq : 1 < q) :
    spatialPoint P ⟨principalGapIndex p q k - 1,
        lt_of_le_of_lt (Nat.sub_le _ _) (principalGapIndex_pos_and_lt hP hq).2⟩ ∈
        rotationalGroup P k (q - p % q - 1) ∧
      (∀ x ∈ rotationalGroup P k (q - p % q - 1),
        UnitAddCircle.coord x ≤
          UnitAddCircle.coord (spatialPoint P ⟨principalGapIndex p q k - 1,
            lt_of_le_of_lt (Nat.sub_le _ _) (principalGapIndex_pos_and_lt hP hq).2⟩)) ∧
      circleMulMap d (spatialPoint P ⟨principalGapIndex p q k - 1,
          lt_of_le_of_lt (Nat.sub_le _ _) (principalGapIndex_pos_and_lt hP hq).2⟩) =
        spatialPoint P ⟨P.card - 1, Nat.sub_lt
          (lt_trans (principalGapIndex_pos_and_lt hP hq).1
            (principalGapIndex_pos_and_lt hP hq).2) zero_lt_one⟩ ∧
      spatialPoint P ⟨P.card - 1, Nat.sub_lt
          (lt_trans (principalGapIndex_pos_and_lt hP hq).1
            (principalGapIndex_pos_and_lt hP hq).2) zero_lt_one⟩ ∈
        rotationalGroup P k (q - 1) := by
  have hg := principalGapIndex_pos_and_lt hP hq
  have hk : 0 < k := hP.orbits_pos
  have hpmod_lt : p % q < q := Nat.mod_lt p (zero_lt_one.trans hq)
  have hsub_pos : 0 < q - p % q := Nat.sub_pos_of_lt hpmod_lt
  have hdecomp : principalGapIndex p q k - 1 = (q - p % q - 1) * k + (k - 1) := by
    rw [principalGapIndex_def]
    have h1 : q - p % q = (q - p % q - 1) + 1 := (Nat.sub_add_cancel hsub_pos).symm
    nth_rw 1 [h1]
    rw [Nat.add_mul, one_mul]
    omega
  have hdiv_left : (principalGapIndex p q k - 1) / k = q - p % q - 1 := by
    rw [hdecomp, Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt (Nat.sub_lt hk zero_lt_one), zero_add]
  refine ⟨(mem_rotationalGroup_iff P k _ _).mpr ⟨_, hdiv_left, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := (mem_rotationalGroup_iff P k _ x).mp hx
    rw [coord_spatialPoint_le_iff, Fin.le_iff_val_le_val]
    dsimp only
    have hj_eq : j.1 = (q - p % q - 1) * k + j.1 % k := by
      rw [← hj, mul_comm, Nat.div_add_mod]
    have hrem : j.1 % k ≤ k - 1 := Nat.le_sub_one_of_lt (Nat.mod_lt j.1 hk)
    omega
  · rw [hP.shift]
    refine congrArg (spatialPoint P) (Fin.ext ?_)
    dsimp only
    have hp_eq : p * k = (p % q) * k + (q * k) * (p / q) := by
      conv_lhs => rw [← Nat.div_add_mod p q]
      ring
    have hsum : principalGapIndex p q k - 1 + (p % q) * k = q * k - 1 := by
      rw [principalGapIndex_def]
      have hmul : (q - p % q) * k + (p % q) * k = q * k := by
        rw [← Nat.add_mul, Nat.sub_add_cancel hpmod_lt.le]
      have hg_pos : 1 ≤ (q - p % q) * k := hg.1
      omega
    rw [hP.card_eq, hp_eq, ← Nat.add_assoc, hsum, Nat.add_mul_mod_self_left,
      Nat.mod_eq_of_lt (Nat.sub_lt (Nat.mul_pos (zero_lt_one.trans hq) hk) zero_lt_one)]
  · refine (mem_rotationalGroup_iff P k _ _).mpr ⟨_, ?_, rfl⟩
    dsimp only
    have htop : P.card - 1 = (q - 1) * k + (k - 1) := by
      rw [hP.card_eq]
      have hq_eq : q = (q - 1) + 1 := (Nat.sub_add_cancel hq.le).symm
      nth_rw 1 [hq_eq]
      rw [Nat.add_mul, one_mul]
      omega
    rw [htop, Nat.add_comm, mul_comm, Nat.add_mul_div_left _ _ hk,
      Nat.div_eq_of_lt (Nat.sub_lt hk zero_lt_one), zero_add]

/-- For `1 < q`, the right endpoint `spatialPoint P ⟨principalGapIndex p q k, _⟩` of the principal
gap is the spatially minimal point of `rotationalGroup P k (q - p % q)`, and maps under
`circleMulMap d` to `spatialPoint P ⟨0, _⟩ ∈ rotationalGroup P k 0`. -/
theorem principalGap_rightEndpoint_rotationalGroup {d p q k : ℕ} {P : Finset UnitAddCircle}
    (hP : IsRotationalSet d p q k P) (hq : 1 < q) :
    spatialPoint P ⟨principalGapIndex p q k, (principalGapIndex_pos_and_lt hP hq).2⟩ ∈
        rotationalGroup P k (q - p % q) ∧
      (∀ x ∈ rotationalGroup P k (q - p % q),
        UnitAddCircle.coord (spatialPoint P ⟨principalGapIndex p q k,
          (principalGapIndex_pos_and_lt hP hq).2⟩) ≤ UnitAddCircle.coord x) ∧
      circleMulMap d (spatialPoint P ⟨principalGapIndex p q k,
          (principalGapIndex_pos_and_lt hP hq).2⟩) =
        spatialPoint P ⟨0, lt_trans (principalGapIndex_pos_and_lt hP hq).1
          (principalGapIndex_pos_and_lt hP hq).2⟩ ∧
      spatialPoint P ⟨0, lt_trans (principalGapIndex_pos_and_lt hP hq).1
          (principalGapIndex_pos_and_lt hP hq).2⟩ ∈
        rotationalGroup P k 0 := by
  have hk : 0 < k := hP.orbits_pos
  have hpmod_lt : p % q < q := Nat.mod_lt p (zero_lt_one.trans hq)
  have hdiv_right : principalGapIndex p q k / k = q - p % q := by
    rw [principalGapIndex_def, Nat.mul_div_cancel _ hk]
  refine ⟨(mem_rotationalGroup_iff P k _ _).mpr ⟨_, hdiv_right, rfl⟩, ?_, ?_, ?_⟩
  · intro x hx
    obtain ⟨j, hj, rfl⟩ := (mem_rotationalGroup_iff P k _ x).mp hx
    rw [coord_spatialPoint_le_iff, Fin.le_iff_val_le_val]
    dsimp only
    have hj_eq : j.1 = (q - p % q) * k + j.1 % k := by
      rw [← hj, mul_comm, Nat.div_add_mod]
    rw [principalGapIndex_def]
    omega
  · rw [hP.shift]
    refine congrArg (spatialPoint P) (Fin.ext ?_)
    dsimp only
    have hp_eq : p * k = (p % q) * k + (q * k) * (p / q) := by
      conv_lhs => rw [← Nat.div_add_mod p q]
      ring
    have hmul : (q - p % q) * k + (p % q) * k = q * k := by
      rw [← Nat.add_mul, Nat.sub_add_cancel hpmod_lt.le]
    have hsum : principalGapIndex p q k + p * k = (q * k) * (p / q + 1) := by
      rw [principalGapIndex_def, hp_eq, ← Nat.add_assoc, hmul]
      ring
    rw [hP.card_eq, hsum, Nat.mul_mod_right]
  · exact (mem_rotationalGroup_iff P k 0 _).mpr ⟨_, Nat.zero_div k, rfl⟩

/-- For a rotational set with period `1 < q`, a point `z` is a principal preimage of `0` if and
only if `circleMulMap d z = 0` and `z` lies strictly between `rotationalGroup P k (q - p % q - 1)`
and `rotationalGroup P k (q - p % q)` in fundamental-domain coordinate order. -/
theorem isPrincipalPreimageZero_iff_between_rotationalGroups {d p q k : ℕ}
    {P : Finset UnitAddCircle} (hP : IsRotationalSet d p q k P) (hq : 1 < q)
    (z : UnitAddCircle) :
    IsPrincipalPreimageZero d p q k P z ↔
      circleMulMap d z = 0 ∧
        (∀ x ∈ rotationalGroup P k (q - p % q - 1),
          UnitAddCircle.coord x < UnitAddCircle.coord z) ∧
        (∀ y ∈ rotationalGroup P k (q - p % q),
          UnitAddCircle.coord z < UnitAddCircle.coord y) := by
  have hg := principalGapIndex_pos_and_lt hP hq
  have hleft := principalGap_leftEndpoint_rotationalGroup hP hq
  have hright := principalGap_rightEndpoint_rotationalGroup hP hq
  rw [isPrincipalPreimageZero_iff, mem_gapArc_iff_gapIndexOf hg.2.le]
  constructor
  · rintro ⟨hmz, hz0, hnotP, hgap⟩
    have hgt_left : UnitAddCircle.coord (spatialPoint P ⟨principalGapIndex p q k - 1,
        lt_of_le_of_lt (Nat.sub_le _ _) hg.2⟩) < UnitAddCircle.coord z :=
      (le_gapIndexOf_iff hg.1 hg.2.le z).mp hgap.symm.le
    have hle_right : UnitAddCircle.coord z ≤
        UnitAddCircle.coord (spatialPoint P ⟨principalGapIndex p q k, hg.2⟩) :=
      (gapIndexOf_le_iff P ⟨principalGapIndex p q k, hg.2⟩ z).mp hgap.le
    have hlt_right : UnitAddCircle.coord z <
        UnitAddCircle.coord (spatialPoint P ⟨principalGapIndex p q k, hg.2⟩) :=
      lt_of_le_of_ne hle_right fun hc ↦
        hnotP ((UnitAddCircle.coord_injective hc) ▸ spatialPoint_mem P _)
    exact ⟨hmz, fun x hx ↦ (hleft.2.1 x hx).trans_lt hgt_left,
      fun y hy ↦ hlt_right.trans_le (hright.2.1 y hy)⟩
  · rintro ⟨hmz, hx_lt, hy_gt⟩
    have h1 : UnitAddCircle.coord (spatialPoint P ⟨principalGapIndex p q k - 1,
        lt_of_le_of_lt (Nat.sub_le _ _) hg.2⟩) < UnitAddCircle.coord z :=
      hx_lt _ hleft.1
    have h2 : UnitAddCircle.coord z <
        UnitAddCircle.coord (spatialPoint P ⟨principalGapIndex p q k, hg.2⟩) :=
      hy_gt _ hright.1
    have hz0 : z ≠ 0 := (UnitAddCircle.coord_pos_iff z).mp
      ((UnitAddCircle.coord_nonneg _).trans_lt h1)
    have hnotP : z ∉ P := fun hzP ↦
      hP.zero_notMem_of_one_lt hq (hmz ▸ hP.image_eq ▸ Finset.mem_image_of_mem _ hzP)
    have hgap : gapIndexOf P z = principalGapIndex p q k :=
      le_antisymm ((gapIndexOf_le_iff P ⟨principalGapIndex p q k, hg.2⟩ z).mpr h2.le)
        ((le_gapIndexOf_iff hg.1 hg.2.le z).mpr h1)
    exact ⟨hmz, hz0, hnotP, hgap⟩

end TemporalAndRotationalCollections

end Papers.arxiv_2309_11660
