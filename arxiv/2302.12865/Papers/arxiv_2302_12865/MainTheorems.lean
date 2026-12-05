module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vikhrov A. Anton, "Density of generic
   metric spaces in the Gromov--Hausdorff class", arXiv:2302.12865,
   https://arxiv.org/abs/2302.12865. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12865.Preliminaries
public import Papers.arxiv_2302_12865.Rigidity

/-!
# Main Theorems: Density of Generic Metric Spaces in the Gromov–Hausdorff Class

This module completes the formalization of Section 3 of Vikhrov A. Anton's preprint
*Density of generic metric spaces in the Gromov--Hausdorff class* (`arXiv:2302.12865`),
combining the one-point simplex base case, the subdivided $\varepsilon$-ladder rigidity theorem,
and additive distance shifts $X + 2c$ to prove the quantitative approximation theorem (with the
repaired strict positivity hypotheses $\delta, c > 0$) and the density of generic metric spaces
in the Gromov–Hausdorff class $\mathcal{GH}$.

## Main declarations

- `Papers.arxiv_2302_12865.ThreePointGeneric`: three-point metric space with distances
  $\delta/3 + 2c$, $2\delta/3 + 2c$, and $\delta + 2c$ realizing the base case $X = \triangle_1$.
- `Papers.arxiv_2302_12865.isGeneric_threePointGeneric`,
  `Papers.arxiv_2302_12865.correspondenceEGHDist_subsingleton_threePointGeneric_le`:
  rigidity invariants and Gromov–Hausdorff proximity for `ThreePointGeneric`.
- `Papers.arxiv_2302_12865.approxGenericOfNontrivial`: the shifted rigid subdivision
  $Z(X, 4\delta/3) + 2c$ for nontrivial metric spaces.
- `Papers.arxiv_2302_12865.exists_generic_near`: repaired quantitative approximation theorem
  (Theorem 19): for every nonempty metric space `X` and `δ, c > 0`, there exists a
  generic metric space `U` in the same universe with
  $\mathrm{ed}_{\mathrm{GH}}(X, U) \le \delta + c$, $\mathrm{s}(U) \ge \delta/3 + 2c$,
  $\mathrm{t}(U) \ge 2c$, and $\mathrm{e}(U) \ge \delta/3$.
- `Papers.arxiv_2302_12865.IsGenericGHClass`,
  `Papers.arxiv_2302_12865.exists_generic_near_ghClass`,
  `Papers.arxiv_2302_12865.dense_isGenericGHClass`: induced genericity predicate on `GHClass`
  and density of generic metric spaces in `GHClass` (with `instPseudoEMetricSpaceGHClass`).

## Source correspondence

- Section 3 (`comm_metr_space_dense_eng.tex`, lines 347–357 and 468–472):
  - One-point case $X = \triangle_1$ (lines 351–357): `ThreePointGeneric`,
    `le_sepRadius_threePointGeneric`, `le_triangleDefect_threePointGeneric`,
    `le_autDistortion_threePointGeneric`, `isGeneric_threePointGeneric`,
    `correspondenceEGHDist_subsingleton_threePointGeneric_le`.
  - Nontrivial case $\#X > 1$ via $U = Z(X, 4\delta/3) + 2c$ (lines 468–471):
    `approxGenericOfNontrivial`, `correspondenceEGHDist_approxGenericOfNontrivial_le`,
    `le_sepRadius_approxGenericOfNontrivial`, `le_triangleDefect_approxGenericOfNontrivial`,
    `le_autDistortion_approxGenericOfNontrivial`, `isGeneric_approxGenericOfNontrivial`.
  - Repaired Theorem 19 (lines 347–349): `exists_generic_near`,
    `exists_generic_near_ghClass`.
  - Density of generic metric spaces in $\mathcal{GH}$ (lines 118, 124, 472):
    `IsGenericGHClass`, `exists_generic_correspondenceEGHDist_lt`, `dense_isGenericGHClass`.

## Formalization notes

- Theorem 19 (`comm_metr_space_dense_eng.tex`, lines 347–349) is stated for
  non-negative $\delta, c \ge 0$, which fails at $\delta = 0, c = 0$ and $\delta = 0, c > 0$
  (and whose proof uses $c > 0$ and $\varepsilon = 4\delta/3 > 0$). Here `exists_generic_near`
  assumes `0 < δ` and `0 < c`; counterexamples for the omitted boundary cases are formalized in
  `Papers/arxiv_2302_12865/Errata.lean`.
-/

@[expose] public section

open scoped ENNReal NNReal

universe u

namespace Papers.arxiv_2302_12865

section OnePointCase

/-- Pairwise distance table on `Fin 3` with distances `δ / 3 + 2 * c`, `2 * δ / 3 + 2 * c`,
and `δ + 2 * c`. -/
noncomputable def threePointDist (δ c : ℝ≥0) (i j : Fin 3) : ℝ :=
  if i = j then 0
  else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (δ : ℝ) / 3 + 2 * (c : ℝ)
  else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 * (δ : ℝ) / 3 + 2 * (c : ℝ)
  else (δ : ℝ) + 2 * (c : ℝ)

/-- Equational unfolding of `threePointDist`. -/
theorem threePointDist_def (δ c : ℝ≥0) (i j : Fin 3) :
    threePointDist δ c i j =
      if i = j then 0
      else if (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) then (δ : ℝ) / 3 + 2 * (c : ℝ)
      else if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 2 * (δ : ℝ) / 3 + 2 * (c : ℝ)
      else (δ : ℝ) + 2 * (c : ℝ) := rfl

/-- Three-point metric space $U = (\{u_1, u_2, u_3\}, d_u)$ used in the one-point case
$X = \triangle_1$ of the quantitative approximation theorem. -/
@[ext]
structure ThreePointGeneric (δ c : ℝ≥0) where
  /-- Coordinate in `Fin 3`. -/
  val : Fin 3
  deriving DecidableEq

/-- Canonical equivalence between `Fin 3` and `ThreePointGeneric δ c`. -/
def toThreePointGeneric (δ c : ℝ≥0) : Fin 3 ≃ ThreePointGeneric δ c where
  toFun := ThreePointGeneric.mk
  invFun := ThreePointGeneric.val
  left_inv _ := rfl
  right_inv _ := rfl

/-- Equational unfolding of `toThreePointGeneric`. -/
theorem toThreePointGeneric_def (δ c : ℝ≥0) (i : Fin 3) :
    toThreePointGeneric δ c i = ⟨i⟩ := rfl

@[simp, grind =]
theorem toThreePointGeneric_val (δ c : ℝ≥0) (i : Fin 3) :
    (toThreePointGeneric δ c i).val = i := rfl

@[simp, grind =]
theorem toThreePointGeneric_symm_apply (δ c : ℝ≥0) (x : ThreePointGeneric δ c) :
    (toThreePointGeneric δ c).symm x = x.val := rfl

instance instNonemptyThreePointGeneric (δ c : ℝ≥0) : Nonempty (ThreePointGeneric δ c) :=
  ⟨⟨0⟩⟩

/-- Metric space structure on `ThreePointGeneric δ c` for `c > 0`. -/
@[instance_reducible]
noncomputable instance instMetricSpaceThreePointGeneric (δ c : ℝ≥0) [NeZero c] :
    MetricSpace (ThreePointGeneric δ c) where
  dist x y := threePointDist δ c x.val y.val
  dist_self := by rintro ⟨i⟩; simp [threePointDist]
  dist_comm := by
    rintro ⟨i⟩ ⟨j⟩
    fin_cases i <;> fin_cases j <;> simp [threePointDist]
  dist_triangle := by
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
    have hc0 : (0 : ℝ) ≤ (c : ℝ) := c.coe_nonneg
    rintro ⟨i⟩ ⟨j⟩ ⟨k⟩
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp [threePointDist] <;> linarith
  eq_of_dist_eq_zero := by
    have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
    have hcpos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (NeZero.pos c)
    rintro ⟨i⟩ ⟨j⟩ h
    fin_cases i <;> fin_cases j <;> simp [threePointDist] at h
    all_goals first | rfl | exfalso; linarith

/-- Explicit distance formula on `ThreePointGeneric δ c`. -/
@[simp]
theorem dist_threePointGeneric (δ c : ℝ≥0) [NeZero c] (x y : ThreePointGeneric δ c) :
    dist x y = threePointDist δ c x.val y.val := rfl

private lemma threePointDist_pos_pair {δ c : ℝ≥0} (hδ : 0 < δ) {i j : Fin 3} (hij : i ≠ j) :
    (δ : ℝ) / 3 + 2 * (c : ℝ) ≤ threePointDist δ c i j := by
  have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  fin_cases i <;> fin_cases j <;>
    simp only [threePointDist, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte, and_self, true_and, false_and, or_self, or_false, false_or]
  all_goals first | exact absurd rfl hij | linarith

/-- Separation radius lower bound for `ThreePointGeneric δ c`:
$\mathrm{s}(U) \ge \delta / 3 + 2c$. -/
theorem le_sepRadius_threePointGeneric {δ c : ℝ≥0} (hδ : 0 < δ) [NeZero c] :
    ENNReal.ofReal ((δ : ℝ) / 3 + 2 * (c : ℝ)) ≤ Metric.sepRadius (ThreePointGeneric δ c) := by
  refine Metric.le_sepRadius_iff.mpr ?_
  rintro ⟨i⟩ ⟨j⟩ hij
  have hne : i ≠ j := fun h ↦ hij (congrArg ThreePointGeneric.mk h)
  rw [edist_dist, dist_threePointGeneric]
  exact ENNReal.ofReal_le_ofReal (threePointDist_pos_pair hδ hne)

/-- Triangle defect lower bound for `ThreePointGeneric δ c`: $\mathrm{t}(U) \ge 2c$. -/
theorem le_triangleDefect_threePointGeneric (δ c : ℝ≥0) [NeZero c] :
    ENNReal.ofReal (2 * (c : ℝ)) ≤ Metric.triangleDefect (ThreePointGeneric δ c) := by
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := c.coe_nonneg
  refine Metric.le_triangleDefect_iff.mpr ?_
  rintro ⟨i⟩ ⟨j⟩ ⟨k⟩ hij hjk hik
  have h1 : i ≠ j := fun h ↦ hij (congrArg ThreePointGeneric.mk h)
  have h2 : j ≠ k := fun h ↦ hjk (congrArg ThreePointGeneric.mk h)
  have h3 : i ≠ k := fun h ↦ hik (congrArg ThreePointGeneric.mk h)
  have hreal : 2 * (c : ℝ) ≤
      dist (⟨i⟩ : ThreePointGeneric δ c) ⟨j⟩ + dist (⟨j⟩ : ThreePointGeneric δ c) ⟨k⟩ -
        dist (⟨i⟩ : ThreePointGeneric δ c) ⟨k⟩ := by
    rw [dist_threePointGeneric, dist_threePointGeneric, dist_threePointGeneric]
    fin_cases i <;> fin_cases j <;> fin_cases k <;>
      simp only [threePointDist, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
        Fin.reduceEq, ↓reduceIte, and_self, true_and, false_and, or_self, or_false, false_or]
    all_goals first
      | exact absurd rfl h1
      | exact absurd rfl h2
      | exact absurd rfl h3
      | linarith
  calc
    ENNReal.ofReal (2 * (c : ℝ))
      ≤ ENNReal.ofReal (dist (⟨i⟩ : ThreePointGeneric δ c) ⟨j⟩ +
          dist (⟨j⟩ : ThreePointGeneric δ c) ⟨k⟩ -
          dist (⟨i⟩ : ThreePointGeneric δ c) ⟨k⟩) := ENNReal.ofReal_le_ofReal hreal
    _ = edist (⟨i⟩ : ThreePointGeneric δ c) ⟨j⟩ +
          edist (⟨j⟩ : ThreePointGeneric δ c) ⟨k⟩ -
          edist (⟨i⟩ : ThreePointGeneric δ c) ⟨k⟩ := by
        rw [ENNReal.ofReal_sub _ dist_nonneg, ENNReal.ofReal_add dist_nonneg dist_nonneg,
          edist_dist, edist_dist, edist_dist]

private lemma abs_sub_threePointDist_ge (δ c : ℝ≥0) {i j k l : Fin 3}
    (hij : i ≠ j) (hki : k ≠ i) (hkj : k ≠ j) (hlj : l ≠ j) :
    (δ : ℝ) / 3 ≤ |threePointDist δ c i k - threePointDist δ c j l| := by
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
  fin_cases i <;> fin_cases j <;> fin_cases k <;> fin_cases l <;>
    simp only [threePointDist, Fin.isValue, Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk,
      Fin.reduceEq, ↓reduceIte, and_self, true_and, false_and, or_self, or_false, false_or]
  all_goals first
    | exact absurd rfl hij
    | exact absurd rfl hki
    | exact absurd rfl hkj
    | exact absurd rfl hlj
    | exact le_abs.mpr (Or.inl (by linarith))
    | exact le_abs.mpr (Or.inr (by linarith))

/-- Automorphism distortion lower bound for `ThreePointGeneric δ c`:
$\mathrm{e}(U) \ge \delta / 3$. -/
theorem le_autDistortion_threePointGeneric (δ c : ℝ≥0) [NeZero c] :
    ENNReal.ofReal ((δ : ℝ) / 3) ≤ Metric.autDistortion (ThreePointGeneric δ c) := by
  refine Metric.le_autDistortion_iff.mpr fun f hf ↦ ?_
  have hex : ∃ x : ThreePointGeneric δ c, f x ≠ x := by
    by_contra! h
    exact hf (Equiv.Perm.ext h)
  obtain ⟨⟨i⟩, hi⟩ := hex
  obtain ⟨j, hj⟩ : ∃ j : Fin 3, (f ⟨i⟩).val = j := ⟨_, rfl⟩
  have hij : i ≠ j := fun h ↦ hi (ThreePointGeneric.ext (hj.trans h.symm))
  obtain ⟨k, hki, hkj⟩ : ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by
    fin_cases i <;> fin_cases j <;> decide
  obtain ⟨l, hl⟩ : ∃ l : Fin 3, (f ⟨k⟩).val = l := ⟨_, rfl⟩
  have hlj : l ≠ j := fun h ↦ hki (congrArg ThreePointGeneric.val
    (f.injective (ThreePointGeneric.ext (hl.trans (h.trans hj.symm)))))
  have hbound : ENNReal.ofReal ((δ : ℝ) / 3) ≤
      edist (dist (⟨i⟩ : ThreePointGeneric δ c) ⟨k⟩) (dist (f ⟨i⟩) (f ⟨k⟩)) := by
    rw [edist_dist, Real.dist_eq, dist_threePointGeneric, dist_threePointGeneric, hj, hl]
    exact ENNReal.ofReal_le_ofReal (abs_sub_threePointDist_ge δ c hij hki hkj hlj)
  exact hbound.trans (Metric.edist_dist_le_mapEDistortion f ⟨i⟩ ⟨k⟩)

/-- For positive `δ` and `c`, `ThreePointGeneric δ c` is a generic metric space. -/
theorem isGeneric_threePointGeneric {δ c : ℝ≥0} (hδ : 0 < δ) [NeZero c] :
    Metric.IsGeneric (ThreePointGeneric δ c) := by
  have hδpos : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr hδ
  have hcpos : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (NeZero.pos c)
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (le_sepRadius_threePointGeneric hδ)
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
      (le_triangleDefect_threePointGeneric δ c)
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le (le_autDistortion_threePointGeneric δ c)

/-- Extended diameter upper bound for `ThreePointGeneric δ c`. -/
theorem ediam_threePointGeneric_le (δ c : ℝ≥0) [NeZero c] :
    Metric.ediam (Set.univ : Set (ThreePointGeneric δ c)) ≤
      ENNReal.ofReal ((δ : ℝ) + 2 * (c : ℝ)) := by
  have hδ0 : (0 : ℝ) ≤ (δ : ℝ) := δ.coe_nonneg
  have hc0 : (0 : ℝ) ≤ (c : ℝ) := c.coe_nonneg
  refine Metric.ediam_le fun x _ y _ ↦ ?_
  rcases x with ⟨i⟩
  rcases y with ⟨j⟩
  rw [edist_dist, dist_threePointGeneric]
  refine ENNReal.ofReal_le_ofReal ?_
  fin_cases i <;> fin_cases j <;> simp [threePointDist] <;> linarith

/-- Gromov–Hausdorff proximity between a nonempty subsingleton metric space `X` and
`ULift.{u} (ThreePointGeneric δ c)`. -/
theorem correspondenceEGHDist_subsingleton_threePointGeneric_le (X : Type u) [MetricSpace X]
    [Nonempty X] [Subsingleton X] (δ c : ℝ≥0) [NeZero c] :
    Metric.correspondenceEGHDist X (ULift.{u} (ThreePointGeneric δ c)) ≤
      (δ : ℝ≥0∞) + (c : ℝ≥0∞) := by
  let eX : X ≃ᵢ PUnit.{1} :=
    ⟨⟨fun _ ↦ PUnit.unit, fun _ ↦ Classical.arbitrary X,
      fun x ↦ Subsingleton.elim _ x, fun _ ↦ rfl⟩,
     Isometry.of_dist_eq fun x y ↦ by rw [Subsingleton.elim x y, dist_self, dist_self]⟩
  rw [Metric.correspondenceEGHDist_isometryEquiv_left eX,
    Metric.correspondenceEGHDist_ulift_right, Metric.correspondenceEGHDist_comm,
    Metric.correspondenceEGHDist_punit_eq_ediam_div_two]
  have hle : Metric.ediam (Set.univ : Set (ThreePointGeneric δ c)) / 2 ≤
      ENNReal.ofReal (((δ : ℝ) + 2 * (c : ℝ)) / 2) := by
    rw [ENNReal.div_le_iff_le_mul (Or.inl two_ne_zero) (Or.inl ENNReal.ofNat_ne_top)]
    calc
      Metric.ediam (Set.univ : Set (ThreePointGeneric δ c))
        ≤ ENNReal.ofReal ((δ : ℝ) + 2 * (c : ℝ)) := ediam_threePointGeneric_le δ c
      _ = ENNReal.ofReal (((δ : ℝ) + 2 * (c : ℝ)) / 2) * 2 := by
          rw [← ENNReal.ofReal_ofNat (n := 2), ← ENNReal.ofReal_mul (by positivity)]
          congr 1
          ring
  refine hle.trans ?_
  rw [← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_coe_nnreal,
    ← ENNReal.ofReal_add δ.coe_nonneg c.coe_nonneg]
  exact ENNReal.ofReal_le_ofReal (by linarith [δ.coe_nonneg])

end OnePointCase

section NontrivialAndMain

/-- Canonical isometric equivalence `ULift.{u} α ≃ᵢ α`. -/
private def uliftIsometryEquiv (α : Type*) [PseudoMetricSpace α] : ULift.{u} α ≃ᵢ α where
  toEquiv := Equiv.ulift
  isometry_toFun := Isometry.of_dist_eq fun _ _ ↦ rfl

/-- The shifted rigid subdivision $U = Z(X, 4\delta / 3) + 2c$ for a nontrivial metric space `X`
and positive parameters `δ, c > 0`. -/
abbrev approxGenericOfNontrivial (X : Type u) (δ c : ℝ≥0) [MetricSpace X] [Nonempty X]
    [NeZero δ] : Type u :=
  have hεnz : NeZero (4 * δ / 3) := ⟨by positivity [NeZero.pos δ]⟩
  Metric.MetricShift (2 * c) (RigidSubdiv X (4 * δ / 3))

/-- Gromov–Hausdorff bound $\mathrm{ed}_{\mathrm{GH}}(X, U) \le \delta + c$ for
`approxGenericOfNontrivial X δ c`. -/
theorem correspondenceEGHDist_approxGenericOfNontrivial_le (X : Type u) (δ c : ℝ≥0)
    [MetricSpace X] [Nonempty X] [NeZero δ] [NeZero c] :
    Metric.correspondenceEGHDist X (approxGenericOfNontrivial X δ c) ≤
      (δ : ℝ≥0∞) + (c : ℝ≥0∞) := by
  let ε : ℝ≥0 := 4 * δ / 3
  have hεnz : NeZero ε := ⟨by positivity [NeZero.pos δ]⟩
  have h2cnz : NeZero (2 * c) := ⟨by positivity [NeZero.pos c]⟩
  have h1 : Metric.correspondenceEGHDist X (RigidSubdiv X ε) ≤ (δ : ℝ≥0∞) := by
    have hle := RigidSubdiv.correspondenceEGHDist_rigidSubdiv_le (X := X) (ε := ε)
    have hε : 3 * (ε : ℝ) / 4 = (δ : ℝ) := by
      simp only [ε, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
      ring
    rwa [hε, ENNReal.ofReal_coe_nnreal] at hle
  have h2 : Metric.correspondenceEGHDist (RigidSubdiv X ε)
      (Metric.MetricShift (2 * c) (RigidSubdiv X ε)) ≤ (c : ℝ≥0∞) := by
    have hle := Metric.correspondenceEGHDist_metricShift_le (2 * c) (RigidSubdiv X ε)
    have h2c : ((2 * c : ℝ≥0) : ℝ≥0∞) = 2 * (c : ℝ≥0∞) := by push_cast; ring
    rw [h2c] at hle
    exact (ENNReal.mul_le_mul_iff_right two_ne_zero ENNReal.ofNat_ne_top).mp hle
  exact (Metric.correspondenceEGHDist_triangle X (RigidSubdiv X ε) _).trans (add_le_add h1 h2)

/-- Separation radius bound $\mathrm{s}(U) \ge \delta / 3 + 2c$ for
`approxGenericOfNontrivial X δ c`. -/
theorem le_sepRadius_approxGenericOfNontrivial (X : Type u) (δ c : ℝ≥0)
    [MetricSpace X] [Nonempty X] [NeZero δ] [NeZero c] :
    ENNReal.ofReal ((δ : ℝ) / 3 + 2 * (c : ℝ)) ≤
      Metric.sepRadius (approxGenericOfNontrivial X δ c) := by
  let ε : ℝ≥0 := 4 * δ / 3
  have hεnz : NeZero ε := ⟨by positivity [NeZero.pos δ]⟩
  have h2cnz : NeZero (2 * c) := ⟨by positivity [NeZero.pos c]⟩
  rw [Metric.sepRadius_metricShift]
  have hs := RigidSubdiv.le_sepRadius_rigidSubdiv (X := X) (ε := ε)
  have hε : (ε : ℝ) / 4 = (δ : ℝ) / 3 := by
    simp only [ε, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  rw [hε] at hs
  calc
    ENNReal.ofReal ((δ : ℝ) / 3 + 2 * (c : ℝ))
      = ENNReal.ofReal ((δ : ℝ) / 3) + ((2 * c : ℝ≥0) : ℝ≥0∞) := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul zero_le_two,
            ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
          push_cast
          rfl
    _ ≤ Metric.sepRadius (RigidSubdiv X ε) + ((2 * c : ℝ≥0) : ℝ≥0∞) := add_le_add hs le_rfl

/-- Triangle defect bound $\mathrm{t}(U) \ge 2c$ for `approxGenericOfNontrivial X δ c`. -/
theorem le_triangleDefect_approxGenericOfNontrivial (X : Type u) (δ c : ℝ≥0)
    [MetricSpace X] [Nonempty X] [NeZero δ] [NeZero c] :
    ENNReal.ofReal (2 * (c : ℝ)) ≤
      Metric.triangleDefect (approxGenericOfNontrivial X δ c) := by
  let ε : ℝ≥0 := 4 * δ / 3
  have hεnz : NeZero ε := ⟨by positivity [NeZero.pos δ]⟩
  have h2cnz : NeZero (2 * c) := ⟨by positivity [NeZero.pos c]⟩
  rw [Metric.triangleDefect_metricShift]
  calc
    ENNReal.ofReal (2 * (c : ℝ)) = ((2 * c : ℝ≥0) : ℝ≥0∞) := by
      rw [ENNReal.ofReal_mul zero_le_two, ENNReal.ofReal_ofNat, ENNReal.ofReal_coe_nnreal]
      push_cast
      rfl
    _ ≤ Metric.triangleDefect (RigidSubdiv X ε) + ((2 * c : ℝ≥0) : ℝ≥0∞) := le_add_self

/-- Automorphism distortion bound $\mathrm{e}(U) \ge \delta / 3$ for
`approxGenericOfNontrivial X δ c` (`Nontrivial X`). -/
theorem le_autDistortion_approxGenericOfNontrivial (X : Type u) (δ c : ℝ≥0)
    [MetricSpace X] [Nonempty X] [Nontrivial X] [NeZero δ] [NeZero c] :
    ENNReal.ofReal ((δ : ℝ) / 3) ≤
      Metric.autDistortion (approxGenericOfNontrivial X δ c) := by
  let ε : ℝ≥0 := 4 * δ / 3
  have hεnz : NeZero ε := ⟨by positivity [NeZero.pos δ]⟩
  have h2cnz : NeZero (2 * c) := ⟨by positivity [NeZero.pos c]⟩
  rw [Metric.autDistortion_metricShift]
  have he := RigidSubdiv.le_autDistortion_rigidSubdiv (X := X) (ε := ε)
  have hε : (ε : ℝ) / 4 = (δ : ℝ) / 3 := by
    simp only [ε, NNReal.coe_div, NNReal.coe_mul, NNReal.coe_ofNat]
    ring
  rwa [hε] at he

/-- `approxGenericOfNontrivial X δ c` is generic whenever `X` is nontrivial and `δ, c > 0`. -/
theorem isGeneric_approxGenericOfNontrivial (X : Type u) (δ c : ℝ≥0)
    [MetricSpace X] [Nonempty X] [Nontrivial X] [NeZero δ] [NeZero c] :
    Metric.IsGeneric (approxGenericOfNontrivial X δ c) := by
  have hδ : (0 : ℝ) < (δ : ℝ) := NNReal.coe_pos.mpr (NeZero.pos δ)
  have hc : (0 : ℝ) < (c : ℝ) := NNReal.coe_pos.mpr (NeZero.pos c)
  refine ⟨?_, ?_, ?_⟩
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
      (le_sepRadius_approxGenericOfNontrivial X δ c)
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
      (le_triangleDefect_approxGenericOfNontrivial X δ c)
  · exact (ENNReal.ofReal_pos.mpr (by positivity)).trans_le
      (le_autDistortion_approxGenericOfNontrivial X δ c)

/-- Quantitative approximation by generic metric spaces: for every nonempty metric space
`X : Type u` and strictly positive `δ, c > 0`, there exists a generic metric space `U : Type u` with
$\mathrm{ed}_{\mathrm{GH}}(X, U) \le \delta + c$, $\mathrm{s}(U) \ge \delta / 3 + 2c$,
$\mathrm{t}(U) \ge 2c$, and $\mathrm{e}(U) \ge \delta / 3$. -/
theorem exists_generic_near (X : Type u) [MetricSpace X] [Nonempty X] {δ c : ℝ≥0}
    (hδ : 0 < δ) (hc : 0 < c) :
    ∃ (U : Type u) (_ : MetricSpace U) (_ : Nonempty U),
      Metric.IsGeneric U ∧
      Metric.correspondenceEGHDist X U ≤ (δ : ℝ≥0∞) + (c : ℝ≥0∞) ∧
      ENNReal.ofReal ((δ : ℝ) / 3 + 2 * (c : ℝ)) ≤ Metric.sepRadius U ∧
      ENNReal.ofReal (2 * (c : ℝ)) ≤ Metric.triangleDefect U ∧
      ENNReal.ofReal ((δ : ℝ) / 3) ≤ Metric.autDistortion U := by
  have hδnz : NeZero δ := ⟨hδ.ne'⟩
  have hcnz : NeZero c := ⟨hc.ne'⟩
  rcases subsingleton_or_nontrivial X with hsub | hnt
  · let U := ULift.{u} (ThreePointGeneric δ c)
    let e : U ≃ᵢ ThreePointGeneric δ c := uliftIsometryEquiv.{u} (ThreePointGeneric δ c)
    refine ⟨U, inferInstance, inferInstance, ?_, ?_, ?_, ?_, ?_⟩
    · exact e.isGeneric_iff.mp (isGeneric_threePointGeneric hδ)
    · exact correspondenceEGHDist_subsingleton_threePointGeneric_le X δ c
    · rw [← e.sepRadius_eq]
      exact le_sepRadius_threePointGeneric hδ
    · rw [← e.triangleDefect_eq]
      exact le_triangleDefect_threePointGeneric δ c
    · rw [← e.autDistortion_eq]
      exact le_autDistortion_threePointGeneric δ c
  · let U := approxGenericOfNontrivial X δ c
    refine ⟨U, inferInstance, inferInstance,
      isGeneric_approxGenericOfNontrivial X δ c,
      correspondenceEGHDist_approxGenericOfNontrivial_le X δ c,
      le_sepRadius_approxGenericOfNontrivial X δ c,
      le_triangleDefect_approxGenericOfNontrivial X δ c,
      le_autDistortion_approxGenericOfNontrivial X δ c⟩

/-- Genericity predicate lifted to the Gromov–Hausdorff isometry class `GHClass.{u}`. -/
def IsGenericGHClass : GHClass.{u} → Prop :=
  Quotient.lift (s := ghIsometrySetoid.{u})
    (fun X : Metric.NonemptyMetricSpace.{u} ↦ Metric.IsGeneric X.Carrier)
    fun _ _ ⟨e⟩ ↦ propext e.isGeneric_iff.symm

/-- Equational unfolding of `IsGenericGHClass`. -/
theorem isGenericGHClass_def (x : GHClass.{u}) :
    IsGenericGHClass x =
      Quotient.lift (s := ghIsometrySetoid.{u})
        (fun X : Metric.NonemptyMetricSpace.{u} ↦ Metric.IsGeneric X.Carrier)
        (fun _ _ ⟨e⟩ ↦ propext e.isGeneric_iff.symm) x := rfl

@[simp, grind =]
theorem isGenericGHClass_mk (X : Metric.NonemptyMetricSpace.{u}) :
    IsGenericGHClass (Quotient.mk ghIsometrySetoid.{u} X) ↔ Metric.IsGeneric X.Carrier := Iff.rfl

/-- Quantitative approximation by generic metric spaces stated directly on the Gromov–Hausdorff
class `GHClass.{u}`. -/
theorem exists_generic_near_ghClass (X : GHClass.{u}) {δ c : ℝ≥0} (hδ : 0 < δ) (hc : 0 < c) :
    ∃ U : Metric.NonemptyMetricSpace.{u},
      IsGenericGHClass (Quotient.mk ghIsometrySetoid.{u} U) ∧
      ghClassEDist X (Quotient.mk ghIsometrySetoid.{u} U) ≤ (δ : ℝ≥0∞) + (c : ℝ≥0∞) ∧
      ENNReal.ofReal ((δ : ℝ) / 3 + 2 * (c : ℝ)) ≤ Metric.sepRadius U.Carrier ∧
      ENNReal.ofReal (2 * (c : ℝ)) ≤ Metric.triangleDefect U.Carrier ∧
      ENNReal.ofReal ((δ : ℝ) / 3) ≤ Metric.autDistortion U.Carrier := by
  induction X using Quotient.inductionOn with
  | h M =>
    obtain ⟨U, _, _, hgen, hdist, hs, ht, he⟩ := exists_generic_near M.Carrier hδ hc
    exact ⟨⟨U⟩, hgen, hdist, hs, ht, he⟩

/-- For every nonempty metric space `X : Type u` and every `r > 0` in `[0, ∞]`, there exists a
generic metric space `U : Type u` strictly within extended Gromov–Hausdorff distance `r` of `X`. -/
theorem exists_generic_correspondenceEGHDist_lt (X : Type u) [MetricSpace X] [Nonempty X]
    {r : ℝ≥0∞} (hr : 0 < r) :
    ∃ (U : Type u) (_ : MetricSpace U) (_ : Nonempty U),
      Metric.IsGeneric U ∧ Metric.correspondenceEGHDist X U < r := by
  rcases eq_or_ne r ⊤ with rfl | hr_top
  · obtain ⟨U, _, _, hgen, hdist, _, _, _⟩ := exists_generic_near X one_pos one_pos
    exact ⟨U, inferInstance, inferInstance, hgen,
      hdist.trans_lt (by norm_num : ((1 : ℝ≥0) : ℝ≥0∞) + 1 < ⊤)⟩
  · have htpos : 0 < r.toNNReal := ENNReal.toNNReal_pos hr.ne' hr_top
    let δ : ℝ≥0 := r.toNNReal / 2
    let c : ℝ≥0 := r.toNNReal / 4
    have hδ : 0 < δ := by positivity
    have hc : 0 < c := by positivity
    obtain ⟨U, _, _, hgen, hdist, _, _, _⟩ := exists_generic_near X hδ hc
    have hsum : (δ : ℝ≥0∞) + (c : ℝ≥0∞) < r := by
      have hsum_eq : δ + c = (3 / 4 : ℝ≥0) * r.toNNReal := by
        dsimp only [δ, c]
        ring
      have hlt : δ + c < r.toNNReal := by
        rw [hsum_eq]
        exact mul_lt_of_lt_one_left htpos (by norm_num)
      calc
        (δ : ℝ≥0∞) + (c : ℝ≥0∞) = ((δ + c : ℝ≥0) : ℝ≥0∞) := by push_cast; rfl
        _ < (r.toNNReal : ℝ≥0∞) := ENNReal.coe_lt_coe.mpr hlt
        _ = r := ENNReal.coe_toNNReal hr_top
    exact ⟨U, inferInstance, inferInstance, hgen, hdist.trans_lt hsum⟩

/-- Main density theorem: the family of generic metric spaces is everywhere dense in `GHClass.{u}`
with respect to the Gromov–Hausdorff topology induced by `instPseudoEMetricSpaceGHClass`. -/
theorem dense_isGenericGHClass : Dense {x : GHClass.{u} | IsGenericGHClass x} := by
  rw [dense_iff_inter_open]
  intro V hV ⟨X, hXV⟩
  obtain ⟨r, hr_pos, hball⟩ := EMetric.isOpen_iff.mp hV X hXV
  have ⟨y, hy_dist, hy_gen⟩ :
      ∃ y : GHClass.{u}, ghClassEDist y X < r ∧ IsGenericGHClass y := by
    induction X using Quotient.inductionOn with
    | h M =>
      obtain ⟨U, _, _, hgen, hdist⟩ := exists_generic_correspondenceEGHDist_lt M.Carrier hr_pos
      rw [Metric.correspondenceEGHDist_comm] at hdist
      exact ⟨Quotient.mk ghIsometrySetoid.{u} ⟨U⟩, hdist, hgen⟩
  exact ⟨y, hball (Metric.mem_eball.mpr hy_dist), hy_gen⟩

/-- Concrete intended-domain sanity witness: instantiating `exists_generic_near` on the non-generic
compact interval `[0, 1]` at `δ = 3 / 4`, `c = 1 / 4` yields a generic metric space within
Gromov–Hausdorff distance `1` with explicit positive lower bounds `3 / 4`, `1 / 2`, and `1 / 4`. -/
theorem exists_generic_near_Icc_zero_one :
    ∃ (U : Type) (_ : MetricSpace U) (_ : Nonempty U),
      Metric.IsGeneric U ∧
      Metric.correspondenceEGHDist (Set.Icc (0 : ℝ) 1) U ≤ 1 ∧
      ENNReal.ofReal (3 / 4) ≤ Metric.sepRadius U ∧
      ENNReal.ofReal (1 / 2) ≤ Metric.triangleDefect U ∧
      ENNReal.ofReal (1 / 4) ≤ Metric.autDistortion U := by
  have hne : Nonempty (Set.Icc (0 : ℝ) 1) := ⟨⟨0, ⟨le_rfl, zero_le_one⟩⟩⟩
  have hδ : (0 : ℝ≥0) < 3 / 4 := by norm_num
  have hc : (0 : ℝ≥0) < 1 / 4 := by norm_num
  obtain ⟨U, _, _, hgen, hdist, hs, ht, he⟩ :=
    exists_generic_near (Set.Icc (0 : ℝ) 1) hδ hc
  refine ⟨U, inferInstance, inferInstance, hgen, ?_, ?_, ?_, ?_⟩
  · refine hdist.trans_eq ?_
    norm_cast
    norm_num
  · refine le_trans (le_of_eq ?_) hs
    norm_num
  · refine le_trans (le_of_eq ?_) ht
    norm_num
  · refine le_trans (le_of_eq ?_) he
    norm_num

end NontrivialAndMain

end Papers.arxiv_2302_12865
