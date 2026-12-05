module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei Vasin, "A T(L) theorem for the
   Calder\'{o}n--Zygmund operators in BMO($\mathbb{R}^d$)", arXiv:2308.10887,
   https://arxiv.org/abs/2308.10887. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_10887.NormedBMO

/-!
# Logarithmic Mean Oscillation Space $\mathrm{LMO}(\mathbb{R}^d)$

This module formalizes the minimal enclosing cube $\widetilde{Q}$ containing an axis-parallel
cube $Q$ and the unit cube $Q_0$, the logarithmic distance $L(Q)$, the logarithmic mean
oscillation space $\mathrm{LMO}(\mathbb{R}^d)$, dyadic logarithmic weight summability, and
control of cube averages and dyadic telescopic oscillations by $L(Q)$ and $\|f\|_{\mathrm{LMO}}$
in Lean with standard axioms.

## Main declarations

* `Papers.arxiv_2308_10887.enclosingUnitSideLength`,
  `Papers.arxiv_2308_10887.enclosingUnitCube`: minimal axis-parallel cube containing both `Q`
  and `unitCube d`.
* `Papers.arxiv_2308_10887.cubeLogDist`,
  `Papers.arxiv_2308_10887.exists_tsum_inv_two_pow_mul_cubeLogDist_le`: logarithmic distance
  $L(Q) = \log \max(\tilde{\ell}/\ell, \tilde{\ell}) + 1$ and dyadic logarithmic weight
  summability.
* `Papers.arxiv_2308_10887.lmoSeminorm`, `Papers.arxiv_2308_10887.MemLMO`: the homogeneous
  $\mathrm{LMO}(\mathbb{R}^d)$ seminorm and membership predicate.
* `Papers.arxiv_2308_10887.exists_enorm_cubeAvg_dilate_two_le_cubeLogDist`,
  `Papers.arxiv_2308_10887.enorm_cubeAvg_dilate_two_sub_dilate_two_pow_le_lmo`: cube average
  control by $L(Q)$ and dyadic telescopic oscillation bounds for $\mathrm{LMO}$ functions.

## Source correspondence

* `main.tex`: §1.4 (`\label{lmo}`, logarithmic distance $L(Q)$ and
  $\mathrm{LMO}(\mathbb{R}^d)$), §3.1, and §4.1 (lines 630–721).

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2308_10887

open Filter MeasureTheory Metric Set WithLp
open scoped ENNReal NNReal Topology

/-! ### Minimal enclosing cube with $Q_0$ and logarithmic distance $L(Q)$ -/

section EnclosingCube

variable {d : ℕ}

/-- The span set defining `enclosingUnitSideLength Q` is bounded above. -/
theorem bddAbove_enclosingSpan (Q : Cube d) :
    BddAbove (insert (max Q.ℓ 1) (Set.range fun i : Fin d ↦
      max (Q.c i + Q.ℓ / 2) (1 / 2) - min (Q.c i - Q.ℓ / 2) (-(1 / 2)))) :=
  ((Set.finite_range _).insert _).bddAbove

/-- The span set defining `enclosingUnitSideLength Q` is nonempty. -/
theorem nonempty_enclosingSpan (Q : Cube d) :
    (insert (max Q.ℓ 1) (Set.range fun i : Fin d ↦
      max (Q.c i + Q.ℓ / 2) (1 / 2) - min (Q.c i - Q.ℓ / 2) (-(1 / 2)))).Nonempty :=
  Set.insert_nonempty _ _

/-- The side length $\tilde{\ell}$ of the smallest axis-parallel cube containing both `Q` and
`unitCube d`. -/
noncomputable def enclosingUnitSideLength (Q : Cube d) : ℝ :=
  sSup (insert (max Q.ℓ 1) (Set.range fun i : Fin d ↦
    max (Q.c i + Q.ℓ / 2) (1 / 2) - min (Q.c i - Q.ℓ / 2) (-(1 / 2))))

/-- Unfolding identity for `enclosingUnitSideLength`. -/
theorem enclosingUnitSideLength_def (Q : Cube d) :
    enclosingUnitSideLength Q =
      sSup (insert (max Q.ℓ 1) (Set.range fun i : Fin d ↦
        max (Q.c i + Q.ℓ / 2) (1 / 2) - min (Q.c i - Q.ℓ / 2) (-(1 / 2)))) := rfl

/-- `enclosingUnitSideLength Q` is at least `1`. -/
theorem one_le_enclosingUnitSideLength (Q : Cube d) : 1 ≤ enclosingUnitSideLength Q :=
  (le_max_right Q.ℓ 1).trans (le_csSup (bddAbove_enclosingSpan Q) (Set.mem_insert _ _))

/-- `enclosingUnitSideLength Q` is at least `Q.ℓ`. -/
theorem ℓ_le_enclosingUnitSideLength (Q : Cube d) : Q.ℓ ≤ enclosingUnitSideLength Q :=
  (le_max_left Q.ℓ 1).trans (le_csSup (bddAbove_enclosingSpan Q) (Set.mem_insert _ _))

/-- `enclosingUnitSideLength Q` is strictly positive. -/
theorem enclosingUnitSideLength_pos (Q : Cube d) : 0 < enclosingUnitSideLength Q :=
  zero_lt_one.trans_le (one_le_enclosingUnitSideLength Q)

/-- `enclosingUnitSideLength Q` is nonzero. -/
theorem enclosingUnitSideLength_ne_zero (Q : Cube d) : enclosingUnitSideLength Q ≠ 0 :=
  (enclosingUnitSideLength_pos Q).ne'

/-- Coordinatewise span bound by `enclosingUnitSideLength Q`. -/
theorem coordSpan_le_enclosingUnitSideLength (Q : Cube d) (i : Fin d) :
    max (Q.c i + Q.ℓ / 2) (1 / 2) - min (Q.c i - Q.ℓ / 2) (-(1 / 2)) ≤
      enclosingUnitSideLength Q :=
  le_csSup (bddAbove_enclosingSpan Q) (Set.mem_insert_of_mem _ ⟨i, rfl⟩)

/-- Coordinatewise lower bound `|Q.c i| + Q.ℓ / 2 ≤ enclosingUnitSideLength Q`. -/
theorem abs_center_add_half_ℓ_le_enclosingUnitSideLength (Q : Cube d) (i : Fin d) :
    |Q.c i| + Q.ℓ / 2 ≤ enclosingUnitSideLength Q := by
  refine le_trans ?_ (coordSpan_le_enclosingUnitSideLength Q i)
  rcases le_total 0 (Q.c i) with hc | hc
  · rw [abs_of_nonneg hc]
    linarith [le_max_left (Q.c i + Q.ℓ / 2) (1 / 2), min_le_right (Q.c i - Q.ℓ / 2) (-(1 / 2))]
  · rw [abs_of_nonpos hc]
    linarith [le_max_right (Q.c i + Q.ℓ / 2) (1 / 2), min_le_left (Q.c i - Q.ℓ / 2) (-(1 / 2))]

private theorem coordSpan_le_abs_add_max (Q : Cube d) (i : Fin d) :
    max (Q.c i + Q.ℓ / 2) (1 / 2) - min (Q.c i - Q.ℓ / 2) (-(1 / 2)) ≤ |Q.c i| + max Q.ℓ 1 := by
  have hc := abs_le.1 (le_rfl : |Q.c i| ≤ |Q.c i|)
  have hl : Q.ℓ ≤ max Q.ℓ 1 := le_max_left _ _
  have h1 : (1 : ℝ) ≤ max Q.ℓ 1 := le_max_right _ _
  rcases max_cases (Q.c i + Q.ℓ / 2) (1 / 2) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    rcases min_cases (Q.c i - Q.ℓ / 2) (-(1 / 2)) with ⟨_, _⟩ | ⟨_, _⟩ <;>
    linarith [abs_nonneg (Q.c i)]

/-- Upper bound `enclosingUnitSideLength Q ≤ ‖Q.c‖ + max Q.ℓ 1`. -/
theorem enclosingUnitSideLength_le_norm_add_max (Q : Cube d) :
    enclosingUnitSideLength Q ≤ ‖Q.c‖ + max Q.ℓ 1 := by
  refine csSup_le (nonempty_enclosingSpan Q) ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · linarith [norm_nonneg Q.c]
  · exact (coordSpan_le_abs_add_max Q i).trans (add_le_add_left (abs_apply_le_norm Q.c i) _)

/-- Upper bound `enclosingUnitSideLength Q ≤ Q.ℓ + 1 + ‖Q.c‖`. -/
theorem enclosingUnitSideLength_le_add_norm (Q : Cube d) :
    enclosingUnitSideLength Q ≤ Q.ℓ + 1 + ‖Q.c‖ := by
  linarith [enclosingUnitSideLength_le_norm_add_max Q,
    (max_le (by linarith) (by linarith [Q.ℓ_pos]) : max Q.ℓ 1 ≤ Q.ℓ + 1)]

/-- The minimal axis-parallel cube $\widetilde{Q}$ containing both `Q` and `unitCube d`. -/
noncomputable def enclosingUnitCube (Q : Cube d) : Cube d where
  c := toLp 2 fun i : Fin d ↦
    (max (Q.c i + Q.ℓ / 2) (1 / 2) + min (Q.c i - Q.ℓ / 2) (-(1 / 2))) / 2
  ℓ := enclosingUnitSideLength Q
  ℓ_pos := enclosingUnitSideLength_pos Q

@[simp]
theorem enclosingUnitCube_ℓ (Q : Cube d) :
    (enclosingUnitCube Q).ℓ = enclosingUnitSideLength Q := rfl

/-- `Q.toSet` is contained in `(enclosingUnitCube Q).toSet`. -/
theorem toSet_subset_enclosingUnitCube (Q : Cube d) :
    Q.toSet ⊆ (enclosingUnitCube Q).toSet := by
  rw [Cube.toSet_subset_toSet_iff]; intro i
  have hspan := coordSpan_le_enclosingUnitSideLength Q i
  simp only [enclosingUnitCube] at hspan ⊢
  rw [← le_sub_iff_add_le, abs_le]; constructor <;>
    linarith [le_max_left (Q.c i + Q.ℓ / 2) (1 / 2), min_le_left (Q.c i - Q.ℓ / 2) (-(1 / 2))]

/-- `(unitCube d).toSet` is contained in `(enclosingUnitCube Q).toSet`. -/
theorem unitCube_toSet_subset_enclosingUnitCube (Q : Cube d) :
    (unitCube d).toSet ⊆ (enclosingUnitCube Q).toSet := by
  rw [Cube.toSet_subset_toSet_iff]; intro i
  have hspan := coordSpan_le_enclosingUnitSideLength Q i
  simp only [enclosingUnitCube, unitCube_c, unitCube_ℓ, PiLp.zero_apply] at hspan ⊢
  rw [← le_sub_iff_add_le, abs_le]; constructor <;>
    linarith [le_max_right (Q.c i + Q.ℓ / 2) (1 / 2), min_le_right (Q.c i - Q.ℓ / 2) (-(1 / 2))]

/-- Minimality of `enclosingUnitSideLength Q`: any cube `R` containing both `Q` and `unitCube d`
has side length at least `enclosingUnitSideLength Q` in positive dimension. -/
theorem enclosingUnitSideLength_le_of_subset [NeZero d] {Q R : Cube d}
    (hQ : Q.toSet ⊆ R.toSet) (h0 : (unitCube d).toSet ⊆ R.toSet) :
    enclosingUnitSideLength Q ≤ R.ℓ := by
  have h1 : 1 ≤ R.ℓ := by simpa using Cube.ℓ_le_of_toSet_subset h0
  refine csSup_le (nonempty_enclosingSpan Q) ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · exact max_le (Cube.ℓ_le_of_toSet_subset hQ) h1
  · have hQi := abs_le.1 (le_sub_iff_add_le.2 (Cube.toSet_subset_toSet_iff.1 hQ i))
    have h0i := abs_le.1 (le_sub_iff_add_le.2 (Cube.toSet_subset_toSet_iff.1 h0 i))
    simp only [unitCube_c, unitCube_ℓ, PiLp.zero_apply, zero_sub] at h0i
    linarith [max_le (by linarith : Q.c i + Q.ℓ / 2 ≤ R.c i + R.ℓ / 2)
        (by linarith : (1 / 2 : ℝ) ≤ R.c i + R.ℓ / 2),
      le_min (by linarith : R.c i - R.ℓ / 2 ≤ Q.c i - Q.ℓ / 2)
        (by linarith : R.c i - R.ℓ / 2 ≤ -(1 / 2))]

/-- Doubling a cube `Q` increases `enclosingUnitSideLength` by at most a factor of `2`. -/
theorem enclosingUnitSideLength_dilate_two_le (Q : Cube d) :
    enclosingUnitSideLength (Q.dilate 2 two_pos) ≤ 2 * enclosingUnitSideLength Q := by
  refine csSup_le (nonempty_enclosingSpan _) ?_
  rintro x (rfl | ⟨i, rfl⟩)
  · simp only [Cube.dilate_ℓ]
    exact max_le (by linarith [ℓ_le_enclosingUnitSideLength Q])
      (by linarith [one_le_enclosingUnitSideLength Q])
  · have hspan := coordSpan_le_enclosingUnitSideLength Q i
    dsimp only at hspan ⊢
    rw [Cube.dilate_c, Cube.dilate_ℓ, show 2 * Q.ℓ / 2 = Q.ℓ by ring]
    set ci := Q.c.ofLp i
    have hmax_le : max (ci + Q.ℓ) (1 / 2) ≤ max (ci + Q.ℓ / 2) (1 / 2) + Q.ℓ / 2 :=
      max_le (by linarith [le_max_left (ci + Q.ℓ / 2) (1 / 2), Q.ℓ_pos])
        (by linarith [le_max_right (ci + Q.ℓ / 2) (1 / 2), Q.ℓ_pos])
    have hmin_ge : min (ci - Q.ℓ / 2) (-(1 / 2)) - Q.ℓ / 2 ≤ min (ci - Q.ℓ) (-(1 / 2)) :=
      le_min (by linarith [min_le_left (ci - Q.ℓ / 2) (-(1 / 2)), Q.ℓ_pos])
        (by linarith [min_le_right (ci - Q.ℓ / 2) (-(1 / 2)), Q.ℓ_pos])
    linarith [ℓ_le_enclosingUnitSideLength Q]

/-- The logarithmic distance $L(Q) = \log \max(\tilde{\ell}/\ell, \tilde{\ell}) + 1$ between an
axis-parallel cube `Q` and `unitCube d`. -/
noncomputable def cubeLogDist (Q : Cube d) : ℝ :=
  Real.log (max (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q)) + 1

/-- Unfolding identity for `cubeLogDist`. -/
theorem cubeLogDist_def (Q : Cube d) :
    cubeLogDist Q =
      Real.log (max (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q)) + 1 := rfl

/-- `cubeLogDist Q` is always at least `1`. -/
theorem one_le_cubeLogDist (Q : Cube d) : 1 ≤ cubeLogDist Q := by
  simp only [cubeLogDist]
  linarith [Real.log_nonneg ((one_le_enclosingUnitSideLength Q).trans
    (le_max_right (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q)))]

/-- `cubeLogDist Q` is strictly positive. -/
theorem cubeLogDist_pos (Q : Cube d) : 0 < cubeLogDist Q :=
  zero_lt_one.trans_le (one_le_cubeLogDist Q)

/-- `cubeLogDist Q` is nonzero. -/
theorem cubeLogDist_ne_zero (Q : Cube d) : cubeLogDist Q ≠ 0 :=
  (cubeLogDist_pos Q).ne'

/-- Upper bound on `cubeLogDist Q` in terms of `max ‖Q.c‖ Q.ℓ` and `max (‖Q.c‖ / Q.ℓ) 1`. -/
theorem cubeLogDist_le_add_log (Q : Cube d) :
    cubeLogDist Q ≤
      |Real.log (max ‖Q.c‖ Q.ℓ)| + Real.log (max (‖Q.c‖ / Q.ℓ) 1) +
        Real.log (2 * Real.sqrt d + 3) + 1 := by
  set M := max ‖Q.c‖ Q.ℓ; set R := max (‖Q.c‖ / Q.ℓ) 1
  have hM_pos : 0 < M := lt_of_lt_of_le Q.ℓ_pos (le_max_right _ _)
  have hR_ge1 : 1 ≤ R := le_max_right _ _; have hR_pos : 0 < R := zero_lt_one.trans_le hR_ge1
  have hC_pos : 0 < 2 * Real.sqrt d + 3 := by positivity
  have hexp_ge1 : 1 ≤ Real.exp |Real.log M| := Real.one_le_exp (abs_nonneg _)
  have hM_le_exp : M ≤ Real.exp |Real.log M| :=
    (Real.exp_log hM_pos).symm.trans_le (Real.exp_le_exp.2 (le_abs_self _))
  have hMinv_le_exp : M⁻¹ ≤ Real.exp |Real.log M| := by
    calc M⁻¹ = (Real.exp (Real.log M))⁻¹ := by rw [Real.exp_log hM_pos]
      _ = Real.exp (-Real.log M) := (Real.exp_neg _).symm
      _ ≤ Real.exp |Real.log M| := Real.exp_le_exp.2 (neg_le_abs _)
  have hMR : M = Q.ℓ * R := by
    simp only [M, R, mul_max_of_nonneg _ _ Q.ℓ_nonneg, mul_div_cancel₀ _ Q.ℓ_ne_zero, mul_one,
      max_comm]
  have hinv_ℓ : 1 / Q.ℓ ≤ R * Real.exp |Real.log M| := by
    rw [show 1 / Q.ℓ = R * M⁻¹ by rw [hMR, mul_inv]; field_simp [Q.ℓ_ne_zero, hR_pos.ne']]
    exact mul_le_mul_of_nonneg_left hMinv_le_exp hR_pos.le
  have hL_le := enclosingUnitSideLength_le_add_norm Q
  have h3_le : 3 * R * Real.exp |Real.log M| ≤ (2 * Real.sqrt d + 3) * R * Real.exp |Real.log M| :=
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by linarith [Real.sqrt_nonneg d])
      hR_pos.le) (Real.exp_pos _).le
  have hbound_div :
      enclosingUnitSideLength Q / Q.ℓ ≤ (2 * Real.sqrt d + 3) * R * Real.exp |Real.log M| := by
    have h1 : enclosingUnitSideLength Q / Q.ℓ ≤ ‖Q.c‖ / Q.ℓ + 1 + 1 / Q.ℓ :=
      (div_le_iff₀ Q.ℓ_pos).2 (by
        have : (‖Q.c‖ / Q.ℓ + 1 + 1 / Q.ℓ) * Q.ℓ = ‖Q.c‖ + Q.ℓ + 1 := by field_simp [Q.ℓ_ne_zero]
        linarith)
    have hcR : ‖Q.c‖ / Q.ℓ ≤ R * Real.exp |Real.log M| :=
      (le_max_left _ _).trans (le_mul_of_one_le_right hR_pos.le hexp_ge1)
    have h1R : (1 : ℝ) ≤ R * Real.exp |Real.log M| :=
      hR_ge1.trans (le_mul_of_one_le_right hR_pos.le hexp_ge1)
    linarith
  have hbound_self :
      enclosingUnitSideLength Q ≤ (2 * Real.sqrt d + 3) * R * Real.exp |Real.log M| := by
    have hc : ‖Q.c‖ ≤ Real.exp |Real.log M| := (le_max_left _ _).trans hM_le_exp
    have hl : Q.ℓ ≤ Real.exp |Real.log M| := (le_max_right _ _).trans hM_le_exp
    have h2 : 3 * Real.exp |Real.log M| ≤ 3 * R * Real.exp |Real.log M| := by
      nlinarith [Real.exp_pos |Real.log M|]
    linarith
  have hlog_le := Real.log_le_log
    (lt_of_lt_of_le (enclosingUnitSideLength_pos Q) (le_max_right _ _))
    (max_le hbound_div hbound_self)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_mul hC_pos.ne' hR_pos.ne',
    Real.log_exp] at hlog_le
  simp only [cubeLogDist]; linarith

/-! ### Dyadic logarithmic weight summability -/

/-- Auxiliary scale anchor `max ‖Q.c‖ (max Q.ℓ 1)` comparable to `enclosingUnitSideLength Q`. -/
noncomputable def scaleAnchor (Q : Cube d) : ℝ := max ‖Q.c‖ (max Q.ℓ 1)

/-- Unfolding identity for `scaleAnchor`. -/
theorem scaleAnchor_def (Q : Cube d) : scaleAnchor Q = max ‖Q.c‖ (max Q.ℓ 1) := rfl

/-- Auxiliary logarithmic distance built from `scaleAnchor Q`. -/
noncomputable def approxLogDist (Q : Cube d) : ℝ :=
  Real.log (max (scaleAnchor Q / Q.ℓ) (scaleAnchor Q)) + 1

/-- Unfolding identity for `approxLogDist`. -/
theorem approxLogDist_def (Q : Cube d) :
    approxLogDist Q = Real.log (max (scaleAnchor Q / Q.ℓ) (scaleAnchor Q)) + 1 := rfl

/-- `scaleAnchor Q` is at least `1`. -/
theorem one_le_scaleAnchor (Q : Cube d) : 1 ≤ scaleAnchor Q :=
  (le_max_right Q.ℓ 1).trans (le_max_right _ _)

/-- `scaleAnchor Q` is strictly positive. -/
theorem scaleAnchor_pos (Q : Cube d) : 0 < scaleAnchor Q :=
  zero_lt_one.trans_le (one_le_scaleAnchor Q)

/-- `approxLogDist Q` is at least `1`. -/
theorem one_le_approxLogDist (Q : Cube d) : 1 ≤ approxLogDist Q := by
  simp only [approxLogDist]
  linarith [Real.log_nonneg ((one_le_scaleAnchor Q).trans
    (le_max_right (scaleAnchor Q / Q.ℓ) (scaleAnchor Q)))]

/-- `approxLogDist Q` is strictly positive. -/
theorem approxLogDist_pos (Q : Cube d) : 0 < approxLogDist Q :=
  zero_lt_one.trans_le (one_le_approxLogDist Q)

/-- Upper bound `scaleAnchor Q ≤ (√d + 1) * enclosingUnitSideLength Q`. -/
theorem scaleAnchor_le_sqrt_add_one_mul_enclosing (Q : Cube d) :
    scaleAnchor Q ≤ (Real.sqrt d + 1) * enclosingUnitSideLength Q := by
  have hL_pos := enclosingUnitSideLength_pos Q
  have h1 : 1 ≤ (Real.sqrt d + 1) * enclosingUnitSideLength Q := by
    nlinarith [Real.sqrt_nonneg d, one_le_enclosingUnitSideLength Q]
  have hl : Q.ℓ ≤ (Real.sqrt d + 1) * enclosingUnitSideLength Q := by
    nlinarith [Real.sqrt_nonneg d, ℓ_le_enclosingUnitSideLength Q, hL_pos]
  have hc : ‖Q.c‖ ≤ (Real.sqrt d + 1) * enclosingUnitSideLength Q := by
    rcases eq_or_ne d 0 with rfl | hd
    · simp [Subsingleton.elim Q.c 0, hL_pos.le]
    · have : NeZero d := ⟨hd⟩
      have hnorm_sq : ‖Q.c‖ ^ 2 ≤ (Real.sqrt d * enclosingUnitSideLength Q) ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, mul_pow,
          Real.sq_sqrt (Nat.cast_nonneg d)]
        calc ∑ i : Fin d, ‖Q.c i‖ ^ 2
            ≤ ∑ _i : Fin d, enclosingUnitSideLength Q ^ 2 := Finset.sum_le_sum fun i _ ↦ by
              rw [Real.norm_eq_abs, sq_le_sq, abs_abs, abs_of_pos hL_pos]
              linarith [abs_center_add_half_ℓ_le_enclosingUnitSideLength Q i, Q.half_ℓ_pos]
          _ = (d : ℝ) * enclosingUnitSideLength Q ^ 2 := by simp
      nlinarith [le_of_sq_le_sq hnorm_sq (by positivity), hL_pos]
  exact max_le hc (max_le hl h1)

theorem cubeLogDist_le_two_mul_approxLogDist (Q : Cube d) :
    cubeLogDist Q ≤ 2 * approxLogDist Q := by
  set M := max (scaleAnchor Q / Q.ℓ) (scaleAnchor Q)
  have hM1 : 1 ≤ M := (one_le_scaleAnchor Q).trans (le_max_right _ _)
  have hL : enclosingUnitSideLength Q ≤ 2 * scaleAnchor Q := by
    dsimp only [scaleAnchor]
    linarith [enclosingUnitSideLength_le_norm_add_max Q,
      le_max_left ‖Q.c‖ (max Q.ℓ 1), le_max_right ‖Q.c‖ (max Q.ℓ 1)]
  have hmax : max (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q) ≤ 2 * M :=
    max_le ((div_le_div_of_nonneg_right hL Q.ℓ_nonneg).trans (by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) zero_le_two))
      (hL.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two))
  have hlog := (Real.log_le_log
    (lt_of_lt_of_le (enclosingUnitSideLength_pos Q) (le_max_right _ _)) hmax).trans_eq
    (Real.log_mul two_ne_zero (zero_lt_one.trans_le hM1).ne')
  have hlog2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
  simp only [cubeLogDist, approxLogDist]; linarith [Real.log_nonneg hM1]

theorem approxLogDist_le_mul_cubeLogDist (Q : Cube d) :
    approxLogDist Q ≤ (Real.log (Real.sqrt d + 1) + 1) * cubeLogDist Q := by
  set L := max (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q)
  have hL1 : 1 ≤ L := (one_le_enclosingUnitSideLength Q).trans (le_max_right _ _)
  have hS := scaleAnchor_le_sqrt_add_one_mul_enclosing Q
  have hs1 : 0 < Real.sqrt d + 1 := by positivity
  have hmax : max (scaleAnchor Q / Q.ℓ) (scaleAnchor Q) ≤ (Real.sqrt d + 1) * L :=
    max_le ((div_le_div_of_nonneg_right hS Q.ℓ_nonneg).trans (by
        rw [mul_div_assoc]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) hs1.le))
      (hS.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) hs1.le))
  have hlog := (Real.log_le_log
    (lt_of_lt_of_le (scaleAnchor_pos Q) (le_max_right _ _)) hmax).trans_eq
    (Real.log_mul hs1.ne' (zero_lt_one.trans_le hL1).ne')
  have hlog_s : 0 ≤ Real.log (Real.sqrt d + 1) :=
    Real.log_nonneg (by linarith [Real.sqrt_nonneg d])
  simp only [approxLogDist, cubeLogDist]; nlinarith [Real.log_nonneg hL1]

private theorem scaleAnchor_dilate_eq_of_le {Q : Cube d} {α : ℝ} (hα : 1 ≤ α)
    (hle : α * Q.ℓ ≤ max ‖Q.c‖ 1) :
    scaleAnchor (Q.dilate α (zero_lt_one.trans_le hα)) = max ‖Q.c‖ 1 := by
  simp only [scaleAnchor, Cube.dilate_c, Cube.dilate_ℓ]
  rcases le_total (α * Q.ℓ) 1 with h1 | h1
  · rw [max_eq_right h1, max_comm]
  · rw [max_eq_left h1]
    exact le_antisymm (max_le (le_max_left _ _) hle)
      (max_le (le_max_left _ _) (h1.trans (le_max_right _ _)))

private theorem approxLogDist_dilate_eq_of_gt {Q : Cube d} {α : ℝ} (hα : 0 < α)
    (hgt : max ‖Q.c‖ 1 < α * Q.ℓ) :
    approxLogDist (Q.dilate α hα) = Real.log (α * Q.ℓ) + 1 := by
  have h1 : 1 < α * Q.ℓ := (le_max_right _ _).trans_lt hgt
  have hc : ‖Q.c‖ < α * Q.ℓ := (le_max_left _ _).trans_lt hgt
  have hS : scaleAnchor (Q.dilate α hα) = α * Q.ℓ := by
    simp only [scaleAnchor, Cube.dilate_c, Cube.dilate_ℓ]
    rw [max_eq_left h1.le, max_eq_right hc.le]
  rw [approxLogDist, hS, Cube.dilate_ℓ, div_self (mul_pos hα Q.ℓ_pos).ne', max_eq_right h1.le]

private theorem approxLogDist_dilate_ge_of_le {Q : Cube d} {α : ℝ} (hα : 1 ≤ α)
    (hle : α * Q.ℓ ≤ max ‖Q.c‖ 1) :
    max (Real.log (max ‖Q.c‖ 1 / (α * min Q.ℓ 1)) + 1) 1 ≤
      approxLogDist (Q.dilate α (zero_lt_one.trans_le hα)) := by
  have hα0 : 0 < α := zero_lt_one.trans_le hα
  set D := max ‖Q.c‖ 1; have hD1 : 1 ≤ D := le_max_right _ _
  refine max_le ?_ (one_le_approxLogDist _)
  have hdiv_le : D / (α * min Q.ℓ 1) ≤ max (scaleAnchor (Q.dilate α hα0) / (Q.dilate α hα0).ℓ)
      (scaleAnchor (Q.dilate α hα0)) := by
    rw [scaleAnchor_dilate_eq_of_le hα hle, Cube.dilate_ℓ]
    rcases le_total Q.ℓ 1 with hl | hl
    · rw [min_eq_left hl]; exact le_max_left _ _
    · rw [min_eq_right hl, mul_one]
      exact (div_le_self (zero_le_one.trans hD1) hα).trans (le_max_right _ _)
  simp only [approxLogDist]
  linarith [Real.log_le_log (div_pos (zero_lt_one.trans_le hD1)
    (mul_pos hα0 (lt_min Q.ℓ_pos zero_lt_one))) hdiv_le]

private theorem approxLogDist_eq_of_le {Q : Cube d} (hle : Q.ℓ ≤ max ‖Q.c‖ 1) :
    approxLogDist Q = Real.log (max ‖Q.c‖ 1 / min Q.ℓ 1) + 1 := by
  have h1 := approxLogDist_dilate_ge_of_le le_rfl (by simpa using hle)
  rw [Cube.dilate_one, one_mul] at h1
  refine le_antisymm ?_ (le_of_max_le_left h1)
  set D := max ‖Q.c‖ 1; have hD1 : 1 ≤ D := le_max_right _ _
  have hmax : max (scaleAnchor Q / Q.ℓ) (scaleAnchor Q) ≤ D / min Q.ℓ 1 := by
    have hS : scaleAnchor Q = D := by
      simpa [Cube.dilate_one] using scaleAnchor_dilate_eq_of_le le_rfl (by rw [one_mul]; exact hle)
    rw [hS]
    rcases le_total Q.ℓ 1 with hl | hl
    · rw [min_eq_left hl]
      exact max_le le_rfl
        ((le_div_iff₀ Q.ℓ_pos).2 (mul_le_of_le_one_right (zero_le_one.trans hD1) hl))
    · rw [min_eq_right hl, div_one]; exact max_le (div_le_self (zero_le_one.trans hD1) hl) le_rfl
  simp only [approxLogDist]
  linarith [Real.log_le_log (lt_of_lt_of_le (scaleAnchor_pos Q) (le_max_right _ _)) hmax]

/-- **Dyadic logarithmic weight summability**: for every `δ > 0`,
`∑' s : ℕ, (2 ^ ((s + 1) * δ) * L(2^{s+2} Q))⁻¹ ≤ C / L(Q)` uniformly in `Q`. -/
theorem exists_tsum_inv_two_pow_mul_cubeLogDist_le {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ Q : Cube d,
      ∑' s : ℕ, ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) *
        cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))⁻¹ ≤
        C / cubeLogDist Q := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set r : ℝ := (2 : ℝ) ^ (-δ)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg zero_le_two _
  have hr_lt1 : r < 1 := by
    rw [← Real.rpow_zero (2 : ℝ)]; exact Real.rpow_lt_rpow_of_exponent_lt one_lt_two (by linarith)
  have hgeom_eq : ∀ s : ℕ, (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) = r * r ^ s := fun s ↦ by
    simp only [r, ← Real.rpow_natCast ((2 : ℝ) ^ (-δ)) s, ← Real.rpow_mul zero_le_two,
      ← Real.rpow_add two_pos]; congr 1; ring
  have hsumm_geom : Summable fun s : ℕ ↦ (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) := by
    simp_rw [hgeom_eq]; exact (summable_geometric_of_lt_one hr_nonneg hr_lt1).mul_left r
  have hgeom_sum : ∑' s : ℕ, (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) = r / (1 - r) := by
    simp_rw [hgeom_eq]; rw [tsum_mul_left, tsum_geometric_of_lt_one hr_nonneg hr_lt1]; ring
  have hgeom_pos : 0 < r / (1 - r) := div_pos (Real.rpow_pos_of_pos two_pos _) (sub_pos.2 hr_lt1)
  set C₀ : ℝ :=
    max (r / (1 - r)) (4 * (r / (1 - r)) + (2 : ℝ) ^ δ * max 1 (2 / δ) * (r / (1 - r)))
  set Lsd : ℝ := Real.log (Real.sqrt d + 1) + 1
  have hLsd_pos : 0 < Lsd := by
    linarith [Real.log_nonneg (by linarith [Real.sqrt_nonneg d] : (1 : ℝ) ≤ Real.sqrt d + 1)]
  refine ⟨2 * Lsd * C₀, by positivity, fun Q ↦ ?_⟩
  let dil := fun s : ℕ ↦ Q.dilate (2 ^ (s + 2)) (by positivity)
  let term := fun s : ℕ ↦ ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) * approxLogDist (dil s))⁻¹
  have hsumm_ap : Summable term :=
    Summable.of_nonneg_of_le
      (fun _ ↦ inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg zero_le_two _) (approxLogDist_pos _).le))
      (fun s ↦ by
        have hp : 0 < (2 : ℝ) ^ ((s + 1 : ℝ) * δ) := Real.rpow_pos_of_pos two_pos _
        dsimp only [term]; rw [Real.rpow_neg zero_le_two]; gcongr
        exact le_mul_of_one_le_right hp.le (one_le_approxLogDist _)) hsumm_geom
  have hstep1 :
      ∑' s : ℕ, ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) * cubeLogDist (dil s))⁻¹ ≤ Lsd * ∑' s : ℕ, term s := by
    rw [← tsum_mul_left]
    have hterm_le : ∀ s : ℕ,
        ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) * cubeLogDist (dil s))⁻¹ ≤ Lsd * term s := fun s ↦ by
      have hp : 0 < (2 : ℝ) ^ ((s + 1 : ℝ) * δ) := Real.rpow_pos_of_pos two_pos _
      simp only [term]
      rw [mul_inv, mul_inv, ← mul_assoc, mul_comm Lsd, mul_assoc ((2 : ℝ) ^ ((s + 1 : ℝ) * δ))⁻¹]
      refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.2 hp.le)
      rw [inv_le_iff_one_le_mul₀ (cubeLogDist_pos _), ← div_eq_mul_inv, div_mul_eq_mul_div,
        one_le_div (approxLogDist_pos _)]
      simpa [Lsd, mul_comm] using approxLogDist_le_mul_cubeLogDist (dil s)
    exact Summable.tsum_le_tsum hterm_le (Summable.of_nonneg_of_le
      (fun _ ↦ inv_nonneg.2 (mul_nonneg (Real.rpow_nonneg zero_le_two _) (cubeLogDist_pos _).le))
      hterm_le (hsumm_ap.mul_left Lsd)) (hsumm_ap.mul_left Lsd)
  have hstep2 : ∑' s : ℕ, term s ≤ C₀ / approxLogDist Q := by
    rcases lt_or_ge (max ‖Q.c‖ 1) Q.ℓ with hgt | hle
    · have hQ_eq : approxLogDist Q = Real.log Q.ℓ + 1 := by
        simpa using approxLogDist_dilate_eq_of_gt one_pos (by simpa using hgt)
      calc ∑' s : ℕ, term s
          ≤ ∑' s : ℕ, (approxLogDist Q)⁻¹ * (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) := by
            refine Summable.tsum_le_tsum (fun s ↦ ?_) hsumm_ap (hsumm_geom.mul_left _)
            have hs_ge : approxLogDist Q ≤ approxLogDist (dil s) := by
              rw [hQ_eq, approxLogDist_dilate_eq_of_gt (by positivity) (by nlinarith [Q.ℓ_pos,
                (one_le_pow₀ one_le_two : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 2))])]
              linarith [Real.log_le_log Q.ℓ_pos
                (le_mul_of_one_le_left Q.ℓ_nonneg
                  (one_le_pow₀ one_le_two : (1 : ℝ) ≤ (2 : ℝ) ^ (s + 2)))]
            simp only [term]; rw [mul_inv, mul_comm, ← Real.rpow_neg zero_le_two]
            exact mul_le_mul_of_nonneg_right (inv_anti₀ (approxLogDist_pos Q) hs_ge)
              (Real.rpow_nonneg zero_le_two _)
        _ = (r / (1 - r)) / approxLogDist Q := by rw [tsum_mul_left, hgeom_sum]; ring
        _ ≤ C₀ / approxLogDist Q :=
            div_le_div_of_nonneg_right (le_max_left _ _) (approxLogDist_pos Q).le
    · set D := max ‖Q.c‖ 1; set m := min Q.ℓ 1
      have hD1 : 1 ≤ D := le_max_right _ _; have hm_pos : 0 < m := lt_min Q.ℓ_pos zero_lt_one
      set K := Real.log (D / m)
      have hK_nonneg : 0 ≤ K :=
        Real.log_nonneg ((one_le_div hm_pos).2 ((min_le_right _ _).trans hD1))
      set N := ⌊K / (2 * Real.log 2)⌋₊
      rw [← hsumm_ap.sum_add_tsum_nat_add N, approxLogDist_eq_of_le hle]
      have hhead : ∑ s ∈ Finset.range N, term s ≤ (4 * (r / (1 - r))) / (K + 1) := by
        have hterm_le : ∀ s ∈ Finset.range N,
            term s ≤ (4 / (K + 1)) * (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) := by
          intro s hs
          have hsN : (s : ℝ) + 1 ≤ K / (2 * Real.log 2) := by
            have hcast : ((s + 1 : ℕ) : ℝ) ≤ (N : ℝ) := Nat.cast_le.2 (Finset.mem_range.1 hs)
            push_cast at hcast; exact hcast.trans (Nat.floor_le (by positivity))
          have hs_log2 : ((s : ℝ) + 1) * Real.log 2 ≤ K / 2 := by
            have := mul_le_mul_of_nonneg_right hsN hlog2.le
            have : K / (2 * Real.log 2) * Real.log 2 = K / 2 := by field_simp [hlog2.ne']
            linarith
          have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos two_pos]
          have hap_ge : (K + 1) / 4 ≤ approxLogDist (dil s) := by
            rcases lt_or_ge K 1 with hK1 | hK1
            · linarith [one_le_approxLogDist (dil s)]
            · by_cases hgt_s : D < (2 : ℝ) ^ (s + 2) * Q.ℓ
              · simp only [dil]; rw [approxLogDist_dilate_eq_of_gt (by positivity) hgt_s]
                have hlog_pos : 0 ≤ Real.log ((2 : ℝ) ^ (s + 2) * Q.ℓ) :=
                  (Real.log_nonneg hD1).trans (Real.log_le_log (zero_lt_one.trans_le hD1) hgt_s.le)
                have hK_lt :
                    K < ((s : ℝ) + 2) * Real.log 2 + Real.log ((2 : ℝ) ^ (s + 2) * Q.ℓ) := by
                  rcases le_total Q.ℓ 1 with hl1 | hl1
                  · have h1 : K < ((s : ℝ) + 2) * Real.log 2 := by
                      calc K = Real.log (D / Q.ℓ) := by simp only [K, m, min_eq_left hl1]
                        _ < Real.log ((2 : ℝ) ^ (s + 2)) :=
                            Real.log_lt_log (div_pos (zero_lt_one.trans_le hD1) Q.ℓ_pos)
                              ((div_lt_iff₀ Q.ℓ_pos).2 hgt_s)
                        _ = ((s : ℝ) + 2) * Real.log 2 := by rw [Real.log_pow]; push_cast; ring
                    linarith
                  · have h1 : K < Real.log ((2 : ℝ) ^ (s + 2) * Q.ℓ) := by
                      rw [show K = Real.log D by simp only [K, m, min_eq_right hl1, div_one]]
                      exact Real.log_lt_log (zero_lt_one.trans_le hD1) hgt_s
                    linarith [mul_nonneg (by positivity : (0 : ℝ) ≤ (s : ℝ) + 2) hlog2.le]
                linarith [show ((s : ℝ) + 2) * Real.log 2 =
                  ((s : ℝ) + 1) * Real.log 2 + Real.log 2 by ring]
              · push Not at hgt_s
                have hge := approxLogDist_dilate_ge_of_le (one_le_pow₀ one_le_two) hgt_s
                have hlog_div :
                    Real.log (D / ((2 : ℝ) ^ (s + 2) * m)) = K - ((s : ℝ) + 2) * Real.log 2 := by
                  rw [show D / ((2 : ℝ) ^ (s + 2) * m) = (D / m) / (2 : ℝ) ^ (s + 2) by ring,
                    Real.log_div (div_pos (zero_lt_one.trans_le hD1) hm_pos).ne' (by positivity),
                    Real.log_pow]; push_cast; ring
                have : ((s : ℝ) + 2) * Real.log 2 = ((s : ℝ) + 1) * Real.log 2 + Real.log 2 := by
                  ring
                exact (by linarith :
                  (K + 1) / 4 ≤ Real.log (D / ((2 : ℝ) ^ (s + 2) * m)) + 1).trans
                  (le_of_max_le_left hge)
          simp only [term]; rw [mul_inv, mul_comm, ← Real.rpow_neg zero_le_two]
          refine mul_le_mul_of_nonneg_right ?_ (Real.rpow_nonneg zero_le_two _)
          rw [inv_le_iff_one_le_mul₀ (approxLogDist_pos _), mul_comm, mul_div_assoc',
            one_le_div (by linarith : 0 < K + 1)]
          linarith
        calc ∑ s ∈ Finset.range N, term s
            ≤ ∑ s ∈ Finset.range N, (4 / (K + 1)) * (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) :=
              Finset.sum_le_sum hterm_le
          _ = (4 / (K + 1)) * ∑ s ∈ Finset.range N, (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) := by
              rw [← Finset.mul_sum]
          _ ≤ (4 / (K + 1)) * ∑' s : ℕ, (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) := mul_le_mul_of_nonneg_left
              (hsumm_geom.sum_le_tsum (Finset.range N) fun _ _ ↦ Real.rpow_nonneg zero_le_two _)
              (by positivity)
          _ = (4 * (r / (1 - r))) / (K + 1) := by rw [hgeom_sum]; ring
      have htail : ∑' s : ℕ, term (s + N) ≤
          ((2 : ℝ) ^ δ * max 1 (2 / δ) * (r / (1 - r))) / (K + 1) := by
        have hN_gt : K / (2 * Real.log 2) < (N : ℝ) + 1 := Nat.lt_floor_add_one _
        have h3 : Real.exp (-((δ / 2) * K)) ≤ max 1 (2 / δ) / (K + 1) := by
          rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (Real.exp_pos _), mul_comm, mul_div_assoc',
            one_le_div (by linarith : 0 < K + 1)]
          have h2m' : 1 ≤ max 1 (2 / δ) * (δ / 2) := by
            have := mul_le_mul_of_nonneg_right (le_max_right 1 (2 / δ)) (half_pos hδ).le
            have : 2 / δ * (δ / 2) = 1 := by field_simp [hδ.ne']
            linarith
          nlinarith [hK_nonneg, le_max_left 1 (2 / δ), Real.add_one_le_exp ((δ / 2) * K),
            Real.exp_pos ((δ / 2) * K), show (0 : ℝ) < max 1 (2 / δ) by positivity]
        have hexp_bound : (2 : ℝ) ^ (-((N : ℝ) * δ)) ≤ ((2 : ℝ) ^ δ * max 1 (2 / δ)) / (K + 1) := by
          calc (2 : ℝ) ^ (-((N : ℝ) * δ))
              ≤ (2 : ℝ) ^ (-((K / (2 * Real.log 2) - 1) * δ)) :=
                Real.rpow_le_rpow_of_exponent_le one_le_two (by nlinarith)
            _ = (2 : ℝ) ^ δ * Real.exp (-((δ / 2) * K)) := by
                rw [show -((K / (2 * Real.log 2) - 1) * δ) =
                  δ + -((K / (2 * Real.log 2)) * δ) by ring, Real.rpow_add two_pos]; congr 1
                rw [Real.rpow_def_of_pos two_pos]; congr 1; field_simp [hlog2.ne']
            _ ≤ (2 : ℝ) ^ δ * (max 1 (2 / δ) / (K + 1)) :=
                mul_le_mul_of_nonneg_left h3 (Real.rpow_nonneg zero_le_two _)
            _ = ((2 : ℝ) ^ δ * max 1 (2 / δ)) / (K + 1) := by ring
        calc ∑' s : ℕ, term (s + N)
            ≤ ∑' s : ℕ, (2 : ℝ) ^ (-((N : ℝ) * δ)) * (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) := by
              refine Summable.tsum_le_tsum (fun s ↦ ?_)
                (hsumm_ap.comp_injective (add_left_injective N)) (hsumm_geom.mul_left _)
              simp only [term]
              have hp : 0 < (2 : ℝ) ^ (((s + N : ℕ) + 1 : ℝ) * δ) := Real.rpow_pos_of_pos two_pos _
              calc ((2 : ℝ) ^ (((s + N : ℕ) + 1 : ℝ) * δ) * approxLogDist (dil (s + N)))⁻¹
                  ≤ ((2 : ℝ) ^ (((s + N : ℕ) + 1 : ℝ) * δ))⁻¹ := by
                    gcongr; exact le_mul_of_one_le_right hp.le (one_le_approxLogDist _)
                _ = (2 : ℝ) ^ (-((N : ℝ) * δ)) * (2 : ℝ) ^ (-((s + 1 : ℝ) * δ)) := by
                    rw [← Real.rpow_neg zero_le_two, ← Real.rpow_add two_pos]
                    congr 1; push_cast; ring
          _ = (2 : ℝ) ^ (-((N : ℝ) * δ)) * (r / (1 - r)) := by rw [tsum_mul_left, hgeom_sum]
          _ ≤ (((2 : ℝ) ^ δ * max 1 (2 / δ)) / (K + 1)) * (r / (1 - r)) :=
              mul_le_mul_of_nonneg_right hexp_bound hgeom_pos.le
          _ = ((2 : ℝ) ^ δ * max 1 (2 / δ) * (r / (1 - r))) / (K + 1) := by ring
      exact ((add_le_add hhead htail).trans_eq (add_div _ _ _).symm).trans
        (div_le_div_of_nonneg_right (le_max_right _ _) (by linarith))
  have hstep3 : C₀ / approxLogDist Q ≤ (2 * C₀) / cubeLogDist Q := by
    have hcomp := cubeLogDist_le_two_mul_approxLogDist Q
    rw [div_le_div_iff₀ (approxLogDist_pos Q) (cubeLogDist_pos Q)]
    nlinarith [lt_of_lt_of_le hgeom_pos (le_max_left _ _ : r / (1 - r) ≤ C₀)]
  calc ∑' s : ℕ, ((2 : ℝ) ^ ((s + 1 : ℝ) * δ) * cubeLogDist (dil s))⁻¹
      ≤ Lsd * ∑' s : ℕ, term s := hstep1
    _ ≤ Lsd * (C₀ / approxLogDist Q) := mul_le_mul_of_nonneg_left hstep2 hLsd_pos.le
    _ ≤ Lsd * ((2 * C₀) / cubeLogDist Q) := mul_le_mul_of_nonneg_left hstep3 hLsd_pos.le
    _ = (2 * Lsd * C₀) / cubeLogDist Q := by ring

end EnclosingCube

/-! ### The space $\mathrm{LMO}(\mathbb{R}^d)$ and average / oscillation estimates -/

/-- The logarithmic mean oscillation seminorm
$\|f\|_{\mathrm{LMO}} = \sup_{Q \subset \mathbb{R}^d} L(Q) \|f\|_Q$, valued in `ℝ≥0∞`. -/
noncomputable def lmoSeminorm {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : ℝ≥0∞ :=
  ⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc f Q

/-- Membership in the logarithmic mean oscillation space $\mathrm{LMO}(\mathbb{R}^d)$: local
integrability with respect to Lebesgue measure together with finiteness of `lmoSeminorm`. -/
def MemLMO {d : ℕ} (f : EuclideanSpace ℝ (Fin d) → ℝ) : Prop :=
  LocallyIntegrable f volume ∧ lmoSeminorm f < ∞

section LMOSpace

variable {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℝ}

/-- Unfolding identity for `lmoSeminorm`. -/
theorem lmoSeminorm_def (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    lmoSeminorm f = ⨆ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc f Q := rfl

/-- Weighted oscillation bound on every cube `Q`: `L(Q) · ‖f‖_Q ≤ ‖f‖_{LMO}`. -/
theorem ofReal_cubeLogDist_mul_cubeOsc_le_lmoSeminorm
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    ENNReal.ofReal (cubeLogDist Q) * cubeOsc f Q ≤ lmoSeminorm f :=
  le_iSup (fun R : Cube d ↦ ENNReal.ofReal (cubeLogDist R) * cubeOsc f R) Q

/-- Oscillation bound on every cube `Q`: `‖f‖_Q ≤ ‖f‖_{LMO} / L(Q)`. -/
theorem cubeOsc_le_lmoSeminorm_div_cubeLogDist
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (Q : Cube d) :
    cubeOsc f Q ≤ lmoSeminorm f / ENNReal.ofReal (cubeLogDist Q) := by
  rw [ENNReal.le_div_iff_mul_le (Or.inl (ENNReal.ofReal_pos.2 (cubeLogDist_pos Q)).ne')
    (Or.inl ENNReal.ofReal_ne_top), mul_comm]
  exact ofReal_cubeLogDist_mul_cubeOsc_le_lmoSeminorm f Q

/-- Upper-bound characterization of `lmoSeminorm`. -/
theorem lmoSeminorm_le_iff {a : ℝ≥0∞} :
    lmoSeminorm f ≤ a ↔ ∀ Q : Cube d, ENNReal.ofReal (cubeLogDist Q) * cubeOsc f Q ≤ a :=
  iSup_le_iff

/-- `lmoSeminorm` depends only on the Lebesgue almost-everywhere class of `f`. -/
theorem lmoSeminorm_congr_ae (h : f =ᵐ[volume] g) : lmoSeminorm f = lmoSeminorm g :=
  iSup_congr fun Q ↦ by rw [cubeOsc_congr_ae h Q]

@[simp] theorem lmoSeminorm_const (b : ℝ) :
    lmoSeminorm (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) = 0 := by simp [lmoSeminorm_def]

@[simp] theorem lmoSeminorm_zero :
    lmoSeminorm (0 : EuclideanSpace ℝ (Fin d) → ℝ) = 0 := lmoSeminorm_const 0

@[simp] theorem lmoSeminorm_add_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    lmoSeminorm (fun x ↦ f x + c) = lmoSeminorm f :=
  iSup_congr fun Q ↦ by rw [cubeOsc_add_const]

@[simp] theorem lmoSeminorm_sub_const (f : EuclideanSpace ℝ (Fin d) → ℝ) (c : ℝ) :
    lmoSeminorm (fun x ↦ f x - c) = lmoSeminorm f :=
  iSup_congr fun Q ↦ by rw [cubeOsc_sub_const]

@[simp] theorem lmoSeminorm_const_smul (c : ℝ) (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    lmoSeminorm (c • f) = ‖c‖ₑ * lmoSeminorm f := by
  simp only [lmoSeminorm_def, cubeOsc_const_smul, ENNReal.mul_iSup]
  exact iSup_congr fun _ ↦ by ac_rfl

@[simp] theorem lmoSeminorm_neg (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    lmoSeminorm (-f) = lmoSeminorm f := by
  simpa using lmoSeminorm_const_smul (-1 : ℝ) f

/-- Subadditivity of `lmoSeminorm` on almost-everywhere strongly measurable functions. -/
theorem lmoSeminorm_add_le (hf : AEStronglyMeasurable f volume)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    lmoSeminorm (f + g) ≤ lmoSeminorm f + lmoSeminorm g := by
  refine lmoSeminorm_le_iff.2 fun Q ↦ ?_
  calc ENNReal.ofReal (cubeLogDist Q) * cubeOsc (f + g) Q
      ≤ ENNReal.ofReal (cubeLogDist Q) * (cubeOsc f Q + cubeOsc g Q) :=
        mul_le_mul_right (cubeOsc_add_le hf.restrict g) _
    _ = ENNReal.ofReal (cubeLogDist Q) * cubeOsc f Q +
          ENNReal.ofReal (cubeLogDist Q) * cubeOsc g Q := mul_add _ _ _
    _ ≤ lmoSeminorm f + lmoSeminorm g := add_le_add
        (ofReal_cubeLogDist_mul_cubeOsc_le_lmoSeminorm f Q)
        (ofReal_cubeLogDist_mul_cubeOsc_le_lmoSeminorm g Q)

/-- Subadditivity of `lmoSeminorm` for differences. -/
theorem lmoSeminorm_sub_le (hf : AEStronglyMeasurable f volume)
    (g : EuclideanSpace ℝ (Fin d) → ℝ) :
    lmoSeminorm (f - g) ≤ lmoSeminorm f + lmoSeminorm g := by
  simpa [sub_eq_add_neg] using lmoSeminorm_add_le hf (-g)

/-- The homogeneous BMO seminorm is dominated by `lmoSeminorm`: `‖f‖_{BMO} ≤ ‖f‖_{LMO}`. -/
theorem cubeBMOSeminorm_le_lmoSeminorm (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    cubeBMOSeminorm f ≤ lmoSeminorm f := by
  refine cubeBMOSeminorm_le_iff.2 fun Q ↦ ?_
  have h1 : (1 : ℝ≥0∞) ≤ ENNReal.ofReal (cubeLogDist Q) := by
    rw [← ENNReal.ofReal_one]; exact ENNReal.ofReal_le_ofReal (one_le_cubeLogDist Q)
  calc cubeOsc f Q = 1 * cubeOsc f Q := (one_mul _).symm
    _ ≤ ENNReal.ofReal (cubeLogDist Q) * cubeOsc f Q := mul_le_mul_left h1 _
    _ ≤ lmoSeminorm f := ofReal_cubeLogDist_mul_cubeOsc_le_lmoSeminorm f Q

/-- Unfolding equivalence for `MemLMO`. -/
theorem memLMO_iff : MemLMO f ↔ LocallyIntegrable f volume ∧ lmoSeminorm f < ∞ := Iff.rfl

theorem MemLMO.locallyIntegrable (hf : MemLMO f) : LocallyIntegrable f volume := hf.1
theorem MemLMO.lmoSeminorm_lt_top (hf : MemLMO f) : lmoSeminorm f < ∞ := hf.2
theorem MemLMO.lmoSeminorm_ne_top (hf : MemLMO f) : lmoSeminorm f ≠ ∞ := hf.2.ne

/-- Every function in `MemLMO` belongs to `MemCubeBMO`. -/
theorem MemLMO.memCubeBMO (hf : MemLMO f) : MemCubeBMO f :=
  memCubeBMO_iff.2 ⟨hf.1, (cubeBMOSeminorm_le_lmoSeminorm f).trans_lt hf.2⟩

theorem MemLMO.integrableOn_cube (hf : MemLMO f) (Q : Cube d) : IntegrableOn f Q.toSet volume :=
  hf.memCubeBMO.integrableOn_cube Q

theorem MemLMO.congr_ae (hf : MemLMO f) (h : f =ᵐ[volume] g) : MemLMO g :=
  ⟨hf.1.congr h, lmoSeminorm_congr_ae h ▸ hf.2⟩

theorem memLMO_const (b : ℝ) : MemLMO (fun _ : EuclideanSpace ℝ (Fin d) ↦ b) :=
  ⟨locallyIntegrable_const b, by simp⟩

theorem memLMO_zero : MemLMO (0 : EuclideanSpace ℝ (Fin d) → ℝ) := memLMO_const 0

theorem MemLMO.const_smul (hf : MemLMO f) (c : ℝ) : MemLMO (c • f) :=
  ⟨hf.1.smul c, by rw [lmoSeminorm_const_smul]; exact ENNReal.mul_lt_top eNorm_lt_top hf.2⟩

theorem MemLMO.neg (hf : MemLMO f) : MemLMO (-f) :=
  ⟨hf.1.neg, by rw [lmoSeminorm_neg]; exact hf.2⟩

theorem MemLMO.add (hf : MemLMO f) (hg : MemLMO g) : MemLMO (f + g) :=
  ⟨hf.1.add hg.1,
    (lmoSeminorm_add_le hf.1.aestronglyMeasurable g).trans_lt (ENNReal.add_lt_top.2 ⟨hf.2, hg.2⟩)⟩

theorem MemLMO.sub (hf : MemLMO f) (hg : MemLMO g) : MemLMO (f - g) := by
  simpa [sub_eq_add_neg] using hf.add hg.neg

/-- **Control of dilated cube averages by $L(Q)$** (`\label{dir_av}`, `main.tex` §3.1):
`‖f_{2Q}‖ₑ ≤ C · L(Q) · ‖f‖_{BMO} + ‖f_{Q_0}‖ₑ` for every locally integrable `f` and cube `Q`. -/
theorem exists_enorm_cubeAvg_dilate_two_le_cubeLogDist [NeZero d] :
    ∃ C : ℝ≥0, 0 < C ∧ ∀ {f : EuclideanSpace ℝ (Fin d) → ℝ},
      LocallyIntegrable f volume → ∀ Q : Cube d,
        ‖cubeAvg f (Q.dilate 2 two_pos)‖ₑ ≤
          C * ENNReal.ofReal (cubeLogDist Q) * cubeBMOSeminorm f +
            ‖cubeAvg f (unitCube d)‖ₑ := by
  set K : ℝ≥0 := nestedCubeLogConst d * (2 + (Real.log 2).toNNReal)
  refine ⟨K, mul_pos nestedCubeLogConst_pos (add_pos_of_pos_of_nonneg two_pos zero_le),
    fun {f} hf Q ↦ ?_⟩
  set Q2 := Q.dilate 2 two_pos; set Q0 := unitCube d; set Qtilde := enclosingUnitCube Q2
  have hL_le := enclosingUnitSideLength_dilate_two_le Q
  have hlog_div : Real.log (Qtilde.ℓ / Q2.ℓ) + 1 ≤ cubeLogDist Q := by
    have hle' : Qtilde.ℓ / (2 * Q.ℓ) ≤ enclosingUnitSideLength Q / Q.ℓ := by
      rw [div_le_div_iff₀ (mul_pos two_pos Q.ℓ_pos) Q.ℓ_pos]
      have hL_le' : Qtilde.ℓ ≤ 2 * enclosingUnitSideLength Q := hL_le
      nlinarith [Q.ℓ_pos]
    simp only [cubeLogDist]
    linarith [Real.log_le_log (div_pos Qtilde.ℓ_pos Q2.ℓ_pos)
      (hle'.trans (le_max_left (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q)))]
  have hlog_one : Real.log (Qtilde.ℓ / Q0.ℓ) + 1 ≤ (Real.log 2 + 1) * cubeLogDist Q := by
    have h1 : Qtilde.ℓ / Q0.ℓ ≤
        2 * max (enclosingUnitSideLength Q / Q.ℓ) (enclosingUnitSideLength Q) := by
      simp only [Q0, unitCube_ℓ, div_one]
      exact hL_le.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) zero_le_two)
    have hlog := (Real.log_le_log (div_pos Qtilde.ℓ_pos Q0.ℓ_pos) h1).trans_eq
      (Real.log_mul two_ne_zero
        (lt_of_lt_of_le (enclosingUnitSideLength_pos Q) (le_max_right _ _)).ne')
    have hL1 := one_le_cubeLogDist Q
    simp only [cubeLogDist] at hL1 ⊢; nlinarith [Real.log_nonneg one_le_two]
  have htri : ‖cubeAvg f Q2‖ₑ ≤
      ‖cubeAvg f Q2 - cubeAvg f Qtilde‖ₑ + ‖cubeAvg f Q0 - cubeAvg f Qtilde‖ₑ +
        ‖cubeAvg f Q0‖ₑ := by
    have h1 : ‖cubeAvg f Q2 - cubeAvg f Q0‖ₑ ≤
        ‖cubeAvg f Q2 - cubeAvg f Qtilde‖ₑ + ‖cubeAvg f Q0 - cubeAvg f Qtilde‖ₑ := by
      rw [eNorm_sub_rev (cubeAvg f Q0)]
      simpa only [eDist_eq_eNorm_sub] using edist_triangle (cubeAvg f Q2) (cubeAvg f Qtilde) _
    calc ‖cubeAvg f Q2‖ₑ = ‖(cubeAvg f Q2 - cubeAvg f Q0) + cubeAvg f Q0‖ₑ := by ring_nf
      _ ≤ ‖cubeAvg f Q2 - cubeAvg f Q0‖ₑ + ‖cubeAvg f Q0‖ₑ := eNorm_add_le _ _
      _ ≤ _ := by gcongr
  have hL_nn : 0 ≤ cubeLogDist Q := (cubeLogDist_pos Q).le
  have hcoef : ENNReal.ofReal (cubeLogDist Q) + ENNReal.ofReal ((Real.log 2 + 1) * cubeLogDist Q) ≤
      ((2 + (Real.log 2).toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (cubeLogDist Q) := by
    rw [← ENNReal.ofReal_add hL_nn (mul_nonneg (by positivity) hL_nn), ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_mul (by positivity)]
    refine ENNReal.ofReal_le_ofReal ?_
    simp [Real.coe_toNNReal _ (Real.log_nonneg one_le_two)]; linarith
  refine htri.trans ?_; gcongr
  calc ‖cubeAvg f Q2 - cubeAvg f Qtilde‖ₑ + ‖cubeAvg f Q0 - cubeAvg f Qtilde‖ₑ
      ≤ nestedCubeLogConst d * ENNReal.ofReal (Real.log (Qtilde.ℓ / Q2.ℓ) + 1) *
            cubeBMOSeminorm f +
          nestedCubeLogConst d * ENNReal.ofReal (Real.log (Qtilde.ℓ / Q0.ℓ) + 1) *
            cubeBMOSeminorm f :=
        add_le_add (enorm_cubeAvg_sub_le_mul_log hf (toSet_subset_enclosingUnitCube Q2))
          (enorm_cubeAvg_sub_le_mul_log hf (unitCube_toSet_subset_enclosingUnitCube Q2))
    _ ≤ nestedCubeLogConst d * ENNReal.ofReal (cubeLogDist Q) * cubeBMOSeminorm f +
          nestedCubeLogConst d * ENNReal.ofReal ((Real.log 2 + 1) * cubeLogDist Q) *
            cubeBMOSeminorm f := by gcongr
    _ = nestedCubeLogConst d *
          (ENNReal.ofReal (cubeLogDist Q) + ENNReal.ofReal ((Real.log 2 + 1) * cubeLogDist Q)) *
          cubeBMOSeminorm f := by ring
    _ ≤ nestedCubeLogConst d *
          (((2 + (Real.log 2).toNNReal : ℝ≥0) : ℝ≥0∞) * ENNReal.ofReal (cubeLogDist Q)) *
          cubeBMOSeminorm f := by gcongr
    _ = K * ENNReal.ofReal (cubeLogDist Q) * cubeBMOSeminorm f := by
        simp only [K, ENNReal.coe_mul]; ring

/-- Dyadic telescopic oscillation bound for `LMO` functions (`main.tex` §4.1, lines 651–665):
`‖f_{2Q} - f_{2^{k+1}Q}‖ₑ ≤ ∑_{s < k} (2 · 2^d) · (‖f‖_{LMO} / L(2^{s+2}Q))`. -/
theorem enorm_cubeAvg_dilate_two_sub_dilate_two_pow_le_lmo
    (hf : LocallyIntegrable f volume) (Q : Cube d) (k : ℕ) :
    ‖cubeAvg f (Q.dilate 2 two_pos) -
      cubeAvg f (Q.dilate (2 ^ (k + 1)) (by positivity))‖ₑ ≤
      ∑ s ∈ Finset.range k,
        (2 * 2 ^ d : ℝ≥0) *
          (lmoSeminorm f /
            ENNReal.ofReal (cubeLogDist (Q.dilate (2 ^ (s + 2)) (by positivity)))) := by
  set Q2 := Q.dilate 2 two_pos
  rw [show Q.dilate (2 ^ (k + 1)) (by positivity) = Q2.dilate (2 ^ k) (by positivity) by
    simp only [Q2, Cube.dilate_dilate]; congr 1]
  refine (enorm_cubeAvg_sub_dilate_two_pow_le_sum hf Q2 k).trans (Finset.sum_le_sum fun s _ ↦ ?_)
  rw [show Q2.dilate (2 ^ (s + 1)) (by positivity) = Q.dilate (2 ^ (s + 2)) (by positivity) by
    simp only [Q2, Cube.dilate_dilate]; congr 1]
  exact mul_le_mul_right (cubeOsc_le_lmoSeminorm_div_cubeLogDist f _) _

/-! ### Dyadic subcube partitions and localized step approximations -/

/-- Dyadic subcube of `P` at level `m` indexed by `j : Fin d → Fin (2 ^ m)`. -/
noncomputable def dyadicSubcube (P : Cube d) (m : ℕ)
    (j : Fin d → Fin (2 ^ m)) : Cube d where
  c := toLp 2 fun i : Fin d ↦ P.c i - P.ℓ / 2 + ((j i : ℝ) + 1 / 2) * (P.ℓ / (2 : ℝ) ^ m)
  ℓ := P.ℓ / (2 : ℝ) ^ m
  ℓ_pos := div_pos P.ℓ_pos (by positivity)

/-- Center coordinates of `dyadicSubcube P m j`. -/
@[simp]
theorem dyadicSubcube_c (P : Cube d) (m : ℕ) (j : Fin d → Fin (2 ^ m)) (i : Fin d) :
    (dyadicSubcube P m j).c i =
      P.c i - P.ℓ / 2 + ((j i : ℝ) + 1 / 2) * (P.ℓ / (2 : ℝ) ^ m) := rfl

/-- Side length of `dyadicSubcube P m j`. -/
@[simp]
theorem dyadicSubcube_ℓ (P : Cube d) (m : ℕ) (j : Fin d → Fin (2 ^ m)) :
    (dyadicSubcube P m j).ℓ = P.ℓ / (2 : ℝ) ^ m := rfl

/-- Every dyadic subcube of `P` is contained in `P.toSet`. -/
theorem dyadicSubcube_toSet_subset (P : Cube d) (m : ℕ) (j : Fin d → Fin (2 ^ m)) :
    (dyadicSubcube P m j).toSet ⊆ P.toSet := by
  intro x hx i; have hxi := hx i; simp only [dyadicSubcube_c, dyadicSubcube_ℓ] at hxi
  set h := P.ℓ / (2 : ℝ) ^ m; have hh_pos : 0 < h := div_pos P.ℓ_pos (by positivity)
  have hPl : (2 : ℝ) ^ m * h = P.ℓ := by simp only [h]; field_simp
  have hj0 : (0 : ℝ) ≤ (j i : ℝ) := Nat.cast_nonneg _
  have hj1 : (j i : ℝ) + 1 ≤ (2 : ℝ) ^ m := by exact_mod_cast Nat.succ_le_of_lt (j i).2
  rw [abs_le] at hxi ⊢; constructor <;> nlinarith

/-- Dyadic subcube multi-index containing a point `x` in `P`. -/
noncomputable def dyadicCellIdx (P : Cube d) (m : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) : Fin d → Fin (2 ^ m) := fun i ↦
  ⟨min (2 ^ m - 1) ⌊(x i - (P.c i - P.ℓ / 2)) / (P.ℓ / (2 : ℝ) ^ m)⌋₊,
    lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (Nat.two_pow_pos m) zero_lt_one)⟩

/-- Any point `x ∈ P.toSet` lies in `dyadicSubcube P m (dyadicCellIdx P m x)`. -/
theorem mem_dyadicSubcube_dyadicCellIdx {P : Cube d} {x : EuclideanSpace ℝ (Fin d)}
    (hx : x ∈ P.toSet) (m : ℕ) :
    x ∈ (dyadicSubcube P m (dyadicCellIdx P m x)).toSet := by
  intro i; simp only [dyadicSubcube_c, dyadicSubcube_ℓ, dyadicCellIdx]
  set h := P.ℓ / (2 : ℝ) ^ m; have hh_pos : 0 < h := div_pos P.ℓ_pos (by positivity)
  have hPl : (2 : ℝ) ^ m * h = P.ℓ := by simp only [h]; field_simp
  set t := (x i - (P.c i - P.ℓ / 2)) / h
  have hxi := abs_le.1 (hx i)
  have ht0 : 0 ≤ t := div_nonneg (by linarith) hh_pos.le
  have ht_le : t ≤ (2 : ℝ) ^ m := (div_le_iff₀ hh_pos).2 (by linarith)
  have hk_bounds :
      ((min (2 ^ m - 1) ⌊t⌋₊ : ℕ) : ℝ) ≤ t ∧ t ≤ ((min (2 ^ m - 1) ⌊t⌋₊ : ℕ) : ℝ) + 1 := by
    rcases lt_or_ge ⌊t⌋₊ (2 ^ m) with hlt | hge
    · rw [min_eq_right (by omega)]
      exact ⟨Nat.floor_le ht0, (Nat.lt_floor_add_one t).le⟩
    · rw [min_eq_left (by omega)]
      have hcast : ((2 ^ m - 1 : ℕ) : ℝ) = (2 : ℝ) ^ m - 1 := by
        rw [Nat.cast_sub Nat.one_le_two_pow]; push_cast; ring
      have hfloor_le : (2 : ℝ) ^ m ≤ t := by
        have h1 : ((2 ^ m : ℕ) : ℝ) ≤ (⌊t⌋₊ : ℝ) := by exact_mod_cast hge
        rw [Nat.cast_pow, Nat.cast_ofNat] at h1
        exact h1.trans (Nat.floor_le ht0)
      rw [hcast]; constructor <;> linarith
  have hxt : x i - (P.c i - P.ℓ / 2) = t * h := (div_mul_cancel₀ _ hh_pos.ne').symm
  rw [abs_le]; constructor <;> nlinarith [hk_bounds.1, hk_bounds.2]

private theorem volume_coord_eq_zero (i : Fin d) (a : ℝ) :
    volume {x : EuclideanSpace ℝ (Fin d) | x i = a} = 0 := by
  let e := (MeasurableEquiv.toLp 2 (Fin d → ℝ)).symm
  have hpre : {x : EuclideanSpace ℝ (Fin d) | x i = a} =
      e ⁻¹' Set.univ.pi (Function.update (fun _ : Fin d ↦ (univ : Set ℝ)) i {a}) := by
    ext x; simp only [mem_ofPred_eq, mem_preimage, mem_univ_pi, e, MeasurableEquiv.toLp_symm_apply]
    refine ⟨fun h j ↦ ?_, fun h ↦ by simpa using h i⟩
    by_cases hji : j = i
    · subst hji; simp [h]
    · simp [hji]
  rw [hpre, ← MeasurableEquiv.map_apply e,
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin d)).map_eq]
  change (Measure.pi fun _ : Fin d ↦ (volume : Measure ℝ))
    (Set.univ.pi (Function.update (fun _ : Fin d ↦ (univ : Set ℝ)) i {a})) = 0
  rw [Measure.pi_pi]; exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp)

/-- Distinct dyadic subcubes of `P` at level `m` are almost everywhere disjoint. -/
theorem aedisjoint_dyadicSubcube (P : Cube d) (m : ℕ) :
    Pairwise (Function.onFun (AEDisjoint volume)
      fun j : Fin d → Fin (2 ^ m) ↦ (dyadicSubcube P m j).toSet) := by
  intro j₁ j₂ hne; obtain ⟨i, hi⟩ := Function.ne_iff.1 hne
  set h := P.ℓ / (2 : ℝ) ^ m; have hh_pos : 0 < h := div_pos P.ℓ_pos (by positivity)
  have hsub : (dyadicSubcube P m j₁).toSet ∩ (dyadicSubcube P m j₂).toSet ⊆
      {x : EuclideanSpace ℝ (Fin d) |
        x i = P.c i - P.ℓ / 2 + (max (j₁ i : ℝ) (j₂ i : ℝ)) * h} := by
    intro x ⟨hx₁, hx₂⟩
    have h1 := abs_le.1 (hx₁ i); have h2 := abs_le.1 (hx₂ i)
    simp only [dyadicSubcube_c, dyadicSubcube_ℓ, mem_ofPred_eq] at h1 h2 ⊢
    rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hi) with hlt | hgt
    · have hle : ((j₁ i : ℕ) + 1 : ℝ) ≤ (j₂ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hlt
      have hmul := mul_le_mul_of_nonneg_right hle hh_pos.le
      rw [max_eq_right (by linarith)]; linarith [h1.2, h2.1]
    · have hle : ((j₂ i : ℕ) + 1 : ℝ) ≤ (j₁ i : ℝ) := by exact_mod_cast Nat.succ_le_of_lt hgt
      have hmul := mul_le_mul_of_nonneg_right hle hh_pos.le
      rw [max_eq_left (by linarith)]; linarith [h1.1, h2.2]
  exact measure_mono_null hsub (volume_coord_eq_zero i _)

/-- The union of all dyadic subcubes of `P` at level `m` equals `P.toSet`. -/
theorem iUnion_dyadicSubcube_toSet (P : Cube d) (m : ℕ) :
    (⋃ j : Fin d → Fin (2 ^ m), (dyadicSubcube P m j).toSet) = P.toSet :=
  Subset.antisymm (iUnion_subset fun j ↦ dyadicSubcube_toSet_subset P m j)
    (fun x hx ↦ mem_iUnion.2 ⟨dyadicCellIdx P m x, mem_dyadicSubcube_dyadicCellIdx hx m⟩)

/-- Decomposition of a Lebesgue integral over `P` into its level-`m` dyadic subcubes. -/
theorem lintegral_cube_eq_sum_dyadicSubcube (P : Cube d) (m : ℕ)
    (g : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) :
    ∫⁻ x in P.toSet, g x ∂volume =
      ∑ j : Fin d → Fin (2 ^ m), ∫⁻ x in (dyadicSubcube P m j).toSet, g x ∂volume := by
  rw [← iUnion_dyadicSubcube_toSet P m,
    lintegral_iUnion₀ (fun j ↦ (dyadicSubcube P m j).measurableSet_toSet.nullMeasurableSet)
      (aedisjoint_dyadicSubcube P m), tsum_fintype]

/-- Piecewise constant approximation of `f` by its averages on level-`m` dyadic subcubes of `P`. -/
noncomputable def dyadicStepFun (P : Cube d) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : ℝ := by
  classical
  exact if x ∈ P.toSet then cubeAvg f (dyadicSubcube P m (dyadicCellIdx P m x)) else cubeAvg f P

/-- Evaluation of `dyadicStepFun P m f` at a point `x ∈ P.toSet`. -/
theorem dyadicStepFun_apply_of_mem {P : Cube d} {m : ℕ}
    {f : EuclideanSpace ℝ (Fin d) → ℝ} {x : EuclideanSpace ℝ (Fin d)} (hx : x ∈ P.toSet) :
    dyadicStepFun P m f x = cubeAvg f (dyadicSubcube P m (dyadicCellIdx P m x)) := by
  classical
  change (if x ∈ P.toSet then cubeAvg f (dyadicSubcube P m (dyadicCellIdx P m x))
    else cubeAvg f P) = _
  simp [hx]

/-- `dyadicStepFun P m f` agrees almost everywhere with `cubeAvg f (dyadicSubcube P m j)` on each
dyadic subcube. -/
theorem dyadicStepFun_ae_eq_on_subcube (P : Cube d) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) (j : Fin d → Fin (2 ^ m)) :
    ∀ᵐ x ∂volume.restrict (dyadicSubcube P m j).toSet,
      dyadicStepFun P m f x = cubeAvg f (dyadicSubcube P m j) := by
  have hnull :
      volume (⋃ j' ≠ j, (dyadicSubcube P m j').toSet ∩ (dyadicSubcube P m j).toSet) = 0 := by
    rw [measure_iUnion_null_iff]; intro j'; rw [measure_iUnion_null_iff]; intro hj'
    rw [inter_comm]; exact aedisjoint_dyadicSubcube P m (Ne.symm hj')
  rw [ae_restrict_iff' (dyadicSubcube P m j).measurableSet_toSet]
  filter_upwards [compl_mem_ae_iff.2 hnull] with x hx hx_mem
  have hxP : x ∈ P.toSet := dyadicSubcube_toSet_subset P m j hx_mem
  simp only [dyadicStepFun, hxP, ↓reduceIte]; congr 1
  by_contra hne; apply hx; rw [mem_iUnion]
  exact ⟨dyadicCellIdx P m x, mem_iUnion.2 ⟨fun h ↦ hne (congrArg _ h),
    ⟨mem_dyadicSubcube_dyadicCellIdx hxP m, hx_mem⟩⟩⟩

/-- `dyadicStepFun P m f` is integrable on `P.toSet`. -/
theorem integrableOn_dyadicStepFun (P : Cube d) (m : ℕ)
    (f : EuclideanSpace ℝ (Fin d) → ℝ) :
    IntegrableOn (dyadicStepFun P m f) P.toSet volume := by
  rw [← iUnion_dyadicSubcube_toSet P m]
  exact integrableOn_iUnion_of_summable_integral_norm
    (fun j ↦ (integrableOn_const (C := cubeAvg f (dyadicSubcube P m j))
      (hs := (dyadicSubcube P m j).volume_toSet_ne_top)).congr_fun_ae
      ((dyadicStepFun_ae_eq_on_subcube P m f j).mono fun _ h ↦ h.symm))
    (HasSum.summable (hasSum_fintype _))

/-- The average of `dyadicStepFun P m f` over `P` equals `cubeAvg f P`. -/
theorem cubeAvg_dyadicStepFun_eq (P : Cube d) (m : ℕ)
    (hf : IntegrableOn f P.toSet volume) :
    cubeAvg (dyadicStepFun P m f) P = cubeAvg f P := by
  have hstep_int := integrableOn_dyadicStepFun P m f
  rw [cubeAvg_def, cubeAvg_def, setAverage_eq, setAverage_eq]; congr 1
  rw [← iUnion_dyadicSubcube_toSet P m,
    integral_iUnion_ae (fun j ↦ (dyadicSubcube P m j).measurableSet_toSet.nullMeasurableSet)
      (aedisjoint_dyadicSubcube P m) (by rwa [iUnion_dyadicSubcube_toSet]),
    integral_iUnion_ae (fun j ↦ (dyadicSubcube P m j).measurableSet_toSet.nullMeasurableSet)
      (aedisjoint_dyadicSubcube P m) (by rwa [iUnion_dyadicSubcube_toSet])]
  refine tsum_congr fun j ↦ ?_
  rw [setIntegral_congr_ae (dyadicSubcube P m j).measurableSet_toSet (by
      rw [← ae_restrict_iff' (dyadicSubcube P m j).measurableSet_toSet]
      exact dyadicStepFun_ae_eq_on_subcube P m f j),
    setIntegral_const, smul_eq_mul, cubeAvg_def, setAverage_eq]
  simp [measureReal_def, mul_inv_cancel_left₀ (ENNReal.toReal_ne_zero.2
    ⟨(dyadicSubcube P m j).volume_toSet_ne_zero, (dyadicSubcube P m j).volume_toSet_ne_top⟩)]

/-- Subcube of side length `L` inside `P` positioned as close as possible to the center of `R`. -/
noncomputable def subcubeCoverIn (P R : Cube d) (L : ℝ) (hL : 0 < L) : Cube d :=
  ⟨toLp 2 fun i : Fin d ↦
    min (P.c i + P.ℓ / 2 - L / 2) (max (P.c i - P.ℓ / 2 + L / 2) (R.c i)), L, hL⟩

/-- Side length of `subcubeCoverIn P R L hL`. -/
@[simp]
theorem subcubeCoverIn_ℓ (P R : Cube d) (L : ℝ) (hL : 0 < L) :
    (subcubeCoverIn P R L hL).ℓ = L := rfl

/-- `subcubeCoverIn P R L hL` is contained in `P.toSet` whenever `L ≤ P.ℓ`. -/
theorem subcubeCoverIn_toSet_subset {P R : Cube d} {L : ℝ} (hL : 0 < L) (hLP : L ≤ P.ℓ) :
    (subcubeCoverIn P R L hL).toSet ⊆ P.toSet := by
  rw [Cube.toSet_subset_toSet_iff]; intro i; simp only [subcubeCoverIn]
  rw [← le_sub_iff_add_le, abs_le]; constructor
  · linarith [le_min (by linarith : P.c i - P.ℓ / 2 + L / 2 ≤ P.c i + P.ℓ / 2 - L / 2)
      (le_max_left (P.c i - P.ℓ / 2 + L / 2) (R.c i))]
  · linarith [min_le_left (P.c i + P.ℓ / 2 - L / 2) (max (P.c i - P.ℓ / 2 + L / 2) (R.c i))]

/-- `subcubeCoverIn P R L hL` equals `P.toSet` when `L = P.ℓ`. -/
theorem subcubeCoverIn_toSet_eq_of_eq {P R : Cube d} {L : ℝ} (hL : 0 < L) (hLP : L = P.ℓ) :
    (subcubeCoverIn P R L hL).toSet = P.toSet := by
  subst hLP; refine Subset.antisymm (subcubeCoverIn_toSet_subset hL le_rfl) ?_
  rw [Cube.toSet_subset_toSet_iff]; intro i; simp only [subcubeCoverIn]
  rw [show P.c i + P.ℓ / 2 - P.ℓ / 2 = P.c i by ring,
    show P.c i - P.ℓ / 2 + P.ℓ / 2 = P.c i by ring, min_eq_left (le_max_left _ _)]; simp

/-- Containment criterion inside `subcubeCoverIn P R L hL`. -/
theorem subset_subcubeCoverIn {P R S : Cube d} {L : ℝ} (hL : 0 < L)
    (hSP : S.toSet ⊆ P.toSet) (hLP : L ≤ P.ℓ)
    (hSR : ∀ i : Fin d, |S.c i - R.c i| + S.ℓ / 2 ≤ L / 2) :
    S.toSet ⊆ (subcubeCoverIn P R L hL).toSet := by
  rw [Cube.toSet_subset_toSet_iff]; intro i
  have hSi := abs_le.1 (le_sub_iff_add_le.2 (Cube.toSet_subset_toSet_iff.1 hSP i))
  have hSRi := abs_le.1 (le_sub_iff_add_le.2 (hSR i))
  simp only [subcubeCoverIn]; rw [← le_sub_iff_add_le, abs_le]
  constructor <;>
  · by_cases hcase : P.c i - P.ℓ / 2 + L / 2 ≤ R.c i
    · rw [max_eq_right hcase]
      rcases min_cases (P.c i + P.ℓ / 2 - L / 2) (R.c i) with ⟨_, _⟩ | ⟨_, _⟩ <;>
        linarith [hSi.1, hSi.2, hSRi.1, hSRi.2, S.ℓ_pos]
    · push Not at hcase; rw [max_eq_left hcase.le, min_eq_right (by linarith [hcase, hLP])]
      linarith [hSi.1, hSi.2, hSRi.1, hSRi.2, S.ℓ_pos]

end LMOSpace

end Papers.arxiv_2308_10887

end
