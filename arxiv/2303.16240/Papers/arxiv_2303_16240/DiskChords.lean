module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shira Zerbib, "Bounds on piercing and
   line-piercing numbers in families of convex sets in the plane", arXiv:2303.16240,
   https://arxiv.org/abs/2303.16240, DOI: https://doi.org/10.1016/j.disc.2023.113787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Unit-Disk Normalization, Chords, and Simplex Wedge Regions in the Plane

This module constructs the planar affine normalization into the open unit disk `Metric.ball 0 1`,
the period-1 unit-circle parametrization `unitCircleMap`, the extended periodic cumulative weights
`simplexCumSum` on `Convexity.StdSimplex ℝ (Fin (2 * m))`, the unit-disk chords `diskChord` and
extending affine lines `diskChordLine`, and the open wedges `diskWedge`, recursive disjointized
regions `diskRecRegion`, and chord-complement regions `diskRegion` used in the topological KKM
proofs of planar and colorful planar line-piercing bounds, under standard Lean axioms.

## Main declarations

- **Planar affine normalization into the open unit disk**:
  `Papers.arxiv_2303_16240.exists_affineEquiv_image_subset_ball`.
- **Unit-circle parametrization, periodic cumulative weights, and chords**:
  `Papers.arxiv_2303_16240.unitCircleMap`, `Papers.arxiv_2303_16240.simplexCumSum`,
  `Papers.arxiv_2303_16240.diskChord`, `Papers.arxiv_2303_16240.diskChordUnion`,
  `Papers.arxiv_2303_16240.diskChordLine`.
- **Half-plane functionals, wedges, recursive regions, and chord-complement regions**:
  `Papers.arxiv_2303_16240.chordNormal`, `Papers.arxiv_2303_16240.chordHalfSign`,
  `Papers.arxiv_2303_16240.continuous_chordHalfSign_comp`,
  `Papers.arxiv_2303_16240.diskWedge`, `Papers.arxiv_2303_16240.diskRecRegion`,
  `Papers.arxiv_2303_16240.diskRecRegion_eq_diff_biUnion_diskRecRegion`,
  `Papers.arxiv_2303_16240.diskRegion`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.16240`, Section 2,
lines 287–351):

- Theorem 1.2 (disk chord and region configuration for $m = \lfloor p / 2 \rfloor + 1$):
  `exists_affineEquiv_image_subset_ball`, `unitCircleMap`, `simplexCumSum`, `diskChord`,
  `diskChordUnion`, `diskChordLine`, `diskWedge`, `diskRecRegion`,
  `diskRecRegion_eq_diff_biUnion_diskRecRegion`, `diskRegion`.
- Theorem 1.3 (disk chord and region configuration for $m = k$):
  same unified `m`-parameterized constructions specialized to `m = k`.
-/

public section

namespace Papers.arxiv_2303_16240

/-! ### 1. Affine normalization into the open unit disk -/

section AffineNormalization

private lemma continuous_affineEquiv_plane
    (e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2)) : Continuous e :=
  e.toAffineMap.continuous_of_finiteDimensional

/-- For any finite collection `ℱ` of compact subsets of `EuclideanSpace ℝ (Fin 2)`, there exists
an invertible affine equivalence `e` of `EuclideanSpace ℝ (Fin 2)` mapping every `S ∈ ℱ` into the
open unit disk `Metric.ball 0 1`. -/
theorem exists_affineEquiv_image_subset_ball (ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2))))
    (hℱ : ∀ S ∈ ℱ, IsCompact S) :
    ∃ e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2),
      Continuous e ∧ Continuous e.symm ∧ ∀ S ∈ ℱ, e '' S ⊆ Metric.ball 0 1 := by
  have hcomp : IsCompact (⋃ S ∈ ℱ, S) := ℱ.isCompact_biUnion hℱ
  obtain ⟨R₀, hR₀⟩ := isBounded_iff_forall_norm_le.mp hcomp.isBounded
  let R : ℝ := max R₀ 0
  have hR_pos : 0 < R + 1 := by linarith [le_max_right R₀ 0]
  let c : ℝ := (R + 1)⁻¹
  have hc_pos : 0 < c := inv_pos.mpr hR_pos
  let L : EuclideanSpace ℝ (Fin 2) ≃ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
    DistribMulAction.toLinearEquiv ℝ (EuclideanSpace ℝ (Fin 2)) (Units.mk0 c hc_pos.ne')
  let e : EuclideanSpace ℝ (Fin 2) ≃ᵃ[ℝ] EuclideanSpace ℝ (Fin 2) := L.toAffineEquiv
  refine ⟨e, continuous_affineEquiv_plane e, continuous_affineEquiv_plane e.symm, ?_⟩
  rintro S hS _ ⟨z, hz, rfl⟩
  have hz_norm : ‖z‖ ≤ R := (hR₀ z (Set.mem_biUnion hS hz)).trans (le_max_left R₀ 0)
  rw [Metric.mem_ball, dist_zero_right]
  change ‖c • z‖ < 1
  rw [norm_smul, Real.norm_of_nonneg hc_pos.le]
  calc
    (R + 1)⁻¹ * ‖z‖ ≤ (R + 1)⁻¹ * R := mul_le_mul_of_nonneg_left hz_norm hc_pos.le
    _ < (R + 1)⁻¹ * (R + 1) := mul_lt_mul_of_pos_left (lt_add_one R) hc_pos
    _ = 1 := inv_mul_cancel₀ hR_pos.ne'

end AffineNormalization

/-! ### 2. Unit-circle parametrization, simplex cumulative weights, and chords -/

section Chords

/-- Standard period-1 parametrization $t \mapsto (\cos(2\pi t), \sin(2\pi t))$ of the unit circle
in `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def unitCircleMap (t : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)]

/-- Explicit formula for `unitCircleMap`. -/
theorem unitCircleMap_def (t : ℝ) :
    unitCircleMap t =
      WithLp.toLp 2 ![Real.cos (2 * Real.pi * t), Real.sin (2 * Real.pi * t)] := by rfl

/-- First Euclidean coordinate of `unitCircleMap t`. -/
@[simp, grind =]
theorem unitCircleMap_ofLp_zero (t : ℝ) :
    (unitCircleMap t).ofLp 0 = Real.cos (2 * Real.pi * t) := by rfl

/-- Second Euclidean coordinate of `unitCircleMap t`. -/
@[simp, grind =]
theorem unitCircleMap_ofLp_one (t : ℝ) :
    (unitCircleMap t).ofLp 1 = Real.sin (2 * Real.pi * t) := by rfl

/-- Every point `unitCircleMap t` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_unitCircleMap (t : ℝ) : ‖unitCircleMap t‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Self-inner product of `unitCircleMap t` equals `1`. -/
theorem inner_unitCircleMap_self (t : ℝ) :
    inner ℝ (unitCircleMap t) (unitCircleMap t) = 1 := by
  rw [real_inner_self_eq_norm_sq, norm_unitCircleMap, one_pow]

/-- The parametrization `unitCircleMap` is continuous. -/
@[fun_prop]
theorem continuous_unitCircleMap : Continuous unitCircleMap := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

/-- The parametrization `unitCircleMap` is periodic with period `1`. -/
@[simp, grind =]
theorem unitCircleMap_add_one (t : ℝ) : unitCircleMap (t + 1) = unitCircleMap t := by
  ext i
  fin_cases i <;> dsimp [unitCircleMap]
  · rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.cos_add_two_pi]
  · rw [show 2 * Real.pi * (t + 1) = 2 * Real.pi * t + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- Shifting the parameter by a natural number leaves `unitCircleMap` unchanged. -/
@[simp, grind =]
theorem unitCircleMap_add_nat (t : ℝ) (n : ℕ) : unitCircleMap (t + n) = unitCircleMap t := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.cast_succ, ← add_assoc, unitCircleMap_add_one, ih]

/-- Extended periodic cumulative weights $\sum_{j=0}^{i-1} x_{j \bmod 2m}$ associated to a point
`x` of the standard simplex `Convexity.StdSimplex ℝ (Fin (2 * m))`. -/
noncomputable def simplexCumSum (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) : ℝ :=
  ∑ j ∈ Finset.range i, x.weights ⟨j % (2 * m), Nat.mod_lt j (by omega)⟩

/-- Explicit formula for `simplexCumSum`. -/
theorem simplexCumSum_def (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    simplexCumSum m hm x i =
      ∑ j ∈ Finset.range i, x.weights ⟨j % (2 * m), Nat.mod_lt j (by omega)⟩ := by rfl

/-- At index `0`, the cumulative weight sum `simplexCumSum` vanishes. -/
@[simp, grind =]
theorem simplexCumSum_zero (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) : simplexCumSum m hm x 0 = 0 := by
  simp [simplexCumSum]

/-- One-step recurrence for `simplexCumSum` at `i + 1`. -/
theorem simplexCumSum_succ (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    simplexCumSum m hm x (i + 1) =
      simplexCumSum m hm x i + x.weights ⟨i % (2 * m), Nat.mod_lt i (by omega)⟩ := by
  exact Finset.sum_range_succ _ i

/-- One-step recurrence for `simplexCumSum` at a `Fin (2 * m)` index `i`. -/
@[simp, grind =]
theorem simplexCumSum_succ_fin (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    simplexCumSum m hm x (i.1 + 1) = simplexCumSum m hm x i.1 + x.weights i := by
  rw [simplexCumSum_succ]
  congr 2
  ext
  exact Nat.mod_eq_of_lt i.2

/-- The cumulative weight sequence `simplexCumSum m hm x` is monotone on `ℕ`. -/
theorem monotone_simplexCumSum (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) : Monotone (simplexCumSum m hm x) := by
  refine monotone_nat_of_le_succ fun i ↦ ?_
  rw [simplexCumSum_succ]
  exact le_add_of_nonneg_right (x.weights_nonneg _)

/-- Every cumulative sum `simplexCumSum m hm x i` is nonnegative. -/
theorem simplexCumSum_nonneg (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) : 0 ≤ simplexCumSum m hm x i := by
  simpa using monotone_simplexCumSum m hm x (Nat.zero_le i)

/-- Over one full period `2 * m`, the cumulative simplex weights sum to `1`. -/
@[simp, grind =]
theorem simplexCumSum_two_mul (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) : simplexCumSum m hm x (2 * m) = 1 := by
  rw [simplexCumSum, ← x.total_of_fintype]
  let g : ℕ → ℝ := fun j ↦ x.weights ⟨j % (2 * m), Nat.mod_lt j (by omega)⟩
  have hsum : (∑ i : Fin (2 * m), x.weights i) = ∑ i : Fin (2 * m), g i.1 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp [g]
    congr 1
    ext
    exact (Nat.mod_eq_of_lt i.2).symm
  rw [hsum, Fin.sum_univ_eq_sum_range g (2 * m)]

/-- Advancing the index by `2 * m` increases `simplexCumSum` by `1`. -/
@[simp, grind =]
theorem simplexCumSum_add_two_mul (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    simplexCumSum m hm x (i + 2 * m) = simplexCumSum m hm x i + 1 := by
  induction i with
  | zero => simp [simplexCumSum_two_mul]
  | succ i ih =>
    rw [show i + 1 + 2 * m = (i + 2 * m) + 1 by omega, simplexCumSum_succ, ih,
      simplexCumSum_succ]
    have hmod : (⟨(i + 2 * m) % (2 * m), Nat.mod_lt _ (by omega)⟩ : Fin (2 * m)) =
        ⟨i % (2 * m), Nat.mod_lt _ (by omega)⟩ := by
      ext
      exact Nat.add_mod_right i (2 * m)
    rw [hmod]
    ring

/-- Monotonicity bound `simplexCumSum m hm x i ≤ simplexCumSum m hm x (i + m)`. -/
theorem simplexCumSum_le_add_m (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    simplexCumSum m hm x i ≤ simplexCumSum m hm x (i + m) :=
  monotone_simplexCumSum m hm x (Nat.le_add_right i m)

/-- Upper bound `simplexCumSum m hm x (i + m) ≤ simplexCumSum m hm x i + 1`. -/
theorem simplexCumSum_add_m_le (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    simplexCumSum m hm x (i + m) ≤ simplexCumSum m hm x i + 1 := by
  rw [← simplexCumSum_add_two_mul m hm x i]
  exact monotone_simplexCumSum m hm x (by omega)

/-- For each fixed index `i : ℕ`, `x ↦ simplexCumSum m hm x i` is continuous on the standard
simplex. -/
@[fun_prop]
theorem continuous_simplexCumSum (m : ℕ) (hm : 1 ≤ m) (i : ℕ) :
    Continuous (fun x : Convexity.StdSimplex ℝ (Fin (2 * m)) ↦ simplexCumSum m hm x i) := by
  induction i with
  | zero => simpa [simplexCumSum_zero] using (continuous_const : Continuous fun _ ↦ (0 : ℝ))
  | succ i ih =>
    have heq : (fun x : Convexity.StdSimplex ℝ (Fin (2 * m)) ↦ simplexCumSum m hm x (i + 1)) =
        fun x ↦ simplexCumSum m hm x i + x.weights ⟨i % (2 * m), Nat.mod_lt i (by omega)⟩ := by
      ext x
      exact simplexCumSum_succ m hm x i
    rw [heq]
    exact ih.add (Convexity.StdSimplex.continuous_weights_apply ℝ _)

/-- The `i`-th Euclidean chord $\ell_i(x)$ joining $f(s_i(x))$ and $f(s_{i+m}(x))$ in the closed
unit disk. -/
noncomputable def diskChord (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  segment ℝ (unitCircleMap (simplexCumSum m hm x i))
    (unitCircleMap (simplexCumSum m hm x (i + m)))

/-- Explicit formula for `diskChord`. -/
theorem diskChord_def (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    diskChord m hm x i =
      segment ℝ (unitCircleMap (simplexCumSum m hm x i))
        (unitCircleMap (simplexCumSum m hm x (i + m))) := by rfl

/-- Periodicity $\ell_{i+m}(x) = \ell_i(x)$ of the unit-disk chords. -/
@[simp, grind =]
theorem diskChord_add_m (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    diskChord m hm x (i + m) = diskChord m hm x i := by
  rw [diskChord, diskChord, show i + m + m = i + 2 * m by omega,
    simplexCumSum_add_two_mul, unitCircleMap_add_one, segment_symm]

/-- Every chord `diskChord m hm x i` depends on `i` only modulo `m`. -/
theorem diskChord_mod (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    diskChord m hm x (i % m) = diskChord m hm x i := by
  have hdiv : i % m + m * (i / m) = i := Nat.mod_add_div i m
  conv_rhs => rw [← hdiv]
  generalize i / m = q
  induction q with
  | zero => simp
  | succ q ih => rw [Nat.mul_succ, ← add_assoc, diskChord_add_m, ih]

/-- The union $L(x) = \bigcup_{r=0}^{m-1} \ell_r(x)$ of the `m` chords associated to `x`. -/
noncomputable def diskChordUnion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) : Set (EuclideanSpace ℝ (Fin 2)) :=
  ⋃ i ∈ Finset.range m, diskChord m hm x i

/-- Explicit formula for `diskChordUnion`. -/
theorem diskChordUnion_def (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    diskChordUnion m hm x = ⋃ i ∈ Finset.range m, diskChord m hm x i := by rfl

/-- Membership in `diskChordUnion` holds iff the point lies on one of the first `m` chords. -/
@[simp, grind =]
theorem mem_diskChordUnion {m : ℕ} {hm : 1 ≤ m}
    {x : Convexity.StdSimplex ℝ (Fin (2 * m))} {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ diskChordUnion m hm x ↔ ∃ i < m, z ∈ diskChord m hm x i := by
  simp [diskChordUnion]

/-- Every chord `diskChord m hm x i` (`i : ℕ`) is contained in `diskChordUnion m hm x`. -/
theorem subset_diskChordUnion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ) :
    diskChord m hm x i ⊆ diskChordUnion m hm x := by
  intro z hz
  rw [mem_diskChordUnion]
  exact ⟨i % m, Nat.mod_lt i (by omega), (diskChord_mod m hm x i).symm ▸ hz⟩

/-- Genuine 1-dimensional affine line in `EuclideanSpace ℝ (Fin 2)` extending the `r`-th chord
`diskChord m hm x r.1` (falling back to the horizontal line through the common endpoint when the
two chord endpoints coincide). -/
noncomputable def diskChordLine (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (r : Fin m) :
    AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2)) :=
  let p := unitCircleMap (simplexCumSum m hm x r.1)
  let q := unitCircleMap (simplexCumSum m hm x (r.1 + m))
  let v : EuclideanSpace ℝ (Fin 2) :=
    by classical exact if p = q then WithLp.toLp 2 ![1, 0] else q - p
  AffineSubspace.mk' p (Submodule.span ℝ {v})

/-- Explicit formula for `diskChordLine`. -/
theorem diskChordLine_def (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (r : Fin m) :
    diskChordLine m hm x r =
      let p := unitCircleMap (simplexCumSum m hm x r.1)
      let q := unitCircleMap (simplexCumSum m hm x (r.1 + m))
      let v : EuclideanSpace ℝ (Fin 2) :=
        by classical exact if p = q then WithLp.toLp 2 ![1, 0] else q - p
      AffineSubspace.mk' p (Submodule.span ℝ {v}) := by rfl

/-- Every `diskChordLine m hm x r` is a 1-dimensional affine subspace of the plane. -/
@[simp]
theorem finrank_direction_diskChordLine (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (r : Fin m) :
    Module.finrank ℝ (diskChordLine m hm x r).direction = 1 := by
  classical
  set p := unitCircleMap (simplexCumSum m hm x r.1)
  set q := unitCircleMap (simplexCumSum m hm x (r.1 + m))
  let v : EuclideanSpace ℝ (Fin 2) := if p = q then WithLp.toLp 2 ![1, 0] else q - p
  have hdir : (diskChordLine m hm x r).direction = Submodule.span ℝ {v} := by
    change (AffineSubspace.mk' p (Submodule.span ℝ {v})).direction = _
    exact AffineSubspace.direction_mk' p (Submodule.span ℝ {v})
  rw [hdir]
  refine finrank_span_singleton ?_
  dsimp [v]
  split_ifs with hpq
  · intro h0
    have h1 := congrArg (fun u : EuclideanSpace ℝ (Fin 2) ↦ u.ofLp 0) h0
    norm_num at h1
  · exact sub_ne_zero.mpr (Ne.symm hpq)

/-- Every `diskChordLine m hm x r` is nonempty. -/
theorem nonempty_diskChordLine (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (r : Fin m) :
    ((diskChordLine m hm x r : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))) :
      Set (EuclideanSpace ℝ (Fin 2))).Nonempty := by
  exact ⟨unitCircleMap (simplexCumSum m hm x r.1), AffineSubspace.self_mem_mk' _ _⟩

/-- The `r`-th chord `diskChord m hm x r.1` is contained in the affine line
`diskChordLine m hm x r`. -/
theorem diskChord_subset_diskChordLine (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (r : Fin m) :
    diskChord m hm x r.1 ⊆ (diskChordLine m hm x r : Set (EuclideanSpace ℝ (Fin 2))) := by
  classical
  refine (diskChordLine m hm x r).convex.segment_subset (AffineSubspace.self_mem_mk' _ _) ?_
  set p := unitCircleMap (simplexCumSum m hm x r.1)
  set q := unitCircleMap (simplexCumSum m hm x (r.1 + m))
  change q ∈ AffineSubspace.mk' p
    (Submodule.span ℝ {if p = q then WithLp.toLp 2 ![1, 0] else q - p})
  split_ifs with hpq
  · rw [← hpq]
    exact AffineSubspace.self_mem_mk' _ _
  · have hmem : q -ᵥ p ∈ Submodule.span ℝ {q - p} :=
      Submodule.mem_span_singleton_self (q - p)
    have hvadd := AffineSubspace.vadd_mem_mk' p hmem
    rwa [vsub_vadd] at hvadd

/-- The union of all chords `diskChordUnion m hm x` is contained in the union of the `m` affine
lines `diskChordLine m hm x r`. -/
theorem diskChordUnion_subset_iUnion_diskChordLine (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    diskChordUnion m hm x ⊆
      ⋃ r : Fin m, (diskChordLine m hm x r : Set (EuclideanSpace ℝ (Fin 2))) := by
  intro z hz
  obtain ⟨i, hi, hzi⟩ := mem_diskChordUnion.mp hz
  exact Set.mem_iUnion.mpr ⟨⟨i, hi⟩, diskChord_subset_diskChordLine m hm x ⟨i, hi⟩ hzi⟩

end Chords

/-! ### 3. Half-plane wedges, recursive regions, and open chord-complement regions -/

section Regions

/-- Unit normal vector $(\cos(\pi(\alpha + \beta)), \sin(\pi(\alpha + \beta)))$ bisecting the arc
between `unitCircleMap α` and `unitCircleMap β`. -/
noncomputable def chordNormal (α β : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos (Real.pi * (α + β)), Real.sin (Real.pi * (α + β))]

/-- Explicit formula for `chordNormal`. -/
theorem chordNormal_def (α β : ℝ) :
    chordNormal α β =
      WithLp.toLp 2 ![Real.cos (Real.pi * (α + β)), Real.sin (Real.pi * (α + β))] := by rfl

/-- First Euclidean coordinate of `chordNormal α β`. -/
@[simp, grind =]
theorem chordNormal_ofLp_zero (α β : ℝ) :
    (chordNormal α β).ofLp 0 = Real.cos (Real.pi * (α + β)) := by rfl

/-- Second Euclidean coordinate of `chordNormal α β`. -/
@[simp, grind =]
theorem chordNormal_ofLp_one (α β : ℝ) :
    (chordNormal α β).ofLp 1 = Real.sin (Real.pi * (α + β)) := by rfl

/-- Every vector `chordNormal α β` has Euclidean norm `1`. -/
@[simp, grind =]
theorem norm_chordNormal (α β : ℝ) : ‖chordNormal α β‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- Joint continuity of `(α, β) ↦ chordNormal α β`. -/
@[fun_prop]
theorem continuous_chordNormal : Continuous (fun p : ℝ × ℝ ↦ chordNormal p.1 p.2) := by
  refine (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

/-- Signed affine half-plane functional
$\cos(\pi(\beta - \alpha)) - \langle n(\alpha,\beta), z \rangle$ defining the chord between
`unitCircleMap α` and `unitCircleMap β`. -/
noncomputable def chordHalfSign (α β : ℝ) (z : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.cos (Real.pi * (β - α)) - inner ℝ (chordNormal α β) z

/-- Explicit formula for `chordHalfSign`. -/
theorem chordHalfSign_def (α β : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    chordHalfSign α β z = Real.cos (Real.pi * (β - α)) - inner ℝ (chordNormal α β) z := by rfl

/-- Continuity of `x ↦ chordHalfSign (f x) (g x) (h x)` along continuous parameter maps. -/
@[fun_prop]
theorem continuous_chordHalfSign_comp {X : Type*} [TopologicalSpace X]
    {f g : X → ℝ} {h : X → EuclideanSpace ℝ (Fin 2)}
    (hf : Continuous f) (hg : Continuous g) (hh : Continuous h) :
    Continuous (fun x ↦ chordHalfSign (f x) (g x) (h x)) := by
  refine Continuous.sub ?_ (Continuous.inner ?_ hh)
  · exact Real.continuous_cos.comp (continuous_const.mul (hg.sub hf))
  · exact continuous_chordNormal.comp (hf.prodMk hg)

/-- The half-plane functional `chordHalfSign α β` vanishes at the left endpoint
`unitCircleMap α`. -/
@[simp]
theorem chordHalfSign_unitCircleMap_left (α β : ℝ) :
    chordHalfSign α β (unitCircleMap α) = 0 := by
  rw [chordHalfSign, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, chordNormal_ofLp_zero, chordNormal_ofLp_one,
    unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  rw [show Real.pi * (β - α) = Real.pi * (α + β) - 2 * Real.pi * α by ring, Real.cos_sub]
  ring

/-- The half-plane functional `chordHalfSign α β` vanishes at the right endpoint
`unitCircleMap β`. -/
@[simp]
theorem chordHalfSign_unitCircleMap_right (α β : ℝ) :
    chordHalfSign α β (unitCircleMap β) = 0 := by
  rw [chordHalfSign, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, chordNormal_ofLp_zero, chordNormal_ofLp_one,
    unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  rw [show Real.pi * (β - α) = 2 * Real.pi * β - Real.pi * (α + β) by ring, Real.cos_sub]
  ring

/-- Advancing the chord endpoints from $(\alpha, \beta)$ to $(\beta, \alpha + 1)$ negates
`chordHalfSign`. -/
theorem chordHalfSign_add_one_right (α β : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    chordHalfSign β (α + 1) z = -chordHalfSign α β z := by
  have hnorm : chordNormal β (α + 1) = -chordNormal α β := by
    ext i
    fin_cases i <;> dsimp [chordNormal]
    · rw [show Real.pi * (β + (α + 1)) = Real.pi * (α + β) + Real.pi by ring, Real.cos_add_pi]
    · rw [show Real.pi * (β + (α + 1)) = Real.pi * (α + β) + Real.pi by ring, Real.sin_add_pi]
  rw [chordHalfSign, chordHalfSign, hnorm, inner_neg_left,
    show Real.pi * (α + 1 - β) = Real.pi - Real.pi * (β - α) by ring, Real.cos_pi_sub]
  ring

/-- The `i`-th open disk wedge $P_i(x) \subseteq B(0, 1)$ bounded by the chords $\ell_i(x)$ and
$\ell_{i+1}(x)$ and the boundary arc from $f(s_i(x))$ to $f(s_{i+1}(x))$. -/
noncomputable def diskWedge (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  { z : EuclideanSpace ℝ (Fin 2) |
    z ∈ Metric.ball 0 1 ∧
    chordHalfSign (simplexCumSum m hm x i.1) (simplexCumSum m hm x (i.1 + m)) z < 0 ∧
    0 < chordHalfSign (simplexCumSum m hm x (i.1 + 1))
      (simplexCumSum m hm x (i.1 + 1 + m)) z }

/-- Explicit formula for `diskWedge`. -/
theorem diskWedge_def (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskWedge m hm x i =
      { z : EuclideanSpace ℝ (Fin 2) |
        z ∈ Metric.ball 0 1 ∧
        chordHalfSign (simplexCumSum m hm x i.1) (simplexCumSum m hm x (i.1 + m)) z < 0 ∧
        0 < chordHalfSign (simplexCumSum m hm x (i.1 + 1))
          (simplexCumSum m hm x (i.1 + 1 + m)) z } := by rfl

/-- Membership characterization for `diskWedge`. -/
@[simp, grind =]
theorem mem_diskWedge {m : ℕ} {hm : 1 ≤ m}
    {x : Convexity.StdSimplex ℝ (Fin (2 * m))} {i : Fin (2 * m)}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ diskWedge m hm x i ↔
      z ∈ Metric.ball 0 1 ∧
      chordHalfSign (simplexCumSum m hm x i.1) (simplexCumSum m hm x (i.1 + m)) z < 0 ∧
      0 < chordHalfSign (simplexCumSum m hm x (i.1 + 1))
        (simplexCumSum m hm x (i.1 + 1 + m)) z := by rfl

/-- Every wedge `diskWedge m hm x i` is contained in the open unit disk `Metric.ball 0 1`. -/
theorem diskWedge_subset_ball (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskWedge m hm x i ⊆ Metric.ball 0 1 := by
  exact fun _ hz ↦ hz.1

/-- The `i`-th disjointized region $T_i(x) = P_i(x) \setminus \bigcup_{j < i} P_j(x)$, satisfying
the recursive identities $T_0(x) = P_0(x)$ and $T_i(x) = P_i(x) \setminus \bigcup_{j < i} T_j(x)$.
-/
noncomputable def diskRecRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  diskWedge m hm x i \ ⋃ j ∈ Finset.univ.filter (· < i), diskWedge m hm x j

/-- Explicit formula for `diskRecRegion`. -/
theorem diskRecRegion_def (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskRecRegion m hm x i =
      diskWedge m hm x i \ ⋃ j ∈ Finset.univ.filter (· < i), diskWedge m hm x j := by rfl

/-- Membership characterization for `diskRecRegion`. -/
@[simp, grind =]
theorem mem_diskRecRegion {m : ℕ} {hm : 1 ≤ m}
    {x : Convexity.StdSimplex ℝ (Fin (2 * m))} {i : Fin (2 * m)}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ diskRecRegion m hm x i ↔
      z ∈ diskWedge m hm x i ∧ ∀ j < i, z ∉ diskWedge m hm x j := by
  simp only [diskRecRegion, Set.mem_sdiff, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ,
    true_and]
  push Not
  rfl

/-- Every recursive region `diskRecRegion m hm x i` is contained in `diskWedge m hm x i`. -/
theorem diskRecRegion_subset_diskWedge (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskRecRegion m hm x i ⊆ diskWedge m hm x i := by
  exact Set.sdiff_subset

/-- At index `0`, `diskRecRegion` coincides with `diskWedge`. -/
@[simp]
theorem diskRecRegion_zero (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    diskRecRegion m hm x ⟨0, by omega⟩ = diskWedge m hm x ⟨0, by omega⟩ := by
  ext z
  simp [Fin.lt_def]

/-- Prefix unions of `diskRecRegion` agree with prefix unions of `diskWedge`. -/
theorem biUnion_lt_diskRecRegion_eq (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    (⋃ j ∈ Finset.univ.filter (· < i), diskRecRegion m hm x j) =
      ⋃ j ∈ Finset.univ.filter (· < i), diskWedge m hm x j := by
  classical
  ext z
  simp only [Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  refine ⟨fun ⟨j, hji, hzj⟩ ↦ ⟨j, hji, diskRecRegion_subset_diskWedge m hm x j hzj⟩, ?_⟩
  rintro ⟨j, hji, hzj⟩
  have hex : ∃ n : ℕ, ∃ hn : n < 2 * m, z ∈ diskWedge m hm x ⟨n, hn⟩ := ⟨j.1, j.2, hzj⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hzn₀⟩ := Nat.find_spec hex
  have hn₀_le : n₀ ≤ j.1 := Nat.find_min' hex ⟨j.2, hzj⟩
  refine ⟨⟨n₀, hn₀⟩, lt_of_le_of_lt hn₀_le hji,
    mem_diskRecRegion.mpr ⟨hzn₀, fun k hk hzk ↦ Nat.find_min hex hk ⟨k.2, hzk⟩⟩⟩

/-- Full union of `diskRecRegion` agrees with full union of `diskWedge`. -/
theorem iUnion_diskRecRegion_eq (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    (⋃ i : Fin (2 * m), diskRecRegion m hm x i) = ⋃ i : Fin (2 * m), diskWedge m hm x i := by
  classical
  ext z
  simp only [Set.mem_iUnion]
  refine ⟨fun ⟨i, hzi⟩ ↦ ⟨i, diskRecRegion_subset_diskWedge m hm x i hzi⟩, ?_⟩
  rintro ⟨j, hzj⟩
  have hex : ∃ n : ℕ, ∃ hn : n < 2 * m, z ∈ diskWedge m hm x ⟨n, hn⟩ := ⟨j.1, j.2, hzj⟩
  let n₀ := Nat.find hex
  obtain ⟨hn₀, hzn₀⟩ := Nat.find_spec hex
  exact ⟨⟨n₀, hn₀⟩,
    mem_diskRecRegion.mpr ⟨hzn₀, fun k hk hzk ↦ Nat.find_min hex hk ⟨k.2, hzk⟩⟩⟩

/-- Recursive characterization $T_i(x) = P_i(x) \setminus \bigcup_{j < i} T_j(x)$ of the
disjointized wedge regions. -/
theorem diskRecRegion_eq_diff_biUnion_diskRecRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskRecRegion m hm x i =
      diskWedge m hm x i \ ⋃ j ∈ Finset.univ.filter (· < i), diskRecRegion m hm x j := by
  rw [biUnion_lt_diskRecRegion_eq, ← diskRecRegion_def]

/-- The `i`-th open chord-complement region $R_i(x) = T_i(x) \setminus L(x)$ inside the open
unit disk. -/
noncomputable def diskRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    Set (EuclideanSpace ℝ (Fin 2)) :=
  diskRecRegion m hm x i \ diskChordUnion m hm x

/-- Explicit formula for `diskRegion`. -/
theorem diskRegion_def (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskRegion m hm x i = diskRecRegion m hm x i \ diskChordUnion m hm x := by rfl

/-- Membership characterization for `diskRegion`. -/
@[simp, grind =]
theorem mem_diskRegion {m : ℕ} {hm : 1 ≤ m}
    {x : Convexity.StdSimplex ℝ (Fin (2 * m))} {i : Fin (2 * m)}
    {z : EuclideanSpace ℝ (Fin 2)} :
    z ∈ diskRegion m hm x i ↔
      z ∈ diskRecRegion m hm x i ∧ z ∉ diskChordUnion m hm x := by rfl

/-- Every region `diskRegion m hm x i` is contained in `diskRecRegion m hm x i`. -/
theorem diskRegion_subset_diskRecRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskRegion m hm x i ⊆ diskRecRegion m hm x i := by
  exact Set.sdiff_subset

/-- Every region `diskRegion m hm x i` is contained in the open unit disk `Metric.ball 0 1`. -/
theorem diskRegion_subset_ball (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    diskRegion m hm x i ⊆ Metric.ball 0 1 :=
  (diskRegion_subset_diskRecRegion m hm x i).trans
    ((diskRecRegion_subset_diskWedge m hm x i).trans (diskWedge_subset_ball m hm x i))

/-- Every region `diskRegion m hm x i` is disjoint from `diskChordUnion m hm x`. -/
theorem disjoint_diskRegion_diskChordUnion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    Disjoint (diskRegion m hm x i) (diskChordUnion m hm x) := by
  exact Set.disjoint_sdiff_left

end Regions

end Papers.arxiv_2303_16240
