module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shira Zerbib, "Bounds on piercing and
   line-piercing numbers in families of convex sets in the plane", arXiv:2303.16240,
   https://arxiv.org/abs/2303.16240, DOI: https://doi.org/10.1016/j.disc.2023.113787. Public
   domain dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/),
   provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2303_16240/README.md.
-/

public import Papers.arxiv_2303_16240.DiskChords

/-!
# Geometric and Topological Properties of Simplex Unit-Disk Regions

This module establishes the geometric and topological properties of the simplex-parameterized
unit-disk chords `diskChord`, open wedges `diskWedge`, recursive disjointized regions
`diskRecRegion`, and chord-complement regions `diskRegion` constructed in `DiskChords`:
zero-coordinate vanishing on simplex faces, exact chord zero-locus characterization inside the
open unit disk, covering of `Metric.ball 0 1` by the chord union and `diskRegion` pieces, pairwise
disjointness, compactness and closedness of chord incidence sets, joint openness of `diskRegion`
and KKM containment covers, and chord-line intersection for nonempty convex subsets of the open
unit disk not contained in any single `diskRegion`, all proved under standard Lean axioms.

## Main declarations

- **Zero-coordinate vanishing**:
  `Papers.arxiv_2303_16240.not_chordHalfSign_lt_and_pos`,
  `Papers.arxiv_2303_16240.diskWedge_eq_empty_of_weights_eq_zero`,
  `Papers.arxiv_2303_16240.diskRecRegion_eq_empty_of_weights_eq_zero`,
  `Papers.arxiv_2303_16240.diskRegion_eq_empty_of_weights_eq_zero`.
- **Chord zero-locus characterization in the open unit disk**:
  `Papers.arxiv_2303_16240.chordHalfSign_eq_zero_of_mem_segment`,
  `Papers.arxiv_2303_16240.mem_segment_of_chordHalfSign_eq_zero`,
  `Papers.arxiv_2303_16240.chordHalfSign_eq_zero_iff_mem_segment`,
  `Papers.arxiv_2303_16240.mem_diskChord_of_chordHalfSign_eq_zero`,
  `Papers.arxiv_2303_16240.chordHalfSign_simplexCumSum_eq_zero_iff_mem_diskChord`.
- **Covering, pairwise disjointness, openness, and line intersection**:
  `Papers.arxiv_2303_16240.diskChordUnion_union_iUnion_diskWedge`,
  `Papers.arxiv_2303_16240.diskChordUnion_union_iUnion_diskRegion`,
  `Papers.arxiv_2303_16240.pairwise_disjoint_diskRecRegion`,
  `Papers.arxiv_2303_16240.pairwise_disjoint_diskRegion`,
  `Papers.arxiv_2303_16240.isOpen_diskWedge`,
  `Papers.arxiv_2303_16240.isCompact_prod_diskChord`,
  `Papers.arxiv_2303_16240.isCompact_prod_diskChordUnion`,
  `Papers.arxiv_2303_16240.isClosed_prod_diskChordUnion`,
  `Papers.arxiv_2303_16240.isOpen_prod_diskRegion`,
  `Papers.arxiv_2303_16240.isOpen_diskRegion`,
  `Papers.arxiv_2303_16240.isOpen_setOf_subset_diskRegion`,
  `Papers.arxiv_2303_16240.isOpen_setOf_exists_subset_diskRegion`,
  `Papers.arxiv_2303_16240.nonempty_inter_diskChordUnion_of_not_subset_diskRegion`,
  `Papers.arxiv_2303_16240.exists_nonempty_inter_diskChordLine_of_not_subset_diskRegion`.

## Source correspondence

Anchored to `main.tex` (`arXiv:2303.16240`, Section 2,
lines 287–351):

- `\label{main2}` (geometric properties for $m = \lfloor p / 2 \rfloor + 1$):
  `diskRegion_eq_empty_of_weights_eq_zero`, `diskChordUnion_union_iUnion_diskRegion`,
  `pairwise_disjoint_diskRegion`, `isOpen_diskRegion`, `isOpen_setOf_subset_diskRegion`,
  `isOpen_setOf_exists_subset_diskRegion`,
  `exists_nonempty_inter_diskChordLine_of_not_subset_diskRegion`.
- `\label{main3}` (geometric properties for $m = k$):
  same unified `m`-parameterized theorems specialized to `m = k`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2303_16240

private lemma chordHalfSign_add_right (a γ : ℝ) (z : EuclideanSpace ℝ (Fin 2)) :
    chordHalfSign a (a + γ) z =
      (1 - inner ℝ (unitCircleMap a) z) * Real.cos (Real.pi * γ) -
        (-Real.sin (2 * Real.pi * a) * z.ofLp 0 + Real.cos (2 * Real.pi * a) * z.ofLp 1) *
          Real.sin (Real.pi * γ) := by
  rw [chordHalfSign_def, PiLp.inner_apply, Fin.sum_univ_two, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, chordNormal_ofLp_zero, chordNormal_ofLp_one,
    unitCircleMap_ofLp_zero, unitCircleMap_ofLp_one]
  rw [show Real.pi * (a + (a + γ)) = 2 * Real.pi * a + Real.pi * γ by ring,
    show Real.pi * (a + γ - a) = Real.pi * γ by ring, Real.cos_add, Real.sin_add]
  ring

private lemma one_sub_inner_unitCircleMap_pos (a : ℝ) {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ Metric.ball 0 1) :
    0 < 1 - inner ℝ (unitCircleMap a) z := by
  have hz_lt : ‖z‖ < 1 := by simpa using hz
  have hcs : inner ℝ (unitCircleMap a) z ≤ ‖unitCircleMap a‖ * ‖z‖ :=
    real_inner_le_norm (unitCircleMap a) z
  rw [norm_unitCircleMap, one_mul] at hcs
  linarith

/-- For ordered parameters $a \le c \le d \le a + 1$ sharing the first endpoint $a$, no point
`z` of the open unit disk can satisfy both `chordHalfSign a c z < 0` and
`0 < chordHalfSign a d z`. -/
theorem not_chordHalfSign_lt_and_pos {a c d : ℝ} (hac : a ≤ c) (hcd : c ≤ d) (hda : d ≤ a + 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    ¬ (chordHalfSign a c z < 0 ∧ 0 < chordHalfSign a d z) := by
  rintro ⟨hc_lt, hd_gt⟩
  set γ₁ : ℝ := c - a
  set γ₂ : ℝ := d - a
  have hc_eq : c = a + γ₁ := by ring
  have hd_eq : d = a + γ₂ := by ring
  set A : ℝ := 1 - inner ℝ (unitCircleMap a) z
  set B : ℝ := -Real.sin (2 * Real.pi * a) * z.ofLp 0 + Real.cos (2 * Real.pi * a) * z.ofLp 1
  have hA : 0 < A := one_sub_inner_unitCircleMap_pos a hz
  rw [hc_eq, chordHalfSign_add_right] at hc_lt
  rw [hd_eq, chordHalfSign_add_right] at hd_gt
  change A * Real.cos (Real.pi * γ₁) - B * Real.sin (Real.pi * γ₁) < 0 at hc_lt
  change 0 < A * Real.cos (Real.pi * γ₂) - B * Real.sin (Real.pi * γ₂) at hd_gt
  have hγ₁_nonneg : 0 ≤ γ₁ := sub_nonneg.mpr hac
  have hγ₁₂ : γ₁ ≤ γ₂ := sub_le_sub_right hcd a
  have hγ₂_le : γ₂ ≤ 1 := by linarith
  have hγ₁_pos : 0 < γ₁ := by
    rcases hγ₁_nonneg.eq_or_lt with h0 | hpos
    · rw [← h0] at hc_lt
      simp only [mul_zero, Real.cos_zero, Real.sin_zero, mul_one, sub_zero] at hc_lt
      linarith
    · exact hpos
  have hγ₂_lt : γ₂ < 1 := by
    rcases hγ₂_le.lt_or_eq with hlt | h1
    · exact hlt
    · rw [h1] at hd_gt
      simp only [mul_one, Real.cos_pi, Real.sin_pi, mul_zero, sub_zero] at hd_gt
      linarith
  have hpi : 0 < Real.pi := Real.pi_pos
  have hs₁ : 0 < Real.sin (Real.pi * γ₁) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi hγ₁_pos) (by nlinarith)
  have hs₂ : 0 < Real.sin (Real.pi * γ₂) :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos hpi (by linarith)) (by nlinarith)
  have hcomb :
      Real.sin (Real.pi * γ₂) * (A * Real.cos (Real.pi * γ₁) - B * Real.sin (Real.pi * γ₁)) -
          Real.sin (Real.pi * γ₁) * (A * Real.cos (Real.pi * γ₂) - B * Real.sin (Real.pi * γ₂)) =
        A * Real.sin (Real.pi * (γ₂ - γ₁)) := by
    rw [show Real.pi * (γ₂ - γ₁) = Real.pi * γ₂ - Real.pi * γ₁ by ring, Real.sin_sub]
    ring
  have hs_diff : 0 ≤ Real.sin (Real.pi * (γ₂ - γ₁)) :=
    Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg hpi.le (by linarith)) (by nlinarith)
  have hnonneg : 0 ≤ A * Real.sin (Real.pi * (γ₂ - γ₁)) := mul_nonneg hA.le hs_diff
  nlinarith

/-- If the `i`-th simplex coordinate `x.weights i` vanishes, then `diskWedge m hm x i` is
empty. -/
theorem diskWedge_eq_empty_of_weights_eq_zero (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m))
    (hxi : x.weights i = 0) :
    diskWedge m hm x i = ∅ := by
  refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
  obtain ⟨hz_ball, hlt, hgt⟩ := mem_diskWedge.mp hz
  have hs : simplexCumSum m hm x (i.1 + 1) = simplexCumSum m hm x i.1 := by
    rw [simplexCumSum_succ_fin, hxi, add_zero]
  rw [hs] at hgt
  have hac : simplexCumSum m hm x i.1 ≤ simplexCumSum m hm x (i.1 + m) :=
    simplexCumSum_le_add_m m hm x i.1
  have hcd : simplexCumSum m hm x (i.1 + m) ≤ simplexCumSum m hm x (i.1 + 1 + m) :=
    monotone_simplexCumSum m hm x (by omega)
  have hda : simplexCumSum m hm x (i.1 + 1 + m) ≤ simplexCumSum m hm x i.1 + 1 := by
    rw [← hs]
    exact simplexCumSum_add_m_le m hm x (i.1 + 1)
  exact not_chordHalfSign_lt_and_pos hac hcd hda hz_ball ⟨hlt, hgt⟩

/-- If `x.weights i = 0`, then `diskRecRegion m hm x i` is empty. -/
theorem diskRecRegion_eq_empty_of_weights_eq_zero (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m))
    (hxi : x.weights i = 0) :
    diskRecRegion m hm x i = ∅ :=
  Set.eq_empty_of_subset (diskRecRegion_subset_diskWedge m hm x i)
    (diskWedge_eq_empty_of_weights_eq_zero m hm x i hxi)

/-- If the `i`-th simplex coordinate `x.weights i` vanishes, then `diskRegion m hm x i` is
empty. -/
theorem diskRegion_eq_empty_of_weights_eq_zero (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m))
    (hxi : x.weights i = 0) :
    diskRegion m hm x i = ∅ :=
  Set.eq_empty_of_subset (diskRegion_subset_diskRecRegion m hm x i)
    (diskRecRegion_eq_empty_of_weights_eq_zero m hm x i hxi)

/-- Every point on the segment between `unitCircleMap α` and `unitCircleMap β` lies in the zero
locus of `chordHalfSign α β`. -/
theorem chordHalfSign_eq_zero_of_mem_segment {α β : ℝ} {z : EuclideanSpace ℝ (Fin 2)}
    (hz : z ∈ segment ℝ (unitCircleMap α) (unitCircleMap β)) :
    chordHalfSign α β z = 0 := by
  obtain ⟨a, b, -, -, hab, rfl⟩ := hz
  have h0 : Real.cos (Real.pi * (β - α)) = inner ℝ (chordNormal α β) (unitCircleMap α) := by
    have h := chordHalfSign_unitCircleMap_left α β
    rw [chordHalfSign_def] at h
    exact sub_eq_zero.mp h
  have h1 : Real.cos (Real.pi * (β - α)) = inner ℝ (chordNormal α β) (unitCircleMap β) := by
    have h := chordHalfSign_unitCircleMap_right α β
    rw [chordHalfSign_def] at h
    exact sub_eq_zero.mp h
  rw [chordHalfSign_def, inner_add_right, inner_smul_right, inner_smul_right, ← h0, ← h1,
    ← add_mul, hab, one_mul, sub_self]

/-- For $\alpha \le \beta \le \alpha + 1$ and $z \in B(0, 1)$, if `chordHalfSign α β z = 0`, then
$0 < \beta - \alpha < 1$ and `z` lies on the Euclidean segment between `unitCircleMap α` and
`unitCircleMap β`. -/
theorem mem_segment_of_chordHalfSign_eq_zero {α β : ℝ} (hαβ : α ≤ β) (hβα : β ≤ α + 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.ball 0 1)
    (hzero : chordHalfSign α β z = 0) :
    (0 < β - α ∧ β - α < 1) ∧ z ∈ segment ℝ (unitCircleMap α) (unitCircleMap β) := by
  set φ : ℝ := Real.pi * (β - α)
  set ψ : ℝ := Real.pi * (α + β)
  set z₀ : ℝ := z.ofLp 0
  set z₁ : ℝ := z.ofLp 1
  set p₁ : ℝ := Real.cos ψ * z₀ + Real.sin ψ * z₁
  set p₂ : ℝ := -Real.sin ψ * z₀ + Real.cos ψ * z₁
  have hp₁ : p₁ = Real.cos φ := by
    rw [chordHalfSign_def, PiLp.inner_apply, Fin.sum_univ_two] at hzero
    simp only [RCLike.inner_apply, conj_trivial, chordNormal_ofLp_zero,
      chordNormal_ofLp_one] at hzero
    dsimp [p₁, φ, ψ, z₀, z₁] at hzero ⊢
    linarith
  have hz_lt : ‖z‖ < 1 := by simpa using hz
  have hnorm_sq : z₀ ^ 2 + z₁ ^ 2 < 1 := by
    have hsq : ‖z‖ ^ 2 < 1 ^ 2 := by nlinarith [norm_nonneg z]
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two] at hsq
    simpa [Real.norm_eq_abs, sq_abs, z₀, z₁] using hsq
  have hp_sq : p₁ ^ 2 + p₂ ^ 2 = z₀ ^ 2 + z₁ ^ 2 := by
    calc
      p₁ ^ 2 + p₂ ^ 2 = (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * (z₀ ^ 2 + z₁ ^ 2) := by
        dsimp [p₁, p₂]; ring
      _ = z₀ ^ 2 + z₁ ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  have hp₂_sq : p₂ ^ 2 < Real.sin φ ^ 2 := by
    have hcsφ := Real.cos_sq_add_sin_sq φ
    rw [hp₁] at hp_sq
    linarith
  have hsin_ne : Real.sin φ ≠ 0 := by
    intro hs0
    rw [hs0] at hp₂_sq
    nlinarith [sq_nonneg p₂]
  have hdiff_pos : 0 < β - α := by
    have hnn : 0 ≤ β - α := sub_nonneg.mpr hαβ
    rcases hnn.eq_or_lt with heq | hlt
    · exfalso
      apply hsin_ne
      dsimp [φ]
      rw [← heq, mul_zero, Real.sin_zero]
    · exact hlt
  have hdiff_lt : β - α < 1 := by
    have hle : β - α ≤ 1 := by linarith
    rcases hle.lt_or_eq with hlt | heq
    · exact hlt
    · exfalso
      apply hsin_ne
      dsimp [φ]
      rw [heq, mul_one, Real.sin_pi]
  have hsin_pos : 0 < Real.sin φ :=
    Real.sin_pos_of_pos_of_lt_pi (mul_pos Real.pi_pos hdiff_pos)
      (by nlinarith [Real.pi_pos])
  have habs : |p₂| < Real.sin φ := by
    rw [← abs_of_pos hsin_pos]
    exact sq_lt_sq.mp hp₂_sq
  obtain ⟨hp₂_gt, hp₂_lt⟩ := abs_lt.mp habs
  refine ⟨⟨hdiff_pos, hdiff_lt⟩, ?_⟩
  refine ⟨(Real.sin φ - p₂) / (2 * Real.sin φ), (Real.sin φ + p₂) / (2 * Real.sin φ),
    div_nonneg (by linarith) (by linarith), div_nonneg (by linarith) (by linarith),
    by field_simp; ring, ?_⟩
  ext k
  fin_cases k
  · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitCircleMap_ofLp_zero]
    change ((Real.sin φ - p₂) / (2 * Real.sin φ)) * Real.cos (2 * Real.pi * α) +
        ((Real.sin φ + p₂) / (2 * Real.sin φ)) * Real.cos (2 * Real.pi * β) = z₀
    rw [show 2 * Real.pi * α = ψ - φ by dsimp [ψ, φ]; ring,
      show 2 * Real.pi * β = ψ + φ by dsimp [ψ, φ]; ring,
      Real.cos_sub, Real.cos_add, ← hp₁]
    have hz₀_id : z₀ = (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * z₀ := by
      rw [Real.cos_sq_add_sin_sq, one_mul]
    conv_rhs => rw [hz₀_id]
    dsimp [p₁, p₂]
    field_simp
    ring
  · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      unitCircleMap_ofLp_one]
    change ((Real.sin φ - p₂) / (2 * Real.sin φ)) * Real.sin (2 * Real.pi * α) +
        ((Real.sin φ + p₂) / (2 * Real.sin φ)) * Real.sin (2 * Real.pi * β) = z₁
    rw [show 2 * Real.pi * α = ψ - φ by dsimp [ψ, φ]; ring,
      show 2 * Real.pi * β = ψ + φ by dsimp [ψ, φ]; ring,
      Real.sin_sub, Real.sin_add, ← hp₁]
    have hz₁_id : z₁ = (Real.cos ψ ^ 2 + Real.sin ψ ^ 2) * z₁ := by
      rw [Real.cos_sq_add_sin_sq, one_mul]
    conv_rhs => rw [hz₁_id]
    dsimp [p₁, p₂]
    field_simp
    ring

/-- Inside the open unit disk `Metric.ball 0 1`, for $\alpha \le \beta \le \alpha + 1$,
`chordHalfSign α β z = 0` holds if and only if `z` lies on the segment between `unitCircleMap α`
and `unitCircleMap β`. -/
theorem chordHalfSign_eq_zero_iff_mem_segment {α β : ℝ} (hαβ : α ≤ β) (hβα : β ≤ α + 1)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    chordHalfSign α β z = 0 ↔ z ∈ segment ℝ (unitCircleMap α) (unitCircleMap β) :=
  ⟨fun h ↦ (mem_segment_of_chordHalfSign_eq_zero hαβ hβα hz h).2,
    chordHalfSign_eq_zero_of_mem_segment⟩

/-- If `z ∈ Metric.ball 0 1` satisfies
`chordHalfSign (simplexCumSum m hm x i) (simplexCumSum m hm x (i + m)) z = 0`, then `z` belongs
to `diskChord m hm x i` and the parameter gap lies strictly in `(0, 1)`. -/
theorem mem_diskChord_of_chordHalfSign_eq_zero (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.ball 0 1)
    (hzero : chordHalfSign (simplexCumSum m hm x i) (simplexCumSum m hm x (i + m)) z = 0) :
    (0 < simplexCumSum m hm x (i + m) - simplexCumSum m hm x i ∧
      simplexCumSum m hm x (i + m) - simplexCumSum m hm x i < 1) ∧
    z ∈ diskChord m hm x i := by
  rw [diskChord_def]
  exact mem_segment_of_chordHalfSign_eq_zero (simplexCumSum_le_add_m m hm x i)
    (simplexCumSum_add_m_le m hm x i) hz hzero

/-- Equivalence between vanishing of the `i`-th half-plane functional and membership in
`diskChord m hm x i` for points of the open unit disk. -/
theorem chordHalfSign_simplexCumSum_eq_zero_iff_mem_diskChord (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : ℕ)
    {z : EuclideanSpace ℝ (Fin 2)} (hz : z ∈ Metric.ball 0 1) :
    chordHalfSign (simplexCumSum m hm x i) (simplexCumSum m hm x (i + m)) z = 0 ↔
      z ∈ diskChord m hm x i := by
  rw [diskChord_def]
  exact chordHalfSign_eq_zero_iff_mem_segment (simplexCumSum_le_add_m m hm x i)
    (simplexCumSum_add_m_le m hm x i) hz

private lemma exists_sign_change {f : ℕ → ℝ} (a : ℕ) :
    ∀ n : ℕ, f a < 0 → 0 ≤ f (a + n) → ∃ k < n, f (a + k) < 0 ∧ 0 ≤ f (a + k + 1)
  | 0, ha, h0 => absurd h0 (not_le.mpr (by simpa using ha))
  | n + 1, ha, hn1 => by
    rcases le_or_gt 0 (f (a + n)) with hn | hn
    · obtain ⟨k, hk, hk1, hk2⟩ := exists_sign_change a n ha hn
      exact ⟨k, Nat.lt_succ_of_lt hk, hk1, hk2⟩
    · exact ⟨n, Nat.lt_succ_self n, hn, by simpa [Nat.add_assoc] using hn1⟩

/-- The chord union inside the open unit disk together with all wedges `diskWedge m hm x i`
equals the open unit disk `Metric.ball 0 1`. -/
theorem diskChordUnion_union_iUnion_diskWedge (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    (diskChordUnion m hm x ∩ Metric.ball 0 1) ∪ ⋃ i : Fin (2 * m), diskWedge m hm x i =
      Metric.ball 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.union_subset Set.inter_subset_right ?_
    exact Set.iUnion_subset fun i ↦ diskWedge_subset_ball m hm x i
  · intro z hz
    by_cases hzc : z ∈ diskChordUnion m hm x
    · exact Or.inl ⟨hzc, hz⟩
    · right
      let b : ℕ → ℝ := fun k ↦
        chordHalfSign (simplexCumSum m hm x k) (simplexCumSum m hm x (k + m)) z
      have hb_ne : ∀ k : ℕ, b k ≠ 0 := fun k hk ↦
        hzc (subset_diskChordUnion m hm x k
          (mem_diskChord_of_chordHalfSign_eq_zero m hm x k hz hk).2)
      have hb_shift : ∀ k : ℕ, b (k + m) = -b k := fun k ↦ by
        dsimp [b]
        rw [show k + m + m = k + 2 * m by omega, simplexCumSum_add_two_mul,
          chordHalfSign_add_one_right]
      rcases lt_trichotomy (b 0) 0 with hb0_neg | hb0_zero | hb0_pos
      · have hbm_pos : 0 ≤ b (0 + m) := by
          have hshift0 := hb_shift 0
          linarith
        obtain ⟨k, hk, hk_neg, hk1_nonneg⟩ := exists_sign_change 0 m hb0_neg hbm_pos
        have hk1_pos : 0 < b (k + 1) :=
          lt_of_le_of_ne (by simpa using hk1_nonneg) (Ne.symm (hb_ne (k + 1)))
        exact Set.mem_iUnion.mpr
          ⟨⟨k, by omega⟩,
            mem_diskWedge.mpr ⟨hz, by simpa [b] using hk_neg, by simpa [b] using hk1_pos⟩⟩
      · exact absurd hb0_zero (hb_ne 0)
      · have hbm_neg : b m < 0 := by
          have hshift0 := hb_shift 0
          simp only [Nat.zero_add] at hshift0
          linarith
        have hb2m_pos : 0 ≤ b (m + m) := by
          have hshiftm := hb_shift m
          linarith
        obtain ⟨k, hk, hk_neg, hk1_nonneg⟩ := exists_sign_change m m hbm_neg hb2m_pos
        have hk1_pos : 0 < b (m + k + 1) :=
          lt_of_le_of_ne hk1_nonneg (Ne.symm (hb_ne (m + k + 1)))
        exact Set.mem_iUnion.mpr
          ⟨⟨m + k, by omega⟩, mem_diskWedge.mpr ⟨hz, hk_neg, hk1_pos⟩⟩

/-- The open unit disk `Metric.ball 0 1` is covered by `diskChordUnion m hm x ∩ Metric.ball 0 1`
together with the open regions `diskRegion m hm x i`. -/
theorem diskChordUnion_union_iUnion_diskRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    (diskChordUnion m hm x ∩ Metric.ball 0 1) ∪ ⋃ i : Fin (2 * m), diskRegion m hm x i =
      Metric.ball 0 1 := by
  refine Set.Subset.antisymm ?_ ?_
  · refine Set.union_subset Set.inter_subset_right ?_
    exact Set.iUnion_subset fun i ↦ diskRegion_subset_ball m hm x i
  · intro z hz
    by_cases hzc : z ∈ diskChordUnion m hm x
    · exact Or.inl ⟨hzc, hz⟩
    · have hcov : z ∈ (diskChordUnion m hm x ∩ Metric.ball 0 1) ∪
          ⋃ i : Fin (2 * m), diskWedge m hm x i := by
        rw [diskChordUnion_union_iUnion_diskWedge]
        exact hz
      rcases hcov with ⟨hzc', -⟩ | hzw
      · exact absurd hzc' hzc
      · rw [← iUnion_diskRecRegion_eq] at hzw
        obtain ⟨i, hzi⟩ := Set.mem_iUnion.mp hzw
        exact Or.inr (Set.mem_iUnion.mpr ⟨i, mem_diskRegion.mpr ⟨hzi, hzc⟩⟩)

/-- The recursive regions `diskRecRegion m hm x i` are pairwise disjoint across
`i : Fin (2 * m)`. -/
theorem pairwise_disjoint_diskRecRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    Pairwise (Function.onFun Disjoint (diskRecRegion m hm x)) := by
  intro i j hij
  refine Set.disjoint_left.mpr fun z hzi hzj ↦ ?_
  rcases lt_trichotomy i j with hlt | rfl | hgt
  · exact (mem_diskRecRegion.mp hzj).2 i hlt (mem_diskRecRegion.mp hzi).1
  · exact hij rfl
  · exact (mem_diskRecRegion.mp hzi).2 j hgt (mem_diskRecRegion.mp hzj).1

/-- The open chord-complement regions `diskRegion m hm x i` are pairwise disjoint across
`i : Fin (2 * m)`. -/
theorem pairwise_disjoint_diskRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) :
    Pairwise (Function.onFun Disjoint (diskRegion m hm x)) := by
  intro i j hij
  exact (pairwise_disjoint_diskRecRegion m hm x hij).mono
    (diskRegion_subset_diskRecRegion m hm x i)
    (diskRegion_subset_diskRecRegion m hm x j)

/-- Every wedge `diskWedge m hm x i` is an open subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_diskWedge (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    IsOpen (diskWedge m hm x i) := by
  rw [diskWedge_def]
  have hc1 : Continuous (chordHalfSign (simplexCumSum m hm x i.1)
      (simplexCumSum m hm x (i.1 + m))) :=
    continuous_chordHalfSign_comp continuous_const continuous_const continuous_id
  have hc2 : Continuous (chordHalfSign (simplexCumSum m hm x (i.1 + 1))
      (simplexCumSum m hm x (i.1 + 1 + m))) :=
    continuous_chordHalfSign_comp continuous_const continuous_const continuous_id
  exact Metric.isOpen_ball.inter ((isOpen_lt hc1 continuous_const).inter
    (isOpen_lt continuous_const hc2))

/-- For each `r : ℕ`, the incidence set `{(x, z) | z ∈ diskChord m hm x r}` is compact. -/
theorem isCompact_prod_diskChord (m : ℕ) (hm : 1 ≤ m) (r : ℕ) :
    IsCompact { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ diskChord m hm p.1 r } := by
  let φ : Convexity.StdSimplex ℝ (Fin (2 * m)) × ℝ →
      Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) :=
    fun q ↦ (q.1,
      (1 - q.2) • unitCircleMap (simplexCumSum m hm q.1 r) +
        q.2 • unitCircleMap (simplexCumSum m hm q.1 (r + m)))
  have hcont : Continuous φ := by
    refine continuous_fst.prodMk ?_
    refine Continuous.add ?_ ?_
    · exact (continuous_const.sub continuous_snd).smul
        (continuous_unitCircleMap.comp ((continuous_simplexCumSum m hm r).comp continuous_fst))
    · exact continuous_snd.smul
        (continuous_unitCircleMap.comp
          ((continuous_simplexCumSum m hm (r + m)).comp continuous_fst))
  have hK : IsCompact
      ((Set.univ : Set (Convexity.StdSimplex ℝ (Fin (2 * m)))) ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_univ.prod isCompact_Icc
  have heq : { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ diskChord m hm p.1 r } =
      φ '' ((Set.univ : Set (Convexity.StdSimplex ℝ (Fin (2 * m)))) ×ˢ Set.Icc (0 : ℝ) 1) := by
    ext ⟨x, z⟩
    simp only [Set.mem_ofPred_eq, Set.mem_image, Set.mem_prod, Set.mem_univ, Set.mem_Icc,
      true_and, Prod.exists, Prod.mk.injEq, φ, diskChord_def]
    constructor
    · rintro ⟨a, b, ha, hb, hab, rfl⟩
      have hb1 : b ≤ 1 := by linarith
      refine ⟨x, b, ⟨hb, hb1⟩, rfl, ?_⟩
      rw [show 1 - b = a by linarith]
    · rintro ⟨x', t, ⟨ht0, ht1⟩, rfl, rfl⟩
      exact ⟨1 - t, t, sub_nonneg.mpr ht1, ht0, sub_add_cancel 1 t, rfl⟩
  rw [heq]
  exact hK.image hcont

/-- The chord-union incidence set `{(x, z) | z ∈ diskChordUnion m hm x}` is compact. -/
theorem isCompact_prod_diskChordUnion (m : ℕ) (hm : 1 ≤ m) :
    IsCompact { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ diskChordUnion m hm p.1 } := by
  have heq : { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ diskChordUnion m hm p.1 } =
      ⋃ r ∈ Finset.range m,
        { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
          p.2 ∈ diskChord m hm p.1 r } := by
    ext ⟨x, z⟩
    simp [diskChordUnion_def]
  rw [heq]
  exact (Finset.range m).isCompact_biUnion fun r _ ↦ isCompact_prod_diskChord m hm r

/-- The chord-union incidence set `{(x, z) | z ∈ diskChordUnion m hm x}` is closed in the product
space. -/
theorem isClosed_prod_diskChordUnion (m : ℕ) (hm : 1 ≤ m) :
    IsClosed { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ diskChordUnion m hm p.1 } := by
  have : T2Space (Convexity.StdSimplex ℝ (Fin (2 * m))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (2 * m))).t2Space
  exact (isCompact_prod_diskChordUnion m hm).isClosed

/-- For each `i : Fin (2 * m)`, the incidence set `{(x, z) | z ∈ diskRegion m hm x i}` is open in
`Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_prod_diskRegion (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m)) :
    IsOpen { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ diskRegion m hm p.1 i } := by
  let B : ℕ → Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun k p ↦ chordHalfSign (simplexCumSum m hm p.1 k) (simplexCumSum m hm p.1 (k + m)) p.2
  have hB : ∀ k : ℕ, Continuous (B k) := fun k ↦
    continuous_chordHalfSign_comp ((continuous_simplexCumSum m hm k).comp continuous_fst)
      ((continuous_simplexCumSum m hm (k + m)).comp continuous_fst) continuous_snd
  let U : Set (Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2)) :=
    (Prod.snd ⁻¹' Metric.ball (0 : EuclideanSpace ℝ (Fin 2)) 1) ∩
      { p | p.2 ∈ diskChordUnion m hm p.1 }ᶜ ∩
      ({ p | B i.1 p < 0 } ∩ { p | 0 < B (i.1 + 1) p }) ∩
      ⋂ j ∈ Finset.univ.filter (· < i), ({ p | 0 < B j.1 p } ∪ { p | B (j.1 + 1) p < 0 })
  have hU_open : IsOpen U := by
    refine (((Metric.isOpen_ball.preimage continuous_snd).inter
      (isClosed_prod_diskChordUnion m hm).isOpen_compl).inter
      ((isOpen_lt (hB i.1) continuous_const).inter
        (isOpen_lt continuous_const (hB (i.1 + 1))))).inter ?_
    exact isOpen_biInter_finset fun j _ ↦
      (isOpen_lt continuous_const (hB j.1)).union (isOpen_lt (hB (j.1 + 1)) continuous_const)
  have heq : { p : Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2) |
      p.2 ∈ diskRegion m hm p.1 i } = U := by
    ext ⟨x, z⟩
    simp only [U, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_preimage, Set.mem_compl_iff,
      Set.mem_iInter, Finset.mem_filter, Finset.mem_univ, true_and, Set.mem_union,
      mem_diskRegion, mem_diskRecRegion, mem_diskWedge, B]
    constructor
    · rintro ⟨⟨⟨hz_ball, hbi_lt, hbi1_gt⟩, hj_not⟩, hzc⟩
      refine ⟨⟨⟨hz_ball, hzc⟩, hbi_lt, hbi1_gt⟩, fun j hji ↦ ?_⟩
      have hj := hj_not j hji
      have hbj_ne :
          chordHalfSign (simplexCumSum m hm x j.1) (simplexCumSum m hm x (j.1 + m)) z ≠ 0 :=
        fun h0 ↦ hzc (subset_diskChordUnion m hm x j.1
          (mem_diskChord_of_chordHalfSign_eq_zero m hm x j.1 hz_ball h0).2)
      have hbj1_ne :
          chordHalfSign (simplexCumSum m hm x (j.1 + 1))
            (simplexCumSum m hm x (j.1 + 1 + m)) z ≠ 0 :=
        fun h0 ↦ hzc (subset_diskChordUnion m hm x (j.1 + 1)
          (mem_diskChord_of_chordHalfSign_eq_zero m hm x (j.1 + 1) hz_ball h0).2)
      by_cases h1 :
          chordHalfSign (simplexCumSum m hm x j.1) (simplexCumSum m hm x (j.1 + m)) z < 0
      · right
        have hle : chordHalfSign (simplexCumSum m hm x (j.1 + 1))
            (simplexCumSum m hm x (j.1 + 1 + m)) z ≤ 0 :=
          not_lt.mp fun h2 ↦ hj ⟨hz_ball, h1, h2⟩
        exact lt_of_le_of_ne hle hbj1_ne
      · left
        exact lt_of_le_of_ne (not_lt.mp h1) (Ne.symm hbj_ne)
    · rintro ⟨⟨⟨hz_ball, hzc⟩, hbi_lt, hbi1_gt⟩, hj_or⟩
      refine ⟨⟨⟨hz_ball, hbi_lt, hbi1_gt⟩, fun j hji ⟨_, h1, h2⟩ ↦ ?_⟩, hzc⟩
      rcases hj_or j hji with hpos | hneg
      · linarith
      · linarith
  rw [heq]
  exact hU_open

/-- For every simplex point `x` and index `i : Fin (2 * m)`, `diskRegion m hm x i` is an open
subset of `EuclideanSpace ℝ (Fin 2)`. -/
theorem isOpen_diskRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m))) (i : Fin (2 * m)) :
    IsOpen (diskRegion m hm x i) :=
  (isOpen_prod_diskRegion m hm i).preimage (Continuous.prodMk_right x)

/-- For any compact set `S : Set (EuclideanSpace ℝ (Fin 2))`, the set
`{x | S ⊆ diskRegion m hm x i}` is open in `Convexity.StdSimplex ℝ (Fin (2 * m))`. -/
theorem isOpen_setOf_subset_diskRegion (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m))
    {S : Set (EuclideanSpace ℝ (Fin 2))} (hS : IsCompact S) :
    IsOpen { x : Convexity.StdSimplex ℝ (Fin (2 * m)) | S ⊆ diskRegion m hm x i } := by
  have : T2Space (Convexity.StdSimplex ℝ (Fin (2 * m))) :=
    (Convexity.StdSimplex.isEmbedding_toFun_comp_weights ℝ (Fin (2 * m))).t2Space
  let W : Set (Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2)) :=
    { p | p.2 ∈ diskRegion m hm p.1 i }
  let K : Set (Convexity.StdSimplex ℝ (Fin (2 * m)) × EuclideanSpace ℝ (Fin 2)) :=
    ((Set.univ : Set (Convexity.StdSimplex ℝ (Fin (2 * m)))) ×ˢ S) ∩ Wᶜ
  have hK : IsCompact K :=
    (isCompact_univ.prod hS).inter_right (isOpen_prod_diskRegion m hm i).isClosed_compl
  have hclosed : IsClosed (Prod.fst '' K) := (hK.image continuous_fst).isClosed
  have heq : { x : Convexity.StdSimplex ℝ (Fin (2 * m)) | S ⊆ diskRegion m hm x i } =
      (Prod.fst '' K)ᶜ := by
    ext x
    simp only [K, W, Set.mem_ofPred_eq, Set.mem_compl_iff, Set.mem_image, Set.mem_inter_iff,
      Set.mem_prod, Set.mem_univ, true_and, Prod.exists, exists_and_right, exists_eq_right]
    constructor
    · rintro hsub ⟨z, hzS, hzW⟩
      exact hzW (hsub hzS)
    · intro hnot z hzS
      by_contra hzW
      exact hnot ⟨z, hzS, hzW⟩
  rw [heq]
  exact hclosed.isOpen_compl

/-- Openness of KKM cover sets `{x | ∃ S ∈ ℱ, S ⊆ diskRegion m hm x i}` for any finite collection
`ℱ` of compact planar sets. -/
theorem isOpen_setOf_exists_subset_diskRegion (m : ℕ) (hm : 1 ≤ m) (i : Fin (2 * m))
    {ℱ : Finset (Set (EuclideanSpace ℝ (Fin 2)))} (hℱ : ∀ S ∈ ℱ, IsCompact S) :
    IsOpen { x : Convexity.StdSimplex ℝ (Fin (2 * m)) |
      ∃ S ∈ ℱ, S ⊆ diskRegion m hm x i } := by
  have heq : { x : Convexity.StdSimplex ℝ (Fin (2 * m)) |
      ∃ S ∈ ℱ, S ⊆ diskRegion m hm x i } =
      ⋃ S ∈ ℱ, { x : Convexity.StdSimplex ℝ (Fin (2 * m)) | S ⊆ diskRegion m hm x i } := by
    ext x
    simp
  rw [heq]
  exact isOpen_biUnion fun S hS ↦ isOpen_setOf_subset_diskRegion m hm i (hℱ S hS)

/-- Any nonempty preconnected subset `S ⊆ Metric.ball 0 1` not contained in any single
`diskRegion m hm x i` must intersect `diskChordUnion m hm x`. -/
theorem nonempty_inter_diskChordUnion_of_not_subset_diskRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m)))
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_ball : S ⊆ Metric.ball 0 1) (hS_ne : S.Nonempty) (hS_conn : IsPreconnected S)
    (hS_not : ∀ i : Fin (2 * m), ¬ S ⊆ diskRegion m hm x i) :
    (S ∩ diskChordUnion m hm x).Nonempty := by
  by_contra h_empty
  rw [Set.not_nonempty_iff_eq_empty] at h_empty
  have hS_cov : S ⊆ ⋃ i : Fin (2 * m), diskRegion m hm x i := by
    intro z hzS
    have hz_ball : z ∈ (diskChordUnion m hm x ∩ Metric.ball 0 1) ∪
        ⋃ i : Fin (2 * m), diskRegion m hm x i := by
      rw [diskChordUnion_union_iUnion_diskRegion]
      exact hS_ball hzS
    rcases hz_ball with ⟨hzc, -⟩ | hzr
    · exfalso
      have hmem : z ∈ S ∩ diskChordUnion m hm x := ⟨hzS, hzc⟩
      rw [h_empty] at hmem
      exact hmem
    · exact hzr
  obtain ⟨z₀, hz₀S⟩ := hS_ne
  obtain ⟨i₀, hz₀i⟩ := Set.mem_iUnion.mp (hS_cov hz₀S)
  let U : Set (EuclideanSpace ℝ (Fin 2)) := diskRegion m hm x i₀
  let V : Set (EuclideanSpace ℝ (Fin 2)) := ⋃ (j : Fin (2 * m)) (_ : j ≠ i₀), diskRegion m hm x j
  have hU : IsOpen U := isOpen_diskRegion m hm x i₀
  have hV : IsOpen V := isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_diskRegion m hm x j
  have hSUV : S ⊆ U ∪ V := by
    intro z hzS
    obtain ⟨j, hzj⟩ := Set.mem_iUnion.mp (hS_cov hzS)
    rcases eq_or_ne j i₀ with rfl | hj
    · exact Or.inl hzj
    · exact Or.inr (Set.mem_iUnion₂.mpr ⟨j, hj, hzj⟩)
  have hSU : (S ∩ U).Nonempty := ⟨z₀, hz₀S, hz₀i⟩
  have hUV_disj : S ∩ (U ∩ V) = ∅ := by
    refine Set.eq_empty_iff_forall_notMem.mpr fun z ⟨_, hzU, hzV⟩ ↦ ?_
    obtain ⟨j, hj, hzj⟩ := Set.mem_iUnion₂.mp hzV
    exact Set.disjoint_left.mp (pairwise_disjoint_diskRegion m hm x hj) hzj hzU
  have hSV_empty : ¬ (S ∩ V).Nonempty := by
    intro hSV
    obtain ⟨z, hzS, hzUV⟩ := hS_conn U V hU hV hSUV hSU hSV
    have hmem : z ∈ S ∩ (U ∩ V) := ⟨hzS, hzUV⟩
    rw [hUV_disj] at hmem
    exact hmem
  refine hS_not i₀ fun z hzS ↦ ?_
  rcases hSUV hzS with hzU | hzV
  · exact hzU
  · exfalso
    exact hSV_empty ⟨z, hzS, hzV⟩

/-- Any nonempty convex subset `S ⊆ Metric.ball 0 1` not contained in any single
`diskRegion m hm x i` intersects at least one of the `m` affine lines `diskChordLine m hm x r`. -/
theorem exists_nonempty_inter_diskChordLine_of_not_subset_diskRegion (m : ℕ) (hm : 1 ≤ m)
    (x : Convexity.StdSimplex ℝ (Fin (2 * m)))
    {S : Set (EuclideanSpace ℝ (Fin 2))}
    (hS_ball : S ⊆ Metric.ball 0 1) (hS_ne : S.Nonempty) (hS_conv : Convex ℝ S)
    (hS_not : ∀ i : Fin (2 * m), ¬ S ⊆ diskRegion m hm x i) :
    ∃ r : Fin m, (S ∩ (diskChordLine m hm x r : Set (EuclideanSpace ℝ (Fin 2)))).Nonempty := by
  obtain ⟨z, hzS, hzc⟩ := nonempty_inter_diskChordUnion_of_not_subset_diskRegion m hm x
    hS_ball hS_ne hS_conv.isPreconnected hS_not
  obtain ⟨r, hzr⟩ := Set.mem_iUnion.mp (diskChordUnion_subset_iUnion_diskChordLine m hm x hzc)
  exact ⟨r, z, hzS, hzr⟩

end Papers.arxiv_2303_16240
