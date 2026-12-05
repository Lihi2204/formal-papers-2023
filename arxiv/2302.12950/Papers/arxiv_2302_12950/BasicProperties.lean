module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Robert A. Hearn, William Kretschmer, Tomas
   Rokicki, Benjamin Streeter, Eric Vergo, "Two-Disk Compound Symmetry Groups",
   arXiv:2302.12950, https://arxiv.org/abs/2302.12950. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_12950.ComplexModel

/-!
# Basic Structural Properties, Critical Radius, and Characteristic Fractal

Fundamental structural theorems for two-disk compound symmetry groups $GG_{n_1, n_2}(r_1, r_2)$:

* **Degenerate and disjoint-disk regimes**: triviality for nonpositive radii
  (`twoDiskGroup_eq_bot_of_nonpos`), cyclic finiteness for `n₁ ≤ 1` or `n₂ ≤ 1`, commutativity and
  direct-product decomposition `twoDiskGroupMulEquivProd_of_add_lt_two`
  ($GG_{n_1, n_2}(r_1, r_2) \simeq* C_{n_1} \times C_{n_2}$ for $0 < r_1, r_2$ with
  $r_1 + r_2 < 2$, specializing to $GG_5(r) \simeq* C_5 \times C_5$ for $0 < r < 1$).
* **Piecewise non-isometry**: proof `not_isometry_leftOpApply_mul_gen` that the composite generator
  $ab$ is never a global planar isometry for $n_1, n_2 \ge 2$ and $r_1 > 0$.
* **Radius monotonicity and critical radius**: orbit monotonicity `twoDiskOrbit_mono`, critical
  radius `criticalRadius`, finiteness below `criticalRadius`
  (`finite_twoDiskGroup_of_lt_criticalRadius`), and infiniteness above `criticalRadius`
  (`infinite_twoDiskGroup_of_criticalRadius_lt`).
* **Characteristic fractal**: the set `characteristicFractal n₁ n₂` of points with infinite orbit
  at `criticalRadius n₁ n₂`, together with its group-invariance
  `leftOpApply_mem_characteristicFractal_iff`.

## Main declarations

* `Papers.arxiv_2302_12950.diskRotGen_eq_one_of_nonpos`,
  `Papers.arxiv_2302_12950.diskRotGen_eq_one_of_le_one`,
  `Papers.arxiv_2302_12950.twoDiskGroup_eq_bot_of_nonpos`,
  `Papers.arxiv_2302_12950.finite_twoDiskGroup_of_le_one_left`,
  `Papers.arxiv_2302_12950.finite_twoDiskGroup_of_le_one_right`,
  `Papers.arxiv_2302_12950.commute_twoDiskGens_of_add_lt_two`,
  `Papers.arxiv_2302_12950.twoDiskGroupMulEquivProd_of_add_lt_two`,
  `Papers.arxiv_2302_12950.gg5_mulEquiv_zmod5_prod_of_lt_one`.
* `Papers.arxiv_2302_12950.not_isometry_leftOpApply_mul_gen`,
  `Papers.arxiv_2302_12950.twoDiskOrbit_mono`,
  `Papers.arxiv_2302_12950.infinite_twoDiskGroup_of_infinite_orbit_le`.
* `Papers.arxiv_2302_12950.criticalRadius`,
  `Papers.arxiv_2302_12950.finite_twoDiskGroup_of_lt_criticalRadius`,
  `Papers.arxiv_2302_12950.infinite_twoDiskGroup_of_criticalRadius_lt`,
  `Papers.arxiv_2302_12950.characteristicFractal`,
  `Papers.arxiv_2302_12950.leftOpApply_mem_characteristicFractal_iff`.

## Source correspondence

* Section "Definitions and Basic Properties of Two-Disk Systems": `twoDiskGroup_eq_bot_of_nonpos`,
  `finite_twoDiskGroup_of_le_one_left`, `finite_twoDiskGroup_of_le_one_right`,
  `commute_twoDiskGens_of_add_lt_two`, `twoDiskGroupMulEquivProd_of_add_lt_two`,
  `gg5_mulEquiv_zmod5_prod_of_lt_one`, `not_isometry_leftOpApply_mul_gen`.
* Subsection "Infinite Groups": `twoDiskOrbit_mono`, `twoDiskOrbitComplex_mono`,
  `infinite_twoDiskGroup_of_infinite_orbit_le`, `criticalRadius`, `bddBelow_infiniteRadii`,
  `criticalRadius_nonneg`, `finite_twoDiskGroup_of_lt_criticalRadius`,
  `infinite_twoDiskGroup_of_criticalRadius_lt`.
* Section "Critical Transitions and Fractals": `characteristicFractal`,
  `mem_characteristicFractal_iff`, `leftOpApply_mem_characteristicFractal_iff`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanSpace Real

namespace Papers.arxiv_2302_12950

open EuclideanGeometry

section DegenerateAndDisjoint

/-- A disk rotation generator with nonpositive radius `r ≤ 0` acts as `1`. -/
theorem diskRotGen_eq_one_of_nonpos {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {n : ℕ}
    (hr : r ≤ 0) : diskRotGen c r n = 1 := by
  apply ext_leftOpApply
  intro x
  by_cases hx : x ∈ Metric.closedBall c r
  · have hxc : x = c := dist_le_zero.mp ((Metric.mem_closedBall.mp hx).trans hr)
    subst hxc
    simp [hx]
  · simp [hx]

/-- A disk rotation generator with order parameter `n ≤ 1` acts as `1`. -/
theorem diskRotGen_eq_one_of_le_one {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} {n : ℕ}
    (hn : n ≤ 1) : diskRotGen c r n = 1 := by
  interval_cases n
  · rw [diskRotGen_def, Nat.cast_zero, div_zero, planarDiskRotIsom_zero, piecewiseLeftOp_refl]
  · rw [← pow_one (diskRotGen c r 1), diskRotGen_pow_self]

/-- When both radii are nonpositive, `twoDiskGroup n₁ n₂ r₁ r₂` is the trivial subgroup `⊥`. -/
theorem twoDiskGroup_eq_bot_of_nonpos {n₁ n₂ : ℕ} {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0) (hr₂ : r₂ ≤ 0) :
    twoDiskGroup n₁ n₂ r₁ r₂ = ⊥ := by
  rw [twoDiskGroup_def, twoDiskLeftGen_def, twoDiskRightGen_def,
    diskRotGen_eq_one_of_nonpos hr₁, diskRotGen_eq_one_of_nonpos hr₂]
  simp

/-- When both radii are nonpositive, `twoDiskGroup n₁ n₂ r₁ r₂` is finite. -/
theorem finite_twoDiskGroup_of_nonpos {n₁ n₂ : ℕ} {r₁ r₂ : ℝ} (hr₁ : r₁ ≤ 0) (hr₂ : r₂ ≤ 0) :
    Finite (twoDiskGroup n₁ n₂ r₁ r₂) := by
  rw [twoDiskGroup_eq_bot_of_nonpos hr₁ hr₂]
  infer_instance

private lemma finite_zpowers_diskRotGen (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (n : ℕ) :
    Finite (Subgroup.zpowers (diskRotGen c r n)) := by
  rcases eq_or_ne n 0 with rfl | hn
  · rw [diskRotGen_eq_one_of_le_one (Nat.zero_le 1), Subgroup.zpowers_one_eq_bot]
    infer_instance
  · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
    have hn_int : (0 : ℤ) < n := Int.natCast_pos.mpr hn_pos
    let g := diskRotGen c r n
    refine Finite.of_surjective
      (fun i : Fin n ↦ (⟨g ^ (i : ℕ), Subgroup.npow_mem_zpowers g i⟩ : Subgroup.zpowers g)) ?_
    rintro ⟨_, hk⟩
    rcases Subgroup.mem_zpowers_iff.mp hk with ⟨k, rfl⟩
    have hmod_nonneg : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k (ne_of_gt hn_int)
    have hmod_lt : (k % (n : ℤ)).toNat < n := by
      have hlt : k % (n : ℤ) < n := Int.emod_lt_of_pos k hn_int
      omega
    refine ⟨⟨(k % (n : ℤ)).toNat, hmod_lt⟩, Subtype.ext ?_⟩
    dsimp only
    conv_rhs => rw [← Int.mul_ediv_add_emod k n]
    rw [zpow_add, zpow_mul, zpow_natCast, show g ^ n = 1 from diskRotGen_pow_self c r n,
      one_zpow, one_mul, ← Int.toNat_of_nonneg hmod_nonneg, zpow_natCast]
    simp [g, hmod_nonneg]

/-- If `n₁ ≤ 1`, then `twoDiskGroup n₁ n₂ r₁ r₂` is cyclic of order dividing `n₂`, hence finite. -/
theorem finite_twoDiskGroup_of_le_one_left {n₁ : ℕ} (hn₁ : n₁ ≤ 1) (n₂ : ℕ) (r₁ r₂ : ℝ) :
    Finite (twoDiskGroup n₁ n₂ r₁ r₂) := by
  have hle : twoDiskGroup n₁ n₂ r₁ r₂ ≤ Subgroup.zpowers (diskRotGen diskCenterRight r₂ n₂) := by
    rw [twoDiskGroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [twoDiskLeftGen_def, diskRotGen_eq_one_of_le_one hn₁]
      exact one_mem _
    · rw [twoDiskRightGen_def]
      exact Subgroup.mem_zpowers _
  have _ : Finite (Subgroup.zpowers (diskRotGen diskCenterRight r₂ n₂)) :=
    finite_zpowers_diskRotGen diskCenterRight r₂ n₂
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

/-- If `n₂ ≤ 1`, then `twoDiskGroup n₁ n₂ r₁ r₂` is cyclic of order dividing `n₁`, hence finite. -/
theorem finite_twoDiskGroup_of_le_one_right (n₁ : ℕ) {n₂ : ℕ} (hn₂ : n₂ ≤ 1) (r₁ r₂ : ℝ) :
    Finite (twoDiskGroup n₁ n₂ r₁ r₂) := by
  have hle : twoDiskGroup n₁ n₂ r₁ r₂ ≤ Subgroup.zpowers (diskRotGen diskCenterLeft r₁ n₁) := by
    rw [twoDiskGroup_def, Subgroup.closure_le]
    rintro g (rfl | rfl)
    · rw [twoDiskLeftGen_def]
      exact Subgroup.mem_zpowers _
    · rw [twoDiskRightGen_def, diskRotGen_eq_one_of_le_one hn₂]
      exact one_mem _
  have _ : Finite (Subgroup.zpowers (diskRotGen diskCenterLeft r₁ n₁)) :=
    finite_zpowers_diskRotGen diskCenterLeft r₁ n₁
  exact Finite.of_injective (Subgroup.inclusion hle) (Subgroup.inclusion_injective hle)

private lemma disjoint_closedBall_left_right {r₁ r₂ : ℝ} (h : r₁ + r₂ < 2) :
    Disjoint (Metric.closedBall diskCenterLeft r₁) (Metric.closedBall diskCenterRight r₂) := by
  rw [Set.disjoint_left]
  intro x hx₁ hx₂
  have hd := dist_triangle diskCenterLeft x diskCenterRight
  rw [dist_diskCenterLeft_diskCenterRight, dist_comm x diskCenterRight] at hd
  have h1 : dist diskCenterLeft x ≤ r₁ := Metric.mem_closedBall'.mp hx₁
  have h2 : dist diskCenterRight x ≤ r₂ := Metric.mem_closedBall'.mp hx₂
  linarith

/-- When `r₁ + r₂ < 2`, the left and right disks are disjoint, so `twoDiskLeftGen r₁ n₁` and
`twoDiskRightGen r₂ n₂` commute. -/
theorem commute_twoDiskGens_of_add_lt_two {r₁ r₂ : ℝ} (h : r₁ + r₂ < 2) (n₁ n₂ : ℕ) :
    Commute (twoDiskLeftGen r₁ n₁) (twoDiskRightGen r₂ n₂) := by
  have hdisj := disjoint_closedBall_left_right h
  apply ext_leftOpApply
  intro x
  rw [leftOpApply_mul, leftOpApply_mul]
  by_cases hx₁ : x ∈ Metric.closedBall diskCenterLeft r₁
  · have hx₂ : x ∉ Metric.closedBall diskCenterRight r₂ := Set.disjoint_left.mp hdisj hx₁
    have hax_mem : leftOpApply (twoDiskLeftGen r₁ n₁) x ∈ Metric.closedBall diskCenterLeft r₁ := by
      rw [leftOpApply_twoDiskLeftGen_of_mem hx₁]
      simpa [coe_planarDiskRotIsom_apply] using
        (planarDiskRotIsom diskCenterLeft r₁ (-2 * Real.pi / n₁) ⟨x, hx₁⟩).2
    have hax₂ : leftOpApply (twoDiskLeftGen r₁ n₁) x ∉ Metric.closedBall diskCenterRight r₂ :=
      Set.disjoint_left.mp hdisj hax_mem
    rw [leftOpApply_twoDiskRightGen_of_notMem hx₂, leftOpApply_twoDiskRightGen_of_notMem hax₂]
  · by_cases hx₂ : x ∈ Metric.closedBall diskCenterRight r₂
    · have hbx_mem : leftOpApply (twoDiskRightGen r₂ n₂) x ∈
          Metric.closedBall diskCenterRight r₂ := by
        rw [leftOpApply_twoDiskRightGen_of_mem hx₂]
        simpa [coe_planarDiskRotIsom_apply] using
          (planarDiskRotIsom diskCenterRight r₂ (-2 * Real.pi / n₂) ⟨x, hx₂⟩).2
      have hbx₁ : leftOpApply (twoDiskRightGen r₂ n₂) x ∉ Metric.closedBall diskCenterLeft r₁ :=
        Set.disjoint_right.mp hdisj hbx_mem
      rw [leftOpApply_twoDiskLeftGen_of_notMem hx₁, leftOpApply_twoDiskLeftGen_of_notMem hbx₁]
    · simp [hx₁, hx₂]

private lemma diskRotGen_npow_eq_one_iff {c : EuclideanSpace ℝ (Fin 2)} {r : ℝ} (hr : 0 < r)
    {n k : ℕ} (hk : k < n) :
    diskRotGen c r n ^ k = 1 ↔ k = 0 := by
  constructor
  · intro hpow
    by_contra hk0
    have hk_pos : 0 < k := Nat.pos_of_ne_zero hk0
    have hn_pos : 0 < n := Nat.zero_lt_of_lt hk
    let x : EuclideanSpace ℝ (Fin 2) := c + !₂[r / 2, 0]
    have hx_mem : x ∈ Metric.closedBall c r := by
      rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left]
      have hnorm : ‖(!₂[r / 2, 0] : EuclideanSpace ℝ (Fin 2))‖ = r / 2 := by
        rw [← planarComplexEquiv.norm_map, planarComplexEquiv_apply]
        simp [Complex.norm_real, Real.norm_of_nonneg (by linarith : 0 ≤ r)]
      rw [hnorm]
      linarith
    have hact := congrArg (fun g ↦ leftOpApply g x) hpow
    have hpow_z : diskRotGen c r n ^ k = diskRotGen c r n ^ (k : ℤ) := (zpow_natCast _ _).symm
    rw [hpow_z, leftOpApply_diskRotGen_zpow_of_mem (k : ℤ) hx_mem, leftOpApply_one] at hact
    have hrot : planarRot ((k : ℝ) * (-2 * Real.pi / n)) !₂[r / 2, 0] = !₂[r / 2, 0] := by
      have hsub := congrArg (fun v ↦ v - c) hact
      simpa [x] using hsub
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hrot
    simp only [planarRot_apply_zero, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, mul_zero, sub_zero] at h0
    have hcos_eq : Real.cos ((k : ℝ) * (2 * Real.pi / n)) = 1 := by
      have hneg : (k : ℝ) * (-2 * Real.pi / n) = -((k : ℝ) * (2 * Real.pi / n)) := by ring
      rw [hneg, Real.cos_neg] at h0
      have hr2 : r / 2 ≠ 0 := by positivity
      exact mul_left_cancel₀ hr2 (by linarith)
    have hpos_ang : 0 < (k : ℝ) * (2 * Real.pi / n) := by positivity
    have hlt_ang : (k : ℝ) * (2 * Real.pi / n) < 2 * Real.pi := by
      have hk_lt : (k : ℝ) < n := Nat.cast_lt.mpr hk
      have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn_pos
      calc (k : ℝ) * (2 * Real.pi / n) < (n : ℝ) * (2 * Real.pi / n) :=
          mul_lt_mul_of_pos_right hk_lt (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ hn_r.ne'
    have hcos_lt : Real.cos ((k : ℝ) * (2 * Real.pi / n)) < 1 := by
      have hpi : 0 < Real.pi := Real.pi_pos
      rcases le_total ((k : ℝ) * (2 * Real.pi / n)) Real.pi with hle | hge
      · simpa using Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hpos_ang.le, hle⟩ hpos_ang
      · have hmirror : Real.cos ((k : ℝ) * (2 * Real.pi / n)) =
            Real.cos (2 * Real.pi - (k : ℝ) * (2 * Real.pi / n)) := by
          rw [Real.cos_two_pi_sub]
        rw [hmirror]
        simpa using Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩
          ⟨by linarith, by linarith⟩ (by linarith : 0 < 2 * Real.pi - (k : ℝ) * (2 * Real.pi / n))
    linarith
  · rintro rfl
    exact pow_zero _

/-- When the two closed disks are disjoint (`0 < r₁`, `0 < r₂`, `r₁ + r₂ < 2`) and `1 ≤ n₁, 1 ≤ n₂`,
$GG_{n_1, n_2}(r_1, r_2)$ is canonically isomorphic to `Multiplicative (ZMod n₁ × ZMod n₂)`. -/
noncomputable def twoDiskGroupMulEquivProd_of_add_lt_two {n₁ n₂ : ℕ} (hn₁ : 1 ≤ n₁) (hn₂ : 1 ≤ n₂)
    {r₁ r₂ : ℝ} (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hsum : r₁ + r₂ < 2) :
    twoDiskGroup n₁ n₂ r₁ r₂ ≃* Multiplicative (ZMod n₁ × ZMod n₂) := by
  have : NeZero n₁ := ⟨by omega⟩
  have : NeZero n₂ := ⟨by omega⟩
  let a : twoDiskGroup n₁ n₂ r₁ r₂ := ⟨twoDiskLeftGen r₁ n₁, twoDiskLeftGen_mem n₁ n₂ r₁ r₂⟩
  let b : twoDiskGroup n₁ n₂ r₁ r₂ := ⟨twoDiskRightGen r₂ n₂, twoDiskRightGen_mem n₁ n₂ r₁ r₂⟩
  have hcomm : Commute a b := Subtype.ext (commute_twoDiskGens_of_add_lt_two hsum n₁ n₂)
  have ha_pow : a ^ n₁ = 1 := Subtype.ext (twoDiskLeftGen_pow_self r₁ n₁)
  have hb_pow : b ^ n₂ = 1 := Subtype.ext (twoDiskRightGen_pow_self r₂ n₂)
  let φ : Multiplicative (ZMod n₁ × ZMod n₂) →* twoDiskGroup n₁ n₂ r₁ r₂ :=
    { toFun := fun p ↦ a ^ (Multiplicative.toAdd p).1.val * b ^ (Multiplicative.toAdd p).2.val
      map_one' := by simp
      map_mul' := fun p q ↦ by
        rcases p with ⟨i₁, j₁⟩
        rcases q with ⟨i₂, j₂⟩
        change a ^ (i₁ + i₂).val * b ^ (j₁ + j₂).val =
          (a ^ i₁.val * b ^ j₁.val) * (a ^ i₂.val * b ^ j₂.val)
        have hi : a ^ (i₁ + i₂).val = a ^ (i₁.val + i₂.val) := by
          rw [ZMod.val_add]
          conv_rhs => rw [← Nat.mod_add_div (i₁.val + i₂.val) n₁]
          rw [pow_add, pow_mul, ha_pow, one_pow, mul_one]
        have hj : b ^ (j₁ + j₂).val = b ^ (j₁.val + j₂.val) := by
          rw [ZMod.val_add]
          conv_rhs => rw [← Nat.mod_add_div (j₁.val + j₂.val) n₂]
          rw [pow_add, pow_mul, hb_pow, one_pow, mul_one]
        rw [hi, hj, pow_add, pow_add]
        calc (a ^ i₁.val * a ^ i₂.val) * (b ^ j₁.val * b ^ j₂.val)
            = a ^ i₁.val * (a ^ i₂.val * b ^ j₁.val) * b ^ j₂.val := by group
          _ = a ^ i₁.val * (b ^ j₁.val * a ^ i₂.val) * b ^ j₂.val := by
              rw [(hcomm.pow_pow i₂.val j₁.val).eq]
          _ = (a ^ i₁.val * b ^ j₁.val) * (a ^ i₂.val * b ^ j₂.val) := by group }
  have hbij : Function.Bijective φ := by
    refine ⟨?_, ?_⟩
    · intro p q hpq
      have hpq1 : φ (p * q⁻¹) = 1 := by rw [map_mul, map_inv, hpq, mul_inv_cancel]
      rcases hpq1' : p * q⁻¹ with ⟨i, j⟩
      rw [hpq1'] at hpq1
      change a ^ i.val * b ^ j.val = 1 at hpq1
      have hamb : (twoDiskLeftGen r₁ n₁ ^ i.val) * (twoDiskRightGen r₂ n₂ ^ j.val) = 1 :=
        congrArg Subtype.val hpq1
      have hdisj := disjoint_closedBall_left_right hsum
      have hi0 : i.val = 0 := by
        refine (diskRotGen_npow_eq_one_iff (c := diskCenterLeft) hr₁ (ZMod.val_lt i)).mp ?_
        apply ext_leftOpApply
        intro x
        by_cases hx₁ : x ∈ Metric.closedBall diskCenterLeft r₁
        · have hpow_a : (twoDiskLeftGen r₁ n₁ ^ i.val) =
              twoDiskLeftGen r₁ n₁ ^ (i.val : ℤ) := (zpow_natCast _ _).symm
          have hpow_b : (twoDiskRightGen r₂ n₂ ^ j.val) =
              twoDiskRightGen r₂ n₂ ^ (j.val : ℤ) := (zpow_natCast _ _).symm
          have hax_mem : leftOpApply (twoDiskLeftGen r₁ n₁ ^ i.val) x ∈
              Metric.closedBall diskCenterLeft r₁ := by
            rw [hpow_a, leftOpApply_twoDiskLeftGen_zpow_of_mem (i.val : ℤ) hx₁]
            simpa [coe_planarDiskRotIsom_apply] using
              (planarDiskRotIsom diskCenterLeft r₁ ((i.val : ℤ) * (-2 * Real.pi / n₁))
                ⟨x, hx₁⟩).2
          have hax₂ : leftOpApply (twoDiskLeftGen r₁ n₁ ^ i.val) x ∉
              Metric.closedBall diskCenterRight r₂ :=
            Set.disjoint_left.mp hdisj hax_mem
          have hact := congrArg (fun g ↦ leftOpApply g x) hamb
          rw [leftOpApply_mul, hpow_b, leftOpApply_twoDiskRightGen_zpow_of_notMem (j.val : ℤ) hax₂,
            leftOpApply_one] at hact
          rw [← twoDiskLeftGen_def, leftOpApply_one]
          exact hact
        · have hpow_a : (diskRotGen diskCenterLeft r₁ n₁ ^ i.val) =
              diskRotGen diskCenterLeft r₁ n₁ ^ (i.val : ℤ) := (zpow_natCast _ _).symm
          rw [hpow_a, leftOpApply_diskRotGen_zpow_of_notMem (i.val : ℤ) hx₁, leftOpApply_one]
      have hj0 : j.val = 0 := by
        have hbpow : diskRotGen diskCenterRight r₂ n₂ ^ j.val = 1 := by
          rw [← twoDiskRightGen_def]
          simpa [hi0] using hamb
        exact (diskRotGen_npow_eq_one_iff hr₂ (ZMod.val_lt j)).mp hbpow
      have hpq_one : p * q⁻¹ = 1 := by
        rw [hpq1']
        have hi' : i = 0 := ZMod.val_injective n₁ (hi0.trans (ZMod.val_zero).symm)
        have hj' : j = 0 := ZMod.val_injective n₂ (hj0.trans (ZMod.val_zero).symm)
        subst hi' hj'
        rfl
      exact mul_inv_eq_one.mp hpq_one
    · intro g
      have hle : twoDiskGroup n₁ n₂ r₁ r₂ ≤
          Subgroup.map (twoDiskGroup n₁ n₂ r₁ r₂).subtype (MonoidHom.range φ) := by
        conv_lhs => rw [twoDiskGroup_def]
        rw [Subgroup.closure_le]
        rintro z (rfl | rfl)
        · refine ⟨a, ⟨Multiplicative.ofAdd ((1 : ZMod n₁), (0 : ZMod n₂)), ?_⟩, rfl⟩
          dsimp [φ]
          rcases eq_or_ne n₁ 1 with rfl | hn₁_ne
          · have ha1 : a = 1 := by simpa using ha_pow
            simp [ha1]
          · have : Fact (1 < n₁) := ⟨by omega⟩
            rw [ZMod.val_one, ZMod.val_zero, pow_one, pow_zero, mul_one]
        · refine ⟨b, ⟨Multiplicative.ofAdd ((0 : ZMod n₁), (1 : ZMod n₂)), ?_⟩, rfl⟩
          dsimp [φ]
          rcases eq_or_ne n₂ 1 with rfl | hn₂_ne
          · have hb1 : b = 1 := by simpa using hb_pow
            simp [hb1]
          · have : Fact (1 < n₂) := ⟨by omega⟩
            rw [ZMod.val_one, ZMod.val_zero, pow_zero, one_mul, pow_one]
      rcases Subgroup.mem_map.mp (hle g.2) with ⟨y, hy, hy_eq⟩
      exact Subtype.ext hy_eq ▸ hy
  exact (MulEquiv.ofBijective φ hbij).symm

/-- For `0 < r < 1`, the pentagonal two-disk group $GG_5(r)$ is isomorphic to
`Multiplicative (ZMod 5 × ZMod 5)` ($C_5 \times C_5$). -/
noncomputable def gg5_mulEquiv_zmod5_prod_of_lt_one {r : ℝ} (hr0 : 0 < r) (hr1 : r < 1) :
    twoDiskGroup 5 5 r r ≃* Multiplicative (ZMod 5 × ZMod 5) :=
  twoDiskGroupMulEquivProd_of_add_lt_two (by decide) (by decide) hr0 hr0 (by linarith)

end DegenerateAndDisjoint

section NonIsometryAndCritical

private lemma dist_sq_fin2 (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (u 0 - v 0) ^ 2 + (u 1 - v 1) ^ 2 := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring

private lemma abs_sub_coord_zero_le_dist (u v : EuclideanSpace ℝ (Fin 2)) :
    |u 0 - v 0| ≤ dist u v := by
  rw [dist_eq_norm]
  simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (u - v) 0

private lemma cos_two_pi_div_lt_one {n : ℕ} (hn : 2 ≤ n) :
    Real.cos (2 * Real.pi / n) < 1 := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hn_pos : (0 : ℝ) < n := by positivity
  have hn_two : (2 : ℝ) ≤ n := Nat.ofNat_le_cast.mpr hn
  have hpos : 0 < 2 * Real.pi / n := by positivity
  have hle_pi : 2 * Real.pi / n ≤ Real.pi := by
    calc 2 * Real.pi / n ≤ 2 * Real.pi / 2 :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hn_two
      _ = Real.pi := by ring
  simpa using Real.strictAntiOn_cos ⟨le_rfl, hpi.le⟩ ⟨hpos.le, hle_pi⟩ hpos

/-- For `n₁ ≥ 2`, `n₂ ≥ 2`, and `r₁ > 0`, the composite move $ab$ (`twoDiskLeftGen r₁ n₁ *
twoDiskRightGen r₂ n₂`) is not an isometry of `EuclideanSpace ℝ (Fin 2)` for any `r₂ : ℝ`. -/
theorem not_isometry_leftOpApply_mul_gen {n₁ n₂ : ℕ} (hn₁ : 2 ≤ n₁) (hn₂ : 2 ≤ n₂)
    {r₁ : ℝ} (hr₁ : 0 < r₁) (r₂ : ℝ) :
    ¬ Isometry (leftOpApply (twoDiskLeftGen r₁ n₁ * twoDiskRightGen r₂ n₂)) := by
  intro hiso
  set a := twoDiskLeftGen r₁ n₁
  set b := twoDiskRightGen r₂ n₂
  set T := leftOpApply (a * b)
  let R : ℝ := max r₁ r₂ + 2
  have hR_fix : ∀ p : EuclideanSpace ℝ (Fin 2), R ≤ p 0 → T p = p := by
    intro p hp
    have hp1 : p ∉ Metric.closedBall diskCenterLeft r₁ := by
      rw [Metric.mem_closedBall, not_le]
      have h1 : r₁ + 3 ≤ p 0 - diskCenterLeft 0 := by
        simp only [diskCenterLeft_apply_zero]
        linarith [le_max_left r₁ r₂]
      exact lt_of_lt_of_le (by linarith)
        ((le_abs_self _).trans (abs_sub_coord_zero_le_dist p diskCenterLeft))
    have hp2 : p ∉ Metric.closedBall diskCenterRight r₂ := by
      rw [Metric.mem_closedBall, not_le]
      have h2 : max r₁ r₂ + 1 ≤ p 0 - diskCenterRight 0 := by
        simp only [diskCenterRight_apply_zero]
        linarith
      have h2' : r₂ < p 0 - diskCenterRight 0 := by linarith [le_max_right r₁ r₂]
      exact lt_of_lt_of_le h2'
        ((le_abs_self _).trans (abs_sub_coord_zero_le_dist p diskCenterRight))
    simp [T, a, b, hp1, hp2]
  let p₀ : EuclideanSpace ℝ (Fin 2) := !₂[R, 0]
  let p₁ : EuclideanSpace ℝ (Fin 2) := !₂[R + 1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := !₂[R, 1]
  have hp₀ : T p₀ = p₀ := hR_fix p₀ (by simp [p₀])
  have hp₁ : T p₁ = p₁ := hR_fix p₁ (by simp [p₁])
  have hp₂ : T p₂ = p₂ := hR_fix p₂ (by simp [p₂])
  have hT_id : ∀ x : EuclideanSpace ℝ (Fin 2), T x = x := by
    intro x
    have hd₀ : dist (T x) p₀ ^ 2 = dist x p₀ ^ 2 := by
      rw [← hp₀, hiso.dist_eq, hp₀]
    have hd₁ : dist (T x) p₁ ^ 2 = dist x p₁ ^ 2 := by
      rw [← hp₁, hiso.dist_eq, hp₁]
    have hd₂ : dist (T x) p₂ ^ 2 = dist x p₂ ^ 2 := by
      rw [← hp₂, hiso.dist_eq, hp₂]
    simp only [dist_sq_fin2, p₀, p₁, p₂, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one] at hd₀ hd₁ hd₂
    have hx₀ : T x 0 = x 0 := by linear_combination (hd₀ - hd₁) / 2
    have hx₁ : T x 1 = x 1 := by linear_combination (hd₀ - hd₂) / 2
    ext i
    fin_cases i
    · exact hx₀
    · exact hx₁
  have ha_eq_binv : ∀ x : EuclideanSpace ℝ (Fin 2), leftOpApply a x = leftOpApply b⁻¹ x := by
    intro x
    have hx := congrArg (leftOpApply b⁻¹) (hT_id x)
    simpa [T] using hx
  by_cases hr₂ : 2 ≤ r₂
  · have hc_left : diskCenterLeft ∈ Metric.closedBall diskCenterLeft r₁ := by
      simp [hr₁.le]
    have hc_right : diskCenterLeft ∈ Metric.closedBall diskCenterRight r₂ := by
      rwa [Metric.mem_closedBall, dist_diskCenterLeft_diskCenterRight]
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (ha_eq_binv diskCenterLeft)
    have hb_inv : b⁻¹ = twoDiskRightGen r₂ n₂ ^ (-1 : ℤ) := (zpow_neg_one _).symm
    rw [leftOpApply_twoDiskLeftGen_of_mem hc_left, hb_inv,
      leftOpApply_twoDiskRightGen_zpow_of_mem (-1) hc_right] at heq
    simp only [sub_self, map_zero, add_zero, PiLp.add_apply, diskCenterLeft_apply_zero,
      diskCenterRight_apply_zero, planarRot_apply_zero, PiLp.sub_apply,
      diskCenterLeft_apply_one, diskCenterRight_apply_one, mul_zero, sub_zero,
      Int.cast_neg, Int.cast_one] at heq
    have hangle : (-1 : ℝ) * (-2 * Real.pi / n₂) = 2 * Real.pi / n₂ := by ring
    rw [hangle] at heq
    linarith [cos_two_pi_div_lt_one hn₂]
  · push Not at hr₂
    let δ : ℝ := min (min r₁ 1) ((2 - r₂) / 2)
    have hδ_pos : 0 < δ := by
      simp only [δ, lt_min_iff]
      exact ⟨⟨hr₁, zero_lt_one⟩, by linarith⟩
    have hδ_r₁ : δ ≤ r₁ := (min_le_left _ _).trans (min_le_left _ _)
    have hδ_one : δ ≤ 1 := (min_le_left _ _).trans (min_le_right _ _)
    have hδ_r₂ : δ ≤ (2 - r₂) / 2 := min_le_right _ _
    let x : EuclideanSpace ℝ (Fin 2) := !₂[-1 + δ, 0]
    have hx_left : x ∈ Metric.closedBall diskCenterLeft r₁ := by
      rw [Metric.mem_closedBall, ← sq_le_sq₀ dist_nonneg (hr₁.le), dist_sq_fin2]
      simp only [x, diskCenterLeft_apply_zero, diskCenterLeft_apply_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one]
      nlinarith
    have hx_right : x ∉ Metric.closedBall diskCenterRight r₂ := by
      rw [Metric.mem_closedBall, not_le]
      have hsub : 2 - δ = diskCenterRight 0 - x 0 := by
        simp [x]
        ring
      have hgt : r₂ < 2 - δ := by linarith
      refine lt_of_lt_of_le hgt ?_
      rw [hsub, dist_comm]
      exact (le_abs_self _).trans (abs_sub_coord_zero_le_dist diskCenterRight x)
    have heq := congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) (ha_eq_binv x)
    have hb_inv : b⁻¹ = twoDiskRightGen r₂ n₂ ^ (-1 : ℤ) := (zpow_neg_one _).symm
    rw [leftOpApply_twoDiskLeftGen_of_mem hx_left, hb_inv,
      leftOpApply_twoDiskRightGen_zpow_of_notMem (-1) hx_right] at heq
    simp only [x, PiLp.add_apply, diskCenterLeft_apply_zero, planarRot_apply_zero, PiLp.sub_apply,
      diskCenterLeft_apply_one, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      sub_zero, mul_zero] at heq
    have hneg_angle : -2 * Real.pi / (n₁ : ℝ) = -(2 * Real.pi / n₁) := by ring
    rw [hneg_angle, Real.cos_neg] at heq
    have hcos_lt : Real.cos (2 * Real.pi / n₁) < 1 := cos_two_pi_div_lt_one hn₁
    nlinarith

/-- Orbit monotonicity: increasing either disk radius can only enlarge the orbit of any point `x`
under $GG_{n_1, n_2}(r_1, r_2)$. -/
theorem twoDiskOrbit_mono {n₁ n₂ : ℕ} {r₁ r₁' r₂ r₂' : ℝ} (hr₁ : r₁ ≤ r₁') (hr₂ : r₂ ≤ r₂')
    (x : EuclideanSpace ℝ (Fin 2)) :
    twoDiskOrbit n₁ n₂ r₁ r₂ x ⊆ twoDiskOrbit n₁ n₂ r₁' r₂' x := by
  simp only [twoDiskOrbit_def]
  suffices h : ∀ g ∈ twoDiskGroup n₁ n₂ r₁ r₂,
      ∀ y : EuclideanSpace ℝ (Fin 2),
        leftOpApply g y ∈ leftOpOrbit (twoDiskGroup n₁ n₂ r₁' r₂') y by
    intro y hy
    rcases mem_leftOpOrbit_iff.mp hy with ⟨g, hg, rfl⟩
    exact h g hg x
  intro g hg
  rw [twoDiskGroup_def] at hg
  refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hg
  · rintro g (rfl | rfl) y
    · by_cases hy : y ∈ Metric.closedBall diskCenterLeft r₁
      · have hy' : y ∈ Metric.closedBall diskCenterLeft r₁' :=
          Metric.closedBall_subset_closedBall hr₁ hy
        rw [leftOpApply_twoDiskLeftGen_of_mem hy, ← leftOpApply_twoDiskLeftGen_of_mem hy']
        exact leftOpApply_mem_leftOpOrbit (twoDiskLeftGen_mem n₁ n₂ r₁' r₂') y
      · rw [leftOpApply_twoDiskLeftGen_of_notMem hy]
        exact self_mem_leftOpOrbit _ y
    · by_cases hy : y ∈ Metric.closedBall diskCenterRight r₂
      · have hy' : y ∈ Metric.closedBall diskCenterRight r₂' :=
          Metric.closedBall_subset_closedBall hr₂ hy
        rw [leftOpApply_twoDiskRightGen_of_mem hy, ← leftOpApply_twoDiskRightGen_of_mem hy']
        exact leftOpApply_mem_leftOpOrbit (twoDiskRightGen_mem n₁ n₂ r₁' r₂') y
      · rw [leftOpApply_twoDiskRightGen_of_notMem hy]
        exact self_mem_leftOpOrbit _ y
  · intro y
    rw [leftOpApply_one]
    exact self_mem_leftOpOrbit _ y
  · intro g₁ g₂ _ _ ih₁ ih₂ y
    rw [leftOpApply_mul]
    have hmem : leftOpApply g₂ (leftOpApply g₁ y) ∈
        leftOpOrbit (twoDiskGroup n₁ n₂ r₁' r₂') (leftOpApply g₁ y) := ih₂ (leftOpApply g₁ y)
    rwa [leftOpOrbit_eq_of_mem (ih₁ y)] at hmem
  · intro g _ ih y
    have hy : y ∈ leftOpOrbit (twoDiskGroup n₁ n₂ r₁' r₂') (leftOpApply g⁻¹ y) := by
      simpa using ih (leftOpApply g⁻¹ y)
    rw [leftOpOrbit_eq_of_mem hy]
    exact self_mem_leftOpOrbit _ _

/-- Complex-plane orbit monotonicity for `twoDiskOrbitComplex`. -/
theorem twoDiskOrbitComplex_mono {n₁ n₂ : ℕ} {r₁ r₁' r₂ r₂' : ℝ} (hr₁ : r₁ ≤ r₁')
    (hr₂ : r₂ ≤ r₂') (z : ℂ) :
    twoDiskOrbitComplex n₁ n₂ r₁ r₂ z ⊆ twoDiskOrbitComplex n₁ n₂ r₁' r₂' z := by
  obtain ⟨x, rfl⟩ := planarComplexEquiv.surjective z
  rw [← planarComplexEquiv_image_twoDiskOrbit, ← planarComplexEquiv_image_twoDiskOrbit]
  exact Set.image_mono (twoDiskOrbit_mono hr₁ hr₂ x)

/-- If some point has an infinite orbit in $GG_{n_1, n_2}(r_1, r_2)$ and $r_1 \le r_1'$,
$r_2 \le r_2'$, then $GG_{n_1, n_2}(r_1', r_2')$ is infinite. -/
theorem infinite_twoDiskGroup_of_infinite_orbit_le {n₁ n₂ : ℕ} {r₁ r₁' r₂ r₂' : ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (horb : (twoDiskOrbit n₁ n₂ r₁ r₂ x).Infinite)
    (hr₁ : r₁ ≤ r₁') (hr₂ : r₂ ≤ r₂') :
    Infinite (twoDiskGroup n₁ n₂ r₁' r₂') := by
  have hsub : twoDiskOrbit n₁ n₂ r₁ r₂ x ⊆ leftOpOrbit (twoDiskGroup n₁ n₂ r₁' r₂') x := by
    rw [← twoDiskOrbit_def]
    exact twoDiskOrbit_mono hr₁ hr₂ x
  exact infinite_of_infinite_leftOpOrbit (horb.mono hsub)

/-- Critical radius $r_c(GG_{n_1, n_2})$ of the equal-radius two-disk family, defined as the
infimum of all radii `r : ℝ` at which `twoDiskGroup n₁ n₂ r r` is infinite. -/
noncomputable def criticalRadius (n₁ n₂ : ℕ) : ℝ :=
  sInf {r : ℝ | Infinite (twoDiskGroup n₁ n₂ r r)}

/-- Definitional unfolding of `criticalRadius`. -/
theorem criticalRadius_def (n₁ n₂ : ℕ) :
    criticalRadius n₁ n₂ = sInf {r : ℝ | Infinite (twoDiskGroup n₁ n₂ r r)} := by
  rfl

private lemma nonneg_of_infinite_twoDiskGroup {n₁ n₂ : ℕ} {r : ℝ}
    (hr : Infinite (twoDiskGroup n₁ n₂ r r)) : 0 ≤ r := by
  by_contra! hlt
  have hfin : Finite (twoDiskGroup n₁ n₂ r r) := finite_twoDiskGroup_of_nonpos hlt.le hlt.le
  exact @not_finite _ hr hfin

/-- The set of radii `r : ℝ` for which `twoDiskGroup n₁ n₂ r r` is infinite is bounded below. -/
theorem bddBelow_infiniteRadii (n₁ n₂ : ℕ) :
    BddBelow {r : ℝ | Infinite (twoDiskGroup n₁ n₂ r r)} := by
  exact ⟨0, fun _ hr ↦ nonneg_of_infinite_twoDiskGroup hr⟩

/-- The critical radius `criticalRadius n₁ n₂` is always nonnegative. -/
theorem criticalRadius_nonneg (n₁ n₂ : ℕ) : 0 ≤ criticalRadius n₁ n₂ := by
  exact Real.sInf_nonneg fun _ hr ↦ nonneg_of_infinite_twoDiskGroup hr

/-- Whenever the family $GG_{n_1, n_2}$ admits some infinite member, `twoDiskGroup n₁ n₂ r r` is
finite for every radius `r < criticalRadius n₁ n₂`. -/
theorem finite_twoDiskGroup_of_lt_criticalRadius {n₁ n₂ : ℕ}
    (hex : ∃ r, Infinite (twoDiskGroup n₁ n₂ r r)) {r : ℝ} (hr : r < criticalRadius n₁ n₂) :
    Finite (twoDiskGroup n₁ n₂ r r) := by
  have hne : {s : ℝ | Infinite (twoDiskGroup n₁ n₂ s s)}.Nonempty := hex
  have hglb := isGLB_csInf hne (bddBelow_infiniteRadii n₁ n₂)
  by_contra hnf
  rw [not_finite_iff_infinite] at hnf
  exact not_le_of_gt hr (hglb.1 hnf)

/-- If `twoDiskGroup n₁ n₂ s s` is infinite for some `s` and `s ≤ r`, then `twoDiskGroup n₁ n₂ r r`
is also infinite. -/
theorem infinite_twoDiskGroup_mono {n₁ n₂ : ℕ} {s r : ℝ} (hs : Infinite (twoDiskGroup n₁ n₂ s s))
    (hsr : s ≤ r) :
    Infinite (twoDiskGroup n₁ n₂ r r) := by
  by_contra hfin
  rw [not_infinite_iff_finite] at hfin
  classical
  let Gr := twoDiskGroup n₁ n₂ r r
  let sig : EuclideanSpace ℝ (Fin 2) → Gr → Bool × Bool × Bool := fun x h ↦
    (decide (leftOpApply h.1 x ∈ Metric.closedBall diskCenterLeft s),
     decide (leftOpApply h.1 x ∈ Metric.closedBall diskCenterRight s),
     decide (leftOpApply h.1 x = x))
  have hmatch : ∀ g ∈ twoDiskGroup n₁ n₂ s s,
      ∀ x y : EuclideanSpace ℝ (Fin 2), sig x = sig y →
        ∃ h : Gr, leftOpApply g x = leftOpApply h.1 x ∧ leftOpApply g y = leftOpApply h.1 y := by
    have hstep_gen : ∀ (u : (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ)
        (gen : (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ),
        gen ∈ ({twoDiskLeftGen s n₁, twoDiskRightGen s n₂} :
          Set ((Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ)) →
        (∀ x y : EuclideanSpace ℝ (Fin 2), sig x = sig y →
          ∃ h : Gr, leftOpApply u x = leftOpApply h.1 x ∧ leftOpApply u y = leftOpApply h.1 y) →
        ∀ x y : EuclideanSpace ℝ (Fin 2), sig x = sig y →
          ∃ h' : Gr, leftOpApply (u * gen) x = leftOpApply h'.1 x ∧
            leftOpApply (u * gen) y = leftOpApply h'.1 y := by
      rintro u gen (rfl | rfl) ihu x y hsig
      · obtain ⟨h, hx, hy⟩ := ihu x y hsig
        have hmem_iff : leftOpApply h.1 x ∈ Metric.closedBall diskCenterLeft s ↔
            leftOpApply h.1 y ∈ Metric.closedBall diskCenterLeft s := by
          have h1 := congrArg (fun f ↦ (f h).1) hsig
          simpa [sig] using h1
        by_cases hxm : leftOpApply h.1 x ∈ Metric.closedBall diskCenterLeft s
        · have hym : leftOpApply h.1 y ∈ Metric.closedBall diskCenterLeft s := hmem_iff.mp hxm
          have hxm_r : leftOpApply h.1 x ∈ Metric.closedBall diskCenterLeft r :=
            Metric.closedBall_subset_closedBall hsr hxm
          have hym_r : leftOpApply h.1 y ∈ Metric.closedBall diskCenterLeft r :=
            Metric.closedBall_subset_closedBall hsr hym
          refine ⟨h * ⟨twoDiskLeftGen r n₁, twoDiskLeftGen_mem n₁ n₂ r r⟩, ?_, ?_⟩
          · rw [leftOpApply_mul, Subgroup.coe_mul, leftOpApply_mul, hx,
              leftOpApply_twoDiskLeftGen_of_mem (hx ▸ hxm),
              leftOpApply_twoDiskLeftGen_of_mem hxm_r]
          · rw [leftOpApply_mul, Subgroup.coe_mul, leftOpApply_mul, hy,
              leftOpApply_twoDiskLeftGen_of_mem (hy ▸ hym),
              leftOpApply_twoDiskLeftGen_of_mem hym_r]
        · have hym : leftOpApply h.1 y ∉ Metric.closedBall diskCenterLeft s :=
            fun h' ↦ hxm (hmem_iff.mpr h')
          refine ⟨h, ?_, ?_⟩
          · rw [leftOpApply_mul, hx, leftOpApply_twoDiskLeftGen_of_notMem (hx ▸ hxm)]
          · rw [leftOpApply_mul, hy, leftOpApply_twoDiskLeftGen_of_notMem (hy ▸ hym)]
      · obtain ⟨h, hx, hy⟩ := ihu x y hsig
        have hmem_iff : leftOpApply h.1 x ∈ Metric.closedBall diskCenterRight s ↔
            leftOpApply h.1 y ∈ Metric.closedBall diskCenterRight s := by
          have h2 := congrArg (fun f ↦ (f h).2.1) hsig
          simpa [sig] using h2
        by_cases hxm : leftOpApply h.1 x ∈ Metric.closedBall diskCenterRight s
        · have hym : leftOpApply h.1 y ∈ Metric.closedBall diskCenterRight s := hmem_iff.mp hxm
          have hxm_r : leftOpApply h.1 x ∈ Metric.closedBall diskCenterRight r :=
            Metric.closedBall_subset_closedBall hsr hxm
          have hym_r : leftOpApply h.1 y ∈ Metric.closedBall diskCenterRight r :=
            Metric.closedBall_subset_closedBall hsr hym
          refine ⟨h * ⟨twoDiskRightGen r n₂, twoDiskRightGen_mem n₁ n₂ r r⟩, ?_, ?_⟩
          · rw [leftOpApply_mul, Subgroup.coe_mul, leftOpApply_mul, hx,
              leftOpApply_twoDiskRightGen_of_mem (hx ▸ hxm),
              leftOpApply_twoDiskRightGen_of_mem hxm_r]
          · rw [leftOpApply_mul, Subgroup.coe_mul, leftOpApply_mul, hy,
              leftOpApply_twoDiskRightGen_of_mem (hy ▸ hym),
              leftOpApply_twoDiskRightGen_of_mem hym_r]
        · have hym : leftOpApply h.1 y ∉ Metric.closedBall diskCenterRight s :=
            fun h' ↦ hxm (hmem_iff.mpr h')
          refine ⟨h, ?_, ?_⟩
          · rw [leftOpApply_mul, hx, leftOpApply_twoDiskRightGen_of_notMem (hx ▸ hxm)]
          · rw [leftOpApply_mul, hy, leftOpApply_twoDiskRightGen_of_notMem (hy ▸ hym)]
    have hstep_npow : ∀ (u gen : (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ) (m : ℕ),
        gen ∈ ({twoDiskLeftGen s n₁, twoDiskRightGen s n₂} :
          Set ((Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ)) →
        (∀ x y : EuclideanSpace ℝ (Fin 2), sig x = sig y →
          ∃ h : Gr, leftOpApply u x = leftOpApply h.1 x ∧ leftOpApply u y = leftOpApply h.1 y) →
        ∀ x y : EuclideanSpace ℝ (Fin 2), sig x = sig y →
          ∃ h' : Gr, leftOpApply (u * gen ^ m) x = leftOpApply h'.1 x ∧
            leftOpApply (u * gen ^ m) y = leftOpApply h'.1 y := by
      intro u gen m hgen ihu
      induction m with
      | zero => simpa using ihu
      | succ m ihm =>
        rw [pow_succ, ← mul_assoc]
        exact hstep_gen (u * gen ^ m) gen hgen ihm
    let Good : (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ → Prop := fun u ↦
      ∀ x y : EuclideanSpace ℝ (Fin 2), sig x = sig y →
        ∃ h : Gr, leftOpApply u x = leftOpApply h.1 x ∧ leftOpApply u y = leftOpApply h.1 y
    have hright : ∀ v ∈ twoDiskGroup n₁ n₂ s s,
        (∀ u, Good u → Good (u * v)) ∧ (∀ u, Good u → Good (u * v⁻¹)) := by
      intro v hv
      rw [twoDiskGroup_def] at hv
      refine Subgroup.closure_induction ?_ ?_ ?_ ?_ hv
      · rintro gen (rfl | rfl)
        · refine ⟨fun u ihu ↦ hstep_gen u (twoDiskLeftGen s n₁) (by simp) ihu, fun u ihu ↦ ?_⟩
          rcases eq_or_ne n₁ 0 with rfl | hn₁
          · have h1 : twoDiskLeftGen s 0 = 1 := by
              rw [twoDiskLeftGen_def]
              exact diskRotGen_eq_one_of_le_one (Nat.zero_le 1)
            simpa [h1] using ihu
          · have hinv : (twoDiskLeftGen s n₁)⁻¹ = twoDiskLeftGen s n₁ ^ (n₁ - 1) := by
              have hpow := twoDiskLeftGen_pow_self s n₁
              conv_lhs at hpow => arg 2; rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₁)]
              rw [pow_succ'] at hpow
              exact inv_eq_of_mul_eq_one_right hpow
            rw [hinv]
            exact hstep_npow u (twoDiskLeftGen s n₁) (n₁ - 1) (by simp) ihu
        · refine ⟨fun u ihu ↦ hstep_gen u (twoDiskRightGen s n₂) (by simp) ihu, fun u ihu ↦ ?_⟩
          rcases eq_or_ne n₂ 0 with rfl | hn₂
          · have h1 : twoDiskRightGen s 0 = 1 := by
              rw [twoDiskRightGen_def]
              exact diskRotGen_eq_one_of_le_one (Nat.zero_le 1)
            simpa [h1] using ihu
          · have hinv : (twoDiskRightGen s n₂)⁻¹ = twoDiskRightGen s n₂ ^ (n₂ - 1) := by
              have hpow := twoDiskRightGen_pow_self s n₂
              conv_lhs at hpow => arg 2; rw [← Nat.sub_add_cancel (Nat.pos_of_ne_zero hn₂)]
              rw [pow_succ'] at hpow
              exact inv_eq_of_mul_eq_one_right hpow
            rw [hinv]
            exact hstep_npow u (twoDiskRightGen s n₂) (n₂ - 1) (by simp) ihu
      · exact ⟨fun u ihu ↦ by simpa using ihu, fun u ihu ↦ by simpa using ihu⟩
      · intro w₁ w₂ _ _ ih₁ ih₂
        refine ⟨fun u ihu ↦ ?_, fun u ihu ↦ ?_⟩
        · rw [← mul_assoc]
          exact ih₂.1 (u * w₁) (ih₁.1 u ihu)
        · rw [mul_inv_rev, ← mul_assoc]
          exact ih₁.2 (u * w₂⁻¹) (ih₂.2 u ihu)
      · intro w _ ih
        exact ⟨ih.2, fun u ihu ↦ by simpa using ih.1 u ihu⟩
    intro g hg
    simpa [Good] using (hright g hg).1 1 (fun x y _ ↦ ⟨1, rfl, rfl⟩)
  let Cell := Set.range sig
  have : Finite Cell := Finite.of_injective Subtype.val Subtype.val_injective
  let rep : Cell → EuclideanSpace ℝ (Fin 2) := fun c ↦ Classical.choose c.2
  have hrep : ∀ c : Cell, sig (rep c) = c.1 := fun c ↦ Classical.choose_spec c.2
  have : ∀ c : Cell, Finite (twoDiskOrbit n₁ n₂ r r (rep c)) := by
    intro c
    rw [twoDiskOrbit_def]
    exact (finite_leftOpOrbit_of_finite Gr (rep c)).to_subtype
  let φ : twoDiskGroup n₁ n₂ s s → ∀ c : Cell, twoDiskOrbit n₁ n₂ r r (rep c) := fun g c ↦
    ⟨leftOpApply g.1 (rep c),
      twoDiskOrbit_mono hsr hsr (rep c) (mem_twoDiskOrbit_iff.mpr ⟨g.1, g.2, rfl⟩)⟩
  have hinj : Function.Injective φ := by
    intro g₁ g₂ heq
    apply Subtype.ext
    apply ext_leftOpApply
    intro y
    let c : Cell := ⟨sig y, ⟨y, rfl⟩⟩
    have hsig : sig y = sig (rep c) := (hrep c).symm
    obtain ⟨h₁, hy₁, hc₁⟩ := hmatch g₁.1 g₁.2 y (rep c) hsig
    obtain ⟨h₂, hy₂, hc₂⟩ := hmatch g₂.1 g₂.2 y (rep c) hsig
    have hcrep : leftOpApply g₁.1 (rep c) = leftOpApply g₂.1 (rep c) :=
      congrArg Subtype.val (congrFun heq c)
    have hfix_c : leftOpApply (h₁ * h₂⁻¹).1 (rep c) = rep c := by
      rw [Subgroup.coe_mul, leftOpApply_mul, ← hc₁, hcrep, hc₂, Subgroup.coe_inv,
        leftOpApply_inv_apply]
    have hfix_iff : leftOpApply (h₁ * h₂⁻¹).1 y = y ↔
        leftOpApply (h₁ * h₂⁻¹).1 (rep c) = rep c := by
      have h3 := congrArg (fun f ↦ (f (h₁ * h₂⁻¹)).2.2) hsig
      simpa [sig] using h3
    have hfix_y : leftOpApply (h₁ * h₂⁻¹).1 y = y := hfix_iff.mpr hfix_c
    rw [Subgroup.coe_mul, leftOpApply_mul, Subgroup.coe_inv] at hfix_y
    have hh : leftOpApply h₁.1 y = leftOpApply h₂.1 y := by
      have h := congrArg (leftOpApply h₂.1) hfix_y
      rwa [leftOpApply_apply_inv] at h
    rw [hy₁, hh, ← hy₂]
  exact @not_finite _ hs (Finite.of_injective φ hinj)

/-- Whenever the family $GG_{n_1, n_2}$ admits some infinite member and `criticalRadius n₁ n₂ < r`,
the equal-radius group `twoDiskGroup n₁ n₂ r r` is infinite. -/
theorem infinite_twoDiskGroup_of_criticalRadius_lt {n₁ n₂ : ℕ}
    (hex : ∃ s, Infinite (twoDiskGroup n₁ n₂ s s)) {r : ℝ} (hr : criticalRadius n₁ n₂ < r) :
    Infinite (twoDiskGroup n₁ n₂ r r) := by
  have hne : {s : ℝ | Infinite (twoDiskGroup n₁ n₂ s s)}.Nonempty := hex
  obtain ⟨s, hs_inf, hsr⟩ := exists_lt_of_csInf_lt hne hr
  exact infinite_twoDiskGroup_mono hs_inf hsr.le

/-- Characteristic fractal of $GG_{n_1, n_2}$: the set of planar points whose orbit in
$GG_{n_1, n_2}(r_c, r_c)$ at the critical radius `r_c = criticalRadius n₁ n₂` is infinite. -/
def characteristicFractal (n₁ n₂ : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | (twoDiskOrbit n₁ n₂ (criticalRadius n₁ n₂) (criticalRadius n₁ n₂) x).Infinite}

/-- Definitional unfolding of `characteristicFractal`. -/
theorem characteristicFractal_def (n₁ n₂ : ℕ) :
    characteristicFractal n₁ n₂ =
      {x | (twoDiskOrbit n₁ n₂ (criticalRadius n₁ n₂) (criticalRadius n₁ n₂) x).Infinite} := by
  rfl

/-- Membership characterization for `characteristicFractal`. -/
@[simp, grind =]
theorem mem_characteristicFractal_iff {n₁ n₂ : ℕ} {x : EuclideanSpace ℝ (Fin 2)} :
    x ∈ characteristicFractal n₁ n₂ ↔
      (twoDiskOrbit n₁ n₂ (criticalRadius n₁ n₂) (criticalRadius n₁ n₂) x).Infinite := by
  rfl

/-- `characteristicFractal n₁ n₂` is invariant under every element of the critical-radius two-disk
group `twoDiskGroup n₁ n₂ (criticalRadius n₁ n₂) (criticalRadius n₁ n₂)`. -/
theorem leftOpApply_mem_characteristicFractal_iff {n₁ n₂ : ℕ}
    {g : (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ}
    (hg : g ∈ twoDiskGroup n₁ n₂ (criticalRadius n₁ n₂) (criticalRadius n₁ n₂))
    (x : EuclideanSpace ℝ (Fin 2)) :
    leftOpApply g x ∈ characteristicFractal n₁ n₂ ↔ x ∈ characteristicFractal n₁ n₂ := by
  simp only [mem_characteristicFractal_iff, twoDiskOrbit_def]
  rw [leftOpOrbit_eq_of_mem (leftOpApply_mem_leftOpOrbit hg x)]

end NonIsometryAndCritical

end Papers.arxiv_2302_12950
