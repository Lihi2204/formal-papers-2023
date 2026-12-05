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

public import Papers.arxiv_2302_12950.Defs

/-!
# Complex-Plane Model of Two-Disk Compound Symmetry Groups

Realizes two-disk compound symmetry groups $GG_{n_1, n_2}(r_1, r_2)$ on the complex plane `ℂ` and
establishes the canonical group isomorphism `twoDiskGroupMulEquivComplex` induced by the linear
isometry `EuclideanGeometry.planarComplexEquiv`:

* **Planar-to-complex rotation compatibility**: `planarComplexEquiv_planarRot` intertwining
  `planarRot θ` with multiplication by `Complex.exp (θ * Complex.I)`.
* **Complex disk generators and groups**: piecewise disk rotation permutation `complexDiskRotPerm`,
  left-to-right generator `complexDiskRotGen`, left and right generators `complexLeftGen` and
  `complexRightGen` centered at `-1` and `1`, subgroup `twoDiskGroupComplex`, and orbit
  `twoDiskOrbitComplex`.
* **Canonical `MulEquiv` bridge**: conjugation equivalence `planarComplexPermOpEquiv` on
  `(Equiv.Perm _)ᵐᵒᵖ`, group isomorphism `twoDiskGroupMulEquivComplex`, orbit transport
  `planarComplexEquiv_image_twoDiskOrbit`, and finiteness/infiniteness equivalences.

## Main declarations

* `Papers.arxiv_2302_12950.planarComplexEquiv_planarRot`,
  `Papers.arxiv_2302_12950.complexDiskRotPerm`,
  `Papers.arxiv_2302_12950.complexDiskRotGen`,
  `Papers.arxiv_2302_12950.complexLeftGen`,
  `Papers.arxiv_2302_12950.complexRightGen`,
  `Papers.arxiv_2302_12950.twoDiskGroupComplex`,
  `Papers.arxiv_2302_12950.twoDiskOrbitComplex`,
  `Papers.arxiv_2302_12950.planarComplexPermOpEquiv`,
  `Papers.arxiv_2302_12950.twoDiskGroupMulEquivComplex`,
  `Papers.arxiv_2302_12950.planarComplexEquiv_image_twoDiskOrbit`.

## Source correspondence

* Section "Geometric Constructions": `planarComplexEquiv_planarRot`, `complexDiskRotPerm`,
  `complexDiskRotGen`, `complexLeftGen`, `complexRightGen`, `twoDiskGroupComplex`,
  `twoDiskOrbitComplex`, `planarComplexPermOpEquiv`, `twoDiskGroupMulEquivComplex`,
  `planarComplexEquiv_image_twoDiskOrbit`.

## Formalization Notes

None.
-/

public section

open scoped EuclideanSpace Real

namespace Papers.arxiv_2302_12950

open EuclideanGeometry

section ComplexModel

/-- `planarComplexEquiv` intertwines planar rotation `planarRot θ` with multiplication by
`Complex.exp (θ * Complex.I)`. -/
theorem planarComplexEquiv_planarRot (θ : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    planarComplexEquiv (planarRot θ v) = Complex.exp (θ * Complex.I) * planarComplexEquiv v := by
  rw [planarComplexEquiv_apply, planarComplexEquiv_apply, planarRot_apply_zero,
    planarRot_apply_one, Complex.exp_mul_I]
  apply Complex.ext
  · simp
  · simp
    ring

private lemma closedBall_complex_rot_mem {c z : ℂ} {r : ℝ} (θ : ℝ)
    (hz : z ∈ Metric.closedBall c r) :
    c + Complex.exp (θ * Complex.I) * (z - c) ∈ Metric.closedBall c r := by
  rw [Metric.mem_closedBall, dist_eq_norm, add_sub_cancel_left, norm_mul,
    Complex.norm_exp_ofReal_mul_I, one_mul, ← dist_eq_norm]
  exact Metric.mem_closedBall.mp hz

private noncomputable def complexDiskRotIsom (c : ℂ) (r θ : ℝ) :
    Metric.closedBall c r ≃ᵢ Metric.closedBall c r where
  toFun z := ⟨c + Complex.exp (θ * Complex.I) * (z.1 - c), closedBall_complex_rot_mem θ z.2⟩
  invFun z :=
    ⟨c + Complex.exp ((-θ : ℝ) * Complex.I) * (z.1 - c), closedBall_complex_rot_mem (-θ) z.2⟩
  left_inv z := by
    ext1
    simp [← mul_assoc, ← Complex.exp_add]
  right_inv z := by
    ext1
    simp [← mul_assoc, ← Complex.exp_add]
  isometry_toFun := Isometry.of_dist_eq fun z w ↦ by
    change dist (c + Complex.exp (θ * Complex.I) * (z.1 - c))
      (c + Complex.exp (θ * Complex.I) * (w.1 - c)) = dist z.1 w.1
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← mul_sub, norm_mul,
      Complex.norm_exp_ofReal_mul_I, one_mul, sub_sub_sub_cancel_right]

/-- Piecewise permutation of `ℂ` rotating `Metric.closedBall c r` about `c` by angle `θ` via
`z ↦ c + Complex.exp (θ * Complex.I) * (z - c)` and fixing the complement. -/
noncomputable def complexDiskRotPerm (c : ℂ) (r θ : ℝ) : Equiv.Perm ℂ :=
  piecewisePerm (Metric.closedBall c r) (complexDiskRotIsom c r θ)

/-- Inside `Metric.closedBall c r`, `complexDiskRotPerm c r θ` rotates about `c` by `θ`. -/
@[simp, grind =]
theorem complexDiskRotPerm_apply_of_mem {c : ℂ} {r θ : ℝ} {z : ℂ}
    (hz : z ∈ Metric.closedBall c r) :
    complexDiskRotPerm c r θ z = c + Complex.exp (θ * Complex.I) * (z - c) := by
  simp [complexDiskRotPerm, complexDiskRotIsom, hz]

/-- Outside `Metric.closedBall c r`, `complexDiskRotPerm c r θ` fixes `z`. -/
@[simp, grind =]
theorem complexDiskRotPerm_apply_of_notMem {c : ℂ} {r θ : ℝ} {z : ℂ}
    (hz : z ∉ Metric.closedBall c r) :
    complexDiskRotPerm c r θ z = z := by
  simp [complexDiskRotPerm, hz]

/-- Characterizing formula for `complexDiskRotPerm` at any `z : ℂ`. -/
theorem complexDiskRotPerm_def (c : ℂ) (r θ : ℝ) (z : ℂ) :
    complexDiskRotPerm c r θ z =
      @dite _ (z ∈ Metric.closedBall c r) (Classical.propDecidable _)
        (fun _ ↦ c + Complex.exp (θ * Complex.I) * (z - c)) (fun _ ↦ z) := by
  classical
  by_cases hz : z ∈ Metric.closedBall c r <;> simp [hz]

/-- Left-to-right composition element in `(Equiv.Perm ℂ)ᵐᵒᵖ` rotating `Metric.closedBall c r`
clockwise by `-2π / n`. -/
noncomputable def complexDiskRotGen (c : ℂ) (r : ℝ) (n : ℕ) : (Equiv.Perm ℂ)ᵐᵒᵖ :=
  MulOpposite.op (complexDiskRotPerm c r (-2 * Real.pi / n))

/-- Definitional unfolding of `complexDiskRotGen`. -/
theorem complexDiskRotGen_def (c : ℂ) (r : ℝ) (n : ℕ) :
    complexDiskRotGen c r n = MulOpposite.op (complexDiskRotPerm c r (-2 * Real.pi / n)) := by
  rfl

/-- Inside `Metric.closedBall c r`, `complexDiskRotGen c r n` rotates about `c` by `-2π / n`. -/
@[simp, grind =]
theorem leftOpApply_complexDiskRotGen_of_mem {c : ℂ} {r : ℝ} {n : ℕ} {z : ℂ}
    (hz : z ∈ Metric.closedBall c r) :
    leftOpApply (complexDiskRotGen c r n) z =
      c + Complex.exp ((-2 * Real.pi / n : ℝ) * Complex.I) * (z - c) := by
  simp [complexDiskRotGen_def, leftOpApply_def, hz]

/-- Outside `Metric.closedBall c r`, `complexDiskRotGen c r n` fixes `z`. -/
@[simp, grind =]
theorem leftOpApply_complexDiskRotGen_of_notMem {c : ℂ} {r : ℝ} {n : ℕ} {z : ℂ}
    (hz : z ∉ Metric.closedBall c r) :
    leftOpApply (complexDiskRotGen c r n) z = z := by
  simp [complexDiskRotGen_def, leftOpApply_def, hz]

/-- Multiplicative equivalence `(Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ ≃* (Equiv.Perm ℂ)ᵐᵒᵖ`
induced by conjugation with `planarComplexEquiv`. -/
noncomputable def planarComplexPermOpEquiv :
    (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ ≃* (Equiv.Perm ℂ)ᵐᵒᵖ :=
  MulEquiv.op planarComplexEquiv.toEquiv.permCongrHom

/-- Definitional unfolding of `planarComplexPermOpEquiv`. -/
theorem planarComplexPermOpEquiv_def :
    planarComplexPermOpEquiv = MulEquiv.op planarComplexEquiv.toEquiv.permCongrHom := by
  rfl

/-- `planarComplexPermOpEquiv` intertwines `leftOpApply` with `planarComplexEquiv`. -/
@[grind =]
theorem leftOpApply_planarComplexPermOpEquiv
    (g : (Equiv.Perm (EuclideanSpace ℝ (Fin 2)))ᵐᵒᵖ) (x : EuclideanSpace ℝ (Fin 2)) :
    leftOpApply (planarComplexPermOpEquiv g) (planarComplexEquiv x) =
      planarComplexEquiv (leftOpApply g x) := by
  rw [leftOpApply_def, planarComplexPermOpEquiv_def, leftOpApply_def]
  change planarComplexEquiv (g.unop (planarComplexEquiv.symm (planarComplexEquiv x))) =
    planarComplexEquiv (g.unop x)
  rw [LinearIsometryEquiv.symm_apply_apply]

/-- `planarComplexPermOpEquiv` transports `diskRotGen c r n` to
`complexDiskRotGen (planarComplexEquiv c) r n`. -/
@[simp, grind =]
theorem planarComplexPermOpEquiv_diskRotGen (c : EuclideanSpace ℝ (Fin 2)) (r : ℝ) (n : ℕ) :
    planarComplexPermOpEquiv (diskRotGen c r n) =
      complexDiskRotGen (planarComplexEquiv c) r n := by
  apply ext_leftOpApply
  intro z
  obtain ⟨x, rfl⟩ := planarComplexEquiv.surjective z
  rw [leftOpApply_planarComplexPermOpEquiv]
  have hmem : planarComplexEquiv x ∈ Metric.closedBall (planarComplexEquiv c) r ↔
      x ∈ Metric.closedBall c r := by
    rw [Metric.mem_closedBall, Metric.mem_closedBall, planarComplexEquiv.isometry.dist_eq]
  by_cases hx : x ∈ Metric.closedBall c r
  · have hz : planarComplexEquiv x ∈ Metric.closedBall (planarComplexEquiv c) r := hmem.mpr hx
    rw [leftOpApply_diskRotGen_of_mem hx, leftOpApply_complexDiskRotGen_of_mem hz, map_add,
      planarComplexEquiv_planarRot, map_sub]
  · have hz : planarComplexEquiv x ∉ Metric.closedBall (planarComplexEquiv c) r := hmem.not.mpr hx
    rw [leftOpApply_diskRotGen_of_notMem hx, leftOpApply_complexDiskRotGen_of_notMem hz]

/-- Inside `Metric.closedBall c r`, the integer power `complexDiskRotGen c r n ^ k` rotates about
`c` by `k * (-2π / n)`. -/
theorem leftOpApply_complexDiskRotGen_zpow_of_mem {c : ℂ} {r : ℝ} {n : ℕ} (k : ℤ) {z : ℂ}
    (hz : z ∈ Metric.closedBall c r) :
    leftOpApply (complexDiskRotGen c r n ^ k) z =
      c + Complex.exp ((k * (-2 * Real.pi / n) : ℝ) * Complex.I) * (z - c) := by
  obtain ⟨c₀, rfl⟩ := planarComplexEquiv.surjective c
  obtain ⟨x, rfl⟩ := planarComplexEquiv.surjective z
  have hx : x ∈ Metric.closedBall c₀ r := by
    rwa [Metric.mem_closedBall, ← planarComplexEquiv.isometry.dist_eq, ← Metric.mem_closedBall]
  rw [← planarComplexPermOpEquiv_diskRotGen, ← map_zpow, leftOpApply_planarComplexPermOpEquiv,
    leftOpApply_diskRotGen_zpow_of_mem k hx, map_add, planarComplexEquiv_planarRot, map_sub]

/-- Outside `Metric.closedBall c r`, the integer power `complexDiskRotGen c r n ^ k` fixes `z`. -/
theorem leftOpApply_complexDiskRotGen_zpow_of_notMem {c : ℂ} {r : ℝ} {n : ℕ} (k : ℤ) {z : ℂ}
    (hz : z ∉ Metric.closedBall c r) :
    leftOpApply (complexDiskRotGen c r n ^ k) z = z := by
  obtain ⟨c₀, rfl⟩ := planarComplexEquiv.surjective c
  obtain ⟨x, rfl⟩ := planarComplexEquiv.surjective z
  have hx : x ∉ Metric.closedBall c₀ r := by
    rwa [Metric.mem_closedBall, ← planarComplexEquiv.isometry.dist_eq, ← Metric.mem_closedBall]
  rw [← planarComplexPermOpEquiv_diskRotGen, ← map_zpow, leftOpApply_planarComplexPermOpEquiv,
    leftOpApply_diskRotGen_zpow_of_notMem k hx]

/-- The `n`-th power of `complexDiskRotGen c r n` equals `1` for every `n : ℕ`. -/
@[simp, grind =]
theorem complexDiskRotGen_pow_self (c : ℂ) (r : ℝ) (n : ℕ) :
    complexDiskRotGen c r n ^ n = 1 := by
  obtain ⟨c₀, rfl⟩ := planarComplexEquiv.surjective c
  rw [← planarComplexPermOpEquiv_diskRotGen, ← map_pow, diskRotGen_pow_self, map_one]

/-- Left-disk rotation generator in `ℂ`, centered at `-1` with radius `r₁` and order `n₁`. -/
noncomputable def complexLeftGen (r₁ : ℝ) (n₁ : ℕ) : (Equiv.Perm ℂ)ᵐᵒᵖ :=
  complexDiskRotGen (-1) r₁ n₁

/-- Definitional unfolding of `complexLeftGen`. -/
theorem complexLeftGen_def (r₁ : ℝ) (n₁ : ℕ) :
    complexLeftGen r₁ n₁ = complexDiskRotGen (-1) r₁ n₁ := by
  rfl

/-- Inside `Metric.closedBall (-1) r₁`, `complexLeftGen r₁ n₁` rotates about `-1` by `-2π / n₁`. -/
@[simp, grind =]
theorem leftOpApply_complexLeftGen_of_mem {r₁ : ℝ} {n₁ : ℕ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (-1 : ℂ) r₁) :
    leftOpApply (complexLeftGen r₁ n₁) z =
      -1 + Complex.exp ((-2 * Real.pi / n₁ : ℝ) * Complex.I) * (z - (-1)) := by
  exact leftOpApply_complexDiskRotGen_of_mem hz

/-- Outside `Metric.closedBall (-1) r₁`, `complexLeftGen r₁ n₁` fixes `z`. -/
@[simp, grind =]
theorem leftOpApply_complexLeftGen_of_notMem {r₁ : ℝ} {n₁ : ℕ} {z : ℂ}
    (hz : z ∉ Metric.closedBall (-1 : ℂ) r₁) :
    leftOpApply (complexLeftGen r₁ n₁) z = z := by
  exact leftOpApply_complexDiskRotGen_of_notMem hz

/-- Inside `Metric.closedBall (-1) r₁`, `complexLeftGen r₁ n₁ ^ k` rotates about `-1` by
`k * (-2π / n₁)`. -/
theorem leftOpApply_complexLeftGen_zpow_of_mem {r₁ : ℝ} {n₁ : ℕ} (k : ℤ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (-1 : ℂ) r₁) :
    leftOpApply (complexLeftGen r₁ n₁ ^ k) z =
      -1 + Complex.exp ((k * (-2 * Real.pi / n₁) : ℝ) * Complex.I) * (z - (-1)) := by
  exact leftOpApply_complexDiskRotGen_zpow_of_mem k hz

/-- Outside `Metric.closedBall (-1) r₁`, `complexLeftGen r₁ n₁ ^ k` fixes `z`. -/
theorem leftOpApply_complexLeftGen_zpow_of_notMem {r₁ : ℝ} {n₁ : ℕ} (k : ℤ) {z : ℂ}
    (hz : z ∉ Metric.closedBall (-1 : ℂ) r₁) :
    leftOpApply (complexLeftGen r₁ n₁ ^ k) z = z := by
  exact leftOpApply_complexDiskRotGen_zpow_of_notMem k hz

/-- The `n₁`-th power of `complexLeftGen r₁ n₁` equals `1`. -/
@[simp, grind =]
theorem complexLeftGen_pow_self (r₁ : ℝ) (n₁ : ℕ) :
    complexLeftGen r₁ n₁ ^ n₁ = 1 := by
  exact complexDiskRotGen_pow_self (-1) r₁ n₁

/-- Right-disk rotation generator in `ℂ`, centered at `1` with radius `r₂` and order `n₂`. -/
noncomputable def complexRightGen (r₂ : ℝ) (n₂ : ℕ) : (Equiv.Perm ℂ)ᵐᵒᵖ :=
  complexDiskRotGen 1 r₂ n₂

/-- Definitional unfolding of `complexRightGen`. -/
theorem complexRightGen_def (r₂ : ℝ) (n₂ : ℕ) :
    complexRightGen r₂ n₂ = complexDiskRotGen 1 r₂ n₂ := by
  rfl

/-- Inside `Metric.closedBall 1 r₂`, `complexRightGen r₂ n₂` rotates about `1` by `-2π / n₂`. -/
@[simp, grind =]
theorem leftOpApply_complexRightGen_of_mem {r₂ : ℝ} {n₂ : ℕ} {z : ℂ}
    (hz : z ∈ Metric.closedBall (1 : ℂ) r₂) :
    leftOpApply (complexRightGen r₂ n₂) z =
      1 + Complex.exp ((-2 * Real.pi / n₂ : ℝ) * Complex.I) * (z - 1) := by
  exact leftOpApply_complexDiskRotGen_of_mem hz

/-- Outside `Metric.closedBall 1 r₂`, `complexRightGen r₂ n₂` fixes `z`. -/
@[simp, grind =]
theorem leftOpApply_complexRightGen_of_notMem {r₂ : ℝ} {n₂ : ℕ} {z : ℂ}
    (hz : z ∉ Metric.closedBall (1 : ℂ) r₂) :
    leftOpApply (complexRightGen r₂ n₂) z = z := by
  exact leftOpApply_complexDiskRotGen_of_notMem hz

/-- Inside `Metric.closedBall 1 r₂`, `complexRightGen r₂ n₂ ^ k` rotates about `1` by
`k * (-2π / n₂)`. -/
theorem leftOpApply_complexRightGen_zpow_of_mem {r₂ : ℝ} {n₂ : ℕ} (k : ℤ) {z : ℂ}
    (hz : z ∈ Metric.closedBall (1 : ℂ) r₂) :
    leftOpApply (complexRightGen r₂ n₂ ^ k) z =
      1 + Complex.exp ((k * (-2 * Real.pi / n₂) : ℝ) * Complex.I) * (z - 1) := by
  exact leftOpApply_complexDiskRotGen_zpow_of_mem k hz

/-- Outside `Metric.closedBall 1 r₂`, `complexRightGen r₂ n₂ ^ k` fixes `z`. -/
theorem leftOpApply_complexRightGen_zpow_of_notMem {r₂ : ℝ} {n₂ : ℕ} (k : ℤ) {z : ℂ}
    (hz : z ∉ Metric.closedBall (1 : ℂ) r₂) :
    leftOpApply (complexRightGen r₂ n₂ ^ k) z = z := by
  exact leftOpApply_complexDiskRotGen_zpow_of_notMem k hz

/-- The `n₂`-th power of `complexRightGen r₂ n₂` equals `1`. -/
@[simp, grind =]
theorem complexRightGen_pow_self (r₂ : ℝ) (n₂ : ℕ) :
    complexRightGen r₂ n₂ ^ n₂ = 1 := by
  exact complexDiskRotGen_pow_self 1 r₂ n₂

/-- `planarComplexPermOpEquiv` sends `twoDiskLeftGen r₁ n₁` to `complexLeftGen r₁ n₁`. -/
@[simp, grind =]
theorem planarComplexPermOpEquiv_twoDiskLeftGen (r₁ : ℝ) (n₁ : ℕ) :
    planarComplexPermOpEquiv (twoDiskLeftGen r₁ n₁) = complexLeftGen r₁ n₁ := by
  simp [twoDiskLeftGen_def, complexLeftGen_def]

/-- `planarComplexPermOpEquiv` sends `twoDiskRightGen r₂ n₂` to `complexRightGen r₂ n₂`. -/
@[simp, grind =]
theorem planarComplexPermOpEquiv_twoDiskRightGen (r₂ : ℝ) (n₂ : ℕ) :
    planarComplexPermOpEquiv (twoDiskRightGen r₂ n₂) = complexRightGen r₂ n₂ := by
  simp [twoDiskRightGen_def, complexRightGen_def]

/-- Complex-plane model of the two-disk compound symmetry group $GG_{n_1, n_2}(r_1, r_2)$. -/
noncomputable def twoDiskGroupComplex (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) : Subgroup ((Equiv.Perm ℂ)ᵐᵒᵖ) :=
  Subgroup.closure {complexLeftGen r₁ n₁, complexRightGen r₂ n₂}

/-- Definitional unfolding of `twoDiskGroupComplex`. -/
theorem twoDiskGroupComplex_def (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    twoDiskGroupComplex n₁ n₂ r₁ r₂ =
      Subgroup.closure {complexLeftGen r₁ n₁, complexRightGen r₂ n₂} := by
  rfl

/-- The complex left generator belongs to `twoDiskGroupComplex n₁ n₂ r₁ r₂`. -/
theorem complexLeftGen_mem (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    complexLeftGen r₁ n₁ ∈ twoDiskGroupComplex n₁ n₂ r₁ r₂ := by
  exact Subgroup.subset_closure (by simp)

/-- The complex right generator belongs to `twoDiskGroupComplex n₁ n₂ r₁ r₂`. -/
theorem complexRightGen_mem (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    complexRightGen r₂ n₂ ∈ twoDiskGroupComplex n₁ n₂ r₁ r₂ := by
  exact Subgroup.subset_closure (by simp)

/-- Complex-plane orbit of `z : ℂ` under `twoDiskGroupComplex n₁ n₂ r₁ r₂`. -/
noncomputable def twoDiskOrbitComplex (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) (z : ℂ) : Set ℂ :=
  leftOpOrbit (twoDiskGroupComplex n₁ n₂ r₁ r₂) z

/-- Definitional unfolding of `twoDiskOrbitComplex`. -/
theorem twoDiskOrbitComplex_def (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) (z : ℂ) :
    twoDiskOrbitComplex n₁ n₂ r₁ r₂ z = leftOpOrbit (twoDiskGroupComplex n₁ n₂ r₁ r₂) z := by
  rfl

/-- Membership characterization for `twoDiskOrbitComplex`. -/
@[simp, grind =]
theorem mem_twoDiskOrbitComplex_iff {n₁ n₂ : ℕ} {r₁ r₂ : ℝ} {z w : ℂ} :
    w ∈ twoDiskOrbitComplex n₁ n₂ r₁ r₂ z ↔
      ∃ g ∈ twoDiskGroupComplex n₁ n₂ r₁ r₂, leftOpApply g z = w := by
  rw [twoDiskOrbitComplex_def, mem_leftOpOrbit_iff]

/-- Mapping `twoDiskGroup n₁ n₂ r₁ r₂` along `planarComplexPermOpEquiv` yields
`twoDiskGroupComplex n₁ n₂ r₁ r₂`. -/
theorem map_twoDiskGroup_planarComplexPermOpEquiv (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    (twoDiskGroup n₁ n₂ r₁ r₂).map planarComplexPermOpEquiv.toMonoidHom =
      twoDiskGroupComplex n₁ n₂ r₁ r₂ := by
  rw [twoDiskGroup_def, MonoidHom.map_closure, Set.image_pair]
  simp [twoDiskGroupComplex_def]

/-- Canonical group isomorphism `twoDiskGroup n₁ n₂ r₁ r₂ ≃* twoDiskGroupComplex n₁ n₂ r₁ r₂`
induced by `planarComplexPermOpEquiv`. -/
noncomputable def twoDiskGroupMulEquivComplex (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    twoDiskGroup n₁ n₂ r₁ r₂ ≃* twoDiskGroupComplex n₁ n₂ r₁ r₂ :=
  (planarComplexPermOpEquiv.subgroupMap (twoDiskGroup n₁ n₂ r₁ r₂)).trans
    (MulEquiv.subgroupCongr (map_twoDiskGroup_planarComplexPermOpEquiv n₁ n₂ r₁ r₂))

/-- Definitional unfolding of `twoDiskGroupMulEquivComplex`. -/
theorem twoDiskGroupMulEquivComplex_def (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    twoDiskGroupMulEquivComplex n₁ n₂ r₁ r₂ =
      (planarComplexPermOpEquiv.subgroupMap (twoDiskGroup n₁ n₂ r₁ r₂)).trans
        (MulEquiv.subgroupCongr (map_twoDiskGroup_planarComplexPermOpEquiv n₁ n₂ r₁ r₂)) := by
  rfl

/-- Coercion formula for `twoDiskGroupMulEquivComplex`. -/
@[simp, grind =]
theorem coe_twoDiskGroupMulEquivComplex_apply (n₁ n₂ : ℕ) (r₁ r₂ : ℝ)
    (g : twoDiskGroup n₁ n₂ r₁ r₂) :
    (twoDiskGroupMulEquivComplex n₁ n₂ r₁ r₂ g : (Equiv.Perm ℂ)ᵐᵒᵖ) =
      planarComplexPermOpEquiv g := by
  rfl

/-- `planarComplexEquiv` maps `twoDiskOrbit n₁ n₂ r₁ r₂ x` onto
`twoDiskOrbitComplex n₁ n₂ r₁ r₂ (planarComplexEquiv x)`. -/
theorem planarComplexEquiv_image_twoDiskOrbit (n₁ n₂ : ℕ) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    planarComplexEquiv '' twoDiskOrbit n₁ n₂ r₁ r₂ x =
      twoDiskOrbitComplex n₁ n₂ r₁ r₂ (planarComplexEquiv x) := by
  ext z
  simp only [Set.mem_image, mem_twoDiskOrbit_iff, mem_twoDiskOrbitComplex_iff]
  constructor
  · rintro ⟨y, ⟨g, hg, rfl⟩, rfl⟩
    refine ⟨planarComplexPermOpEquiv g, ?_, leftOpApply_planarComplexPermOpEquiv g x⟩
    rw [← map_twoDiskGroup_planarComplexPermOpEquiv]
    exact Subgroup.mem_map_of_mem _ hg
  · rintro ⟨g', hg', rfl⟩
    rw [← map_twoDiskGroup_planarComplexPermOpEquiv] at hg'
    rcases Subgroup.mem_map.mp hg' with ⟨g, hg, rfl⟩
    exact ⟨leftOpApply g x, ⟨g, hg, rfl⟩, (leftOpApply_planarComplexPermOpEquiv g x).symm⟩

/-- `twoDiskOrbit n₁ n₂ r₁ r₂ x` is infinite if and only if its complex counterpart
`twoDiskOrbitComplex n₁ n₂ r₁ r₂ (planarComplexEquiv x)` is infinite. -/
theorem infinite_twoDiskOrbit_iff_complex (n₁ n₂ : ℕ) (r₁ r₂ : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    (twoDiskOrbit n₁ n₂ r₁ r₂ x).Infinite ↔
      (twoDiskOrbitComplex n₁ n₂ r₁ r₂ (planarComplexEquiv x)).Infinite := by
  rw [← planarComplexEquiv_image_twoDiskOrbit,
    Set.infinite_image_iff planarComplexEquiv.injective.injOn]

/-- `twoDiskGroup n₁ n₂ r₁ r₂` is infinite if and only if `twoDiskGroupComplex n₁ n₂ r₁ r₂` is
infinite. -/
theorem infinite_twoDiskGroup_iff_complex (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    Infinite (twoDiskGroup n₁ n₂ r₁ r₂) ↔ Infinite (twoDiskGroupComplex n₁ n₂ r₁ r₂) := by
  exact (twoDiskGroupMulEquivComplex n₁ n₂ r₁ r₂).toEquiv.infinite_iff

/-- `twoDiskGroup n₁ n₂ r₁ r₂` is finite if and only if `twoDiskGroupComplex n₁ n₂ r₁ r₂` is
finite. -/
theorem finite_twoDiskGroup_iff_complex (n₁ n₂ : ℕ) (r₁ r₂ : ℝ) :
    Finite (twoDiskGroup n₁ n₂ r₁ r₂) ↔ Finite (twoDiskGroupComplex n₁ n₂ r₁ r₂) := by
  exact (twoDiskGroupMulEquivComplex n₁ n₂ r₁ r₂).toEquiv.finite_iff

end ComplexModel

end Papers.arxiv_2302_12950
