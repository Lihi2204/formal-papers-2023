module

public import Papers.arxiv_2307_00961.Defs

/-!
# Concrete 3-Hom-Lie Algebra Witnesses and Definition 2.2 Counterexample

Provides a genuine non-abelian 4-dimensional regular 3-Hom-Lie algebra `detThreeHomLie K a b c`
over any commutative ring `K` (with diagonal twisting automorphism `diag(a, b, c, a * b * c)`),
alongside a concrete counterexample refuting the misprinted Hom-Leibniz identity in Definition 2.2
of `arXiv:2307.00961v1`.

## Main declarations

- `det3Coord`, `detBracket4`, `diagTwist4`: the alternating
  determinant ternary bracket and diagonal twist on `Fin 4 → K`.
- `detThreeHomLie`: non-abelian 4-dimensional 3-Hom-Lie algebra on `Fin 4 → K`.
- `detThreeHomLie_isRegular`, `detThreeHomLie_nontrivial_bracket`:
  regularity for unit parameters and nontriviality of the ternary bracket.
- `not_literal_homLeibniz_misprint`: refutation of the misprinted Hom-Leibniz identity
  `[α(x), [y, z]] = [[x, y], α(z)] + [α(y), [x, y]]` from Definition 2.2 on `aff₁(ℚ)`.

## Source correspondence

- `main.tex` (Section 2):
  - Definition 2.1 (lines 138–146): `detThreeHomLie`, `detThreeHomLie_isRegular`,
    `detThreeHomLie_nontrivial_bracket`.
  - Definition 2.2 (lines 154–163): `not_literal_homLeibniz_misprint`.
-/

public section

namespace Papers.arxiv_2307_00961

universe u

section Witness

variable (K : Type u) [CommRing K]

/-- Explicit 3-by-3 determinant formula on the first three coordinates of three vectors in
`Fin 4 → K`. -/
def det3Coord (x y z : Fin 4 → K) : K :=
  x 0 * (y 1 * z 2 - y 2 * z 1) -
  x 1 * (y 0 * z 2 - y 2 * z 0) +
  x 2 * (y 0 * z 1 - y 1 * z 0)

/-- The alternating ternary determinant bracket on `Fin 4 → K` sending `(x, y, z)` to
`det(x_{0..2}, y_{0..2}, z_{0..2}) • e₃`. -/
def detBracket4 : (Fin 4 → K) [⋀^Fin 3]→ₗ[K] (Fin 4 → K) where
  toFun v := Pi.single 3 (det3Coord K (v 0) (v 1) (v 2))
  map_update_add' := by
    intro inst v i x y
    have h01 : (0 : Fin 3) ≠ 1 := by intro h; exact (by omega : 0 ≠ 1) (congrArg Fin.val h)
    have h02 : (0 : Fin 3) ≠ 2 := by intro h; exact (by omega : 0 ≠ 2) (congrArg Fin.val h)
    have h10 : (1 : Fin 3) ≠ 0 := h01.symm
    have h12 : (1 : Fin 3) ≠ 2 := by intro h; exact (by omega : 1 ≠ 2) (congrArg Fin.val h)
    have h20 : (2 : Fin 3) ≠ 0 := h02.symm
    have h21 : (2 : Fin 3) ≠ 1 := h12.symm
    fin_cases i
    · ext k
      simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        Function.update_of_ne h20, Pi.add_apply, Pi.single_apply, det3Coord]
      split_ifs <;> ring
    · ext k
      simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h21, Pi.add_apply, Pi.single_apply, det3Coord]
      split_ifs <;> ring
    · ext k
      simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12, Pi.add_apply, Pi.single_apply, det3Coord]
      split_ifs <;> ring
  map_update_smul' := by
    intro inst v i c x
    have h01 : (0 : Fin 3) ≠ 1 := by intro h; exact (by omega : 0 ≠ 1) (congrArg Fin.val h)
    have h02 : (0 : Fin 3) ≠ 2 := by intro h; exact (by omega : 0 ≠ 2) (congrArg Fin.val h)
    have h10 : (1 : Fin 3) ≠ 0 := h01.symm
    have h12 : (1 : Fin 3) ≠ 2 := by intro h; exact (by omega : 1 ≠ 2) (congrArg Fin.val h)
    have h20 : (2 : Fin 3) ≠ 0 := h02.symm
    have h21 : (2 : Fin 3) ≠ 1 := h12.symm
    fin_cases i
    · ext k
      simp only [Fin.zero_eta, Function.update_self, Function.update_of_ne h10,
        Function.update_of_ne h20, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Pi.single_apply, det3Coord]
      split_ifs <;> ring
    · ext k
      simp only [Fin.mk_one, Function.update_self, Function.update_of_ne h01,
        Function.update_of_ne h21, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Pi.single_apply, det3Coord]
      split_ifs <;> ring
    · ext k
      simp only [Fin.reduceFinMk, Function.update_self, Function.update_of_ne h02,
        Function.update_of_ne h12, Pi.smul_apply, smul_eq_mul, RingHom.id_apply,
        Pi.single_apply, det3Coord]
      split_ifs <;> ring
  map_eq_zero_of_eq' v i j hij hne := by
    fin_cases i <;> fin_cases j
    · exact (hne rfl).elim
    · simp only [Fin.zero_eta, Fin.mk_one] at hij
      ext k; simp only [Pi.single_apply, Pi.zero_apply, det3Coord, hij]; split_ifs <;> ring
    · simp only [Fin.zero_eta, Fin.reduceFinMk] at hij
      ext k; simp only [Pi.single_apply, Pi.zero_apply, det3Coord, hij]; split_ifs <;> ring
    · simp only [Fin.zero_eta, Fin.mk_one] at hij
      ext k; simp only [Pi.single_apply, Pi.zero_apply, det3Coord, hij]; split_ifs <;> ring
    · exact (hne rfl).elim
    · simp only [Fin.mk_one, Fin.reduceFinMk] at hij
      ext k; simp only [Pi.single_apply, Pi.zero_apply, det3Coord, hij]; split_ifs <;> ring
    · simp only [Fin.zero_eta, Fin.reduceFinMk] at hij
      ext k; simp only [Pi.single_apply, Pi.zero_apply, det3Coord, hij]; split_ifs <;> ring
    · simp only [Fin.mk_one, Fin.reduceFinMk] at hij
      ext k; simp only [Pi.single_apply, Pi.zero_apply, det3Coord, hij]; split_ifs <;> ring
    · exact (hne rfl).elim

lemma detBracket4_apply (x y z : Fin 4 → K) (k : Fin 4) :
    alt3 (detBracket4 K) x y z k = if k = 3 then det3Coord K x y z else 0 := by
  change (Pi.single 3 (det3Coord K (![x, y, z] 0) (![x, y, z] 1) (![x, y, z] 2)) : Fin 4 → K) k = _
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
    Matrix.head_cons, Pi.single_apply]

/-- The diagonal twist endomorphism `diag(a, b, c, a * b * c)` on `Fin 4 → K`. -/
def diagTwist4 (a b c : K) : (Fin 4 → K) →ₗ[K] (Fin 4 → K) where
  toFun x k :=
    match k with
    | 0 => a * x 0
    | 1 => b * x 1
    | 2 => c * x 2
    | 3 => a * b * c * x 3
  map_add' x y := by ext i; fin_cases i <;> simp [mul_add]
  map_smul' r x := by ext i; fin_cases i <;> simp [mul_left_comm, mul_assoc]

@[simp]
lemma diagTwist4_zero (a b c : K) (x : Fin 4 → K) : diagTwist4 K a b c x 0 = a * x 0 := by rfl

@[simp]
lemma diagTwist4_one (a b c : K) (x : Fin 4 → K) : diagTwist4 K a b c x 1 = b * x 1 := by rfl

@[simp]
lemma diagTwist4_two (a b c : K) (x : Fin 4 → K) : diagTwist4 K a b c x 2 = c * x 2 := by rfl

@[simp]
lemma diagTwist4_three (a b c : K) (x : Fin 4 → K) :
    diagTwist4 K a b c x 3 = a * b * c * x 3 := by rfl

private lemma det3Coord_diagTwist4 (a b c : K) (x y z : Fin 4 → K) :
    det3Coord K (diagTwist4 K a b c x) (diagTwist4 K a b c y) (diagTwist4 K a b c z) =
      a * b * c * det3Coord K x y z := by
  simp only [det3Coord, diagTwist4_zero, diagTwist4_one, diagTwist4_two]
  ring

private lemma detBracket4_nested_eq_zero (p q r s t : Fin 4 → K) :
    alt3 (detBracket4 K) (alt3 (detBracket4 K) p q r) s t = 0 := by
  ext k
  rw [detBracket4_apply]
  split_ifs
  · simp [det3Coord, detBracket4_apply]
  · rfl

/-- A genuine non-abelian 4-dimensional 3-Hom-Lie algebra on `Fin 4 → K` with bracket
`[x, y, z] = det(x_{0..2}, y_{0..2}, z_{0..2}) • e₃` and diagonal twist
`α = diag(a, b, c, a * b * c)`. -/
def detThreeHomLie (a b c : K) : ThreeHomLieAlgebra K (Fin 4 → K) where
  bracket := detBracket4 K
  twist := diagTwist4 K a b c
  map_bracket := fun x y z ↦ by
    ext k
    fin_cases k
    · simp [detBracket4_apply]
    · simp [detBracket4_apply]
    · simp [detBracket4_apply]
    · simp only [Fin.reduceFinMk, diagTwist4_three, detBracket4_apply, ↓reduceIte,
        det3Coord_diagTwist4]
  homFilippovJacobi := fun u v x y z ↦ by
    have h1 : alt3 (detBracket4 K) (diagTwist4 K a b c u) (diagTwist4 K a b c v)
        (alt3 (detBracket4 K) x y z) = 0 := by
      rw [← alt3_cycle_right]
      exact detBracket4_nested_eq_zero K x y z _ _
    have h2 : alt3 (detBracket4 K) (alt3 (detBracket4 K) u v x)
        (diagTwist4 K a b c y) (diagTwist4 K a b c z) = 0 :=
      detBracket4_nested_eq_zero K u v x _ _
    have h3 : alt3 (detBracket4 K) (diagTwist4 K a b c x)
        (alt3 (detBracket4 K) u v y) (diagTwist4 K a b c z) = 0 := by
      rw [← alt3_cycle_left]
      exact detBracket4_nested_eq_zero K u v y _ _
    have h4 : alt3 (detBracket4 K) (diagTwist4 K a b c x) (diagTwist4 K a b c y)
        (alt3 (detBracket4 K) u v z) = 0 := by
      rw [← alt3_cycle_right]
      exact detBracket4_nested_eq_zero K u v z _ _
    rw [h1, h2, h3, h4, add_zero, add_zero]

lemma det3Coord_def (x y z : Fin 4 → K) :
    det3Coord K x y z =
      x 0 * (y 1 * z 2 - y 2 * z 1) -
      x 1 * (y 0 * z 2 - y 2 * z 0) +
      x 2 * (y 0 * z 1 - y 1 * z 0) := by rfl

@[simp]
lemma detThreeHomLie_twist (a b c : K) :
    (detThreeHomLie K a b c).twist = diagTwist4 K a b c := by rfl

@[simp]
lemma detThreeHomLie_bracket (a b c : K) :
    (detThreeHomLie K a b c).bracket = detBracket4 K := by rfl

@[simp]
lemma detThreeHomLie_br_apply (a b c : K) (x y z : Fin 4 → K) (k : Fin 4) :
    (detThreeHomLie K a b c).br x y z k = if k = 3 then det3Coord K x y z else 0 :=
  detBracket4_apply K x y z k

/-- `detThreeHomLie` is regular whenever `a`, `b`, `c` are units in `K`. -/
lemma detThreeHomLie_isRegular {a b c : K} (ha : IsUnit a) (hb : IsUnit b) (hc : IsUnit c) :
    (detThreeHomLie K a b c).IsRegular := by
  obtain ⟨ua, rfl⟩ := ha
  obtain ⟨ub, rfl⟩ := hb
  obtain ⟨uc, rfl⟩ := hc
  rw [ThreeHomLieAlgebra.isRegular_iff]
  refine Function.bijective_iff_has_inverse.mpr
    ⟨diagTwist4 K (↑(ua⁻¹) : K) (↑(ub⁻¹) : K) (↑(uc⁻¹) : K), ?_, ?_⟩
  · intro x
    ext i
    fin_cases i
    · change (↑(ua⁻¹) : K) * ((ua : K) * x 0) = x 0
      rw [← mul_assoc, Units.inv_mul, one_mul]
    · change (↑(ub⁻¹) : K) * ((ub : K) * x 1) = x 1
      rw [← mul_assoc, Units.inv_mul, one_mul]
    · change (↑(uc⁻¹) : K) * ((uc : K) * x 2) = x 2
      rw [← mul_assoc, Units.inv_mul, one_mul]
    · change (↑(ua⁻¹) : K) * (↑(ub⁻¹) : K) * (↑(uc⁻¹) : K) *
        ((ua : K) * (ub : K) * (uc : K) * x 3) = x 3
      calc
        (↑(ua⁻¹) : K) * (↑(ub⁻¹) : K) * (↑(uc⁻¹) : K) *
            ((ua : K) * (ub : K) * (uc : K) * x 3)
            = ((↑(ua⁻¹) : K) * (ua : K)) * ((↑(ub⁻¹) : K) * (ub : K)) *
                ((↑(uc⁻¹) : K) * (uc : K)) * x 3 := by ring
        _ = x 3 := by simp
  · intro x
    ext i
    fin_cases i
    · change (ua : K) * ((↑(ua⁻¹) : K) * x 0) = x 0
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · change (ub : K) * ((↑(ub⁻¹) : K) * x 1) = x 1
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · change (uc : K) * ((↑(uc⁻¹) : K) * x 2) = x 2
      rw [← mul_assoc, Units.mul_inv, one_mul]
    · change (ua : K) * (ub : K) * (uc : K) *
        ((↑(ua⁻¹) : K) * (↑(ub⁻¹) : K) * (↑(uc⁻¹) : K) * x 3) = x 3
      calc
        (ua : K) * (ub : K) * (uc : K) *
            ((↑(ua⁻¹) : K) * (↑(ub⁻¹) : K) * (↑(uc⁻¹) : K) * x 3)
            = ((ua : K) * (↑(ua⁻¹) : K)) * ((ub : K) * (↑(ub⁻¹) : K)) *
                ((uc : K) * (↑(uc⁻¹) : K)) * x 3 := by ring
        _ = x 3 := by simp

/-- `detThreeHomLie` has a nonzero ternary bracket over any nontrivial commutative ring. -/
lemma detThreeHomLie_nontrivial_bracket [Nontrivial K] (a b c : K) :
    (detThreeHomLie K a b c).br (Pi.single 0 1) (Pi.single 1 1) (Pi.single 2 1) ≠ 0 := by
  intro h
  have h3 := congrFun h 3
  rw [ThreeHomLieAlgebra.br_def, detThreeHomLie_bracket, ← alt3_def, detBracket4_apply] at h3
  simp only [↓reduceIte, det3Coord, Pi.zero_apply, Pi.single_apply] at h3
  norm_num at h3

/-- Refutation of the variant identity `[α(x), [y, z]] = [[x, y], α(z)] + [α(y), [x, y]]`
(with `[x, y]` in place of `[x, z]` in the final term) on the 2-dimensional non-abelian Lie
algebra `aff₁(ℚ)` (with `α = id`), a genuine Hom-Leibniz algebra over `ℚ`. -/
theorem not_literal_homLeibniz_misprint :
    ∃ (H : HomLeibnizAlgebra ℚ (Fin 2 → ℚ)) (x y z : Fin 2 → ℚ),
      H.bracket (H.twist x) (H.bracket y z) ≠
        H.bracket (H.bracket x y) (H.twist z) + H.bracket (H.twist y) (H.bracket x y) := by
  let br : (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) →ₗ[ℚ] (Fin 2 → ℚ) :=
    { toFun := fun u ↦
        { toFun := fun v ↦ ![0, u 0 * v 1 - u 1 * v 0]
          map_add' := fun v w ↦ by
            ext i; fin_cases i
            · simp
            · simp; ring
          map_smul' := fun c v ↦ by
            ext i; fin_cases i
            · simp
            · simp; ring }
      map_add' := fun u w ↦ by
        ext v i; fin_cases i
        · simp
        · simp; ring
      map_smul' := fun c u ↦ by
        ext v i; fin_cases i
        · simp
        · simp; ring }
  let H : HomLeibnizAlgebra ℚ (Fin 2 → ℚ) :=
    { bracket := br
      twist := LinearMap.id
      map_bracket := fun _ _ ↦ rfl
      homLeibniz := fun x y z ↦ by
        ext i; fin_cases i
        · simp [br]
        · simp [br]; ring }
  refine ⟨H, ![0, 1], ![1, 0], ![0, 1], ?_⟩
  intro h
  have h1 := congrFun h 1
  simp [H, br] at h1

end Witness

end Papers.arxiv_2307_00961
