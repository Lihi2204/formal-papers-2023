module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Emmanuel Breuillard, "An exposition of
   Jordan's original proof of his theorem on finite subgroups of $\GL_n(\C)$", arXiv:2305.00722,
   https://arxiv.org/abs/2305.00722. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_00722.SO3Diophantine
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Canonical Finite Subgroups of $\mathrm{SO}_3(\mathbb{R})$ and Frame Helpers

This module extracts the explicit canonical subgroups of $\mathrm{SO}_3(\mathbb{R})$
(`cyclicSO3`, `dihedralSO3`, `tetrahedralSO3`, `octahedralSO3`, `icosahedralSO3`, and
`SO3FiniteType.subgroup`), their basic generator and inclusion properties, and orthonormal
frame constructors (`unitVecOfAxis`, `cross3`, `so3OfUnitPair`, `exists_unit_orth`,
`so3_eq_rotZ_of_mulVec_e2`, `so3_eq_flipX_of_mulVec`) for proving $\mathrm{SO}_3(\mathbb{R})$-
conjugacy in Klein's classification.

## Main definitions

- `mkSO3`, `rotZ`, `flipX`: rotation and half-turn constructors in $\mathrm{SO}_3(\mathbb{R})$.
- `cyclicSO3`, `dihedralSO3`, `tetrahedralSO3`, `octahedralSO3`, `icosahedralSO3`: explicit
  canonical realizations of the finite subgroup families in `SO3FiniteType`.
- `SO3FiniteType.subgroup`: map sending `t : SO3FiniteType` to its canonical subgroup of `SO3`.
- `icoS0`: distinguished element connecting `tetrahedralSO3` and `icosahedralSO3`.
- `cross3`, `so3OfUnitPair`: right-handed orthonormal frame constructor in
  $\mathrm{SO}_3(\mathbb{R})$.

## Main results

- `orderOf_rotZ_two_pi_div`, `nat_card_cyclicSO3`, `nat_card_dihedralSO3_ge`,
  `finite_cyclicSO3`, `finite_dihedralSO3`: generator orders, finiteness, and cardinalities.
- `icoPhi_sq`, `icoPsi_sq`, `icoPhi_mul_psi`, `sqrt5_sq`, `sqrt5_cube`, `icoRot3_cube`,
  `octFlipZ_mul_icoRot3_pow5`: golden-ratio and icosahedral generator identities.
- `tetrahedralSO3_le_icosahedralSO3`, `icoS0_not_mem_tetrahedralSO3`: embedding of $A_4$ into
  $A_5$ via `icoS0`.
- `unitVecOfAxis`, `exists_unit_orth`, `so3_eq_rotZ_of_mulVec_e2`, `so3_eq_flipX_of_mulVec`:
  orthonormal frame normalization and axis-based identification lemmas.

## Source correspondence

- `main.tex` (`\label{sec5}`, lines 496–548).
-/

public section

namespace Papers.arxiv_2305_00722

open scoped BigOperators Matrix

/-! ### Section 1: Orthogonal Matrix Constructors and Standard Rotations -/

/-- Construct an element of $\mathrm{SO}_3(\mathbb{R})$ from an orthogonal matrix of determinant
$1$. -/
@[expose] noncomputable def mkSO3 (M : Matrix (Fin 3) (Fin 3) ℝ)
    (horth : Mᵀ * M = 1) (hdet : M.det = 1) : SO3 :=
  ⟨M, Matrix.mem_specialOrthogonalGroup_iff.mpr
    ⟨(Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mpr horth, hdet⟩⟩

/-- For `A : SO3`, `A.1ᵀ * A.1 = 1`. -/
theorem so3_mul_transpose (A : SO3) : A.1ᵀ * A.1 = 1 :=
  (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp
    (Matrix.mem_specialOrthogonalGroup_iff.mp A.2).1

/-- For `A : SO3`, the underlying matrix of `A⁻¹` is the transpose `A.1ᵀ`. -/
theorem so3_inv_val (A : SO3) : A⁻¹.1 = A.1ᵀ := rfl

/-- Rotation around the $z$-axis by angle $\theta$ in $\mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def rotZ (θ : ℝ) : SO3 :=
  mkSO3 !![Real.cos θ, -Real.sin θ, 0; Real.sin θ, Real.cos θ, 0; 0, 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;>
          simp [Matrix.mul_apply, Fin.sum_univ_three] <;>
          nlinarith [Real.cos_sq_add_sin_sq θ])
    (by simp [Matrix.det_fin_three]; nlinarith [Real.cos_sq_add_sin_sq θ])

/-- Rotation around the $z$-axis by $0$ is the identity. -/
theorem rotZ_zero : rotZ 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ, mkSO3]

/-- Composition of $z$-rotations adds angles. -/
theorem rotZ_mul (α β : ℝ) : rotZ α * rotZ β = rotZ (α + β) := by
  ext i j
  have hcos : Real.cos (α + β) = Real.cos α * Real.cos β - Real.sin α * Real.sin β :=
    Real.cos_add α β
  have hsin : Real.sin (α + β) = Real.sin α * Real.cos β + Real.cos α * Real.sin β :=
    Real.sin_add α β
  fin_cases i <;> fin_cases j
  · suffices Real.cos α * Real.cos β + -(Real.sin α * Real.sin β) = Real.cos (α + β) by
      simpa [rotZ, mkSO3]
    linarith
  · suffices -(Real.cos α * Real.sin β) + -(Real.sin α * Real.cos β) = -Real.sin (α + β) by
      simpa [rotZ, mkSO3]
    linarith
  · simp [rotZ, mkSO3]
  · suffices Real.sin α * Real.cos β + Real.cos α * Real.sin β = Real.sin (α + β) by
      simpa [rotZ, mkSO3]
    linarith
  · suffices -(Real.sin α * Real.sin β) + Real.cos α * Real.cos β = Real.cos (α + β) by
      simpa [rotZ, mkSO3]
    linarith
  · simp [rotZ, mkSO3]
  · simp [rotZ, mkSO3]
  · simp [rotZ, mkSO3]
  · simp [rotZ, mkSO3]

/-- Powers of a $z$-rotation multiply the angle. -/
theorem rotZ_pow (θ : ℝ) (k : ℕ) : rotZ θ ^ k = rotZ ((k : ℝ) * θ) := by
  induction k with
  | zero => simp [rotZ_zero]
  | succ k ih => rw [pow_succ, ih, rotZ_mul]; congr 1; push_cast; ring

/-- The inverse of a $z$-rotation negates the angle. -/
theorem rotZ_inv (θ : ℝ) : (rotZ θ)⁻¹ = rotZ (-θ) :=
  inv_eq_of_mul_eq_one_right (by rw [rotZ_mul, add_neg_cancel, rotZ_zero])

/-- The $z$-rotation by $2\pi / m$ has exact order $m$ for all $m \ge 1$. -/
theorem orderOf_rotZ_two_pi_div {m : ℕ} (hm : 1 ≤ m) :
    orderOf (rotZ (2 * Real.pi / m)) = m := by
  rcases eq_or_lt_of_le hm with rfl | hm2
  · have h1 : rotZ (2 * Real.pi / (1 : ℕ)) = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;>
        simp [rotZ, mkSO3, Real.cos_two_pi, Real.sin_two_pi]
    rw [h1, orderOf_one]
  · have hm_ne : (m : ℝ) ≠ 0 := by positivity
    have hpow_m : rotZ (2 * Real.pi / m) ^ m = 1 := by
      rw [rotZ_pow, mul_div_cancel₀ _ hm_ne, ← zero_add (2 * Real.pi), ← rotZ_mul, rotZ_zero]
      ext i j; fin_cases i <;> fin_cases j <;> simp [rotZ, mkSO3]
    have hdvd : orderOf (rotZ (2 * Real.pi / m)) ∣ m := orderOf_dvd_iff_pow_eq_one.mpr hpow_m
    have hpos : 0 < orderOf (rotZ (2 * Real.pi / m)) := orderOf_pos_iff.mpr
      (isOfFinOrder_iff_pow_eq_one.mpr ⟨m, by omega, hpow_m⟩)
    have hle : orderOf (rotZ (2 * Real.pi / m)) ≤ m := Nat.le_of_dvd (by omega) hdvd
    by_contra hne
    let k := orderOf (rotZ (2 * Real.pi / m))
    have hk_lt : k < m := by omega
    have hpow : rotZ (2 * Real.pi / m) ^ k = 1 := pow_orderOf_eq_one _
    rw [rotZ_pow] at hpow
    have hcos : Real.cos ((k : ℝ) * (2 * Real.pi / m)) = 1 := by
      simpa [rotZ, mkSO3] using congr_arg (fun A : SO3 => A.1 0 0) hpow
    have hsin : Real.sin ((k : ℝ) * (2 * Real.pi / m)) = 0 := by
      nlinarith [Real.cos_sq_add_sin_sq ((k : ℝ) * (2 * Real.pi / m))]
    have hθ_pos : 0 < (k : ℝ) * (2 * Real.pi / m) := by
      have : (0 : ℝ) < k := Nat.cast_pos.mpr hpos; positivity
    have hθ_lt : (k : ℝ) * (2 * Real.pi / m) < 2 * Real.pi := by
      have hk_r : (k : ℝ) < (m : ℝ) := Nat.cast_lt.mpr hk_lt
      calc (k : ℝ) * (2 * Real.pi / m) < (m : ℝ) * (2 * Real.pi / m) :=
            mul_lt_mul_of_pos_right hk_r (by positivity)
        _ = 2 * Real.pi := mul_div_cancel₀ _ hm_ne
    rcases lt_trichotomy ((k : ℝ) * (2 * Real.pi / m)) Real.pi with hlt | heq | hgt
    · linarith [Real.sin_pos_of_pos_of_lt_pi hθ_pos hlt]
    · rw [heq, Real.cos_pi] at hcos; norm_num at hcos
    · have hsub_sin : Real.sin ((k : ℝ) * (2 * Real.pi / m) - Real.pi) =
          -Real.sin ((k : ℝ) * (2 * Real.pi / m)) := Real.sin_sub_pi _
      linarith [Real.sin_pos_of_pos_of_lt_pi
        (by linarith : 0 < (k : ℝ) * (2 * Real.pi / m) - Real.pi)
        (by linarith : (k : ℝ) * (2 * Real.pi / m) - Real.pi < Real.pi)]

/-- Half-turn rotation around the $x$-axis in $\mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def flipX : SO3 :=
  mkSO3 !![1, 0, 0; 0, -1, 0; 0, 0, -1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])

/-- The half-turn `flipX` has order dividing $2$. -/
theorem flipX_sq : flipX ^ 2 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [flipX, mkSO3, sq]

/-- `flipX` is self-inverse. -/
theorem flipX_inv : flipX⁻¹ = flipX :=
  inv_eq_of_mul_eq_one_right (by simpa [sq] using flipX_sq)

/-- Conjugating `rotZ θ` by `flipX` inverts the rotation. -/
theorem flipX_conj_rotZ (θ : ℝ) : flipX * rotZ θ * flipX⁻¹ = (rotZ θ)⁻¹ := by
  rw [flipX_inv, rotZ_inv]
  ext i j; fin_cases i <;> fin_cases j <;> simp [flipX, rotZ, mkSO3]

/-! ### Section 2: Cyclic, Dihedral, Tetrahedral, Octahedral, and Icosahedral Subgroups -/

/-- Explicit cyclic subgroup $C_m \le \mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def cyclicSO3 (m : ℕ) (_hm : 1 ≤ m) : Subgroup SO3 :=
  Subgroup.zpowers (rotZ (2 * Real.pi / m))

/-- Explicit dihedral subgroup $D_m \le \mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def dihedralSO3 (m : ℕ) (_hm : 2 ≤ m) : Subgroup SO3 :=
  Subgroup.closure ({rotZ (2 * Real.pi / m), flipX} : Set SO3)

/-- `cyclicSO3 m hm` has cardinality `m`. -/
theorem nat_card_cyclicSO3 (m : ℕ) (hm : 1 ≤ m) : Nat.card (cyclicSO3 m hm) = m := by
  rw [cyclicSO3, Nat.card_zpowers, orderOf_rotZ_two_pi_div hm]

/-- `cyclicSO3 m hm` has cardinality at most `m`. -/
theorem nat_card_cyclicSO3_le (m : ℕ) (hm : 1 ≤ m) : Nat.card (cyclicSO3 m hm) ≤ m :=
  (nat_card_cyclicSO3 m hm).le

/-- `cyclicSO3 m hm` is finite for `1 ≤ m`. -/
theorem finite_cyclicSO3 (m : ℕ) (hm : 1 ≤ m) : Finite (cyclicSO3 m hm) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card_cyclicSO3 m hm]; omega)

/-- `dihedralSO3 m hm` has cardinality `2 * m`. -/
theorem nat_card_dihedralSO3 (m : ℕ) (hm : 2 ≤ m) : Nat.card (dihedralSO3 m hm) = 2 * m := by
  have : NeZero m := ⟨by omega⟩
  let ρ := rotZ (2 * Real.pi / m)
  let φ : DihedralGroup m →* SO3 :=
    dihedralHomOfGenerators hm ρ flipX (orderOf_rotZ_two_pi_div (by omega)) flipX_sq
      (flipX_conj_rotZ _)
  have hφ_inj : Function.Injective φ :=
    dihedralHomOfGenerators_injective hm ρ flipX (orderOf_rotZ_two_pi_div (by omega)) flipX_sq
      (flipX_conj_rotZ _) fun i hi => by
      have h22 := congr_arg (fun A : SO3 => A.1 2 2) hi
      simp only [ρ, rotZ_pow] at h22
      simp [flipX, rotZ, mkSO3] at h22; norm_num at h22
  have hrange_eq : φ.range = dihedralSO3 m hm := by
    apply le_antisymm
    · rintro _ ⟨x, rfl⟩
      rcases x with i | i
      · dsimp [φ]; rw [dihedralHomOfGenerators_r]
        exact Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _
      · dsimp [φ]; rw [dihedralHomOfGenerators_sr]
        exact Subgroup.mul_mem _
          (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
          (Subgroup.pow_mem _ (Subgroup.subset_closure (Set.mem_insert _ _)) _)
    · dsimp [dihedralSO3]; rw [Subgroup.closure_le]
      intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
      rcases hx with rfl | rfl
      · exact ⟨.r 1, by
          dsimp [φ]
          rw [dihedralHomOfGenerators_r, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt (by omega),
            pow_one]⟩
      · exact ⟨.sr 0, by
          dsimp [φ]; rw [dihedralHomOfGenerators_sr, ZMod.val_zero, pow_zero, mul_one]⟩
  rw [← hrange_eq, nat_card_range_of_injective φ hφ_inj, DihedralGroup.nat_card]

/-- `dihedralSO3 m hm` is finite for `2 ≤ m`. -/
theorem finite_dihedralSO3 (m : ℕ) (hm : 2 ≤ m) : Finite (dihedralSO3 m hm) :=
  Nat.finite_of_card_ne_zero (by rw [nat_card_dihedralSO3 m hm]; omega)

/-- `dihedralSO3 m hm` has cardinality at least `2 * m`. -/
theorem nat_card_dihedralSO3_ge (m : ℕ) (hm : 2 ≤ m) : 2 * m ≤ Nat.card (dihedralSO3 m hm) :=
  (nat_card_dihedralSO3 m hm).ge

/-- $90^\circ$ rotation around the $z$-axis in $\mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def octRotZ : SO3 :=
  mkSO3 !![0, -1, 0; 1, 0, 0; 0, 0, 1]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])

/-- Cyclic coordinate permutation $(x, y, z) \mapsto (y, z, x)$ in $\mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def octCycle : SO3 :=
  mkSO3 !![0, 0, 1; 1, 0, 0; 0, 1, 0]
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three])
    (by simp [Matrix.det_fin_three])

/-- $180^\circ$ rotation around the $z$-axis in $\mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def octFlipZ : SO3 := octRotZ ^ 2

/-- Generator order and noncommutativity properties for `octRotZ`, `octCycle`, and `octFlipZ`. -/
theorem oct_gens_props :
    octRotZ ^ 4 = 1 ∧ octRotZ ^ 2 ≠ 1 ∧ octCycle ^ 3 = 1 ∧ octCycle ≠ 1 ∧
    octFlipZ ^ 2 = 1 ∧ octFlipZ ≠ 1 ∧
    octRotZ * octCycle ≠ octCycle * octRotZ ∧
    octFlipZ * octCycle ≠ octCycle * octFlipZ ∧
    octCycle * (octFlipZ * octCycle * octFlipZ⁻¹) ≠
      (octFlipZ * octCycle * octFlipZ⁻¹) * octCycle := by
  have h4 : octRotZ ^ 4 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [octRotZ, mkSO3, pow_succ]
  have h2 : octRotZ ^ 2 ≠ 1 := fun h => by
    have h00 := congr_arg (fun A : SO3 => A.1 0 0) h
    simp [octRotZ, mkSO3, sq] at h00; norm_num at h00
  have h3 : octCycle ^ 3 = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [octCycle, mkSO3, pow_succ]
  have h1 : octCycle ≠ 1 := fun h => by
    have h00 := congr_arg (fun A : SO3 => A.1 0 0) h; simp [octCycle, mkSO3] at h00
  have hf2 : octFlipZ ^ 2 = 1 := by simpa [octFlipZ, ← pow_mul] using h4
  have hfinv : octFlipZ⁻¹ = octFlipZ := inv_eq_of_mul_eq_one_right (by simpa [sq] using hf2)
  refine ⟨h4, h2, h3, h1, hf2, h2, ?_, ?_, ?_⟩
  · intro h; have h00 := congr_arg (fun A : SO3 => A.1 0 0) h
    simp [octRotZ, octCycle, mkSO3] at h00
  · intro h; have h02 := congr_arg (fun A : SO3 => A.1 0 2) h
    simp [octFlipZ, octRotZ, octCycle, mkSO3, sq] at h02; norm_num at h02
  · intro h; rw [hfinv] at h; have h12 := congr_arg (fun A : SO3 => A.1 1 2) h
    simp [octFlipZ, octRotZ, octCycle, mkSO3, sq] at h12; norm_num at h12

/-- Explicit octahedral subgroup $S_4 \le \mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def octahedralSO3 : Subgroup SO3 :=
  Subgroup.closure ({octRotZ, octCycle} : Set SO3)

/-- Explicit tetrahedral subgroup $A_4 \le \mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def tetrahedralSO3 : Subgroup SO3 :=
  Subgroup.closure ({octFlipZ, octCycle} : Set SO3)

/-- Golden ratio $\varphi = (1 + \sqrt{5})/2$ used in the icosahedral generators. -/
@[expose] noncomputable def icoPhi : ℝ := (1 + Real.sqrt 5) / 2

/-- Conjugate golden ratio $\psi = (1 - \sqrt{5})/2$ used in the icosahedral generators. -/
@[expose] noncomputable def icoPsi : ℝ := (1 - Real.sqrt 5) / 2

/-- Defining quadratic equation `icoPhi ^ 2 = icoPhi + 1`. -/
theorem icoPhi_sq : icoPhi ^ 2 = icoPhi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [icoPhi]; linear_combination (1 / 4 : ℝ) * hsq

/-- Defining quadratic equation `icoPsi ^ 2 = icoPsi + 1`. -/
theorem icoPsi_sq : icoPsi ^ 2 = icoPsi + 1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [icoPsi]; linear_combination (1 / 4 : ℝ) * hsq

/-- Product `icoPhi * icoPsi = -1`. -/
theorem icoPhi_mul_psi : icoPhi * icoPsi = -1 := by
  have hsq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  dsimp [icoPhi, icoPsi]; linear_combination -(1 / 4 : ℝ) * hsq

/-- Square of $\sqrt{5}$. -/
theorem sqrt5_sq : Real.sqrt 5 ^ 2 = 5 := Real.sq_sqrt (by norm_num)

/-- Cube of $\sqrt{5}$. -/
theorem sqrt5_cube : Real.sqrt 5 ^ 3 = 5 * Real.sqrt 5 := by
  linear_combination Real.sqrt 5 * sqrt5_sq

/-- Order-$3$ icosahedral rotation in $\mathrm{SO}_3(\mathbb{R})$ built from the golden ratio
$\varphi = (1 + \sqrt{5})/2$ and $\psi = (1 - \sqrt{5})/2$. -/
@[expose] noncomputable def icoRot3 : SO3 :=
  mkSO3 !![-1 / 2, icoPhi / 2, icoPsi / 2; -icoPhi / 2, icoPsi / 2, 1 / 2;
           -icoPsi / 2, 1 / 2, icoPhi / 2]
    (by ext i j; fin_cases i <;> fin_cases j <;>
          (simp [Matrix.mul_apply, Fin.sum_univ_three, icoPhi, icoPsi]
           ring_nf
           simp only [sqrt5_sq]
           ring))
    (by simp [Matrix.det_fin_three, icoPhi, icoPsi]
        ring_nf
        simp only [sqrt5_sq]
        ring)

/-- `icoRot3` has cube equal to `1`. -/
theorem icoRot3_cube : icoRot3 ^ 3 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;>
    (simp [icoRot3, mkSO3, pow_succ, icoPhi, icoPsi]
     ring_nf
     simp only [sqrt5_sq, sqrt5_cube]
     ring)

/-- The product `octFlipZ * icoRot3` has fifth power equal to `1`. -/
theorem octFlipZ_mul_icoRot3_pow5 : (octFlipZ * icoRot3) ^ 5 = 1 := by
  let M2 : Matrix (Fin 3) (Fin 3) ℝ :=
    !![icoPsi / 2, -1 / 2, icoPhi / 2; 1 / 2, -icoPhi / 2, icoPsi / 2;
       icoPhi / 2, -icoPsi / 2, 1 / 2]
  have hM2 : (octFlipZ * icoRot3).1 * (octFlipZ * icoRot3).1 = M2 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [M2, octFlipZ, octRotZ, icoRot3, mkSO3, sq, Matrix.mul_apply, Fin.sum_univ_three]
       dsimp [icoPhi, icoPsi]
       nlinarith [sqrt5_sq])
  have hM4 : M2 * M2 = (octFlipZ * icoRot3).1ᵀ := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [M2, octFlipZ, octRotZ, icoRot3, mkSO3, sq, Matrix.mul_apply, Fin.sum_univ_three]
       dsimp [icoPhi, icoPsi]
       nlinarith [sqrt5_sq])
  refine Subtype.ext ?_
  have hpow5 : ((octFlipZ * icoRot3) ^ 5).1 =
      ((octFlipZ * icoRot3).1 * (octFlipZ * icoRot3).1) *
        ((octFlipZ * icoRot3).1 * (octFlipZ * icoRot3).1) * (octFlipZ * icoRot3).1 := by
    simp [pow_succ, mul_assoc]
  rw [hpow5, hM2, hM4, so3_mul_transpose]; rfl

/-- `octFlipZ` and `icoRot3` do not commute. -/
theorem ico_noncomm : octFlipZ * icoRot3 ≠ icoRot3 * octFlipZ := fun h => by
  have h02 := congr_arg (fun A : SO3 => A.1 0 2) h
  simp [octFlipZ, octRotZ, icoRot3, mkSO3, sq, icoPhi, icoPsi] at h02
  ring_nf at h02; nlinarith [sqrt5_sq]

/-- `icoRot3` and `octFlipZ * icoRot3 * octFlipZ⁻¹` do not commute. -/
theorem ico_noncomm_conj :
    icoRot3 * (octFlipZ * icoRot3 * octFlipZ⁻¹) ≠
      (octFlipZ * icoRot3 * octFlipZ⁻¹) * icoRot3 := fun h => by
  have hfinv : octFlipZ⁻¹ = octFlipZ :=
    inv_eq_of_mul_eq_one_right (by simpa [sq] using oct_gens_props.2.2.2.2.1)
  rw [hfinv] at h
  have h02 := congr_arg (fun A : SO3 => A.1 0 2) h
  simp [octFlipZ, octRotZ, icoRot3, mkSO3, sq, icoPhi, icoPsi] at h02
  ring_nf at h02; simp only [sqrt5_sq] at h02; nlinarith [sqrt5_sq]

/-- Explicit icosahedral subgroup $A_5 \le \mathrm{SO}_3(\mathbb{R})$. -/
@[expose] noncomputable def icosahedralSO3 : Subgroup SO3 :=
  Subgroup.closure ({octFlipZ, icoRot3} : Set SO3)

/-- The canonical subgroup of $\mathrm{SO}_3(\mathbb{R})$ associated with `t : SO3FiniteType`. -/
@[expose] noncomputable def SO3FiniteType.subgroup : SO3FiniteType → Subgroup SO3
  | .cyclic m hm => cyclicSO3 m hm
  | .dihedralOdd m hm _ => dihedralSO3 m (by omega)
  | .dihedralEven m hm _ => dihedralSO3 m hm
  | .tetrahedral => tetrahedralSO3
  | .octahedral => octahedralSO3
  | .icosahedral => icosahedralSO3

/-! ### Section 3: Tetrahedral Embedding in `icosahedralSO3` and `icoS0` -/

/-- Distinguished element `icoRot3 * octCycle * octFlipZ` in `icosahedralSO3`. -/
noncomputable def icoS0 : SO3 := icoRot3 * octCycle * octFlipZ

/-- Unfolding lemma for `icoS0`. -/
theorem icoS0_eq : icoS0 = icoRot3 * octCycle * octFlipZ := by rfl

/-- `octCycle` belongs to `icosahedralSO3`. -/
theorem octCycle_mem_icosahedralSO3 : octCycle ∈ icosahedralSO3 := by
  have heq : octCycle = icoRot3⁻¹ * octFlipZ * icoRot3⁻¹ * octFlipZ * icoRot3 := by
    ext i j; fin_cases i <;> fin_cases j <;>
      (simp [octCycle, icoRot3, octFlipZ, octRotZ, mkSO3, sq, icoPhi, icoPsi, so3_inv_val,
         Matrix.mul_apply, Fin.sum_univ_three]
       ring_nf
       simp only [sqrt5_sq, sqrt5_cube]
       ring)
  rw [heq]
  have hfz : octFlipZ ∈ icosahedralSO3 :=
    Subgroup.subset_closure (Set.mem_insert _ _)
  have hr3 : icoRot3 ∈ icosahedralSO3 :=
    Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _))
  exact Subgroup.mul_mem _ (Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.mul_mem _ (Subgroup.inv_mem _ hr3) hfz)
    (Subgroup.inv_mem _ hr3)) hfz) hr3

/-- `tetrahedralSO3` is a subgroup of `icosahedralSO3`. -/
theorem tetrahedralSO3_le_icosahedralSO3 : tetrahedralSO3 ≤ icosahedralSO3 := by
  rw [tetrahedralSO3, Subgroup.closure_le]
  intro x hx; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
  rcases hx with rfl | rfl
  · exact Subgroup.subset_closure (Set.mem_insert _ _)
  · exact octCycle_mem_icosahedralSO3

/-- `icoS0` belongs to `icosahedralSO3`. -/
theorem icoS0_mem_icosahedralSO3 : icoS0 ∈ icosahedralSO3 :=
  Subgroup.mul_mem _ (Subgroup.mul_mem _
    (Subgroup.subset_closure (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
    octCycle_mem_icosahedralSO3)
    (Subgroup.subset_closure (Set.mem_insert _ _))

/-- Express `icoRot3` in terms of `icoS0`, `octFlipZ`, and `octCycle⁻¹`. -/
theorem icoRot3_eq_icoS0_mul : icoRot3 = icoS0 * octFlipZ * octCycle⁻¹ := by
  have hf2 : octFlipZ * octFlipZ = 1 := by simpa [sq] using oct_gens_props.2.2.2.2.1
  change icoRot3 = icoRot3 * octCycle * octFlipZ * octFlipZ * octCycle⁻¹
  rw [mul_assoc (icoRot3 * octCycle) octFlipZ octFlipZ, hf2, mul_one, mul_assoc,
    mul_inv_cancel, mul_one]

private lemma dot_mem_neg_one_zero_one {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (hsq : a₀ ^ 2 + a₁ ^ 2 + a₂ ^ 2 = 1)
    (ha₀ : a₀ ∈ ({-1, 0, 1} : Set ℝ)) (ha₁ : a₁ ∈ ({-1, 0, 1} : Set ℝ))
    (ha₂ : a₂ ∈ ({-1, 0, 1} : Set ℝ))
    (hb₀ : b₀ ∈ ({-1, 0, 1} : Set ℝ)) (hb₁ : b₁ ∈ ({-1, 0, 1} : Set ℝ))
    (hb₂ : b₂ ∈ ({-1, 0, 1} : Set ℝ)) :
    a₀ * b₀ + a₁ * b₁ + a₂ * b₂ ∈ ({-1, 0, 1} : Set ℝ) := by
  have hneg : ∀ {x : ℝ}, x ∈ ({-1, 0, 1} : Set ℝ) → -x ∈ ({-1, 0, 1} : Set ℝ) := by
    rintro x (rfl | rfl | rfl) <;> norm_num
  have hsum_zero : ∀ {x y : ℝ}, x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := fun {x y} hxy =>
    ⟨sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y]),
     sq_eq_zero_iff.mp (by nlinarith [sq_nonneg x, sq_nonneg y])⟩
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha₀ ha₁ ha₂
  rcases ha₀ with rfl | rfl | rfl
  · have ⟨ha1, ha2⟩ := hsum_zero (show a₁ ^ 2 + a₂ ^ 2 = 0 by linarith)
    rw [ha1, ha2]; simpa using hneg hb₀
  · rcases ha₁ with rfl | rfl | rfl
    · obtain rfl := sq_eq_zero_iff.mp (by linarith : a₂ ^ 2 = 0)
      simpa using hneg hb₁
    · have ha2 : a₂ ^ 2 = 1 := by linarith
      rcases ha₂ with rfl | rfl | rfl
      · simpa using hneg hb₂
      · norm_num at ha2
      · simpa using hb₂
    · obtain rfl := sq_eq_zero_iff.mp (by linarith : a₂ ^ 2 = 0)
      simpa using hb₁
  · have ⟨ha1, ha2⟩ := hsum_zero (show a₁ ^ 2 + a₂ ^ 2 = 0 by linarith)
    rw [ha1, ha2]; simpa using hb₀

/-- `icoS0` does not belong to `tetrahedralSO3`. -/
theorem icoS0_not_mem_tetrahedralSO3 : icoS0 ∉ tetrahedralSO3 := by
  let S_oct : Set SO3 := {A : SO3 | ∀ i j : Fin 3, A.1 i j ∈ ({-1, 0, 1} : Set ℝ)}
  let H_oct : Subgroup SO3 :=
    { carrier := S_oct
      one_mem' := fun i j => by fin_cases i <;> fin_cases j <;> simp
      mul_mem' := fun {A B} hA hB i j => by
        have hrow : (A.1 i 0) ^ 2 + (A.1 i 1) ^ 2 + (A.1 i 2) ^ 2 = 1 := by
          have hmul : A.1 * A.1ᵀ = 1 := mul_eq_one_comm.mp (so3_mul_transpose A)
          have hii := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M i i) hmul
          simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hii
        simpa [Matrix.mul_apply, Fin.sum_univ_three, add_assoc] using
          dot_mem_neg_one_zero_one hrow (hA i 0) (hA i 1) (hA i 2) (hB 0 j) (hB 1 j) (hB 2 j)
      inv_mem' := fun {A} hA i j => by
        rw [so3_inv_val, Matrix.transpose_apply]; exact hA j i }
  have hle : tetrahedralSO3 ≤ H_oct := by
    rw [tetrahedralSO3, Subgroup.closure_le]
    intro x hx i j; simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx
    rcases hx with rfl | rfl
    · fin_cases i <;> fin_cases j <;> simp [octFlipZ, octRotZ, mkSO3, sq]
    · fin_cases i <;> fin_cases j <;> simp [octCycle, mkSO3]
  intro hmem
  have h00 : icoS0.1 0 0 ∈ ({-1, 0, 1} : Set ℝ) := hle hmem 0 0
  have hval : icoS0.1 0 0 = -icoPhi / 2 := by
    simp [icoS0, icoRot3, octCycle, octFlipZ, octRotZ, mkSO3, sq]
    ring
  rw [hval] at h00
  have hgt2 : (2 : ℝ) < Real.sqrt 5 := by
    nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  have hlt3 : Real.sqrt 5 < 3 := by
    nlinarith [sqrt5_sq, Real.sqrt_nonneg 5]
  simp only [icoPhi, Set.mem_insert_iff, Set.mem_singleton_iff] at h00
  rcases h00 with h | h | h <;> linarith

/-! ### Section 4: Orthonormal Frame Builders in $\mathbb{R}^3$ -/

/-- Every rotation axis contains a unit vector. -/
theorem unitVecOfAxis (x : RotationAxis) : ∃ u : Fin 3 → ℝ, u ∈ x.1 ∧ u ⬝ᵥ u = 1 := by
  have _ : Nontrivial x.1 := Module.finrank_pos_iff.mp (by rw [x.2]; exact zero_lt_one)
  obtain ⟨v, hv_ne⟩ := exists_ne (0 : x.1)
  have hv_ne0 : (v : Fin 3 → ℝ) ≠ 0 := Subtype.coe_ne_coe.mpr hv_ne
  have hdot_pos : 0 < (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := by
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hv_ne0
    have hsum : (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) =
        v.1 0 ^ 2 + v.1 1 ^ 2 + v.1 2 ^ 2 := by
      simp [dotProduct, Fin.sum_univ_three, sq]
    rw [hsum]
    fin_cases i
    · have : 0 < v.1 0 ^ 2 := sq_pos_iff.mpr hi; linarith [sq_nonneg (v.1 1), sq_nonneg (v.1 2)]
    · have : 0 < v.1 1 ^ 2 := sq_pos_iff.mpr hi; linarith [sq_nonneg (v.1 0), sq_nonneg (v.1 2)]
    · have : 0 < v.1 2 ^ 2 := sq_pos_iff.mpr hi; linarith [sq_nonneg (v.1 0), sq_nonneg (v.1 1)]
  let s : ℝ := Real.sqrt ((v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hdot_pos
  have hs_sq : s ^ 2 = (v : Fin 3 → ℝ) ⬝ᵥ (v : Fin 3 → ℝ) := Real.sq_sqrt hdot_pos.le
  refine ⟨(1 / s) • (v : Fin 3 → ℝ), x.1.smul_mem (1 / s) v.2, ?_⟩
  simp only [dotProduct_smul, smul_dotProduct, smul_eq_mul]
  rw [← hs_sq]
  have hs_ne : s ≠ 0 := hs_pos.ne'
  field_simp

/-- Standard cross product of two vectors in $\mathbb{R}^3$. -/
noncomputable def cross3 (a b : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0]

/-- Component formula for `cross3`. -/
theorem cross3_eq (a b : Fin 3 → ℝ) :
    cross3 a b = ![a 1 * b 2 - a 2 * b 1, a 2 * b 0 - a 0 * b 2, a 0 * b 1 - a 1 * b 0] := by rfl

private lemma so3OfUnitPair_orth (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    let c := cross3 a b
    (!![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2] : Matrix (Fin 3) (Fin 3) ℝ)ᵀ *
      !![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2] = 1 := by
  intro c
  have ha' : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using ha
  have hb' : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hb
  have hab' : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hab
  have hc' : c 0 ^ 2 + c 1 ^ 2 + c 2 ^ 2 = 1 := by
    dsimp [c, cross3]
    linear_combination hb' * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + ha' -
      hab' * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)
  have hac : a 0 * c 0 + a 1 * c 1 + a 2 * c 2 = 0 := by dsimp [c, cross3]; ring
  have hbc : b 0 * c 0 + b 1 * c 1 + b 2 * c 2 = 0 := by dsimp [c, cross3]; ring
  ext i j
  fin_cases i <;> fin_cases j
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using ha'
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hab'
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hac
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, mul_comm] using hab'
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hb'
  · simpa [Matrix.mul_apply, Fin.sum_univ_three] using hbc
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, mul_comm] using hac
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, mul_comm] using hbc
  · simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using hc'

private lemma so3OfUnitPair_det (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    let c := cross3 a b
    (!![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2] : Matrix (Fin 3) (Fin 3) ℝ).det = 1 := by
  intro c
  have ha' : a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using ha
  have hb' : b 0 ^ 2 + b 1 ^ 2 + b 2 ^ 2 = 1 := by
    simpa [dotProduct, Fin.sum_univ_three, sq] using hb
  have hab' : a 0 * b 0 + a 1 * b 1 + a 2 * b 2 = 0 := by
    simpa [dotProduct, Fin.sum_univ_three] using hab
  simp only [Fin.isValue, cross3, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Matrix.det_fin_three, Matrix.of_apply, Matrix.cons_val', Matrix.cons_val_fin_one, c]
  linear_combination hb' * (a 0 ^ 2 + a 1 ^ 2 + a 2 ^ 2) + ha' -
    hab' * (a 0 * b 0 + a 1 * b 1 + a 2 * b 2)

/-- Construct an element of $\mathrm{SO}_3(\mathbb{R})$ with first two columns `a, b` and third
column `cross3 a b` from an orthonormal pair `a, b`. -/
noncomputable def so3OfUnitPair (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) : SO3 :=
  let c := cross3 a b
  mkSO3 !![a 0, b 0, c 0; a 1, b 1, c 1; a 2, b 2, c 2]
    (so3OfUnitPair_orth a b ha hb hab)
    (so3OfUnitPair_det a b ha hb hab)

/-- The first standard basis vector is mapped to `a` by `so3OfUnitPair a b`. -/
theorem so3OfUnitPair_mulVec_e0 (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    (so3OfUnitPair a b ha hb hab).1 *ᵥ Pi.single 0 1 = a := by
  ext i; fin_cases i <;>
    simp [so3OfUnitPair, mkSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The second standard basis vector is mapped to `b` by `so3OfUnitPair a b`. -/
theorem so3OfUnitPair_mulVec_e1 (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    (so3OfUnitPair a b ha hb hab).1 *ᵥ Pi.single 1 1 = b := by
  ext i; fin_cases i <;>
    simp [so3OfUnitPair, mkSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three]

/-- The third standard basis vector is mapped to `cross3 a b` by `so3OfUnitPair a b`. -/
theorem so3OfUnitPair_mulVec_e2 (a b : Fin 3 → ℝ)
    (ha : a ⬝ᵥ a = 1) (hb : b ⬝ᵥ b = 1) (hab : a ⬝ᵥ b = 0) :
    (so3OfUnitPair a b ha hb hab).1 *ᵥ Pi.single 2 1 = cross3 a b := by
  ext i; fin_cases i <;>
    simp [so3OfUnitPair, mkSO3, Matrix.mulVec, dotProduct, Fin.sum_univ_three, cross3]

/-- Every unit vector in $\mathbb{R}^3$ admits an orthogonal unit vector. -/
theorem exists_unit_orth (a : Fin 3 → ℝ) (_ha : a ⬝ᵥ a = 1) :
    ∃ b : Fin 3 → ℝ, b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 := by
  by_cases h01 : a 0 = 0 ∧ a 1 = 0
  · refine ⟨![1, 0, 0], ?_, ?_⟩
    · simp [dotProduct, Fin.sum_univ_three]
    · simp [dotProduct, Fin.sum_univ_three, h01.1]
  · have hpos : 0 < a 0 ^ 2 + a 1 ^ 2 := by
      by_cases h0 : a 0 = 0
      · have h1 : a 1 ≠ 0 := fun h => h01 ⟨h0, h⟩
        have : 0 < a 1 ^ 2 := sq_pos_iff.mpr h1
        linarith [sq_nonneg (a 0)]
      · have : 0 < a 0 ^ 2 := sq_pos_iff.mpr h0
        linarith [sq_nonneg (a 1)]
    let s : ℝ := Real.sqrt (a 0 ^ 2 + a 1 ^ 2)
    have hs_pos : 0 < s := Real.sqrt_pos.mpr hpos
    have hs_sq : s ^ 2 = a 0 ^ 2 + a 1 ^ 2 := Real.sq_sqrt hpos.le
    have hs_ne : s ≠ 0 := hs_pos.ne'
    refine ⟨![-a 1 / s, a 0 / s, 0], ?_, ?_⟩
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      have hdiv : (-a 1 / s * (-a 1 / s) + a 0 / s * (a 0 / s) + 0 * 0) =
          (a 0 ^ 2 + a 1 ^ 2) / s ^ 2 := by ring
      rw [hdiv, ← hs_sq, div_self (pow_ne_zero 2 hs_ne)]
    · simp only [dotProduct, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_two, Matrix.tail_cons, Matrix.head_cons]
      ring

/-- Any `g : SO3` fixing the third standard basis vector is a `rotZ θ`. -/
theorem so3_eq_rotZ_of_mulVec_e2 {g : SO3} (hg : g.1 *ᵥ Pi.single 2 1 = Pi.single 2 1) :
    ∃ θ : ℝ, g = rotZ θ := by
  have hcol2 : g.1 0 2 = 0 ∧ g.1 1 2 = 0 ∧ g.1 2 2 = 1 := by
    have h0 := congr_fun hg 0
    have h1 := congr_fun hg 1
    have h2 := congr_fun hg 2
    simp only [Matrix.mulVec_single, Pi.single_apply, Fin.isValue] at h0 h1 h2
    exact ⟨by simpa using h0, by simpa using h1, by simpa using h2⟩
  have hmul_row : g.1 * g.1ᵀ = 1 := mul_eq_one_comm.mp (so3_mul_transpose g)
  have hrow2 : g.1 2 0 ^ 2 + g.1 2 1 ^ 2 + g.1 2 2 ^ 2 = 1 := by
    have h22 := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 2) hmul_row
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq] using h22
  have h20 : g.1 2 0 = 0 := by
    have : g.1 2 0 ^ 2 = 0 := by nlinarith [hcol2.2.2, sq_nonneg (g.1 2 0), sq_nonneg (g.1 2 1)]
    exact sq_eq_zero_iff.mp this
  have h21 : g.1 2 1 = 0 := by
    have : g.1 2 1 ^ 2 = 0 := by nlinarith [hcol2.2.2, sq_nonneg (g.1 2 0), sq_nonneg (g.1 2 1)]
    exact sq_eq_zero_iff.mp this
  have horth := so3_mul_transpose g
  have h00 : g.1 0 0 ^ 2 + g.1 1 0 ^ 2 = 1 := by
    have h := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 0) horth
    simpa [Matrix.mul_apply, Fin.sum_univ_three, sq, h20] using h
  have h01 : g.1 0 0 * g.1 0 1 + g.1 1 0 * g.1 1 1 = 0 := by
    have h := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) horth
    simpa [Matrix.mul_apply, Fin.sum_univ_three, h20, h21] using h
  have hdet : g.1 0 0 * g.1 1 1 - g.1 1 0 * g.1 0 1 = 1 := by
    have h : g.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2
    simp only [Matrix.det_fin_three, hcol2.1, hcol2.2.1, hcol2.2.2, h20, h21] at h
    linarith
  have hc01 : g.1 0 1 = -g.1 1 0 := by
    linear_combination -(g.1 0 1 * h00 + g.1 1 0 * hdet - g.1 0 0 * h01)
  have hc11 : g.1 1 1 = g.1 0 0 := by
    linear_combination -(g.1 1 1 * h00 - g.1 0 0 * hdet - g.1 1 0 * h01)
  let z : ℂ := ⟨g.1 0 0, g.1 1 0⟩
  have hnorm_sq : ‖z‖ ^ 2 = 1 := by
    rw [← Complex.normSq_eq_norm_sq]
    simpa [z, Complex.normSq_apply, sq] using h00
  have hnorm : ‖z‖ = 1 := by
    nlinarith [norm_nonneg z]
  have hz : z ≠ 0 := norm_ne_zero_iff.mp (by rw [hnorm]; exact one_ne_zero)
  have hcos : Real.cos z.arg = g.1 0 0 := by
    rw [Complex.cos_arg hz, hnorm, div_one]
  have hsin : Real.sin z.arg = g.1 1 0 := by
    rw [Complex.sin_arg z, hnorm, div_one]
  refine ⟨z.arg, ?_⟩
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [rotZ, mkSO3, hcos, hsin, hc01, hc11, hcol2.1, hcol2.2.1, hcol2.2.2, h20, h21]

/-- Any `g : SO3` fixing `e₀` and negating `e₂` is `flipX`. -/
theorem so3_eq_flipX_of_mulVec {g : SO3}
    (h0 : g.1 *ᵥ Pi.single 0 1 = Pi.single 0 1)
    (h2 : g.1 *ᵥ Pi.single 2 1 = -(Pi.single 2 1)) : g = flipX := by
  have hcol0 : g.1 0 0 = 1 ∧ g.1 1 0 = 0 ∧ g.1 2 0 = 0 := by
    have ha := congr_fun h0 0
    have hb := congr_fun h0 1
    have hc := congr_fun h0 2
    simp only [Matrix.mulVec_single, Pi.single_apply, Fin.isValue] at ha hb hc
    exact ⟨by simpa using ha, by simpa using hb, by simpa using hc⟩
  have hcol2 : g.1 0 2 = 0 ∧ g.1 1 2 = 0 ∧ g.1 2 2 = -1 := by
    have ha := congr_fun h2 0
    have hb := congr_fun h2 1
    have hc := congr_fun h2 2
    simp only [Matrix.mulVec_single, Pi.neg_apply, Pi.single_apply, Fin.isValue] at ha hb hc
    exact ⟨by simpa using ha, by simpa using hb, by simpa using hc⟩
  have horth := so3_mul_transpose g
  have h01 : g.1 0 1 = 0 := by
    have h := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 0 1) horth
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hcol0.1, hcol0.2.1, hcol0.2.2] using h
  have h21 : g.1 2 1 = 0 := by
    have h := congr_arg (fun M : Matrix (Fin 3) (Fin 3) ℝ => M 2 1) horth
    simpa [Matrix.mul_apply, Fin.sum_univ_three, hcol2.1, hcol2.2.1, hcol2.2.2] using h
  have h11 : g.1 1 1 = -1 := by
    have h : g.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp g.2).2
    simp only [Matrix.det_fin_three, hcol0.1, hcol0.2.1, hcol0.2.2,
      hcol2.1, hcol2.2.1, hcol2.2.2, h01, h21] at h
    linarith
  ext i j; fin_cases i <;> fin_cases j <;>
    simp [flipX, mkSO3, hcol0.1, hcol0.2.1, hcol0.2.2, hcol2.1, hcol2.2.1, hcol2.2.2,
      h01, h11, h21]

end Papers.arxiv_2305_00722
