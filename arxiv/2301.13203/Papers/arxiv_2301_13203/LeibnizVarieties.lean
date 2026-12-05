module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqi Chen, Saiyu Wang, Hui Zhang, "The
   moment map for the variety of Leibniz algebras", arXiv:2301.13203,
   https://arxiv.org/abs/2301.13203, DOI: https://doi.org/10.1142/s0219199723500438. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_13203.MomentMap
public import Papers.arxiv_2301_13203.LeibnizLeviNilradical
import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# Varieties of Leibniz Algebras, Algebraic Bridge, and Multiplication Derivations

Formalization of the affine and projective varieties $\mathscr{L}_n, \mathscr{S}_n \subseteq V_n$
and $L_n, S_n \subseteq \mathbb{P}V_n$ from Section 4 (`\label{section4}`, lines 366--375) of Zhiqi
Chen, Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v1`), together with the `BracketAlg μ` bridge to Section 2 and multiplication
derivation identities, proved in Lean with standard axioms.

## Main declarations

- `IsLeibnizAlg`, `IsSymLeibnizAlg`, `IsLieAlg`: Leibniz, symmetric Leibniz, and Lie predicates on
  `AlgSpace n` with scalar and $\mathrm{GL}(n, \mathbb{C})$ invariance.
- `leftLeibnizIdentity`, `rightLeibnizIdentity`, `leibnizVariety`, `symLeibnizVariety`,
  `lieVariety`, `projLeibnizVariety`, `projSymLeibnizVariety`, `projLieVariety`: polynomial
  identities, Zariski and norm closedness, and projective varieties.
- `BracketAlg`, `BracketAlg.toLeftLeibnizRing`, `BracketAlg.toLeftLeibnizAlgebra`,
  `BracketAlg.toIsSymmetricLeibnizRing`, `BracketAlg.toLieRing`, `BracketAlg.toLieAlgebra`,
  `bracketAlg_isNilpotent_iff`: bridge from `μ : AlgSpace n` to Section 2.
- `leftMulOp_mem_derivationSubalgebra`, `rightMulOp_mem_derivationSubalgebra`,
  `leftMulOp_bracket_eq`, `rightMulOp_bracket_eq`, `lieBracket_derivation_leftMulOp`,
  `lieBracket_derivation_rightMulOp`, `mem_center_iff_mulOp_eq_zero`: multiplication derivations.

## Source correspondence

- `main.tex` (`\label{section4}`, lines 366--406):
  $\mathscr{L}_n, \mathscr{S}_n, L_n, S_n$, Zariski/norm closedness, `BracketAlg` bridge, and
  multiplication derivations.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_13203

open scoped InnerProductSpace LinearAlgebra.Projectivization

section LeibnizPredicates

variable {n : ℕ}

/-- A bilinear multiplication `μ : AlgSpace n` is a left *Leibniz algebra* if every left
multiplication is a derivation: `μ x (μ y z) = μ (μ x y) z + μ y (μ x z)`. -/
def IsLeibnizAlg (μ : AlgSpace n) : Prop :=
  ∀ x y z : Cn n, μ x (μ y z) = μ (μ x y) z + μ y (μ x z)

/-- A bilinear multiplication `μ : AlgSpace n` is a *symmetric Leibniz algebra* if it is both a
left and a right Leibniz algebra. -/
def IsSymLeibnizAlg (μ : AlgSpace n) : Prop :=
  IsLeibnizAlg μ ∧ ∀ x y z : Cn n, μ (μ x y) z = μ (μ x z) y + μ x (μ y z)

/-- A bilinear multiplication `μ : AlgSpace n` is a *Lie algebra* if it is alternating and
satisfies the left Leibniz (Jacobi) identity. -/
def IsLieAlg (μ : AlgSpace n) : Prop := (∀ x : Cn n, μ x x = 0) ∧ IsLeibnizAlg μ

theorem isLeibnizAlg_def (μ : AlgSpace n) :
    IsLeibnizAlg μ ↔ ∀ x y z : Cn n, μ x (μ y z) = μ (μ x y) z + μ y (μ x z) := Iff.rfl
theorem isSymLeibnizAlg_def (μ : AlgSpace n) :
    IsSymLeibnizAlg μ ↔
      IsLeibnizAlg μ ∧ ∀ x y z : Cn n, μ (μ x y) z = μ (μ x z) y + μ x (μ y z) := Iff.rfl
theorem isSymLeibnizAlg_iff (μ : AlgSpace n) :
    IsSymLeibnizAlg μ ↔
      (∀ x y z : Cn n, μ x (μ y z) = μ (μ x y) z + μ y (μ x z)) ∧
        ∀ x y z : Cn n, μ (μ x y) z = μ (μ x z) y + μ x (μ y z) := Iff.rfl
theorem isLieAlg_def (μ : AlgSpace n) :
    IsLieAlg μ ↔ (∀ x : Cn n, μ x x = 0) ∧ IsLeibnizAlg μ := Iff.rfl
theorem isLieAlg_iff (μ : AlgSpace n) :
    IsLieAlg μ ↔
      (∀ x : Cn n, μ x x = 0) ∧ ∀ x y z : Cn n, μ x (μ y z) = μ (μ x y) z + μ y (μ x z) :=
  Iff.rfl

theorem IsLeibnizAlg.left_leibniz {μ : AlgSpace n} (h : IsLeibnizAlg μ) (x y z : Cn n) :
    μ x (μ y z) = μ (μ x y) z + μ y (μ x z) := h x y z
theorem IsSymLeibnizAlg.isLeibnizAlg {μ : AlgSpace n} (h : IsSymLeibnizAlg μ) :
    IsLeibnizAlg μ := h.1
theorem IsSymLeibnizAlg.right_leibniz {μ : AlgSpace n} (h : IsSymLeibnizAlg μ) (x y z : Cn n) :
    μ (μ x y) z = μ (μ x z) y + μ x (μ y z) := h.2 x y z
theorem IsLieAlg.mul_self {μ : AlgSpace n} (h : IsLieAlg μ) (x : Cn n) : μ x x = 0 := h.1 x
theorem IsLieAlg.isLeibnizAlg {μ : AlgSpace n} (h : IsLieAlg μ) : IsLeibnizAlg μ := h.2

private theorem skew_of_mul_self {μ : AlgSpace n} (hself : ∀ x : Cn n, μ x x = 0) (x y : Cn n) :
    μ y x = -μ x y := by
  have hxy := hself (x + y)
  rw [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_add_right,
    hself x, hself y, zero_add, add_zero] at hxy
  exact eq_neg_of_add_eq_zero_right hxy

theorem IsLieAlg.skew {μ : AlgSpace n} (h : IsLieAlg μ) (x y : Cn n) : μ y x = -μ x y :=
  skew_of_mul_self h.mul_self x y

theorem IsLieAlg.jacobi {μ : AlgSpace n} (h : IsLieAlg μ) (x y z : Cn n) :
    μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = 0 := by
  rw [h.skew x (μ y z), h.skew y (μ z x), h.isLeibnizAlg x y z, h.skew z x,
    AlgSpace.map_neg_right]; abel

theorem isLieAlg_iff_anticomm_jacobi (μ : AlgSpace n) :
    IsLieAlg μ ↔
      (∀ x : Cn n, μ x x = 0) ∧ ∀ x y z : Cn n, μ (μ x y) z + μ (μ y z) x + μ (μ z x) y = 0 := by
  refine ⟨fun h ↦ ⟨h.mul_self, h.jacobi⟩, fun ⟨hself, hjac⟩ ↦ ⟨hself, fun x y z ↦ ?_⟩⟩
  have hskew := skew_of_mul_self hself
  have hj := hjac x y z
  rw [hskew x (μ y z), hskew y (μ z x), hskew x z, AlgSpace.map_neg_right] at hj
  rw [← add_zero (μ x (μ y z)), ← hj]; abel

theorem IsLieAlg.isSymLeibnizAlg {μ : AlgSpace n} (h : IsLieAlg μ) : IsSymLeibnizAlg μ := by
  refine ⟨h.isLeibnizAlg, fun x y z ↦ ?_⟩
  have hl := h.isLeibnizAlg z x y
  rw [h.skew (μ x y) z, h.skew x z, AlgSpace.map_neg_left, h.skew y z,
    AlgSpace.map_neg_right] at hl
  have hl' := congrArg Neg.neg hl
  rwa [neg_neg, neg_add, neg_neg, neg_neg] at hl'

@[simp] theorem isLeibnizAlg_zero : IsLeibnizAlg (0 : AlgSpace n) := fun _ _ _ ↦ by simp
@[simp] theorem isSymLeibnizAlg_zero : IsSymLeibnizAlg (0 : AlgSpace n) :=
  ⟨isLeibnizAlg_zero, fun _ _ _ ↦ by simp⟩
@[simp] theorem isLieAlg_zero : IsLieAlg (0 : AlgSpace n) := ⟨fun _ ↦ by simp, isLeibnizAlg_zero⟩

theorem isLeibnizAlg_smul {μ : AlgSpace n} (c : ℂ) (hμ : IsLeibnizAlg μ) :
    IsLeibnizAlg (c • μ) := fun x y z ↦ by
  simpa only [AlgSpace.smul_complex_apply, AlgSpace.map_smul_left, AlgSpace.map_smul_right,
    smul_add] using congrArg (fun v : Cn n ↦ c • c • v) (hμ.left_leibniz x y z)
theorem isSymLeibnizAlg_smul {μ : AlgSpace n} (c : ℂ) (hμ : IsSymLeibnizAlg μ) :
    IsSymLeibnizAlg (c • μ) :=
  ⟨isLeibnizAlg_smul c hμ.isLeibnizAlg, fun x y z ↦ by
    simpa only [AlgSpace.smul_complex_apply, AlgSpace.map_smul_left, AlgSpace.map_smul_right,
      smul_add] using congrArg (fun v : Cn n ↦ c • c • v) (hμ.right_leibniz x y z)⟩
theorem isLieAlg_smul {μ : AlgSpace n} (c : ℂ) (hμ : IsLieAlg μ) : IsLieAlg (c • μ) :=
  ⟨fun x ↦ by simp [hμ.mul_self x], isLeibnizAlg_smul c hμ.isLeibnizAlg⟩

@[simp, grind =] theorem isLeibnizAlg_smul_iff {c : ℂ} (hc : c ≠ 0) (μ : AlgSpace n) :
    IsLeibnizAlg (c • μ) ↔ IsLeibnizAlg μ :=
  ⟨fun h ↦ by simpa [hc] using isLeibnizAlg_smul c⁻¹ h, isLeibnizAlg_smul c⟩
@[simp, grind =] theorem isSymLeibnizAlg_smul_iff {c : ℂ} (hc : c ≠ 0) (μ : AlgSpace n) :
    IsSymLeibnizAlg (c • μ) ↔ IsSymLeibnizAlg μ :=
  ⟨fun h ↦ by simpa [hc] using isSymLeibnizAlg_smul c⁻¹ h, isSymLeibnizAlg_smul c⟩
@[simp, grind =] theorem isLieAlg_smul_iff {c : ℂ} (hc : c ≠ 0) (μ : AlgSpace n) :
    IsLieAlg (c • μ) ↔ IsLieAlg μ :=
  ⟨fun h ↦ by simpa [hc] using isLieAlg_smul c⁻¹ h, isLieAlg_smul c⟩
@[simp, grind =] theorem isLeibnizAlg_units_smul_iff (c : ℂˣ) (μ : AlgSpace n) :
    IsLeibnizAlg (c • μ) ↔ IsLeibnizAlg μ := isLeibnizAlg_smul_iff c.ne_zero μ
@[simp, grind =] theorem isSymLeibnizAlg_units_smul_iff (c : ℂˣ) (μ : AlgSpace n) :
    IsSymLeibnizAlg (c • μ) ↔ IsSymLeibnizAlg μ := isSymLeibnizAlg_smul_iff c.ne_zero μ
@[simp, grind =] theorem isLieAlg_units_smul_iff (c : ℂˣ) (μ : AlgSpace n) :
    IsLieAlg (c • μ) ↔ IsLieAlg μ := isLieAlg_smul_iff c.ne_zero μ

theorem IsLeibnizAlg.gl_smul {μ : AlgSpace n} (hμ : IsLeibnizAlg μ)
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) : IsLeibnizAlg (g • μ) := fun x y z ↦ by
  simpa only [gl_smul_algSpace_apply, gl_inv_apply_apply, map_add] using congrArg g.toLinearEquiv
    (hμ.left_leibniz (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y) (g.toLinearEquiv.symm z))
theorem IsSymLeibnizAlg.gl_smul {μ : AlgSpace n} (hμ : IsSymLeibnizAlg μ)
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) : IsSymLeibnizAlg (g • μ) :=
  ⟨hμ.isLeibnizAlg.gl_smul g, fun x y z ↦ by
    simpa only [gl_smul_algSpace_apply, gl_inv_apply_apply, map_add] using congrArg g.toLinearEquiv
      (hμ.right_leibniz (g.toLinearEquiv.symm x) (g.toLinearEquiv.symm y)
        (g.toLinearEquiv.symm z))⟩
theorem IsLieAlg.gl_smul {μ : AlgSpace n} (hμ : IsLieAlg μ)
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) : IsLieAlg (g • μ) :=
  ⟨fun x ↦ by simp [hμ.mul_self], hμ.isLeibnizAlg.gl_smul g⟩

@[simp, grind =] theorem isLeibnizAlg_gl_smul_iff
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (μ : AlgSpace n) :
    IsLeibnizAlg (g • μ) ↔ IsLeibnizAlg μ :=
  ⟨fun h ↦ by simpa using h.gl_smul g⁻¹, fun h ↦ h.gl_smul g⟩
@[simp, grind =] theorem isSymLeibnizAlg_gl_smul_iff
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (μ : AlgSpace n) :
    IsSymLeibnizAlg (g • μ) ↔ IsSymLeibnizAlg μ :=
  ⟨fun h ↦ by simpa using h.gl_smul g⁻¹, fun h ↦ h.gl_smul g⟩
@[simp, grind =] theorem isLieAlg_gl_smul_iff
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (μ : AlgSpace n) :
    IsLieAlg (g • μ) ↔ IsLieAlg μ :=
  ⟨fun h ↦ by simpa using h.gl_smul g⁻¹, fun h ↦ h.gl_smul g⟩

end LeibnizPredicates

section AlgebraVarietyBridge

/-- The left Leibniz polynomial identity `x₀ * (x₁ * x₂) - (x₀ * x₁) * x₂ - x₁ * (x₀ * x₂)`. -/
noncomputable def leftLeibnizIdentity (R : Type*) [CommRing R] : AlgebraVariety.AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  ⟨3, x 0 * (x 1 * x 2) - (x 0 * x 1) * x 2 - x 1 * (x 0 * x 2)⟩

/-- The right Leibniz polynomial identity `(x₀ * x₁) * x₂ - (x₀ * x₂) * x₁ - x₀ * (x₁ * x₂)`. -/
noncomputable def rightLeibnizIdentity (R : Type*) [CommRing R] : AlgebraVariety.AlgIdentity R :=
  let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
  ⟨3, (x 0 * x 1) * x 2 - (x 0 * x 2) * x 1 - x 0 * (x 1 * x 2)⟩

theorem leftLeibnizIdentity_def (R : Type*) [CommRing R] :
    leftLeibnizIdentity R =
      let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
      ⟨3, x 0 * (x 1 * x 2) - (x 0 * x 1) * x 2 - x 1 * (x 0 * x 2)⟩ := (rfl)
theorem rightLeibnizIdentity_def (R : Type*) [CommRing R] :
    rightLeibnizIdentity R =
      let x := FreeNonUnitalNonAssocAlgebra.of R (X := Fin 3)
      ⟨3, (x 0 * x 1) * x 2 - (x 0 * x 2) * x 1 - x 0 * (x 1 * x 2)⟩ := (rfl)

private theorem satisfiesIdentity3_iff {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (p : FreeNonUnitalNonAssocAlgebra R (Fin 3)) :
    AlgebraVariety.SatisfiesIdentity ⟨3, p⟩ A ↔
      ∀ a b c : A, FreeNonUnitalNonAssocAlgebra.lift R ![a, b, c] p = 0 :=
  ⟨fun h a b c ↦ h ![a, b, c], fun h v ↦ by
    have hv : v = ![v 0, v 1, v 2] := funext fun i ↦ by fin_cases i <;> rfl
    rw [hv]; exact h (v 0) (v 1) (v 2)⟩

private theorem satisfiesIdentities_singleton {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] (p : AlgebraVariety.AlgIdentity R) :
    AlgebraVariety.SatisfiesIdentities {p} A ↔ AlgebraVariety.SatisfiesIdentity p A :=
  ⟨fun h ↦ h p (Set.mem_singleton p), fun hp _ h ↦ (Set.mem_singleton_iff.mp h) ▸ hp⟩

private theorem satisfiesIdentities_pair {R A : Type*} [CommRing R] [NonUnitalNonAssocRing A]
    [Module R A] [IsScalarTower R A A] [SMulCommClass R A A]
    (p q : AlgebraVariety.AlgIdentity R) :
    AlgebraVariety.SatisfiesIdentities {p, q} A ↔
      AlgebraVariety.SatisfiesIdentity p A ∧ AlgebraVariety.SatisfiesIdentity q A :=
  ⟨fun h ↦ ⟨h p (Set.mem_insert p {q}), h q (Set.mem_insert_of_mem p (Set.mem_singleton q))⟩,
    fun ⟨hp, hq⟩ _ h ↦ h.elim (fun h' ↦ h' ▸ hp) (fun h' ↦ (Set.mem_singleton_iff.mp h') ▸ hq)⟩

theorem satisfiesIdentity_leftLeibnizIdentity_iff {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    AlgebraVariety.SatisfiesIdentity (leftLeibnizIdentity R) A ↔
      ∀ a b c : A, a * (b * c) = (a * b) * c + b * (a * c) := by
  rw [leftLeibnizIdentity_def, satisfiesIdentity3_iff]
  simp [FreeNonUnitalNonAssocAlgebra.lift_of_apply, sub_sub, sub_eq_zero]

theorem satisfiesIdentity_rightLeibnizIdentity_iff {R A : Type*} [CommRing R]
    [NonUnitalNonAssocRing A] [Module R A] [IsScalarTower R A A] [SMulCommClass R A A] :
    AlgebraVariety.SatisfiesIdentity (rightLeibnizIdentity R) A ↔
      ∀ a b c : A, (a * b) * c = (a * c) * b + a * (b * c) := by
  rw [rightLeibnizIdentity_def, satisfiesIdentity3_iff]
  simp [FreeNonUnitalNonAssocAlgebra.lift_of_apply, sub_sub, sub_eq_zero]

private def algSpaceToStructAlg {n : ℕ} (μ : AlgSpace n) :
    Cn n ≃ₗ[ℂ] (algSpaceEquivAlgStruct n μ).Alg :=
  (WithLp.linearEquiv 2 ℂ (Fin n → ℂ)).trans
    (LinearMap.toBilinAlg (algSpaceEquivAlgStruct n μ).toBilinMap)

private theorem algSpaceToStructAlg_mul {n : ℕ} (μ : AlgSpace n) (x y : Cn n) :
    algSpaceToStructAlg μ (μ x y) = algSpaceToStructAlg μ x * algSpaceToStructAlg μ y := by
  ext k
  change (μ x y).ofLp k =
    ∑ i : Fin n, ∑ j : Fin n, x.ofLp i * y.ofLp j * algSpaceEquivAlgStruct n μ (i, j, k)
  rw [← algSpaceEquivAlgStruct_symm_apply (algSpaceEquivAlgStruct n μ) x y k,
    LinearEquiv.symm_apply_apply]

private theorem isLeibnizAlg_iff_satisfiesIdentity {n : ℕ} (μ : AlgSpace n) :
    IsLeibnizAlg μ ↔
      AlgebraVariety.SatisfiesIdentity (leftLeibnizIdentity ℂ)
        (algSpaceEquivAlgStruct n μ).Alg := by
  rw [satisfiesIdentity_leftLeibnizIdentity_iff, isLeibnizAlg_def]
  let e := algSpaceToStructAlg μ
  have hm (x y : Cn n) : e (μ x y) = e x * e y := algSpaceToStructAlg_mul μ x y
  refine ⟨fun h a b c ↦ ?_, fun h x y z ↦ e.injective ?_⟩
  · simpa only [hm, map_add, e.apply_symm_apply] using
      congrArg (fun v ↦ e v) (h (e.symm a) (e.symm b) (e.symm c))
  · simpa only [hm, map_add] using h (e x) (e y) (e z)

private theorem isSymLeibnizAlg_iff_satisfiesIdentities {n : ℕ} (μ : AlgSpace n) :
    IsSymLeibnizAlg μ ↔
      AlgebraVariety.SatisfiesIdentities {leftLeibnizIdentity ℂ, rightLeibnizIdentity ℂ}
        (algSpaceEquivAlgStruct n μ).Alg := by
  rw [isSymLeibnizAlg_def, satisfiesIdentities_pair, isLeibnizAlg_iff_satisfiesIdentity,
    satisfiesIdentity_rightLeibnizIdentity_iff]
  let e := algSpaceToStructAlg μ
  have hm (x y : Cn n) : e (μ x y) = e x * e y := algSpaceToStructAlg_mul μ x y
  refine and_congr_right fun _ ↦ ⟨fun h a b c ↦ ?_, fun h x y z ↦ e.injective ?_⟩
  · simpa only [hm, map_add, e.apply_symm_apply] using
      congrArg (fun v ↦ e v) (h (e.symm a) (e.symm b) (e.symm c))
  · simpa only [hm, map_add] using h (e x) (e y) (e z)

private theorem isLieAlg_iff_satisfiesIdentities {n : ℕ} (μ : AlgSpace n) :
    IsLieAlg μ ↔
      AlgebraVariety.SatisfiesIdentities
        {AlgebraVariety.anticommIdentity ℂ, AlgebraVariety.lieIdentity ℂ}
        (algSpaceEquivAlgStruct n μ).Alg := by
  rw [isLieAlg_iff_anticomm_jacobi, satisfiesIdentities_pair,
    AlgebraVariety.satisfiesIdentity_anticommIdentity_iff,
    AlgebraVariety.satisfiesIdentity_lieIdentity_iff]
  let e := algSpaceToStructAlg μ
  have hm (x y : Cn n) : e (μ x y) = e x * e y := algSpaceToStructAlg_mul μ x y
  refine ⟨fun ⟨hs, hj⟩ ↦ ⟨fun a ↦ ?_, fun a b c ↦ ?_⟩, fun ⟨ha, hj⟩ ↦ ⟨fun x ↦ ?_, fun x y z ↦ ?_⟩⟩
  · simpa only [hm, map_zero, e.apply_symm_apply] using congrArg (fun v ↦ e v) (hs (e.symm a))
  · simpa only [hm, map_add, map_zero, e.apply_symm_apply] using
      congrArg (fun v ↦ e v) (hj (e.symm a) (e.symm b) (e.symm c))
  · exact e.injective (by simpa only [hm, map_zero] using ha (e x))
  · exact e.injective (by simpa only [hm, map_add, map_zero] using hj (e x) (e y) (e z))

/-- The affine variety $\mathscr{L}_n \subseteq V_n$ of all $n$-dimensional Leibniz algebras. -/
def leibnizVariety (n : ℕ) : Set (AlgSpace n) := { μ : AlgSpace n | IsLeibnizAlg μ }
/-- The affine variety $\mathscr{S}_n \subseteq V_n$ of all $n$-dimensional symmetric Leibniz
algebras. -/
def symLeibnizVariety (n : ℕ) : Set (AlgSpace n) := { μ : AlgSpace n | IsSymLeibnizAlg μ }
/-- The affine variety of all $n$-dimensional Lie algebras inside $V_n$. -/
def lieVariety (n : ℕ) : Set (AlgSpace n) := { μ : AlgSpace n | IsLieAlg μ }

theorem leibnizVariety_def (n : ℕ) : leibnizVariety n = { μ : AlgSpace n | IsLeibnizAlg μ } :=
  (rfl)
theorem symLeibnizVariety_def (n : ℕ) :
    symLeibnizVariety n = { μ : AlgSpace n | IsSymLeibnizAlg μ } := (rfl)
theorem lieVariety_def (n : ℕ) : lieVariety n = { μ : AlgSpace n | IsLieAlg μ } := (rfl)

@[simp, grind =] theorem mem_leibnizVariety_iff {n : ℕ} {μ : AlgSpace n} :
    μ ∈ leibnizVariety n ↔ IsLeibnizAlg μ := Iff.rfl
@[simp, grind =] theorem mem_symLeibnizVariety_iff {n : ℕ} {μ : AlgSpace n} :
    μ ∈ symLeibnizVariety n ↔ IsSymLeibnizAlg μ := Iff.rfl
@[simp, grind =] theorem mem_lieVariety_iff {n : ℕ} {μ : AlgSpace n} :
    μ ∈ lieVariety n ↔ IsLieAlg μ := Iff.rfl

theorem lieVariety_subset_symLeibnizVariety (n : ℕ) : lieVariety n ⊆ symLeibnizVariety n :=
  fun _ h ↦ h.isSymLeibnizAlg
theorem symLeibnizVariety_subset_leibnizVariety (n : ℕ) : symLeibnizVariety n ⊆ leibnizVariety n :=
  fun _ h ↦ h.isLeibnizAlg
theorem lieVariety_subset_leibnizVariety (n : ℕ) : lieVariety n ⊆ leibnizVariety n :=
  (lieVariety_subset_symLeibnizVariety n).trans (symLeibnizVariety_subset_leibnizVariety n)

private theorem algSpaceEquivAlgStruct_image_eq {n : ℕ} {S : Set (AlgSpace n)}
    {T : Set (AlgebraVariety.AlgIdentity ℂ)}
    (hiff : ∀ μ : AlgSpace n, μ ∈ S ↔
      AlgebraVariety.SatisfiesIdentities T (algSpaceEquivAlgStruct n μ).Alg) :
    (algSpaceEquivAlgStruct n) '' S = AlgebraVariety.varietyOfIdentities n T := by
  ext c; rw [Set.mem_image, AlgebraVariety.mem_varietyOfIdentities_iff]
  refine ⟨fun ⟨μ, hμ, h⟩ ↦ h ▸ (hiff μ).mp hμ,
    fun hc ↦ ⟨(algSpaceEquivAlgStruct n).symm c, ?_,
      (algSpaceEquivAlgStruct n).apply_symm_apply c⟩⟩
  rw [hiff, (algSpaceEquivAlgStruct n).apply_symm_apply c]; exact hc

theorem algSpaceEquivAlgStruct_image_leibnizVariety (n : ℕ) :
    (algSpaceEquivAlgStruct n) '' leibnizVariety n =
      AlgebraVariety.varietyOfIdentities n {leftLeibnizIdentity ℂ} :=
  algSpaceEquivAlgStruct_image_eq fun μ ↦ by
    rw [mem_leibnizVariety_iff, satisfiesIdentities_singleton, isLeibnizAlg_iff_satisfiesIdentity]

theorem algSpaceEquivAlgStruct_image_symLeibnizVariety (n : ℕ) :
    (algSpaceEquivAlgStruct n) '' symLeibnizVariety n =
      AlgebraVariety.varietyOfIdentities n {leftLeibnizIdentity ℂ, rightLeibnizIdentity ℂ} :=
  algSpaceEquivAlgStruct_image_eq fun μ ↦ by
    rw [mem_symLeibnizVariety_iff, isSymLeibnizAlg_iff_satisfiesIdentities]

theorem algSpaceEquivAlgStruct_image_lieVariety (n : ℕ) :
    (algSpaceEquivAlgStruct n) '' lieVariety n =
      AlgebraVariety.varietyOfIdentities n
        {AlgebraVariety.anticommIdentity ℂ, AlgebraVariety.lieIdentity ℂ} :=
  algSpaceEquivAlgStruct_image_eq fun μ ↦ by
    rw [mem_lieVariety_iff, isLieAlg_iff_satisfiesIdentities]

theorem isZariskiClosed_image_leibnizVariety (n : ℕ) :
    AlgebraVariety.IsZariskiClosed ((algSpaceEquivAlgStruct n) '' leibnizVariety n) :=
  algSpaceEquivAlgStruct_image_leibnizVariety n ▸
    AlgebraVariety.isZariskiClosed_varietyOfIdentities n _
theorem isZariskiClosed_image_symLeibnizVariety (n : ℕ) :
    AlgebraVariety.IsZariskiClosed ((algSpaceEquivAlgStruct n) '' symLeibnizVariety n) :=
  algSpaceEquivAlgStruct_image_symLeibnizVariety n ▸
    AlgebraVariety.isZariskiClosed_varietyOfIdentities n _
theorem isZariskiClosed_image_lieVariety (n : ℕ) :
    AlgebraVariety.IsZariskiClosed ((algSpaceEquivAlgStruct n) '' lieVariety n) :=
  algSpaceEquivAlgStruct_image_lieVariety n ▸
    AlgebraVariety.isZariskiClosed_varietyOfIdentities n _

private theorem continuous_eval_algSpace {n : ℕ} (x y : Cn n) :
    Continuous (fun μ : AlgSpace n ↦ μ x y) :=
  LinearMap.continuous_of_finiteDimensional
    ({ toFun := fun μ ↦ μ x y, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
      AlgSpace n →ₗ[ℂ] Cn n)

private theorem continuous_leftMul_eval {n : ℕ} (x : Cn n) {f : AlgSpace n → Cn n}
    (hf : Continuous f) : Continuous (fun μ : AlgSpace n ↦ μ x (f μ)) :=
  isBoundedBilinearMap_apply.continuous.comp
    ((LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun μ ↦ LinearMap.toContinuousLinearMap (leftMulOp μ x)
         map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
         map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl } :
        AlgSpace n →ₗ[ℂ] (Cn n →L[ℂ] Cn n))).prodMk hf)

private theorem continuous_rightMul_eval {n : ℕ} (z : Cn n) {f : AlgSpace n → Cn n}
    (hf : Continuous f) : Continuous (fun μ : AlgSpace n ↦ μ (f μ) z) :=
  isBoundedBilinearMap_apply.continuous.comp
    ((LinearMap.continuous_of_finiteDimensional
      ({ toFun := fun μ ↦ LinearMap.toContinuousLinearMap (rightMulOp μ z)
         map_add' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl
         map_smul' := fun _ _ ↦ ContinuousLinearMap.ext fun _ ↦ rfl } :
        AlgSpace n →ₗ[ℂ] (Cn n →L[ℂ] Cn n))).prodMk hf)

theorem isClosed_leibnizVariety (n : ℕ) : IsClosed (leibnizVariety n) := by
  rw [show leibnizVariety n = ⋂ (x : Cn n) (y : Cn n) (z : Cn n),
      { μ : AlgSpace n | μ x (μ y z) = μ (μ x y) z + μ y (μ x z) } by ext; simp [isLeibnizAlg_def]]
  exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
    isClosed_eq (continuous_leftMul_eval x (continuous_eval_algSpace y z))
      ((continuous_rightMul_eval z (continuous_eval_algSpace x y)).add
        (continuous_leftMul_eval y (continuous_eval_algSpace x z)))

theorem isClosed_symLeibnizVariety (n : ℕ) : IsClosed (symLeibnizVariety n) := by
  have hright : IsClosed
      { μ : AlgSpace n | ∀ x y z : Cn n, μ (μ x y) z = μ (μ x z) y + μ x (μ y z) } := by
    rw [show { μ : AlgSpace n | ∀ x y z : Cn n, μ (μ x y) z = μ (μ x z) y + μ x (μ y z) } =
        ⋂ (x : Cn n) (y : Cn n) (z : Cn n),
          { μ : AlgSpace n | μ (μ x y) z = μ (μ x z) y + μ x (μ y z) } by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_iInter fun y ↦ isClosed_iInter fun z ↦
      isClosed_eq (continuous_rightMul_eval z (continuous_eval_algSpace x y))
        ((continuous_rightMul_eval y (continuous_eval_algSpace x z)).add
          (continuous_leftMul_eval x (continuous_eval_algSpace y z)))
  rw [show symLeibnizVariety n = leibnizVariety n ∩
      { μ : AlgSpace n | ∀ x y z : Cn n, μ (μ x y) z = μ (μ x z) y + μ x (μ y z) } by
    ext; simp [isSymLeibnizAlg_def]]
  exact (isClosed_leibnizVariety n).inter hright

theorem isClosed_lieVariety (n : ℕ) : IsClosed (lieVariety n) := by
  have halt : IsClosed { μ : AlgSpace n | ∀ x : Cn n, μ x x = 0 } := by
    rw [show { μ : AlgSpace n | ∀ x : Cn n, μ x x = 0 } =
        ⋂ x : Cn n, { μ : AlgSpace n | μ x x = 0 } by ext; simp]
    exact isClosed_iInter fun x ↦ isClosed_eq (continuous_eval_algSpace x x) continuous_const
  rw [show lieVariety n = { μ : AlgSpace n | ∀ x : Cn n, μ x x = 0 } ∩ leibnizVariety n by
    ext; simp [isLieAlg_def]]
  exact halt.inter (isClosed_leibnizVariety n)

/-- The projective variety $L_n \subseteq \mathbb{P}V_n$ of $n$-dimensional Leibniz algebras. -/
def projLeibnizVariety (n : ℕ) : Set (ℙ ℂ (AlgSpace n)) :=
  { p | ∀ μ hμ, Projectivization.mk ℂ μ hμ = p → IsLeibnizAlg μ }
/-- The projective variety $S_n \subseteq \mathbb{P}V_n$ of $n$-dimensional symmetric Leibniz
algebras. -/
def projSymLeibnizVariety (n : ℕ) : Set (ℙ ℂ (AlgSpace n)) :=
  { p | ∀ μ hμ, Projectivization.mk ℂ μ hμ = p → IsSymLeibnizAlg μ }
/-- The projective variety of $n$-dimensional Lie algebras in $\mathbb{P}V_n$. -/
def projLieVariety (n : ℕ) : Set (ℙ ℂ (AlgSpace n)) :=
  { p | ∀ μ hμ, Projectivization.mk ℂ μ hμ = p → IsLieAlg μ }

theorem projLeibnizVariety_def (n : ℕ) :
    projLeibnizVariety n =
      { p | ∀ μ hμ, Projectivization.mk ℂ μ hμ = p → IsLeibnizAlg μ } := (rfl)
theorem projSymLeibnizVariety_def (n : ℕ) :
    projSymLeibnizVariety n =
      { p | ∀ μ hμ, Projectivization.mk ℂ μ hμ = p → IsSymLeibnizAlg μ } := (rfl)
theorem projLieVariety_def (n : ℕ) :
    projLieVariety n = { p | ∀ μ hμ, Projectivization.mk ℂ μ hμ = p → IsLieAlg μ } := (rfl)

private theorem mk_mem_proj_iff {n : ℕ} {P : AlgSpace n → Prop}
    (hsmul : ∀ (c : ℂ) {μ : AlgSpace n}, P μ → P (c • μ)) {μ : AlgSpace n} (hμ : μ ≠ 0) :
    Projectivization.mk ℂ μ hμ ∈
        { p : ℙ ℂ (AlgSpace n) | ∀ μ' hμ', Projectivization.mk ℂ μ' hμ' = p → P μ' } ↔
      P μ :=
  ⟨fun h ↦ h μ hμ rfl, fun h _ hμ' heq ↦ by
    rcases (Projectivization.mk_eq_mk_iff ℂ _ μ hμ' hμ).mp heq with ⟨a, rfl⟩
    exact hsmul (a : ℂ) h⟩

@[simp, grind =] theorem mk_mem_projLeibnizVariety_iff {n : ℕ} {μ : AlgSpace n} (hμ : μ ≠ 0) :
    Projectivization.mk ℂ μ hμ ∈ projLeibnizVariety n ↔ IsLeibnizAlg μ :=
  mk_mem_proj_iff (fun c _ h ↦ isLeibnizAlg_smul c h) hμ
@[simp, grind =] theorem mk_mem_projSymLeibnizVariety_iff {n : ℕ} {μ : AlgSpace n} (hμ : μ ≠ 0) :
    Projectivization.mk ℂ μ hμ ∈ projSymLeibnizVariety n ↔ IsSymLeibnizAlg μ :=
  mk_mem_proj_iff (fun c _ h ↦ isSymLeibnizAlg_smul c h) hμ
@[simp, grind =] theorem mk_mem_projLieVariety_iff {n : ℕ} {μ : AlgSpace n} (hμ : μ ≠ 0) :
    Projectivization.mk ℂ μ hμ ∈ projLieVariety n ↔ IsLieAlg μ :=
  mk_mem_proj_iff (fun c _ h ↦ isLieAlg_smul c h) hμ

theorem projLieVariety_subset_projSymLeibnizVariety (n : ℕ) :
    projLieVariety n ⊆ projSymLeibnizVariety n := fun p hp ↦ by
  induction p using Projectivization.ind with | _ μ hμ =>
    rw [mk_mem_projSymLeibnizVariety_iff]
    exact ((mk_mem_projLieVariety_iff hμ).mp hp).isSymLeibnizAlg
theorem projSymLeibnizVariety_subset_projLeibnizVariety (n : ℕ) :
    projSymLeibnizVariety n ⊆ projLeibnizVariety n := fun p hp ↦ by
  induction p using Projectivization.ind with | _ μ hμ =>
    rw [mk_mem_projLeibnizVariety_iff]
    exact ((mk_mem_projSymLeibnizVariety_iff hμ).mp hp).isLeibnizAlg
theorem projLieVariety_subset_projLeibnizVariety (n : ℕ) :
    projLieVariety n ⊆ projLeibnizVariety n :=
  (projLieVariety_subset_projSymLeibnizVariety n).trans
    (projSymLeibnizVariety_subset_projLeibnizVariety n)

@[simp, grind =] theorem gl_smul_mem_projLeibnizVariety_iff {n : ℕ}
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (p : ℙ ℂ (AlgSpace n)) :
    g • p ∈ projLeibnizVariety n ↔ p ∈ projLeibnizVariety n := by
  induction p using Projectivization.ind with | _ _ _ => simp
@[simp, grind =] theorem gl_smul_mem_projSymLeibnizVariety_iff {n : ℕ}
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (p : ℙ ℂ (AlgSpace n)) :
    g • p ∈ projSymLeibnizVariety n ↔ p ∈ projSymLeibnizVariety n := by
  induction p using Projectivization.ind with | _ _ _ => simp
@[simp, grind =] theorem gl_smul_mem_projLieVariety_iff {n : ℕ}
    (g : LinearMap.GeneralLinearGroup ℂ (Cn n)) (p : ℙ ℂ (AlgSpace n)) :
    g • p ∈ projLieVariety n ↔ p ∈ projLieVariety n := by
  induction p using Projectivization.ind with | _ _ _ => simp

private theorem isClosed_proj_of_isClosed {n : ℕ} {S : Set (AlgSpace n)}
    {P : Set (ℙ ℂ (AlgSpace n))} (hS : IsClosed S)
    (hmem : ∀ {μ : AlgSpace n} (hμ : μ ≠ 0), Projectivization.mk ℂ μ hμ ∈ P ↔ μ ∈ S) :
    IsClosed P := by
  rw [← Projectivization.isQuotientMap_mk'.isClosed_preimage,
    show Projectivization.mk' ℂ ⁻¹' P = Subtype.val ⁻¹' S by ext ⟨_, hμ⟩; exact hmem hμ]
  exact hS.preimage continuous_subtype_val

theorem isClosed_projLeibnizVariety (n : ℕ) : IsClosed (projLeibnizVariety n) :=
  isClosed_proj_of_isClosed (isClosed_leibnizVariety n) fun hμ ↦ by simp
theorem isClosed_projSymLeibnizVariety (n : ℕ) : IsClosed (projSymLeibnizVariety n) :=
  isClosed_proj_of_isClosed (isClosed_symLeibnizVariety n) fun hμ ↦ by simp
theorem isClosed_projLieVariety (n : ℕ) : IsClosed (projLieVariety n) :=
  isClosed_proj_of_isClosed (isClosed_lieVariety n) fun hμ ↦ by simp

theorem isCompact_projLeibnizVariety (n : ℕ) : IsCompact (projLeibnizVariety n) :=
  (isClosed_projLeibnizVariety n).isCompact
theorem isCompact_projSymLeibnizVariety (n : ℕ) : IsCompact (projSymLeibnizVariety n) :=
  (isClosed_projSymLeibnizVariety n).isCompact
theorem isCompact_projLieVariety (n : ℕ) : IsCompact (projLieVariety n) :=
  (isClosed_projLieVariety n).isCompact

end AlgebraVarietyBridge

section BracketAlgBridge

/-- Wrapper equipping `Cn n` with the bracket multiplication `⁅x, y⁆ = μ x y` associated to
`μ : AlgSpace n`, bridging metric algebras with the algebraic structure theory of Section 2. -/
structure BracketAlg {n : ℕ} (μ : AlgSpace n) where
  /-- Underlying vector in `Cn n`. -/
  val : Cn n

namespace BracketAlg

variable {n : ℕ} {μ : AlgSpace n}

@[ext] theorem ext {x y : BracketAlg μ} (h : x.val = y.val) : x = y := by cases x; cases y; congr
theorem val_injective : Function.Injective (val : BracketAlg μ → Cn n) := fun _ _ ↦ ext
@[simp] theorem mk_val (x : Cn n) : (⟨x⟩ : BracketAlg μ).val = x := rfl
theorem eta (x : BracketAlg μ) : (⟨x.val⟩ : BracketAlg μ) = x := rfl

instance instZero : Zero (BracketAlg μ) := ⟨⟨0⟩⟩
instance instAdd : Add (BracketAlg μ) := ⟨fun x y ↦ ⟨x.val + y.val⟩⟩
instance instNeg : Neg (BracketAlg μ) := ⟨fun x ↦ ⟨-x.val⟩⟩
instance instSub : Sub (BracketAlg μ) := ⟨fun x y ↦ ⟨x.val - y.val⟩⟩
instance instNSMul : SMul ℕ (BracketAlg μ) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instZSMul : SMul ℤ (BracketAlg μ) := ⟨fun k x ↦ ⟨k • x.val⟩⟩
instance instSMulComplex : SMul ℂ (BracketAlg μ) := ⟨fun c x ↦ ⟨c • x.val⟩⟩
instance instBracket : Bracket (BracketAlg μ) (BracketAlg μ) := ⟨fun x y ↦ ⟨μ x.val y.val⟩⟩

@[simp, grind =] theorem zero_val : (0 : BracketAlg μ).val = 0 := (rfl)
@[simp, grind =] theorem add_val (x y : BracketAlg μ) : (x + y).val = x.val + y.val := (rfl)
@[simp, grind =] theorem neg_val (x : BracketAlg μ) : (-x).val = -x.val := (rfl)
@[simp, grind =] theorem sub_val (x y : BracketAlg μ) : (x - y).val = x.val - y.val := (rfl)
@[simp, grind =] theorem nsmul_val (k : ℕ) (x : BracketAlg μ) : (k • x).val = k • x.val := (rfl)
@[simp, grind =] theorem zsmul_val (k : ℤ) (x : BracketAlg μ) : (k • x).val = k • x.val := (rfl)
@[simp, grind =] theorem smul_val (c : ℂ) (x : BracketAlg μ) : (c • x).val = c • x.val := (rfl)
@[simp, grind =] theorem bracket_val (x y : BracketAlg μ) : ⁅x, y⁆.val = μ x.val y.val := (rfl)

instance instAddCommGroup : AddCommGroup (BracketAlg μ) :=
  Function.Injective.addCommGroup val val_injective rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
instance instModuleComplex : Module ℂ (BracketAlg μ) :=
  Function.Injective.module ℂ
    { toFun := val, map_zero' := rfl, map_add' := fun _ _ ↦ rfl } val_injective (fun _ _ ↦ rfl)
@[simp, grind =] theorem smul_real_val (r : ℝ) (x : BracketAlg μ) : (r • x).val = r • x.val := (rfl)

/-- Hermitian inner product core on `BracketAlg μ`, transferred from the standard inner product
on `Cn n`. -/
@[expose, instance_reducible]
noncomputable def innerCore (μ : AlgSpace n) : InnerProductSpace.Core ℂ (BracketAlg μ) where
  inner x y := ⟪x.val, y.val⟫_ℂ
  conj_inner_symm _ _ := inner_conj_symm _ _
  re_inner_nonneg _ := inner_self_nonneg
  definite _ hx := ext <| inner_self_eq_zero.mp hx
  add_left _ _ _ := inner_add_left _ _ _
  smul_left _ _ _ := inner_smul_left _ _ _

noncomputable instance instNormedAddCommGroup : NormedAddCommGroup (BracketAlg μ) :=
  (innerCore μ).toNormedAddCommGroup
noncomputable instance instInnerProductSpaceComplex : InnerProductSpace ℂ (BracketAlg μ) :=
  InnerProductSpace.ofCore (innerCore μ).toCore
noncomputable instance instNormedSpaceReal : NormedSpace ℝ (BracketAlg μ) :=
  NormedSpace.restrictScalars ℝ ℂ (BracketAlg μ)

@[simp, grind =] theorem inner_eq (x y : BracketAlg μ) : ⟪x, y⟫_ℂ = ⟪x.val, y.val⟫_ℂ := (rfl)
@[simp, grind =] theorem norm_eq (x : BracketAlg μ) : ‖x‖ = ‖x.val‖ :=
  (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp <| by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ) x, ← inner_self_eq_norm_sq (𝕜 := ℂ) x.val, inner_eq]

/-- Canonical $\mathbb{C}$-linear equivalence `BracketAlg μ ≃ₗ[ℂ] Cn n`. -/
def linearEquiv : BracketAlg μ ≃ₗ[ℂ] Cn n where
  toFun := val; invFun := mk; left_inv _ := rfl; right_inv _ := rfl
  map_add' _ _ := rfl; map_smul' _ _ := rfl
@[simp, grind =] theorem linearEquiv_apply (x : BracketAlg μ) : linearEquiv x = x.val := (rfl)
@[simp, grind =] theorem linearEquiv_symm_apply (x : Cn n) :
    (linearEquiv (μ := μ)).symm x = ⟨x⟩ := (rfl)

/-- Canonical $\mathbb{C}$-linear isometry equivalence `BracketAlg μ ≃ₗᵢ[ℂ] Cn n`. -/
noncomputable def linearIsometryEquiv : BracketAlg μ ≃ₗᵢ[ℂ] Cn n where
  toLinearEquiv := linearEquiv; norm_map' x := (norm_eq x).symm
@[simp, grind =] theorem linearIsometryEquiv_apply (x : BracketAlg μ) :
    linearIsometryEquiv x = x.val := (rfl)
@[simp, grind =] theorem linearIsometryEquiv_symm_apply (x : Cn n) :
    (linearIsometryEquiv (μ := μ)).symm x = ⟨x⟩ := (rfl)

instance instFiniteDimensionalComplex : FiniteDimensional ℂ (BracketAlg μ) :=
  Module.Finite.equiv (linearEquiv (μ := μ)).symm
noncomputable instance instCompleteSpace : CompleteSpace (BracketAlg μ) :=
  FiniteDimensional.completeSpace ℂ (BracketAlg μ)
theorem finrank_eq : Module.finrank ℂ (BracketAlg μ) = n := by
  rw [(linearEquiv (μ := μ)).finrank_eq, finrank_euclideanSpace_fin]

/-- Induced `LeftLeibnizRing` structure on `BracketAlg μ` when `IsLeibnizAlg μ`. -/
@[expose, instance_reducible]
def toLeftLeibnizRing (hμ : IsLeibnizAlg μ) : LeftLeibnizRing (BracketAlg μ) where
  toAddCommGroup := inferInstance; toBracket := inferInstance
  add_lie x y z := ext <| μ.map_add_left x.val y.val z.val
  lie_add x y z := ext <| μ.map_add_right x.val y.val z.val
  leibniz_lie x y z := ext <| hμ.left_leibniz x.val y.val z.val

/-- Induced `LeftLeibnizAlgebra ℂ` structure on `BracketAlg μ` when `IsLeibnizAlg μ`. -/
@[expose, instance_reducible]
def toLeftLeibnizAlgebra (hμ : IsLeibnizAlg μ) :
    @LeftLeibnizAlgebra ℂ (BracketAlg μ) _ (toLeftLeibnizRing hμ) :=
  let _ := toLeftLeibnizRing hμ
  { toModule := inferInstance
    smul_lie := fun c x y ↦ ext <| μ.map_smul_left c x.val y.val
    lie_smul := fun c x y ↦ ext <| μ.map_smul_right c x.val y.val }

/-- Induced `IsSymmetricLeibnizRing` structure on `BracketAlg μ` when `IsSymLeibnizAlg μ`. -/
theorem toIsSymmetricLeibnizRing (hμ : IsSymLeibnizAlg μ) :
    @IsSymmetricLeibnizRing (BracketAlg μ) (toLeftLeibnizRing hμ.isLeibnizAlg) :=
  let _ := toLeftLeibnizRing hμ.isLeibnizAlg
  { right_leibniz_lie := fun x y z ↦ ext <| hμ.right_leibniz x.val y.val z.val }

/-- Induced `LieRing` structure on `BracketAlg μ` when `IsLieAlg μ`. -/
@[expose, instance_reducible]
def toLieRing (hμ : IsLieAlg μ) : LieRing (BracketAlg μ) where
  toAddCommGroup := inferInstance; bracket := Bracket.bracket
  add_lie x y z := ext <| μ.map_add_left x.val y.val z.val
  lie_add x y z := ext <| μ.map_add_right x.val y.val z.val
  lie_self x := ext <| hμ.mul_self x.val
  leibniz_lie x y z := ext <| hμ.isLeibnizAlg.left_leibniz x.val y.val z.val

/-- Induced `LieAlgebra ℂ` structure on `BracketAlg μ` when `IsLieAlg μ`. -/
@[expose, instance_reducible]
def toLieAlgebra (hμ : IsLieAlg μ) : @LieAlgebra ℂ (BracketAlg μ) _ (toLieRing hμ) :=
  let _ := toLieRing hμ
  { toModule := inferInstance, lie_smul := fun c x y ↦ ext <| μ.map_smul_right c x.val y.val }

end BracketAlg

theorem idealLeftPowerSeries_top_eq {n : ℕ} {μ : AlgSpace n} (hμ : IsLeibnizAlg μ) :
    ∀ k : ℕ,
      let _ := BracketAlg.toLeftLeibnizRing hμ
      let _ := BracketAlg.toLeftLeibnizAlgebra hμ
      idealLeftPowerSeries ℂ (⊤ : Submodule ℂ (BracketAlg μ)) k =
        leftPowerSeries ℂ (BracketAlg μ) k
  | 0 => rfl
  | 1 => rfl
  | k + 2 => by
    let _ := BracketAlg.toLeftLeibnizRing hμ; let _ := BracketAlg.toLeftLeibnizAlgebra hμ
    dsimp only
    rw [idealLeftPowerSeries_succ_succ, leftPowerSeries_succ_succ,
      idealLeftPowerSeries_top_eq hμ (k + 1)]

theorem bracketAlg_isNilpotent_iff_exists_leftPowerSeries_eq_bot {n : ℕ} {μ : AlgSpace n}
    (hμ : IsLeibnizAlg μ) :
    let _ := BracketAlg.toLeftLeibnizRing hμ
    let _ := BracketAlg.toLeftLeibnizAlgebra hμ
    IsNilpotentLeibniz (BracketAlg μ) ↔
      ∃ k : ℕ, 1 ≤ k ∧ leftPowerSeries ℂ (BracketAlg μ) k = ⊥ := by
  let _ := BracketAlg.toLeftLeibnizRing hμ; let _ := BracketAlg.toLeftLeibnizAlgebra hμ
  exact isNilpotentLeibniz_iff_exists_leftPowerSeries_eq_bot ℂ (BracketAlg μ)

theorem bracketAlg_isNilpotent_iff_leibnizNilradical_eq_top {n : ℕ} {μ : AlgSpace n}
    (hμ : IsLeibnizAlg μ) :
    let _ := BracketAlg.toLeftLeibnizRing hμ
    let _ := BracketAlg.toLeftLeibnizAlgebra hμ
    IsNilpotentLeibniz (BracketAlg μ) ↔ leibnizNilradical ℂ (BracketAlg μ) = ⊤ := by
  let _ := BracketAlg.toLeftLeibnizRing hμ; let _ := BracketAlg.toLeftLeibnizAlgebra hμ
  dsimp only
  have h1 := bracketAlg_isNilpotent_iff_exists_leftPowerSeries_eq_bot hμ
  dsimp only at h1
  rw [h1, show (∃ k : ℕ, 1 ≤ k ∧ leftPowerSeries ℂ (BracketAlg μ) k = ⊥) ↔
      IsNilpotentIdeal ℂ (⊤ : Submodule ℂ (BracketAlg μ)) by
    rw [isNilpotentIdeal_iff]
    exact exists_congr fun k ↦ and_congr_right fun _ ↦ by rw [idealLeftPowerSeries_top_eq hμ k],
    isNilpotentIdeal_iff_le_leibnizNilradical ℂ (BracketAlg μ) isLeibnizIdeal_top, top_le_iff]

theorem bracketAlg_isNilpotent_iff {n : ℕ} {μ : AlgSpace n} (hμ : IsLeibnizAlg μ) :
    let _ := BracketAlg.toLeftLeibnizRing hμ
    let _ := BracketAlg.toLeftLeibnizAlgebra hμ
    IsNilpotentLeibniz (BracketAlg μ) ↔
      (∃ k : ℕ, 1 ≤ k ∧ leftPowerSeries ℂ (BracketAlg μ) k = ⊥) ∧
        leibnizNilradical ℂ (BracketAlg μ) = ⊤ :=
  ⟨fun h ↦ ⟨(bracketAlg_isNilpotent_iff_exists_leftPowerSeries_eq_bot hμ).mp h,
      (bracketAlg_isNilpotent_iff_leibnizNilradical_eq_top hμ).mp h⟩,
    fun h ↦ (bracketAlg_isNilpotent_iff_exists_leftPowerSeries_eq_bot hμ).mpr h.1⟩

end BracketAlgBridge

section MultiplicationDerivations

variable {n : ℕ}

theorem leftMulOp_mem_derivationSubalgebra {μ : AlgSpace n} (hμ : IsLeibnizAlg μ) (x : Cn n) :
    leftMulOp μ x ∈ derivationSubalgebra μ := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]; exact hμ.left_leibniz x

theorem rightMulOp_mem_derivationSubalgebra {μ : AlgSpace n} (hμ : IsSymLeibnizAlg μ) (x : Cn n) :
    rightMulOp μ x ∈ derivationSubalgebra μ := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]; exact fun y z ↦ hμ.right_leibniz y z x

theorem leftMulOp_bracket_eq {μ : AlgSpace n} (hμ : IsLeibnizAlg μ) (x y : Cn n) :
    leftMulOp μ (μ x y) = ⁅leftMulOp μ x, leftMulOp μ y⁆ := LinearMap.ext fun z ↦ by
  rw [leftMulOp_apply, LieRing.of_associative_ring_bracket, LinearMap.sub_apply,
    mul_apply_eq_comp, mul_apply_eq_comp, leftMulOp_apply, leftMulOp_apply, leftMulOp_apply]
  exact eq_sub_of_add_eq (hμ.left_leibniz x y z).symm

theorem rightMulOp_bracket_eq {μ : AlgSpace n} (hμ : IsSymLeibnizAlg μ) (x y : Cn n) :
    rightMulOp μ (μ x y) = -⁅rightMulOp μ x, rightMulOp μ y⁆ := LinearMap.ext fun z ↦ by
  rw [rightMulOp_apply, LinearMap.neg_apply, LieRing.of_associative_ring_bracket,
    LinearMap.sub_apply, mul_apply_eq_comp, mul_apply_eq_comp, rightMulOp_apply,
    rightMulOp_apply, rightMulOp_apply, neg_sub]
  exact eq_sub_of_add_eq' (hμ.right_leibniz z x y).symm

theorem rightMulOp_bracket_eq_swap {μ : AlgSpace n} (hμ : IsSymLeibnizAlg μ) (x y : Cn n) :
    rightMulOp μ (μ x y) = ⁅rightMulOp μ y, rightMulOp μ x⁆ := by
  rw [rightMulOp_bracket_eq hμ, lie_skew]

theorem lieBracket_derivation_leftMulOp {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ) (x : Cn n) : ⁅D, leftMulOp μ x⁆ = leftMulOp μ (D x) := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hD
  refine LinearMap.ext fun y ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, leftMulOp_apply, leftMulOp_apply, leftMulOp_apply, hD x y,
    add_sub_cancel_right]

theorem lieBracket_derivation_rightMulOp {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (hD : D ∈ derivationSubalgebra μ) (x : Cn n) : ⁅D, rightMulOp μ x⁆ = rightMulOp μ (D x) := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hD
  refine LinearMap.ext fun y ↦ ?_
  rw [LieRing.of_associative_ring_bracket, LinearMap.sub_apply, mul_apply_eq_comp,
    mul_apply_eq_comp, rightMulOp_apply, rightMulOp_apply, rightMulOp_apply, hD y x,
    add_sub_cancel_left]

theorem mem_center_iff_mulOp_eq_zero {μ : AlgSpace n} (x : Cn n) :
    (∀ y : Cn n, μ x y = 0 ∧ μ y x = 0) ↔ leftMulOp μ x = 0 ∧ rightMulOp μ x = 0 := by
  simp only [LinearMap.ext_iff, leftMulOp_apply, rightMulOp_apply, LinearMap.zero_apply,
    forall_and]

theorem mem_leibnizCenter_bracketAlg_iff {μ : AlgSpace n} (hμ : IsLeibnizAlg μ) (x : Cn n) :
    let _ := BracketAlg.toLeftLeibnizRing hμ
    let _ := BracketAlg.toLeftLeibnizAlgebra hμ
    (⟨x⟩ : BracketAlg μ) ∈ leibnizCenter ℂ (BracketAlg μ) ↔
      leftMulOp μ x = 0 ∧ rightMulOp μ x = 0 := by
  let _ := BracketAlg.toLeftLeibnizRing hμ; let _ := BracketAlg.toLeftLeibnizAlgebra hμ
  dsimp only
  rw [mem_leibnizCenter_iff (R := ℂ) (L := BracketAlg μ) (z := ⟨x⟩),
    ← mem_center_iff_mulOp_eq_zero]
  exact ⟨fun h y ↦ ⟨congrArg BracketAlg.val (h ⟨y⟩).1, congrArg BracketAlg.val (h ⟨y⟩).2⟩,
    fun h y ↦ ⟨BracketAlg.ext (h y.val).1, BracketAlg.ext (h y.val).2⟩⟩

end MultiplicationDerivations

end Papers.arxiv_2301_13203
