module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jia Zhao, Senrong Xu, Yu Qiao, "Post
   Lie-Yamaguti algebras, relative Rota-Baxter operators of nonzero weights, and their
   deformations", arXiv:2304.06324v1, https://arxiv.org/abs/2304.06324v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_06324.HigherDeformations
public import PaperLib.Algebra.Lie.Frobenius.Deformation
import TauCeti.Algebra.BigOperators.NatAntidiagonal

/-!
# Formal Power-Series Deformations of Relative Rota–Baxter Operators of Weight One

This module formalizes formal power-series deformations and Corollary 5.16 from Section 5.2.2 of
Jia Zhao, Senrong Xu, and Yu Qiao, *"Post Lie-Yamaguti algebras, relative Rota-Baxter operators of
nonzero weights, and their deformations"* (`arXiv:2304.06324`), under standard Lean axioms:

- **Formal power-series base change (`FormalSeriesYamaguti`, `baseChangeAlgebra`,
  `baseChangeAction`)**:
  `R⟦X⟧`-Lie–Yamaguti algebra base change on `FormalSeriesModule R G` and degree-`N` truncation
  to `BaseChangeYamaguti R (TruncPoly R N) G`.
- **Formal deformations (`formalSeriesMap`, `IsFormalDeformation`)**:
  equivalence with order-`n` deformations for all `n` (`isFormalDeformation_iff_forall_orderN`),
  antidiagonal Cauchy-convolution characterization (`isFormalDeformation_iff_antidiagonal`),
  Corollary 5.16 (`exists_formalDeformation_of_subsingleton_cohomology_two`), and a nontrivial
  formal deformation witness on `LieYamaguti.FourDimNonLie ℚ` (`fourDimFormalDef_witness`).

## Source correspondence

- `main.tex` lines 1299–1307 (Section 5.2.2, Corollary 5.16).

## Formalization notes

- None in the formal-series corollary itself; see `Papers/arxiv-2304.06324/HigherDeformations.lean`
  and `Papers/arxiv-2304.06324/README.md` for the order-`n` obstruction range note (`\label{ob}`).
-/

public section

namespace Papers.arxiv_2304_06324

universe u v w

open scoped Polynomial PowerSeries TensorProduct

/-! ### 1. Formal Power-Series Base Change `G⟦t⟧` -/

section FormalDeformations

/-- Formal power-series base change `G⟦t⟧` wrapping `FormalSeriesModule R G` with its induced
`R⟦X⟧`-Lie–Yamaguti algebra structure. -/
structure FormalSeriesYamaguti (R : Type u) (G : Type v) : Type v where
  /-- Underlying formal power series in `FormalSeriesModule R G`. -/
  val : FormalSeriesModule R G

namespace FormalSeriesYamaguti

section ModuleInstances

variable {R : Type u} {G : Type v}

@[ext] theorem ext {x y : FormalSeriesYamaguti R G} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

theorem ext_coeff {x y : FormalSeriesYamaguti R G} (h : ∀ n, x.val.coeff n = y.val.coeff n) :
    x = y := ext (FormalSeriesModule.ext h)

section AddGrp

variable [AddCommGroup G]

/-- Additive commutative group structure on `FormalSeriesYamaguti R G`. -/
instance instAddCommGroup : AddCommGroup (FormalSeriesYamaguti R G) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl } :
    FormalSeriesYamaguti R G ≃ FormalSeriesModule R G).addCommGroup

/-- Inhabited instance on `FormalSeriesYamaguti R G`. -/
instance instInhabited : Inhabited (FormalSeriesYamaguti R G) := ⟨0⟩

@[simp] theorem zero_val : (0 : FormalSeriesYamaguti R G).val = 0 := by rfl
@[simp] theorem add_val (x y : FormalSeriesYamaguti R G) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem neg_val (x : FormalSeriesYamaguti R G) : (-x).val = -x.val := by rfl
@[simp] theorem sub_val (x y : FormalSeriesYamaguti R G) : (x - y).val = x.val - y.val := by rfl
theorem coeff_zero (n : ℕ) : (0 : FormalSeriesYamaguti R G).val.coeff n = 0 := by
  rw [zero_val, FormalSeriesModule.coeff_zero]

@[simp] theorem sum_val {α : Type*} (s : Finset α) (f : α → FormalSeriesYamaguti R G) :
    (∑ a ∈ s, f a).val = ∑ a ∈ s, (f a).val := by
  classical
  induction s using Finset.induction_on with
  | empty => rfl
  | insert _ _ ha ih => simp [Finset.sum_insert ha, ih]

end AddGrp

section ModInst

variable [CommRing R] [AddCommGroup G] [Module R G]

/-- Base `R`-module structure on `FormalSeriesYamaguti R G`. -/
instance instModuleBase : Module R (FormalSeriesYamaguti R G) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl } : FormalSeriesYamaguti R G ≃+ FormalSeriesModule R G).module R

/-- `R⟦X⟧`-module structure on `FormalSeriesYamaguti R G`. -/
noncomputable instance instModulePowerSeries : Module R⟦X⟧ (FormalSeriesYamaguti R G) :=
  ({ toFun := val, invFun := mk, left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl,
     map_add' := fun _ _ ↦ rfl } : FormalSeriesYamaguti R G ≃+ FormalSeriesModule R G).module R⟦X⟧

/-- Scalar-tower compatibility `R → R⟦X⟧ → FormalSeriesYamaguti R G`. -/
instance instIsScalarTower : IsScalarTower R R⟦X⟧ (FormalSeriesYamaguti R G) where
  smul_assoc r φ x := ext (smul_assoc r φ x.val)

@[simp] theorem smul_base_val (r : R) (x : FormalSeriesYamaguti R G) :
    (r • x).val = r • x.val := by rfl
@[simp] theorem smul_val (φ : R⟦X⟧) (x : FormalSeriesYamaguti R G) :
    (φ • x).val = φ • x.val := by rfl

/-- Constant-series inclusion `g ↦ g · 1` into `FormalSeriesYamaguti R G`. -/
def inl (g : G) : FormalSeriesYamaguti R G := ⟨FormalSeriesModule.inl g⟩

@[simp] theorem inl_val (g : G) : (inl (R := R) g).val = FormalSeriesModule.inl g := by rfl
theorem coeff_inl (g : G) (n : ℕ) :
    (inl (R := R) g).val.coeff n = if n = 0 then g else 0 := by rfl

end ModInst

end ModuleInstances

section OperationsAndTrunc

variable {R : Type u} [CommRing R]

/-- `R⟦X⟧`-bilinear Cauchy-product lift of an `R`-bilinear map `M₁ →ₗ[R] M₂ →ₗ[R] M₃`. -/
noncomputable def fsBilin {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) :
    FormalSeriesYamaguti R M₁ →ₗ[R⟦X⟧] FormalSeriesYamaguti R M₂ →ₗ[R⟦X⟧]
      FormalSeriesYamaguti R M₃ where
  toFun x :=
    { toFun := fun y ↦ ⟨⟨fun n ↦ ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        B (x.val.coeff ij.1) (y.val.coeff ij.2)⟩⟩
      map_add' := fun _ _ ↦ ext_coeff fun n ↦ by simp [Finset.sum_add_distrib]
      map_smul' := fun φ y ↦ ext_coeff fun n ↦ by
        simp only [RingHom.id_apply, smul_val, FormalSeriesModule.coeff_smul, map_sum,
          map_smul, Finset.smul_sum]
        rw [← Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
            (fun a b c ↦ PowerSeries.coeff b φ • B (x.val.coeff a) (y.val.coeff c)),
          ← Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
            (fun a b c ↦ PowerSeries.coeff a φ • B (x.val.coeff b) (y.val.coeff c))]
        exact Finset.sum_congr rfl fun p _ ↦ Finset.Nat.sum_antidiagonal_swap.symm }
  map_add' _ _ := LinearMap.ext fun _ ↦ ext_coeff fun n ↦ by simp [Finset.sum_add_distrib]
  map_smul' φ x := LinearMap.ext fun y ↦ ext_coeff fun n ↦ by
    simp only [RingHom.id_apply, LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, smul_val,
      FormalSeriesModule.coeff_smul, map_sum, LinearMap.sum_apply, map_smul, Finset.smul_sum]
    exact Finset.Nat.sum_antidiagonal_sum_antidiagonal_fst n
      fun a b c ↦ PowerSeries.coeff a φ • B (x.val.coeff b) (y.val.coeff c)

@[simp] theorem coeff_fsBilin {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃) (x : FormalSeriesYamaguti R M₁)
    (y : FormalSeriesYamaguti R M₂) (n : ℕ) :
    (fsBilin B x y).val.coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, B (x.val.coeff ij.1) (y.val.coeff ij.2) := by
  rfl

/-- `R⟦X⟧`-trilinear Cauchy-product lift of an `R`-trilinear map. -/
noncomputable def fsTrilin {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄] (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄) :
    FormalSeriesYamaguti R M₁ →ₗ[R⟦X⟧] FormalSeriesYamaguti R M₂ →ₗ[R⟦X⟧]
      FormalSeriesYamaguti R M₃ →ₗ[R⟦X⟧] FormalSeriesYamaguti R M₄ where
  toFun x :=
    { toFun := fun y ↦ fsBilin (LinearMap.id : (M₃ →ₗ[R] M₄) →ₗ[R] M₃ →ₗ[R] M₄) (fsBilin T x y)
      map_add' := fun _ _ ↦ by simp only [map_add]
      map_smul' := fun _ _ ↦ by simp only [map_smul, RingHom.id_apply] }
  map_add' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, map_add]
  map_smul' _ _ := LinearMap.ext fun _ ↦ LinearMap.ext fun _ ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, map_smul, RingHom.id_apply]

@[simp] theorem coeff_fsTrilin {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄] (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄)
    (x : FormalSeriesYamaguti R M₁) (y : FormalSeriesYamaguti R M₂)
    (z : FormalSeriesYamaguti R M₃) (n : ℕ) :
    (fsTrilin T x y z).val.coeff n =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          T (x.val.coeff ij.1) (y.val.coeff ij.2) (z.val.coeff pq.2) := by
  change (∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n,
      (∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
        T (x.val.coeff ij.1) (y.val.coeff ij.2)) (z.val.coeff pq.2)) = _
  simp only [LinearMap.sum_apply]

/-- Degree-`N` truncation homomorphism `G⟦X⟧ →ₗ[R] BaseChangeYamaguti R (TruncPoly R N) G`. -/
noncomputable def toTruncPoly {M : Type*} [AddCommGroup M] [Module R M] (N : ℕ) :
    FormalSeriesYamaguti R M →ₗ[R] BaseChangeYamaguti R (TruncPoly R N) M where
  toFun x := ∑ k : Fin (N + 1), truncX R N ^ k.val • BaseChangeYamaguti.inl (x.val.coeff k.val)
  map_add' _ _ := by simp [smul_add, Finset.sum_add_distrib]
  map_smul' r x := by
    simp only [smul_base_val, FormalSeriesModule.coeff_smul_base, BaseChangeYamaguti.inl_smul,
      Finset.smul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by rw [smul_comm, algebraMap_smul, RingHom.id_apply]

theorem truncVal_toTruncPoly {M : Type*} [AddCommGroup M] [Module R M]
    {N s : ℕ} (hs : s ≤ N) (x : FormalSeriesYamaguti R M) :
    truncVal N s (toTruncPoly N x) = x.val.coeff s := by
  rw [toTruncPoly, LinearMap.coe_mk, AddHom.coe_mk, truncVal_sum]
  simp_rw [truncVal_X_pow_smul_inl hs]
  rw [Finset.sum_eq_single ⟨s, Nat.lt_succ_of_le hs⟩]
  · simp
  · intro k _ hk; exact ite_eq_right_iff.mpr fun h ↦ (hk (Fin.ext h)).elim
  · exact fun hk ↦ (hk (Finset.mem_univ _)).elim

theorem eq_of_toTruncPoly {M : Type*} [AddCommGroup M] [Module R M]
    {x y : FormalSeriesYamaguti R M} (h : ∀ N : ℕ, toTruncPoly N x = toTruncPoly N y) :
    x = y := ext_coeff fun N ↦ by
  rw [← truncVal_toTruncPoly (le_refl N), h N, truncVal_toTruncPoly (le_refl N)]

theorem eq_zero_of_toTruncPoly {M : Type*} [AddCommGroup M] [Module R M]
    {x : FormalSeriesYamaguti R M} (h : ∀ N : ℕ, toTruncPoly N x = 0) : x = 0 :=
  eq_of_toTruncPoly fun N ↦ by rw [h N, map_zero]

theorem toTruncPoly_inl {M : Type*} [AddCommGroup M] [Module R M] (N : ℕ) (m : M) :
    toTruncPoly N (inl (R := R) m) = BaseChangeYamaguti.inl (R := R) (S := TruncPoly R N) m := by
  rw [baseChange_truncPoly_ext]; intro s hs
  rw [truncVal_toTruncPoly hs, coeff_inl, truncVal_inl hs]

theorem toTruncPoly_fsBilin {M₁ M₂ M₃ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    (N : ℕ) (B : M₁ →ₗ[R] M₂ →ₗ[R] M₃)
    (BS : BaseChangeYamaguti R (TruncPoly R N) M₁ →ₗ[TruncPoly R N]
      BaseChangeYamaguti R (TruncPoly R N) M₂ →ₗ[TruncPoly R N]
      BaseChangeYamaguti R (TruncPoly R N) M₃)
    (hBS : ∀ {s : ℕ}, s ≤ N → ∀ a b, truncVal N s (BS a b) =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s, B (truncVal N ij.1 a) (truncVal N ij.2 b))
    (x : FormalSeriesYamaguti R M₁) (y : FormalSeriesYamaguti R M₂) :
    toTruncPoly N (fsBilin B x y) = BS (toTruncPoly N x) (toTruncPoly N y) := by
  rw [baseChange_truncPoly_ext]; intro s hs
  rw [truncVal_toTruncPoly hs, hBS hs, coeff_fsBilin]
  exact Finset.sum_congr rfl fun ij hij ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [truncVal_toTruncPoly (by omega), truncVal_toTruncPoly (by omega)]

theorem toTruncPoly_fsTrilin {M₁ M₂ M₃ M₄ : Type*} [AddCommGroup M₁] [Module R M₁]
    [AddCommGroup M₂] [Module R M₂] [AddCommGroup M₃] [Module R M₃]
    [AddCommGroup M₄] [Module R M₄] (N : ℕ) (T : M₁ →ₗ[R] M₂ →ₗ[R] M₃ →ₗ[R] M₄)
    (TS : BaseChangeYamaguti R (TruncPoly R N) M₁ →ₗ[TruncPoly R N]
      BaseChangeYamaguti R (TruncPoly R N) M₂ →ₗ[TruncPoly R N]
      BaseChangeYamaguti R (TruncPoly R N) M₃ →ₗ[TruncPoly R N]
      BaseChangeYamaguti R (TruncPoly R N) M₄)
    (hTS : ∀ {s : ℕ}, s ≤ N → ∀ a b c, truncVal N s (TS a b c) =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          T (truncVal N ij.1 a) (truncVal N ij.2 b) (truncVal N pq.2 c))
    (x : FormalSeriesYamaguti R M₁) (y : FormalSeriesYamaguti R M₂)
    (z : FormalSeriesYamaguti R M₃) :
    toTruncPoly N (fsTrilin T x y z) =
      TS (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z) := by
  rw [baseChange_truncPoly_ext]; intro s hs
  rw [truncVal_toTruncPoly hs, hTS hs, coeff_fsTrilin]
  exact Finset.sum_congr rfl fun pq hpq ↦ Finset.sum_congr rfl fun ij hij ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hpq
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [truncVal_toTruncPoly (by omega), truncVal_toTruncPoly (by omega),
      truncVal_toTruncPoly (by omega)]

end OperationsAndTrunc

section LieYamagutiInstances

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]
variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

theorem toTruncPoly_fsBracket (LYG : LieYamaguti.Algebra R G) (N : ℕ)
    (x y : FormalSeriesYamaguti R G) :
    toTruncPoly N (fsBilin LYG.bracket x y) =
      (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).bracket
        (toTruncPoly N x) (toTruncPoly N y) :=
  toTruncPoly_fsBilin N LYG.bracket
    (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).bracket
    (fun hs a b ↦ truncVal_bracket hs LYG a b) x y

theorem toTruncPoly_fsTriple (LYG : LieYamaguti.Algebra R G) (N : ℕ)
    (x y z : FormalSeriesYamaguti R G) :
    toTruncPoly N (fsTrilin LYG.triple x y z) =
      (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).triple
        (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z) :=
  toTruncPoly_fsTrilin N LYG.triple
    (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).triple
    (fun hs a b c ↦ truncVal_triple hs LYG a b c) x y z

/-- Bundled `R⟦X⟧`-Lie–Yamaguti algebra structure on `FormalSeriesYamaguti R G` induced by
`LYG : LieYamaguti.Algebra R G`. -/
noncomputable def baseChangeAlgebra (LYG : LieYamaguti.Algebra R G) :
    LieYamaguti.Algebra R⟦X⟧ (FormalSeriesYamaguti R G) where
  bracket := fsBilin LYG.bracket
  triple := fsTrilin LYG.triple
  bracket_skew x y := eq_of_toTruncPoly fun N ↦ by
    rw [map_neg, toTruncPoly_fsBracket, toTruncPoly_fsBracket,
      (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).bracket_skew]
  triple_skew_left x y z := eq_of_toTruncPoly fun N ↦ by
    rw [map_neg, toTruncPoly_fsTriple, toTruncPoly_fsTriple,
      (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).triple_skew_left]
  jacobi_add_triple x y z := eq_zero_of_toTruncPoly fun N ↦ by
    simp only [map_add, toTruncPoly_fsBracket, toTruncPoly_fsTriple]
    exact (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).jacobi_add_triple
      (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z)
  triple_bracket_cycle x y z w := eq_zero_of_toTruncPoly fun N ↦ by
    simp only [map_add, toTruncPoly_fsBracket, toTruncPoly_fsTriple]
    exact (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).triple_bracket_cycle
      (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z) (toTruncPoly N w)
  triple_bracket_right x y u v := eq_of_toTruncPoly fun N ↦ by
    simp only [map_add, toTruncPoly_fsBracket, toTruncPoly_fsTriple]
    exact (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).triple_bracket_right
      (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u) (toTruncPoly N v)
  triple_triple u v x y z := eq_of_toTruncPoly fun N ↦ by
    simp only [map_add, toTruncPoly_fsTriple]
    exact (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).triple_triple
      (toTruncPoly N u) (toTruncPoly N v) (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z)

/-- Definitional equality for the binary bracket of `baseChangeAlgebra LYG`. -/
theorem baseChangeAlgebra_bracket (LYG : LieYamaguti.Algebra R G) :
    (baseChangeAlgebra LYG).bracket = fsBilin LYG.bracket := by rfl

/-- Definitional equality for the ternary bracket of `baseChangeAlgebra LYG`. -/
theorem baseChangeAlgebra_triple (LYG : LieYamaguti.Algebra R G) :
    (baseChangeAlgebra LYG).triple = fsTrilin LYG.triple := by rfl

@[simp] theorem coeff_baseChangeAlgebra_bracket (LYG : LieYamaguti.Algebra R G)
    (x y : FormalSeriesYamaguti R G) (n : ℕ) :
    ((baseChangeAlgebra LYG).bracket x y).val.coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        LYG.bracket (x.val.coeff ij.1) (y.val.coeff ij.2) := by rfl

@[simp] theorem coeff_baseChangeAlgebra_triple (LYG : LieYamaguti.Algebra R G)
    (x y z : FormalSeriesYamaguti R G) (n : ℕ) :
    ((baseChangeAlgebra LYG).triple x y z).val.coeff n =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          LYG.triple (x.val.coeff ij.1) (y.val.coeff ij.2) (z.val.coeff pq.2) := by
  rw [baseChangeAlgebra_triple, coeff_fsTrilin]

private theorem toTruncPoly_baseChangeAlgebra_bracket (LYG : LieYamaguti.Algebra R G) (N : ℕ)
    (x y : FormalSeriesYamaguti R G) :
    toTruncPoly N ((baseChangeAlgebra LYG).bracket x y) =
      (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).bracket
        (toTruncPoly N x) (toTruncPoly N y) :=
  toTruncPoly_fsBracket LYG N x y

private theorem toTruncPoly_baseChangeAlgebra_triple (LYG : LieYamaguti.Algebra R G) (N : ℕ)
    (x y z : FormalSeriesYamaguti R G) :
    toTruncPoly N ((baseChangeAlgebra LYG).triple x y z) =
      (BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYG).triple
        (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z) :=
  toTruncPoly_fsTriple LYG N x y z

variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

/-- Base-changed operator `ρ_{R⟦X⟧}` on `FormalSeriesYamaguti`. -/
noncomputable def fsRho (act : LieYamaguti.Action LYG LYH) :
    FormalSeriesYamaguti R G →ₗ[R⟦X⟧] Module.End R⟦X⟧ (FormalSeriesYamaguti R H) :=
  fsBilin act.rho

/-- Base-changed operator `θ_{R⟦X⟧}` on `FormalSeriesYamaguti`. -/
noncomputable def fsTheta (act : LieYamaguti.Action LYG LYH) :
    FormalSeriesYamaguti R G →ₗ[R⟦X⟧] FormalSeriesYamaguti R G →ₗ[R⟦X⟧]
      Module.End R⟦X⟧ (FormalSeriesYamaguti R H) :=
  fsTrilin act.theta

/-- Base-changed operator `D_{R⟦X⟧}` on `FormalSeriesYamaguti`. -/
noncomputable def fsDerivOp (act : LieYamaguti.Action LYG LYH) :
    FormalSeriesYamaguti R G →ₗ[R⟦X⟧] FormalSeriesYamaguti R G →ₗ[R⟦X⟧]
      Module.End R⟦X⟧ (FormalSeriesYamaguti R H) :=
  fsTrilin act.derivOp

private theorem toTruncPoly_fsRho (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (x : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) :
    toTruncPoly N (fsRho act x u) =
      (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho
        (toTruncPoly N x) (toTruncPoly N u) :=
  toTruncPoly_fsBilin N act.rho
    (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho
    (fun hs a b ↦ truncVal_rho hs act a b) x u

private theorem toTruncPoly_fsTheta (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (x y : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) :
    toTruncPoly N (fsTheta act x y u) =
      (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta
        (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u) :=
  toTruncPoly_fsTrilin N act.theta
    (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta
    (fun hs a b c ↦ truncVal_theta hs act a b c) x y u

private theorem toTruncPoly_fsDerivOp (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (x y : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) :
    toTruncPoly N (fsDerivOp act x y u) =
      (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).derivOp
        (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u) :=
  toTruncPoly_fsTrilin N act.derivOp
    (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).derivOp
    (fun hs a b c ↦ truncVal_derivOp hs act a b c) x y u

/-- Base-changed `R⟦X⟧`-Lie–Yamaguti action on `FormalSeriesYamaguti`. -/
noncomputable def baseChangeAction (act : LieYamaguti.Action LYG LYH) :
    LieYamaguti.Action (baseChangeAlgebra LYG) (baseChangeAlgebra LYH) where
  rho := fsRho act
  theta := fsTheta act
  derivOp := fsDerivOp act
  r1 x y := LinearMap.ext fun u ↦ eq_zero_of_toTruncPoly fun N ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      toTruncPoly_fsDerivOp, toTruncPoly_fsTheta, toTruncPoly_fsRho,
      toTruncPoly_baseChangeAlgebra_bracket]
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply,
      LinearMap.zero_apply] using
      congrArg (fun f : Module.End (TruncPoly R N) _ ↦ f (toTruncPoly N u))
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).r1
          (toTruncPoly N x) (toTruncPoly N y))
  r2 x y z := LinearMap.ext fun u ↦ eq_zero_of_toTruncPoly fun N ↦ by
    simp only [LinearMap.add_apply, map_add, toTruncPoly_fsDerivOp,
      toTruncPoly_baseChangeAlgebra_bracket]
    simpa only [LinearMap.add_apply, LinearMap.zero_apply] using
      congrArg (fun f : Module.End (TruncPoly R N) _ ↦ f (toTruncPoly N u))
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).r2
          (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z))
  r3 x y z := LinearMap.ext fun u ↦ eq_of_toTruncPoly fun N ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, toTruncPoly_fsTheta,
      toTruncPoly_fsRho, toTruncPoly_baseChangeAlgebra_bracket]
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply] using
      congrArg (fun f : Module.End (TruncPoly R N) _ ↦ f (toTruncPoly N u))
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).r3
          (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z))
  r4 x y z := LinearMap.ext fun u ↦ eq_of_toTruncPoly fun N ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, toTruncPoly_fsDerivOp,
      toTruncPoly_fsRho, toTruncPoly_baseChangeAlgebra_triple]
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply] using
      congrArg (fun f : Module.End (TruncPoly R N) _ ↦ f (toTruncPoly N u))
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).r4
          (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z))
  r5 x y z := LinearMap.ext fun u ↦ eq_of_toTruncPoly fun N ↦ by
    simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, toTruncPoly_fsTheta,
      toTruncPoly_fsRho, toTruncPoly_baseChangeAlgebra_bracket]
    simpa only [LinearMap.sub_apply, LinearMap.comp_apply] using
      congrArg (fun f : Module.End (TruncPoly R N) _ ↦ f (toTruncPoly N u))
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).r5
          (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z))
  r6 u v x y := LinearMap.ext fun w ↦ eq_of_toTruncPoly fun N ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      toTruncPoly_fsDerivOp, toTruncPoly_fsTheta, toTruncPoly_baseChangeAlgebra_triple]
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using
      congrArg (fun f : Module.End (TruncPoly R N) _ ↦ f (toTruncPoly N w))
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).r6
          (toTruncPoly N u) (toTruncPoly N v) (toTruncPoly N x) (toTruncPoly N y))
  r7 u x y z := LinearMap.ext fun w ↦ eq_of_toTruncPoly fun N ↦ by
    simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply, map_sub, map_add,
      toTruncPoly_fsDerivOp, toTruncPoly_fsTheta, toTruncPoly_baseChangeAlgebra_triple]
    simpa only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.comp_apply] using
      congrArg (fun f : Module.End (TruncPoly R N) _ ↦ f (toTruncPoly N w))
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).r7
          (toTruncPoly N u) (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N z))
  rho_mem_center' x u := (baseChangeAlgebra LYH).mem_center_iff.mpr
    ⟨fun v ↦ eq_zero_of_toTruncPoly fun N ↦ by
      rw [toTruncPoly_baseChangeAlgebra_bracket, toTruncPoly_fsRho]
      exact ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYH).mem_center_iff.mp
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho_mem_center
          (toTruncPoly N x) (toTruncPoly N u))).1 (toTruncPoly N v),
     fun v w ↦ eq_zero_of_toTruncPoly fun N ↦ by
      rw [toTruncPoly_baseChangeAlgebra_triple, toTruncPoly_fsRho]
      exact ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYH).mem_center_iff.mp
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho_mem_center
          (toTruncPoly N x) (toTruncPoly N u))).2.1 (toTruncPoly N v) (toTruncPoly N w),
     fun v w ↦ eq_zero_of_toTruncPoly fun N ↦ by
      rw [toTruncPoly_baseChangeAlgebra_triple, toTruncPoly_fsRho]
      exact ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYH).mem_center_iff.mp
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho_mem_center
          (toTruncPoly N x) (toTruncPoly N u))).2.2 (toTruncPoly N v) (toTruncPoly N w)⟩
  theta_mem_center' x y u := (baseChangeAlgebra LYH).mem_center_iff.mpr
    ⟨fun v ↦ eq_zero_of_toTruncPoly fun N ↦ by
      rw [toTruncPoly_baseChangeAlgebra_bracket, toTruncPoly_fsTheta]
      exact ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYH).mem_center_iff.mp
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta_mem_center
          (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u))).1 (toTruncPoly N v),
     fun v w ↦ eq_zero_of_toTruncPoly fun N ↦ by
      rw [toTruncPoly_baseChangeAlgebra_triple, toTruncPoly_fsTheta]
      exact ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYH).mem_center_iff.mp
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta_mem_center
          (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u))).2.1
        (toTruncPoly N v) (toTruncPoly N w),
     fun v w ↦ eq_zero_of_toTruncPoly fun N ↦ by
      rw [toTruncPoly_baseChangeAlgebra_triple, toTruncPoly_fsTheta]
      exact ((BaseChangeYamaguti.baseChangeAlgebra (TruncPoly R N) LYH).mem_center_iff.mp
        ((BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta_mem_center
          (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u))).2.2
        (toTruncPoly N v) (toTruncPoly N w)⟩
  rho_bracket_eq_zero' x u v := eq_zero_of_toTruncPoly fun N ↦ by
    rw [toTruncPoly_fsRho, toTruncPoly_baseChangeAlgebra_bracket]
    exact (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho_bracket_eq_zero
      (toTruncPoly N x) (toTruncPoly N u) (toTruncPoly N v)
  theta_bracket_eq_zero' x y u v := eq_zero_of_toTruncPoly fun N ↦ by
    rw [toTruncPoly_fsTheta, toTruncPoly_baseChangeAlgebra_bracket]
    exact (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta_bracket_eq_zero
      (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u) (toTruncPoly N v)
  rho_triple_eq_zero' x u v w := eq_zero_of_toTruncPoly fun N ↦ by
    rw [toTruncPoly_fsRho, toTruncPoly_baseChangeAlgebra_triple]
    exact (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho_triple_eq_zero
      (toTruncPoly N x) (toTruncPoly N u) (toTruncPoly N v) (toTruncPoly N w)
  theta_triple_eq_zero' x y u v w := eq_zero_of_toTruncPoly fun N ↦ by
    rw [toTruncPoly_fsTheta, toTruncPoly_baseChangeAlgebra_triple]
    exact (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta_triple_eq_zero
      (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u) (toTruncPoly N v) (toTruncPoly N w)

/-- Definitional equality for `(baseChangeAction act).rho`. -/
theorem baseChangeAction_rho (act : LieYamaguti.Action LYG LYH) :
    (baseChangeAction act).rho = fsRho act := by rfl

/-- Definitional equality for `(baseChangeAction act).theta`. -/
theorem baseChangeAction_theta (act : LieYamaguti.Action LYG LYH) :
    (baseChangeAction act).theta = fsTheta act := by rfl

/-- Definitional equality for `(baseChangeAction act).derivOp`. -/
theorem baseChangeAction_derivOp (act : LieYamaguti.Action LYG LYH) :
    (baseChangeAction act).derivOp = fsDerivOp act := by rfl

@[simp] theorem baseChangeAction_rho_coeff (act : LieYamaguti.Action LYG LYH)
    (x : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) (n : ℕ) :
    ((baseChangeAction act).rho x u).val.coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n,
        act.rho (x.val.coeff ij.1) (u.val.coeff ij.2) := by
  rfl

@[simp] theorem baseChangeAction_theta_coeff (act : LieYamaguti.Action LYG LYH)
    (x y : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) (n : ℕ) :
    ((baseChangeAction act).theta x y u).val.coeff n =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          act.theta (x.val.coeff ij.1) (y.val.coeff ij.2) (u.val.coeff pq.2) := by
  rw [baseChangeAction_theta]; exact coeff_fsTrilin act.theta x y u n

@[simp] theorem baseChangeAction_derivOp_coeff (act : LieYamaguti.Action LYG LYH)
    (x y : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) (n : ℕ) :
    ((baseChangeAction act).derivOp x y u).val.coeff n =
      ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal n,
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
          act.derivOp (x.val.coeff ij.1) (y.val.coeff ij.2) (u.val.coeff pq.2) := by
  rw [baseChangeAction_derivOp]; exact coeff_fsTrilin act.derivOp x y u n

private theorem toTruncPoly_baseChangeAction_rho (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (x : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) :
    toTruncPoly N ((baseChangeAction act).rho x u) =
      (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).rho
        (toTruncPoly N x) (toTruncPoly N u) :=
  toTruncPoly_fsRho act N x u

private theorem toTruncPoly_baseChangeAction_theta (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (x y : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) :
    toTruncPoly N ((baseChangeAction act).theta x y u) =
      (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).theta
        (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u) :=
  toTruncPoly_fsTheta act N x y u

private theorem toTruncPoly_baseChangeAction_derivOp (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (x y : FormalSeriesYamaguti R G) (u : FormalSeriesYamaguti R H) :
    toTruncPoly N ((baseChangeAction act).derivOp x y u) =
      (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act).derivOp
        (toTruncPoly N x) (toTruncPoly N y) (toTruncPoly N u) :=
  toTruncPoly_fsDerivOp act N x y u

end LieYamagutiInstances

end FormalSeriesYamaguti

/-- `R⟦X⟧`-linear lift `T_t = ∑_{k ≥ 0} F_k t^k` from `FormalSeriesYamaguti R H` to
`FormalSeriesYamaguti R G`. -/
noncomputable def formalSeriesMap (R : Type u) [CommRing R] {G : Type v} {H : Type w}
    [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H] (F : ℕ → H →ₗ[R] G) :
    FormalSeriesYamaguti R H →ₗ[R⟦X⟧] FormalSeriesYamaguti R G where
  toFun x := ⟨FormalSeriesModule.seriesLinearMap F x.val⟩
  map_add' _ _ := FormalSeriesYamaguti.ext (map_add _ _ _)
  map_smul' _ _ := FormalSeriesYamaguti.ext (map_smul _ _ _)

section FormalSeriesMaps

variable {R : Type u} {G : Type v} {H : Type w} [CommRing R]

section LinearSeriesMap

variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]

theorem formalSeriesMap_def (F : ℕ → H →ₗ[R] G) (x : FormalSeriesYamaguti R H) :
    formalSeriesMap R F x = ⟨FormalSeriesModule.seriesLinearMap F x.val⟩ := by rfl

@[simp] theorem coeff_formalSeriesMap (F : ℕ → H →ₗ[R] G)
    (x : FormalSeriesYamaguti R H) (n : ℕ) :
    (formalSeriesMap R F x).val.coeff n =
      ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal n, F ij.1 (x.val.coeff ij.2) := by rfl

theorem coeff_formalSeriesMap_inl (F : ℕ → H →ₗ[R] G) (u : H) (n : ℕ) :
    (formalSeriesMap R F (FormalSeriesYamaguti.inl u)).val.coeff n = F n u :=
  FormalSeriesModule.coeff_seriesLinearMap_inl F u n

private theorem toTruncPoly_formalSeriesMap (N : ℕ) (F : ℕ → H →ₗ[R] G)
    (x : FormalSeriesYamaguti R H) :
    FormalSeriesYamaguti.toTruncPoly N (formalSeriesMap R F x) =
      orderNMap R N F (FormalSeriesYamaguti.toTruncPoly N x) := by
  rw [baseChange_truncPoly_ext]; intro s hs
  rw [FormalSeriesYamaguti.truncVal_toTruncPoly hs, truncVal_orderNMap hs, coeff_formalSeriesMap]
  exact Finset.sum_congr rfl fun ij hij ↦ by
    have := Finset.HasAntidiagonal.mem_antidiagonal.mp hij
    rw [FormalSeriesYamaguti.truncVal_toTruncPoly (by omega)]

end LinearSeriesMap

variable [AddCommGroup G] [Module R G] [AddCommGroup H] [Module R H]
variable {LYG : LieYamaguti.Algebra R G} {LYH : LieYamaguti.Algebra R H}

private theorem toTruncPoly_rboBinaryDefect (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (F : ℕ → H →ₗ[R] G) (x y : FormalSeriesYamaguti R H) :
    FormalSeriesYamaguti.toTruncPoly N
      (rboBinaryDefect (FormalSeriesYamaguti.baseChangeAction act)
        (formalSeriesMap R F) x y) =
      rboBinaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act)
        (orderNMap R N F) (FormalSeriesYamaguti.toTruncPoly N x)
        (FormalSeriesYamaguti.toTruncPoly N y) := by
  simp only [rboBinaryDefect_apply, map_sub, map_add,
    FormalSeriesYamaguti.toTruncPoly_baseChangeAlgebra_bracket, toTruncPoly_formalSeriesMap,
    FormalSeriesYamaguti.toTruncPoly_baseChangeAction_rho]

private theorem toTruncPoly_rboTernaryDefect (act : LieYamaguti.Action LYG LYH) (N : ℕ)
    (F : ℕ → H →ₗ[R] G) (x y z : FormalSeriesYamaguti R H) :
    FormalSeriesYamaguti.toTruncPoly N
      (rboTernaryDefect (FormalSeriesYamaguti.baseChangeAction act)
        (formalSeriesMap R F) x y z) =
      rboTernaryDefect (BaseChangeYamaguti.baseChangeAction (TruncPoly R N) act)
        (orderNMap R N F) (FormalSeriesYamaguti.toTruncPoly N x)
        (FormalSeriesYamaguti.toTruncPoly N y) (FormalSeriesYamaguti.toTruncPoly N z) := by
  simp only [rboTernaryDefect_apply, map_sub, map_add,
    FormalSeriesYamaguti.toTruncPoly_baseChangeAlgebra_triple, toTruncPoly_formalSeriesMap,
    FormalSeriesYamaguti.toTruncPoly_baseChangeAction_derivOp,
    FormalSeriesYamaguti.toTruncPoly_baseChangeAction_theta]

/-- Formal power-series deformation `T_t = ∑_{k ≥ 0} F_k t^k` of a weight-`1` relative
Rota–Baxter operator `T`. -/
def IsFormalDeformation (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (F : ℕ → H →ₗ[R] G) : Prop :=
  F 0 = T ∧
    LieYamaguti.IsRelativeRotaBaxterOp (FormalSeriesYamaguti.baseChangeAction act) 1
      (formalSeriesMap R F)

/-- Definitional equivalence for `IsFormalDeformation`. -/
theorem isFormalDeformation_def (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (F : ℕ → H →ₗ[R] G) :
    IsFormalDeformation act T F ↔
      F 0 = T ∧ LieYamaguti.IsRelativeRotaBaxterOp
        (FormalSeriesYamaguti.baseChangeAction act) 1 (formalSeriesMap R F) :=
  by rfl

/-- A power-series sequence `F` defines a formal deformation of `T` if and only if `F` defines an
order-`n` deformation of `T` for every `n : ℕ`. -/
theorem isFormalDeformation_iff_forall_orderN (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (F : ℕ → H →ₗ[R] G) :
    IsFormalDeformation act T F ↔ ∀ n : ℕ, IsOrderNDeformation act T n F := by
  refine ⟨fun ⟨h0, hdef⟩ n ↦ (isOrderNDeformation_iff_inl act T n F).mpr ⟨h0, fun u v ↦ ?_,
      fun u v w ↦ ?_⟩, fun hn ↦
      ⟨((isOrderNDeformation_def act T 0 F).mp (hn 0)).1,
        (isRelativeRotaBaxterOp_one_iff_defect _ _).mpr
          ⟨fun x y ↦ FormalSeriesYamaguti.eq_zero_of_toTruncPoly fun N ↦ ?_,
            fun x y z ↦ FormalSeriesYamaguti.eq_zero_of_toTruncPoly fun N ↦ ?_⟩⟩⟩
  · have hb := ((isRelativeRotaBaxterOp_one_iff_defect _ _).mp hdef).1
      (FormalSeriesYamaguti.inl u) (FormalSeriesYamaguti.inl v)
    have ht := congrArg (FormalSeriesYamaguti.toTruncPoly n) hb
    rw [toTruncPoly_rboBinaryDefect, FormalSeriesYamaguti.toTruncPoly_inl,
      FormalSeriesYamaguti.toTruncPoly_inl, map_zero] at ht; exact ht
  · have htr := ((isRelativeRotaBaxterOp_one_iff_defect _ _).mp hdef).2
      (FormalSeriesYamaguti.inl u) (FormalSeriesYamaguti.inl v) (FormalSeriesYamaguti.inl w)
    have ht := congrArg (FormalSeriesYamaguti.toTruncPoly n) htr
    rw [toTruncPoly_rboTernaryDefect, FormalSeriesYamaguti.toTruncPoly_inl,
      FormalSeriesYamaguti.toTruncPoly_inl, FormalSeriesYamaguti.toTruncPoly_inl, map_zero] at ht
    exact ht
  · rw [toTruncPoly_rboBinaryDefect,
      ((isRelativeRotaBaxterOp_one_iff_defect _ _).mp
        ((isOrderNDeformation_def act T N F).mp (hn N)).2).1]
  · rw [toTruncPoly_rboTernaryDefect,
      ((isRelativeRotaBaxterOp_one_iff_defect _ _).mp
        ((isOrderNDeformation_def act T N F).mp (hn N)).2).2]

theorem IsFormalDeformation.isOrderNDeformation {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    {F : ℕ → H →ₗ[R] G} (hdef : IsFormalDeformation act T F) (n : ℕ) :
    IsOrderNDeformation act T n F :=
  (isFormalDeformation_iff_forall_orderN act T F).mp hdef n

theorem IsFormalDeformation.isRelativeRotaBaxterOp {act : LieYamaguti.Action LYG LYH}
    {T : H →ₗ[R] G}
    {F : ℕ → H →ₗ[R] G} (hdef : IsFormalDeformation act T F) :
    LieYamaguti.IsRelativeRotaBaxterOp act 1 T :=
  (hdef.isOrderNDeformation 0).isRelativeRotaBaxterOp

/-- Antidiagonal Cauchy-convolution characterization of a formal deformation. -/
theorem isFormalDeformation_iff_antidiagonal (act : LieYamaguti.Action LYG LYH) (T : H →ₗ[R] G)
    (F : ℕ → H →ₗ[R] G) :
    IsFormalDeformation act T F ↔
      F 0 = T ∧
      (∀ (s : ℕ) (u v : H),
        ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal s,
          (LYG.bracket (F ij.1 u) (F ij.2 v) -
            F ij.1 (act.rho (F ij.2 u) v - act.rho (F ij.2 v) u)) =
          F s (LYH.bracket u v)) ∧
      (∀ (s : ℕ) (u v w : H),
        ∑ pq ∈ Finset.HasAntidiagonal.antidiagonal s,
          ∑ ij ∈ Finset.HasAntidiagonal.antidiagonal pq.1,
            (LYG.triple (F ij.1 u) (F ij.2 v) (F pq.2 w) -
              F ij.1 (act.derivOp (F ij.2 u) (F pq.2 v) w +
                act.theta (F ij.2 v) (F pq.2 w) u - act.theta (F ij.2 u) (F pq.2 w) v)) =
          F s (LYH.triple u v w)) := by
  rw [isFormalDeformation_iff_forall_orderN]
  refine ⟨fun h ↦ ⟨((isOrderNDeformation_def act T 0 F).mp (h 0)).1,
      fun s ↦ ((isOrderNDeformation_iff_antidiagonal act T s F).mp (h s)).2.1 s le_rfl,
      fun s ↦ ((isOrderNDeformation_iff_antidiagonal act T s F).mp (h s)).2.2 s le_rfl⟩,
    fun ⟨h0, hb, ht⟩ n ↦ (isOrderNDeformation_iff_antidiagonal act T n F).mpr
      ⟨h0, fun s _ ↦ hb s, fun s _ ↦ ht s⟩⟩

/-- **Corollary 5.16** (`main.tex:1305–1307`): if `ℋ_T^2(H, G) = 0`, then every `1`-cocycle
`𝔗₁ ∈ 𝒵_T^1(H, G)` is the infinitesimal of a formal deformation `F` of `T` with `F 1 = 𝔗₁`. -/
theorem exists_formalDeformation_of_subsingleton_cohomology_two [Invertible (2 : R)]
    {act : LieYamaguti.Action LYG LYH} {T : H →ₗ[R] G}
    (hT : LieYamaguti.IsRelativeRotaBaxterOp act 1 T)
    [Subsingleton (RBOCohomology act T hT 2)]
    {𝔗₁ : H →ₗ[R] G}
    (hcoc : (RBOCochain.oneEquiv act T hT).symm 𝔗₁ ∈ rboCocycles act T hT 1) :
    ∃ F : ℕ → H →ₗ[R] G, IsFormalDeformation act T F ∧ F 1 = 𝔗₁ := by
  classical
  let S₀ : ℕ → H →ₗ[R] G := fun | 0 => T | 1 => 𝔗₁ | _ + 2 => 0
  have hS₀ : IsOrderNDeformation act T 1 S₀ :=
    (isOrderNDeformation_one_iff_cocycle act T hT rfl).mpr hcoc
  let step : ∀ (m : ℕ) (c : { S : ℕ → H →ₗ[R] G // IsOrderNDeformation act T (m + 1) S }),
      { S : ℕ → H →ₗ[R] G // IsOrderNDeformation act T (m + 2) S } := fun m c ↦
    let hext : ∃ T_next,
        IsOrderNDeformation act T (m + 2) (extendSeq c.1 (m + 1) T_next) :=
      (isExtendableOrderNDeformation_def act T (m + 1) c.1).mp
        ((isExtendableOrderNDeformation_iff_obstructionClass_eq_zero hT c.2).mpr
          (Subsingleton.elim _ 0))
    ⟨extendSeq c.1 (m + 1) (Classical.choose hext), Classical.choose_spec hext⟩
  let chain : (m : ℕ) → { S : ℕ → H →ₗ[R] G // IsOrderNDeformation act T (m + 1) S } :=
    Nat.rec ⟨S₀, hS₀⟩ step
  have hagree : ∀ (m d k : ℕ), k ≤ m + 1 → (chain (m + d)).1 k = (chain m).1 k := by
    intro m d; induction d with
    | zero => intro _ _; rfl
    | succ d ih =>
      intro k hk
      change extendSeq (chain (m + d)).1 (m + d + 1) _ k = (chain m).1 k
      rw [extendSeq_of_le _ _ _ (by omega), ih k hk]
  let F : ℕ → H →ₗ[R] G := fun k ↦ (chain k).1 k
  have hF_agree : ∀ (n k : ℕ), k ≤ n → (chain n).1 k = F k := fun n k hkn ↦ by
    have h := hagree k (n - k) k (Nat.le_succ k)
    rwa [show k + (n - k) = n by omega] at h
  refine ⟨F, (isFormalDeformation_iff_forall_orderN act T F).mpr fun n ↦ ?_, ?_⟩
  · have hmono := isOrderNDeformation_mono (chain n).2 (Nat.le_succ n)
    exact (isOrderNDeformation_congr fun k hk ↦ hF_agree n k hk).mp hmono
  · change (chain (0 + 1)).1 1 = 𝔗₁
    rw [hagree 0 1 1 (le_refl 1)]; rfl

end FormalSeriesMaps

section FourDimWitness

open LieYamaguti (FourDimNonLie)
open LieYamaguti.FourDimNonLie (e₂)

/-- Nontrivial formal deformation sequence on `FourDimNonLie ℚ`: `0 ↦ fourDimProjectionRBO ℚ`,
`1 ↦ (x ↦ ⟨x.c₂, 0, 0, 0⟩)`, and `n + 2 ↦ 0`. -/
noncomputable def fourDimFormalDefSeq : ℕ → FourDimNonLie ℚ →ₗ[ℚ] FourDimNonLie ℚ
  | 0 => fourDimProjectionRBO ℚ
  | 1 =>
    { toFun := fun x ↦ ⟨x.c₂, 0, 0, 0⟩
      map_add' := fun _ _ ↦ by ext <;> simp
      map_smul' := fun _ _ ↦ by ext <;> simp }
  | _ + 2 => 0

@[simp] theorem fourDimFormalDefSeq_zero :
    fourDimFormalDefSeq 0 = fourDimProjectionRBO ℚ := by rfl
@[simp] theorem fourDimFormalDefSeq_one_apply (x : FourDimNonLie ℚ) :
    fourDimFormalDefSeq 1 x = ⟨x.c₂, 0, 0, 0⟩ := by rfl
@[simp] theorem fourDimFormalDefSeq_succ_succ (n : ℕ) :
    fourDimFormalDefSeq (n + 2) = 0 := by rfl

/-- Non-vacuity witness: `fourDimFormalDefSeq` is a nontrivial formal deformation of
`fourDimProjectionRBO ℚ` (`F 1 ≠ 0`) whose obstruction classes vanish in every order `n`. -/
theorem fourDimFormalDef_witness :
    let hT := fourDimProjectionRBO_isRelativeRotaBaxterOp ℚ
    ∃ hdef : IsFormalDeformation (fourDimSelfAction ℚ) (fourDimProjectionRBO ℚ)
        fourDimFormalDefSeq,
      fourDimFormalDefSeq 1 ≠ 0 ∧
        ∀ n : ℕ, obstructionClass hT (hdef.isOrderNDeformation n) = 0 := by
  intro hT
  have hc₂ : ∀ (k : ℕ) (x : FourDimNonLie ℚ), (fourDimFormalDefSeq k x).c₂ = 0 := by
    intro k x; rcases k with _ | _ | k <;> simp
  have hker : ∀ (k : ℕ) (a : ℚ), fourDimFormalDefSeq k ⟨0, 0, 0, a⟩ = 0 := by
    intro k a; rcases k with _ | _ | k <;> (ext <;> simp)
  have hdef : IsFormalDeformation (fourDimSelfAction ℚ) (fourDimProjectionRBO ℚ)
      fourDimFormalDefSeq := by
    rw [isFormalDeformation_iff_antidiagonal]
    refine ⟨rfl, fun s u v ↦ ?_, fun s u v w ↦ ?_⟩
    · have hrhs : fourDimFormalDefSeq s ((FourDimNonLie.algebra ℚ).bracket u v) = 0 := by
        have hbr : (FourDimNonLie.algebra ℚ).bracket u v =
            ⟨0, 0, 0, 2 * (u.c₁ * v.c₂ - u.c₂ * v.c₁)⟩ := by ext <;> simp
        rw [hbr, hker]
      rw [hrhs]
      refine Finset.sum_eq_zero fun ij _ ↦ ?_
      have hb : (FourDimNonLie.algebra ℚ).bracket (fourDimFormalDefSeq ij.1 u)
          (fourDimFormalDefSeq ij.2 v) = 0 := by
        ext <;> simp [hc₂]
      have ha : (fourDimSelfAction ℚ).rho (fourDimFormalDefSeq ij.2 u) v -
          (fourDimSelfAction ℚ).rho (fourDimFormalDefSeq ij.2 v) u =
          ⟨0, 0, 0, 2 * ((fourDimFormalDefSeq ij.2 u).c₁ * v.c₂ -
            (fourDimFormalDefSeq ij.2 v).c₁ * u.c₂)⟩ := by
        ext <;> simp [hc₂]; ring
      rw [hb, ha, hker, sub_zero]
    · have hrhs : fourDimFormalDefSeq s ((FourDimNonLie.algebra ℚ).triple u v w) = 0 := by
        have htr : (FourDimNonLie.algebra ℚ).triple u v w =
            ⟨0, 0, 0, (u.c₁ * v.c₂ - u.c₂ * v.c₁) * w.c₁⟩ := by
          ext <;> simp
        rw [htr, hker]
      rw [hrhs]
      refine Finset.sum_eq_zero fun pq _ ↦ Finset.sum_eq_zero fun ij _ ↦ ?_
      have ht : (FourDimNonLie.algebra ℚ).triple (fourDimFormalDefSeq ij.1 u)
          (fourDimFormalDefSeq ij.2 v) (fourDimFormalDefSeq pq.2 w) = 0 := by
        ext <;> simp [hc₂]
      have harg : (fourDimSelfAction ℚ).derivOp (fourDimFormalDefSeq ij.2 u)
            (fourDimFormalDefSeq pq.2 v) w +
          (fourDimSelfAction ℚ).theta (fourDimFormalDefSeq ij.2 v)
            (fourDimFormalDefSeq pq.2 w) u -
          (fourDimSelfAction ℚ).theta (fourDimFormalDefSeq ij.2 u)
            (fourDimFormalDefSeq pq.2 w) v =
          ⟨0, 0, 0, ((fourDimSelfAction ℚ).derivOp (fourDimFormalDefSeq ij.2 u)
              (fourDimFormalDefSeq pq.2 v) w +
            (fourDimSelfAction ℚ).theta (fourDimFormalDefSeq ij.2 v)
              (fourDimFormalDefSeq pq.2 w) u -
            (fourDimSelfAction ℚ).theta (fourDimFormalDefSeq ij.2 u)
              (fourDimFormalDefSeq pq.2 w) v).c₄⟩ := by
        ext <;> simp
      rw [ht, zero_sub, harg, hker, neg_zero]
  refine ⟨hdef, fun h ↦ ?_, fun n ↦ ?_⟩
  · have he₂ := congrArg (fun x : FourDimNonLie ℚ ↦ x.c₁) (LinearMap.congr_fun h e₂)
    simp at he₂
  · rw [← isExtendableOrderNDeformation_iff_obstructionClass_eq_zero]
    exact (isExtendableOrderNDeformation_iff_exists_seq _ _ _ _).mpr
      ⟨fourDimFormalDefSeq, fun _ _ ↦ rfl, hdef.isOrderNDeformation (n + 1)⟩

end FourDimWitness

end FormalDeformations

end Papers.arxiv_2304_06324
