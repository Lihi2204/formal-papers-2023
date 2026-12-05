module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
Dmitry Krachun and Fedor Petrov,
"Tight lower bound on |A+\lambda A| for algebraic integer \lambda",
arXiv:2311.09399 (v1), https://arxiv.org/abs/2311.09399.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2311_09399/README.md.
-/

public import PaperLib.Combinatorics.Additive.SumOfDilates.Conjectures
public import Mathlib.Algebra.GCDMonoid.IntegrallyClosed
public import Mathlib.Algebra.GCDMonoid.Nat
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Algebra.Group.Pointwise.Finset.Scalar
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Data.Finset.Pi
public import Mathlib.Data.Int.Interval
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed
public import Mathlib.LinearAlgebra.Charpoly.Basic
public import Mathlib.LinearAlgebra.Span.Defs

import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Minpoly
import Mathlib.Tactic.Positivity

/-!
# Linear and Structural Reductions for Sums of Dilates

Formalization of the linear, algebraic-integer, and structural cube reductions from
Krachun and Petrov (`arXiv:2311.09399v1`).

## Main declarations

* `sumDilate_vadd`, `card_sumDilate_vadd`, `exists_linearMap_ne_zero_of_forall_ne_zero`,
  `intEndToRat`, `real_to_rat_sumDilate_reduction`, `rat_to_int_sumDilate_reduction`,
  `real_to_int_sumDilate_reduction`, `adjoinIntBasis`, `intMulLinearMap`,
  `charpoly_intMulLinearMap`, `powerBasisEval`, `powerBasisEval_injective`,
  `powerBasisEval_intMulLinearMap`, `evalImage`, `complex_to_adjoinRat_sumDilate_reduction`,
  `adjoinRat_to_intBasis_sumDilate_reduction`, `complex_to_intBasis_sumDilate_reduction`,
  `intBasis_to_complex_sumDilate`, `coeffDenomBound`, `coeffNumBound`, `one_le_coeffDenomBound`,
  `exists_int_linear_combination_bounded`, `latticeCube`, `subcubeCell`, `cellFilter`,
  `subcubeCell_pairwiseDisjoint`, `structural_dense_cube_large`, `structural_dense_cube`

## Source correspondence

`arXiv:2311.09399v1`: Section 2 (ll. 233–238), Lemma 3.4 (ll. 481–493), Lemma 3.6 (ll. 547–558),
and Lemma 4.2 (ll. 808–833).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2311_09399

open scoped Pointwise IntermediateField Matrix

/-! ### 1. Discrete sum-of-dilates translation invariance -/

section SumDilate

/-- Translation equivariance of `Finset.sumDilate f` for additive `f`. -/
theorem sumDilate_vadd {E : Type*} [AddCommMonoid E] [DecidableEq E]
    {f : E → E} (hf : ∀ x y, f (x + y) = f x + f y) (x : E) (A : Finset E) :
    Finset.sumDilate f (x +ᵥ A) = (x + f x) +ᵥ Finset.sumDilate f A := by
  ext z; simp only [Finset.mem_sumDilate, Finset.mem_vadd_finset, vadd_eq_add]; constructor
  · rintro ⟨_, ⟨a, ha, rfl⟩, _, ⟨b, hb, rfl⟩, rfl⟩
    exact ⟨a + f b, ⟨a, ha, b, hb, rfl⟩, by rw [hf]; abel⟩
  · rintro ⟨_, ⟨a, ha, b, hb, rfl⟩, rfl⟩
    exact ⟨x + a, ⟨a, ha, rfl⟩, x + b, ⟨b, hb, rfl⟩, by rw [hf]; abel⟩

/-- Translation invariance of `(Finset.sumDilate f A).card` for additive `f`. -/
theorem card_sumDilate_vadd {E : Type*} [AddCommMonoid E] [IsLeftCancelAdd E] [DecidableEq E]
    {f : E → E} (hf : ∀ x y, f (x + y) = f x + f y) (x : E) (A : Finset E) :
    (Finset.sumDilate f (x +ᵥ A)).card = (Finset.sumDilate f A).card := by
  rw [sumDilate_vadd hf]
  exact Finset.card_image_of_injective _ (add_right_injective (x + f x))

end SumDilate

/-! ### 2. Linear functional avoidance and real/rational/integer set reduction -/

section LinearReduction

/-- Over an infinite field `K`, any finite set of nonzero vectors is avoided by some functional. -/
theorem exists_linearMap_ne_zero_of_forall_ne_zero
    {K V : Type*} [Field K] [Infinite K] [AddCommGroup V] [Module K V]
    (S : Finset V) (hS : ∀ v ∈ S, v ≠ 0) : ∃ π : V →ₗ[K] K, ∀ v ∈ S, π v ≠ 0 := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨0, by simp⟩
  | @insert a s _ ih =>
    obtain ⟨π₀, hπ₀⟩ := ih fun v hv ↦ hS v (Finset.mem_insert_of_mem hv)
    obtain ⟨ψ, hψa, _⟩ := Submodule.exists_le_ker_of_notMem (p := (⊥ : Submodule K V))
      (by simpa using hS a (Finset.mem_insert_self a s))
    obtain ⟨c, hc⟩ := Infinite.exists_notMem_finset ((insert a s).image fun v ↦ -(π₀ v) / ψ v)
    refine ⟨π₀ + c • ψ, fun v hv hzero ↦ ?_⟩
    simp only [LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul] at hzero
    by_cases hψv : ψ v = 0
    · rw [hψv, mul_zero, add_zero] at hzero
      exact hπ₀ v ((Finset.mem_insert.mp hv).resolve_left fun h ↦ hψa (h ▸ hψv)) hzero
    · exact hc (Finset.mem_image.mpr
        ⟨v, hv, (eq_div_of_mul_eq hψv (by linear_combination hzero)).symm⟩)

/-- Rational extension of an integer endomorphism `T` of `Fin d → ℤ`. -/
def intEndToRat {d : ℕ} (T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) :
    (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ) where
  toFun v i := ∑ j : Fin d, v j * (T (Pi.single j 1) i : ℚ)
  map_add' _ _ := by ext i; simp [add_mul, Finset.sum_add_distrib]
  map_smul' _ _ := by ext i; simp [mul_assoc, Finset.mul_sum]
@[simp] theorem intEndToRat_apply_int {d : ℕ} (T : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ))
    (x : Fin d → ℤ) : intEndToRat T (fun i ↦ (x i : ℚ)) = fun i ↦ (T x i : ℚ) := by
  ext i
  have hTx : T x = ∑ j : Fin d, x j • T (Pi.single j (1 : ℤ)) := by
    conv_lhs => rw [show x = ∑ j : Fin d, x j • Pi.single j (1 : ℤ) from funext fun k ↦ by
      simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ T.map_smul (x j) (Pi.single j (1 : ℤ))
  simp [intEndToRat, hTx, Finset.sum_apply]
private lemma mul_den_dvd_intCast {D : ℕ} (q : ℚ) (hq : q.den ∣ D) :
    (((D : ℚ) * q).num : ℚ) = (D : ℚ) * q := by
  obtain ⟨k, hk⟩ := hq
  rw [show (D : ℚ) * q = ((k : ℤ) * q.num : ℤ) from by
    calc (D : ℚ) * q = (k : ℚ) * ((q.den : ℚ) * q) := by rw [hk]; push_cast; ring
      _ = ((k : ℤ) * q.num : ℤ) := by
        rw [mul_comm (q.den : ℚ), Rat.mul_den_eq_num]; push_cast; rfl, Rat.num_intCast]
private lemma linearMap_commute_coordwise {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (T_ℚ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hTℚ : ∀ x : Fin d → ℤ, T_ℚ (fun i ↦ (x i : ℚ)) = fun i ↦ (T_ℤ x i : ℚ))
    (hTℝ : ∀ x : Fin d → ℤ, T_ℝ (fun i ↦ (x i : ℝ)) = fun i ↦ (T_ℤ x i : ℝ))
    (π : ℝ →ₗ[ℚ] ℚ) (v : Fin d → ℝ) : (fun i ↦ π (T_ℝ v i)) = T_ℚ (fun i ↦ π (v i)) := by
  have hTℝ_v : T_ℝ v = ∑ j : Fin d, v j • (fun i ↦ (T_ℤ (Pi.single j (1 : ℤ)) i : ℝ)) := by
    conv_lhs => rw [show v = ∑ j : Fin d, v j • (fun i ↦ (((Pi.single j (1 : ℤ) : Fin d → ℤ) i :
      ℤ) : ℝ)) from funext fun k ↦ by simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, hTℝ]
  have hTℚ_v : T_ℚ (fun i ↦ π (v i)) =
      ∑ j : Fin d, π (v j) • (fun i ↦ (T_ℤ (Pi.single j (1 : ℤ)) i : ℚ)) := by
    conv_lhs => rw [show (fun i ↦ π (v i)) = ∑ j : Fin d, π (v j) • (fun i ↦
      (((Pi.single j (1 : ℤ) : Fin d → ℤ) i : ℤ) : ℚ)) from funext fun k ↦ by
      simp [Finset.sum_apply, Pi.single_apply], map_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [LinearMap.map_smul, hTℚ]
  ext i; rw [hTℝ_v, hTℚ_v]; simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [show v j * (T_ℤ (Pi.single j (1 : ℤ)) i : ℝ) = (T_ℤ (Pi.single j (1 : ℤ)) i : ℤ) • v j from
    by rw [zsmul_eq_mul, mul_comm], map_zsmul, zsmul_eq_mul, mul_comm]

/-- Reduction of real finite sets in `ℝ^d` to rational finite sets in `ℚ^d`. -/
theorem real_to_rat_sumDilate_reduction {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (T_ℚ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hTℚ : ∀ x : Fin d → ℤ, T_ℚ (fun i ↦ (x i : ℚ)) = fun i ↦ (T_ℤ x i : ℚ))
    (hTℝ : ∀ x : Fin d → ℤ, T_ℝ (fun i ↦ (x i : ℝ)) = fun i ↦ (T_ℤ x i : ℝ))
    (A : Finset (Fin d → ℝ)) : ∃ A_ℚ : Finset (Fin d → ℚ),
      A_ℚ.card = A.card ∧ (Finset.sumDilate T_ℚ A_ℚ).card ≤ (Finset.sumDilate T_ℝ A).card := by
  classical
  let diffs : Finset ℝ := ((A ×ˢ A).biUnion fun p ↦
    (Finset.univ : Finset (Fin d)).image fun i ↦ p.1 i - p.2 i).filter (· ≠ 0)
  obtain ⟨π, hπ⟩ := exists_linearMap_ne_zero_of_forall_ne_zero (K := ℚ) (V := ℝ) diffs
    fun r hr ↦ (Finset.mem_filter.mp hr).2
  let proj : (Fin d → ℝ) → (Fin d → ℚ) := fun v i ↦ π (v i)
  have hinj : Set.InjOn proj (A : Set (Fin d → ℝ)) := fun a ha b hb hab ↦ by
    by_contra hne; obtain ⟨i, hi⟩ : ∃ i : Fin d, a i - b i ≠ 0 := by
      by_contra hall; push Not at hall; exact hne (funext fun i ↦ sub_eq_zero.mp (hall i))
    exact hπ (a i - b i) (Finset.mem_filter.mpr ⟨Finset.mem_biUnion.mpr ⟨⟨a, b⟩,
      Finset.mem_product.mpr ⟨ha, hb⟩, Finset.mem_image.mpr ⟨i, Finset.mem_univ i, rfl⟩⟩, hi⟩)
      (by rw [map_sub]; exact sub_eq_zero.mpr (congrFun hab i))
  have hsub : Finset.sumDilate T_ℚ (A.image proj) ⊆ (Finset.sumDilate T_ℝ A).image proj :=
    fun z hz ↦ by
    obtain ⟨_, hu, _, hv, rfl⟩ := (Finset.mem_sumDilate T_ℚ (A.image proj) z).mp hz
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr ⟨a +
      T_ℝ b, (Finset.mem_sumDilate T_ℝ A _).mpr ⟨a, ha, b, hb, rfl⟩, funext fun i ↦ by
      simp [proj, congrFun (linearMap_commute_coordwise T_ℤ T_ℚ T_ℝ hTℚ hTℝ π b) i]⟩
  exact ⟨A.image proj, Finset.card_image_of_injOn hinj,
    (Finset.card_le_card hsub).trans Finset.card_image_le⟩

/-- Clearing denominators reduces a finite subset of `ℚ^d` to `ℤ^d`. -/
theorem rat_to_int_sumDilate_reduction {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (T_ℚ : (Fin d → ℚ) →ₗ[ℚ] (Fin d → ℚ))
    (hTℚ : ∀ x : Fin d → ℤ, T_ℚ (fun i ↦ (x i : ℚ)) = fun i ↦ (T_ℤ x i : ℚ))
    (A_ℚ : Finset (Fin d → ℚ)) : ∃ A_ℤ : Finset (Fin d → ℤ),
      A_ℤ.card = A_ℚ.card ∧ (Finset.sumDilate T_ℤ A_ℤ).card = (Finset.sumDilate T_ℚ A_ℚ).card := by
  classical
  let D : ℕ := (A_ℚ ×ˢ (Finset.univ : Finset (Fin d))).prod fun p ↦ (p.1 p.2).den
  have hD_ne : (D : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_pos fun p _ ↦ (p.1 p.2).pos).ne'
  let clear : (Fin d → ℚ) → (Fin d → ℤ) := fun u i ↦ ((D : ℚ) * u i).num
  let lift : (Fin d → ℤ) → (Fin d → ℚ) := fun x i ↦ (x i : ℚ)
  have hclear_eq : ∀ u ∈ A_ℚ, lift (clear u) = (D : ℚ) • u := fun u hu ↦ funext fun i ↦
    mul_den_dvd_intCast (u i) (Finset.dvd_prod_of_mem
      (f := fun p : (Fin d → ℚ) × Fin d ↦ (p.1 p.2).den) (s := A_ℚ ×ˢ Finset.univ)
      (a := (u, i)) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩))
  have hclear_inj : Set.InjOn clear (A_ℚ : Set (Fin d → ℚ)) := fun u hu v hv huv ↦
    smul_right_injective (Fin d → ℚ) hD_ne (by dsimp; rw [← hclear_eq u hu, ← hclear_eq v hv, huv])
  have hlift_inj : Function.Injective lift := fun _ _ h ↦
    funext fun i ↦ Int.cast_injective (congrFun h i)
  have hstep : ∀ u ∈ A_ℚ, ∀ v ∈ A_ℚ, lift (clear u + T_ℤ (clear v)) = (D : ℚ) • (u + T_ℚ v) :=
    fun u hu v hv ↦ by
      have hadd : lift (clear u + T_ℤ (clear v)) = lift (clear u) + lift (T_ℤ (clear v)) := by
        ext i; simp [lift]
      have hTv : lift (T_ℤ (clear v)) = T_ℚ (lift (clear v)) := (hTℚ (clear v)).symm
      rw [hadd, hTv, hclear_eq u hu, hclear_eq v hv, T_ℚ.map_smul, smul_add]
  have himage_eq : (Finset.sumDilate T_ℤ (A_ℚ.image clear)).image lift =
      (Finset.sumDilate T_ℚ A_ℚ).image (fun w ↦ (D : ℚ) • w) := by
    ext z; simp only [Finset.mem_image, Finset.mem_sumDilate]; constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u + T_ℚ v, ⟨u, hu, v, hv, rfl⟩, (hstep u hu v hv).symm⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨clear u + T_ℤ (clear v), ⟨clear u, ⟨u, hu, rfl⟩, clear v, ⟨v, hv, rfl⟩, rfl⟩,
        hstep u hu v hv⟩
  refine ⟨A_ℚ.image clear, Finset.card_image_of_injOn hclear_inj, ?_⟩
  rw [← Finset.card_image_of_injOn hlift_inj.injOn, himage_eq,
    Finset.card_image_of_injOn (smul_right_injective (Fin d → ℚ) hD_ne).injOn]

/-- Reduction of real finite sets in `ℝ^d` directly to integer finite sets in `ℤ^d`. -/
theorem real_to_int_sumDilate_reduction {d : ℕ}
    (T_ℤ : (Fin d → ℤ) →ₗ[ℤ] (Fin d → ℤ)) (T_ℝ : (Fin d → ℝ) →ₗ[ℝ] (Fin d → ℝ))
    (hTℝ : ∀ x : Fin d → ℤ, T_ℝ (fun i ↦ (x i : ℝ)) = fun i ↦ (T_ℤ x i : ℝ))
    (A : Finset (Fin d → ℝ)) : ∃ A_ℤ : Finset (Fin d → ℤ),
      A_ℤ.card = A.card ∧ (Finset.sumDilate T_ℤ A_ℤ).card ≤ (Finset.sumDilate T_ℝ A).card := by
  obtain ⟨A_ℚ, hQ, hle⟩ := real_to_rat_sumDilate_reduction T_ℤ (intEndToRat T_ℤ) T_ℝ
    (intEndToRat_apply_int T_ℤ) hTℝ A
  obtain ⟨A_ℤ, hZ, heq⟩ := rat_to_int_sumDilate_reduction T_ℤ (intEndToRat T_ℤ)
    (intEndToRat_apply_int T_ℤ) A_ℚ
  exact ⟨A_ℤ, hZ.trans hQ, heq.symm ▸ hle⟩

end LinearReduction

/-! ### 3. Complex-to-`ℚ[λ]`-to-`ℤ[λ]` algebraic-integer reduction -/

section AlgebraicIntegerReduction

/-- Integer power basis `1, μ, ..., μ^{d - 1}` of `ℤ[μ]` for integral `μ : ℂ`. -/
noncomputable def adjoinIntBasis (μ : ℂ) (hμ : IsIntegral ℤ μ) :
    Module.Basis (Fin (minpoly ℤ μ).natDegree) ℤ (Algebra.adjoin ℤ ({μ} : Set ℂ)) :=
  (Algebra.adjoin.powerBasis' hμ).basis.reindex (finCongr (Algebra.adjoin.powerBasis'_dim hμ))
/-- Multiplication by `μ` on `ℤ^d` in the power basis `1, μ, ..., μ^{d-1}` of `ℤ[μ]`. -/
noncomputable def intMulLinearMap (μ : ℂ) (hμ : IsIntegral ℤ μ) :
    (Fin (minpoly ℤ μ).natDegree → ℤ) →ₗ[ℤ] (Fin (minpoly ℤ μ).natDegree → ℤ) :=
  Matrix.toLin' (Algebra.leftMulMatrix (adjoinIntBasis μ hμ) (Algebra.adjoin.powerBasis' hμ).gen)
private lemma leftMulMatrix_reindex {ι ι' R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']
    (b : Module.Basis ι R S) (e : ι ≃ ι') (g : S) :
    Algebra.leftMulMatrix (b.reindex e) g = (Algebra.leftMulMatrix b g).reindex e e := by
  ext i j; rw [Algebra.leftMulMatrix_eq_repr_mul, Matrix.reindex_apply, Matrix.submatrix_apply,
    Algebra.leftMulMatrix_eq_repr_mul, Module.Basis.repr_reindex_apply, Module.Basis.reindex_apply]
/-- The characteristic polynomial of `intMulLinearMap μ hμ` equals `minpoly ℤ μ`. -/
theorem charpoly_intMulLinearMap (μ : ℂ) (hμ : IsIntegral ℤ μ) :
    (intMulLinearMap μ hμ).charpoly = minpoly ℤ μ := by
  rw [intMulLinearMap, Matrix.charpoly_toLin', adjoinIntBasis, leftMulMatrix_reindex,
    Matrix.charpoly_reindex, charpoly_leftMulMatrix,
    ← minpoly.algHom_eq (Algebra.adjoin ℤ ({μ} : Set ℂ)).val Subtype.val_injective]; simp
/-- Evaluation of integer power-basis coordinates `x : Fin d → ℤ` at `μ : ℂ`. -/
def powerBasisEval (μ : ℂ) {d : ℕ} (x : Fin d → ℤ) : ℂ := ∑ i : Fin d, (x i : ℂ) * μ ^ (i : ℕ)
theorem powerBasisEval_def (μ : ℂ) {d : ℕ} (x : Fin d → ℤ) :
    powerBasisEval μ x = ∑ i : Fin d, (x i : ℂ) * μ ^ (i : ℕ) := by rfl
@[simp] theorem powerBasisEval_add (μ : ℂ) {d : ℕ} (x y : Fin d → ℤ) :
    powerBasisEval μ (x + y) = powerBasisEval μ x + powerBasisEval μ y := by
  simp [powerBasisEval, add_mul, Finset.sum_add_distrib]
private lemma powerBasisEval_eq_coe_equivFun (μ : ℂ) (hμ : IsIntegral ℤ μ)
    (x : Fin (minpoly ℤ μ).natDegree → ℤ) :
    powerBasisEval μ x = (((adjoinIntBasis μ hμ).equivFun.symm x : _) : ℂ) := by
  let pb := Algebra.adjoin.powerBasis' hμ; rw [Module.Basis.equivFun_symm_apply]; push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : ((adjoinIntBasis μ hμ i : Algebra.adjoin ℤ ({μ} : Set ℂ)) : ℂ) = μ ^ (i : ℕ) := by
    rw [adjoinIntBasis, Module.Basis.reindex_apply, pb.basis_eq_pow]
    simp only [pb, Subalgebra.coe_pow, Algebra.adjoin.powerBasis'_gen]; rfl
  simp [zsmul_eq_mul, hpow]
/-- Injectivity of `powerBasisEval μ` on `Fin (minpoly ℤ μ).natDegree → ℤ` for integral `μ`. -/
theorem powerBasisEval_injective (μ : ℂ) (hμ : IsIntegral ℤ μ) :
    Function.Injective (powerBasisEval μ : (Fin (minpoly ℤ μ).natDegree → ℤ) → ℂ) := by
  intro x y hxy
  rw [powerBasisEval_eq_coe_equivFun μ hμ x, powerBasisEval_eq_coe_equivFun μ hμ y] at hxy
  exact (adjoinIntBasis μ hμ).equivFun.symm.injective (Subtype.ext hxy)
@[simp] theorem powerBasisEval_intMulLinearMap (μ : ℂ) (hμ : IsIntegral ℤ μ)
    (x : Fin (minpoly ℤ μ).natDegree → ℤ) :
    powerBasisEval μ (intMulLinearMap μ hμ x) = μ * powerBasisEval μ x := by
  let pb := Algebra.adjoin.powerBasis' hμ; let b := adjoinIntBasis μ hμ; let v := b.equivFun.symm x
  have hequiv : b.equivFun.symm (intMulLinearMap μ hμ x) = pb.gen * v := by
    rw [show intMulLinearMap μ hμ x = ⇑(b.repr (pb.gen * v)) from by
      rw [intMulLinearMap, Matrix.toLin'_apply]
      conv_lhs => rw [show x = ⇑(b.repr v) from by
        dsimp [v]; rw [← b.equivFun_apply, b.equivFun.apply_symm_apply]]
      rw [Algebra.leftMulMatrix_mulVec_repr]]; exact b.equivFun.symm_apply_apply _
  rw [powerBasisEval_eq_coe_equivFun μ hμ _, powerBasisEval_eq_coe_equivFun μ hμ x]
  change ((b.equivFun.symm (intMulLinearMap μ hμ x) : Algebra.adjoin ℤ ({μ} : Set ℂ)) : ℂ) =
    μ * ((v : Algebra.adjoin ℤ ({μ} : Set ℂ)) : ℂ)
  rw [hequiv, Subalgebra.coe_mul, show (pb.gen : ℂ) = μ from by simp [pb]]
/-- Image in `ℂ` of a finite integer coordinate set `B` under `powerBasisEval μ`. -/
noncomputable def evalImage (μ : ℂ) {d : ℕ} (B : Finset (Fin d → ℤ)) : Finset ℂ :=
  @Finset.image _ _ (Classical.decEq ℂ) (powerBasisEval μ) B
@[simp, grind =] theorem mem_evalImage {μ : ℂ} {d : ℕ} {B : Finset (Fin d → ℤ)} {z : ℂ} :
    z ∈ evalImage μ B ↔ ∃ x ∈ B, powerBasisEval μ x = z := by
  classical
  rw [evalImage, @Finset.mem_image]

/-- Reduction from finite subsets of `ℂ` to finite subsets of `ℚ⟮μ⟯`. -/
theorem complex_to_adjoinRat_sumDilate_reduction (μ : ℂ) (A : Finset ℂ) :
    ∃ A_ℚ : Finset ℚ⟮μ⟯, A_ℚ.card = A.card ∧
      (Finset.sumDilate (IntermediateField.AdjoinSimple.gen ℚ μ * ·) A_ℚ).card ≤
        (Finset.sumDilate (μ * ·) A).card := by
  classical
  let diffs : Finset ℂ := ((A ×ˢ A).image fun p ↦ p.1 - p.2).filter (· ≠ 0)
  have : Infinite ℚ⟮μ⟯ := Infinite.of_injective (algebraMap ℚ ℚ⟮μ⟯) (algebraMap ℚ ℚ⟮μ⟯).injective
  obtain ⟨π, hπ⟩ := exists_linearMap_ne_zero_of_forall_ne_zero (K := ℚ⟮μ⟯) (V := ℂ) diffs
    fun z hz ↦ (Finset.mem_filter.mp hz).2
  have hinj : Set.InjOn π (A : Set ℂ) := fun a ha b hb hab ↦ by
    by_contra hne
    exact hπ (a - b) (Finset.mem_filter.mpr ⟨Finset.mem_image.mpr
      ⟨⟨a, b⟩, Finset.mem_product.mpr ⟨ha, hb⟩, rfl⟩, sub_ne_zero.mpr hne⟩)
      (by rw [map_sub, sub_eq_zero]; exact hab)
  let g : ℚ⟮μ⟯ := IntermediateField.AdjoinSimple.gen ℚ μ
  have hmul : ∀ z : ℂ, π (μ * z) = g * π z := fun z ↦ by
    rw [← show g • z = μ * z from by change (g : ℂ) * z = μ * z; simp [g], π.map_smul, smul_eq_mul]
  have hsub : Finset.sumDilate (g * ·) (A.image π) ⊆ (Finset.sumDilate (μ * ·) A).image π :=
    fun w hw ↦ by
    obtain ⟨_, hu, _, hv, rfl⟩ := (Finset.mem_sumDilate (g * ·) (A.image π) w).mp hw
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.mp hu; obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hv
    exact Finset.mem_image.mpr
      ⟨a + μ * b, (Finset.mem_sumDilate (μ * ·) A _).mpr ⟨a, ha, b, hb, rfl⟩, by
      rw [map_add, hmul b]⟩
  exact ⟨A.image π, Finset.card_image_of_injOn hinj, (Finset.card_le_card hsub).trans
    Finset.card_image_le⟩
private lemma exists_rat_coords_adjoinSimple (μ : ℂ) (hμ : IsIntegral ℤ μ) :
    ∃ coords : ℚ⟮μ⟯ → (Fin (minpoly ℤ μ).natDegree → ℚ), ∀ u : ℚ⟮μ⟯, (u : ℂ) =
      ∑ i : Fin (minpoly ℤ μ).natDegree, (coords u i : ℂ) * μ ^ (i : ℕ) := by
  let pbℚ := IntermediateField.adjoin.powerBasis (IsIntegral.tower_top (A := ℚ) hμ)
  have hdeg : pbℚ.dim = (minpoly ℤ μ).natDegree := by
    change (minpoly ℚ μ).natDegree = (minpoly ℤ μ).natDegree
    rw [minpoly.isIntegrallyClosed_eq_field_fractions' ℚ hμ,
      Polynomial.natDegree_map_eq_of_injective (IsFractionRing.injective ℤ ℚ)]
  let e : Fin (minpoly ℤ μ).natDegree ≃ Fin pbℚ.dim := finCongr hdeg.symm
  refine ⟨fun u i ↦ pbℚ.basis.repr u (e i), fun u ↦ ?_⟩
  conv_lhs => rw [(pbℚ.basis.sum_repr u).symm.trans (Equiv.sum_comp e _).symm]
  push_cast; refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hpow : ((pbℚ.basis (e i) : ℚ⟮μ⟯) : ℂ) = μ ^ (i : ℕ) := by
    rw [pbℚ.basis_eq_pow]
    simp only [IntermediateField.coe_pow, pbℚ, IntermediateField.adjoin.powerBasis_gen]; rfl
  change ((pbℚ.basis.repr u (e i) • pbℚ.basis (e i) : ℚ⟮μ⟯) : ℂ) = _
  rw [Algebra.smul_def]; push_cast; rw [hpow]; rfl

/-- Clearing power-basis denominators reduces finite subsets of `ℚ⟮μ⟯` to `Fin d → ℤ`. -/
theorem adjoinRat_to_intBasis_sumDilate_reduction (μ : ℂ) (hμ : IsIntegral ℤ μ)
    (A_ℚ : Finset ℚ⟮μ⟯) : ∃ B : Finset (Fin (minpoly ℤ μ).natDegree → ℤ), B.card = A_ℚ.card ∧
      (Finset.sumDilate (intMulLinearMap μ hμ) B).card =
        (Finset.sumDilate (IntermediateField.AdjoinSimple.gen ℚ μ * ·) A_ℚ).card := by
  classical
  obtain ⟨coords, hcoords_eq⟩ := exists_rat_coords_adjoinSimple μ hμ
  let D : ℕ := (A_ℚ ×ˢ (Finset.univ : Finset (Fin (minpoly ℤ μ).natDegree))).prod fun p ↦
    (coords p.1 p.2).den
  have hD_ne : (D : ℂ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Finset.prod_pos fun p _ ↦ (coords p.1 p.2).pos).ne'
  let toInt : ℚ⟮μ⟯ → (Fin (minpoly ℤ μ).natDegree → ℤ) := fun u i ↦ ((D : ℚ) * coords u i).num
  have htoInt_eval : ∀ u ∈ A_ℚ, powerBasisEval μ (toInt u) = (D : ℂ) * (u : ℂ) := fun u hu ↦ by
    rw [hcoords_eq u, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    have hdvd : (coords u i).den ∣ D := Finset.dvd_prod_of_mem
      (f := fun p : ℚ⟮μ⟯ × Fin (minpoly ℤ μ).natDegree ↦ (coords p.1 p.2).den)
      (s := A_ℚ ×ˢ Finset.univ) (a := (u, i)) (Finset.mem_product.mpr ⟨hu, Finset.mem_univ i⟩)
    rw [show ((toInt u i : ℤ) : ℂ) = (D : ℂ) * (coords u i : ℂ) from by
      exact_mod_cast mul_den_dvd_intCast (coords u i) hdvd, mul_assoc]
  have htoInt_inj : Set.InjOn toInt (A_ℚ : Set ℚ⟮μ⟯) := fun u hu v hv huv ↦ Subtype.ext <|
    mul_left_cancel₀ hD_ne (by rw [← htoInt_eval u hu, ← htoInt_eval v hv, huv])
  let g : ℚ⟮μ⟯ := IntermediateField.AdjoinSimple.gen ℚ μ
  have hscale_inj : Function.Injective (fun w : ℚ⟮μ⟯ ↦ (D : ℂ) * (w : ℂ)) :=
    fun _ _ hw ↦ Subtype.ext (mul_left_cancel₀ hD_ne hw)
  have hstep : ∀ u ∈ A_ℚ, ∀ v ∈ A_ℚ, powerBasisEval μ (toInt u + intMulLinearMap μ hμ (toInt v)) =
      (D : ℂ) * ((u + g * v : ℚ⟮μ⟯) : ℂ) := fun u hu v hv ↦ by
    rw [powerBasisEval_add, powerBasisEval_intMulLinearMap, htoInt_eval u hu, htoInt_eval v hv]
    simp only [g, IntermediateField.coe_add, IntermediateField.coe_mul,
      IntermediateField.AdjoinSimple.coe_gen]; ring
  have himage_eq : evalImage μ (Finset.sumDilate (intMulLinearMap μ hμ) (A_ℚ.image toInt)) =
      (Finset.sumDilate (g * ·) A_ℚ).image (fun w : ℚ⟮μ⟯ ↦ (D : ℂ) * (w : ℂ)) := by
    ext z; simp only [mem_evalImage, Finset.mem_image, Finset.mem_sumDilate]; constructor
    · rintro ⟨_, ⟨_, ⟨u, hu, rfl⟩, _, ⟨v, hv, rfl⟩, rfl⟩, rfl⟩
      exact ⟨u + g * v, ⟨u, hu, v, hv, rfl⟩, (hstep u hu v hv).symm⟩
    · rintro ⟨_, ⟨u, hu, v, hv, rfl⟩, rfl⟩
      exact ⟨toInt u + intMulLinearMap μ hμ (toInt v), ⟨toInt u, ⟨u, hu, rfl⟩, toInt v,
        ⟨v, hv, rfl⟩, rfl⟩, hstep u hu v hv⟩
  refine ⟨A_ℚ.image toInt, Finset.card_image_of_injOn htoInt_inj, ?_⟩
  rw [← Finset.card_image_of_injOn (powerBasisEval_injective μ hμ).injOn, ← evalImage, himage_eq,
    Finset.card_image_of_injOn hscale_inj.injOn]

/-- Direct reduction from finite subsets of `ℂ` to integer power-basis coordinates. -/
theorem complex_to_intBasis_sumDilate_reduction (μ : ℂ) (hμ : IsIntegral ℤ μ) (A : Finset ℂ) :
    ∃ B : Finset (Fin (minpoly ℤ μ).natDegree → ℤ), B.card = A.card ∧
      (Finset.sumDilate (intMulLinearMap μ hμ) B).card ≤ (Finset.sumDilate (μ * ·) A).card := by
  obtain ⟨A_ℚ, hQ, hle⟩ := complex_to_adjoinRat_sumDilate_reduction μ A
  obtain ⟨B, hB, heq⟩ := adjoinRat_to_intBasis_sumDilate_reduction μ hμ A_ℚ
  exact ⟨B, hB.trans hQ, heq.symm ▸ hle⟩

/-- Embedding `B ⊆ ℤ^d` back into `ℂ` via `powerBasisEval μ` preserves cardinalities. -/
theorem intBasis_to_complex_sumDilate (μ : ℂ) (hμ : IsIntegral ℤ μ)
    (B : Finset (Fin (minpoly ℤ μ).natDegree → ℤ)) : (evalImage μ B).card = B.card ∧
      (Finset.sumDilate (μ * ·) (evalImage μ B)).card =
        (Finset.sumDilate (intMulLinearMap μ hμ) B).card := by
  classical
  have hinj := powerBasisEval_injective μ hμ
  have himage : Finset.sumDilate (μ * ·) (evalImage μ B) =
      evalImage μ (Finset.sumDilate (intMulLinearMap μ hμ) B) := by
    ext z; simp only [Finset.mem_sumDilate, mem_evalImage]; constructor
    · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      exact ⟨x + intMulLinearMap μ hμ y, ⟨x, hx, y, hy, rfl⟩, by simp⟩
    · rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨powerBasisEval μ x, ⟨x, hx, rfl⟩, powerBasisEval μ y, ⟨y, hy, rfl⟩, by simp⟩
  exact ⟨by rw [evalImage]; exact Finset.card_image_of_injOn hinj.injOn, by
    rw [himage, evalImage, Finset.card_image_of_injOn hinj.injOn]⟩

end AlgebraicIntegerReduction

/-! ### 4. Bounded-coefficient integer linear combinations -/

section BoundedCombination

/-- Explicit Hadamard-type denominator bound `n! * (max C 1)^n` for integer Cramer systems. -/
def coeffDenomBound (C n : ℕ) : ℕ := n.factorial * (max C 1) ^ n
theorem coeffDenomBound_def (C n : ℕ) :
    coeffDenomBound C n = n.factorial * (max C 1) ^ n := by rfl
/-- Explicit numerator bound `n * n! * (max C 1)^n` for integer Cramer systems. -/
def coeffNumBound (C n : ℕ) : ℕ := n * (n.factorial * (max C 1) ^ n)
theorem coeffNumBound_def (C n : ℕ) :
    coeffNumBound C n = n * (n.factorial * (max C 1) ^ n) := by rfl
/-- Positivity of `coeffDenomBound C n`. -/
theorem one_le_coeffDenomBound (C n : ℕ) : 1 ≤ coeffDenomBound C n :=
  Nat.mul_pos (Nat.factorial_pos n) (pow_pos (le_max_right C 1) n)
private lemma abs_det_le_factorial_mul_pow {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    {B : ℤ} (hM : ∀ i j, |M i j| ≤ B) : |M.det| ≤ (n.factorial : ℤ) * B ^ n := by
  rw [Matrix.det_apply']; refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ σ ∈ (Finset.univ : Finset (Equiv.Perm (Fin n))),
      |(Equiv.Perm.sign σ : ℤ) • ∏ i : Fin n, M (σ i) i| ≤ B ^ n := fun σ _ ↦ by
    have hsign : |(Equiv.Perm.sign σ : ℤ)| = 1 := by
      rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h | h <;> simp [h]
    rw [smul_eq_mul, abs_mul, hsign, one_mul, Finset.abs_prod]
    exact (Finset.prod_le_prod₀ (fun i _ ↦ abs_nonneg _) (fun i _ ↦ hM (σ i) i)).trans (by simp)
  exact (Finset.sum_le_sum hterm).trans (by simp [Fintype.card_perm, Fintype.card_fin])
private lemma abs_adjugate_mulVec_le {n C : ℕ} (M : Matrix (Fin n) (Fin n) ℤ)
    (hM : ∀ i j, |M i j| ≤ ((max C 1 : ℕ) : ℤ)) (w : Fin n → ℤ) (k : Fin n) :
    |(M.adjugate *ᵥ w) k| ≤
      (coeffNumBound C n : ℤ) * ((Finset.univ.sup fun i ↦ (w i).natAbs : ℕ) : ℤ) := by
  let C_b : ℤ := (max C 1 : ℕ); let W_max : ℤ := ((Finset.univ.sup fun i ↦ (w i).natAbs : ℕ) : ℤ)
  have hadj : ∀ i : Fin n, |M.adjugate k i| ≤ (n.factorial : ℤ) * C_b ^ n := fun i ↦ by
    rw [Matrix.adjugate_apply]; refine abs_det_le_factorial_mul_pow _ fun r c ↦ ?_
    rw [Matrix.updateRow_apply]; split_ifs
    · by_cases hck : c = k <;> simp [hck, C_b]
    · exact hM r c
  have hw_le : ∀ i : Fin n, |w i| ≤ W_max := fun i ↦ by
    rw [← Int.natCast_natAbs (w i)]
    exact Int.ofNat_le.mpr (Finset.le_sup (f := fun i ↦ (w i).natAbs) (Finset.mem_univ i))
  change |∑ i : Fin n, M.adjugate k i * w i| ≤ _
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  have hterm : ∀ i ∈ (Finset.univ : Finset (Fin n)),
      |M.adjugate k i * w i| ≤ ((n.factorial : ℤ) * C_b ^ n) * W_max := fun i _ ↦ by
    rw [abs_mul]; exact mul_le_mul (hadj i) (hw_le i) (abs_nonneg _) (by positivity)
  exact (Finset.sum_le_sum hterm).trans (by simp [coeffNumBound, C_b, W_max, mul_assoc])

/-- Dimension-independent bounded-coefficient representation of an integer vector `w` in
`Submodule.span ℚ (Set.range v)`. -/
theorem exists_int_linear_combination_bounded {n C d : ℕ}
    (v : Fin d → (Fin n → ℤ)) (hv : ∀ j i, |v j i| ≤ (C : ℤ)) (w : Fin n → ℤ)
    (hw : (fun i ↦ (w i : ℚ)) ∈
      Submodule.span ℚ (Set.range fun j ↦ (fun i ↦ (v j i : ℚ)))) :
    ∃ s : ℤ, 1 ≤ s ∧ s ≤ (coeffDenomBound C n : ℤ) ∧ ∃ c : Fin d → ℤ,
      s • w = ∑ j : Fin d, c j • v j ∧ ∀ j, |c j| ≤
        (coeffNumBound C n : ℤ) * ((Finset.univ.sup fun i ↦ (w i).natAbs : ℕ) : ℤ) := by
  classical
  let vQ : Fin d → (Fin n → ℚ) := fun j i ↦ (v j i : ℚ)
  let wQ : Fin n → ℚ := fun i ↦ (w i : ℚ)
  obtain ⟨s0, hs0_sub, hs0_span, hs0_ind⟩ := exists_linearIndependent ℚ (Set.range vQ)
  have hs0_ind_on : LinearIndepOn ℚ id s0 := by
    simpa [Subtype.range_coe] using hs0_ind.linearIndepOn_id
  let stdSet : Set (Fin n → ℚ) := Set.range fun i : Fin n ↦ Pi.single i (1 : ℚ)
  have htop : ⊤ ≤ Submodule.span ℚ (s0 ∪ stdSet) := le_trans (fun x _ ↦ by
    rw [show x = ∑ i : Fin n, x i • Pi.single i (1 : ℚ) from funext fun k ↦ by
      simp [Finset.sum_apply, Pi.single_apply]]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩))
    (Submodule.span_mono Set.subset_union_right)
  let B_raw := Module.Basis.extendLe hs0_ind_on (Set.subset_union_left (t := stdSet)) htop
  let bSet := hs0_ind_on.extend (Set.subset_union_left (s := s0) (t := stdSet))
  have hbSet_sub : bSet ⊆ s0 ∪ stdSet := hs0_ind_on.extend_subset _
  have hs0_sub_b : s0 ⊆ bSet := hs0_ind_on.subset_extend _
  let : Fintype bSet := Fintype.ofFinite bSet
  have hcard : Fintype.card bSet = n :=
    (Module.finrank_eq_card_basis B_raw).symm.trans (Module.finrank_fin_fun ℚ)
  let e : Fin n ≃ bSet := (Fintype.equivOfCardEq (by simp [hcard])).symm
  let B : Module.Basis (Fin n) ℚ (Fin n → ℚ) := B_raw.reindex e.symm
  have hB_apply : ∀ k : Fin n, B k = (e k).1 := fun k ↦ by simp [B, B_raw]
  let idxOf : ∀ x ∈ s0, Fin d := fun x hx ↦ Classical.choose (hs0_sub hx)
  have hidxOf_spec : ∀ x (hx : x ∈ s0), vQ (idxOf x hx) = x :=
    fun x hx ↦ Classical.choose_spec (hs0_sub hx)
  let stdOf : ∀ x ∈ stdSet, Fin n := fun x hx ↦ Classical.choose hx
  have hstdOf_spec : ∀ x (hx : x ∈ stdSet), Pi.single (stdOf x hx) (1 : ℚ) = x :=
    fun x hx ↦ Classical.choose_spec hx
  let B_Z : Fin n → (Fin n → ℤ) := fun k ↦ if hk : B k ∈ s0 then v (idxOf (B k) hk)
    else Pi.single (stdOf (B k) ((hbSet_sub (hB_apply k ▸ (e k).2)).resolve_left hk)) (1 : ℤ)
  have hBZ_Q : ∀ k i, (B_Z k i : ℚ) = B k i := fun k i ↦ by
    dsimp only [B_Z]; split_ifs with hk
    · exact congrFun (hidxOf_spec (B k) hk) i
    · rw [← congrFun (hstdOf_spec (B k) ((hbSet_sub (hB_apply k ▸ (e k).2)).resolve_left hk)) i]
      simp [Pi.single_apply]
  let C_b : ℤ := ((max C 1 : ℕ) : ℤ)
  have hBZ_le : ∀ k i, |B_Z k i| ≤ C_b := fun k i ↦ by
    dsimp only [B_Z]; split_ifs with hk
    · exact (hv _ i).trans (by dsimp [C_b]; exact_mod_cast le_max_left C 1)
    · rw [Pi.single_apply]; split_ifs <;> simp [C_b]
  let M : Matrix (Fin n) (Fin n) ℤ := Matrix.of fun i k ↦ B_Z k i
  let M_Q : Matrix (Fin n) (Fin n) ℚ := M.map (algebraMap ℤ ℚ)
  have hMQ_mulVec : ∀ α : Fin n → ℚ, M_Q *ᵥ α = ∑ k : Fin n, α k • B k := fun α ↦ by
    ext i; simp only [M_Q, M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
      smul_eq_mul, Matrix.map_apply, Matrix.of_apply, eq_intCast, hBZ_Q]
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
  have hMQ_inj : Function.Injective (M_Q *ᵥ ·) := fun α₁ α₂ hα ↦
    B.equivFun.symm.injective (by simpa [Module.Basis.equivFun_symm_apply, ← hMQ_mulVec] using hα)
  have hdet_ne : M.det ≠ 0 := fun hzero ↦ (Matrix.mulVec_injective_iff_isUnit.not.mpr (by
    rw [Matrix.isUnit_iff_isUnit_det, show M_Q = (algebraMap ℤ ℚ).mapMatrix M from rfl,
      ← (algebraMap ℤ ℚ).map_det M, hzero, map_zero]; simp)) hMQ_inj
  let u : Fin n → ℤ := M.adjugate *ᵥ w
  have hMu : M *ᵥ u = M.det • w := by dsimp only [u]; rw [Matrix.mulVec_mulVec,
    Matrix.mul_adjugate, Matrix.smul_mulVec, Matrix.one_mulVec]
  let S_k : Finset (Fin n) := Finset.univ.filter fun k ↦ B k ∈ s0
  have hu_zero : ∀ k ∉ S_k, u k = 0 := fun k hk ↦ Int.cast_eq_zero.mp (by
    have h1 : M_Q *ᵥ (fun k ↦ (u k : ℚ)) = (M.det : ℚ) • wQ := by
      ext i; simpa [M_Q, Matrix.mulVec, dotProduct, wQ] using
        congrArg (algebraMap ℤ ℚ) (congrFun hMu i)
    have h2 : M_Q *ᵥ (fun k ↦ (M.det : ℚ) * B.repr wQ k) = (M.det : ℚ) • wQ := by
      rw [hMQ_mulVec, show ∑ k : Fin n, ((M.det : ℚ) * B.repr wQ k) • B k =
          (M.det : ℚ) • ∑ k : Fin n, B.repr wQ k • B k from by
        rw [Finset.smul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by rw [smul_smul], B.sum_repr wQ]
    have hmem : wQ ∈ Submodule.span ℚ (B '' (S_k : Set (Fin n))) := Submodule.span_mono
      (fun x hx ↦ by
        obtain ⟨k, hk⟩ := e.surjective ⟨x, hs0_sub_b hx⟩
        have hBk : B k = x := (hB_apply k).trans (congrArg Subtype.val hk)
        exact ⟨k, by simp [S_k, hBk, hx], hBk⟩) (by rwa [hs0_span])
    rw [congrFun (hMQ_inj (h1.trans h2.symm)) k,
      Finsupp.notMem_support_iff.mp fun hm ↦ hk (B.mem_span_image.mp hmem hm), mul_zero])
  have hdet_le : |M.det| ≤ (coeffDenomBound C n : ℤ) := by
    simpa [coeffDenomBound, C_b] using abs_det_le_factorial_mul_pow M (fun i k ↦ hBZ_le k i)
  let c0 : Fin d → ℤ := fun j ↦
    ∑ k ∈ S_k, if h : B k ∈ s0 then (if idxOf (B k) h = j then u k else 0) else 0
  have hsum_c0 : ∑ j : Fin d, c0 j • v j = M.det • w := by
    have hall : M *ᵥ u = ∑ k : Fin n, u k • B_Z k := by
      ext i; simp only [M, Matrix.mulVec, dotProduct, Finset.sum_apply, Pi.smul_apply,
        smul_eq_mul, Matrix.of_apply]; exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
    rw [show M.det • w = ∑ k ∈ S_k, u k • B_Z k from by
      rw [← hMu, hall]; exact (Finset.sum_subset (Finset.subset_univ S_k)
        (fun k _ hk ↦ by rw [hu_zero k hk, zero_smul])).symm,
      show ∑ j : Fin d, c0 j • v j = ∑ k ∈ S_k, ∑ j : Fin d, (if h : B k ∈ s0 then
        (if idxOf (B k) h = j then u k else 0) else 0) • v j from by
        simp_rw [c0, Finset.sum_smul]; exact Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk ↦ by simp [B_Z, (Finset.mem_filter.mp hk).2]
  have hc0_le : ∀ j : Fin d, |c0 j| ≤ (coeffNumBound C n : ℤ) *
      ((Finset.univ.sup fun i ↦ (w i).natAbs : ℕ) : ℤ) := fun j ↦ by
    let T_j := S_k.filter fun k ↦ ∃ hk : B k ∈ s0, idxOf (B k) hk = j
    have hT_sub : T_j.card ≤ 1 := Finset.card_le_one.mpr fun k₁ hk₁ k₂ hk₂ ↦ by
      obtain ⟨_, hk1, hj1⟩ := Finset.mem_filter.mp hk₁
      obtain ⟨_, hk2, hj2⟩ := Finset.mem_filter.mp hk₂
      apply B.injective; rw [← hidxOf_spec (B k₁) hk1, ← hidxOf_spec (B k₂) hk2, hj1, hj2]
    have hfilt : S_k.filter (fun k ↦ (if h : B k ∈ s0 then idxOf (B k) h else j) = j) = T_j := by
      ext k; simp only [T_j, Finset.mem_filter]; exact ⟨fun ⟨hS, hif⟩ ↦ ⟨hS,
        (Finset.mem_filter.mp hS).2, by simpa [(Finset.mem_filter.mp hS).2] using hif⟩,
        fun ⟨hS, hk0, hidx⟩ ↦ ⟨hS, by simp [hk0, hidx]⟩⟩
    rw [show c0 j = ∑ k ∈ T_j, u k from by
      dsimp only [c0]; rw [Finset.sum_congr rfl (fun k hk ↦ by simp [(Finset.mem_filter.mp hk).2] :
        ∀ k ∈ S_k, (if h : B k ∈ s0 then (if idxOf (B k) h = j then u k else 0) else 0) =
          if (if h : B k ∈ s0 then idxOf (B k) h else j) = j then u k else 0),
        ← Finset.sum_filter, hfilt]]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hT_sub with h0 | h1
    · rw [Finset.card_eq_zero.mp h0, Finset.sum_empty, abs_zero]
      exact mul_nonneg (Int.natCast_nonneg _) (Int.natCast_nonneg _)
    · obtain ⟨k, hk⟩ := Finset.card_eq_one.mp h1; rw [hk, Finset.sum_singleton]
      exact abs_adjugate_mulVec_le M (fun i k ↦ hBZ_le k i) w k
  by_cases hpos : 0 < M.det
  · exact ⟨M.det, hpos, (le_abs_self _).trans hdet_le, c0, hsum_c0.symm, hc0_le⟩
  · have hneg : M.det < 0 := lt_of_le_of_ne (not_lt.mp hpos) hdet_ne
    refine ⟨-M.det, by omega, by simpa [abs_of_neg hneg] using hdet_le, -c0, ?_,
      fun j ↦ by simpa using hc0_le j⟩
    rw [neg_smul, ← hsum_c0, ← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [neg_smul]

end BoundedCombination

/-! ### 5. Structural dense subcube decomposition -/

section StructuralDenseCube

/-- Discrete `d`-dimensional lattice cube `[0, N)^d` in `ℤ^d`. -/
def latticeCube (d N : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) N
theorem latticeCube_def (d N : ℕ) :
    latticeCube d N = Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (0 : ℤ) N := by rfl
@[simp, grind =] theorem mem_latticeCube {d N : ℕ} {x : Fin d → ℤ} :
    x ∈ latticeCube d N ↔ ∀ j, 0 ≤ x j ∧ x j < (N : ℤ) := by
  simp [latticeCube]
@[simp] theorem card_latticeCube (d N : ℕ) : (latticeCube d N).card = N ^ d := by
  simp [latticeCube, Fintype.card_piFinset]
/-- Half-open `(N / B)`-subcube cell indexed by `m : Fin d → ℕ`. -/
def subcubeCell {d : ℕ} (N B : ℕ) (m : Fin d → ℕ) : Set (Fin d → ℤ) :=
  {x : Fin d → ℤ | ∀ j, (m j : ℝ) * ((N : ℝ) / B) ≤ x j ∧
    (x j : ℝ) < (m j + 1 : ℝ) * ((N : ℝ) / B)}
theorem subcubeCell_def {d : ℕ} (N B : ℕ) (m : Fin d → ℕ) :
    subcubeCell N B m = {x : Fin d → ℤ | ∀ j, (m j : ℝ) * ((N : ℝ) / B) ≤ x j ∧
      (x j : ℝ) < (m j + 1 : ℝ) * ((N : ℝ) / B)} := by rfl
@[simp, grind =] theorem mem_subcubeCell {d N B : ℕ} {m : Fin d → ℕ} {x : Fin d → ℤ} :
    x ∈ subcubeCell N B m ↔
      ∀ j, (m j : ℝ) * ((N : ℝ) / B) ≤ x j ∧ (x j : ℝ) < (m j + 1 : ℝ) * ((N : ℝ) / B) :=
  by rfl
/-- Subset of `A` falling into subcube cells indexed by `M`. -/
noncomputable def cellFilter {d : ℕ} (N B : ℕ) (M : Finset (Fin d → ℕ))
    (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℤ) :=
  @Finset.filter _ (fun a ↦ ∃ m ∈ M, a ∈ subcubeCell N B m) (Classical.decPred _) A
theorem cellFilter_def {d : ℕ} (N B : ℕ) (M : Finset (Fin d → ℕ)) (A : Finset (Fin d → ℤ)) :
    cellFilter N B M A =
      @Finset.filter _ (fun a ↦ ∃ m ∈ M, a ∈ subcubeCell N B m) (Classical.decPred _) A := by rfl
@[simp, grind =] theorem mem_cellFilter {d N B : ℕ} {M : Finset (Fin d → ℕ)}
    {A : Finset (Fin d → ℤ)} {a : Fin d → ℤ} :
    a ∈ cellFilter N B M A ↔ a ∈ A ∧ ∃ m ∈ M, a ∈ subcubeCell N B m := by
  classical
  rw [cellFilter, @Finset.mem_filter]
/-- Filtered points `cellFilter N B M A` form a subset of `A`. -/
theorem cellFilter_subset {d : ℕ} (N B : ℕ) (M : Finset (Fin d → ℕ))
    (A : Finset (Fin d → ℤ)) : cellFilter N B M A ⊆ A := fun _ ha ↦ (mem_cellFilter.mp ha).1
/-- Distinct subcube cell indices `m : Fin d → ℕ` yield pairwise disjoint cells. -/
theorem subcubeCell_pairwiseDisjoint {d : ℕ} (N B : ℕ) (hB : 0 < B) (hN : 0 < N) :
    Set.PairwiseDisjoint (Set.univ : Set (Fin d → ℕ)) (subcubeCell N B) := by
  intro m₁ _ m₂ _ hne; dsimp only [Function.onFun]; rw [Set.disjoint_left]
  intro x hx₁ hx₂; apply hne; ext j; by_contra hne_j
  have hstep : (0 : ℝ) < (N : ℝ) / B := div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hB)
  rcases Nat.lt_or_gt_of_ne hne_j with hlt | hlt
  · linarith [(hx₁ j).2, (hx₂ j).1, mul_le_mul_of_nonneg_right
      (by exact_mod_cast hlt : (m₁ j + 1 : ℝ) ≤ m₂ j) hstep.le]
  · linarith [(hx₁ j).1, (hx₂ j).2, mul_le_mul_of_nonneg_right
      (by exact_mod_cast hlt : (m₂ j + 1 : ℝ) ≤ m₁ j) hstep.le]
private def gridBox (d B : ℕ) : Finset (Fin d → ℕ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.range B
private lemma card_gridBox (d B : ℕ) : (gridBox d B).card = B ^ d := by
  simp [gridBox, Fintype.card_piFinset]
private noncomputable def activeCells {d : ℕ} (N B : ℕ)
    (A : Finset (Fin d → ℤ)) : Finset (Fin d → ℕ) :=
  @Finset.filter _ (fun m ↦ ∃ a ∈ A, a ∈ subcubeCell N B m) (Classical.decPred _) (gridBox d B)
private lemma mem_activeCells {d N B : ℕ} {A : Finset (Fin d → ℤ)} {m : Fin d → ℕ} :
    m ∈ activeCells N B A ↔ m ∈ gridBox d B ∧ ∃ a ∈ A, a ∈ subcubeCell N B m := by
  classical
  rw [activeCells, @Finset.mem_filter]
private lemma activeCells_subset {d N B : ℕ} (A : Finset (Fin d → ℤ)) :
    activeCells N B A ⊆ gridBox d B := fun _ hm ↦ (mem_activeCells.mp hm).1
private lemma exists_mem_gridBox_subcubeCell {d N B : ℕ} (hN : 0 < N) (hB : 0 < B)
    {a : Fin d → ℤ} (ha : a ∈ latticeCube d N) : ∃ m ∈ gridBox d B, a ∈ subcubeCell N B m := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN; have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  refine ⟨fun j ↦ Nat.floor ((a j : ℝ) * B / N), Fintype.mem_piFinset.mpr fun j ↦
    Finset.mem_range.mpr ?_, fun j ↦ ?_⟩
  · have haj := Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha j)
    have ha0 : (0 : ℝ) ≤ a j := by exact_mod_cast haj.1
    rw [Nat.floor_lt (by positivity), div_lt_iff₀ hN_pos, mul_comm (B : ℝ) N]
    exact mul_lt_mul_of_pos_right (by exact_mod_cast haj.2) hB_pos
  · have ha0 : (0 : ℝ) ≤ a j := by
      exact_mod_cast (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp ha j)).1
    have hstep : (0 : ℝ) < (N : ℝ) / B := div_pos hN_pos hB_pos
    exact ⟨(mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity)) hstep.le).trans_eq
      (by field_simp), (by field_simp : (a j : ℝ) = ((a j : ℝ) * B / N) * ((N : ℝ) / B)).symm ▸
      mul_lt_mul_of_pos_right (Nat.lt_floor_add_one _) hstep⟩
private lemma card_filter_subcubeCell_le {d N B : ℕ} (hB : 0 < B) (hBN : B ≤ N)
    (m : Fin d → ℕ) (A : Finset (Fin d → ℤ)) :
    ((@Finset.filter _ (· ∈ subcubeCell N B m) (Classical.decPred _) A).card : ℝ) ≤
      (2 * ((N : ℝ) / B)) ^ d := by
  classical
  let box_m : Finset (Fin d → ℤ) := Fintype.piFinset fun j ↦
    Finset.Ico ⌈(m j : ℝ) * ((N : ℝ) / B)⌉ ⌈(m j + 1 : ℝ) * ((N : ℝ) / B)⌉
  have hsub : A.filter (· ∈ subcubeCell N B m) ⊆ box_m := fun a ha ↦ Fintype.mem_piFinset.mpr
    fun j ↦ Finset.mem_Ico.mpr ⟨Int.ceil_le.mpr ((Finset.mem_filter.mp ha).2 j).1,
      Int.lt_ceil.mpr ((Finset.mem_filter.mp ha).2 j).2⟩
  have hstep_ge_one : (1 : ℝ) ≤ (N : ℝ) / B :=
    (one_le_div (Nat.cast_pos.mpr hB)).mpr (by exact_mod_cast hBN)
  have h1d : ∀ j : Fin d, ((Finset.Ico ⌈(m j : ℝ) * ((N : ℝ) / B)⌉
      ⌈(m j + 1 : ℝ) * ((N : ℝ) / B)⌉).card : ℝ) ≤ 2 * ((N : ℝ) / B) := fun j ↦ by
    rw [Int.card_Ico]; set a := (m j : ℝ) * ((N : ℝ) / B); set b := (m j + 1 : ℝ) * ((N : ℝ) / B)
    have hnn : 0 ≤ ⌈b⌉ - ⌈a⌉ := sub_nonneg.mpr (Int.ceil_mono (by dsimp [a, b]; nlinarith))
    rw [show ((⌈b⌉ - ⌈a⌉).toNat : ℝ) = (⌈b⌉ : ℝ) - (⌈a⌉ : ℝ) from by
      exact_mod_cast Int.toNat_of_nonneg hnn]
    have hdiff : b - a = (N : ℝ) / B := by dsimp [a, b]; ring
    linarith [Int.ceil_lt_add_one b, Int.le_ceil a]
  exact (by exact_mod_cast Finset.card_le_card hsub :
    ((A.filter (· ∈ subcubeCell N B m)).card : ℝ) ≤ box_m.card).trans (by
    rw [show box_m.card = ∏ j : Fin d, (Finset.Ico ⌈(m j : ℝ) * ((N : ℝ) / B)⌉
        ⌈(m j + 1 : ℝ) * ((N : ℝ) / B)⌉).card by simp [box_m, Fintype.card_piFinset]]
    push_cast; exact (Finset.prod_le_prod₀ (fun _ _ ↦ Nat.cast_nonneg _)
      (fun j _ ↦ h1d j)).trans (by simp))
private lemma subcubeCell_child_subset {d N B k : ℕ} (hk : 0 < k) (hB : 0 < B)
    (m r : Fin d → ℕ) (hr : ∀ j, r j < k) :
    subcubeCell N (k * B) (fun j ↦ k * m j + r j) ⊆ subcubeCell N B m := fun x hx j ↦ by
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr hk; have hB_pos : (0 : ℝ) < B := Nat.cast_pos.mpr hB
  have hstep_nn : 0 ≤ (N : ℝ) / ((k : ℝ) * (B : ℝ)) := by positivity
  have hmul_eq : (k : ℝ) * ((N : ℝ) / ((k : ℝ) * (B : ℝ))) = (N : ℝ) / B := by field_simp
  have hx_j := hx j; push_cast at hx_j; have hrk : (r j : ℝ) + 1 ≤ k := by exact_mod_cast hr j
  exact ⟨(show (m j : ℝ) * ((N : ℝ) / B) ≤ _ by
      nlinarith [mul_nonneg (Nat.cast_nonneg (r j)) hstep_nn]).trans hx_j.1,
    hx_j.2.trans_le (by nlinarith [mul_le_mul_of_nonneg_right hrk hstep_nn])⟩
private noncomputable def goodCells {d : ℕ} (N B k : ℕ) (A : Finset (Fin d → ℤ)) :
    Finset (Fin d → ℕ) := @Finset.filter _
  (fun m ↦ ∀ r ∈ gridBox d k, (fun j ↦ k * m j + r j) ∈ activeCells N (k * B) A)
  (Classical.decPred _) (activeCells N B A)
private lemma mem_goodCells {d N B k : ℕ} {A : Finset (Fin d → ℤ)} {m : Fin d → ℕ} :
    m ∈ goodCells N B k A ↔ m ∈ activeCells N B A ∧
      ∀ r ∈ gridBox d k, (fun j ↦ k * m j + r j) ∈ activeCells N (k * B) A := by
  classical
  rw [goodCells, @Finset.mem_filter]
private lemma card_active_step_bound {d N B k : ℕ} (hk : 0 < k) (hB : 0 < B)
    (A : Finset (Fin d → ℤ)) : (activeCells N (k * B) A).card +
      (activeCells N B A \ goodCells N B k A).card ≤ (activeCells N B A).card * k ^ d := by
  classical
  let expand : (Fin d → ℕ) × (Fin d → ℕ) → (Fin d → ℕ) := fun p j ↦ k * p.1 j + p.2 j
  let bad := activeCells N B A \ goodCells N B k A
  have hbad_ex : ∀ m ∈ bad, ∃ r ∈ gridBox d k, expand (m, r) ∉ activeCells N (k * B) A := by
    intro m hm; by_contra hall; push Not at hall
    exact (Finset.mem_sdiff.mp hm).2 (mem_goodCells.mpr ⟨(Finset.mem_sdiff.mp hm).1, hall⟩)
  let rBad : (Fin d → ℕ) → (Fin d → ℕ) := fun m ↦
    if hm : m ∈ bad then Classical.choose (hbad_ex m hm) else 0
  have hrBad_box : ∀ m ∈ bad, rBad m ∈ gridBox d k := fun m hm ↦ by
    simp only [rBad, hm, ↓reduceDIte]; exact (Classical.choose_spec (hbad_ex m hm)).1
  have hrBad_notMem : ∀ m ∈ bad, expand (m, rBad m) ∉ activeCells N (k * B) A := fun m hm ↦ by
    simp only [rBad, hm, ↓reduceDIte]; exact (Classical.choose_spec (hbad_ex m hm)).2
  let missing := bad.image fun m ↦ expand (m, rBad m)
  have hexpand_inj : Set.InjOn expand ((activeCells N B A : Set _) ×ˢ (gridBox d k : Set _)) := by
    rintro ⟨m₁, r₁⟩ h₁ ⟨m₂, r₂⟩ h₂ heq; rw [Set.mem_prod] at h₁ h₂
    have hr₁ : ∀ j, r₁ j < k := fun j ↦
      Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp h₁.2) j)
    have hr₂ : ∀ j, r₂ j < k := fun j ↦
      Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_coe.mp h₂.2) j)
    refine Prod.ext ?_ ?_
    · ext j; dsimp only; have hj := congrFun heq j; dsimp only [expand] at hj
      rw [← show (k * m₁ j + r₁ j) / k = m₁ j from by rw [Nat.mul_add_div hk, Nat.div_eq_of_lt
          (hr₁ j), add_zero], ← show (k * m₂ j + r₂ j) / k = m₂ j from by rw [Nat.mul_add_div hk,
          Nat.div_eq_of_lt (hr₂ j), add_zero], hj]
    · ext j; dsimp only; have hj := congrFun heq j; dsimp only [expand] at hj
      rw [← Nat.mod_eq_of_lt (hr₁ j), ← Nat.mul_add_mod, hj, Nat.mul_add_mod,
        Nat.mod_eq_of_lt (hr₂ j)]
  have hmissing_card : missing.card = bad.card := Finset.card_image_of_injOn fun m₁ hm₁ m₂ hm₂ heq ↦
    congrArg Prod.fst (hexpand_inj (Set.mk_mem_prod (Finset.mem_sdiff.mp hm₁).1 (hrBad_box m₁ hm₁))
      (Set.mk_mem_prod (Finset.mem_sdiff.mp hm₂).1 (hrBad_box m₂ hm₂)) heq)
  have hdisj : Disjoint (activeCells N (k * B) A) missing :=
    Finset.disjoint_left.mpr fun m' ha hm ↦ by
      obtain ⟨m, hmb, rfl⟩ := Finset.mem_image.mp hm; exact hrBad_notMem m hmb ha
  have hunion_sub : activeCells N (k * B) A ∪ missing ⊆
      (activeCells N B A ×ˢ gridBox d k).image expand := Finset.union_subset (fun m' hm' ↦ by
    obtain ⟨hm'_box, a, ha, ham'⟩ := mem_activeCells.mp hm'
    let m : Fin d → ℕ := fun j ↦ m' j / k; let r : Fin d → ℕ := fun j ↦ m' j % k
    have hexp : expand (m, r) = m' := funext fun j ↦ Nat.div_add_mod (m' j) k; rw [← hexp] at ham'
    exact Finset.mem_image.mpr ⟨(m, r), Finset.mem_product.mpr ⟨mem_activeCells.mpr
      ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (Nat.div_lt_of_lt_mul
        (Finset.mem_range.mp (Fintype.mem_piFinset.mp hm'_box j))), a, ha,
        subcubeCell_child_subset hk hB m r (fun j ↦ Nat.mod_lt _ hk) ham'⟩,
      Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr (Nat.mod_lt _ hk)⟩, hexp⟩)
    (fun m' hm' ↦ by
      obtain ⟨m, hm, rfl⟩ := Finset.mem_image.mp hm'
      exact Finset.mem_image.mpr ⟨(m, rBad m),
        Finset.mem_product.mpr ⟨(Finset.mem_sdiff.mp hm).1, hrBad_box m hm⟩, rfl⟩)
  calc (activeCells N (k * B) A).card + bad.card = (activeCells N (k * B) A ∪ missing).card := by
        rw [← hmissing_card, Finset.card_union_of_disjoint hdisj]
    _ ≤ ((activeCells N B A ×ˢ gridBox d k).image expand).card := Finset.card_le_card hunion_sub
    _ ≤ (activeCells N B A ×ˢ gridBox d k).card := Finset.card_image_le
    _ = (activeCells N B A).card * k ^ d := by rw [Finset.card_product, card_gridBox]
private lemma subcubeCell_approx_of_all_children {d N B k : ℕ} {δ : ℝ}
    (hk : 1 ≤ k) (hB : 0 < B) (hN : 0 < N) (hinv : (1 : ℝ) / k ≤ δ)
    {A : Finset (Fin d → ℤ)} {m : Fin d → ℕ}
    (hall : ∀ r ∈ gridBox d k, ∃ y ∈ A, y ∈ subcubeCell N (k * B) (fun j ↦ k * m j + r j))
    {x : Fin d → ℝ}
    (hx : ∀ j, (m j : ℝ) * ((N : ℝ) / B) ≤ x j ∧ x j ≤ (m j + 1 : ℝ) * ((N : ℝ) / B)) :
    ∃ y ∈ A, y ∈ subcubeCell N B m ∧ ∀ j, |x j - (y j : ℝ)| ≤ δ * ((N : ℝ) / B) := by
  have hstep_pos : (0 : ℝ) < (N : ℝ) / B := div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr hB)
  have hsub_pos : (0 : ℝ) < (N : ℝ) / ((k : ℝ) * (B : ℝ)) := by positivity
  have hmul_eq : (k : ℝ) * ((N : ℝ) / ((k : ℝ) * (B : ℝ))) = (N : ℝ) / B := by field_simp
  let r : Fin d → ℕ := fun j ↦ if x j < (m j + 1 : ℝ) * ((N : ℝ) / B) then
    Nat.floor ((x j - (m j : ℝ) * ((N : ℝ) / B)) / ((N : ℝ) / ((k : ℝ) * (B : ℝ)))) else k - 1
  have hr_lt : ∀ j, r j < k := fun j ↦ by
    dsimp only [r]; split_ifs with hlt
    · rw [Nat.floor_lt (div_nonneg (sub_nonneg.mpr (hx j).1) hsub_pos.le), div_lt_iff₀ hsub_pos,
        hmul_eq]; linarith
    · omega
  obtain ⟨y, hyA, hy_cell⟩ := hall r (Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr
    (hr_lt j))
  refine ⟨y, hyA, subcubeCell_child_subset hk hB m r hr_lt hy_cell, fun j ↦ ?_⟩
  have hy_j := hy_cell j; push_cast at hy_j
  have hx_sub : ((k : ℝ) * (m j : ℝ) + (r j : ℝ)) * ((N : ℝ) / ((k : ℝ) * (B : ℝ))) ≤ x j ∧
      x j ≤ ((k : ℝ) * (m j : ℝ) + (r j : ℝ) + 1) * ((N : ℝ) / ((k : ℝ) * (B : ℝ))) := by
    dsimp only [r]; split_ifs with hlt
    · have hq_eq : x j - (m j : ℝ) * ((N : ℝ) / B) = ((x j - (m j : ℝ) * ((N : ℝ) / B)) /
        ((N : ℝ) / ((k : ℝ) * (B : ℝ)))) * ((N : ℝ) / ((k : ℝ) * (B : ℝ))) := by field_simp
      have h1 := mul_le_mul_of_nonneg_right
        (Nat.floor_le (div_nonneg (sub_nonneg.mpr (hx j).1) hsub_pos.le)) hsub_pos.le
      have h2 := mul_lt_mul_of_pos_right (Nat.lt_floor_add_one
        ((x j - (m j : ℝ) * ((N : ℝ) / B)) / ((N : ℝ) / ((k : ℝ) * (B : ℝ))))) hsub_pos
      constructor <;> nlinarith
    · have hxeq : x j = (m j + 1 : ℝ) * ((N : ℝ) / B) := le_antisymm (hx j).2 (not_lt.mp hlt)
      have hk1 : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by exact_mod_cast Int.ofNat_sub hk
      rw [hk1, hxeq]; constructor <;> nlinarith
  have hbound : |x j - (y j : ℝ)| ≤ (N : ℝ) / ((k : ℝ) * (B : ℝ)) := by
    rw [abs_sub_le_iff]; constructor <;> linarith [hx_sub.1, hx_sub.2, hy_j.1, hy_j.2]
  exact hbound.trans (by
    calc (N : ℝ) / ((k : ℝ) * (B : ℝ)) = ((1 : ℝ) / k) * ((N : ℝ) / B) := by field_simp
      _ ≤ δ * ((N : ℝ) / B) := mul_le_mul_of_nonneg_right hinv hstep_pos.le)

/-- Continuous Euclidean `(N / B)`-cube structural lemma for large `N`. -/
theorem structural_dense_cube_large {d : ℕ} (hd : 1 ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ B₀ N₀ : ℕ, 1 ≤ B₀ ∧ 1 ≤ N₀ ∧ ∀ N : ℕ, N₀ ≤ N →
      ∀ A : Finset (Fin d → ℤ), A ⊆ latticeCube d N → ε * (N : ℝ) ^ d ≤ (A.card : ℝ) →
      ∃ B : ℕ, 1 ≤ B ∧ B ≤ B₀ ∧
      ∃ M : Finset (Fin d → ℕ), (∀ m ∈ M, ∀ j, m j < B) ∧
        (1 - δ) * (A.card : ℝ) ≤ (cellFilter N B M A).card ∧
        ∀ m ∈ M, ∀ x : Fin d → ℝ,
          (∀ j, (m j : ℝ) * ((N : ℝ) / B) ≤ x j ∧ x j ≤ (m j + 1 : ℝ) * ((N : ℝ) / B)) →
          ∃ y ∈ cellFilter N B M A, y ∈ subcubeCell N B m ∧
            ∀ j, |x j - (y j : ℝ)| ≤ δ * ((N : ℝ) / B) := by
  classical
  let k : ℕ := max 2 (Nat.ceil (1 / δ)); have hk_pos : 0 < k := by omega
  have hinv_k : (1 : ℝ) / k ≤ δ := (one_div_le (Nat.cast_pos.mpr hk_pos) hδ).mpr
    ((Nat.le_ceil _).trans (by exact_mod_cast le_max_right 2 (Nat.ceil (1 / δ))))
  let α : ℝ := min (1 / 2) (δ * ε / ((2 * (k : ℝ)) ^ d))
  have hα_pos : 0 < α := lt_min (by norm_num) (by positivity)
  have h1mα_pos : 0 < 1 - α := by linarith [min_le_left (1 / 2) (δ * ε / ((2 * (k : ℝ)) ^ d))]
  obtain ⟨L, hL⟩ := exists_pow_lt_of_lt_one (div_pos (lt_min hε zero_lt_one)
    (by positivity : (0 : ℝ) < 2 ^ d)) (by linarith : 1 - α < 1)
  have hL_pos : 1 ≤ L := by
    by_contra h0; have hL0 : L = 0 := by omega
    subst hL0; have h2d : (2 : ℝ) ≤ (2 : ℝ) ^ d := by
      simpa using pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hd
    linarith [hL, (div_le_div_of_nonneg_right (min_le_right ε 1) (by positivity)).trans
      (one_div_le_one_div_of_le (by norm_num) h2d)]
  let B₀ : ℕ := k ^ L; have hB₀ : 1 ≤ B₀ := Nat.one_le_pow L k hk_pos
  refine ⟨B₀, B₀, hB₀, hB₀, fun N hN A hA_sub hA_card ↦ ?_⟩
  have hN_pos : 0 < N := lt_of_lt_of_le hB₀ hN
  have hL_eps : (1 - α) ^ L < ε / (2 : ℝ) ^ d := by
    have hε_le : ε ≤ 1 := le_of_mul_le_mul_right (by simpa using hA_card.trans (by
      exact_mod_cast (Finset.card_le_card hA_sub).trans_eq (card_latticeCube d N) :
        (A.card : ℝ) ≤ (N : ℝ) ^ d)) (pow_pos (Nat.cast_pos.mpr hN_pos) d)
    rwa [min_eq_left hε_le] at hL
  let μ : ℕ → ℝ := fun ℓ ↦ ((activeCells N (k ^ ℓ) A).card : ℝ) / ((k ^ ℓ : ℕ) : ℝ) ^ d
  have hμ_ge : ∀ ℓ ≤ L, ε / (2 : ℝ) ^ d ≤ μ ℓ := fun ℓ hℓ ↦ by
    let B := k ^ ℓ; have hB_pos : 0 < B := pow_pos hk_pos ℓ
    have hBN : B ≤ N := (Nat.pow_le_pow_right hk_pos hℓ).trans hN
    have hcover : A ⊆ (activeCells N B A).biUnion fun m ↦ A.filter (· ∈ subcubeCell N B m) :=
      fun a ha ↦ by
        obtain ⟨m, hm, ham⟩ := exists_mem_gridBox_subcubeCell hN_pos hB_pos (hA_sub ha)
        exact Finset.mem_biUnion.mpr ⟨m, mem_activeCells.mpr ⟨hm, a, ha, ham⟩,
          Finset.mem_filter.mpr ⟨ha, ham⟩⟩
    have h2 : (A.card : ℝ) ≤ ((activeCells N B A).card : ℝ) * (2 * ((N : ℝ) / B)) ^ d :=
      (by exact_mod_cast (Finset.card_le_card hcover).trans Finset.card_biUnion_le :
        (A.card : ℝ) ≤ ∑ m ∈ activeCells N B A, ((A.filter (· ∈ subcubeCell N B m)).card : ℝ)).trans
        ((Finset.sum_le_sum fun m _ ↦ card_filter_subcubeCell_le hB_pos hBN m A).trans (by simp))
    have hB_ne : ((k ^ ℓ : ℕ) : ℝ) ^ d ≠ 0 := by positivity
    have hA_le : (A.card : ℝ) ≤ μ ℓ * (2 : ℝ) ^ d * (N : ℝ) ^ d := by
      rwa [show ((activeCells N B A).card : ℝ) * (2 * ((N : ℝ) / B)) ^ d =
        μ ℓ * (2 : ℝ) ^ d * (N : ℝ) ^ d by dsimp [μ, B]; rw [mul_pow, div_pow]; field_simp [hB_ne]]
        at h2
    have hN_pow_pos : (0 : ℝ) < (N : ℝ) ^ d := pow_pos (Nat.cast_pos.mpr hN_pos) d
    exact (div_le_iff₀ (by positivity)).mpr (by nlinarith [hA_card.trans hA_le, hN_pow_pos])
  have hex_step : ∃ ℓ < L, (1 - α) * μ ℓ ≤ μ (ℓ + 1) := by
    by_contra hno; push Not at hno
    have hind : ∀ ℓ ≤ L, μ ℓ ≤ (1 - α) ^ ℓ := fun ℓ ↦ by
      induction ℓ with
      | zero =>
        intro _; have hc : ((activeCells N 1 A).card : ℝ) ≤ (1 : ℝ) ^ d := by
          exact_mod_cast (Finset.card_le_card (activeCells_subset A)).trans_eq (card_gridBox d 1)
        simpa [μ] using (div_le_one (by norm_num : (0 : ℝ) < 1 ^ d)).mpr hc
      | succ m ihm =>
        intro hm; exact ((hno m hm).trans_le (mul_le_mul_of_nonneg_left
          (ihm (Nat.le_of_lt hm)) h1mα_pos.le)).le.trans (by ring_nf; rfl)
    linarith [hμ_ge L (le_refl L), hind L (le_refl L), hL_eps]
  obtain ⟨ℓ, hℓ_lt, hℓ_step⟩ := hex_step
  let B : ℕ := k ^ ℓ; have hB_pos : 1 ≤ B := pow_pos hk_pos ℓ
  have hB_le : B ≤ B₀ := Nat.pow_le_pow_right hk_pos (Nat.le_of_lt hℓ_lt)
  have hBN : B ≤ N := hB_le.trans hN
  let M : Finset (Fin d → ℕ) := goodCells N B k A; let bad := activeCells N B A \ M
  have hbad_real : (bad.card : ℝ) ≤ α * (k : ℝ) ^ d * (B : ℝ) ^ d := by
    have hμ_u : (1 - α) * (((activeCells N B A).card : ℝ) / (B : ℝ) ^ d) ≤
        ((activeCells N (k * B) A).card : ℝ) / ((k : ℝ) ^ d * (B : ℝ) ^ d) := by
      dsimp only [μ] at hℓ_step; rwa [show k ^ (ℓ + 1) = k * B from pow_succ' k ℓ,
        show ((k * B : ℕ) : ℝ) ^ d = (k : ℝ) ^ d * (B : ℝ) ^ d from by
          push_cast; rw [mul_pow]] at hℓ_step
    have hpos : (0 : ℝ) < (k : ℝ) ^ d * (B : ℝ) ^ d := by positivity
    have hkb : (1 - α) * (k : ℝ) ^ d * ((activeCells N B A).card : ℝ) ≤
        ((activeCells N (k * B) A).card : ℝ) := (by field_simp : (1 - α) * (k : ℝ) ^ d *
      ((activeCells N B A).card : ℝ) = ((1 - α) * (((activeCells N B A).card : ℝ) / (B : ℝ) ^ d)) *
        ((k : ℝ) ^ d * (B : ℝ) ^ d)).symm ▸
      (mul_le_mul_of_nonneg_right hμ_u hpos.le).trans_eq (by field_simp)
    have hcr : ((activeCells N (k * B) A).card : ℝ) + (bad.card : ℝ) ≤
        ((activeCells N B A).card : ℝ) * (k : ℝ) ^ d := by
      exact_mod_cast card_active_step_bound (N := N) hk_pos hB_pos A
    have hact_le : ((activeCells N B A).card : ℝ) ≤ (B : ℝ) ^ d := by
      exact_mod_cast (Finset.card_le_card (activeCells_subset A)).trans_eq (card_gridBox d B)
    calc (bad.card : ℝ) ≤ α * (k : ℝ) ^ d * ((activeCells N B A).card : ℝ) := by linarith
      _ ≤ α * (k : ℝ) ^ d * (B : ℝ) ^ d := mul_le_mul_of_nonneg_left hact_le (by positivity)
  let A' := cellFilter N B M A
  have hdiff_sub : A \ A' ⊆ bad.biUnion fun m ↦ A.filter (· ∈ subcubeCell N B m) := fun a ha ↦ by
    obtain ⟨m, hm_box, ham⟩ := exists_mem_gridBox_subcubeCell hN_pos hB_pos
      (hA_sub (Finset.mem_sdiff.mp ha).1)
    exact Finset.mem_biUnion.mpr ⟨m, Finset.mem_sdiff.mpr
      ⟨mem_activeCells.mpr ⟨hm_box, a, (Finset.mem_sdiff.mp ha).1, ham⟩, fun hmM ↦
        (Finset.mem_sdiff.mp ha).2 (mem_cellFilter.mpr ⟨(Finset.mem_sdiff.mp ha).1, m, hmM, ham⟩)⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_sdiff.mp ha).1, ham⟩⟩
  have hdiff_real : ((A \ A').card : ℝ) ≤ δ * (A.card : ℝ) := by
    have h1 : ((A \ A').card : ℝ) ≤ ∑ m ∈ bad, ((A.filter (· ∈ subcubeCell N B m)).card : ℝ) := by
      exact_mod_cast (Finset.card_le_card hdiff_sub).trans Finset.card_biUnion_le
    have hB_ne : (B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2k_ne : (2 * (k : ℝ)) ^ d ≠ 0 := by positivity
    calc ((A \ A').card : ℝ) ≤ (bad.card : ℝ) * (2 * ((N : ℝ) / B)) ^ d := h1.trans
          ((Finset.sum_le_sum fun m _ ↦ card_filter_subcubeCell_le hB_pos hBN m A).trans (by simp))
      _ ≤ (α * (k : ℝ) ^ d * (B : ℝ) ^ d) * (2 * ((N : ℝ) / B)) ^ d :=
          mul_le_mul_of_nonneg_right hbad_real (by positivity)
      _ = α * (2 * (k : ℝ)) ^ d * (N : ℝ) ^ d := by
          rw [mul_pow, mul_pow, div_pow]; field_simp [hB_ne]
      _ ≤ (δ * ε / ((2 * (k : ℝ)) ^ d)) * (2 * (k : ℝ)) ^ d * (N : ℝ) ^ d := by
          gcongr; exact min_le_right _ _
      _ = δ * (ε * (N : ℝ) ^ d) := by field_simp [h2k_ne]
      _ ≤ δ * (A.card : ℝ) := mul_le_mul_of_nonneg_left hA_card hδ.le
  have hA'_card : (1 - δ) * (A.card : ℝ) ≤ (A'.card : ℝ) := by
    have hsp : ((A \ A').card : ℝ) + (A'.card : ℝ) = (A.card : ℝ) := by
      exact_mod_cast Finset.card_sdiff_add_card_eq_card (cellFilter_subset N B M A)
    linarith
  refine ⟨B, hB_pos, hB_le, M, fun m hm j ↦ Finset.mem_range.mp
    (Fintype.mem_piFinset.mp (mem_activeCells.mp (mem_goodCells.mp hm).1).1 j),
    hA'_card, fun m hmM x hx_closed ↦ ?_⟩
  obtain ⟨y, hyA, hy_par, hy_dist⟩ := subcubeCell_approx_of_all_children hk_pos hB_pos hN_pos
    hinv_k (fun r hr ↦ (mem_activeCells.mp ((mem_goodCells.mp hmM).2 r hr)).2) hx_closed
  exact ⟨y, mem_cellFilter.mpr ⟨hyA, m, hmM, hy_par⟩, hy_par, hy_dist⟩

/-- All-`N ≥ 1` discrete `(N / B)`-cube structural lemma. -/
theorem structural_dense_cube {d : ℕ} (hd : 1 ≤ d) {ε δ : ℝ} (hε : 0 < ε) (hδ : 0 < δ) :
    ∃ B₀ : ℕ, 1 ≤ B₀ ∧ ∀ N : ℕ, 1 ≤ N →
      ∀ A : Finset (Fin d → ℤ), A ⊆ latticeCube d N → ε * (N : ℝ) ^ d ≤ (A.card : ℝ) →
      ∃ B : ℕ, 1 ≤ B ∧ B ≤ B₀ ∧
      ∃ M : Finset (Fin d → ℕ), (∀ m ∈ M, ∀ j, m j < B) ∧
        (1 - δ) * (A.card : ℝ) ≤ (cellFilter N B M A).card ∧
        ∀ m ∈ M, ∀ x : Fin d → ℤ, x ∈ subcubeCell N B m →
          ∃ y ∈ cellFilter N B M A, y ∈ subcubeCell N B m ∧
            ∀ j, |(x j : ℝ) - (y j : ℝ)| ≤ δ * ((N : ℝ) / B) := by
  classical
  obtain ⟨B₀', N₀, hB₀', _, hlarge⟩ := structural_dense_cube_large hd hε hδ
  refine ⟨max B₀' N₀, hB₀'.trans (le_max_left _ _), fun N hN A hA_sub hA_card ↦ ?_⟩
  by_cases hN_large : N₀ ≤ N
  · obtain ⟨B, hB1, hB2, M, hM_lt, hA'_card, hdense⟩ := hlarge N hN_large A hA_sub hA_card
    exact ⟨B, hB1, hB2.trans (le_max_left _ _), M, hM_lt, hA'_card,
      fun m hm x hx ↦ hdense m hm (fun j ↦ (x j : ℝ)) fun j ↦ ⟨(hx j).1, (hx j).2.le⟩⟩
  · have hN_le : N ≤ max B₀' N₀ := (Nat.lt_of_not_le hN_large).le.trans (le_max_right _ _)
    let M : Finset (Fin d → ℕ) := (gridBox d N).filter fun m ↦ (fun j ↦ (m j : ℤ)) ∈ A
    have hM_lt : ∀ m ∈ M, ∀ j, m j < N := fun m hm j ↦
      Finset.mem_range.mp (Fintype.mem_piFinset.mp (Finset.mem_filter.mp hm).1 j)
    have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have hcell_eq : ∀ (m : Fin d → ℕ) (z : Fin d → ℤ),
        z ∈ subcubeCell N N m ↔ z = fun j ↦ (m j : ℤ) := fun m z ↦ by
      simp only [subcubeCell, Set.mem_ofPred_eq, div_self hN_ne, mul_one, funext_iff]
      exact forall_congr' fun j ↦ ⟨fun ⟨h1, h2⟩ ↦ by
        have h1' : (m j : ℤ) ≤ z j := by exact_mod_cast h1
        have h2' : z j < (m j : ℤ) + 1 := by exact_mod_cast h2
        omega, fun h ↦ by rw [h]; norm_num⟩
    have hA'_eq : cellFilter N N M A = A := by
      ext a; rw [mem_cellFilter]
      refine ⟨And.left, fun ha ↦ ⟨ha, fun j ↦ (a j).toNat, ?_, (hcell_eq _ a).mpr (by
        ext j; exact (Int.toNat_of_nonneg (Finset.mem_Ico.mp (Fintype.mem_piFinset.mp
          (hA_sub ha) j)).1).symm)⟩⟩
      have haj := fun j ↦ Finset.mem_Ico.mp (Fintype.mem_piFinset.mp (hA_sub ha) j)
      refine Finset.mem_filter.mpr ⟨Fintype.mem_piFinset.mpr fun j ↦ Finset.mem_range.mpr ?_, ?_⟩
      · exact_mod_cast (Int.toNat_of_nonneg (haj j).1).symm ▸ (haj j).2
      · convert ha using 1; ext j; exact Int.toNat_of_nonneg (haj j).1
    refine ⟨N, hN, hN_le, M, hM_lt, ?_, fun m hm x hx ↦ ⟨x, ?_, hx, fun j ↦ by
      simp [hN_ne, hδ.le]⟩⟩
    · rw [hA'_eq]; nlinarith [show (0 : ℝ) ≤ A.card from Nat.cast_nonneg _]
    · rw [hA'_eq]; exact ((hcell_eq m x).mp hx).symm ▸ (Finset.mem_filter.mp hm).2

end StructuralDenseCube

end Papers.arxiv_2311_09399
