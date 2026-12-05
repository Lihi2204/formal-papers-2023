module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ivan Kaygorodov, Dolores Martín Barquero,
   Cándido Martín González, "Conservative algebras of $2$-dimensional algebras, V",
   arXiv:2301.00388, https://arxiv.org/abs/2301.00388v1, DOI:
   https://doi.org/10.33048/semi.2025.22.039. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00388/README.md.
-/

public import PaperLib.Algebra.NonAssociative.MultiplicationAlgebra
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.Away.Basic
public import Mathlib.RingTheory.Polynomial.Quotient
public import Papers.arxiv_2301_00388.AutomorphismsW2Char3
public import Papers.arxiv_2301_00388.AutomorphismsW2FullChar2
public import Papers.arxiv_2301_00388.KantorAlgebras
public import Papers.arxiv_2301_00388.MultiplicationAlgebra
public import Papers.arxiv_2301_00388.MultiplicationW2FullChar2
public import Papers.arxiv_2301_00388.MultiplicationW2FullChar3
public import Papers.arxiv_2301_00388.W2FullLeftIdeals
public import TauCeti.RingTheory.Jacobson.NonUnital

import Mathlib.Algebra.Field.Rat
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.PrincipalIdealDomain
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Papers.arxiv_2301_00388.MultiplicationW2Full

/-!
# Compiled-TeX Errata Counterexamples

Machine-verified counterexamples on genuine mathematical carriers witnessing all statement and proof
discrepancies found in compiled `main.tex` (lines 110–2272), proved
under standard Lean axioms:

1. `main.tex:270–272` (Section 1 Lemma 1): non-monomial 3D `ℚ`-algebra with `basisTree b {0} = {0}`
   whose span `ℚ • b 0` is not a two-sided ideal.
2. `main.tex:305–313`: `IsSimple ℝ ℂ` with `FiniteDimensional ℝ ℂ` yet
   `Complex.conjAe.toLinearMap ∉ mulAlg ℝ ℂ` (`mulAlg ℝ ℂ ≠ ⊤`).
3. `main.tex:356` (Section 1 Theorem, char 3): `TauCeti.nonUnitalJacobson (ZMod 3) (mulAlg _ S2)`
   is nonzero (dimension 4, square-zero).
4. `main.tex:1449` (`\label{norbacne}` Case B): over `ZMod 2`, `finrank (mulAlg _ W2Full) = 52 ≠ 40`
   and `mulAlg (ZMod 2) (W2Full (ZMod 2)) ≇ₙₐ M_6(ZMod 2) × M_2(ZMod 2)`.
5. `main.tex:1603–1618`: over `ℤ`, `M = ℤ • (2, 3) ≤ Fin 2 → ℤ` extends to a
   basis `{(2, 3), (1, 1)}` and lies in `(2) e₀ ⊕ (3) e₁` (maximal ideals), yet `M ≠ ⊥`.
6. `main.tex:1621–1633`: nontrivial proper coordinate ideals `(2) ≤ ℤ` and `(X̄) ≤ ℚ[X]/(X^2)`.
7. `main.tex:1651`: `M = ⊤ ≤ (Fin 1 → ℚ)` has rank `k = n = 1` (refuting strict `k < n`).
8. `main.tex:1685–1692`: over `ℚ × ℚ` (`Invertible 2, 3`), a rank-4 free left ideal extending to a
   basis of `W(2)_{ℚ × ℚ}` distinct from `w2FullSpan03` and `w2FullSpan47`.
9. `main.tex:1722–1730` (`\label{lema30p}` proof): nilpotent `r = X̄ ≠ 0` in `ℚ[X]/(X^2)` yields
   `Subsingleton (Localization.Away r)`.
10. `main.tex:1863, 1887, 1911`: basis order `(e₁..e₆, e₅+e₈, e₆+e₇)` vs `{..., e₆+e₇, e₅+e₈}`
    breaks `\eqref{nlhba}` over `ZMod 2`.
11. `main.tex:1980–2000` (and line 1995): over `ZMod 3`, `W(2) / I₃` is not isomorphic to `W_2`.
-/

public section

namespace Papers.arxiv_2301_00388

open NonAssocAlgebra Polynomial

/-! ### 1. Section 1 counterexamples (`main.tex:270–272`, line 356) -/

section Section1Errata

/-- 3-dimensional non-associative `ℚ`-algebra with `e₀ * e₀ = e₁ + e₂` and all other basis
products `0`, serving as a non-monomial counterexample to Section 1 Lemma 1 (`main.tex:270–272`). -/
@[ext]
structure NonMonomialThreeDim where
  /-- Coordinate vector on `Fin 3`. -/
  toFun : Fin 3 → ℚ

namespace NonMonomialThreeDim

instance : Zero NonMonomialThreeDim where zero := ⟨0⟩
instance : Add NonMonomialThreeDim where add a b := ⟨a.toFun + b.toFun⟩
instance : Neg NonMonomialThreeDim where neg a := ⟨-a.toFun⟩
instance : Sub NonMonomialThreeDim where sub a b := ⟨a.toFun - b.toFun⟩
instance : SMul ℕ NonMonomialThreeDim where smul n a := ⟨n • a.toFun⟩
instance : SMul ℤ NonMonomialThreeDim where smul z a := ⟨z • a.toFun⟩
instance : SMul ℚ NonMonomialThreeDim where smul r a := ⟨r • a.toFun⟩

@[simp] theorem zero_toFun (i : Fin 3) : (0 : NonMonomialThreeDim).toFun i = 0 := (rfl)
@[simp] theorem add_toFun (a b : NonMonomialThreeDim) (i : Fin 3) :
    (a + b).toFun i = a.toFun i + b.toFun i := (rfl)
@[simp] theorem neg_toFun (a : NonMonomialThreeDim) (i : Fin 3) :
    (-a).toFun i = -a.toFun i := (rfl)
@[simp] theorem sub_toFun (a b : NonMonomialThreeDim) (i : Fin 3) :
    (a - b).toFun i = a.toFun i - b.toFun i := (rfl)
@[simp] theorem smul_toFun (r : ℚ) (a : NonMonomialThreeDim) (i : Fin 3) :
    (r • a).toFun i = r * a.toFun i := (rfl)

instance : AddCommGroup NonMonomialThreeDim where
  add_assoc _ _ _ := by ext i; simp [add_assoc]
  zero_add _ := by ext i; simp
  add_zero _ := by ext i; simp
  neg_add_cancel _ := by ext i; simp
  add_comm _ _ := by ext i; simp [add_comm]
  nsmul := (· • ·)
  nsmul_zero a := by ext i; exact zero_nsmul (a.toFun i)
  nsmul_succ n a := by ext i; exact succ_nsmul (a.toFun i) n
  zsmul := (· • ·)
  zsmul_zero' a := by ext i; exact zero_zsmul (a.toFun i)
  zsmul_succ' n a := by ext i; exact SubNegMonoid.zsmul_succ' n (a.toFun i)
  zsmul_neg' n a := by ext i; exact SubNegMonoid.zsmul_neg' n (a.toFun i)
  sub_eq_add_neg _ _ := by ext i; exact sub_eq_add_neg _ _

instance : Module ℚ NonMonomialThreeDim where
  one_smul _ := by ext i; simp
  mul_smul _ _ _ := by ext i; simp [mul_assoc]
  smul_zero _ := by ext i; simp
  smul_add _ _ _ := by ext i; simp [mul_add]
  add_smul _ _ _ := by ext i; simp [add_mul]
  zero_smul _ := by ext i; simp

instance : Mul NonMonomialThreeDim where
  mul a b := ⟨fun i ↦ if i = 0 then 0 else a.toFun 0 * b.toFun 0⟩

@[simp] theorem mul_toFun (a b : NonMonomialThreeDim) (i : Fin 3) :
    (a * b).toFun i = if i = 0 then 0 else a.toFun 0 * b.toFun 0 := (rfl)

instance : NonUnitalNonAssocRing NonMonomialThreeDim where
  zero_mul _ := by ext i; simp
  mul_zero _ := by ext i; simp
  left_distrib _ _ _ := by ext i; by_cases hi : i = 0 <;> simp [hi, mul_add]
  right_distrib _ _ _ := by ext i; by_cases hi : i = 0 <;> simp [hi, add_mul]

instance : SMulCommClass ℚ NonMonomialThreeDim NonMonomialThreeDim where
  smul_comm _ _ _ := by ext i; by_cases hi : i = 0 <;> simp [hi, mul_left_comm]

instance : IsScalarTower ℚ NonMonomialThreeDim NonMonomialThreeDim where
  smul_assoc _ _ _ := by ext i; by_cases hi : i = 0 <;> simp [hi, mul_assoc]

/-- Standard basis `(e₀, e₁, e₂)` of `NonMonomialThreeDim`. -/
noncomputable def basis : Module.Basis (Fin 3) ℚ NonMonomialThreeDim :=
  Module.Basis.ofEquivFun
    { toFun := fun x ↦ x.toFun
      invFun := fun f ↦ ⟨f⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }

@[simp] theorem basis_toFun (i j : Fin 3) :
    (basis i).toFun j = if i = j then 1 else 0 := by
  simp [basis, Pi.single_apply, eq_comm]

end NonMonomialThreeDim

/-- Counterexample to Section 1 Lemma 1 (`main.tex:270–272`) without monomial-basis hypotheses:
for `NonMonomialThreeDim`, `{0}` is a fixed point of `basisTree NonMonomialThreeDim.basis`, yet
`span ℚ {e₀}` is not a two-sided ideal. -/
theorem section1_lemma1_counterexample :
    let b := NonMonomialThreeDim.basis
    ¬ IsMonomialBasis b ∧
      basisTree b {0} = {0} ∧
      ¬ IsTwoSidedIdealSubmodule ℚ (Submodule.span ℚ (b '' {0})) := by
  intro b
  refine ⟨fun hm ↦ ?_, ?_, fun hid ↦ ?_⟩
  · rw [isMonomialBasis_def] at hm
    obtain ⟨c, k, h00⟩ := hm 0 0
    have h1 := congrArg (fun x : NonMonomialThreeDim ↦ x.toFun 1) h00
    have h2 := congrArg (fun x : NonMonomialThreeDim ↦ x.toFun 2) h00
    fin_cases k
    · simp [b] at h1
    · simp [b] at h2
    · simp [b] at h1
  · refine Set.Subset.antisymm (fun j hj ↦ ?_) (subset_basisTree b _)
    simp only [mem_basisTree_iff, Set.mem_singleton_iff] at hj
    rcases hj with ⟨_, rfl, hle⟩
    rw [basisLe_def] at hle
    rcases hle with ⟨T, hT, hTi⟩
    let U : Submodule ℚ NonMonomialThreeDim :=
      { carrier := {x | x.toFun 1 = x.toFun 2}
        zero_mem' := rfl
        add_mem' := fun {x y} hx hy ↦ by
          change x.toFun 1 = x.toFun 2 at hx
          change y.toFun 1 = y.toFun 2 at hy
          simp [hx, hy]
        smul_mem' := fun r x hx ↦ by
          change x.toFun 1 = x.toFun 2 at hx
          simp [hx] }
    have hU : IsTwoSidedIdealSubmodule ℚ U :=
      ⟨fun _ _ _ ↦ rfl, fun _ _ _ ↦ rfl⟩
    have hb0 : b 0 ∈ U := by change (b 0).toFun 1 = (b 0).toFun 2; simp [b]
    have hTU : b j ∈ U := hTi ▸ apply_mem_of_mem_unitalMulAlg hU hT hb0
    change (b j).toFun 1 = (b j).toFun 2 at hTU
    fin_cases j
    · rfl
    · simp [b] at hTU
    · simp [b] at hTU
  · have hmem : b 0 * b 0 ∈ Submodule.span ℚ (b '' {0}) :=
      hid.1 (b 0) (b 0) (Submodule.subset_span ⟨0, rfl, rfl⟩)
    simp only [Set.image_singleton] at hmem
    rcases Submodule.mem_span_singleton.mp hmem with ⟨c, hc⟩
    have h1 := congrArg (fun x : NonMonomialThreeDim ↦ x.toFun 1) hc
    simp [b] at h1

/-- Counterexample to Lemma `\label{caip}` (`main.tex:305–313`) when the ground field is not
algebraically closed and the simple algebra is not central: `ℂ` is a finite-dimensional simple
`ℝ`-algebra, yet `Complex.conjAe.toLinearMap ∉ mulAlg ℝ ℂ` (`mulAlg ℝ ℂ ≠ ⊤`). -/
theorem caip_counterexample_complex_over_real :
    NonAssocAlgebra.IsSimple ℝ ℂ ∧
      FiniteDimensional ℝ ℂ ∧
      Complex.conjAe.toLinearMap ∉ mulAlg ℝ ℂ ∧
      mulAlg ℝ ℂ ≠ ⊤ := by
  have hsimple : NonAssocAlgebra.IsSimple ℝ ℂ := by
    refine ⟨⟨1, 1, by simp⟩, fun I hI ↦ ?_⟩
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right; rw [eq_top_iff]; intro w _
      have hne : ∃ z ∈ I, z ≠ 0 := by
        by_contra h; push Not at h
        exact hbot (eq_bot_iff.mpr fun z hz ↦ (Submodule.mem_bot ℝ).mpr (h z hz))
      rcases hne with ⟨z, hzI, hz0⟩
      rw [show w = (w * z⁻¹) * z by field_simp [hz0]]
      exact hI.1 (w * z⁻¹) z hzI
  have hconj : Complex.conjAe.toLinearMap ∉ mulAlg ℝ ℂ := by
    intro hmem
    have hmulI : ∀ T ∈ mulAlg ℝ ℂ, ∀ z : ℂ, T (Complex.I * z) = Complex.I * T z := by
      intro T hT
      rw [mulAlg_def] at hT
      induction hT using NonUnitalAlgebra.adjoin_induction with
      | mem _ h =>
        rw [mem_mulGeneratorSet_iff] at h
        rcases h with ⟨a, rfl | rfl⟩ <;> intro z <;>
          simp only [LinearMap.mulLeft_apply, LinearMap.mulRight_apply] <;> ring
      | add _ _ _ _ ha hb => intro z; simp [ha z, hb z, mul_add]
      | zero => intro z; simp
      | mul S₁ S₂ _ _ ha hb =>
        intro z
        change S₁ (S₂ (Complex.I * z)) = Complex.I * S₁ (S₂ z)
        rw [hb z, ha]
      | smul r S _ ha =>
        intro z
        change (r • S) (Complex.I * z) = Complex.I * (r • S) z
        rw [LinearMap.smul_apply, LinearMap.smul_apply, ha z, Complex.real_smul, Complex.real_smul]
        ring
    have h1 := hmulI _ hmem 1
    simp only [AlgEquiv.toLinearMap_apply, mul_one, map_one, Complex.conjAe_coe,
      Complex.conj_I] at h1
    have hI2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -h1
    have hI0 : Complex.I = 0 := (mul_eq_zero.mp hI2).resolve_left (by norm_num)
    exact Complex.I_ne_zero hI0
  refine ⟨hsimple, inferInstance, hconj, fun htop ↦ hconj ?_⟩
  rw [htop]; exact NonUnitalAlgebra.mem_top

/-- Counterexample to `rad(M) = 0` at `main.tex:356` (Section 1 Theorem, char 3): for every field
`F` with `(3 : F) = 0`, `TauCeti.nonUnitalJacobson F (mulAlg F (S2 F))` is nonzero; specialized at
`ZMod 3`. -/
theorem s2_char3_jacobson_nonzero :
    ∃ T ∈ TauCeti.nonUnitalJacobson (ZMod 3) (mulAlg (ZMod 3) (S2 (ZMod 3))), T ≠ 0 := by
  obtain ⟨_, _, _, _, _, R, hdim4, _, hjac, _⟩ := s2_char3_structure (F := ZMod 3) rfl
  have hnt : Nontrivial R := by
    by_contra hsub; rw [not_nontrivial_iff_subsingleton] at hsub
    have h0 : Module.finrank (ZMod 3) R = 0 := Module.finrank_zero_of_subsingleton
    omega
  obtain ⟨T, hT0⟩ := exists_ne (0 : R)
  exact ⟨T.1, (hjac T.1).mpr T.2, fun h ↦ hT0 (Subtype.ext h)⟩

end Section1Errata

/-! ### 2. `W(2)` multiplication algebra char 2 discrepancy (`main.tex:1449`) -/

section W2FullChar2MulErrata

/-- Counterexample to `M(W(2)) ≅ M_6(F) × M_2(F)` in Theorem `\label{norbacne}` Case (B)
(`main.tex:1449`): over `ZMod 2`, `M(W(2))` has dimension `52 ≠ 40` and is not isomorphic to
`Matrix (Fin 6) (Fin 6) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)`. -/
theorem w2Full_char2_mulAlg_not_iso_prod :
    Module.finrank (ZMod 2) (mulAlg (ZMod 2) (W2Full (ZMod 2))) = 52 ∧
      Module.finrank (ZMod 2)
        (Matrix (Fin 6) (Fin 6) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) = 40 ∧
      ¬ Nonempty (mulAlg (ZMod 2) (W2Full (ZMod 2)) ≃ₙₐ[ZMod 2]
        Matrix (Fin 6) (Fin 6) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) := by
  have h52 : Module.finrank (ZMod 2) (mulAlg (ZMod 2) (W2Full (ZMod 2))) = 52 :=
    (w2Full_char2_structure (F := ZMod 2) rfl).2.2.2.2.2.1
  have h40 : Module.finrank (ZMod 2)
      (Matrix (Fin 6) (Fin 6) (ZMod 2) × Matrix (Fin 2) (Fin 2) (ZMod 2)) = 40 := by
    rw [Module.finrank_prod, Module.finrank_matrix, Module.finrank_matrix,
      Fintype.card_fin, Fintype.card_fin, Module.finrank_self]
  refine ⟨h52, h40, fun ⟨e⟩ ↦ ?_⟩
  have heq := (toLinearEquiv e).finrank_eq
  omega

end W2FullChar2MulErrata

/-! ### 3. Rank/basis & left-ideal counterexamples (`main.tex:1603–1730`) -/

section LeftIdealErrata

private noncomputable def zBasis23 : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) :=
  (Pi.basisFun ℤ (Fin 2)).map
    { toFun := fun x ↦ ![2 * x 0 + x 1, 3 * x 0 + x 1]
      invFun := fun y ↦ ![-y 0 + y 1, 3 * y 0 - 2 * y 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp <;> ring
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring }

private lemma zBasis23_zero : zBasis23 0 = ![2, 3] := by
  ext i; fin_cases i <;> simp [zBasis23]

/-- Counterexample to `\label{monkey}` (`main.tex:1603–1618`) and its improper-ideal variant
(`main.tex:1617`): over `ℤ`, `M = ℤ • (2, 3) ≤ (Fin 2 → ℤ)` extends to the basis
`{(2, 3), (1, 1)}` and lies in `(2) e₀ ⊕ (3) e₁` (with both `(2)` and `(3)` maximal), yet
`M ≠ ⊥`. -/
theorem monkey_counterexample_int :
    let e : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
    let M : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {![2, 3]}
    let m : Fin 2 → Ideal ℤ := ![Ideal.span {(2 : ℤ)}, Ideal.span {(3 : ℤ)}]
    (∀ i : Fin 2, (m i).IsMaximal) ∧
      (∃ (u : Module.Basis (Fin 1) ℤ M) (v : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ)),
        ∀ i : Fin 1, v (Fin.castLE (by omega) i) = (u i : Fin 2 → ℤ)) ∧
      (∀ x ∈ M, ∀ i : Fin 2, e.repr x i ∈ m i) ∧
      M ≠ ⊥ := by
  intro e M m
  have hm0 : (Ideal.span {(2 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (2 : ℤ).natAbs)).irreducible
  have hm1 : (Ideal.span {(3 : ℤ)}).IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible
      (Int.prime_iff_natAbs_prime.mpr (by decide : Nat.Prime (3 : ℤ).natAbs)).irreducible
  have hli : LinearIndependent ℤ (fun _ : Fin 1 ↦ zBasis23 0) :=
    zBasis23.linearIndependent.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) fun _ _ _ ↦ Subsingleton.elim _ _
  let u0 : Module.Basis (Fin 1) ℤ (Submodule.span ℤ (Set.range fun _ : Fin 1 ↦ zBasis23 0)) :=
    Module.Basis.span hli
  have hsp : Submodule.span ℤ (Set.range fun _ : Fin 1 ↦ zBasis23 0) = M := by
    rw [zBasis23_zero]; simp [M]
  let u : Module.Basis (Fin 1) ℤ M := u0.map (LinearEquiv.ofEq _ _ hsp)
  refine ⟨fun i ↦ by fin_cases i; exacts [hm0, hm1], ⟨u, zBasis23, fun i ↦ ?_⟩, ?_, ?_⟩
  · fin_cases i
    change zBasis23 0 = ((Module.Basis.span hli 0 : _) : Fin 2 → ℤ)
    rw [Module.Basis.span_apply]
  · intro x hx i
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    fin_cases i
    · change (c • ![2, 3] : Fin 2 → ℤ) 0 ∈ Ideal.span {(2 : ℤ)}
      rw [Pi.smul_apply, Matrix.cons_val_zero, smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
    · change (c • ![2, 3] : Fin 2 → ℤ) 1 ∈ Ideal.span {(3 : ℤ)}
      rw [Pi.smul_apply, Matrix.cons_val_one, smul_eq_mul, mul_comm]
      exact Ideal.mul_mem_right c _ (Ideal.subset_span rfl)
  · intro hbot
    have h0 : (![2, 3] : Fin 2 → ℤ) ∈ (⊥ : Submodule ℤ (Fin 2 → ℤ)) :=
      hbot ▸ Submodule.subset_span rfl
    have h2 : (2 : ℤ) = 0 := congrFun ((Submodule.mem_bot ℤ).mp h0) 0
    omega

/-- Counterexample (a) to the coordinate-ideal Lemma at `main.tex:1621–1633`: over `ℤ`,
`M = ℤ • (2, 3) ≤ Fin 2 → ℤ` extends to a basis `{(2, 3), (1, 1)}`, yet its 0-th coordinate
ideal `Ideal.span {2}` is neither `⊥` nor `⊤`. -/
theorem coord_ideal_counterexample_int :
    let e : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ) := Pi.basisFun ℤ (Fin 2)
    let M : Submodule ℤ (Fin 2 → ℤ) := Submodule.span ℤ {![2, 3]}
    (∃ (u : Module.Basis (Fin 1) ℤ M) (v : Module.Basis (Fin 2) ℤ (Fin 2 → ℤ)),
      ∀ i : Fin 1, v (Fin.castLE (by omega) i) = (u i : Fin 2 → ℤ)) ∧
      Submodule.map (e.coord 0) M ≠ ⊥ ∧ Submodule.map (e.coord 0) M ≠ ⊤ := by
  intro e M
  have hli : LinearIndependent ℤ (fun _ : Fin 1 ↦ zBasis23 0) :=
    zBasis23.linearIndependent.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) fun _ _ _ ↦ Subsingleton.elim _ _
  let u : Module.Basis (Fin 1) ℤ M :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ (by rw [zBasis23_zero]; simp [M]))
  refine ⟨⟨u, zBasis23, fun i ↦ ?_⟩, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · fin_cases i
    change zBasis23 0 = ((Module.Basis.span hli 0 : _) : Fin 2 → ℤ)
    rw [Module.Basis.span_apply]
  · have h2 : (2 : ℤ) ∈ (⊥ : Ideal ℤ) := hbot ▸
      ⟨![2, 3], Submodule.subset_span rfl, by simp [e]⟩
    rw [Submodule.mem_bot] at h2; omega
  · have h1 : (1 : ℤ) ∈ Submodule.map (e.coord 0) M := htop ▸ Submodule.mem_top
    rcases Submodule.mem_map.mp h1 with ⟨x, hx, hx1⟩
    rcases Submodule.mem_span_singleton.mp hx with ⟨c, rfl⟩
    simp [e] at hx1
    omega

private abbrev RatModXSq := ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}

private noncomputable def xBar : RatModXSq :=
  Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}) Polynomial.X

private lemma xBar_sq : xBar ^ 2 = 0 := by
  change Ideal.Quotient.mk _ (Polynomial.X ^ 2) = 0
  rw [Ideal.Quotient.eq_zero_iff_mem]
  exact Ideal.subset_span rfl

private lemma xBar_ne_zero : xBar ≠ 0 := by
  intro h
  change Ideal.Quotient.mk _ Polynomial.X = 0 at h
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton] at h
  rcases h with ⟨q, hq⟩
  rw [sq, mul_assoc] at hq
  have h1 := congrArg (fun p : ℚ[X] ↦ p.coeff 1) hq
  simp at h1

private noncomputable def ratModBasis : Module.Basis (Fin 2) RatModXSq (Fin 2 → RatModXSq) :=
  (Pi.basisFun RatModXSq (Fin 2)).map
    { toFun := fun x ↦ ![xBar * x 0 + x 1, x 0]
      invFun := fun y ↦ ![y 1, y 0 - xBar * y 1]
      left_inv := fun x ↦ by ext i; fin_cases i <;> simp
      right_inv := fun y ↦ by ext i; fin_cases i <;> simp
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp; ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp; ring }

private lemma ratModBasis_zero : ratModBasis 0 = ![xBar, 1] := by
  ext i; fin_cases i <;> simp [ratModBasis]

/-- Counterexample (b) to the coordinate-ideal Lemma at `main.tex:1621–1633` over the local
`ℚ`-algebra `R = ℚ[X]/(X^2)` (where `2, 3 ∈ Rˣ`): `M = R • (X̄, 1) ≤ Fin 2 → R` extends to a basis
`{(X̄, 1), (1, 0)}`, yet its 0-th coordinate ideal `Ideal.span {X̄}` is neither `⊥` nor `⊤`. -/
theorem coord_ideal_counterexample_ratModXSq :
    let R := ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
    let xBar : R := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}) Polynomial.X
    let e : Module.Basis (Fin 2) R (Fin 2 → R) := Pi.basisFun R (Fin 2)
    let M : Submodule R (Fin 2 → R) := Submodule.span R {![xBar, 1]}
    IsUnit (2 : R) ∧ IsUnit (3 : R) ∧
      (∃ (u : Module.Basis (Fin 1) R M) (v : Module.Basis (Fin 2) R (Fin 2 → R)),
        ∀ i : Fin 1, v (Fin.castLE (by omega) i) = (u i : Fin 2 → R)) ∧
      Submodule.map (e.coord 0) M ≠ ⊥ ∧ Submodule.map (e.coord 0) M ≠ ⊤ := by
  intro R xBar e M
  dsimp only [R, xBar]
  have hu2 : IsUnit (2 : RatModXSq) := by
    simpa [map_ofNat] using (IsUnit.mk0 (2 : ℚ) (by norm_num)).map (algebraMap ℚ RatModXSq)
  have hu3 : IsUnit (3 : RatModXSq) := by
    simpa [map_ofNat] using (IsUnit.mk0 (3 : ℚ) (by norm_num)).map (algebraMap ℚ RatModXSq)
  have hli : LinearIndependent RatModXSq (fun _ : Fin 1 ↦ ratModBasis 0) :=
    ratModBasis.linearIndependent.comp (fun _ : Fin 1 ↦ (0 : Fin 2)) fun _ _ _ ↦
      Subsingleton.elim _ _
  have hsp : Submodule.span RatModXSq (Set.range fun _ : Fin 1 ↦ ratModBasis 0) = M := by
    change Submodule.span RatModXSq (Set.range fun _ : Fin 1 ↦ ratModBasis 0) =
      Submodule.span RatModXSq {![Papers.arxiv_2301_00388.xBar, 1]}
    rw [ratModBasis_zero]; simp
  let u : Module.Basis (Fin 1) RatModXSq M :=
    (Module.Basis.span hli).map (LinearEquiv.ofEq _ _ hsp)
  refine ⟨hu2, hu3, ⟨u, ratModBasis, fun i ↦ ?_⟩, fun hbot ↦ ?_, fun htop ↦ ?_⟩
  · fin_cases i
    change ratModBasis 0 = ((Module.Basis.span hli 0 : _) : Fin 2 → RatModXSq)
    rw [Module.Basis.span_apply]
  · have hx : Papers.arxiv_2301_00388.xBar ∈ (⊥ : Ideal RatModXSq) := hbot ▸
      ⟨![Papers.arxiv_2301_00388.xBar, 1], Submodule.subset_span rfl, by simp [e]⟩
    exact xBar_ne_zero ((Submodule.mem_bot RatModXSq).mp hx)
  · have h1 : (1 : RatModXSq) ∈ Submodule.map (e.coord 0) M := htop ▸ Submodule.mem_top
    rcases Submodule.mem_map.mp h1 with ⟨y, hy, hy1⟩
    rcases Submodule.mem_span_singleton.mp hy with ⟨c, rfl⟩
    let c' : RatModXSq := c
    have hy1' : c' * Papers.arxiv_2301_00388.xBar = 1 := by
      simpa [e] using
        (show (e.coord 0) (c' • ![Papers.arxiv_2301_00388.xBar, 1]) = 1 from hy1)
    have hx0 : Papers.arxiv_2301_00388.xBar = 0 := by
      calc Papers.arxiv_2301_00388.xBar
          = (c' * Papers.arxiv_2301_00388.xBar) *
              Papers.arxiv_2301_00388.xBar := by rw [hy1', one_mul]
        _ = c' * Papers.arxiv_2301_00388.xBar ^ 2 := by ring
        _ = 0 := by rw [xBar_sq, mul_zero]
    exact xBar_ne_zero hx0

/-- Counterexample to the strict inequality `k < n` at `main.tex:1651` (equality `k = n = 1` holds
for `M = ⊤ ≤ Fin 1 → ℚ`). -/
theorem strong_rank_equality_counterexample :
    ∃ (k n : ℕ) (M : Submodule ℚ (Fin n → ℚ)) (_ : Module.Basis (Fin k) ℚ M), ¬ k < n :=
  ⟨1, 1, ⊤, (Pi.basisFun ℚ (Fin 1)).map Submodule.topEquiv.symm, by omega⟩

private noncomputable instance : Invertible (2 : ℚ × ℚ) :=
  ⟨((2 : ℚ)⁻¹, (2 : ℚ)⁻¹), by ext <;> norm_num, by ext <;> norm_num⟩

private noncomputable instance : Invertible (3 : ℚ × ℚ) :=
  ⟨((3 : ℚ)⁻¹, (3 : ℚ)⁻¹), by ext <;> norm_num, by ext <;> norm_num⟩

private noncomputable def prodSwapEquiv : W2Full (ℚ × ℚ) ≃ₗ[ℚ × ℚ] W2Full (ℚ × ℚ) where
  toFun x := ⟨fun k ↦ if hk : k.1 < 4
    then ((x.toFun k).1, (x.toFun ⟨k.1 + 4, by omega⟩).2)
    else ((x.toFun k).1, (x.toFun ⟨k.1 - 4, by omega⟩).2)⟩
  invFun x := ⟨fun k ↦ if hk : k.1 < 4
    then ((x.toFun k).1, (x.toFun ⟨k.1 + 4, by omega⟩).2)
    else ((x.toFun k).1, (x.toFun ⟨k.1 - 4, by omega⟩).2)⟩
  left_inv x := by apply w2Full_ext8 <;> ext <;> rfl
  right_inv x := by apply w2Full_ext8 <;> ext <;> rfl
  map_add' x y := by apply w2Full_ext8 <;> ext <;> simp
  map_smul' r x := by apply w2Full_ext8 <;> ext <;> simp

private lemma prodSwapBasis_apply (i : Fin 4) :
    prodSwapEquiv (w2FullBasis (ℚ × ℚ) (Fin.castAdd 4 i)) =
      ((1, 0) : ℚ × ℚ) • w2FullBasis (ℚ × ℚ) (Fin.castAdd 4 i) +
        ((0, 1) : ℚ × ℚ) • w2FullBasis (ℚ × ℚ) (Fin.natAdd 4 i) := by
  fin_cases i <;> apply w2Full_ext8 <;> simp [prodSwapEquiv, Prod.ext_iff]

/-- Counterexample to the Corollary to Lemma `\label{lema30}` (`main.tex:1685–1692`) over
`R = ℚ × ℚ` (`1/2, 1/3 ∈ R`): `I = (1, 0) • w2FullSpan03 ⊔ (0, 1) • w2FullSpan47` is a rank-4
free left ideal of `W(2)_{ℚ × ℚ}` whose basis extends to a basis of `W(2)_{ℚ × ℚ}`, yet
`I ≠ w2FullSpan03 (ℚ × ℚ)` and `I ≠ w2FullSpan47 (ℚ × ℚ)`. -/
theorem w2Full_rank4_leftIdeal_counterexample_prod :
    ∃ I : Submodule (ℚ × ℚ) (W2Full (ℚ × ℚ)),
      IsLeftIdealSubmodule (ℚ × ℚ) I ∧
      (∃ (u : Module.Basis (Fin 4) (ℚ × ℚ) I)
        (v : Module.Basis (Fin 8) (ℚ × ℚ) (W2Full (ℚ × ℚ))),
        ∀ i : Fin 4, v (Fin.castAdd 4 i) = (u i : W2Full (ℚ × ℚ))) ∧
      I ≠ w2FullSpan03 (ℚ × ℚ) ∧
      I ≠ w2FullSpan47 (ℚ × ℚ) := by
  let v : Module.Basis (Fin 8) (ℚ × ℚ) (W2Full (ℚ × ℚ)) :=
    (w2FullBasis (ℚ × ℚ)).map prodSwapEquiv
  let I : Submodule (ℚ × ℚ) (W2Full (ℚ × ℚ)) :=
    Submodule.span (ℚ × ℚ) (Set.range fun i : Fin 4 ↦ v (Fin.castAdd 4 i))
  have hli : LinearIndependent (ℚ × ℚ) (fun i : Fin 4 ↦ v (Fin.castAdd 4 i)) :=
    v.linearIndependent.comp (Fin.castAdd 4) (Fin.castAdd_injective 4 4)
  let u : Module.Basis (Fin 4) (ℚ × ℚ) I := Module.Basis.span hli
  have hv0 : v 0 =
      ((1, 0) : ℚ × ℚ) • w2FullBasis (ℚ × ℚ) 0 + ((0, 1) : ℚ × ℚ) • w2FullBasis (ℚ × ℚ) 4 :=
    prodSwapBasis_apply 0
  have hI_mem : ∀ x ∈ I, ∀ i : Fin 4,
      (x.toFun (Fin.castAdd 4 i)).2 = 0 ∧ (x.toFun (Fin.natAdd 4 i)).1 = 0 := by
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h =>
      rcases h with ⟨j, rfl⟩
      intro i
      change ((prodSwapEquiv (w2FullBasis (ℚ × ℚ) (Fin.castAdd 4 j))).toFun _).2 = 0 ∧
        ((prodSwapEquiv (w2FullBasis (ℚ × ℚ) (Fin.castAdd 4 j))).toFun _).1 = 0
      fin_cases j <;> fin_cases i <;> simp [prodSwapEquiv]
    | zero => intro i; simp
    | add _ _ _ _ ha hb =>
      intro i
      exact ⟨by rw [W2Full.add_toFun, Prod.snd_add, (ha i).1, (hb i).1, add_zero],
        by rw [W2Full.add_toFun, Prod.fst_add, (ha i).2, (hb i).2, add_zero]⟩
    | smul r _ _ ha =>
      intro i
      exact ⟨by rw [W2Full.smul_toFun, Prod.snd_mul, (ha i).1, mul_zero],
        by rw [W2Full.smul_toFun, Prod.fst_mul, (ha i).2, mul_zero]⟩
  have hI_of : ∀ x : W2Full (ℚ × ℚ),
      (∀ i : Fin 4, (x.toFun (Fin.castAdd 4 i)).2 = 0 ∧ (x.toFun (Fin.natAdd 4 i)).1 = 0) →
      x ∈ I := by
    intro x hx
    let c : Fin 4 → ℚ × ℚ := fun i ↦
      ((x.toFun (Fin.castAdd 4 i)).1, (x.toFun (Fin.natAdd 4 i)).2)
    have hfull : x = ∑ k : Fin 8, x.toFun k • w2FullBasis (ℚ × ℚ) k := by
      conv_lhs => rw [← (w2FullBasis (ℚ × ℚ)).sum_repr x]
      simp
    have hsum : x = ∑ i : Fin 4, c i • v (Fin.castAdd 4 i) := by
      conv_lhs => rw [hfull, Fin.sum_univ_add (a := 4) (b := 4), ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hfst : x.toFun (Fin.castAdd 4 i) = c i * ((1, 0) : ℚ × ℚ) :=
        Prod.ext (by simp [c]) (by simpa [c] using (hx i).1)
      have hsnd : x.toFun (Fin.natAdd 4 i) = c i * ((0, 1) : ℚ × ℚ) :=
        Prod.ext (by simpa [c] using (hx i).2) (by simp [c])
      conv_lhs => rw [hfst, hsnd, mul_smul, mul_smul, ← smul_add]
      congr 1
      simpa [v] using (prodSwapBasis_apply i).symm
    rw [hsum]
    exact Submodule.sum_mem _ fun i _ ↦ Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)
  refine ⟨I, fun a x hx ↦ hI_of (a * x) fun i ↦ ?_, ⟨u, v, fun i ↦ ?_⟩, fun h03 ↦ ?_,
    fun h47 ↦ ?_⟩
  · have h02 : (x.toFun 0).2 = 0 := (hI_mem x hx 0).1
    have h12 : (x.toFun 1).2 = 0 := (hI_mem x hx 1).1
    have h22 : (x.toFun 2).2 = 0 := (hI_mem x hx 2).1
    have h32 : (x.toFun 3).2 = 0 := (hI_mem x hx 3).1
    have h41 : (x.toFun 4).1 = 0 := (hI_mem x hx 0).2
    have h51 : (x.toFun 5).1 = 0 := (hI_mem x hx 1).2
    have h61 : (x.toFun 6).1 = 0 := (hI_mem x hx 2).2
    have h71 : (x.toFun 7).1 = 0 := (hI_mem x hx 3).2
    fin_cases i <;> constructor
    · simp [h02, h12, h22]
    · simp [h41, h51]
    · simp [h02, h12]
    · simp [h41, h51]
    · simp [h02, h22, h32]
    · simp [h61, h71]
    · simp [h22, h32]
    · simp [h61, h71]
  · change v (Fin.castAdd 4 i) = ((Module.Basis.span hli i : _) : W2Full (ℚ × ℚ))
    rw [Module.Basis.span_apply]
  · have hv0_in : v 0 ∈ w2FullSpan03 (ℚ × ℚ) := h03 ▸ Submodule.subset_span ⟨0, rfl⟩
    have h4 := congrArg Prod.snd ((mem_w2FullSpan03_iff (v 0)).mp hv0_in 0)
    rw [hv0] at h4; simp at h4
  · have hv0_in : v 0 ∈ w2FullSpan47 (ℚ × ℚ) := h47 ▸ Submodule.subset_span ⟨0, rfl⟩
    have h0 := congrArg Prod.fst ((mem_w2FullSpan47_iff (v 0)).mp hv0_in 0)
    rw [hv0] at h0; simp at h0

/-- Counterexample to the localization proof step in Lemma `\label{lema30p}` (`main.tex:1722–1730`):
in `R = ℚ[X]/(X^2)` (where `2, 3 ∈ Rˣ`), the nonzero nilpotent element `r = X̄` satisfies `r ≠ 0`,
yet `Localization.Away r` is the zero ring (`Subsingleton`), so `4 ≤ 2` does not follow from
`R_r`-dimensions. -/
theorem lema30p_localization_counterexample :
    let R := ℚ[X] ⧸ Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}
    let xBar : R := Ideal.Quotient.mk (Ideal.span {(Polynomial.X : ℚ[X]) ^ 2}) Polynomial.X
    IsUnit (2 : R) ∧ IsUnit (3 : R) ∧
      xBar ≠ 0 ∧ Subsingleton (Localization.Away xBar) := by
  intro R xBar
  dsimp only [R, xBar]
  have hu2 : IsUnit (2 : RatModXSq) := by
    simpa [map_ofNat] using (IsUnit.mk0 (2 : ℚ) (by norm_num)).map (algebraMap ℚ RatModXSq)
  have hu3 : IsUnit (3 : RatModXSq) := by
    simpa [map_ofNat] using (IsUnit.mk0 (3 : ℚ) (by norm_num)).map (algebraMap ℚ RatModXSq)
  exact ⟨hu2, hu3, xBar_ne_zero,
    IsLocalization.subsingleton
      (S := Localization.Away Papers.arxiv_2301_00388.xBar)
      (M := Submonoid.powers Papers.arxiv_2301_00388.xBar) ⟨2, xBar_sq⟩⟩

end LeftIdealErrata

/-! ### 4. Characteristic 2 & 3 `W(2)` counterexamples (`main.tex:1863–1911`, `1980–2000`) -/

section Char23Errata

/-- Counterexample showing the basis-order discrepancy between `main.tex:1863`
(`f₁ = e₅ + e₈, f₂ = e₆ + e₇`, order `{e₁..e₆, f₁, f₂}` at lines 1887, 1911) and `main.tex:1864`
(`{e₁..e₆, e₆+e₇, e₅+e₈}`, matching `\eqref{nlhba}`): over `ZMod 2`,
`θ = w2FullChar2Aut (ZMod 2) rfl 1 0 1 1` matches `\eqref{nlhba}` on `w2FullChar2NlBasis` but not
on the `(f₁, f₂)`-ordered basis. -/
theorem w2Full_char2_swapped_basis_counterexample :
    let θ := w2FullChar2Aut (ZMod 2) rfl 1 0 1 1
    let bSwapped := (w2FullChar2NlBasis (ZMod 2)).reindex (Equiv.swap (6 : Fin 8) 7)
    bSwapped 6 = w2FullBasis (ZMod 2) 4 + w2FullBasis (ZMod 2) 7 ∧
      bSwapped 7 = w2FullBasis (ZMod 2) 5 + w2FullBasis (ZMod 2) 6 ∧
      θ.rowMat (w2FullChar2NlBasis (ZMod 2)) = w2FullChar2AutMat (ZMod 2) 1 0 1 1 ∧
      θ.rowMat bSwapped ≠ w2FullChar2AutMat (ZMod 2) 1 0 1 1 := by
  intro θ bSwapped
  have hb6 : bSwapped 6 = w2FullBasis (ZMod 2) 4 + w2FullBasis (ZMod 2) 7 := by
    simp [bSwapped, Module.Basis.reindex_apply, w2FullChar2NlBasis_apply]
  have hb7 : bSwapped 7 = w2FullBasis (ZMod 2) 5 + w2FullBasis (ZMod 2) 6 := by
    simp [bSwapped, Module.Basis.reindex_apply, w2FullChar2NlBasis_apply]
  refine ⟨hb6, hb7, w2FullChar2Aut_rowMat rfl 1 0 1 1, fun h ↦ ?_⟩
  have h47 := congrFun (congrFun h 4) 7
  have he47 : (θ.rowMat bSwapped) 4 7 = 0 := by
    rw [NonUnitalAlgAut.rowMat_apply]
    change (bSwapped.repr (θ (bSwapped 4))) 7 = 0
    have h4 : bSwapped 4 = w2FullChar2NlBasis (ZMod 2) 4 := by
      rw [Module.Basis.reindex_apply, Equiv.symm_swap,
        Equiv.swap_apply_of_ne_of_ne (by decide) (by decide)]
    have hrep : bSwapped.repr (θ (w2FullChar2NlBasis (ZMod 2) 4)) 7 =
        (w2FullChar2NlBasis (ZMod 2)).repr (θ (w2FullChar2NlBasis (ZMod 2) 4)) 6 := by
      rw [Module.Basis.repr_reindex_apply, Equiv.symm_swap, Equiv.swap_apply_right]
    rw [h4, hrep, ← NonUnitalAlgAut.rowMat_apply, w2FullChar2Aut_rowMat]
    simp
  rw [he47, w2FullChar2AutMat_apply] at h47
  revert h47; decide

/-- Counterexample showing `W(2) / I₃ ≇ W₂` and the quotient table discrepancy in characteristic 3
(`main.tex:1980–2000`, line 1995): over `ZMod 3`, `(1)` `e₈ * e₁ = 0 ∉ e₁ + I₃` (refuting
`f₅ * f₁ = f₁` at `main.tex:1994`), `(2)` `(2 e₇) * e₈ = 2 e₇` (fixing `2 e₆` at `main.tex:1995`),
and `(3)` no `ZMod 3`-linear equivalence `(W2Full (ZMod 3) ⧸ w2FullChar3Ideal (ZMod 3)) ≃ₗ W2`
preserves coset multiplication. -/
theorem w2Full_char3_quotient_not_iso_w2 :
    w2FullBasis (ZMod 3) 7 * w2FullBasis (ZMod 3) 0 = 0 ∧
      w2FullBasis (ZMod 3) 0 ∉ w2FullChar3Ideal (ZMod 3) ∧
      ((2 : ZMod 3) • w2FullBasis (ZMod 3) 6) * w2FullBasis (ZMod 3) 7 =
        (2 : ZMod 3) • w2FullBasis (ZMod 3) 6 ∧
      ∀ e : (W2Full (ZMod 3) ⧸ w2FullChar3Ideal (ZMod 3)) ≃ₗ[ZMod 3] W2 (ZMod 3),
        ¬ (∀ x y : W2Full (ZMod 3),
          e (Submodule.Quotient.mk (x * y)) =
            e (Submodule.Quotient.mk x) * e (Submodule.Quotient.mk y)) := by
  refine ⟨by apply w2Full_ext8 <;> simp, fun h ↦ ?_, by apply w2Full_ext8 <;> simp, ?_⟩
  · have hc := ((mem_w2FullChar3Ideal_iff (w2FullBasis (ZMod 3) 0)).mp h).2.2.2.2.1
    simp at hc
  · intro e he
    let z := e.symm (w2Basis (ZMod 3) 1)
    obtain ⟨w, hw⟩ := Submodule.Quotient.mk_surjective _ z
    have hp : ∀ i : Fin 8, ∃ p q : W2Full (ZMod 3), w2FullBasis (ZMod 3) i = p * q := by
      intro i; fin_cases i
      · exact ⟨-w2FullBasis (ZMod 3) 0, w2FullBasis (ZMod 3) 0, by apply w2Full_ext8 <;> simp⟩
      · exact ⟨w2FullBasis (ZMod 3) 7, w2FullBasis (ZMod 3) 1, by apply w2Full_ext8 <;> simp⟩
      · exact ⟨w2FullBasis (ZMod 3) 0, w2FullBasis (ZMod 3) 2, by apply w2Full_ext8 <;> simp⟩
      · refine ⟨w2FullBasis (ZMod 3) 7, w2FullBasis (ZMod 3) 3, ?_⟩
        apply w2Full_ext8
        · simp
        · simp
        · simp
        · simp only [Fin.reduceFinMk, Fin.isValue, w2FullBasis_toFun, ↓reduceIte,
            W2Full.mul_toFun_three, Fin.reduceEq, mul_one, mul_zero, sub_self, add_zero,
            zero_sub]
          decide
        · simp
        · simp
        · simp
        · simp
      · exact ⟨-w2FullBasis (ZMod 3) 0, w2FullBasis (ZMod 3) 4, by apply w2Full_ext8 <;> simp⟩
      · exact ⟨w2FullBasis (ZMod 3) 0, w2FullBasis (ZMod 3) 5, by apply w2Full_ext8 <;> simp⟩
      · exact ⟨w2FullBasis (ZMod 3) 0, w2FullBasis (ZMod 3) 6, by apply w2Full_ext8 <;> simp⟩
      · exact ⟨-w2FullBasis (ZMod 3) 0, w2FullBasis (ZMod 3) 7, by apply w2Full_ext8 <;> simp⟩
    choose p q hpq using hp
    have hwsum : w = ∑ i : Fin 8, w.toFun i • (p i * q i) := by
      conv_lhs =>
        rw [← (w2FullBasis (ZMod 3)).sum_repr w]
        simp only [w2FullBasis_repr]
      exact Finset.sum_congr rfl fun i _ ↦ by rw [hpq i]
    have hq_eq : (Submodule.Quotient.mk w :
        W2Full (ZMod 3) ⧸ w2FullChar3Ideal (ZMod 3)) =
        ∑ i : Fin 8, w.toFun i • Submodule.Quotient.mk (p i * q i) := by
      change (w2FullChar3Ideal (ZMod 3)).mkQ w =
        ∑ i : Fin 8, w.toFun i • (w2FullChar3Ideal (ZMod 3)).mkQ (p i * q i)
      conv_lhs => rw [hwsum, map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ map_smul _ _ _
    have hmem : w2Basis (ZMod 3) 1 ∈ w2Char3SquareSubmodule (ZMod 3) := by
      rw [show w2Basis (ZMod 3) 1 = e z from (e.apply_symm_apply _).symm, ← hw, hq_eq, map_sum]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      rw [map_smul, he]
      exact Submodule.smul_mem _ _ (w2_mul_mem_char3Square rfl _ _)
    have h1 := ((mem_w2Char3SquareSubmodule_iff (R := ZMod 3)).mp hmem).1
    simp at h1

end Char23Errata

end Papers.arxiv_2301_00388
