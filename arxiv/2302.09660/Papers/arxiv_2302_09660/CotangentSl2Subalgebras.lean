module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ilham Ait Brik, Mohamed Boucetta, "On the
   Existence and Properties of Left Invariant $k$-Symplectic Structures on Lie Groups with
   Bi-Invariant Pseudo-Riemannian Metric", arXiv:2302.09660 (v1),
   https://arxiv.org/abs/2302.09660. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09660.CotangentSU2
public import TauCeti.Algebra.Lie.Sl2.Killing

/-!
# Automorphisms and Degenerate Subalgebras of $T^*\mathfrak{sl}(2, \mathbb{R})$

This module formalizes the conjugation automorphisms of $\mathfrak{sl}(2, \mathbb{R})$, the
1-dimensional and 2-dimensional orbit lemmas, the 5-dimensional degenerate subalgebra
classification on $T^*\mathfrak{sl}(2, \mathbb{R})$, the model 4-dimensional degenerate
subalgebras, and the counterexamples to the literal 4-space list in `main.tex:708-710` from
Section 3 of Ait Brik and Boucetta (`arXiv:2302.09660v1`).

## Source correspondence

* Lemma 3.1(2) (`main.tex:641`).
* Lemma 3.3(1) (`main.tex:707, 721-727`).
* Model subalgebras and counterexamples for Lemma 3.3(2) (`main.tex:708-710`).

## Formalization Notes

* **Lemma 3.3(2) (`main.tex:708-710`)**: Among the four model spaces listed in
  `main.tex:709-710`, $\mathrm{span}\{e_1, e_3, e_1^*, e_2^*\}$ is not closed under the Lie
  bracket (`not_lie_mem_span_e1_e3_e1star_e2star`), and neither the elliptic 4-dimensional
  degenerate Lie subalgebra $\mathbb{R}(e_1 - e_2) \oplus \mathfrak{sl}(2, \mathbb{R})^*$
  (`counterexample_four_dim_degenerate_cotangentSl2`) nor the twisted parabolic 4-dimensional
  degenerate Lie subalgebra $\mathrm{span}\{e_1, -e_3 + e_1^*, e_2^*, e_3^*\}$
  (`counterexample_four_dim_degenerate_twisted_cotangentSl2`) lies in the $T^*F$-orbit of any
  of the four listed subspaces. The 5-orbit classification is proved in `CotangentSl2.lean`.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Matrix Module
open scoped Papers.arxiv_2302_09660

section Sl2Cotangent

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Standard basis `(e₁, e₂, e₃)` of `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
@[expose] def sl2StdBasis : Module.Basis (Fin 3) ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  TauCeti.slFinTwoBasis ℝ

lemma sl2StdBasis_def : sl2StdBasis = TauCeti.slFinTwoBasis ℝ := (rfl)

/-- Dual basis `(e₁*, e₂*, e₃*)` of `Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)`. -/
@[expose] def sl2DualStdBasis (i : Fin 3) :
    Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  sl2StdBasis.coord i

lemma sl2DualStdBasis_def (i : Fin 3) : sl2DualStdBasis i = sl2StdBasis.coord i := (rfl)

@[simp]
lemma sl2DualStdBasis_apply (i : Fin 3) (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    sl2DualStdBasis i X = sl2StdBasis.repr X i := (rfl)

lemma mem_map_lieSubalgebra {R L₁ L₂ : Type*} [CommRing R] [LieRing L₁] [LieAlgebra R L₁]
    [LieRing L₂] [LieAlgebra R L₂] (S : LieSubalgebra R L₁) (f : L₁ →ₗ⁅R⁆ L₂) (y : L₂) :
    y ∈ S.map f ↔ ∃ x ∈ S, f x = y :=
  Submodule.mem_map

lemma finrank_sl2Real :
    Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = 3 := by
  rw [Module.finrank_eq_card_basis sl2StdBasis, Fintype.card_fin]

lemma sl2_eq_sum_repr (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    X = sl2StdBasis.repr X 0 • sl2StdBasis 0 + sl2StdBasis.repr X 1 • sl2StdBasis 1 +
      sl2StdBasis.repr X 2 • sl2StdBasis 2 := by
  have h := (sl2StdBasis.sum_repr X).symm
  rwa [Fin.sum_univ_three] at h

lemma sl2Dual_eq_sum (α : Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :
    α = α (sl2StdBasis 0) • sl2DualStdBasis 0 + α (sl2StdBasis 1) • sl2DualStdBasis 1 +
      α (sl2StdBasis 2) • sl2DualStdBasis 2 := by
  refine sl2StdBasis.ext fun i ↦ ?_
  fin_cases i <;> simp [sl2DualStdBasis]

lemma repr_sl2StdBasis_val (X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    sl2StdBasis.repr X 0 = X.val 0 1 ∧
      sl2StdBasis.repr X 1 = X.val 1 0 ∧
      sl2StdBasis.repr X 2 = X.val 0 0 := by
  have hX := congrArg Subtype.val (sl2_eq_sum_repr X)
  have h01 := congrFun (congrFun hX 0) 1
  have h10 := congrFun (congrFun hX 1) 0
  have h00 := congrFun (congrFun hX 0) 0
  simp only [SetLike.val_smul, AddMemClass.coe_add, sl2StdBasis, TauCeti.slFinTwoBasis_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, Matrix.add_apply,
    Matrix.smul_apply, Matrix.sub_apply, Matrix.single_apply, smul_eq_mul] at h01 h10 h00
  dsimp only [sl2StdBasis]
  exact ⟨by norm_num at h01; linarith, by norm_num at h10; linarith, by norm_num at h00; linarith⟩

private lemma val_sl2StdBasis_zero : (sl2StdBasis 0).val = !![0, 1; 0, 0] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [sl2StdBasis]

private lemma val_sl2StdBasis_one : (sl2StdBasis 1).val = !![0, 0; 1, 0] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [sl2StdBasis]

private lemma val_sl2StdBasis_two : (sl2StdBasis 2).val = !![1, 0; 0, -1] := by
  ext r s; fin_cases r <;> fin_cases s <;> simp [sl2StdBasis]

lemma sl2_ext_entries {A B : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ}
    (h01 : A.val 0 1 = B.val 0 1) (h10 : A.val 1 0 = B.val 1 0) (h00 : A.val 0 0 = B.val 0 0) :
    A = B := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h10
  · simp only [Fin.mk_one]
    rw [TauCeti.val_one_one_eq_neg_val_zero_zero A, TauCeti.val_one_one_eq_neg_val_zero_zero B, h00]

open TauCeti (lie_slFinTwoBasis_zero_one) in
lemma lie_sl2_01 : ⁅sl2StdBasis 0, sl2StdBasis 1⁆ = sl2StdBasis 2 :=
  lie_slFinTwoBasis_zero_one ℝ

lemma lie_sl2_10 : ⁅sl2StdBasis 1, sl2StdBasis 0⁆ = -sl2StdBasis 2 := by
  rw [← lie_skew (sl2StdBasis 1) (sl2StdBasis 0), lie_sl2_01]

open TauCeti (lie_slFinTwoBasis_two_zero) in
lemma lie_sl2_20 : ⁅sl2StdBasis 2, sl2StdBasis 0⁆ = (2 : ℝ) • sl2StdBasis 0 :=
  lie_slFinTwoBasis_two_zero ℝ

lemma lie_sl2_02 : ⁅sl2StdBasis 0, sl2StdBasis 2⁆ = -((2 : ℝ) • sl2StdBasis 0) := by
  rw [← lie_skew (sl2StdBasis 0) (sl2StdBasis 2), lie_sl2_20]

open TauCeti (lie_slFinTwoBasis_two_one) in
lemma lie_sl2_21 : ⁅sl2StdBasis 2, sl2StdBasis 1⁆ = -((2 : ℝ) • sl2StdBasis 1) :=
  lie_slFinTwoBasis_two_one ℝ

lemma lie_sl2_12 : ⁅sl2StdBasis 1, sl2StdBasis 2⁆ = (2 : ℝ) • sl2StdBasis 1 := by
  rw [← lie_skew (sl2StdBasis 1) (sl2StdBasis 2), lie_sl2_21, neg_neg]

lemma lie_sl2_dual (i j : Fin 3) :
    ⁅sl2StdBasis i, sl2DualStdBasis j⁆ =
      match i, j with
      | 0, 0 => (2 : ℝ) • sl2DualStdBasis 2
      | 0, 1 => 0
      | 0, 2 => -sl2DualStdBasis 1
      | 1, 0 => 0
      | 1, 1 => -((2 : ℝ) • sl2DualStdBasis 2)
      | 1, 2 => sl2DualStdBasis 0
      | 2, 0 => -((2 : ℝ) • sl2DualStdBasis 0)
      | 2, 1 => (2 : ℝ) • sl2DualStdBasis 1
      | 2, 2 => 0 := by
  refine sl2StdBasis.ext fun k ↦ ?_
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Module.Dual.lie_apply, sl2DualStdBasis,
      lie_self, lie_sl2_01, lie_sl2_10, lie_sl2_20, lie_sl2_02, lie_sl2_21, lie_sl2_12,
      map_zero, map_neg, map_smul, LinearMap.zero_apply, LinearMap.neg_apply,
      LinearMap.smul_apply, Module.Basis.coord_apply, Module.Basis.repr_self,
      Finsupp.single_apply, smul_eq_mul] <;> norm_num

/-- `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ` is a simple real Lie algebra. -/
scoped instance instIsSimpleSl2Real :
    LieAlgebra.IsSimple ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) where
  eq_bot_or_eq_top I := by
    by_cases hbot : I = ⊥
    · exact Or.inl hbot
    · right
      obtain ⟨X, hXI, hX_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot
        (fun h ↦ hbot ((LieSubmodule.toSubmodule_eq_bot _).mp h))
      have htop_of_e0 : sl2StdBasis 0 ∈ I → I = ⊤ := fun he0 ↦ by
        have he2 : sl2StdBasis 2 ∈ I := by
          have h := I.lie_mem (x := sl2StdBasis 1) he0
          rw [lie_sl2_10] at h
          exact neg_mem_iff.mp h
        have he1 : sl2StdBasis 1 ∈ I := by
          have h := I.lie_mem (x := sl2StdBasis 1) he2
          rw [lie_sl2_12] at h
          have hm := I.smul_mem (1 / 2 : ℝ) h
          rw [smul_smul] at hm; norm_num at hm; exact hm
        rw [eq_top_iff]
        intro Y _
        rw [sl2_eq_sum_repr Y]
        exact add_mem (add_mem (I.smul_mem _ he0) (I.smul_mem _ he1)) (I.smul_mem _ he2)
      have htop_of_e1 : sl2StdBasis 1 ∈ I → I = ⊤ := fun he1 ↦ by
        have he2 : sl2StdBasis 2 ∈ I := by
          have h := I.lie_mem (x := sl2StdBasis 0) he1
          rwa [lie_sl2_01] at h
        have he0 : sl2StdBasis 0 ∈ I := by
          have h := I.lie_mem (x := sl2StdBasis 0) he2
          rw [lie_sl2_02] at h
          have hm := I.neg_mem (I.smul_mem (1 / 2 : ℝ) h)
          rw [smul_neg, neg_neg, smul_smul] at hm; norm_num at hm; exact hm
        exact htop_of_e0 he0
      let c := sl2StdBasis.repr X
      by_cases hc1 : c 1 ≠ 0
      · have hbr : ⁅sl2StdBasis 0, ⁅sl2StdBasis 0, X⁆⁆ = (-2 * c 1) • sl2StdBasis 0 := by
          change ⁅sl2StdBasis 0, ⁅sl2StdBasis 0, X⁆⁆ = (-2 * sl2StdBasis.repr X 1) • sl2StdBasis 0
          conv_lhs => rw [sl2_eq_sum_repr X]
          simp only [lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, smul_zero, zero_add,
            smul_neg, lie_neg, smul_smul]
          module
        have hmem := I.lie_mem (x := sl2StdBasis 0) (I.lie_mem (x := sl2StdBasis 0) hXI)
        rw [hbr] at hmem
        have he0 := I.smul_mem (-2 * c 1)⁻¹ hmem
        rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc1), one_smul] at he0
        exact htop_of_e0 he0
      · push Not at hc1
        by_cases hc0 : c 0 ≠ 0
        · have hbr : ⁅sl2StdBasis 1, ⁅sl2StdBasis 1, X⁆⁆ = (-2 * c 0) • sl2StdBasis 1 := by
            change ⁅sl2StdBasis 1, ⁅sl2StdBasis 1, X⁆⁆ =
              (-2 * sl2StdBasis.repr X 0) • sl2StdBasis 1
            conv_lhs => rw [sl2_eq_sum_repr X]
            simp only [lie_add, lie_smul, lie_self, lie_sl2_10, lie_sl2_12, smul_zero, add_zero,
              smul_neg, lie_neg, smul_smul]
            module
          have hmem := I.lie_mem (x := sl2StdBasis 1) (I.lie_mem (x := sl2StdBasis 1) hXI)
          rw [hbr] at hmem
          have he1 := I.smul_mem (-2 * c 0)⁻¹ hmem
          rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero (by norm_num) hc0), one_smul] at he1
          exact htop_of_e1 he1
        · push Not at hc0
          have hc2 : c 2 ≠ 0 := by
            intro hc2
            apply hX_ne
            rw [sl2_eq_sum_repr X]
            change c 0 • _ + c 1 • _ + c 2 • _ = 0
            simp [hc0, hc1, hc2]
          have hX_eq : X = c 2 • sl2StdBasis 2 := by
            have h := sl2_eq_sum_repr X
            change X = c 0 • _ + c 1 • _ + c 2 • _ at h
            simpa [hc0, hc1] using h
          have he2 : sl2StdBasis 2 ∈ I := by
            have h := I.smul_mem (c 2)⁻¹ hXI
            rwa [hX_eq, smul_smul, inv_mul_cancel₀ hc2, one_smul] at h
          have he0 : sl2StdBasis 0 ∈ I := by
            have h := I.lie_mem (x := sl2StdBasis 0) he2
            rw [lie_sl2_02] at h
            have hm := I.neg_mem (I.smul_mem (1 / 2 : ℝ) h)
            rw [smul_neg, neg_neg, smul_smul] at hm; norm_num at hm; exact hm
          exact htop_of_e0 he0
  non_abelian hab := by
    have h := lie_sl2_01
    rw [trivial_lie_zero] at h
    exact sl2StdBasis.ne_zero 2 h.symm

/-! ### Conjugation automorphisms and orbit lemmas on $\mathfrak{sl}(2, \mathbb{R})$ -/

/-- Conjugation `A ↦ P * A * Q` by mutually inverse `2 × 2` real matrices `P, Q` as a Lie algebra
automorphism of `LieAlgebra.SpecialLinear.sl (Fin 2) ℝ`. -/
def sl2ConjAut (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1) :
    LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ where
  toFun A :=
    ⟨P * A.val * Q, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_mul_comm (P * A.val) Q,
        ← Matrix.mul_assoc, hQP, Matrix.one_mul]
      exact LieAlgebra.SpecialLinear.mem_sl_iff.mp A.2⟩
  map_add' A B := Subtype.ext (by simp [Matrix.mul_add, Matrix.add_mul])
  map_smul' r A := Subtype.ext (by simp)
  map_lie' {A B} := by
    apply Subtype.ext
    change P * ⁅A, B⁆.val * Q = ⁅(⟨P * A.val * Q, _⟩ : SpecialLinear.sl (Fin 2) ℝ),
      (⟨P * B.val * Q, _⟩ : SpecialLinear.sl (Fin 2) ℝ)⁆.val
    rw [LieAlgebra.SpecialLinear.sl_bracket, LieAlgebra.SpecialLinear.sl_bracket,
      Matrix.mul_sub, Matrix.sub_mul]
    have h1 : (P * A.val * Q) * (P * B.val * Q) = P * (A.val * B.val) * Q := by
      calc (P * A.val * Q) * (P * B.val * Q)
          = P * A.val * (Q * P) * B.val * Q := by simp only [Matrix.mul_assoc]
        _ = P * (A.val * B.val) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    have h2 : (P * B.val * Q) * (P * A.val * Q) = P * (B.val * A.val) * Q := by
      calc (P * B.val * Q) * (P * A.val * Q)
          = P * B.val * (Q * P) * A.val * Q := by simp only [Matrix.mul_assoc]
        _ = P * (B.val * A.val) * Q := by rw [hQP, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [h1, h2]
  invFun B :=
    ⟨Q * B.val * P, by
      rw [LieAlgebra.SpecialLinear.mem_sl_iff, Matrix.trace_mul_comm (Q * B.val) P,
        ← Matrix.mul_assoc, hPQ, Matrix.one_mul]
      exact LieAlgebra.SpecialLinear.mem_sl_iff.mp B.2⟩
  left_inv A := Subtype.ext <| by
    calc Q * (P * A.val * Q) * P = (Q * P) * A.val * (Q * P) := by simp only [Matrix.mul_assoc]
      _ = A.val := by rw [hQP, Matrix.one_mul, Matrix.mul_one]
  right_inv B := Subtype.ext <| by
    calc P * (Q * B.val * P) * Q = (P * Q) * B.val * (P * Q) := by simp only [Matrix.mul_assoc]
      _ = B.val := by rw [hPQ, Matrix.one_mul, Matrix.mul_one]

@[simp]
lemma val_sl2ConjAut (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    (sl2ConjAut P Q hPQ hQP A).val = P * A.val * Q := (rfl)

@[simp]
lemma val_symm_sl2ConjAut (P Q : Matrix (Fin 2) (Fin 2) ℝ) (hPQ : P * Q = 1) (hQP : Q * P = 1)
    (A : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :
    ((sl2ConjAut P Q hPQ hQP).symm A).val = Q * A.val * P := (rfl)

/-- Every nonzero vector `X ∈ 𝔰𝔩(2, ℝ)` not collinear with `e₃` is mapped by an automorphism of
`𝔰𝔩(2, ℝ)` to a nonzero linear combination `a • e₁ + b • e₂`. -/
theorem exists_aut_sl2_mem_span_e1_e2 {X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ}
    (hX : X ∉ ℝ ∙ sl2StdBasis 2) :
    ∃ (F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
      (a b : ℝ), (a ≠ 0 ∨ b ≠ 0) ∧ F X = a • sl2StdBasis 0 + b • sl2StdBasis 1 := by
  obtain ⟨h0, h1, h2⟩ := repr_sl2StdBasis_val X
  have hxy : X.val 0 1 ≠ 0 ∨ X.val 1 0 ≠ 0 := by
    by_contra! hall
    apply hX
    rw [Submodule.mem_span_singleton]
    refine ⟨X.val 0 0, ?_⟩
    have h := (sl2_eq_sum_repr X).symm
    rwa [h0, h1, h2, hall.1, hall.2, zero_smul, zero_smul, zero_add, zero_add] at h
  rcases hxy with hx | hy
  · let t : ℝ := X.val 0 0 / X.val 0 1
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; t, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; -t, 1]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
    let F := sl2ConjAut P Q hPQ hQP
    refine ⟨F, (F X).val 0 1, (F X).val 1 0, ?_, ?_⟩
    · left
      have hval : (F X).val 0 1 = X.val 0 1 := by
        simp only [F, val_sl2ConjAut, P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hval]
      exact hx
    · have h00 : (F X).val 0 0 = 0 := by
        simp only [F, val_sl2ConjAut, P, Q, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [t]
        field_simp [hx]
        ring
      obtain ⟨g0, g1, g2⟩ := repr_sl2StdBasis_val (F X)
      have hr := sl2_eq_sum_repr (F X)
      rwa [g0, g1, g2, h00, zero_smul, add_zero] at hr
  · let t : ℝ := -(X.val 0 0 / X.val 1 0)
    let P : Matrix (Fin 2) (Fin 2) ℝ := !![1, t; 0, 1]
    let Q : Matrix (Fin 2) (Fin 2) ℝ := !![1, -t; 0, 1]
    have hPQ : P * Q = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
    have hQP : Q * P = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
    let F := sl2ConjAut P Q hPQ hQP
    refine ⟨F, (F X).val 0 1, (F X).val 1 0, ?_, ?_⟩
    · right
      have hval : (F X).val 1 0 = X.val 1 0 := by
        simp only [F, val_sl2ConjAut, P, Q, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
          Matrix.cons_val_zero, Matrix.cons_val_one]
        ring
      rw [hval]
      exact hy
    · have h00 : (F X).val 0 0 = 0 := by
        simp only [F, val_sl2ConjAut, P, Q, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
        dsimp only [t]
        field_simp [hy]
        ring
      obtain ⟨g0, g1, g2⟩ := repr_sl2StdBasis_val (F X)
      have hr := sl2_eq_sum_repr (F X)
      rwa [g0, g1, g2, h00, zero_smul, add_zero] at hr

/-- Every nonzero element of `𝔰𝔩(2, ℝ)` is conjugate under `Aut(𝔰𝔩(2, ℝ))` to a nonzero scalar
multiple of `e₁`, `e₃`, or `e₁ - e₂`. -/
theorem exists_aut_sl2_one_dim {X : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ} (hX : X ≠ 0) :
    ∃ (F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
      (c : ℝ), c ≠ 0 ∧
      (F X = c • sl2StdBasis 0 ∨ F X = c • sl2StdBasis 2 ∨
        F X = c • (sl2StdBasis 0 - sl2StdBasis 1)) := by
  by_cases hspan : X ∈ ℝ ∙ sl2StdBasis 2
  · obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.mp hspan
    have hc : c ≠ 0 := fun hc0 ↦ hX (by simp [hc0])
    exact ⟨LieEquiv.refl, c, hc, Or.inr (Or.inl rfl)⟩
  · obtain ⟨F₀, a, b, hab, hFX⟩ := exists_aut_sl2_mem_span_e1_e2 hspan
    by_cases hb : b = 0
    · have ha : a ≠ 0 := hab.resolve_right (not_not.mpr hb)
      exact ⟨F₀, a, ha, Or.inl (by simp [hFX, hb])⟩
    · by_cases ha : a = 0
      · let P : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; -1, 0]
        let Q : Matrix (Fin 2) (Fin 2) ℝ := !![0, -1; 1, 0]
        have hPQ : P * Q = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
        have hQP : Q * P = 1 := by
          ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply]
        let F₁ := sl2ConjAut P Q hPQ hQP
        refine ⟨F₀.trans F₁, -b, neg_ne_zero.mpr hb, Or.inl ?_⟩
        change F₁ (F₀ X) = (-b) • sl2StdBasis 0
        rw [hFX, ha, zero_smul, zero_add]
        apply sl2_ext_entries <;>
          · simp only [F₁, val_sl2ConjAut, P, Q, SetLike.val_smul, val_sl2StdBasis_zero,
              val_sl2StdBasis_one, Matrix.mul_apply, Fin.sum_univ_two, Matrix.of_apply,
              Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.smul_apply, smul_eq_mul]
            ring
      · have hab_ne : a * b ≠ 0 := mul_ne_zero ha hb
        rcases lt_or_gt_of_ne hab_ne with hneg | hpos
        · have hba_pos : 0 < -b / a := by
            have h1 : 0 < -(a * b) := neg_pos.mpr hneg
            have h2 : -b / a = -(a * b) / (a ^ 2) := by field_simp
            rw [h2]
            exact div_pos h1 (sq_pos_of_ne_zero ha)
          let r := Real.sqrt (-b / a)
          have hr_pos : 0 < r := Real.sqrt_pos.mpr hba_pos
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          have hr_sq : r ^ 2 = -b / a := Real.sq_sqrt (le_of_lt hba_pos)
          have hr_sq_mul : a * r ^ 2 = -b := by rw [hr_sq, mul_div_cancel₀ _ ha]
          let P : Matrix (Fin 2) (Fin 2) ℝ := !![r, 0; 0, 1]
          let Q : Matrix (Fin 2) (Fin 2) ℝ := !![r⁻¹, 0; 0, 1]
          have hPQ : P * Q = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, hr_ne]
          have hQP : Q * P = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;> simp [P, Q, Matrix.mul_apply, hr_ne]
          let F₁ := sl2ConjAut P Q hPQ hQP
          refine ⟨F₀.trans F₁, r * a, mul_ne_zero hr_ne ha, Or.inr (Or.inr ?_)⟩
          change F₁ (F₀ X) = (r * a) • (sl2StdBasis 0 - sl2StdBasis 1)
          rw [hFX, smul_sub]
          apply sl2_ext_entries
          · simp only [F₁, val_sl2ConjAut, P, Q, SetLike.val_smul, AddMemClass.coe_add,
              AddSubgroupClass.coe_sub, val_sl2StdBasis_zero, val_sl2StdBasis_one, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
          · simp only [F₁, val_sl2ConjAut, P, Q, SetLike.val_smul, AddMemClass.coe_add,
              AddSubgroupClass.coe_sub, val_sl2StdBasis_zero, val_sl2StdBasis_one, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            norm_num
            field_simp [hr_ne]
            ring_nf at hr_sq_mul ⊢
            linarith
          · simp only [F₁, val_sl2ConjAut, P, Q, SetLike.val_smul, AddMemClass.coe_add,
              AddSubgroupClass.coe_sub, val_sl2StdBasis_zero, val_sl2StdBasis_one, Matrix.mul_apply,
              Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
              Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
            ring
        · have hba_pos : 0 < b / a := by
            have h2 : b / a = (a * b) / (a ^ 2) := by field_simp
            rw [h2]
            exact div_pos hpos (sq_pos_of_ne_zero ha)
          let r := Real.sqrt (b / a)
          have hr_pos : 0 < r := Real.sqrt_pos.mpr hba_pos
          have hr_ne : r ≠ 0 := ne_of_gt hr_pos
          have hr_sq : r ^ 2 = b / a := Real.sq_sqrt (le_of_lt hba_pos)
          have hr_sq_mul : a * r ^ 2 = b := by rw [hr_sq, mul_div_cancel₀ _ ha]
          let P : Matrix (Fin 2) (Fin 2) ℝ := !![r, 1; -r, 1]
          let Q : Matrix (Fin 2) (Fin 2) ℝ := !![(2 * r)⁻¹, -(2 * r)⁻¹; (2 : ℝ)⁻¹, (2 : ℝ)⁻¹]
          have hPQ : P * Q = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Q, Matrix.mul_apply] <;> field_simp [hr_ne] <;> ring
          have hQP : Q * P = 1 := by
            ext i j; fin_cases i <;> fin_cases j <;>
              simp [P, Q, Matrix.mul_apply] <;> field_simp [hr_ne] <;> ring
          let F₁ := sl2ConjAut P Q hPQ hQP
          refine ⟨F₀.trans F₁, r * a, mul_ne_zero hr_ne ha, Or.inr (Or.inl ?_)⟩
          change F₁ (F₀ X) = (r * a) • sl2StdBasis 2
          rw [hFX]
          apply sl2_ext_entries <;>
            · simp only [F₁, val_sl2ConjAut, P, Q, SetLike.val_smul, AddMemClass.coe_add,
                val_sl2StdBasis_zero, val_sl2StdBasis_one, val_sl2StdBasis_two, Matrix.mul_apply,
                Fin.sum_univ_two, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
                Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
              norm_num
              field_simp [hr_ne]
              ring_nf at hr_sq_mul ⊢
              linarith

/-- Standard Borel 2-dimensional subalgebra `span{e₁, e₃}` of `𝔰𝔩(2, ℝ)`. -/
@[expose] def sl2BorelSubalg : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
  { LinearMap.ker (sl2DualStdBasis 1) with
    lie_mem' {u v} hu hv := by
      have hu1 : sl2StdBasis.repr u 1 = 0 := LinearMap.mem_ker.mp hu
      have hv1 : sl2StdBasis.repr v 1 = 0 := LinearMap.mem_ker.mp hv
      change sl2StdBasis.repr ⁅u, v⁆ 1 = 0
      conv_lhs => rw [sl2_eq_sum_repr u, sl2_eq_sum_repr v]
      rw [hu1, hv1]
      simp only [zero_smul, add_zero, add_lie, lie_add, smul_lie, lie_smul, lie_self,
        lie_sl2_02, lie_sl2_20, smul_zero, zero_add, smul_neg, map_add, map_neg, map_smul,
        sl2StdBasis.repr_self, Finsupp.add_apply, Finsupp.neg_apply, Finsupp.smul_apply,
        Finsupp.single_apply, smul_eq_mul]
      norm_num }

private lemma finrank_sl2BorelSubalg : Module.finrank ℝ sl2BorelSubalg = 2 := by
  have hker : sl2BorelSubalg.toSubmodule = LinearMap.ker (sl2DualStdBasis 1) := rfl
  have hrk := LinearMap.finrank_range_add_finrank_ker (sl2DualStdBasis 1)
  have hsurj : LinearMap.range (sl2DualStdBasis 1) = ⊤ := by
    rw [eq_top_iff]
    intro r _
    refine ⟨r • sl2StdBasis 1, ?_⟩
    simp [sl2DualStdBasis]
  rw [hsurj, finrank_top, Module.finrank_self, finrank_sl2Real] at hrk
  change Module.finrank ℝ sl2BorelSubalg.toSubmodule = 2
  rw [hker]
  omega

/-- Every 2-dimensional Lie subalgebra of `𝔰𝔩(2, ℝ)` is mapped to `sl2BorelSubalg = span{e₁, e₃}` by
an automorphism of `𝔰𝔩(2, ℝ)`. -/
theorem exists_aut_sl2_two_dim_subalg
    (S : LieSubalgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))
    (hdim : Module.finrank ℝ S = 2) :
    ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      S.map F.toLieHom = sl2BorelSubalg := by
  let bS : Module.Basis (Fin 2) ℝ S := (Module.finBasis ℝ S).reindex (finCongr hdim)
  let u := (bS 0).1
  let v := (bS 1).1
  have hu_ne : u ≠ 0 := fun h ↦ bS.ne_zero 0 (Subtype.ext h)
  have huv_indep : ∀ r : ℝ, v ≠ r • u := by
    intro r h
    have hlin : (1 : ℝ) • bS 1 + (-r) • bS 0 = 0 := by
      apply Subtype.ext
      simpa [u, v, sub_eq_add_neg] using sub_eq_zero.mpr h
    have h1 : (1 : ℝ) = 0 := by
      have hc := Fintype.linearIndependent_iff.mp bS.linearIndependent ![-r, 1]
        (by rw [Fin.sum_univ_two]; simpa [add_comm] using hlin) 1
      simp at hc
    exact one_ne_zero h1
  have hcomm_ne : ⁅u, v⁆ ≠ 0 := by
    intro h0
    obtain ⟨F, c, hc, hFu⟩ := exists_aut_sl2_one_dim hu_ne
    have hbrF : ⁅F u, F v⁆ = 0 := by rw [← F.map_lie, h0, map_zero]
    let y := F v
    have hy_not_smul : ∀ r : ℝ, y ≠ r • F u := fun r hr ↦
      huv_indep r (F.injective (by simpa [y] using hr))
    rcases hFu with h1 | h2 | h3
    · rw [h1, show F v = y from rfl] at hbrF
      have hy_exp := sl2_eq_sum_repr y
      rw [hy_exp] at hbrF
      simp only [smul_lie, lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, smul_zero,
        zero_add, smul_neg] at hbrF
      have hr2 := congrArg (fun z ↦ sl2StdBasis.repr z 2) hbrF
      have hr0 := congrArg (fun z ↦ sl2StdBasis.repr z 0) hbrF
      simp only [map_smul, map_add, map_neg, map_zero, sl2StdBasis.repr_self, Finsupp.smul_apply,
        Finsupp.add_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.single_apply,
        smul_eq_mul] at hr2 hr0
      norm_num at hr2 hr0
      have hy1 : sl2StdBasis.repr y 1 = 0 := hr2.resolve_right hc
      have hy2 : sl2StdBasis.repr y 2 = 0 := hr0.resolve_right hc
      exact hy_not_smul (sl2StdBasis.repr y 0 / c) (by
        conv_lhs => rw [hy_exp]
        simp [hy1, hy2, h1, smul_smul, div_mul_cancel₀ _ hc])
    · rw [h2, show F v = y from rfl] at hbrF
      have hy_exp := sl2_eq_sum_repr y
      rw [hy_exp] at hbrF
      simp only [smul_lie, lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero,
        add_zero, smul_neg] at hbrF
      have hr0 := congrArg (fun z ↦ sl2StdBasis.repr z 0) hbrF
      have hr1 := congrArg (fun z ↦ sl2StdBasis.repr z 1) hbrF
      simp only [map_smul, map_add, map_neg, map_zero, sl2StdBasis.repr_self, Finsupp.smul_apply,
        Finsupp.add_apply, Finsupp.neg_apply, Finsupp.zero_apply, Finsupp.single_apply,
        smul_eq_mul] at hr0 hr1
      norm_num at hr0 hr1
      have hy0 : sl2StdBasis.repr y 0 = 0 := hr0.resolve_right hc
      have hy1 : sl2StdBasis.repr y 1 = 0 := hr1.resolve_right hc
      exact hy_not_smul (sl2StdBasis.repr y 2 / c) (by
        conv_lhs => rw [hy_exp]
        simp [hy0, hy1, h2, smul_smul, div_mul_cancel₀ _ hc])
    · rw [h3, show F v = y from rfl] at hbrF
      have hy_exp := sl2_eq_sum_repr y
      rw [hy_exp] at hbrF
      simp only [smul_lie, sub_lie, lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02,
        lie_sl2_10, lie_sl2_12] at hbrF
      have hr0 := congrArg (fun z ↦ sl2StdBasis.repr z 0) hbrF
      have hr2 := congrArg (fun z ↦ sl2StdBasis.repr z 2) hbrF
      simp only [map_smul, map_sub, map_add, map_neg, map_zero, sl2StdBasis.repr_self,
        Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply,
        Finsupp.zero_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr2
      norm_num at hr0 hr2
      have hy2 : sl2StdBasis.repr y 2 = 0 := hr0.resolve_right hc
      have hy01 : sl2StdBasis.repr y 1 = -(sl2StdBasis.repr y 0) := by
        have hm : c * (sl2StdBasis.repr y 0 + sl2StdBasis.repr y 1) = 0 := by linarith
        linarith [(mul_eq_zero.mp hm).resolve_left hc]
      exact hy_not_smul (sl2StdBasis.repr y 0 / c) (by
        rw [h3, smul_smul, div_mul_cancel₀ _ hc, smul_sub]
        conv_lhs => rw [hy_exp]
        rw [hy2, hy01, zero_smul, add_zero, neg_smul, sub_eq_add_neg])
  let w := ⁅u, v⁆
  have hw_mem : w ∈ S := S.lie_mem (bS 0).2 (bS 1).2
  have hspan_S : ∀ z ∈ S, ∃ a b : ℝ, z = a • u + b • v := by
    intro z hz
    refine ⟨bS.repr ⟨z, hz⟩ 0, bS.repr ⟨z, hz⟩ 1, ?_⟩
    have h := (bS.sum_repr ⟨z, hz⟩).symm
    rw [Fin.sum_univ_two] at h
    exact congrArg Subtype.val h
  have hlie_in_w : ∀ x ∈ S, ∀ y ∈ S, ∃ t : ℝ, ⁅x, y⁆ = t • w := by
    intro x hx y hy
    obtain ⟨a₁, b₁, rfl⟩ := hspan_S x hx
    obtain ⟨a₂, b₂, rfl⟩ := hspan_S y hy
    refine ⟨a₁ * b₂ - b₁ * a₂, ?_⟩
    have hvu : ⁅v, u⁆ = -w := by rw [← lie_skew v u]
    simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, hvu, smul_zero, zero_add,
      add_zero, smul_neg]
    module
  obtain ⟨F, c, hc, hFw⟩ := exists_aut_sl2_one_dim hcomm_ne
  let S' := S.map F.toLieHom
  have hdimS' : Module.finrank ℝ S' = 2 := by
    have heq : S'.toSubmodule = S.toSubmodule.map F.toLinearEquiv.toLinearMap := rfl
    change Module.finrank ℝ S'.toSubmodule = 2
    rw [heq, LinearEquiv.finrank_map_eq]
    exact hdim
  have hex_not : ∃ y ∈ S', ∀ r : ℝ, y ≠ r • F w := by
    by_contra! hall
    let fwMap : ℝ →ₗ[ℝ] LieAlgebra.SpecialLinear.sl (Fin 2) ℝ :=
      { toFun r := r • F w, map_add' a b := add_smul a b _, map_smul' a b := by simp [mul_smul] }
    have hle : S'.toSubmodule ≤ LinearMap.range fwMap := fun y hy ↦ by
      obtain ⟨r, hr⟩ := hall y hy
      exact ⟨r, hr.symm⟩
    have hfin : Module.finrank ℝ S' ≤ 1 :=
      (Submodule.finrank_mono hle).trans
        ((LinearMap.finrank_range_le fwMap).trans (le_of_eq (Module.finrank_self ℝ)))
    omega
  obtain ⟨y, hyS', hy_not⟩ := hex_not
  obtain ⟨y₀, hy₀, rfl⟩ := (mem_map_lieSubalgebra _ _ _).mp hyS'
  obtain ⟨t₀, ht₀⟩ := hlie_in_w w hw_mem y₀ hy₀
  have hbr_Fw : ⁅F w, F y₀⁆ = t₀ • F w := by
    rw [← F.map_lie, ht₀, map_smul]
  rcases hFw with h1 | h2 | h3
  · refine ⟨F, ?_⟩
    rw [h1] at hbr_Fw
    have hy_exp := sl2_eq_sum_repr (F y₀)
    have hbr_exp := hbr_Fw
    rw [hy_exp] at hbr_exp
    have hr2 := congrArg (fun z ↦ sl2StdBasis.repr z 2) hbr_exp
    simp only [smul_lie, lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02, smul_zero, zero_add,
      smul_neg, map_smul, map_add, map_neg, sl2StdBasis.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr2
    norm_num at hr2
    have hy1 : sl2StdBasis.repr (F y₀) 1 = 0 := hr2.resolve_right hc
    have hy2_ne : sl2StdBasis.repr (F y₀) 2 ≠ 0 := by
      intro hy2
      apply hy_not (sl2StdBasis.repr (F y₀) 0 / c)
      change F y₀ = _
      conv_lhs => rw [hy_exp]
      simp only [hy1, hy2, zero_smul, add_zero, w, h1, smul_smul, div_mul_cancel₀ _ hc]
    have he0_mem : sl2StdBasis 0 ∈ S' := by
      have hm : F w ∈ S' := (mem_map_lieSubalgebra _ _ _).mpr ⟨w, hw_mem, rfl⟩
      rw [h1] at hm
      simpa [smul_smul, inv_mul_cancel₀ hc] using S'.smul_mem c⁻¹ hm
    have he2_mem : sl2StdBasis 2 ∈ S' := by
      have hm : F y₀ - sl2StdBasis.repr (F y₀) 0 • sl2StdBasis 0 =
          sl2StdBasis.repr (F y₀) 2 • sl2StdBasis 2 := by
        nth_rw 1 [hy_exp]
        rw [hy1, zero_smul, add_zero, add_sub_cancel_left]
      have hsub : F y₀ - sl2StdBasis.repr (F y₀) 0 • sl2StdBasis 0 ∈ S' :=
        sub_mem ((mem_map_lieSubalgebra _ _ _).mpr ⟨y₀, hy₀, rfl⟩) (S'.smul_mem _ he0_mem)
      rw [hm] at hsub
      simpa [smul_smul, inv_mul_cancel₀ hy2_ne] using S'.smul_mem (sl2StdBasis.repr (F y₀) 2)⁻¹ hsub
    have hle : sl2BorelSubalg ≤ S' := by
      intro z hz
      have hz1 : sl2StdBasis.repr z 1 = 0 := LinearMap.mem_ker.mp hz
      rw [sl2_eq_sum_repr z, hz1, zero_smul, add_zero]
      exact add_mem (S'.smul_mem _ he0_mem) (S'.smul_mem _ he2_mem)
    have hsub_eq := (Submodule.eq_of_le_of_finrank_eq hle
      (finrank_sl2BorelSubalg.trans hdimS'.symm)).symm
    ext z; exact SetLike.ext_iff.mp hsub_eq z
  · exfalso
    rw [h2] at hbr_Fw
    have hy_exp := sl2_eq_sum_repr (F y₀)
    rw [hy_exp] at hbr_Fw
    have hr0 := congrArg (fun z ↦ sl2StdBasis.repr z 0) hbr_Fw
    have hr1 := congrArg (fun z ↦ sl2StdBasis.repr z 1) hbr_Fw
    simp only [smul_lie, lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero,
      smul_neg, map_smul, map_add, map_neg, sl2StdBasis.repr_self, Finsupp.smul_apply,
      Finsupp.add_apply, Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr1
    norm_num at hr0 hr1
    have hy0 : sl2StdBasis.repr (F y₀) 0 = 0 := hr0.resolve_right hc
    have hy1 : sl2StdBasis.repr (F y₀) 1 = 0 := hr1.resolve_right hc
    exact hy_not (sl2StdBasis.repr (F y₀) 2 / c) (by
      change F y₀ = _
      conv_lhs => rw [hy_exp]
      simp only [hy0, hy1, zero_smul, zero_add, w, h2, smul_smul, div_mul_cancel₀ _ hc])
  · exfalso
    rw [h3] at hbr_Fw
    have hy_exp := sl2_eq_sum_repr (F y₀)
    rw [hy_exp] at hbr_Fw
    have hr0 := congrArg (fun z ↦ sl2StdBasis.repr z 0) hbr_Fw
    have hr1 := congrArg (fun z ↦ sl2StdBasis.repr z 1) hbr_Fw
    have hr2 := congrArg (fun z ↦ sl2StdBasis.repr z 2) hbr_Fw
    simp only [smul_lie, sub_lie, lie_add, lie_smul, lie_self, lie_sl2_01, lie_sl2_02,
      lie_sl2_10, lie_sl2_12, map_smul, map_sub, map_add, map_neg, map_zero, sl2StdBasis.repr_self,
      Finsupp.smul_apply, Finsupp.sub_apply, Finsupp.add_apply, Finsupp.neg_apply,
      Finsupp.zero_apply, Finsupp.single_apply, smul_eq_mul] at hr0 hr1 hr2
    norm_num at hr0 hr1 hr2
    have hy2 : sl2StdBasis.repr (F y₀) 2 = 0 := by
      have hm : c * (-4 * sl2StdBasis.repr (F y₀) 2) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left hc]
    have hy01 : sl2StdBasis.repr (F y₀) 1 = -(sl2StdBasis.repr (F y₀) 0) := by
      have hm : c * (sl2StdBasis.repr (F y₀) 0 + sl2StdBasis.repr (F y₀) 1) = 0 := by linarith
      linarith [(mul_eq_zero.mp hm).resolve_left hc]
    exact hy_not (sl2StdBasis.repr (F y₀) 0 / c) (by
      change F y₀ = _
      rw [h3, smul_smul, div_mul_cancel₀ _ hc, smul_sub]
      conv_lhs => rw [hy_exp]
      rw [hy2, hy01, zero_smul, add_zero, neg_smul, sub_eq_add_neg])

/-! ### Canonical degenerate subalgebras of $T^*\mathfrak{sl}(2, \mathbb{R})$ -/

/-- Canonical 5-dimensional degenerate Lie subalgebra `span{e₁, e₃} ⊕ 𝔰𝔩(2, ℝ)*` of
`T*𝔰𝔩(2, ℝ)`. -/
@[expose] def sl2FiveDegSubalg :
    LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) :=
  sl2BorelSubalg.comap
    { toFun z := z.act
      map_add' _ _ := by simp
      map_smul' _ _ := by simp
      map_lie' := by simp }

/-- First 4-dimensional degenerate Lie subalgebra `ℝ e₁ ⊕ 𝔰𝔩(2, ℝ)*` of `T*𝔰𝔩(2, ℝ)`. -/
@[expose] def sl2FourDegE1 :
    LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) where
  carrier := {z | z.act ∈ ℝ ∙ sl2StdBasis 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x + y).act ∈ ℝ ∙ sl2StdBasis 0
    rw [LieAlgebra.DoubleExtension.add_act]; exact Submodule.add_mem _ hx hy
  smul_mem' c {x} hx := by
    change (c • x).act ∈ ℝ ∙ sl2StdBasis 0
    rw [LieAlgebra.DoubleExtension.smul_act]; exact Submodule.smul_mem _ c hx
  lie_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy
    change (⁅x, y⁆).act ∈ ℝ ∙ sl2StdBasis 0
    rw [LieAlgebra.DoubleExtension.lie_act, ← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero,
      smul_zero]
    exact Submodule.zero_mem _

/-- Twisted parabolic 4-dimensional degenerate Lie subalgebra
`span{e₁, -e₃ + e₁*, e₂*, e₃*}` of `T*𝔰𝔩(2, ℝ)`. -/
@[expose] def sl2FourDegTwisted :
    LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) where
  carrier := {z | sl2StdBasis.repr z.act 1 = 0 ∧
    sl2StdBasis.repr z.act 2 + z.dual (sl2StdBasis 0) = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy :=
    ⟨by simp [hx.1, hy.1], by
      simp only [LieAlgebra.DoubleExtension.add_act, LieAlgebra.DoubleExtension.add_dual, map_add,
        Finsupp.add_apply, LinearMap.add_apply]
      linarith [hx.2, hy.2]⟩
  smul_mem' c {x} hx :=
    ⟨by simp [hx.1], by
      simp only [LieAlgebra.DoubleExtension.smul_act, LieAlgebra.DoubleExtension.smul_dual,
        map_smul, Finsupp.smul_apply, LinearMap.smul_apply, smul_eq_mul]
      linear_combination c * hx.2⟩
  lie_mem' {x y} hx hy := by
    have hx_act : x.act = sl2StdBasis.repr x.act 0 • sl2StdBasis 0 +
        sl2StdBasis.repr x.act 2 • sl2StdBasis 2 := by
      have h := sl2_eq_sum_repr x.act
      rwa [hx.1, zero_smul, add_zero] at h
    have hy_act : y.act = sl2StdBasis.repr y.act 0 • sl2StdBasis 0 +
        sl2StdBasis.repr y.act 2 • sl2StdBasis 2 := by
      have h := sl2_eq_sum_repr y.act
      rwa [hy.1, zero_smul, add_zero] at h
    refine ⟨?_, ?_⟩
    · change sl2StdBasis.repr (⁅x, y⁆).act 1 = 0
      rw [LieAlgebra.DoubleExtension.lie_act, hx_act, hy_act]
      simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_sl2_02, lie_sl2_20]
    · change sl2StdBasis.repr (⁅x, y⁆).act 2 + (⁅x, y⁆).dual (sl2StdBasis 0) = 0
      have hact2 : sl2StdBasis.repr (⁅x, y⁆).act 2 = 0 := by
        rw [LieAlgebra.DoubleExtension.lie_act, hx_act, hy_act]
        simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_sl2_02, lie_sl2_20]
      rw [hact2, zero_add, CotangentLieAlgebra.dual_lie_apply]
      have hs1 : ⁅x.act, sl2StdBasis 0⁆ = (2 * sl2StdBasis.repr x.act 2) • sl2StdBasis 0 := by
        conv_lhs => rw [hx_act]
        simp only [add_lie, smul_lie, lie_self, lie_sl2_20, smul_zero, zero_add, smul_smul]
        ring_nf
      have hs2 : ⁅y.act, sl2StdBasis 0⁆ = (2 * sl2StdBasis.repr y.act 2) • sl2StdBasis 0 := by
        conv_lhs => rw [hy_act]
        simp only [add_lie, smul_lie, lie_self, lie_sl2_20, smul_zero, zero_add, smul_smul]
        ring_nf
      rw [hs1, hs2, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
      linear_combination -2 * y.dual (sl2StdBasis 0) * hx.2 + 2 * x.dual (sl2StdBasis 0) * hy.2

/-- Hyperbolic 4-dimensional degenerate Lie subalgebra `ℝ e₃ ⊕ 𝔰𝔩(2, ℝ)*` of `T*𝔰𝔩(2, ℝ)`. -/
@[expose] def sl2FourDegE3 :
    LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) where
  carrier := {z | z.act ∈ ℝ ∙ sl2StdBasis 2}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x + y).act ∈ ℝ ∙ sl2StdBasis 2
    rw [LieAlgebra.DoubleExtension.add_act]; exact Submodule.add_mem _ hx hy
  smul_mem' c {x} hx := by
    change (c • x).act ∈ ℝ ∙ sl2StdBasis 2
    rw [LieAlgebra.DoubleExtension.smul_act]; exact Submodule.smul_mem _ c hx
  lie_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy
    change (⁅x, y⁆).act ∈ ℝ ∙ sl2StdBasis 2
    rw [LieAlgebra.DoubleExtension.lie_act, ← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero,
      smul_zero]
    exact Submodule.zero_mem _

/-- Elliptic 4-dimensional degenerate Lie subalgebra `ℝ(e₁ - e₂) ⊕ 𝔰𝔩(2, ℝ)*` of `T*𝔰𝔩(2, ℝ)`. -/
@[expose] def sl2FourDegElliptic :
    LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) where
  carrier := {z | z.act ∈ ℝ ∙ (sl2StdBasis 0 - sl2StdBasis 1)}
  zero_mem' := by simp
  add_mem' {x y} hx hy := by
    change (x + y).act ∈ ℝ ∙ (sl2StdBasis 0 - sl2StdBasis 1)
    rw [LieAlgebra.DoubleExtension.add_act]; exact Submodule.add_mem _ hx hy
  smul_mem' c {x} hx := by
    change (c • x).act ∈ ℝ ∙ (sl2StdBasis 0 - sl2StdBasis 1)
    rw [LieAlgebra.DoubleExtension.smul_act]; exact Submodule.smul_mem _ c hx
  lie_mem' {x y} hx hy := by
    obtain ⟨a, ha⟩ := Submodule.mem_span_singleton.mp hx
    obtain ⟨b, hb⟩ := Submodule.mem_span_singleton.mp hy
    change (⁅x, y⁆).act ∈ ℝ ∙ (sl2StdBasis 0 - sl2StdBasis 1)
    rw [LieAlgebra.DoubleExtension.lie_act, ← ha, ← hb, smul_lie, lie_smul, lie_self, smul_zero,
      smul_zero]
    exact Submodule.zero_mem _

/-- Split 4-dimensional degenerate Lie subalgebra `span{e₁, e₃, e₂*, e₃*}` of `T*𝔰𝔩(2, ℝ)`. -/
@[expose] def sl2FourDegSplit :
    LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) where
  carrier := {z | sl2StdBasis.repr z.act 1 = 0 ∧ z.dual (sl2StdBasis 0) = 0}
  zero_mem' := by simp
  add_mem' hx hy := ⟨by simp [hx.1, hy.1], by simp [hx.2, hy.2]⟩
  smul_mem' c _ hx := ⟨by simp [hx.1], by simp [hx.2]⟩
  lie_mem' {x y} hx hy := by
    have hx_act : x.act = sl2StdBasis.repr x.act 0 • sl2StdBasis 0 +
        sl2StdBasis.repr x.act 2 • sl2StdBasis 2 := by
      have h := sl2_eq_sum_repr x.act
      rwa [hx.1, zero_smul, add_zero] at h
    have hy_act : y.act = sl2StdBasis.repr y.act 0 • sl2StdBasis 0 +
        sl2StdBasis.repr y.act 2 • sl2StdBasis 2 := by
      have h := sl2_eq_sum_repr y.act
      rwa [hy.1, zero_smul, add_zero] at h
    refine ⟨?_, ?_⟩
    · change sl2StdBasis.repr (⁅x, y⁆).act 1 = 0
      rw [LieAlgebra.DoubleExtension.lie_act, hx_act, hy_act]
      simp [add_lie, lie_add, smul_lie, lie_smul, lie_self, lie_sl2_02, lie_sl2_20]
    · change (⁅x, y⁆).dual (sl2StdBasis 0) = 0
      rw [CotangentLieAlgebra.dual_lie_apply]
      have hs1 : ⁅x.act, sl2StdBasis 0⁆ = (2 * sl2StdBasis.repr x.act 2) • sl2StdBasis 0 := by
        conv_lhs => rw [hx_act]
        simp only [add_lie, smul_lie, lie_self, lie_sl2_20, smul_zero, zero_add, smul_smul]
        ring_nf
      have hs2 : ⁅y.act, sl2StdBasis 0⁆ = (2 * sl2StdBasis.repr y.act 2) • sl2StdBasis 0 := by
        conv_lhs => rw [hy_act]
        simp only [add_lie, smul_lie, lie_self, lie_sl2_20, smul_zero, zero_add, smul_smul]
        ring_nf
      simp [hs1, hs2, hx.2, hy.2]

/-! ### Classification of 5-dimensional degenerate subalgebras -/

private lemma finrank_ker_dual_eq_finrank_comap_inl
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ L)) :
    Module.finrank ℝ (LinearMap.ker
      ({ toFun := fun z : H ↦ z.1.dual
         map_add' := fun _ _ ↦ rfl
         map_smul' := fun _ _ ↦ rfl } : H →ₗ[ℝ] Module.Dual ℝ L)) =
      Module.finrank ℝ (H.comap (CotangentLieAlgebra.inl (K := ℝ))) := by
  let sndMap : H →ₗ[ℝ] Module.Dual ℝ L :=
    { toFun z := z.1.dual, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let e : (H.comap (CotangentLieAlgebra.inl (K := ℝ))) ≃ₗ[ℝ] LinearMap.ker sndMap :=
    { toFun u := ⟨⟨CotangentLieAlgebra.inl u.1, u.2⟩, by
        change (CotangentLieAlgebra.inl (K := ℝ) u.1).dual = 0
        exact CotangentLieAlgebra.dual_inl u.1⟩
      map_add' u v := Subtype.ext (Subtype.ext (map_add _ u.1 v.1))
      map_smul' c u := Subtype.ext (Subtype.ext (map_smul _ c u.1))
      invFun z := ⟨z.1.1.act, by
        have hz0 : z.1.1.dual = 0 := z.2
        have heq : CotangentLieAlgebra.inl (K := ℝ) z.1.1.act = z.1.1 :=
          CotangentLieAlgebra.ext (by simp) (by simp [hz0])
        change CotangentLieAlgebra.inl z.1.1.act ∈ H
        rw [heq]; exact z.1.2⟩
      left_inv u := Subtype.ext (by simp)
      right_inv z := Subtype.ext (Subtype.ext (CotangentLieAlgebra.ext (by simp)
        (by simp [show z.1.1.dual = 0 from z.2]))) }
  exact e.finrank_eq.symm

private lemma comap_inl_map_autLift
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (F : L ≃ₗ⁅ℝ⁆ L) (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ L)) :
    (H.map (CotangentLieAlgebra.autLift F).toLieHom).comap (CotangentLieAlgebra.inl (K := ℝ)) =
      (H.comap (CotangentLieAlgebra.inl (K := ℝ))).map F.toLieHom := by
  ext u
  change CotangentLieAlgebra.inl u ∈ H.map (CotangentLieAlgebra.autLift F).toLieHom ↔
    u ∈ (H.comap (CotangentLieAlgebra.inl (K := ℝ))).map F.toLieHom
  rw [mem_map_lieSubalgebra, mem_map_lieSubalgebra]
  constructor
  · rintro ⟨z, hz, hzF⟩
    refine ⟨z.act, ?_, ?_⟩
    · have hz0 : z.dual = 0 := by
        ext w
        have h := congrArg (fun q : CotangentLieAlgebra ℝ L ↦ q.dual (F w)) hzF
        change ((CotangentLieAlgebra.autLift F) z).dual (F w) =
          (CotangentLieAlgebra.inl u).dual (F w) at h
        simpa using h
      have heq : CotangentLieAlgebra.inl z.act = z :=
        CotangentLieAlgebra.ext (by simp) (by simp [hz0])
      change CotangentLieAlgebra.inl z.act ∈ H
      rw [heq]; exact hz
    · simpa using congrArg LieAlgebra.DoubleExtension.act hzF
  · rintro ⟨x, hx, hxF⟩
    exact ⟨CotangentLieAlgebra.inl x, hx,
      CotangentLieAlgebra.ext (by simpa using hxF) (by ext w; simp)⟩

private lemma five_deg_sl2_orth_dual_ne_zero
    (H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdimH' : Module.finrank ℝ H' = 5)
    (hker_comap : Module.finrank ℝ (H'.comap (CotangentLieAlgebra.inl (K := ℝ))) = 2)
    {p₀ : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)}
    (hp₀_orth : p₀ ∈ (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H'.toSubmodule)
    (hp₀_ne : p₀ ≠ 0) :
    p₀.dual ≠ 0 := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  intro hdual0
  have heval_zero : ∀ z ∈ H', z.dual p₀.act = 0 := fun z hz ↦ by
    have hm := (M.mem_orthogonal_iff.mp hp₀_orth) z hz
    change M z p₀ = 0 at hm
    simpa [M, hdual0] using hm
  have hp₀_act_ne : p₀.act ≠ 0 := fun hf0 ↦ hp₀_ne (CotangentLieAlgebra.ext hf0 hdual0)
  let ev : Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) →ₗ[ℝ] ℝ :=
    { toFun α := α p₀.act, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  let sndH' : H' →ₗ[ℝ] Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    { toFun z := z.1.dual, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hrng_ker : LinearMap.range sndH' ≤ LinearMap.ker ev := by
    rintro _ ⟨z, rfl⟩
    exact heval_zero z.1 z.2
  have hsurj_ev : LinearMap.range ev = ⊤ := by
    rw [eq_top_iff]
    intro r _
    have hne_repr : ∃ i, sl2StdBasis.repr p₀.act i ≠ 0 := by
      by_contra! hall
      exact hp₀_act_ne (sl2StdBasis.repr.injective (by ext i; simp [hall i]))
    obtain ⟨i, hi⟩ := hne_repr
    refine ⟨(r / sl2StdBasis.repr p₀.act i) • sl2DualStdBasis i, ?_⟩
    simp [ev, sl2DualStdBasis, div_mul_cancel₀ r hi]
  have hker_ev : Module.finrank ℝ (LinearMap.ker ev) = 2 := by
    have hr := LinearMap.finrank_range_add_finrank_ker ev
    rw [hsurj_ev, finrank_top, Module.finrank_self, Subspace.dual_finrank_eq,
      finrank_sl2Real] at hr
    omega
  have hker_sndH' : Module.finrank ℝ (LinearMap.ker sndH') = 2 := by
    rw [finrank_ker_dual_eq_finrank_comap_inl H', hker_comap]
  have hrkH' := LinearMap.finrank_range_add_finrank_ker sndH'
  have hle_rng := Submodule.finrank_mono hrng_ker
  rw [hdimH', hker_sndH'] at hrkH'
  omega

private lemma five_deg_sl2_eq_borel_of_orth
    (H' : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (P : Submodule ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hP_def : P = (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H'.toSubmodule)
    (he2_H' : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H')
    (hP_le_H' : P ≤ H'.toSubmodule)
    (w : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ))
    (hwP : w ∈ P)
    (hw_dual : w.dual = sl2DualStdBasis 1)
    (hw_span : ∀ p ∈ P, ∃ r : ℝ, p = r • w) :
    H' = sl2FiveDegSubalg := by
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  have hmem_orth : ∀ {x y}, x ∈ P → y ∈ H' → M y x = 0 := fun {_ y} hx hy ↦
    (M.mem_orthogonal_iff.mp (hP_def ▸ hx)) y hy
  have hw_iso : M w w = 0 := hmem_orth hwP (hP_le_H' hwP)
  have hw_act1 : sl2StdBasis.repr w.act 1 = 0 := by
    simp only [M, CotangentLieAlgebra.metric_apply, hw_dual, sl2DualStdBasis,
      Module.Basis.coord_apply] at hw_iso
    linarith
  have hP_stab : ∀ u ∈ H', ⁅u, w⁆ ∈ P := by
    intro u hu
    rw [hP_def, M.mem_orthogonal_iff]
    intro y hy
    rw [hM.isSymm.eq y ⁅u, w⁆, hM.lieInvariant.apply_lie_cyclic hM.isSymm y u w]
    exact hmem_orth hwP (H'.lie_mem hy hu)
  obtain ⟨r₃, hr₃⟩ := hw_span ⁅CotangentLieAlgebra.inl (sl2StdBasis 2), w⁆ (hP_stab _ he2_H')
  have hr₃_val : r₃ = 2 := by
    have hs := congrArg (fun z : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↦
      z.dual (sl2StdBasis 1)) hr₃
    have hl : (⁅CotangentLieAlgebra.inl (K := ℝ) (sl2StdBasis 2), w⁆).dual =
        ⁅sl2StdBasis 2, w.dual⁆ := by ext q; simp
    rw [hl, hw_dual, lie_sl2_dual 2 1] at hs
    simpa [hw_dual, sl2DualStdBasis] using hs.symm
  have hw_act2 : sl2StdBasis.repr w.act 2 = 0 := by
    have hf := congrArg (fun z : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) ↦
      sl2StdBasis.repr z.act 2) hr₃
    rw [hr₃_val, LieAlgebra.DoubleExtension.lie_act, CotangentLieAlgebra.act_inl,
      LieAlgebra.DoubleExtension.smul_act] at hf
    conv_lhs at hf => rw [sl2_eq_sum_repr w.act]
    simp only [lie_add, lie_smul, lie_self, lie_sl2_20, lie_sl2_21, smul_zero, add_zero, smul_neg,
      map_add, map_smul, map_neg, sl2StdBasis.repr_self, Finsupp.add_apply, Finsupp.smul_apply,
      Finsupp.neg_apply, Finsupp.single_apply, smul_eq_mul] at hf
    norm_num at hf
    linarith
  let a := sl2StdBasis.repr w.act 0
  have hw_act : w.act = a • sl2StdBasis 0 := by
    have h := sl2_eq_sum_repr w.act
    simpa [hw_act1, hw_act2] using h
  have hH'_orth : H'.toSubmodule = M.orthogonal P :=
    hP_def ▸ (M.orthogonal_orthogonal hM.nondegenerate hM.isRefl H'.toSubmodule).symm
  have ha0 : a = 0 := by
    let z₀ : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
      CotangentLieAlgebra.mk ((-a) • sl2StdBasis 1) (sl2DualStdBasis 0)
    have hz₀_H' : z₀ ∈ H' := by
      change z₀ ∈ H'.toSubmodule
      rw [hH'_orth, M.mem_orthogonal_iff]
      intro p hp
      obtain ⟨r, rfl⟩ := hw_span p hp
      simp [M, z₀, hw_act, hw_dual, sl2DualStdBasis]
    have he3s_H' : CotangentLieAlgebra.inr (sl2DualStdBasis 2) ∈ H' := by
      change CotangentLieAlgebra.inr (sl2DualStdBasis 2) ∈ H'.toSubmodule
      rw [hH'_orth, M.mem_orthogonal_iff]
      intro p hp
      obtain ⟨r, rfl⟩ := hw_span p hp
      simp [M, hw_act, hw_dual, sl2DualStdBasis]
    have hbr_mem : ⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), z₀⁆ ∈ H'.toSubmodule :=
      H'.lie_mem he3s_H' hz₀_H'
    rw [hH'_orth, M.mem_orthogonal_iff] at hbr_mem
    have hm := hbr_mem w hwP
    have hbr_eq : ⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), z₀⁆ =
        CotangentLieAlgebra.inr (a • sl2DualStdBasis 0) := by
      refine CotangentLieAlgebra.ext (by simp [z₀]) ?_
      have hs : (⁅CotangentLieAlgebra.inr (sl2DualStdBasis 2), z₀⁆).dual =
          -⁅z₀.act, sl2DualStdBasis 2⁆ := by ext q; simp
      rw [hs, CotangentLieAlgebra.dual_inr]
      dsimp only [z₀]
      rw [CotangentLieAlgebra.act_mk, neg_smul, neg_lie, neg_neg, smul_lie, lie_sl2_dual 1 2]
    rw [hbr_eq] at hm
    simp only [M, CotangentLieAlgebra.metric_apply, CotangentLieAlgebra.act_inr,
      CotangentLieAlgebra.dual_inr, map_zero, zero_add, hw_act, map_smul, sl2DualStdBasis,
      Module.Basis.coord_apply, Module.Basis.repr_self, Finsupp.single_apply, smul_eq_mul] at hm
    norm_num at hm
    nlinarith
  have hw_eq : w = CotangentLieAlgebra.inr (sl2DualStdBasis 1) :=
    CotangentLieAlgebra.ext (by simp [hw_act, ha0]) (by simp [hw_dual])
  ext z
  change z ∈ H'.toSubmodule ↔ sl2StdBasis.repr z.act 1 = 0
  rw [hH'_orth, M.mem_orthogonal_iff]
  constructor
  · intro hz
    have hm := hz w hwP
    rw [hw_eq] at hm
    simpa [M, sl2DualStdBasis] using hm
  · intro hz p hp
    obtain ⟨r, rfl⟩ := hw_span p hp
    rw [hw_eq]
    simp [M, sl2DualStdBasis, hz]

/-- Every 5-dimensional degenerate Lie subalgebra of `T*𝔰𝔩(2, ℝ)` is mapped by `T*F` for some
automorphism `F` of `𝔰𝔩(2, ℝ)` onto `sl2FiveDegSubalg = span{e₁, e₃} ⊕ 𝔰𝔩(2, ℝ)*`. -/
theorem exists_autLift_map_eq_of_finrank_five_degenerate_cotangentSl2
    (H : LieSubalgebra ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (hdim : Module.finrank ℝ H = 5)
    (hdeg : H.toSubmodule ⊓ (CotangentLieAlgebra.metric ℝ
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)).orthogonal H.toSubmodule ≠ ⊥) :
    ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
      H.map (CotangentLieAlgebra.autLift F).toLieHom = sl2FiveDegSubalg := by
  let G := CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
  have hM : IsQuadraticLieForm M := inferInstance
  have hdimG : Module.finrank ℝ G = 6 := by
    rw [CotangentLieAlgebra.finrank_eq, finrank_sl2Real]
  let K₀ := H.comap (CotangentLieAlgebra.inl (K := ℝ))
  have hK₀_ne_top : K₀ ≠ ⊤ :=
    CotangentLieAlgebra.comap_inl_ne_top_of_finrank_between H
      (by rw [finrank_sl2Real, hdim]; decide) (by rw [finrank_sl2Real, hdim]; decide)
  have hdimK₀_lt : Module.finrank ℝ K₀ < 3 := by
    have hlt : K₀.toSubmodule < ⊤ := lt_top_iff_ne_top.mpr fun ht ↦
      hK₀_ne_top (by ext x; exact SetLike.ext_iff.mp ht x)
    have hf := Submodule.finrank_lt_finrank_of_lt hlt
    rwa [finrank_top, finrank_sl2Real] at hf
  let sndRes : H →ₗ[ℝ] Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    { toFun z := z.1.dual, map_add' _ _ := rfl, map_smul' _ _ := rfl }
  have hker_sndRes : Module.finrank ℝ (LinearMap.ker sndRes) = Module.finrank ℝ K₀ :=
    finrank_ker_dual_eq_finrank_comap_inl H
  have hrk := LinearMap.finrank_range_add_finrank_ker sndRes
  have hrng_le : Module.finrank ℝ (LinearMap.range sndRes) ≤ 3 :=
    (Submodule.finrank_le _).trans (by rw [Subspace.dual_finrank_eq, finrank_sl2Real])
  have hdimK₀ : Module.finrank ℝ K₀ = 2 := by
    omega
  obtain ⟨F, hF⟩ := exists_aut_sl2_two_dim_subalg K₀ hdimK₀
  refine ⟨F, ?_⟩
  let H' := H.map (CotangentLieAlgebra.autLift F).toLieHom
  have hdimH' : Module.finrank ℝ H' = 5 := by
    change Module.finrank ℝ
      (H.toSubmodule.map (CotangentLieAlgebra.autLift F).toLinearEquiv.toLinearMap) = 5
    rw [LinearEquiv.finrank_map_eq]
    exact hdim
  have hdegH' : H'.toSubmodule ⊓ M.orthogonal H'.toSubmodule ≠ ⊥ :=
    (CotangentLieAlgebra.map_autLift_degenerate_iff F H.toSubmodule).mpr hdeg
  have he0_H' : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ H' := by
    have hmem : sl2StdBasis 0 ∈ K₀.map F.toLieHom := by
      rw [hF]; change sl2StdBasis.repr (sl2StdBasis 0) 1 = 0; simp
    obtain ⟨u, hu, huF⟩ := (mem_map_lieSubalgebra _ _ _).mp hmem
    exact (mem_map_lieSubalgebra _ _ _).mpr
      ⟨CotangentLieAlgebra.inl u, hu, CotangentLieAlgebra.ext (by simpa using huF) (by ext w; simp)⟩
  have he2_H' : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ H' := by
    have hmem : sl2StdBasis 2 ∈ K₀.map F.toLieHom := by
      rw [hF]; change sl2StdBasis.repr (sl2StdBasis 2) 1 = 0; simp
    obtain ⟨u, hu, huF⟩ := (mem_map_lieSubalgebra _ _ _).mp hmem
    exact (mem_map_lieSubalgebra _ _ _).mpr
      ⟨CotangentLieAlgebra.inl u, hu, CotangentLieAlgebra.ext (by simpa using huF) (by ext w; simp)⟩
  let P := M.orthogonal H'.toSubmodule
  have hdimP : Module.finrank ℝ P = 1 := by
    rw [M.finrank_orthogonal hM.nondegenerate, hdimG]
    change 6 - Module.finrank ℝ H' = 1
    omega
  have hP_le_H' : P ≤ H'.toSubmodule := by
    obtain ⟨z, ⟨hzH, hzP⟩, hz_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hdegH'
    have hsp : ℝ ∙ (⟨z, hzP⟩ : P) = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [finrank_span_singleton (fun h ↦ hz_ne (congrArg Subtype.val h))]
      exact hdimP.symm
    intro p hp
    have hp_mem : (⟨p, hp⟩ : P) ∈ ℝ ∙ (⟨z, hzP⟩ : P) := hsp ▸ Submodule.mem_top
    obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hp_mem
    have hp_eq : p = c • z := (congrArg Subtype.val hc).symm
    rw [hp_eq]
    exact H'.toSubmodule.smul_mem c hzH
  let bP : Module.Basis (Fin 1) ℝ P := (Module.finBasis ℝ P).reindex (finCongr hdimP)
  let p₀ := (bP 0).1
  have hp₀_ne : p₀ ≠ 0 := fun h ↦ bP.ne_zero 0 (Subtype.ext h)
  have hp₀_dual_ne : p₀.dual ≠ 0 :=
    five_deg_sl2_orth_dual_ne_zero H' hdimH'
      (by rw [comap_inl_map_autLift, hF]; exact finrank_sl2BorelSubalg) (bP 0).2 hp₀_ne
  have hp₀_e0 : p₀.dual (sl2StdBasis 0) = 0 := by
    have hm := (M.mem_orthogonal_iff.mp (bP 0).2) _ he0_H'
    simpa [M] using hm
  have hp₀_e2 : p₀.dual (sl2StdBasis 2) = 0 := by
    have hm := (M.mem_orthogonal_iff.mp (bP 0).2) _ he2_H'
    simpa [M] using hm
  have hp₀_e1_ne : p₀.dual (sl2StdBasis 1) ≠ 0 := by
    intro h1
    apply hp₀_dual_ne
    rw [sl2Dual_eq_sum p₀.dual, hp₀_e0, h1, hp₀_e2]
    simp
  let w : CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) :=
    (p₀.dual (sl2StdBasis 1))⁻¹ • p₀
  have hwP : w ∈ P := P.smul_mem _ (bP 0).2
  have hw_dual : w.dual = sl2DualStdBasis 1 := by
    change (p₀.dual (sl2StdBasis 1))⁻¹ • p₀.dual = sl2DualStdBasis 1
    conv_lhs => rw [sl2Dual_eq_sum p₀.dual]
    simp [hp₀_e0, hp₀_e2, smul_smul, inv_mul_cancel₀ hp₀_e1_ne]
  have hw_span : ∀ p ∈ P, ∃ r : ℝ, p = r • w := by
    intro p hp
    have hsp := (bP.sum_repr ⟨p, hp⟩).symm
    rw [Fin.sum_univ_one] at hsp
    refine ⟨bP.repr ⟨p, hp⟩ 0 * p₀.dual (sl2StdBasis 1), ?_⟩
    have hp_eq : p = bP.repr ⟨p, hp⟩ 0 • p₀ := congrArg Subtype.val hsp
    conv_lhs => rw [hp_eq]
    simp [w, smul_smul, mul_assoc, mul_inv_cancel₀ hp₀_e1_ne]
  exact five_deg_sl2_eq_borel_of_orth H' P rfl he2_H' hP_le_H' w hwP hw_dual hw_span

/-! ### Counterexamples and repaired 5-orbit classification for 4-dimensional degenerate
subalgebras -/

/-- The third model subspace `span{e₁, e₃, e₁*, e₂*}` listed in `main.tex:709` is not closed under
the Lie bracket of `T*𝔰𝔩(2, ℝ)`, because `[e₁, e₁*] = 2 e₃*`. -/
theorem not_lie_mem_span_e1_e3_e1star_e2star :
    let G := CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    let W : Submodule ℝ G := Submodule.span ℝ
      {CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inl (sl2StdBasis 2),
       CotangentLieAlgebra.inr (sl2DualStdBasis 0), CotangentLieAlgebra.inr (sl2DualStdBasis 1)}
    CotangentLieAlgebra.inl (sl2StdBasis 0) ∈ W ∧
      CotangentLieAlgebra.inr (sl2DualStdBasis 0) ∈ W ∧
      ⁅(CotangentLieAlgebra.inl (sl2StdBasis 0) : G),
        CotangentLieAlgebra.inr (sl2DualStdBasis 0)⁆ ∉ W := by
  intro G W
  refine ⟨Submodule.subset_span (by simp), Submodule.subset_span (by simp), ?_⟩
  let φ : G →ₗ[ℝ] ℝ :=
    { toFun z := z.dual (sl2StdBasis 2)
      map_add' _ _ := by simp [G]
      map_smul' _ _ := by simp [G] }
  have hW_ker : W ≤ LinearMap.ker φ := by
    rw [Submodule.span_le]
    intro z hz
    change z.dual (sl2StdBasis 2) = 0
    rcases hz with rfl | rfl | rfl | rfl <;> simp [sl2DualStdBasis]
  intro hmem
  have h0 : φ ⁅CotangentLieAlgebra.inl (sl2StdBasis 0),
      CotangentLieAlgebra.inr (sl2DualStdBasis 0)⁆ = 0 := hW_ker hmem
  have hs : (⁅(CotangentLieAlgebra.inl (sl2StdBasis 0) : G),
      CotangentLieAlgebra.inr (sl2DualStdBasis 0)⁆).dual =
      ⁅sl2StdBasis 0, sl2DualStdBasis 0⁆ := by ext q; simp
  change (⁅(CotangentLieAlgebra.inl (sl2StdBasis 0) : G),
      CotangentLieAlgebra.inr (sl2DualStdBasis 0)⁆).dual (sl2StdBasis 2) = 0 at h0
  rw [hs, lie_sl2_dual 0 0] at h0
  simp [sl2DualStdBasis] at h0

private lemma finrank_sl2FourDegElliptic : Module.finrank ℝ sl2FourDegElliptic = 4 := by
  let e : (ℝ × Module.Dual ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) ≃ₗ[ℝ] sl2FourDegElliptic :=
    { toFun p := ⟨CotangentLieAlgebra.mk (p.1 • (sl2StdBasis 0 - sl2StdBasis 1)) p.2,
        Submodule.mem_span_singleton.mpr ⟨p.1, rfl⟩⟩
      map_add' p q := Subtype.ext (CotangentLieAlgebra.ext (by simp [add_smul]) (by simp))
      map_smul' r p := Subtype.ext (CotangentLieAlgebra.ext (by simp [mul_smul]) (by simp))
      invFun z := (sl2StdBasis.repr z.1.act 0, z.1.dual)
      left_inv p := by
        ext
        · simp
        · rfl
      right_inv z := by
        apply Subtype.ext
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp z.2
        refine CotangentLieAlgebra.ext ?_ rfl
        have hc0 : sl2StdBasis.repr z.1.act 0 = c := by
          rw [← hc]; simp
        dsimp only
        rw [CotangentLieAlgebra.act_mk, hc0, hc] }
  rw [← e.finrank_eq, Module.finrank_prod, Module.finrank_self, Subspace.dual_finrank_eq,
    finrank_sl2Real]

private lemma killingForm_aut_apply {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (F : L ≃ₗ⁅ℝ⁆ L) (u v : L) :
    killingForm ℝ L (F u) (F v) = killingForm ℝ L u v := by
  change LinearMap.trace ℝ L (LieModule.toEnd ℝ L L (F u) ∘ₗ LieModule.toEnd ℝ L L (F v)) =
    LinearMap.trace ℝ L (LieModule.toEnd ℝ L L u ∘ₗ LieModule.toEnd ℝ L L v)
  have hconj : LieModule.toEnd ℝ L L (F u) ∘ₗ LieModule.toEnd ℝ L L (F v) =
      F.toLinearEquiv.conj (LieModule.toEnd ℝ L L u ∘ₗ LieModule.toEnd ℝ L L v) := by
    ext x
    simp only [LinearEquiv.conj_apply, LinearMap.comp_apply, LieModule.toEnd_apply_apply]
    change ⁅F u, ⁅F v, x⁆⁆ = F ⁅u, ⁅v, F.symm x⁆⁆
    rw [F.map_lie, F.map_lie, F.apply_symm_apply]
  rw [hconj, LinearMap.trace_conj']

private lemma not_map_autLift_contains_e0_e2
    (H : Submodule ℝ (CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)))
    (v₀ : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    (h_inl : ∀ u, CotangentLieAlgebra.inl u ∈ H → u ∈ ℝ ∙ v₀)
    (F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    (h0 : CotangentLieAlgebra.inl (sl2StdBasis 0) ∈
      H.map (CotangentLieAlgebra.autLift F).toLinearMap)
    (h2 : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈
      H.map (CotangentLieAlgebra.autLift F).toLinearMap) : False := by
  obtain ⟨y₀, hy₀, hy₀F⟩ := Submodule.mem_map.mp h0
  obtain ⟨y₂, hy₂, hy₂F⟩ := Submodule.mem_map.mp h2
  have hy₀F' : CotangentLieAlgebra.autLift F y₀ = CotangentLieAlgebra.inl (sl2StdBasis 0) := hy₀F
  have hy₂F' : CotangentLieAlgebra.autLift F y₂ = CotangentLieAlgebra.inl (sl2StdBasis 2) := hy₂F
  have hy₀_dual : y₀.dual = 0 := by
    ext q
    have hq : (CotangentLieAlgebra.autLift F y₀).dual (F q) = 0 := by rw [hy₀F']; simp
    simpa using hq
  have hy₂_dual : y₂.dual = 0 := by
    ext q
    have hq : (CotangentLieAlgebra.autLift F y₂).dual (F q) = 0 := by rw [hy₂F']; simp
    simpa using hq
  have hy₀_inl : CotangentLieAlgebra.inl y₀.act ∈ H := by
    convert hy₀ using 1
    exact CotangentLieAlgebra.ext rfl hy₀_dual.symm
  have hy₂_inl : CotangentLieAlgebra.inl y₂.act ∈ H := by
    convert hy₂ using 1
    exact CotangentLieAlgebra.ext rfl hy₂_dual.symm
  obtain ⟨c₀, hc₀⟩ := Submodule.mem_span_singleton.mp (h_inl y₀.act hy₀_inl)
  obtain ⟨c₂, hc₂⟩ := Submodule.mem_span_singleton.mp (h_inl y₂.act hy₂_inl)
  have hf0 : F (c₀ • v₀) = sl2StdBasis 0 := by
    rw [hc₀]; simpa using congrArg LieAlgebra.DoubleExtension.act hy₀F
  have hf2 : F (c₂ • v₀) = sl2StdBasis 2 := by
    rw [hc₂]; simpa using congrArg LieAlgebra.DoubleExtension.act hy₂F
  have hc₀_ne : c₀ ≠ 0 := by
    intro h0'; rw [h0', zero_smul, map_zero] at hf0
    exact sl2StdBasis.ne_zero 0 hf0.symm
  have hrel : sl2StdBasis 2 = (c₂ / c₀) • sl2StdBasis 0 := by
    rw [← hf2, ← hf0, map_smul, map_smul, smul_smul, div_mul_cancel₀ _ hc₀_ne]
  have hr := congrArg (fun u ↦ sl2StdBasis.repr u 2) hrel
  simp at hr

/-- Genuine-carrier counterexample to the literal 4-space list in `main.tex:708-710`: the elliptic
4-dimensional Lie subalgebra `sl2FourDegElliptic = ℝ(e₁ - e₂) ⊕ 𝔰𝔩(2, ℝ)*` is metric-degenerate,
yet no `F ∈ Aut(𝔰𝔩(2, ℝ))` maps it onto any of the four subspaces listed in `main.tex:709-710`. -/
theorem counterexample_four_dim_degenerate_cotangentSl2 :
    let G := CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    let W₃ : Submodule ℝ G := Submodule.span ℝ
      {CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inl (sl2StdBasis 2),
       CotangentLieAlgebra.inr (sl2DualStdBasis 0), CotangentLieAlgebra.inr (sl2DualStdBasis 1)}
    Module.finrank ℝ sl2FourDegElliptic = 4 ∧
      sl2FourDegElliptic.toSubmodule ⊓ M.orthogonal sl2FourDegElliptic.toSubmodule ≠ ⊥ ∧
      ¬ ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
        let H' := sl2FourDegElliptic.toSubmodule.map (CotangentLieAlgebra.autLift F).toLinearMap
        H' = sl2FourDegE1.toSubmodule ∨ H' = sl2FourDegE3.toSubmodule ∨
          H' = W₃ ∨ H' = sl2FourDegSplit.toSubmodule := by
  intro G M W₃
  refine ⟨finrank_sl2FourDegElliptic, ?_, ?_⟩
  · intro hbot
    let z₀ : G := CotangentLieAlgebra.inr (sl2DualStdBasis 2)
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      have h := congrArg (fun z : G ↦ z.dual (sl2StdBasis 2)) h0
      simp [z₀, sl2DualStdBasis] at h
    have hz₀_mem : z₀ ∈ sl2FourDegElliptic.toSubmodule ⊓
        M.orthogonal sl2FourDegElliptic.toSubmodule := by
      refine ⟨?_, M.mem_orthogonal_iff.mpr fun y hy ↦ ?_⟩
      · change z₀.act ∈ ℝ ∙ (sl2StdBasis 0 - sl2StdBasis 1)
        simp [z₀]
      · change y.act ∈ ℝ ∙ (sl2StdBasis 0 - sl2StdBasis 1) at hy
        obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hy
        simp [M, z₀, ← hc, sl2DualStdBasis]
    rw [hbot, Submodule.mem_bot] at hz₀_mem
    exact hz₀_ne hz₀_mem
  · rintro ⟨F, hcases⟩
    let g₀ := sl2StdBasis 0 - sl2StdBasis 1
    have h_inl_eq : ∀ u : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
        CotangentLieAlgebra.inl u ∈ sl2FourDegElliptic.toSubmodule → u ∈ ℝ ∙ g₀ := by
      intro u hu
      change (CotangentLieAlgebra.inl u).act ∈ ℝ ∙ g₀ at hu
      simpa using hu
    have hg₀_mem : CotangentLieAlgebra.inl (F g₀) ∈
        sl2FourDegElliptic.toSubmodule.map (CotangentLieAlgebra.autLift F).toLinearMap :=
      ⟨CotangentLieAlgebra.inl g₀, by
        change (CotangentLieAlgebra.inl g₀).act ∈ ℝ ∙ g₀
        rw [CotangentLieAlgebra.act_inl]; exact Submodule.mem_span_singleton_self g₀,
        CotangentLieAlgebra.ext (by simp) (by ext q; simp)⟩
    have hκ_neg : killingForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) g₀ g₀ = -8 := by
      simp only [g₀, map_sub, LinearMap.sub_apply, sl2StdBasis, TauCeti.killingForm_slFinTwoBasis]
      norm_num
    rcases hcases with h1 | h2 | h3 | h4
    · rw [h1] at hg₀_mem
      change (CotangentLieAlgebra.inl (F g₀)).act ∈ ℝ ∙ sl2StdBasis 0 at hg₀_mem
      rw [CotangentLieAlgebra.act_inl] at hg₀_mem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg₀_mem
      have hκ := killingForm_aut_apply F g₀ g₀
      simp only [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul, sl2StdBasis,
        TauCeti.killingForm_slFinTwoBasis, hκ_neg] at hκ
      norm_num at hκ
    · rw [h2] at hg₀_mem
      change (CotangentLieAlgebra.inl (F g₀)).act ∈ ℝ ∙ sl2StdBasis 2 at hg₀_mem
      rw [CotangentLieAlgebra.act_inl] at hg₀_mem
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hg₀_mem
      have hκ := killingForm_aut_apply F g₀ g₀
      simp only [← hc, map_smul, LinearMap.smul_apply, smul_eq_mul, sl2StdBasis,
        TauCeti.killingForm_slFinTwoBasis, hκ_neg] at hκ
      norm_num at hκ
      nlinarith [sq_nonneg c]
    · exact not_map_autLift_contains_e0_e2 _ g₀ h_inl_eq F
        (h3.symm ▸ Submodule.subset_span (by simp)) (h3.symm ▸ Submodule.subset_span (by simp))
    · exact not_map_autLift_contains_e0_e2 _ g₀ h_inl_eq F
        (h4.symm ▸ ⟨by simp, by simp⟩) (h4.symm ▸ ⟨by simp, by simp⟩)

private lemma finrank_sl2FourDegTwisted : Module.finrank ℝ sl2FourDegTwisted = 4 := by
  let e : (Fin 4 → ℝ) ≃ₗ[ℝ] sl2FourDegTwisted :=
    { toFun c := ⟨CotangentLieAlgebra.mk
        (c 0 • sl2StdBasis 0 + c 1 • sl2StdBasis 2)
        ((-c 1) • sl2DualStdBasis 0 + c 2 • sl2DualStdBasis 1 + c 3 • sl2DualStdBasis 2),
        by simp, by simp [sl2DualStdBasis]⟩
      map_add' a b := Subtype.ext (CotangentLieAlgebra.ext
        (by simp [add_smul]; module)
        (by ext q; simp; ring))
      map_smul' r a := Subtype.ext (CotangentLieAlgebra.ext
        (by simp [smul_add, mul_smul])
        (by ext q; simp; ring))
      invFun z := ![sl2StdBasis.repr z.1.act 0, sl2StdBasis.repr z.1.act 2,
        z.1.dual (sl2StdBasis 1), z.1.dual (sl2StdBasis 2)]
      left_inv c := by
        ext j
        fin_cases j <;> simp [sl2DualStdBasis]
      right_inv z := by
        apply Subtype.ext
        refine CotangentLieAlgebra.ext ?_ ?_
        · have h := sl2_eq_sum_repr z.1.act
          rw [z.2.1, zero_smul, add_zero] at h
          simpa using h.symm
        · ext q
          have hd := sl2Dual_eq_sum z.1.dual
          have hq0 : z.1.dual (sl2StdBasis 0) = -sl2StdBasis.repr z.1.act 2 := by
            linarith [z.2.2]
          conv_rhs => rw [hd]
          simp [hq0, sl2DualStdBasis] }
  rw [← e.finrank_eq, Module.finrank_fin_fun]

/-- Second genuine-carrier counterexample to the literal 4-space list in `main.tex:708-710`: the
twisted parabolic 4-dimensional Lie subalgebra
`sl2FourDegTwisted = span{e₁, -e₃ + e₁*, e₂*, e₃*}` is metric-degenerate, yet no
`F ∈ Aut(𝔰𝔩(2, ℝ))` maps it onto any of the four subspaces listed in `main.tex:709-710`. -/
theorem counterexample_four_dim_degenerate_twisted_cotangentSl2 :
    let G := CotangentLieAlgebra ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    let M := CotangentLieAlgebra.metric ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)
    let W₃ : Submodule ℝ G := Submodule.span ℝ
      {CotangentLieAlgebra.inl (sl2StdBasis 0), CotangentLieAlgebra.inl (sl2StdBasis 2),
       CotangentLieAlgebra.inr (sl2DualStdBasis 0), CotangentLieAlgebra.inr (sl2DualStdBasis 1)}
    Module.finrank ℝ sl2FourDegTwisted = 4 ∧
      sl2FourDegTwisted.toSubmodule ⊓ M.orthogonal sl2FourDegTwisted.toSubmodule ≠ ⊥ ∧
      ¬ ∃ F : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ ≃ₗ⁅ℝ⁆ LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
        let H' := sl2FourDegTwisted.toSubmodule.map (CotangentLieAlgebra.autLift F).toLinearMap
        H' = sl2FourDegE1.toSubmodule ∨ H' = sl2FourDegE3.toSubmodule ∨
          H' = W₃ ∨ H' = sl2FourDegSplit.toSubmodule := by
  intro G M W₃
  refine ⟨finrank_sl2FourDegTwisted, ?_, ?_⟩
  · intro hbot
    let z₀ : G := CotangentLieAlgebra.inr (sl2DualStdBasis 1)
    have hz₀_ne : z₀ ≠ 0 := by
      intro h0
      have h := congrArg (fun z : G ↦ z.dual (sl2StdBasis 1)) h0
      simp [z₀, sl2DualStdBasis] at h
    have hz₀_mem : z₀ ∈ sl2FourDegTwisted.toSubmodule ⊓
        M.orthogonal sl2FourDegTwisted.toSubmodule := by
      refine ⟨⟨by simp [z₀], by simp [z₀, sl2DualStdBasis]⟩, M.mem_orthogonal_iff.mpr fun y hy ↦ ?_⟩
      simp [M, z₀, sl2DualStdBasis, hy.1]
    rw [hbot, Submodule.mem_bot] at hz₀_mem
    exact hz₀_ne hz₀_mem
  · rintro ⟨F, hcases⟩
    have h_inl_eq : ∀ u : LieAlgebra.SpecialLinear.sl (Fin 2) ℝ,
        CotangentLieAlgebra.inl u ∈ sl2FourDegTwisted.toSubmodule →
        u ∈ ℝ ∙ sl2StdBasis 0 := by
      intro u hu
      have hu1 : sl2StdBasis.repr u 1 = 0 := hu.1
      have hu2 : sl2StdBasis.repr u 2 = 0 := by simpa using hu.2
      have h := sl2_eq_sum_repr u
      rw [hu1, hu2, zero_smul, zero_smul, add_zero, add_zero] at h
      exact Submodule.mem_span_singleton.mpr ⟨sl2StdBasis.repr u 0, h.symm⟩
    rcases hcases with h1 | h2 | h3 | h4
    · have hz_all : ∀ i : Fin 3, sl2DualStdBasis i (F (sl2StdBasis 0)) = 0 := by
        intro i
        have hi_mem : CotangentLieAlgebra.inr (sl2DualStdBasis i) ∈ sl2FourDegE1.toSubmodule := by
          change (CotangentLieAlgebra.inr (sl2DualStdBasis i) : G).act ∈ ℝ ∙ sl2StdBasis 0; simp
        rw [← h1] at hi_mem
        obtain ⟨yi, hyi, hyiF⟩ := Submodule.mem_map.mp hi_mem
        have hyi_act : yi.act = 0 := by
          have hact : F yi.act = 0 := by
            simpa using congrArg LieAlgebra.DoubleExtension.act hyiF
          exact F.injective (hact.trans (map_zero F).symm)
        have hyi_dual0 : yi.dual (sl2StdBasis 0) = 0 := by
          have h2 := hyi.2
          rw [hyi_act, map_zero, Finsupp.zero_apply, zero_add] at h2
          exact h2
        have hyiF' :
            CotangentLieAlgebra.autLift F yi = CotangentLieAlgebra.inr (sl2DualStdBasis i) := hyiF
        have hdi : (CotangentLieAlgebra.autLift F yi).dual (F (sl2StdBasis 0)) = 0 := by
          simpa using hyi_dual0
        rw [hyiF'] at hdi
        simpa using hdi
      have hF0 : F (sl2StdBasis 0) = 0 := by
        rw [sl2_eq_sum_repr (F (sl2StdBasis 0))]
        have h0 := hz_all 0; have h1' := hz_all 1; have h2' := hz_all 2
        simp only [sl2DualStdBasis_apply] at h0 h1' h2'
        simp [h0, h1', h2']
      exact sl2StdBasis.ne_zero 0 (F.injective (hF0.trans (map_zero F).symm))
    · have he2_E3 : CotangentLieAlgebra.inl (sl2StdBasis 2) ∈ sl2FourDegE3.toSubmodule := by
        change (CotangentLieAlgebra.inl (sl2StdBasis 2) : G).act ∈ ℝ ∙ sl2StdBasis 2
        rw [CotangentLieAlgebra.act_inl]
        exact Submodule.mem_span_singleton_self _
      rw [← h2] at he2_E3
      obtain ⟨y, hy, hyF⟩ := Submodule.mem_map.mp he2_E3
      have hyF' : CotangentLieAlgebra.autLift F y = CotangentLieAlgebra.inl (sl2StdBasis 2) := hyF
      have hy_dual : y.dual = 0 := by
        ext q
        have hq : (CotangentLieAlgebra.autLift F y).dual (F q) = 0 := by rw [hyF']; simp
        simpa using hq
      have hy_inl : CotangentLieAlgebra.inl y.act ∈ sl2FourDegTwisted.toSubmodule := by
        convert hy using 1
        exact CotangentLieAlgebra.ext rfl hy_dual.symm
      obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp (h_inl_eq y.act hy_inl)
      have hFe : F (c • sl2StdBasis 0) = sl2StdBasis 2 := by
        rw [hc]; simpa using congrArg LieAlgebra.DoubleExtension.act hyF
      have hκ := killingForm_aut_apply F (c • sl2StdBasis 0) (c • sl2StdBasis 0)
      rw [hFe] at hκ
      simp only [map_smul, LinearMap.smul_apply, smul_eq_mul, sl2StdBasis,
        TauCeti.killingForm_slFinTwoBasis] at hκ
      norm_num at hκ
    · exact not_map_autLift_contains_e0_e2 _ (sl2StdBasis 0) h_inl_eq F
        (h3.symm ▸ Submodule.subset_span (by simp)) (h3.symm ▸ Submodule.subset_span (by simp))
    · exact not_map_autLift_contains_e0_e2 _ (sl2StdBasis 0) h_inl_eq F
        (h4.symm ▸ ⟨by simp, by simp⟩) (h4.symm ▸ ⟨by simp, by simp⟩)

end Sl2Cotangent

end Papers.arxiv_2302_09660

end
