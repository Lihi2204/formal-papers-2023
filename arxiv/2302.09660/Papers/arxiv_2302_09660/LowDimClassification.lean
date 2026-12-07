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

public import Papers.arxiv_2302_09660.DoubleExtensionAndSln
public import Papers.arxiv_2302_09660.CotangentSl2

/-!
# Classification of $k$-Symplectic Structures on Quadratic Lie Algebras of Dimension $\le 6$

This module formalizes the Section 3 classification (`main.tex:573-608`) and Tables 1–4
(`main.tex:832-929`) of Ait Brik and Boucetta (`arXiv:2302.09660v1`) across all indecomposable
(and discussed decomposable) quadratic real Lie algebras of dimension $\le 6$:

* **Dimension 3** (`main.tex:576`, Table 1):
  $\mathfrak{su}(2)$ admits no $k$-symplectic structure (`isEmpty_kSymplecticStructure_su2`), while
  $\mathfrak{sl}(2, \mathbb{R})$ admits a $k$-symplectic structure if and only if $k = 2$
  (`nonempty_kSymplecticStructure_sl2_iff`).
* **Dimension 4** (`main.tex:578-580`, Table 2):
  $\mathrm{osc}(4, \lambda)$ (`isEmpty_kSymplecticStructure_osc4`), $\mathfrak{g}_{1,4}$
  (`LieAlgG14`, `isEmpty_kSymplecticStructure_g14`), and the decomposable algebras
  $\mathfrak{su}(2) \times \mathbb{R}$ (`isEmpty_kSymplecticStructure_su2_prod_real`) and
  $\mathfrak{sl}(2, \mathbb{R}) \times \mathbb{R}$ (`isEmpty_kSymplecticStructure_sl2_prod_real`)
  admit no $k$-symplectic structure for any $k$.
* **Dimension 5** (`main.tex:582-584`, Table 3):
  $\mathfrak{g}_{1,5}$ (`LieAlgG15`, 3-step nilpotent and non-abelian, matching the printed Table 3
  brackets `lieAlgG15_brackets`) admits no $k$-symplectic structure for any $k$
  (`isEmpty_kSymplecticStructure_g15`), nor do the decomposable algebras
  $\mathrm{osc}(4, \lambda) \times \mathbb{R}$ and $\mathfrak{g}_{1,4} \times \mathbb{R}$.
* **Dimension 6** (`main.tex:586-608`, Table 4):
  - Double extensions with non-nilpotent derivation: $\mathrm{osc}(6, (\lambda_1, \lambda_2))$,
    $\mathfrak{l}_{2, \lambda}$ (`LieAlgL2`), repaired $\mathfrak{n}_2(2, 2)$ (`LieAlgN2`, together
    with the Jacobi failure `not_jacobi_literal_table4_n2` for the literal `-e₃` entry in
    `main.tex:911`), $\mathfrak{n}_3(2, 2)$ (`LieAlgN3`), $\mathfrak{n}_4(2, 2)$ (`LieAlgN4`),
    $\mathfrak{n}_5(2, 2)$ (`LieAlgN5`), and $\mathfrak{n}_6(2, 2)$ (`LieAlgN6`) admit no
    $k$-symplectic structure for any $k$.
  - The remaining 6-dimensional indecomposable algebras admitting $k$-symplectic structures,
    $\mathfrak{n}_1(2, 2)$ and $\mathfrak{so}(3, 1)$, are formalized in
    `SixDimClassification.lean`.
  - $T^*\mathfrak{su}(2)$ (no $k$-symplectic structure) and $T^*\mathfrak{sl}(2, \mathbb{R})$
    ($k$-symplectic if and only if $k = 2$, refuting Proposition 3.2 at `main.tex:798-800`) are
    proved in `CotangentSU2.lean` and `CotangentSl2.lean`.

## Source correspondence

* Section 3 low-dimensional classification (`main.tex:573-608`).
* Tables 1–4 (`main.tex:832-929`).

## Formalization Notes

* **Table 4 entry for $\mathfrak{n}_2(2, 2)$ (`main.tex:911`)**: The printed bracket
  $[e_6, e_5] = -t e_4 - e_3$ violates the Jacobi identity on $(e_6, e_2, e_5)$ for every
  $t \in \mathbb{R}$ (`not_jacobi_literal_table4_n2`); Baum and Kath's double-extension bracket
  $[e_6, e_5] = -t e_4 - e_5$ (`LieAlgN2`) satisfies Jacobi, preserves the printed metric, and
  admits no $k$-symplectic structure (`isEmpty_kSymplecticStructure_n2`).
* **Minor prose slip (`main.tex:582`)**: For 5-dimensional nilpotent $\mathfrak{g}_{1,5}$,
  `main.tex:582` writes "no 5-symplectic structure" where dimension $5 = r(k + 1)$ forces $k = 4$
  ($(5 - 1)$-symplectic); `isEmpty_kSymplecticStructure_g15` rules out all $k$.
-/

public section

noncomputable section

namespace Papers.arxiv_2302_09660

open LieAlgebra Matrix Module
open scoped Papers.arxiv_2302_09660

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### Finite-dimensional abelian quadratic base spaces and nilpotency helpers -/

/-- Coordinate space `ℝ^m` endowed with the trivial (abelian) real Lie algebra structure, serving as
the abelian base of double-extension quadratic Lie algebras in dimensions 4, 5, and 6. -/
@[ext]
structure AbelianLieSpace (m : ℕ) where
  /-- Underlying coordinate vector in `Fin m → ℝ`. -/
  vec : Fin m → ℝ

namespace AbelianLieSpace

variable {m : ℕ}

instance : Zero (AbelianLieSpace m) := ⟨⟨0⟩⟩
instance : Add (AbelianLieSpace m) := ⟨fun u v ↦ ⟨u.vec + v.vec⟩⟩
instance : Neg (AbelianLieSpace m) := ⟨fun u ↦ ⟨-u.vec⟩⟩
instance : Sub (AbelianLieSpace m) := ⟨fun u v ↦ ⟨u.vec - v.vec⟩⟩
instance {S : Type*} [SMul S ℝ] : SMul S (AbelianLieSpace m) := ⟨fun c u ↦ ⟨c • u.vec⟩⟩

@[simp] lemma zero_vec : (0 : AbelianLieSpace m).vec = 0 := (rfl)
@[simp] lemma add_vec (u v : AbelianLieSpace m) : (u + v).vec = u.vec + v.vec := (rfl)
@[simp] lemma neg_vec (u : AbelianLieSpace m) : (-u).vec = -u.vec := (rfl)
@[simp] lemma sub_vec (u v : AbelianLieSpace m) : (u - v).vec = u.vec - v.vec := (rfl)
@[simp] lemma smul_vec {S : Type*} [SMul S ℝ] (c : S) (u : AbelianLieSpace m) :
    (c • u).vec = c • u.vec := (rfl)

instance : AddCommGroup (AbelianLieSpace m) where
  add_assoc _ _ _ := AbelianLieSpace.ext (add_assoc _ _ _)
  zero_add _ := AbelianLieSpace.ext (zero_add _)
  add_zero _ := AbelianLieSpace.ext (add_zero _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel _ := AbelianLieSpace.ext (neg_add_cancel _)
  sub_eq_add_neg _ _ := AbelianLieSpace.ext (sub_eq_add_neg _ _)
  add_comm _ _ := AbelianLieSpace.ext (add_comm _ _)

instance : Module ℝ (AbelianLieSpace m) where
  one_smul _ := AbelianLieSpace.ext (one_smul ℝ _)
  mul_smul r s _ := AbelianLieSpace.ext (mul_smul r s _)
  smul_zero r := AbelianLieSpace.ext (smul_zero r)
  smul_add r _ _ := AbelianLieSpace.ext (smul_add r _ _)
  add_smul r s _ := AbelianLieSpace.ext (add_smul r s _)
  zero_smul _ := AbelianLieSpace.ext (zero_smul ℝ _)

/-- Linear equivalence `AbelianLieSpace m ≃ₗ[ℝ] (Fin m → ℝ)`. -/
def equivFun : AbelianLieSpace m ≃ₗ[ℝ] (Fin m → ℝ) where
  toFun u := u.vec
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun v := ⟨v⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance : FiniteDimensional ℝ (AbelianLieSpace m) :=
  Module.Finite.equiv (equivFun (m := m)).symm

lemma finrank_eq (m : ℕ) : Module.finrank ℝ (AbelianLieSpace m) = m := by
  rw [(equivFun (m := m)).finrank_eq, Module.finrank_fin_fun]

instance : LieRing (AbelianLieSpace m) where
  bracket _ _ := 0
  add_lie _ _ _ := (zero_add 0).symm
  lie_add _ _ _ := (zero_add 0).symm
  lie_self _ := rfl
  leibniz_lie _ _ _ := (zero_add 0).symm

instance : LieAlgebra ℝ (AbelianLieSpace m) where
  lie_smul _ _ _ := (smul_zero _).symm

instance : IsLieAbelian (AbelianLieSpace m) := ⟨fun _ _ ↦ rfl⟩

/-- Symmetric bilinear form `u ↦ v ↦ uᵀ M v` on `AbelianLieSpace m` associated to a matrix `M`. -/
def matrixForm (M : Matrix (Fin m) (Fin m) ℝ) : LinearMap.BilinForm ℝ (AbelianLieSpace m) where
  toFun u :=
    { toFun v := dotProduct u.vec (M *ᵥ v.vec)
      map_add' v₁ v₂ := by simp [Matrix.mulVec_add, dotProduct_add]
      map_smul' c v := by simp [Matrix.mulVec_smul, dotProduct_smul] }
  map_add' u₁ u₂ := by ext v; simp [add_dotProduct]
  map_smul' c u := by ext v; simp [smul_dotProduct]

@[simp]
lemma matrixForm_apply (M : Matrix (Fin m) (Fin m) ℝ) (u v : AbelianLieSpace m) :
    matrixForm M u v = dotProduct u.vec (M *ᵥ v.vec) := (rfl)

/-- Any symmetric invertible matrix `M` (`Mᵀ = M`, `M * N = 1`) defines a `IsQuadraticLieForm` on
`AbelianLieSpace m`. -/
theorem isQuadraticMatrixForm {M N : Matrix (Fin m) (Fin m) ℝ} (hsymm : Mᵀ = M)
    (hMN : M * N = 1) : IsQuadraticLieForm (matrixForm M) where
  isSymm := ⟨fun u v ↦ by
    rw [matrixForm_apply, matrixForm_apply, dotProduct_mulVec, dotProduct_comm,
      ← Matrix.mulVec_transpose, hsymm]⟩
  nondegenerate := by
    have hsep : (matrixForm M).SeparatingLeft := by
      intro u hu
      ext i
      have h0 := hu ⟨N *ᵥ Pi.single i 1⟩
      simp only [matrixForm_apply, Matrix.mulVec_mulVec, hMN, Matrix.one_mulVec,
        dotProduct_single, mul_one] at h0
      exact h0
    refine ⟨hsep, fun v hv ↦ hsep v fun u ↦ ?_⟩
    rw [matrixForm_apply, dotProduct_mulVec, dotProduct_comm, ← Matrix.mulVec_transpose, hsymm]
    exact hv u
  lieInvariant _ _ _ := by simp [trivial_lie_zero]

/-- Skew-symmetric derivation on `(AbelianLieSpace m, matrixForm M)` given by a matrix `T`. -/
def matrixSkewDeriv (M T : Matrix (Fin m) (Fin m) ℝ)
    (hskew : ∀ u v : Fin m → ℝ,
      dotProduct (T *ᵥ u) (M *ᵥ v) + dotProduct u (M *ᵥ (T *ᵥ v)) = 0) :
    skewDerivations (matrixForm M) :=
  skewDerivationOfAbelian (matrixForm M)
    { toFun u := ⟨T *ᵥ u.vec⟩
      map_add' u v := AbelianLieSpace.ext (Matrix.mulVec_add T u.vec v.vec)
      map_smul' c u := AbelianLieSpace.ext (Matrix.mulVec_smul T c u.vec) }
    fun u v ↦ hskew u.vec v.vec

@[simp]
lemma coe_matrixSkewDeriv_vec (M T : Matrix (Fin m) (Fin m) ℝ)
    (hskew : ∀ u v : Fin m → ℝ,
      dotProduct (T *ᵥ u) (M *ᵥ v) + dotProduct u (M *ᵥ (T *ᵥ v)) = 0)
    (u : AbelianLieSpace m) :
    ((matrixSkewDeriv M T hskew).1 u).vec = T *ᵥ u.vec :=
  congrArg AbelianLieSpace.vec (coe_skewDerivationOfAbelian_apply (matrixForm M) _ _ u)

end AbelianLieSpace

private lemma not_isNilpotent_of_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : Module.End ℝ V} {u : V} (hu : u ≠ 0) {c : ℝ} (hc : c ≠ 0) (hf : f u = c • u) :
    ¬ IsNilpotent f := by
  rintro ⟨m, hm⟩
  have hpow : ∀ r : ℕ, (f ^ r) u = (c ^ r) • u := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, ih, map_smul, hf, smul_smul,
        pow_succ]
  have h0 : (c ^ m) • u = 0 := by rw [← hpow m, hm, LinearMap.zero_apply]
  exact hc (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hu))

private lemma not_isNilpotent_of_sq_smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {f : Module.End ℝ V} {u : V} (hu : u ≠ 0) {c : ℝ} (hc : c ≠ 0) (hf : f (f u) = c • u) :
    ¬ IsNilpotent f := by
  rintro ⟨m, hm⟩
  have hpow : ∀ r : ℕ, (f ^ (2 * r)) u = (c ^ r) • u := by
    intro r
    induction r with
    | zero => simp
    | succ r ih =>
      have h2 : 2 * (r + 1) = 2 * r + 2 := by omega
      have hstep : f ^ (2 * r + 2) = f ^ (2 * r) * (f * f) := by rw [pow_add, sq]
      rw [h2, hstep, Module.End.mul_eq_comp, LinearMap.comp_apply,
        Module.End.mul_eq_comp, LinearMap.comp_apply, hf, map_smul, ih, smul_smul, pow_succ']
  have h0 : (c ^ m) • u = 0 := by
    rw [← hpow m]
    have hmul : 2 * m = m + m := two_mul m
    rw [hmul, pow_add, Module.End.mul_eq_comp, LinearMap.comp_apply, hm, LinearMap.zero_apply]
  exact hc (eq_zero_of_pow_eq_zero ((smul_eq_zero.mp h0).resolve_right hu))

/-- When `A` is nilpotent (`A^r = 0`), the double extension `DoubleExt BL A` of an abelian quadratic
Lie algebra `(L, BL)` is a nilpotent Lie algebra. -/
theorem isNilpotent_doubleExt_of_pow_eq_zero {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [IsLieAbelian L] (BL : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm BL]
    (A : skewDerivations BL) {r : ℕ} (hr : A.1.toLinearMap ^ r = 0) :
    LieRing.IsNilpotent (DoubleExt BL A) := by
  let f := A.1.toLinearMap
  let subM : ℕ → Submodule ℝ (DoubleExt BL A) := fun k ↦
    { carrier := {z : DoubleExt BL A |
        DoubleExt.coordBar z = 0 ∧ z.mid ∈ LinearMap.range (f ^ k)}
      zero_mem' := ⟨rfl, ⟨0, map_zero _⟩⟩
      add_mem' ha hb := ⟨by simp [ha.1, hb.1], add_mem ha.2 hb.2⟩
      smul_mem' c _ ha := ⟨by simp [ha.1], Submodule.smul_mem _ c ha.2⟩ }
  have hlcs_le : ∀ k : ℕ,
      (LieModule.lowerCentralSeries ℝ (DoubleExt BL A) (DoubleExt BL A) (k + 1)).toSubmodule ≤
        subM k := by
    intro k
    induction k with
    | zero =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x, -, y, -, rfl⟩
      exact ⟨DoubleExt.coordBar_lie x y, ⟨(⁅x, y⁆).mid, by simp⟩⟩
    | succ k ih =>
      rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
        Submodule.span_le]
      rintro _ ⟨x, -, z, hz, rfl⟩
      obtain ⟨hzBar, u, hu⟩ := ih hz
      refine ⟨DoubleExt.coordBar_lie x z, ⟨DoubleExt.coordBar x • u, ?_⟩⟩
      rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply, map_smul, hu, map_smul,
        DoubleExt.mid_lie, trivial_lie_zero, hzBar, zero_smul, sub_zero, zero_add]
      rfl
  have hlcs_bot : LieModule.lowerCentralSeries ℝ (DoubleExt BL A) (DoubleExt BL A) (r + 2) = ⊥ := by
    rw [eq_bot_iff]
    change (LieModule.lowerCentralSeries ℝ (DoubleExt BL A) (DoubleExt BL A) (r + 2)).toSubmodule ≤
      (⊥ : LieSubmodule ℝ (DoubleExt BL A) (DoubleExt BL A)).toSubmodule
    rw [LieModule.lowerCentralSeries_succ, LieSubmodule.lieIdeal_oper_eq_linear_span',
      LieSubmodule.bot_toSubmodule, Submodule.span_le]
    rintro _ ⟨x, -, z, hz, rfl⟩
    obtain ⟨hzBar, u, hu⟩ := hlcs_le r hz
    have hz_mid : z.mid = 0 := by rw [← hu, hr, LinearMap.zero_apply]
    rw [SetLike.mem_coe, Submodule.mem_bot]
    refine DoubleExt.ext ?_ ?_ (DoubleExt.coordBar_lie x z)
    · simp [hz_mid]
    · rw [DoubleExt.mid_lie]
      simp [hzBar, hz_mid, trivial_lie_zero]
  exact (LieModule.isNilpotent_iff ℝ (DoubleExt BL A) (DoubleExt BL A)).mpr ⟨r + 2, hlcs_bot⟩

/-! ### Dimension 3: $\mathfrak{su}(2)$ and $\mathfrak{sl}(2, \mathbb{R})$ -/

/-- `𝔰𝔲(2)` admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_su2 (k : ℕ) :
    IsEmpty (KSymplecticStructure k TauCeti.SU2.lieAlgebra) := by
  refine ⟨fun S ↦ ?_⟩
  have hprod : S.rankFactor * (k + 1) = 3 :=
    S.finrank_eq.symm.trans TauCeti.SU2.finrank_lieAlgebra
  have hk_pos : 0 < k := S.hk
  have hrf_pos : 0 < S.rankFactor := S.hrankFactor
  have hrf : S.rankFactor = 1 ∧ k = 2 := by
    generalize S.rankFactor = rf at hprod hrf_pos
    rcases rf with _ | _ | r
    · omega
    · exact ⟨rfl, by omega⟩
    · exfalso; nlinarith
  have hdim2 : Module.finrank ℝ S.subalg = 2 := by
    rw [S.finrank_subalg, hrf.1, hrf.2]
  exact not_finrank_eq_two_lieSubalgebra_su2 S.subalg hdim2

/-- `𝔰𝔩(2, ℝ)` admits a $k$-symplectic structure if and only if `k = 2`. -/
theorem nonempty_kSymplecticStructure_sl2_iff (k : ℕ) :
    Nonempty (KSymplecticStructure k (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) ↔ k = 2 := by
  constructor
  · rintro ⟨S⟩
    have hdim : Module.finrank ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ) = 3 := by
      rw [Module.finrank_eq_card_basis sl2StdBasis, Fintype.card_fin]
    have hprod : S.rankFactor * (k + 1) = 3 := S.finrank_eq.symm.trans hdim
    have hk_pos : 0 < k := S.hk
    have hrf_pos : 0 < S.rankFactor := S.hrankFactor
    generalize S.rankFactor = rf at hprod hrf_pos
    rcases rf with _ | _ | r
    · omega
    · omega
    · exfalso; nlinarith
  · rintro rfl
    exact ⟨sl2ExampleTwoSymplectic 0⟩

/-! ### Dimension 4: $\mathrm{osc}(4, \lambda)$, $\mathfrak{g}_{1,4}$, and decomposable products -/

/-- The 4-dimensional oscillator Lie algebra `osc(4, λ)` (`λ ≠ 0`) admits no $k$-symplectic
structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_osc4 {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (OscLieAlgebra 1 ![lam])) :=
  isEmpty_kSymplecticStructure_osc (by decide) (fun i ↦ by fin_cases i; exact hlam) k

/-- Base metric matrix `[[0, 1], [1, 0]]` of `𝔤_{1,4}`. -/
def g14MatrixM : Matrix (Fin 2) (Fin 2) ℝ := !![0, 1; 1, 0]

/-- Skew-symmetric derivation matrix `[[1, 0], [0, -1]]` of `𝔤_{1,4}`. -/
def g14MatrixT : Matrix (Fin 2) (Fin 2) ℝ := !![1, 0; 0, -1]

instance instIsQuadraticG14Base :
    IsQuadraticLieForm (AbelianLieSpace.matrixForm g14MatrixM) :=
  AbelianLieSpace.isQuadraticMatrixForm (N := g14MatrixM)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [g14MatrixM])
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [g14MatrixM, Matrix.mul_apply])

/-- Skew-symmetric derivation defining `𝔤_{1,4}` (`[e₄, e₂] = e₂, [e₄, e₃] = -e₃`). -/
def g14SkewDeriv : skewDerivations (AbelianLieSpace.matrixForm g14MatrixM) :=
  AbelianLieSpace.matrixSkewDeriv g14MatrixM g14MatrixT fun u v ↦ by
    simp [g14MatrixM, g14MatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_two]; ring

/-- Indecomposable 4-dimensional solvable quadratic Lie algebra `𝔤_{1,4}` (`main.tex:858`). -/
abbrev LieAlgG14 : Type :=
  DoubleExt (AbelianLieSpace.matrixForm g14MatrixM) g14SkewDeriv

/-- `𝔤_{1,4}` admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_g14 (k : ℕ) :
    IsEmpty (KSymplecticStructure k LieAlgG14) := by
  refine isEmpty_kSymplecticStructure_doubleExt
    (AbelianLieSpace.matrixForm g14MatrixM) g14SkewDeriv ?_ k
  refine not_isNilpotent_of_smul (u := ⟨![1, 0]⟩) ?_ one_ne_zero ?_
  · intro h; simpa using congrFun (congrArg AbelianLieSpace.vec h) 0
  · ext i; fin_cases i <;> simp [g14SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g14MatrixT,
      Matrix.mulVec, dotProduct]

/-- Standard positive-definite 1-dimensional quadratic form on `AbelianLieSpace 1`. -/
def abelianOneForm : LinearMap.BilinForm ℝ (AbelianLieSpace 1) :=
  AbelianLieSpace.matrixForm !![1]

instance instIsQuadraticAbelianOneForm : IsQuadraticLieForm abelianOneForm :=
  AbelianLieSpace.isQuadraticMatrixForm (N := !![1])
    (by ext i j; fin_cases i; fin_cases j; rfl)
    (by ext i j; fin_cases i; fin_cases j; simp [Matrix.mul_apply])

/-- For any quadratic Lie algebra `(L, BL)` with trivial center, `L × ℝ` has 1-dimensional
nondegenerate center and therefore admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_prod_abelianOne {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (BL : LinearMap.BilinForm ℝ L) [IsQuadraticLieForm BL]
    (hZ : LieAlgebra.center ℝ L = ⊥) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (L × AbelianLieSpace 1)) := by
  let M := prodQuadraticForm BL abelianOneForm
  have hmemZ : ∀ p : L × AbelianLieSpace 1,
      p ∈ LieAlgebra.center ℝ (L × AbelianLieSpace 1) ↔ p.1 = 0 := by
    intro p
    rw [LieModule.mem_maxTrivSubmodule]
    constructor
    · intro hp
      have hp1 : p.1 ∈ (LieAlgebra.center ℝ L).toSubmodule := by
        change p.1 ∈ LieAlgebra.center ℝ L
        rw [LieModule.mem_maxTrivSubmodule]
        intro x
        exact congrArg Prod.fst (hp (x, 0))
      rwa [hZ, LieSubmodule.bot_toSubmodule, Submodule.mem_bot] at hp1
    · intro hp0 q
      exact Prod.ext (by simp [hp0]) rfl
  let eZ : ℝ ≃ₗ[ℝ] LieAlgebra.center ℝ (L × AbelianLieSpace 1) :=
    { toFun t := ⟨(0, ⟨![t]⟩), (hmemZ _).mpr rfl⟩
      map_add' a b := Subtype.ext (Prod.ext (by simp) (AbelianLieSpace.ext (funext fun i ↦ by
        fin_cases i; simp)))
      map_smul' r a := Subtype.ext (Prod.ext (by simp) (AbelianLieSpace.ext (funext fun i ↦ by
        fin_cases i; simp)))
      invFun z := z.1.2.vec 0
      left_inv t := rfl
      right_inv z := by
        apply Subtype.ext
        refine Prod.ext ((hmemZ z.1).mp z.2).symm ?_
        ext i; fin_cases i; rfl }
  have hdimZ : Module.finrank ℝ (LieAlgebra.center ℝ (L × AbelianLieSpace 1)) = 1 := by
    rw [← eZ.finrank_eq, Module.finrank_self]
  have hndZ : (M.restrict (LieAlgebra.center ℝ (L × AbelianLieSpace 1)).toSubmodule).Nondegenerate
      := by
    have hsep :
        (M.restrict (LieAlgebra.center ℝ (L × AbelianLieSpace 1)).toSubmodule).SeparatingLeft := by
      intro z hz
      have h0 := hz (eZ 1)
      have hz1 : z.1.1 = 0 := (hmemZ z.1).mp z.2
      have heZ1 : (eZ 1).1 = (0, ⟨![1]⟩) := rfl
      rw [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply, heZ1] at h0
      simp only [M, prodQuadraticForm_apply, hz1, map_zero, zero_add,
        abelianOneForm, AbelianLieSpace.matrixForm_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_one, Matrix.of_apply, Matrix.cons_val_zero, mul_one] at h0
      exact eZ.symm.injective h0
    exact ⟨hsep, fun y hy ↦ hsep y fun x ↦ by
      have hx := hy x
      simp only [LinearMap.BilinForm.restrict_apply, LinearMap.domRestrict_apply] at hx ⊢
      rwa [(IsQuadraticLieForm.isSymm (B := M)).eq y.1 x.1]⟩
  exact isEmpty_kSymplectic_of_finrank_center_eq_one M hdimZ hndZ k

private lemma center_eq_bot_of_isSimple {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    [LieAlgebra.IsSimple ℝ L] : LieAlgebra.center ℝ L = ⊥ := by
  rcases LieAlgebra.IsSimple.eq_bot_or_eq_top (LieAlgebra.center ℝ L) with hbot | htop
  · exact hbot
  · exfalso
    refine LieAlgebra.IsSimple.non_abelian (R := ℝ) (L := L) ⟨fun x y ↦ ?_⟩
    have hy : y ∈ LieAlgebra.center ℝ L := htop ▸ LieSubmodule.mem_top y
    exact (LieModule.mem_maxTrivSubmodule ℝ L L y).mp hy x

/-- Decomposable 4-dimensional quadratic Lie algebra `𝔰𝔲(2) × ℝ` admits no $k$-symplectic
structure. -/
theorem isEmpty_kSymplecticStructure_su2_prod_real (k : ℕ) :
    IsEmpty (KSymplecticStructure k (TauCeti.SU2.lieAlgebra × AbelianLieSpace 1)) :=
  isEmpty_kSymplecticStructure_prod_abelianOne
    (killingForm ℝ _) center_eq_bot_of_isSimple k

/-- Decomposable 4-dimensional quadratic Lie algebra `𝔰𝔩(2, ℝ) × ℝ` admits no $k$-symplectic
structure. -/
theorem isEmpty_kSymplecticStructure_sl2_prod_real (k : ℕ) :
    IsEmpty (KSymplecticStructure k
      (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ × AbelianLieSpace 1)) :=
  isEmpty_kSymplecticStructure_prod_abelianOne
    (killingForm ℝ (LieAlgebra.SpecialLinear.sl (Fin 2) ℝ)) center_eq_bot_of_isSimple k

/-! ### Dimension 5: $\mathfrak{g}_{1,5}$ and decomposable products -/

/-- Base metric matrix `diag(-1, 1, 1)` of `𝔤_{1,5}`. -/
def g15MatrixM : Matrix (Fin 3) (Fin 3) ℝ := !![-1, 0, 0; 0, 1, 0; 0, 0, 1]

/-- Nilpotent skew-symmetric derivation matrix of `𝔤_{1,5}` (`[e₅, e₂] = e₃`,
`[e₅, e₃] = e₂ - e₄`, `[e₅, e₄] = e₃`). -/
def g15MatrixT : Matrix (Fin 3) (Fin 3) ℝ := !![0, 1, 0; 1, 0, 1; 0, -1, 0]

instance instIsQuadraticG15Base :
    IsQuadraticLieForm (AbelianLieSpace.matrixForm g15MatrixM) :=
  AbelianLieSpace.isQuadraticMatrixForm (N := g15MatrixM)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [g15MatrixM])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [g15MatrixM, Matrix.mul_apply, Fin.sum_univ_three])

/-- Nilpotent skew-symmetric derivation defining `𝔤_{1,5}`. -/
def g15SkewDeriv : skewDerivations (AbelianLieSpace.matrixForm g15MatrixM) :=
  AbelianLieSpace.matrixSkewDeriv g15MatrixM g15MatrixT fun u v ↦ by
    simp [g15MatrixM, g15MatrixT, Matrix.mulVec, dotProduct, Fin.sum_univ_three]; ring

/-- Indecomposable 5-dimensional 3-step nilpotent quadratic Lie algebra `𝔤_{1,5}`
(`main.tex:871-872`). -/
abbrev LieAlgG15 : Type :=
  DoubleExt (AbelianLieSpace.matrixForm g15MatrixM) g15SkewDeriv

/-- Explicit Table 3 bracket verification for `LieAlgG15` (`main.tex:871-872`):
`[e₂, e₃] = e₁`, `[e₃, e₄] = -e₁`, `[e₅, e₂] = e₃`, `[e₅, e₃] = e₂ - e₄`, `[e₅, e₄] = e₃`. -/
theorem lieAlgG15_brackets :
    let e₁ : LieAlgG15 := DoubleExt.eVec
    let e₂ : LieAlgG15 := DoubleExt.ofMid ⟨![1, 0, 0]⟩
    let e₃ : LieAlgG15 := DoubleExt.ofMid ⟨![0, 1, 0]⟩
    let e₄ : LieAlgG15 := DoubleExt.ofMid ⟨![0, 0, 1]⟩
    let e₅ : LieAlgG15 := DoubleExt.barVec
    ⁅e₂, e₃⁆ = e₁ ∧ ⁅e₃, e₄⁆ = -e₁ ∧ ⁅e₅, e₂⁆ = e₃ ∧ ⁅e₅, e₃⁆ = e₂ - e₄ ∧ ⁅e₅, e₄⁆ = e₃ := by
  intro e₁ e₂ e₃ e₄ e₅
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine DoubleExt.ext ?_ ?_ (by simp [e₁, DoubleExt.coordBar_lie])
    · rw [DoubleExt.coordE_lie]
      simp only [e₂, e₃, e₁, DoubleExt.mid_ofMid, DoubleExt.coordE_eVec]
      simp [g15SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g15MatrixM, g15MatrixT,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [DoubleExt.mid_lie]
      simp [e₂, e₃, trivial_lie_zero, e₁]
  · refine DoubleExt.ext ?_ ?_ (by simp [e₁, DoubleExt.coordBar_lie])
    · rw [DoubleExt.coordE_lie]
      simp only [e₃, e₄, e₁, DoubleExt.mid_ofMid, DoubleExt.coordE_neg, DoubleExt.coordE_eVec]
      simp [g15SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g15MatrixM, g15MatrixT,
        Matrix.mulVec, dotProduct, Fin.sum_univ_three]
    · rw [DoubleExt.mid_lie]
      simp [e₃, e₄, trivial_lie_zero, e₁]
  · refine DoubleExt.ext ?_ ?_ (by simp [e₃, DoubleExt.coordBar_lie])
    · rw [DoubleExt.coordE_lie]
      simp [e₅, e₃]
    · rw [DoubleExt.mid_lie]
      simp only [e₅, e₂, e₃, DoubleExt.mid_barVec, DoubleExt.mid_ofMid, DoubleExt.coordBar_barVec,
        DoubleExt.coordBar_ofMid, trivial_lie_zero, one_smul, zero_smul, zero_add, sub_zero]
      ext i; fin_cases i <;>
        simp [g15SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g15MatrixT, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]
  · refine DoubleExt.ext ?_ ?_ (by simp [e₂, e₄, DoubleExt.coordBar_lie])
    · rw [DoubleExt.coordE_lie]
      simp [e₅, e₂, e₄]
    · rw [DoubleExt.mid_lie]
      simp only [e₅, e₂, e₃, e₄, DoubleExt.mid_barVec, DoubleExt.mid_ofMid, DoubleExt.mid_sub,
        DoubleExt.coordBar_barVec, DoubleExt.coordBar_ofMid, trivial_lie_zero, one_smul, zero_smul,
        zero_add, sub_zero]
      ext i; fin_cases i <;>
        simp [g15SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g15MatrixT, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]
  · refine DoubleExt.ext ?_ ?_ (by simp [e₃, DoubleExt.coordBar_lie])
    · rw [DoubleExt.coordE_lie]
      simp [e₅, e₃]
    · rw [DoubleExt.mid_lie]
      simp only [e₅, e₃, e₄, DoubleExt.mid_barVec, DoubleExt.mid_ofMid, DoubleExt.coordBar_barVec,
        DoubleExt.coordBar_ofMid, trivial_lie_zero, one_smul, zero_smul, zero_add, sub_zero]
      ext i; fin_cases i <;>
        simp [g15SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g15MatrixT, Matrix.mulVec,
          dotProduct, Fin.sum_univ_three]

instance instIsNilpotentLieAlgG15 : LieRing.IsNilpotent LieAlgG15 := by
  refine isNilpotent_doubleExt_of_pow_eq_zero _ g15SkewDeriv (r := 3) ?_
  ext u i
  have h3 : (g15SkewDeriv.1.toLinearMap ^ 3) u =
      g15SkewDeriv.1 (g15SkewDeriv.1 (g15SkewDeriv.1 u)) := by
    change ((g15SkewDeriv.1.toLinearMap ^ 2) * g15SkewDeriv.1.toLinearMap) u = _
    rw [pow_two, Module.End.mul_eq_comp, LinearMap.comp_apply, Module.End.mul_eq_comp,
      LinearMap.comp_apply]
    rfl
  rw [h3]
  fin_cases i <;>
    simp [g15SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g15MatrixT, Matrix.mulVec,
      dotProduct, Fin.sum_univ_three]

/-- `𝔤_{1,5}` admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_g15 (k : ℕ) :
    IsEmpty (KSymplecticStructure k LieAlgG15) := by
  refine ⟨fun S ↦ ?_⟩
  have hdim : Module.finrank ℝ LieAlgG15 = 5 := by
    rw [DoubleExt.finrank_eq, AbelianLieSpace.finrank_eq]
  have hprod : S.rankFactor * (k + 1) = 5 := S.finrank_eq.symm.trans hdim
  have hk_pos : 0 < k := S.hk
  have hrf_pos : 0 < S.rankFactor := S.hrankFactor
  have hk4 : k = 4 := by
    generalize S.rankFactor = rf at hprod hrf_pos
    rcases rf with _ | _ | r
    · omega
    · omega
    · exfalso
      rcases eq_or_lt_of_le (show 1 ≤ k from hk_pos) with rfl | hgt
      · omega
      · nlinarith
  subst hk4
  have hab : IsLieAbelian LieAlgG15 :=
    isLieAbelian_of_dim_sub_one_symplectic
      (DoubleExt.metric (AbelianLieSpace.matrixForm g15MatrixM) g15SkewDeriv) hdim S
  let x₁ : LieAlgG15 := DoubleExt.ofMid ⟨![1, 0, 0]⟩
  let x₂ : LieAlgG15 := DoubleExt.ofMid ⟨![0, 1, 0]⟩
  have h0 : DoubleExt.coordE ⁅x₁, x₂⁆ = 0 := by rw [trivial_lie_zero]; simp
  rw [DoubleExt.coordE_lie,
    show x₁.mid = ⟨![1, 0, 0]⟩ from rfl, show x₂.mid = ⟨![0, 1, 0]⟩ from rfl] at h0
  simp [g15SkewDeriv, g15MatrixM, g15MatrixT, Matrix.mulVec, dotProduct,
    Fin.sum_univ_three] at h0

/-- Decomposable 5-dimensional quadratic Lie algebra `osc(4, λ) × ℝ` (`λ ≠ 0`) admits no
$k$-symplectic structure. -/
theorem isEmpty_kSymplecticStructure_osc4_prod_real {lam : ℝ} (hlam : lam ≠ 0) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (OscLieAlgebra 1 ![lam] × AbelianLieSpace 1)) := by
  have hall : ∀ i : Fin 1, (![lam] : Fin 1 → ℝ) i ≠ 0 := fun i ↦ by fin_cases i; exact hlam
  have _ := isQuadraticLieFormOscMetric hall
  exact isEmpty_kSymplecticStructure_osc_prod (by decide) hall abelianOneForm k

/-- Decomposable 5-dimensional quadratic Lie algebra `𝔤_{1,4} × ℝ` admits no $k$-symplectic
structure. -/
theorem isEmpty_kSymplecticStructure_g14_prod_real (k : ℕ) :
    IsEmpty (KSymplecticStructure k (LieAlgG14 × AbelianLieSpace 1)) := by
  refine isEmpty_kSymplecticStructure_doubleExt_prod
    (AbelianLieSpace.matrixForm g14MatrixM) g14SkewDeriv ?_ abelianOneForm k
  refine not_isNilpotent_of_smul (u := ⟨![1, 0]⟩) ?_ one_ne_zero ?_
  · intro h; simpa using congrFun (congrArg AbelianLieSpace.vec h) 0
  · ext i; fin_cases i <;> simp [g14SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, g14MatrixT,
      Matrix.mulVec, dotProduct]

/-! ### Dimension 6: double extensions with non-nilpotent derivation -/

/-- The 6-dimensional oscillator Lie algebra `osc(6, (λ₁, λ₂))` (`λ₁ ≠ 0, λ₂ ≠ 0`) admits no
$k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_osc6 {lam₁ lam₂ : ℝ} (h₁ : lam₁ ≠ 0) (h₂ : lam₂ ≠ 0)
    (k : ℕ) :
    IsEmpty (KSymplecticStructure k (OscLieAlgebra 2 ![lam₁, lam₂])) :=
  isEmpty_kSymplecticStructure_osc (by decide)
    (fun i ↦ by fin_cases i <;> [exact h₁; exact h₂]) k

/-- Lorentzian 4D base metric `diag(-1, 1, 1, 1)` for `𝔩_{2, λ}`. -/
def l2MatrixM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; 0, 1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Neutral off-diagonal 4D base metric `(2,5) = 1, (3,4) = -1` for `𝔫₁..𝔫₃, 𝔫₅`. -/
def nNeutralMatrixM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0]

lemma nNeutralMatrixM_def :
    nNeutralMatrixM = !![0, 0, 0, 1; 0, 0, -1, 0; 0, -1, 0, 0; 1, 0, 0, 0] := (rfl)

/-- Signature-(2,2) diagonal 4D base metric `diag(-1, -1, 1, 1)` for `𝔫₄(2, 2)`. -/
def n4MatrixM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![-1, 0, 0, 0; 0, -1, 0, 0; 0, 0, 1, 0; 0, 0, 0, 1]

/-- Split 4D base metric `(2,3) = 1, (4,5) = 1` for `𝔫₆(2, 2)`. -/
def n6MatrixM : Matrix (Fin 4) (Fin 4) ℝ :=
  !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, 1; 0, 0, 1, 0]

instance instIsQuadraticL2Base : IsQuadraticLieForm (AbelianLieSpace.matrixForm l2MatrixM) :=
  AbelianLieSpace.isQuadraticMatrixForm (N := l2MatrixM)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [l2MatrixM])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [l2MatrixM, Matrix.mul_apply, Fin.sum_univ_four])

instance instIsQuadraticNNeutralBase :
    IsQuadraticLieForm (AbelianLieSpace.matrixForm nNeutralMatrixM) :=
  AbelianLieSpace.isQuadraticMatrixForm (N := nNeutralMatrixM)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [nNeutralMatrixM])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [nNeutralMatrixM, Matrix.mul_apply, Fin.sum_univ_four])

instance instIsQuadraticN4Base : IsQuadraticLieForm (AbelianLieSpace.matrixForm n4MatrixM) :=
  AbelianLieSpace.isQuadraticMatrixForm (N := n4MatrixM)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [n4MatrixM])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [n4MatrixM, Matrix.mul_apply, Fin.sum_univ_four])

instance instIsQuadraticN6Base : IsQuadraticLieForm (AbelianLieSpace.matrixForm n6MatrixM) :=
  AbelianLieSpace.isQuadraticMatrixForm (N := n6MatrixM)
    (by ext i j; fin_cases i <;> fin_cases j <;> simp [n6MatrixM])
    (by ext i j; fin_cases i <;> fin_cases j <;>
      simp [n6MatrixM, Matrix.mul_apply, Fin.sum_univ_four])

/-- Skew-symmetric derivation defining `𝔩_{2, λ}` (`main.tex:888-890`). -/
def l2SkewDeriv (lam : ℝ) : skewDerivations (AbelianLieSpace.matrixForm l2MatrixM) :=
  AbelianLieSpace.matrixSkewDeriv l2MatrixM
    !![0, 1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -lam; 0, 0, lam, 0] fun u v ↦ by
      simp [l2MatrixM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Indecomposable 6-dimensional solvable quadratic Lie algebra `𝔩_{2, λ}` (`main.tex:888-890`). -/
abbrev LieAlgL2 (lam : ℝ) : Type :=
  DoubleExt (AbelianLieSpace.matrixForm l2MatrixM) (l2SkewDeriv lam)

/-- `𝔩_{2, λ}` admits no $k$-symplectic structure for any `λ` and `k`. -/
theorem isEmpty_kSymplecticStructure_l2 (lam : ℝ) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (LieAlgL2 lam)) := by
  refine isEmpty_kSymplecticStructure_doubleExt _ (l2SkewDeriv lam) ?_ k
  refine not_isNilpotent_of_sq_smul (u := ⟨![1, 0, 0, 0]⟩) ?_ one_ne_zero ?_
  · intro h; simpa using congrFun (congrArg AbelianLieSpace.vec h) 0
  · ext i; fin_cases i <;>
      simp [l2SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]

/-- Repaired skew-symmetric derivation defining `𝔫₂(2, 2)` (`[e₆, e₅] = -t e₄ - e₅`). -/
def n2SkewDeriv (t : ℝ) : skewDerivations (AbelianLieSpace.matrixForm nNeutralMatrixM) :=
  AbelianLieSpace.matrixSkewDeriv nNeutralMatrixM
    !![1, -t, 0, 0; t, 1, 0, 0; 0, 0, -1, -t; 0, 0, t, -1] fun u v ↦ by
      simp [nNeutralMatrixM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Indecomposable 6-dimensional solvable quadratic Lie algebra `𝔫₂(2, 2)` (`main.tex:909-912`,
with `[e₆, e₅] = -t e₄ - e₅`). -/
abbrev LieAlgN2 (t : ℝ) : Type :=
  DoubleExt (AbelianLieSpace.matrixForm nNeutralMatrixM) (n2SkewDeriv t)

/-- The literal bracket printed for `𝔫₂(2, 2)` in `main.tex:911` (`[e₆, e₅] = -t e₄ - e₃` instead of
`-t e₄ - e₅`) violates the Jacobi identity on `(e₆, e₂, e₅)` for every `t : ℝ`. -/
theorem not_jacobi_literal_table4_n2 (t : ℝ) :
    let litBr : (Fin 6 → ℝ) → (Fin 6 → ℝ) → (Fin 6 → ℝ) := fun x y ↦
      ![-t * (x 1 * y 3 - y 1 * x 3) + (x 1 * y 4 - y 1 * x 4) -
          (x 2 * y 3 - y 2 * x 3) - t * (x 2 * y 4 - y 2 * x 4),
        (x 5 * y 1 - y 5 * x 1) - t * (x 5 * y 2 - y 5 * x 2),
        t * (x 5 * y 1 - y 5 * x 1) + (x 5 * y 2 - y 5 * x 2) - (x 5 * y 4 - y 5 * x 4),
        -(x 5 * y 3 - y 5 * x 3) - t * (x 5 * y 4 - y 5 * x 4),
        t * (x 5 * y 3 - y 5 * x 3),
        0]
    let e₂ : Fin 6 → ℝ := ![0, 1, 0, 0, 0, 0]
    let e₅ : Fin 6 → ℝ := ![0, 0, 0, 0, 1, 0]
    let e₆ : Fin 6 → ℝ := ![0, 0, 0, 0, 0, 1]
    litBr e₆ (litBr e₂ e₅) + litBr e₂ (litBr e₅ e₆) + litBr e₅ (litBr e₆ e₂) ≠ 0 := by
  intro litBr e₂ e₅ e₆ h0
  have h := congrFun h0 0
  simp [litBr, e₂, e₅, e₆] at h

/-- `𝔫₂(2, 2)` admits no $k$-symplectic structure for any `t : ℝ` and `k`. -/
theorem isEmpty_kSymplecticStructure_n2 (t : ℝ) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (LieAlgN2 t)) := by
  refine isEmpty_kSymplecticStructure_doubleExt _ (n2SkewDeriv t) ?_ k
  rintro ⟨m, hm⟩
  let f := (n2SkewDeriv t).1.toLinearMap
  let u₀ : AbelianLieSpace 4 := ⟨![1, 0, 0, 0]⟩
  have hnorm : ∀ r : ℕ, ((f ^ r) u₀).vec 0 ^ 2 + ((f ^ r) u₀).vec 1 ^ 2 = (1 + t ^ 2) ^ r := by
    intro r
    induction r with
    | zero => simp [u₀]
    | succ r ih =>
      have hstep : (f ^ (r + 1)) u₀ = f ((f ^ r) u₀) := by
        rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
      rw [hstep]
      set v := (f ^ r) u₀
      have hv : (f v).vec 0 ^ 2 + (f v).vec 1 ^ 2 = (1 + t ^ 2) * (v.vec 0 ^ 2 + v.vec 1 ^ 2) := by
        simp [f, n2SkewDeriv, Matrix.mulVec, dotProduct, Fin.sum_univ_four]
        ring
      rw [hv, ih]; ring
  have h0 := hnorm m
  rw [hm, LinearMap.zero_apply] at h0
  simp only [AbelianLieSpace.zero_vec, Pi.zero_apply, ne_eq, OfNat.ofNat_ne_zero,
    not_false_eq_true, zero_pow, add_zero] at h0
  have hpos : 0 < (1 + t ^ 2) ^ m := pow_pos (by positivity) m
  linarith

/-- Skew-symmetric derivation defining `𝔫₃(2, 2)` (`main.tex:914-915`). -/
def n3SkewDeriv (ep : ℝ) : skewDerivations (AbelianLieSpace.matrixForm nNeutralMatrixM) :=
  AbelianLieSpace.matrixSkewDeriv nNeutralMatrixM
    !![0, -1, ep, 0; 1, 0, 0, ep; 0, 0, 0, -1; 0, 0, 1, 0] fun u v ↦ by
      simp [nNeutralMatrixM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Indecomposable 6-dimensional solvable quadratic Lie algebra `𝔫₃(2, 2)` (`main.tex:914-915`). -/
abbrev LieAlgN3 (ep : ℝ) : Type :=
  DoubleExt (AbelianLieSpace.matrixForm nNeutralMatrixM) (n3SkewDeriv ep)

/-- `𝔫₃(2, 2)` admits no $k$-symplectic structure for any `ep : ℝ` and `k`. -/
theorem isEmpty_kSymplecticStructure_n3 (ep : ℝ) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (LieAlgN3 ep)) := by
  refine isEmpty_kSymplecticStructure_doubleExt _ (n3SkewDeriv ep) ?_ k
  refine not_isNilpotent_of_sq_smul (u := ⟨![1, 0, 0, 0]⟩) ?_ (by norm_num : (-1 : ℝ) ≠ 0) ?_
  · intro h; simpa using congrFun (congrArg AbelianLieSpace.vec h) 0
  · ext i; fin_cases i <;>
      simp [n3SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]

/-- Skew-symmetric derivation defining `𝔫₄(2, 2)` (`main.tex:917-919`). -/
def n4SkewDeriv (t : ℝ) : skewDerivations (AbelianLieSpace.matrixForm n4MatrixM) :=
  AbelianLieSpace.matrixSkewDeriv n4MatrixM
    !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -t; 0, 0, t, 0] fun u v ↦ by
      simp [n4MatrixM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Indecomposable 6-dimensional solvable quadratic Lie algebra `𝔫₄(2, 2)` (`main.tex:917-919`). -/
abbrev LieAlgN4 (t : ℝ) : Type :=
  DoubleExt (AbelianLieSpace.matrixForm n4MatrixM) (n4SkewDeriv t)

/-- `𝔫₄(2, 2)` admits no $k$-symplectic structure for any `t : ℝ` and `k`. -/
theorem isEmpty_kSymplecticStructure_n4 (t : ℝ) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (LieAlgN4 t)) := by
  refine isEmpty_kSymplecticStructure_doubleExt _ (n4SkewDeriv t) ?_ k
  refine not_isNilpotent_of_sq_smul (u := ⟨![1, 0, 0, 0]⟩) ?_ (by norm_num : (-1 : ℝ) ≠ 0) ?_
  · intro h; simpa using congrFun (congrArg AbelianLieSpace.vec h) 0
  · ext i; fin_cases i <;>
      simp [n4SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]

/-- Skew-symmetric derivation defining `𝔫₅(2, 2)` (`main.tex:921-922`). -/
def n5SkewDeriv : skewDerivations (AbelianLieSpace.matrixForm nNeutralMatrixM) :=
  AbelianLieSpace.matrixSkewDeriv nNeutralMatrixM
    !![1, 1, 0, 0; 0, 1, 0, 0; 0, 0, -1, 1; 0, 0, 0, -1] fun u v ↦ by
      simp [nNeutralMatrixM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Indecomposable 6-dimensional solvable quadratic Lie algebra `𝔫₅(2, 2)` (`main.tex:921-922`). -/
abbrev LieAlgN5 : Type :=
  DoubleExt (AbelianLieSpace.matrixForm nNeutralMatrixM) n5SkewDeriv

/-- `𝔫₅(2, 2)` admits no $k$-symplectic structure for any `k`. -/
theorem isEmpty_kSymplecticStructure_n5 (k : ℕ) :
    IsEmpty (KSymplecticStructure k LieAlgN5) := by
  refine isEmpty_kSymplecticStructure_doubleExt _ n5SkewDeriv ?_ k
  refine not_isNilpotent_of_smul (u := ⟨![1, 0, 0, 0]⟩) ?_ one_ne_zero ?_
  · intro h; simpa using congrFun (congrArg AbelianLieSpace.vec h) 0
  · ext i; fin_cases i <;>
      simp [n5SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]

/-- Skew-symmetric derivation defining `𝔫₆(2, 2)` (`main.tex:924-925`). -/
def n6SkewDeriv (t : ℝ) : skewDerivations (AbelianLieSpace.matrixForm n6MatrixM) :=
  AbelianLieSpace.matrixSkewDeriv n6MatrixM
    !![1, 0, 0, 0; 0, -1, 0, 0; 0, 0, t, 0; 0, 0, 0, -t] fun u v ↦ by
      simp [n6MatrixM, Matrix.mulVec, dotProduct, Fin.sum_univ_four]; ring

/-- Indecomposable 6-dimensional solvable quadratic Lie algebra `𝔫₆(2, 2)` (`main.tex:924-925`). -/
abbrev LieAlgN6 (t : ℝ) : Type :=
  DoubleExt (AbelianLieSpace.matrixForm n6MatrixM) (n6SkewDeriv t)

/-- `𝔫₆(2, 2)` admits no $k$-symplectic structure for any `t : ℝ` and `k`. -/
theorem isEmpty_kSymplecticStructure_n6 (t : ℝ) (k : ℕ) :
    IsEmpty (KSymplecticStructure k (LieAlgN6 t)) := by
  refine isEmpty_kSymplecticStructure_doubleExt _ (n6SkewDeriv t) ?_ k
  refine not_isNilpotent_of_smul (u := ⟨![1, 0, 0, 0]⟩) ?_ one_ne_zero ?_
  · intro h; simpa using congrFun (congrArg AbelianLieSpace.vec h) 0
  · ext i; fin_cases i <;>
      simp [n6SkewDeriv, AbelianLieSpace.coe_matrixSkewDeriv_vec, Matrix.mulVec, dotProduct,
        Fin.sum_univ_four]

end Papers.arxiv_2302_09660
