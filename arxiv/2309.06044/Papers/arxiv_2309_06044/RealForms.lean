module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yiğit Can Acar, Lorena Acevedo, Şengül
   Kuru, "Unusual isospectral factorizations of shape invariant Hamiltonians with Scarf II
   potential", arXiv:2309.06044, https://arxiv.org/abs/2309.06044v2, DOI:
   https://doi.org/10.1088/1402-4896/ad081c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Lie.Prod
public import Papers.arxiv_2309_06044.Su11Algebra

/-!
# Real $\mathfrak{su}(1,1) \oplus \mathfrak{su}(1,1)$ Lie Algebra Isomorphisms

Formalization of the compact-Cartan real potential subalgebra `realPotentialLieAlg` (`K_0 = i A^0`),
the noncompact-hyperbolic complex potential subalgebra `complexPotentialLieAlg` (`K_2 = -i C^0`),
their mutual commutation and trivial intersection, and the 6-dimensional real Lie algebra
isomorphism `totalPotentialLieEquiv : totalPotentialLieAlg ≃ₗ⁅ℝ⁆ su11 × su11` (Section 3 of Acar,
Acevedo, and Kuru, `arXiv:2309.06044v2`).

## Main declarations

* **Real potential Lie subalgebra ($\mathfrak{su}(1,1)$)**: `realPotentialLieAlg`,
  `realPotentialLieAlg_def`, `realSu11K0_mem_realPotentialLieAlg`,
  `realSu11K1_mem_realPotentialLieAlg`, `realSu11K2_mem_realPotentialLieAlg`,
  `realPotentialLieEquivSu11`, `realPotentialLieEquivSu11_def`,
  `realPotentialLieEquivSu11_symm_su11K0`, `realPotentialLieEquivSu11_symm_su11K1`,
  `realPotentialLieEquivSu11_symm_su11K2`, `realPotentialLieEquivSu11_realSu11K0`,
  `realPotentialLieEquivSu11_realSu11K1`, `realPotentialLieEquivSu11_realSu11K2`,
  `instFiniteDimensionalRealPotentialLieAlg`, `finrank_realPotentialLieAlg`.
* **Complex potential Lie subalgebra ($\mathfrak{su}(1,1)$)**: `complexPotentialLieAlg`,
  `complexPotentialLieAlg_def`, `complexSu11K0_mem_complexPotentialLieAlg`,
  `complexSu11K1_mem_complexPotentialLieAlg`, `complexSu11K2_mem_complexPotentialLieAlg`,
  `complexPotentialLieEquivSu11`, `complexPotentialLieEquivSu11_def`,
  `complexPotentialLieEquivSu11_symm_su11K0`, `complexPotentialLieEquivSu11_symm_su11K1`,
  `complexPotentialLieEquivSu11_symm_su11K2`, `complexPotentialLieEquivSu11_complexSu11K0`,
  `complexPotentialLieEquivSu11_complexSu11K1`, `complexPotentialLieEquivSu11_complexSu11K2`,
  `instFiniteDimensionalComplexPotentialLieAlg`, `finrank_complexPotentialLieAlg`.
* **Direct-sum potential algebra $\mathfrak{su}(1,1) \oplus \mathfrak{su}(1,1)$**:
  `lie_eq_zero_of_mem_realPotentialLieAlg_of_mem_complexPotentialLieAlg`,
  `disjoint_realPotentialLieAlg_complexPotentialLieAlg`, `totalPotentialLieAlg`,
  `totalPotentialLieAlg_def`, `totalPotentialLieAlg_eq_lieSpan`, `totalPotentialLieEquiv`,
  `totalPotentialLieEquiv_def`, `coe_totalPotentialLieEquiv_symm_apply`,
  `totalPotentialLieEquiv_realSu11K0`, `totalPotentialLieEquiv_realSu11K1`,
  `totalPotentialLieEquiv_realSu11K2`, `totalPotentialLieEquiv_complexSu11K0`,
  `totalPotentialLieEquiv_complexSu11K1`, `totalPotentialLieEquiv_complexSu11K2`,
  `instFiniteDimensionalTotalPotentialLieAlg`, `finrank_totalPotentialLieAlg`.

## Source correspondence

- `scarf2_arxiv_23v2.tex`, Sections 3.1–3.2 (lines 384–392,
  421–426): compact-generator ($K_0 = i A^0$) vs. noncompact-generator ($K_2 = -i C^0$)
  realizations of $\mathfrak{su}(1,1)$ (`realPotentialLieEquivSu11`,
  `complexPotentialLieEquivSu11`).
- Section 3.3 (lines 439–445, 486): direct-sum potential algebra
  $\mathfrak{su}(1,1) \oplus \mathfrak{su}(1,1)$ (`totalPotentialLieAlg`, `totalPotentialLieEquiv`,
  `finrank_totalPotentialLieAlg`).

## Formalization Notes

None (see `ComplexPotentialAlgebra.lean` for Section 3.2 `\label{ces}` and `\label{su11b}`
errata).
-/

public section

open scoped DirectSum Matrix

namespace Papers.arxiv_2309_06044

attribute [local instance 100] LieRing.ofAssociativeRing

/-! ### 1. Generic $\mathfrak{su}(1,1)$ Span Isomorphism Helper -/

private lemma lie_su11_comb {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k₀ k₁ k₂ : L}
    (h01 : ⁅k₀, k₁⁆ = k₂) (h02 : ⁅k₀, k₂⁆ = -k₁) (h12 : ⁅k₁, k₂⁆ = -k₀)
    (a₀ a₁ a₂ b₀ b₁ b₂ : ℝ) :
    ⁅a₀ • k₀ + a₁ • k₁ + a₂ • k₂, b₀ • k₀ + b₁ • k₁ + b₂ • k₂⁆ =
      (a₂ * b₁ - a₁ * b₂) • k₀ + (a₂ * b₀ - a₀ * b₂) • k₁ + (a₀ * b₁ - a₁ * b₀) • k₂ := by
  have h10 : ⁅k₁, k₀⁆ = -k₂ := by rw [← lie_skew, h01]
  have h20 : ⁅k₂, k₀⁆ = k₁ := by rw [← lie_skew, h02, neg_neg]
  have h21 : ⁅k₂, k₁⁆ = k₀ := by rw [← lie_skew, h12, neg_neg]
  simp only [add_lie, lie_add, smul_lie, lie_smul, lie_self, h01, h02, h12, h10, h20, h21,
    smul_zero, add_zero, zero_add, smul_add, smul_neg, smul_smul, sub_smul]
  rw [mul_comm b₀ a₁, mul_comm b₀ a₂, mul_comm b₁ a₀, mul_comm b₁ a₂, mul_comm b₂ a₀,
    mul_comm b₂ a₁]
  abel

private lemma mem_lieSpan_su11_exists {L : Type*} [LieRing L] [LieAlgebra ℝ L] {k₀ k₁ k₂ : L}
    (h01 : ⁅k₀, k₁⁆ = k₂) (h02 : ⁅k₀, k₂⁆ = -k₁) (h12 : ⁅k₁, k₂⁆ = -k₀)
    {x : L} (hx : x ∈ LieSubalgebra.lieSpan ℝ L {k₀, k₁, k₂}) :
    ∃ a₀ a₁ a₂ : ℝ, x = a₀ • k₀ + a₁ • k₁ + a₂ • k₂ := by
  induction hx using LieSubalgebra.lieSpan_induction with
  | mem u hu =>
    rcases hu with rfl | rfl | rfl
    · exact ⟨1, 0, 0, by simp⟩
    · exact ⟨0, 1, 0, by simp⟩
    · exact ⟨0, 0, 1, by simp⟩
  | zero => exact ⟨0, 0, 0, by simp⟩
  | add _ _ _ _ ihx ihy =>
    obtain ⟨a₀, a₁, a₂, rfl⟩ := ihx
    obtain ⟨b₀, b₁, b₂, rfl⟩ := ihy
    exact ⟨a₀ + b₀, a₁ + b₁, a₂ + b₂, by simp only [add_smul]; abel⟩
  | smul r _ _ ihx =>
    obtain ⟨a₀, a₁, a₂, rfl⟩ := ihx
    exact ⟨r * a₀, r * a₁, r * a₂, by simp only [mul_smul, smul_add]⟩
  | lie _ _ _ _ ihx ihy =>
    obtain ⟨a₀, a₁, a₂, rfl⟩ := ihx
    obtain ⟨b₀, b₁, b₂, rfl⟩ := ihy
    exact ⟨a₂ * b₁ - a₁ * b₂, a₂ * b₀ - a₀ * b₂, a₀ * b₁ - a₁ * b₀,
      lie_su11_comb h01 h02 h12 a₀ a₁ a₂ b₀ b₁ b₂⟩

private noncomputable def su11ToSpanLieHom {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {k₀ k₁ k₂ : L} (h01 : ⁅k₀, k₁⁆ = k₂) (h02 : ⁅k₀, k₂⁆ = -k₁) (h12 : ⁅k₁, k₂⁆ = -k₀) :
    su11 →ₗ⁅ℝ⁆ LieSubalgebra.lieSpan ℝ L {k₀, k₁, k₂} where
  toFun A :=
    ⟨su11Basis.repr A 0 • k₀ + su11Basis.repr A 1 • k₁ + su11Basis.repr A 2 • k₂, by
      let S := LieSubalgebra.lieSpan ℝ L {k₀, k₁, k₂}
      refine S.add_mem (S.add_mem (S.smul_mem _ ?_) (S.smul_mem _ ?_)) (S.smul_mem _ ?_)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact LieSubalgebra.subset_lieSpan (by simp)
      · exact LieSubalgebra.subset_lieSpan (by simp)⟩
  map_add' A B := Subtype.ext <| by
    simp only [map_add, Finsupp.coe_add, Pi.add_apply, add_smul]
    change su11Basis.repr A 0 • k₀ + su11Basis.repr B 0 • k₀ +
        (su11Basis.repr A 1 • k₁ + su11Basis.repr B 1 • k₁) +
        (su11Basis.repr A 2 • k₂ + su11Basis.repr B 2 • k₂) =
      (su11Basis.repr A 0 • k₀ + su11Basis.repr A 1 • k₁ + su11Basis.repr A 2 • k₂) +
        (su11Basis.repr B 0 • k₀ + su11Basis.repr B 1 • k₁ + su11Basis.repr B 2 • k₂)
    abel
  map_smul' r A := Subtype.ext <| by
    simp only [map_smul, Finsupp.coe_smul, Pi.smul_apply, smul_eq_mul, SetLike.val_smul,
      RingHom.id_apply, smul_add, mul_smul]
  map_lie' {A B} := Subtype.ext <| by
    change su11Basis.repr ⁅A, B⁆ 0 • k₀ + su11Basis.repr ⁅A, B⁆ 1 • k₁ +
        su11Basis.repr ⁅A, B⁆ 2 • k₂ =
      ⁅su11Basis.repr A 0 • k₀ + su11Basis.repr A 1 • k₁ + su11Basis.repr A 2 • k₂,
        su11Basis.repr B 0 • k₀ + su11Basis.repr B 1 • k₁ + su11Basis.repr B 2 • k₂⁆
    rw [su11Basis_repr_bracket]
    exact (lie_su11_comb h01 h02 h12 (su11Basis.repr A 0) (su11Basis.repr A 1) (su11Basis.repr A 2)
      (su11Basis.repr B 0) (su11Basis.repr B 1) (su11Basis.repr B 2)).symm

private noncomputable def su11SpanLieEquiv {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {k₀ k₁ k₂ : L} (h01 : ⁅k₀, k₁⁆ = k₂) (h02 : ⁅k₀, k₂⁆ = -k₁) (h12 : ⁅k₁, k₂⁆ = -k₀)
    (hli : LinearIndependent ℝ ![k₀, k₁, k₂]) :
    LieSubalgebra.lieSpan ℝ L {k₀, k₁, k₂} ≃ₗ⁅ℝ⁆ su11 :=
  (LieEquiv.ofBijective (su11ToSpanLieHom h01 h02 h12) ⟨fun A B hAB ↦ by
    have hsub : su11ToSpanLieHom h01 h02 h12 (A - B) = 0 := by rw [map_sub, hAB, sub_self]
    have hval : su11Basis.repr (A - B) 0 • k₀ + su11Basis.repr (A - B) 1 • k₁ +
        su11Basis.repr (A - B) 2 • k₂ = 0 := congr_arg Subtype.val hsub
    have h0 : su11Basis.repr (A - B) = 0 := by
      ext i
      exact Fintype.linearIndependent_iff.mp hli (fun j ↦ su11Basis.repr (A - B) j)
        (by simpa [Fin.sum_univ_three] using hval) i
    exact sub_eq_zero.mp (su11Basis.repr.map_eq_zero_iff.mp h0), fun x ↦ by
    obtain ⟨a₀, a₁, a₂, hx⟩ := mem_lieSpan_su11_exists h01 h02 h12 x.2
    refine ⟨a₀ • su11K0 + a₁ • su11K1 + a₂ • su11K2, Subtype.ext ?_⟩
    change su11Basis.repr (a₀ • su11K0 + a₁ • su11K1 + a₂ • su11K2) 0 • k₀ +
      su11Basis.repr (a₀ • su11K0 + a₁ • su11K1 + a₂ • su11K2) 1 • k₁ +
      su11Basis.repr (a₀ • su11K0 + a₁ • su11K1 + a₂ • su11K2) 2 • k₂ = x.1
    rw [su11Basis_repr_coords]
    simpa only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] using hx.symm⟩).symm

private lemma coe_su11SpanLieEquiv_symm {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    {k₀ k₁ k₂ : L} (h01 : ⁅k₀, k₁⁆ = k₂) (h02 : ⁅k₀, k₂⁆ = -k₁) (h12 : ⁅k₁, k₂⁆ = -k₀)
    (hli : LinearIndependent ℝ ![k₀, k₁, k₂]) (A : su11) :
    ((su11SpanLieEquiv h01 h02 h12 hli).symm A : L) =
      su11Basis.repr A 0 • k₀ + su11Basis.repr A 1 • k₁ + su11Basis.repr A 2 • k₂ := by
  change ((su11ToSpanLieHom h01 h02 h12 A) : L) = _
  rfl

/-! ### 2. Real Potential Subalgebra (`realPotentialLieAlg`) -/

/-- Real Lie subalgebra of `Module.End ℂ HierarchySpace` generated by the compact-Cartan real
hierarchy generators `{realSu11K0, realSu11K1, realSu11K2}`. -/
noncomputable def realPotentialLieAlg : LieSubalgebra ℝ (Module.End ℂ HierarchySpace) :=
  LieSubalgebra.lieSpan ℝ (Module.End ℂ HierarchySpace) {realSu11K0, realSu11K1, realSu11K2}

/-- Definitional characterization of `realPotentialLieAlg` as `lieSpan`. -/
theorem realPotentialLieAlg_def :
    realPotentialLieAlg =
      LieSubalgebra.lieSpan ℝ (Module.End ℂ HierarchySpace) {realSu11K0, realSu11K1, realSu11K2} :=
  by rfl

/-- `realSu11K0` belongs to `realPotentialLieAlg`. -/
theorem realSu11K0_mem_realPotentialLieAlg : realSu11K0 ∈ realPotentialLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)

/-- `realSu11K1` belongs to `realPotentialLieAlg`. -/
theorem realSu11K1_mem_realPotentialLieAlg : realSu11K1 ∈ realPotentialLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)

/-- `realSu11K2` belongs to `realPotentialLieAlg`. -/
theorem realSu11K2_mem_realPotentialLieAlg : realSu11K2 ∈ realPotentialLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)

/-- Bundled $\mathbb{R}$-Lie algebra isomorphism `realPotentialLieAlg ≃ₗ⁅ℝ⁆ su11` sending
the compact diagonal generator $i A^0$ to `su11K0` and the boost generators to `su11K1`,
`su11K2`. -/
noncomputable def realPotentialLieEquivSu11 : realPotentialLieAlg ≃ₗ⁅ℝ⁆ su11 :=
  su11SpanLieEquiv lie_realSu11K0_realSu11K1 lie_realSu11K0_realSu11K2 lie_realSu11K1_realSu11K2
    linearIndependent_realSu11

/-- Definitional formula for `realPotentialLieEquivSu11.symm` in terms of coordinates on
`su11`. -/
theorem realPotentialLieEquivSu11_def (A : su11) :
    (realPotentialLieEquivSu11.symm A : Module.End ℂ HierarchySpace) =
      (su11Basis.repr A 0) • realSu11K0 + (su11Basis.repr A 1) • realSu11K1 +
        (su11Basis.repr A 2) • realSu11K2 := by
  change ((su11SpanLieEquiv lie_realSu11K0_realSu11K1 lie_realSu11K0_realSu11K2
      lie_realSu11K1_realSu11K2 linearIndependent_realSu11).symm A :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm]

/-- Inverse of `realPotentialLieEquivSu11` maps `su11K0` to `realSu11K0`. -/
@[simp, grind =] theorem realPotentialLieEquivSu11_symm_su11K0 :
    realPotentialLieEquivSu11.symm su11K0 = ⟨realSu11K0, realSu11K0_mem_realPotentialLieAlg⟩ := by
  apply Subtype.ext
  have h : (fun k : Fin 3 ↦ su11Basis.repr su11K0 k) = ![1, 0, 0] := by
    ext k
    rw [← su11Basis_zero, su11Basis.repr_self]
    fin_cases k <;> simp
  change ((su11SpanLieEquiv lie_realSu11K0_realSu11K1 lie_realSu11K0_realSu11K2
      lie_realSu11K1_realSu11K2 linearIndependent_realSu11).symm su11K0 :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm, congr_fun h 0, congr_fun h 1, congr_fun h 2]
  simp

/-- Inverse of `realPotentialLieEquivSu11` maps `su11K1` to `realSu11K1`. -/
@[simp, grind =] theorem realPotentialLieEquivSu11_symm_su11K1 :
    realPotentialLieEquivSu11.symm su11K1 = ⟨realSu11K1, realSu11K1_mem_realPotentialLieAlg⟩ := by
  apply Subtype.ext
  have h : (fun k : Fin 3 ↦ su11Basis.repr su11K1 k) = ![0, 1, 0] := by
    ext k
    rw [← su11Basis_one, su11Basis.repr_self]
    fin_cases k <;> simp
  change ((su11SpanLieEquiv lie_realSu11K0_realSu11K1 lie_realSu11K0_realSu11K2
      lie_realSu11K1_realSu11K2 linearIndependent_realSu11).symm su11K1 :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm, congr_fun h 0, congr_fun h 1, congr_fun h 2]
  simp

/-- Inverse of `realPotentialLieEquivSu11` maps `su11K2` to `realSu11K2`. -/
@[simp, grind =] theorem realPotentialLieEquivSu11_symm_su11K2 :
    realPotentialLieEquivSu11.symm su11K2 = ⟨realSu11K2, realSu11K2_mem_realPotentialLieAlg⟩ := by
  apply Subtype.ext
  have h : (fun k : Fin 3 ↦ su11Basis.repr su11K2 k) = ![0, 0, 1] := by
    ext k
    rw [← su11Basis_two, su11Basis.repr_self]
    fin_cases k <;> simp
  change ((su11SpanLieEquiv lie_realSu11K0_realSu11K1 lie_realSu11K0_realSu11K2
      lie_realSu11K1_realSu11K2 linearIndependent_realSu11).symm su11K2 :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm, congr_fun h 0, congr_fun h 1, congr_fun h 2]
  simp

/-- `realPotentialLieEquivSu11` maps `realSu11K0` to the compact generator `su11K0`. -/
@[simp, grind =] theorem realPotentialLieEquivSu11_realSu11K0
    (h : realSu11K0 ∈ realPotentialLieAlg) :
    realPotentialLieEquivSu11 ⟨realSu11K0, h⟩ = su11K0 :=
  realPotentialLieEquivSu11.symm.injective (by simp)

/-- `realPotentialLieEquivSu11` maps `realSu11K1` to `su11K1`. -/
@[simp, grind =] theorem realPotentialLieEquivSu11_realSu11K1
    (h : realSu11K1 ∈ realPotentialLieAlg) :
    realPotentialLieEquivSu11 ⟨realSu11K1, h⟩ = su11K1 :=
  realPotentialLieEquivSu11.symm.injective (by simp)

/-- `realPotentialLieEquivSu11` maps `realSu11K2` to `su11K2`. -/
@[simp, grind =] theorem realPotentialLieEquivSu11_realSu11K2
    (h : realSu11K2 ∈ realPotentialLieAlg) :
    realPotentialLieEquivSu11 ⟨realSu11K2, h⟩ = su11K2 :=
  realPotentialLieEquivSu11.symm.injective (by simp)

/-- `realPotentialLieAlg` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalRealPotentialLieAlg : FiniteDimensional ℝ realPotentialLieAlg :=
  Module.Finite.equiv realPotentialLieEquivSu11.symm.toLinearEquiv

/-- Real dimension $\dim_{\mathbb{R}}(\text{`realPotentialLieAlg`}) = 3$. -/
@[simp, grind =] theorem finrank_realPotentialLieAlg :
    Module.finrank ℝ realPotentialLieAlg = 3 := by
  rw [realPotentialLieEquivSu11.toLinearEquiv.finrank_eq, finrank_su11]

/-! ### 3. Complex Potential Subalgebra (`complexPotentialLieAlg`) -/

/-- Real Lie subalgebra of `Module.End ℂ HierarchySpace` generated by the noncompact-diagonal
complex hierarchy generators `{complexSu11K0, complexSu11K1, complexSu11K2}`. -/
noncomputable def complexPotentialLieAlg : LieSubalgebra ℝ (Module.End ℂ HierarchySpace) :=
  LieSubalgebra.lieSpan ℝ (Module.End ℂ HierarchySpace)
    {complexSu11K0, complexSu11K1, complexSu11K2}

/-- Definitional characterization of `complexPotentialLieAlg` as `lieSpan`. -/
theorem complexPotentialLieAlg_def :
    complexPotentialLieAlg =
      LieSubalgebra.lieSpan ℝ (Module.End ℂ HierarchySpace)
        {complexSu11K0, complexSu11K1, complexSu11K2} := by rfl

/-- `complexSu11K0` belongs to `complexPotentialLieAlg`. -/
theorem complexSu11K0_mem_complexPotentialLieAlg : complexSu11K0 ∈ complexPotentialLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)

/-- `complexSu11K1` belongs to `complexPotentialLieAlg`. -/
theorem complexSu11K1_mem_complexPotentialLieAlg : complexSu11K1 ∈ complexPotentialLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)

/-- `complexSu11K2` belongs to `complexPotentialLieAlg`. -/
theorem complexSu11K2_mem_complexPotentialLieAlg : complexSu11K2 ∈ complexPotentialLieAlg :=
  LieSubalgebra.subset_lieSpan (by simp)

/-- Bundled $\mathbb{R}$-Lie algebra isomorphism `complexPotentialLieAlg ≃ₗ⁅ℝ⁆ su11`
sending the diagonal complex generator $-i C^0$ (`complexSu11K2`) to the noncompact hyperbolic
boost generator `su11K2`. -/
noncomputable def complexPotentialLieEquivSu11 : complexPotentialLieAlg ≃ₗ⁅ℝ⁆ su11 :=
  su11SpanLieEquiv lie_complexSu11K0_complexSu11K1 lie_complexSu11K0_complexSu11K2
    lie_complexSu11K1_complexSu11K2 linearIndependent_complexSu11

/-- Definitional formula for `complexPotentialLieEquivSu11.symm` in terms of coordinates on
`su11`. -/
theorem complexPotentialLieEquivSu11_def (A : su11) :
    (complexPotentialLieEquivSu11.symm A : Module.End ℂ HierarchySpace) =
      (su11Basis.repr A 0) • complexSu11K0 + (su11Basis.repr A 1) • complexSu11K1 +
        (su11Basis.repr A 2) • complexSu11K2 := by
  change ((su11SpanLieEquiv lie_complexSu11K0_complexSu11K1 lie_complexSu11K0_complexSu11K2
      lie_complexSu11K1_complexSu11K2 linearIndependent_complexSu11).symm A :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm]

/-- Inverse of `complexPotentialLieEquivSu11` maps `su11K0` to `complexSu11K0`. -/
@[simp, grind =] theorem complexPotentialLieEquivSu11_symm_su11K0 :
    complexPotentialLieEquivSu11.symm su11K0 =
      ⟨complexSu11K0, complexSu11K0_mem_complexPotentialLieAlg⟩ := by
  apply Subtype.ext
  have h : (fun k : Fin 3 ↦ su11Basis.repr su11K0 k) = ![1, 0, 0] := by
    ext k
    rw [← su11Basis_zero, su11Basis.repr_self]
    fin_cases k <;> simp
  change ((su11SpanLieEquiv lie_complexSu11K0_complexSu11K1 lie_complexSu11K0_complexSu11K2
      lie_complexSu11K1_complexSu11K2 linearIndependent_complexSu11).symm su11K0 :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm, congr_fun h 0, congr_fun h 1, congr_fun h 2]
  simp

/-- Inverse of `complexPotentialLieEquivSu11` maps `su11K1` to `complexSu11K1`. -/
@[simp, grind =] theorem complexPotentialLieEquivSu11_symm_su11K1 :
    complexPotentialLieEquivSu11.symm su11K1 =
      ⟨complexSu11K1, complexSu11K1_mem_complexPotentialLieAlg⟩ := by
  apply Subtype.ext
  have h : (fun k : Fin 3 ↦ su11Basis.repr su11K1 k) = ![0, 1, 0] := by
    ext k
    rw [← su11Basis_one, su11Basis.repr_self]
    fin_cases k <;> simp
  change ((su11SpanLieEquiv lie_complexSu11K0_complexSu11K1 lie_complexSu11K0_complexSu11K2
      lie_complexSu11K1_complexSu11K2 linearIndependent_complexSu11).symm su11K1 :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm, congr_fun h 0, congr_fun h 1, congr_fun h 2]
  simp

/-- Inverse of `complexPotentialLieEquivSu11` maps `su11K2` to `complexSu11K2`. -/
@[simp, grind =] theorem complexPotentialLieEquivSu11_symm_su11K2 :
    complexPotentialLieEquivSu11.symm su11K2 =
      ⟨complexSu11K2, complexSu11K2_mem_complexPotentialLieAlg⟩ := by
  apply Subtype.ext
  have h : (fun k : Fin 3 ↦ su11Basis.repr su11K2 k) = ![0, 0, 1] := by
    ext k
    rw [← su11Basis_two, su11Basis.repr_self]
    fin_cases k <;> simp
  change ((su11SpanLieEquiv lie_complexSu11K0_complexSu11K1 lie_complexSu11K0_complexSu11K2
      lie_complexSu11K1_complexSu11K2 linearIndependent_complexSu11).symm su11K2 :
      Module.End ℂ HierarchySpace) = _
  rw [coe_su11SpanLieEquiv_symm, congr_fun h 0, congr_fun h 1, congr_fun h 2]
  simp

/-- `complexPotentialLieEquivSu11` maps `complexSu11K0` to `su11K0`. -/
@[simp, grind =] theorem complexPotentialLieEquivSu11_complexSu11K0
    (h : complexSu11K0 ∈ complexPotentialLieAlg) :
    complexPotentialLieEquivSu11 ⟨complexSu11K0, h⟩ = su11K0 :=
  complexPotentialLieEquivSu11.symm.injective (by simp)

/-- `complexPotentialLieEquivSu11` maps `complexSu11K1` to `su11K1`. -/
@[simp, grind =] theorem complexPotentialLieEquivSu11_complexSu11K1
    (h : complexSu11K1 ∈ complexPotentialLieAlg) :
    complexPotentialLieEquivSu11 ⟨complexSu11K1, h⟩ = su11K1 :=
  complexPotentialLieEquivSu11.symm.injective (by simp)

/-- `complexPotentialLieEquivSu11` maps $-i C^0$ (`complexSu11K2`) to the noncompact boost
generator `su11K2`. -/
@[simp, grind =] theorem complexPotentialLieEquivSu11_complexSu11K2
    (h : complexSu11K2 ∈ complexPotentialLieAlg) :
    complexPotentialLieEquivSu11 ⟨complexSu11K2, h⟩ = su11K2 :=
  complexPotentialLieEquivSu11.symm.injective (by simp)

/-- `complexPotentialLieAlg` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalComplexPotentialLieAlg :
    FiniteDimensional ℝ complexPotentialLieAlg :=
  Module.Finite.equiv complexPotentialLieEquivSu11.symm.toLinearEquiv

/-- Real dimension $\dim_{\mathbb{R}}(\text{`complexPotentialLieAlg`}) = 3$. -/
@[simp, grind =] theorem finrank_complexPotentialLieAlg :
    Module.finrank ℝ complexPotentialLieAlg = 3 := by
  rw [complexPotentialLieEquivSu11.toLinearEquiv.finrank_eq, finrank_su11]

/-! ### 4. Total Direct-Sum Potential Algebra $\mathfrak{su}(1,1) \oplus \mathfrak{su}(1,1)$ -/

private lemma end_smul_lie (c : ℂ) (x y : Module.End ℂ HierarchySpace) :
    ⁅c • x, y⁆ = c • ⁅x, y⁆ := by
  change (c • x) * y - y * (c • x) = c • (x * y - y * x)
  rw [smul_mul_assoc, mul_smul_comm, smul_sub]

private lemma end_lie_smul (c : ℂ) (x y : Module.End ℂ HierarchySpace) :
    ⁅x, c • y⁆ = c • ⁅x, y⁆ := by
  change x * (c • y) - (c • y) * x = c • (x * y - y * x)
  rw [mul_smul_comm, smul_mul_assoc, smul_sub]

private lemma lie_realSu11_complexSu11_zero {u v : Module.End ℂ HierarchySpace}
    (hu : u ∈ ({realSu11K0, realSu11K1, realSu11K2} : Set (Module.End ℂ HierarchySpace)))
    (hv : v ∈ ({complexSu11K0, complexSu11K1, complexSu11K2} :
      Set (Module.End ℂ HierarchySpace))) :
    ⁅u, v⁆ = 0 := by
  have h00 : ⁅realGenZero, complexGenZero⁆ = 0 := by
    rw [← lie_skew, lie_complexGenZero_realGenZero, neg_zero]
  have h0p : ⁅realGenZero, complexGenPlus⁆ = 0 := by
    rw [← lie_skew, lie_complexGenPlus_realGenZero, neg_zero]
  have h0m : ⁅realGenZero, complexGenMinus⁆ = 0 := by
    rw [← lie_skew, lie_complexGenMinus_realGenZero, neg_zero]
  have hp0 : ⁅realGenPlus, complexGenZero⁆ = 0 := by
    rw [← lie_skew, lie_complexGenZero_realGenPlus, neg_zero]
  have hpp : ⁅realGenPlus, complexGenPlus⁆ = 0 := by
    rw [← lie_skew, lie_complexGenPlus_realGenPlus, neg_zero]
  have hpm : ⁅realGenPlus, complexGenMinus⁆ = 0 := by
    rw [← lie_skew, lie_complexGenMinus_realGenPlus, neg_zero]
  have hm0 : ⁅realGenMinus, complexGenZero⁆ = 0 := by
    rw [← lie_skew, lie_complexGenZero_realGenMinus, neg_zero]
  have hmp : ⁅realGenMinus, complexGenPlus⁆ = 0 := by
    rw [← lie_skew, lie_complexGenPlus_realGenMinus, neg_zero]
  have hmm : ⁅realGenMinus, complexGenMinus⁆ = 0 := by
    rw [← lie_skew, lie_complexGenMinus_realGenMinus, neg_zero]
  rcases hu with rfl | rfl | rfl <;> rcases hv with rfl | rfl | rfl <;>
    simp [realSu11K0_def, realSu11K1_def, realSu11K2_def, complexSu11K0_def, complexSu11K1_def,
      complexSu11K2_def, end_smul_lie, end_lie_smul, add_lie, sub_lie, lie_add, lie_sub, h00, h0p,
      h0m, hp0, hpp, hpm, hm0, hmp, hmm]

/-- Mutual vanishing of the Lie bracket between `realPotentialLieAlg` and
`complexPotentialLieAlg`. -/
theorem lie_eq_zero_of_mem_realPotentialLieAlg_of_mem_complexPotentialLieAlg
    {x y : Module.End ℂ HierarchySpace}
    (hx : x ∈ realPotentialLieAlg) (hy : y ∈ complexPotentialLieAlg) : ⁅x, y⁆ = 0 := by
  have hx_gen : ∀ v ∈ ({complexSu11K0, complexSu11K1, complexSu11K2} :
      Set (Module.End ℂ HierarchySpace)), ⁅x, v⁆ = 0 := fun v hv ↦ by
    induction hx using LieSubalgebra.lieSpan_induction with
    | mem u hu => exact lie_realSu11_complexSu11_zero hu hv
    | zero => exact zero_lie v
    | add _ _ _ _ ih1 ih2 => rw [add_lie, ih1, ih2, add_zero]
    | smul r _ _ ih => rw [smul_lie, ih, smul_zero]
    | lie a b _ _ iha ihb =>
      rw [← lie_skew ⁅a, b⁆ v, leibniz_lie]
      have h1 : ⁅v, a⁆ = 0 := by rw [← lie_skew, iha, neg_zero]
      have h2 : ⁅v, b⁆ = 0 := by rw [← lie_skew, ihb, neg_zero]
      rw [h1, h2, zero_lie, lie_zero, add_zero, neg_zero]
  induction hy using LieSubalgebra.lieSpan_induction with
  | mem v hv => exact hx_gen v hv
  | zero => exact lie_zero x
  | add _ _ _ _ ih1 ih2 => rw [lie_add, ih1, ih2, add_zero]
  | smul r _ _ ih => rw [lie_smul, ih, smul_zero]
  | lie a b _ _ iha ihb => rw [leibniz_lie, iha, ihb, zero_lie, lie_zero, add_zero]

/-- `realPotentialLieAlg` and `complexPotentialLieAlg` have trivial intersection in
`Module.End ℂ HierarchySpace`. -/
theorem disjoint_realPotentialLieAlg_complexPotentialLieAlg :
    Disjoint realPotentialLieAlg complexPotentialLieAlg := by
  rw [disjoint_iff]
  ext x
  simp only [LieSubalgebra.mem_inf, LieSubalgebra.mem_bot]
  refine ⟨fun ⟨hx, hy⟩ ↦ ?_, fun h ↦ by subst h; exact ⟨zero_mem _, zero_mem _⟩⟩
  obtain ⟨a₀, a₁, a₂, hxa⟩ := mem_lieSpan_su11_exists lie_realSu11K0_realSu11K1
    lie_realSu11K0_realSu11K2 lie_realSu11K1_realSu11K2 hx
  obtain ⟨b₀, b₁, b₂, hxb⟩ := mem_lieSpan_su11_exists lie_complexSu11K0_complexSu11K1
    lie_complexSu11K0_complexSu11K2 lie_complexSu11K1_complexSu11K2 hy
  have hrel : a₀ • realSu11K0 + a₁ • realSu11K1 + a₂ • realSu11K2 + (-b₀) • complexSu11K0 +
      (-b₁) • complexSu11K1 + (-b₂) • complexSu11K2 = 0 := by
    have hsub : (a₀ • realSu11K0 + a₁ • realSu11K1 + a₂ • realSu11K2) -
        (b₀ • complexSu11K0 + b₁ • complexSu11K1 + b₂ • complexSu11K2) = 0 := by
      rw [← hxa, ← hxb, sub_self]
    have hneg : ∀ (r : ℝ) (T : Module.End ℂ HierarchySpace), (-r) • T = -(r • T) := fun r T ↦ by
      rw [eq_neg_iff_add_eq_zero, ← add_smul, neg_add_cancel, zero_smul]
    rw [← hsub, hneg, hneg, hneg]
    abel
  have hli := Fintype.linearIndependent_iff.mp linearIndependent_totalSu11
    ![a₀, a₁, a₂, -b₀, -b₁, -b₂]
    (by simpa only [Fin.sum_univ_six, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val] using hrel)
  have ha0 : a₀ = 0 := hli 0
  have ha1 : a₁ = 0 := hli 1
  have ha2 : a₂ = 0 := hli 2
  rw [hxa, ha0, ha1, ha2, zero_smul, zero_smul, zero_smul, add_zero, add_zero]

/-- Total Scarf II potential Lie algebra
`realPotentialLieAlg ⊔ complexPotentialLieAlg` inside `Module.End ℂ HierarchySpace`. -/
noncomputable def totalPotentialLieAlg : LieSubalgebra ℝ (Module.End ℂ HierarchySpace) :=
  realPotentialLieAlg ⊔ complexPotentialLieAlg

/-- Definitional formula for `totalPotentialLieAlg` as `realPotentialLieAlg ⊔
complexPotentialLieAlg`. -/
theorem totalPotentialLieAlg_def :
    totalPotentialLieAlg = realPotentialLieAlg ⊔ complexPotentialLieAlg := by rfl

/-- `totalPotentialLieAlg` equals the real Lie subalgebra generated by all six real and complex
$\mathfrak{su}(1,1)$ hierarchy generators. -/
theorem totalPotentialLieAlg_eq_lieSpan :
    totalPotentialLieAlg =
      LieSubalgebra.lieSpan ℝ (Module.End ℂ HierarchySpace)
        {realSu11K0, realSu11K1, realSu11K2, complexSu11K0, complexSu11K1, complexSu11K2} := by
  apply le_antisymm
  · rw [totalPotentialLieAlg_def, sup_le_iff, realPotentialLieAlg_def, complexPotentialLieAlg_def]
    exact ⟨LieSubalgebra.lieSpan_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp),
      LieSubalgebra.lieSpan_mono (by intro x hx; rcases hx with rfl | rfl | rfl <;> simp)⟩
  · rw [LieSubalgebra.lieSpan_le]
    intro x hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    · exact (le_sup_left : realPotentialLieAlg ≤ totalPotentialLieAlg)
        realSu11K0_mem_realPotentialLieAlg
    · exact (le_sup_left : realPotentialLieAlg ≤ totalPotentialLieAlg)
        realSu11K1_mem_realPotentialLieAlg
    · exact (le_sup_left : realPotentialLieAlg ≤ totalPotentialLieAlg)
        realSu11K2_mem_realPotentialLieAlg
    · exact (le_sup_right : complexPotentialLieAlg ≤ totalPotentialLieAlg)
        complexSu11K0_mem_complexPotentialLieAlg
    · exact (le_sup_right : complexPotentialLieAlg ≤ totalPotentialLieAlg)
        complexSu11K1_mem_complexPotentialLieAlg
    · exact (le_sup_right : complexPotentialLieAlg ≤ totalPotentialLieAlg)
        complexSu11K2_mem_complexPotentialLieAlg

private lemma mem_totalPotentialLieAlg_decomp {z : Module.End ℂ HierarchySpace}
    (hz : z ∈ totalPotentialLieAlg) :
    ∃ x ∈ realPotentialLieAlg, ∃ y ∈ complexPotentialLieAlg, x + y = z := by
  let S : LieSubalgebra ℝ (Module.End ℂ HierarchySpace) :=
    { realPotentialLieAlg.toSubmodule ⊔ complexPotentialLieAlg.toSubmodule with
      lie_mem' := fun {u v} hu hv ↦ by
        obtain ⟨x₁, hx₁, y₁, hy₁, rfl⟩ := Submodule.mem_sup.mp hu
        obtain ⟨x₂, hx₂, y₂, hy₂, rfl⟩ := Submodule.mem_sup.mp hv
        have hc1 := lie_eq_zero_of_mem_realPotentialLieAlg_of_mem_complexPotentialLieAlg hx₁ hy₂
        have hc2 : ⁅y₁, x₂⁆ = 0 := by
          rw [← lie_skew,
            lie_eq_zero_of_mem_realPotentialLieAlg_of_mem_complexPotentialLieAlg hx₂ hy₁,
            neg_zero]
        rw [add_lie, lie_add, lie_add, hc1, hc2, add_zero, zero_add]
        exact Submodule.mem_sup.mpr ⟨⁅x₁, x₂⁆, realPotentialLieAlg.lie_mem hx₁ hx₂,
          ⁅y₁, y₂⁆, complexPotentialLieAlg.lie_mem hy₁ hy₂, rfl⟩ }
  have hle : totalPotentialLieAlg ≤ S :=
    sup_le (fun u hu ↦ Submodule.mem_sup_left hu) (fun v hv ↦ Submodule.mem_sup_right hv)
  exact Submodule.mem_sup.mp (hle hz)

private noncomputable def su11ProdToTotalLieHom : (su11 × su11) →ₗ⁅ℝ⁆ totalPotentialLieAlg where
  toFun p :=
    ⟨(realPotentialLieEquivSu11.symm p.1 : Module.End ℂ HierarchySpace) +
      (complexPotentialLieEquivSu11.symm p.2 : Module.End ℂ HierarchySpace),
      add_mem ((le_sup_left : realPotentialLieAlg ≤ totalPotentialLieAlg)
          (realPotentialLieEquivSu11.symm p.1).2)
        ((le_sup_right : complexPotentialLieAlg ≤ totalPotentialLieAlg)
          (complexPotentialLieEquivSu11.symm p.2).2)⟩
  map_add' p q := Subtype.ext <| by
    simp only [Prod.fst_add, Prod.snd_add, map_add]
    change (realPotentialLieEquivSu11.symm p.1 : Module.End ℂ HierarchySpace) +
        (realPotentialLieEquivSu11.symm q.1 : Module.End ℂ HierarchySpace) +
        ((complexPotentialLieEquivSu11.symm p.2 : Module.End ℂ HierarchySpace) +
          (complexPotentialLieEquivSu11.symm q.2 : Module.End ℂ HierarchySpace)) =
      (realPotentialLieEquivSu11.symm p.1 : Module.End ℂ HierarchySpace) +
        (complexPotentialLieEquivSu11.symm p.2 : Module.End ℂ HierarchySpace) +
        ((realPotentialLieEquivSu11.symm q.1 : Module.End ℂ HierarchySpace) +
          (complexPotentialLieEquivSu11.symm q.2 : Module.End ℂ HierarchySpace))
    abel
  map_smul' r p := Subtype.ext <| by
    simp only [Prod.smul_fst, Prod.smul_snd, map_smul, SetLike.val_smul, RingHom.id_apply,
      smul_add]
  map_lie' {p q} := Subtype.ext <| by
    have hc1 := lie_eq_zero_of_mem_realPotentialLieAlg_of_mem_complexPotentialLieAlg
      (realPotentialLieEquivSu11.symm p.1).2 (complexPotentialLieEquivSu11.symm q.2).2
    have hc2 : ⁅(complexPotentialLieEquivSu11.symm p.2 : Module.End ℂ HierarchySpace),
        (realPotentialLieEquivSu11.symm q.1 : Module.End ℂ HierarchySpace)⁆ = 0 := by
      rw [← lie_skew, lie_eq_zero_of_mem_realPotentialLieAlg_of_mem_complexPotentialLieAlg
        (realPotentialLieEquivSu11.symm q.1).2 (complexPotentialLieEquivSu11.symm p.2).2, neg_zero]
    change (realPotentialLieEquivSu11.symm ⁅p.1, q.1⁆ : Module.End ℂ HierarchySpace) +
        (complexPotentialLieEquivSu11.symm ⁅p.2, q.2⁆ : Module.End ℂ HierarchySpace) =
      ⁅(realPotentialLieEquivSu11.symm p.1 : Module.End ℂ HierarchySpace) +
          (complexPotentialLieEquivSu11.symm p.2 : Module.End ℂ HierarchySpace),
        (realPotentialLieEquivSu11.symm q.1 : Module.End ℂ HierarchySpace) +
          (complexPotentialLieEquivSu11.symm q.2 : Module.End ℂ HierarchySpace)⁆
    rw [add_lie, lie_add, lie_add, hc1, hc2, add_zero, zero_add,
      LieEquiv.map_lie, LieEquiv.map_lie]
    rfl

/-- Bundled $\mathbb{R}$-Lie algebra isomorphism
`totalPotentialLieAlg ≃ₗ⁅ℝ⁆ su11 × su11` realizing the total Scarf II potential algebra
as $\mathfrak{su}(1,1) \oplus \mathfrak{su}(1,1)$. -/
noncomputable def totalPotentialLieEquiv : totalPotentialLieAlg ≃ₗ⁅ℝ⁆ su11 × su11 :=
  (LieEquiv.ofBijective su11ProdToTotalLieHom ⟨fun p q hpq ↦ by
    have hsub : su11ProdToTotalLieHom (p - q) = 0 := by rw [map_sub, hpq, sub_self]
    have hval : (realPotentialLieEquivSu11.symm (p.1 - q.1) : Module.End ℂ HierarchySpace) +
        (complexPotentialLieEquivSu11.symm (p.2 - q.2) : Module.End ℂ HierarchySpace) = 0 :=
      congr_arg Subtype.val hsub
    have heq : (realPotentialLieEquivSu11.symm (p.1 - q.1) : Module.End ℂ HierarchySpace) =
        -(complexPotentialLieEquivSu11.symm (p.2 - q.2) : Module.End ℂ HierarchySpace) :=
      eq_neg_of_add_eq_zero_left hval
    have hmem : (realPotentialLieEquivSu11.symm (p.1 - q.1) : Module.End ℂ HierarchySpace) ∈
        (realPotentialLieAlg ⊓ complexPotentialLieAlg : LieSubalgebra ℝ _) :=
      ⟨(realPotentialLieEquivSu11.symm (p.1 - q.1)).2,
        heq ▸ complexPotentialLieAlg.neg_mem (complexPotentialLieEquivSu11.symm (p.2 - q.2)).2⟩
    rw [disjoint_iff.mp disjoint_realPotentialLieAlg_complexPotentialLieAlg,
      LieSubalgebra.mem_bot] at hmem
    have hz1 : realPotentialLieEquivSu11.symm (p.1 - q.1) = 0 := Subtype.ext hmem
    have hp1 : p.1 = q.1 := sub_eq_zero.mp
      (realPotentialLieEquivSu11.symm.injective (hz1.trans (map_zero _).symm))
    have hz2 : complexPotentialLieEquivSu11.symm (p.2 - q.2) = 0 :=
      Subtype.ext (neg_eq_zero.mp (heq.symm.trans hmem))
    have hp2 : p.2 = q.2 := sub_eq_zero.mp
      (complexPotentialLieEquivSu11.symm.injective (hz2.trans (map_zero _).symm))
    exact Prod.ext hp1 hp2, fun z ↦ by
    obtain ⟨x, hx, y, hy, hxy⟩ := mem_totalPotentialLieAlg_decomp z.2
    refine ⟨(realPotentialLieEquivSu11 ⟨x, hx⟩, complexPotentialLieEquivSu11 ⟨y, hy⟩),
      Subtype.ext ?_⟩
    change (realPotentialLieEquivSu11.symm (realPotentialLieEquivSu11 ⟨x, hx⟩) :
        Module.End ℂ HierarchySpace) +
      (complexPotentialLieEquivSu11.symm (complexPotentialLieEquivSu11 ⟨y, hy⟩) :
        Module.End ℂ HierarchySpace) = z.1
    rw [realPotentialLieEquivSu11.symm_apply_apply,
      complexPotentialLieEquivSu11.symm_apply_apply]
    exact hxy⟩).symm

/-- Definitional formula for `totalPotentialLieEquiv.symm` on `(A, B) : su11 × su11`. -/
theorem totalPotentialLieEquiv_def (p : su11 × su11) :
    (totalPotentialLieEquiv.symm p : Module.End ℂ HierarchySpace) =
      (realPotentialLieEquivSu11.symm p.1 : Module.End ℂ HierarchySpace) +
        (complexPotentialLieEquivSu11.symm p.2 : Module.End ℂ HierarchySpace) := by rfl

/-- Coercion of `totalPotentialLieEquiv.symm p` to `Module.End ℂ HierarchySpace`. -/
@[simp, grind =] theorem coe_totalPotentialLieEquiv_symm_apply (p : su11 × su11) :
    (totalPotentialLieEquiv.symm p : Module.End ℂ HierarchySpace) =
      (realPotentialLieEquivSu11.symm p.1 : Module.End ℂ HierarchySpace) +
        (complexPotentialLieEquivSu11.symm p.2 : Module.End ℂ HierarchySpace) := by rfl

/-- `totalPotentialLieEquiv` maps `realSu11K0` to `(su11K0, 0)`. -/
@[simp, grind =] theorem totalPotentialLieEquiv_realSu11K0
    (h : realSu11K0 ∈ totalPotentialLieAlg) :
    totalPotentialLieEquiv ⟨realSu11K0, h⟩ = (su11K0, 0) :=
  totalPotentialLieEquiv.symm.injective (Subtype.ext <| by simp)

/-- `totalPotentialLieEquiv` maps `realSu11K1` to `(su11K1, 0)`. -/
@[simp, grind =] theorem totalPotentialLieEquiv_realSu11K1
    (h : realSu11K1 ∈ totalPotentialLieAlg) :
    totalPotentialLieEquiv ⟨realSu11K1, h⟩ = (su11K1, 0) :=
  totalPotentialLieEquiv.symm.injective (Subtype.ext <| by simp)

/-- `totalPotentialLieEquiv` maps `realSu11K2` to `(su11K2, 0)`. -/
@[simp, grind =] theorem totalPotentialLieEquiv_realSu11K2
    (h : realSu11K2 ∈ totalPotentialLieAlg) :
    totalPotentialLieEquiv ⟨realSu11K2, h⟩ = (su11K2, 0) :=
  totalPotentialLieEquiv.symm.injective (Subtype.ext <| by simp)

/-- `totalPotentialLieEquiv` maps `complexSu11K0` to `(0, su11K0)`. -/
@[simp, grind =] theorem totalPotentialLieEquiv_complexSu11K0
    (h : complexSu11K0 ∈ totalPotentialLieAlg) :
    totalPotentialLieEquiv ⟨complexSu11K0, h⟩ = (0, su11K0) :=
  totalPotentialLieEquiv.symm.injective (Subtype.ext <| by simp)

/-- `totalPotentialLieEquiv` maps `complexSu11K1` to `(0, su11K1)`. -/
@[simp, grind =] theorem totalPotentialLieEquiv_complexSu11K1
    (h : complexSu11K1 ∈ totalPotentialLieAlg) :
    totalPotentialLieEquiv ⟨complexSu11K1, h⟩ = (0, su11K1) :=
  totalPotentialLieEquiv.symm.injective (Subtype.ext <| by simp)

/-- `totalPotentialLieEquiv` maps `complexSu11K2` to `(0, su11K2)`. -/
@[simp, grind =] theorem totalPotentialLieEquiv_complexSu11K2
    (h : complexSu11K2 ∈ totalPotentialLieAlg) :
    totalPotentialLieEquiv ⟨complexSu11K2, h⟩ = (0, su11K2) :=
  totalPotentialLieEquiv.symm.injective (Subtype.ext <| by simp)

/-- `totalPotentialLieAlg` is finite-dimensional over $\mathbb{R}$. -/
instance instFiniteDimensionalTotalPotentialLieAlg : FiniteDimensional ℝ totalPotentialLieAlg :=
  Module.Finite.equiv totalPotentialLieEquiv.symm.toLinearEquiv

/-- Real dimension $\dim_{\mathbb{R}}(\text{`totalPotentialLieAlg`}) = 6$. -/
@[simp, grind =] theorem finrank_totalPotentialLieAlg :
    Module.finrank ℝ totalPotentialLieAlg = 6 := by
  rw [totalPotentialLieEquiv.toLinearEquiv.finrank_eq, Module.finrank_prod, finrank_su11]

end Papers.arxiv_2309_06044
