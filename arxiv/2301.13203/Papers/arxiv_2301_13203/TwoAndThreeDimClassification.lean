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

public import Papers.arxiv_2301_13203.CriticalPoints
public import Papers.arxiv_2301_13203.EigenvaluePositivity
public import Papers.arxiv_2301_13203.LeibnizVarieties
public import Papers.arxiv_2301_13203.LevelOneLeibniz
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Low-Dimensional Symmetric Leibniz Classification, Section 6, and Table I Definitions

Formalization of Section 5.1 (two-dimensional symmetric Leibniz classification and critical types),
Section 6 (open Problems 6.1--6.2 and the two-dimensional non-symmetric critical point
$e_1 e_2 = e_2$), and Section 5.2 Part 1 (the Table I three-dimensional algebra definitions,
complete three-dimensional complex symmetric Leibniz classification, and Erratum 2 disproofs for
$\mathrm{S}_4, \mathrm{S}_5(\alpha), \mathrm{S}_7(\alpha), \mathrm{S}_8$) from Zhiqi Chen,
Saiyu Wang, and Hui Zhang, *The moment map for the variety of Leibniz algebras*
(`arXiv:2301.13203v3`), proved in Lean with standard axioms.

## Main declarations

- `classification_twoDim_symLeibniz`, `not_areIsomorphic_muHyperbolic_muSymNonLie_two`,
  `hasCriticalType_muHyperbolic_two`, `hasCriticalType_muSymNonLie_two`:
  Section 5.1 two-dimensional classification and critical types.
- `ProblemNonnegEigenvalues`, `ProblemNilpotentPosEigenvalues`, `twoDimNonSymLeibniz`,
  `isLeibnizAlg_twoDimNonSymLeibniz`, `not_isSymLeibnizAlg_twoDimNonSymLeibniz`,
  `hasCriticalType_twoDimNonSymLeibniz`, `isCriticalPoint_twoDimNonSymLeibniz`,
  `momentNormSq_twoDimNonSymLeibniz`:
  Section 6 open questions and non-symmetric critical point.
- `algL1`, `algL2`, `algL3`, `algL4`, `algL5`, `algS1`, `algS2`, `algS3`, `algS6`:
  3D complex Lie and genuine non-Lie symmetric Leibniz algebras from Table I.
- `algS4`, `algS5`, `algS7`, `algS8`, `erratum_algS4_not_isLeibnizAlg`,
  `erratum_algS5_not_isLeibnizAlg`, `erratum_algS7_not_isLeibnizAlg`,
  `erratum_algS8_not_isLeibnizAlg`, `rightLeibniz_algS4`, `rightLeibniz_algS5`,
  `rightLeibniz_algS7`, `rightLeibniz_algS8`:
  Erratum 2 disproofs showing that Table I entries $\mathrm{S}_4$, $\mathrm{S}_5(\alpha)$
  ($\alpha \neq 0$), $\mathrm{S}_7(\alpha)$, and $\mathrm{S}_8$ are strictly right Leibniz and fail
  the left Leibniz identity.

## Source correspondence

- `main.tex`:
  - Section 5.1 (lines 771--776): `classification_twoDim_symLeibniz`,
    `hasCriticalType_muHyperbolic_two`, `hasCriticalType_muSymNonLie_two`.
  - Section 5.2 Table I definitions (lines 778--845): `algL1`--`algL5`, `algS1`--`algS8`,
    and Erratum 2 disproofs.
  - Section 6 (lines 869--878): `ProblemNonnegEigenvalues`,
    `ProblemNilpotentPosEigenvalues`, and `twoDimNonSymLeibniz`.

## Formalization Notes

- Table I (`main.tex`, lines 822--843, `arXiv:2301.13203v3`) lists $\mathrm{S}_4$,
  $\mathrm{S}_5(\alpha)$ ($\alpha \neq 0$), $\mathrm{S}_7(\alpha)$ ($\alpha \neq 0$), and
  $\mathrm{S}_8$ as 3D symmetric Leibniz algebras; in fact they satisfy the right Leibniz identity
  but fail the left Leibniz identity (`erratum_algS4_not_isLeibnizAlg`,
  `erratum_algS5_not_isLeibnizAlg`, `erratum_algS7_not_isLeibnizAlg`,
  `erratum_algS8_not_isLeibnizAlg`).
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

section SharedHelpers

private theorem stdBasis_ofLp (n : ℕ) (i j : Fin n) :
    (stdBasis n i).ofLp j = if j = i then 1 else 0 := by
  change (EuclideanSpace.basisFun (Fin n) ℂ i).ofLp j = _
  simp [EuclideanSpace.basisFun_apply]

private theorem stdBasis_inner (n : ℕ) (i j : Fin n) :
    ⟪stdBasis n i, stdBasis n j⟫_ℂ = if i = j then 1 else 0 :=
  orthonormal_iff_ite.mp (stdBasis n).orthonormal i j

private theorem norm_sq_algSpace_eq_sum {n : ℕ} (μ : AlgSpace n) :
    ‖μ‖ ^ 2 = ∑ i : Fin n, ∑ j : Fin n, ‖μ (stdBasis n i) (stdBasis n j)‖ ^ 2 := by
  have h1 : (‖μ‖ ^ 2 : ℝ) = (⟪μ, μ⟫_ℂ).re := (inner_self_eq_norm_sq (𝕜 := ℂ) μ).symm
  rw [h1, inner_algSpace_eq_sum_inner (stdBasis n) μ μ, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Complex.re_sum]
  exact Finset.sum_congr rfl fun j _ ↦ inner_self_eq_norm_sq (𝕜 := ℂ) _

private theorem sum_inner_mul_star_stdBasis {n : ℕ} (u v : Fin n → Cn n) :
    ∑ i : Fin n, ∑ j : Fin n,
        ⟪u i, stdBasis n j⟫_ℂ * starRingEnd ℂ ⟪v i, stdBasis n j⟫_ℂ =
      ∑ i : Fin n, ⟪u i, v i⟫_ℂ :=
  Finset.sum_congr rfl fun i _ ↦ by
    simp_rw [inner_conj_symm (stdBasis n _) (v i)]
    exact (stdBasis n).sum_inner_mul_inner _ _

private theorem inner_momentOp_stdBasis {n : ℕ} (μ : AlgSpace n) (x y : Cn n) :
    ⟪momentOp μ x, y⟫_ℂ =
      2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (stdBasis n i) (stdBasis n j), x⟫_ℂ *
            ⟪μ (stdBasis n i) (stdBasis n j), y⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ (stdBasis n i) x, μ (stdBasis n i) y⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ x (stdBasis n i), μ y (stdBasis n i)⟫_ℂ := by
  rw [inner_momentOp_apply (stdBasis n) μ x y,
    sum_inner_mul_star_stdBasis (fun i ↦ μ (stdBasis n i) x) (fun i ↦ μ (stdBasis n i) y),
    sum_inner_mul_star_stdBasis (fun i ↦ μ x (stdBasis n i)) (fun i ↦ μ y (stdBasis n i))]

private theorem momentOp_stdBasis_of_inner {n : ℕ} {μ : AlgSpace n} (ev : Fin n → ℝ)
    (h : ∀ a b : Fin n,
      ⟪momentOp μ (stdBasis n a), stdBasis n b⟫_ℂ =
        if a = b then (ev a : ℂ) else 0) (a : Fin n) :
    momentOp μ (stdBasis n a) = (ev a : ℂ) • stdBasis n a := by
  refine ext_inner_right ℂ fun y ↦ ?_
  rw [← (stdBasis n).sum_repr' y, inner_sum, inner_sum]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [inner_smul_right, inner_smul_right, h a b, inner_smul_left, starRingEnd_apply,
    Complex.star_def, Complex.conj_ofReal, stdBasis_inner]
  split_ifs <;> simp

private theorem norm_sq_hermitianEnd_of_diag {n : ℕ} (H : HermitianEnd n) (ev : Fin n → ℝ)
    (hH : ∀ i : Fin n, H.1 (stdBasis n i) = (ev i : ℂ) • stdBasis n i) :
    ‖H‖ ^ 2 = ∑ i : Fin n, (ev i) ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, hermitianEnd_inner_def,
    LinearMap.trace_eq_sum_inner (H.1 * H.1) (stdBasis n), Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  change (⟪stdBasis n i, H.1 (H.1 (stdBasis n i))⟫_ℂ).re = (ev i) ^ 2
  rw [hH i, map_smul, hH i, inner_smul_right, inner_smul_right, (stdBasis n).inner_eq_one,
    mul_one, ← Complex.ofReal_mul, Complex.ofReal_re, sq]

private def diagEnd {n : ℕ} (ev : Fin n → ℂ) : Module.End ℂ (Cn n) :=
  (stdBasis n).toBasis.constr ℂ fun i ↦ ev i • stdBasis n i

private theorem diagEnd_stdBasis {n : ℕ} (ev : Fin n → ℂ) (i : Fin n) :
    diagEnd ev (stdBasis n i) = ev i • stdBasis n i := by
  change ((stdBasis n).toBasis.constr ℂ fun j ↦ ev j • stdBasis n j) ((stdBasis n).toBasis i) = _
  simp

private theorem isAlgDerivation_of_stdBasis {n : ℕ} {μ : AlgSpace n} {D : Module.End ℂ (Cn n)}
    (h : ∀ i j : Fin n,
      D (μ (stdBasis n i) (stdBasis n j)) =
        μ (D (stdBasis n i)) (stdBasis n j) + μ (stdBasis n i) (D (stdBasis n j))) :
    D ∈ derivationSubalgebra μ := by
  rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]
  intro x y
  conv_lhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  conv_rhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
    ← Finset.sum_add_distrib, ← smul_add]
  exact Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (h i j)

private theorem finrank_eigenspace_diagEnd {n : ℕ} (ev : Fin n → ℂ) (lam : ℂ) :
    Module.finrank ℂ (Module.End.eigenspace (diagEnd ev) lam) =
      (Finset.univ.filter fun m : Fin n ↦ ev m = lam).card := by
  classical
  have hspan :
      Module.End.eigenspace (diagEnd ev) lam =
        Submodule.span ℂ ((stdBasis n) '' {m : Fin n | ev m = lam}) := by
    refine le_antisymm ?_ ?_
    · intro v hv
      rw [Module.End.mem_eigenspace_iff] at hv
      rw [← (stdBasis n).sum_repr' v]
      refine Submodule.sum_mem _ fun i _ ↦ ?_
      by_cases hi : ev i = lam
      · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, hi, rfl⟩)
      · have h1 := congrArg (⟪stdBasis n i, ·⟫_ℂ) hv
        have hdiag : ⟪stdBasis n i, diagEnd ev v⟫_ℂ = ev i * ⟪stdBasis n i, v⟫_ℂ := by
          conv_lhs => rw [← (stdBasis n).sum_repr' v]
          rw [map_sum, inner_sum, Finset.sum_eq_single i]
          · rw [map_smul, diagEnd_stdBasis, inner_smul_right, inner_smul_right,
              (stdBasis n).inner_eq_one, mul_one, mul_comm]
          · intro j _ hji
            rw [map_smul, diagEnd_stdBasis, inner_smul_right, inner_smul_right,
              (stdBasis n).orthonormal.2 hji.symm, mul_zero, mul_zero]
          · intro hi'; exact absurd (Finset.mem_univ i) hi'
        rw [hdiag, inner_smul_right] at h1
        have hsub : (ev i - lam) * ⟪stdBasis n i, v⟫_ℂ = 0 := by linear_combination h1
        rw [(mul_eq_zero.mp hsub).resolve_left (sub_ne_zero.mpr hi), zero_smul]
        exact Submodule.zero_mem _
    · rw [Submodule.span_le]
      rintro _ ⟨i, hi, rfl⟩
      rw [SetLike.mem_coe, Module.End.mem_eigenspace_iff, diagEnd_stdBasis, hi]
  rw [hspan]
  let S : Set (Fin n) := {m : Fin n | ev m = lam}
  have hli : LinearIndependent ℂ (fun m : S ↦ stdBasis n m.1) :=
    (stdBasis n).toBasis.linearIndependent.comp Subtype.val Subtype.val_injective
  rw [← show Set.range (fun m : S ↦ stdBasis n m.1) = (stdBasis n) '' S by ext x; simp [S],
    finrank_span_eq_card hli]
  simp [S, Fintype.card_subtype]

/-- Elementary basis-product algebra `x y ↦ (xᵢ yⱼ) eₖ` in `AlgSpace n`. -/
private def elemAlg {n : ℕ} (i j k : Fin n) : AlgSpace n where
  toBilin :=
    LinearMap.mk₂ ℂ
      (fun x y ↦ (x.ofLp i * y.ofLp j) • stdBasis n k)
      (fun _ _ _ ↦ by simp only [PiLp.add_apply]; rw [← add_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [PiLp.add_apply]; rw [← add_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)

private theorem elemAlg_apply {n : ℕ} (i j k : Fin n) (x y : Cn n) :
    elemAlg i j k x y = (x.ofLp i * y.ofLp j) • stdBasis n k := rfl

private theorem areIsomorphic_of_basis_table {n : ℕ} {μ ν : AlgSpace n}
    (v : Fin n → Cn n) (hli : LinearIndependent ℂ v)
    (h : ∀ (ψ : Cn n ≃ₗ[ℂ] Cn n), (∀ k : Fin n, ψ (stdBasis n k) = v k) →
      ∀ i j : Fin n, ψ (ν (stdBasis n i) (stdBasis n j)) = μ (v i) (v j)) :
    AreIsomorphic μ ν := by
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]).symm
  let b : Module.Basis (Fin n) ℂ (Cn n) := Module.Basis.mk hli hspan
  let ψ : Cn n ≃ₗ[ℂ] Cn n := (stdBasis n).toBasis.equiv b (Equiv.refl _)
  have hψ (i : Fin n) : ψ (stdBasis n i) = v i := by
    change ((stdBasis n).toBasis.equiv b (Equiv.refl _)) ((stdBasis n).toBasis i) = v i
    rw [Module.Basis.equiv_apply]
    simp [b]
  refine (AreIsomorphic.symm ⟨ψ, fun x y ↦ ?_⟩)
  conv_lhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  conv_rhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [hψ i, hψ j]
  exact h ψ hψ i j

private theorem mul_self_mem_center_of_isSymLeibnizAlg {n : ℕ} {μ : AlgSpace n}
    (hsym : IsSymLeibnizAlg μ) (x y : Cn n) :
    μ (μ x x) y = 0 ∧ μ y (μ x x) = 0 := by
  have hl := hsym.isLeibnizAlg.left_leibniz x x y
  have hr := hsym.right_leibniz y x x
  exact ⟨by rw [← add_sub_cancel_right (μ (μ x x) y) (μ x (μ x y)), ← hl, sub_self],
    by rw [← add_sub_cancel_left (μ (μ y x) x) (μ y (μ x x)), ← hr, sub_self]⟩

private theorem isLieAlg_of_areIsomorphic {n : ℕ} {μ ν : AlgSpace n}
    (hiso : AreIsomorphic μ ν) (h : IsLieAlg μ) : IsLieAlg ν := by
  obtain ⟨g, rfl⟩ := areIsomorphic_iff_exists_gl_smul.mp hiso
  exact (isLieAlg_gl_smul_iff g μ).mpr h

end SharedHelpers

/-! ### Section 5.1: Two-Dimensional Symmetric Leibniz Algebras -/

section TwoDimClassification

/-- Classification of nonzero 2D complex symmetric Leibniz algebras (`main.tex`, Section 5.1):
every nonzero symmetric Leibniz algebra in $V_2$ is isomorphic either to the 2D non-abelian Lie
algebra $\mu_{hy}$ (`[e₀, e₁] = e₁`) or to the 2D non-Lie symmetric Leibniz algebra $\mu_{sy}$
(`[e₀, e₀] = e₁`). -/
theorem classification_twoDim_symLeibniz {μ : AlgSpace 2} (hμ : μ ≠ 0)
    (hsym : IsSymLeibnizAlg μ) :
    AreIsomorphic μ (muHyperbolic 2 (by omega)) ∨
      AreIsomorphic μ (muSymNonLie 2 (by omega)) := by
  by_cases hlie : IsLieAlg μ
  · left
    have hex : ∃ u v : Cn 2, μ u v ≠ 0 := by
      by_contra h0; push Not at h0
      exact hμ (AlgSpace.ext fun x y ↦ by simp [h0 x y])
    obtain ⟨u, v, huv⟩ := hex
    have hli_uv : LinearIndependent ℂ ![u, v] := by
      rw [linearIndependent_fin2]
      refine ⟨fun hv0 ↦ huv ?_, fun c hc ↦ huv ?_⟩
      · simp only [Matrix.cons_val_one, Matrix.cons_val_fin_one] at hv0
        rw [hv0, AlgSpace.map_zero_right]
      · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
        rw [← hc, AlgSpace.map_smul_left, hlie.mul_self, smul_zero]
    let e₁ : Cn 2 := μ u v
    have he₁_ne : e₁ ≠ 0 := huv
    have hmem_e₁ (x y : Cn 2) : ∃ c : ℂ, μ x y = c • e₁ := by
      let b := basisOfLinearIndependentOfCardEqFinrank hli_uv (by simp)
      have hx : x = b.repr x 0 • u + b.repr x 1 • v := by
        simpa [Fin.sum_univ_two, b] using (b.sum_repr x).symm
      have hy : y = b.repr y 0 • u + b.repr y 1 • v := by
        simpa [Fin.sum_univ_two, b] using (b.sum_repr y).symm
      refine ⟨b.repr x 0 * b.repr y 1 - b.repr x 1 * b.repr y 0, ?_⟩
      conv_lhs => rw [hx, hy]
      simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
        AlgSpace.map_smul_right, hlie.mul_self, smul_zero, zero_add, add_zero, hlie.skew u v,
        smul_neg, smul_smul, sub_smul, e₁]
      module
    have hex_w : ∃ w : Cn 2, LinearIndependent ℂ ![w, e₁] := by
      obtain ⟨W, hW⟩ := Submodule.exists_isCompl (Submodule.span ℂ ({e₁} : Set (Cn 2)))
      have hfinW : Module.finrank ℂ W = 1 := by
        have hsum := Submodule.finrank_add_eq_of_isCompl hW
        rw [finrank_span_singleton he₁_ne, finrank_euclideanSpace_fin] at hsum; omega
      have hW_ne : W ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hfinW; omega
      obtain ⟨w, hwW, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hW_ne
      refine ⟨w, (linearIndependent_fin2 (K := ℂ)).mpr ⟨he₁_ne, fun c hc ↦ hw0 ?_⟩⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
      have hw_mem : w ∈ Submodule.span ℂ ({e₁} : Set (Cn 2)) ⊓ W :=
        ⟨hc ▸ Submodule.smul_mem _ c (Submodule.subset_span rfl), hwW⟩
      rwa [hW.disjoint.eq_bot, Submodule.mem_bot] at hw_mem
    obtain ⟨w, hli_we⟩ := hex_w
    obtain ⟨c, hc⟩ := hmem_e₁ w e₁
    have hc_ne : c ≠ 0 := by
      intro hc0; rw [hc0, zero_smul] at hc
      let b := basisOfLinearIndependentOfCardEqFinrank hli_we (by simp)
      have hzero : μ = 0 := AlgSpace.ext fun x y ↦ by
        have hx : x = b.repr x 0 • w + b.repr x 1 • e₁ := by
          simpa [Fin.sum_univ_two, b] using (b.sum_repr x).symm
        have hy : y = b.repr y 0 • w + b.repr y 1 • e₁ := by
          simpa [Fin.sum_univ_two, b] using (b.sum_repr y).symm
        conv_lhs => rw [hx, hy]
        simp only [AlgSpace.map_add_left, AlgSpace.map_add_right, AlgSpace.map_smul_left,
          AlgSpace.map_smul_right, hlie.mul_self, hc, hlie.skew w e₁, neg_zero, smul_zero, add_zero,
          AlgSpace.zero_apply]
      exact hμ hzero
    let e₀ : Cn 2 := c⁻¹ • w
    have hli_01 : LinearIndependent ℂ ![e₀, e₁] := by
      rw [linearIndependent_fin2] at hli_we ⊢
      refine ⟨hli_we.1, fun a ha ↦ hli_we.2 (c * a) ?_⟩
      have h1 := congrArg (c • ·) ha
      simpa [e₀, smul_smul, mul_inv_cancel₀ hc_ne] using h1
    refine areIsomorphic_of_basis_table ![e₀, e₁] hli_01 fun ψ hψ i j ↦ ?_
    fin_cases i <;> fin_cases j
    · simp [hlie.mul_self]
    · have h01 : muHyperbolic 2 (by omega) (stdBasis 2 0) (stdBasis 2 1) = stdBasis 2 1 :=
        muHyperbolic_stdBasis_zero_left 2 (by omega) 1 (by decide)
      simp only [Fin.zero_eta, Fin.mk_one, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one, h01, hψ 1]
      simp [e₀, hc, smul_smul, inv_mul_cancel₀ hc_ne]
    · have h10 : muHyperbolic 2 (by omega) (stdBasis 2 1) (stdBasis 2 0) = -stdBasis 2 1 :=
        muHyperbolic_stdBasis_zero_right 2 (by omega) 1 (by decide)
      change ψ (muHyperbolic 2 (by omega) (stdBasis 2 1) (stdBasis 2 0)) = μ e₁ e₀
      rw [h10, map_neg, hψ 1, hlie.skew e₀ e₁]
      simp [e₀, hc, smul_smul, inv_mul_cancel₀ hc_ne]
    · simp [hlie.mul_self]
  · right
    have hex : ∃ u : Cn 2, μ u u ≠ 0 := by
      by_contra h0; push Not at h0
      exact hlie ((isLieAlg_def μ).mpr ⟨h0, hsym.isLeibnizAlg⟩)
    obtain ⟨u, hu⟩ := hex
    let v : Cn 2 := μ u u
    have hcent (y : Cn 2) : μ v y = 0 ∧ μ y v = 0 :=
      mul_self_mem_center_of_isSymLeibnizAlg hsym u y
    have hli_uv : LinearIndependent ℂ ![u, v] := by
      rw [linearIndependent_fin2]
      refine ⟨hu, fun c hc ↦ hu ?_⟩
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one] at hc
      have h1 := congrArg (μ u) hc
      rw [AlgSpace.map_smul_right, (hcent u).2, smul_zero] at h1
      exact h1.symm
    refine areIsomorphic_of_basis_table ![u, v] hli_uv fun ψ hψ i j ↦ ?_
    fin_cases i <;> fin_cases j
    · have h00 : muSymNonLie 2 (by omega) (stdBasis 2 0) (stdBasis 2 0) = stdBasis 2 1 := by
        rw [muSymNonLie_stdBasis]; simp
      simp [h00, hψ 1, v]
    · have h01 : muSymNonLie 2 (by omega) (stdBasis 2 0) (stdBasis 2 1) = 0 := by
        rw [muSymNonLie_stdBasis]; simp
      simp [h01, (hcent u).2]
    · have h10 : muSymNonLie 2 (by omega) (stdBasis 2 1) (stdBasis 2 0) = 0 := by
        rw [muSymNonLie_stdBasis]; simp
      simp [h10, (hcent u).1]
    · have h11 : muSymNonLie 2 (by omega) (stdBasis 2 1) (stdBasis 2 1) = 0 := by
        rw [muSymNonLie_stdBasis]; simp
      simp [h11, (hcent v).1]

/-- The 2D hyperbolic Lie algebra $\mu_{hy}$ and the 2D non-Lie symmetric Leibniz algebra
$\mu_{sy}$ are not isomorphic. -/
theorem not_areIsomorphic_muHyperbolic_muSymNonLie_two :
    ¬ AreIsomorphic (muHyperbolic 2 (by omega)) (muSymNonLie 2 (by omega)) := fun h ↦
  not_isLieAlg_muSymNonLie 2 (by omega) (isLieAlg_of_areIsomorphic h (isLieAlg_muHyperbolic 2 _))

/-- The 2D hyperbolic Lie algebra $\mu_{hy}$ has critical type $(0 < 1; 1, 1)$. -/
theorem hasCriticalType_muHyperbolic_two :
    HasCriticalType (muHyperbolic 2 (by omega)) 2 ![0, 1] ![1, 1] := by
  let μ := muHyperbolic 2 (by omega)
  let D : Module.End ℂ (Cn 2) := diagEnd ![0, 4]
  have hD_der : D ∈ derivationSubalgebra μ := isAlgDerivation_of_stdBasis fun i j ↦ by
    fin_cases i <;> fin_cases j
    · simp [μ, D, diagEnd_stdBasis]
    · have h01 : μ (stdBasis 2 0) (stdBasis 2 1) = stdBasis 2 1 :=
        muHyperbolic_stdBasis_zero_left 2 (by omega) 1 (by decide)
      simp [D, diagEnd_stdBasis, h01]
    · have h10 : μ (stdBasis 2 1) (stdBasis 2 0) = -stdBasis 2 1 :=
        muHyperbolic_stdBasis_zero_right 2 (by omega) 1 (by decide)
      simp [D, diagEnd_stdBasis, h10]
    · simp [μ, D, diagEnd_stdBasis]
  have hmom_raw : momentOp μ = ((-4 : ℝ) : ℂ) • (1 : Module.End ℂ (Cn 2)) + D :=
    (stdBasis 2).toBasis.ext fun i ↦ by
      fin_cases i
      · change momentOp μ (stdBasis 2 0) = _
        rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
          momentOp_muHyperbolic_stdBasis 2 (by omega) 0]
        simp [D, diagEnd_stdBasis]; norm_num
      · change momentOp μ (stdBasis 2 1) = _
        rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
          momentOp_muHyperbolic_stdBasis 2 (by omega) 1]
        simp [D, diagEnd_stdBasis]
  have hc_eq : (-4 : ℝ) = critScalar μ :=
    (criticalPoint_decomposition_eq (muHyperbolic_ne_zero 2 (by omega)) hD_der hmom_raw).2.1
  have hscaled : (((1 / 4 : ℝ) : ℂ) • D) = diagEnd ![(0 : ℂ), 1] :=
    (stdBasis 2).toBasis.ext fun i ↦ by
      fin_cases i
      · change (((1 / 4 : ℝ) : ℂ) • D) (stdBasis 2 0) = _
        simp [D, diagEnd_stdBasis]
      · change (((1 / 4 : ℝ) : ℂ) • D) (stdBasis 2 1) = _
        simp [D, diagEnd_stdBasis, smul_smul]
  rw [hasCriticalType_def]
  refine ⟨muHyperbolic_ne_zero 2 (by omega), by decide, ?_, ?_, by decide, Or.inr (by decide),
    (1 / 4 : ℝ), D, by norm_num, hD_der, hc_eq ▸ hmom_raw, fun i ↦ ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro i; fin_cases i <;> decide
  · rw [hscaled, finrank_eigenspace_diagEnd]
    fin_cases i
    · exact Finset.card_eq_one.mpr ⟨0, by ext m; fin_cases m <;> simp⟩
    · exact Finset.card_eq_one.mpr ⟨1, by ext m; fin_cases m <;> simp⟩

/-- The 2D non-Lie symmetric Leibniz algebra $\mu_{sy}$ has critical type $(1 < 2; 1, 1)$. -/
theorem hasCriticalType_muSymNonLie_two :
    HasCriticalType (muSymNonLie 2 (by omega)) 2 ![1, 2] ![1, 1] := by
  let μ := muSymNonLie 2 (by omega)
  let D : Module.End ℂ (Cn 2) := diagEnd ![6, 12]
  have hD_der : D ∈ derivationSubalgebra μ := isAlgDerivation_of_stdBasis fun i j ↦ by
    fin_cases i <;> fin_cases j
    · have h00 : μ (stdBasis 2 0) (stdBasis 2 0) = stdBasis 2 1 := by
        rw [muSymNonLie_stdBasis]; simp
      change D (μ (stdBasis 2 0) (stdBasis 2 0)) =
        μ (D (stdBasis 2 0)) (stdBasis 2 0) + μ (stdBasis 2 0) (D (stdBasis 2 0))
      rw [h00, show D (stdBasis 2 0) = (6 : ℂ) • stdBasis 2 0 from diagEnd_stdBasis _ 0,
        show D (stdBasis 2 1) = (12 : ℂ) • stdBasis 2 1 from diagEnd_stdBasis _ 1,
        AlgSpace.map_smul_left, AlgSpace.map_smul_right, h00, ← add_smul]
      norm_num
    · have h01 : μ (stdBasis 2 0) (stdBasis 2 1) = 0 := by rw [muSymNonLie_stdBasis]; simp
      simp [D, diagEnd_stdBasis, h01]
    · have h10 : μ (stdBasis 2 1) (stdBasis 2 0) = 0 := by rw [muSymNonLie_stdBasis]; simp
      simp [D, diagEnd_stdBasis, h10]
    · have h11 : μ (stdBasis 2 1) (stdBasis 2 1) = 0 := by rw [muSymNonLie_stdBasis]; simp
      simp [D, diagEnd_stdBasis, h11]
  have hmom_raw : momentOp μ = ((-10 : ℝ) : ℂ) • (1 : Module.End ℂ (Cn 2)) + D :=
    (stdBasis 2).toBasis.ext fun i ↦ by
      fin_cases i
      · change momentOp μ (stdBasis 2 0) = _
        rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
          momentOp_muSymNonLie_stdBasis 2 (by omega) 0]
        change (-4 : ℂ) • stdBasis 2 0 = ((-10 : ℝ) : ℂ) • stdBasis 2 0 + D (stdBasis 2 0)
        rw [show D (stdBasis 2 0) = (6 : ℂ) • stdBasis 2 0 from diagEnd_stdBasis _ 0, ← add_smul]
        norm_num
      · change momentOp μ (stdBasis 2 1) = _
        rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
          momentOp_muSymNonLie_stdBasis 2 (by omega) 1]
        change (2 : ℂ) • stdBasis 2 1 = ((-10 : ℝ) : ℂ) • stdBasis 2 1 + D (stdBasis 2 1)
        rw [show D (stdBasis 2 1) = (12 : ℂ) • stdBasis 2 1 from diagEnd_stdBasis _ 1, ← add_smul]
        norm_num
  have hc_eq : (-10 : ℝ) = critScalar μ :=
    (criticalPoint_decomposition_eq (muSymNonLie_ne_zero 2 (by omega)) hD_der hmom_raw).2.1
  have hscaled : (((1 / 6 : ℝ) : ℂ) • D) = diagEnd ![(1 : ℂ), 2] :=
    (stdBasis 2).toBasis.ext fun i ↦ by
      fin_cases i
      · change (((1 / 6 : ℝ) : ℂ) • D) (stdBasis 2 0) = _
        simp [D, diagEnd_stdBasis, smul_smul]
      · change (((1 / 6 : ℝ) : ℂ) • D) (stdBasis 2 1) = _
        simp [D, diagEnd_stdBasis, smul_smul]; norm_num
  rw [hasCriticalType_def]
  refine ⟨muSymNonLie_ne_zero 2 (by omega), by decide, ?_, ?_, by decide, Or.inr (by decide),
    (1 / 6 : ℝ), D, by norm_num, hD_der, hc_eq ▸ hmom_raw, fun i ↦ ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro i; fin_cases i <;> decide
  · rw [hscaled, finrank_eigenspace_diagEnd]
    fin_cases i
    · exact Finset.card_eq_one.mpr ⟨0, by ext m; fin_cases m <;> simp⟩
    · exact Finset.card_eq_one.mpr ⟨1, by ext m; fin_cases m <;> simp⟩

end TwoDimClassification

/-! ### Section 6: Open Problems and Non-Symmetric 2D Critical Point -/

section SectionSix

/-- Open Problem 6.1: Do all critical points of $F_n : L_n \to \mathbb{R}$
necessarily have nonnegative eigenvalue types? -/
def ProblemNonnegEigenvalues : Prop :=
  ∀ (n : ℕ) (μ : AlgSpace n), IsLeibnizAlg μ →
    ∀ (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ),
      HasCriticalType μ r k d → ∀ i : Fin r, 0 ≤ k i

theorem problemNonnegEigenvalues_def :
    ProblemNonnegEigenvalues ↔
      ∀ (n : ℕ) (μ : AlgSpace n), IsLeibnizAlg μ →
        ∀ (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ),
          HasCriticalType μ r k d → ∀ i : Fin r, 0 ≤ k i :=
  Iff.rfl

/-- Open Problem 6.2: Do all nilpotent critical points of $F_n : L_n \to \mathbb{R}$
necessarily have positive eigenvalue types? -/
def ProblemNilpotentPosEigenvalues : Prop :=
  ∀ (n : ℕ) (μ : AlgSpace n) (hleib : IsLeibnizAlg μ),
    (let _ := BracketAlg.toLeftLeibnizRing hleib; IsNilpotentLeibniz (BracketAlg μ)) →
    ∀ (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ),
      HasCriticalType μ r k d → ∀ i : Fin r, 0 < k i

theorem problemNilpotentPosEigenvalues_def :
    ProblemNilpotentPosEigenvalues ↔
      ∀ (n : ℕ) (μ : AlgSpace n) (hleib : IsLeibnizAlg μ),
        (let _ := BracketAlg.toLeftLeibnizRing hleib; IsNilpotentLeibniz (BracketAlg μ)) →
        ∀ (r : ℕ) (k : Fin r → ℤ) (d : Fin r → ℕ),
          HasCriticalType μ r k d → ∀ i : Fin r, 0 < k i :=
  Iff.rfl

/-- The two-dimensional non-symmetric left Leibniz algebra $e_0 e_1 = e_1$ (all other basis
products zero) from Section 6 (`main.tex`, line 878). -/
def twoDimNonSymLeibniz : AlgSpace 2 := elemAlg 0 1 1

@[simp, grind =]
theorem twoDimNonSymLeibniz_apply (x y : Cn 2) :
    twoDimNonSymLeibniz x y = (x.ofLp 0 * y.ofLp 1) • stdBasis 2 1 := (rfl)

theorem twoDimNonSymLeibniz_ne_zero : twoDimNonSymLeibniz ≠ 0 := by
  intro h0
  have h1 := congrArg (fun μ : AlgSpace 2 ↦ μ (stdBasis 2 0) (stdBasis 2 1)) h0
  simp only [twoDimNonSymLeibniz_apply, stdBasis_ofLp, ↓reduceIte, mul_one, one_smul,
    AlgSpace.zero_apply] at h1
  exact (stdBasis 2).toBasis.ne_zero 1 h1

theorem isLeibnizAlg_twoDimNonSymLeibniz : IsLeibnizAlg twoDimNonSymLeibniz := by
  rw [isLeibnizAlg_def]; intro x y z
  simp only [twoDimNonSymLeibniz_apply, PiLp.smul_apply, smul_eq_mul, stdBasis_ofLp,
    Fin.zero_eq_one_iff, OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, zero_mul, zero_smul, zero_add,
    mul_one]
  congr 1; ring

theorem not_isSymLeibnizAlg_twoDimNonSymLeibniz : ¬ IsSymLeibnizAlg twoDimNonSymLeibniz := by
  intro h
  have hr := h.right_leibniz (stdBasis 2 0) (stdBasis 2 0) (stdBasis 2 1)
  simp only [twoDimNonSymLeibniz_apply, stdBasis_ofLp, Fin.one_eq_zero_iff, Fin.zero_eq_one_iff,
    OfNat.ofNat_ne_one, ↓reduceIte, mul_zero, zero_smul, PiLp.zero_apply, mul_one,
    one_smul, zero_add] at hr
  exact (stdBasis 2).toBasis.ne_zero 1 hr.symm

private theorem momentOp_twoDimNonSymLeibniz_stdBasis (a : Fin 2) :
    momentOp twoDimNonSymLeibniz (stdBasis 2 a) =
      if a = 0 then (-2 : ℂ) • stdBasis 2 0 else 0 := by
  let ev : Fin 2 → ℝ := fun k ↦ if k = 0 then -2 else 0
  have hdiag : momentOp twoDimNonSymLeibniz (stdBasis 2 a) = (ev a : ℂ) • stdBasis 2 a := by
    refine momentOp_stdBasis_of_inner ev (fun p q ↦ ?_) a
    rw [inner_momentOp_stdBasis]
    fin_cases p <;> fin_cases q <;>
      simp [Fin.sum_univ_two, twoDimNonSymLeibniz_apply, stdBasis_ofLp, ev]
  rw [hdiag]
  fin_cases a <;> simp [ev]

/-- The 2D non-symmetric left Leibniz algebra `twoDimNonSymLeibniz` has critical type
$(0 < 1; 1, 1)$. -/
theorem hasCriticalType_twoDimNonSymLeibniz :
    HasCriticalType twoDimNonSymLeibniz 2 ![0, 1] ![1, 1] := by
  let D : Module.End ℂ (Cn 2) := diagEnd ![0, 2]
  have hD_der : D ∈ derivationSubalgebra twoDimNonSymLeibniz :=
    isAlgDerivation_of_stdBasis fun i j ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [twoDimNonSymLeibniz_apply, stdBasis_ofLp, D, diagEnd_stdBasis]
  have hmom_raw :
      momentOp twoDimNonSymLeibniz = ((-2 : ℝ) : ℂ) • (1 : Module.End ℂ (Cn 2)) + D :=
    (stdBasis 2).toBasis.ext fun i ↦ by
      fin_cases i
      · change momentOp twoDimNonSymLeibniz (stdBasis 2 0) = _
        rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
          momentOp_twoDimNonSymLeibniz_stdBasis 0]
        simp [D, diagEnd_stdBasis]
      · change momentOp twoDimNonSymLeibniz (stdBasis 2 1) = _
        rw [LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self,
          momentOp_twoDimNonSymLeibniz_stdBasis 1]
        simp [D, diagEnd_stdBasis]
  have hc_eq : (-2 : ℝ) = critScalar twoDimNonSymLeibniz :=
    (criticalPoint_decomposition_eq twoDimNonSymLeibniz_ne_zero hD_der hmom_raw).2.1
  have hscaled : (((1 / 2 : ℝ) : ℂ) • D) = diagEnd ![(0 : ℂ), 1] :=
    (stdBasis 2).toBasis.ext fun i ↦ by
      fin_cases i
      · change (((1 / 2 : ℝ) : ℂ) • D) (stdBasis 2 0) = _
        simp [D, diagEnd_stdBasis]
      · change (((1 / 2 : ℝ) : ℂ) • D) (stdBasis 2 1) = _
        simp [D, diagEnd_stdBasis, smul_smul]
  rw [hasCriticalType_def]
  refine ⟨twoDimNonSymLeibniz_ne_zero, by decide, ?_, ?_, by decide, Or.inr (by decide),
    (1 / 2 : ℝ), D, by norm_num, hD_der, hc_eq ▸ hmom_raw, fun i ↦ ?_⟩
  · intro a b hab; fin_cases a <;> fin_cases b <;> simp_all
  · intro i; fin_cases i <;> decide
  · rw [hscaled, finrank_eigenspace_diagEnd]
    fin_cases i
    · exact Finset.card_eq_one.mpr ⟨0, by ext m; fin_cases m <;> simp⟩
    · exact Finset.card_eq_one.mpr ⟨1, by ext m; fin_cases m <;> simp⟩

/-- `[twoDimNonSymLeibniz]` is a critical point of $F_2 : L_2 \to \mathbb{R}$ outside $S_2$. -/
theorem isCriticalPoint_twoDimNonSymLeibniz :
    IsCriticalPoint (Projectivization.mk ℂ twoDimNonSymLeibniz twoDimNonSymLeibniz_ne_zero) :=
  hasCriticalType_twoDimNonSymLeibniz.isCriticalPoint

/-- Critical value $F_2([\mathrm{twoDimNonSymLeibniz}]) = 4$. -/
theorem momentNormSq_twoDimNonSymLeibniz :
    momentNormSq 2 (Projectivization.mk ℂ twoDimNonSymLeibniz twoDimNonSymLeibniz_ne_zero) = 4 := by
  have h := momentNormSq_eq_of_hasCriticalType_ne_zero hasCriticalType_twoDimNonSymLeibniz
    (fun h0 ↦ by have := h0 1; norm_num at this)
  rw [h]; simp [Fin.sum_univ_two]; norm_num

end SectionSix

/-! ### Section 5.2 Table I: 3D Algebra Definitions and Erratum 2 Disproofs -/

section TableOneDefs

/-- 3D Heisenberg Lie algebra $\mathrm{L}_1$: $[e_0, e_1] = e_2$, $[e_1, e_0] = -e_2$. -/
def algL1 : AlgSpace 3 := elemAlg 0 1 2 - elemAlg 1 0 2

/-- 3D Lie algebra $\mathrm{L}_2$: $[e_0, e_1] = e_1$, $[e_1, e_0] = -e_1$. -/
def algL2 : AlgSpace 3 := elemAlg 0 1 1 - elemAlg 1 0 1

/-- 3D Lie algebra $\mathrm{L}_3(\alpha)$:
$[e_2, e_0] = e_0$, $[e_0, e_2] = -e_0$, $[e_2, e_1] = \alpha e_1$, $[e_1, e_2] = -\alpha e_1$. -/
def algL3 (α : ℂ) : AlgSpace 3 :=
  elemAlg 2 0 0 - elemAlg 0 2 0 + α • (elemAlg 2 1 1 - elemAlg 1 2 1)

/-- 3D Lie algebra $\mathrm{L}_4$:
$[e_2, e_0] = e_0 + e_1$, $[e_0, e_2] = -(e_0 + e_1)$, $[e_2, e_1] = e_1$, $[e_1, e_2] = -e_1$. -/
def algL4 : AlgSpace 3 :=
  elemAlg 2 0 0 + elemAlg 2 0 1 - elemAlg 0 2 0 - elemAlg 0 2 1 + elemAlg 2 1 1 - elemAlg 1 2 1

/-- 3D simple Lie algebra $\mathrm{L}_5 \cong \mathfrak{sl}_2(\mathbb{C})$:
$[e_2, e_0] = 2 e_0$, $[e_2, e_1] = -2 e_1$, $[e_0, e_1] = e_2$ (and skew-symmetric reverses). -/
def algL5 : AlgSpace 3 :=
  (2 : ℂ) • (elemAlg 2 0 0 - elemAlg 0 2 0) - (2 : ℂ) • (elemAlg 2 1 1 - elemAlg 1 2 1) +
    (elemAlg 0 1 2 - elemAlg 1 0 2)

/-- 3D non-Lie symmetric Leibniz algebra $\mathrm{S}_1$: $[e_2, e_2] = e_0$. -/
def algS1 : AlgSpace 3 := elemAlg 2 2 0

/-- 3D non-Lie symmetric Leibniz algebra $\mathrm{S}_2$: $[e_1, e_1] = e_0$, $[e_2, e_2] = e_0$. -/
def algS2 : AlgSpace 3 := elemAlg 1 1 0 + elemAlg 2 2 0

/-- 3D non-Lie symmetric Leibniz algebra $\mathrm{S}_3(\beta)$:
$[e_1, e_1] = \beta e_0$, $[e_2, e_1] = e_0$, $[e_2, e_2] = e_0$. -/
def algS3 (β : ℂ) : AlgSpace 3 := β • elemAlg 1 1 0 + elemAlg 2 1 0 + elemAlg 2 2 0

/-- 3D non-Lie symmetric Leibniz algebra $\mathrm{S}_6$:
$[e_1, e_2] = e_1$, $[e_2, e_1] = -e_1$, $[e_2, e_2] = e_0$. -/
def algS6 : AlgSpace 3 := elemAlg 1 2 1 - elemAlg 2 1 1 + elemAlg 2 2 0

/-- Table I entry $\mathrm{S}_4$: $[e_0, e_2] = e_0$ (strictly right Leibniz; Erratum 2). -/
def algS4 : AlgSpace 3 := elemAlg 0 2 0

/-- Table I entry $\mathrm{S}_5(\alpha)$:
$[e_0, e_2] = \alpha e_0$, $[e_1, e_2] = e_1$, $[e_2, e_1] = -e_1$
(strictly right Leibniz for $\alpha \neq 0$; Erratum 2). -/
def algS5 (α : ℂ) : AlgSpace 3 := α • elemAlg 0 2 0 + elemAlg 1 2 1 - elemAlg 2 1 1

/-- Table I entry $\mathrm{S}_7(\alpha)$:
$[e_0, e_2] = \alpha e_0$, $[e_1, e_2] = e_1$ (strictly right Leibniz; Erratum 2). -/
def algS7 (α : ℂ) : AlgSpace 3 := α • elemAlg 0 2 0 + elemAlg 1 2 1

/-- Table I entry $\mathrm{S}_8$:
$[e_0, e_2] = e_0 + e_1$, $[e_2, e_2] = e_0$ (strictly right Leibniz; Erratum 2). -/
def algS8 : AlgSpace 3 := elemAlg 0 2 0 + elemAlg 0 2 1 + elemAlg 2 2 0

@[simp, grind =]
theorem algL1_apply (x y : Cn 3) :
    algL1 x y = (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0) • stdBasis 3 2 := by
  change elemAlg 0 1 2 x y - elemAlg 1 0 2 x y = _
  simp [elemAlg_apply, sub_smul]

@[simp, grind =]
theorem algL2_apply (x y : Cn 3) :
    algL2 x y = (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0) • stdBasis 3 1 := by
  change elemAlg 0 1 1 x y - elemAlg 1 0 1 x y = _
  simp [elemAlg_apply, sub_smul]

@[simp, grind =]
theorem algL3_apply (α : ℂ) (x y : Cn 3) :
    algL3 α x y =
      (x.ofLp 2 * y.ofLp 0 - x.ofLp 0 * y.ofLp 2) • stdBasis 3 0 +
        (α * (x.ofLp 2 * y.ofLp 1 - x.ofLp 1 * y.ofLp 2)) • stdBasis 3 1 := by
  change (elemAlg 2 0 0 x y - elemAlg 0 2 0 x y) +
      α • (elemAlg 2 1 1 x y - elemAlg 1 2 1 x y) = _
  simp [elemAlg_apply, sub_smul, smul_sub, smul_smul, mul_sub]

@[simp, grind =]
theorem algL4_apply (x y : Cn 3) :
    algL4 x y =
      (x.ofLp 2 * y.ofLp 0 - x.ofLp 0 * y.ofLp 2) • stdBasis 3 0 +
        (x.ofLp 2 * y.ofLp 0 - x.ofLp 0 * y.ofLp 2 +
          (x.ofLp 2 * y.ofLp 1 - x.ofLp 1 * y.ofLp 2)) • stdBasis 3 1 := by
  change ((((elemAlg 2 0 0 x y + elemAlg 2 0 1 x y) - elemAlg 0 2 0 x y) - elemAlg 0 2 1 x y) +
      elemAlg 2 1 1 x y) - elemAlg 1 2 1 x y = _
  simp only [elemAlg_apply, sub_smul, add_smul]; abel

@[simp, grind =]
theorem algL5_apply (x y : Cn 3) :
    algL5 x y =
      (2 * (x.ofLp 2 * y.ofLp 0 - x.ofLp 0 * y.ofLp 2)) • stdBasis 3 0 +
        (-2 * (x.ofLp 2 * y.ofLp 1 - x.ofLp 1 * y.ofLp 2)) • stdBasis 3 1 +
        (x.ofLp 0 * y.ofLp 1 - x.ofLp 1 * y.ofLp 0) • stdBasis 3 2 := by
  change ((2 : ℂ) • (elemAlg 2 0 0 x y - elemAlg 0 2 0 x y) -
      (2 : ℂ) • (elemAlg 2 1 1 x y - elemAlg 1 2 1 x y)) +
      (elemAlg 0 1 2 x y - elemAlg 1 0 2 x y) = _
  simp only [elemAlg_apply, sub_smul, smul_sub, smul_smul, neg_mul, neg_smul, mul_sub]; abel

@[simp, grind =]
theorem algS1_apply (x y : Cn 3) :
    algS1 x y = (x.ofLp 2 * y.ofLp 2) • stdBasis 3 0 := (rfl)

@[simp, grind =]
theorem algS2_apply (x y : Cn 3) :
    algS2 x y = (x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2) • stdBasis 3 0 := by
  change elemAlg 1 1 0 x y + elemAlg 2 2 0 x y = _
  simp [elemAlg_apply, add_smul]

@[simp, grind =]
theorem algS3_apply (β : ℂ) (x y : Cn 3) :
    algS3 β x y =
      (β * (x.ofLp 1 * y.ofLp 1) + x.ofLp 2 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2) •
        stdBasis 3 0 := by
  change (β • elemAlg 1 1 0 x y + elemAlg 2 1 0 x y) + elemAlg 2 2 0 x y = _
  simp [elemAlg_apply, add_smul, smul_smul]

@[simp, grind =]
theorem algS6_apply (x y : Cn 3) :
    algS6 x y =
      (x.ofLp 2 * y.ofLp 2) • stdBasis 3 0 +
        (x.ofLp 1 * y.ofLp 2 - x.ofLp 2 * y.ofLp 1) • stdBasis 3 1 := by
  change (elemAlg 1 2 1 x y - elemAlg 2 1 1 x y) + elemAlg 2 2 0 x y = _
  simp only [elemAlg_apply, sub_smul]; abel

@[simp, grind =]
theorem algS4_apply (x y : Cn 3) :
    algS4 x y = (x.ofLp 0 * y.ofLp 2) • stdBasis 3 0 := (rfl)

@[simp, grind =]
theorem algS5_apply (α : ℂ) (x y : Cn 3) :
    algS5 α x y =
      (α * (x.ofLp 0 * y.ofLp 2)) • stdBasis 3 0 +
        (x.ofLp 1 * y.ofLp 2 - x.ofLp 2 * y.ofLp 1) • stdBasis 3 1 := by
  change (α • elemAlg 0 2 0 x y + elemAlg 1 2 1 x y) - elemAlg 2 1 1 x y = _
  simp only [elemAlg_apply, sub_smul, smul_smul]; abel

@[simp, grind =]
theorem algS7_apply (α : ℂ) (x y : Cn 3) :
    algS7 α x y =
      (α * (x.ofLp 0 * y.ofLp 2)) • stdBasis 3 0 +
        (x.ofLp 1 * y.ofLp 2) • stdBasis 3 1 := by
  change α • elemAlg 0 2 0 x y + elemAlg 1 2 1 x y = _
  simp [elemAlg_apply, smul_smul]

@[simp, grind =]
theorem algS8_apply (x y : Cn 3) :
    algS8 x y =
      (x.ofLp 0 * y.ofLp 2 + x.ofLp 2 * y.ofLp 2) • stdBasis 3 0 +
        (x.ofLp 0 * y.ofLp 2) • stdBasis 3 1 := by
  change (elemAlg 0 2 0 x y + elemAlg 0 2 1 x y) + elemAlg 2 2 0 x y = _
  simp only [elemAlg_apply, add_smul]; abel

private theorem cn3_ext {x y : Cn 3}
    (h0 : x.ofLp 0 = y.ofLp 0) (h1 : x.ofLp 1 = y.ofLp 1) (h2 : x.ofLp 2 = y.ofLp 2) :
    x = y :=
  PiLp.ext fun i ↦ by fin_cases i <;> assumption

private theorem ne_zero_of_apply_coord {μ : AlgSpace 3} (i j k : Fin 3)
    (h : (μ (stdBasis 3 i) (stdBasis 3 j)).ofLp k ≠ 0) : μ ≠ 0 := by
  intro h0; exact h (by rw [h0, AlgSpace.zero_apply, PiLp.zero_apply])

theorem algL1_ne_zero : algL1 ≠ 0 :=
  ne_zero_of_apply_coord 0 1 2 (by simp [stdBasis_ofLp])
theorem algL2_ne_zero : algL2 ≠ 0 :=
  ne_zero_of_apply_coord 0 1 1 (by simp [stdBasis_ofLp])
theorem algL3_ne_zero (α : ℂ) : algL3 α ≠ 0 :=
  ne_zero_of_apply_coord 2 0 0 (by simp [stdBasis_ofLp])
theorem algL4_ne_zero : algL4 ≠ 0 :=
  ne_zero_of_apply_coord 2 0 0 (by simp [stdBasis_ofLp])
theorem algL5_ne_zero : algL5 ≠ 0 :=
  ne_zero_of_apply_coord 0 1 2 (by simp [stdBasis_ofLp])
theorem algS1_ne_zero : algS1 ≠ 0 :=
  ne_zero_of_apply_coord 2 2 0 (by simp [stdBasis_ofLp])
theorem algS2_ne_zero : algS2 ≠ 0 :=
  ne_zero_of_apply_coord 2 2 0 (by simp [stdBasis_ofLp])
theorem algS3_ne_zero (β : ℂ) : algS3 β ≠ 0 :=
  ne_zero_of_apply_coord 2 2 0 (by simp [stdBasis_ofLp])
theorem algS6_ne_zero : algS6 ≠ 0 :=
  ne_zero_of_apply_coord 2 2 0 (by simp [stdBasis_ofLp])
theorem algS4_ne_zero : algS4 ≠ 0 :=
  ne_zero_of_apply_coord 0 2 0 (by simp [stdBasis_ofLp])
theorem algS5_ne_zero (α : ℂ) : algS5 α ≠ 0 :=
  ne_zero_of_apply_coord 1 2 1 (by simp [stdBasis_ofLp])
theorem algS7_ne_zero (α : ℂ) : algS7 α ≠ 0 :=
  ne_zero_of_apply_coord 1 2 1 (by simp [stdBasis_ofLp])
theorem algS8_ne_zero : algS8 ≠ 0 :=
  ne_zero_of_apply_coord 2 2 0 (by simp [stdBasis_ofLp])

theorem isLieAlg_algL1 : IsLieAlg algL1 := (isLieAlg_iff _).mpr
  ⟨fun x ↦ by simp [mul_comm], fun x y z ↦
    cn3_ext (by simp [stdBasis_ofLp]) (by simp [stdBasis_ofLp]) (by simp [stdBasis_ofLp])⟩

theorem isLieAlg_algL2 : IsLieAlg algL2 := (isLieAlg_iff _).mpr
  ⟨fun x ↦ by simp [mul_comm], fun x y z ↦
    cn3_ext (by simp [stdBasis_ofLp]) (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp])⟩

theorem isLieAlg_algL3 (α : ℂ) : IsLieAlg (algL3 α) := (isLieAlg_iff _).mpr
  ⟨fun x ↦ by simp [mul_comm], fun x y z ↦
    cn3_ext (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp]; ring)
      (by simp [stdBasis_ofLp])⟩

theorem isLieAlg_algL4 : IsLieAlg algL4 := (isLieAlg_iff _).mpr
  ⟨fun x ↦ by simp [mul_comm], fun x y z ↦
    cn3_ext (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp]; ring)
      (by simp [stdBasis_ofLp])⟩

theorem isLieAlg_algL5 : IsLieAlg algL5 := (isLieAlg_iff _).mpr
  ⟨fun x ↦ by simp [mul_comm], fun x y z ↦
    cn3_ext (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp]; ring)
      (by simp [stdBasis_ofLp]; ring)⟩

private theorem isSymLeibnizAlg_of_twoStep_zero {μ : AlgSpace 3}
    (h : ∀ x y z : Cn 3, μ x (μ y z) = 0 ∧ μ (μ x y) z = 0) : IsSymLeibnizAlg μ :=
  (isSymLeibnizAlg_iff _).mpr
    ⟨fun x y z ↦ by rw [(h x y z).1, (h x y z).2, (h y x z).1, add_zero],
     fun x y z ↦ by rw [(h x y z).2, (h x z y).2, (h x y z).1, add_zero]⟩

theorem isSymLeibnizAlg_algS1 : IsSymLeibnizAlg algS1 :=
  isSymLeibnizAlg_of_twoStep_zero fun _ _ _ ↦ ⟨by simp [stdBasis_ofLp], by simp [stdBasis_ofLp]⟩

theorem isSymLeibnizAlg_algS2 : IsSymLeibnizAlg algS2 :=
  isSymLeibnizAlg_of_twoStep_zero fun _ _ _ ↦ ⟨by simp [stdBasis_ofLp], by simp [stdBasis_ofLp]⟩

theorem isSymLeibnizAlg_algS3 (β : ℂ) : IsSymLeibnizAlg (algS3 β) :=
  isSymLeibnizAlg_of_twoStep_zero fun _ _ _ ↦ ⟨by simp [stdBasis_ofLp], by simp [stdBasis_ofLp]⟩

theorem isSymLeibnizAlg_algS6 : IsSymLeibnizAlg algS6 := (isSymLeibnizAlg_iff _).mpr
  ⟨fun x y z ↦ cn3_ext (by simp [stdBasis_ofLp]) (by simp [stdBasis_ofLp]; ring)
      (by simp [stdBasis_ofLp]),
    fun x y z ↦ cn3_ext (by simp [stdBasis_ofLp]) (by simp [stdBasis_ofLp]; ring)
      (by simp [stdBasis_ofLp])⟩

private theorem not_isLieAlg_of_mul_self_coord {μ : AlgSpace 3} (i k : Fin 3)
    (h : (μ (stdBasis 3 i) (stdBasis 3 i)).ofLp k ≠ 0) : ¬ IsLieAlg μ := fun hlie ↦
  h (by rw [hlie.mul_self, PiLp.zero_apply])

theorem not_isLieAlg_algS1 : ¬ IsLieAlg algS1 :=
  not_isLieAlg_of_mul_self_coord 2 0 (by simp [stdBasis_ofLp])
theorem not_isLieAlg_algS2 : ¬ IsLieAlg algS2 :=
  not_isLieAlg_of_mul_self_coord 2 0 (by simp [stdBasis_ofLp])
theorem not_isLieAlg_algS3 (β : ℂ) : ¬ IsLieAlg (algS3 β) :=
  not_isLieAlg_of_mul_self_coord 2 0 (by simp [stdBasis_ofLp])
theorem not_isLieAlg_algS6 : ¬ IsLieAlg algS6 :=
  not_isLieAlg_of_mul_self_coord 2 0 (by simp [stdBasis_ofLp])

/-- Erratum 2: Table I entry $\mathrm{S}_4$ (`[e₀, e₂] = e₀`) fails the left Leibniz identity. -/
theorem erratum_algS4_not_isLeibnizAlg : ¬ IsLeibnizAlg algS4 := fun h ↦ by
  have h0 := congrArg (fun v : Cn 3 ↦ v.ofLp 0)
    (h.left_leibniz (stdBasis 3 0) (stdBasis 3 2) (stdBasis 3 2))
  simp [stdBasis_ofLp] at h0

/-- Erratum 2: Table I entry $\mathrm{S}_5(\alpha)$ fails the left Leibniz identity for every
$\alpha \neq 0$. -/
theorem erratum_algS5_not_isLeibnizAlg {α : ℂ} (hα : α ≠ 0) : ¬ IsLeibnizAlg (algS5 α) :=
  fun h ↦ by
    have h0 := congrArg (fun v : Cn 3 ↦ v.ofLp 0)
      (h.left_leibniz (stdBasis 3 0) (stdBasis 3 2) (stdBasis 3 2))
    simp [stdBasis_ofLp, hα] at h0

/-- Erratum 2: Table I entry $\mathrm{S}_7(\alpha)$ fails the left Leibniz identity for every
$\alpha \in \mathbb{C}$. -/
theorem erratum_algS7_not_isLeibnizAlg (α : ℂ) : ¬ IsLeibnizAlg (algS7 α) := fun h ↦ by
  have h1 := congrArg (fun v : Cn 3 ↦ v.ofLp 1)
    (h.left_leibniz (stdBasis 3 1) (stdBasis 3 2) (stdBasis 3 2))
  simp [stdBasis_ofLp] at h1

/-- Erratum 2: Table I entry $\mathrm{S}_8$ fails the left Leibniz identity. -/
theorem erratum_algS8_not_isLeibnizAlg : ¬ IsLeibnizAlg algS8 := fun h ↦ by
  have h0 := congrArg (fun v : Cn 3 ↦ v.ofLp 0)
    (h.left_leibniz (stdBasis 3 0) (stdBasis 3 2) (stdBasis 3 2))
  simp [stdBasis_ofLp] at h0

/-- Table I entry $\mathrm{S}_4$ satisfies the right Leibniz identity. -/
theorem rightLeibniz_algS4 (x y z : Cn 3) :
    algS4 (algS4 x y) z = algS4 x (algS4 y z) + algS4 (algS4 x z) y :=
  cn3_ext (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp]) (by simp [stdBasis_ofLp])

/-- Table I entry $\mathrm{S}_5(\alpha)$ satisfies the right Leibniz identity. -/
theorem rightLeibniz_algS5 (α : ℂ) (x y z : Cn 3) :
    algS5 α (algS5 α x y) z = algS5 α x (algS5 α y z) + algS5 α (algS5 α x z) y :=
  cn3_ext (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp]; ring)
    (by simp [stdBasis_ofLp])

/-- Table I entry $\mathrm{S}_7(\alpha)$ satisfies the right Leibniz identity. -/
theorem rightLeibniz_algS7 (α : ℂ) (x y z : Cn 3) :
    algS7 α (algS7 α x y) z = algS7 α x (algS7 α y z) + algS7 α (algS7 α x z) y :=
  cn3_ext (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp]; ring)
    (by simp [stdBasis_ofLp])

/-- Table I entry $\mathrm{S}_8$ satisfies the right Leibniz identity. -/
theorem rightLeibniz_algS8 (x y z : Cn 3) :
    algS8 (algS8 x y) z = algS8 x (algS8 y z) + algS8 (algS8 x z) y :=
  cn3_ext (by simp [stdBasis_ofLp]; ring) (by simp [stdBasis_ofLp]; ring)
    (by simp [stdBasis_ofLp])

end TableOneDefs

end

end Papers.arxiv_2301_13203
