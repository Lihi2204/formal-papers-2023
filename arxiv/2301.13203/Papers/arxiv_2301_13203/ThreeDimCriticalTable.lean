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

public import Papers.arxiv_2301_13203.GeneralExtensions
public import Papers.arxiv_2301_13203.SymmetricStructure
public import Papers.arxiv_2301_13203.TwoAndThreeDimClassification
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Three-Dimensional Symmetric Leibniz Critical Points (Table I)

Formalization of Section 5.2 (Table I, `main.tex`, lines 778--855) of Zhiqi Chen, Saiyu Wang, and
Hui Zhang, *The moment map for the variety of Leibniz algebras* (`arXiv:2301.13203v1`), proved in
Lean with standard Lean axioms.

## Main declarations

- `hasCriticalType_algL1`, `momentNormSq_algL1`, `hasCriticalType_algL2`, `momentNormSq_algL2`,
  `hasCriticalType_algL3`, `momentNormSq_algL3`, `hasCriticalType_algS1`, `momentNormSq_algS1`,
  `hasCriticalType_algS2`, `momentNormSq_algS2`:
  direct critical types and critical values in the standard orthonormal basis for
  $\mathrm{L}_1, \mathrm{L}_2, \mathrm{L}_3(\alpha), \mathrm{S}_1, \mathrm{S}_2$.
- `areIsomorphic_algL5_sl2CrossAlg`, `hasCriticalType_sl2CrossAlg`,
  `exists_criticalPoint_in_orbit_algL5`, `exists_criticalPoint_in_orbit_algS3`:
  critical representatives in the $\mathrm{GL}(3, \mathbb{C})$-orbits of
  $\mathrm{L}_5 \cong \mathfrak{sl}_2(\mathbb{C})$ and $\mathrm{S}_3(\beta)$
  ($\beta \neq 1/4$).
- `no_criticalPoint_in_orbit_algL4`, `no_criticalPoint_in_orbit_algS6`,
  `no_criticalPoint_in_orbit_algS3_quarter`:
  non-existence of critical points in the $\mathrm{GL}(3, \mathbb{C})$-orbits of
  $\mathrm{L}_4$, $\mathrm{S}_6$, and $\mathrm{S}_3(1/4)$.
- `hasCriticalType_algS4`, `momentNormSq_algS4`, `hasCriticalType_algS5`, `momentNormSq_algS5`,
  `hasCriticalType_algS7`, `momentNormSq_algS7`, `no_criticalPoint_in_orbit_algS8`:
  $\mathbb{P}V_3$ critical types and values of the strictly right-Leibniz Erratum 2 entries
  $\mathrm{S}_4$, $\mathrm{S}_5(\alpha)$, and $\mathrm{S}_7(\alpha)$, together with orbit
  non-criticality of $\mathrm{S}_8$.

## Source correspondence

- `main.tex`, Section 5.2 Table I (lines 778--855):
  - Rows $\mathrm{L}_1, \mathrm{L}_2, \mathrm{L}_3(\alpha), \mathrm{S}_1, \mathrm{S}_2$:
    `hasCriticalType_algL1`--`momentNormSq_algS2`.
  - Rows $\mathrm{L}_5$ and $\mathrm{S}_3(\beta)$ ($\beta \neq 1/4$):
    `exists_criticalPoint_in_orbit_algL5`, `exists_criticalPoint_in_orbit_algS3`.
  - Non-critical orbits $\mathrm{L}_4$, $\mathrm{S}_6$, $\mathrm{S}_3(1/4)$:
    `no_criticalPoint_in_orbit_algL4`, `no_criticalPoint_in_orbit_algS6`,
    `no_criticalPoint_in_orbit_algS3_quarter`.
  - Erratum 2 right-Leibniz rows $\mathrm{S}_4$, $\mathrm{S}_5(\alpha)$, $\mathrm{S}_7(\alpha)$,
    $\mathrm{S}_8$: `hasCriticalType_algS4`--`momentNormSq_algS7`,
    `no_criticalPoint_in_orbit_algS8`.

## Formalization Notes

- As documented in `TwoAndThreeDimClassification`, Table I entries $\mathrm{S}_4$,
  $\mathrm{S}_5(\alpha)$ ($\alpha \neq 0$), $\mathrm{S}_7(\alpha)$, and $\mathrm{S}_8$ are
  strictly right Leibniz and fail the left Leibniz identity; we nevertheless record the ambient
  $\mathbb{P}V_3$ critical type $(0 < 1; 1, 2)$ and critical value $4$ for $\mathrm{S}_4$,
  $\mathrm{S}_5(\alpha)$, and $\mathrm{S}_7(\alpha)$, and prove orbit non-criticality of
  $\mathrm{S}_8$ (`no_criticalPoint_in_orbit_algS8`).
-/

public section

open scoped InnerProductSpace LinearAlgebra.Projectivization

namespace Papers.arxiv_2301_13203

noncomputable section

/-! ### 1. Diagonal Moment-Operator Engine and Shared Helpers -/

section SharedHelpers

private theorem inner_momentOp_orthonormalBasis {n : ℕ} (b : OrthonormalBasis (Fin n) ℂ (Cn n))
    (μ : AlgSpace n) (x y : Cn n) :
    ⟪momentOp μ x, y⟫_ℂ =
      2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (b i) (b j), x⟫_ℂ * ⟪μ (b i) (b j), y⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ (b i) x, μ (b i) y⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ x (b i), μ y (b i)⟫_ℂ := by
  rw [inner_momentOp_apply b μ x y]
  have hsum (u v : Fin n → Cn n) :
      ∑ i : Fin n, ∑ j : Fin n, ⟪u i, b j⟫_ℂ * starRingEnd ℂ ⟪v i, b j⟫_ℂ =
        ∑ i : Fin n, ⟪u i, v i⟫_ℂ :=
    Finset.sum_congr rfl fun i _ ↦ by
      simp_rw [inner_conj_symm (b _) (v i)]
      exact b.sum_inner_mul_inner _ _
  rw [hsum (fun i ↦ μ (b i) x) (fun i ↦ μ (b i) y),
    hsum (fun i ↦ μ x (b i)) (fun i ↦ μ y (b i))]

private def diagEnd {n : ℕ} (ev : Fin n → ℂ) : Module.End ℂ (Cn n) :=
  (stdBasis n).toBasis.constr ℂ fun i ↦ ev i • stdBasis n i

private theorem diagEnd_stdBasis {n : ℕ} (ev : Fin n → ℂ) (i : Fin n) :
    diagEnd ev (stdBasis n i) = ev i • stdBasis n i := by
  change ((stdBasis n).toBasis.constr ℂ fun j ↦ ev j • stdBasis n j) ((stdBasis n).toBasis i) = _
  simp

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

private theorem hasCriticalType_of_diag_momentOp {n r : ℕ} {μ : AlgSpace n} (hμ : μ ≠ 0)
    {k : Fin r → ℤ} {d : Fin r → ℕ} (hr : 0 < r) (hmono : StrictMono k)
    (hd : ∀ i : Fin r, 0 < d i) (hsum : ∑ i : Fin r, d i = n)
    (hcop : (∀ i : Fin r, k i = 0) ∨ Finset.univ.gcd (fun i : Fin r ↦ (k i).natAbs) = 1)
    (intEv : Fin n → ℤ) (c scale : ℝ) (hscale : 0 < scale)
    (hinner : ∀ a b : Fin n,
      2 * ∑ i : Fin n, ∑ j : Fin n,
          starRingEnd ℂ ⟪μ (stdBasis n i) (stdBasis n j), stdBasis n a⟫_ℂ *
            ⟪μ (stdBasis n i) (stdBasis n j), stdBasis n b⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ (stdBasis n i) (stdBasis n a), μ (stdBasis n i) (stdBasis n b)⟫_ℂ -
        2 * ∑ i : Fin n, ⟪μ (stdBasis n a) (stdBasis n i), μ (stdBasis n b) (stdBasis n i)⟫_ℂ =
        if a = b then ((c + scale * (intEv a : ℝ) : ℝ) : ℂ) else 0)
    (hder : ∀ i j : Fin n,
      diagEnd (fun a ↦ (intEv a : ℂ)) (μ (stdBasis n i) (stdBasis n j)) =
        μ (diagEnd (fun a ↦ (intEv a : ℂ)) (stdBasis n i)) (stdBasis n j) +
          μ (stdBasis n i) (diagEnd (fun a ↦ (intEv a : ℂ)) (stdBasis n j)))
    (hcard : ∀ i : Fin r, (Finset.univ.filter fun m : Fin n ↦ intEv m = k i).card = d i) :
    HasCriticalType μ r k d := by
  let D₀ : Module.End ℂ (Cn n) := diagEnd (fun a ↦ (intEv a : ℂ))
  let D : Module.End ℂ (Cn n) := (scale : ℂ) • D₀
  have hD₀_der : D₀ ∈ derivationSubalgebra μ := by
    rw [mem_derivationSubalgebra_iff, isAlgDerivation_def]
    intro x y
    conv_lhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
    conv_rhs => rw [← (stdBasis n).sum_repr' x, ← (stdBasis n).sum_repr' y]
    simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply,
      ← Finset.sum_add_distrib, ← smul_add]
    exact Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
      Finset.sum_congr rfl fun i _ ↦ congrArg _ (hder i j)
  have hD_der : D ∈ derivationSubalgebra μ := Submodule.smul_mem _ (scale : ℂ) hD₀_der
  have hmom_basis (a : Fin n) :
      momentOp μ (stdBasis n a) = ((c + scale * (intEv a : ℝ) : ℝ) : ℂ) • stdBasis n a := by
    refine ext_inner_right ℂ fun y ↦ ?_
    rw [← (stdBasis n).sum_repr' y, inner_sum, inner_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    rw [inner_smul_right, inner_smul_right, inner_momentOp_orthonormalBasis (stdBasis n),
      hinner a b, inner_smul_left, starRingEnd_apply, Complex.star_def, Complex.conj_ofReal,
      orthonormal_iff_ite.mp (stdBasis n).orthonormal a b]
    split_ifs <;> simp
  have hmom : momentOp μ = (c : ℂ) • (1 : Module.End ℂ (Cn n)) + D :=
    (stdBasis n).toBasis.ext fun a ↦ by
      simp only [OrthonormalBasis.coe_toBasis, LinearMap.add_apply, LinearMap.smul_apply,
        one_apply_eq_self]
      rw [hmom_basis a, show D = (scale : ℂ) • D₀ from rfl, LinearMap.smul_apply,
        diagEnd_stdBasis, smul_smul, ← add_smul]
      congr 1; push_cast; ring
  have hc_eq : c = critScalar μ := (criticalPoint_decomposition_eq hμ hD_der hmom).2.1
  have hscale_ne : (scale : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hscale.ne'
  have hinv_D : ((scale⁻¹ : ℝ) : ℂ) • D = D₀ := by
    rw [show D = (scale : ℂ) • D₀ from rfl, smul_smul, Complex.ofReal_inv,
      inv_mul_cancel₀ hscale_ne, one_smul]
  rw [hasCriticalType_def]
  refine ⟨hμ, hr, hmono, hd, hsum, hcop, scale⁻¹, D, inv_pos.mpr hscale, hD_der, hc_eq ▸ hmom,
    fun i ↦ ?_⟩
  rw [hinv_D, finrank_eigenspace_diagEnd, ← hcard i]
  congr 1; ext m; simp

private theorem hasCriticalType_type_1_2 {μ : AlgSpace 3} (hμ : μ ≠ 0)
    (intEv : Fin 3 → ℤ) (c scale : ℝ) (hscale : 0 < scale)
    (hinner : ∀ a b : Fin 3,
      2 * ∑ i : Fin 3, ∑ j : Fin 3,
          starRingEnd ℂ ⟪μ (stdBasis 3 i) (stdBasis 3 j), stdBasis 3 a⟫_ℂ *
            ⟪μ (stdBasis 3 i) (stdBasis 3 j), stdBasis 3 b⟫_ℂ -
        2 * ∑ i : Fin 3, ⟪μ (stdBasis 3 i) (stdBasis 3 a), μ (stdBasis 3 i) (stdBasis 3 b)⟫_ℂ -
        2 * ∑ i : Fin 3, ⟪μ (stdBasis 3 a) (stdBasis 3 i), μ (stdBasis 3 b) (stdBasis 3 i)⟫_ℂ =
        if a = b then ((c + scale * (intEv a : ℝ) : ℝ) : ℂ) else 0)
    (hder : ∀ i j : Fin 3,
      diagEnd (fun a ↦ (intEv a : ℂ)) (μ (stdBasis 3 i) (stdBasis 3 j)) =
        μ (diagEnd (fun a ↦ (intEv a : ℂ)) (stdBasis 3 i)) (stdBasis 3 j) +
          μ (stdBasis 3 i) (diagEnd (fun a ↦ (intEv a : ℂ)) (stdBasis 3 j)))
    (hcard : ∀ i : Fin 2,
      (Finset.univ.filter fun m : Fin 3 ↦ intEv m = (![1, 2] : Fin 2 → ℤ) i).card =
        (![2, 1] : Fin 2 → ℕ) i) :
    HasCriticalType μ 2 ![1, 2] ![2, 1] :=
  hasCriticalType_of_diag_momentOp hμ (by decide)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
    (fun i ↦ by fin_cases i <;> decide) (by decide) (Or.inr (by decide))
    intEv c scale hscale hinner hder hcard

private theorem hasCriticalType_type_0_1 {μ : AlgSpace 3} (hμ : μ ≠ 0)
    (intEv : Fin 3 → ℤ) (c scale : ℝ) (hscale : 0 < scale)
    (hinner : ∀ a b : Fin 3,
      2 * ∑ i : Fin 3, ∑ j : Fin 3,
          starRingEnd ℂ ⟪μ (stdBasis 3 i) (stdBasis 3 j), stdBasis 3 a⟫_ℂ *
            ⟪μ (stdBasis 3 i) (stdBasis 3 j), stdBasis 3 b⟫_ℂ -
        2 * ∑ i : Fin 3, ⟪μ (stdBasis 3 i) (stdBasis 3 a), μ (stdBasis 3 i) (stdBasis 3 b)⟫_ℂ -
        2 * ∑ i : Fin 3, ⟪μ (stdBasis 3 a) (stdBasis 3 i), μ (stdBasis 3 b) (stdBasis 3 i)⟫_ℂ =
        if a = b then ((c + scale * (intEv a : ℝ) : ℝ) : ℂ) else 0)
    (hder : ∀ i j : Fin 3,
      diagEnd (fun a ↦ (intEv a : ℂ)) (μ (stdBasis 3 i) (stdBasis 3 j)) =
        μ (diagEnd (fun a ↦ (intEv a : ℂ)) (stdBasis 3 i)) (stdBasis 3 j) +
          μ (stdBasis 3 i) (diagEnd (fun a ↦ (intEv a : ℂ)) (stdBasis 3 j)))
    (hcard : ∀ i : Fin 2,
      (Finset.univ.filter fun m : Fin 3 ↦ intEv m = (![0, 1] : Fin 2 → ℤ) i).card =
        (![1, 2] : Fin 2 → ℕ) i) :
    HasCriticalType μ 2 ![0, 1] ![1, 2] :=
  hasCriticalType_of_diag_momentOp hμ (by decide)
    (fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all)
    (fun i ↦ by fin_cases i <;> decide) (by decide) (Or.inr (by decide))
    intEv c scale hscale hinner hder hcard

private theorem momentNormSq_of_type_1_2 {μ : AlgSpace 3}
    (h : HasCriticalType μ 2 ![1, 2] ![2, 1]) :
    momentNormSq 3 (Projectivization.mk ℂ μ h.ne_zero) = 12 := by
  have hm := momentNormSq_eq_of_hasCriticalType_ne_zero h
    (fun h0 ↦ by have := h0 0; norm_num at this)
  rw [hm]; simp [Fin.sum_univ_two]; norm_num

private theorem momentNormSq_of_type_0_1 {μ : AlgSpace 3}
    (h : HasCriticalType μ 2 ![0, 1] ![1, 2]) :
    momentNormSq 3 (Projectivization.mk ℂ μ h.ne_zero) = 4 := by
  have hm := momentNormSq_eq_of_hasCriticalType_ne_zero h
    (fun h0 ↦ by have := h0 1; norm_num at this)
  rw [hm]; simp [Fin.sum_univ_two]; norm_num

private theorem areIsomorphic_of_basis_map {μ ν : AlgSpace 3}
    (v : Fin 3 → Cn 3) (hli : LinearIndependent ℂ v)
    (h : ∀ (ψ : Cn 3 ≃ₗ[ℂ] Cn 3), (∀ k : Fin 3, ψ (stdBasis 3 k) = v k) →
      ∀ i j : Fin 3, ψ (μ (stdBasis 3 i) (stdBasis 3 j)) = ν (v i) (v j)) :
    AreIsomorphic μ ν := by
  have hspan : ⊤ ≤ Submodule.span ℂ (Set.range v) :=
    le_of_eq (Submodule.eq_top_of_finrank_eq <| by
      rw [finrank_span_eq_card hli, Fintype.card_fin, finrank_euclideanSpace_fin]).symm
  let b : Module.Basis (Fin 3) ℂ (Cn 3) := Module.Basis.mk hli hspan
  let ψ : Cn 3 ≃ₗ[ℂ] Cn 3 := (stdBasis 3).toBasis.equiv b (Equiv.refl _)
  have hψ (k : Fin 3) : ψ (stdBasis 3 k) = v k := by
    change ((stdBasis 3).toBasis.equiv b (Equiv.refl _)) ((stdBasis 3).toBasis k) = v k
    rw [Module.Basis.equiv_apply]; simp [b]
  refine ⟨ψ, fun x y ↦ ?_⟩
  conv_lhs => rw [← (stdBasis 3).sum_repr' x, ← (stdBasis 3).sum_repr' y]
  conv_rhs => rw [← (stdBasis 3).sum_repr' x, ← (stdBasis 3).sum_repr' y]
  simp only [AlgSpace.coe_apply, map_sum, LinearMap.sum_apply, map_smul, LinearMap.smul_apply]
  refine Finset.sum_congr rfl fun j _ ↦ congrArg _ <|
    Finset.sum_congr rfl fun i _ ↦ congrArg _ ?_
  rw [hψ i, hψ j]
  exact h ψ hψ i j

private theorem isSymLeibnizAlg_of_areIsomorphic {n : ℕ} {μ ν : AlgSpace n}
    (hiso : AreIsomorphic μ ν) (h : IsSymLeibnizAlg μ) : IsSymLeibnizAlg ν := by
  obtain ⟨g, rfl⟩ := areIsomorphic_iff_exists_gl_smul.mp hiso
  exact (isSymLeibnizAlg_gl_smul_iff g μ).mpr h

end SharedHelpers

/-! ### 2. Direct Critical Types and Values in the Standard Basis -/

section DirectTableRows

private theorem strictMono_3_5_6 : StrictMono (![3, 5, 6] : Fin 3 → ℤ) :=
  fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp_all

private theorem complex_mul_conj_eq_norm_sq (z : ℂ) :
    z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 := by
  rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl

/-- The 3D Heisenberg Lie algebra $\mathrm{L}_1$ has critical type $(1 < 2; 2, 1)$. -/
theorem hasCriticalType_algL1 : HasCriticalType algL1 2 ![1, 2] ![2, 1] :=
  hasCriticalType_type_1_2 algL1_ne_zero ![1, 1, 2] (-12) 8 (by norm_num)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, stdBasis_ofLp] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis] <;> module)
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{L}_1]) = 12$. -/
theorem momentNormSq_algL1 :
    momentNormSq 3 (Projectivization.mk ℂ algL1 algL1_ne_zero) = 12 :=
  momentNormSq_of_type_1_2 hasCriticalType_algL1

/-- The 3D Lie algebra $\mathrm{L}_2$ has critical type $(0 < 1; 1, 2)$. -/
theorem hasCriticalType_algL2 : HasCriticalType algL2 2 ![0, 1] ![1, 2] :=
  hasCriticalType_type_0_1 algL2_ne_zero ![0, 1, 1] (-4) 4 (by norm_num)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, stdBasis_ofLp] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis])
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{L}_2]) = 4$. -/
theorem momentNormSq_algL2 :
    momentNormSq 3 (Projectivization.mk ℂ algL2 algL2_ne_zero) = 4 :=
  momentNormSq_of_type_0_1 hasCriticalType_algL2

/-- The 3D Lie algebra $\mathrm{L}_3(\alpha)$ has critical type $(0 < 1; 1, 2)$ for every
$\alpha \in \mathbb{C}$. -/
theorem hasCriticalType_algL3 (α : ℂ) : HasCriticalType (algL3 α) 2 ![0, 1] ![1, 2] :=
  hasCriticalType_type_0_1 (algL3_ne_zero α) ![1, 1, 0]
    (-(4 * (1 + ‖α‖ ^ 2))) (4 * (1 + ‖α‖ ^ 2)) (by positivity)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_three, stdBasis_ofLp, inner_smul_left, inner_smul_right,
          norm_smul, (stdBasis 3).orthonormal.1, complex_mul_conj_eq_norm_sq] <;> ring)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis])
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{L}_3(\alpha)]) = 4$ for every $\alpha \in \mathbb{C}$. -/
theorem momentNormSq_algL3 (α : ℂ) :
    momentNormSq 3 (Projectivization.mk ℂ (algL3 α) (algL3_ne_zero α)) = 4 :=
  momentNormSq_of_type_0_1 (hasCriticalType_algL3 α)

/-- The 3D non-Lie symmetric Leibniz algebra $\mathrm{S}_1$ has critical type
$(3 < 5 < 6; 1, 1, 1)$. -/
theorem hasCriticalType_algS1 : HasCriticalType algS1 3 ![3, 5, 6] ![1, 1, 1] :=
  hasCriticalType_of_diag_momentOp algS1_ne_zero (by decide) strictMono_3_5_6
    (fun i ↦ by fin_cases i <;> decide) (by decide) (Or.inr (by decide))
    ![6, 5, 3] (-10) 2 (by norm_num)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, stdBasis_ofLp] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis]; module)
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{S}_1]) = 20$. -/
theorem momentNormSq_algS1 :
    momentNormSq 3 (Projectivization.mk ℂ algS1 algS1_ne_zero) = 20 := by
  have hm := momentNormSq_eq_of_hasCriticalType_ne_zero hasCriticalType_algS1
    (fun h0 ↦ by have := h0 0; norm_num at this)
  rw [hm]; simp [Fin.sum_univ_three]; norm_num

/-- The 3D non-Lie symmetric Leibniz algebra $\mathrm{S}_2$ has critical type $(1 < 2; 2, 1)$. -/
theorem hasCriticalType_algS2 : HasCriticalType algS2 2 ![1, 2] ![2, 1] :=
  hasCriticalType_type_1_2 algS2_ne_zero ![2, 1, 1] (-12) 8 (by norm_num)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, stdBasis_ofLp] <;> norm_num)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis] <;> module)
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{S}_2]) = 12$. -/
theorem momentNormSq_algS2 :
    momentNormSq 3 (Projectivization.mk ℂ algS2 algS2_ne_zero) = 12 :=
  momentNormSq_of_type_1_2 hasCriticalType_algS2

end DirectTableRows

/-! ### 3. Orbit Critical Representatives for $\mathrm{L}_5$ and $\mathrm{S}_3(\beta)$ -/

section OrbitCriticalReps

/-- The 3D simple Lie algebra $\mathrm{L}_5$ is isomorphic to the complexified cross-product
realization `sl2CrossAlg` of $\mathfrak{sl}_2(\mathbb{C})$. -/
theorem areIsomorphic_algL5_sl2CrossAlg : AreIsomorphic algL5 sl2CrossAlg := by
  let v : Fin 3 → Cn 3 :=
    ![stdBasis 3 0 - Complex.I • stdBasis 3 1,
      -(stdBasis 3 0 + Complex.I • stdBasis 3 1),
      (-2 * Complex.I) • stdBasis 3 2]
  have hv0 : v 0 = stdBasis 3 0 - Complex.I • stdBasis 3 1 := rfl
  have hv1 : v 1 = -(stdBasis 3 0 + Complex.I • stdBasis 3 1) := rfl
  have hv2 : v 2 = (-2 * Complex.I) • stdBasis 3 2 := rfl
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc0 : g 0 - g 1 = 0 := by
      have h := congrArg (fun x : Cn 3 ↦ x.ofLp 0) hg
      simp [Fin.sum_univ_three, hv0, hv1, hv2, stdBasis_ofLp] at h
      linear_combination h
    have hc1 : -Complex.I * g 0 - Complex.I * g 1 = 0 := by
      have h := congrArg (fun x : Cn 3 ↦ x.ofLp 1) hg
      simp [Fin.sum_univ_three, hv0, hv1, hv2, stdBasis_ofLp] at h
      linear_combination h
    have hg2 : g 2 = 0 := by
      have h := congrArg (fun x : Cn 3 ↦ x.ofLp 2) hg
      simpa [Fin.sum_univ_three, hv0, hv1, hv2, stdBasis_ofLp] using h
    have hI : (Complex.I : ℂ) ≠ 0 := Complex.I_ne_zero
    have hg01 : g 0 = g 1 := by linear_combination hc0
    have hg1 : g 1 = 0 := by
      have h1 : Complex.I * (2 * g 1) = 0 := by linear_combination -hc1 - Complex.I * hc0
      have h2 := (mul_eq_zero.mp h1).resolve_left hI
      linear_combination h2 / 2
    have hg0 : g 0 = 0 := hg01.trans hg1
    intro i; fin_cases i <;> assumption
  refine areIsomorphic_of_basis_map v hli fun ψ hψ i j ↦ ?_
  fin_cases i <;> fin_cases j <;>
    (ext k; fin_cases k <;>
      simp [algL5_apply, sl2CrossAlg_apply_ofLp, stdBasis_ofLp, hψ, hv0, hv1, hv2])
  all_goals norm_num [Complex.ext_iff]

private theorem sl2CrossAlg_ne_zero : sl2CrossAlg ≠ 0 := by
  intro h0
  have h := congrArg (fun ν : AlgSpace 3 ↦ (ν (stdBasis 3 0) (stdBasis 3 1)).ofLp 2) h0
  simp [sl2CrossAlg_stdBasis.1, stdBasis_ofLp] at h

/-- The complexified cross-product realization `sl2CrossAlg` of $\mathfrak{sl}_2(\mathbb{C})$
has critical type $(0; 3)$. -/
theorem hasCriticalType_sl2CrossAlg : HasCriticalType sl2CrossAlg 1 ![0] ![3] :=
  hasCriticalType_of_diag_momentOp sl2CrossAlg_ne_zero (by decide)
    (fun a b hab ↦ by fin_cases a; fin_cases b; exact absurd hab (lt_irrefl _))
    (fun i ↦ by fin_cases i; decide) (by decide)
    (Or.inl fun i ↦ by fin_cases i; rfl)
    ![0, 0, 0] (-4) 1 (by norm_num)
    (fun a b ↦ by
      have h01 : sl2CrossAlg (stdBasis 3 0) (stdBasis 3 1) = stdBasis 3 2 :=
        sl2CrossAlg_stdBasis.1
      have h12 : sl2CrossAlg (stdBasis 3 1) (stdBasis 3 2) = stdBasis 3 0 :=
        sl2CrossAlg_stdBasis.2.1
      have h20 : sl2CrossAlg (stdBasis 3 2) (stdBasis 3 0) = stdBasis 3 1 :=
        sl2CrossAlg_stdBasis.2.2
      have h10 : sl2CrossAlg (stdBasis 3 1) (stdBasis 3 0) = -stdBasis 3 2 := by
        rw [isLieAlg_sl2CrossAlg.skew, h01]
      have h21 : sl2CrossAlg (stdBasis 3 2) (stdBasis 3 1) = -stdBasis 3 0 := by
        rw [isLieAlg_sl2CrossAlg.skew, h12]
      have h02 : sl2CrossAlg (stdBasis 3 0) (stdBasis 3 2) = -stdBasis 3 1 := by
        rw [isLieAlg_sl2CrossAlg.skew, h20]
      have hself (k : Fin 3) : sl2CrossAlg (stdBasis 3 k) (stdBasis 3 k) = 0 :=
        isLieAlg_sl2CrossAlg.mul_self _
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_three, h01, h12, h20, h10, h21, h02, hself] <;>
        norm_num)
    (fun i j ↦ by
      have hD0 (x : Cn 3) : diagEnd (fun a : Fin 3 ↦ ((![0, 0, 0] : Fin 3 → ℤ) a : ℂ)) x = 0 := by
        rw [← (stdBasis 3).sum_repr' x, map_sum]
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [map_smul, diagEnd_stdBasis]; fin_cases k <;> simp
      simp [hD0])
    (fun i ↦ by fin_cases i; decide)

/-- The $\mathrm{GL}(3, \mathbb{C})$-orbit of $\mathrm{L}_5 \cong \mathfrak{sl}_2(\mathbb{C})$
contains a critical point of type $(0; 3)$ with critical value $4/3$. -/
theorem exists_criticalPoint_in_orbit_algL5 :
    ∃ (μ : AlgSpace 3) (hμ : μ ≠ 0),
      AreIsomorphic algL5 μ ∧
      HasCriticalType μ 1 ![0] ![3] ∧
      momentNormSq 3 (Projectivization.mk ℂ μ hμ) = 4 / 3 := by
  refine ⟨sl2CrossAlg, sl2CrossAlg_ne_zero, areIsomorphic_algL5_sl2CrossAlg,
    hasCriticalType_sl2CrossAlg, ?_⟩
  simpa using momentNormSq_eq_of_hasCriticalType_zero hasCriticalType_sl2CrossAlg
    (fun i ↦ by fin_cases i; rfl)

private def offDiagSymAlg (a b : ℂ) : AlgSpace 3 where
  toBilin :=
    LinearMap.mk₂ ℂ
      (fun x y ↦ (a * (x.ofLp 1 * y.ofLp 2) + b * (x.ofLp 2 * y.ofLp 1)) • stdBasis 3 0)
      (fun _ _ _ ↦ by simp only [PiLp.add_apply, ← add_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [PiLp.add_apply, ← add_smul]; congr 1; ring)
      (fun _ _ _ ↦ by simp only [PiLp.smul_apply, smul_eq_mul, smul_smul]; congr 1; ring)

private theorem offDiagSymAlg_apply (a b : ℂ) (x y : Cn 3) :
    offDiagSymAlg a b x y =
      (a * (x.ofLp 1 * y.ofLp 2) + b * (x.ofLp 2 * y.ofLp 1)) • stdBasis 3 0 := rfl

/-- For every $\beta \neq 1/4$, the $\mathrm{GL}(3, \mathbb{C})$-orbit of $\mathrm{S}_3(\beta)$
contains a critical point of type $(1 < 2; 2, 1)$ with critical value $12$. -/
theorem exists_criticalPoint_in_orbit_algS3 {β : ℂ} (hβ : β ≠ 1 / 4) :
    ∃ (μ : AlgSpace 3) (hμ : μ ≠ 0),
      AreIsomorphic (algS3 β) μ ∧
      HasCriticalType μ 2 ![1, 2] ![2, 1] ∧
      momentNormSq 3 (Projectivization.mk ℂ μ hμ) = 12 := by
  obtain ⟨s, hs⟩ := IsAlgClosed.exists_pow_nat_eq (1 - 4 * β) (by norm_num : 0 < 2)
  have hs_ne : s ≠ 0 := by
    intro hs0; rw [hs0] at hs; apply hβ
    linear_combination hs / 4
  let t₁ : ℂ := (-1 + s) / 2
  let t₂ : ℂ := (-1 - s) / 2
  let a : ℂ := 2 * β + t₁
  let b : ℂ := 2 * β + t₂
  have hab_ne : a ≠ 0 ∨ b ≠ 0 := by
    by_contra h0; push Not at h0
    apply hs_ne
    have hdiff : a - b = s := by dsimp [a, b, t₁, t₂]; ring
    rw [h0.1, h0.2, sub_self] at hdiff
    exact hdiff.symm
  let μ := offDiagSymAlg a b
  have hμ_ne : μ ≠ 0 := by
    intro h0
    rcases hab_ne with ha | hb
    · have h := congrArg (fun ν : AlgSpace 3 ↦ (ν (stdBasis 3 1) (stdBasis 3 2)).ofLp 0) h0
      simp [μ, offDiagSymAlg_apply, stdBasis_ofLp, ha] at h
    · have h := congrArg (fun ν : AlgSpace 3 ↦ (ν (stdBasis 3 2) (stdBasis 3 1)).ofLp 0) h0
      simp [μ, offDiagSymAlg_apply, stdBasis_ofLp, hb] at h
  let v : Fin 3 → Cn 3 :=
    ![stdBasis 3 0, stdBasis 3 1 + t₁ • stdBasis 3 2, stdBasis 3 1 + t₂ • stdBasis 3 2]
  have hv0 : v 0 = stdBasis 3 0 := rfl
  have hv1 : v 1 = stdBasis 3 1 + t₁ • stdBasis 3 2 := rfl
  have hv2 : v 2 = stdBasis 3 1 + t₂ • stdBasis 3 2 := rfl
  have hli : LinearIndependent ℂ v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg
    have hc0 : g 0 = 0 := by
      have h := congrArg (fun x : Cn 3 ↦ x.ofLp 0) hg
      simpa [Fin.sum_univ_three, hv0, hv1, hv2, stdBasis_ofLp] using h
    have hc1 : g 1 + g 2 = 0 := by
      have h := congrArg (fun x : Cn 3 ↦ x.ofLp 1) hg
      simpa [Fin.sum_univ_three, hv0, hv1, hv2, stdBasis_ofLp] using h
    have hc2 : g 1 * t₁ + g 2 * t₂ = 0 := by
      have h := congrArg (fun x : Cn 3 ↦ x.ofLp 2) hg
      simpa [Fin.sum_univ_three, hv0, hv1, hv2, stdBasis_ofLp] using h
    have htdiff : t₁ - t₂ = s := by dsimp [t₁, t₂]; ring
    have hg1 : g 1 = 0 := by
      have h1 : (t₁ - t₂) * g 1 = 0 := by linear_combination hc2 - t₂ * hc1
      rw [htdiff] at h1
      exact (mul_eq_zero.mp h1).resolve_left hs_ne
    have hg2 : g 2 = 0 := by linear_combination hc1 - hg1
    intro i; fin_cases i <;> assumption
  have hiso_rev : AreIsomorphic μ (algS3 β) := by
    refine areIsomorphic_of_basis_map v hli fun ψ hψ i j ↦ ?_
    have hsq1 : β + (t₁ + t₁ * t₁) = 0 := by dsimp [t₁]; linear_combination hs / 4
    have hsq2 : β + (t₂ + t₂ * t₂) = 0 := by dsimp [t₂]; linear_combination hs / 4
    have hprod : t₁ * t₂ = β := by dsimp [t₁, t₂]; linear_combination -hs / 4
    have h12 : β + (t₁ + t₁ * t₂) = a := by dsimp [a]; rw [hprod]; ring
    have h21 : β + (t₂ + t₂ * t₁) = b := by dsimp [b]; rw [mul_comm, hprod]; ring
    fin_cases i <;> fin_cases j <;>
      simp [μ, offDiagSymAlg_apply, hv0, hv1, hv2, stdBasis_ofLp, hψ] <;>
      simp only [smul_smul, ← add_smul, hsq1, hsq2, h12, h21, zero_smul]
  have hiso : AreIsomorphic (algS3 β) μ := by
    obtain ⟨φ, hφ⟩ := hiso_rev
    refine ⟨φ.symm, fun x y ↦ φ.injective ?_⟩
    rw [LinearEquiv.apply_symm_apply, hφ, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
  let r : ℝ := ‖a‖ ^ 2 + ‖b‖ ^ 2
  have hr_pos : 0 < r := by
    rcases hab_ne with ha | hb
    · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr ha)) (sq_nonneg _)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr hb))
  have htype : HasCriticalType μ 2 ![1, 2] ![2, 1] :=
    hasCriticalType_type_1_2 hμ_ne ![2, 1, 1] (-6 * r) (4 * r) (by positivity)
      (fun p q ↦ by
        fin_cases p <;> fin_cases q <;>
          simp [μ, offDiagSymAlg_apply, Fin.sum_univ_three, stdBasis_ofLp,
            inner_smul_left, inner_smul_right, norm_smul, (stdBasis 3).orthonormal.1,
            complex_mul_conj_eq_norm_sq, r] <;> ring)
      (fun i j ↦ by
        fin_cases i <;> fin_cases j <;>
          simp [μ, offDiagSymAlg_apply, stdBasis_ofLp, diagEnd_stdBasis] <;> module)
      (fun i ↦ by fin_cases i <;> decide)
  exact ⟨μ, hμ_ne, hiso, htype, momentNormSq_of_type_1_2 htype⟩

end OrbitCriticalReps

/-! ### 4. Non-Existence of Critical Points for $\mathrm{L}_4$, $\mathrm{S}_6$, and
$\mathrm{S}_3(1/4)$ -/

section NonExistenceOrbits

private theorem exists_zeroEigenspace_generator_of_dim2_abelian_nilradical
    {μ₀ μ : AlgSpace 3} (hμ : μ ≠ 0) (hsym₀ : IsSymLeibnizAlg μ₀)
    (hiso : AreIsomorphic μ₀ μ) (hcrit : IsCriticalPoint (Projectivization.mk ℂ μ hμ))
    (hideal : ∀ x y : Cn 3, (μ₀ x y).ofLp 2 = 0)
    (habel : ∀ x y : Cn 3, x.ofLp 2 = 0 → y.ofLp 2 = 0 → μ₀ x y = 0)
    (hfix : ∃ x y : Cn 3, y ≠ 0 ∧ μ₀ x y = y) :
    ∃ (φ : Cn 3 ≃ₗ[ℂ] Cn 3) (Z : Cn 3),
      (∀ x y : Cn 3, φ (μ₀ x y) = μ (φ x) (φ y)) ∧
      (φ.symm Z).ofLp 2 ≠ 0 ∧
      μ Z Z = 0 ∧
      leftMulOp μ Z * LinearMap.adjoint (leftMulOp μ Z) =
        LinearMap.adjoint (leftMulOp μ Z) * leftMulOp μ Z := by
  obtain ⟨φ, hφ⟩ := hiso
  have hsym : IsSymLeibnizAlg μ := isSymLeibnizAlg_of_areIsomorphic ⟨φ, hφ⟩ hsym₀
  let D : Module.End ℂ (Cn 3) := momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 3))
  have hD_der : D ∈ derivationSubalgebra μ :=
    (isCriticalPoint_mk_iff_sub_mem_derivation hμ).mp hcrit
  have hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 3)) + D := by
    dsimp [D]; abel
  let _instRing := BracketAlg.toLeftLeibnizRing hsym.isLeibnizAlg
  let _instAlg := BracketAlg.toLeftLeibnizAlgebra hsym.isLeibnizAlg
  let I₀ : Submodule ℂ (Cn 3) := Submodule.span ℂ {stdBasis 3 0, stdBasis 3 1}
  have hmemI₀ (v : Cn 3) : v ∈ I₀ ↔ v.ofLp 2 = 0 := by
    constructor
    · intro hv
      induction hv using Submodule.span_induction with
      | mem _ h =>
        rcases h with rfl | rfl <;> simp [stdBasis_ofLp]
      | zero => simp
      | add _ _ _ _ ha hb => simp [ha, hb]
      | smul _ _ _ ha => simp [ha]
    · intro hv2
      have hdecomp : v = v.ofLp 0 • stdBasis 3 0 + v.ofLp 1 • stdBasis 3 1 := by
        ext i; fin_cases i <;> simp [stdBasis_ofLp, hv2]
      rw [hdecomp]
      exact Submodule.add_mem _
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
        (Submodule.smul_mem _ _ (Submodule.subset_span (by simp)))
  have hfinI₀ : Module.finrank ℂ I₀ = 2 := by
    have hli : LinearIndependent ℂ (fun i : Fin 2 ↦ stdBasis 3 ⟨i.1, by omega⟩) :=
      (stdBasis 3).toBasis.linearIndependent.comp (fun i : Fin 2 ↦ ⟨i.1, by omega⟩)
        (fun a b h ↦ Fin.ext (by simpa using congrArg Fin.val h))
    have hrange : Set.range (fun i : Fin 2 ↦ stdBasis 3 ⟨i.1, by omega⟩) =
        {stdBasis 3 0, stdBasis 3 1} := by
      ext x; constructor
      · rintro ⟨i, rfl⟩; fin_cases i <;> simp
      · rintro (rfl | rfl)
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
    rw [show I₀ = Submodule.span ℂ (Set.range fun i : Fin 2 ↦ stdBasis 3 ⟨i.1, by omega⟩) by
      rw [hrange], finrank_span_eq_card hli, Fintype.card_fin]
  let I : Submodule ℂ (Cn 3) := I₀.map φ.toLinearMap
  have hfinI : Module.finrank ℂ I = 2 := by
    rw [LinearEquiv.finrank_map_eq, hfinI₀]
  have hmemI (v : Cn 3) : v ∈ I ↔ (φ.symm v).ofLp 2 = 0 := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨u, hu, rfl⟩; simpa using (hmemI₀ u).mp hu
    · intro h; exact ⟨φ.symm v, (hmemI₀ _).mpr h, φ.apply_symm_apply v⟩
  let eB : BracketAlg μ ≃ₗ[ℂ] Cn 3 := BracketAlg.linearEquiv
  let Ib : Submodule ℂ (BracketAlg μ) := I.map eB.symm.toLinearMap
  have hmemIb (v : BracketAlg μ) : v ∈ Ib ↔ v.val ∈ I := by
    rw [Submodule.mem_map]
    constructor
    · rintro ⟨w, hw, hweq⟩
      have hval : w = v.val :=
        congrArg BracketAlg.val ((BracketAlg.linearEquiv_symm_apply (μ := μ) w).symm.trans hweq)
      exact hval ▸ hw
    · intro hv; exact ⟨v.val, hv, BracketAlg.linearEquiv_symm_apply v.val⟩
  have hIb_id : IsLeibnizIdeal ℂ Ib := fun x y _ ↦ by
    have hmul (a b : Cn 3) : μ a b ∈ I := by
      rw [hmemI, ← φ.apply_symm_apply a, ← φ.apply_symm_apply b, ← hφ,
        LinearEquiv.symm_apply_apply]
      exact hideal _ _
    exact ⟨(hmemIb _).mpr (hmul x.val y.val), (hmemIb _).mpr (hmul y.val x.val)⟩
  have hIb_nil : IsNilpotentIdeal ℂ Ib := by
    refine ⟨2, by norm_num, eq_bot_iff.mpr ?_⟩
    rw [idealLeftPowerSeries_succ_succ, idealLeftPowerSeries_one, leibnizProduct_le_iff]
    intro x hx y hy
    rw [Submodule.mem_bot]
    apply BracketAlg.ext
    change μ x.val y.val = 0
    rw [← φ.apply_symm_apply x.val, ← φ.apply_symm_apply y.val, ← hφ]
    rw [habel _ _ ((hmemI _).mp ((hmemIb _).mp hx)) ((hmemI _).mp ((hmemIb _).mp hy)), map_zero]
  have hIb_le : Ib ≤ leibnizNilradical ℂ (BracketAlg μ) := le_leibnizNilradical hIb_id hIb_nil
  have hnil_ne_top : leibnizNilradical ℂ (BracketAlg μ) ≠ ⊤ := by
    intro htop
    obtain ⟨x₀, y₀, hy₀, hxy₀⟩ := hfix
    have hnil_top : IsNilpotentIdeal ℂ (⊤ : Submodule ℂ (BracketAlg μ)) :=
      htop ▸ isNilpotentIdeal_leibnizNilradical ℂ (BracketAlg μ)
    obtain ⟨p, hp1, hp_bot⟩ := hnil_top
    rw [idealLeftPowerSeries_top_eq hsym.isLeibnizAlg] at hp_bot
    have hmem_lps :
        ∀ k : ℕ, 1 ≤ k → (⟨φ y₀⟩ : BracketAlg μ) ∈ leftPowerSeries ℂ (BracketAlg μ) k := by
      intro k
      induction k with
      | zero => intro h0; omega
      | succ k ih =>
        rcases k with _ | k
        · intro _; rw [leftPowerSeries_one]; exact Submodule.mem_top
        · intro _
          rw [leftPowerSeries_succ_succ]
          have hbr : ⁅(⟨φ x₀⟩ : BracketAlg μ), (⟨φ y₀⟩ : BracketAlg μ)⁆ = ⟨φ y₀⟩ := by
            apply BracketAlg.ext; change μ (φ x₀) (φ y₀) = φ y₀; rw [← hφ, hxy₀]
          rw [← hbr]
          exact lie_mem_leibnizProduct Submodule.mem_top (ih (by omega))
    have h0 := (Submodule.mem_bot ℂ).mp (hp_bot ▸ hmem_lps p hp1)
    exact hy₀ (φ.injective (by simpa using congrArg BracketAlg.val h0))
  have hfin_Ib : Module.finrank ℂ Ib = 2 := by
    rw [LinearEquiv.finrank_map_eq, hfinI]
  have hfin_B : Module.finrank ℂ (BracketAlg μ) = 3 := by
    rw [eB.finrank_eq, finrank_euclideanSpace_fin]
  have hnil_lt : Module.finrank ℂ (leibnizNilradical ℂ (BracketAlg μ)) < 3 := by
    by_contra hge
    have hle : Module.finrank ℂ (leibnizNilradical ℂ (BracketAlg μ)) ≤ 3 :=
      (Submodule.finrank_le (leibnizNilradical ℂ (BracketAlg μ))).trans_eq hfin_B
    exact hnil_ne_top (Submodule.eq_top_of_finrank_eq (by omega))
  have hIb_eq : Ib = leibnizNilradical ℂ (BracketAlg μ) :=
    Submodule.eq_of_le_of_finrank_eq hIb_le <| by
      have hge := Submodule.finrank_mono hIb_le; omega
  have hpos_eq : posEigenspace D = I := by
    have hmap := posEigenspace_eq_leibnizNilradical hμ hsym hD_der hmom
    dsimp only at hmap
    rw [← hIb_eq] at hmap
    ext v
    have h1 := SetLike.ext_iff.mp hmap (eB.symm v)
    simp only [Submodule.mem_map, eB] at h1
    constructor
    · intro hv
      obtain ⟨w, hw, hweq⟩ := h1.mp ⟨v, hv, rfl⟩
      exact (eB.symm.injective hweq) ▸ hw
    · intro hv
      obtain ⟨w, hw, hweq⟩ := h1.mpr ⟨v, hv, rfl⟩
      exact (eB.symm.injective hweq) ▸ hw
  have hneg : negEigenspace D = ⊥ :=
    negEigenspace_eq_bot_of_rightMulOp_mem_derivation hμ hsym.isLeibnizAlg hD_der hmom
      (fun X _ ↦ rightMulOp_mem_derivationSubalgebra hsym X)
  have hdecomp := negEigenspace_sup_zeroEigenspace_sup_posEigenspace_eq_top
    (criticalPoint_decomposition_eq hμ hD_der hmom).1
  have hsup0p : zeroEigenspace D ⊔ posEigenspace D = ⊤ := by simpa [hneg] using hdecomp.1
  have hdisj0p : Disjoint (zeroEigenspace D) (posEigenspace D) := by
    rw [Submodule.disjoint_def]
    intro x hx0 hxp
    exact inner_self_eq_zero (𝕜 := ℂ).mp (hdecomp.2.2.2 x hx0 x hxp)
  have hfin0 : Module.finrank ℂ (zeroEigenspace D) = 1 := by
    have hadd := Submodule.finrank_sup_add_finrank_inf_eq (zeroEigenspace D) (posEigenspace D)
    rw [hsup0p, hdisj0p.eq_bot, finrank_top, finrank_bot, add_zero, finrank_euclideanSpace_fin,
      hpos_eq, hfinI] at hadd
    omega
  have h0_ne : zeroEigenspace D ≠ ⊥ := fun hb ↦ by rw [hb, finrank_bot] at hfin0; omega
  obtain ⟨Z, hZ0, hZ_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot h0_ne
  have hZ_not_I : Z ∉ I := fun hZI ↦ hZ_ne <|
    Submodule.disjoint_def.mp hdisj0p Z hZ0 (hpos_eq.symm ▸ hZI)
  have hZ_coord : (φ.symm Z).ofLp 2 ≠ 0 := fun h0 ↦ hZ_not_I ((hmemI Z).mpr h0)
  obtain ⟨_, _, _, hlie0, _, _, _, _, _, _⟩ := zeroEigenspace_isReductive_lie hμ hsym hD_der hmom
  have hZ_span : zeroEigenspace D = Submodule.span ℂ {Z} :=
    (Submodule.eq_of_le_of_finrank_eq
      (Submodule.span_le.mpr (Set.singleton_subset_iff.mpr hZ0))
      (by rw [finrank_span_singleton hZ_ne, hfin0])).symm
  have hZ_cent : ∀ A ∈ zeroEigenspace D, μ A Z = 0 ∧ μ Z A = 0 := by
    intro A hA
    rw [hZ_span, Submodule.mem_span_singleton] at hA
    rcases hA with ⟨a, rfl⟩
    simp [hlie0 Z hZ0]
  exact ⟨φ, Z, hφ, hZ_coord, hlie0 Z hZ0,
    leftMulOp_isNormal_of_mem_center_zeroEigenspace hμ hsym hD_der hmom hZ0 hZ_cent⟩

/-- The $\mathrm{GL}(3, \mathbb{C})$-orbit of $\mathrm{L}_4$ contains no critical point of
$F_3 : S_3 \to \mathbb{R}$. -/
theorem no_criticalPoint_in_orbit_algL4 :
    ∀ (μ : AlgSpace 3) (hμ : μ ≠ 0),
      AreIsomorphic algL4 μ → ¬ IsCriticalPoint (Projectivization.mk ℂ μ hμ) := by
  intro μ hμ hiso hcrit
  obtain ⟨φ, Z, hφ, hZ2, _, hnorm⟩ :=
    exists_zeroEigenspace_generator_of_dim2_abelian_nilradical hμ isLieAlg_algL4.isSymLeibnizAlg
      hiso hcrit
      (fun x y ↦ by simp [stdBasis_ofLp])
      (fun x y hx hy ↦ by simp [hx, hy])
      ⟨stdBasis 3 2, stdBasis 3 1, (stdBasis 3).orthonormal.ne_zero 1, by simp [stdBasis_ofLp]⟩
  let w : Cn 3 := φ.symm Z
  let c : ℂ := w.ofLp 2
  have hc : c ≠ 0 := hZ2
  let L : Module.End ℂ (Cn 3) := leftMulOp μ Z
  let T : Module.End ℂ (Cn 3) := L - c • (1 : Module.End ℂ (Cn 3))
  have hT_norm : T * LinearMap.adjoint T = LinearMap.adjoint T * T := by
    have hTadj : LinearMap.adjoint T =
        LinearMap.adjoint L - starRingEnd ℂ c • (1 : Module.End ℂ (Cn 3)) := by
      simp [T, map_sub, map_smulₛₗ]
    rw [hTadj]
    simp only [T, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul, smul_sub,
      smul_smul]
    rw [hnorm, mul_comm c (starRingEnd ℂ c)]
    abel
  let v : Cn 3 := φ (stdBasis 3 0)
  have hTv : T v = c • φ (stdBasis 3 1) := by
    have hw0 : algL4 w (stdBasis 3 0) = c • stdBasis 3 0 + c • stdBasis 3 1 := by
      simp [c, stdBasis_ofLp]
    change μ Z (φ (stdBasis 3 0)) - c • φ (stdBasis 3 0) = c • φ (stdBasis 3 1)
    rw [← φ.apply_symm_apply Z, ← hφ, show φ.symm Z = w from rfl, hw0, map_add, map_smul,
      map_smul, add_sub_cancel_left]
  have hTTv : T (T v) = 0 := by
    have hw1 : algL4 w (stdBasis 3 1) = c • stdBasis 3 1 := by
      simp [c, stdBasis_ofLp]
    rw [hTv, map_smul]
    change c • (μ Z (φ (stdBasis 3 1)) - c • φ (stdBasis 3 1)) = 0
    rw [← φ.apply_symm_apply Z, ← hφ, show φ.symm Z = w from rfl, hw1, map_smul, sub_self,
      smul_zero]
  have hTadjTv : LinearMap.adjoint T (T v) = 0 := norm_eq_zero.mp <| sq_eq_zero_iff.mp <| by
    rw [← inner_self_eq_norm_sq (𝕜 := ℂ), LinearMap.adjoint_inner_left, ← mul_apply_eq_comp,
      hT_norm, mul_apply_eq_comp, hTTv, map_zero, inner_zero_right, map_zero]
  have hTv0 : T v = 0 := inner_self_eq_zero (𝕜 := ℂ).mp <| by
    rw [← LinearMap.adjoint_inner_right, hTadjTv, inner_zero_right]
  rw [hTv] at hTv0
  exact (stdBasis 3).orthonormal.ne_zero 1
    (φ.injective (by simpa [hc] using hTv0))

/-- The $\mathrm{GL}(3, \mathbb{C})$-orbit of $\mathrm{S}_6$ contains no critical point of
$F_3 : S_3 \to \mathbb{R}$. -/
theorem no_criticalPoint_in_orbit_algS6 :
    ∀ (μ : AlgSpace 3) (hμ : μ ≠ 0),
      AreIsomorphic algS6 μ → ¬ IsCriticalPoint (Projectivization.mk ℂ μ hμ) := by
  intro μ hμ hiso hcrit
  obtain ⟨φ, Z, hφ, hZ2, hZZ, _⟩ :=
    exists_zeroEigenspace_generator_of_dim2_abelian_nilradical hμ isSymLeibnizAlg_algS6
      hiso hcrit
      (fun x y ↦ by simp [stdBasis_ofLp])
      (fun x y hx hy ↦ by simp [hx, hy])
      ⟨-stdBasis 3 2, stdBasis 3 1, (stdBasis 3).orthonormal.ne_zero 1, by simp [stdBasis_ofLp]⟩
  have h0 : algS6 (φ.symm Z) (φ.symm Z) = 0 := φ.injective <| by
    rw [hφ, φ.apply_symm_apply, hZZ, map_zero]
  have hc0 : (φ.symm Z).ofLp 2 * (φ.symm Z).ofLp 2 = 0 := by
    simpa [stdBasis_ofLp] using congrArg (fun x : Cn 3 ↦ x.ofLp 0) h0
  exact hZ2 (mul_self_eq_zero.mp hc0)

/-- The $\mathrm{GL}(3, \mathbb{C})$-orbit of $\mathrm{S}_3(1/4)$ contains no critical point of
$F_3 : S_3 \to \mathbb{R}$. -/
theorem no_criticalPoint_in_orbit_algS3_quarter :
    ∀ (μ : AlgSpace 3) (hμ : μ ≠ 0),
      AreIsomorphic (algS3 (1 / 4 : ℂ)) μ → ¬ IsCriticalPoint (Projectivization.mk ℂ μ hμ) := by
  intro μ hμ hiso hcrit
  obtain ⟨φ, hφ⟩ := hiso
  let D : Module.End ℂ (Cn 3) := momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 3))
  have hD_der : D ∈ derivationSubalgebra μ :=
    (isCriticalPoint_mk_iff_sub_mem_derivation hμ).mp hcrit
  have hmom : momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 3)) + D := by
    dsimp [D]; abel
  have hD_herm : LinearMap.adjoint D = D := (criticalPoint_decomposition_eq hμ hD_der hmom).1
  have hD_symm : D.IsSymmetric := fun x y ↦ by rw [← LinearMap.adjoint_inner_right, hD_herm]
  let z₀ : Cn 3 := φ (stdBasis 3 0)
  have hz₀_ne : z₀ ≠ 0 := fun h0 ↦
    (stdBasis 3).orthonormal.ne_zero 0 (φ.injective (h0.trans (map_zero φ).symm))
  have hz₀_norm : (‖z₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hz₀_ne)
  let e : Cn 3 := (‖z₀‖⁻¹ : ℂ) • z₀
  have he_norm : ‖e‖ = 1 := by
    rw [norm_smul, norm_inv, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg z₀),
      inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz₀_ne)]
  have he_inner : ⟪e, e⟫_ℂ = 1 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), he_norm]; norm_num
  have he_ne : e ≠ 0 := by rw [← norm_ne_zero_iff, he_norm]; norm_num
  have hz₀_eq : z₀ = (‖z₀‖ : ℂ) • e := by
    simp only [e, smul_smul, mul_inv_cancel₀ hz₀_norm, one_smul]
  let p : Cn 3 → ℂ := fun x ↦ (φ.symm x).ofLp 1
  let q : Cn 3 → ℂ := fun x ↦ (φ.symm x).ofLp 2
  let ℓ : Cn 3 → ℂ := fun x ↦ p x + 2 * q x
  let κ : ℂ := (‖z₀‖ : ℂ)
  let C : Cn 3 → Cn 3 → ℂ :=
    fun x y ↦ κ * ((1 / 4 : ℂ) * (p x * p y) + q x * p y + q x * q y)
  have hμ_eq (x y : Cn 3) : μ x y = C x y • e := by
    rw [← φ.apply_symm_apply x, ← φ.apply_symm_apply y, ← hφ, algS3_apply, map_smul,
      show φ (stdBasis 3 0) = z₀ from rfl, hz₀_eq, smul_smul]
    congr 1; simp only [C, κ, p, q, LinearEquiv.symm_apply_apply]; ring
  have hC_sym (x y : Cn 3) : C x y + C y x = (κ / 2) * (ℓ x * ℓ y) := by
    dsimp [C, ℓ]; ring
  have hC_diag (x : Cn 3) : C x x = (κ / 4) * (ℓ x) ^ 2 := by
    dsimp [C, ℓ]; ring
  have hC_skew (x y : Cn 3) : C x y - C y x = κ * (q x * p y - p x * q y) := by
    dsimp [C]; ring
  have hpe : p e = 0 := by
    have h1 : φ.symm e = (‖z₀‖⁻¹ : ℂ) • stdBasis 3 0 := by
      simp [e, z₀, map_smul, LinearEquiv.symm_apply_apply]
    simp [p, h1, stdBasis_ofLp]
  have hqe : q e = 0 := by
    have h1 : φ.symm e = (‖z₀‖⁻¹ : ℂ) • stdBasis 3 0 := by
      simp [e, z₀, map_smul, LinearEquiv.symm_apply_apply]
    simp [q, h1, stdBasis_ofLp]
  have hDe_mem : ∃ d₀_c : ℂ, D e = d₀_c • e := by
    have h22 : μ (φ (stdBasis 3 2)) (φ (stdBasis 3 2)) = z₀ := by
      rw [← hφ, algS3_apply]; simp [stdBasis_ofLp, z₀]
    have hD22 := (mem_derivationSubalgebra_iff μ D).mp hD_der
      (φ (stdBasis 3 2)) (φ (stdBasis 3 2))
    rw [h22, hμ_eq, hμ_eq, ← add_smul] at hD22
    refine ⟨(‖z₀‖⁻¹ : ℂ) * (C (D (φ (stdBasis 3 2))) (φ (stdBasis 3 2)) +
      C (φ (stdBasis 3 2)) (D (φ (stdBasis 3 2)))), ?_⟩
    rw [show e = (‖z₀‖⁻¹ : ℂ) • z₀ from rfl, map_smul, hD22, smul_smul]
  obtain ⟨d₀_c, hDe_c⟩ := hDe_mem
  have hd₀_real : d₀_c = (d₀_c.re : ℂ) := by
    have hsym_e : starRingEnd ℂ d₀_c = d₀_c := by
      calc starRingEnd ℂ d₀_c
            = starRingEnd ℂ d₀_c * ⟪e, e⟫_ℂ := by rw [he_inner, mul_one]
        _ = ⟪d₀_c • e, e⟫_ℂ := (inner_smul_left e e d₀_c).symm
        _ = ⟪D e, e⟫_ℂ := by rw [hDe_c]
        _ = ⟪e, D e⟫_ℂ := hD_symm e e
        _ = ⟪e, d₀_c • e⟫_ℂ := by rw [hDe_c]
        _ = d₀_c * ⟪e, e⟫_ℂ := inner_smul_right e e d₀_c
        _ = d₀_c := by rw [he_inner, mul_one]
    exact (Complex.conj_eq_iff_re.mp hsym_e).symm
  let d₀ : ℝ := d₀_c.re
  have hDe : D e = (d₀ : ℂ) • e := hd₀_real ▸ hDe_c
  let W : Submodule ℂ (Cn 3) := (Submodule.span ℂ {e})ᗮ
  have hDW : ∀ v ∈ W, D v ∈ W := by
    intro v hv
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hv ⊢
    rw [hD_symm v e, hDe, inner_smul_right, hv, mul_zero]
  let DW : Module.End ℂ W := D.restrict hDW
  have hDW_symm : DW.IsSymmetric := fun x y ↦ hD_symm x.1 y.1
  have hfinW : Module.finrank ℂ W = 2 := by
    have hadd := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ ({e} : Set (Cn 3)))
    rw [finrank_span_singleton he_ne, finrank_euclideanSpace_fin] at hadd
    change 1 + Module.finrank ℂ W = 3 at hadd
    omega
  let bW : OrthonormalBasis (Fin 2) ℂ W := hDW_symm.eigenvectorBasis hfinW
  let evW : Fin 2 → ℝ := hDW_symm.eigenvalues hfinW
  let u₁ : Cn 3 := (bW 0).1
  let u₂ : Cn 3 := (bW 1).1
  let lam₁ : ℝ := evW 0
  let lam₂ : ℝ := evW 1
  have hu₁_norm : ⟪u₁, u₁⟫_ℂ = 1 := by
    change ⟪bW 0, bW 0⟫_ℂ = 1; exact bW.inner_eq_one 0
  have hu₂_norm : ⟪u₂, u₂⟫_ℂ = 1 := by
    change ⟪bW 1, bW 1⟫_ℂ = 1; exact bW.inner_eq_one 1
  have hu₁₂_orth : ⟪u₁, u₂⟫_ℂ = 0 := by
    change ⟪bW 0, bW 1⟫_ℂ = 0; exact bW.orthonormal.2 (by decide)
  have he_u₁ : ⟪e, u₁⟫_ℂ = 0 := by
    rw [← inner_conj_symm, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW 0).2, map_zero]
  have he_u₂ : ⟪e, u₂⟫_ℂ = 0 := by
    rw [← inner_conj_symm, Submodule.mem_orthogonal_singleton_iff_inner_left.mp (bW 1).2, map_zero]
  have hDu₁ : D u₁ = (lam₁ : ℂ) • u₁ :=
    congrArg Subtype.val (hDW_symm.apply_eigenvectorBasis hfinW 0)
  have hDu₂ : D u₂ = (lam₂ : ℂ) • u₂ :=
    congrArg Subtype.val (hDW_symm.apply_eigenvectorBasis hfinW 1)
  have hΔ_ne : q u₁ * p u₂ - p u₁ * q u₂ ≠ 0 := by
    intro hΔ0
    have hex_comb : ∃ a b : ℂ, (a ≠ 0 ∨ b ≠ 0) ∧
        a * p u₁ + b * p u₂ = 0 ∧ a * q u₁ + b * q u₂ = 0 := by
      by_cases h1 : p u₁ = 0 ∧ q u₁ = 0
      · exact ⟨1, 0, Or.inl one_ne_zero, by simp [h1.1], by simp [h1.2]⟩
      · by_cases hp1 : p u₁ ≠ 0
        · refine ⟨-p u₂, p u₁, Or.inr hp1, by ring, ?_⟩
          linear_combination -hΔ0
        · push Not at hp1
          have hq1 : q u₁ ≠ 0 := fun hq0 ↦ h1 ⟨hp1, hq0⟩
          refine ⟨-q u₂, q u₁, Or.inr hq1, ?_, by ring⟩
          linear_combination hΔ0
    obtain ⟨a, b, hab, hp0, hq0⟩ := hex_comb
    let w : Cn 3 := a • u₁ + b • u₂
    have hpw : p w = 0 := by simp [p, w, hp0]
    have hqw : q w = 0 := by simp [q, w, hq0]
    have hw_e : w = ((φ.symm w).ofLp 0 * κ) • e := by
      have h1 : φ.symm w = (φ.symm w).ofLp 0 • stdBasis 3 0 := by
        ext i; fin_cases i
        · simp [stdBasis_ofLp]
        · simpa [stdBasis_ofLp] using hpw
        · simpa [stdBasis_ofLp] using hqw
      conv_lhs => rw [← φ.apply_symm_apply w, h1]
      rw [map_smul, show φ (stdBasis 3 0) = z₀ from rfl, hz₀_eq, smul_smul]
    have hinner_ew : ⟪e, w⟫_ℂ = 0 := by
      simp [w, inner_add_right, inner_smul_right, he_u₁, he_u₂]
    rw [hw_e, inner_smul_right, he_inner, mul_one] at hinner_ew
    rw [hinner_ew, zero_smul] at hw_e
    have ha0 : a = 0 := by
      have h := congrArg (⟪u₁, ·⟫_ℂ) hw_e
      change ⟪u₁, a • u₁ + b • u₂⟫_ℂ = ⟪u₁, 0⟫_ℂ at h
      rw [inner_add_right, inner_smul_right, inner_smul_right, hu₁_norm, hu₁₂_orth,
        mul_one, mul_zero, add_zero, inner_zero_right] at h
      exact h
    have hb0 : b = 0 := by
      have h := congrArg (⟪u₂, ·⟫_ℂ) hw_e
      have hu₂₁ : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₁₂_orth, map_zero]
      change ⟪u₂, a • u₁ + b • u₂⟫_ℂ = ⟪u₂, 0⟫_ℂ at h
      rw [inner_add_right, inner_smul_right, inner_smul_right, hu₂_norm, hu₂₁,
        mul_zero, mul_one, zero_add, inner_zero_right] at h
      exact h
    exact hab.elim (fun h ↦ h ha0) (fun h ↦ h hb0)
  have hℓ_ne : ℓ u₁ ≠ 0 ∨ ℓ u₂ ≠ 0 := by
    by_contra h0; push Not at h0
    apply hΔ_ne
    have h1 : p u₁ = -(2 * q u₁) := eq_neg_of_add_eq_zero_left h0.1
    have h2 : p u₂ = -(2 * q u₂) := eq_neg_of_add_eq_zero_left h0.2
    rw [h1, h2]; ring
  have hder_eig {x y : Cn 3} {a b : ℝ} (hx : D x = (a : ℂ) • x) (hy : D y = (b : ℂ) • y)
      (hne : d₀ ≠ a + b) : C x y = 0 := by
    have h2 : (d₀ : ℂ) * C x y = ((a : ℂ) + b) * C x y := by
      calc (d₀ : ℂ) * C x y = C x y * ((d₀ : ℂ) * ⟪e, e⟫_ℂ) := by rw [he_inner]; ring
        _ = ⟪e, D (μ x y)⟫_ℂ := by
          rw [hμ_eq, map_smul, hDe, inner_smul_right e _ (C x y), inner_smul_right e e (d₀ : ℂ)]
        _ = ⟪e, μ (D x) y + μ x (D y)⟫_ℂ := by
          rw [(mem_derivationSubalgebra_iff μ D).mp hD_der x y]
        _ = ((a : ℂ) + b) * C x y := by
          rw [hx, hy, AlgSpace.map_smul_left, AlgSpace.map_smul_right, hμ_eq,
            inner_add_right, inner_smul_right e _ (a : ℂ), inner_smul_right e _ (b : ℂ),
            inner_smul_right e e (C x y), he_inner]; ring
    have h3 : ((d₀ - (a + b) : ℝ) : ℂ) * C x y = 0 := by
      push_cast; linear_combination h2
    exact (mul_eq_zero.mp h3).resolve_left
      (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hne))
  by_cases hlam : lam₁ ≠ lam₂
  · have hd0_eq : d₀ = lam₁ + lam₂ := by
      by_contra hne
      have h12 : C u₁ u₂ = 0 := hder_eig hDu₁ hDu₂ hne
      have h21 : C u₂ u₁ = 0 := hder_eig hDu₂ hDu₁ (by rwa [add_comm])
      have hskew := hC_skew u₁ u₂
      rw [h12, h21, sub_self] at hskew
      exact hΔ_ne ((mul_eq_zero.mp hskew.symm).resolve_left hz₀_norm)
    have h11 : C u₁ u₁ = 0 := hder_eig hDu₁ hDu₁ (fun h ↦ hlam (by linarith))
    have h22 : C u₂ u₂ = 0 := hder_eig hDu₂ hDu₂ (fun h ↦ hlam (by linarith))
    have hκ4 : κ / 4 ≠ 0 := div_ne_zero hz₀_norm (by norm_num)
    have hℓ1 : ℓ u₁ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hC_diag u₁ ▸ h11)).resolve_left hκ4)
    have hℓ2 : ℓ u₂ = 0 := sq_eq_zero_iff.mp ((mul_eq_zero.mp (hC_diag u₂ ▸ h22)).resolve_left hκ4)
    exact hℓ_ne.elim (fun h ↦ h hℓ1) (fun h ↦ h hℓ2)
  · push Not at hlam
    let ssq : ℝ := ‖ℓ u₁‖ ^ 2 + ‖ℓ u₂‖ ^ 2
    have hssq_pos : 0 < ssq := by
      rcases hℓ_ne with h1 | h2
      · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (norm_pos_iff.mpr h1)) (sq_nonneg _)
      · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (norm_pos_iff.mpr h2))
    let r₁ : ℝ := Real.sqrt ssq
    have hr₁_pos : 0 < r₁ := Real.sqrt_pos.mpr hssq_pos
    have hr₁_sq : (r₁ : ℂ) ^ 2 = (ssq : ℂ) := by
      exact_mod_cast Real.sq_sqrt hssq_pos.le
    have hr₁_ne : (r₁ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hr₁_pos.ne'
    let v₁ : Cn 3 := (r₁⁻¹ : ℂ) • (ℓ u₂ • u₁ - ℓ u₁ • u₂)
    let v₂ : Cn 3 := (r₁⁻¹ : ℂ) • (starRingEnd ℂ (ℓ u₁) • u₁ + starRingEnd ℂ (ℓ u₂) • u₂)
    have hu₂₁ : ⟪u₂, u₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hu₁₂_orth, map_zero]
    have hmul_conj (z : ℂ) : starRingEnd ℂ z * z = (‖z‖ : ℂ) ^ 2 := by
      rw [mul_comm, complex_mul_conj_eq_norm_sq]
    have hmul_conj' (z : ℂ) : z * starRingEnd ℂ z = (‖z‖ : ℂ) ^ 2 :=
      complex_mul_conj_eq_norm_sq z
    have hconj_inv : starRingEnd ℂ (r₁ : ℂ)⁻¹ = (r₁ : ℂ)⁻¹ := by
      rw [map_inv₀, Complex.conj_ofReal]
    have hv₁_norm : ⟪v₁, v₁⟫_ℂ = 1 := by
      simp only [v₁, inner_smul_left, inner_smul_right, inner_sub_left, inner_sub_right,
        hu₁_norm, hu₂_norm, hu₁₂_orth, hu₂₁, mul_one, mul_zero, sub_zero, zero_sub, hconj_inv]
      have h1 : (starRingEnd ℂ (ℓ u₂) * ℓ u₂ + starRingEnd ℂ (ℓ u₁) * ℓ u₁) = (r₁ : ℂ) ^ 2 := by
        rw [hmul_conj, hmul_conj, hr₁_sq]; dsimp [ssq]; push_cast; ring
      calc (r₁ : ℂ)⁻¹ * (ℓ u₂ * ((r₁ : ℂ)⁻¹ * starRingEnd ℂ (ℓ u₂)) -
              ℓ u₁ * ((r₁ : ℂ)⁻¹ * -starRingEnd ℂ (ℓ u₁)))
            = (r₁ : ℂ)⁻¹ * (r₁ : ℂ)⁻¹ * (starRingEnd ℂ (ℓ u₂) * ℓ u₂ +
                starRingEnd ℂ (ℓ u₁) * ℓ u₁) := by ring
        _ = (r₁ : ℂ)⁻¹ * (r₁ : ℂ)⁻¹ * (r₁ : ℂ) ^ 2 := by rw [h1]
        _ = 1 := by field_simp [hr₁_ne]
    have hv₂_norm : ⟪v₂, v₂⟫_ℂ = 1 := by
      simp only [v₂, inner_smul_left, inner_smul_right, inner_add_left, inner_add_right,
        hu₁_norm, hu₂_norm, hu₁₂_orth, hu₂₁, mul_one, mul_zero, add_zero, zero_add,
        starRingEnd_self_apply, hconj_inv]
      have h1 : (ℓ u₁ * starRingEnd ℂ (ℓ u₁) + ℓ u₂ * starRingEnd ℂ (ℓ u₂)) = (r₁ : ℂ) ^ 2 := by
        rw [hmul_conj', hmul_conj', hr₁_sq]; dsimp [ssq]; push_cast; ring
      calc (r₁ : ℂ)⁻¹ * (starRingEnd ℂ (ℓ u₁) * ((r₁ : ℂ)⁻¹ * ℓ u₁) +
              starRingEnd ℂ (ℓ u₂) * ((r₁ : ℂ)⁻¹ * ℓ u₂))
            = (r₁ : ℂ)⁻¹ * (r₁ : ℂ)⁻¹ * (ℓ u₁ * starRingEnd ℂ (ℓ u₁) +
                ℓ u₂ * starRingEnd ℂ (ℓ u₂)) := by ring
        _ = (r₁ : ℂ)⁻¹ * (r₁ : ℂ)⁻¹ * (r₁ : ℂ) ^ 2 := by rw [h1]
        _ = 1 := by field_simp [hr₁_ne]
    have hv₁₂_orth : ⟪v₁, v₂⟫_ℂ = 0 := by
      simp only [v₁, v₂, inner_smul_left, inner_smul_right, inner_sub_left, inner_add_right,
        hu₁_norm, hu₂_norm, hu₁₂_orth, hu₂₁, mul_one, mul_zero]
      ring
    have he_v₁ : ⟪e, v₁⟫_ℂ = 0 := by
      simp [v₁, inner_smul_right, inner_sub_right, he_u₁, he_u₂]
    have he_v₂ : ⟪e, v₂⟫_ℂ = 0 := by
      simp [v₂, inner_smul_right, inner_add_right, he_u₁, he_u₂]
    let f : Fin 3 → Cn 3 := ![e, v₁, v₂]
    have hf0 : f 0 = e := rfl
    have hf1 : f 1 = v₁ := rfl
    have hf2 : f 2 = v₂ := rfl
    have hf_orth : Orthonormal ℂ f := by
      rw [orthonormal_iff_ite]
      intro i j
      have hv₂₁ : ⟪v₂, v₁⟫_ℂ = 0 := by rw [← inner_conj_symm, hv₁₂_orth, map_zero]
      have hv₁e : ⟪v₁, e⟫_ℂ = 0 := by rw [← inner_conj_symm, he_v₁, map_zero]
      have hv₂e : ⟪v₂, e⟫_ℂ = 0 := by rw [← inner_conj_symm, he_v₂, map_zero]
      fin_cases i <;> fin_cases j <;>
        simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, hf0, hf1, hf2, Fin.reduceEq,
          ↓reduceIte, he_inner, hv₁_norm, hv₂_norm, he_v₁, he_v₂, hv₁e, hv₂e, hv₁₂_orth, hv₂₁]
    have hf_span : ⊤ ≤ Submodule.span ℂ (Set.range f) :=
      le_of_eq (Submodule.eq_top_of_finrank_eq <| by
        rw [finrank_span_eq_card hf_orth.linearIndependent, Fintype.card_fin,
          finrank_euclideanSpace_fin]).symm
    let b : OrthonormalBasis (Fin 3) ℂ (Cn 3) := OrthonormalBasis.mk hf_orth hf_span
    have hb0 : b 0 = e := by simp [b, f]
    have hb1 : b 1 = v₁ := by simp [b, f]
    have hb2 : b 2 = v₂ := by simp [b, f]
    have hDv₁ : D v₁ = (lam₁ : ℂ) • v₁ := by
      simp only [v₁, map_smul, map_sub, hDu₁, hDu₂, ← hlam]
      rw [smul_comm (ℓ u₂), smul_comm (ℓ u₁), ← smul_sub, smul_comm]
    have hDv₂ : D v₂ = (lam₁ : ℂ) • v₂ := by
      simp only [v₂, map_smul, map_add, hDu₁, hDu₂, ← hlam]
      rw [smul_comm (starRingEnd ℂ (ℓ u₁)), smul_comm (starRingEnd ℂ (ℓ u₂)),
        ← smul_add, smul_comm]
    have hM_eq : ⟪momentOp μ v₁, v₁⟫_ℂ = ⟪momentOp μ v₂, v₂⟫_ℂ := by
      rw [hmom, LinearMap.add_apply, LinearMap.add_apply, LinearMap.smul_apply,
        LinearMap.smul_apply, one_apply_eq_self, one_apply_eq_self, hDv₁, hDv₂,
        inner_add_left, inner_add_left, inner_smul_left v₁ v₁ (critScalar μ : ℂ),
        inner_smul_left v₁ v₁ (lam₁ : ℂ), inner_smul_left v₂ v₂ (critScalar μ : ℂ),
        inner_smul_left v₂ v₂ (lam₁ : ℂ), hv₁_norm, hv₂_norm]
    have hℓ_add (x y : Cn 3) : ℓ (x + y) = ℓ x + ℓ y := by simp [ℓ, p, q]; ring
    have hℓ_sub (x y : Cn 3) : ℓ (x - y) = ℓ x - ℓ y := by simp [ℓ, p, q]; ring
    have hℓ_smul (a : ℂ) (x : Cn 3) : ℓ (a • x) = a * ℓ x := by simp [ℓ, p, q]; ring
    have hℓv₁ : ℓ v₁ = 0 := by
      rw [show v₁ = (r₁⁻¹ : ℂ) • (ℓ u₂ • u₁ - ℓ u₁ • u₂) from rfl,
        hℓ_smul, hℓ_sub, hℓ_smul, hℓ_smul]; ring
    have hℓv₂ : ℓ v₂ = (r₁ : ℂ) := by
      rw [show v₂ = (r₁⁻¹ : ℂ) • (starRingEnd ℂ (ℓ u₁) • u₁ + starRingEnd ℂ (ℓ u₂) • u₂) from rfl,
        hℓ_smul, hℓ_add, hℓ_smul, hℓ_smul, hmul_conj, hmul_conj,
        show ((‖ℓ u₁‖ : ℂ) ^ 2 + (‖ℓ u₂‖ : ℂ) ^ 2) = (r₁ : ℂ) ^ 2 by
          rw [hr₁_sq]; dsimp [ssq]; push_cast; ring]
      field_simp [hr₁_ne]
    have hCv₁₁ : C v₁ v₁ = 0 := by rw [hC_diag, hℓv₁]; ring
    have hCv₂₁ : C v₂ v₁ = -C v₁ v₂ := by
      have hs := hC_sym v₁ v₂; rw [hℓv₁] at hs; linear_combination hs
    have hCv₂₂_ne : C v₂ v₂ ≠ 0 := by
      rw [hC_diag, hℓv₂]
      exact mul_ne_zero (div_ne_zero hz₀_norm (by norm_num)) (pow_ne_zero 2 hr₁_ne)
    have hCe_l (x : Cn 3) : C e x = 0 := by simp [C, hpe, hqe]
    have hCe_r (x : Cn 3) : C x e = 0 := by simp [C, hpe, hqe]
    have hinner_v₁ : ⟪momentOp μ v₁, v₁⟫_ℂ = -4 * (‖C v₁ v₂‖ : ℂ) ^ 2 := by
      rw [inner_momentOp_orthonormalBasis b μ v₁ v₁]
      simp [Fin.sum_univ_three, hb0, hb1, hb2, hμ_eq, hCe_l, hCe_r, hCv₁₁, hCv₂₁,
        inner_smul_left, he_v₁, norm_smul, he_norm]
      ring
    have hinner_v₂ : ⟪momentOp μ v₂, v₂⟫_ℂ =
        -4 * (‖C v₁ v₂‖ : ℂ) ^ 2 - 4 * (‖C v₂ v₂‖ : ℂ) ^ 2 := by
      rw [inner_momentOp_orthonormalBasis b μ v₂ v₂]
      simp [Fin.sum_univ_three, hb0, hb1, hb2, hμ_eq, hCe_l, hCe_r, hCv₂₁,
        inner_smul_left, he_v₂, norm_smul, he_norm]
      ring
    rw [hinner_v₁, hinner_v₂] at hM_eq
    have hq0 : ((‖C v₂ v₂‖ ^ 2 : ℝ) : ℂ) = 0 := by
      push_cast; linear_combination hM_eq / 4
    have hq0' : ‖C v₂ v₂‖ ^ 2 = 0 := Complex.ofReal_injective hq0
    exact hCv₂₂_ne (norm_eq_zero.mp (sq_eq_zero_iff.mp hq0'))

end NonExistenceOrbits

/-! ### 5. Ambient $\mathbb{P}V_3$ Criticality of Right-Leibniz Erratum 2 Entries -/

section RightLeibnizCriticality

/-- In $\mathbb{P}V_3$, the strictly right-Leibniz algebra $\mathrm{S}_4$ has critical type
$(0 < 1; 1, 2)$. -/
theorem hasCriticalType_algS4 : HasCriticalType algS4 2 ![0, 1] ![1, 2] :=
  hasCriticalType_type_0_1 algS4_ne_zero ![1, 1, 0] (-2) 2 (by norm_num)
    (fun a b ↦ by fin_cases a <;> fin_cases b <;> simp [Fin.sum_univ_three, stdBasis_ofLp])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis])
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{S}_4]) = 4$ in $\mathbb{P}V_3$. -/
theorem momentNormSq_algS4 :
    momentNormSq 3 (Projectivization.mk ℂ algS4 algS4_ne_zero) = 4 :=
  momentNormSq_of_type_0_1 hasCriticalType_algS4

/-- In $\mathbb{P}V_3$, the algebra $\mathrm{S}_5(\alpha)$ has critical type $(0 < 1; 1, 2)$ for
every $\alpha \in \mathbb{C}$. -/
theorem hasCriticalType_algS5 (α : ℂ) : HasCriticalType (algS5 α) 2 ![0, 1] ![1, 2] :=
  hasCriticalType_type_0_1 (algS5_ne_zero α) ![1, 1, 0]
    (-(2 * (‖α‖ ^ 2 + 2))) (2 * (‖α‖ ^ 2 + 2)) (by positivity)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_three, stdBasis_ofLp, inner_smul_left, inner_smul_right,
          norm_smul, (stdBasis 3).orthonormal.1, complex_mul_conj_eq_norm_sq] <;> ring)
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis])
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{S}_5(\alpha)]) = 4$ in $\mathbb{P}V_3$ for every
$\alpha \in \mathbb{C}$. -/
theorem momentNormSq_algS5 (α : ℂ) :
    momentNormSq 3 (Projectivization.mk ℂ (algS5 α) (algS5_ne_zero α)) = 4 :=
  momentNormSq_of_type_0_1 (hasCriticalType_algS5 α)

/-- In $\mathbb{P}V_3$, the strictly right-Leibniz algebra $\mathrm{S}_7(\alpha)$ has critical
type $(0 < 1; 1, 2)$ for every $\alpha \in \mathbb{C}$. -/
theorem hasCriticalType_algS7 (α : ℂ) : HasCriticalType (algS7 α) 2 ![0, 1] ![1, 2] :=
  hasCriticalType_type_0_1 (algS7_ne_zero α) ![1, 1, 0]
    (-(2 * (‖α‖ ^ 2 + 1))) (2 * (‖α‖ ^ 2 + 1)) (by positivity)
    (fun a b ↦ by
      fin_cases a <;> fin_cases b <;>
        simp [Fin.sum_univ_three, stdBasis_ofLp, inner_smul_left, inner_smul_right,
          norm_smul, (stdBasis 3).orthonormal.1, complex_mul_conj_eq_norm_sq])
    (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [stdBasis_ofLp, diagEnd_stdBasis])
    (fun i ↦ by fin_cases i <;> decide)

/-- Critical value $F_3([\mathrm{S}_7(\alpha)]) = 4$ in $\mathbb{P}V_3$ for every
$\alpha \in \mathbb{C}$. -/
theorem momentNormSq_algS7 (α : ℂ) :
    momentNormSq 3 (Projectivization.mk ℂ (algS7 α) (algS7_ne_zero α)) = 4 :=
  momentNormSq_of_type_0_1 (hasCriticalType_algS7 α)

/-- The $\mathrm{GL}(3, \mathbb{C})$-orbit of the strictly right-Leibniz algebra $\mathrm{S}_8$
contains no critical point of $F_3 : \mathbb{P}V_3 \to \mathbb{R}$ (Table I, row $\mathrm{S}_8$,
`main.tex:840--843, 851`). -/
theorem no_criticalPoint_in_orbit_algS8 :
    ∀ (μ : AlgSpace 3) (hμ : μ ≠ 0),
      AreIsomorphic algS8 μ → ¬ IsCriticalPoint (Projectivization.mk ℂ μ hμ) := by
  intro μ hμ ⟨φ, hφ⟩ hcrit
  obtain ⟨D, hD_der, hmom⟩ :
      ∃ D ∈ derivationSubalgebra μ,
        momentOp μ = (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 3)) + D :=
    ⟨momentOp μ - (critScalar μ : ℂ) • (1 : Module.End ℂ (Cn 3)),
      (isCriticalPoint_mk_iff_sub_mem_derivation hμ).mp hcrit, by abel⟩
  let D₀ : Module.End ℂ (Cn 3) := φ.symm.toLinearMap.comp (D.comp φ.toLinearMap)
  have hD₀_der : ∀ x y : Cn 3, D₀ (algS8 x y) = algS8 (D₀ x) y + algS8 x (D₀ y) := by
    intro x y
    rw [mem_derivationSubalgebra_iff, isAlgDerivation_def] at hD_der
    have h1 : φ (D₀ (algS8 x y)) = φ (algS8 (D₀ x) y + algS8 x (D₀ y)) := by
      simp only [D₀, LinearMap.comp_apply, LinearEquiv.coe_toLinearMap,
        LinearEquiv.apply_symm_apply, map_add, hφ, hD_der]
    exact φ.injective h1
  have h22 := hD₀_der (stdBasis 3 2) (stdBasis 3 2)
  have h12 := hD₀_der (stdBasis 3 1) (stdBasis 3 2)
  have h02 := hD₀_der (stdBasis 3 0) (stdBasis 3 2)
  have h0_2 : (D₀ (stdBasis 3 0)).ofLp 2 = 0 := by
    simpa [algS8_apply, stdBasis_ofLp] using congrArg (fun v : Cn 3 ↦ v.ofLp 2) h22
  have h0_1 : (D₀ (stdBasis 3 0)).ofLp 1 = (D₀ (stdBasis 3 2)).ofLp 0 := by
    simpa [algS8_apply, stdBasis_ofLp] using congrArg (fun v : Cn 3 ↦ v.ofLp 1) h22
  have h0_0 : (D₀ (stdBasis 3 0)).ofLp 0 =
      (D₀ (stdBasis 3 2)).ofLp 0 + 2 * (D₀ (stdBasis 3 2)).ofLp 2 := by
    have h := congrArg (fun v : Cn 3 ↦ v.ofLp 0) h22
    simp only [algS8_apply, stdBasis_ofLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add,
      one_smul, zero_smul] at h
    linear_combination h
  have h1_0 : (D₀ (stdBasis 3 1)).ofLp 0 = 0 := by
    have h := congrArg (fun v : Cn 3 ↦ v.ofLp 1) h12
    simpa [algS8_apply, stdBasis_ofLp] using h.symm
  have h1_2 : (D₀ (stdBasis 3 1)).ofLp 2 = 0 := by
    have h := congrArg (fun v : Cn 3 ↦ v.ofLp 0) h12
    simp only [algS8_apply, stdBasis_ofLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, zero_mul, mul_one, mul_zero, add_zero,
      zero_smul, map_zero, PiLp.zero_apply] at h
    linear_combination -h - h1_0
  have h2_2 : (D₀ (stdBasis 3 2)).ofLp 2 = 0 := by
    have h := congrArg (fun v : Cn 3 ↦ v.ofLp 0) h02
    simp only [algS8_apply, stdBasis_ofLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, mul_one, mul_zero, add_zero,
      one_smul, map_add] at h
    linear_combination -h + h1_0 - h0_2
  have h1_1 : (D₀ (stdBasis 3 1)).ofLp 1 = 0 := by
    have h := congrArg (fun v : Cn 3 ↦ v.ofLp 1) h02
    simp only [algS8_apply, stdBasis_ofLp, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      Fin.reduceEq, ↓reduceIte, zero_mul, one_mul, mul_one, mul_zero, add_zero, zero_add,
      one_smul, map_add] at h
    linear_combination h - h0_1 + h0_0 + 3 * h2_2
  have hD₀_e1 : D₀ (stdBasis 3 1) = 0 := by
    ext i; fin_cases i
    · exact h1_0
    · exact h1_1
    · exact h1_2
  let v : Cn 3 := φ (stdBasis 3 1)
  have hv_ne : v ≠ 0 := fun hv0 ↦
    (stdBasis 3).orthonormal.ne_zero 1 (φ.injective (by simpa [v] using hv0))
  have hDv : D v = 0 := by
    have h1 := congrArg φ hD₀_e1
    simpa [D₀, v] using h1
  have hmul_left : ∀ x : Cn 3, μ x v = 0 := fun x ↦ by
    have h := hφ (φ.symm x) (stdBasis 3 1)
    rw [LinearEquiv.apply_symm_apply, algS8_apply] at h
    simpa [v, stdBasis_ofLp] using h.symm
  have hmul_right : ∀ y : Cn 3, μ v y = 0 := fun y ↦ by
    have h := hφ (stdBasis 3 1) (φ.symm y)
    rw [LinearEquiv.apply_symm_apply, algS8_apply] at h
    simpa [v, stdBasis_ofLp] using h.symm
  have hM_lhs : (⟪momentOp μ v, v⟫_ℂ).re = critScalar μ * ‖v‖ ^ 2 := by
    rw [hmom, LinearMap.add_apply, LinearMap.smul_apply, one_apply_eq_self, hDv, add_zero,
      inner_smul_left, Complex.conj_ofReal, Complex.re_ofReal_mul]
    have hvv : (⟪v, v⟫_ℂ).re = ‖v‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) v
    rw [hvv]
  have hM_rhs : 0 ≤ (⟪momentOp μ v, v⟫_ℂ).re := by
    rw [inner_momentOp_orthonormalBasis (stdBasis 3) μ v v]
    simp only [hmul_left, hmul_right, inner_zero_right, Finset.sum_const_zero, mul_zero, sub_zero,
      Complex.mul_re, Complex.re_ofNat, Complex.im_ofNat, zero_mul, Complex.re_sum,
      Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun i _ ↦ Finset.sum_nonneg fun j _ ↦
      add_nonneg (mul_self_nonneg _) (mul_self_nonneg _))
  have hneg : critScalar μ * ‖v‖ ^ 2 < 0 :=
    mul_neg_of_neg_of_pos (critScalar_neg hμ) (sq_pos_of_pos (norm_pos_iff.mpr hv_ne))
  rw [hM_lhs] at hM_rhs
  exact not_le_of_gt hneg hM_rhs

end RightLeibnizCriticality

end

end Papers.arxiv_2301_13203
