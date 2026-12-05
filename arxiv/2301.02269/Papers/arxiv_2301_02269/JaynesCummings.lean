module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Burgarth, Paolo Facchi, Robin
   Hillier, Marilena Ligabò, "Taming the Rotating Wave Approximation", arXiv:2301.02269 (v1),
   https://arxiv.org/abs/2301.02269v1, DOI: https://doi.org/10.22331/q-2024-02-21-1262. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Papers.arxiv_2301_02269.CoreOperators

import Mathlib.Analysis.Calculus.Deriv.Slope
import TauCeti.Analysis.InnerProductSpace.Parseval
import TauCeti.LinearAlgebra.LinearPMap.Basic

/-!
# Jaynes–Cummings Diagonalization, `H₂` and `H_RWA` Realizations, and Unitary Flows

Constructs general diagonal-basis self-adjoint operators `diagBasisOp` and unitary-group
differentiation helpers, builds the exact 2×2 Jaynes–Cummings orthonormal eigenbasis
`jcHilbertBasis` on `SpinBosonH` (`ℂ² ⊗ L²(ℝ; ℂ)`), defines the maximal self-adjoint
realizations `H2Op` and `HRWAOp` as closures of `H2Core` and `HRWACore`, proves their
simultaneous diagonalization with `H0Op` and `NtotOp` (giving `(HRWAOp lam ω Ω).domain =
numberOp.domain` for `ω ≠ 0`), constructs the unitary propagators `evolH2` and `evolHRWA`,
proves the interaction-picture identity `e^{it H₀} e^{-it H_RWA} = e^{-it H₂}`, and proves
strong differentiability and `NtotOp` conservation for `evolH2`, under standard Lean axioms.

## Main declarations

- **Diagonal basis operators & unitary-group calculus**:
  - `Papers.arxiv_2301_02269.diagBasisOp`, `Papers.arxiv_2301_02269.isSelfAdjoint_diagBasisOp`,
    `Papers.arxiv_2301_02269.isNonnegative_diagBasisOp`,
    `Papers.arxiv_2301_02269.isUnitary_hasDerivAt_apply_fun`,
    `Papers.arxiv_2301_02269.toUnitaryCLM_hasDerivAt_apply_fun`,
    `Papers.arxiv_2301_02269.pvmUnitaryGroup_mem_domain`,
    `Papers.arxiv_2301_02269.apply_pvmUnitaryGroup`,
    `Papers.arxiv_2301_02269.pvmUnitaryGroup_hasDerivAt`,
    `Papers.arxiv_2301_02269.pvmUnitaryGroup_hasDerivAt_apply_fun`
- **Jaynes–Cummings 2×2 eigenbasis & maximal operators**:
  - `Papers.arxiv_2301_02269.jcEigRad`, `Papers.arxiv_2301_02269.jcBlockCoeff`,
    `Papers.arxiv_2301_02269.jcCore`, `Papers.arxiv_2301_02269.jcState`,
    `Papers.arxiv_2301_02269.orthonormal_jcState`,
    `Papers.arxiv_2301_02269.jcHilbertBasis`,
    `Papers.arxiv_2301_02269.h2Eig`, `Papers.arxiv_2301_02269.hrwaEig`,
    `Papers.arxiv_2301_02269.jcH0Eig`, `Papers.arxiv_2301_02269.jcNtotEig`
  - `Papers.arxiv_2301_02269.H2Op`, `Papers.arxiv_2301_02269.HRWAOp`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_H2Op`,
    `Papers.arxiv_2301_02269.isSelfAdjoint_HRWAOp`,
    `Papers.arxiv_2301_02269.closure_liftCorePMap_H2Core`,
    `Papers.arxiv_2301_02269.closure_liftCorePMap_HRWACore`,
    `Papers.arxiv_2301_02269.H0Op_eq_diagBasisOp_jcHilbertBasis`,
    `Papers.arxiv_2301_02269.NtotOp_eq_diagBasisOp_jcHilbertBasis`,
    `Papers.arxiv_2301_02269.HRWAOp_domain_of_ne_zero`
- **Unitary propagators & `NtotOp` conservation**:
  - `Papers.arxiv_2301_02269.unitaryGroupH2`, `Papers.arxiv_2301_02269.evolH2`,
    `Papers.arxiv_2301_02269.unitaryGroupHRWA`, `Papers.arxiv_2301_02269.evolHRWA`,
    `Papers.arxiv_2301_02269.evolH0_neg_comp_evolHRWA`,
    `Papers.arxiv_2301_02269.evolHRWA_eq_evolH0_comp_evolH2`,
    `Papers.arxiv_2301_02269.hasDerivAt_evolH2`,
    `Papers.arxiv_2301_02269.hasDerivAt_evolHRWA`,
    `Papers.arxiv_2301_02269.hasDerivAt_evolH0`,
    `Papers.arxiv_2301_02269.NtotOp_evolH2`,
    `Papers.arxiv_2301_02269.re_inner_NtotOp_evolH2`

## Source correspondence

Formalizes `RWA_22_12_31_arXiv7.tex` (`arXiv:2301.02269v1`):
- Appendix, `lines 349–369`: self-adjoint realization of `H_RWA` and `U₂(t) = e^{it H₀}
  e^{-it H_RWA}`.
- Appendix, `lines 397–411`: time-independent `H₂` and `U₂(t) = e^{-it H₂}`.
- Section 2.1, `lines 568–580`: domain of `H_RWA` and conservation `[H₂, 𝒩] = 0` (`U₂(t)† 𝒩
  U₂(t) = 𝒩`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02269

open Filter MeasureTheory SchwartzMap ContinuousLinearMap
open scoped InnerProductSpace TensorProduct Topology

/-! ### 1. General Diagonal Basis Operators and Unitary Group Differentiation -/

/-- Self-adjoint diagonal operator on `SpinBosonH` with respect to an arbitrary orthonormal
Hilbert basis `e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH` and real eigenvalues `Λ`. -/
noncomputable def diagBasisOp (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  LinearPMap.unitaryConj e.repr.symm (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ))

theorem diagBasisOp_def (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH) (Λ : Fin 2 × ℕ → ℝ) :
    diagBasisOp e Λ = LinearPMap.unitaryConj e.repr.symm
      (MeasureTheory.lpDiagonalOp fun p ↦ (Λ p : ℂ)) := by
  rfl

theorem isSelfAdjoint_diagBasisOp (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) : IsSelfAdjoint (diagBasisOp e Λ) :=
  MeasureTheory.isSelfAdjoint_unitaryConj_lpDiagonalOp_ofReal Λ e.repr.symm

theorem mem_diagBasisOp_domain_iff (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) (Ψ : SpinBosonH) :
    Ψ ∈ (diagBasisOp e Λ).domain ↔
      Summable fun p : Fin 2 × ℕ ↦ (Λ p) ^ 2 * ‖⟪e p, Ψ⟫_ℂ‖ ^ 2 := by
  rw [diagBasisOp_def, LinearPMap.mem_unitaryConj_domain_iff]
  change e.repr Ψ ∈ MeasureTheory.lpDiagonalOpDomain (fun p ↦ (Λ p : ℂ)) ↔ _
  rw [MeasureTheory.mem_lpDiagonalOpDomain_iff_summable]
  simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, HilbertBasis.repr_apply_apply]

theorem mem_diagBasisOp_domain_basis (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) (p : Fin 2 × ℕ) : e p ∈ (diagBasisOp e Λ).domain := by
  rw [diagBasisOp_def, LinearPMap.mem_unitaryConj_domain_iff]
  change e.repr (e p) ∈ (MeasureTheory.lpDiagonalOp fun q ↦ (Λ q : ℂ)).domain
  rw [e.repr_self]
  exact MeasureTheory.lpDiagonalOp_single_mem (fun q ↦ (Λ q : ℂ)) p 1

theorem diagBasisOp_basis (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) (p : Fin 2 × ℕ) :
    diagBasisOp e Λ ⟨e p, mem_diagBasisOp_domain_basis e Λ p⟩ = (Λ p : ℂ) • e p := by
  have hsym : e.repr.symm (lp.single 2 p (1 : ℂ)) = e p := by
    rw [← e.repr_self p, e.repr.symm_apply_apply]
  let v₀ : (MeasureTheory.lpDiagonalOp fun q ↦ (Λ q : ℂ)).domain :=
    ⟨lp.single 2 p (1 : ℂ), MeasureTheory.lpDiagonalOp_single_mem _ p 1⟩
  have hmap := LinearPMap.unitaryConj_apply_map e.repr.symm
    (MeasureTheory.lpDiagonalOp fun q ↦ (Λ q : ℂ)) v₀
  simp only [v₀, MeasureTheory.lpDiagonalOp_single, map_smul, hsym] at hmap
  have hmem : e p ∈ (LinearPMap.unitaryConj e.repr.symm
      (MeasureTheory.lpDiagonalOp fun q ↦ (Λ q : ℂ))).domain :=
    mem_diagBasisOp_domain_basis e Λ p
  change LinearPMap.unitaryConj e.repr.symm
      (MeasureTheory.lpDiagonalOp fun q ↦ (Λ q : ℂ)) ⟨e p, hmem⟩ = (Λ p : ℂ) • e p
  exact hmap

theorem inner_basis_diagBasisOp (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) (Ψ : (diagBasisOp e Λ).domain) (p : Fin 2 × ℕ) :
    ⟪e p, diagBasisOp e Λ Ψ⟫_ℂ = (Λ p : ℂ) * ⟪e p, (Ψ : SpinBosonH)⟫_ℂ := by
  have hsym := (isSelfAdjoint_diagBasisOp e Λ).isFormalAdjoint
    ⟨e p, mem_diagBasisOp_domain_basis e Λ p⟩ Ψ
  rw [← hsym, diagBasisOp_basis, spinBoson_inner_smul_left, Complex.conj_ofReal]

theorem realSpectralPVM_diagBasisOp (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) :
    (diagBasisOp e Λ).realSpectralPVM (isSelfAdjoint_diagBasisOp e Λ) =
      TauCeti.ProjValMeasure.eigenbasisPVM e Λ :=
  LinearPMap.realSpectralPVM_eq_eigenbasisPVM (isSelfAdjoint_diagBasisOp e Λ) e fun p ↦
    ⟨mem_diagBasisOp_domain_basis e Λ p, diagBasisOp_basis e Λ p⟩

theorem norm_sq_diagBasisOp_eq_tsum (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) (Ψ : (diagBasisOp e Λ).domain) :
    ‖diagBasisOp e Λ Ψ‖ ^ 2 =
      ∑' p : Fin 2 × ℕ, (Λ p) ^ 2 * ‖⟪e p, (Ψ : SpinBosonH)⟫_ℂ‖ ^ 2 :=
  LinearPMap.norm_sq_apply_eq_tsum_of_hilbertBasis (isSelfAdjoint_diagBasisOp e Λ) e
    (fun p ↦ ⟨mem_diagBasisOp_domain_basis e Λ p, diagBasisOp_basis e Λ p⟩) Ψ

theorem re_inner_diagBasisOp_eq_tsum (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) (Ψ : (diagBasisOp e Λ).domain) :
    (⟪(Ψ : SpinBosonH), diagBasisOp e Λ Ψ⟫_ℂ).re =
      ∑' p : Fin 2 × ℕ, Λ p * ‖⟪e p, (Ψ : SpinBosonH)⟫_ℂ‖ ^ 2 := by
  have hre := Complex.reCLM.hasSum
    (e.hasSum_inner_mul_inner (Ψ : SpinBosonH) (diagBasisOp e Λ Ψ))
  simp only [Complex.reCLM_apply] at hre
  refine hre.tsum_eq.symm.trans (tsum_congr fun p ↦ ?_)
  rw [inner_basis_diagBasisOp]
  set w : ℂ := ⟪(Ψ : SpinBosonH), e p⟫_ℂ
  rw [(inner_conj_symm (𝕜 := ℂ) (e p) (Ψ : SpinBosonH)).symm,
    show w * ((Λ p : ℂ) * starRingEnd ℂ w) = (((Λ p * ‖w‖ ^ 2 : ℝ) : ℂ)) by
      rw [mul_left_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; ring,
    Complex.ofReal_re, Complex.norm_conj]

theorem isNonnegative_diagBasisOp (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    {Λ : Fin 2 × ℕ → ℝ} (hΛ : ∀ p, 0 ≤ Λ p) : (diagBasisOp e Λ).IsNonnegative := by
  rw [LinearPMap.isNonnegative_iff]; intro Ψ
  change 0 ≤ (⟪(Ψ : SpinBosonH), diagBasisOp e Λ Ψ⟫_ℂ).re
  rw [re_inner_diagBasisOp_eq_tsum]
  exact tsum_nonneg fun p ↦ mul_nonneg (hΛ p) (sq_nonneg _)

theorem pvmUnitaryGroup_diagBasisOp_basis (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH)
    (Λ : Fin 2 × ℕ → ℝ) (t : ℝ) (p : Fin 2 × ℕ) :
    toUnitaryCLM
      (TauCeti.ProjValMeasure.pvmUnitaryGroup
        ((diagBasisOp e Λ).realSpectralPVM (isSelfAdjoint_diagBasisOp e Λ)))
      (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-t) (e p) =
      Complex.exp (-(Complex.I * (t : ℂ) * (Λ p : ℂ))) • e p := by
  have heig : ∀ q : Fin 2 × ℕ, ∃ h : e q ∈ (diagBasisOp e Λ).domain,
      diagBasisOp e Λ ⟨e q, h⟩ = (Λ q : ℂ) • e q := fun q ↦
    ⟨mem_diagBasisOp_domain_basis e Λ q, diagBasisOp_basis e Λ q⟩
  rw [toUnitaryCLM_apply, TauCeti.ProjValMeasure.pvmUnitaryGroup_apply,
    LinearPMap.integral_realSpectralPVM_eigenbasis (isSelfAdjoint_diagBasisOp e Λ) e heig]
  simp [TauCeti.ProjValMeasure.expISymbol_apply]

private theorem eq_diagBasisOp_of_eigenvectors {A : SpinBosonH →ₗ.[ℂ] SpinBosonH}
    (hA : IsSelfAdjoint A) (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH) {Λ : Fin 2 × ℕ → ℝ}
    (he : ∀ p, ∃ h : e p ∈ A.domain, A ⟨e p, h⟩ = (Λ p : ℂ) • e p) :
    A = diagBasisOp e Λ := by
  have hpvm : A.realSpectralPVM hA =
      (diagBasisOp e Λ).realSpectralPVM (isSelfAdjoint_diagBasisOp e Λ) := by
    rw [LinearPMap.realSpectralPVM_eq_eigenbasisPVM hA e he, realSpectralPVM_diagBasisOp]
  rw [← LinearPMap.stoneGenerator_pvmUnitaryGroup_realSpectralPVM hA,
    ← LinearPMap.stoneGenerator_pvmUnitaryGroup_realSpectralPVM (isSelfAdjoint_diagBasisOp e Λ)]
  simp_rw [hpvm]

private theorem tendsto_fin2_prod_range_jc :
    Tendsto (fun N : ℕ ↦ (Finset.univ ×ˢ Finset.range N : Finset (Fin 2 × ℕ))) atTop atTop := by
  rw [tendsto_atTop_atTop]; intro s
  refine ⟨(s.sup Prod.snd) + 1, fun N hN p hp ↦ ?_⟩
  simp only [Finset.mem_product, Finset.mem_univ, Finset.mem_range, true_and]
  exact Nat.lt_of_le_of_lt (Finset.le_sup (f := Prod.snd) hp)
    (Nat.lt_of_lt_of_le (Nat.lt_succ_self _) hN)

theorem liftCorePMap_le_diagBasisOp_of_inner
    (T : SpinBosonCore →ₗ[ℂ] SpinBosonCore)
    (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH) (Λ : Fin 2 × ℕ → ℝ)
    (hcoord : ∀ (Φ : SpinBosonCore) (p : Fin 2 × ℕ),
      ⟪e p, coreToHilbert (T Φ)⟫_ℂ = (Λ p : ℂ) * ⟪e p, coreToHilbert Φ⟫_ℂ) :
    liftCorePMap T ≤ diagBasisOp e Λ := by
  have hdom : ∀ Ψ ∈ (liftCorePMap T).domain, Ψ ∈ (diagBasisOp e Λ).domain := by
    rintro _ ⟨Φ, rfl⟩
    rw [mem_diagBasisOp_domain_iff]
    refine (e.hasSum_norm_sq_inner (coreToHilbert (T Φ))).summable.congr fun p ↦ ?_
    simp only [hcoord Φ p, norm_mul, Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  obtain ⟨Φ, hΦ⟩ := (mem_schwartzCore_iff (x : SpinBosonH)).mp x.2
  have hx : x = ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩ := Subtype.ext hΦ.symm
  have hy : y = ⟨coreToHilbert Φ, hdom _ (hΦ ▸ x.2)⟩ := Subtype.ext (hxy.symm.trans hΦ.symm)
  rw [hx, hy, liftCorePMap_coreToHilbert]
  apply e.repr.injective; ext p
  rw [e.repr_apply_apply, e.repr_apply_apply, hcoord Φ p, inner_basis_diagBasisOp]

theorem closure_liftCorePMap_eq_diagBasisOp
    (e : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH) (ec : Fin 2 × ℕ → SpinBosonCore)
    (hec : ∀ p, coreToHilbert (ec p) = e p)
    (T : SpinBosonCore →ₗ[ℂ] SpinBosonCore) (Λ : Fin 2 × ℕ → ℝ)
    (hle : liftCorePMap T ≤ diagBasisOp e Λ) :
    (liftCorePMap T).closure = diagBasisOp e Λ := by
  set A := diagBasisOp e Λ
  have hA : IsSelfAdjoint A := isSelfAdjoint_diagBasisOp e Λ
  have hc : (liftCorePMap T).IsClosable :=
    LinearPMap.isClosable_iff_exists_closed_extension.mpr ⟨A, hA.isClosed, hle⟩
  refine le_antisymm
    (by simpa only [hA.isClosed.closure_eq] using hA.isClosed.isClosable.closure_mono hle) ?_
  have hmem_cl : ∀ Ψ : A.domain, ((Ψ : SpinBosonH), A Ψ) ∈ ((liftCorePMap T).closure).graph := by
    intro Ψ
    rw [← SetLike.mem_coe, ← hc.graph_closure_eq_closure_graph, Submodule.topologicalClosure_coe]
    let Φ : ℕ → SpinBosonCore := fun N ↦ ∑ p ∈ (Finset.univ ×ˢ Finset.range N : Finset _),
      ⟪e p, (Ψ : SpinBosonH)⟫_ℂ • ec p
    have hfst : Tendsto (fun N : ℕ ↦ coreToHilbert (Φ N)) atTop (𝓝 (Ψ : SpinBosonH)) := by
      refine ((e.hasSum_repr (Ψ : SpinBosonH)).comp tendsto_fin2_prod_range_jc).congr fun N ↦ ?_
      simp only [Function.comp_apply, Φ, map_sum, map_smul, hec, e.repr_apply_apply]
    have hsnd : Tendsto (fun N : ℕ ↦ coreToHilbert (T (Φ N))) atTop (𝓝 (A Ψ)) := by
      refine ((e.hasSum_repr (A Ψ)).comp tendsto_fin2_prod_range_jc).congr fun N ↦ ?_
      simp only [Function.comp_apply, Φ, map_sum, map_smul]
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      have hfp : coreToHilbert (T (ec p)) = (Λ p : ℂ) • e p := by
        have hmem : e p ∈ (liftCorePMap T).domain := by
          rw [← hec p]; exact coreToHilbert_mem_schwartzCore (ec p)
        have hl : coreToHilbert (T (ec p)) = A ⟨e p, hle.1 hmem⟩ := by
          rw [← liftCorePMap_coreToHilbert T (ec p)]
          exact hle.2 (hec p)
        exact hl.trans (diagBasisOp_basis e Λ p)
      rw [hfp, e.repr_apply_apply, inner_basis_diagBasisOp, smul_smul, mul_comm]
    refine mem_closure_of_tendsto (hfst.prodMk_nhds hsnd) (Eventually.of_forall fun N ↦ ?_)
    rw [SetLike.mem_coe, (liftCorePMap T).mem_graph_iff]
    exact ⟨⟨coreToHilbert (Φ N), coreToHilbert_mem_schwartzCore (Φ N)⟩, rfl,
      liftCorePMap_coreToHilbert T (Φ N)⟩
  have hdom : A.domain ≤ (liftCorePMap T).closure.domain := fun x hx ↦ by
    obtain ⟨y, hy1, _⟩ := ((liftCorePMap T).closure.mem_graph_iff).mp (hmem_cl ⟨x, hx⟩)
    dsimp only at hy1; exact hy1 ▸ y.2
  refine ⟨hdom, fun x y hxy ↦ ?_⟩
  obtain ⟨z, hz1, hz2⟩ := ((liftCorePMap T).closure.mem_graph_iff).mp (hmem_cl x)
  dsimp only at hz1 hz2; rw [← hz2, Subtype.ext (hz1.trans hxy)]

/-- Product-rule differentiation of `t ↦ U t (f t)` for an abstract unitary strongly continuous
group `U` without `TensorProduct` instance diamonds. -/
private theorem isUnitary_hasDerivAt_apply_fun_aux
    {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    (U : TauCeti.Semigroups.StronglyContinuousGroup H) (hU : U.IsUnitary)
    {f : ℝ → H} {f' : H} {s : ℝ} (hf : HasDerivAt f f' s) (hs : f s ∈ U.domain) :
    HasDerivAt (fun t : ℝ ↦ U t (f t))
      (U s (U.generator ⟨f s, U.generator_domain ▸ hs⟩ + f')) s := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hm (t : ℝ) : ∀ (z : ℝ) (x : H), U t (z • x) = z • U t x := fun z x ↦ by
    rw [← algebraMap_smul ℂ z x, hU.map_smul, algebraMap_smul]
  have heq : slope (fun t : ℝ ↦ U t (f t)) s = fun t : ℝ ↦
      U t (slope f s t - f') + U t f' + slope (fun r : ℝ ↦ U r (f s)) s t := by
    ext t
    rw [slope_def_module, slope_def_module, slope_def_module, ← (U t).map_add, sub_add_cancel,
      hm t, (U t).map_sub, ← smul_add, sub_add_sub_cancel]
  rw [heq, show U s (U.generator ⟨f s, U.generator_domain ▸ hs⟩ + f') =
      0 + U s f' + U s (U.generator ⟨f s, U.generator_domain ▸ hs⟩) by
    rw [map_add, zero_add, add_comm]]
  have h1 : Tendsto (fun t : ℝ ↦ U t (slope f s t - f')) (𝓝[≠] s) (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have hnorm : (fun t : ℝ ↦ ‖U t (slope f s t - f')‖) =
        fun t : ℝ ↦ ‖slope f s t - f'‖ := funext fun t ↦ hU.norm_map t _
    rw [hnorm, ← tendsto_zero_iff_norm_tendsto_zero]
    simpa [sub_self] using (hasDerivAt_iff_tendsto_slope.mp hf).sub_const f'
  have h2 : Tendsto (fun t : ℝ ↦ U t f') (𝓝[≠] s) (𝓝 (U s f')) :=
    (U.continuous_orbit f').continuousAt.continuousWithinAt
  have h3 : Tendsto (slope (fun r : ℝ ↦ U r (f s)) s) (𝓝[≠] s)
      (𝓝 (U s (U.generator ⟨f s, U.generator_domain ▸ hs⟩))) := by
    simpa only using hasDerivAt_iff_tendsto_slope.mp (U.hasDerivAt ⟨f s, hs⟩ s)
  exact (h1.add h2).add h3

/-- Product-rule differentiation of `t ↦ U t (f t)` for a unitary strongly continuous group
`U` and a differentiable trajectory `f` with `f s ∈ U.domain`. -/
theorem isUnitary_hasDerivAt_apply_fun
    (U : TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH) (hU : U.IsUnitary)
    {f : ℝ → SpinBosonH} {f' : SpinBosonH} {s : ℝ} (hf : HasDerivAt f f' s)
    (hs : f s ∈ U.domain) :
    HasDerivAt (fun t : ℝ ↦ U t (f t))
      (U s (U.generator ⟨f s, U.generator_domain ▸ hs⟩ + f')) s :=
  isUnitary_hasDerivAt_apply_fun_aux U hU hf hs

theorem toUnitaryCLM_hasDerivAt_apply_fun
    (U : TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH) (hU : U.IsUnitary)
    {f : ℝ → SpinBosonH} {f' : SpinBosonH} {s : ℝ} (hf : HasDerivAt f f' s)
    (hs : f s ∈ U.domain) :
    HasDerivAt (fun t : ℝ ↦ toUnitaryCLM U hU t (f t))
      (toUnitaryCLM U hU s (U.generator ⟨f s, U.generator_domain ▸ hs⟩ + f')) s := by
  simpa only [toUnitaryCLM_apply] using isUnitary_hasDerivAt_apply_fun U hU hf hs

private theorem mem_pvmUnitaryGroup_domain_of_selfAdjoint {A : SpinBosonH →ₗ.[ℂ] SpinBosonH}
    (hA : IsSelfAdjoint A) {x : SpinBosonH} (hx : x ∈ A.domain) :
    x ∈ (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA)).domain := by
  let U := TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA)
  have hU := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (A.realSpectralPVM hA)
  rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU,
    LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM hA, LinearPMap.smul_domain]
  exact hx

theorem pvmUnitaryGroup_mem_domain {A : SpinBosonH →ₗ.[ℂ] SpinBosonH} (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA))
      (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) t (x : SpinBosonH) ∈ A.domain := by
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA)
  have hU := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (A.realSpectralPVM hA)
  have hmem :=
    U.map_mem_domain ⟨(x : SpinBosonH), mem_pvmUnitaryGroup_domain_of_selfAdjoint hA x.2⟩ t
  rw [← U.mem_complexDomain_iff hU, ← U.complexGenerator_domain hU,
    LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM hA, LinearPMap.smul_domain] at hmem
  simpa only [toUnitaryCLM_apply] using hmem

theorem apply_pvmUnitaryGroup {A : SpinBosonH →ₗ.[ℂ] SpinBosonH} (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    A ⟨toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA))
        (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) t (x : SpinBosonH),
      pvmUnitaryGroup_mem_domain hA t x⟩ =
      toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA))
        (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) t (A x) := by
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA)
  have hU := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (A.realSpectralPVM hA)
  have hxU := mem_pvmUnitaryGroup_domain_of_selfAdjoint hA x.2
  have hgen : U.complexGenerator hU = Complex.I • A :=
    LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM hA
  have hmap := U.generator_map ⟨(x : SpinBosonH), hxU⟩ t
  have hgen_eval : ∀ (y : A.domain) (hy : (y : SpinBosonH) ∈ U.generator.domain),
      U.generator ⟨(y : SpinBosonH), hy⟩ = Complex.I • A y := by
    intro y hy
    have hyc : (y : SpinBosonH) ∈ (U.complexGenerator hU).domain := by
      rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU, ← U.generator_domain]
      exact hy
    have h1 : U.generator ⟨(y : SpinBosonH), hy⟩ = U.complexGenerator hU ⟨(y : SpinBosonH), hyc⟩ :=
      (U.complexGenerator_apply hU ⟨(y : SpinBosonH), hyc⟩).symm
    have hyI : (y : SpinBosonH) ∈ (Complex.I • A).domain := by
      rw [LinearPMap.smul_domain]; exact y.2
    have h2 : U.complexGenerator hU ⟨(y : SpinBosonH), hyc⟩ =
        (Complex.I • A) ⟨(y : SpinBosonH), hyI⟩ :=
      LinearPMap.congr_fun hgen hyc hyI
    rw [h1, h2, LinearPMap.smul_apply]
    congr 2
  have hx_gen : toUnitaryCLM U hU t (x : SpinBosonH) ∈ U.generator.domain := by
    rw [U.generator_domain, toUnitaryCLM_apply]; exact U.map_mem_domain ⟨(x : SpinBosonH), hxU⟩ t
  have hsub : (⟨toUnitaryCLM U hU t (x : SpinBosonH), hx_gen⟩ : U.generator.domain) =
      ⟨U t (x : SpinBosonH), U.generator_domain ▸ U.map_mem_domain ⟨(x : SpinBosonH), hxU⟩ t⟩ :=
    Subtype.ext (toUnitaryCLM_apply U hU t (x : SpinBosonH))
  have hLHS : U.generator ⟨U t (x : SpinBosonH),
        U.generator_domain ▸ U.map_mem_domain ⟨(x : SpinBosonH), hxU⟩ t⟩ =
      Complex.I • A ⟨toUnitaryCLM U hU t (x : SpinBosonH), pvmUnitaryGroup_mem_domain hA t x⟩ := by
    rw [← hsub]
    exact hgen_eval ⟨toUnitaryCLM U hU t (x : SpinBosonH), pvmUnitaryGroup_mem_domain hA t x⟩ hx_gen
  have hRHS : U t (U.generator ⟨(x : SpinBosonH), U.generator_domain ▸ hxU⟩) =
      Complex.I • toUnitaryCLM U hU t (A x) := by
    rw [hgen_eval x (U.generator_domain ▸ hxU), toUnitaryCLM_apply, hU.map_smul]
  rw [hLHS, hRHS] at hmap
  exact smul_right_injective SpinBosonH Complex.I_ne_zero hmap

private theorem hasDerivAt_comp_real {f : ℝ → SpinBosonH} {g : ℝ → ℝ} {f' : SpinBosonH}
    {g' t : ℝ} (hf : HasDerivAt f f' (g t)) (hg : HasDerivAt g g' t) :
    HasDerivAt (fun s : ℝ ↦ f (g s)) (g' • f') t := by
  simpa [Function.comp_def, ContinuousLinearMap.smulRight_apply] using
    (hf.hasFDerivAt.comp t hg.hasFDerivAt).hasDerivAt

theorem pvmUnitaryGroup_hasDerivAt {A : SpinBosonH →ₗ.[ℂ] SpinBosonH} (hA : IsSelfAdjoint A)
    (t : ℝ) (x : A.domain) :
    HasDerivAt
      (fun s : ℝ ↦
        toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA))
          (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-s) (x : SpinBosonH))
      ((-Complex.I) •
        toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA))
          (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-t) (A x)) t := by
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA)
  have hU := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (A.realSpectralPVM hA)
  have hxU := mem_pvmUnitaryGroup_domain_of_selfAdjoint hA x.2
  have hdU := hasDerivAt_comp_real (U.hasDerivAt ⟨(x : SpinBosonH), hxU⟩ (-t)) (hasDerivAt_neg t)
  have hxc : (x : SpinBosonH) ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]; exact hxU
  have hxI : (x : SpinBosonH) ∈ (Complex.I • A).domain := by
    rw [LinearPMap.smul_domain]; exact x.2
  have hgen_x : U.generator ⟨(x : SpinBosonH), U.generator_domain ▸ hxU⟩ = Complex.I • A x := by
    rw [← U.complexGenerator_apply hU ⟨(x : SpinBosonH), hxc⟩,
      LinearPMap.congr_fun (LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM hA) hxc hxI,
      LinearPMap.smul_apply]
    congr 2
  rw [hgen_x, hU.map_smul, neg_one_smul, ← neg_smul] at hdU
  simpa only [toUnitaryCLM_apply] using hdU

theorem pvmUnitaryGroup_hasDerivAt_apply_fun {A : SpinBosonH →ₗ.[ℂ] SpinBosonH}
    (hA : IsSelfAdjoint A) {f : ℝ → SpinBosonH} {f' : SpinBosonH} {t : ℝ}
    (hf : HasDerivAt f f' t) (ht : f t ∈ A.domain) :
    HasDerivAt
      (fun s : ℝ ↦
        toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA))
          (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-s) (f s))
      (toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA))
        (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-t)
        ((-Complex.I) • A ⟨f t, ht⟩ + f')) t := by
  set U := TauCeti.ProjValMeasure.pvmUnitaryGroup (A.realSpectralPVM hA)
  have hU := TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup (A.realSpectralPVM hA)
  have htU := mem_pvmUnitaryGroup_domain_of_selfAdjoint hA ht
  have hftc : f t ∈ (U.complexGenerator hU).domain := by
    rw [U.complexGenerator_domain hU, U.mem_complexDomain_iff hU]; exact htU
  have hftI : f t ∈ (Complex.I • A).domain := by
    rw [LinearPMap.smul_domain]; exact ht
  have hgen_ft : U.generator ⟨f t, U.generator_domain ▸ htU⟩ = Complex.I • A ⟨f t, ht⟩ := by
    rw [← U.complexGenerator_apply hU ⟨f t, hftc⟩,
      LinearPMap.congr_fun (LinearPMap.complexGenerator_pvmUnitaryGroup_realSpectralPVM hA)
        hftc hftI, LinearPMap.smul_apply]
  have href := isUnitary_hasDerivAt_apply_fun U.reflect hU.reflect hf (U.reflect_domain ▸ htU)
  have href_gen : U.reflect.generator ⟨f t, U.reflect.generator_domain ▸ (U.reflect_domain ▸ htU)⟩ =
      (-Complex.I) • A ⟨f t, ht⟩ := by
    have heq : U.reflect.generator ⟨f t, U.reflect.generator_domain ▸ (U.reflect_domain ▸ htU)⟩ =
        (-U.generator) ⟨f t, by rw [← U.reflect_generator]; exact U.reflect.generator_domain ▸
          (U.reflect_domain ▸ htU)⟩ :=
      LinearPMap.congr_fun U.reflect_generator _ _
    rw [heq, LinearPMap.neg_apply, hgen_ft, neg_smul]
  rw [href_gen] at href
  simpa only [TauCeti.Semigroups.StronglyContinuousGroup.reflect_apply, toUnitaryCLM_apply]
    using href

/-! ### 2. Exact 2×2 Jaynes–Cummings Orthonormal Eigenbasis -/

/-- Spectral splitting radius `r_n(λ, Δ) = √(λ² (n + 1) + (Δ / 2)²)` in the `n`-th
Jaynes–Cummings 2×2 block. -/
noncomputable def jcEigRad (lam Δ : ℝ) (n : ℕ) : ℝ :=
  Real.sqrt (lam ^ 2 * ((n : ℝ) + 1) + (Δ / 2) ^ 2)

theorem jcEigRad_def (lam Δ : ℝ) (n : ℕ) :
    jcEigRad lam Δ n = Real.sqrt (lam ^ 2 * ((n : ℝ) + 1) + (Δ / 2) ^ 2) := by
  rfl

theorem jcEigRad_nonneg (lam Δ : ℝ) (n : ℕ) : 0 ≤ jcEigRad lam Δ n :=
  Real.sqrt_nonneg _

theorem jcEigRad_sq (lam Δ : ℝ) (n : ℕ) :
    (jcEigRad lam Δ n) ^ 2 = lam ^ 2 * ((n : ℝ) + 1) + (Δ / 2) ^ 2 := by
  rw [jcEigRad_def, Real.sq_sqrt (by positivity)]

/-- Normalized eigenvector coefficients `(c₀, c₁)` for the positive-eigenvalue state in the
`n`-th 2×2 Jaynes–Cummings block, smoothly choosing the numerically stable branch. -/
noncomputable def jcBlockCoeff (lam Δ : ℝ) (n : ℕ) : ℝ × ℝ :=
  let α : ℝ := Δ / 2
  let β : ℝ := lam * Real.sqrt ((n : ℝ) + 1)
  let r : ℝ := jcEigRad lam Δ n
  if r = 0 then (1, 0)
  else if 0 ≤ α then
    ((α + r) / Real.sqrt (2 * r * (r + α)), β / Real.sqrt (2 * r * (r + α)))
  else
    (β / Real.sqrt (2 * r * (r - α)), (r - α) / Real.sqrt (2 * r * (r - α)))

private theorem jcBlockCoeff_hr2 (lam Δ : ℝ) (n : ℕ) :
    (jcEigRad lam Δ n) ^ 2 = (lam * Real.sqrt ((n : ℝ) + 1)) ^ 2 + (Δ / 2) ^ 2 := by
  rw [jcEigRad_sq, mul_pow, Real.sq_sqrt (by positivity)]

theorem jcBlockCoeff_norm_sq (lam Δ : ℝ) (n : ℕ) :
    (jcBlockCoeff lam Δ n).1 ^ 2 + (jcBlockCoeff lam Δ n).2 ^ 2 = 1 := by
  dsimp only [jcBlockCoeff]
  set α : ℝ := Δ / 2; set β : ℝ := lam * Real.sqrt ((n : ℝ) + 1); set r : ℝ := jcEigRad lam Δ n
  have hr2 : r ^ 2 = β ^ 2 + α ^ 2 := jcBlockCoeff_hr2 lam Δ n
  by_cases hr : r = 0
  · simp [hr]
  · have hrpos : 0 < r := lt_of_le_of_ne (jcEigRad_nonneg lam Δ n) (Ne.symm hr)
    by_cases hα : 0 ≤ α
    · have hden : 0 < 2 * r * (r + α) := by positivity
      have hdpos : 0 < Real.sqrt (2 * r * (r + α)) := Real.sqrt_pos.mpr hden
      simp only [hr, ↓reduceIte, hα, div_pow]
      rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hdpos.ne'), Real.sq_sqrt hden.le]
      linear_combination -hr2
    · have hαneg : α < 0 := lt_of_not_ge hα
      have hden : 0 < 2 * r * (r - α) := by nlinarith
      have hdpos : 0 < Real.sqrt (2 * r * (r - α)) := Real.sqrt_pos.mpr hden
      simp only [hr, ↓reduceIte, hα, div_pow]
      rw [← add_div, div_eq_one_iff_eq (pow_ne_zero 2 hdpos.ne'), Real.sq_sqrt hden.le]
      linear_combination -hr2

theorem jcBlockCoeff_eig_pos_fst (lam Δ : ℝ) (n : ℕ) :
    (Δ / 2) * (jcBlockCoeff lam Δ n).1 +
        (lam * Real.sqrt ((n : ℝ) + 1)) * (jcBlockCoeff lam Δ n).2 =
      jcEigRad lam Δ n * (jcBlockCoeff lam Δ n).1 := by
  dsimp only [jcBlockCoeff]
  set α : ℝ := Δ / 2; set β : ℝ := lam * Real.sqrt ((n : ℝ) + 1); set r : ℝ := jcEigRad lam Δ n
  have hr2 : r ^ 2 = β ^ 2 + α ^ 2 := jcBlockCoeff_hr2 lam Δ n
  by_cases hr : r = 0
  · have hα0 : α = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    simp [hr, hα0]
  · have hrpos : 0 < r := lt_of_le_of_ne (jcEigRad_nonneg lam Δ n) (Ne.symm hr)
    by_cases hα : 0 ≤ α
    · have hdne : Real.sqrt (2 * r * (r + α)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      simp only [hr, ↓reduceIte, hα]; field_simp [hdne]; linear_combination -hr2
    · have hαneg : α < 0 := lt_of_not_ge hα
      have hdne : Real.sqrt (2 * r * (r - α)) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
      simp only [hr, ↓reduceIte, hα]; field_simp [hdne]; ring

theorem jcBlockCoeff_eig_pos_snd (lam Δ : ℝ) (n : ℕ) :
    (lam * Real.sqrt ((n : ℝ) + 1)) * (jcBlockCoeff lam Δ n).1 -
        (Δ / 2) * (jcBlockCoeff lam Δ n).2 =
      jcEigRad lam Δ n * (jcBlockCoeff lam Δ n).2 := by
  dsimp only [jcBlockCoeff]
  set α : ℝ := Δ / 2; set β : ℝ := lam * Real.sqrt ((n : ℝ) + 1); set r : ℝ := jcEigRad lam Δ n
  have hr2 : r ^ 2 = β ^ 2 + α ^ 2 := jcBlockCoeff_hr2 lam Δ n
  by_cases hr : r = 0
  · have hβ0 : β = 0 := by nlinarith [sq_nonneg α, sq_nonneg β]
    simp [hr, hβ0]
  · have hrpos : 0 < r := lt_of_le_of_ne (jcEigRad_nonneg lam Δ n) (Ne.symm hr)
    by_cases hα : 0 ≤ α
    · have hdne : Real.sqrt (2 * r * (r + α)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      simp only [hr, ↓reduceIte, hα]; field_simp [hdne]; ring
    · have hαneg : α < 0 := lt_of_not_ge hα
      have hdne : Real.sqrt (2 * r * (r - α)) ≠ 0 := (Real.sqrt_pos.mpr (by nlinarith)).ne'
      simp only [hr, ↓reduceIte, hα]; field_simp [hdne]; linear_combination -hr2

theorem jcBlockCoeff_eig_neg_fst (lam Δ : ℝ) (n : ℕ) :
    (Δ / 2) * (-(jcBlockCoeff lam Δ n).2) +
        (lam * Real.sqrt ((n : ℝ) + 1)) * (jcBlockCoeff lam Δ n).1 =
      -(jcEigRad lam Δ n) * (-(jcBlockCoeff lam Δ n).2) := by
  linarith [jcBlockCoeff_eig_pos_snd lam Δ n]

theorem jcBlockCoeff_eig_neg_snd (lam Δ : ℝ) (n : ℕ) :
    (lam * Real.sqrt ((n : ℝ) + 1)) * (-(jcBlockCoeff lam Δ n).2) -
        (Δ / 2) * (jcBlockCoeff lam Δ n).1 =
      -(jcEigRad lam Δ n) * (jcBlockCoeff lam Δ n).1 := by
  linarith [jcBlockCoeff_eig_pos_fst lam Δ n]

/-- Exact orthonormal eigenbasis of `H₂(λ, Δ)` inside `SpinBosonCore` (`ℂ² ⊗ 𝓢(ℝ, ℂ)`). -/
noncomputable def jcCore (lam Δ : ℝ) (p : Fin 2 × ℕ) : SpinBosonCore :=
  if p.1 = 0 then
    let c := jcBlockCoeff lam Δ p.2
    (c.1 : ℂ) • fockCore 0 p.2 + (c.2 : ℂ) • fockCore 1 (p.2 + 1)
  else
    match p.2 with
    | 0 => fockCore 1 0
    | n + 1 =>
        let c := jcBlockCoeff lam Δ n
        ((-c.2 : ℝ) : ℂ) • fockCore 0 n + (c.1 : ℂ) • fockCore 1 (n + 1)

theorem jcCore_zero (lam Δ : ℝ) (n : ℕ) :
    jcCore lam Δ (0, n) =
      ((jcBlockCoeff lam Δ n).1 : ℂ) • fockCore 0 n +
        ((jcBlockCoeff lam Δ n).2 : ℂ) • fockCore 1 (n + 1) := by
  simp [jcCore]

theorem jcCore_one_zero (lam Δ : ℝ) : jcCore lam Δ (1, 0) = fockCore 1 0 := by
  simp [jcCore]

theorem jcCore_one_succ (lam Δ : ℝ) (n : ℕ) :
    jcCore lam Δ (1, n + 1) =
      ((-(jcBlockCoeff lam Δ n).2 : ℝ) : ℂ) • fockCore 0 n +
        ((jcBlockCoeff lam Δ n).1 : ℂ) • fockCore 1 (n + 1) := by
  simp [jcCore]

/-- Exact orthonormal Jaynes–Cummings eigenstate `jcState lam Δ p` in `SpinBosonH`. -/
noncomputable def jcState (lam Δ : ℝ) (p : Fin 2 × ℕ) : SpinBosonH :=
  coreToHilbert (jcCore lam Δ p)

theorem jcState_def (lam Δ : ℝ) (p : Fin 2 × ℕ) :
    jcState lam Δ p = coreToHilbert (jcCore lam Δ p) := by
  rfl

theorem jcState_zero (lam Δ : ℝ) (n : ℕ) :
    jcState lam Δ (0, n) =
      ((jcBlockCoeff lam Δ n).1 : ℂ) • fockState 0 n +
        ((jcBlockCoeff lam Δ n).2 : ℂ) • fockState 1 (n + 1) := by
  rw [jcState_def, jcCore_zero, map_add, map_smul, map_smul, coreToHilbert_fockCore,
    coreToHilbert_fockCore]

theorem jcState_one_zero (lam Δ : ℝ) : jcState lam Δ (1, 0) = fockState 1 0 := by
  rw [jcState_def, jcCore_one_zero, coreToHilbert_fockCore]

theorem jcState_one_succ (lam Δ : ℝ) (n : ℕ) :
    jcState lam Δ (1, n + 1) =
      ((-(jcBlockCoeff lam Δ n).2 : ℝ) : ℂ) • fockState 0 n +
        ((jcBlockCoeff lam Δ n).1 : ℂ) • fockState 1 (n + 1) := by
  rw [jcState_def, jcCore_one_succ, map_add, map_smul, map_smul, coreToHilbert_fockCore,
    coreToHilbert_fockCore]

private theorem inner_fockState_eq_ite (j₁ j₂ : Fin 2) (n₁ n₂ : ℕ) :
    ⟪fockState j₁ n₁, fockState j₂ n₂⟫_ℂ = if j₁ = j₂ ∧ n₁ = n₂ then 1 else 0 := by
  have h := (orthonormal_iff_ite.mp orthonormal_fockState) (j₁, n₁) (j₂, n₂)
  simpa [Prod.mk.injEq] using h

private theorem inner_fockState_same_zero (a b : ℕ) :
    ⟪fockState 0 a, fockState 0 b⟫_ℂ = if a = b then 1 else 0 := by
  rw [inner_fockState_eq_ite]; simp

private theorem inner_fockState_same_one (a b : ℕ) :
    ⟪fockState 1 a, fockState 1 b⟫_ℂ = if a = b then 1 else 0 := by
  rw [inner_fockState_eq_ite]; simp

private theorem inner_fockState_zero_one (a b : ℕ) : ⟪fockState 0 a, fockState 1 b⟫_ℂ = 0 := by
  rw [inner_fockState_eq_ite]; simp

private theorem inner_fockState_one_zero (a b : ℕ) : ⟪fockState 1 a, fockState 0 b⟫_ℂ = 0 := by
  rw [inner_fockState_eq_ite]; simp

theorem inner_jcState (lam Δ : ℝ) (p q : Fin 2 × ℕ) :
    ⟪jcState lam Δ p, jcState lam Δ q⟫_ℂ = if p = q then 1 else 0 := by
  rcases p with ⟨jp, np⟩; rcases q with ⟨jq, nq⟩
  rcases (by fin_cases jp <;> simp : jp = 0 ∨ jp = 1) with rfl | rfl <;>
    rcases (by fin_cases jq <;> simp : jq = 0 ∨ jq = 1) with rfl | rfl
  · rw [jcState_zero, jcState_zero, inner_add_left, inner_add_right, inner_add_right]
    simp only [spinBoson_inner_smul_left, spinBoson_inner_smul_right, Complex.conj_ofReal,
      inner_fockState_same_zero, inner_fockState_same_one, inner_fockState_zero_one,
      inner_fockState_one_zero, mul_zero, add_zero, zero_add, Nat.add_right_cancel_iff]
    by_cases h : np = nq
    · subst h; simp only [↓reduceIte, mul_one]
      have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_norm_sq lam Δ np)
      push_cast at h1; linear_combination h1
    · simp [h]
  · rcases nq with _ | m
    · rw [jcState_zero, jcState_one_zero, inner_add_left, spinBoson_inner_smul_left,
        spinBoson_inner_smul_left, inner_fockState_zero_one, inner_fockState_same_one]; simp
    · rw [jcState_zero, jcState_one_succ, inner_add_left, inner_add_right, inner_add_right]
      simp only [spinBoson_inner_smul_left, spinBoson_inner_smul_right, Complex.conj_ofReal,
        inner_fockState_same_zero, inner_fockState_same_one, inner_fockState_zero_one,
        inner_fockState_one_zero, mul_zero, add_zero, zero_add, Nat.add_right_cancel_iff]
      by_cases h : np = m
      · subst h
        simp only [↓reduceIte, mul_one, Prod.mk.injEq, zero_ne_one, false_and]
        push_cast; ring
      · simp [h]
  · rcases np with _ | m
    · rw [jcState_one_zero, jcState_zero, inner_add_right, spinBoson_inner_smul_right,
        spinBoson_inner_smul_right, inner_fockState_one_zero, inner_fockState_same_one]; simp
    · rw [jcState_one_succ, jcState_zero, inner_add_left, inner_add_right, inner_add_right]
      simp only [spinBoson_inner_smul_left, spinBoson_inner_smul_right, Complex.conj_ofReal,
        inner_fockState_same_zero, inner_fockState_same_one, inner_fockState_zero_one,
        inner_fockState_one_zero, mul_zero, add_zero, zero_add, Nat.add_right_cancel_iff]
      by_cases h : m = nq
      · subst h
        simp only [↓reduceIte, mul_one, Prod.mk.injEq, one_ne_zero, false_and]
        push_cast; ring
      · simp [h]
  · rcases np with _ | m <;> rcases nq with _ | k
    · rw [jcState_one_zero, inner_fockState_same_one]; simp
    · rw [jcState_one_zero, jcState_one_succ, inner_add_right, spinBoson_inner_smul_right,
        spinBoson_inner_smul_right, inner_fockState_one_zero, inner_fockState_same_one]; simp
    · rw [jcState_one_succ, jcState_one_zero, inner_add_left, spinBoson_inner_smul_left,
        spinBoson_inner_smul_left, inner_fockState_zero_one, inner_fockState_same_one]; simp
    · rw [jcState_one_succ, jcState_one_succ, inner_add_left, inner_add_right, inner_add_right]
      simp only [spinBoson_inner_smul_left, spinBoson_inner_smul_right, Complex.conj_ofReal,
        inner_fockState_same_zero, inner_fockState_same_one, inner_fockState_zero_one,
        inner_fockState_one_zero, mul_zero, add_zero, zero_add, Nat.add_right_cancel_iff]
      by_cases h : m = k
      · subst h; simp only [↓reduceIte, mul_one]
        have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_norm_sq lam Δ m)
        push_cast at h1 ⊢; linear_combination h1
      · simp [h]

theorem orthonormal_jcState (lam Δ : ℝ) : Orthonormal ℂ (jcState lam Δ) :=
  orthonormal_iff_ite.mpr (inner_jcState lam Δ)

@[simp] theorem norm_jcState (lam Δ : ℝ) (p : Fin 2 × ℕ) : ‖jcState lam Δ p‖ = 1 :=
  (orthonormal_jcState lam Δ).1 p

theorem fockState_zero_eq_jcState (lam Δ : ℝ) (n : ℕ) :
    fockState 0 n =
      ((jcBlockCoeff lam Δ n).1 : ℂ) • jcState lam Δ (0, n) +
        ((-(jcBlockCoeff lam Δ n).2 : ℝ) : ℂ) • jcState lam Δ (1, n + 1) := by
  symm; rw [jcState_zero, jcState_one_succ]
  have h1 : ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_norm_sq lam Δ n)
    push_cast at h ⊢; exact h
  calc _ = (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2) •
          fockState 0 n + (0 : ℂ) • fockState 1 (n + 1) := by push_cast; module
    _ = fockState 0 n := by rw [h1, one_smul, zero_smul, add_zero]

theorem fockState_one_succ_eq_jcState (lam Δ : ℝ) (n : ℕ) :
    fockState 1 (n + 1) =
      ((jcBlockCoeff lam Δ n).2 : ℂ) • jcState lam Δ (0, n) +
        ((jcBlockCoeff lam Δ n).1 : ℂ) • jcState lam Δ (1, n + 1) := by
  symm; rw [jcState_zero, jcState_one_succ]
  have h1 : ((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2 = 1 := by
    have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_norm_sq lam Δ n)
    push_cast at h ⊢; exact h
  calc _ = (0 : ℂ) • fockState 0 n +
          (((jcBlockCoeff lam Δ n).1 : ℂ) ^ 2 + ((jcBlockCoeff lam Δ n).2 : ℂ) ^ 2) •
          fockState 1 (n + 1) := by push_cast; module
    _ = fockState 1 (n + 1) := by rw [h1, zero_smul, one_smul, zero_add]

theorem fockState_one_zero_eq_jcState (lam Δ : ℝ) :
    fockState 1 0 = jcState lam Δ (1, 0) :=
  (jcState_one_zero lam Δ).symm

/-- Exact orthonormal Jaynes–Cummings Hilbert basis of `SpinBosonH`. -/
noncomputable def jcHilbertBasis (lam Δ : ℝ) : HilbertBasis (Fin 2 × ℕ) ℂ SpinBosonH :=
  HilbertBasis.mkOfOrthogonalEqBot (orthonormal_jcState lam Δ) <| by
    rw [Submodule.eq_bot_iff]
    intro Ψ hΨ
    have horth : ∀ p : Fin 2 × ℕ, ⟪jcState lam Δ p, Ψ⟫_ℂ = 0 := fun p ↦ by
      have h0 : ⟪Ψ, jcState lam Δ p⟫_ℂ = 0 :=
        (Submodule.mem_orthogonal' _ _).mp hΨ _ (Submodule.subset_span ⟨p, rfl⟩)
      rw [← inner_conj_symm (𝕜 := ℂ) (jcState lam Δ p) Ψ, h0, map_zero]
    apply fockHilbertBasis.repr.injective
    ext ⟨j, n⟩
    rw [map_zero, lp.coeFn_zero, Pi.zero_apply, fockHilbertBasis_repr_apply]
    rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
    · rw [fockState_zero_eq_jcState lam Δ n, inner_add_left, spinBoson_inner_smul_left,
        spinBoson_inner_smul_left, horth (0, n), horth (1, n + 1), mul_zero, mul_zero, add_zero]
    · rcases n with _ | m
      · rw [fockState_one_zero_eq_jcState lam Δ, horth (1, 0)]
      · rw [fockState_one_succ_eq_jcState lam Δ m, inner_add_left, spinBoson_inner_smul_left,
          spinBoson_inner_smul_left, horth (0, m), horth (1, m + 1), mul_zero, mul_zero, add_zero]

@[simp] theorem coe_jcHilbertBasis (lam Δ : ℝ) :
    ⇑(jcHilbertBasis lam Δ) = jcState lam Δ := by
  ext p
  exact HilbertBasis.coe_mkOfOrthogonalEqBot (v := jcState lam Δ) (orthonormal_jcState lam Δ) _ ▸
    rfl

@[simp] theorem jcHilbertBasis_repr_apply (lam Δ : ℝ) (Ψ : SpinBosonH) (p : Fin 2 × ℕ) :
    (jcHilbertBasis lam Δ).repr Ψ p = ⟪jcState lam Δ p, Ψ⟫_ℂ := by
  rw [(jcHilbertBasis lam Δ).repr_apply_apply, coe_jcHilbertBasis]

/-! ### 3. Eigenvalues, `H2Op`, `HRWAOp`, and Simultaneous Diagonalization -/

/-- Eigenvalues of `H₂(λ, Δ)` in the Jaynes–Cummings basis `jcHilbertBasis lam Δ`. -/
noncomputable def h2Eig (lam Δ : ℝ) (p : Fin 2 × ℕ) : ℝ :=
  if p.1 = 0 then jcEigRad lam Δ p.2
  else
    match p.2 with
    | 0 => -Δ / 2
    | n + 1 => -jcEigRad lam Δ n

theorem h2Eig_def (lam Δ : ℝ) :
    h2Eig lam Δ = fun p : Fin 2 × ℕ ↦
      if p.1 = 0 then jcEigRad lam Δ p.2
      else match p.2 with | 0 => -Δ / 2 | n + 1 => -jcEigRad lam Δ n := by
  rfl

@[simp] theorem h2Eig_zero (lam Δ : ℝ) (n : ℕ) :
    h2Eig lam Δ (0, n) = jcEigRad lam Δ n := by simp [h2Eig]
@[simp] theorem h2Eig_one_zero (lam Δ : ℝ) :
    h2Eig lam Δ (1, 0) = -Δ / 2 := by simp [h2Eig]
@[simp] theorem h2Eig_one_succ (lam Δ : ℝ) (n : ℕ) :
    h2Eig lam Δ (1, n + 1) = -jcEigRad lam Δ n := by simp [h2Eig]

/-- Eigenvalues of `H_RWA(λ, ω, Ω)` in the Jaynes–Cummings basis `jcHilbertBasis lam (Ω - ω)`. -/
noncomputable def hrwaEig (lam ω Ω : ℝ) (p : Fin 2 × ℕ) : ℝ :=
  if p.1 = 0 then ω * ((p.2 : ℝ) + 1 / 2) + jcEigRad lam (Ω - ω) p.2
  else
    match p.2 with
    | 0 => -Ω / 2
    | n + 1 => ω * ((n : ℝ) + 1 / 2) - jcEigRad lam (Ω - ω) n

theorem hrwaEig_def (lam ω Ω : ℝ) :
    hrwaEig lam ω Ω = fun p : Fin 2 × ℕ ↦
      if p.1 = 0 then ω * ((p.2 : ℝ) + 1 / 2) + jcEigRad lam (Ω - ω) p.2
      else match p.2 with
        | 0 => -Ω / 2
        | n + 1 => ω * ((n : ℝ) + 1 / 2) - jcEigRad lam (Ω - ω) n := by
  rfl

@[simp] theorem hrwaEig_zero (lam ω Ω : ℝ) (n : ℕ) :
    hrwaEig lam ω Ω (0, n) = ω * ((n : ℝ) + 1 / 2) + jcEigRad lam (Ω - ω) n := by simp [hrwaEig]
@[simp] theorem hrwaEig_one_zero (lam ω Ω : ℝ) :
    hrwaEig lam ω Ω (1, 0) = -Ω / 2 := by simp [hrwaEig]
@[simp] theorem hrwaEig_one_succ (lam ω Ω : ℝ) (n : ℕ) :
    hrwaEig lam ω Ω (1, n + 1) = ω * ((n : ℝ) + 1 / 2) - jcEigRad lam (Ω - ω) n := by
  simp [hrwaEig]

/-- Eigenvalues of `H₀(ω)` in any Jaynes–Cummings basis `jcHilbertBasis lam Δ`. -/
noncomputable def jcH0Eig (ω : ℝ) (p : Fin 2 × ℕ) : ℝ :=
  if p.1 = 0 then ω * ((p.2 : ℝ) + 1 / 2)
  else
    match p.2 with
    | 0 => -(ω / 2)
    | n + 1 => ω * ((n : ℝ) + 1 / 2)

theorem jcH0Eig_def (ω : ℝ) :
    jcH0Eig ω = fun p : Fin 2 × ℕ ↦
      if p.1 = 0 then ω * ((p.2 : ℝ) + 1 / 2)
      else match p.2 with | 0 => -(ω / 2) | n + 1 => ω * ((n : ℝ) + 1 / 2) := by
  rfl

@[simp] theorem jcH0Eig_zero (ω : ℝ) (n : ℕ) :
    jcH0Eig ω (0, n) = ω * ((n : ℝ) + 1 / 2) := by simp [jcH0Eig]
@[simp] theorem jcH0Eig_one_zero (ω : ℝ) :
    jcH0Eig ω (1, 0) = -(ω / 2) := by simp [jcH0Eig]
@[simp] theorem jcH0Eig_one_succ (ω : ℝ) (n : ℕ) :
    jcH0Eig ω (1, n + 1) = ω * ((n : ℝ) + 1 / 2) := by simp [jcH0Eig]

/-- Eigenvalues of `𝒩 = P_+ ⊗ I + I ⊗ N` in any Jaynes–Cummings basis `jcHilbertBasis lam Δ`.
-/
noncomputable def jcNtotEig (p : Fin 2 × ℕ) : ℝ :=
  if p.1 = 0 then (p.2 : ℝ) + 1
  else
    match p.2 with
    | 0 => 0
    | n + 1 => (n : ℝ) + 1

theorem jcNtotEig_def :
    jcNtotEig = fun p : Fin 2 × ℕ ↦
      if p.1 = 0 then (p.2 : ℝ) + 1
      else match p.2 with | 0 => 0 | n + 1 => (n : ℝ) + 1 := by
  rfl

@[simp] theorem jcNtotEig_zero (n : ℕ) : jcNtotEig (0, n) = (n : ℝ) + 1 := by simp [jcNtotEig]
@[simp] theorem jcNtotEig_one_zero : jcNtotEig (1, 0) = 0 := by simp [jcNtotEig]
@[simp] theorem jcNtotEig_one_succ (n : ℕ) :
    jcNtotEig (1, n + 1) = (n : ℝ) + 1 := by simp [jcNtotEig]

theorem hrwaEig_sub_jcH0Eig (lam ω Ω : ℝ) (p : Fin 2 × ℕ) :
    hrwaEig lam ω Ω p - jcH0Eig ω p = h2Eig lam (Ω - ω) p := by
  rcases p with ⟨j, n⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · simp
  · rcases n with _ | m <;> simp; ring

/-- Maximal self-adjoint realization of the interaction-picture Jaynes–Cummings Hamiltonian
`H₂(λ, Δ)`. -/
noncomputable def H2Op (lam Δ : ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagBasisOp (jcHilbertBasis lam Δ) (h2Eig lam Δ)

/-- Maximal self-adjoint realization of the rotating-wave Jaynes–Cummings Hamiltonian
`H_RWA(λ, ω, Ω)`. -/
noncomputable def HRWAOp (lam ω Ω : ℝ) : SpinBosonH →ₗ.[ℂ] SpinBosonH :=
  diagBasisOp (jcHilbertBasis lam (Ω - ω)) (hrwaEig lam ω Ω)

theorem H2Op_def (lam Δ : ℝ) :
    H2Op lam Δ = diagBasisOp (jcHilbertBasis lam Δ) (h2Eig lam Δ) := by rfl

theorem HRWAOp_def (lam ω Ω : ℝ) :
    HRWAOp lam ω Ω = diagBasisOp (jcHilbertBasis lam (Ω - ω)) (hrwaEig lam ω Ω) := by rfl

theorem isSelfAdjoint_H2Op (lam Δ : ℝ) : IsSelfAdjoint (H2Op lam Δ) :=
  isSelfAdjoint_diagBasisOp _ _

theorem isSelfAdjoint_HRWAOp (lam ω Ω : ℝ) : IsSelfAdjoint (HRWAOp lam ω Ω) :=
  isSelfAdjoint_diagBasisOp _ _

private theorem single_zero_eq_e1_jc : EuclideanSpace.single (0 : Fin 2) (1 : ℂ) = e₁ := by
  ext i; fin_cases i <;> simp

private theorem single_one_eq_e2_jc : EuclideanSpace.single (1 : Fin 2) (1 : ℂ) = e₂ := by
  ext i; fin_cases i <;> simp

private theorem fockCore_zero_jc (n : ℕ) : fockCore 0 n = e₁ ⊗ₜ[ℂ] hermiteSchwartzC n := by
  rw [fockCore_def, single_zero_eq_e1_jc]

private theorem fockCore_one_jc (n : ℕ) : fockCore 1 n = e₂ ⊗ₜ[ℂ] hermiteSchwartzC n := by
  rw [fockCore_def, single_one_eq_e2_jc]

private theorem H2Core_fockCore_zero (lam Δ : ℝ) (n : ℕ) :
    H2Core lam Δ (fockCore 0 n) =
      ((Δ / 2 : ℝ) : ℂ) • fockCore 0 n +
        ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockCore 1 (n + 1) := by
  rw [fockCore_zero_jc, H2Core_tmul, sigmaZ_e₁, sigmaPlus_e₁, sigmaMinus_e₁,
    TensorProduct.zero_tmul, zero_add, createCLM_hermiteSchwartzC, TensorProduct.tmul_smul,
    smul_smul, ← Complex.ofReal_mul, ← fockCore_zero_jc, ← fockCore_one_jc]

private theorem H2Core_fockCore_one_zero (lam Δ : ℝ) :
    H2Core lam Δ (fockCore 1 0) = ((-Δ / 2 : ℝ) : ℂ) • fockCore 1 0 := by
  rw [fockCore_one_jc, H2Core_tmul, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂,
    TensorProduct.zero_tmul, add_zero, annihilCLM_hermiteSchwartzC, Nat.cast_zero, Real.sqrt_zero,
    Complex.ofReal_zero, zero_smul, TensorProduct.tmul_zero, smul_zero, add_zero,
    TensorProduct.neg_tmul, smul_neg, ← neg_smul, ← fockCore_one_jc]
  congr 1; push_cast; ring

private theorem H2Core_fockCore_one_succ (lam Δ : ℝ) (n : ℕ) :
    H2Core lam Δ (fockCore 1 (n + 1)) =
      ((lam * Real.sqrt ((n : ℝ) + 1) : ℝ) : ℂ) • fockCore 0 n +
        ((-Δ / 2 : ℝ) : ℂ) • fockCore 1 (n + 1) := by
  rw [fockCore_one_jc, H2Core_tmul, sigmaZ_e₂, sigmaPlus_e₂, sigmaMinus_e₂,
    TensorProduct.zero_tmul, add_zero, annihilCLM_hermiteSchwartzC, Nat.add_sub_cancel,
    TensorProduct.tmul_smul, smul_smul, ← Complex.ofReal_mul, TensorProduct.neg_tmul, smul_neg,
    ← neg_smul, ← fockCore_zero_jc, ← fockCore_one_jc, add_comm]
  congr 2 <;> push_cast <;> ring

theorem H2Core_jcCore (lam Δ : ℝ) (p : Fin 2 × ℕ) :
    H2Core lam Δ (jcCore lam Δ p) = (h2Eig lam Δ p : ℂ) • jcCore lam Δ p := by
  rcases p with ⟨j, n⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [jcCore_zero, h2Eig_zero, map_add, map_smul, map_smul, H2Core_fockCore_zero,
      H2Core_fockCore_one_succ]
    have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_eig_pos_fst lam Δ n)
    have h2 := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_eig_pos_snd lam Δ n)
    push_cast at h1 h2
    calc _ = ((((Δ : ℂ) / 2) * ((jcBlockCoeff lam Δ n).1 : ℂ) +
            ((lam : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) * ((jcBlockCoeff lam Δ n).2 : ℂ)) •
              fockCore 0 n) +
          ((((lam : ℂ) * (Real.sqrt ((n : ℝ) + 1) : ℂ)) * ((jcBlockCoeff lam Δ n).1 : ℂ) -
            ((Δ : ℂ) / 2) * ((jcBlockCoeff lam Δ n).2 : ℂ)) • fockCore 1 (n + 1)) := by
          push_cast; module
      _ = ((jcEigRad lam Δ n : ℂ) * ((jcBlockCoeff lam Δ n).1 : ℂ)) • fockCore 0 n +
          ((jcEigRad lam Δ n : ℂ) * ((jcBlockCoeff lam Δ n).2 : ℂ)) • fockCore 1 (n + 1) := by
          rw [h1, h2]
      _ = _ := by module
  · rcases n with _ | m
    · rw [jcCore_one_zero, h2Eig_one_zero, H2Core_fockCore_one_zero]
    · rw [jcCore_one_succ, h2Eig_one_succ, map_add, map_smul, map_smul, H2Core_fockCore_zero,
        H2Core_fockCore_one_succ]
      have h1 := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_eig_neg_fst lam Δ m)
      have h2 := congrArg (fun r : ℝ ↦ (r : ℂ)) (jcBlockCoeff_eig_neg_snd lam Δ m)
      push_cast at h1 h2
      calc _ = ((((Δ : ℂ) / 2) * -((jcBlockCoeff lam Δ m).2 : ℂ) +
              ((lam : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) * ((jcBlockCoeff lam Δ m).1 : ℂ)) •
                fockCore 0 m) +
            ((((lam : ℂ) * (Real.sqrt ((m : ℝ) + 1) : ℂ)) * -((jcBlockCoeff lam Δ m).2 : ℂ) -
              ((Δ : ℂ) / 2) * ((jcBlockCoeff lam Δ m).1 : ℂ)) • fockCore 1 (m + 1)) := by
            push_cast; module
        _ = (-(jcEigRad lam Δ m : ℂ) * -((jcBlockCoeff lam Δ m).2 : ℂ)) • fockCore 0 m +
            (-(jcEigRad lam Δ m : ℂ) * ((jcBlockCoeff lam Δ m).1 : ℂ)) • fockCore 1 (m + 1) := by
            rw [h1, h2]
        _ = _ := by push_cast; module

theorem H0Core_jcCore (lam Δ ω : ℝ) (p : Fin 2 × ℕ) :
    H0Core ω (jcCore lam Δ p) = (jcH0Eig ω p : ℂ) • jcCore lam Δ p := by
  rcases p with ⟨j, n⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [jcCore_zero, jcH0Eig_zero, map_add, map_smul, map_smul, H0Core_fockCore, H0Core_fockCore]
    simp only [↓reduceIte, one_ne_zero]; push_cast; module
  · rcases n with _ | m
    · rw [jcCore_one_zero, jcH0Eig_one_zero, H0Core_fockCore]
      simp only [one_ne_zero, ↓reduceIte, Nat.cast_zero, add_zero]; push_cast; module
    · rw [jcCore_one_succ, jcH0Eig_one_succ, map_add, map_smul, map_smul, H0Core_fockCore,
        H0Core_fockCore]
      simp only [↓reduceIte, one_ne_zero]; push_cast; module

theorem NtotCoreOp_jcCore (lam Δ : ℝ) (p : Fin 2 × ℕ) :
    NtotCoreOp (jcCore lam Δ p) = (jcNtotEig p : ℂ) • jcCore lam Δ p := by
  rcases p with ⟨j, n⟩
  rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
  · rw [jcCore_zero, jcNtotEig_zero, map_add, map_smul, map_smul, NtotCoreOp_fockCore,
      NtotCoreOp_fockCore]
    simp only [↓reduceIte, one_ne_zero]; push_cast; module
  · rcases n with _ | m
    · rw [jcCore_one_zero, jcNtotEig_one_zero, NtotCoreOp_fockCore]; simp
    · rw [jcCore_one_succ, jcNtotEig_one_succ, map_add, map_smul, map_smul, NtotCoreOp_fockCore,
        NtotCoreOp_fockCore]
      simp only [↓reduceIte, one_ne_zero]; push_cast; module

theorem HRWACore_jcCore (lam ω Ω : ℝ) (p : Fin 2 × ℕ) :
    HRWACore lam ω Ω (jcCore lam (Ω - ω) p) =
      (hrwaEig lam ω Ω p : ℂ) • jcCore lam (Ω - ω) p := by
  rw [HRWACore_eq_H0Core_add_H2Core, LinearMap.add_apply, H0Core_jcCore, H2Core_jcCore, ← add_smul]
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (hrwaEig_sub_jcH0Eig lam ω Ω p)
  push_cast at h
  congr 1; linear_combination -h

private theorem inner_coreToHilbert_H2Core (lam Δ : ℝ) (Φ Ψ : SpinBosonCore) :
    ⟪coreToHilbert (H2Core lam Δ Φ), coreToHilbert Ψ⟫_ℂ =
      ⟪coreToHilbert Φ, coreToHilbert (H2Core lam Δ Ψ)⟫_ℂ := by
  refine TensorProduct.inductionOn (motive := fun Φ ↦
      ⟪coreToHilbert (H2Core lam Δ Φ), coreToHilbert Ψ⟫_ℂ =
        ⟪coreToHilbert Φ, coreToHilbert (H2Core lam Δ Ψ)⟫_ℂ) Φ
    (fun v φ ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, inner_add_left, hx, hy])
  refine TensorProduct.inductionOn (motive := fun Ψ ↦
      ⟪coreToHilbert (H2Core lam Δ (v ⊗ₜ[ℂ] φ)), coreToHilbert Ψ⟫_ℂ =
        ⟪coreToHilbert (v ⊗ₜ[ℂ] φ), coreToHilbert (H2Core lam Δ Ψ)⟫_ℂ) Ψ
    (fun w ψ ↦ ?_) (fun x y hx hy ↦ by simp only [map_add, inner_add_right, hx, hy])
  simp only [H2Core_tmul, map_add, map_smul, coreToHilbert_tmul, inner_add_left, inner_add_right,
    spinBoson_inner_smul_left, spinBoson_inner_smul_right, Complex.conj_ofReal,
    TensorProduct.inner_tmul]
  have hz : ⟪sigmaZ v, w⟫_ℂ = ⟪v, sigmaZ w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_sigmaZ]
  have hp : ⟪sigmaPlus v, w⟫_ℂ = ⟪v, sigmaMinus w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_sigmaMinus]
  have hm : ⟪sigmaMinus v, w⟫_ℂ = ⟪v, sigmaPlus w⟫_ℂ := by
    rw [← ContinuousLinearMap.adjoint_inner_left, adjoint_sigmaPlus]
  rw [hz, hp, hm, inner_annihilCLM_toL2, inner_createCLM_toL2]
  ring

private theorem inner_coreToHilbert_H0Core (ω : ℝ) (Φ Ψ : SpinBosonCore) :
    ⟪coreToHilbert (H0Core ω Φ), coreToHilbert Ψ⟫_ℂ =
      ⟪coreToHilbert Φ, coreToHilbert (H0Core ω Ψ)⟫_ℂ := by
  have h1 : coreToHilbert (H0Core ω Φ) =
      H0Op ω ⟨coreToHilbert Φ, (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore Φ)⟩ := by
    rw [← liftCorePMap_coreToHilbert (H0Core ω) Φ]
    exact (core_le_H0Op ω).2 rfl
  have h2 : coreToHilbert (H0Core ω Ψ) =
      H0Op ω ⟨coreToHilbert Ψ, (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore Ψ)⟩ := by
    rw [← liftCorePMap_coreToHilbert (H0Core ω) Ψ]
    exact (core_le_H0Op ω).2 rfl
  rw [h1, h2]
  exact (isSelfAdjoint_H0Op ω).isFormalAdjoint
    ⟨coreToHilbert Φ, (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore Φ)⟩
    ⟨coreToHilbert Ψ, (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore Ψ)⟩

theorem core_le_H2Op (lam Δ : ℝ) : liftCorePMap (H2Core lam Δ) ≤ H2Op lam Δ := by
  refine liftCorePMap_le_diagBasisOp_of_inner (H2Core lam Δ) (jcHilbertBasis lam Δ) (h2Eig lam Δ)
    fun Φ p ↦ ?_
  rw [coe_jcHilbertBasis, jcState_def, ← inner_coreToHilbert_H2Core, H2Core_jcCore,
    map_smul, spinBoson_inner_smul_left, Complex.conj_ofReal]

theorem closure_liftCorePMap_H2Core (lam Δ : ℝ) :
    (liftCorePMap (H2Core lam Δ)).closure = H2Op lam Δ :=
  closure_liftCorePMap_eq_diagBasisOp (jcHilbertBasis lam Δ) (jcCore lam Δ)
    (fun p ↦ by rw [coe_jcHilbertBasis, jcState_def]) (H2Core lam Δ) (h2Eig lam Δ)
    (core_le_H2Op lam Δ)

theorem core_le_HRWAOp (lam ω Ω : ℝ) : liftCorePMap (HRWACore lam ω Ω) ≤ HRWAOp lam ω Ω := by
  refine liftCorePMap_le_diagBasisOp_of_inner (HRWACore lam ω Ω) (jcHilbertBasis lam (Ω - ω))
    (hrwaEig lam ω Ω) fun Φ p ↦ ?_
  rw [coe_jcHilbertBasis, jcState_def, HRWACore_eq_H0Core_add_H2Core, LinearMap.add_apply,
    map_add, inner_add_right, ← inner_coreToHilbert_H0Core, ← inner_coreToHilbert_H2Core,
    ← inner_add_left, ← map_add, ← LinearMap.add_apply, ← HRWACore_eq_H0Core_add_H2Core,
    HRWACore_jcCore, map_smul, spinBoson_inner_smul_left, Complex.conj_ofReal]

theorem closure_liftCorePMap_HRWACore (lam ω Ω : ℝ) :
    (liftCorePMap (HRWACore lam ω Ω)).closure = HRWAOp lam ω Ω :=
  closure_liftCorePMap_eq_diagBasisOp (jcHilbertBasis lam (Ω - ω)) (jcCore lam (Ω - ω))
    (fun p ↦ by rw [coe_jcHilbertBasis, jcState_def]) (HRWACore lam ω Ω) (hrwaEig lam ω Ω)
    (core_le_HRWAOp lam ω Ω)

theorem H0Op_eq_diagBasisOp_jcHilbertBasis (lam Δ ω : ℝ) :
    H0Op ω = diagBasisOp (jcHilbertBasis lam Δ) (jcH0Eig ω) := by
  refine eq_diagBasisOp_of_eigenvectors (isSelfAdjoint_H0Op ω) (jcHilbertBasis lam Δ) fun p ↦ ?_
  rw [coe_jcHilbertBasis, jcState_def]
  refine ⟨(core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore _), ?_⟩
  rw [← (core_le_H0Op ω).2 (x := ⟨coreToHilbert (jcCore lam Δ p), coreToHilbert_mem_schwartzCore _⟩)
    (y := ⟨coreToHilbert (jcCore lam Δ p), (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore _)⟩)
    rfl, liftCorePMap_coreToHilbert, H0Core_jcCore, map_smul]

theorem NtotOp_eq_diagBasisOp_jcHilbertBasis (lam Δ : ℝ) :
    NtotOp = diagBasisOp (jcHilbertBasis lam Δ) jcNtotEig := by
  refine eq_diagBasisOp_of_eigenvectors isSelfAdjoint_NtotOp (jcHilbertBasis lam Δ) fun p ↦ ?_
  rw [coe_jcHilbertBasis, jcState_def]
  refine ⟨core_le_NtotOp.1 (coreToHilbert_mem_schwartzCore _), ?_⟩
  rw [← core_le_NtotOp.2 (x := ⟨coreToHilbert (jcCore lam Δ p), coreToHilbert_mem_schwartzCore _⟩)
    (y := ⟨coreToHilbert (jcCore lam Δ p), core_le_NtotOp.1 (coreToHilbert_mem_schwartzCore _)⟩)
    rfl, liftCorePMap_coreToHilbert, NtotCoreOp_jcCore, map_smul]

theorem numberOp_domain_eq_NtotOp_domain : numberOp.domain = NtotOp.domain := by
  rw [NtotOp_eq_numberOp_add_projPlus, LinearPMap.addBounded_domain]

private lemma jcEigRad_le (lam Δ : ℝ) (n : ℕ) :
    jcEigRad lam Δ n ≤ |lam| * Real.sqrt ((n : ℝ) + 1) + |Δ| / 2 := by
  rw [jcEigRad_def]
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  have hn : (Real.sqrt ((n : ℝ) + 1)) ^ 2 = (n : ℝ) + 1 := Real.sq_sqrt (by positivity)
  have h1 : lam ^ 2 * ((n : ℝ) + 1) + (Δ / 2) ^ 2 =
      (|lam| * Real.sqrt ((n : ℝ) + 1)) ^ 2 + (|Δ| / 2) ^ 2 := by
    rw [mul_pow, sq_abs, hn, div_pow, div_pow, sq_abs]
  rw [h1]
  nlinarith [mul_nonneg (mul_nonneg (abs_nonneg lam) (Real.sqrt_nonneg ((n : ℝ) + 1)))
    (div_nonneg (abs_nonneg Δ) (by norm_num : (0 : ℝ) ≤ 2))]

theorem HRWAOp_domain_of_ne_zero {lam ω Ω : ℝ} (hω : ω ≠ 0) :
    (HRWAOp lam ω Ω).domain = numberOp.domain := by
  rw [numberOp_domain_eq_NtotOp_domain, NtotOp_eq_diagBasisOp_jcHilbertBasis lam (Ω - ω),
    HRWAOp_def]
  ext Ψ
  rw [mem_diagBasisOp_domain_iff, mem_diagBasisOp_domain_iff]
  have hnorm_sum : Summable fun p : Fin 2 × ℕ ↦ ‖⟪jcHilbertBasis lam (Ω - ω) p, Ψ⟫_ℂ‖ ^ 2 :=
    ((jcHilbertBasis lam (Ω - ω)).hasSum_norm_sq_inner Ψ).summable
  set Δ : ℝ := Ω - ω
  constructor
  · intro hHRWA
    set C₀ : ℝ := lam ^ 2 / (2 * |ω|) + |Δ| / 2 + |ω| / 2
    set D₁ : ℝ := 2 * (2 / |ω|) ^ 2
    set D₂ : ℝ := 2 * (2 * C₀ / |ω|) ^ 2
    refine (hHRWA.mul_left D₁ |>.add (hnorm_sum.mul_left D₂)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ ?_
    have hrel : (jcNtotEig p) ^ 2 ≤ D₁ * (hrwaEig lam ω Ω p) ^ 2 + D₂ := by
      rcases p with ⟨j, n⟩
      have hn_case : ∀ (k : ℕ) (s : ℝ), (s = 1 ∨ s = -1) →
          ((k : ℝ) + 1) ^ 2 ≤
            D₁ * (ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k) ^ 2 + D₂ := by
        intro k s hs
        have hsnorm : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
        have hr_le := jcEigRad_le lam Δ k
        have hquad : |lam| * Real.sqrt ((k : ℝ) + 1) ≤
            (|ω| / 2) * ((k : ℝ) + 1) + lam ^ 2 / (2 * |ω|) := by
          have hsq : 0 ≤ (|ω| * Real.sqrt ((k : ℝ) + 1) - |lam|) ^ 2 := sq_nonneg _
          have hsn : (Real.sqrt ((k : ℝ) + 1)) ^ 2 = (k : ℝ) + 1 := Real.sq_sqrt (by positivity)
          have hpos : 0 < 2 * |ω| := by positivity
          have hle2 : 2 * |ω| * (|lam| * Real.sqrt ((k : ℝ) + 1)) ≤
              ω ^ 2 * ((k : ℝ) + 1) + lam ^ 2 := by
            calc 2 * |ω| * (|lam| * Real.sqrt ((k : ℝ) + 1))
                = 2 * |ω| * Real.sqrt ((k : ℝ) + 1) * |lam| := by ring
              _ ≤ (|ω| * Real.sqrt ((k : ℝ) + 1)) ^ 2 + |lam| ^ 2 := by linarith
              _ = ω ^ 2 * ((k : ℝ) + 1) + lam ^ 2 := by rw [mul_pow, sq_abs, sq_abs, hsn]
          refine le_of_mul_le_mul_left ?_ hpos
          calc 2 * |ω| * (|lam| * Real.sqrt ((k : ℝ) + 1)) ≤ ω ^ 2 * ((k : ℝ) + 1) + lam ^ 2 :=
                hle2
            _ = 2 * |ω| * ((|ω| / 2) * ((k : ℝ) + 1) + lam ^ 2 / (2 * |ω|)) := by
                have hωabs : |ω| ≠ 0 := abs_ne_zero.mpr hω
                field_simp [hωabs]; rw [sq_abs]; ring
        have hstep1 : |ω| * ((k : ℝ) + 1) ≤
            |ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k| + (|ω| / 2) * ((k : ℝ) + 1) + C₀ := by
          have h1 : |ω| * ((k : ℝ) + 1) = |ω * ((k : ℝ) + 1 / 2) + ω / 2| := by
            rw [← abs_of_nonneg (by positivity : (0 : ℝ) ≤ (k : ℝ) + 1), ← abs_mul]
            congr 1; ring
          have h2 : |ω * ((k : ℝ) + 1 / 2) + ω / 2| ≤
              |ω * ((k : ℝ) + 1 / 2)| + |ω / 2| := abs_add_le _ _
          have h3 : |ω * ((k : ℝ) + 1 / 2)| ≤
              |ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k| + jcEigRad lam Δ k := by
            have hsub := abs_sub_le (ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k) 0
              (s * jcEigRad lam Δ k)
            have heq : ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k - s * jcEigRad lam Δ k =
                ω * ((k : ℝ) + 1 / 2) := by ring
            have hr_abs : |s * jcEigRad lam Δ k| = jcEigRad lam Δ k := by
              rw [abs_mul, hsnorm, one_mul, abs_of_nonneg (jcEigRad_nonneg lam Δ k)]
            rw [sub_zero, zero_sub, abs_neg, heq, hr_abs] at hsub
            exact hsub
          have h4 : |ω / 2| = |ω| / 2 := by
            rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
          dsimp only [C₀]; linarith
        have hstep2 : (|ω| / 2) * ((k : ℝ) + 1) ≤
            |ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k| + C₀ := by linarith
        have hstep3 : (k : ℝ) + 1 ≤
            (2 / |ω|) * |ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k| + 2 * C₀ / |ω| := by
          have hωpos : 0 < |ω| := abs_pos.mpr hω
          refine le_of_mul_le_mul_left ?_ (div_pos hωpos (by norm_num : (0 : ℝ) < 2))
          calc (|ω| / 2) * ((k : ℝ) + 1) ≤ _ := hstep2
            _ = (|ω| / 2) * ((2 / |ω|) * |ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k| +
                  2 * C₀ / |ω|) := by
                have hωabs : |ω| ≠ 0 := hωpos.ne'
                field_simp [hωabs]
        have hsq3 := pow_le_pow_left₀ (by positivity) hstep3 2
        have hpar : ∀ a b : ℝ, (a + b) ^ 2 ≤ 2 * a ^ 2 + 2 * b ^ 2 := fun a b ↦ by
          nlinarith [sq_nonneg (a - b)]
        calc ((k : ℝ) + 1) ^ 2 ≤
              ((2 / |ω|) * |ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k| + 2 * C₀ / |ω|) ^ 2 :=
            hsq3
          _ ≤ 2 * ((2 / |ω|) * |ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k|) ^ 2 + D₂ :=
            hpar _ _
          _ = D₁ * (ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k) ^ 2 + D₂ := by
            dsimp only [D₁]; rw [mul_pow, sq_abs]; ring
      dsimp only [Δ] at hn_case
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simpa only [jcNtotEig_zero, hrwaEig_zero, one_mul] using hn_case n 1 (Or.inl rfl)
      · rcases n with _ | m
        · rw [jcNtotEig_one_zero, zero_pow (by norm_num)]; positivity
        · simpa only [jcNtotEig_one_succ, hrwaEig_one_succ, neg_one_mul, ← sub_eq_add_neg] using
            hn_case m (-1) (Or.inr rfl)
    nlinarith [sq_nonneg ‖⟪jcHilbertBasis lam (Ω - ω) p, Ψ⟫_ℂ‖]
  · intro hN
    set C₁ : ℝ := 2 * (ω ^ 2 + lam ^ 2)
    set C₂ : ℝ := Ω ^ 2 / 4 + Δ ^ 2 / 2
    refine (hN.mul_left C₁ |>.add (hnorm_sum.mul_left C₂)).of_nonneg_of_le
      (fun _ ↦ by positivity) fun p ↦ ?_
    have hrel : (hrwaEig lam ω Ω p) ^ 2 ≤ C₁ * (jcNtotEig p) ^ 2 + C₂ := by
      rcases p with ⟨j, n⟩
      have hnp : ∀ (k : ℕ) (s : ℝ), s ^ 2 = 1 →
          (ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k) ^ 2 ≤
            C₁ * ((k : ℝ) + 1) ^ 2 + C₂ := by
        intro k s hs
        have hpar : (ω * ((k : ℝ) + 1 / 2) + s * jcEigRad lam Δ k) ^ 2 ≤
            2 * (ω * ((k : ℝ) + 1 / 2)) ^ 2 + 2 * (s * jcEigRad lam Δ k) ^ 2 := by
          nlinarith [sq_nonneg (ω * ((k : ℝ) + 1 / 2) - s * jcEigRad lam Δ k)]
        have h1 : (ω * ((k : ℝ) + 1 / 2)) ^ 2 ≤ ω ^ 2 * ((k : ℝ) + 1) ^ 2 := by
          rw [mul_pow]
          refine mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) (by linarith) 2)
            (sq_nonneg ω)
        have h2 : (s * jcEigRad lam Δ k) ^ 2 ≤ lam ^ 2 * ((k : ℝ) + 1) ^ 2 + Δ ^ 2 / 4 := by
          rw [mul_pow, hs, one_mul, jcEigRad_sq]
          have hnn : (k : ℝ) + 1 ≤ ((k : ℝ) + 1) ^ 2 := by nlinarith [Nat.cast_nonneg (α := ℝ) k]
          nlinarith [sq_nonneg lam]
        dsimp only [C₁, C₂]; linarith [sq_nonneg Ω]
      dsimp only [Δ] at hnp
      rcases (by fin_cases j <;> simp : j = 0 ∨ j = 1) with rfl | rfl
      · simpa only [hrwaEig_zero, jcNtotEig_zero, one_mul] using hnp n 1 (by norm_num)
      · rcases n with _ | m
        · rw [hrwaEig_one_zero, jcNtotEig_one_zero]; dsimp only [C₂]; nlinarith [sq_nonneg Δ]
        · simpa only [hrwaEig_one_succ, jcNtotEig_one_succ, neg_one_mul, ← sub_eq_add_neg] using
            hnp m (-1) (by norm_num)
    nlinarith [sq_nonneg ‖⟪jcHilbertBasis lam (Ω - ω) p, Ψ⟫_ℂ‖]

/-! ### 4. Unitary Propagators `evolH2` and `evolHRWA`, Factorization, and `[H₂, 𝒩] = 0` -/

/-- Strongly continuous unitary group generated by `H₂(λ, Δ)`. -/
noncomputable def unitaryGroupH2 (lam Δ : ℝ) :
    TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH :=
  TauCeti.ProjValMeasure.pvmUnitaryGroup ((H2Op lam Δ).realSpectralPVM (isSelfAdjoint_H2Op lam Δ))

theorem unitaryGroupH2_def (lam Δ : ℝ) :
    unitaryGroupH2 lam Δ = TauCeti.ProjValMeasure.pvmUnitaryGroup
      ((H2Op lam Δ).realSpectralPVM (isSelfAdjoint_H2Op lam Δ)) := by rfl

theorem isUnitary_unitaryGroupH2 (lam Δ : ℝ) : (unitaryGroupH2 lam Δ).IsUnitary :=
  TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _

/-- Unitary propagator `U₂(t) = e^{-i t H₂(λ, Δ)}` on `SpinBosonH`. -/
noncomputable def evolH2 (lam Δ t : ℝ) : SpinBosonH →L[ℂ] SpinBosonH :=
  toUnitaryCLM (unitaryGroupH2 lam Δ) (isUnitary_unitaryGroupH2 lam Δ) (-t)

theorem evolH2_def (lam Δ t : ℝ) :
    evolH2 lam Δ t = toUnitaryCLM (unitaryGroupH2 lam Δ) (isUnitary_unitaryGroupH2 lam Δ) (-t) :=
  by rfl

@[simp] theorem evolH2_zero (lam Δ : ℝ) :
    evolH2 lam Δ 0 = ContinuousLinearMap.id ℂ SpinBosonH := by
  rw [evolH2_def, neg_zero, toUnitaryCLM_zero]

theorem evolH2_add (lam Δ t₁ t₂ : ℝ) :
    evolH2 lam Δ (t₁ + t₂) = (evolH2 lam Δ t₁).comp (evolH2 lam Δ t₂) := by
  rw [evolH2_def, evolH2_def, evolH2_def, neg_add, toUnitaryCLM_add]

@[simp] theorem evolH2_adjoint (lam Δ t : ℝ) :
    ContinuousLinearMap.adjoint (evolH2 lam Δ t) = evolH2 lam Δ (-t) := by
  rw [evolH2_def, evolH2_def, adjoint_toUnitaryCLM]

@[simp] theorem norm_evolH2 (lam Δ t : ℝ) (Ψ : SpinBosonH) :
    ‖evolH2 lam Δ t Ψ‖ = ‖Ψ‖ :=
  norm_toUnitaryCLM _ _ _ _

@[simp] theorem inner_evolH2 (lam Δ t : ℝ) (Ψ Ξ : SpinBosonH) :
    ⟪evolH2 lam Δ t Ψ, evolH2 lam Δ t Ξ⟫_ℂ = ⟪Ψ, Ξ⟫_ℂ :=
  inner_toUnitaryCLM _ _ _ _ _

@[simp] theorem evolH2_jcState (lam Δ t : ℝ) (p : Fin 2 × ℕ) :
    evolH2 lam Δ t (jcState lam Δ p) =
      Complex.exp (-(Complex.I * (t : ℂ) * (h2Eig lam Δ p : ℂ))) • jcState lam Δ p := by
  simpa only [evolH2_def, unitaryGroupH2_def, H2Op_def, coe_jcHilbertBasis] using
    pvmUnitaryGroup_diagBasisOp_basis (jcHilbertBasis lam Δ) (h2Eig lam Δ) t p

/-- Strongly continuous unitary group generated by `H_RWA(λ, ω, Ω)`. -/
noncomputable def unitaryGroupHRWA (lam ω Ω : ℝ) :
    TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH :=
  TauCeti.ProjValMeasure.pvmUnitaryGroup
    ((HRWAOp lam ω Ω).realSpectralPVM (isSelfAdjoint_HRWAOp lam ω Ω))

theorem unitaryGroupHRWA_def (lam ω Ω : ℝ) :
    unitaryGroupHRWA lam ω Ω = TauCeti.ProjValMeasure.pvmUnitaryGroup
      ((HRWAOp lam ω Ω).realSpectralPVM (isSelfAdjoint_HRWAOp lam ω Ω)) := by rfl

theorem isUnitary_unitaryGroupHRWA (lam ω Ω : ℝ) : (unitaryGroupHRWA lam ω Ω).IsUnitary :=
  TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _

/-- Unitary propagator `e^{-i t H_RWA(λ, ω, Ω)}` on `SpinBosonH`. -/
noncomputable def evolHRWA (lam ω Ω t : ℝ) : SpinBosonH →L[ℂ] SpinBosonH :=
  toUnitaryCLM (unitaryGroupHRWA lam ω Ω) (isUnitary_unitaryGroupHRWA lam ω Ω) (-t)

theorem evolHRWA_def (lam ω Ω t : ℝ) :
    evolHRWA lam ω Ω t =
      toUnitaryCLM (unitaryGroupHRWA lam ω Ω) (isUnitary_unitaryGroupHRWA lam ω Ω) (-t) := by rfl

@[simp] theorem evolHRWA_zero (lam ω Ω : ℝ) :
    evolHRWA lam ω Ω 0 = ContinuousLinearMap.id ℂ SpinBosonH := by
  rw [evolHRWA_def, neg_zero, toUnitaryCLM_zero]

theorem evolHRWA_add (lam ω Ω t₁ t₂ : ℝ) :
    evolHRWA lam ω Ω (t₁ + t₂) = (evolHRWA lam ω Ω t₁).comp (evolHRWA lam ω Ω t₂) := by
  rw [evolHRWA_def, evolHRWA_def, evolHRWA_def, neg_add, toUnitaryCLM_add]

@[simp] theorem evolHRWA_adjoint (lam ω Ω t : ℝ) :
    ContinuousLinearMap.adjoint (evolHRWA lam ω Ω t) = evolHRWA lam ω Ω (-t) := by
  rw [evolHRWA_def, evolHRWA_def, adjoint_toUnitaryCLM]

@[simp] theorem norm_evolHRWA (lam ω Ω t : ℝ) (Ψ : SpinBosonH) :
    ‖evolHRWA lam ω Ω t Ψ‖ = ‖Ψ‖ :=
  norm_toUnitaryCLM _ _ _ _

@[simp] theorem inner_evolHRWA (lam ω Ω t : ℝ) (Ψ Ξ : SpinBosonH) :
    ⟪evolHRWA lam ω Ω t Ψ, evolHRWA lam ω Ω t Ξ⟫_ℂ = ⟪Ψ, Ξ⟫_ℂ :=
  inner_toUnitaryCLM _ _ _ _ _

@[simp] theorem evolHRWA_jcState (lam ω Ω t : ℝ) (p : Fin 2 × ℕ) :
    evolHRWA lam ω Ω t (jcState lam (Ω - ω) p) =
      Complex.exp (-(Complex.I * (t : ℂ) * (hrwaEig lam ω Ω p : ℂ))) •
        jcState lam (Ω - ω) p := by
  simpa only [evolHRWA_def, unitaryGroupHRWA_def, HRWAOp_def, coe_jcHilbertBasis] using
    pvmUnitaryGroup_diagBasisOp_basis (jcHilbertBasis lam (Ω - ω)) (hrwaEig lam ω Ω) t p

@[simp] theorem evolH0_jcState (lam Δ ω t : ℝ) (p : Fin 2 × ℕ) :
    evolH0 ω t (jcState lam Δ p) =
      Complex.exp (-(Complex.I * (t : ℂ) * (jcH0Eig ω p : ℂ))) • jcState lam Δ p := by
  have heig : ∀ q : Fin 2 × ℕ, ∃ h : jcHilbertBasis lam Δ q ∈ (H0Op ω).domain,
      H0Op ω ⟨jcHilbertBasis lam Δ q, h⟩ = (jcH0Eig ω q : ℂ) • jcHilbertBasis lam Δ q := by
    intro q
    rw [H0Op_eq_diagBasisOp_jcHilbertBasis lam Δ ω]
    exact ⟨mem_diagBasisOp_domain_basis _ _ q, diagBasisOp_basis _ _ q⟩
  rw [evolH0_def, toUnitaryCLM_apply, unitaryGroupH0_def,
    TauCeti.ProjValMeasure.pvmUnitaryGroup_apply, ← coe_jcHilbertBasis lam Δ,
    LinearPMap.integral_realSpectralPVM_eigenbasis (isSelfAdjoint_H0Op ω)
      (jcHilbertBasis lam Δ) heig]
  simp [TauCeti.ProjValMeasure.expISymbol_apply]

/-- Interaction-picture factorization `e^{i t H₀} e^{-i t H_RWA} = e^{-i t H₂}` on `SpinBosonH`.
-/
theorem evolH0_neg_comp_evolHRWA (lam ω Ω t : ℝ) (Ψ : SpinBosonH) :
    evolH0 ω (-t) (evolHRWA lam ω Ω t Ψ) = evolH2 lam (Ω - ω) t Ψ := by
  let f : SpinBosonH →L[ℂ] SpinBosonH := (evolH0 ω (-t)).comp (evolHRWA lam ω Ω t)
  let g : SpinBosonH →L[ℂ] SpinBosonH := evolH2 lam (Ω - ω) t
  change f Ψ = g Ψ
  refine (((jcHilbertBasis lam (Ω - ω)).hasSum_repr Ψ).map f.toLinearMap f.continuous).unique
    ((((jcHilbertBasis lam (Ω - ω)).hasSum_repr Ψ).map g.toLinearMap g.continuous).congr_fun
      fun p ↦ ?_)
  change f ((jcHilbertBasis lam (Ω - ω)).repr Ψ p • jcHilbertBasis lam (Ω - ω) p) =
    g ((jcHilbertBasis lam (Ω - ω)).repr Ψ p • jcHilbertBasis lam (Ω - ω) p)
  rw [_root_.map_smul, _root_.map_smul, coe_jcHilbertBasis]
  congr 1
  simp only [f, g, ContinuousLinearMap.comp_apply, evolHRWA_jcState, map_smul, evolH0_jcState,
    evolH2_jcState, smul_smul, ← Complex.exp_add]
  congr 2
  have h := congrArg (fun r : ℝ ↦ (r : ℂ)) (hrwaEig_sub_jcH0Eig lam ω Ω p)
  push_cast at h ⊢
  linear_combination -Complex.I * (t : ℂ) * h

theorem evolHRWA_eq_evolH0_comp_evolH2 (lam ω Ω t : ℝ) (Ψ : SpinBosonH) :
    evolHRWA lam ω Ω t Ψ = evolH0 ω t (evolH2 lam (Ω - ω) t Ψ) := by
  have h := congrArg (evolH0 ω t) (evolH0_neg_comp_evolHRWA lam ω Ω t Ψ)
  simpa only [← ContinuousLinearMap.comp_apply, ← ContinuousLinearMap.comp_assoc, ← evolH0_add,
    add_neg_cancel, evolH0_zero, ContinuousLinearMap.id_comp] using h

theorem evolH2_mem_domain (lam Δ t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (H2Op lam Δ).domain) :
    evolH2 lam Δ t Ψ ∈ (H2Op lam Δ).domain :=
  pvmUnitaryGroup_mem_domain (isSelfAdjoint_H2Op lam Δ) (-t) ⟨Ψ, hΨ⟩

theorem apply_evolH2 (lam Δ t : ℝ) (Ψ : (H2Op lam Δ).domain) :
    H2Op lam Δ ⟨evolH2 lam Δ t (Ψ : SpinBosonH), evolH2_mem_domain lam Δ t Ψ.2⟩ =
      evolH2 lam Δ t (H2Op lam Δ Ψ) :=
  apply_pvmUnitaryGroup (isSelfAdjoint_H2Op lam Δ) (-t) Ψ

theorem hasDerivAt_evolH2 (lam Δ t : ℝ) (Ψ : (H2Op lam Δ).domain) :
    HasDerivAt (fun s : ℝ ↦ evolH2 lam Δ s (Ψ : SpinBosonH))
      ((-Complex.I) • evolH2 lam Δ t (H2Op lam Δ Ψ)) t :=
  pvmUnitaryGroup_hasDerivAt (isSelfAdjoint_H2Op lam Δ) t Ψ

theorem evolH2_coreToHilbert_hasDerivAt (lam Δ t : ℝ) (Φ : SpinBosonCore) :
    HasDerivAt (fun s : ℝ ↦ evolH2 lam Δ s (coreToHilbert Φ))
      ((-Complex.I) • evolH2 lam Δ t (coreToHilbert (H2Core lam Δ Φ))) t := by
  have hmem : coreToHilbert Φ ∈ (H2Op lam Δ).domain :=
    (core_le_H2Op lam Δ).1 (coreToHilbert_mem_schwartzCore Φ)
  have heq : H2Op lam Δ ⟨coreToHilbert Φ, hmem⟩ = coreToHilbert (H2Core lam Δ Φ) := by
    rw [← (core_le_H2Op lam Δ).2 (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
      (y := ⟨coreToHilbert Φ, hmem⟩) rfl, liftCorePMap_coreToHilbert]
  simpa only [heq] using hasDerivAt_evolH2 lam Δ t ⟨coreToHilbert Φ, hmem⟩

theorem evolHRWA_mem_domain (lam ω Ω t : ℝ) {Ψ : SpinBosonH}
    (hΨ : Ψ ∈ (HRWAOp lam ω Ω).domain) : evolHRWA lam ω Ω t Ψ ∈ (HRWAOp lam ω Ω).domain :=
  pvmUnitaryGroup_mem_domain (isSelfAdjoint_HRWAOp lam ω Ω) (-t) ⟨Ψ, hΨ⟩

theorem apply_evolHRWA (lam ω Ω t : ℝ) (Ψ : (HRWAOp lam ω Ω).domain) :
    HRWAOp lam ω Ω ⟨evolHRWA lam ω Ω t (Ψ : SpinBosonH), evolHRWA_mem_domain lam ω Ω t Ψ.2⟩ =
      evolHRWA lam ω Ω t (HRWAOp lam ω Ω Ψ) :=
  apply_pvmUnitaryGroup (isSelfAdjoint_HRWAOp lam ω Ω) (-t) Ψ

theorem hasDerivAt_evolHRWA (lam ω Ω t : ℝ) (Ψ : (HRWAOp lam ω Ω).domain) :
    HasDerivAt (fun s : ℝ ↦ evolHRWA lam ω Ω s (Ψ : SpinBosonH))
      ((-Complex.I) • evolHRWA lam ω Ω t (HRWAOp lam ω Ω Ψ)) t :=
  pvmUnitaryGroup_hasDerivAt (isSelfAdjoint_HRWAOp lam ω Ω) t Ψ

theorem evolHRWA_coreToHilbert_hasDerivAt (lam ω Ω t : ℝ) (Φ : SpinBosonCore) :
    HasDerivAt (fun s : ℝ ↦ evolHRWA lam ω Ω s (coreToHilbert Φ))
      ((-Complex.I) • evolHRWA lam ω Ω t (coreToHilbert (HRWACore lam ω Ω Φ))) t := by
  have hmem : coreToHilbert Φ ∈ (HRWAOp lam ω Ω).domain :=
    (core_le_HRWAOp lam ω Ω).1 (coreToHilbert_mem_schwartzCore Φ)
  have heq : HRWAOp lam ω Ω ⟨coreToHilbert Φ, hmem⟩ = coreToHilbert (HRWACore lam ω Ω Φ) := by
    rw [← (core_le_HRWAOp lam ω Ω).2 (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
      (y := ⟨coreToHilbert Φ, hmem⟩) rfl, liftCorePMap_coreToHilbert]
  simpa only [heq] using hasDerivAt_evolHRWA lam ω Ω t ⟨coreToHilbert Φ, hmem⟩

private theorem toUnitaryCLM_congr
    {U V : TauCeti.Semigroups.StronglyContinuousGroup SpinBosonH}
    (hU : U.IsUnitary) (hV : V.IsUnitary) (h : U = V) (t : ℝ) :
    toUnitaryCLM U hU t = toUnitaryCLM V hV t := by
  ext Ψ; simp only [toUnitaryCLM_apply, h]

private theorem evolH0_eq_pvm (ω t : ℝ) :
    evolH0 ω t =
      toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup
          ((H0Op ω).realSpectralPVM (isSelfAdjoint_H0Op ω)))
        (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-t) :=
  (evolH0_def ω t).trans (toUnitaryCLM_congr _ _ (unitaryGroupH0_def ω) (-t))

theorem evolH0_mem_domain (ω t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ (H0Op ω).domain) :
    evolH0 ω t Ψ ∈ (H0Op ω).domain := by
  rw [evolH0_eq_pvm]; exact pvmUnitaryGroup_mem_domain (isSelfAdjoint_H0Op ω) (-t) ⟨Ψ, hΨ⟩

theorem apply_evolH0 (ω t : ℝ) (Ψ : (H0Op ω).domain) :
    H0Op ω ⟨evolH0 ω t (Ψ : SpinBosonH), evolH0_mem_domain ω t Ψ.2⟩ =
      evolH0 ω t (H0Op ω Ψ) := by
  have h1 : (⟨evolH0 ω t (Ψ : SpinBosonH), evolH0_mem_domain ω t Ψ.2⟩ : (H0Op ω).domain) =
      ⟨toUnitaryCLM (TauCeti.ProjValMeasure.pvmUnitaryGroup
          ((H0Op ω).realSpectralPVM (isSelfAdjoint_H0Op ω)))
        (TauCeti.ProjValMeasure.isUnitary_pvmUnitaryGroup _) (-t) (Ψ : SpinBosonH),
        pvmUnitaryGroup_mem_domain (isSelfAdjoint_H0Op ω) (-t) Ψ⟩ :=
    Subtype.ext (congrArg (fun T : SpinBosonH →L[ℂ] SpinBosonH ↦ T (Ψ : SpinBosonH))
      (evolH0_eq_pvm ω t))
  rw [h1, apply_pvmUnitaryGroup (isSelfAdjoint_H0Op ω) (-t) Ψ, ← evolH0_eq_pvm]

theorem hasDerivAt_evolH0 (ω t : ℝ) (Ψ : (H0Op ω).domain) :
    HasDerivAt (fun s : ℝ ↦ evolH0 ω s (Ψ : SpinBosonH))
      ((-Complex.I) • evolH0 ω t (H0Op ω Ψ)) t := by
  simpa only [← evolH0_eq_pvm] using pvmUnitaryGroup_hasDerivAt (isSelfAdjoint_H0Op ω) t Ψ

theorem evolH0_coreToHilbert_hasDerivAt (ω t : ℝ) (Φ : SpinBosonCore) :
    HasDerivAt (fun s : ℝ ↦ evolH0 ω s (coreToHilbert Φ))
      ((-Complex.I) • evolH0 ω t (coreToHilbert (H0Core ω Φ))) t := by
  have hmem : coreToHilbert Φ ∈ (H0Op ω).domain :=
    (core_le_H0Op ω).1 (coreToHilbert_mem_schwartzCore Φ)
  have heq : H0Op ω ⟨coreToHilbert Φ, hmem⟩ = coreToHilbert (H0Core ω Φ) := by
    rw [← (core_le_H0Op ω).2 (x := ⟨coreToHilbert Φ, coreToHilbert_mem_schwartzCore Φ⟩)
      (y := ⟨coreToHilbert Φ, hmem⟩) rfl, liftCorePMap_coreToHilbert]
  simpa only [heq] using hasDerivAt_evolH0 ω t ⟨coreToHilbert Φ, hmem⟩

private theorem inner_jcState_evolH2 (lam Δ t : ℝ) (p : Fin 2 × ℕ) (Ψ : SpinBosonH) :
    ⟪jcState lam Δ p, evolH2 lam Δ t Ψ⟫_ℂ =
      Complex.exp (-(Complex.I * (t : ℂ) * (h2Eig lam Δ p : ℂ))) * ⟪jcState lam Δ p, Ψ⟫_ℂ := by
  rw [← ContinuousLinearMap.adjoint_inner_left, evolH2_adjoint, evolH2_jcState,
    spinBoson_inner_smul_left, ← Complex.exp_conj]
  congr 2
  simp [mul_assoc]

theorem evolH2_mem_NtotOp_domain (lam Δ t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ NtotOp.domain) :
    evolH2 lam Δ t Ψ ∈ NtotOp.domain := by
  rw [NtotOp_eq_diagBasisOp_jcHilbertBasis lam Δ, mem_diagBasisOp_domain_iff] at hΨ ⊢
  refine hΨ.congr fun p ↦ ?_
  rw [coe_jcHilbertBasis, inner_jcState_evolH2, norm_mul, Complex.norm_exp,
    show (-(Complex.I * (t : ℂ) * (h2Eig lam Δ p : ℂ))).re = 0 by simp, Real.exp_zero, one_mul]

theorem NtotOp_evolH2 (lam Δ t : ℝ) (Ψ : NtotOp.domain) :
    NtotOp ⟨evolH2 lam Δ t (Ψ : SpinBosonH), evolH2_mem_NtotOp_domain lam Δ t Ψ.2⟩ =
      evolH2 lam Δ t (NtotOp Ψ) := by
  apply (jcHilbertBasis lam Δ).repr.injective
  ext p
  rw [jcHilbertBasis_repr_apply, jcHilbertBasis_repr_apply]
  have h1 : NtotOp ⟨evolH2 lam Δ t (Ψ : SpinBosonH), evolH2_mem_NtotOp_domain lam Δ t Ψ.2⟩ =
      diagBasisOp (jcHilbertBasis lam Δ) jcNtotEig
        ⟨evolH2 lam Δ t (Ψ : SpinBosonH), by
          rw [← NtotOp_eq_diagBasisOp_jcHilbertBasis lam Δ]
          exact evolH2_mem_NtotOp_domain lam Δ t Ψ.2⟩ := by
    rw [LinearPMap.congr_fun (NtotOp_eq_diagBasisOp_jcHilbertBasis lam Δ) _ _]
  have h2 : NtotOp Ψ = diagBasisOp (jcHilbertBasis lam Δ) jcNtotEig
      ⟨(Ψ : SpinBosonH), by rw [← NtotOp_eq_diagBasisOp_jcHilbertBasis lam Δ]; exact Ψ.2⟩ :=
    LinearPMap.congr_fun (NtotOp_eq_diagBasisOp_jcHilbertBasis lam Δ) _ _
  rw [h1, ← coe_jcHilbertBasis lam Δ, inner_basis_diagBasisOp, coe_jcHilbertBasis,
    inner_jcState_evolH2, inner_jcState_evolH2, h2, ← coe_jcHilbertBasis lam Δ,
    inner_basis_diagBasisOp]
  ring

theorem re_inner_NtotOp_evolH2 (lam Δ t : ℝ) (Ψ : NtotOp.domain) :
    (⟪evolH2 lam Δ t (Ψ : SpinBosonH),
      NtotOp ⟨evolH2 lam Δ t (Ψ : SpinBosonH), evolH2_mem_NtotOp_domain lam Δ t Ψ.2⟩⟫_ℂ).re =
      (⟪(Ψ : SpinBosonH), NtotOp Ψ⟫_ℂ).re := by
  rw [NtotOp_evolH2, inner_evolH2]

theorem evolH2_mem_numberOp_domain (lam Δ t : ℝ) {Ψ : SpinBosonH} (hΨ : Ψ ∈ numberOp.domain) :
    evolH2 lam Δ t Ψ ∈ numberOp.domain := by
  rw [numberOp_domain_eq_NtotOp_domain] at hΨ ⊢
  exact evolH2_mem_NtotOp_domain lam Δ t hΨ

end Papers.arxiv_2301_02269
