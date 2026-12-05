module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Annika Moucha, "Spectral synthesis of the
   invariant Laplacian and complexified spherical harmonics", arXiv:2312.12931,
   https://arxiv.org/abs/2312.12931, DOI: https://doi.org/10.4064/sm240507-14-1. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Papers.arxiv_2312_12931.OmegaLaplacian
public import Papers.arxiv_2312_12931.PFMSchauderBasis

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.SpecialFunctions.PolarCoord
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Spectral Synthesis of the Invariant Laplacian $\Delta_{zw}$ on $\mathcal{H}(\Omega)$

Formalization of the eigenfunction equation $\Delta_{zw} P_n^{-m} = 4 m (m + 1) P_n^{-m}$,
the full spectral synthesis and eigenspace characterization $X_\mu(\Omega)$ on
$\mathcal{H}(\Omega)$, the $(-n)$-$\Omega$-homogeneity uniqueness theorem, and the canonical
Hilbert-space structure on each finite-dimensional eigenspace $X_{4 m (m + 1)}(\Omega)$ with
orthonormal Hilbert basis $\{Y_n^{-m}\}_{|n| \le m}$ from Annika Moucha, *Spectral synthesis of
the invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`), verified under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_12931.laplaceOmega_pfmOmega`,
  `Papers.arxiv_2312_12931.pfmOmega_mem_eigenspaceOmega`,
  `Papers.arxiv_2312_12931.pfmCoordCLM_laplaceOmega`,
  `Papers.arxiv_2312_12931.pfmCoeff_laplaceOmega`.
* `Papers.arxiv_2312_12931.four_mul_add_one_injective`,
  `Papers.arxiv_2312_12931.eigenspaceOmega_eq_span_pfm`,
  `Papers.arxiv_2312_12931.eigenspaceOmega_eq_bot_of_forall_ne`,
  `Papers.arxiv_2312_12931.pfmEigenspaceBasis`,
  `Papers.arxiv_2312_12931.finrank_eigenspaceOmega`.
* `Papers.arxiv_2312_12931.eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_unitCircle`,
  `Papers.arxiv_2312_12931.eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_omegaScale`.
* `Papers.arxiv_2312_12931.OmegaEigenspaceHilbert`,
  `Papers.arxiv_2312_12931.omegaEigenspaceHilbertEquiv`,
  `Papers.arxiv_2312_12931.omegaEigenspaceHilbert_inner_pfm`,
  `Papers.arxiv_2312_12931.orthonormal_orthonormalPFM_hilbert`,
  `Papers.arxiv_2312_12931.orthonormalPFMEigenspaceHilbertBasis`.

## Source correspondence

* Section 3 (`l.539`): `laplaceOmega_pfmOmega`, `pfmOmega_mem_eigenspaceOmega`,
  `eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_unitCircle`,
  `eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_omegaScale`.
* `\label{rem:PFMSchauderbasisIntro}`(a) (`l.560–564`): `pfmCoordCLM_laplaceOmega`,
  `eigenspaceOmega_eq_span_pfm`, `eigenspaceOmega_eq_bot_of_forall_ne`, `pfmEigenspaceBasis`,
  `finrank_eigenspaceOmega`.
* `\label{cor:eigenspaceHilbertspaceIntro}` (`l.540–546`): `OmegaEigenspaceHilbert`,
  `omegaEigenspaceHilbertEquiv`, `omegaEigenspaceHilbert_inner_pfm`,
  `orthonormalPFMEigenspaceHilbertBasis`.

## Formalization Notes

None.
-/

public section

open Filter Function MeasureTheory Module Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace Real

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Eigenfunction property and spectral synthesis of $\Delta_{zw}$ -/

/-- **Eigenfunction equation (`l.539`)**: for every `m : ℕ` and `n : ℤ`,
$$\Delta_{zw} P_n^{-m} = 4 m (m + 1) P_n^{-m}.$$ -/
theorem laplaceOmega_pfmOmega (m : ℕ) (n : ℤ) :
    laplaceOmega (pfmOmega m n) = (4 * (m : ℂ) * ((m : ℂ) + 1)) • pfmOmega m n := by
  refine sub_eq_zero.mp (eq_zero_of_eqOn_affine _ fun z w hzw ↦ ?_)
  have haff : (z, w) ∈ affineOmegaSet := mem_affineOmegaSet_iff.mpr hzw
  have heq : ((((pfmOmega m n : holomorphicFunctionsOmega) : C(OmegaDomain, ℂ)) ∘
      chart00Fun)) = pfmFun m n ∘ chart00Fun := by
    ext q; exact coe_pfmOmega_apply m n (chart00Fun q)
  simp only [Subalgebra.coe_sub, Subalgebra.coe_smul, ContinuousMap.sub_apply,
    ContinuousMap.smul_apply, smul_eq_mul]
  rw [laplaceOmega_coeProdOmega _ z w hzw, mixedPartialZW_def, heq]
  have hpfm := affineLaplacian_pfmFun m n haff
  simp_rw [partialW_def]
  rw [← chart00Fun_apply haff, coe_pfmOmega_apply]
  exact sub_eq_zero.mpr hpfm

/-- Every Poisson Fourier mode $P_n^{-m}$ belongs to the $4m(m+1)$-eigenspace of `laplaceOmega`. -/
theorem pfmOmega_mem_eigenspaceOmega (m : ℕ) (n : ℤ) :
    pfmOmega m n ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
  rw [mem_eigenspaceOmega_iff]
  exact laplaceOmega_pfmOmega m n

/-- Eigenvalue action of `laplaceOmega` on the Schauder coordinate functionals `pfmCoordCLM u`. -/
theorem pfmCoordCLM_laplaceOmega (u : pfmIndex) (F : holomorphicFunctionsOmega) :
    pfmCoordCLM u (laplaceOmega F) = (4 * (u.1.1 : ℂ) * ((u.1.1 : ℂ) + 1)) * pfmCoordCLM u F := by
  have hsum := laplaceOmega.hasSum (hasSum_pfmOmega F)
  have hterm : (fun v : pfmIndex ↦ laplaceOmega (pfmCoeff v.1.1 v.1.2 F • pfmOmega v.1.1 v.1.2)) =
      fun v : pfmIndex ↦ ((4 * (v.1.1 : ℂ) * ((v.1.1 : ℂ) + 1)) * pfmCoeff v.1.1 v.1.2 F) •
        pfmOmega v.1.1 v.1.2 := by
    ext v
    rw [map_smul, laplaceOmega_pfmOmega, smul_smul, mul_comm (pfmCoeff v.1.1 v.1.2 F)]
  rw [hterm] at hsum
  have hcoord := eq_pfmCoeff_of_hasSum hsum u
  rw [pfmCoordCLM_apply, pfmCoordCLM_apply]
  exact hcoord.symm

/-- Spectral action on PFM coefficients: $c_{n, m}(\Delta_{zw} F) = 4 m (m + 1) c_{n, m}(F)$. -/
theorem pfmCoeff_laplaceOmega (m : ℕ) (n : ℤ) (F : holomorphicFunctionsOmega) :
    pfmCoeff m n (laplaceOmega F) = (4 * (m : ℂ) * ((m : ℂ) + 1)) * pfmCoeff m n F := by
  by_cases hnm : n.natAbs ≤ m
  · let u : pfmIndex := ⟨(m, n), hnm⟩
    simpa only [pfmCoordCLM_apply] using pfmCoordCLM_laplaceOmega u F
  · have hlt : m < n.natAbs := not_le.mp hnm
    simp [pfmCoeff_eq_zero_of_lt hlt]

/-- Injectivity of the eigenvalue map $m \mapsto 4 m (m + 1)$ on $\mathbb{N}$. -/
theorem four_mul_add_one_injective :
    Function.Injective (fun m : ℕ ↦ (4 * (m : ℂ) * ((m : ℂ) + 1))) := by
  intro m p hmp
  have hreal : ((4 * m * (m + 1) : ℕ) : ℂ) = ((4 * p * (p + 1) : ℕ) : ℂ) := by
    push_cast; exact hmp
  have hnat : 4 * m * (m + 1) = 4 * p * (p + 1) := Nat.cast_injective hreal
  nlinarith

/-- Characterization of PFM coordinates for elements in `eigenspaceOmega μ`: every `pfmCoeff u`
vanishes unless `4 * u.1.1 * (u.1.1 + 1) = μ`. -/
theorem pfmCoeff_eq_zero_of_mem_eigenspaceOmega {μ : ℂ} {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega μ) {m : ℕ} (n : ℤ)
    (hm : 4 * (m : ℂ) * ((m : ℂ) + 1) ≠ μ) : pfmCoeff m n F = 0 := by
  have h1 : pfmCoeff m n (laplaceOmega F) = μ * pfmCoeff m n F := by
    rw [mem_eigenspaceOmega_iff.mp hF, pfmCoeff_def, pfmCoeff_def, omegaPairing_smul_left]
    ring
  rw [pfmCoeff_laplaceOmega] at h1
  have hmul : (4 * (m : ℂ) * ((m : ℂ) + 1) - μ) * pfmCoeff m n F = 0 := by
    linear_combination h1
  rcases mul_eq_zero.mp hmul with h0 | h0
  · exact absurd (sub_eq_zero.mp h0) hm
  · exact h0

private def degreePfmEquiv (m : ℕ) : {n : ℤ // n.natAbs ≤ m} ≃ {u : pfmIndex // u.1.1 = m} where
  toFun n := ⟨⟨(m, n.1), n.2⟩, rfl⟩
  invFun u := ⟨u.1.1.2, by have h := u.1.2; rw [u.2] at h; exact h⟩
  left_inv _ := rfl
  right_inv u := Subtype.ext (pfmIndex.ext u.2.symm rfl)

private instance instFintypeDegreePfm (m : ℕ) : Fintype {n : ℤ // n.natAbs ≤ m} :=
  Fintype.ofEquiv {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)}
    { toFun := fun n ↦ ⟨n.1, by rcases Finset.mem_Icc.mp n.2 with ⟨h1, h2⟩; omega⟩
      invFun := fun n ↦ ⟨n.1, Finset.mem_Icc.mpr ⟨by have := n.2; omega, by have := n.2; omega⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- **Spectral synthesis of $\Delta_{zw}$ eigenspaces (`\label{rem:PFMSchauderbasisIntro}`(a))**:
for every `m : ℕ`,
$$X_{4 m (m + 1)}(\Omega) = \mathrm{span}_{\mathbb{C}}\{P_n^{-m} : |n| \le m\}.$$ -/
theorem eigenspaceOmega_eq_span_pfm (m : ℕ) :
    eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) =
      Submodule.span ℂ (Set.range fun n : {n : ℤ // n.natAbs ≤ m} ↦ pfmOmega m n.1) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro F hF
    let f : pfmIndex → holomorphicFunctionsOmega :=
      fun u ↦ pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2
    let s : Set pfmIndex := {u : pfmIndex | u.1.1 = m}
    have hsupp : Function.support f ⊆ s := by
      intro u hu
      by_contra hum
      have hne : 4 * (u.1.1 : ℂ) * ((u.1.1 : ℂ) + 1) ≠ 4 * (m : ℂ) * ((m : ℂ) + 1) :=
        fun h ↦ hum (four_mul_add_one_injective h)
      exact hu (by simp [f, pfmCoeff_eq_zero_of_mem_eigenspaceOmega hF u.1.2 hne])
    have hfin_sum : HasSum (fun u : {u : pfmIndex // u.1.1 = m} ↦ f u.1) F :=
      (hasSum_subtype_iff_of_support_subset hsupp).mpr (hasSum_pfmOmega F)
    have heqv := (degreePfmEquiv m).hasSum_iff.mpr hfin_sum
    have hF_eq : F = ∑ n : {n : ℤ // n.natAbs ≤ m}, pfmCoeff m n.1 F • pfmOmega m n.1 :=
      ((hasSum_fintype _).unique heqv).symm
    rw [hF_eq]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩)
  · rintro _ ⟨n, rfl⟩
    exact pfmOmega_mem_eigenspaceOmega m n.1

/-- Every complex scalar $\mu \notin \{4 m (m + 1) \mid m \in \mathbb{N}\}$ has trivial
$\Delta_{zw}$-eigenspace. -/
theorem eigenspaceOmega_eq_bot_of_forall_ne {μ : ℂ}
    (hμ : ∀ m : ℕ, μ ≠ 4 * (m : ℂ) * ((m : ℂ) + 1)) : eigenspaceOmega μ = ⊥ := by
  rw [eq_bot_iff]
  intro F hF
  rw [Submodule.mem_bot]
  have h0 : HasSum (fun _ : pfmIndex ↦ (0 : holomorphicFunctionsOmega)) F := by
    refine (hasSum_pfmOmega F).congr_fun fun u ↦ ?_
    rw [pfmCoeff_eq_zero_of_mem_eigenspaceOmega hF u.1.2 (hμ u.1.1).symm, zero_smul]
  exact (hasSum_zero.unique h0).symm

private lemma linearIndependent_pfmOmega_deg (m : ℕ) :
    LinearIndependent ℂ (fun n : {n : ℤ // n.natAbs ≤ m} ↦ pfmOmega m n.1) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg n
  have h := congrArg (pfmCoordCLM ⟨(m, n.1), n.2⟩) hg
  rw [map_sum, map_zero] at h
  have hsingle : (∑ k : {k : ℤ // k.natAbs ≤ m},
      (pfmCoordCLM ⟨(m, n.1), n.2⟩) (g k • pfmOmega m k.1)) = g n := by
    calc (∑ k : {k : ℤ // k.natAbs ≤ m},
            (pfmCoordCLM ⟨(m, n.1), n.2⟩) (g k • pfmOmega m k.1))
        = ∑ k : {k : ℤ // k.natAbs ≤ m},
            g k * (if ⟨(m, n.1), n.2⟩ = (⟨(m, k.1), k.2⟩ : pfmIndex) then 1 else 0) := by
          refine Finset.sum_congr rfl fun k _ ↦ ?_
          rw [map_smul, smul_eq_mul]
          congr 1
          exact pfmCoordCLM_pfmOmega ⟨(m, n.1), n.2⟩ ⟨(m, k.1), k.2⟩
      _ = g n := by
          rw [Finset.sum_eq_single n]
          · simp
          · intro k _ hkn
            have hne : (⟨(m, n.1), n.2⟩ : pfmIndex) ≠ ⟨(m, k.1), k.2⟩ :=
              fun heq ↦ hkn (Subtype.ext (congrArg (fun u : pfmIndex ↦ u.1.2) heq).symm)
            rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, mul_zero]
          · intro hnot; exact absurd (Finset.mem_univ n) hnot
  exact hsingle.symm.trans h

/-- Finite algebraic basis `{P_n^{-m} : |n| ≤ m}` of the eigenspace
`eigenspaceOmega (4 * m * (m + 1))`. -/
def pfmEigenspaceBasis (m : ℕ) :
    Module.Basis {n : ℤ // n.natAbs ≤ m} ℂ (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :=
  Module.Basis.mk (v := fun n ↦ ⟨pfmOmega m n.1, pfmOmega_mem_eigenspaceOmega m n.1⟩)
    ((linearIndependent_pfmOmega_deg m).of_comp
      (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))).subtype)
    (by
      intro x _
      rcases x with ⟨F, hF⟩
      rw [eigenspaceOmega_eq_span_pfm] at hF
      rw [Submodule.mem_span_range_iff_exists_fun] at hF ⊢
      rcases hF with ⟨c, hc⟩
      refine ⟨c, Subtype.ext ?_⟩
      simpa using hc)

@[simp] theorem coe_pfmEigenspaceBasis (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ((pfmEigenspaceBasis m n : eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
      holomorphicFunctionsOmega) = pfmOmega m n.1 := by
  rw [pfmEigenspaceBasis, Module.Basis.coe_mk]

/-- **Dimension of the $4 m (m + 1)$-eigenspace (`\label{rem:PFMSchauderbasisIntro}`(a))**:
$$\dim_{\mathbb{C}} X_{4 m (m + 1)}(\Omega) = 2 m + 1.$$ -/
theorem finrank_eigenspaceOmega (m : ℕ) :
    Module.finrank ℂ (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) = 2 * m + 1 := by
  rw [Module.finrank_eq_card_basis (pfmEigenspaceBasis m)]
  have hcard : Fintype.card {n : ℤ // n.natAbs ≤ m} =
      Fintype.card {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)} :=
    Fintype.card_congr
      { toFun := fun n ↦ ⟨n.1, Finset.mem_Icc.mpr ⟨by have := n.2; omega, by have := n.2; omega⟩⟩
        invFun := fun n ↦ ⟨n.1, by rcases Finset.mem_Icc.mp n.2 with ⟨h1, h2⟩; omega⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  rw [hcard, Fintype.card_coe, Int.card_Icc]
  omega

/-- Each eigenspace $X_\mu(\Omega)$ is finite-dimensional over `ℂ`. -/
instance instFiniteDimensionalEigenspaceOmega (μ : ℂ) :
    FiniteDimensional ℂ (eigenspaceOmega μ) := by
  by_cases h : ∃ m : ℕ, μ = 4 * (m : ℂ) * ((m : ℂ) + 1)
  · rcases h with ⟨m, rfl⟩
    exact Module.Finite.of_basis (pfmEigenspaceBasis m)
  · push Not at h
    rw [eigenspaceOmega_eq_bot_of_forall_ne h]
    infer_instance

/-! ### 2. $(-n)$-$\Omega$-homogeneity uniqueness -/

private lemma omegaPairing_rotation_vanish {F : holomorphicFunctionsOmega} {m : ℕ} {n k : ℤ}
    (hk : k ≠ n)
    (hscale : ∀ (ξ : ℂ) (hξ : ‖ξ‖ = 1) (p : OmegaDomain),
      (F : C(OmegaDomain, ℂ))
        (omegaScale (Units.mk0 ξ (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))) p) =
      ξ ^ (-n) * (F : C(OmegaDomain, ℂ)) p) :
    omegaPairing F (pfmOmega m k) = 0 := by
  have hcongr_polar : ∀ x ∈ Ioi (0 : ℝ) ×ˢ Ioo (-Real.pi) Real.pi,
      x.1 • (((F : C(OmegaDomain, ℂ)) (ellHatC ((Complex.polarCoord.symm x : ℂ) : OnePoint ℂ))) *
        conj ((pfmOmega m k : C(OmegaDomain, ℂ))
          (ellHatC ((Complex.polarCoord.symm x : ℂ) : OnePoint ℂ))) *
        (OnePoint.fubiniStudyDensity (Complex.polarCoord.symm x) : ℂ)) =
      ((x.1 : ℂ) *
        ((F : C(OmegaDomain, ℂ)) (ellHatC ((x.1 : ℂ) : OnePoint ℂ)) *
          conj ((pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC ((x.1 : ℂ) : OnePoint ℂ))) *
          (OnePoint.fubiniStudyDensity (x.1 : ℂ) : ℂ))) *
      Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (x.2 : ℂ)) := fun ⟨r, φ⟩ ⟨hr, _⟩ ↦ by
    dsimp only at hr ⊢
    rw [mem_Ioi] at hr
    let η : ℂ := Complex.exp (Complex.I * (φ : ℂ))
    have hη : ‖η‖ = 1 := by
      dsimp only [η]
      rw [mul_comm Complex.I (φ : ℂ)]
      exact Complex.norm_exp_ofReal_mul_I φ
    have hη0 : η ≠ 0 := norm_ne_zero_iff.mp (by rw [hη]; exact one_ne_zero)
    let γφ : ℂˣ := Units.mk0 η hη0
    have hη_conj : conj η = η⁻¹ := by
      have hmul : η * conj η = 1 := by
        rw [Complex.mul_conj', hη]; norm_num
      exact eq_inv_of_mul_eq_one_right (by simpa [mul_comm] using hmul)
    have hp : Complex.polarCoord.symm (r, φ) = (r : ℂ) * η := by
      dsimp only [η]
      rw [Complex.polarCoord_symm_apply, mul_comm Complex.I (φ : ℂ), Complex.exp_mul_I,
        Complex.ofReal_cos, Complex.ofReal_sin]
    have hell_φ : ellHatC (((r : ℂ) * η : ℂ) : OnePoint ℂ) =
        omegaScale γφ (ellHatC ((r : ℂ) : OnePoint ℂ)) :=
      OmegaDomain.ext (by
        rw [omegaScale_apply]
        simp only [fst_ellHatC, snd_ellHatC, scaleOnePoint_coe, Units.val_inv_eq_inv_val,
          γφ, Units.val_mk0, negConjOnePoint_coe]
        exact Prod.ext (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) (mul_comm _ _))
          (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) (by
            rw [map_mul, Complex.conj_ofReal, hη_conj]; ring)))
    have hFφ : (F : C(OmegaDomain, ℂ)) (ellHatC (((r : ℂ) * η : ℂ) : OnePoint ℂ)) =
        η ^ (-n) * (F : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ)) := by
      rw [hell_φ]; exact hscale η hη _
    have hPφ : (pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC (((r : ℂ) * η : ℂ) : OnePoint ℂ)) =
        η ^ (-k) * (pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ)) := by
      rw [hell_φ, coe_pfmOmega_apply, coe_pfmOmega_apply, pfmFun_omegaScale]; rfl
    have hPφ_conj : conj ((pfmOmega m k : C(OmegaDomain, ℂ))
        (ellHatC (((r : ℂ) * η : ℂ) : OnePoint ℂ))) =
        η ^ k * conj ((pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ))) := by
      rw [hPφ, map_mul, map_zpow₀, hη_conj, inv_zpow, ← zpow_neg, neg_neg]
    have hexp : η ^ (-n) * η ^ k = Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (φ : ℂ)) := by
      rw [← zpow_add₀ hη0, show η = Complex.exp (Complex.I * (φ : ℂ)) from rfl,
        ← Complex.exp_int_mul]
      push_cast; congr 1; ring
    have hdens : OnePoint.fubiniStudyDensity ((r : ℂ) * η) =
        OnePoint.fubiniStudyDensity (r : ℂ) := by
      rw [OnePoint.fubiniStudyDensity_def, OnePoint.fubiniStudyDensity_def, norm_mul, hη, mul_one]
    rw [hp, hdens, hFφ, hPφ_conj, Complex.real_smul]
    calc (r : ℂ) *
          (η ^ (-n) * (F : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ)) *
            (η ^ k * conj ((pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ)))) *
            (OnePoint.fubiniStudyDensity (r : ℂ) : ℂ))
        = (r : ℂ) * ((F : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ)) *
            conj ((pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ))) *
            (OnePoint.fubiniStudyDensity (r : ℂ) : ℂ)) * (η ^ (-n) * η ^ k) := by ring
      _ = _ := by rw [hexp]
  have hprod : omegaPairing F (pfmOmega m k) =
      (∫ r in Ioi (0 : ℝ), (r : ℂ) *
        ((F : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ)) *
          conj ((pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ))) *
          (OnePoint.fubiniStudyDensity (r : ℂ) : ℂ))) *
      (∫ φ in Ioo (-Real.pi) Real.pi,
        Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (φ : ℂ))) := by
    rw [omegaPairing_def, ← Complex.integral_comp_polarCoord_symm, _root_.polarCoord_target,
      setIntegral_congr_fun (measurableSet_Ioi.prod measurableSet_Ioo) hcongr_polar,
      Measure.volume_eq_prod,
      setIntegral_prod_mul (f := fun r : ℝ ↦ (r : ℂ) *
        ((F : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ)) *
          conj ((pfmOmega m k : C(OmegaDomain, ℂ)) (ellHatC ((r : ℂ) : OnePoint ℂ))) *
          (OnePoint.fubiniStudyDensity (r : ℂ) : ℂ)))
        (g := fun φ : ℝ ↦ Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (φ : ℂ)))]
  have hzero : (∫ φ in Ioo (-Real.pi) Real.pi,
      Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (φ : ℂ))) = 0 := by
    rw [← integral_Ioc_eq_integral_Ioo,
      ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -Real.pi ≤ Real.pi)]
    let c : ℂ := Complex.I * ((k - n : ℤ) : ℂ)
    have hc : c ≠ 0 := mul_ne_zero Complex.I_ne_zero (Int.cast_ne_zero.mpr (sub_ne_zero.mpr hk))
    have hderiv : ∀ φ ∈ uIcc (-Real.pi) Real.pi,
        HasDerivAt (fun t : ℝ ↦ Complex.exp (c * (t : ℂ)) / c)
          (Complex.exp (c * (φ : ℂ))) φ := fun φ _ ↦ by
      have hd1 : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c φ :=
        ((hasDerivAt_id φ).ofReal_comp.const_mul c).congr_deriv (by simp)
      exact ((hd1.cexp).div_const c).congr_deriv (mul_div_cancel_right₀ _ hc)
    have hint : IntervalIntegrable (fun φ : ℝ ↦ Complex.exp (c * (φ : ℂ)))
        volume (-Real.pi) Real.pi :=
      (Complex.continuous_exp.comp
        (continuous_const.mul Complex.continuous_ofReal)).intervalIntegrable _ _
    rw [show (∫ φ in (-Real.pi)..Real.pi, Complex.exp (Complex.I * ((k - n : ℤ) : ℂ) * (φ : ℂ))) =
        ∫ φ in (-Real.pi)..Real.pi, Complex.exp (c * (φ : ℂ)) from rfl,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint]
    have hper : Complex.exp (c * (Real.pi : ℂ)) = Complex.exp (c * ((-Real.pi : ℝ) : ℂ)) := by
      have harg : c * (Real.pi : ℂ) =
          c * ((-Real.pi : ℝ) : ℂ) + ((k - n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
        simp only [c, Complex.ofReal_neg]; ring
      rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
    rw [hper, sub_self]
  rw [hprod, hzero, mul_zero]

private lemma pfmCoeff_eq_zero_of_unitCircle_scale {F : holomorphicFunctionsOmega} {m : ℕ}
    {n k : ℤ} (hk : k ≠ n)
    (hscale : ∀ (ξ : ℂ) (hξ : ‖ξ‖ = 1) (p : OmegaDomain),
      (F : C(OmegaDomain, ℂ))
        (omegaScale (Units.mk0 ξ (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))) p) =
      ξ ^ (-n) * (F : C(OmegaDomain, ℂ)) p) :
    pfmCoeff m k F = 0 := by
  rw [pfmCoeff_def, omegaPairing_rotation_vanish hk hscale, mul_zero]

/-- **$(-n)$-$\Omega$-homogeneity uniqueness (`l.539`)**: if $F \in X_{4 m (m + 1)}(\Omega)$
satisfies the unit-circle scaling condition
$F(\xi z, \xi^{-1} w) = \xi^{-n} F(z, w)$ for all $|\xi| = 1$ and $(z, w) \in \Omega$, then
$F = c \cdot P_n^{-m}$ for a unique scalar $c \in \mathbb{C}$. -/
theorem eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_unitCircle {m : ℕ} {n : ℤ}
    {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (hscale : ∀ (ξ : ℂ) (hξ : ‖ξ‖ = 1) (p : OmegaDomain),
      (F : C(OmegaDomain, ℂ))
        (omegaScale (Units.mk0 ξ (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))) p) =
      ξ ^ (-n) * (F : C(OmegaDomain, ℂ)) p) :
    ∃ c : ℂ, F = c • pfmOmega m n := by
  refine ⟨pfmCoeff m n F, ?_⟩
  have hsum : HasSum (fun u : pfmIndex ↦ pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2) F :=
    hasSum_pfmOmega F
  have hvan : ∀ u : pfmIndex, u.1.1 ≠ m ∨ u.1.2 ≠ n →
      pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2 = 0 := by
    rintro ⟨⟨p, k⟩, hkp⟩ (hpm | hkn)
    · have hne : 4 * (p : ℂ) * ((p : ℂ) + 1) ≠ 4 * (m : ℂ) * ((m : ℂ) + 1) :=
        fun h ↦ hpm (four_mul_add_one_injective h)
      rw [pfmCoeff_eq_zero_of_mem_eigenspaceOmega hF k hne, zero_smul]
    · rw [pfmCoeff_eq_zero_of_unitCircle_scale hkn hscale, zero_smul]
  by_cases hnm : n.natAbs ≤ m
  · let u₀ : pfmIndex := ⟨(m, n), hnm⟩
    have hcongr : (fun u : pfmIndex ↦ pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2) =
        fun u : pfmIndex ↦ if u = u₀ then pfmCoeff m n F • pfmOmega m n else 0 := by
      funext u
      by_cases hu : u = u₀
      · subst hu
        exact (ite_eq_left_iff.mpr fun h ↦ absurd rfl h).symm
      · have hne : u.1.1 ≠ m ∨ u.1.2 ≠ n := by
          by_contra hboth
          push Not at hboth
          exact hu (pfmIndex.ext hboth.1 hboth.2)
        rw [ite_eq_right_iff.mpr fun h ↦ absurd h hu, hvan u hne]
    rw [hcongr] at hsum
    exact ((hasSum_ite_eq u₀ _).unique hsum).symm
  · have hlt : m < n.natAbs := not_le.mp hnm
    have hcongr : (fun u : pfmIndex ↦ pfmCoeff u.1.1 u.1.2 F • pfmOmega u.1.1 u.1.2) =
        fun _ : pfmIndex ↦ (0 : holomorphicFunctionsOmega) := by
      funext u
      have hne : u.1.1 ≠ m ∨ u.1.2 ≠ n := by
        by_contra hboth
        push Not at hboth
        have hu2 : u.1.2.natAbs ≤ u.1.1 := u.2
        rw [hboth.1, hboth.2] at hu2
        omega
      exact hvan u hne
    rw [hcongr] at hsum
    have hF0 : F = 0 := (hasSum_zero.unique hsum).symm
    rw [hF0, pfmOmega_eq_zero_of_lt hlt, smul_zero]

/-- **$(-n)$-$\Omega$-homogeneity uniqueness (`l.539`, full `ℂˣ` scaling hypothesis)**:
if $F \in X_{4 m (m + 1)}(\Omega)$ satisfies $F(\gamma z, \gamma^{-1} w) = \gamma^{-n} F(z, w)$
for all $\gamma \in \mathbb{C}^*$, then $F = c \cdot P_n^{-m}$ for some $c \in \mathbb{C}$. -/
theorem eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_omegaScale {m : ℕ} {n : ℤ}
    {F : holomorphicFunctionsOmega}
    (hF : F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)))
    (hscale : ∀ (γ : ℂˣ) (p : OmegaDomain),
      (F : C(OmegaDomain, ℂ)) (omegaScale γ p) = (γ : ℂ) ^ (-n) * (F : C(OmegaDomain, ℂ)) p) :
    ∃ c : ℂ, F = c • pfmOmega m n :=
  eq_smul_pfmOmega_of_mem_eigenspaceOmega_of_unitCircle hF fun ξ hξ p ↦
    hscale (Units.mk0 ξ (norm_ne_zero_iff.mp (by rw [hξ]; exact one_ne_zero))) p

/-! ### 3. Hilbert space structure on $X_{4 m (m + 1)}(\Omega)$ -/

/-- Wrapper type equipping the finite-dimensional eigenspace
$X_{4 m (m + 1)}(\Omega) \subseteq \mathcal{H}(\Omega)$ with the Hilbert inner product induced by
`omegaPairing` (so `‖x‖ ^ 2 = (omegaPairing x x).re` and `{Y_n^{-m}}_{|n| ≤ m}` forms an
orthonormal `HilbertBasis`). -/
structure OmegaEigenspaceHilbert (m : ℕ) where
  /-- Underlying vector in `eigenspaceOmega (4 * m * (m + 1))`. -/
  toSubmodule : eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))

namespace OmegaEigenspaceHilbert

@[ext] theorem ext {m : ℕ} {x y : OmegaEigenspaceHilbert m}
    (h : x.toSubmodule = y.toSubmodule) : x = y := by
  cases x; cases y; simp_all

instance instZero (m : ℕ) : Zero (OmegaEigenspaceHilbert m) := ⟨⟨0⟩⟩
instance instAdd (m : ℕ) : Add (OmegaEigenspaceHilbert m) :=
  ⟨fun x y ↦ ⟨x.toSubmodule + y.toSubmodule⟩⟩
instance instNeg (m : ℕ) : Neg (OmegaEigenspaceHilbert m) := ⟨fun x ↦ ⟨-x.toSubmodule⟩⟩

instance instAddCommGroup (m : ℕ) : AddCommGroup (OmegaEigenspaceHilbert m) where
  add_assoc x y z := ext (add_assoc _ _ _)
  zero_add x := ext (zero_add _)
  add_zero x := ext (add_zero _)
  neg_add_cancel x := ext (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := ext (add_comm _ _)

instance instModule (m : ℕ) : Module ℂ (OmegaEigenspaceHilbert m) where
  smul c x := ⟨c • x.toSubmodule⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] lemma toSubmodule_zero (m : ℕ) : (0 : OmegaEigenspaceHilbert m).toSubmodule = 0 := rfl

@[simp] lemma toSubmodule_add {m : ℕ} (x y : OmegaEigenspaceHilbert m) :
    (x + y).toSubmodule = x.toSubmodule + y.toSubmodule := rfl

@[simp] lemma toSubmodule_neg {m : ℕ} (x : OmegaEigenspaceHilbert m) :
    (-x).toSubmodule = -x.toSubmodule := rfl

@[simp] lemma toSubmodule_smul {m : ℕ} (c : ℂ) (x : OmegaEigenspaceHilbert m) :
    (c • x).toSubmodule = c • x.toSubmodule := rfl

instance instInner (m : ℕ) : Inner ℂ (OmegaEigenspaceHilbert m) :=
  ⟨fun x y ↦ omegaPairing y.toSubmodule.1 x.toSubmodule.1⟩

/-- `InnerProductSpace.Core` on `OmegaEigenspaceHilbert m` given by
`⟪x, y⟫ = omegaPairing y.toSubmodule.1 x.toSubmodule.1 = conj (omegaPairing x.1 y.1)` (matching
Mathlib's conjugate-linear-first, linear-second convention). -/
@[instance_reducible] noncomputable def innerProductCore (m : ℕ) :
    InnerProductSpace.Core ℂ (OmegaEigenspaceHilbert m) where
  toInner := instInner m
  conj_inner_symm x y := (omegaPairing_conj_symm x.toSubmodule.1 y.toSubmodule.1).symm
  re_inner_nonneg x := omegaPairing_self_re_nonneg x.toSubmodule.1
  add_left x y z := by
    change omegaPairing z.toSubmodule.1 (x + y).toSubmodule.1 = _
    simp only [toSubmodule_add, Submodule.coe_add, omegaPairing_add_right]
    rfl
  smul_left x y r := by
    change omegaPairing y.toSubmodule.1 (r • x).toSubmodule.1 = _
    simp only [toSubmodule_smul, SetLike.val_smul, omegaPairing_smul_right]
    rfl
  definite x hx := by
    change omegaPairing x.toSubmodule.1 x.toSubmodule.1 = 0 at hx
    ext1
    exact Subtype.ext (omegaPairing_self_eq_zero_iff.mp hx)

instance instNormedAddCommGroup (m : ℕ) : NormedAddCommGroup (OmegaEigenspaceHilbert m) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (OmegaEigenspaceHilbert m) _ _ _
    (innerProductCore m)

instance instInnerProductSpace (m : ℕ) : InnerProductSpace ℂ (OmegaEigenspaceHilbert m) :=
  InnerProductSpace.ofCore _

end OmegaEigenspaceHilbert

@[simp] theorem omegaEigenspaceHilbert_inner_eq {m : ℕ} (x y : OmegaEigenspaceHilbert m) :
    ⟪x, y⟫_ℂ = omegaPairing y.toSubmodule.1 x.toSubmodule.1 := rfl

@[simp] theorem omegaEigenspaceHilbert_norm_sq_eq {m : ℕ} (x : OmegaEigenspaceHilbert m) :
    ‖x‖ ^ 2 = (omegaPairing x.toSubmodule.1 x.toSubmodule.1).re := by
  simpa only [omegaEigenspaceHilbert_inner_eq, RCLike.re_eq_complex_re] using
    (norm_sq_eq_re_inner (𝕜 := ℂ) x)

/-- Canonical linear equivalence between `OmegaEigenspaceHilbert m` and
`eigenspaceOmega (4 * m * (m + 1))`. -/
def omegaEigenspaceHilbertLinearEquiv (m : ℕ) :
    OmegaEigenspaceHilbert m ≃ₗ[ℂ] eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) where
  toFun x := x.toSubmodule
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensionalOmegaEigenspaceHilbert (m : ℕ) :
    FiniteDimensional ℂ (OmegaEigenspaceHilbert m) :=
  (omegaEigenspaceHilbertLinearEquiv m).symm.finiteDimensional

instance instCompleteSpaceOmegaEigenspaceHilbert (m : ℕ) :
    CompleteSpace (OmegaEigenspaceHilbert m) :=
  FiniteDimensional.completeSpace ℂ (OmegaEigenspaceHilbert m)

/-- **Topological equivalence**: on the
$(2 m + 1)$-dimensional eigenspace $X_{4 m (m + 1)}(\Omega)$, the Fubini–Study Hilbert-space norm
topology agrees with the subspace locally-uniform Fr\'echet topology. -/
def omegaEigenspaceHilbertEquiv (m : ℕ) :
    OmegaEigenspaceHilbert m ≃L[ℂ] eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) :=
  let _ : IsTopologicalAddGroup (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :=
    PolynormableSpace.isTopologicalAddGroup ℂ (eigenspaceOmega _)
  let _ : T2Space (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :=
    (instIsFrechetSpaceEigenspaceOmega _).t2Space
  (omegaEigenspaceHilbertLinearEquiv m).toContinuousLinearEquiv

theorem omegaEigenspaceHilbertEquiv_def (m : ℕ) :
    omegaEigenspaceHilbertEquiv m =
      (let _ : IsTopologicalAddGroup (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :=
        PolynormableSpace.isTopologicalAddGroup ℂ (eigenspaceOmega _)
      let _ : T2Space (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :=
        (instIsFrechetSpaceEigenspaceOmega _).t2Space
      (omegaEigenspaceHilbertLinearEquiv m).toContinuousLinearEquiv) := by
  rw [omegaEigenspaceHilbertEquiv]

@[simp] theorem omegaEigenspaceHilbertEquiv_apply {m : ℕ} (x : OmegaEigenspaceHilbert m) :
    omegaEigenspaceHilbertEquiv m x = x.toSubmodule := by
  rw [omegaEigenspaceHilbertEquiv_def]; rfl

@[simp] theorem omegaEigenspaceHilbertEquiv_symm_apply {m : ℕ}
    (y : eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    (omegaEigenspaceHilbertEquiv m).symm y = ⟨y⟩ := by
  rw [omegaEigenspaceHilbertEquiv_def]; rfl

/-- Embed the Poisson Fourier mode $P_n^{-m}$ (`|n| ≤ m`) into `OmegaEigenspaceHilbert m`. -/
def pfmOmegaHilbert (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) : OmegaEigenspaceHilbert m :=
  ⟨⟨pfmOmega m n.1, pfmOmega_mem_eigenspaceOmega m n.1⟩⟩

@[simp] theorem pfmOmegaHilbert_toSubmodule (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ((pfmOmegaHilbert m n).toSubmodule : holomorphicFunctionsOmega) = pfmOmega m n.1 := by
  rw [pfmOmegaHilbert]

/-- Pairwise orthogonality and explicit Fubini–Study norms of $\{P_n^{-m}\}_{|n| \le m}$ inside
`OmegaEigenspaceHilbert m`. -/
theorem omegaEigenspaceHilbert_inner_pfm (m : ℕ) (n q : {n : ℤ // n.natAbs ≤ m}) :
    ⟪pfmOmegaHilbert m n, pfmOmegaHilbert m q⟫_ℂ =
      if n = q then
        (m.choose n.1.natAbs : ℂ) /
          ((2 * (m : ℂ) + 1) * ((m + n.1.natAbs).choose n.1.natAbs : ℂ))
      else 0 := by
  rw [omegaEigenspaceHilbert_inner_eq, pfmOmegaHilbert_toSubmodule, pfmOmegaHilbert_toSubmodule,
    omegaPairing_pfmOmega]
  by_cases hnq : n = q
  · subst hnq; simp
  · have hne : ¬ (m = m ∧ q.1 = n.1) := fun ⟨_, h⟩ ↦ hnq (Subtype.ext h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hnq]

/-- Embed the orthonormal Poisson Fourier mode $Y_n^{-m}$ (`|n| ≤ m`) into
`OmegaEigenspaceHilbert m`. -/
def orthonormalPFMHilbert (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) : OmegaEigenspaceHilbert m :=
  orthonormalPFMScale m n.1 • pfmOmegaHilbert m n

theorem orthonormalPFMHilbert_toSubmodule (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ((orthonormalPFMHilbert m n).toSubmodule : holomorphicFunctionsOmega) =
      orthonormalPFM ⟨(m, n.1), n.2⟩ := by
  have heq : orthonormalPFMScale m n.1 • pfmOmega m n.1 =
      orthonormalPFM (⟨(m, n.1), n.2⟩ : pfmIndex) := (orthonormalPFM_def ⟨(m, n.1), n.2⟩).symm
  rw [orthonormalPFMHilbert, OmegaEigenspaceHilbert.toSubmodule_smul, SetLike.val_smul,
    pfmOmegaHilbert_toSubmodule]
  exact heq

/-- The rescaled family $\{Y_n^{-m}\}_{|n| \le m}$ is orthonormal in `OmegaEigenspaceHilbert m`. -/
theorem orthonormal_orthonormalPFM_hilbert (m : ℕ) :
    Orthonormal ℂ (orthonormalPFMHilbert m) := by
  rw [orthonormal_iff_ite]
  intro n q
  rw [omegaEigenspaceHilbert_inner_eq, orthonormalPFMHilbert_toSubmodule,
    orthonormalPFMHilbert_toSubmodule]
  have hp : omegaPairing (orthonormalPFM (⟨(m, q.1), q.2⟩ : pfmIndex))
        (orthonormalPFM (⟨(m, n.1), n.2⟩ : pfmIndex)) =
      if (⟨(m, q.1), q.2⟩ : pfmIndex) = ⟨(m, n.1), n.2⟩ then 1 else 0 :=
    omegaPairing_orthonormalPFM ⟨(m, q.1), q.2⟩ ⟨(m, n.1), n.2⟩
  rw [hp]
  by_cases hnq : n = q
  · subst hnq; simp
  · have hne : (⟨(m, q.1), q.2⟩ : pfmIndex) ≠ ⟨(m, n.1), n.2⟩ :=
      fun h ↦ hnq (Subtype.ext (congrArg (fun u : pfmIndex ↦ u.1.2) h).symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hnq]

private lemma toSubmodule_finset_sum {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → OmegaEigenspaceHilbert m) :
    (∑ i ∈ s, f i).toSubmodule = ∑ i ∈ s, (f i).toSubmodule := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, OmegaEigenspaceHilbert.toSubmodule_add, ih]

/-- **Orthonormal Hilbert basis of $X_{4 m (m + 1)}(\Omega)$**
(`cor:eigenspaceHilbertspaceIntro`): $\{Y_n^{-m} : |n| \le m\}$ forms a Hilbert basis of
`OmegaEigenspaceHilbert m`. -/
def orthonormalPFMEigenspaceHilbertBasis (m : ℕ) :
    HilbertBasis {n : ℤ // n.natAbs ≤ m} ℂ (OmegaEigenspaceHilbert m) :=
  HilbertBasis.mk (orthonormal_orthonormalPFM_hilbert m) (by
    rw [top_le_iff, eq_top_iff]
    intro x _
    refine _root_.subset_closure ?_
    have hsp : x.toSubmodule ∈ Submodule.span ℂ
        (Set.range fun n : {n : ℤ // n.natAbs ≤ m} ↦ pfmEigenspaceBasis m n) := by
      rw [(pfmEigenspaceBasis m).span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    rcases hsp with ⟨c, hc⟩
    have hx_eq : x = ∑ n : {n : ℤ // n.natAbs ≤ m},
        (c n * (orthonormalPFMScale m n.1)⁻¹) • orthonormalPFMHilbert m n := by
      ext1
      apply Subtype.ext
      rw [← hc, toSubmodule_finset_sum]
      simp only [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [SetLike.val_smul, coe_pfmEigenspaceBasis, OmegaEigenspaceHilbert.toSubmodule_smul,
        SetLike.val_smul, orthonormalPFMHilbert_toSubmodule,
        orthonormalPFM_def (⟨(m, n.1), n.2⟩ : pfmIndex), smul_smul,
        mul_assoc, inv_mul_cancel₀ (orthonormalPFMScale_ne_zero ⟨(m, n.1), n.2⟩), mul_one]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

@[simp] theorem coe_orthonormalPFMEigenspaceHilbertBasis (m : ℕ) :
    ⇑(orthonormalPFMEigenspaceHilbertBasis m) = orthonormalPFMHilbert m :=
  HilbertBasis.coe_mk (orthonormal_orthonormalPFM_hilbert m) _

end

end Papers.arxiv_2312_12931

end
