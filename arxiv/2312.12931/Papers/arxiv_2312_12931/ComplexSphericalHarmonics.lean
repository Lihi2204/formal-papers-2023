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

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Papers.arxiv_2312_12931.ComplexTwoSphere
public import Papers.arxiv_2312_12931.InducedHarmonicPolynomials
public import Papers.arxiv_2312_12931.OmegaSpectralSynthesis
public import Papers.arxiv_2312_12931.PFMSchauderBasis
public import Papers.arxiv_2312_12931.SphereMeasureInvariance
public import TauCeti.Probability.Distributions.Uniform.Sphere.Basic

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.RingTheory.Polynomial.Basic

/-!
# Complex Spherical Harmonics and Schauder Basis of $\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$

Formalization of Section 5.3 (`l.1128–1191`) of Annika Moucha, *Spectral synthesis of the
invariant Laplacian and complexified spherical harmonics* (`arXiv:2312.12931`), proved under
standard Lean axioms: the complex spherical harmonic subspaces $\mathrm{CSH}(m)$, $\mathrm{CSH}$,
and $\mathrm{CSH}^-$ inside $\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$; the spherical Poisson
Fourier modes $Q_n^{-m} = P_n^{-m} \circ S^{-1}$ and the dimension match
$\dim \mathrm{CSH}(m) = 2m + 1$ with classical spherical harmonics; the $\mathbb{S}_{\mathbb{R}}^2$
inner product $\langle \cdot, \cdot \rangle_{\mathbb{S}_{\mathbb{R}}^2}$ and orthogonality of
$Q_n^{-m}$; the absolute and unconditional Schauder
basis theorem $\mathrm{CSH}^- = \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$ and Hilbert-space
structure on $\mathrm{CSH}(m)$; the spherical shadow
characterization of $\mathcal{A}(\widehat{\mathbb{C}})$; and uniqueness of homogeneous harmonic
polynomial extensions from $\mathbb{S}_{\mathbb{R}}^2$.

## Main declarations

* `Papers.arxiv_2312_12931.complexSphericalHarmonicsDeg`, `complexSphericalHarmonics`,
  `complexSphericalHarmonicsClosure`, `mem_complexSphericalHarmonicsDeg_iff`,
  `mem_complexSphericalHarmonics_iff`.
* `Papers.arxiv_2312_12931.spfmSphere`, `spfmEigenspaceBasis`,
  `finrank_complexSphericalHarmonicsDeg`, `finrank_harmonicSubmodule_fin_three`,
  `finrank_complexSphericalHarmonicsDeg_eq_harmonicSubmodule`.
* `Papers.arxiv_2312_12931.sphereInner`, `sphereInner_eq_omegaPairing`,
  `sphereInner_spfmSphere`, `orthonormalSPFM`, `sphereInner_orthonormalSPFM`.
* `Papers.arxiv_2312_12931.spfmSchauderBasis`, `orthonormalSPFMSchauderBasis`,
  `complexSphericalHarmonicsClosure_eq_top`, `spfmSchauderBasis_coord_eq_sphereInner`,
  `hasSum_spfmSphere`, `hasSum_degree_spfmSphere`, `tendstoLocallyUniformly_spfmSphere`.
* `Papers.arxiv_2312_12931.ComplexSphericalHarmonicsHilbert`,
  `complexSphericalHarmonicsHilbertEquiv`, `orthonormalSPFMHilbertBasis`,
  `sphereInner_eq_zero_of_mem_deg_ne`.
* `Papers.arxiv_2312_12931.mem_shadowAlgebraSphere_iff_existsUnique_holomorphicSphere`,
  `eq_of_eval_eq_on_realTwoSphere_of_harmonicSubmodule`.

## Source correspondence

* Definition (`l.1128–1139`): `complexSphericalHarmonicsDeg`, `complexSphericalHarmonics`,
  `complexSphericalHarmonicsClosure`, `mem_complexSphericalHarmonics_iff`.
* Definition & dimension (`l.1141–1147`): `spfmSphere`, `spfmEigenspaceBasis`,
  `finrank_complexSphericalHarmonicsDeg`, `finrank_harmonicSubmodule_fin_three`,
  `finrank_complexSphericalHarmonicsDeg_eq_harmonicSubmodule`.
* Corollary `\label{cor:Jacobiorthogonalityspherical}` (`l.1148–1157`): `sphereInner`,
  `sphereInner_spfmSphere`.
* Theorem `\label{prop:SchauderSphere}` (`l.1159–1178`): `spfmSchauderBasis`,
  `complexSphericalHarmonicsClosure_eq_top`, `hasSum_degree_spfmSphere`,
  `spfmSchauderBasis_coord_eq_sphereInner`, `ComplexSphericalHarmonicsHilbert`,
  `sphereInner_eq_zero_of_mem_deg_ne`.
* Shadow corollary (`l.1180–1182`) & Wada uniqueness remark (`l.1187`):
  `mem_shadowAlgebraSphere_iff_existsUnique_holomorphicSphere`,
  `eq_of_eval_eq_on_realTwoSphere_of_harmonicSubmodule`.

## Formalization Notes

* `\label{cor:Jacobiorthogonalityspherical}` (`l.1151`) prints $\binom{m}{n}\binom{m+n}{n}^{-1}$
  instead of $\binom{m}{|n|}\binom{m+|n|}{|n|}^{-1}$ for negative $n$.
* `\label{eq:SchaudercoefficientSphere}` (`l.1167`) prints $\frac{2m+1}{2}$ instead of $2m+1$
  (and omits $|n|$ for negative indices).
-/

public section

open Filter Finset Function MeasureTheory Metric OnePoint Set TopologicalSpace
open scoped ComplexConjugate InnerProductSpace Real Topology

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Subspaces $\mathrm{CSH}(m)$, $\mathrm{CSH}$, and $\mathrm{CSH}^-$ -/

/-- Space $\mathrm{CSH}(m) \subseteq \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$ of complex
spherical harmonics of degree $m \in \mathbb{N}_0$ (`l.1131`). -/
def complexSphericalHarmonicsDeg (m : ℕ) : Submodule ℂ holomorphicFunctionsSphere :=
  (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))).map holomorphicOmegaEquivSphere.toLinearMap

theorem complexSphericalHarmonicsDeg_def (m : ℕ) :
    complexSphericalHarmonicsDeg m =
      (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))).map
        holomorphicOmegaEquivSphere.toLinearMap := by
  rw [complexSphericalHarmonicsDeg]

@[simp] theorem mem_complexSphericalHarmonicsDeg_iff {m : ℕ} {Q : holomorphicFunctionsSphere} :
    Q ∈ complexSphericalHarmonicsDeg m ↔
      ∃ F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)), holomorphicOmegaEquivSphere F = Q := by
  rw [complexSphericalHarmonicsDeg_def, Submodule.mem_map]
  rfl

theorem mem_complexSphericalHarmonicsDeg_iff_symm {m : ℕ} {Q : holomorphicFunctionsSphere} :
    Q ∈ complexSphericalHarmonicsDeg m ↔
      holomorphicOmegaEquivSphere.symm Q ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) := by
  rw [mem_complexSphericalHarmonicsDeg_iff]
  exact ⟨fun ⟨F, hF, hFQ⟩ ↦ by rwa [← hFQ, holomorphicOmegaEquivSphere.symm_apply_apply],
    fun hQ ↦ ⟨holomorphicOmegaEquivSphere.symm Q, hQ,
      holomorphicOmegaEquivSphere.apply_symm_apply Q⟩⟩

/-- Span characterization of `complexSphericalHarmonicsDeg m` (`l.1131`):
$\mathrm{CSH}(m) = \mathrm{span}\{G_F : F \in X_{4m(m+1)}(\Omega)\}$. -/
theorem complexSphericalHarmonicsDeg_eq_span (m : ℕ) :
    complexSphericalHarmonicsDeg m =
      Submodule.span ℂ
        {holomorphicOmegaEquivSphere F | F ∈ eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1))} := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro Q hQ
    rw [mem_complexSphericalHarmonicsDeg_iff] at hQ
    rcases hQ with ⟨F, hF, rfl⟩
    exact Submodule.subset_span ⟨F, hF, rfl⟩
  · rintro Q ⟨F, hF, rfl⟩
    exact mem_complexSphericalHarmonicsDeg_iff.mpr ⟨F, hF, rfl⟩

/-- Each degree subspace $\mathrm{CSH}(m)$ is closed in $\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$. -/
theorem isClosed_complexSphericalHarmonicsDeg (m : ℕ) :
    IsClosed (complexSphericalHarmonicsDeg m : Set holomorphicFunctionsSphere) := by
  have heq : (complexSphericalHarmonicsDeg m : Set holomorphicFunctionsSphere) =
      holomorphicOmegaEquivSphere ''
        (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) : Set holomorphicFunctionsOmega) := by
    ext Q
    simp only [SetLike.mem_coe, mem_complexSphericalHarmonicsDeg_iff, Set.mem_image]
  rw [heq]
  exact (holomorphicOmegaEquivSphere.toHomeomorph.isClosed_image
    (s := (eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) : Set holomorphicFunctionsOmega))).mpr
    (isClosed_eigenspaceOmega _)

instance instIsFrechetSpaceComplexSphericalHarmonicsDeg (m : ℕ) :
    IsFrechetSpace ℂ (complexSphericalHarmonicsDeg m) :=
  IsFrechetSpace.submodule_of_isClosed (isClosed_complexSphericalHarmonicsDeg m)

private def eigenspaceDegEquiv (m : ℕ) :
    eigenspaceOmega (4 * (m : ℂ) * ((m : ℂ) + 1)) ≃ₗ[ℂ] complexSphericalHarmonicsDeg m where
  toFun F := ⟨holomorphicOmegaEquivSphere F.1,
    mem_complexSphericalHarmonicsDeg_iff.mpr ⟨F.1, F.2, rfl⟩⟩
  map_add' F G := Subtype.ext (holomorphicOmegaEquivSphere.map_add F.1 G.1)
  map_smul' c F := Subtype.ext (holomorphicOmegaEquivSphere.map_smul c F.1)
  invFun Q := ⟨holomorphicOmegaEquivSphere.symm Q.1,
    mem_complexSphericalHarmonicsDeg_iff_symm.mp Q.2⟩
  left_inv F := Subtype.ext (holomorphicOmegaEquivSphere.symm_apply_apply F.1)
  right_inv Q := Subtype.ext (holomorphicOmegaEquivSphere.apply_symm_apply Q.1)

instance instFiniteDimensionalComplexSphericalHarmonicsDeg (m : ℕ) :
    FiniteDimensional ℂ (complexSphericalHarmonicsDeg m) :=
  (eigenspaceDegEquiv m).finiteDimensional

/-- Space $\mathrm{CSH} = \bigoplus_{m=0}^\infty \mathrm{CSH}(m)$ of all complex spherical
harmonics (`l.1135`). -/
def complexSphericalHarmonics : Submodule ℂ holomorphicFunctionsSphere :=
  ⨆ m : ℕ, complexSphericalHarmonicsDeg m

theorem complexSphericalHarmonics_def :
    complexSphericalHarmonics = ⨆ m : ℕ, complexSphericalHarmonicsDeg m := by
  rw [complexSphericalHarmonics]

/-- Finite-sum characterization of `complexSphericalHarmonics` (`l.1135`). -/
theorem mem_complexSphericalHarmonics_iff {Q : holomorphicFunctionsSphere} :
    Q ∈ complexSphericalHarmonics ↔
      ∃ (N : ℕ) (m : Fin N → ℕ) (c : Fin N → ℂ) (F : Fin N → holomorphicFunctionsSphere),
        (∀ k, F k ∈ complexSphericalHarmonicsDeg (m k)) ∧ Q = ∑ k, c k • F k := by
  constructor
  · classical
    intro hQ
    rw [complexSphericalHarmonics_def, Submodule.mem_iSup_iff_exists_dfinsupp] at hQ
    rcases hQ with ⟨f, hfQ⟩
    let s : Finset ℕ := f.support
    let e : Fin s.card ≃ s := s.equivFin.symm
    refine ⟨s.card, fun k ↦ (e k).1, fun _ ↦ 1, fun k ↦ (f (e k).1 : holomorphicFunctionsSphere),
      fun k ↦ (f (e k).1).2, ?_⟩
    rw [← hfQ, DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply, DFinsupp.sum]
    simp only [one_smul]
    change (∑ m ∈ f.support, (f m : holomorphicFunctionsSphere)) =
      ∑ k : Fin s.card, (f (e k).1 : holomorphicFunctionsSphere)
    symm
    rw [← Finset.sum_coe_sort s (fun m ↦ (f m : holomorphicFunctionsSphere))]
    exact Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
  · rintro ⟨N, m, c, F, hF, rfl⟩
    refine Submodule.sum_mem _ fun k _ ↦ Submodule.smul_mem _ _ ?_
    exact Submodule.mem_iSup_of_mem (m k) (hF k)

/-- Closure $\mathrm{CSH}^-$ of $\mathrm{CSH}$ in the compact-open topology on
$\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$ (`l.1138`). -/
def complexSphericalHarmonicsClosure : Submodule ℂ holomorphicFunctionsSphere :=
  complexSphericalHarmonics.topologicalClosure

theorem complexSphericalHarmonicsClosure_def :
    complexSphericalHarmonicsClosure = complexSphericalHarmonics.topologicalClosure := by
  rw [complexSphericalHarmonicsClosure]

@[simp] theorem mem_complexSphericalHarmonicsClosure_iff {Q : holomorphicFunctionsSphere} :
    Q ∈ complexSphericalHarmonicsClosure ↔
      Q ∈ closure (complexSphericalHarmonics : Set holomorphicFunctionsSphere) := by
  rw [complexSphericalHarmonicsClosure_def]
  rfl

/-! ### 2. Spherical Poisson Fourier modes $Q_n^{-m}$ and dimension $2m + 1$ -/

/-- The $n$-th spherical Poisson Fourier mode (sPFM) of $(-m)$-th power:
$Q_n^{-m} = P_n^{-m} \circ S^{-1} \in \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$ (`l.1144`). -/
def spfmSphere (m : ℕ) (n : ℤ) : holomorphicFunctionsSphere :=
  holomorphicOmegaEquivSphere (pfmOmega m n)

theorem spfmSphere_def (m : ℕ) (n : ℤ) :
    spfmSphere m n = holomorphicOmegaEquivSphere (pfmOmega m n) := by
  rw [spfmSphere]

@[simp] theorem coe_spfmSphere_apply (m : ℕ) (n : ℤ) (z : ComplexTwoSphere) :
    ((spfmSphere m n : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ)) z =
      pfmFun m n (complexSphereToOmega z) := by
  rw [spfmSphere_def, holomorphicOmegaEquivSphere_apply, coe_pfmOmega_apply]

@[simp] theorem holomorphicOmegaEquivSphere_symm_spfmSphere (m : ℕ) (n : ℤ) :
    holomorphicOmegaEquivSphere.symm (spfmSphere m n) = pfmOmega m n := by
  rw [spfmSphere_def, holomorphicOmegaEquivSphere.symm_apply_apply]

@[simp] theorem spfmSphere_eq_zero_of_lt {m : ℕ} {n : ℤ} (h : m < n.natAbs) :
    spfmSphere m n = 0 := by
  rw [spfmSphere_def, pfmOmega_eq_zero_of_lt h, map_zero]

theorem spfmSphere_ne_zero {m : ℕ} {n : ℤ} (hnm : n.natAbs ≤ m) :
    spfmSphere m n ≠ 0 := by
  rw [spfmSphere_def]
  exact fun h ↦ pfmOmega_ne_zero hnm
    (holomorphicOmegaEquivSphere.injective (h.trans (map_zero _).symm))

theorem spfmSphere_eq_zero_iff {m : ℕ} {n : ℤ} : spfmSphere m n = 0 ↔ m < n.natAbs :=
  ⟨fun h ↦ lt_of_not_ge fun hle ↦ spfmSphere_ne_zero hle h, spfmSphere_eq_zero_of_lt⟩

theorem spfmSphere_mem_deg (m : ℕ) (n : ℤ) :
    spfmSphere m n ∈ complexSphericalHarmonicsDeg m :=
  mem_complexSphericalHarmonicsDeg_iff.mpr
    ⟨pfmOmega m n, pfmOmega_mem_eigenspaceOmega m n, (spfmSphere_def m n).symm⟩

private instance instFintypeDegreeSPFM (m : ℕ) : Fintype {n : ℤ // n.natAbs ≤ m} :=
  Fintype.ofEquiv {n : ℤ // n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ)}
    { toFun := fun n ↦ ⟨n.1, by rcases Finset.mem_Icc.mp n.2 with ⟨h1, h2⟩; omega⟩
      invFun := fun n ↦ ⟨n.1, Finset.mem_Icc.mpr ⟨by have := n.2; omega, by have := n.2; omega⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- Spanning property (`l.1147`): $\mathrm{CSH}(m) = \mathrm{span}_{\mathbb{C}}\{Q_n^{-m} :
|n| \le m\}$. -/
theorem complexSphericalHarmonicsDeg_eq_span_spfm (m : ℕ) :
    complexSphericalHarmonicsDeg m =
      Submodule.span ℂ (Set.range fun n : {n : ℤ // n.natAbs ≤ m} ↦ spfmSphere m n.1) := by
  refine le_antisymm ?_ (Submodule.span_le.mpr ?_)
  · intro Q hQ
    rw [mem_complexSphericalHarmonicsDeg_iff] at hQ
    rcases hQ with ⟨F, hF, rfl⟩
    rw [eigenspaceOmega_eq_span_pfm, Submodule.mem_span_range_iff_exists_fun] at hF
    rcases hF with ⟨c, rfl⟩
    rw [map_sum]
    refine Submodule.sum_mem _ fun n _ ↦ ?_
    rw [_root_.map_smul]
    exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, (spfmSphere_def m n.1).symm⟩)
  · rintro _ ⟨n, rfl⟩
    exact spfmSphere_mem_deg m n.1

/-- Finite algebraic basis $\{Q_n^{-m} : |n| \le m\}$ of $\mathrm{CSH}(m)$. -/
def spfmEigenspaceBasis (m : ℕ) :
    Module.Basis {n : ℤ // n.natAbs ≤ m} ℂ (complexSphericalHarmonicsDeg m) :=
  (pfmEigenspaceBasis m).map (eigenspaceDegEquiv m)

@[simp] theorem coe_spfmEigenspaceBasis (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ((spfmEigenspaceBasis m n : complexSphericalHarmonicsDeg m) :
      holomorphicFunctionsSphere) = spfmSphere m n.1 := by
  rw [spfmEigenspaceBasis, Module.Basis.map_apply]
  change holomorphicOmegaEquivSphere ((pfmEigenspaceBasis m n : eigenspaceOmega _) :
    holomorphicFunctionsOmega) = spfmSphere m n.1
  rw [coe_pfmEigenspaceBasis, spfmSphere_def]

/-- Dimension of $\mathrm{CSH}(m)$ (`l.1147`): $\dim_{\mathbb{C}} \mathrm{CSH}(m) = 2 m + 1$. -/
theorem finrank_complexSphericalHarmonicsDeg (m : ℕ) :
    Module.finrank ℂ (complexSphericalHarmonicsDeg m) = 2 * m + 1 := by
  rw [(eigenspaceDegEquiv m).symm.finrank_eq, finrank_eigenspaceOmega m]

/-- Dimension of classical degree-$m$ spherical harmonics in $\mathbb{R}^3$
(`\cite[Cor.~3.5.6]{simon15}`, `l.1147`):
$\dim_K \mathcal{H}_m(K^3) = 2 m + 1$. -/
theorem finrank_harmonicSubmodule_fin_three (K : Type*) [Field K] [CharZero K] (m : ℕ) :
    Module.finrank K (MvPolynomial.harmonicSubmodule (Fin 3) K m) = 2 * m + 1 := by
  have hmc : ∀ k : ℕ, (3 : ℕ).multichoose k = (k + 2).choose 2 := fun k ↦ by
    rw [Nat.multichoose_eq, show 3 + k - 1 = k + 2 by omega,
      show k + 2 = 2 + k by omega, Nat.choose_symm_add]
  rcases m with _ | _ | e
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin, hmc 0]
    norm_num
  · rw [MvPolynomial.finrank_harmonicSubmodule_of_le_one (by omega), Fintype.card_fin, hmc 1]
    norm_num
  · rw [MvPolynomial.finrank_harmonicSubmodule_add_two, Fintype.card_fin, hmc (e + 2), hmc e]
    have hdiff : (e + 2 + 2).choose 2 = (e + 3) + (e + 2) + (e + 2).choose 2 := by
      rw [show e + 2 + 2 = (e + 3) + 1 by omega, Nat.choose_succ_succ (e + 3) 1,
        Nat.choose_succ_succ (e + 2) 1, Nat.choose_one_right, Nat.choose_one_right]
      exact (add_assoc (e + 3) (e + 2) ((e + 2).choose 2)).symm
    omega

/-- Dimension match (`l.1147`): $\dim_{\mathbb{C}} \mathrm{CSH}(m) =
\dim_{\mathbb{R}} \mathcal{H}_m(\mathbb{R}^3)$. -/
theorem finrank_complexSphericalHarmonicsDeg_eq_harmonicSubmodule (m : ℕ) :
    Module.finrank ℂ (complexSphericalHarmonicsDeg m) =
      Module.finrank ℝ (MvPolynomial.harmonicSubmodule (Fin 3) ℝ m) := by
  rw [finrank_complexSphericalHarmonicsDeg, finrank_harmonicSubmodule_fin_three]

/-! ### 3. Sphere inner product and orthogonality of sPFM -/

/-- The normalized real-sphere pairing (`\label{eq:innerproduct}`, `l.1171`):
$$\langle Q, P \rangle_{\mathbb{S}_{\mathbb{R}}^2} =
  \int_{\mathbb{S}_{\mathbb{R}}^2} Q(\mathbf{x})\, \overline{P(\mathbf{x})}\, d\mathbf{x}.$$ -/
def sphereInner (Q P : holomorphicFunctionsSphere) : ℂ :=
  ∫ x : RealTwoSphere,
    (Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x) *
      conj ((P : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x))
    ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3)))

theorem sphereInner_def (Q P : holomorphicFunctionsSphere) :
    sphereInner Q P =
      ∫ x : RealTwoSphere,
        (Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x) *
          conj ((P : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x))
        ∂(TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ (Fin 3))) := by
  rw [sphereInner]

/-- Identification of `sphereInner` with `omegaPairing` along $S^{-1}$ (`l.1156`, `l.1177`). -/
theorem sphereInner_eq_omegaPairing (Q P : holomorphicFunctionsSphere) :
    sphereInner Q P =
      omegaPairing (holomorphicOmegaEquivSphere.symm Q) (holomorphicOmegaEquivSphere.symm P) := by
  let g : RealTwoSphere → ℂ := fun x ↦
    (Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x) *
      conj ((P : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x))
  have hg : Continuous g :=
    ((Q : C(ComplexTwoSphere, ℂ)).continuous.comp continuous_realToComplexSphere).mul
      (Complex.continuous_conj.comp
        ((P : C(ComplexTwoSphere, ℂ)).continuous.comp continuous_realToComplexSphere))
  rw [sphereInner_def, show (fun x : RealTwoSphere ↦
      (Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x) *
        conj ((P : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x))) = g from rfl,
    integral_uniformSphereMeasure_eq_fubiniStudy hg, omegaPairing_def]
  refine integral_congr_ae (Filter.Eventually.of_forall fun z ↦ ?_)
  simp only [g, ← omegaToComplexSphere_ellHatC, holomorphicOmegaEquivSphere_symm_apply]

/-- **Corollary `\label{cor:Jacobiorthogonalityspherical}`** (`l.1148–1157`, with $|n|$ in place of
$n$ for negative indices):
$$\langle Q_n^{-m}, Q_q^{-p} \rangle_{\mathbb{S}_{\mathbb{R}}^2} =
  \frac{\binom{m}{|n|} \, \delta_{m, p} \, \delta_{n, q}}{(2 m + 1) \binom{m + |n|}{|n|}}.$$ -/
theorem sphereInner_spfmSphere (m p : ℕ) (n q : ℤ) :
    sphereInner (spfmSphere m n) (spfmSphere p q) =
      if m = p ∧ n = q then
        (m.choose n.natAbs : ℂ) /
          ((2 * (m : ℂ) + 1) * ((m + n.natAbs).choose n.natAbs : ℂ))
      else 0 := by
  rw [sphereInner_eq_omegaPairing, holomorphicOmegaEquivSphere_symm_spfmSphere,
    holomorphicOmegaEquivSphere_symm_spfmSphere, omegaPairing_pfmOmega]

theorem sphereInner_spfmSphere_of_ne {m p : ℕ} {n q : ℤ} (h : m ≠ p ∨ n ≠ q) :
    sphereInner (spfmSphere m n) (spfmSphere p q) = 0 := by
  rw [sphereInner_eq_omegaPairing, holomorphicOmegaEquivSphere_symm_spfmSphere,
    holomorphicOmegaEquivSphere_symm_spfmSphere, omegaPairing_pfmOmega_of_ne h]

@[simp] theorem sphereInner_spfmSphere_self (m : ℕ) (n : ℤ) :
    sphereInner (spfmSphere m n) (spfmSphere m n) =
      (m.choose n.natAbs : ℂ) /
        ((2 * (m : ℂ) + 1) * ((m + n.natAbs).choose n.natAbs : ℂ)) := by
  rw [sphereInner_eq_omegaPairing, holomorphicOmegaEquivSphere_symm_spfmSphere,
    omegaPairing_pfmOmega_self]

/-- Orthonormal spherical Poisson Fourier mode $Y_u \circ S^{-1}$ for `u : pfmIndex`. -/
def orthonormalSPFM (u : pfmIndex) : holomorphicFunctionsSphere :=
  holomorphicOmegaEquivSphere (orthonormalPFM u)

theorem orthonormalSPFM_def (u : pfmIndex) :
    orthonormalSPFM u = holomorphicOmegaEquivSphere (orthonormalPFM u) := by
  rw [orthonormalSPFM]

@[simp] theorem coe_orthonormalSPFM_apply (u : pfmIndex) (z : ComplexTwoSphere) :
    ((orthonormalSPFM u : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ)) z =
      orthonormalPFMScale u.1.1 u.1.2 * pfmFun u.1.1 u.1.2 (complexSphereToOmega z) := by
  rw [orthonormalSPFM_def, holomorphicOmegaEquivSphere_apply, coe_orthonormalPFM_apply]

theorem orthonormalSPFM_eq_smul_spfmSphere (u : pfmIndex) :
    orthonormalSPFM u = orthonormalPFMScale u.1.1 u.1.2 • spfmSphere u.1.1 u.1.2 := by
  rw [orthonormalSPFM_def, orthonormalPFM_def, _root_.map_smul, spfmSphere_def]

theorem orthonormalSPFM_mem_deg (u : pfmIndex) :
    orthonormalSPFM u ∈ complexSphericalHarmonicsDeg u.1.1 := by
  rw [orthonormalSPFM_eq_smul_spfmSphere]
  exact Submodule.smul_mem _ _ (spfmSphere_mem_deg u.1.1 u.1.2)

@[simp] theorem sphereInner_orthonormalSPFM (u v : pfmIndex) :
    sphereInner (orthonormalSPFM u) (orthonormalSPFM v) = if u = v then 1 else 0 := by
  rw [sphereInner_eq_omegaPairing, orthonormalSPFM_def, orthonormalSPFM_def,
    holomorphicOmegaEquivSphere.symm_apply_apply,
    holomorphicOmegaEquivSphere.symm_apply_apply, omegaPairing_orthonormalPFM]

/-! ### 4. Theorem `\label{prop:SchauderSphere}` (`l.1159–1178`) -/

/-- **Theorem `\label{prop:SchauderSphere}`(a)**: $\{Q_n^{-m} : m \in \mathbb{N}_0, |n| \le m\}$
is an unconditional Schauder basis of $\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$. -/
def spfmSchauderBasis :
    LocallyConvex.UnconditionalSchauderBasis pfmIndex ℂ holomorphicFunctionsSphere :=
  pfmSchauderBasis.map holomorphicOmegaEquivSphere

theorem spfmSchauderBasis_def :
    spfmSchauderBasis = pfmSchauderBasis.map holomorphicOmegaEquivSphere := by
  rw [spfmSchauderBasis]

@[simp] theorem spfmSchauderBasis_apply (u : pfmIndex) :
    spfmSchauderBasis u = spfmSphere u.1.1 u.1.2 := by
  rw [spfmSchauderBasis_def, LocallyConvex.SchauderBasis.map_apply, pfmSchauderBasis_apply,
    spfmSphere_def]

@[simp] theorem spfmSchauderBasis_coord_apply (u : pfmIndex) (Q : holomorphicFunctionsSphere) :
    spfmSchauderBasis.coord u Q =
      pfmCoeff u.1.1 u.1.2 (holomorphicOmegaEquivSphere.symm Q) := by
  rw [spfmSchauderBasis_def, LocallyConvex.SchauderBasis.map_coord_apply,
    pfmSchauderBasis_coord_apply]

/-- Orthonormal unconditional Schauder basis $\{Y_n^{-m} \circ S^{-1}\}$ of
$\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$. -/
def orthonormalSPFMSchauderBasis :
    LocallyConvex.UnconditionalSchauderBasis pfmIndex ℂ holomorphicFunctionsSphere :=
  orthonormalPFMSchauderBasis.map holomorphicOmegaEquivSphere

theorem orthonormalSPFMSchauderBasis_def :
    orthonormalSPFMSchauderBasis = orthonormalPFMSchauderBasis.map holomorphicOmegaEquivSphere := by
  rw [orthonormalSPFMSchauderBasis]

@[simp] theorem orthonormalSPFMSchauderBasis_apply (u : pfmIndex) :
    orthonormalSPFMSchauderBasis u = orthonormalSPFM u := by
  rw [orthonormalSPFMSchauderBasis_def, LocallyConvex.SchauderBasis.map_apply,
    orthonormalPFMSchauderBasis_apply, orthonormalSPFM_def]

@[simp] theorem orthonormalSPFMSchauderBasis_coord_apply (u : pfmIndex)
    (Q : holomorphicFunctionsSphere) :
    orthonormalSPFMSchauderBasis.coord u Q = sphereInner Q (orthonormalSPFM u) := by
  rw [orthonormalSPFMSchauderBasis_def, LocallyConvex.SchauderBasis.map_coord_apply,
    orthonormalPFMSchauderBasis_coord_apply, sphereInner_eq_omegaPairing, orthonormalSPFM_def,
    holomorphicOmegaEquivSphere.symm_apply_apply]

theorem isAbsolute_spfmSchauderBasis : spfmSchauderBasis.IsAbsolute := by
  rw [spfmSchauderBasis_def, LocallyConvex.SchauderBasis.isAbsolute_map_iff]
  exact isAbsolute_pfmSchauderBasis

theorem isAbsolute_orthonormalSPFMSchauderBasis : orthonormalSPFMSchauderBasis.IsAbsolute := by
  rw [orthonormalSPFMSchauderBasis_def, LocallyConvex.SchauderBasis.isAbsolute_map_iff]
  exact isAbsolute_orthonormalPFMSchauderBasis

/-- **Theorem `\label{prop:SchauderSphere}`(a)**: $\mathrm{CSH}^- =
\mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$. -/
theorem complexSphericalHarmonicsClosure_eq_top :
    complexSphericalHarmonicsClosure = ⊤ := by
  rw [eq_top_iff]
  intro Q _
  rw [mem_complexSphericalHarmonicsClosure_iff]
  have hsub : Submodule.span ℂ (Set.range spfmSchauderBasis) ≤ complexSphericalHarmonics := by
    rw [Submodule.span_le]
    rintro _ ⟨u, rfl⟩
    rw [spfmSchauderBasis_apply]
    exact Submodule.mem_iSup_of_mem u.1.1 (spfmSphere_mem_deg u.1.1 u.1.2)
  exact closure_mono (SetLike.coe_subset_coe.mpr hsub) (spfmSchauderBasis.dense_span Q)

/-- Explicit inner-product formula (`\label{eq:SchaudercoefficientSphere}`, `l.1167`, repaired
factor $2m + 1$ in place of $\frac{2m+1}{2}$) for the sPFM Schauder coordinates. -/
theorem spfmSchauderBasis_coord_eq_sphereInner (u : pfmIndex) (Q : holomorphicFunctionsSphere) :
    spfmSchauderBasis.coord u Q =
      ((2 * (u.1.1 : ℂ) + 1) * (((u.1.1 + u.1.2.natAbs).choose u.1.2.natAbs : ℕ) : ℂ) *
        ((u.1.1.choose u.1.2.natAbs : ℕ) : ℂ)⁻¹) *
        sphereInner Q (spfmSphere u.1.1 u.1.2) := by
  rw [spfmSchauderBasis_coord_apply, pfmCoeff_def, sphereInner_eq_omegaPairing,
    holomorphicOmegaEquivSphere_symm_spfmSphere]

theorem hasSum_spfmSphere (Q : holomorphicFunctionsSphere) :
    HasSum (fun u : pfmIndex ↦ spfmSchauderBasis.coord u Q • spfmSphere u.1.1 u.1.2) Q := by
  simpa only [spfmSchauderBasis_apply] using spfmSchauderBasis.expansion Q

theorem eq_spfmCoord_of_hasSum {c : pfmIndex → ℂ} {Q : holomorphicFunctionsSphere}
    (h : HasSum (fun u : pfmIndex ↦ c u • spfmSphere u.1.1 u.1.2) Q) (u : pfmIndex) :
    c u = spfmSchauderBasis.coord u Q := by
  have h' : HasSum (fun v : pfmIndex ↦ c v • spfmSchauderBasis v) Q := by
    simpa only [spfmSchauderBasis_apply] using h
  exact (spfmSchauderBasis.coord_eq_of_hasSum h' u).symm

/-- Iterated degree-by-degree sPFM Schauder expansion (`\label{eq:sPFMasSchauder}`, `l.1163`). -/
theorem hasSum_degree_spfmSphere (Q : holomorphicFunctionsSphere) :
    HasSum (fun m : ℕ ↦ ∑ n ∈ Finset.Icc (-(m : ℤ)) (m : ℤ),
      pfmCoeff m n (holomorphicOmegaEquivSphere.symm Q) • spfmSphere m n) Q := by
  have h := holomorphicOmegaEquivSphere.toContinuousLinearMap.hasSum
    (hasSum_degree_pfmOmega (holomorphicOmegaEquivSphere.symm Q))
  rw [ContinuousLinearEquiv.coe_coe, holomorphicOmegaEquivSphere.apply_symm_apply] at h
  refine h.congr_fun fun m ↦ ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  rw [_root_.map_smul, spfmSphere_def]

private lemma coe_finset_sum_holomorphicSphere {ι : Type*}
    (f : ι → holomorphicFunctionsSphere) (s : Finset ι) :
    ((∑ i ∈ s, f i : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ)) =
      ∑ i ∈ s, (f i : C(ComplexTwoSphere, ℂ)) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha]
    exact congrArg ((f a : C(ComplexTwoSphere, ℂ)) + ·) ih

/-- Locally uniform convergence on $\mathbb{S}_{\mathbb{C}}^2$ of the sPFM expansion
(`l.1165`). -/
theorem tendstoLocallyUniformly_spfmSphere (Q : holomorphicFunctionsSphere) :
    TendstoLocallyUniformly
      (fun (s : Finset pfmIndex) (z : ComplexTwoSphere) ↦
        ∑ u ∈ s, spfmSchauderBasis.coord u Q *
          ((spfmSphere u.1.1 u.1.2 : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ)) z)
      (Q : C(ComplexTwoSphere, ℂ)) atTop := by
  have ht : Tendsto (fun s : Finset pfmIndex ↦
      ∑ u ∈ s, (spfmSchauderBasis.coord u Q • spfmSphere u.1.1 u.1.2 :
        C(ComplexTwoSphere, ℂ))) atTop (𝓝 (Q : C(ComplexTwoSphere, ℂ))) := by
    have hs := Topology.IsInducing.subtypeVal.tendsto_nhds_iff.mp (hasSum_spfmSphere Q)
    refine hs.congr fun s ↦ ?_
    exact coe_finset_sum_holomorphicSphere _ s
  rw [ContinuousMap.tendsto_iff_tendstoLocallyUniformly] at ht
  simpa only [ContinuousMap.coe_sum, Finset.sum_apply, Subalgebra.coe_smul,
    ContinuousMap.smul_apply, smul_eq_mul] using ht

/-- Absolute compact-seminorm summability on $\mathbb{S}_{\mathbb{C}}^2$ (`l.1165`). -/
theorem summable_norm_spfmCoord_mul_restrict (Q : holomorphicFunctionsSphere)
    (K : Compacts ComplexTwoSphere) :
    Summable (fun u : pfmIndex ↦ ‖spfmSchauderBasis.coord u Q‖ *
      ‖((spfmSphere u.1.1 u.1.2 : holomorphicFunctionsSphere) :
        C(ComplexTwoSphere, ℂ)).restrict (K : Set ComplexTwoSphere)‖) := by
  let K' : Compacts OmegaDomain :=
    ⟨complexSphereToOmega '' (K : Set ComplexTwoSphere),
      K.isCompact.image continuous_complexSphereToOmega⟩
  refine Summable.of_nonneg_of_le (fun _ ↦ mul_nonneg (norm_nonneg _) (norm_nonneg _))
    (fun u ↦ ?_) (summable_norm_pfmCoeff_mul_restrict (holomorphicOmegaEquivSphere.symm Q) K')
  rw [spfmSchauderBasis_coord_apply]
  refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
  rw [ContinuousMap.norm_le _ (norm_nonneg _)]
  rintro ⟨z, hz⟩
  have hzeq :
      ((spfmSphere u.1.1 u.1.2 : holomorphicFunctionsSphere) :
        C(ComplexTwoSphere, ℂ)).restrict (K : Set ComplexTwoSphere) ⟨z, hz⟩ =
      ((pfmOmega u.1.1 u.1.2 : holomorphicFunctionsOmega) :
        C(OmegaDomain, ℂ)).restrict (K' : Set OmegaDomain)
        ⟨complexSphereToOmega z, ⟨z, hz, rfl⟩⟩ := by
    rw [spfmSphere_def]
    simp only [ContinuousMap.restrict_apply]
    exact holomorphicOmegaEquivSphere_apply _ z
  rw [hzeq]
  exact ContinuousMap.norm_coe_le_norm _ _

@[simp] theorem sphereInner_zero_left (P : holomorphicFunctionsSphere) :
    sphereInner 0 P = 0 := by
  simp [sphereInner_eq_omegaPairing]

@[simp] theorem sphereInner_zero_right (Q : holomorphicFunctionsSphere) :
    sphereInner Q 0 = 0 := by
  simp [sphereInner_eq_omegaPairing]

theorem sphereInner_add_left (Q₁ Q₂ P : holomorphicFunctionsSphere) :
    sphereInner (Q₁ + Q₂) P = sphereInner Q₁ P + sphereInner Q₂ P := by
  simp only [sphereInner_eq_omegaPairing, map_add, omegaPairing_add_left]

theorem sphereInner_add_right (Q P₁ P₂ : holomorphicFunctionsSphere) :
    sphereInner Q (P₁ + P₂) = sphereInner Q P₁ + sphereInner Q P₂ := by
  simp only [sphereInner_eq_omegaPairing, map_add, omegaPairing_add_right]

theorem sphereInner_smul_left (c : ℂ) (Q P : holomorphicFunctionsSphere) :
    sphereInner (c • Q) P = c * sphereInner Q P := by
  simp only [sphereInner_eq_omegaPairing, _root_.map_smul, omegaPairing_smul_left]

theorem sphereInner_smul_right (c : ℂ) (Q P : holomorphicFunctionsSphere) :
    sphereInner Q (c • P) = conj c * sphereInner Q P := by
  simp only [sphereInner_eq_omegaPairing, _root_.map_smul, omegaPairing_smul_right]

@[simp] theorem sphereInner_neg_left (Q P : holomorphicFunctionsSphere) :
    sphereInner (-Q) P = -sphereInner Q P := by
  simp [sphereInner_eq_omegaPairing]

@[simp] theorem sphereInner_neg_right (Q P : holomorphicFunctionsSphere) :
    sphereInner Q (-P) = -sphereInner Q P := by
  simp [sphereInner_eq_omegaPairing]

theorem sphereInner_sub_left (Q₁ Q₂ P : holomorphicFunctionsSphere) :
    sphereInner (Q₁ - Q₂) P = sphereInner Q₁ P - sphereInner Q₂ P := by
  simp only [sphereInner_eq_omegaPairing, map_sub, omegaPairing_sub_left]

theorem sphereInner_sub_right (Q P₁ P₂ : holomorphicFunctionsSphere) :
    sphereInner Q (P₁ - P₂) = sphereInner Q P₁ - sphereInner Q P₂ := by
  simp only [sphereInner_eq_omegaPairing, map_sub, omegaPairing_sub_right]

theorem sphereInner_sum_left {ι : Type*} (s : Finset ι)
    (f : ι → holomorphicFunctionsSphere) (P : holomorphicFunctionsSphere) :
    sphereInner (∑ i ∈ s, f i) P = ∑ i ∈ s, sphereInner (f i) P := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, sphereInner_add_left, ih, Finset.sum_insert hi]

theorem sphereInner_sum_right {ι : Type*} (s : Finset ι)
    (Q : holomorphicFunctionsSphere) (f : ι → holomorphicFunctionsSphere) :
    sphereInner Q (∑ i ∈ s, f i) = ∑ i ∈ s, sphereInner Q (f i) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert i s hi ih => rw [Finset.sum_insert hi, sphereInner_add_right, ih, Finset.sum_insert hi]

theorem sphereInner_conj_symm (Q P : holomorphicFunctionsSphere) :
    sphereInner P Q = conj (sphereInner Q P) := by
  rw [sphereInner_eq_omegaPairing, sphereInner_eq_omegaPairing, omegaPairing_conj_symm]

@[simp] theorem sphereInner_self_im (Q : holomorphicFunctionsSphere) :
    (sphereInner Q Q).im = 0 := by
  simp [sphereInner_eq_omegaPairing]

theorem sphereInner_self_re_nonneg (Q : holomorphicFunctionsSphere) :
    0 ≤ (sphereInner Q Q).re := by
  rw [sphereInner_eq_omegaPairing]
  exact omegaPairing_self_re_nonneg _

@[simp] theorem sphereInner_self_eq_zero_iff {Q : holomorphicFunctionsSphere} :
    sphereInner Q Q = 0 ↔ Q = 0 := by
  rw [sphereInner_eq_omegaPairing, omegaPairing_self_eq_zero_iff]
  exact ⟨fun h ↦ holomorphicOmegaEquivSphere.symm.injective (h.trans (map_zero _).symm),
    fun h ↦ by rw [h, map_zero]⟩

theorem sphereInner_self_re_pos {Q : holomorphicFunctionsSphere} (hQ : Q ≠ 0) :
    0 < (sphereInner Q Q).re := by
  rw [sphereInner_eq_omegaPairing]
  exact omegaPairing_self_re_pos
    (fun h ↦ hQ (holomorphicOmegaEquivSphere.symm.injective (h.trans (map_zero _).symm)))

/-- Wrapper type equipping $\mathrm{CSH}(m) \subseteq \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$
with the Hilbert inner product induced by `sphereInner` (`\label{prop:SchauderSphere}`(b)). -/
structure ComplexSphericalHarmonicsHilbert (m : ℕ) where
  /-- Underlying vector in `complexSphericalHarmonicsDeg m`. -/
  toSubmodule : complexSphericalHarmonicsDeg m

namespace ComplexSphericalHarmonicsHilbert

@[ext] theorem ext {m : ℕ} {x y : ComplexSphericalHarmonicsHilbert m}
    (h : x.toSubmodule = y.toSubmodule) : x = y := by
  cases x; cases y; simp_all

instance instZero (m : ℕ) : Zero (ComplexSphericalHarmonicsHilbert m) := ⟨⟨0⟩⟩
instance instAdd (m : ℕ) : Add (ComplexSphericalHarmonicsHilbert m) :=
  ⟨fun x y ↦ ⟨x.toSubmodule + y.toSubmodule⟩⟩
instance instNeg (m : ℕ) : Neg (ComplexSphericalHarmonicsHilbert m) :=
  ⟨fun x ↦ ⟨-x.toSubmodule⟩⟩

instance instAddCommGroup (m : ℕ) : AddCommGroup (ComplexSphericalHarmonicsHilbert m) where
  add_assoc x y z := ext (add_assoc _ _ _)
  zero_add x := ext (zero_add _)
  add_zero x := ext (add_zero _)
  neg_add_cancel x := ext (neg_add_cancel _)
  nsmul := nsmulRec
  zsmul := zsmulRec
  add_comm x y := ext (add_comm _ _)

instance instModule (m : ℕ) : Module ℂ (ComplexSphericalHarmonicsHilbert m) where
  smul c x := ⟨c • x.toSubmodule⟩
  one_smul _ := ext (one_smul _ _)
  mul_smul _ _ _ := ext (mul_smul _ _ _)
  smul_zero _ := ext (smul_zero _)
  smul_add _ _ _ := ext (smul_add _ _ _)
  add_smul _ _ _ := ext (add_smul _ _ _)
  zero_smul _ := ext (zero_smul _ _)

@[simp] lemma toSubmodule_zero (m : ℕ) :
    (0 : ComplexSphericalHarmonicsHilbert m).toSubmodule = 0 := rfl

@[simp] lemma toSubmodule_add {m : ℕ} (x y : ComplexSphericalHarmonicsHilbert m) :
    (x + y).toSubmodule = x.toSubmodule + y.toSubmodule := rfl

@[simp] lemma toSubmodule_neg {m : ℕ} (x : ComplexSphericalHarmonicsHilbert m) :
    (-x).toSubmodule = -x.toSubmodule := rfl

@[simp] lemma toSubmodule_smul {m : ℕ} (c : ℂ) (x : ComplexSphericalHarmonicsHilbert m) :
    (c • x).toSubmodule = c • x.toSubmodule := rfl

instance instInner (m : ℕ) : Inner ℂ (ComplexSphericalHarmonicsHilbert m) :=
  ⟨fun x y ↦ sphereInner y.toSubmodule.1 x.toSubmodule.1⟩

/-- `InnerProductSpace.Core` on `ComplexSphericalHarmonicsHilbert m` given by
`⟪x, y⟫ = sphereInner y.toSubmodule.1 x.toSubmodule.1`. -/
@[instance_reducible] noncomputable def innerProductCore (m : ℕ) :
    InnerProductSpace.Core ℂ (ComplexSphericalHarmonicsHilbert m) where
  toInner := instInner m
  conj_inner_symm x y := (sphereInner_conj_symm x.toSubmodule.1 y.toSubmodule.1).symm
  re_inner_nonneg x := sphereInner_self_re_nonneg x.toSubmodule.1
  add_left x y z := by
    change sphereInner z.toSubmodule.1 (x + y).toSubmodule.1 = _
    simp only [toSubmodule_add, Submodule.coe_add, sphereInner_add_right]
    rfl
  smul_left x y r := by
    change sphereInner y.toSubmodule.1 (r • x).toSubmodule.1 = _
    simp only [toSubmodule_smul, SetLike.val_smul, sphereInner_smul_right]
    rfl
  definite x hx := by
    change sphereInner x.toSubmodule.1 x.toSubmodule.1 = 0 at hx
    ext1
    exact Subtype.ext (sphereInner_self_eq_zero_iff.mp hx)

instance instNormedAddCommGroup (m : ℕ) :
    NormedAddCommGroup (ComplexSphericalHarmonicsHilbert m) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (ComplexSphericalHarmonicsHilbert m) _ _ _
    (innerProductCore m)

instance instInnerProductSpace (m : ℕ) :
    InnerProductSpace ℂ (ComplexSphericalHarmonicsHilbert m) :=
  InnerProductSpace.ofCore _

end ComplexSphericalHarmonicsHilbert

@[simp] theorem complexSphericalHarmonicsHilbert_inner_eq {m : ℕ}
    (x y : ComplexSphericalHarmonicsHilbert m) :
    ⟪x, y⟫_ℂ = sphereInner y.toSubmodule.1 x.toSubmodule.1 := rfl

@[simp] theorem complexSphericalHarmonicsHilbert_norm_sq_eq {m : ℕ}
    (x : ComplexSphericalHarmonicsHilbert m) :
    ‖x‖ ^ 2 = (sphereInner x.toSubmodule.1 x.toSubmodule.1).re := by
  simpa only [complexSphericalHarmonicsHilbert_inner_eq, RCLike.re_eq_complex_re] using
    (norm_sq_eq_re_inner (𝕜 := ℂ) x)

/-- Canonical linear equivalence between `ComplexSphericalHarmonicsHilbert m` and
`complexSphericalHarmonicsDeg m`. -/
def complexSphericalHarmonicsHilbertLinearEquiv (m : ℕ) :
    ComplexSphericalHarmonicsHilbert m ≃ₗ[ℂ] complexSphericalHarmonicsDeg m where
  toFun x := x.toSubmodule
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun y := ⟨y⟩
  left_inv _ := rfl
  right_inv _ := rfl

instance instFiniteDimensionalComplexSphericalHarmonicsHilbert (m : ℕ) :
    FiniteDimensional ℂ (ComplexSphericalHarmonicsHilbert m) :=
  (complexSphericalHarmonicsHilbertLinearEquiv m).symm.finiteDimensional

instance instCompleteSpaceComplexSphericalHarmonicsHilbert (m : ℕ) :
    CompleteSpace (ComplexSphericalHarmonicsHilbert m) :=
  FiniteDimensional.completeSpace ℂ (ComplexSphericalHarmonicsHilbert m)

/-- Topological equivalence (`\label{prop:SchauderSphere}`(b)) between the Hilbert-space norm
topology on `ComplexSphericalHarmonicsHilbert m` and the subspace locally-uniform topology on
`complexSphericalHarmonicsDeg m`. -/
def complexSphericalHarmonicsHilbertEquiv (m : ℕ) :
    ComplexSphericalHarmonicsHilbert m ≃L[ℂ] complexSphericalHarmonicsDeg m :=
  let _ : IsTopologicalAddGroup (complexSphericalHarmonicsDeg m) :=
    PolynormableSpace.isTopologicalAddGroup ℂ (complexSphericalHarmonicsDeg m)
  let _ : T2Space (complexSphericalHarmonicsDeg m) :=
    (instIsFrechetSpaceComplexSphericalHarmonicsDeg m).t2Space
  (complexSphericalHarmonicsHilbertLinearEquiv m).toContinuousLinearEquiv

theorem complexSphericalHarmonicsHilbertEquiv_def (m : ℕ) :
    complexSphericalHarmonicsHilbertEquiv m =
      (let _ : IsTopologicalAddGroup (complexSphericalHarmonicsDeg m) :=
        PolynormableSpace.isTopologicalAddGroup ℂ (complexSphericalHarmonicsDeg m)
      let _ : T2Space (complexSphericalHarmonicsDeg m) :=
        (instIsFrechetSpaceComplexSphericalHarmonicsDeg m).t2Space
      (complexSphericalHarmonicsHilbertLinearEquiv m).toContinuousLinearEquiv) := by
  rw [complexSphericalHarmonicsHilbertEquiv]

@[simp] theorem complexSphericalHarmonicsHilbertEquiv_apply {m : ℕ}
    (x : ComplexSphericalHarmonicsHilbert m) :
    complexSphericalHarmonicsHilbertEquiv m x = x.toSubmodule := by
  rw [complexSphericalHarmonicsHilbertEquiv_def]; rfl

@[simp] theorem complexSphericalHarmonicsHilbertEquiv_symm_apply {m : ℕ}
    (y : complexSphericalHarmonicsDeg m) :
    (complexSphericalHarmonicsHilbertEquiv m).symm y = ⟨y⟩ := by
  rw [complexSphericalHarmonicsHilbertEquiv_def]; rfl

theorem finrank_complexSphericalHarmonicsHilbert (m : ℕ) :
    Module.finrank ℂ (ComplexSphericalHarmonicsHilbert m) = 2 * m + 1 := by
  rw [(complexSphericalHarmonicsHilbertLinearEquiv m).finrank_eq,
    finrank_complexSphericalHarmonicsDeg m]

/-- Embed the sPFM $Q_n^{-m}$ (`|n| ≤ m`) into `ComplexSphericalHarmonicsHilbert m`. -/
def spfmSphereHilbert (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ComplexSphericalHarmonicsHilbert m :=
  ⟨⟨spfmSphere m n.1, spfmSphere_mem_deg m n.1⟩⟩

@[simp] theorem spfmSphereHilbert_toSubmodule (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ((spfmSphereHilbert m n).toSubmodule : holomorphicFunctionsSphere) = spfmSphere m n.1 := by
  rw [spfmSphereHilbert]

theorem complexSphericalHarmonicsHilbert_inner_spfm (m : ℕ)
    (n q : {n : ℤ // n.natAbs ≤ m}) :
    ⟪spfmSphereHilbert m n, spfmSphereHilbert m q⟫_ℂ =
      if n = q then
        (m.choose n.1.natAbs : ℂ) /
          ((2 * (m : ℂ) + 1) * ((m + n.1.natAbs).choose n.1.natAbs : ℂ))
      else 0 := by
  rw [complexSphericalHarmonicsHilbert_inner_eq, spfmSphereHilbert_toSubmodule,
    spfmSphereHilbert_toSubmodule, sphereInner_spfmSphere]
  by_cases hnq : n = q
  · subst hnq; simp
  · have hne : ¬ (m = m ∧ q.1 = n.1) := fun ⟨_, h⟩ ↦ hnq (Subtype.ext h.symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hnq]

/-- Orthogonal basis `{Q_n^{-m} : |n| ≤ m}` of `ComplexSphericalHarmonicsHilbert m`. -/
def spfmHilbertAlgebraicBasis (m : ℕ) :
    Module.Basis {n : ℤ // n.natAbs ≤ m} ℂ (ComplexSphericalHarmonicsHilbert m) :=
  (spfmEigenspaceBasis m).map (complexSphericalHarmonicsHilbertLinearEquiv m).symm

@[simp] theorem spfmHilbertAlgebraicBasis_apply (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    spfmHilbertAlgebraicBasis m n = spfmSphereHilbert m n := by
  rw [spfmHilbertAlgebraicBasis, Module.Basis.map_apply]
  ext1; apply Subtype.ext
  exact coe_spfmEigenspaceBasis m n

/-- Embed the orthonormal sPFM $Y_n^{-m} \circ S^{-1}$ (`|n| ≤ m`) into
`ComplexSphericalHarmonicsHilbert m`. -/
def orthonormalSPFMHilbert (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ComplexSphericalHarmonicsHilbert m :=
  orthonormalPFMScale m n.1 • spfmSphereHilbert m n

theorem orthonormalSPFMHilbert_toSubmodule (m : ℕ) (n : {n : ℤ // n.natAbs ≤ m}) :
    ((orthonormalSPFMHilbert m n).toSubmodule : holomorphicFunctionsSphere) =
      orthonormalSPFM ⟨(m, n.1), n.2⟩ := by
  rw [orthonormalSPFMHilbert, ComplexSphericalHarmonicsHilbert.toSubmodule_smul,
    SetLike.val_smul, spfmSphereHilbert_toSubmodule,
    orthonormalSPFM_eq_smul_spfmSphere (⟨(m, n.1), n.2⟩ : pfmIndex)]

theorem orthonormal_orthonormalSPFM_hilbert (m : ℕ) :
    Orthonormal ℂ (orthonormalSPFMHilbert m) := by
  rw [orthonormal_iff_ite]
  intro n q
  rw [complexSphericalHarmonicsHilbert_inner_eq, orthonormalSPFMHilbert_toSubmodule,
    orthonormalSPFMHilbert_toSubmodule]
  have hp : sphereInner (orthonormalSPFM (⟨(m, q.1), q.2⟩ : pfmIndex))
        (orthonormalSPFM (⟨(m, n.1), n.2⟩ : pfmIndex)) =
      if (⟨(m, q.1), q.2⟩ : pfmIndex) = ⟨(m, n.1), n.2⟩ then 1 else 0 :=
    sphereInner_orthonormalSPFM ⟨(m, q.1), q.2⟩ ⟨(m, n.1), n.2⟩
  rw [hp]
  by_cases hnq : n = q
  · subst hnq; simp
  · have hne : (⟨(m, q.1), q.2⟩ : pfmIndex) ≠ ⟨(m, n.1), n.2⟩ :=
      fun h ↦ hnq (Subtype.ext (congrArg (fun u : pfmIndex ↦ u.1.2) h).symm)
    rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, ite_eq_right_iff.mpr fun h ↦ absurd h hnq]

private lemma toSubmodule_finset_sum_csh {ι : Type*} (m : ℕ) (s : Finset ι)
    (f : ι → ComplexSphericalHarmonicsHilbert m) :
    (∑ i ∈ s, f i).toSubmodule = ∑ i ∈ s, (f i).toSubmodule := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha,
      ComplexSphericalHarmonicsHilbert.toSubmodule_add, ih]

/-- Orthonormal Hilbert basis `{Y_n^{-m} ∘ S^{-1} : |n| ≤ m}` of
`ComplexSphericalHarmonicsHilbert m` (`\label{prop:SchauderSphere}`(b)). -/
def orthonormalSPFMHilbertBasis (m : ℕ) :
    HilbertBasis {n : ℤ // n.natAbs ≤ m} ℂ (ComplexSphericalHarmonicsHilbert m) :=
  HilbertBasis.mk (orthonormal_orthonormalSPFM_hilbert m) (by
    rw [top_le_iff, eq_top_iff]
    intro x _
    refine _root_.subset_closure ?_
    have hsp : x.toSubmodule ∈ Submodule.span ℂ
        (Set.range fun n : {n : ℤ // n.natAbs ≤ m} ↦ spfmEigenspaceBasis m n) := by
      rw [(spfmEigenspaceBasis m).span_eq]; trivial
    rw [Submodule.mem_span_range_iff_exists_fun] at hsp
    rcases hsp with ⟨c, hc⟩
    have hx_eq : x = ∑ n : {n : ℤ // n.natAbs ≤ m},
        (c n * (orthonormalPFMScale m n.1)⁻¹) • orthonormalSPFMHilbert m n := by
      ext1; apply Subtype.ext
      rw [← hc, toSubmodule_finset_sum_csh]
      simp only [Submodule.coe_sum]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [SetLike.val_smul, coe_spfmEigenspaceBasis,
        ComplexSphericalHarmonicsHilbert.toSubmodule_smul, SetLike.val_smul,
        orthonormalSPFMHilbert_toSubmodule,
        orthonormalSPFM_eq_smul_spfmSphere (⟨(m, n.1), n.2⟩ : pfmIndex), smul_smul,
        mul_assoc, inv_mul_cancel₀ (orthonormalPFMScale_ne_zero ⟨(m, n.1), n.2⟩), mul_one]
    rw [hx_eq]
    exact Submodule.sum_mem _ fun n _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨n, rfl⟩))

@[simp] theorem coe_orthonormalSPFMHilbertBasis (m : ℕ) :
    ⇑(orthonormalSPFMHilbertBasis m) = orthonormalSPFMHilbert m :=
  HilbertBasis.coe_mk (orthonormal_orthonormalSPFM_hilbert m) _

/-- Mutual orthogonality of $\mathrm{CSH}(m)$ and $\mathrm{CSH}(p)$ for $m \ne p$
(`\label{prop:SchauderSphere}`(b), `l.1173`). -/
theorem sphereInner_eq_zero_of_mem_deg_ne {m p : ℕ} (hmp : m ≠ p)
    {Q P : holomorphicFunctionsSphere} (hQ : Q ∈ complexSphericalHarmonicsDeg m)
    (hP : P ∈ complexSphericalHarmonicsDeg p) : sphereInner Q P = 0 := by
  rw [complexSphericalHarmonicsDeg_eq_span_spfm, Submodule.mem_span_range_iff_exists_fun] at hQ hP
  rcases hQ with ⟨c, rfl⟩
  rcases hP with ⟨d, rfl⟩
  rw [sphereInner_sum_left]
  refine Finset.sum_eq_zero fun n _ ↦ ?_
  rw [sphereInner_sum_right]
  refine Finset.sum_eq_zero fun q _ ↦ ?_
  rw [sphereInner_smul_left, sphereInner_smul_right,
    sphereInner_spfmSphere_of_ne (Or.inl hmp), mul_zero, mul_zero]

/-! ### 5. Shadow characterization corollary (`l.1180–1182`) and harmonic uniqueness (`l.1187`) -/

theorem eq_zero_of_eqOn_realToComplexSphere {Q : holomorphicFunctionsSphere}
    (hQ : ∀ x : RealTwoSphere, (Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x) = 0) :
    Q = 0 := by
  rw [← sphereInner_self_eq_zero_iff, sphereInner_def]
  have hz : (fun x : RealTwoSphere ↦
      (Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x) *
        conj ((Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x))) = fun _ ↦ 0 := by
    ext x; simp [hQ x]
  rw [hz, integral_zero]

/-- **Shadow characterization corollary (`l.1180–1182`)**:
$f \in \mathcal{A}(\widehat{\mathbb{C}})$ iff there exists a (necessarily unique)
$Q \in \mathcal{H}(\mathbb{S}_{\mathbb{C}}^2)$ such that
$f \circ S^{-1} = Q|_{\mathbb{S}_{\mathbb{R}}^2}$, expressed via `sphereStereo` as
$f(\mathrm{sphereStereo}\ x) = Q(\mathrm{realToComplexSphere}\ x)$. -/
theorem mem_shadowAlgebraSphere_iff_existsUnique_holomorphicSphere (f : smoothFunctionsSphere) :
    f ∈ shadowAlgebraSphere ↔
      ∃! Q : holomorphicFunctionsSphere, ∀ x : RealTwoSphere,
        (f : C(OnePoint ℂ, ℂ)) (sphereStereo x) =
          (Q : C(ComplexTwoSphere, ℂ)) (realToComplexSphere x) := by
  constructor
  · intro hf
    rw [mem_shadowAlgebraSphere_iff] at hf
    rcases hf with ⟨F, rfl⟩
    refine ⟨holomorphicOmegaEquivSphere F, fun x ↦ ?_, fun Q hQ ↦ ?_⟩
    · rw [shadowSphereAlgHom_apply, shadowSphereFun_apply, holomorphicOmegaEquivSphere_apply,
        complexSphereToOmega_realToComplexSphere]
    · apply eq_of_sub_eq_zero
      apply eq_zero_of_eqOn_realToComplexSphere
      intro x
      rw [Subalgebra.coe_sub, ContinuousMap.sub_apply, ← hQ x, shadowSphereAlgHom_apply,
        shadowSphereFun_apply, holomorphicOmegaEquivSphere_apply,
        complexSphereToOmega_realToComplexSphere, sub_self]
  · rintro ⟨Q, hQ, -⟩
    rw [mem_shadowAlgebraSphere_iff]
    refine ⟨holomorphicOmegaEquivSphere.symm Q, Subtype.ext <| ContinuousMap.ext fun z ↦ ?_⟩
    rw [shadowSphereAlgHom_apply, shadowSphereFun_apply, holomorphicOmegaEquivSphere_symm_apply,
      omegaToComplexSphere_ellHatC, ← hQ (sphereStereo.symm z), Diffeomorph.apply_symm_apply]

/-- Bijective correspondence between spherical Laplacian eigenspaces
$X_{4m(m+1)}(\widehat{\mathbb{C}})$ and complex spherical harmonics $\mathrm{CSH}(m)$. -/
theorem existsUnique_complexSphericalHarmonicsDeg_of_mem_eigenspaceSphere (m : ℕ)
    {f : smoothFunctionsSphere}
    (hf : f ∈ eigenspaceSphere (4 * (m : ℂ) * ((m : ℂ) + 1))) :
    ∃! Q : complexSphericalHarmonicsDeg m, ∀ x : RealTwoSphere,
      (f : C(OnePoint ℂ, ℂ)) (sphereStereo x) =
        ((Q : holomorphicFunctionsSphere) : C(ComplexTwoSphere, ℂ))
          (realToComplexSphere x) := by
  obtain ⟨F, hF, huniq⟩ := existsUnique_eigenspaceOmega_shadowSphere_eq _ hf
  refine ⟨⟨holomorphicOmegaEquivSphere F.1,
      mem_complexSphericalHarmonicsDeg_iff.mpr ⟨F.1, F.2, rfl⟩⟩,
    fun x ↦ ?_, fun Q hQ ↦ ?_⟩
  · rw [← hF, shadowSphereAlgHom_apply, shadowSphereFun_apply,
      holomorphicOmegaEquivSphere_apply, complexSphereToOmega_realToComplexSphere]
  · have hmem : f ∈ shadowAlgebraSphere := eigenspaceSphere_subset_shadowAlgebraSphere _ f hf
    obtain ⟨Q₀, _, hQ₀_uniq⟩ :=
      (mem_shadowAlgebraSphere_iff_existsUnique_holomorphicSphere f).mp hmem
    have h1 := hQ₀_uniq Q.1 hQ
    have h2 := hQ₀_uniq (holomorphicOmegaEquivSphere F.1) (fun x ↦ by
      rw [← hF, shadowSphereAlgHom_apply, shadowSphereFun_apply,
        holomorphicOmegaEquivSphere_apply, complexSphereToOmega_realToComplexSphere])
    exact Subtype.ext (h1.trans h2.symm)

private lemma mvPolynomial_eq_zero_of_eval_eq_zero_on_pi {d : ℕ}
    (P : MvPolynomial (Fin d) ℂ) (s : Fin d → Set ℂ) (hs : ∀ i : Fin d, (s i).Infinite)
    (heval : ∀ z : Fin d → ℂ, (∀ i, z i ∈ s i) → MvPolynomial.eval z P = 0) : P = 0 := by
  induction d with
  | zero =>
    have hC : ∀ Q : MvPolynomial (Fin 0) ℂ,
        Q = MvPolynomial.C (MvPolynomial.eval Fin.elim0 Q) := by
      intro Q
      induction Q using MvPolynomial.induction_on with
      | C a => simp
      | add p q hp hq => simp only [map_add]; rw [← hp, ← hq]
      | mul_X p j _ => exact Fin.elim0 j
    rw [hC P, heval Fin.elim0 fun i ↦ Fin.elim0 i, map_zero]
  | succ k ih =>
    let Q := MvPolynomial.finSuccEquiv ℂ k P
    have hQ : Q = 0 := by
      rw [AddMonoidAlgebra.ext_iff, DFunLike.ext_iff]
      intro j
      rw [Polynomial.coeff_zero]
      refine ih (Q.coeff j) (fun i ↦ s i.succ) (fun i ↦ hs i.succ) fun y hy ↦ ?_
      have hpoly : Polynomial.map (MvPolynomial.eval y) Q = 0 := by
        refine Polynomial.eq_zero_of_infinite_isRoot _ ((hs 0).mono fun x hx ↦ ?_)
        change (Polynomial.map (MvPolynomial.eval y) Q).IsRoot x
        rw [Polynomial.IsRoot.def, ← MvPolynomial.eval_eq_eval_mv_eval' y x P]
        exact heval (Fin.cons x y) (Fin.cases hx hy)
      have hc := congrArg (fun R : Polynomial ℂ ↦ R.coeff j) hpoly
      simpa using hc
    exact (MvPolynomial.finSuccEquiv ℂ k).injective (by simpa [Q] using hQ)

private lemma isHomogeneous_eval_smul_three {m : ℕ} {P : MvPolynomial (Fin 3) ℂ}
    (hP : P.IsHomogeneous m) (c : ℂ) (x : Fin 3 → ℂ) :
    MvPolynomial.eval (fun k ↦ c * x k) P = c ^ m * MvPolynomial.eval x P := by
  rw [MvPolynomial.eval_eq', MvPolynomial.eval_eq', Finset.mul_sum]
  refine Finset.sum_congr rfl fun e he ↦ ?_
  have hdeg : ∑ i : Fin 3, e i = m := by
    have hne : P.coeff e ≠ 0 := MvPolynomial.mem_support_iff.mp he
    simpa [Finsupp.weight_apply, Finsupp.sum_fintype] using hP hne
  have hprod : (∏ i : Fin 3, (c * x i) ^ e i) = c ^ m * ∏ i : Fin 3, x i ^ e i := by
    simp only [mul_pow, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, hdeg]
  rw [hprod]; ring

/-- Uniqueness of harmonic $m$-homogeneous polynomials in $\mathbb{C}[z_1, z_2, z_3]$ determined
by their values on $\mathbb{S}_{\mathbb{R}}^2$ (Wada uniqueness remark, `l.1187`). -/
theorem eq_of_eval_eq_on_realTwoSphere_of_harmonicSubmodule {m : ℕ}
    {P₁ P₂ : MvPolynomial (Fin 3) ℂ}
    (hP₁ : P₁ ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ m)
    (hP₂ : P₂ ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ m)
    (heq : ∀ σ : RealTwoSphere,
      MvPolynomial.eval (realToComplexSphere σ : Fin 3 → ℂ) P₁ =
        MvPolynomial.eval (realToComplexSphere σ : Fin 3 → ℂ) P₂) : P₁ = P₂ := by
  have hhom : (P₁ - P₂).IsHomogeneous m := by
    have hmem := (MvPolynomial.harmonicSubmodule (Fin 3) ℂ m).sub_mem hP₁ hP₂
    exact (MvPolynomial.mem_harmonicSubmodule_iff.mp hmem).1
  refine sub_eq_zero.mp ?_
  let s : Fin 3 → Set ℂ := fun _ ↦ (fun r : ℝ ↦ (r : ℂ)) '' Set.Ioi (1 : ℝ)
  have hs : ∀ i : Fin 3, (s i).Infinite := fun _ ↦
    (Set.Ioi_infinite (1 : ℝ)).image Complex.ofReal_injective.injOn
  refine mvPolynomial_eq_zero_of_eval_eq_zero_on_pi (P₁ - P₂) s hs fun z hz ↦ ?_
  have hz' : ∀ i : Fin 3, ∃ r : ℝ, 1 < r ∧ (r : ℂ) = z i := fun i ↦ by
    simpa only [s, Set.mem_image, Set.mem_Ioi] using hz i
  choose r hr hzr using hz'
  let v : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 r
  have hv0 : v ≠ 0 := fun h0 ↦ by
    have h00 : v 0 = 0 := by rw [h0]; rfl
    change r 0 = 0 at h00
    linarith [hr 0]
  have hnorm0 : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv0
  let σ : RealTwoSphere := ⟨‖v‖⁻¹ • v, by
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, Real.norm_of_nonneg (norm_nonneg _),
      inv_mul_cancel₀ hnorm0]⟩
  have hzeq : z = fun k ↦ (‖v‖ : ℂ) * (realToComplexSphere σ : Fin 3 → ℂ) k := by
    ext k
    rw [← hzr k, coe_realToComplexSphere_apply]
    have hk : (σ : EuclideanSpace ℝ (Fin 3)) k = ‖v‖⁻¹ * r k := rfl
    rw [hk, Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ hnorm0,
      Complex.ofReal_one, one_mul]
  rw [hzeq, isHomogeneous_eval_smul_three hhom]
  have hdiff : MvPolynomial.eval (realToComplexSphere σ : Fin 3 → ℂ) (P₁ - P₂) = 0 := by
    rw [map_sub, heq σ, sub_self]
  rw [hdiff, mul_zero]

/-- Every complex spherical harmonic $Q \in \mathrm{CSH}(m)$ extends uniquely to a harmonic
$m$-homogeneous polynomial $P \in \mathcal{H}_m(\mathbb{C}^3)$ (`l.1187`). -/
theorem existsUnique_harmonicSubmodule_of_mem_complexSphericalHarmonicsDeg (m : ℕ)
    {Q : holomorphicFunctionsSphere} (hQ : Q ∈ complexSphericalHarmonicsDeg m) :
    ∃! P : MvPolynomial (Fin 3) ℂ, P ∈ MvPolynomial.harmonicSubmodule (Fin 3) ℂ m ∧
      ∀ σ : ComplexTwoSphere,
        MvPolynomial.eval (σ : Fin 3 → ℂ) P = (Q : C(ComplexTwoSphere, ℂ)) σ := by
  rw [mem_complexSphericalHarmonicsDeg_iff] at hQ
  rcases hQ with ⟨F, hF, rfl⟩
  obtain ⟨P, hP, hPeq⟩ := exists_harmonicSubmodule_eq_hat m hF
  refine ⟨P, ⟨hP, fun σ ↦ ?_⟩, fun P' ⟨hP', hP'eq⟩ ↦ ?_⟩
  · have hmem := complexTwoSphereSet_subset_complexNormSqDomain σ.mem_complexTwoSphereSet
    rw [← hPeq _ hmem, complexSphericalHarmonicHat_of_mem_sphere,
      holomorphicOmegaEquivSphere_apply]
  · refine eq_of_eval_eq_on_realTwoSphere_of_harmonicSubmodule hP' hP fun x ↦ ?_
    have hmem := complexTwoSphereSet_subset_complexNormSqDomain
      (realToComplexSphere x).mem_complexTwoSphereSet
    rw [hP'eq (realToComplexSphere x), holomorphicOmegaEquivSphere_apply, ← hPeq _ hmem,
      complexSphericalHarmonicHat_of_mem_sphere]

end

end Papers.arxiv_2312_12931

end
