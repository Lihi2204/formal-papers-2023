module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: A. R. Mirotin, "On the spectra of
   multidimensional normal discrete Hausdorff operators", arXiv:2307.03271,
   https://arxiv.org/abs/2307.03271. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_03271.MainCorollaries

import Mathlib.Algebra.Group.Pointwise.Set.Basic
import PaperLib.Analysis.Spectral.NormalPerturbation
import PaperLib.Dynamics.Torus.KroneckerContinuous
import PaperLib.Topology.MetricSpace.HausdorffConnected
import Mathlib.Analysis.CStarAlgebra.Spectrum
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Order.Monotone

/-!
# Scalar-Dilation Operators, Connectedness, and Definite Point Spectra (`arXiv:2307.03271` §3)

This module formalizes the remaining results of Section 3 of A. R. Mirotin,
*On the spectra of multidimensional normal discrete Hausdorff operators* (`arXiv:2307.03271`):

1. **Theorem 2(i)** (`theorem_2_i`, `\label{th:2}`): spectrum and operator norm of scalar-dilation
   operators $\mathcal{H}_{c, a}$ ($A(k) = a(k) I_d$, $d \ge 1$) via the scalar symbol $\varphi$
   and conjugate scalar symbol $\varphi^*$.
2. **Theorem 2(ii)** (`theorem_2_ii`): connectedness of $\sigma(\mathcal{H}_{c, a})$, annulus/disc
   characterization, Weyl spectrum equality $\sigma_{ew}(\mathcal{H}_{c, a}) =
   \sigma(\mathcal{H}_{c, a})$, compact-perturbation repair, and counterexample
   (`theorem_2_ii_literal_set_counterexample`) showing why the arithmetic hypothesis must be an
   indexed `LinearIndependent ℤ` family.
3. **Remark 3** (`remark_3_connectedness`): connectedness under Theorem 2(ii) and Corollaries
   `\ref{Pos}` and `\ref{Neg}`.
4. **Corollaries 6 & 7** (`corollary_6_posDef_pointSpectrum` `\label{Pos:p}`,
   `corollary_7_negDef_pointSpectrum` `\label{Neg:p}`): rigidity of eigenvalues for positive- and
   negative-definite families with real analytic scalar symbol.
-/

public section

open Filter MeasureTheory Set ContinuousLinearMap
open scoped ENNReal NNReal Topology InnerProductSpace Matrix ComplexConjugate Pointwise

namespace Papers.arxiv_2307_03271

section ScalarDilation

/-- Every nonzero scalar multiple of the identity matrix has nonzero determinant. -/
theorem det_smul_one_ne_zero {d : ℕ} {a : ℤ → ℝ} (ha : ∀ k : ℤ, a k ≠ 0) (k : ℤ) :
    (a k • (1 : Matrix (Fin d) (Fin d) ℝ)).det ≠ 0 := by
  rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  exact pow_ne_zero d (ha k)

/-- Simplification of `HasFiniteHausdorffNorm 2 c (fun k ↦ a k • 1)` in scalar form. -/
theorem hasFiniteHausdorffNorm_smul_one_iff {d : ℕ} (c : ℤ → ℂ) (a : ℤ → ℝ) :
    HasFiniteHausdorffNorm 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)) ↔
      Summable fun k : ℤ ↦ ‖c k‖ * (|a k| ^ d) ^ (-(1 / 2 : ℝ)) := by
  rw [hasFiniteHausdorffNorm_iff]
  have hpow : (-(1 / (2 : ℝ≥0∞)).toReal) = -(1 / 2 : ℝ) := by simp [ENNReal.toReal_inv]
  simp_rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin, abs_pow, hpow]

private lemma matrix_eq_of_toEuclideanLin_eq' {n : Type*} [Fintype n] [DecidableEq n]
    {M N : Matrix n n ℂ}
    (h : (Matrix.toEuclideanLin M : EuclideanSpace ℂ n →ₗ[ℂ]
        EuclideanSpace ℂ n).toContinuousLinearMap =
      (Matrix.toEuclideanLin N : EuclideanSpace ℂ n →ₗ[ℂ]
        EuclideanSpace ℂ n).toContinuousLinearMap) :
    M = N := by
  ext i j
  have h1 := DFunLike.congr_fun h (PiLp.single 2 j (1 : ℂ))
  have h2 := congrArg (fun v : EuclideanSpace ℂ n ↦ v i) h1
  simpa [Matrix.toLpLin_apply, Matrix.mulVec, PiLp.single_apply] using h2

private lemma toEuclideanLin_octantPermMatrix' (d : ℕ) :
    (Matrix.toEuclideanLin (octantPermMatrix d) :
        EuclideanSpace ℂ (Octant d) →ₗ[ℂ] EuclideanSpace ℂ (Octant d)).toContinuousLinearMap =
      octantPermCLM (fun _ : Fin d ↦ false) :=
  toEuclideanLin_octantPermMatrix d

private lemma forall_eps_norm_mul_lt_iff' {d : ℕ} {f g : EuclideanSpace ℝ (Fin d) → ℂ} {lam : ℂ}
    (hfb : ∃ Cf, ∀ s, ‖f s‖ ≤ Cf) (hgb : ∃ Cg, ∀ s, ‖g s‖ ≤ Cg) :
    (∀ ε > 0, ∃ s, ‖lam - f s‖ * ‖lam - g s‖ < ε) ↔
      lam ∈ closure (Set.range f) ∨ lam ∈ closure (Set.range g) := by
  constructor
  · intro hinf
    have hex : ∀ n : ℕ, ∃ s : EuclideanSpace ℝ (Fin d),
        ‖lam - f s‖ * ‖lam - g s‖ < ((n : ℝ) + 1)⁻¹ ^ 2 := fun n ↦
      hinf (((n : ℝ) + 1)⁻¹ ^ 2) (by positivity)
    choose s hs using hex
    by_cases hf_inf : ∀ N : ℕ, ∃ n ≥ N, ‖lam - f (s n)‖ < ((n : ℝ) + 1)⁻¹
    · left
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := exists_nat_one_div_lt hε
      rw [one_div] at hN
      obtain ⟨n, hn_ge, hn_lt⟩ := hf_inf N
      refine ⟨s n, ?_⟩
      rw [dist_eq_norm]
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((N : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right hn_ge 1)
      linarith
    · right
      push Not at hf_inf
      obtain ⟨N, hN⟩ := hf_inf
      rw [Metric.mem_closure_range_iff]
      intro ε hε
      obtain ⟨M, hM⟩ := exists_nat_one_div_lt hε
      rw [one_div] at hM
      let n := max N M
      have hfn : ((n : ℝ) + 1)⁻¹ ≤ ‖lam - f (s n)‖ := hN n (le_max_left N M)
      have hgn : ‖lam - g (s n)‖ < ((n : ℝ) + 1)⁻¹ := by
        by_contra hge
        push Not at hge
        have hprod := mul_le_mul hfn hge (by positivity) (norm_nonneg _)
        rw [← sq] at hprod
        exact (hs n).not_ge hprod
      refine ⟨s n, ?_⟩
      rw [dist_eq_norm]
      have h1 : ((n : ℝ) + 1)⁻¹ ≤ ((M : ℝ) + 1)⁻¹ :=
        inv_anti₀ (by positivity) (by exact_mod_cast Nat.add_le_add_right (le_max_right N M) 1)
      linarith
  · rintro (hf | hg) ε hε
    · obtain ⟨Cg, hCg⟩ := hgb
      have hpos : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hCg 0)
      rw [Metric.mem_closure_range_iff] at hf
      let δ := ε / (‖lam‖ + Cg + 1)
      obtain ⟨s, hs⟩ := hf δ (by positivity)
      refine ⟨s, ?_⟩
      rw [dist_eq_norm] at hs
      have hgs : ‖lam - g s‖ ≤ ‖lam‖ + Cg :=
        (norm_sub_le lam (g s)).trans (add_le_add le_rfl (hCg s))
      calc ‖lam - f s‖ * ‖lam - g s‖
          ≤ ‖lam - f s‖ * (‖lam‖ + Cg) := mul_le_mul_of_nonneg_left hgs (norm_nonneg _)
        _ ≤ δ * (‖lam‖ + Cg) := mul_le_mul_of_nonneg_right hs.le (by positivity)
        _ < δ * (‖lam‖ + Cg + 1) := mul_lt_mul_of_pos_left (by linarith) (by positivity)
        _ = ε := by
            dsimp only [δ]
            field_simp [show ‖lam‖ + Cg + 1 ≠ 0 by positivity]
    · obtain ⟨Cf, hCf⟩ := hfb
      have hpos : 0 ≤ Cf := (norm_nonneg (f 0)).trans (hCf 0)
      rw [Metric.mem_closure_range_iff] at hg
      let δ := ε / (‖lam‖ + Cf + 1)
      obtain ⟨s, hs⟩ := hg δ (by positivity)
      refine ⟨s, ?_⟩
      rw [dist_eq_norm] at hs
      have hfs : ‖lam - f s‖ ≤ ‖lam‖ + Cf :=
        (norm_sub_le lam (f s)).trans (add_le_add le_rfl (hCf s))
      calc ‖lam - f s‖ * ‖lam - g s‖
          ≤ (‖lam‖ + Cf) * ‖lam - g s‖ := mul_le_mul_of_nonneg_right hfs (norm_nonneg _)
        _ ≤ (‖lam‖ + Cf) * δ := mul_le_mul_of_nonneg_left hs.le (by positivity)
        _ < (‖lam‖ + Cf + 1) * δ := mul_lt_mul_of_pos_right (by linarith) (by positivity)
        _ = ε := by
            dsimp only [δ]
            field_simp [show ‖lam‖ + Cf + 1 ≠ 0 by positivity]

/-- **Theorem 2(i)** (`\label{th:2}`): for a scalar-dilation discrete Hausdorff operator
$\mathcal{H}_{c, a}$ on $L^2(\mathbb{R}^d)$ ($d \ge 1$) with $N_2(c, a) < \infty$,
$\sigma(\mathcal{H}_{c, a}) = \mathrm{cl}(\varphi(\mathbb{R}^d) \cup \varphi^*(\mathbb{R}^d))$
and $\|\mathcal{H}_{c, a}\| = \max\{\sup |\varphi|, \sup |\varphi^*|\}$. -/
theorem theorem_2_i {d : ℕ} [NeZero d] (c : ℤ → ℂ) (a : ℤ → ℝ)
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (ha : ∀ k : ℤ, a k ≠ 0) :
    let H := discreteHausdorffOp 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)) hc
      (det_smul_one_ne_zero ha)
    let φ := scalarSymbol c (fun k _ ↦ a k)
    let φs := conjScalarSymbol c a
    spectrum ℂ H = closure (Set.range φ ∪ Set.range φs) ∧
      ‖H‖ = max (⨆ s : EuclideanSpace ℝ (Fin d), ‖φ s‖)
        (⨆ s : EuclideanSpace ℝ (Fin d), ‖φs s‖) := by
  intro H φ φs
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    nontrivial_lp_eucl d
  let A : ℤ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ a k • 1
  let hA : ∀ k : ℤ, (A k).det ≠ 0 := det_smul_one_ne_zero ha
  let a' : ℤ → Fin d → ℝ := fun k _ ↦ a k
  have hdiag : ∀ k : ℤ, (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * A k * 1 = Matrix.diagonal (a' k) :=
    fun k ↦ by
      ext i j
      by_cases hij : i = j <;> simp [A, a', hij]
  let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal (Submonoid.one_mem _) hdiag hc
  have hΦ : ∀ s, matrixSymbolMatrix c a' s =
      ((2 : ℂ)⁻¹ * (φ s + φs s)) • (1 : Matrix (Octant d) (Octant d) ℂ) +
        ((2 : ℂ)⁻¹ * (φ s - φs s)) • octantPermMatrix d := fun s ↦ by
    apply matrix_eq_of_toEuclideanLin_eq'
    rw [← matrixSymbol_def, matrixSymbol_scalarDilation hc' s]
    ext v σ
    rw [← toEuclideanLin_octantPermMatrix' d]
    simp [Matrix.toLpLin_apply, φ, φs]
  have hdet_eq : ∀ lam s,
      (lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a' s).det =
        ((lam - φ s) * (lam - φs s)) ^ (2 ^ (d - 1)) := fun lam s ↦ by
    let α : ℂ := (2 : ℂ)⁻¹ * (φ s + φs s)
    let β : ℂ := (2 : ℂ)⁻¹ * (φ s - φs s)
    have hmat : lam • (1 : Matrix (Octant d) (Octant d) ℂ) - matrixSymbolMatrix c a' s =
        (lam - α) • (1 : Matrix (Octant d) (Octant d) ℂ) + (-β) • octantPermMatrix d := by
      rw [hΦ s]
      ext σ τ
      simp only [α, β, Matrix.sub_apply, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul,
        Matrix.one_apply]
      ring
    rw [hmat, det_smul_one_add_smul_octantPermMatrix (d := d) (lam - α) (-β)]
    have h1 : (lam - α) + (-β) = lam - φ s := by
      dsimp only [α, β]
      ring
    have h2 : (lam - α) - (-β) = lam - φs s := by
      dsimp only [α, β]
      ring
    rw [h1, h2]
  have hspec : spectrum ℂ H = closure (Set.range φ ∪ Set.range φs) := by
    ext lam
    rw [mem_spectrum_discreteHausdorffOp_iff c A hc hA 1 a' (Submonoid.one_mem _) hdiag lam]
    simp_rw [hdet_eq, norm_pow, norm_mul]
    let kpow : ℕ := 2 ^ (d - 1)
    have hkpow : 0 < kpow := pow_pos (by norm_num) _
    have hpow_iff :
        (∀ ε > 0, ∃ s, (‖lam - φ s‖ * ‖lam - φs s‖) ^ kpow < ε) ↔
          ∀ ε > 0, ∃ s, ‖lam - φ s‖ * ‖lam - φs s‖ < ε := by
      constructor
      · intro hinf ε hε
        obtain ⟨s, hs⟩ := hinf (ε ^ kpow) (pow_pos hε _)
        refine ⟨s, ?_⟩
        by_contra hge
        push Not at hge
        have hp := pow_le_pow_left₀ hε.le hge kpow
        linarith
      · intro hinf ε hε
        let δ := ε ^ ((kpow : ℝ)⁻¹)
        have hδ : 0 < δ := Real.rpow_pos_of_pos hε _
        obtain ⟨s, hs⟩ := hinf δ hδ
        refine ⟨s, ?_⟩
        calc (‖lam - φ s‖ * ‖lam - φs s‖) ^ kpow
            < δ ^ kpow := pow_lt_pow_left₀ hs (mul_nonneg (norm_nonneg _) (norm_nonneg _))
                hkpow.ne'
          _ = ε := by
              dsimp only [δ]
              rw [← Real.rpow_natCast, ← Real.rpow_mul hε.le,
                inv_mul_cancel₀ (Nat.cast_ne_zero.mpr hkpow.ne'), Real.rpow_one]
    have hbd1 : ∃ C, ∀ s, ‖φ s‖ ≤ C :=
      ⟨hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a' k)), norm_scalarSymbol_le hc'⟩
    have hbd2 : ∃ C, ∀ s, ‖φs s‖ ≤ C :=
      ⟨hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a' k)), norm_conjScalarSymbol_le hc'⟩
    rw [hpow_iff, forall_eps_norm_mul_lt_iff' hbd1 hbd2, closure_union, Set.mem_union]
  refine ⟨hspec, ?_⟩
  let M : ℝ := max (⨆ s : EuclideanSpace ℝ (Fin d), ‖φ s‖)
    (⨆ s : EuclideanSpace ℝ (Fin d), ‖φs s‖)
  have hM_le : M ≤ ‖H‖ := by
    have hmem_le : ∀ z ∈ spectrum ℂ H, ‖z‖ ≤ ‖H‖ := fun z hz ↦ by
      have h1 : ‖(1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ] _)‖ ≤ 1 :=
        norm_id_le
      exact (spectrum.norm_le_norm_mul_of_mem hz).trans (mul_le_of_le_one_right (norm_nonneg H) h1)
    have hφ_le : ∀ s, ‖φ s‖ ≤ ‖H‖ := fun s ↦
      hmem_le (φ s) (hspec ▸ subset_closure (Or.inl ⟨s, rfl⟩))
    have hφs_le : ∀ s, ‖φs s‖ ≤ ‖H‖ := fun s ↦
      hmem_le (φs s) (hspec ▸ subset_closure (Or.inr ⟨s, rfl⟩))
    exact max_le (ciSup_le hφ_le) (ciSup_le hφs_le)
  have hH_le : ‖H‖ ≤ M := by
    have hcomm := (isSymm_and_commute_of_orthogonal_diag (Submonoid.one_mem _) hdiag).2
    rw [norm_discreteHausdorffOp_eq_sSup_norm_spectrum c A hc hA hcomm]
    refine csSup_le ((spectrum.nonempty H).image norm) ?_
    rintro _ ⟨z, hz, rfl⟩
    have hbdd1 : BddAbove (Set.range fun s : EuclideanSpace ℝ (Fin d) ↦ ‖φ s‖) :=
      ⟨hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a' k)), by
        rintro _ ⟨s, rfl⟩; exact norm_scalarSymbol_le hc' s⟩
    have hbdd2 : BddAbove (Set.range fun s : EuclideanSpace ℝ (Fin d) ↦ ‖φs s‖) :=
      ⟨hausdorffNorm 2 c (fun k ↦ Matrix.diagonal (a' k)), by
        rintro _ ⟨s, rfl⟩; exact norm_conjScalarSymbol_le hc' s⟩
    have hsub : spectrum ℂ H ⊆ {w : ℂ | ‖w‖ ≤ M} := by
      rw [hspec]
      refine closure_minimal ?_ (isClosed_le continuous_norm continuous_const)
      rintro w (⟨s, rfl⟩ | ⟨s, rfl⟩)
      · exact (le_ciSup hbdd1 s).trans (le_max_left _ _)
      · exact (le_ciSup hbdd2 s).trans (le_max_right _ _)
    exact hsub hz
  exact le_antisymm hH_le hM_le

end ScalarDilation

section ScalarConnectednessAndWeyl

private noncomputable def torusSet (n : ℕ) : Set (Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) :=
  {t | ∀ k, ‖t k‖ = 1}

private lemma torusSet_eq_image_exp (n : ℕ) :
    torusSet n =
      (fun θ : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℝ ↦
        fun k ↦ Complex.exp ((θ k : ℂ) * Complex.I)) '' Set.univ := by
  ext t
  constructor
  · intro ht
    have hex : ∀ k : Finset.Icc (-(n : ℤ)) (n : ℤ),
        ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = t k := fun k ↦
      (Complex.norm_eq_one_iff (t k)).mp (ht k)
    choose θ hθ using hex
    exact ⟨θ, Set.mem_univ θ, funext hθ⟩
  · rintro ⟨θ, -, rfl⟩ k
    exact Complex.norm_exp_ofReal_mul_I (θ k)

private lemma isConnected_torusSet (n : ℕ) : IsConnected (torusSet n) := by
  rw [torusSet_eq_image_exp]
  refine isConnected_univ.image _ (continuous_pi fun k ↦ ?_).continuousOn
  exact Complex.continuous_exp.comp
    ((Complex.continuous_ofReal.comp (continuous_apply k)).mul continuous_const)

private lemma isCompact_torusSet (n : ℕ) : IsCompact (torusSet n) := by
  have heq : torusSet n = Set.pi Set.univ fun _ ↦ Metric.sphere (0 : ℂ) 1 := by
    ext t
    simp [torusSet]
  rw [heq]
  exact isCompact_univ_pi fun _ ↦ isCompact_sphere (0 : ℂ) 1

private noncomputable def truncScalarPoly {d : ℕ} (n : ℕ) (c : ℤ → ℂ) (a : ℤ → ℝ)
    (t : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) : ℂ :=
  ∑ k : Finset.Icc (-(n : ℤ)) (n : ℤ),
    c k.1 * ((symbolWeight (fun _ : Fin d ↦ a k.1) : ℝ) : ℂ) * t k

private noncomputable def truncConjScalarPoly {d : ℕ} (n : ℕ) (c : ℤ → ℂ) (a : ℤ → ℝ)
    (t : Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) : ℂ :=
  ∑ k : Finset.Icc (-(n : ℤ)) (n : ℤ),
    ((octSign (decide (0 < a k.1)) : ℝ) : ℂ) *
      (c k.1 * ((symbolWeight (fun _ : Fin d ↦ a k.1) : ℝ) : ℂ) * t k)

private lemma continuous_finset_sum_complex {ι α R : Type*} [TopologicalSpace α]
    [AddCommMonoid R] [TopologicalSpace R] [ContinuousAdd R] (s : Finset ι)
    {f : ι → α → R} (hf : ∀ i ∈ s, Continuous (f i)) :
    Continuous fun x ↦ ∑ i ∈ s, f i x := by
  classical
  induction s using Finset.induction with
  | empty => simp [continuous_const]
  | @insert i s hi ih =>
    have heq : (fun x ↦ ∑ j ∈ insert i s, f j x) = fun x ↦ f i x + ∑ j ∈ s, f j x :=
      funext fun x ↦ Finset.sum_insert hi
    rw [heq]
    exact (hf i (Finset.mem_insert_self i s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma continuous_truncScalarPoly {d : ℕ} (n : ℕ) (c : ℤ → ℂ) (a : ℤ → ℝ) :
    Continuous (truncScalarPoly (d := d) n c a) :=
  continuous_finset_sum_complex _ fun k _ ↦ continuous_const.mul (continuous_apply k)

private lemma continuous_truncConjScalarPoly {d : ℕ} (n : ℕ) (c : ℤ → ℂ) (a : ℤ → ℝ) :
    Continuous (truncConjScalarPoly (d := d) n c a) :=
  continuous_finset_sum_complex _ fun k _ ↦
    continuous_const.mul (continuous_const.mul (continuous_apply k))

private lemma truncConjScalarPoly_image_torusSet {d : ℕ} (n : ℕ) (c : ℤ → ℂ) (a : ℤ → ℝ) :
    truncConjScalarPoly (d := d) n c a '' torusSet n =
      truncScalarPoly (d := d) n c a '' torusSet n := by
  let flipT : (Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) → (Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) :=
    fun t k ↦ ((octSign (decide (0 < a k.1)) : ℝ) : ℂ) * t k
  have hflip_mem : ∀ {t}, t ∈ torusSet n → flipT t ∈ torusSet n := fun {t} ht k ↦ by
    dsimp only [flipT]
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_octSign, one_mul]
    exact ht k
  have hflip_inv : ∀ t, flipT (flipT t) = t := fun t ↦ by
    ext k
    dsimp only [flipT]
    rw [← mul_assoc, ← Complex.ofReal_mul, octSign_mul_self, Complex.ofReal_one, one_mul]
  have heq : ∀ t, truncConjScalarPoly (d := d) n c a t =
      truncScalarPoly (d := d) n c a (flipT t) := fun t ↦ by
    dsimp only [truncConjScalarPoly, truncScalarPoly, flipT]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  ext z
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ⟨flipT t, hflip_mem ht, (heq t).symm⟩
  · rintro ⟨t, ht, rfl⟩
    refine ⟨flipT t, hflip_mem ht, ?_⟩
    rw [heq, hflip_inv]

private lemma norm_cexp_sub_le' (x y : ℝ) :
    ‖Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I)‖ ≤ |x - y| := by
  have hsub : Complex.exp ((x : ℂ) * Complex.I) - Complex.exp ((y : ℂ) * Complex.I) =
      Complex.exp ((y : ℂ) * Complex.I) * (Complex.exp (((x - y : ℝ) : ℂ) * Complex.I) - 1) := by
    rw [mul_sub, mul_one, ← Complex.exp_add]
    congr 2; push_cast; ring
  rw [hsub, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul]
  let u : ℝ := x - y
  have hcos : ‖Complex.exp ((u : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * Real.sin (u / 2)) ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp only [Complex.sub_re, Complex.exp_ofReal_mul_I_re, Complex.one_re,
      Complex.sub_im, Complex.exp_ofReal_mul_I_im, Complex.one_im, sub_zero]
    have h1 : Real.cos u - 1 = -2 * Real.sin (u / 2) ^ 2 := by
      have hc := Real.cos_two_mul (u / 2)
      have hs := Real.sin_sq_add_cos_sq (u / 2)
      have h2 : 2 * (u / 2) = u := by ring
      rw [h2] at hc
      linarith
    have h2 : Real.sin u = 2 * Real.sin (u / 2) * Real.cos (u / 2) := by
      have hs := Real.sin_two_mul (u / 2)
      have h2' : 2 * (u / 2) = u := by ring
      rwa [h2'] at hs
    rw [h1, h2]
    have hs := Real.sin_sq_add_cos_sq (u / 2)
    calc (-2 * Real.sin (u / 2) ^ 2) * (-2 * Real.sin (u / 2) ^ 2) +
          (2 * Real.sin (u / 2) * Real.cos (u / 2)) * (2 * Real.sin (u / 2) * Real.cos (u / 2))
        = 4 * Real.sin (u / 2) ^ 2 * (Real.sin (u / 2) ^ 2 + Real.cos (u / 2) ^ 2) := by ring
      _ = (2 * Real.sin (u / 2)) ^ 2 := by rw [hs]; ring
  have hsin : |2 * Real.sin (u / 2)| ≤ |u| := by
    rw [abs_mul, abs_of_pos (by norm_num)]
    calc 2 * |Real.sin (u / 2)|
        ≤ 2 * |u / 2| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := u / 2)) (by norm_num)
      _ = |u| := by
          rw [← abs_of_pos (by norm_num : (0 : ℝ) < 2), ← abs_mul]
          congr 1; ring
  exact (sq_le_sq₀ (norm_nonneg _) (abs_nonneg u)).mp
    (hcos ▸ (sq_abs (2 * Real.sin (u / 2))).symm.trans_le (pow_le_pow_left₀ (abs_nonneg _) hsin 2))

private lemma torusSet_subset_closure_range_exp {d : ℕ} [NeZero d] (a : ℤ → ℝ)
    (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k|)) (n : ℕ) :
    torusSet n ⊆ closure (Set.range fun s : EuclideanSpace ℝ (Fin d) ↦
      fun k : Finset.Icc (-(n : ℤ)) (n : ℤ) ↦
        Complex.exp (-(⟪s, logAbsVec (fun _ : Fin d ↦ a k.1)⟫_ℝ : ℂ) * Complex.I)) := by
  intro t ht
  rw [Metric.mem_closure_range_iff]
  intro δ hδ
  have hlinQ : LinearIndependent ℚ (fun k : ℤ ↦ Real.log |a k|) :=
    linearIndependent_rat_of_int hlin
  have hlin_sub : LinearIndependent ℚ
      (fun k : Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ Real.log |a k.1|) :=
    hlinQ.comp Subtype.val Subtype.val_injective
  let e : ℝ ≃ₗ[ℚ] ℝ :=
    { toFun := fun x ↦ (2 * Real.pi)⁻¹ * x
      invFun := fun x ↦ (2 * Real.pi) * x
      left_inv := fun x ↦ by field_simp [Real.two_pi_pos.ne']
      right_inv := fun x ↦ by field_simp [Real.two_pi_pos.ne']
      map_add' := fun x y ↦ by ring
      map_smul' := fun q x ↦ by
        change (2 * Real.pi)⁻¹ * ((q : ℝ) * x) = (q : ℝ) * ((2 * Real.pi)⁻¹ * x)
        ring }
  have hlin_scaled : LinearIndependent ℚ
      (fun k : Finset.Icc (-(n : ℤ)) (n : ℤ) ↦ (2 * Real.pi)⁻¹ * Real.log |a k.1|) :=
    (LinearMap.linearIndependent_iff e.toLinearMap (LinearEquiv.ker e)).mpr hlin_sub
  have hex_theta : ∀ k : Finset.Icc (-(n : ℤ)) (n : ℤ),
      ∃ θ : ℝ, Complex.exp ((θ : ℂ) * Complex.I) = t k := fun k ↦
    (Complex.norm_eq_one_iff (t k)).mp (ht k)
  choose θ hθ using hex_theta
  let ε : ℝ := δ / (2 * Real.pi + 1)
  have hε : 0 < ε := by positivity
  obtain ⟨r, p, -, hr⟩ := UnitAddTorus.exists_pos_abs_mul_sub_sub_lt hlin_scaled
    (fun k ↦ -((2 * Real.pi)⁻¹ * θ k)) hε
  let ν : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let s : EuclideanSpace ℝ (Fin d) := (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single ν r)
  refine ⟨s, ?_⟩
  rw [dist_pi_lt_iff hδ]
  intro k
  rw [Complex.dist_eq]
  have hinner : ⟪s, logAbsVec (fun _ : Fin d ↦ a k.1)⟫_ℝ = r * Real.log |a k.1| := by
    rw [EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, s, logAbsVec_apply]
    rw [Finset.sum_eq_single ν]
    · simp [mul_comm]
    · intro j _ hj
      simp [hj]
    · intro hnot
      exact absurd (Finset.mem_univ ν) hnot
  have hdiff_lt : |-(r * Real.log |a k.1|) + (p k : ℝ) * (2 * Real.pi) - θ k| < δ := by
    have hmul := hr k
    have heq : -(r * Real.log |a k.1|) + (p k : ℝ) * (2 * Real.pi) - θ k =
        -(2 * Real.pi) * (r * ((2 * Real.pi)⁻¹ * Real.log |a k.1|) - (p k : ℝ) -
          -((2 * Real.pi)⁻¹ * θ k)) := by
      field_simp [Real.two_pi_pos.ne']
      ring
    rw [heq, abs_mul, abs_neg, abs_of_pos Real.two_pi_pos]
    calc (2 * Real.pi) *
          |r * ((2 * Real.pi)⁻¹ * Real.log |a k.1|) - (p k : ℝ) -
            -((2 * Real.pi)⁻¹ * θ k)|
        < (2 * Real.pi) * ε := mul_lt_mul_of_pos_left hmul Real.two_pi_pos
      _ = (2 * Real.pi / (2 * Real.pi + 1)) * δ := by dsimp only [ε]; ring
      _ < 1 * δ := by
          gcongr
          rw [div_lt_one (by positivity)]
          linarith
      _ = δ := one_mul δ
  have hadd : ((-(r * Real.log |a k.1|) + (p k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) * Complex.I =
      (-(r * Real.log |a k.1|) : ℂ) * Complex.I + (p k : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast; ring
  have h_exp : Complex.exp (-(⟪s, logAbsVec (fun _ : Fin d ↦ a k.1)⟫_ℝ : ℂ) * Complex.I) =
      Complex.exp (((-(r * Real.log |a k.1|) + (p k : ℝ) * (2 * Real.pi) : ℝ) : ℂ) *
        Complex.I) := by
    rw [hadd, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one, hinner]
    congr 1
    push_cast; ring
  rw [h_exp, ← hθ k, norm_sub_rev]
  exact (norm_cexp_sub_le' _ (θ k)).trans_lt hdiff_lt

private lemma discreteHausdorffTruncOp_eq_truncCoeff' {d : ℕ} (n : ℕ) (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ) (hc : HasFiniteHausdorffNorm 2 c A)
    (hA : ∀ k : ℤ, (A k).det ≠ 0) :
    discreteHausdorffTruncOp 2 n c A hc hA =
      discreteHausdorffOp 2 (truncCoeff n c) A (hc.trunc n) hA := by
  ext1 f
  rw [discreteHausdorffTruncOp_eq_sum, discreteHausdorffOp_apply_eq_tsum,
    tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
  · simp only [sum_apply, smul_apply]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have habs : |k| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp hk)
    have htc : truncCoeff n c k = c k := truncCoeff_eq_self habs
    rw [htc]
  · intro k hk
    have nhk : ¬ |k| ≤ (n : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
    have htc : truncCoeff n c k = 0 := truncCoeff_eq_zero nhk
    simp [htc]
where
  truncCoeff_eq_self {n : ℕ} {c : ℤ → ℂ} {k : ℤ} (hk : |k| ≤ (n : ℤ)) :
      truncCoeff n c k = c k :=
    ite_eq_left_iff.mpr fun h ↦ absurd hk h
  truncCoeff_eq_zero {n : ℕ} {c : ℤ → ℂ} {k : ℤ} (hk : ¬ |k| ≤ (n : ℤ)) :
      truncCoeff n c k = 0 :=
    ite_eq_right_iff.mpr fun h ↦ absurd h hk

private lemma isConnected_annulus_of_rotInvariant {S : Set ℂ} (hconn : IsConnected S)
    (hcpt : IsCompact S) (hrot : IsRotationallyInvariant S) :
    S = {ζ : ℂ | sInf (norm '' S) ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ sSup (norm '' S)} := by
  let r : ℝ := sInf (norm '' S)
  let R : ℝ := sSup (norm '' S)
  have hne : (norm '' S).Nonempty := hconn.nonempty.image norm
  have hcpt_n : IsCompact (norm '' S) := hcpt.image continuous_norm
  have hbdd_below : BddBelow (norm '' S) := ⟨0, by rintro _ ⟨z, _, rfl⟩; exact norm_nonneg _⟩
  have hbdd_above : BddAbove (norm '' S) := hcpt_n.bddAbove
  have hr_mem : r ∈ norm '' S := hcpt_n.isClosed.csInf_mem hne hbdd_below
  have hR_mem : R ∈ norm '' S := hcpt_n.isClosed.csSup_mem hne hbdd_above
  have hconn_n : IsPreconnected (norm '' S) :=
    hconn.isPreconnected.image norm continuous_norm.continuousOn
  have hIcc : Set.Icc r R ⊆ norm '' S := hconn_n.Icc_subset hr_mem hR_mem
  ext ζ
  simp only [Set.mem_ofPred_eq]
  constructor
  · intro hζ
    exact ⟨csInf_le hbdd_below ⟨ζ, hζ, rfl⟩, le_csSup hbdd_above ⟨ζ, hζ, rfl⟩⟩
  · rintro ⟨hge, hle⟩
    obtain ⟨w, hwS, hw_norm⟩ := hIcc ⟨hge, hle⟩
    by_cases hζ0 : ‖ζ‖ = 0
    · have hw0 : w = 0 := norm_eq_zero.mp (hw_norm.trans hζ0)
      have hζ_zero : ζ = 0 := norm_eq_zero.mp hζ0
      simpa [hζ_zero, hw0] using hwS
    · have hw_ne : w ≠ 0 := fun h0 ↦ hζ0 (by rw [← hw_norm, h0, norm_zero])
      let η : ℂ := ζ * w⁻¹
      have hη_norm : ‖η‖ = 1 := by rw [norm_mul, norm_inv, hw_norm, mul_inv_cancel₀ hζ0]
      rw [show ζ = η * w by dsimp only [η]; rw [mul_assoc, inv_mul_cancel₀ hw_ne, mul_one]]
      exact (hrot.mem_iff hη_norm w).mpr hwS

/-- **Theorem 2(ii)** (`\label{th:2}`): for $d \ge 1$ and a scalar-dilation discrete Hausdorff
operator $\mathcal{H}_{c, a}$ with $N_2(c, a) < \infty$ and $\mathbb{Z}$-linearly independent
logarithms $(\log |a(k)|)_{k \in \mathbb{Z}}$:
1. $\sigma(\mathcal{H}_{c, a})$ is connected;
2. $\sigma(\mathcal{H}_{c, a}) = \{r \le |\zeta| \le \|\mathcal{H}_{c, a}\|\}$ (an annulus, or a
   disc when $r = 0$);
3. $\sigma_{ew}(\mathcal{H}_{c, a}) = \sigma(\mathcal{H}_{c, a})$;
4. (compact-perturbation repair) $\sigma_{ew}(\mathcal{H}_{c, a} + K) =
   \sigma(\mathcal{H}_{c, a})$ for every compact operator `K`. -/
theorem theorem_2_ii {d : ℕ} [NeZero d] (c : ℤ → ℂ) (a : ℤ → ℝ)
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (ha : ∀ k : ℤ, a k ≠ 0)
    (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k|)) :
    let H := discreteHausdorffOp 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)) hc
      (det_smul_one_ne_zero ha)
    let r : ℝ := sInf (norm '' spectrum ℂ H)
    IsConnected (spectrum ℂ H) ∧
      spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ ‖H‖} ∧
      (r = 0 → spectrum ℂ H = {ζ : ℂ | ‖ζ‖ ≤ ‖H‖}) ∧
      weylSpectrum ℂ H = spectrum ℂ H ∧
      ∀ K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        IsCompactOperator K → weylSpectrum ℂ (H + K) = spectrum ℂ H := by
  intro H r
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    nontrivial_lp_eucl d
  let A : ℤ → Matrix (Fin d) (Fin d) ℝ := fun k ↦ a k • 1
  let hA : ∀ k : ℤ, (A k).det ≠ 0 := det_smul_one_ne_zero ha
  let a' : ℤ → Fin d → ℝ := fun k _ ↦ a k
  have hdiag : ∀ k : ℤ, (1 : Matrix (Fin d) (Fin d) ℝ)ᵀ * A k * 1 = Matrix.diagonal (a' k) :=
    fun k ↦ by
      ext i j
      by_cases hij : i = j <;> simp [A, a', hij]
  have hcomm := (isSymm_and_commute_of_orthogonal_diag (Submonoid.one_mem _) hdiag).2
  let Hn : ℕ → Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
      Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    fun n ↦ discreteHausdorffTruncOp 2 n c A hc hA
  have hH_norm : IsStarNormal H := isStarNormal_discreteHausdorffOp c A hc hA hcomm
  have hHn_norm : ∀ n : ℕ, IsStarNormal (Hn n) := fun n ↦ by
    dsimp only [Hn]
    rw [discreteHausdorffTruncOp_eq_truncCoeff']
    exact isStarNormal_discreteHausdorffOp (truncCoeff n c) A (hc.trunc n) hA hcomm
  have hHn_comm : ∀ n : ℕ, Commute H (Hn n) := fun n ↦ by
    dsimp only [H, Hn]
    rw [discreteHausdorffTruncOp_eq_truncCoeff']
    exact commute_discreteHausdorffOp_of_commute 2 hc (hc.trunc n) hA hcomm
  have hHn_spec : ∀ n : ℕ, spectrum ℂ (Hn n) = truncScalarPoly (d := d) n c a '' torusSet n := by
    intro n
    dsimp only [Hn]
    rw [discreteHausdorffTruncOp_eq_truncCoeff']
    have h2i := (theorem_2_i (truncCoeff n c) a (hc.trunc n) ha).1
    let Λ : EuclideanSpace ℝ (Fin d) → (Finset.Icc (-(n : ℤ)) (n : ℤ) → ℂ) :=
      fun s k ↦ Complex.exp (-(⟪s, logAbsVec (fun _ : Fin d ↦ a k.1)⟫_ℝ : ℂ) * Complex.I)
    have hφ_eq : scalarSymbol (truncCoeff n c) a' = truncScalarPoly (d := d) n c a ∘ Λ := by
      ext s
      rw [scalarSymbol_def, tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
      · dsimp only [Function.comp_apply, truncScalarPoly, Λ]
        rw [← Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) (n : ℤ))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have habs : |k.1| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp k.2)
        have htc : truncCoeff n c k.1 = c k.1 := ite_eq_left_iff.mpr fun h ↦ absurd habs h
        simp [scalarSymbolTerm_def, htc, a']
      · intro k hk
        have nhk : ¬ |k| ≤ (n : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
        have htc : truncCoeff n c k = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h nhk
        simp [scalarSymbolTerm_def, htc]
    have hφs_eq : conjScalarSymbol (truncCoeff n c) a =
        truncConjScalarPoly (d := d) n c a ∘ Λ := by
      ext s
      rw [conjScalarSymbol_def, tsum_eq_sum (s := Finset.Icc (-(n : ℤ)) (n : ℤ))]
      · dsimp only [Function.comp_apply, truncConjScalarPoly, Λ]
        rw [← Finset.sum_coe_sort (Finset.Icc (-(n : ℤ)) (n : ℤ))]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        have habs : |k.1| ≤ (n : ℤ) := abs_le.mpr (Finset.mem_Icc.mp k.2)
        have htc : truncCoeff n c k.1 = c k.1 := ite_eq_left_iff.mpr fun h ↦ absurd habs h
        simp [scalarSymbolTerm_def, htc]
      · intro k hk
        have nhk : ¬ |k| ≤ (n : ℤ) := fun h ↦ hk (Finset.mem_Icc.mpr (abs_le.mp h))
        have htc : truncCoeff n c k = 0 := ite_eq_right_iff.mpr fun h ↦ absurd h nhk
        simp [scalarSymbolTerm_def, htc]
    have hrange_sub : Set.range Λ ⊆ torusSet n := by
      rintro _ ⟨s, rfl⟩ k
      simp [Λ, ← Complex.ofReal_neg]
    have hcl_Λ : closure (Set.range Λ) = torusSet n :=
      Set.Subset.antisymm (closure_minimal hrange_sub (isCompact_torusSet n).isClosed)
        (torusSet_subset_closure_range_exp a hlin n)
    have hcl_φ : closure (Set.range (scalarSymbol (truncCoeff n c) a')) =
        truncScalarPoly (d := d) n c a '' torusSet n := by
      rw [hφ_eq, Set.range_comp]
      refine Set.Subset.antisymm ?_ ?_
      · exact closure_minimal (Set.image_mono (hcl_Λ ▸ subset_closure))
          ((isCompact_torusSet n).image (continuous_truncScalarPoly n c a)).isClosed
      · rw [← hcl_Λ]
        exact (continuous_truncScalarPoly n c a).continuousOn.image_closure
    have hcl_φs : closure (Set.range (conjScalarSymbol (d := d) (truncCoeff n c) a)) =
        truncConjScalarPoly (d := d) n c a '' torusSet n := by
      rw [hφs_eq, Set.range_comp]
      refine Set.Subset.antisymm ?_ ?_
      · exact closure_minimal (Set.image_mono (hcl_Λ ▸ subset_closure))
          ((isCompact_torusSet n).image (continuous_truncConjScalarPoly n c a)).isClosed
      · rw [← hcl_Λ]
        exact (continuous_truncConjScalarPoly n c a).continuousOn.image_closure
    rw [h2i, closure_union, hcl_φ, hcl_φs, truncConjScalarPoly_image_torusSet, Set.union_self]
  have hHn_conn : ∀ n : ℕ, IsConnected (spectrum ℂ (Hn n)) := fun n ↦ by
    rw [hHn_spec n]
    exact (isConnected_torusSet n).image _ (continuous_truncScalarPoly n c a).continuousOn
  have hHn_bdd : ∀ n : ℕ, Bornology.IsBounded (spectrum ℂ (Hn n)) := fun n ↦ by
    rw [hHn_spec n]
    exact ((isCompact_torusSet n).image (continuous_truncScalarPoly n c a)).isBounded
  have htend : Tendsto (fun n : ℕ ↦ Metric.hausdorffDist (spectrum ℂ (Hn n)) (spectrum ℂ H))
      atTop (𝓝 0) := by
    refine squeeze_zero (fun _ ↦ Metric.hausdorffDist_nonneg) (fun n ↦ ?_)
      (tendsto_norm_discreteHausdorffOp_sub_truncOp 2 c A hc hA)
    rw [Metric.hausdorffDist_comm]
    exact hausdorffDist_spectrum_le_norm_sub_of_isStarNormal_commute hH_norm (hHn_norm n)
      (hHn_comm n)
  have hconn_H : IsConnected (spectrum ℂ H) :=
    Metric.isConnected_of_tendsto_hausdorffDist hHn_bdd hHn_conn (spectrum.isCompact H)
      (spectrum.nonempty H) htend
  let ν : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  have hlin' : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a' k ν|) := hlin
  have hrot_H : IsRotationallyInvariant (spectrum ℂ H) :=
    theorem_1_i c A hc hA 1 a' (Submonoid.one_mem _) hdiag ν hlin'
  have hsr : ‖H‖ = sSup (norm '' spectrum ℂ H) :=
    norm_discreteHausdorffOp_eq_sSup_norm_spectrum c A hc hA hcomm
  have hann : spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ ‖H‖} := by
    rw [hsr]
    exact isConnected_annulus_of_rotInvariant hconn_H (spectrum.isCompact H) hrot_H
  have hdisc : r = 0 → spectrum ℂ H = {ζ : ℂ | ‖ζ‖ ≤ ‖H‖} := fun hr0 ↦ by
    rw [hann, hr0]
    ext ζ
    simp [norm_nonneg]
  have h0_not_pi : (0 : ℂ) ∉ isolatedFiniteEigenvalues ℂ H := by
    by_cases hH0 : H = 0
    · intro h0
      rw [mem_isolatedFiniteEigenvalues_iff, hH0, zero_sub] at h0
      have hker : (-((0 : ℂ) • (1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))))).ker = ⊤ := by
        simp
      have : FiniteDimensional ℂ
          (⊤ : Submodule ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) := by
        rw [← hker]
        exact h0.2.2.2
      have hfd : FiniteDimensional ℂ (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
        (Submodule.topEquiv (R := ℂ)).finiteDimensional
      exact not_finiteDimensional_lp_eucl d hfd
    · intro h0
      have hH_pos : 0 < ‖H‖ := norm_pos_iff.mpr hH0
      by_cases hr0 : 0 < r
      · have h0_spec := (mem_isolatedFiniteEigenvalues_iff.mp h0).1
        rw [hann] at h0_spec
        simp only [Set.mem_ofPred_eq, norm_zero] at h0_spec
        linarith
      · have hr_zero : r = 0 := le_antisymm (not_lt.mp hr0) (Real.sInf_nonneg fun _ ⟨_, _, hz⟩ ↦
          hz ▸ norm_nonneg _)
        rw [mem_isolatedFiniteEigenvalues_iff] at h0
        apply h0.2.1
        rw [accPt_iff_nhds]
        intro U hU
        obtain ⟨ε, hε, hUε⟩ := Metric.mem_nhds_iff.mp hU
        let t : ℝ := min (ε / 2) ‖H‖
        have ht_pos : 0 < t := lt_min (half_pos hε) hH_pos
        have ht_mem : (t : ℂ) ∈ spectrum ℂ H := by
          rw [hann, Set.mem_ofPred_eq, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, hr_zero]
          exact ⟨ht_pos.le, min_le_right _ _⟩
        have ht_dist : dist (t : ℂ) 0 < ε := by
          rw [Complex.dist_eq, sub_zero, Complex.norm_real, Real.norm_of_nonneg ht_pos.le]
          exact (min_le_left _ _).trans_lt (half_lt_self hε)
        exact ⟨(t : ℂ), ⟨hUε ht_dist, ht_mem⟩, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩
  have hpi_empty : isolatedFiniteEigenvalues ℂ H = ∅ := by
    by_cases hH0 : H = 0
    · refine Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦ ?_
      have hspec0 : spectrum ℂ H = {0} := by
        rw [hH0]
        ext w
        rw [spectrum.mem_iff, sub_zero, Set.mem_singleton_iff]
        by_cases hw : w = 0
        · simp [hw]
        · simp only [hw, iff_false, not_not]
          exact (isUnit_iff_ne_zero.mpr hw).map (algebraMap ℂ _)
      have hz0 : z = 0 :=
        Set.mem_singleton_iff.mp (hspec0 ▸ (mem_isolatedFiniteEigenvalues_iff.mp hz).1)
      exact h0_not_pi (hz0 ▸ hz)
    · have hpi_sub := isolatedFiniteEigenvalues_subset_zero_of_isRotationallyInvariant H hrot_H
      exact Set.eq_empty_iff_forall_notMem.mpr fun z hz ↦
        h0_not_pi ((Set.mem_singleton_iff.mp (hpi_sub hz)) ▸ hz)
  have hweyl : weylSpectrum ℂ H = spectrum ℂ H := by
    rw [weylSpectrum_eq_spectrum_diff_isolatedFiniteEigenvalues_of_isStarNormal hH_norm,
      hpi_empty, Set.sdiff_empty]
  refine ⟨hconn_H, hann, hdisc, hweyl, fun K hK ↦ ?_⟩
  rw [weylSpectrum_add_of_isCompactOperator H hK, hweyl]

/-- Rank-1 compact counterexample showing literal `σ(H_{c,a} + K) = σ(H_{c,a})` fails in
Theorem 2(ii). -/
theorem theorem_2_ii_compact_perturbation_counterexample {d : ℕ} (c : ℤ → ℂ) (a : ℤ → ℝ)
    (hc : HasFiniteHausdorffNorm 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (ha : ∀ k : ℤ, a k ≠ 0) :
    let H := discreteHausdorffOp 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)) hc
      (det_smul_one_ne_zero ha)
    ∃ K : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
      IsCompactOperator K ∧ spectrum ℂ (H + K) ≠ spectrum ℂ H := by
  have : Nontrivial (Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) :=
    nontrivial_lp_eucl d
  obtain ⟨K, hK_cpt, _, hne⟩ := exists_rankOne_compact_spectrum_ne
    (discreteHausdorffOp 2 c (fun k ↦ a k • (1 : Matrix (Fin d) (Fin d) ℝ)) hc
      (det_smul_one_ne_zero ha))
  exact ⟨K, hK_cpt, hne⟩

/-- **Counterexample to literal set phrasing in Theorem 2(ii)**: on `L^2(ℝ)` (`d = 1`) with
`a(k) = 2` for `k ≤ 0`, `a(k) = -2` for `k ≥ 1`, and `c(0) = c(1) = √2` (zero elsewhere), the set
`{log |a(k)| | k ∈ ℤ} = {log 2}` is `ℤ`-linearly independent, yet
`σ(H_{c,a}) = {0} ∪ {|z| = 2}`, which is disconnected and neither an annulus nor a disc. -/
theorem theorem_2_ii_literal_set_counterexample :
    let c : ℤ → ℂ := fun k ↦ if k = 0 ∨ k = 1 then ((Real.sqrt 2 : ℝ) : ℂ) else 0
    let a : ℤ → ℝ := fun k ↦ if k ≤ 0 then 2 else -2
    let hc : HasFiniteHausdorffNorm 2 c (fun k ↦ a k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
      rw [hasFiniteHausdorffNorm_iff]
      refine summable_of_ne_finset_zero (s := ({0, 1} : Finset ℤ)) fun k hk ↦ ?_
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [c, hk.1, hk.2]
    let ha : ∀ k : ℤ, a k ≠ 0 := fun k ↦ by by_cases hk : k ≤ 0 <;> simp [a, hk]
    let H := discreteHausdorffOp 2 c (fun k ↦ a k • (1 : Matrix (Fin 1) (Fin 1) ℝ)) hc
      (det_smul_one_ne_zero ha)
    (Set.range (fun k : ℤ ↦ Real.log |a k|) = {Real.log 2}) ∧
      LinearIndependent ℤ (fun x : ({Real.log 2} : Set ℝ) ↦ (x : ℝ)) ∧
      spectrum ℂ H = ({0} : Set ℂ) ∪ Metric.sphere (0 : ℂ) 2 ∧
      ¬ IsConnected (spectrum ℂ H) ∧
      ¬ ∃ r R : ℝ, spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
  intro c a hc ha H
  have hlog_eq : ∀ k : ℤ, Real.log |a k| = Real.log 2 := fun k ↦ by
    by_cases hk : k ≤ 0 <;> simp [a, hk]
  have hrange_log : Set.range (fun k : ℤ ↦ Real.log |a k|) = {Real.log 2} := by
    ext x
    simp [hlog_eq]
  have hlin_set : LinearIndependent ℤ (fun x : ({Real.log 2} : Set ℝ) ↦ (x : ℝ)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg x
    have hlog2_ne : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
    let x₀ : ({Real.log 2} : Set ℝ) := ⟨Real.log 2, Set.mem_singleton _⟩
    have hx_eq : x = x₀ := Subtype.ext (Set.mem_singleton_iff.mp x.2)
    rw [hx_eq]
    have hsum : (g x₀ : ℝ) * Real.log 2 = 0 := by
      have huniq : Finset.univ = ({x₀} : Finset ({Real.log 2} : Set ℝ)) := by
        ext y
        simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Set.mem_singleton_iff.mp y.2)
      simpa [huniq, zsmul_eq_mul, x₀] using hg
    have hg0 : (g x₀ : ℝ) = 0 := (mul_eq_zero.mp hsum).resolve_right hlog2_ne
    exact_mod_cast hg0
  have h2i := (theorem_2_i c a hc ha).1
  have hphi : ∀ s : EuclideanSpace ℝ (Fin 1),
      scalarSymbol c (fun k _ ↦ a k) s =
        2 * Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) := fun s ↦ by
    rw [scalarSymbol_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      have ht : ∀ k ∈ ({0, 1} : Finset ℤ),
          scalarSymbolTerm c (fun k _ ↦ a k) s k =
            Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) := fun k hk ↦ by
        have hck : c k = ((Real.sqrt 2 : ℝ) : ℂ) := by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          simp [c, hk]
        have hwt : symbolWeight (fun _ : Fin 1 ↦ a k) = (Real.sqrt 2)⁻¹ := by
          by_cases hk0 : k ≤ 0 <;> simp [symbolWeight_def, a, hk0]
        have hinner : ⟪s, logAbsVec (fun _ : Fin 1 ↦ a k)⟫_ℝ = s 0 * Real.log 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, logAbsVec_apply, hlog_eq k]
          ring
        rw [scalarSymbolTerm_def, hck, hwt, hinner, ← Complex.ofReal_mul,
          mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne', Complex.ofReal_one, one_mul]
      rw [ht 0 (by simp), ht 1 (by simp), two_mul]
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [scalarSymbolTerm_def, c, hk.1, hk.2]
  have hphis : ∀ s : EuclideanSpace ℝ (Fin 1), conjScalarSymbol c a s = 0 := fun s ↦ by
    rw [conjScalarSymbol_def, tsum_eq_sum (s := ({0, 1} : Finset ℤ))]
    · rw [Finset.sum_pair (by norm_num)]
      have h0 : scalarSymbolTerm c (fun k _ ↦ a k) s 0 =
          Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) := by
        have hwt : symbolWeight (fun _ : Fin 1 ↦ a 0) = (Real.sqrt 2)⁻¹ := by
          simp [symbolWeight_def, a]
        have hinner : ⟪s, logAbsVec (fun _ : Fin 1 ↦ a 0)⟫_ℝ = s 0 * Real.log 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, logAbsVec_apply, hlog_eq 0]
          ring
        rw [scalarSymbolTerm_def, show c 0 = ((Real.sqrt 2 : ℝ) : ℂ) by simp [c], hwt, hinner,
          ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
          Complex.ofReal_one, one_mul]
      have h1 : scalarSymbolTerm c (fun k _ ↦ a k) s 1 =
          Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) := by
        have hwt : symbolWeight (fun _ : Fin 1 ↦ a 1) = (Real.sqrt 2)⁻¹ := by
          simp [symbolWeight_def, a]
        have hinner : ⟪s, logAbsVec (fun _ : Fin 1 ↦ a 1)⟫_ℝ = s 0 * Real.log 2 := by
          rw [EuclideanSpace.inner_eq_star_dotProduct]
          simp [dotProduct, logAbsVec_apply, hlog_eq 1]
          ring
        rw [scalarSymbolTerm_def, show c 1 = ((Real.sqrt 2 : ℝ) : ℂ) by simp [c], hwt, hinner,
          ← Complex.ofReal_mul, mul_inv_cancel₀ (Real.sqrt_pos.mpr (by norm_num)).ne',
          Complex.ofReal_one, one_mul]
      have hs0 : decide (0 < a 0) = true := by simp [a]
      have hs1 : decide (0 < a 1) = false := by simp [a]
      rw [hs0, hs1, octSign_true, octSign_false, h0, h1]
      simp
    · intro k hk
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
      simp [scalarSymbolTerm_def, c, hk.1, hk.2]
  have hrange_phi : Set.range (scalarSymbol c (fun k (_ : Fin 1) ↦ a k)) =
      Metric.sphere (0 : ℂ) 2 := by
    ext z
    rw [Set.mem_range, Metric.mem_sphere, dist_zero_right]
    constructor
    · rintro ⟨s, rfl⟩
      rw [hphi s, norm_mul, Complex.norm_ofNat, ← Complex.ofReal_neg,
        Complex.norm_exp_ofReal_mul_I, mul_one]
    · intro hz
      have hunit : ‖(2 : ℂ)⁻¹ * z‖ = 1 := by
        rw [norm_mul, norm_inv, Complex.norm_ofNat, hz]
        norm_num
      obtain ⟨θ, hθ⟩ := (Complex.norm_eq_one_iff _).mp hunit
      have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
      let s : EuclideanSpace ℝ (Fin 1) :=
        (EuclideanSpace.equiv (Fin 1) ℝ).symm fun _ ↦ -(θ / Real.log 2)
      refine ⟨s, ?_⟩
      rw [hphi s]
      have hs0 : -(s 0 * Real.log 2) = θ := by
        change -(-(θ / Real.log 2) * Real.log 2) = θ
        field_simp [hlog2]
      have hexp : Complex.exp (-((s 0 * Real.log 2 : ℝ) : ℂ) * Complex.I) =
          Complex.exp ((θ : ℂ) * Complex.I) := by
        rw [← Complex.ofReal_neg, hs0]
      rw [hexp, hθ]
      ring
  have hrange_phis : Set.range (conjScalarSymbol (d := 1) c a) = ({0} : Set ℂ) := by
    ext z
    simp [hphis, eq_comm]
  have hspec : spectrum ℂ H = ({0} : Set ℂ) ∪ Metric.sphere (0 : ℂ) 2 := by
    change spectrum ℂ (discreteHausdorffOp 2 c (fun k ↦ a k • 1) hc (det_smul_one_ne_zero ha)) = _
    have hcl : closure (({0} : Set ℂ) ∪ Metric.sphere (0 : ℂ) 2) =
        ({0} : Set ℂ) ∪ Metric.sphere (0 : ℂ) 2 :=
      (isClosed_singleton.union Metric.isClosed_sphere).closure_eq
    rw [h2i, hrange_phi, hrange_phis, Set.union_comm (Metric.sphere (0 : ℂ) 2), hcl]
  have hnot_conn : ¬ IsConnected (spectrum ℂ H) := by
    intro hc_conn
    obtain ⟨z, _, hz1, hz2⟩ := hc_conn.isPreconnected {w : ℂ | ‖w‖ < 1} {w : ℂ | 1 < ‖w‖}
      (isOpen_lt continuous_norm continuous_const) (isOpen_lt continuous_const continuous_norm)
      (fun w hw ↦ by
        rw [hspec] at hw
        rcases hw with rfl | hw
        · left; simp
        · right
          rw [Metric.mem_sphere, dist_zero_right] at hw
          simp only [Set.mem_ofPred_eq]
          linarith)
      ⟨0, hspec ▸ Or.inl rfl, by simp⟩
      ⟨2, hspec ▸ Or.inr (by simp), by simp⟩
    simp only [Set.mem_ofPred_eq] at hz1 hz2
    linarith
  have hnot_ann : ¬ ∃ r R : ℝ, spectrum ℂ H = {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
    rintro ⟨r, R, hEq⟩
    have h0_mem : (0 : ℂ) ∈ {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := hEq ▸ hspec ▸ Or.inl rfl
    have h2_mem : (2 : ℂ) ∈ {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} :=
      hEq ▸ hspec ▸ Or.inr (by simp)
    simp only [Set.mem_ofPred_eq, norm_zero, Complex.norm_ofNat] at h0_mem h2_mem
    have h1_mem : (1 : ℂ) ∈ {ζ : ℂ | r ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ R} := by
      simp only [Set.mem_ofPred_eq, norm_one]
      exact ⟨h0_mem.1.trans (by norm_num), h2_mem.2.trans' (by norm_num)⟩
    rw [← hEq, hspec] at h1_mem
    rcases h1_mem with h10 | h12
    · norm_num at h10
    · rw [Metric.mem_sphere, dist_zero_right, norm_one] at h12
      norm_num at h12
  exact ⟨hrange_log, hlin_set, hspec, hnot_conn, hnot_ann⟩

/-- **Remark 3**: under the hypotheses of Theorem 2(ii), Corollary 4 (`\ref{Pos}`), or Corollary 5
(`\ref{Neg}`), the spectrum $\sigma(\mathcal{H}_{c, A})$ is connected. In the positive-definite
case, connectedness holds without arithmetic independence or nonvanishing of $\mathcal{H}_{c, A}$.
-/
theorem remark_3_connectedness {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hPos : ∀ k : ℤ, (A k).PosDef) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k)) :
    IsConnected (spectrum ℂ (discreteHausdorffOp 2 c A hc hA)) := by
  have hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
  have hspec_cl := (spectrum_discreteHausdorffOp_of_posDef c A hc hA hPos Q a hQ hdiag).1
  rw [hspec_cl]
  exact ⟨⟨scalarSymbol c a 0, subset_closure ⟨0, rfl⟩⟩,
    (isPreconnected_range (continuous_scalarSymbol hc')).closure⟩

/-- Negative-definite branch of **Remark 3**. -/
theorem remark_3_connectedness_negDef {d : ℕ} [NeZero d] (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hNeg : ∀ k : ℤ, (-A k).PosDef) (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (ν : Fin d) (hlin : LinearIndependent ℤ (fun k : ℤ ↦ Real.log |a k ν|)) :
    IsConnected (spectrum ℂ (discreteHausdorffOp 2 c A hc hA)) := by
  have hc_neg := (hasFiniteHausdorffNorm_neg_matrices_iff 2 c A).mpr hc
  have hA_neg : ∀ k : ℤ, (-A k).det ≠ 0 := fun k ↦ by simp [Matrix.det_neg, hA k]
  have hdiag_neg : ∀ k : ℤ, Qᵀ * (-A k) * Q = Matrix.diagonal (-a k) := fun k ↦ by
    rw [Matrix.mul_neg, Matrix.neg_mul, hdiag k, Matrix.diagonal_neg]
    rfl
  have hspec_neg_eq :=
    (spectrum_discreteHausdorffOp_of_negDef c A hc hA hNeg Q a hQ hdiag).1
  have hspec_pos_eq :=
    (spectrum_discreteHausdorffOp_of_posDef c (fun k ↦ -A k) hc_neg hA_neg hNeg Q (-a) hQ
      hdiag_neg).1
  have hscalar_neg : scalarSymbol c (-a) = scalarSymbol c a := funext fun s ↦ by
    rw [scalarSymbol_def, scalarSymbol_def]
    refine tsum_congr fun k ↦ ?_
    have hwt : symbolWeight ((-a) k) = symbolWeight (a k) := by simp [symbolWeight_def, abs_neg]
    have hlog : logAbsVec ((-a) k) = logAbsVec (a k) := by
      ext i; simp [logAbsVec_apply, abs_neg]
    rw [scalarSymbolTerm_def, scalarSymbolTerm_def, hwt, hlog]
  have hcl_conn : IsConnected (closure (Set.range (scalarSymbol c a))) := by
    rw [← hscalar_neg, ← hspec_pos_eq]
    exact remark_3_connectedness c (fun k ↦ -A k) hc_neg hA_neg hNeg Q (-a) hQ hdiag_neg
  have hrot_pos := theorem_1_i c (fun k ↦ -A k) hc_neg hA_neg Q (-a) hQ hdiag_neg
    ν (by simpa [abs_neg] using hlin)
  have hcl_sub : closure (Set.range (scalarSymbol c a)) =
      spectrum ℂ (discreteHausdorffOp 2 c A hc hA) := by
    rw [hspec_neg_eq]
    have hneg_sub : -closure (Set.range (scalarSymbol c a)) ⊆
        closure (Set.range (scalarSymbol c a)) := by
      intro z hz
      rw [Set.mem_neg] at hz
      have hz_pos : -z ∈ spectrum ℂ (discreteHausdorffOp 2 c (fun k ↦ -A k) hc_neg hA_neg) := by
        rwa [hspec_pos_eq, hscalar_neg]
      have hz_rot : (-1 : ℂ) * (-z) ∈
          spectrum ℂ (discreteHausdorffOp 2 c (fun k ↦ -A k) hc_neg hA_neg) :=
        (hrot_pos.mem_iff (by norm_num : ‖(-1 : ℂ)‖ = 1) (-z)).mpr hz_pos
      have hz' : z ∈ spectrum ℂ (discreteHausdorffOp 2 c (fun k ↦ -A k) hc_neg hA_neg) := by
        simpa using hz_rot
      rwa [hspec_pos_eq, hscalar_neg] at hz'
    exact (Set.union_eq_right.mpr hneg_sub).symm
  rw [← hcl_sub]
  exact hcl_conn

end ScalarConnectednessAndWeyl

section DefinitePointSpectrum

private lemma norm_eq_zero_of_isStarNormal_of_spectrum_subset_zero {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {T : E →L[ℂ] E} (hT : IsStarNormal T) (hspec : spectrum ℂ T ⊆ ({0} : Set ℂ)) :
    T = 0 := by
  have hNormaloid : T.IsNormaloid :=
    (hT.isQuasinormal.isHyponormal.isParanormal.isKParanormal le_rfl).isNormaloid
  have hsr : (spectralRadius ℂ T).toReal = ‖T‖ :=
    (isNormaloid_iff_spectralRadius_toReal_eq_norm T).mp hNormaloid
  have hsr0 : spectralRadius ℂ T = 0 := by
    rw [spectralRadius_eq_of_unital]
    refine le_antisymm ?_ bot_le
    refine iSup₂_le fun z hz ↦ ?_
    have hz0 : z = 0 := Set.mem_singleton_iff.mp (hspec hz)
    simp [hz0]
  rw [hsr0, ENNReal.toReal_zero] at hsr
  exact norm_eq_zero.mp hsr.symm

/-- **Corollary 6** (`\label{Pos:p}`): if the commuting matrices $A(k)$ are positive definite,
$N_2(c, A) < \infty$, and the scalar symbol $\varphi$ is real analytic on $\mathbb{R}^d$, then
$\lambda \in \sigma_p(\mathcal{H}_{c, A})$ if and only if $\mathcal{H}_{c, A} = \lambda I$. -/
theorem corollary_6_posDef_pointSpectrum {d : ℕ} (c : ℤ → ℂ) (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hPos : ∀ k : ℤ, (A k).PosDef)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (hφ : AnalyticOnNhd ℝ (scalarSymbol c a) Set.univ) (lam : ℂ) :
    lam ∈ pointSpectrum ℂ (discreteHausdorffOp 2 c A hc hA) ↔
      discreteHausdorffOp 2 c A hc hA =
        lam • (1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
          Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let H := discreteHausdorffOp 2 c A hc hA
  constructor
  · intro hlam
    let hc' := hasFiniteHausdorffNorm_diagonal_of_orthogonal hQ hdiag hc
    have ha_pos : ∀ (k : ℤ) (r : Fin d), 0 < a k r := fun k r ↦
      posDef_eigenvalues_pos_of_orthogonal_diag hQ (hdiag k) (hPos k) r
    have hΦ_eq : matrixSymbol c a =
        ((ContinuousLinearMap.lsmul ℂ ℂ).flip
          (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] _)).restrictScalars ℝ ∘
          scalarSymbol c a := by
      ext s
      rw [Function.comp_apply, matrixSymbol_posDef hc' ha_pos s]
      rfl
    have hΦ : AnalyticOnNhd ℝ (matrixSymbol c a) Set.univ := by
      rw [hΦ_eq]
      exact (((ContinuousLinearMap.lsmul ℂ ℂ).flip
        (1 : EuclideanSpace ℂ (Octant d) →L[ℂ] _)).restrictScalars ℝ).comp_analyticOnNhd hφ
    have hall := (theorem_1_ii c A hc hA Q a hQ hdiag hΦ lam).mp hlam
    have hconst : ∀ s : EuclideanSpace ℝ (Fin d), scalarSymbol c a s = lam := fun s ↦ by
      have hs := (mem_pointSpectrum_matrixSymbol_iff_det_eq_zero c a lam s).mp (hall s)
      have hmat : matrixSymbolMatrix c a s = scalarSymbol c a s • 1 := by
        apply matrix_eq_of_toEuclideanLin_eq'
        rw [← matrixSymbol_def, matrixSymbol_posDef hc' ha_pos s]
        ext v σ
        simp
      rw [hmat, ← sub_smul, Matrix.det_smul, Matrix.det_one, mul_one] at hs
      exact (sub_eq_zero.mp (by_contra fun h ↦ pow_ne_zero _ h hs)).symm
    have hspec_H : spectrum ℂ H = {lam} := by
      have hspec_cl := (spectrum_discreteHausdorffOp_of_posDef c A hc hA hPos Q a hQ hdiag).1
      have hrng : Set.range (scalarSymbol c a) = {lam} := by
        ext z
        simp [hconst, eq_comm]
      rw [hspec_cl, hrng, isClosed_singleton.closure_eq]
    have hcomm := (isSymm_and_commute_of_orthogonal_diag hQ hdiag).2
    have hNorm : IsStarNormal (H - lam • (1 : Lp ℂ 2 _ →L[ℂ] _)) :=
      (isStarNormal_sub_smul_iff H lam).mpr (isStarNormal_discreteHausdorffOp c A hc hA hcomm)
    have hspec_sub : spectrum ℂ (H - lam • (1 : Lp ℂ 2 _ →L[ℂ] _)) ⊆ ({0} : Set ℂ) := by
      intro μ hμ
      rw [Set.mem_singleton_iff]
      have hmem : μ + lam ∈ spectrum ℂ H := by
        rw [spectrum.mem_iff, Algebra.algebraMap_eq_smul_one] at hμ ⊢
        have hid : (μ + lam) • (1 : Lp ℂ 2 _ →L[ℂ] _) - H =
            μ • (1 : Lp ℂ 2 _ →L[ℂ] _) - (H - lam • (1 : Lp ℂ 2 _ →L[ℂ] _)) := by
          rw [add_smul]
          abel
        rwa [hid]
      rw [hspec_H, Set.mem_singleton_iff] at hmem
      exact add_eq_right.mp hmem
    exact sub_eq_zero.mp (norm_eq_zero_of_isStarNormal_of_spectrum_subset_zero hNorm hspec_sub)
  · intro hEq
    rw [mem_pointSpectrum_iff]
    change (H - lam • (1 : Lp ℂ 2 _ →L[ℂ] _)).ker ≠ ⊥
    have hsub : H - lam • (1 : Lp ℂ 2 _ →L[ℂ] _) = 0 := sub_eq_zero.mpr hEq
    have := nontrivial_lp_eucl d
    simp [hsub]

private lemma exists_nonzero_even_and_odd_lp (d : ℕ) [NeZero d] :
    (∃ f_e : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        f_e ≠ 0 ∧ parityOp f_e = f_e) ∧
      (∃ f_o : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        f_o ≠ 0 ∧ parityOp f_o = -f_o) := by
  let B₀ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball 0 1
  have hB₀_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) B₀ :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hB₀_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) B₀ ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (x := (0 : EuclideanSpace ℝ (Fin d))) (r := 1)).ne
  let f_e : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hB₀_top (1 : ℂ)
  have hf_e_pos : 0 < ‖f_e‖ := by
    rw [norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top]
    simpa [B₀, Measure.real] using Real.rpow_pos_of_pos
      (ENNReal.toReal_pos hB₀_pos.ne' hB₀_top) ((1 : ℝ) / 2)
  have hf_e_par : parityOp f_e = f_e := by
    refine Lp.ext ?_
    have h1 := coeFn_parityOp f_e
    have h2 : (f_e : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        B₀.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    have h2_neg : (fun x ↦ (f_e : EuclideanSpace ℝ (Fin d) → ℂ) (-x)) =ᵐ[volume]
        fun x ↦ B₀.indicator (fun _ ↦ (1 : ℂ)) (-x) :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp h2
    filter_upwards [h1, h2, h2_neg] with x hx1 hx2 hx3
    rw [hx1, hx3, hx2]
    by_cases hx : x ∈ B₀
    · have hnx : -x ∈ B₀ := by simpa [B₀, Metric.mem_ball, dist_zero_right] using hx
      rw [Set.indicator_of_mem hnx, Set.indicator_of_mem hx]
    · have hnx : -x ∉ B₀ := fun h ↦ hx (by simpa [B₀, Metric.mem_ball, dist_zero_right] using h)
      rw [Set.indicator_of_notMem hnx, Set.indicator_of_notMem hx]
  let i₀ : Fin d := ⟨0, Nat.pos_of_ne_zero (NeZero.ne d)⟩
  let center : EuclideanSpace ℝ (Fin d) :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm (Pi.single i₀ 1)
  let B₁ : Set (EuclideanSpace ℝ (Fin d)) := Metric.ball center (1 / 2 : ℝ)
  have hB₁_pos : 0 < (volume : Measure (EuclideanSpace ℝ (Fin d))) B₁ :=
    Metric.measure_ball_pos volume center (by norm_num)
  have hB₁_top : (volume : Measure (EuclideanSpace ℝ (Fin d))) B₁ ≠ ⊤ :=
    (MeasureTheory.measure_ball_lt_top (x := center) (r := (1 / 2 : ℝ))).ne
  let g : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) :=
    indicatorConstLp 2 Metric.isOpen_ball.measurableSet hB₁_top (1 : ℂ)
  let f_o : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) := oddPart g
  have hf_o_ne : f_o ≠ 0 := by
    intro hf0
    have hge : g = parityOp g := by
      have hhalf : ((2 : ℂ)⁻¹ : ℂ) • (g - parityOp g) = 0 := hf0
      exact sub_eq_zero.mp ((smul_eq_zero.mp hhalf).resolve_left (by norm_num))
    have hg1 : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        B₁.indicator (fun _ ↦ (1 : ℂ)) := indicatorConstLp_coeFn
    have hpar : (parityOp g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
        fun x ↦ (g : EuclideanSpace ℝ (Fin d) → ℂ) (-x) := coeFn_parityOp g
    have hg_neg : (fun x ↦ (g : EuclideanSpace ℝ (Fin d) → ℂ) (-x)) =ᵐ[volume]
        fun x ↦ B₁.indicator (fun _ ↦ (1 : ℂ)) (-x) :=
      (Measure.measurePreserving_neg volume).quasiMeasurePreserving.ae_eq_comp hg1
    have hdiff : ∀ᵐ x ∂(volume : Measure (EuclideanSpace ℝ (Fin d))),
        B₁.indicator (fun _ ↦ (1 : ℂ)) x = B₁.indicator (fun _ ↦ (1 : ℂ)) (-x) := by
      have hcoe : (g : EuclideanSpace ℝ (Fin d) → ℂ) =ᵐ[volume]
          (parityOp g : EuclideanSpace ℝ (Fin d) → ℂ) := by rw [← hge]
      filter_upwards [hg1, hcoe, hpar, hg_neg] with x hx1 hx2 hx3 hx4
      exact hx1.symm.trans (hx2.trans (hx3.trans hx4))
    have hres : ∀ᵐ x ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict B₁),
        x ∈ B₁ ∧ B₁.indicator (fun _ ↦ (1 : ℂ)) x = B₁.indicator (fun _ ↦ (1 : ℂ)) (-x) :=
      (ae_restrict_mem Metric.isOpen_ball.measurableSet).and (ae_restrict_of_ae hdiff)
    have hneBot : (ae ((volume : Measure (EuclideanSpace ℝ (Fin d))).restrict B₁)).NeBot :=
      ae_neBot.mpr (by simpa using hB₁_pos.ne')
    obtain ⟨x, hxB, hxeq⟩ := hres.exists
    have hnx : -x ∉ B₁ := by
      intro hmem
      have hdist_lt : dist center (-center) < 1 := calc
        dist center (-center) ≤ dist center x + dist x (-center) := dist_triangle _ _ _
        _ < 1 / 2 + 1 / 2 := by
            have h1 : dist center x < 1 / 2 := by simpa [B₁, dist_comm] using hxB
            have h2 : dist x (-center) < 1 / 2 := by
              rw [dist_eq_norm, sub_neg_eq_add]
              have hm : ‖-x - center‖ < 1 / 2 := by simpa [B₁, dist_eq_norm] using hmem
              rwa [show -x - center = -(x + center) by abel, norm_neg] at hm
            exact add_lt_add h1 h2
        _ = 1 := by norm_num
      have hcoord : 2 ≤ ‖center - (-center)‖ := by
        have h1 : ‖(center - (-center)) i₀‖ ≤ ‖center - (-center)‖ := PiLp.norm_apply_le _ i₀
        have h2 : ‖(center - (-center)) i₀‖ = 2 := by
          simp [center]
          norm_num
        linarith
      rw [dist_eq_norm] at hdist_lt
      linarith
    rw [Set.indicator_of_mem hxB, Set.indicator_of_notMem hnx] at hxeq
    exact one_ne_zero hxeq
  exact ⟨⟨f_e, fun h ↦ by simp [h] at hf_e_pos, hf_e_par⟩, ⟨f_o, hf_o_ne, parityOp_oddPart g⟩⟩

/-- **Corollary 7** (`\label{Neg:p}`): for `d ≥ 1`, if the commuting matrices $A(k)$ are negative
definite, $N_2(c, A) < \infty$, and the scalar symbol $\varphi$ is real analytic on
$\mathbb{R}^d$, then $\lambda \in \sigma_p(\mathcal{H}_{c, A})$ if and only if
$\mathcal{H}_{c, A} = \lambda J$ or $\mathcal{H}_{c, A} = -\lambda J$, where $J f(x) = f(-x)$. -/
theorem corollary_7_negDef_pointSpectrum {d : ℕ} [NeZero d] (c : ℤ → ℂ)
    (A : ℤ → Matrix (Fin d) (Fin d) ℝ)
    (hc : HasFiniteHausdorffNorm 2 c A) (hA : ∀ k : ℤ, (A k).det ≠ 0)
    (hNeg : ∀ k : ℤ, (-A k).PosDef)
    (Q : Matrix (Fin d) (Fin d) ℝ) (a : ℤ → Fin d → ℝ)
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin d) ℝ)
    (hdiag : ∀ k : ℤ, Qᵀ * A k * Q = Matrix.diagonal (a k))
    (hφ : AnalyticOnNhd ℝ (scalarSymbol c a) Set.univ) (lam : ℂ) :
    lam ∈ pointSpectrum ℂ (discreteHausdorffOp 2 c A hc hA) ↔
      discreteHausdorffOp 2 c A hc hA =
          lam • (parityOp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) ∨
        discreteHausdorffOp 2 c A hc hA =
          (-lam) • (parityOp : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
            Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d)))) := by
  let H := discreteHausdorffOp 2 c A hc hA
  let hc_neg := (hasFiniteHausdorffNorm_neg_matrices_iff 2 c A).mpr hc
  let hA_neg : ∀ k : ℤ, (-A k).det ≠ 0 := fun k ↦ by simp [Matrix.det_neg, hA k]
  let H_neg := discreteHausdorffOp 2 c (fun k ↦ -A k) hc_neg hA_neg
  have hdiag_neg : ∀ k : ℤ, Qᵀ * (-A k) * Q = Matrix.diagonal (-a k) := fun k ↦ by
    rw [Matrix.mul_neg, Matrix.neg_mul, hdiag k, Matrix.diagonal_neg]
    rfl
  have hscalar_neg : scalarSymbol c (-a) = scalarSymbol c a := funext fun s ↦ by
    rw [scalarSymbol_def, scalarSymbol_def]
    refine tsum_congr fun k ↦ ?_
    have hwt : symbolWeight ((-a) k) = symbolWeight (a k) := by simp [symbolWeight_def, abs_neg]
    have hlog : logAbsVec ((-a) k) = logAbsVec (a k) := by
      ext i; simp [logAbsVec_apply, abs_neg]
    rw [scalarSymbolTerm_def, scalarSymbolTerm_def, hwt, hlog]
  have hφ_neg : AnalyticOnNhd ℝ (scalarSymbol c (-a)) Set.univ := by
    rwa [hscalar_neg]
  constructor
  · intro hlam
    rw [mem_pointSpectrum_iff] at hlam
    have hex : ∃ f : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))),
        f ≠ 0 ∧ H f = lam • f := by
      by_contra hall
      push Not at hall
      apply hlam
      rw [Submodule.eq_bot_iff]
      intro f hf
      by_contra hf0
      have hker : H f - lam • f = 0 := by
        simpa [sub_apply, smul_apply] using LinearMap.mem_ker.mp hf
      exact hall f hf0 (sub_eq_zero.mp hker)
    obtain ⟨f, hf_ne, hf_eig⟩ := hex
    let fe := evenPart f
    let fo := oddPart f
    have hfe_par : parityOp fe = fe := parityOp_evenPart f
    have hfo_par : parityOp fo = -fo := parityOp_oddPart f
    have hH_fe : H fe = H_neg fe :=
      discreteHausdorffOp_of_parityOp_eq_self c A hc hA hfe_par
    have hH_fo : H fo = -H_neg fo :=
      discreteHausdorffOp_of_parityOp_eq_neg c A hc hA hfo_par
    have hsplit : H_neg fe - lam • fe = H_neg fo + lam • fo := by
      have hadd : fe + fo = f := evenPart_add_oddPart f
      have h1 : H (fe + fo) = lam • (fe + fo) := hadd.symm ▸ hf_eig
      rw [map_add, hH_fe, hH_fo, smul_add] at h1
      calc H_neg fe - lam • fe
          = (H_neg fe + -H_neg fo) - lam • fe + H_neg fo := by abel
        _ = (lam • fe + lam • fo) - lam • fe + H_neg fo := by rw [h1]
        _ = H_neg fo + lam • fo := by abel
    have hlhs_even : parityOp (H_neg fe - lam • fe) = H_neg fe - lam • fe := by
      have hcommJ : (parityOp (d := d)).comp H_neg = H_neg.comp (parityOp (d := d)) :=
        (commute_parityOp_discreteHausdorffOp c (fun k ↦ -A k) hc_neg hA_neg).eq
      have hJ : parityOp (H_neg fe) = H_neg fe := by
        rw [← ContinuousLinearMap.comp_apply, hcommJ, ContinuousLinearMap.comp_apply, hfe_par]
      rw [map_sub, map_smul, hJ, hfe_par]
    have hrhs_odd : parityOp (H_neg fo + lam • fo) = -(H_neg fo + lam • fo) := by
      have hcommJ : (parityOp (d := d)).comp H_neg = H_neg.comp (parityOp (d := d)) :=
        (commute_parityOp_discreteHausdorffOp c (fun k ↦ -A k) hc_neg hA_neg).eq
      have hJ : parityOp (H_neg fo) = -H_neg fo := by
        rw [← ContinuousLinearMap.comp_apply, hcommJ, ContinuousLinearMap.comp_apply, hfo_par,
          map_neg]
      rw [map_add, map_smul, hJ, hfo_par, smul_neg]
      abel
    have hzero : H_neg fe - lam • fe = 0 :=
      eq_zero_of_parityOp_eq_self_of_eq_neg hlhs_even (by rw [hsplit, hrhs_odd, ← hsplit])
    have hzero_r : H_neg fo + lam • fo = 0 := hsplit.symm.trans hzero
    by_cases hfe0 : fe ≠ 0
    · left
      have hlam_neg : lam ∈ pointSpectrum ℂ H_neg := by
        rw [mem_pointSpectrum_iff]
        intro hbot
        apply hfe0
        have hker : fe ∈ (H_neg - lam • (1 : Lp ℂ 2 _ →L[ℂ] _)).ker := by
          rw [LinearMap.mem_ker]
          simpa [sub_apply, smul_apply] using hzero
        exact (Submodule.mem_bot ℂ).mp (hbot ▸ hker)
      have hpos := (corollary_6_posDef_pointSpectrum c (fun k ↦ -A k) hc_neg hA_neg hNeg Q (-a)
        hQ hdiag_neg hφ_neg lam).mp hlam_neg
      rw [discreteHausdorffOp_eq_neg_matrices_comp_parityOp, hpos]
      change (lam • (1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) * parityOp = _
      rw [smul_mul_assoc, one_mul]
    · right
      have hfe_eq0 : fe = 0 := not_ne_iff.mp hfe0
      have hfo0 : fo ≠ 0 := fun h ↦ hf_ne (by
        rw [← evenPart_add_oddPart f]
        change fe + fo = 0
        rw [hfe_eq0, h, add_zero])
      have hlam_neg : -lam ∈ pointSpectrum ℂ H_neg := by
        rw [mem_pointSpectrum_iff]
        intro hbot
        apply hfo0
        have hker : fo ∈ (H_neg - (-lam) • (1 : Lp ℂ 2 _ →L[ℂ] _)).ker := by
          rw [LinearMap.mem_ker]
          simpa [sub_apply, neg_smul, sub_neg_eq_add] using hzero_r
        exact (Submodule.mem_bot ℂ).mp (hbot ▸ hker)
      have hpos := (corollary_6_posDef_pointSpectrum c (fun k ↦ -A k) hc_neg hA_neg hNeg Q (-a)
        hQ hdiag_neg hφ_neg (-lam)).mp hlam_neg
      rw [discreteHausdorffOp_eq_neg_matrices_comp_parityOp, hpos]
      change (-lam • (1 : Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))) →L[ℂ]
        Lp ℂ 2 (volume : Measure (EuclideanSpace ℝ (Fin d))))) * parityOp = _
      rw [smul_mul_assoc, one_mul]
  · obtain ⟨⟨fe, hfe_ne, hfe_par⟩, ⟨fo, hfo_ne, hfo_par⟩⟩ := exists_nonzero_even_and_odd_lp d
    rintro (hEq | hEq)
    · rw [mem_pointSpectrum_iff]
      intro hbot
      apply hfe_ne
      have hker : fe ∈ (H - lam • (1 : Lp ℂ 2 _ →L[ℂ] _)).ker := by
        rw [LinearMap.mem_ker]
        change H fe - lam • fe = 0
        dsimp only [H]
        rw [hEq, smul_apply, hfe_par, sub_self]
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ hker)
    · rw [mem_pointSpectrum_iff]
      intro hbot
      apply hfo_ne
      have hker : fo ∈ (H - lam • (1 : Lp ℂ 2 _ →L[ℂ] _)).ker := by
        rw [LinearMap.mem_ker]
        change H fo - lam • fo = 0
        dsimp only [H]
        rw [hEq, smul_apply, hfo_par, neg_smul, smul_neg, neg_neg, sub_self]
      exact (Submodule.mem_bot ℂ).mp (hbot ▸ hker)

end DefinitePointSpectrum

end Papers.arxiv_2307_03271
