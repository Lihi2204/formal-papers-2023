module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Benjamin Bode, Eder L. Sanchez Quiceno,
   "Inner and Partial non-degeneracy of mixed functions", arXiv:2306.02905,
   https://arxiv.org/abs/2306.02905, DOI: https://doi.org/10.2996/kmj48301. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2306.02905/README.md.
-/

public import PaperLib.AlgebraicGeometry.SingularityTheory.RealMilnorFibration
public import Papers.arxiv_2306_02905.NonDegeneracy

import PaperLib.Geometry.RealAlgebraic.AnalyticCurveSelection
import Mathlib.Tactic.Linarith

/-!
# Angular Milnor Set and Auxiliary Face Polynomials

This module establishes the canonical bridge between mixed polynomials on $\mathbb{C}^2$ and the
real spherical Milnor fibration theory in `MilnorFibration`, together with coordinate-swap symmetry
$(u, v) \leftrightarrow (v, u)$ and the intermediate face/critical-point lemmas of Section 5,
proved under standard Lean axioms.

## Main declarations

- `Papers.«arxiv-2306.02905».SatisfiesSMC`, `Papers.«arxiv-2306.02905».milnorSetArg`,
  `Papers.«arxiv-2306.02905».sigmaArg`, `Papers.«arxiv-2306.02905».singularSet_eq_realSingularSet`,
  `Papers.«arxiv-2306.02905».milnorSetArg_eq`,
  `Papers.«arxiv-2306.02905».satisfiesSMC_iff_eventually_disjoint_milnorSetArg`,
  `Papers.«arxiv-2306.02905».exists_analyticOnNhd_Icc_milnorSetArg`: strong Milnor condition,
  angular Milnor critical set $M_{\arg f}$, critical locus $\Sigma_{\arg f}$, exact identities with
  `MilnorFibration` carriers, the Araújo dos Santos--Tibăr criterion, and curve selection.
- `Papers.«arxiv-2306.02905».swapC2`, `Papers.«arxiv-2306.02905».swapUV`: coordinate-swap
  involutions $(u, v) \leftrightarrow (v, u)$.
- `Papers.«arxiv-2306.02905».isFaceSND_extremeVertexLeft_of_not_isVConvenient`,
  `Papers.«arxiv-2306.02905».isFaceSND_extremeVertexRight_of_not_isUConvenient`,
  `Papers.«arxiv-2306.02905».isSND_of_isSIND_of_not_convenient`: strong non-degeneracy of
  non-convenient extreme vertices for strongly inner non-degenerate mixed polynomials.
- `Papers.«arxiv-2306.02905».milnorW1`, `Papers.«arxiv-2306.02905».milnorW2`,
  `Papers.«arxiv-2306.02905».milnorW1_eq_untruncated`,
  `Papers.«arxiv-2306.02905».milnorW2_eq_untruncated`,
  `Papers.«arxiv-2306.02905».mem_singularSet_faceFunction_of_milnorW_eq_zero`,
  `Papers.«arxiv-2306.02905».mem_singularSet_firstWeight_of_milnorW_eq_zero`,
  `Papers.«arxiv-2306.02905».mem_singularSet_lastWeight_of_milnorW_eq_zero`: auxiliary face
  polynomials $(w_1, w_2)$, untruncated homogeneous-part formulas, and critical-point criteria.
- `Papers.«arxiv-2306.02905».milnorW1Tilde`, `Papers.«arxiv-2306.02905».milnorW2Tilde`,
  `Papers.«arxiv-2306.02905».mem_singularSet_faceFunction_of_milnorWTilde_eq_zero`,
  `Papers.«arxiv-2306.02905».mem_singularSet_firstWeight_of_milnorWTilde_eq_zero`,
  `Papers.«arxiv-2306.02905».mem_singularSet_lastWeight_of_milnorWTilde_eq_zero`: minimal-derivative
  auxiliary polynomials $(\widetilde{w_1}, \widetilde{w_2})$ and unconditional convenient
  critical-point criteria.

## Source correspondence

Corresponds to `NecessaryCond_withoutsemi.tex`
(`arXiv:2306.02905v1`), Section 5, `\label{section4}` (lines 1435–1616): `\label{arg}`,
`\label{milnorsetargf}`, `\label{lem:extremeSND}`, `\label{lem:w}`, `\label{lem:conv}`,
`\label{eq:wtilde}`, `\label{lem:ww}`, and `\label{lem:conv2}`.
-/

public section

open Filter Set
open scoped Topology ComplexConjugate ContDiff

namespace Papers.arxiv_2306_02905

/-! ### 1. Canonical bridge to `MilnorFibration`, `milnorSetArg`, `sigmaArg`, and curve selection -/

/-- Strong Milnor condition (`SMC`) at the origin for a mixed polynomial $f : \mathbb{C}^2 \to
\mathbb{C}$, defined directly via `MilnorFibration.SatisfiesStrongMilnorCondition (evalMixed f)`. -/
@[expose] def SatisfiesSMC (f : MixedPolynomial) : Prop :=
  MilnorFibration.SatisfiesStrongMilnorCondition (evalMixed f)

theorem satisfiesSMC_def (f : MixedPolynomial) :
    SatisfiesSMC f ↔ MilnorFibration.SatisfiesStrongMilnorCondition (evalMixed f) := Iff.rfl

/-- First coordinate mixed polynomial $\mathrm{i}(f \overline{f_u} - \bar{f} f_{\bar{u}})$ of
$W_f$. -/
@[expose] noncomputable def milnorArgPolyU (f : MixedPolynomial) : MixedPolynomial :=
  MvPolynomial.C Complex.I * (f * conjMixed (pderivU f) - conjMixed f * pderivUbar f)

/-- Second coordinate mixed polynomial $\mathrm{i}(f \overline{f_v} - \bar{f} f_{\bar{v}})$ of
$W_f$. -/
@[expose] noncomputable def milnorArgPolyV (f : MixedPolynomial) : MixedPolynomial :=
  MvPolynomial.C Complex.I * (f * conjMixed (pderivV f) - conjMixed f * pderivVbar f)

@[simp, grind =] theorem evalMixed_milnorArgPolyU (f : MixedPolynomial) (z : C2) :
    evalMixed (milnorArgPolyU f) z =
      Complex.I * (evalMixed f z * conj (evalMixed (pderivU f) z) -
        conj (evalMixed f z) * evalMixed (pderivUbar f) z) := by simp [milnorArgPolyU]

@[simp, grind =] theorem evalMixed_milnorArgPolyV (f : MixedPolynomial) (z : C2) :
    evalMixed (milnorArgPolyV f) z =
      Complex.I * (evalMixed f z * conj (evalMixed (pderivV f) z) -
        conj (evalMixed f z) * evalMixed (pderivVbar f) z) := by simp [milnorArgPolyV]

/-- Angular Milnor critical set $M_{\arg f} = \{z \in \mathbb{C}^2 \setminus V_f : \exists \lambda
\in \mathbb{R},\ \lambda z = \mathrm{i}(f \overline{df} - \bar{f} \bar{d}f)(z)\}$. -/
@[expose] def milnorSetArg (f : MixedPolynomial) : Set C2 :=
  {z : C2 | evalMixed f z ≠ 0 ∧ ∃ lam : ℝ,
    lam • z = mkC2
      (Complex.I * (evalMixed f z * conj (evalMixed (pderivU f) z) -
        conj (evalMixed f z) * evalMixed (pderivUbar f) z))
      (Complex.I * (evalMixed f z * conj (evalMixed (pderivV f) z) -
        conj (evalMixed f z) * evalMixed (pderivVbar f) z))}

@[simp, grind =] theorem mem_milnorSetArg_iff {f : MixedPolynomial} {z : C2} :
    z ∈ milnorSetArg f ↔
      evalMixed f z ≠ 0 ∧ ∃ lam : ℝ,
        lam • z = mkC2
          (Complex.I * (evalMixed f z * conj (evalMixed (pderivU f) z) -
            conj (evalMixed f z) * evalMixed (pderivUbar f) z))
          (Complex.I * (evalMixed f z * conj (evalMixed (pderivV f) z) -
            conj (evalMixed f z) * evalMixed (pderivVbar f) z)) := Iff.rfl

/-- Exact agreement of `MilnorFibration.wirtingerGradient (evalMixed f)` with `(pderivU, pderivV)`.
-/
theorem wirtingerGradient_evalMixed (f : MixedPolynomial) (z : C2) :
    MilnorFibration.wirtingerGradient (evalMixed f) z =
      mkC2 (evalMixed (pderivU f) z) (evalMixed (pderivV f) z) := by
  have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  apply ext_C2
  · rw [MilnorFibration.wirtingerGradient_apply, mkC2_zero, fderiv_evalMixed_apply,
      fderiv_evalMixed_apply]
    simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, map_one,
      mul_zero, map_zero, add_zero, Complex.conj_I]
    linear_combination -(2 : ℂ)⁻¹ * (evalMixed (pderivU f) z - evalMixed (pderivUbar f) z) * hI2
  · rw [MilnorFibration.wirtingerGradient_apply, mkC2_one, fderiv_evalMixed_apply,
      fderiv_evalMixed_apply]
    simp only [PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, map_zero,
      add_zero, zero_add, mul_one, map_one, Complex.conj_I]
    linear_combination -(2 : ℂ)⁻¹ * (evalMixed (pderivV f) z - evalMixed (pderivVbar f) z) * hI2

/-- Exact agreement of `MilnorFibration.antiComplexGradient (evalMixed f)` with
`(pderivUbar, pderivVbar)`. -/
theorem antiComplexGradient_evalMixed (f : MixedPolynomial) (z : C2) :
    MilnorFibration.antiComplexGradient (evalMixed f) z =
      mkC2 (evalMixed (pderivUbar f) z) (evalMixed (pderivVbar f) z) := by
  have hI2 : (Complex.I : ℂ) * Complex.I = -1 := Complex.I_mul_I
  apply ext_C2
  · rw [MilnorFibration.antiComplexGradient_apply, mkC2_zero, fderiv_evalMixed_apply,
      fderiv_evalMixed_apply]
    simp only [PiLp.single_apply, Fin.isValue, ↓reduceIte, one_ne_zero, mul_one, map_one,
      mul_zero, map_zero, add_zero, Complex.conj_I]
    linear_combination (2 : ℂ)⁻¹ * (evalMixed (pderivU f) z - evalMixed (pderivUbar f) z) * hI2
  · rw [MilnorFibration.antiComplexGradient_apply, mkC2_one, fderiv_evalMixed_apply,
      fderiv_evalMixed_apply]
    simp only [PiLp.single_apply, Fin.isValue, zero_ne_one, ↓reduceIte, mul_zero, map_zero,
      add_zero, zero_add, mul_one, map_one, Complex.conj_I]
    linear_combination (2 : ℂ)⁻¹ * (evalMixed (pderivV f) z - evalMixed (pderivVbar f) z) * hI2

/-- Explicit polynomial representation of `MilnorFibration.milnorArgVector (evalMixed f) z`. -/
theorem milnorArgVector_evalMixed (f : MixedPolynomial) (z : C2) :
    MilnorFibration.milnorArgVector (evalMixed f) z =
      mkC2 (evalMixed (milnorArgPolyU f) z) (evalMixed (milnorArgPolyV f) z) := by
  apply ext_C2 <;>
    simp [MilnorFibration.milnorArgVector_apply, wirtingerGradient_evalMixed,
      antiComplexGradient_evalMixed]

/-- Exact equality between `singularSet f` and `MilnorFibration.realSingularSet (evalMixed f)`. -/
theorem singularSet_eq_realSingularSet (f : MixedPolynomial) :
    singularSet f = MilnorFibration.realSingularSet (evalMixed f) := by
  ext z; rw [MilnorFibration.mem_realSingularSet_iff]
  exact mem_singularSet_iff_not_surjective_fderiv

/-- Exact equality between `milnorSetArg f` and `MilnorFibration.milnorSetArg (evalMixed f)`. -/
theorem milnorSetArg_eq (f : MixedPolynomial) :
    milnorSetArg f = MilnorFibration.milnorSetArg (evalMixed f) := by
  ext z
  rw [mem_milnorSetArg_iff, MilnorFibration.mem_milnorSetArg_iff, milnorArgVector_evalMixed,
    evalMixed_milnorArgPolyU, evalMixed_milnorArgPolyV]

/-- Critical locus $\Sigma_{\arg f} = \{z \in \mathbb{C}^2 \setminus V_f : W_f(z) = 0\}$. -/
@[expose] def sigmaArg (f : MixedPolynomial) : Set C2 :=
  {z : C2 | evalMixed f z ≠ 0 ∧ MilnorFibration.milnorArgVector (evalMixed f) z = 0}

@[simp, grind =] theorem mem_sigmaArg_iff {f : MixedPolynomial} {z : C2} :
    z ∈ sigmaArg f ↔ evalMixed f z ≠ 0 ∧ MilnorFibration.milnorArgVector (evalMixed f) z = 0 :=
  Iff.rfl

theorem sigmaArg_subset_milnorSetArg (f : MixedPolynomial) :
    sigmaArg f ⊆ milnorSetArg f := fun _ ⟨hfz, hW⟩ ↦ by
  rw [milnorSetArg_eq]; exact MilnorFibration.mem_milnorSetArg_of_milnorArgVector_eq_zero hfz hW

theorem sigmaArg_subset_singularSet_diff_zeroSet (f : MixedPolynomial) :
    sigmaArg f ⊆ singularSet f \ zeroSet f := fun _ ⟨hfz, hW⟩ ↦
  ⟨(singularSet_eq_realSingularSet f).symm ▸
    MilnorFibration.mem_realSingularSet_of_milnorArgVector_eq_zero hfz hW,
    mt mem_zeroSet_iff.mp hfz⟩

/-- Every mixed polynomial defines a semialgebraic map under `MilnorFibration.realCoordMap`. -/
theorem isSemialgebraicMap_realCoordMap_evalMixed (f : MixedPolynomial) :
    TauCeti.IsSemialgebraicMap (MilnorFibration.realCoordMap (evalMixed f)) := by
  let idx : Fin 4 → Fin 2 ⊕ Fin 2 := ![Sum.inl 0, Sum.inr 0, Sum.inl 1, Sum.inr 1]
  have heq : evalMixed f = fun z : C2 ↦
      MvPolynomial.eval (Sum.elim (fun j ↦ z j) (fun j ↦ conj (z j)))
        (MvPolynomial.rename idx f) := by
    funext z; rw [MvPolynomial.eval_rename, evalMixed_def]
    exact congrArg (fun a ↦ MvPolynomial.eval a f) (funext fun i ↦ by fin_cases i <;> simp [idx])
  rw [heq]
  exact MilnorFibration.isSemialgebraicMap_realCoordMap_mixed_mvPolynomial
    (n := 1) (MvPolynomial.rename idx f)

theorem isPuncturedWeaklyIsolatedSingularity_iff_real {f : MixedPolynomial} :
    IsPuncturedWeaklyIsolatedSingularity f ↔
      MilnorFibration.IsPuncturedWeaklyIsolatedRealSingularity (evalMixed f) := by
  rw [isPuncturedWeaklyIsolatedSingularity_def,
    MilnorFibration.isPuncturedWeaklyIsolatedRealSingularity_def,
    singularSet_eq_realSingularSet, zeroSet_def]
  rfl

/-- **Araújo dos Santos--Tibăr Strong Milnor Criterion** for mixed polynomials with a punctured
weakly isolated singularity at $0 \in \mathbb{C}^2$. -/
theorem satisfiesSMC_iff_eventually_disjoint_milnorSetArg {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hiso : IsPuncturedWeaklyIsolatedSingularity f) :
    SatisfiesSMC f ↔ ∃ U ∈ 𝓝 (0 : C2), U ∩ milnorSetArg f = ∅ := by
  rw [satisfiesSMC_def, milnorSetArg_eq]
  exact MilnorFibration.satisfiesStrongMilnorCondition_iff_disjoint_milnorSetArg
    (contDiff_evalMixed f) (isSemialgebraicMap_realCoordMap_evalMixed f) hf0
    (isPuncturedWeaklyIsolatedSingularity_iff_real.mp hiso)

theorem HasWeaklyIsolatedSingularity.satisfiesSMC_iff {f : MixedPolynomial}
    (hiso : HasWeaklyIsolatedSingularity f) :
    SatisfiesSMC f ↔ ∃ U ∈ 𝓝 (0 : C2), U ∩ milnorSetArg f = ∅ :=
  satisfiesSMC_iff_eventually_disjoint_milnorSetArg hiso.evalMixed_zero
    hiso.isPuncturedWeaklyIsolatedSingularity

private theorem exists_real_smul_eq_iff {ι : Type*} {a w : ι → ℝ} :
    (∃ lam : ℝ, lam • a = w) ↔ (a = 0 → w = 0) ∧ ∀ i j : ι, a i * w j = a j * w i := by
  refine ⟨fun ⟨lam, h⟩ ↦ ⟨fun ha ↦ by simp [← h, ha], fun i j ↦ ?_⟩, fun ⟨h0, hmin⟩ ↦ ?_⟩
  · subst h; simp only [Pi.smul_apply, smul_eq_mul]; ring
  · by_cases ha : a = 0
    · exact ⟨0, by simp [ha, h0 ha]⟩
    · obtain ⟨i₀, hi₀⟩ : ∃ i₀, a i₀ ≠ 0 := by by_contra! hall; exact ha (funext hall)
      refine ⟨w i₀ / a i₀, funext fun j ↦ ?_⟩
      simp only [Pi.smul_apply, smul_eq_mul]; have hm := hmin i₀ j; field_simp [hi₀]; linarith

/-- The angular Milnor critical set `milnorSetArg f` is semialgebraic in real coordinates. -/
theorem isSemialgebraic_milnorSetArg (f : MixedPolynomial) :
    TauCeti.IsSemialgebraic (c2RealCoordEquiv '' milnorSetArg f) := by
  let wPoly : Fin 2 ⊕ Fin 2 → MvPolynomial (Fin 2 ⊕ Fin 2) ℝ
    | Sum.inl 0 => realPartMvPoly (milnorArgPolyU f)
    | Sum.inr 0 => imagPartMvPoly (milnorArgPolyU f)
    | Sum.inl 1 => realPartMvPoly (milnorArgPolyV f)
    | Sum.inr 1 => imagPartMvPoly (milnorArgPolyV f)
  have hw_eval (z : C2) (k : Fin 2 ⊕ Fin 2) :
      MvPolynomial.eval (c2RealCoordEquiv z) (wPoly k) =
        c2RealCoordEquiv (MilnorFibration.milnorArgVector (evalMixed f) z) k := by
    rw [milnorArgVector_evalMixed]
    rcases k with j | j <;> fin_cases j <;>
      simp [wPoly, c2RealCoordEquiv_apply, evalMixed_milnorArgPolyU, evalMixed_milnorArgPolyV]
  let S_nz : Set (Fin 2 ⊕ Fin 2 → ℝ) := (c2RealCoordEquiv '' zeroSet f)ᶜ
  let S_zero : Set (Fin 2 ⊕ Fin 2 → ℝ) :=
    ({0} : Set (Fin 2 ⊕ Fin 2 → ℝ))ᶜ ∪
      ⋂ k : Fin 2 ⊕ Fin 2, {a | MvPolynomial.eval a (wPoly k) = 0}
  let S_minors : Set (Fin 2 ⊕ Fin 2 → ℝ) :=
    ⋂ p : (Fin 2 ⊕ Fin 2) × (Fin 2 ⊕ Fin 2),
      {a | MvPolynomial.eval a (MvPolynomial.X p.1 * wPoly p.2) =
        MvPolynomial.eval a (MvPolynomial.X p.2 * wPoly p.1)}
  have himg : c2RealCoordEquiv '' milnorSetArg f = S_nz ∩ (S_zero ∩ S_minors) := by
    ext a; rw [milnorSetArg_eq]; simp only [Set.mem_image, MilnorFibration.mem_milnorSetArg_iff]
    constructor
    · rintro ⟨z, ⟨hfz, lam, hlam⟩, rfl⟩
      have hsmul : lam • c2RealCoordEquiv z =
          c2RealCoordEquiv (MilnorFibration.milnorArgVector (evalMixed f) z) := by
        rw [← c2RealCoordEquiv.map_smul, hlam]
      obtain ⟨h0, hmin⟩ := exists_real_smul_eq_iff.mp ⟨lam, hsmul⟩
      refine ⟨fun ⟨z', hz', heq⟩ ↦ hfz (mem_zeroSet_iff.mp (c2RealCoordEquiv.injective heq ▸ hz')),
        ?_, Set.mem_iInter.mpr fun p ↦ ?_⟩
      · by_cases hz0 : c2RealCoordEquiv z = 0
        · refine Or.inr (Set.mem_iInter.mpr fun k ↦ ?_)
          simp only [Set.mem_ofPred_eq, hw_eval, h0 hz0]; rfl
        · exact Or.inl hz0
      · simp only [Set.mem_ofPred_eq, map_mul, MvPolynomial.eval_X, hw_eval]; exact hmin p.1 p.2
    · rintro ⟨hnz, hzero, hmin⟩
      set z := c2RealCoordEquiv.symm a
      have haz : c2RealCoordEquiv z = a := c2RealCoordEquiv.apply_symm_apply a
      refine ⟨z, ⟨fun hfz ↦ hnz ⟨z, mem_zeroSet_iff.mpr hfz, haz⟩, ?_⟩, haz⟩
      obtain ⟨lam, hlam⟩ := exists_real_smul_eq_iff (a := c2RealCoordEquiv z)
          (w := c2RealCoordEquiv (MilnorFibration.milnorArgVector (evalMixed f) z)) |>.mpr
        ⟨fun ha0 ↦ funext fun k ↦ hzero.elim (fun hne ↦ absurd (haz.symm.trans ha0) hne)
          (fun hall ↦ by simpa [← haz, hw_eval] using Set.mem_iInter.mp hall k),
        fun i j ↦ by simpa [← haz, hw_eval] using Set.mem_iInter.mp hmin (i, j)⟩
      exact ⟨lam, c2RealCoordEquiv.injective (by rw [c2RealCoordEquiv.map_smul, hlam])⟩
  rw [himg]
  exact (TauCeti.isSemialgebraic_compl_iff.mpr (isSemialgebraic_zeroSet f)).inter <|
    ((TauCeti.isSemialgebraic_singleton 0).compl.union
      (TauCeti.IsSemialgebraic.iInter fun k ↦ TauCeti.isSemialgebraic_eval_eq_zero (wPoly k))).inter
      (TauCeti.IsSemialgebraic.iInter fun p ↦
        TauCeti.isSemialgebraic_eval_eq (MvPolynomial.X p.1 * wPoly p.2)
          (MvPolynomial.X p.2 * wPoly p.1))

/-- **Real-analytic curve selection for $M_{\arg f}$**: if $f(0) = 0$ and $0 \in \overline{M_{\arg
f}}$, there exists a real-analytic curve $z : \mathbb{R} \to \mathbb{C}^2$ on a neighborhood of
$[0, 1]$ with $z(0) = 0$ and $z(\tau) \in M_{\arg f}$ for all $\tau \in (0, 1]$. -/
theorem exists_analyticOnNhd_Icc_milnorSetArg {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hcl : (0 : C2) ∈ closure (milnorSetArg f)) :
    ∃ z : ℝ → C2,
      AnalyticOnNhd ℝ z (Set.Icc 0 1) ∧
      (∀ j : Fin 2, AnalyticOnNhd ℝ (fun τ ↦ z τ j) (Set.Icc 0 1)) ∧
      z 0 = 0 ∧
      ∀ τ ∈ Set.Ioc 0 1, z τ ∈ milnorSetArg f := by
  have hfun : (fun z : C2 ↦ TauCeti.complexToRealPi (Fin 2) z.ofLp) = c2RealCoordEquiv :=
    funext fun z ↦ funext fun k ↦ by rw [c2RealCoordEquiv_apply, TauCeti.complexToRealPi_apply]
  have hsa : TauCeti.IsSemialgebraic
      ((fun z : C2 ↦ TauCeti.complexToRealPi (Fin 2) z.ofLp) '' milnorSetArg f) := by
    rw [hfun]; exact isSemialgebraic_milnorSetArg f
  exact RealAlgebraic.exists_analyticOnNhd_Icc_curve_selection_complexEuclidean hsa
    ⟨hcl, fun h ↦ h.1 hf0⟩

/-! ### 2. Coordinate-swap symmetry $(u, v) \leftrightarrow (v, u)$ -/

/-- Real-analyticity of the $j$-th complex coordinate of a real-analytic curve in `C2`. -/
theorem analyticAt_coord_C2 (j : Fin 2) {z : ℝ → C2} {τ₀ : ℝ} (hz : AnalyticAt ℝ z τ₀) :
    AnalyticAt ℝ (fun τ ↦ z τ j) τ₀ :=
  ((EuclideanSpace.proj j : C2 →L[ℂ] ℂ).restrictScalars ℝ).analyticAt (z τ₀) |>.comp hz

/-- Real-analyticity of `τ ↦ mkC2 (u τ) (v τ)` from real-analyticity of its components. -/
theorem analyticAt_mkC2 {u v : ℝ → ℂ} {τ₀ : ℝ}
    (hu : AnalyticAt ℝ u τ₀) (hv : AnalyticAt ℝ v τ₀) :
    AnalyticAt ℝ (fun τ ↦ mkC2 (u τ) (v τ)) τ₀ := by
  let L₀ : ℂ →L[ℝ] C2 := ((ContinuousLinearMap.id ℂ ℂ).smulRight (mkC2 1 0)).restrictScalars ℝ
  let L₁ : ℂ →L[ℝ] C2 := ((ContinuousLinearMap.id ℂ ℂ).smulRight (mkC2 0 1)).restrictScalars ℝ
  have heq : (fun τ ↦ mkC2 (u τ) (v τ)) = fun τ ↦ L₀ (u τ) + L₁ (v τ) :=
    funext fun τ ↦ ext_C2 (by simp [L₀, L₁]) (by simp [L₀, L₁])
  rw [heq]
  exact ((L₀.analyticAt (u τ₀)).comp hu).add ((L₁.analyticAt (v τ₀)).comp hv)

/-- Coordinate swap $(u, v) \mapsto (v, u)$ on `C2`. -/
@[expose] noncomputable def swapC2 (z : C2) : C2 := mkC2 (z 1) (z 0)

@[simp, grind =] theorem swapC2_zero_coord (z : C2) : swapC2 z 0 = z 1 := mkC2_zero _ _
@[simp, grind =] theorem swapC2_one_coord (z : C2) : swapC2 z 1 = z 0 := mkC2_one _ _
@[simp, grind =] theorem swapC2_mkC2 (u v : ℂ) : swapC2 (mkC2 u v) = mkC2 v u :=
  ext_C2 (by simp) (by simp)
@[simp, grind =] theorem swapC2_swapC2 (z : C2) : swapC2 (swapC2 z) = z :=
  ext_C2 (by simp) (by simp)
@[simp, grind =] theorem swapC2_origin : swapC2 0 = 0 := ext_C2 (by simp) (by simp)
@[simp] theorem swapC2_smul (r : ℝ) (z : C2) : swapC2 (r • z) = r • swapC2 z :=
  ext_C2 (by simp) (by simp)

theorem analyticAt_swapC2_comp {z : ℝ → C2} {τ₀ : ℝ} (hz : AnalyticAt ℝ z τ₀) :
    AnalyticAt ℝ (fun τ ↦ swapC2 (z τ)) τ₀ :=
  analyticAt_mkC2 (analyticAt_coord_C2 1 hz) (analyticAt_coord_C2 0 hz)

private def swapIdx : Fin 4 ≃ Fin 4 where
  toFun := ![2, 3, 0, 1]
  invFun := ![2, 3, 0, 1]
  left_inv i := by fin_cases i <;> rfl
  right_inv i := by fin_cases i <;> rfl

/-- Coordinate swap $(u, \bar{u}, v, \bar{v}) \mapsto (v, \bar{v}, u, \bar{u})$ on
`MixedPolynomial`. -/
noncomputable def swapUV (f : MixedPolynomial) : MixedPolynomial := MvPolynomial.rename swapIdx f

@[simp, grind =] theorem swapUV_swapUV (f : MixedPolynomial) : swapUV (swapUV f) = f := by
  rw [swapUV, swapUV, MvPolynomial.rename_rename]
  have hid : (swapIdx ∘ swapIdx : Fin 4 → Fin 4) = id := funext swapIdx.left_inv
  rw [hid, MvPolynomial.rename_id]; rfl

@[simp, grind =] theorem swapUV_zero : swapUV 0 = 0 := map_zero _
@[simp, grind =] theorem swapUV_C (c : ℂ) : swapUV (MvPolynomial.C c) = MvPolynomial.C c :=
  MvPolynomial.rename_C _ c
@[simp, grind =] theorem swapUV_sub (f g : MixedPolynomial) :
    swapUV (f - g) = swapUV f - swapUV g := map_sub _ f g
@[simp, grind =] theorem swapUV_mul (f g : MixedPolynomial) :
    swapUV (f * g) = swapUV f * swapUV g := map_mul _ f g
@[simp, grind =] theorem swapUV_eq_zero_iff {f : MixedPolynomial} : swapUV f = 0 ↔ f = 0 :=
  ⟨fun h ↦ by simpa using congrArg swapUV h, fun h ↦ by simp [h]⟩

@[simp, grind =] theorem evalMixed_swapUV (f : MixedPolynomial) (z : C2) :
    evalMixed (swapUV f) z = evalMixed f (swapC2 z) := by
  rw [evalMixed_def, swapUV, MvPolynomial.eval_rename, evalMixed_def]
  exact congrArg (fun a ↦ MvPolynomial.eval a f) (funext fun i ↦ by fin_cases i <;> simp [swapIdx])

@[simp, grind =] theorem conjMixed_swapUV (f : MixedPolynomial) :
    conjMixed (swapUV f) = swapUV (conjMixed f) := evalMixed_eq_iff.mpr fun z ↦ by simp
@[simp, grind =] theorem restrictUZero_swapUV (f : MixedPolynomial) :
    restrictUZero (swapUV f) = swapUV (restrictVZero f) := evalMixed_eq_iff.mpr fun z ↦ by simp
@[simp, grind =] theorem pderivU_swapUV (f : MixedPolynomial) :
    pderivU (swapUV f) = swapUV (pderivV f) := by
  rw [pderivU_def, pderivV_def, swapUV, swapUV]
  exact MvPolynomial.pderiv_rename swapIdx.injective 2 f
@[simp, grind =] theorem pderivUbar_swapUV (f : MixedPolynomial) :
    pderivUbar (swapUV f) = swapUV (pderivVbar f) := by
  rw [pderivUbar_def, pderivVbar_def, swapUV, swapUV]
  exact MvPolynomial.pderiv_rename swapIdx.injective 3 f
@[simp, grind =] theorem pderivV_swapUV (f : MixedPolynomial) :
    pderivV (swapUV f) = swapUV (pderivU f) := by
  rw [pderivV_def, pderivU_def, swapUV, swapUV]
  exact MvPolynomial.pderiv_rename swapIdx.injective 0 f
@[simp, grind =] theorem pderivVbar_swapUV (f : MixedPolynomial) :
    pderivVbar (swapUV f) = swapUV (pderivUbar f) := by
  rw [pderivVbar_def, pderivUbar_def, swapUV, swapUV]
  exact MvPolynomial.pderiv_rename swapIdx.injective 1 f

private noncomputable def swapExp (m : Fin 4 →₀ ℕ) : Fin 4 →₀ ℕ := m.mapDomain swapIdx

private theorem swapExp_swapExp (m : Fin 4 →₀ ℕ) : swapExp (swapExp m) = m := by
  rw [swapExp, swapExp, ← Finsupp.mapDomain_comp]
  have hid : (swapIdx ∘ swapIdx : Fin 4 → Fin 4) = id := funext swapIdx.left_inv
  rw [hid, Finsupp.mapDomain_id]

private theorem swapExp_apply (m : Fin 4 →₀ ℕ) (i : Fin 4) : swapExp m i = m (swapIdx i) := by
  conv_lhs => rw [← swapIdx.right_inv i]
  exact Finsupp.mapDomain_apply_of_injective swapIdx.injective m (swapIdx i)

private theorem coeff_swapUV (f : MixedPolynomial) (m : Fin 4 →₀ ℕ) :
    (swapUV f).coeff m = f.coeff (swapExp m) := by
  have h : (swapUV f).coeff (swapExp (swapExp m)) = f.coeff (swapExp m) :=
    MvPolynomial.coeff_rename_mapDomain swapIdx swapIdx.injective f (swapExp m)
  rwa [swapExp_swapExp] at h

private theorem radialExp_swapExp (m : Fin 4 →₀ ℕ) :
    radialExp (swapExp m) = (radialExp m).swap := by
  ext <;> simp [radialExp_fst, radialExp_snd, swapExp_apply, swapIdx]

@[simp, grind =] theorem radialSupport_swapUV (f : MixedPolynomial) :
    radialSupport (swapUV f) = (radialSupport f).image Prod.swap := by
  rw [radialSupport_def, swapUV, MvPolynomial.support_rename_of_injective swapIdx.injective,
    Finset.image_image, radialSupport_def, Finset.image_image]
  congr 1; funext m; exact radialExp_swapExp m

@[simp, grind =] theorem minRadialDeg_swapUV (P : WeightVec) (f : MixedPolynomial) :
    minRadialDeg (swapWeight P) (swapUV f) = minRadialDeg P f := by
  rw [minRadialDeg_def, minRadialDeg_def, radialSupport_swapUV, Finset.inf_image]
  congr 1; ext w; simp [radialWeight_def, add_comm]

@[simp, grind =] theorem minRadialDegNat_swapUV (P : WeightVec) (f : MixedPolynomial) :
    minRadialDegNat (swapWeight P) (swapUV f) = minRadialDegNat P f := by
  by_cases hf : f = 0
  · simp [hf]
  · have h := minRadialDeg_swapUV P f
    rw [minRadialDeg_of_ne_zero (swapUV_eq_zero_iff.not.mpr hf), minRadialDeg_of_ne_zero hf] at h
    exact_mod_cast h

@[simp, grind =] theorem homogPart_swapUV (P : WeightVec) (d : ℕ) (f : MixedPolynomial) :
    homogPart (swapWeight P) d (swapUV f) = swapUV (homogPart P d f) := by
  ext m; rw [coeff_homogPart, coeff_swapUV, coeff_swapUV, coeff_homogPart,
    monomialRadialDeg_def, monomialRadialDeg_def, radialExp_swapExp]
  simp [radialWeight_def, add_comm]

@[simp, grind =] theorem faceFunction_swapUV (P : WeightVec) (f : MixedPolynomial) :
    faceFunction (swapWeight P) (swapUV f) = swapUV (faceFunction P f) := by
  rw [faceFunction_eq_homogPart, faceFunction_eq_homogPart, minRadialDegNat_swapUV,
    homogPart_swapUV]

@[simp, grind =] theorem faceSupport_swapUV (P : WeightVec) (f : MixedPolynomial) :
    faceSupport (swapWeight P) (swapUV f) = (faceSupport P f).image Prod.swap := by
  rw [← radialSupport_faceFunction, faceFunction_swapUV, radialSupport_swapUV,
    radialSupport_faceFunction]

@[simp, grind =] theorem vertexPoly_swapUV (w : ℕ × ℕ) (f : MixedPolynomial) :
    vertexPoly w.swap (swapUV f) = swapUV (vertexPoly w f) := by
  ext m; rw [coeff_vertexPoly, coeff_swapUV, coeff_swapUV, coeff_vertexPoly, radialExp_swapExp]
  by_cases h : radialExp m = w.swap
  · have h' : (radialExp m).swap = w := by rw [h]; simp
    rw [ite_eq_left h, ite_eq_left h']
  · have h' : (radialExp m).swap ≠ w := fun he ↦ h (by rw [← he]; simp)
    rw [ite_eq_right h, ite_eq_right h']

@[simp, grind =] theorem extremeVertexLeft_swapUV (f : MixedPolynomial) :
    extremeVertexLeft (swapUV f) = (extremeVertexRight f).swap := by
  by_cases hf : f = 0
  · simp [hf]
  · have hsf : swapUV f ≠ 0 := swapUV_eq_zero_iff.not.mpr hf
    have h1 : (extremeVertexLeft (swapUV f)).swap ∈ radialSupport f := by
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp
        (radialSupport_swapUV f ▸ extremeVertexLeft_mem hsf)
      rwa [← heq, Prod.swap_swap]
    have h2 : (extremeVertexRight f).swap ∈ radialSupport (swapUV f) := by
      rw [radialSupport_swapUV]; exact Finset.mem_image_of_mem _ (extremeVertexRight_mem hf)
    have hle1 := extremeVertexRight_le h1; have hle2 := extremeVertexLeft_le h2
    ext <;> dsimp at hle1 hle2 ⊢ <;> rcases hle1 with h | h <;> rcases hle2 with h' | h' <;> omega

@[simp, grind =] theorem isVConvenient_swapUV_iff {f : MixedPolynomial} :
    IsVConvenient (swapUV f) ↔ IsUConvenient f := by
  rw [isVConvenient_def, isUConvenient_def, radialSupport_swapUV]
  refine ⟨fun ⟨b, hb, hm⟩ ↦ ?_, fun ⟨a, ha, hm⟩ ↦ ⟨a, ha, Finset.mem_image.mpr ⟨(a, 0), hm, rfl⟩⟩⟩
  obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hm
  have hw_eq : w = (b, 0) := by simpa using congrArg Prod.swap heq
  exact ⟨b, hb, hw_eq ▸ hw⟩

private theorem mem_oneFaceWeights_swapUV_iff {f : MixedPolynomial} {P : WeightVec} :
    P ∈ oneFaceWeights (swapUV f) ↔ swapWeight P ∈ oneFaceWeights f := by
  rw [mem_oneFaceWeights_iff, mem_oneFaceWeights_iff, isOneFaceWeight_def, isOneFaceWeight_def]
  have hcard : (faceSupport P (swapUV f)).card = (faceSupport (swapWeight P) f).card := by
    conv_lhs => rw [← swapWeight_swapWeight P, faceSupport_swapUV]
    exact Finset.card_image_of_injective _ Prod.swap_injective
  rw [hcard, isPrimitive_swapWeight_iff]

@[simp, grind =] theorem firstWeight_swapUV (f : MixedPolynomial) :
    firstWeight (swapUV f) = swapWeight (lastWeight f) := by
  by_cases hnil : oneFaceWeights f = []
  · have hnil' : oneFaceWeights (swapUV f) = [] := List.eq_nil_iff_forall_not_mem.mpr fun P hP ↦
      List.eq_nil_iff_forall_not_mem.mp hnil _ (mem_oneFaceWeights_swapUV_iff.mp hP)
    rw [firstWeight_of_nil hnil', lastWeight_of_nil hnil]; ext <;> simp
  · have hnil' : oneFaceWeights (swapUV f) ≠ [] := fun h ↦ hnil <|
      List.eq_nil_iff_forall_not_mem.mpr fun P hP ↦ List.eq_nil_iff_forall_not_mem.mp h _ <|
        mem_oneFaceWeights_swapUV_iff.mpr (by rw [swapWeight_swapWeight]; exact hP)
    have hm1 := firstWeight_mem_of_ne_nil hnil'
    have hm2 : swapWeight (lastWeight f) ∈ oneFaceWeights (swapUV f) :=
      mem_oneFaceWeights_swapUV_iff.mpr
        (by rw [swapWeight_swapWeight]; exact lastWeight_mem_of_ne_nil hnil)
    apply WeightVec.eq_of_isPrimitive_of_slope_eq
      (((isOneFaceWeight_def _ _).mp (mem_oneFaceWeights_iff.mp hm1)).1)
      (((isOneFaceWeight_def _ _).mp (mem_oneFaceWeights_iff.mp hm2)).1)
    exact le_antisymm (by rw [← swapWeight_slope_le_iff, swapWeight_swapWeight]; exact
      lastWeight_slope_le_of_mem (mem_oneFaceWeights_swapUV_iff.mp hm1))
      (slope_le_firstWeight_of_mem hm2)

@[simp, grind =] theorem lastWeight_swapUV (f : MixedPolynomial) :
    lastWeight (swapUV f) = swapWeight (firstWeight f) := by
  calc lastWeight (swapUV f)
    _ = swapWeight (swapWeight (lastWeight (swapUV f))) := (swapWeight_swapWeight _).symm
    _ = swapWeight (firstWeight (swapUV (swapUV f))) := by rw [firstWeight_swapUV]
    _ = swapWeight (firstWeight f) := by rw [swapUV_swapUV]

theorem mem_singularSet_swapUV_iff {g : MixedPolynomial} {z : C2} :
    z ∈ singularSet (swapUV g) ↔ swapC2 z ∈ singularSet g := by
  rw [mem_singularSet_iff_norm_sq, mem_singularSet_iff_norm_sq]
  simp only [pderivU_swapUV, pderivUbar_swapUV, pderivV_swapUV, pderivVbar_swapUV, evalMixed_swapUV]
  constructor <;> rintro ⟨h1, h2, h3⟩ <;> exact ⟨by linear_combination -h1, h3, h2⟩

@[simp, grind =] theorem isFaceSND_swapUV_iff {g : MixedPolynomial} :
    IsFaceSND (swapUV g) ↔ IsFaceSND g := by
  simp only [isFaceSND_def, Set.eq_empty_iff_forall_notMem, Set.mem_inter_iff,
    mem_singularSet_swapUV_iff, mem_torusC2_iff]
  exact ⟨fun h z hz ↦ h (swapC2 z) ⟨by simpa using hz.1, by simpa using hz.2.2,
      by simpa using hz.2.1⟩,
    fun h z hz ↦ h (swapC2 z) ⟨hz.1, by simpa using hz.2.2, by simpa using hz.2.1⟩⟩

@[simp, grind =] theorem isSIND_swapUV_iff {f : MixedPolynomial} :
    IsSIND (swapUV f) ↔ IsSIND f := by
  suffices h : ∀ g : MixedPolynomial, IsSIND g → IsSIND (swapUV g) from
    ⟨fun hs ↦ swapUV_swapUV f ▸ h (swapUV f) hs, h f⟩
  intro g hs
  obtain ⟨h1, hN, hmid⟩ := isSIND_iff_effectiveWeights.mp hs
  rw [isSIND_iff_effectiveWeights]
  refine ⟨Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzS, hz1⟩ ↦ ?_,
    Set.eq_empty_iff_forall_notMem.mpr fun z ⟨hzS, hz0⟩ ↦ ?_, fun P hlo hhi ↦ ?_⟩
  · rw [firstWeight_swapUV, faceFunction_swapUV, mem_singularSet_swapUV_iff] at hzS
    exact Set.eq_empty_iff_forall_notMem.mp hN (swapC2 z) ⟨hzS, by simpa using hz1⟩
  · rw [lastWeight_swapUV, faceFunction_swapUV, mem_singularSet_swapUV_iff] at hzS
    exact Set.eq_empty_iff_forall_notMem.mp h1 (swapC2 z) ⟨hzS, by simpa using hz0⟩
  · rw [lastWeight_swapUV] at hlo; rw [firstWeight_swapUV] at hhi
    have hsnd := hmid (swapWeight P) (by simpa using swapWeight_slope_le_iff.mpr hhi)
      (by simpa using swapWeight_slope_le_iff.mpr hlo)
    rwa [← isFaceSND_swapUV_iff, ← faceFunction_swapUV, swapWeight_swapWeight] at hsnd

@[simp, grind =] theorem milnorArgPolyU_swapUV (f : MixedPolynomial) :
    milnorArgPolyU (swapUV f) = swapUV (milnorArgPolyV f) := by
  simp [milnorArgPolyU, milnorArgPolyV]
@[simp, grind =] theorem milnorArgPolyV_swapUV (f : MixedPolynomial) :
    milnorArgPolyV (swapUV f) = swapUV (milnorArgPolyU f) := by
  simp [milnorArgPolyU, milnorArgPolyV]

theorem mem_milnorSetArg_swapUV_iff {f : MixedPolynomial} {z : C2} :
    z ∈ milnorSetArg (swapUV f) ↔ swapC2 z ∈ milnorSetArg f := by
  simp only [milnorSetArg_eq, MilnorFibration.mem_milnorSetArg_iff, milnorArgVector_evalMixed,
    milnorArgPolyU_swapUV, milnorArgPolyV_swapUV, evalMixed_swapUV]
  exact ⟨fun ⟨hf, lam, hlam⟩ ↦ ⟨hf, lam, by simpa using congrArg swapC2 hlam⟩,
    fun ⟨hf, lam, hlam⟩ ↦ ⟨hf, lam, by simpa using congrArg swapC2 hlam⟩⟩

/-! ### 3. Strong non-degeneracy of non-convenient extreme vertices (`lem:extremeSND`) -/

theorem zero_zero_notMem_radialSupport_of_evalMixed_zero {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) : (0, 0) ∉ radialSupport f := by
  intro h; obtain ⟨m, hm, hexp⟩ := mem_radialSupport_iff.mp h
  have h1 : m 0 + m 1 = 0 := by simpa [radialExp_fst] using congrArg Prod.fst hexp
  have h2 : m 2 + m 3 = 0 := by simpa [radialExp_snd] using congrArg Prod.snd hexp
  have hm0 : m = 0 := by ext i; simp only [Finsupp.zero_apply]; fin_cases i <;> dsimp <;> omega
  subst hm0; exact (MvPolynomial.mem_support_iff.mp hm) (evalMixed_zero_eq_zero_iff.mp hf0)

private theorem fst_pos_of_mem_radialSupport_of_not_isVConvenient {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hnv : ¬ IsVConvenient f) {w : ℕ × ℕ} (hw : w ∈ radialSupport f) :
    1 ≤ w.1 := by
  by_contra hlt; have hw1 : w.1 = 0 := by omega
  rcases eq_or_lt_of_le (Nat.zero_le w.2) with hw2 | hw2_pos
  · have hw_eq : w = (0, 0) := Prod.ext hw1 hw2.symm
    exact zero_zero_notMem_radialSupport_of_evalMixed_zero hf0 (hw_eq ▸ hw)
  · have hw_eq : w = (0, w.2) := Prod.ext hw1 rfl
    exact hnv ((isVConvenient_def f).mpr ⟨w.2, hw2_pos, hw_eq ▸ hw⟩)

private theorem restrictUZero_eq_zero_of_forall_fst_pos {g : MixedPolynomial}
    (hpos : ∀ w ∈ radialSupport g, 1 ≤ w.1) : restrictUZero g = 0 := by
  rw [← radialSupport_eq_empty_iff, radialSupport_restrictUZero, Finset.filter_eq_empty_iff]
  intro w hw hw1; have := hpos w hw; omega

/-- If $f(0) = 0$, $f$ is strongly inner non-degenerate, and $f$ is not $v$-convenient, then
$f_{\Delta_1} = f_{\{\mathrm{extremeVertexLeft}\ f\}}$ is strongly Newton non-degenerate. -/
theorem isFaceSND_extremeVertexLeft_of_not_isVConvenient {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) (hnv : ¬ IsVConvenient f) :
    IsFaceSND (vertexPoly (extremeVertexLeft f) f) := by
  have hf : f ≠ 0 := hsind.ne_zero
  obtain ⟨hP1_empty, _, _⟩ := isSIND_iff_effectiveWeights.mp hsind
  set P₁ := firstWeight f; set g := faceFunction P₁ f
  have hwL_fs : extremeVertexLeft f ∈ faceSupport P₁ f :=
    extremeVertexLeft_mem_faceSupport_firstWeight hf
  have hru_g : restrictUZero g = 0 := restrictUZero_eq_zero_of_forall_fst_pos fun w hw ↦ by
    rw [radialSupport_faceFunction] at hw
    exact fst_pos_of_mem_radialSupport_of_not_isVConvenient hf0 hnv (mem_faceSupport_iff.mp hw).1
  have hpV0 (v : ℂ) : evalMixed (pderivV g) (mkC2 0 v) = 0 := by
    simpa [hru_g] using congrArg (fun q ↦ evalMixed q (mkC2 0 v)) (pderivV_restrictUZero g).symm
  have hpVb0 (v : ℂ) : evalMixed (pderivVbar g) (mkC2 0 v) = 0 := by
    simpa [hru_g] using congrArg (fun q ↦ evalMixed q (mkC2 0 v)) (pderivVbar_restrictUZero g).symm
  have hwL_fst_eq1 : (extremeVertexLeft f).1 = 1 := by
    have hge1 : 1 ≤ (extremeVertexLeft f).1 :=
      fst_pos_of_mem_radialSupport_of_not_isVConvenient hf0 hnv (extremeVertexLeft_mem hf)
    by_contra hne1; have hge2 : 2 ≤ (extremeVertexLeft f).1 := by omega
    have hpU_rad (i : Fin 2) :
        ∀ w ∈ radialSupport (MvPolynomial.pderiv (Fin.castAdd 2 i) g), 1 ≤ w.1 := by
      intro w hw; obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hm_g := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
      have hw_f : radialExp (m + Finsupp.single (Fin.castAdd 2 i) 1) ∈ radialSupport f :=
        (mem_faceSupport_iff.mp (by
          rw [← radialSupport_faceFunction]; exact mem_radialSupport_iff.mpr ⟨_, hm_g, rfl⟩)).1
      have hle := extremeVertexLeft_le hw_f
      have hfst : (radialExp (m + Finsupp.single (Fin.castAdd 2 i) 1)).1 = m 0 + m 1 + 1 := by
        fin_cases i <;> simp [radialExp_fst]
      rw [radialExp_fst]; rcases hle with h | ⟨h, _⟩ <;> rw [hfst] at h <;> omega
    have hpU0 : evalMixed (pderivU g) (mkC2 0 1) = 0 := by
      rw [pderivU_def]
      simpa using congrArg (fun q ↦ evalMixed q (mkC2 0 1))
        (restrictUZero_eq_zero_of_forall_fst_pos (hpU_rad 0))
    have hpUb0 : evalMixed (pderivUbar g) (mkC2 0 1) = 0 := by
      rw [pderivUbar_def]
      simpa using congrArg (fun q ↦ evalMixed q (mkC2 0 1))
        (restrictUZero_eq_zero_of_forall_fst_pos (hpU_rad 1))
    have hsing : mkC2 0 1 ∈ singularSet g := by
      rw [mem_singularSet_iff_norm_sq]; simp [hpU0, hpUb0, hpV0 1, hpVb0 1]
    exact Set.eq_empty_iff_forall_notMem.mp hP1_empty (mkC2 0 1) ⟨hsing, by simp⟩
  have hp_eq (i : Fin 4) (hi : i = 0 ∨ i = 1) :
      MvPolynomial.pderiv i (vertexPoly (extremeVertexLeft f) f) =
        restrictUZero (MvPolynomial.pderiv i g) := by
    ext m; rw [MvPolynomial.coeff_pderiv, coeff_vertexPoly, coeff_restrictUZero,
      MvPolynomial.coeff_pderiv, coeff_faceFunction]
    have hadd1 : (radialExp (m + Finsupp.single i 1)).1 = m 0 + m 1 + 1 := by
      rcases hi with rfl | rfl <;> simp [radialExp_fst]
    by_cases hm0 : m 0 = 0 ∧ m 1 = 0
    · rw [ite_eq_left hm0]
      have hexp1 : (radialExp (m + Finsupp.single i 1)).1 = (extremeVertexLeft f).1 := by
        rw [hadd1, hwL_fst_eq1]; omega
      by_cases hsupp : m + Finsupp.single i 1 ∈ f.support
      · have hiff : radialExp (m + Finsupp.single i 1) = extremeVertexLeft f ↔
            monomialRadialDeg P₁ (m + Finsupp.single i 1) = minRadialDegNat P₁ f := by
          rw [← (mem_faceSupport_iff.mp hwL_fs).2, monomialRadialDeg_def, radialWeight_def,
            radialWeight_def, hexp1]; have hp2 := P₁.hp2
          exact ⟨fun he ↦ by rw [he], fun he ↦ Prod.ext hexp1 (by nlinarith)⟩
        by_cases hrw : radialExp (m + Finsupp.single i 1) = extremeVertexLeft f
        · rw [ite_eq_left hrw, ite_eq_left (hiff.mp hrw)]
        · rw [ite_eq_right hrw, ite_eq_right (hiff.not.mp hrw)]
      · have hc0 : f.coeff (m + Finsupp.single i 1) = 0 := by
          rwa [MvPolynomial.mem_support_iff, not_not] at hsupp
        split_ifs <;> simp [hc0]
    · have hne_wL : radialExp (m + Finsupp.single i 1) ≠ extremeVertexLeft f := fun he ↦ hm0 <| by
        have := congrArg Prod.fst he; rw [hadd1, hwL_fst_eq1] at this; omega
      rw [ite_eq_right hne_wL, ite_eq_right hm0, zero_mul]
  rw [isFaceSND_def, Set.eq_empty_iff_forall_notMem]; rintro z ⟨hzS, hzT⟩
  obtain ⟨_, hz1⟩ := mem_torusC2_iff.mp hzT
  have hs2_wL := (mem_singularSet_iff_norm_sq.mp hzS).2.1
  rw [pderivU_def, pderivUbar_def, hp_eq 0 (Or.inl rfl), hp_eq 1 (Or.inr rfl),
    evalMixed_restrictUZero, evalMixed_restrictUZero, ← pderivU_def, ← pderivUbar_def] at hs2_wL
  have hz01_sing : mkC2 0 (z 1) ∈ singularSet g := by
    rw [mem_singularSet_iff_norm_sq]
    exact ⟨by simp [hpV0 (z 1), hpVb0 (z 1)], hs2_wL, by simp [hpV0 (z 1), hpVb0 (z 1)]⟩
  exact Set.eq_empty_iff_forall_notMem.mp hP1_empty (mkC2 0 (z 1)) ⟨hz01_sing, by simpa using hz1⟩

theorem isFaceSND_faceFunction_of_slope_gt_of_not_isVConvenient {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) (hnv : ¬ IsVConvenient f) {P : WeightVec}
    (hgt : (firstWeight f).slope < P.slope) : IsFaceSND (faceFunction P f) := by
  rw [faceFunction_eq_extremeVertexLeft_of_slope_gt hgt]
  exact isFaceSND_extremeVertexLeft_of_not_isVConvenient hf0 hsind hnv

/-- If $f(0) = 0$, $f$ is strongly inner non-degenerate, and $f$ is not $u$-convenient, then
$f_{\Delta_{N+1}} = f_{\{\mathrm{extremeVertexRight}\ f\}}$ is strongly Newton non-degenerate. -/
theorem isFaceSND_extremeVertexRight_of_not_isUConvenient {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) (hnu : ¬ IsUConvenient f) :
    IsFaceSND (vertexPoly (extremeVertexRight f) f) := by
  rw [← isFaceSND_swapUV_iff, ← vertexPoly_swapUV, ← extremeVertexLeft_swapUV]
  exact isFaceSND_extremeVertexLeft_of_not_isVConvenient (by simpa using hf0)
    (isSIND_swapUV_iff.mpr hsind) (isVConvenient_swapUV_iff.not.mpr hnu)

theorem isFaceSND_faceFunction_of_slope_lt_of_not_isUConvenient {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f) (hnu : ¬ IsUConvenient f) {P : WeightVec}
    (hlt : P.slope < (lastWeight f).slope) : IsFaceSND (faceFunction P f) := by
  rw [faceFunction_eq_extremeVertexRight_of_slope_lt hlt]
  exact isFaceSND_extremeVertexRight_of_not_isUConvenient hf0 hsind hnu

/-- If $f(0) = 0$, $f$ is strongly inner non-degenerate, and $f$ is neither $u$-convenient nor
$v$-convenient, then $f$ is strongly Newton non-degenerate (`IsSND f`). -/
theorem isSND_of_isSIND_of_not_convenient {f : MixedPolynomial}
    (hf0 : evalMixed f 0 = 0) (hsind : IsSIND f)
    (hnu : ¬ IsUConvenient f) (hnv : ¬ IsVConvenient f) : IsSND f := by
  rw [isSND_def]; intro P
  by_cases hgt : (firstWeight f).slope < P.slope
  · exact isFaceSND_faceFunction_of_slope_gt_of_not_isVConvenient hf0 hsind hnv hgt
  · by_cases hlt : P.slope < (lastWeight f).slope
    · exact isFaceSND_faceFunction_of_slope_lt_of_not_isUConvenient hf0 hsind hnu hlt
    · exact (isSIND_iff_effectiveWeights.mp hsind).2.2 P (not_lt.mp hlt) (not_lt.mp hgt)

/-! ### 4. Auxiliary polynomials $(w_1, w_2)$, `lem:w`, and `lem:conv` -/

/-- First auxiliary face polynomial $w_1 = \mathrm{i}(\alpha (\overline{f_u})_P - \bar{\alpha}
(f_{\bar{u}})_P)_{(d - p_1, P)}$ at weight $P$ and complex parameter $\alpha$. -/
@[expose] noncomputable def milnorW1 (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    MixedPolynomial :=
  if P.p1 ≤ minRadialDegNat P f then
    MvPolynomial.C Complex.I *
      homogPart P (minRadialDegNat P f - P.p1)
        (MvPolynomial.C α * faceFunction P (conjMixed (pderivU f)) -
          MvPolynomial.C (conj α) * faceFunction P (pderivUbar f))
  else 0

/-- Second auxiliary face polynomial $w_2 = \mathrm{i}(\alpha (\overline{f_v})_P - \bar{\alpha}
(f_{\bar{v}})_P)_{(d - p_2, P)}$ at weight $P$ and complex parameter $\alpha$. -/
@[expose] noncomputable def milnorW2 (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    MixedPolynomial :=
  if P.p2 ≤ minRadialDegNat P f then
    MvPolynomial.C Complex.I *
      homogPart P (minRadialDegNat P f - P.p2)
        (MvPolynomial.C α * faceFunction P (conjMixed (pderivV f)) -
          MvPolynomial.C (conj α) * faceFunction P (pderivVbar f))
  else 0

@[simp, grind =] theorem milnorW1_swapUV (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW1 (swapUV f) (swapWeight P) α = swapUV (milnorW2 f P α) := by
  rw [milnorW1, milnorW2, swapWeight_p1, minRadialDegNat_swapUV]
  split_ifs <;> simp [homogPart_swapUV, faceFunction_swapUV]

@[simp, grind =] theorem milnorW2_swapUV (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW2 (swapUV f) (swapWeight P) α = swapUV (milnorW1 f P α) := by
  calc milnorW2 (swapUV f) (swapWeight P) α
    _ = swapUV (swapUV (milnorW2 (swapUV f) (swapWeight P) α)) := (swapUV_swapUV _).symm
    _ = swapUV (milnorW1 (swapUV (swapUV f)) (swapWeight (swapWeight P)) α) := by
        rw [milnorW1_swapUV]
    _ = swapUV (milnorW1 f P α) := by rw [swapUV_swapUV, swapWeight_swapWeight]

/-- Exact representation of `milnorW1` via the Wirtinger derivatives of $f_P$. -/
theorem milnorW1_eq_pderiv_faceFunction (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW1 f P α =
      MvPolynomial.C Complex.I *
        (MvPolynomial.C α * conjMixed (pderivU (faceFunction P f)) -
          MvPolynomial.C (conj α) * pderivUbar (faceFunction P f)) := by
  have h0 := (homogPart_sub_varWeight_pderiv_eq P 0 f).2
  have h1 := (homogPart_sub_varWeight_pderiv_eq P 1 f).2
  simp only [varWeight_zero, ← pderivU_def] at h0
  simp only [varWeight_one, ← pderivUbar_def] at h1
  rw [milnorW1, ← h0, ← h1]
  split_ifs <;> simp [faceFunction_conjMixed, homogPart_sub, homogPart_C_mul, homogPart_conjMixed]

/-- Exact representation of `milnorW2` via the Wirtinger derivatives of $f_P$. -/
theorem milnorW2_eq_pderiv_faceFunction (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW2 f P α =
      MvPolynomial.C Complex.I *
        (MvPolynomial.C α * conjMixed (pderivV (faceFunction P f)) -
          MvPolynomial.C (conj α) * pderivVbar (faceFunction P f)) := by
  simpa using congrArg swapUV (milnorW1_eq_pderiv_faceFunction (swapUV f) (swapWeight P) α)

/-- Untruncated homogeneous-part formula for `milnorW1`. -/
theorem milnorW1_eq_untruncated (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW1 f P α =
      if P.p1 ≤ minRadialDegNat P f then
        MvPolynomial.C Complex.I *
          homogPart P (minRadialDegNat P f - P.p1)
            (MvPolynomial.C α * conjMixed (pderivU f) - MvPolynomial.C (conj α) * pderivUbar f)
      else 0 := by
  have h0 := (homogPart_sub_varWeight_pderiv_eq P 0 f).1
  have h1 := (homogPart_sub_varWeight_pderiv_eq P 1 f).1
  simp only [varWeight_zero, ← pderivU_def] at h0
  simp only [varWeight_one, ← pderivUbar_def] at h1
  rw [milnorW1_eq_pderiv_faceFunction, ← h0, ← h1]
  split_ifs <;> simp [homogPart_sub, homogPart_C_mul, homogPart_conjMixed]

/-- Untruncated homogeneous-part formula for `milnorW2`. -/
theorem milnorW2_eq_untruncated (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW2 f P α =
      if P.p2 ≤ minRadialDegNat P f then
        MvPolynomial.C Complex.I *
          homogPart P (minRadialDegNat P f - P.p2)
            (MvPolynomial.C α * conjMixed (pderivV f) - MvPolynomial.C (conj α) * pderivVbar f)
      else 0 := by
  have h := congrArg swapUV (milnorW1_eq_untruncated (swapUV f) (swapWeight P) α)
  rw [milnorW1_swapUV, swapUV_swapUV, swapWeight_p1, minRadialDegNat_swapUV] at h
  rw [h]; split_ifs <;> simp [← homogPart_swapUV]

private theorem mem_singularSet_of_wirtinger_relations {g : MixedPolynomial} {α : ℂ} {z : C2}
    (hα : α ≠ 0)
    (hu : α * conj (evalMixed (pderivU g) z) - conj α * evalMixed (pderivUbar g) z = 0)
    (hv : α * conj (evalMixed (pderivV g) z) - conj α * evalMixed (pderivVbar g) z = 0) :
    z ∈ singularSet g := by
  rw [mem_singularSet_iff_norm_sq]
  set a := evalMixed (pderivU g) z; set b := evalMixed (pderivUbar g) z
  set c := evalMixed (pderivV g) z; set d := evalMixed (pderivVbar g) z
  have hα_sq : ‖α‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hα)
  have hu_conj : conj α * a - α * conj b = 0 := by simpa using congrArg (starRingEnd ℂ) hu
  have hv_conj : conj α * c - α * conj d = 0 := by simpa using congrArg (starRingEnd ℂ) hv
  refine ⟨?_, ?_, ?_⟩
  · have hα_prod : α * conj α ≠ 0 := mul_ne_zero hα ((map_ne_zero (starRingEnd ℂ)).mpr hα)
    have hmul : (α * conj α) * (a * conj d - conj b * c) = 0 := by
      linear_combination (α * conj d) * hu_conj - (α * conj b) * hv_conj
    exact (mul_eq_zero.mp hmul).resolve_left hα_prod
  · have hn := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) (sub_eq_zero.mp hu)
    simp only [norm_mul, RCLike.norm_conj, mul_pow] at hn; exact mul_left_cancel₀ hα_sq hn
  · have hn := congrArg (fun w : ℂ ↦ ‖w‖ ^ 2) (sub_eq_zero.mp hv)
    simp only [norm_mul, RCLike.norm_conj, mul_pow] at hn; exact mul_left_cancel₀ hα_sq hn

/-- Every common zero of `milnorW1 f P α` and `milnorW2 f P α` ($\alpha \neq 0$) lies in
$\Sigma_{f_P}$. -/
theorem mem_singularSet_faceFunction_of_milnorW_eq_zero {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (hα : α ≠ 0)
    (hw1 : evalMixed (milnorW1 f P α) z = 0) (hw2 : evalMixed (milnorW2 f P α) z = 0) :
    z ∈ singularSet (faceFunction P f) := by
  rw [milnorW1_eq_pderiv_faceFunction] at hw1; rw [milnorW2_eq_pderiv_faceFunction] at hw2
  simp only [evalMixed_mul, evalMixed_C, evalMixed_sub, evalMixed_conjMixed, mul_eq_zero,
    Complex.I_ne_zero, false_or] at hw1 hw2
  exact mem_singularSet_of_wirtinger_relations hα hw1 hw2

private theorem restrictUZero_faceFunction_firstWeight_eq {f : MixedPolynomial}
    (hv : IsVConvenient f) :
    restrictUZero (faceFunction (firstWeight f) f) = vertexPoly (extremeVertexLeft f) f := by
  obtain ⟨b, _, hb_mem⟩ := (isVConvenient_def f).mp hv
  have hf : f ≠ 0 := radialSupport_nonempty_iff.mp ⟨(0, b), hb_mem⟩
  have hwL1 : (extremeVertexLeft f).1 = 0 := by
    rcases extremeVertexLeft_le hb_mem with h | h <;> omega
  have hwL_fs := extremeVertexLeft_mem_faceSupport_firstWeight hf
  ext m; rw [coeff_restrictUZero, coeff_faceFunction, coeff_vertexPoly]
  by_cases hm : m ∈ f.support
  · by_cases h0 : m 0 = 0 ∧ m 1 = 0
    · have hm1 : (radialExp m).1 = 0 := by simp [h0.1, h0.2]
      have hiff : monomialRadialDeg (firstWeight f) m = minRadialDegNat (firstWeight f) f ↔
          radialExp m = extremeVertexLeft f := by
        rw [← (mem_faceSupport_iff.mp hwL_fs).2, monomialRadialDeg_def, radialWeight_def,
          radialWeight_def, hm1, hwL1, mul_zero, zero_add]; have hp2 := (firstWeight f).hp2
        exact ⟨fun heq ↦ Prod.ext (hm1.trans hwL1.symm) (by nlinarith),
          fun heq ↦ by rw [heq]; simp⟩
      simp [h0, hiff]
    · have hne : radialExp m ≠ extremeVertexLeft f := fun heq ↦ h0 <| by
        have h1 : m 0 + m 1 = 0 := by simpa [radialExp_fst, hwL1] using congrArg Prod.fst heq
        omega
      simp [h0, hne]
  · have hc0 : f.coeff m = 0 := by rwa [MvPolynomial.mem_support_iff, not_not] at hm
    split_ifs <;> simp [hc0]

/-- If $f$ is $v$-convenient, $(1, n) \notin \Delta(P_1; f) \cap \mathrm{supp}(f)$ for all
$n \in \mathbb{N}$, $P.\mathrm{slope} > (\mathrm{firstWeight}\ f).\mathrm{slope}$, and $z$ is a
common zero of $(w_1, w_2)$ for $\alpha \neq 0$, then $(0, z_1) \in \Sigma_{f_{P_1}}$. -/
theorem mem_singularSet_firstWeight_of_milnorW_eq_zero {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (hv : IsVConvenient f)
    (hno1 : ∀ n : ℕ, (1, n) ∉ faceSupport (firstWeight f) f)
    (hgt : (firstWeight f).slope < P.slope) (hα : α ≠ 0)
    (hw1 : evalMixed (milnorW1 f P α) z = 0) (hw2 : evalMixed (milnorW2 f P α) z = 0) :
    mkC2 0 (z 1) ∈ singularSet (faceFunction (firstWeight f) f) := by
  set P₁ := firstWeight f; set g₁ := faceFunction P₁ f
  have hzS := mem_singularSet_faceFunction_of_milnorW_eq_zero hα hw1 hw2
  rw [faceFunction_eq_extremeVertexLeft_of_slope_gt hgt,
    ← restrictUZero_faceFunction_firstWeight_eq hv] at hzS
  have hs3 : evalMixed (s3 g₁) (mkC2 0 (z 1)) = 0 := by
    have h3 := (mem_singularSet_iff.mp hzS).2.2
    rwa [evalMixed_s3, pderivV_restrictUZero, pderivVbar_restrictUZero, evalMixed_restrictUZero,
      evalMixed_restrictUZero, ← evalMixed_s3] at h3
  have hp_u0 (i : Fin 4) (hi : i = 0 ∨ i = 1) :
      restrictUZero (MvPolynomial.pderiv i g₁) = 0 := by
    ext m; rw [coeff_restrictUZero, MvPolynomial.coeff_pderiv, AddMonoidAlgebra.coeff_zero]
    split_ifs with hm0; swap; · rfl
    have hc0 : g₁.coeff (m + Finsupp.single i 1) = 0 := by
      by_contra hne
      have hw_fs : radialExp (m + Finsupp.single i 1) ∈ faceSupport P₁ f := by
        rw [← radialSupport_faceFunction]
        exact mem_radialSupport_iff.mpr ⟨_, MvPolynomial.mem_support_iff.mpr hne, rfl⟩
      have h1 : (radialExp (m + Finsupp.single i 1)).1 = 1 := by
        rcases hi with rfl | rfl <;> simp [radialExp_fst, hm0.1, hm0.2]
      have hw_eq : radialExp (m + Finsupp.single i 1) =
          (1, (radialExp (m + Finsupp.single i 1)).2) := Prod.ext h1 rfl
      exact hno1 _ (hw_eq ▸ hw_fs)
    simp [hc0]
  have hpU0 : evalMixed (pderivU g₁) (mkC2 0 (z 1)) = 0 := by
    simpa [pderivU_def] using congrArg (fun q ↦ evalMixed q z) (hp_u0 0 (Or.inl rfl))
  have hpUb0 : evalMixed (pderivUbar g₁) (mkC2 0 (z 1)) = 0 := by
    simpa [pderivUbar_def] using congrArg (fun q ↦ evalMixed q z) (hp_u0 1 (Or.inr rfl))
  rw [mem_singularSet_iff]
  exact ⟨by simp [evalMixed_s1, hpU0, hpUb0], by simp [evalMixed_s2, hpU0, hpUb0], hs3⟩

/-- Symmetric $u$-convenient counterpart of `mem_singularSet_firstWeight_of_milnorW_eq_zero`. -/
theorem mem_singularSet_lastWeight_of_milnorW_eq_zero {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (hu : IsUConvenient f)
    (hno1 : ∀ n : ℕ, (n, 1) ∉ faceSupport (lastWeight f) f)
    (hlt : P.slope < (lastWeight f).slope) (hα : α ≠ 0)
    (hw1 : evalMixed (milnorW1 f P α) z = 0) (hw2 : evalMixed (milnorW2 f P α) z = 0) :
    mkC2 (z 0) 0 ∈ singularSet (faceFunction (lastWeight f) f) := by
  have h := mem_singularSet_firstWeight_of_milnorW_eq_zero (f := swapUV f) (P := swapWeight P)
    (z := swapC2 z) (isVConvenient_swapUV_iff.mpr hu)
    (fun n hn ↦ by
      rw [firstWeight_swapUV, faceSupport_swapUV] at hn
      obtain ⟨w, hw, heq⟩ := Finset.mem_image.mp hn
      have hw_eq : w = (n, 1) := by simpa using congrArg Prod.swap heq
      exact hno1 n (hw_eq ▸ hw))
    (by rw [firstWeight_swapUV, swapWeight_slope_lt_iff]; exact hlt) hα
    (by simpa using hw2) (by simpa using hw1)
  rwa [firstWeight_swapUV, faceFunction_swapUV, mem_singularSet_swapUV_iff, swapC2_mkC2,
    swapC2_one_coord] at h

/-! ### 5. Auxiliary polynomials $(\widetilde{w_1}, \widetilde{w_2})$, `lem:ww`, and `lem:conv2` -/

/-- Minimal $P$-radial degree $d_1 = \min\{d(P; f_u), d(P; f_{\bar{u}})\} \in \mathbb{N} \cup
\{\top\}$. -/
@[expose] noncomputable def milnorD1 (P : WeightVec) (f : MixedPolynomial) : WithTop ℕ :=
  min (minRadialDeg P (pderivU f)) (minRadialDeg P (pderivUbar f))

/-- Minimal $P$-radial degree $d_2 = \min\{d(P; f_v), d(P; f_{\bar{v}})\} \in \mathbb{N} \cup
\{\top\}$. -/
@[expose] noncomputable def milnorD2 (P : WeightVec) (f : MixedPolynomial) : WithTop ℕ :=
  min (minRadialDeg P (pderivV f)) (minRadialDeg P (pderivVbar f))

/-- Natural-number value of `milnorD1 P f` (defaulting to $0$ when $d_1 = \top$). -/
@[expose] noncomputable def milnorD1Nat (P : WeightVec) (f : MixedPolynomial) : ℕ :=
  (milnorD1 P f).untopD 0

/-- Natural-number value of `milnorD2 P f` (defaulting to $0$ when $d_2 = \top$). -/
@[expose] noncomputable def milnorD2Nat (P : WeightVec) (f : MixedPolynomial) : ℕ :=
  (milnorD2 P f).untopD 0

@[simp, grind =] theorem milnorD1_swapUV (P : WeightVec) (f : MixedPolynomial) :
    milnorD1 (swapWeight P) (swapUV f) = milnorD2 P f := by simp [milnorD1, milnorD2]
@[simp, grind =] theorem milnorD1Nat_swapUV (P : WeightVec) (f : MixedPolynomial) :
    milnorD1Nat (swapWeight P) (swapUV f) = milnorD2Nat P f := by
  rw [milnorD1Nat, milnorD2Nat, milnorD1_swapUV]

theorem milnorD1_eq_top_iff {P : WeightVec} {f : MixedPolynomial} :
    milnorD1 P f = ⊤ ↔ pderivU f = 0 ∧ pderivUbar f = 0 := by
  rw [milnorD1, min_eq_top, minRadialDeg_eq_top_iff, minRadialDeg_eq_top_iff]

theorem milnorD2_eq_top_iff {P : WeightVec} {f : MixedPolynomial} :
    milnorD2 P f = ⊤ ↔ pderivV f = 0 ∧ pderivVbar f = 0 := by
  rw [milnorD2, min_eq_top, minRadialDeg_eq_top_iff, minRadialDeg_eq_top_iff]

theorem coe_milnorD1Nat_of_ne_top {P : WeightVec} {f : MixedPolynomial}
    (h : milnorD1 P f ≠ ⊤) : (milnorD1Nat P f : WithTop ℕ) = milnorD1 P f := by
  rcases h' : milnorD1 P f with _ | n
  · exact absurd h' h
  · rw [milnorD1Nat, h']; rfl

theorem coe_milnorD2Nat_of_ne_top {P : WeightVec} {f : MixedPolynomial}
    (h : milnorD2 P f ≠ ⊤) : (milnorD2Nat P f : WithTop ℕ) = milnorD2 P f := by
  rcases h' : milnorD2 P f with _ | n
  · exact absurd h' h
  · rw [milnorD2Nat, h']; rfl

/-- First minimal-derivative auxiliary polynomial $\widetilde{w_1}$. -/
@[expose] noncomputable def milnorW1Tilde (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    MixedPolynomial :=
  MvPolynomial.C Complex.I *
    homogPart P (milnorD1Nat P f)
      (MvPolynomial.C α * faceFunction P (conjMixed (pderivU f)) -
        MvPolynomial.C (conj α) * faceFunction P (pderivUbar f))

/-- Second minimal-derivative auxiliary polynomial $\widetilde{w_2}$. -/
@[expose] noncomputable def milnorW2Tilde (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    MixedPolynomial :=
  MvPolynomial.C Complex.I *
    homogPart P (milnorD2Nat P f)
      (MvPolynomial.C α * faceFunction P (conjMixed (pderivV f)) -
        MvPolynomial.C (conj α) * faceFunction P (pderivVbar f))

@[simp, grind =] theorem milnorW1Tilde_swapUV (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW1Tilde (swapUV f) (swapWeight P) α = swapUV (milnorW2Tilde f P α) := by
  simp [milnorW1Tilde, milnorW2Tilde, homogPart_swapUV, faceFunction_swapUV]

@[simp, grind =] theorem milnorW2Tilde_swapUV (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW2Tilde (swapUV f) (swapWeight P) α = swapUV (milnorW1Tilde f P α) := by
  calc milnorW2Tilde (swapUV f) (swapWeight P) α
    _ = swapUV (swapUV (milnorW2Tilde (swapUV f) (swapWeight P) α)) := (swapUV_swapUV _).symm
    _ = swapUV (milnorW1Tilde (swapUV (swapUV f)) (swapWeight (swapWeight P)) α) := by
        rw [milnorW1Tilde_swapUV]
    _ = swapUV (milnorW1Tilde f P α) := by rw [swapUV_swapUV, swapWeight_swapWeight]

private theorem homogPart_faceFunction_of_le (P : WeightVec) {d : ℕ} {g : MixedPolynomial}
    (hle : (d : WithTop ℕ) ≤ minRadialDeg P g) :
    homogPart P d (faceFunction P g) = homogPart P d g := by
  by_cases hg : g = 0
  · simp [hg]
  · rw [minRadialDeg_of_ne_zero hg] at hle
    have hle' : d ≤ minRadialDegNat P g := by exact_mod_cast hle
    rcases eq_or_lt_of_le hle' with rfl | hlt
    · rw [faceFunction_eq_homogPart, homogPart_homogPart]; simp
    · have hlt' : (d : WithTop ℕ) < minRadialDeg P g := by
        rw [minRadialDeg_of_ne_zero hg]; exact_mod_cast hlt
      rw [homogPart_eq_zero_of_lt (by rwa [minRadialDeg_faceFunction]),
        homogPart_eq_zero_of_lt hlt']

/-- Untruncated homogeneous-part formula for `milnorW1Tilde`. -/
theorem milnorW1Tilde_eq_untruncated (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW1Tilde f P α =
      MvPolynomial.C Complex.I *
        homogPart P (milnorD1Nat P f)
          (MvPolynomial.C α * conjMixed (pderivU f) - MvPolynomial.C (conj α) * pderivUbar f) := by
  by_cases htop : milnorD1 P f = ⊤
  · obtain ⟨hu, hub⟩ := milnorD1_eq_top_iff.mp htop; simp [milnorW1Tilde, hu, hub]
  · have hcoe := coe_milnorD1Nat_of_ne_top htop
    have hle1 : (milnorD1Nat P f : WithTop ℕ) ≤ minRadialDeg P (conjMixed (pderivU f)) := by
      rw [hcoe, minRadialDeg_conjMixed, milnorD1]; exact min_le_left _ _
    have hle2 : (milnorD1Nat P f : WithTop ℕ) ≤ minRadialDeg P (pderivUbar f) := by
      rw [hcoe, milnorD1]; exact min_le_right _ _
    rw [milnorW1Tilde, homogPart_sub, homogPart_C_mul, homogPart_C_mul,
      homogPart_faceFunction_of_le P hle1, homogPart_faceFunction_of_le P hle2,
      ← homogPart_C_mul, ← homogPart_C_mul, ← homogPart_sub]

/-- Untruncated homogeneous-part formula for `milnorW2Tilde`. -/
theorem milnorW2Tilde_eq_untruncated (f : MixedPolynomial) (P : WeightVec) (α : ℂ) :
    milnorW2Tilde f P α =
      MvPolynomial.C Complex.I *
        homogPart P (milnorD2Nat P f)
          (MvPolynomial.C α * conjMixed (pderivV f) - MvPolynomial.C (conj α) * pderivVbar f) := by
  simpa [← homogPart_swapUV] using
    congrArg swapUV (milnorW1Tilde_eq_untruncated (swapUV f) (swapWeight P) α)

/-- Whenever $f_P$ depends on $u$ or $\bar{u}$, $d_1 = d(P; f) - p_1$ and $\widetilde{w_1} = w_1$.
-/
theorem milnorW1Tilde_eq_milnorW1_of_pderiv_ne_zero {f : MixedPolynomial} {P : WeightVec}
    (hne : pderivU (faceFunction P f) ≠ 0 ∨ pderivUbar (faceFunction P f) ≠ 0) (α : ℂ) :
    P.p1 ≤ minRadialDegNat P f ∧
      milnorD1 P f = ((minRadialDegNat P f - P.p1 : ℕ) : WithTop ℕ) ∧
      milnorD1Nat P f = minRadialDegNat P f - P.p1 ∧
      milnorW1Tilde f P α = milnorW1 f P α := by
  have hf : f ≠ 0 := by rintro rfl; simp at hne
  have hbound0 := minRadialDeg_le_pderiv_add P 0 f
  have hbound1 := minRadialDeg_le_pderiv_add P 1 f
  simp only [varWeight_zero, ← pderivU_def, minRadialDeg_of_ne_zero hf] at hbound0
  simp only [varWeight_one, ← pderivUbar_def, minRadialDeg_of_ne_zero hf] at hbound1
  have heq_min : milnorD1 P f + (P.p1 : WithTop ℕ) = (minRadialDegNat P f : WithTop ℕ) := by
    apply le_antisymm
    · rcases hne with hu | hub
      · rw [pderivU_def] at hu
        have h := (pderiv_faceFunction_ne_zero_iff (P := P) (i := 0) hf).mp hu
        simp only [varWeight_zero, ← pderivU_def, minRadialDeg_of_ne_zero hf] at h
        calc milnorD1 P f + (P.p1 : WithTop ℕ)
          _ ≤ minRadialDeg P (pderivU f) + (P.p1 : WithTop ℕ) := by
            rw [milnorD1]; gcongr; exact min_le_left _ _
          _ = (minRadialDegNat P f : WithTop ℕ) := h
      · rw [pderivUbar_def] at hub
        have h := (pderiv_faceFunction_ne_zero_iff (P := P) (i := 1) hf).mp hub
        simp only [varWeight_one, ← pderivUbar_def, minRadialDeg_of_ne_zero hf] at h
        calc milnorD1 P f + (P.p1 : WithTop ℕ)
          _ ≤ minRadialDeg P (pderivUbar f) + (P.p1 : WithTop ℕ) := by
            rw [milnorD1]; gcongr; exact min_le_right _ _
          _ = (minRadialDegNat P f : WithTop ℕ) := h
    · rcases le_total (minRadialDeg P (pderivU f)) (minRadialDeg P (pderivUbar f)) with h | h
      · rwa [milnorD1, min_eq_left h]
      · rwa [milnorD1, min_eq_right h]
  have hntop : milnorD1 P f ≠ ⊤ := fun ht ↦ by
    rw [ht, WithTop.top_add] at heq_min; exact WithTop.top_ne_coe heq_min
  rw [← coe_milnorD1Nat_of_ne_top hntop, ← Nat.cast_add] at heq_min
  have hnat : milnorD1Nat P f + P.p1 = minRadialDegNat P f := by exact_mod_cast heq_min
  have hle : P.p1 ≤ minRadialDegNat P f := by omega
  have hd1_nat : milnorD1Nat P f = minRadialDegNat P f - P.p1 := by omega
  refine ⟨hle, by rw [← coe_milnorD1Nat_of_ne_top hntop, hd1_nat], hd1_nat, ?_⟩
  rw [milnorW1Tilde, hd1_nat, milnorW1, ite_eq_left hle]

/-- Whenever $f_P$ depends on $v$ or $\bar{v}$, $d_2 = d(P; f) - p_2$ and $\widetilde{w_2} = w_2$.
-/
theorem milnorW2Tilde_eq_milnorW2_of_pderiv_ne_zero {f : MixedPolynomial} {P : WeightVec}
    (hne : pderivV (faceFunction P f) ≠ 0 ∨ pderivVbar (faceFunction P f) ≠ 0) (α : ℂ) :
    P.p2 ≤ minRadialDegNat P f ∧
      milnorD2 P f = ((minRadialDegNat P f - P.p2 : ℕ) : WithTop ℕ) ∧
      milnorD2Nat P f = minRadialDegNat P f - P.p2 ∧
      milnorW2Tilde f P α = milnorW2 f P α := by
  have hne' : pderivU (faceFunction (swapWeight P) (swapUV f)) ≠ 0 ∨
      pderivUbar (faceFunction (swapWeight P) (swapUV f)) ≠ 0 := by
    simpa [faceFunction_swapUV] using hne
  obtain ⟨h1, h2, h3, h4⟩ := milnorW1Tilde_eq_milnorW1_of_pderiv_ne_zero hne' α
  refine ⟨by simpa using h1, ?_, ?_, by simpa using congrArg swapUV h4⟩
  · simpa [milnorD1, milnorD2] using h2
  · simpa [milnorD1Nat, milnorD2Nat, milnorD1, milnorD2] using h3

theorem evalMixed_milnorW1_eq_zero_of_milnorW1Tilde {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (h : evalMixed (milnorW1Tilde f P α) z = 0) :
    evalMixed (milnorW1 f P α) z = 0 := by
  by_cases hne : pderivU (faceFunction P f) ≠ 0 ∨ pderivUbar (faceFunction P f) ≠ 0
  · rwa [← (milnorW1Tilde_eq_milnorW1_of_pderiv_ne_zero hne α).2.2.2]
  · push Not at hne; rw [milnorW1_eq_pderiv_faceFunction, hne.1, hne.2]; simp

theorem evalMixed_milnorW2_eq_zero_of_milnorW2Tilde {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (h : evalMixed (milnorW2Tilde f P α) z = 0) :
    evalMixed (milnorW2 f P α) z = 0 := by
  by_cases hne : pderivV (faceFunction P f) ≠ 0 ∨ pderivVbar (faceFunction P f) ≠ 0
  · rwa [← (milnorW2Tilde_eq_milnorW2_of_pderiv_ne_zero hne α).2.2.2]
  · push Not at hne; rw [milnorW2_eq_pderiv_faceFunction, hne.1, hne.2]; simp

/-- Every common zero of `milnorW1Tilde f P α` and `milnorW2Tilde f P α` ($\alpha \neq 0$) lies in
$\Sigma_{f_P}$. -/
theorem mem_singularSet_faceFunction_of_milnorWTilde_eq_zero {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (hα : α ≠ 0)
    (hw1 : evalMixed (milnorW1Tilde f P α) z = 0) (hw2 : evalMixed (milnorW2Tilde f P α) z = 0) :
    z ∈ singularSet (faceFunction P f) :=
  mem_singularSet_faceFunction_of_milnorW_eq_zero hα
    (evalMixed_milnorW1_eq_zero_of_milnorW1Tilde hw1)
    (evalMixed_milnorW2_eq_zero_of_milnorW2Tilde hw2)

/-- Exact degree and homogeneous-part formula for `milnorD1 P f` and `milnorW1Tilde f P α` when
$(1, n) \in \Delta(P_1; f) \cap \mathrm{supp}(f)$ and $P.\mathrm{slope} >
(\mathrm{firstWeight}\ f).\mathrm{slope}$. -/
theorem milnorD1_and_milnorW1Tilde_of_one_mem_faceSupport_firstWeight {f : MixedPolynomial}
    {n : ℕ} (h1n : (1, n) ∈ faceSupport (firstWeight f) f) {P : WeightVec}
    (hgt : (firstWeight f).slope < P.slope) (α : ℂ) :
    milnorD1 P f = ((P.p2 * n : ℕ) : WithTop ℕ) ∧
      milnorD1Nat P f = P.p2 * n ∧
      milnorW1Tilde f P α =
        MvPolynomial.C Complex.I *
          (MvPolynomial.C α * conjMixed (restrictUZero (pderivU (faceFunction (firstWeight f) f))) -
            MvPolynomial.C (conj α) *
              restrictUZero (pderivUbar (faceFunction (firstWeight f) f))) := by
  set P₁ := firstWeight f
  have hsl : P₁.p1 * P.p2 < P.p1 * P₁.p2 := WeightVec.slope_lt_iff.mp hgt
  have h1n_rad : (1, n) ∈ radialSupport f := (mem_faceSupport_iff.mp h1n).1
  have h1n_deg : radialWeight P₁ (1, n) = minRadialDegNat P₁ f := (mem_faceSupport_iff.mp h1n).2
  have hmin_w {w : ℕ × ℕ} (hw : w ∈ radialSupport f) (hw1 : 1 ≤ w.1) :
      radialWeight P (1, n) ≤ radialWeight P w ∧
        (radialWeight P w = radialWeight P (1, n) ↔ w = (1, n)) := by
    have hP₁_le : radialWeight P₁ (1, n) ≤ radialWeight P₁ w :=
      (mem_faceSupport_iff_forall_le.mp h1n).2 w hw
    simp only [radialWeight_def] at hP₁_le ⊢
    have hp2_pos := P₁.hp2; have hP_pos := P.hp2
    have hge : P.p1 * 1 + P.p2 * n ≤ P.p1 * w.1 + P.p2 * w.2 := by
      zify at hP₁_le hsl hw1 hp2_pos hP_pos ⊢; nlinarith
    refine ⟨hge, ⟨fun heq ↦ ?_, fun heq ↦ by rw [heq]⟩⟩
    have hw1_eq : w.1 = 1 := by zify at hP₁_le hsl hw1 hp2_pos hP_pos heq ⊢; nlinarith
    exact Prod.ext hw1_eq (by rw [hw1_eq] at heq; nlinarith)
  have hp_bound (i : Fin 4) (hi : i = 0 ∨ i = 1) :
      ((P.p2 * n : ℕ) : WithTop ℕ) ≤ minRadialDeg P (MvPolynomial.pderiv i f) ∧
        homogPart P (P.p2 * n) (MvPolynomial.pderiv i f) =
          restrictUZero (MvPolynomial.pderiv i (faceFunction P₁ f)) := by
    have hadd_fst (m : Fin 4 →₀ ℕ) : (radialExp (m + Finsupp.single i 1)).1 = m 0 + m 1 + 1 := by
      rcases hi with rfl | rfl <;> simp [radialExp_fst]
    have hadd_deg (m : Fin 4 →₀ ℕ) :
        monomialRadialDeg P (m + Finsupp.single i 1) = monomialRadialDeg P m + P.p1 := by
      rw [monomialRadialDeg_add, monomialRadialDeg_single, one_mul]
      rcases hi with rfl | rfl <;> simp
    constructor
    · rw [minRadialDeg_def]; refine Finset.le_inf fun w' hw' ↦ ?_
      obtain ⟨m, hm, rfl⟩ := mem_radialSupport_iff.mp hw'
      rw [MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv] at hm
      have hmf := MvPolynomial.mem_support_iff.mpr (left_ne_zero_of_mul hm)
      have hle := (hmin_w (mem_radialSupport_iff.mpr ⟨_, hmf, rfl⟩) (by rw [hadd_fst]; omega)).1
      rw [← monomialRadialDeg_def P (m + Finsupp.single i 1), hadd_deg, radialWeight_def] at hle
      dsimp at hle
      rw [← monomialRadialDeg_def]; exact_mod_cast (by omega : P.p2 * n ≤ monomialRadialDeg P m)
    · ext m; rw [coeff_homogPart, coeff_restrictUZero, MvPolynomial.coeff_pderiv,
        MvPolynomial.coeff_pderiv, coeff_faceFunction]
      by_cases hmf : m + Finsupp.single i 1 ∈ f.support
      · obtain ⟨_, heq_iff⟩ := hmin_w (mem_radialSupport_iff.mpr ⟨_, hmf, rfl⟩)
          (by rw [hadd_fst]; omega)
        have hdeg_iff : monomialRadialDeg P m = P.p2 * n ↔
            radialExp (m + Finsupp.single i 1) = (1, n) := by
          rw [← heq_iff, ← monomialRadialDeg_def P (m + Finsupp.single i 1), hadd_deg,
            radialWeight_def]
          dsimp; omega
        by_cases hm0 : m 0 = 0 ∧ m 1 = 0
        · rw [ite_eq_left hm0]
          have hf1 : (radialExp (m + Finsupp.single i 1)).1 = 1 := by
            rw [hadd_fst, hm0.1, hm0.2]
          have hexp_iff : radialExp (m + Finsupp.single i 1) = (1, n) ↔
              monomialRadialDeg P₁ (m + Finsupp.single i 1) = minRadialDegNat P₁ f := by
            rw [← h1n_deg, monomialRadialDeg_def, radialWeight_def, radialWeight_def, hf1]
            have hp2 := P₁.hp2
            exact ⟨fun he ↦ by rw [he], fun he ↦ Prod.ext hf1 (by nlinarith)⟩
          have hboth := hdeg_iff.trans hexp_iff
          by_cases hd : monomialRadialDeg P m = P.p2 * n
          · rw [ite_eq_left hd, ite_eq_left (hboth.mp hd)]
          · rw [ite_eq_right hd, ite_eq_right (hboth.not.mp hd), zero_mul]
        · have hnot : radialExp (m + Finsupp.single i 1) ≠ (1, n) := fun he ↦ hm0 <| by
            have := congrArg Prod.fst he; rw [hadd_fst] at this; omega
          rw [ite_eq_right (hdeg_iff.not.mpr hnot), ite_eq_right hm0]
      · have hc0 : f.coeff (m + Finsupp.single i 1) = 0 := by
          rwa [MvPolynomial.mem_support_iff, not_not] at hmf
        split_ifs <;> simp [hc0]
  obtain ⟨h0_le, h0_eq⟩ := hp_bound 0 (Or.inl rfl)
  obtain ⟨h1_le, h1_eq⟩ := hp_bound 1 (Or.inr rfl)
  simp only [← pderivU_def] at h0_le h0_eq; simp only [← pderivUbar_def] at h1_le h1_eq
  have hd1_eq : milnorD1 P f = ((P.p2 * n : ℕ) : WithTop ℕ) := by
    apply le_antisymm _ (le_min h0_le h1_le)
    obtain ⟨m, hm, hexp⟩ := mem_radialSupport_iff.mp h1n_rad
    have hm1 : m 0 + m 1 = 1 := by simpa [radialExp_fst] using congrArg Prod.fst hexp
    rcases (by omega : m 0 ≠ 0 ∨ m 1 ≠ 0) with ha | hb
    · set m' := m - Finsupp.single 0 1
      have hm_eq : m = m' + Finsupp.single 0 1 := (Finsupp.sub_add_single_one_cancel ha).symm
      have hm'_supp : m' ∈ (pderivU f).support := by
        rw [pderivU_def, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, ← hm_eq]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _)
      have hdeg_m' : monomialRadialDeg P m' = P.p2 * n := by
        have h1 : monomialRadialDeg P m = P.p1 + P.p2 * n := by
          rw [monomialRadialDeg_def, hexp, radialWeight_def]; ring
        rw [hm_eq, monomialRadialDeg_add, monomialRadialDeg_single, one_mul, varWeight_zero] at h1
        omega
      exact le_trans (min_le_left _ _) (hdeg_m' ▸ minRadialDeg_le_of_mem_support hm'_supp)
    · set m' := m - Finsupp.single 1 1
      have hm_eq : m = m' + Finsupp.single 1 1 := (Finsupp.sub_add_single_one_cancel hb).symm
      have hm'_supp : m' ∈ (pderivUbar f).support := by
        rw [pderivUbar_def, MvPolynomial.mem_support_iff, MvPolynomial.coeff_pderiv, ← hm_eq]
        exact mul_ne_zero (MvPolynomial.mem_support_iff.mp hm) (Nat.cast_add_one_ne_zero _)
      have hdeg_m' : monomialRadialDeg P m' = P.p2 * n := by
        have h1 : monomialRadialDeg P m = P.p1 + P.p2 * n := by
          rw [monomialRadialDeg_def, hexp, radialWeight_def]; ring
        rw [hm_eq, monomialRadialDeg_add, monomialRadialDeg_single, one_mul, varWeight_one] at h1
        omega
      exact le_trans (min_le_right _ _) (hdeg_m' ▸ minRadialDeg_le_of_mem_support hm'_supp)
  have hd1_nat : milnorD1Nat P f = P.p2 * n := by rw [milnorD1Nat, hd1_eq]; rfl
  refine ⟨hd1_eq, hd1_nat, ?_⟩
  rw [milnorW1Tilde_eq_untruncated, hd1_nat, homogPart_sub, homogPart_C_mul, homogPart_C_mul,
    homogPart_conjMixed, h0_eq, h1_eq]

/-- Symmetric counterpart of `milnorD1_and_milnorW1Tilde_of_one_mem_faceSupport_firstWeight`. -/
theorem milnorD2_and_milnorW2Tilde_of_one_mem_faceSupport_lastWeight {f : MixedPolynomial}
    {n : ℕ} (hn1 : (n, 1) ∈ faceSupport (lastWeight f) f) {P : WeightVec}
    (hlt : P.slope < (lastWeight f).slope) (α : ℂ) :
    milnorD2 P f = ((P.p1 * n : ℕ) : WithTop ℕ) ∧
      milnorD2Nat P f = P.p1 * n ∧
      milnorW2Tilde f P α =
        MvPolynomial.C Complex.I *
          (MvPolynomial.C α * conjMixed (restrictVZero (pderivV (faceFunction (lastWeight f) f))) -
            MvPolynomial.C (conj α) *
              restrictVZero (pderivVbar (faceFunction (lastWeight f) f))) := by
  have h1n : (1, n) ∈ faceSupport (firstWeight (swapUV f)) (swapUV f) := by
    rw [firstWeight_swapUV, faceSupport_swapUV]; exact Finset.mem_image.mpr ⟨(n, 1), hn1, rfl⟩
  have hgt : (firstWeight (swapUV f)).slope < (swapWeight P).slope := by
    rw [firstWeight_swapUV, swapWeight_slope_lt_iff]; exact hlt
  obtain ⟨hd1, hd1_nat, hw1⟩ :=
    milnorD1_and_milnorW1Tilde_of_one_mem_faceSupport_firstWeight h1n hgt α
  exact ⟨by simpa [milnorD1, milnorD2] using hd1,
    by simpa [milnorD1Nat, milnorD2Nat, milnorD1, milnorD2] using hd1_nat,
    by simpa [firstWeight_swapUV, faceFunction_swapUV] using congrArg swapUV hw1⟩

/-- Unconditional $v$-convenient critical-point criterion for $(\widetilde{w_1}, \widetilde{w_2})$.
-/
theorem mem_singularSet_firstWeight_of_milnorWTilde_eq_zero {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (hv : IsVConvenient f)
    (hgt : (firstWeight f).slope < P.slope) (hα : α ≠ 0)
    (hw1 : evalMixed (milnorW1Tilde f P α) z = 0)
    (hw2 : evalMixed (milnorW2Tilde f P α) z = 0) :
    mkC2 0 (z 1) ∈ singularSet (faceFunction (firstWeight f) f) := by
  by_cases hno1 : ∀ n : ℕ, (1, n) ∉ faceSupport (firstWeight f) f
  · exact mem_singularSet_firstWeight_of_milnorW_eq_zero hv hno1 hgt hα
      (evalMixed_milnorW1_eq_zero_of_milnorW1Tilde hw1)
      (evalMixed_milnorW2_eq_zero_of_milnorW2Tilde hw2)
  · push Not at hno1; obtain ⟨n, h1n⟩ := hno1
    obtain ⟨_, _, hw1_eq⟩ := milnorD1_and_milnorW1Tilde_of_one_mem_faceSupport_firstWeight h1n hgt α
    rw [hw1_eq] at hw1
    have hw2' := evalMixed_milnorW2_eq_zero_of_milnorW2Tilde hw2
    rw [milnorW2_eq_pderiv_faceFunction, faceFunction_eq_extremeVertexLeft_of_slope_gt hgt,
      ← restrictUZero_faceFunction_firstWeight_eq hv, pderivV_restrictUZero,
      pderivVbar_restrictUZero] at hw2'
    simp only [evalMixed_mul, evalMixed_C, evalMixed_sub, evalMixed_conjMixed,
      evalMixed_restrictUZero, mul_eq_zero, Complex.I_ne_zero, false_or] at hw1 hw2'
    exact mem_singularSet_of_wirtinger_relations hα hw1 hw2'

/-- Symmetric unconditional $u$-convenient critical-point criterion for $(\widetilde{w_1},
\widetilde{w_2})$. -/
theorem mem_singularSet_lastWeight_of_milnorWTilde_eq_zero {f : MixedPolynomial} {P : WeightVec}
    {α : ℂ} {z : C2} (hu : IsUConvenient f)
    (hlt : P.slope < (lastWeight f).slope) (hα : α ≠ 0)
    (hw1 : evalMixed (milnorW1Tilde f P α) z = 0)
    (hw2 : evalMixed (milnorW2Tilde f P α) z = 0) :
    mkC2 (z 0) 0 ∈ singularSet (faceFunction (lastWeight f) f) := by
  have h := mem_singularSet_firstWeight_of_milnorWTilde_eq_zero (f := swapUV f) (P := swapWeight P)
    (z := swapC2 z) (isVConvenient_swapUV_iff.mpr hu)
    (by rw [firstWeight_swapUV, swapWeight_slope_lt_iff]; exact hlt) hα
    (by simpa using hw2) (by simpa using hw1)
  rwa [firstWeight_swapUV, faceFunction_swapUV, mem_singularSet_swapUV_iff, swapC2_mkC2,
    swapC2_one_coord] at h

end Papers.arxiv_2306_02905
