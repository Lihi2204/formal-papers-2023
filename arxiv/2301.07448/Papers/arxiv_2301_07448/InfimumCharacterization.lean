module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudipta Sarkar, Niraj K. Shukla, "A
   characterization of MG Dual frames using infimum cosine angle", arXiv:2301.07448 (v1),
   https://arxiv.org/abs/2301.07448. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_07448.ObliqueDuals
public import Papers.arxiv_2301_07448.ObliqueDualConstruction
public import Papers.arxiv_2301_07448.CounterexampleModels
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Infimum Cosine Angle Characterization of Oblique MG-Duals and Repaired Equivalence

Formalization of the infimum cosine angle characterization of oblique MG-duals, concrete
harmonic-analysis counterexamples refuting the unrestricted converses `(iv) → (iii)` and
`(iii) → (ii)` / `(iii) → (i)`, the sharp repaired four-way equivalence with uniform local frame
bounds and uniform essential positivity of local infimum cosine angles, and a non-degenerate
oblique MG-dual witness.

## Main declarations

* `Papers.«arxiv-2301.07448».padFamily`,
  `Papers.«arxiv-2301.07448».padFamily_def`,
  `Papers.«arxiv-2301.07448».padFamily_apply`,
  `Papers.«arxiv-2301.07448».rangeFunction_padFamily_ae`,
  `Papers.«arxiv-2301.07448».mgSpace_padFamily`: zero-padding to `Fin r`.
* `Papers.«arxiv-2301.07448».parsevalNormFun`,
  `Papers.«arxiv-2301.07448».parsevalNormFun_def`,
  `Papers.«arxiv-2301.07448».parsevalNormFun_apply`,
  `Papers.«arxiv-2301.07448».norm_parsevalNormFun_le_one`,
  `Papers.«arxiv-2301.07448».memLp_parsevalNormFun`,
  `Papers.«arxiv-2301.07448».parsevalNormFamily`,
  `Papers.«arxiv-2301.07448».coeFn_parsevalNormFamily_ae`,
  `Papers.«arxiv-2301.07448».rangeFunction_parsevalNormFamily_ae`,
  `Papers.«arxiv-2301.07448».mgSpace_parsevalNormFamily`,
  `Papers.«arxiv-2301.07448».isContinuousFrame_parsevalNormFamily`: Parseval Gram-normalized
  generator family.
* `Papers.«arxiv-2301.07448».IsAlternateMGDual.inner_reproducing`,
  `Papers.«arxiv-2301.07448».IsObliqueMGDual.inner_reproducing_left`,
  `Papers.«arxiv-2301.07448».IsObliqueMGDual.inner_reproducing_right`,
  `Papers.«arxiv-2301.07448».IsObliqueMGDual.weak_reproducing_iff`: integral reproducing formulas.
* `Papers.«arxiv-2301.07448».ObliqueMGDualExists`,
  `Papers.«arxiv-2301.07448».obliqueMGDualExists_def`,
  `Papers.«arxiv-2301.07448».obliqueMGDualExists_iff`,
  `Papers.«arxiv-2301.07448».obliqueMGDualExists_iff_continuousFrames_reproducing`,
  `Papers.«arxiv-2301.07448».LocalFramesReproducingExists`,
  `Papers.«arxiv-2301.07448».localFramesReproducingExists_def`,
  `Papers.«arxiv-2301.07448».localFramesReproducingExists_iff`,
  `Papers.«arxiv-2301.07448».UniformLocalFramesReproducingExists`,
  `Papers.«arxiv-2301.07448».uniformLocalFramesReproducingExists_def`,
  `Papers.«arxiv-2301.07448».uniformLocalFramesReproducingExists_iff`.
* `Papers.«arxiv-2301.07448».thm_1_3_i_iff_ii`,
  `Papers.«arxiv-2301.07448».thm_1_3_i_to_iii`,
  `Papers.«arxiv-2301.07448».thm_1_3_ii_to_iv`,
  `Papers.«arxiv-2301.07448».thm_1_3_iii_to_iv`,
  `Papers.«arxiv-2301.07448».thm_1_3_iv_not_to_iii`,
  `Papers.«arxiv-2301.07448».not_thm_1_3_iv_to_iii`,
  `Papers.«arxiv-2301.07448».thm_1_3_iii_not_to_ii`,
  `Papers.«arxiv-2301.07448».not_thm_1_3_iii_to_ii`,
  `Papers.«arxiv-2301.07448».thm_1_3_repaired_tfae`,
  `Papers.«arxiv-2301.07448».exists_nondegenerate_obliqueDual_witness`.

## Source correspondence & formalization notes

* `main.tex` (`arXiv:2301.07448v1`):
  - Theorem 1.3 (`\label{Result-I}`, `\label{GlobalOblique}`, `\label{LocalOblique}`, lines
    232–255 and proof lines 792–856): the true implications `(i) ↔ (ii)`, `(i) → (iii)`,
    `(ii) → (iv)`, and `(iii) → (iv)` are formalized in `thm_1_3_i_iff_ii`, `thm_1_3_i_to_iii`,
    `thm_1_3_ii_to_iv`, and `thm_1_3_iii_to_iv`.
  - Discrepancies: the unrestricted converses `(iv) → (iii)` and `(iii) → (ii)` / `(i)` in
    Theorem 1.3 fail even on `X = ℝ/ℤ` with Haar probability measure and `H = L²(ℤ \ ℝ)`, as
    proved by `thm_1_3_iv_not_to_iii` and `thm_1_3_iii_not_to_ii`. Adding uniform frame bounds
    and uniform a.e. angle positivity gives the exact four-way equivalence
    `thm_1_3_repaired_tfae`.
* Verified under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section
noncomputable section
namespace Papers.arxiv_2301_07448

open Filter MeasureTheory Set
open scoped ComplexOrder ENNReal InnerProductSpace Matrix MatrixOrder NNReal

section PaddingAndParseval

/-- Zero-pad an `ι`-indexed `L²` generator family to `Fin r` when `Fintype.card ι ≤ r`. -/
def padFamily {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H] {μX : Measure X}
    [Fintype ι] (A : ι → Lp H 2 μX) (r : ℕ) (hr : Fintype.card ι ≤ r) :
    Fin r → Lp H 2 μX :=
  Function.extend (fun i ↦ Fin.castLE hr (Fintype.equivFin ι i)) A 0

/-- Definitional characterization of `padFamily`. -/
theorem padFamily_def {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    {μX : Measure X} [Fintype ι] (A : ι → Lp H 2 μX) (r : ℕ) (hr : Fintype.card ι ≤ r) :
    padFamily A r hr =
      Function.extend (fun i ↦ Fin.castLE hr (Fintype.equivFin ι i)) A 0 := by
  rfl

/-- Pointwise evaluation formula for `padFamily`. -/
@[simp, grind =]
theorem padFamily_apply {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    {μX : Measure X} [Fintype ι] (A : ι → Lp H 2 μX) (r : ℕ) (hr : Fintype.card ι ≤ r)
    (k : Fin r) :
    padFamily A r hr k =
      if hk : (k : ℕ) < Fintype.card ι then A ((Fintype.equivFin ι).symm ⟨k, hk⟩) else 0 := by
  let e : ι → Fin r := fun i ↦ Fin.castLE hr (Fintype.equivFin ι i)
  have he : Function.Injective e :=
    (Fin.castLE_injective hr).comp (Fintype.equivFin ι).injective
  rw [padFamily_def]
  split_ifs with hk
  · have hke : e ((Fintype.equivFin ι).symm ⟨k, hk⟩) = k := by
      ext
      simp [e]
    conv_lhs => rw [← hke]
    exact he.extend_apply A 0 _
  · refine Function.extend_apply' A (0 : Fin r → Lp H 2 μX) k ?_
    rintro ⟨i, rfl⟩
    exact hk (Fin.isLt (Fintype.equivFin ι i))

/-- Zero-padding preserves pointwise range functions almost everywhere. -/
theorem rangeFunction_padFamily_ae {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] (A : ι → Lp H 2 μX) (r : ℕ)
    (hr : Fintype.card ι ≤ r) :
    ∀ᵐ x ∂μX, rangeFunction (padFamily A r hr) x = rangeFunction A x := by
  filter_upwards [Lp.coeFn_zero H 2 μX] with x hx0
  refine le_antisymm ?_ ?_
  · rw [rangeFunction_def, Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    dsimp only
    rw [padFamily_apply]
    split_ifs with hk
    · exact generator_mem_rangeFunction A x _
    · rw [hx0, Pi.zero_apply]
      exact Submodule.zero_mem _
  · rw [rangeFunction_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    let k : Fin r := ⟨(Fintype.equivFin ι i).1, (Fintype.equivFin ι i).2.trans_le hr⟩
    have hk : (k : ℕ) < Fintype.card ι := (Fintype.equivFin ι i).2
    have hEq : padFamily A r hr k = A i := by
      rw [padFamily_apply]
      split_ifs
      simp [k]
    dsimp only
    rw [← hEq]
    exact generator_mem_rangeFunction (padFamily A r hr) x k

/-- Zero-padding preserves the generated multiplication-invariant subspace `mgSpace g A`. -/
theorem mgSpace_padFamily {X M H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] (g : M → Lp ℂ ∞ μX)
    (A : ι → Lp H 2 μX) (r : ℕ) (hr : Fintype.card ι ≤ r) :
    mgSpace g (padFamily A r hr) = mgSpace g A := by
  rw [mgSpace_def, mgSpace_def]
  congr 1
  refine le_antisymm (Submodule.span_le.2 ?_) (Submodule.span_le.2 ?_)
  · rintro _ ⟨⟨s, k⟩, rfl⟩
    rw [mgSystem_apply, padFamily_apply]
    split_ifs with hk
    · refine Submodule.subset_span ⟨(s, (Fintype.equivFin ι).symm ⟨k, hk⟩), ?_⟩
      rw [mgSystem_apply]
    · rw [map_zero]
      exact Submodule.zero_mem _
  · rintro _ ⟨⟨s, i⟩, rfl⟩
    let k : Fin r := ⟨(Fintype.equivFin ι i).1, (Fintype.equivFin ι i).2.trans_le hr⟩
    have hk : (k : ℕ) < Fintype.card ι := (Fintype.equivFin ι i).2
    refine Submodule.subset_span ⟨(s, k), ?_⟩
    rw [mgSystem_apply, mgSystem_apply, padFamily_apply]
    dsimp only
    split_ifs
    simp [k]

/-- Pointwise Parseval Gram-normalized generator function
`x ↦ ∑ j, star ((G_C(x)⁺)^{1/2}_{i, j}) • C_j(x)`. -/
def parsevalNormFun {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (i : ι) (x : X) : H :=
  ∑ j : ι, star (CFC.sqrt (gramMatrix C x).hermitianPseudoInverse i j) • (C j : X → H) x

/-- Definitional characterization of `parsevalNormFun`. -/
theorem parsevalNormFun_def {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (i : ι) :
    parsevalNormFun C i = fun x ↦
      ∑ j : ι, star (CFC.sqrt (gramMatrix C x).hermitianPseudoInverse i j) • (C j : X → H) x := by
  rfl

/-- Evaluation formula for `parsevalNormFun`. -/
@[simp, grind =]
theorem parsevalNormFun_apply {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (i : ι) (x : X) :
    parsevalNormFun C i x =
      ∑ j : ι, star (CFC.sqrt (gramMatrix C x).hermitianPseudoInverse i j) • (C j : X → H) x := by
  rfl

private lemma posSemidef_gramMatrix {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Finite ι] (C : ι → Lp H 2 μX) (x : X) :
    (gramMatrix C x).PosSemidef := by
  have h : gramMatrix C x = Matrix.gram ℂ fun i ↦ (C i : X → H) x :=
    Matrix.ext fun i j ↦ by simp [Matrix.gram]
  rw [h]
  exact Matrix.posSemidef_gram ℂ fun i ↦ (C i : X → H) x

private lemma parsevalNormFun_eq_localSynthesis {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (i : ι) (x : X) :
    parsevalNormFun C i x = localSynthesis C x
      ((CFC.sqrt (gramMatrix C x).hermitianPseudoInverse).toEuclideanLin
        (EuclideanSpace.single i 1)) := by
  let Q := CFC.sqrt (gramMatrix C x).hermitianPseudoInverse
  have hQ_herm : Q.IsHermitian :=
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)).isHermitian
  rw [parsevalNormFun_apply, localSynthesis_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  have hj : Q.toEuclideanLin (EuclideanSpace.single i 1) j = star (Q i j) := by
    rw [← Matrix.toEuclideanCLM_apply, Matrix.toEuclideanCLM_apply_apply]
    have hsum : (∑ k : ι, Q j k * (EuclideanSpace.single i (1 : ℂ)) k) = Q j i := by
      simp [PiLp.single_apply]
    rw [hsum]
    exact (congrFun (congrFun hQ_herm.eq j) i).symm
  rw [hj]

private lemma sum_inner_sq_parsevalNormFun {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (x : X) {u : H} (hu : u ∈ rangeFunction C x) :
    ∑ i : ι, ‖⟪parsevalNormFun C i x, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 := by
  let G := gramMatrix C x
  let Q := CFC.sqrt G.hermitianPseudoInverse
  have hG_psd : G.PosSemidef := posSemidef_gramMatrix C x
  have hG_herm : G.IsHermitian := hG_psd.isHermitian
  have hGpinv_psd : G.hermitianPseudoInverse.PosSemidef :=
    Matrix.posSemidef_hermitianPseudoInverse hG_psd
  have hQ_psd : Q.PosSemidef := Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg _)
  have hQ_symm : Q.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hQ_psd.isHermitian
  have hG_symm : G.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hG_herm
  have hQQ : Q * Q = G.hermitianPseudoInverse := CFC.sqrt_mul_sqrt_self _ hGpinv_psd.nonneg
  have hGGG : G * G.hermitianPseudoInverse * G = G :=
    Matrix.mul_hermitianPseudoInverse_mul hG_herm
  obtain ⟨c, hc⟩ : u ∈ LinearMap.range (localSynthesis C x).toLinearMap := by
    rwa [localSynthesis_toLinearMap, TauCeti.range_synthesisMap, ← rangeFunction_def]
  change localSynthesis C x c = u at hc
  have hana_u : localAnalysis C x u = G.toEuclideanLin c := by
    rw [← hc, ← gramOp_eq_toEuclideanLin, gramOp_def]
    rfl
  have hcoord : ∀ i : ι,
      ⟪parsevalNormFun C i x, u⟫_ℂ = Q.toEuclideanLin (localAnalysis C x u) i :=
    fun i ↦ by
      rw [parsevalNormFun_eq_localSynthesis, inner_localSynthesis_left,
        hQ_symm (EuclideanSpace.single i 1) (localAnalysis C x u), PiLp.inner_apply]
      simp [PiLp.single_apply]
  have hsum_norm : ∑ i : ι, ‖⟪parsevalNormFun C i x, u⟫_ℂ‖ ^ 2 =
      ‖Q.toEuclideanLin (G.toEuclideanLin c)‖ ^ 2 := by
    simp_rw [hcoord, hana_u, EuclideanSpace.norm_sq_eq]
  have hℂ : ⟪Q.toEuclideanLin (G.toEuclideanLin c), Q.toEuclideanLin (G.toEuclideanLin c)⟫_ℂ =
      ⟪localSynthesis C x c, localSynthesis C x c⟫_ℂ := by
    calc ⟪Q.toEuclideanLin (G.toEuclideanLin c), Q.toEuclideanLin (G.toEuclideanLin c)⟫_ℂ
        = ⟪G.toEuclideanLin c, Q.toEuclideanLin (Q.toEuclideanLin (G.toEuclideanLin c))⟫_ℂ :=
            hQ_symm _ _
      _ = ⟪G.toEuclideanLin c, (Q * Q).toEuclideanLin (G.toEuclideanLin c)⟫_ℂ := by
            rw [Matrix.toLpLin_mul_same]; rfl
      _ = ⟪G.toEuclideanLin c,
            G.hermitianPseudoInverse.toEuclideanLin (G.toEuclideanLin c)⟫_ℂ := by
            rw [hQQ]
      _ = ⟪c, G.toEuclideanLin
              (G.hermitianPseudoInverse.toEuclideanLin (G.toEuclideanLin c))⟫_ℂ :=
            hG_symm _ _
      _ = ⟪c, (G * G.hermitianPseudoInverse * G).toEuclideanLin c⟫_ℂ := by
            simp only [Matrix.toLpLin_mul_same, LinearMap.comp_apply]
      _ = ⟪c, G.toEuclideanLin c⟫_ℂ := by rw [hGGG]
      _ = ⟪c, localAnalysis C x (localSynthesis C x c)⟫_ℂ := by rw [← hana_u, hc]
      _ = ⟪localSynthesis C x c, localSynthesis C x c⟫_ℂ :=
            (inner_localSynthesis_left C x c _).symm
  rw [hsum_norm, ← inner_self_eq_norm_sq (𝕜 := ℂ) (Q.toEuclideanLin (G.toEuclideanLin c)),
    hℂ, inner_self_eq_norm_sq (𝕜 := ℂ), hc]

/-- Every pointwise Parseval Gram-normalized generator satisfies `‖parsevalNormFun C i x‖ ≤ 1`
everywhere. -/
theorem norm_parsevalNormFun_le_one {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (i : ι) (x : X) :
    ‖parsevalNormFun C i x‖ ≤ 1 := by
  let u := parsevalNormFun C i x
  have hu : u ∈ rangeFunction C x := by
    dsimp only [u]
    rw [parsevalNormFun_apply]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction C x j)
  have hsum := sum_inner_sq_parsevalNormFun C x hu
  have hsingle : ‖⟪u, u⟫_ℂ‖ ^ 2 ≤ ‖u‖ ^ 2 := by
    calc ‖⟪u, u⟫_ℂ‖ ^ 2
        = ‖⟪parsevalNormFun C i x, u⟫_ℂ‖ ^ 2 := rfl
      _ ≤ ∑ j : ι, ‖⟪parsevalNormFun C j x, u⟫_ℂ‖ ^ 2 :=
            Finset.single_le_sum (f := fun j ↦ ‖⟪parsevalNormFun C j x, u⟫_ℂ‖ ^ 2)
              (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ i)
      _ = ‖u‖ ^ 2 := hsum
  have hnorm_in : ‖⟪u, u⟫_ℂ‖ = ‖u‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) u, norm_pow, RCLike.norm_ofReal,
      abs_of_nonneg (norm_nonneg u)]
  rw [hnorm_in] at hsingle
  by_contra! hgt
  have h1 : 1 < ‖u‖ ^ 2 := by nlinarith
  have h2 : ‖u‖ ^ 2 < (‖u‖ ^ 2) ^ 2 := by nlinarith
  exact h2.not_ge hsingle

/-- On a finite measure space, each `parsevalNormFun C i` belongs to `Lp H 2 μX`. -/
theorem memLp_parsevalNormFun {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [IsFiniteMeasure μX] [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (i : ι) :
    MemLp (parsevalNormFun C i) 2 μX := by
  have hm_gram : Measurable (fun x : X ↦ gramMatrix C x) :=
    Matrix.measurable_iff.2 fun a b ↦ by
      simp_rw [gramMatrix_apply]
      exact ((Lp.stronglyMeasurable (C a)).inner (Lp.stronglyMeasurable (C b))).measurable
  have hm_Q : Measurable (fun x : X ↦ CFC.sqrt (gramMatrix C x).hermitianPseudoInverse) :=
    Matrix.measurable_cfc_sqrt.comp (Matrix.measurable_hermitianPseudoInverse.comp hm_gram)
  have hasm : StronglyMeasurable (parsevalNormFun C i) := by
    rw [parsevalNormFun_def]
    exact Finset.stronglyMeasurable_fun_sum Finset.univ fun j _ ↦
      ((continuous_star.measurable.comp
        (hm_Q.eval_matrix (i := i) (j := j))).stronglyMeasurable).smul
        (Lp.stronglyMeasurable (C j))
  exact MemLp.of_bound hasm.aestronglyMeasurable 1
    (Eventually.of_forall (norm_parsevalNormFun_le_one C i))

/-- The `Lp H 2 μX` family obtained by fiberwise Parseval Gram normalization of `C`. -/
def parsevalNormFamily {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [IsFiniteMeasure μX] [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) : ι → Lp H 2 μX :=
  fun i ↦ (memLp_parsevalNormFun C i).toLp (parsevalNormFun C i)

/-- Almost-everywhere equality between `(parsevalNormFamily C i : X → H)` and
`parsevalNormFun C i`. -/
theorem coeFn_parsevalNormFamily_ae {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [IsFiniteMeasure μX] [Fintype ι] [DecidableEq ι]
    (C : ι → Lp H 2 μX) (i : ι) :
    (parsevalNormFamily C i : X → H) =ᵐ[μX] parsevalNormFun C i :=
  (memLp_parsevalNormFun C i).coeFn_toLp

/-- Fiberwise Parseval Gram normalization preserves `rangeFunction` almost everywhere. -/
theorem rangeFunction_parsevalNormFamily_ae {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [IsFiniteMeasure μX]
    [Fintype ι] [DecidableEq ι] (C : ι → Lp H 2 μX) :
    ∀ᵐ x ∂μX, rangeFunction (parsevalNormFamily C) x = rangeFunction C x := by
  filter_upwards [ae_all_iff.2 (coeFn_parsevalNormFamily_ae C)] with x hxEq
  have hle : rangeFunction (parsevalNormFamily C) x ≤ rangeFunction C x := by
    rw [rangeFunction_def, Submodule.span_le]
    rintro _ ⟨i, rfl⟩
    dsimp only
    rw [hxEq i, parsevalNormFun_apply]
    exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction C x j)
  refine le_antisymm hle fun u hu ↦ ?_
  let V := rangeFunction (parsevalNormFamily C) x
  let w := u - V.starProjection u
  have hw_C : w ∈ rangeFunction C x :=
    Submodule.sub_mem _ hu (hle (Submodule.starProjection_apply_mem _ _))
  have hw_orth : w ∈ Vᗮ := Submodule.sub_starProjection_mem_orthogonal u
  have hsum0 : ∑ i : ι, ‖⟪parsevalNormFun C i x, w⟫_ℂ‖ ^ 2 = 0 := by
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    have hi0 := (Submodule.mem_orthogonal _ _).1 hw_orth _
      (generator_mem_rangeFunction (parsevalNormFamily C) x i)
    rw [← hxEq i]
    simp [hi0]
  have hw0 : w = 0 := by
    have hsq0 : ‖w‖ ^ 2 = 0 := (sum_inner_sq_parsevalNormFun C x hw_C).symm.trans hsum0
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
  have hu_eq : u = V.starProjection u := sub_eq_zero.mp hw0
  rw [hu_eq]
  exact Submodule.starProjection_apply_mem _ _

/-- Fiberwise Parseval Gram normalization preserves the generated multiplication-invariant
subspace `mgSpace g C`. -/
theorem mgSpace_parsevalNormFamily {X M H ι : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {μM : Measure M} [IsFiniteMeasure μX] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) [Fintype ι] [DecidableEq ι] (C : ι → Lp H 2 μX) :
    mgSpace g (parsevalNormFamily C) = mgSpace g C := by
  ext f
  rw [mem_mgSpace_iff_ae hg, mem_mgSpace_iff_ae hg]
  have hrange := rangeFunction_parsevalNormFamily_ae C
  refine ⟨fun hf ↦ ?_, fun hf ↦ ?_⟩ <;> filter_upwards [hf, hrange] with x hfx hrx
  · rwa [← hrx]
  · rwa [hrx]

/-- The multiplication-generated system of `parsevalNormFamily C` is a continuous `(1, 1)`-frame
for `mgSpace g (parsevalNormFamily C)`. -/
theorem isContinuousFrame_parsevalNormFamily {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {μM : Measure M} [IsFiniteMeasure μX] [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) [Fintype ι] [DecidableEq ι] (C : ι → Lp H 2 μX) :
    IsContinuousFrame (μM.prod Measure.count) (mgSystem g (parsevalNormFamily C))
      (mgSpace g (parsevalNormFamily C)) 1 1 := by
  rw [isContinuousFrame_mgSpace_iff_ae hg (parsevalNormFamily C) 1 1]
  refine ⟨zero_lt_one, le_rfl, ?_⟩
  filter_upwards [ae_all_iff.2 (coeFn_parsevalNormFamily_ae C),
    rangeFunction_parsevalNormFamily_ae C] with x hxEq hrx u hu
  have huC : u ∈ rangeFunction C x := hrx ▸ hu
  have hsum : ∑ i : ι, ‖⟪(parsevalNormFamily C i : X → H) x, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 := by
    simp_rw [hxEq]
    exact sum_inner_sq_parsevalNormFun C x huC
  rw [hsum, one_mul]
  exact ⟨le_rfl, le_rfl⟩

private lemma gramMatrix_mul_self_of_parseval {X H ι : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} [Fintype ι]
    (f : ι → Lp H 2 μX) (x : X)
    (hf : ∀ u ∈ rangeFunction f x, ∑ i : ι, ‖⟪(f i : X → H) x, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2) :
    gramMatrix f x * gramMatrix f x = gramMatrix f x := by
  classical
  let G := gramMatrix f x
  have hG_herm : G.IsHermitian := (posSemidef_gramMatrix f x).isHermitian
  have hG_symm : G.toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hG_herm
  have hdiff_herm : (G * G - G).IsHermitian := by
    rw [Matrix.IsHermitian, Matrix.conjTranspose_sub, Matrix.conjTranspose_mul, hG_herm.eq]
  have hT_symm : (G * G - G).toEuclideanLin.IsSymmetric :=
    Matrix.isSymmetric_toEuclideanLin_iff.mpr hdiff_herm
  have hquad : ∀ c : EuclideanSpace ℂ ι, ⟪(G * G - G).toEuclideanLin c, c⟫_ℂ = 0 := fun c ↦ by
    have h1 : ⟪G.toEuclideanLin c, c⟫_ℂ = ⟪localSynthesis f x c, localSynthesis f x c⟫_ℂ := by
      have hGc : G.toEuclideanLin c = localAnalysis f x (localSynthesis f x c) := by
        rw [← gramOp_eq_toEuclideanLin, gramOp_def]; rfl
      rw [hG_symm c c, hGc, ← inner_localSynthesis_left]
    have h2 : ⟪(G * G).toEuclideanLin c, c⟫_ℂ =
        ⟪localSynthesis f x c, localSynthesis f x c⟫_ℂ := by
      have hmem : localSynthesis f x c ∈ rangeFunction f x := by
        rw [localSynthesis_apply]
        exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction f x i)
      have hsum := hf (localSynthesis f x c) hmem
      have hana : localAnalysis f x (localSynthesis f x c) = G.toEuclideanLin c := by
        rw [← gramOp_eq_toEuclideanLin, gramOp_def]; rfl
      have hnorm : ‖G.toEuclideanLin c‖ ^ 2 = ‖localSynthesis f x c‖ ^ 2 := by
        rw [← hana, EuclideanSpace.norm_sq_eq]
        simpa [localAnalysis_apply, inner_sum, inner_smul_right] using hsum
      calc ⟪(G * G).toEuclideanLin c, c⟫_ℂ
          = ⟪G.toEuclideanLin (G.toEuclideanLin c), c⟫_ℂ := by
              rw [Matrix.toLpLin_mul_same]; rfl
        _ = ⟪G.toEuclideanLin c, G.toEuclideanLin c⟫_ℂ := hG_symm _ _
        _ = ⟪localSynthesis f x c, localSynthesis f x c⟫_ℂ := by
              rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ), ← RCLike.ofReal_pow, hnorm,
                RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K (𝕜 := ℂ)]
    rw [map_sub, LinearMap.sub_apply, inner_sub_left, h2, h1, sub_self]
  have hlin0 : (G * G - G).toEuclideanLin = 0 := hT_symm.inner_map_self_eq_zero.1 hquad
  exact sub_eq_zero.mp (Matrix.toEuclideanLin.injective (hlin0.trans (map_zero _).symm))

private lemma cfc_sqrt_gram_comp_moorePenrose_comp_cfc_sqrt_gram_eq
    {X H ι : Type*} [MeasurableSpace X] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {μX : Measure X} [Fintype ι] [DecidableEq ι]
    (f k : ι → Lp H 2 μX) (x : X)
    (hf : ∀ u ∈ rangeFunction f x, ∑ i : ι, ‖⟪(f i : X → H) x, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2)
    (hk : ∀ v ∈ rangeFunction k x, ∑ j : ι, ‖⟪(k j : X → H) x, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2) :
    (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix f x))).comp
        ((Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix f k x).pinv).comp
          (Matrix.toEuclideanCLM (𝕜 := ℂ) (CFC.sqrt (gramMatrix k x)))) =
      Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix f k x).pinv := by
  let Gf := gramMatrix f x
  let Gk := gramMatrix k x
  let M := mixedGramMatrix f k x
  let Mp := M.pinv
  have hGf_idem : Gf * Gf = Gf := gramMatrix_mul_self_of_parseval f x hf
  have hGk_idem : Gk * Gk = Gk := gramMatrix_mul_self_of_parseval k x hk
  have hsqrt_f : CFC.sqrt Gf = Gf := by
    conv_lhs => rw [← hGf_idem, ← sq]
    exact CFC.sqrt_sq _ (posSemidef_gramMatrix f x).nonneg
  have hsqrt_k : CFC.sqrt Gk = Gk := by
    conv_lhs => rw [← hGk_idem, ← sq]
    exact CFC.sqrt_sq _ (posSemidef_gramMatrix k x).nonneg
  rw [show CFC.sqrt (gramMatrix f x) = Gf from hsqrt_f,
    show CFC.sqrt (gramMatrix k x) = Gk from hsqrt_k]
  have hrep_f : ∀ u ∈ rangeFunction f x, localSynthesis f x (localAnalysis f x u) = u :=
    (localSynthesis_localAnalysis_eq_self_iff_gramMatrix_mul_mixedGramMatrix f f x).2
      (by simpa [mixedGramMatrix_self] using hGf_idem)
  have hrep_k : ∀ v ∈ rangeFunction k x, localSynthesis k x (localAnalysis k x v) = v :=
    (localSynthesis_localAnalysis_eq_self_iff_gramMatrix_mul_mixedGramMatrix k k x).2
      (by simpa [mixedGramMatrix_self] using hGk_idem)
  have hMP : M.toEuclideanLin.IsMoorePenroseInverse Mp.toEuclideanLin := by
    rw [toEuclideanLin_matrix_pinv]
    exact LinearMap.isMoorePenroseInverse_moorePenroseInverse _
  have hleft : ∀ c : EuclideanSpace ℂ ι,
      Gf.toEuclideanLin (Mp.toEuclideanLin c) = Mp.toEuclideanLin c := fun c ↦ by
    let d := Mp.toEuclideanLin c
    have hd_orth : ∀ z : EuclideanSpace ℂ ι, localSynthesis f x z = 0 → ⟪z, d⟫_ℂ = 0 := by
      intro z hz
      have hMz : M.toEuclideanLin z = 0 := by
        have heq : M.toEuclideanLin z = localAnalysis k x (localSynthesis f x z) := by
          rw [← mixedGramOp_eq_toEuclideanLin, mixedGramOp_def]; rfl
        rw [heq, hz, map_zero]
      calc ⟪z, d⟫_ℂ
          = ⟪z, Mp.toEuclideanLin (M.toEuclideanLin (Mp.toEuclideanLin c))⟫_ℂ := by
              rw [hMP.apply_apply_apply']
        _ = ⟪(Mp.toEuclideanLin ∘ₗ M.toEuclideanLin) z, d⟫_ℂ :=
              (hMP.isSymmetric_comp' z d).symm
        _ = 0 := by simp [hMz]
    have hGfd_orth : ∀ z : EuclideanSpace ℂ ι, localSynthesis f x z = 0 →
        ⟪z, Gf.toEuclideanLin d⟫_ℂ = 0 := fun z hz ↦ by
      have heq : Gf.toEuclideanLin d = localAnalysis f x (localSynthesis f x d) := by
        rw [← gramOp_eq_toEuclideanLin, gramOp_def]; rfl
      rw [heq, ← inner_localSynthesis_left, hz, inner_zero_left]
    have hker : localSynthesis f x (d - Gf.toEuclideanLin d) = 0 := by
      have hmem : localSynthesis f x d ∈ rangeFunction f x := by
        rw [localSynthesis_apply]
        exact sum_mem fun i _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction f x i)
      have heq : Gf.toEuclideanLin d = localAnalysis f x (localSynthesis f x d) := by
        rw [← gramOp_eq_toEuclideanLin, gramOp_def]; rfl
      rw [map_sub, heq, hrep_f _ hmem, sub_self]
    have hself : ⟪d - Gf.toEuclideanLin d, d - Gf.toEuclideanLin d⟫_ℂ = 0 := by
      rw [inner_sub_right, hd_orth _ hker, hGfd_orth _ hker, sub_zero]
    exact (sub_eq_zero.mp (inner_self_eq_zero.mp hself)).symm
  have hright : ∀ c : EuclideanSpace ℂ ι,
      Mp.toEuclideanLin (Gk.toEuclideanLin c) = Mp.toEuclideanLin c := fun c ↦ by
    let w := c - Gk.toEuclideanLin c
    have hw_orth : ∀ z : EuclideanSpace ℂ ι, ⟪M.toEuclideanLin z, w⟫_ℂ = 0 := fun z ↦ by
      have hMz : M.toEuclideanLin z = localAnalysis k x (localSynthesis f x z) := by
        rw [← mixedGramOp_eq_toEuclideanLin, mixedGramOp_def]; rfl
      have hGk : Gk.toEuclideanLin c = localAnalysis k x (localSynthesis k x c) := by
        rw [← gramOp_eq_toEuclideanLin, gramOp_def]; rfl
      have hmem : localSynthesis k x c ∈ rangeFunction k x := by
        rw [localSynthesis_apply]
        exact sum_mem fun j _ ↦ Submodule.smul_mem _ _ (generator_mem_rangeFunction k x j)
      have hrep_inner : ⟪localAnalysis k x (localSynthesis f x z), c⟫_ℂ =
          ⟪localAnalysis k x (localSynthesis f x z),
            localAnalysis k x (localSynthesis k x c)⟫_ℂ := by
        calc ⟪localAnalysis k x (localSynthesis f x z), c⟫_ℂ
            = (starRingEnd ℂ) ⟪c, localAnalysis k x (localSynthesis f x z)⟫_ℂ :=
                (inner_conj_symm _ _).symm
          _ = (starRingEnd ℂ) ⟪localSynthesis k x c, localSynthesis f x z⟫_ℂ := by
                rw [← inner_localSynthesis_left]
          _ = (starRingEnd ℂ)
                ⟪localSynthesis k x (localAnalysis k x (localSynthesis k x c)),
                  localSynthesis f x z⟫_ℂ := by
                conv_lhs => rw [← hrep_k _ hmem]
          _ = (starRingEnd ℂ) ⟪localAnalysis k x (localSynthesis k x c),
                localAnalysis k x (localSynthesis f x z)⟫_ℂ := by
                rw [inner_localSynthesis_left]
          _ = ⟪localAnalysis k x (localSynthesis f x z),
                localAnalysis k x (localSynthesis k x c)⟫_ℂ := inner_conj_symm _ _
      rw [inner_sub_right, hMz, hGk, hrep_inner, sub_self]
    have hMw0 : M.toEuclideanLin (Mp.toEuclideanLin w) = 0 := by
      have hself : ⟪M.toEuclideanLin (Mp.toEuclideanLin w),
          M.toEuclideanLin (Mp.toEuclideanLin w)⟫_ℂ = 0 := by
        calc ⟪M.toEuclideanLin (Mp.toEuclideanLin w), M.toEuclideanLin (Mp.toEuclideanLin w)⟫_ℂ
            = ⟪M.toEuclideanLin (Mp.toEuclideanLin (M.toEuclideanLin (Mp.toEuclideanLin w))),
                w⟫_ℂ :=
                (hMP.isSymmetric_comp (M.toEuclideanLin (Mp.toEuclideanLin w)) w).symm
          _ = 0 := hw_orth _
      exact inner_self_eq_zero.mp hself
    have hMpw0 : Mp.toEuclideanLin w = 0 := by
      rw [← hMP.apply_apply_apply' w, hMw0, map_zero]
    rw [map_sub, sub_eq_zero] at hMpw0
    exact hMpw0.symm
  ext c j
  simp only [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply]
  rw [hright c, hleft c]

end PaddingAndParseval

section Theorem13TrueImplications

/-- Integral reproducing formula for an alternate MG-dual pair. -/
theorem IsAlternateMGDual.inner_reproducing {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    {A A' : ι → Lp H 2 μX} (h : IsAlternateMGDual μM g A A')
    {f : Lp H 2 μX} (hf : f ∈ mgSpace g A) (ψ : Lp H 2 μX) :
    ⟪f, ψ⟫_ℂ = ∑ i : ι,
      ∫ s : M, ⟪f, mgSystem g A' (s, i)⟫_ℂ * ⟪mgSystem g A (s, i), ψ⟫_ℂ ∂μM := by
  obtain ⟨_, _, _, hA, hA', hrep⟩ := isAlternateMGDual_iff.1 h
  have hinner : ⟪f, ψ⟫_ℂ =
      ∫ p : M × ι, ⟪f, mgSystem g A' p⟫_ℂ * ⟪mgSystem g A p, ψ⟫_ℂ ∂(μM.prod Measure.count) := by
    calc ⟪f, ψ⟫_ℂ
        = ⟪hA.isContinuousBessel.synthesisCLM (hA'.analysisCLM f), ψ⟫_ℂ := by rw [hrep f hf]
      _ = ∫ p : M × ι, ⟪f, mgSystem g A' p⟫_ℂ * ⟪mgSystem g A p, ψ⟫_ℂ
            ∂(μM.prod Measure.count) :=
          inner_synthesisCLM_analysisCLM_left hA.isContinuousBessel hA' f ψ
  have hint : Integrable
      (fun p : M × ι ↦ ⟪f, mgSystem g A' p⟫_ℂ * ⟪mgSystem g A p, ψ⟫_ℂ)
      (μM.prod Measure.count) := by
    refine (L2.integrable_inner (hA'.analysisCLM f)
      (hA.isContinuousBessel.analysisCLM ψ)).congr ?_
    filter_upwards [hA'.analysisCLM_coeFn_ae f,
      hA.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
    rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
  rw [hinner, integral_prod_count hint]

/-- Left-hand integral reproducing formula for an oblique MG-dual pair on `mgSpace g A`. -/
theorem IsObliqueMGDual.inner_reproducing_left {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    {A A' : ι → Lp H 2 μX} (h : IsObliqueMGDual μM g A A')
    {f : Lp H 2 μX} (hf : f ∈ mgSpace g A) (ψ : Lp H 2 μX) :
    ⟪f, ψ⟫_ℂ = ∑ i : ι,
      ∫ s : M, ⟪f, mgSystem g A' (s, i)⟫_ℂ * ⟪mgSystem g A (s, i), ψ⟫_ℂ ∂μM :=
  (isObliqueMGDual_iff.1 h).1.inner_reproducing hf ψ

/-- Right-hand integral reproducing formula for an oblique MG-dual pair on `mgSpace g A'`. -/
theorem IsObliqueMGDual.inner_reproducing_right {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    {A A' : ι → Lp H 2 μX} (h : IsObliqueMGDual μM g A A')
    {h₀ : Lp H 2 μX} (hh₀ : h₀ ∈ mgSpace g A') (ψ : Lp H 2 μX) :
    ⟪h₀, ψ⟫_ℂ = ∑ i : ι,
      ∫ s : M, ⟪h₀, mgSystem g A (s, i)⟫_ℂ * ⟪mgSystem g A' (s, i), ψ⟫_ℂ ∂μM :=
  (isObliqueMGDual_iff.1 h).2.inner_reproducing hh₀ ψ

/-- Characterization of oblique MG-duality by the pair of integral reproducing formulas on
`mgSpace g A` and `mgSpace g A'`. -/
theorem IsObliqueMGDual.weak_reproducing_iff {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [MeasurableSingletonClass ι] [Fintype ι]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μM] {g : M → Lp ℂ ∞ μX}
    {A A' : ι → Lp H 2 μX} {A₁ B₁ A₂ B₂ : ℝ}
    (hA : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) A₁ B₁)
    (hA' : IsContinuousFrame (μM.prod Measure.count) (mgSystem g A') (mgSpace g A') A₂ B₂) :
    IsObliqueMGDual μM g A A' ↔
      (∀ f ∈ mgSpace g A, ∀ ψ : Lp H 2 μX, ⟪f, ψ⟫_ℂ = ∑ i : ι,
        ∫ s : M, ⟪f, mgSystem g A' (s, i)⟫_ℂ * ⟪mgSystem g A (s, i), ψ⟫_ℂ ∂μM) ∧
      (∀ h₀ ∈ mgSpace g A', ∀ ψ : Lp H 2 μX, ⟪h₀, ψ⟫_ℂ = ∑ i : ι,
        ∫ s : M, ⟪h₀, mgSystem g A (s, i)⟫_ℂ * ⟪mgSystem g A' (s, i), ψ⟫_ℂ ∂μM) := by
  refine ⟨fun h ↦ ⟨fun f hf ψ ↦ h.inner_reproducing_left hf ψ,
    fun h₀ hh₀ ψ ↦ h.inner_reproducing_right hh₀ ψ⟩, fun ⟨hL, hR⟩ ↦ ?_⟩
  rw [isObliqueMGDual_iff,
    isAlternateMGDual_iff_of_bessel hA hA'.isContinuousBessel,
    isAlternateMGDual_iff_of_bessel hA' hA.isContinuousBessel]
  refine ⟨fun f hf ↦ ext_inner_right ℂ fun ψ ↦ ?_, fun h₀ hh₀ ↦ ext_inner_right ℂ fun ψ ↦ ?_⟩
  · have hint : Integrable
        (fun p : M × ι ↦ ⟪f, mgSystem g A' p⟫_ℂ * ⟪mgSystem g A p, ψ⟫_ℂ)
        (μM.prod Measure.count) := by
      refine (L2.integrable_inner (hA'.isContinuousBessel.analysisCLM f)
        (hA.isContinuousBessel.analysisCLM ψ)).congr ?_
      filter_upwards [hA'.isContinuousBessel.analysisCLM_coeFn_ae f,
        hA.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
    rw [inner_synthesisCLM_analysisCLM_left hA.isContinuousBessel hA'.isContinuousBessel f ψ,
      integral_prod_count hint, hL f hf ψ]
  · have hint : Integrable
        (fun p : M × ι ↦ ⟪h₀, mgSystem g A p⟫_ℂ * ⟪mgSystem g A' p, ψ⟫_ℂ)
        (μM.prod Measure.count) := by
      refine (L2.integrable_inner (hA.isContinuousBessel.analysisCLM h₀)
        (hA'.isContinuousBessel.analysisCLM ψ)).congr ?_
      filter_upwards [hA.isContinuousBessel.analysisCLM_coeFn_ae h₀,
        hA'.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
      rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
    rw [inner_synthesisCLM_analysisCLM_left hA'.isContinuousBessel hA.isContinuousBessel h₀ ψ,
      integral_prod_count hint, hR h₀ hh₀ ψ]

/-- Existence of an oblique MG-dual pair `A', B' : Fin r → Lp H 2 μX` generating `mgSpace g A`
and `mgSpace g B`. -/
def ObliqueMGDualExists {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) : Prop :=
  ∃ (r : ℕ) (A' B' : Fin r → Lp H 2 μX),
    IsObliqueMGDual μM g A' B' ∧ mgSpace g A' = mgSpace g A ∧ mgSpace g B' = mgSpace g B

/-- Definitional characterization of `ObliqueMGDualExists`. -/
theorem obliqueMGDualExists_def {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    (μM : Measure M) (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    ObliqueMGDualExists μM g A B = (∃ (r : ℕ) (A' B' : Fin r → Lp H 2 μX),
      IsObliqueMGDual μM g A' B' ∧ mgSpace g A' = mgSpace g A ∧ mgSpace g B' = mgSpace g B) := by
  rfl

/-- Characterization of `ObliqueMGDualExists`. -/
@[grind =]
theorem obliqueMGDualExists_iff {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H] {μX : Measure X}
    {μM : Measure M} {g : M → Lp ℂ ∞ μX} {A : ι → Lp H 2 μX} {B : κ → Lp H 2 μX} :
    ObliqueMGDualExists μM g A B ↔ ∃ (r : ℕ) (A' B' : Fin r → Lp H 2 μX),
      IsObliqueMGDual μM g A' B' ∧ mgSpace g A' = mgSpace g A ∧ mgSpace g B' = mgSpace g B := by
  rfl

/-- Literal Theorem 1.3(i) characterization of `ObliqueMGDualExists`: existence of `f', g'` in
`mgSpace g A` and `mgSpace g B` whose MG systems are continuous frames for `mgSpace g A` and
`mgSpace g B` satisfying the weak integral reproducing formulas on `mgSpace g A` and `mgSpace g B`
(both over `μM.prod Measure.count` and expanded via `integral_prod_count`). -/
theorem obliqueMGDualExists_iff_continuousFrames_reproducing
    {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μM]
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) [Finite ι] [Finite κ]
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    ObliqueMGDualExists μM g A B ↔
      ∃ (r : ℕ) (f' g' : Fin r → Lp H 2 μX),
        (∀ i : Fin r, f' i ∈ mgSpace g A) ∧
        (∀ i : Fin r, g' i ∈ mgSpace g B) ∧
        (∃ A₁ B₁ : ℝ,
          IsContinuousFrame (μM.prod Measure.count) (mgSystem g f') (mgSpace g A) A₁ B₁) ∧
        (∃ A₂ B₂ : ℝ,
          IsContinuousFrame (μM.prod Measure.count) (mgSystem g g') (mgSpace g B) A₂ B₂) ∧
        (∀ f ∈ mgSpace g A, ∀ ψ : Lp H 2 μX,
          ⟪f, ψ⟫_ℂ =
            ∫ p : M × Fin r, ⟪f, mgSystem g g' p⟫_ℂ * ⟪mgSystem g f' p, ψ⟫_ℂ
              ∂(μM.prod Measure.count) ∧
          ⟪f, ψ⟫_ℂ =
            ∑ i : Fin r, ∫ s : M, ⟪f, mgSystem g g' (s, i)⟫_ℂ * ⟪mgSystem g f' (s, i), ψ⟫_ℂ ∂μM) ∧
        (∀ h ∈ mgSpace g B, ∀ ψ : Lp H 2 μX,
          ⟪h, ψ⟫_ℂ =
            ∫ p : M × Fin r, ⟪h, mgSystem g f' p⟫_ℂ * ⟪mgSystem g g' p, ψ⟫_ℂ
              ∂(μM.prod Measure.count) ∧
          ⟪h, ψ⟫_ℂ =
            ∑ i : Fin r, ∫ s : M, ⟪h, mgSystem g f' (s, i)⟫_ℂ * ⟪mgSystem g g' (s, i),
              ψ⟫_ℂ ∂μM) := by
  constructor
  · rintro ⟨r, f', g', hObl, hspA, hspB⟩
    obtain ⟨A₁, B₁, _, hf'_frame, hg'_bess, _⟩ :=
      isAlternateMGDual_iff.1 (isObliqueMGDual_iff.1 hObl).1
    obtain ⟨A₂, B₂, _, hg'_frame, hf'_bess, _⟩ :=
      isAlternateMGDual_iff.1 (isObliqueMGDual_iff.1 hObl).2
    refine ⟨r, f', g',
      fun i ↦ hspA ▸ (mem_mgSpace_iff_ae hg f' (f' i)).2
        (Eventually.of_forall fun x ↦ generator_mem_rangeFunction f' x i),
      fun i ↦ hspB ▸ (mem_mgSpace_iff_ae hg g' (g' i)).2
        (Eventually.of_forall fun x ↦ generator_mem_rangeFunction g' x i),
      ⟨A₁, B₁, hspA ▸ hf'_frame⟩, ⟨A₂, B₂, hspB ▸ hg'_frame⟩,
      fun f hf ψ ↦ ?_, fun h hh ψ ↦ ?_⟩
    · have hf' : f ∈ mgSpace g f' := hspA.symm ▸ hf
      have hsum := hObl.inner_reproducing_left hf' ψ
      have hint : Integrable
          (fun p : M × Fin r ↦ ⟪f, mgSystem g g' p⟫_ℂ * ⟪mgSystem g f' p, ψ⟫_ℂ)
          (μM.prod Measure.count) := by
        refine (L2.integrable_inner (hg'_bess.analysisCLM f)
          (hf'_frame.isContinuousBessel.analysisCLM ψ)).congr ?_
        filter_upwards [hg'_bess.analysisCLM_coeFn_ae f,
          hf'_frame.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
      exact ⟨by rw [integral_prod_count hint]; exact hsum, hsum⟩
    · have hh' : h ∈ mgSpace g g' := hspB.symm ▸ hh
      have hsum := hObl.inner_reproducing_right hh' ψ
      have hint : Integrable
          (fun p : M × Fin r ↦ ⟪h, mgSystem g f' p⟫_ℂ * ⟪mgSystem g g' p, ψ⟫_ℂ)
          (μM.prod Measure.count) := by
        refine (L2.integrable_inner (hf'_bess.analysisCLM h)
          (hg'_frame.isContinuousBessel.analysisCLM ψ)).congr ?_
        filter_upwards [hf'_bess.analysisCLM_coeFn_ae h,
          hg'_frame.isContinuousBessel.analysisCLM_coeFn_ae ψ] with p h1 h2
        rw [h1, h2, RCLike.inner_apply, inner_conj_symm, mul_comm]
      exact ⟨by rw [integral_prod_count hint]; exact hsum, hsum⟩
  · rintro ⟨r, f', g', hf'_mem, hg'_mem, ⟨A₁, B₁, hf'_frame⟩, ⟨A₂, B₂, hg'_frame⟩, hrepA, hrepB⟩
    have hspA : mgSpace g f' = mgSpace g A := by
      refine le_antisymm ?_ fun f hf ↦ ?_
      · rw [mgSpace_def]
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (isClosed_mgSpace g A)
        rintro _ ⟨⟨s, i⟩, rfl⟩; rw [mgSystem_apply]
        exact (isMultiplicationInvariant_mgSpace hg A (Set.range g)).mul_mem ⟨s, rfl⟩ (hf'_mem i)
      · rw [← hf'_frame.synthesisCLM_canonicalDual_analysisCLM hf]
        exact hf'_frame.isContinuousBessel.synthesisCLM_mem
          (isClosed_mgSpace g f') (mgSystem_mem_mgSpace g f') _
    have hspB : mgSpace g g' = mgSpace g B := by
      refine le_antisymm ?_ fun h hh ↦ ?_
      · rw [mgSpace_def]
        refine Submodule.topologicalClosure_minimal _ (Submodule.span_le.2 ?_)
          (isClosed_mgSpace g B)
        rintro _ ⟨⟨s, i⟩, rfl⟩; rw [mgSystem_apply]
        exact (isMultiplicationInvariant_mgSpace hg B (Set.range g)).mul_mem ⟨s, rfl⟩ (hg'_mem i)
      · rw [← hg'_frame.synthesisCLM_canonicalDual_analysisCLM hh]
        exact hg'_frame.isContinuousBessel.synthesisCLM_mem
          (isClosed_mgSpace g g') (mgSystem_mem_mgSpace g g') _
    have hf'_frame' : IsContinuousFrame (μM.prod Measure.count) (mgSystem g f')
        (mgSpace g f') A₁ B₁ := hspA.symm ▸ hf'_frame
    have hg'_frame' : IsContinuousFrame (μM.prod Measure.count) (mgSystem g g')
        (mgSpace g g') A₂ B₂ := hspB.symm ▸ hg'_frame
    refine ⟨r, f', g', ?_, hspA, hspB⟩
    exact (IsObliqueMGDual.weak_reproducing_iff hf'_frame' hg'_frame').2
      ⟨fun f hf ψ ↦ (hrepA f (hspA ▸ hf) ψ).2, fun h hh ψ ↦ (hrepB h (hspB ▸ hh) ψ).2⟩

/-- Existence of `L²` generator families `f', g'` forming a.e. pointwise finite Hilbert frames
(with possibly varying fiberwise frame bounds) and mutually reproducing `rangeFunction A x` and
`rangeFunction B x` a.e. -/
def LocalFramesReproducingExists {X H ι κ : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (μX : Measure X) (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) : Prop :=
  ∃ (r : ℕ) (f' g' : Fin r → Lp H 2 μX), ∀ᵐ x ∂μX,
    (∃ A₁ B₁ : ℝ, ∀ hmem : ∀ i, (f' i : X → H) x ∈ rangeFunction A x,
      InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ (⟨(f' i : X → H) x, hmem i⟩ : rangeFunction A x)) A₁ B₁) ∧
    (∃ A₂ B₂ : ℝ, ∀ hmem : ∀ i, (g' i : X → H) x ∈ rangeFunction B x,
      InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ (⟨(g' i : X → H) x, hmem i⟩ : rangeFunction B x)) A₂ B₂) ∧
    (∀ i, (f' i : X → H) x ∈ rangeFunction A x ∧ (g' i : X → H) x ∈ rangeFunction B x) ∧
    (∀ u ∈ rangeFunction A x,
      u = ∑ i : Fin r, ⟪(g' i : X → H) x, u⟫_ℂ • (f' i : X → H) x) ∧
    (∀ v ∈ rangeFunction B x,
      v = ∑ i : Fin r, ⟪(f' i : X → H) x, v⟫_ℂ • (g' i : X → H) x)

/-- Definitional characterization of `LocalFramesReproducingExists`. -/
theorem localFramesReproducingExists_def {X H ι κ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μX : Measure X) (A : ι → Lp H 2 μX)
    (B : κ → Lp H 2 μX) :
    LocalFramesReproducingExists μX A B = (∃ (r : ℕ) (f' g' : Fin r → Lp H 2 μX), ∀ᵐ x ∂μX,
      (∃ A₁ B₁ : ℝ, ∀ hmem : ∀ i, (f' i : X → H) x ∈ rangeFunction A x,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(f' i : X → H) x, hmem i⟩ : rangeFunction A x)) A₁ B₁) ∧
      (∃ A₂ B₂ : ℝ, ∀ hmem : ∀ i, (g' i : X → H) x ∈ rangeFunction B x,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(g' i : X → H) x, hmem i⟩ : rangeFunction B x)) A₂ B₂) ∧
      (∀ i, (f' i : X → H) x ∈ rangeFunction A x ∧ (g' i : X → H) x ∈ rangeFunction B x) ∧
      (∀ u ∈ rangeFunction A x,
        u = ∑ i : Fin r, ⟪(g' i : X → H) x, u⟫_ℂ • (f' i : X → H) x) ∧
      (∀ v ∈ rangeFunction B x,
        v = ∑ i : Fin r, ⟪(f' i : X → H) x, v⟫_ℂ • (g' i : X → H) x)) := by
  rfl

/-- Characterization of `LocalFramesReproducingExists`. -/
@[simp, grind =]
theorem localFramesReproducingExists_iff {X H ι κ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X} {A : ι → Lp H 2 μX}
    {B : κ → Lp H 2 μX} :
    LocalFramesReproducingExists μX A B ↔ ∃ (r : ℕ) (f' g' : Fin r → Lp H 2 μX), ∀ᵐ x ∂μX,
      (∃ A₁ B₁ : ℝ, ∀ hmem : ∀ i, (f' i : X → H) x ∈ rangeFunction A x,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(f' i : X → H) x, hmem i⟩ : rangeFunction A x)) A₁ B₁) ∧
      (∃ A₂ B₂ : ℝ, ∀ hmem : ∀ i, (g' i : X → H) x ∈ rangeFunction B x,
        InnerProductSpace.IsHilbertFrame ℂ
          (fun i ↦ (⟨(g' i : X → H) x, hmem i⟩ : rangeFunction B x)) A₂ B₂) ∧
      (∀ i, (f' i : X → H) x ∈ rangeFunction A x ∧ (g' i : X → H) x ∈ rangeFunction B x) ∧
      (∀ u ∈ rangeFunction A x,
        u = ∑ i : Fin r, ⟪(g' i : X → H) x, u⟫_ℂ • (f' i : X → H) x) ∧
      (∀ v ∈ rangeFunction B x,
        v = ∑ i : Fin r, ⟪(f' i : X → H) x, v⟫_ℂ • (g' i : X → H) x) := by
  rfl

private lemma infCosineAngle_congr {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E]
    [InnerProductSpace 𝕜 E] {V₁ V₂ W₁ W₂ : Submodule 𝕜 E}
    [W₁.HasOrthogonalProjection] [W₂.HasOrthogonalProjection]
    (hV : V₁ = V₂) (hW : W₁ = W₂) :
    V₁.infCosineAngle W₁ = V₂.infCosineAngle W₂ := by
  subst hV
  have hproj : ∀ u : E, W₁.starProjection u = W₂.starProjection u := fun u ↦
    (Submodule.eq_starProjection_of_mem_orthogonal
      (hW ▸ W₁.starProjection_apply_mem u)
      (hW ▸ Submodule.sub_starProjection_mem_orthogonal u)).symm
  have hle : ∀ (A B : Submodule 𝕜 E) [A.HasOrthogonalProjection] [B.HasOrthogonalProjection],
      (∀ u : E, A.starProjection u = B.starProjection u) →
      V₁.infCosineAngle A ≤ V₁.infCosineAngle B := fun A B _ _ hp ↦ by
    by_cases hV1 : V₁ = ⊥
    · simp [hV1]
    · refine (Submodule.le_infCosineAngle_iff V₁ B hV1).2 fun v hv ↦ ?_
      rw [← hp v]
      exact Submodule.infCosineAngle_mul_norm_le V₁ A hv
  exact le_antisymm (hle W₁ W₂ hproj) (hle W₂ W₁ fun u ↦ (hproj u).symm)

private lemma infCosineAngle_pos_of_isAlternateMGDual {X M H ι : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [MeasurableSpace ι] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    [CompleteSpace H] {μX : Measure X} {μM : Measure M} {g : M → Lp ℂ ∞ μX}
    {A' B' : ι → Lp H 2 μX} (hAlt : IsAlternateMGDual μM g A' B') :
    0 < (mgSpace g A').infCosineAngle (mgSpace g B') := by
  by_cases hbot : mgSpace g A' = ⊥
  · rw [hbot, Submodule.infCosineAngle_bot_left]
    exact zero_lt_one
  · obtain ⟨_, B₁, B₂, hA', hB', hrep⟩ := isAlternateMGDual_iff.1 hAlt
    let c : ℝ := (√B₁ * √B₂ + 1)⁻¹
    have hc : 0 < c := inv_pos.mpr (by positivity)
    refine hc.trans_le ((Submodule.le_infCosineAngle_iff _ _ hbot).2 fun f hf ↦ ?_)
    let P := (mgSpace g B').starProjection
    have hana : hB'.analysisCLM f = hB'.analysisCLM (P f) := Lp.ext_iff.mpr <| by
      filter_upwards [hB'.analysisCLM_coeFn_ae f, hB'.analysisCLM_coeFn_ae (P f)]
        with p hp1 hp2
      rw [hp1, hp2]
      have horth := (Submodule.mem_orthogonal _ _).1
        (Submodule.sub_starProjection_mem_orthogonal f) (mgSystem g B' p)
        (mgSystem_mem_mgSpace g B' p)
      rw [inner_sub_right, sub_eq_zero] at horth
      exact horth
    have hnorm : ‖f‖ ≤ √B₁ * √B₂ * ‖P f‖ := by
      calc ‖f‖ = ‖hA'.isContinuousBessel.synthesisCLM (hB'.analysisCLM (P f))‖ := by
              rw [← hana, hrep f hf]
        _ ≤ ‖hA'.isContinuousBessel.synthesisCLM‖ * ‖hB'.analysisCLM (P f)‖ :=
              ContinuousLinearMap.le_opNorm _ _
        _ = ‖hA'.isContinuousBessel.analysisCLM‖ * ‖hB'.analysisCLM (P f)‖ := by
              rw [hA'.isContinuousBessel.synthesisCLM_def, LinearIsometryEquiv.norm_map]
        _ ≤ √B₁ * (‖hB'.analysisCLM‖ * ‖P f‖) := by
              gcongr
              · exact hA'.isContinuousBessel.norm_analysisCLM_le
              · exact ContinuousLinearMap.le_opNorm _ _
        _ ≤ √B₁ * (√B₂ * ‖P f‖) := by
              gcongr; exact hB'.norm_analysisCLM_le
        _ = √B₁ * √B₂ * ‖P f‖ := by ring
    have hle : ‖f‖ ≤ (√B₁ * √B₂ + 1) * ‖P f‖ :=
      hnorm.trans (mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _))
    exact (inv_mul_le_iff₀ (by positivity : 0 < √B₁ * √B₂ + 1)).mpr hle

/-- Global equivalence between existence of an oblique MG-dual pair generating `S_D(A)` and
`S_D(B)` and strict positivity of both global infimum cosine angles. -/
theorem thm_1_3_i_iff_ii {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [IsFiniteMeasure μX] [SigmaFinite μM]
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) [Finite ι] [Finite κ]
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    ObliqueMGDualExists μM g A B ↔
      0 < (mgSpace g A).infCosineAngle (mgSpace g B) ∧
        0 < (mgSpace g B).infCosineAngle (mgSpace g A) := by
  constructor
  · rintro ⟨r, A', B', hObl, hspA, hspB⟩
    rw [← infCosineAngle_congr hspA hspB, ← infCosineAngle_congr hspB hspA]
    exact ⟨infCosineAngle_pos_of_isAlternateMGDual (isObliqueMGDual_iff.1 hObl).1,
      infCosineAngle_pos_of_isAlternateMGDual (isObliqueMGDual_iff.1 hObl).2⟩
  · intro hpos
    cases nonempty_fintype ι
    cases nonempty_fintype κ
    let r : ℕ := max (Fintype.card ι) (Fintype.card κ)
    let f : Fin r → Lp H 2 μX := parsevalNormFamily (padFamily A r (le_max_left _ _))
    let k : Fin r → Lp H 2 μX := parsevalNormFamily (padFamily B r (le_max_right _ _))
    have hf_sp : mgSpace g f = mgSpace g A :=
      (mgSpace_parsevalNormFamily hg _).trans (mgSpace_padFamily g A r _)
    have hk_sp : mgSpace g k = mgSpace g B :=
      (mgSpace_parsevalNormFamily hg _).trans (mgSpace_padFamily g B r _)
    have hpos' : 0 < (mgSpace g f).infCosineAngle (mgSpace g k) ∧
        0 < (mgSpace g k).infCosineAngle (mgSpace g f) := by
      rw [infCosineAngle_congr hf_sp hk_sp, infCosineAngle_congr hk_sp hf_sp]
      exact hpos
    obtain ⟨hrank, C, hC_pos, hC_bd⟩ := ((prop_2_6_obliqueDecomp_tfae hg f k).out 4 1).1 hpos'
    have hf_frame := isContinuousFrame_parsevalNormFamily hg (padFamily A r (le_max_left _ _))
    have hk_frame := isContinuousFrame_parsevalNormFamily hg (padFamily B r (le_max_right _ _))
    have hf_ae := ((isContinuousFrame_mgSpace_iff_ae hg f 1 1).1 hf_frame).2.2
    have hk_ae := ((isContinuousFrame_mgSpace_iff_ae hg k 1 1).1 hk_frame).2.2
    have hC_mp : ∃ C > 0, ∀ᵐ x ∂μX, x ∈ mgSupport f →
        ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (mixedGramMatrix f k x).pinv‖ ≤ C := by
      refine ⟨C, hC_pos, ?_⟩
      filter_upwards [hC_bd, hf_ae, hk_ae] with x hxC hxf hxk hxsupp
      have hpf : ∀ u ∈ rangeFunction f x, ∑ i : Fin r, ‖⟪(f i : X → H) x, u⟫_ℂ‖ ^ 2 = ‖u‖ ^ 2 :=
        fun u hu ↦ by simpa [one_mul] using le_antisymm (hxf u hu).2 (hxf u hu).1
      have hpk : ∀ v ∈ rangeFunction k x, ∑ j : Fin r, ‖⟪(k j : X → H) x, v⟫_ℂ‖ ^ 2 = ‖v‖ ^ 2 :=
        fun v hv ↦ by simpa [one_mul] using le_antisymm (hxk v hv).2 (hxk v hv).1
      rw [← cfc_sqrt_gram_comp_moorePenrose_comp_cfc_sqrt_gram_eq f k x hpf hpk]
      exact hxC hxsupp
    obtain ⟨hObl, hsp_dual⟩ :=
      prop_2_7_obliqueDualConstruction hg hf_frame hk_frame.isContinuousBessel hrank hC_mp
    exact ⟨r, f, obliqueDualFamily f k hC_mp, hObl, hf_sp, hsp_dual.trans hk_sp⟩

private lemma rangeFunction_eq_ae_of_mgSpace_eq {X M H ι κ : Type*} [MeasurableSpace X]
    [MeasurableSpace M] [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} {g : M → Lp ℂ ∞ μX}
    (hg : IsParsevalDetermining μX μM g) [Finite ι] [Finite κ] {A' : ι → Lp H 2 μX}
    {A : κ → Lp H 2 μX} (h : mgSpace g A' = mgSpace g A) :
    ∀ᵐ x ∂μX, rangeFunction A' x = rangeFunction A x := by
  have h1 : ∀ i : ι, ∀ᵐ x ∂μX, (A' i : X → H) x ∈ rangeFunction A x := fun i ↦ by
    have hi : A' i ∈ mgSpace g A := h ▸ (mem_mgSpace_iff_ae hg A' (A' i)).2
      (Eventually.of_forall fun x ↦ generator_mem_rangeFunction A' x i)
    exact (mem_mgSpace_iff_ae hg A (A' i)).1 hi
  have h2 : ∀ j : κ, ∀ᵐ x ∂μX, (A j : X → H) x ∈ rangeFunction A' x := fun j ↦ by
    have hj : A j ∈ mgSpace g A' := h.symm ▸ (mem_mgSpace_iff_ae hg A (A j)).2
      (Eventually.of_forall fun x ↦ generator_mem_rangeFunction A x j)
    exact (mem_mgSpace_iff_ae hg A' (A j)).1 hj
  filter_upwards [ae_all_iff.2 h1, ae_all_iff.2 h2] with x hx1 hx2
  refine le_antisymm ?_ ?_ <;> rw [rangeFunction_def, Submodule.span_le]
  · rintro _ ⟨i, rfl⟩; exact hx1 i
  · rintro _ ⟨j, rfl⟩; exact hx2 j

private lemma isHilbertFrame_subtype_congr {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {V W : Submodule ℂ H} (hVW : V = W)
    {v : ι → H} {hvV : ∀ i, v i ∈ V} {hvW : ∀ i, v i ∈ W} {A B : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨v i, hvV i⟩ : V)) A B) :
    InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨v i, hvW i⟩ : W)) A B := by
  subst hVW
  exact hf

private lemma isHilbertFrame_mono {𝕜 H ι : Type*} [RCLike 𝕜] [NormedAddCommGroup H]
    [InnerProductSpace 𝕜 H] {v : ι → H} {A A' B B' : ℝ}
    (hf : InnerProductSpace.IsHilbertFrame 𝕜 v A B) (hA' : 0 < A') (hA : A' ≤ A)
    (hB : B ≤ B') :
    InnerProductSpace.IsHilbertFrame 𝕜 v A' B' := by
  rw [InnerProductSpace.isHilbertFrame_iff] at hf ⊢
  refine ⟨hA', (hA.trans hf.2.1).trans hB, fun x ↦ ⟨(hf.2.2 x).1, ?_, ?_⟩⟩
  · exact (mul_le_mul_of_nonneg_right hA (sq_nonneg _)).trans (hf.2.2 x).2.1
  · exact (hf.2.2 x).2.2.trans (mul_le_mul_of_nonneg_right hB (sq_nonneg _))

/-- Global oblique MG-duality implies a.e. local frames with mutual fiberwise reproducing
formulas. -/
theorem thm_1_3_i_to_iii {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μX] [SigmaFinite μM]
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) [Finite ι] [Finite κ]
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    ObliqueMGDualExists μM g A B → LocalFramesReproducingExists μX A B := by
  rintro ⟨r, f', g', hObl, hspA, hspB⟩
  obtain ⟨A₁, B₁, _, hf'_frame, hg'_bess, _⟩ :=
    isAlternateMGDual_iff.1 (isObliqueMGDual_iff.1 hObl).1
  obtain ⟨A₂, B₂, _, hg'_frame, hf'_bess, _⟩ :=
    isAlternateMGDual_iff.1 (isObliqueMGDual_iff.1 hObl).2
  have hf_ae := (isContinuousFrame_mgSpace_iff_isHilbertFrame_ae hg f' A₁ B₁).1 hf'_frame
  have hg_ae := (isContinuousFrame_mgSpace_iff_isHilbertFrame_ae hg g' A₂ B₂).1 hg'_frame
  have hrep_f := ((prop_2_4_isAlternateMGDual_tfae hg hf'_frame hg'_bess).out 1 2).1
    (isObliqueMGDual_iff.1 hObl).1
  have hrep_g := ((prop_2_4_isAlternateMGDual_tfae hg hg'_frame hf'_bess).out 1 2).1
    (isObliqueMGDual_iff.1 hObl).2
  have hrf := rangeFunction_eq_ae_of_mgSpace_eq hg hspA
  have hrg := rangeFunction_eq_ae_of_mgSpace_eq hg hspB
  refine ⟨r, f', g', ?_⟩
  filter_upwards [hf_ae.2.2, hg_ae.2.2, hrep_f, hrep_g, hrf, hrg]
    with x hfx hgx hrx_f hrx_g heq_f heq_g
  refine ⟨⟨A₁, B₁, fun hmem ↦ isHilbertFrame_subtype_congr heq_f hfx⟩,
    ⟨A₂, B₂, fun hmem ↦ isHilbertFrame_subtype_congr heq_g hgx⟩, fun i ↦ ?_,
    fun u hu ↦ ?_, fun v hv ↦ ?_⟩
  · exact ⟨heq_f ▸ generator_mem_rangeFunction f' x i,
      heq_g ▸ generator_mem_rangeFunction g' x i⟩
  · have h := hrx_f u (heq_f.symm ▸ hu)
    rw [localSynthesis_apply] at h
    simpa [localAnalysis_apply] using h.symm
  · have h := hrx_g v (heq_g.symm ▸ hv)
    rw [localSynthesis_apply] at h
    simpa [localAnalysis_apply] using h.symm

/-- Global strict positivity of both infimum cosine angles implies a.e. strict positivity of
both local infimum cosine angles. -/
theorem thm_1_3_ii_to_iv {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [SigmaFinite μX]
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) [Finite ι] [Finite κ]
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    (0 < (mgSpace g A).infCosineAngle (mgSpace g B) ∧
        0 < (mgSpace g B).infCosineAngle (mgSpace g A)) →
      ∀ᵐ x ∂μX, 0 < (rangeFunction A x).infCosineAngle (rangeFunction B x) ∧
        0 < (rangeFunction B x).infCosineAngle (rangeFunction A x) := by
  rintro ⟨h1, h2⟩
  obtain ⟨δ₁, hδ₁, hae₁⟩ := (infCosineAngle_mgSpace_pos_iff hg A B).1 h1
  obtain ⟨δ₂, hδ₂, hae₂⟩ := (infCosineAngle_mgSpace_pos_iff hg B A).1 h2
  filter_upwards [hae₁, hae₂] with x hx₁ hx₂
  exact ⟨hδ₁.trans_le hx₁, hδ₂.trans_le hx₂⟩

private lemma infCosineAngle_pos_of_local_reproducing {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V W : Submodule ℂ H) [W.HasOrthogonalProjection] {r : ℕ}
    (f g : Fin r → H) (hgmem : ∀ i, g i ∈ W)
    (hrep : ∀ u ∈ V, u = ∑ i : Fin r, ⟪g i, u⟫_ℂ • f i) :
    0 < V.infCosineAngle W := by
  by_cases hV : V = ⊥
  · rw [hV, Submodule.infCosineAngle_bot_left]
    exact zero_lt_one
  · let M : ℝ := ∑ i : Fin r, ‖g i‖ * ‖f i‖ + 1
    have hM : 0 < M := by positivity
    refine (inv_pos.mpr hM).trans_le ((Submodule.le_infCosineAngle_iff V W hV).2 fun u hu ↦ ?_)
    refine (inv_mul_le_iff₀ hM).mpr ?_
    have hP : ∀ i : Fin r, ⟪g i, u⟫_ℂ = ⟪g i, W.starProjection u⟫_ℂ := fun i ↦ by
      rw [← W.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (hgmem i)]
    calc ‖u‖ = ‖∑ i : Fin r, ⟪g i, u⟫_ℂ • f i‖ := by rw [← hrep u hu]
      _ = ‖∑ i : Fin r, ⟪g i, W.starProjection u⟫_ℂ • f i‖ := by simp_rw [hP]
      _ ≤ ∑ i : Fin r, ‖⟪g i, W.starProjection u⟫_ℂ‖ * ‖f i‖ :=
            (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ (norm_smul _ _).le)
      _ ≤ ∑ i : Fin r, (‖g i‖ * ‖W.starProjection u‖) * ‖f i‖ :=
            Finset.sum_le_sum fun i _ ↦
              mul_le_mul_of_nonneg_right (norm_inner_le_norm _ _) (norm_nonneg _)
      _ = (∑ i : Fin r, ‖g i‖ * ‖f i‖) * ‖W.starProjection u‖ := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ by ring
      _ ≤ M * ‖W.starProjection u‖ :=
            mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg _)

/-- Existence of a.e. local reproducing frames implies a.e. strict positivity of both local
infimum cosine angles. -/
theorem thm_1_3_iii_to_iv {X H ι κ : Type*} [MeasurableSpace X] [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {μX : Measure X} [Finite ι] [Finite κ]
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    LocalFramesReproducingExists μX A B →
      ∀ᵐ x ∂μX, 0 < (rangeFunction A x).infCosineAngle (rangeFunction B x) ∧
        0 < (rangeFunction B x).infCosineAngle (rangeFunction A x) := by
  rintro ⟨r, f', g', hae⟩
  filter_upwards [hae] with x ⟨_, _, hmem, hrepA, hrepB⟩
  exact ⟨infCosineAngle_pos_of_local_reproducing (rangeFunction A x) (rangeFunction B x)
      (fun i ↦ (f' i : X → H) x) (fun i ↦ (g' i : X → H) x) (fun i ↦ (hmem i).2) hrepA,
    infCosineAngle_pos_of_local_reproducing (rangeFunction B x) (rangeFunction A x)
      (fun i ↦ (g' i : X → H) x) (fun i ↦ (f' i : X → H) x) (fun i ↦ (hmem i).1) hrepB⟩

end Theorem13TrueImplications

section Counterexamples

private def B_dFun : Fin 1 → Lp HCoset 2 μDual :=
  B_rot dFun measurable_dFun.aestronglyMeasurable fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩

private lemma witness_iv_not_to_iii :
    (∀ᵐ α ∂μDual,
      0 < (rangeFunction A_e₀ α).infCosineAngle (rangeFunction B_dFun α) ∧
        0 < (rangeFunction B_dFun α).infCosineAngle (rangeFunction A_e₀ α)) ∧
    ¬ LocalFramesReproducingExists μDual A_e₀ B_dFun := by
  refine ⟨?_, ?_⟩
  · filter_upwards
      [infCosineAngle_rangeFunction_A_e₀_B_rot_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩),
      infCosineAngle_rangeFunction_B_rot_A_e₀_ae dFun measurable_dFun.aestronglyMeasurable
        (fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩), ae_dFun_pos] with α h1 h2 hpos
    exact ⟨h1.symm ▸ hpos, h2.symm ▸ hpos⟩
  · rintro ⟨r, f', g', hae⟩
    exact not_exists_local_reproducing_dFun f' g'
      (fun i ↦ Eventually.mono hae fun α hα ↦ (hα.2.2.1 i).2)
      (Eventually.mono hae fun α hα ↦ hα.2.2.2.1)

/-- Concrete harmonic-analysis counterexample showing that a.e. positivity of local infimum
cosine angles does not imply existence of `L²` local reproducing frames. -/
theorem thm_1_3_iv_not_to_iii :
    ∃ A B : Fin 1 → Lp HCoset 2 μDual,
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) ∧
      (∀ᵐ α ∂μDual,
        0 < (rangeFunction A α).infCosineAngle (rangeFunction B α) ∧
          0 < (rangeFunction B α).infCosineAngle (rangeFunction A α)) ∧
      ¬ LocalFramesReproducingExists μDual A B :=
  ⟨A_e₀, B_dFun, isParsevalDetermining_XDual, witness_iv_not_to_iii.1, witness_iv_not_to_iii.2⟩

/-- Explicit universal refutation of Theorem 1.3 `(iv) → (iii)` under all standing hypotheses of
`arXiv:2301.07448v1` (finite/σ-finite measures, separable `H` and `L²(X)`, Parseval determining `g`,
and `(1, 1)`-continuous MG frames for `mgSpace g A` and `mgSpace g B`). -/
theorem not_thm_1_3_iv_to_iii :
    ¬ ∀ (X M H ι κ : Type) [MeasurableSpace X] [MeasurableSpace M]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (μX : Measure X) (μM : Measure M)
      [IsFiniteMeasure μX] [SigmaFinite μX] [SigmaFinite μM]
      [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace (Lp ℂ 2 μX)]
      [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
      (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX),
      IsParsevalDetermining μX μM g →
      IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) 1 1 →
      IsContinuousFrame (μM.prod Measure.count) (mgSystem g B) (mgSpace g B) 1 1 →
      (∀ᵐ x ∂μX,
        0 < (rangeFunction A x).infCosineAngle (rangeFunction B x) ∧
          0 < (rangeFunction B x).infCosineAngle (rangeFunction A x)) →
      LocalFramesReproducingExists μX A B := fun hAll ↦
  witness_iv_not_to_iii.2
    (@hAll XDual Γℤ HCoset (Fin 1) (Fin 1) _ _ _ _ _ μDual (Measure.count : Measure Γℤ)
      inferInstance inferInstance inferInstance separableSpace_HCoset separableSpace_lp_μDual
      inferInstance inferInstance inferInstance inferInstance
      (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀ B_dFun
      isParsevalDetermining_XDual isContinuousFrame_mgSpace_A_e₀
      (isContinuousFrame_mgSpace_B_rot dFun measurable_dFun.aestronglyMeasurable
        fun α ↦ ⟨dFun_nonneg α, dFun_le_one α⟩)
      witness_iv_not_to_iii.1)

private def B_sqrt_dFun : Fin 1 → Lp HCoset 2 μDual :=
  B_rot (fun α ↦ Real.sqrt (dFun α)) measurable_dFun.sqrt.aestronglyMeasurable
    fun α ↦ ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (dFun_le_one α)).trans_eq Real.sqrt_one⟩

private lemma witness_iii_not_to_ii :
    LocalFramesReproducingExists μDual A_e₀ B_sqrt_dFun ∧
    ¬ (0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀).infCosineAngle
          (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B_sqrt_dFun) ∧
        0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B_sqrt_dFun).infCosineAngle
          (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀)) ∧
    ¬ ObliqueMGDualExists (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀ B_sqrt_dFun := by
  have hloc : LocalFramesReproducingExists μDual A_e₀ B_sqrt_dFun := by
    obtain ⟨f', g', h1, h2, h3⟩ := exists_local_frames_reproducing_sqrt_dFun
    refine ⟨1, f', g', ?_⟩
    filter_upwards [h1, h2, h3] with α ⟨A₀, B₀, hfA, hgB⟩ hmem ⟨hrA, hrB⟩
    exact ⟨⟨A₀, B₀, hfA⟩, ⟨A₀, B₀, hgB⟩, hmem, hrA, hrB⟩
  have hnot : ¬ (0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀).infCosineAngle
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B_sqrt_dFun) ∧
      0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B_sqrt_dFun).infCosineAngle
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀)) := by
    intro ⟨h1, _⟩
    have h0 := infCosineAngle_mgSpace_A_e₀_B_rot_eq_zero (fun α ↦ Real.sqrt (dFun α))
      measurable_dFun.sqrt.aestronglyMeasurable
      (fun α ↦ ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (dFun_le_one α)).trans_eq Real.sqrt_one⟩)
      (fun _ hε ↦ measure_sqrt_dFun_lt_pos hε)
    dsimp only [B_sqrt_dFun] at h1
    rw [h0] at h1
    exact lt_irrefl 0 h1
  refine ⟨hloc, hnot, fun hObl ↦ hnot ?_⟩
  exact (thm_1_3_i_iff_ii isParsevalDetermining_XDual A_e₀ B_sqrt_dFun).1 hObl

/-- Concrete harmonic-analysis counterexample showing that existence of unrestricted `L²` local
reproducing frames does not imply global positive infimum cosine angles or existence of an
oblique MG-dual pair. -/
theorem thm_1_3_iii_not_to_ii :
    ∃ A B : Fin 1 → Lp HCoset 2 μDual,
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) ∧
      LocalFramesReproducingExists μDual A B ∧
      ¬ (0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A).infCosineAngle
            (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B) ∧
          0 < (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B).infCosineAngle
            (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A)) ∧
      ¬ ObliqueMGDualExists (Measure.count : Measure Γℤ)
          (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A B :=
  ⟨A_e₀, B_sqrt_dFun, isParsevalDetermining_XDual,
    witness_iii_not_to_ii.1, witness_iii_not_to_ii.2.1, witness_iii_not_to_ii.2.2⟩

/-- Explicit universal refutation of Theorem 1.3 `(iii) → (ii)` (and hence `(iii) → (i)`) under all
standing hypotheses of `arXiv:2301.07448v1` (finite/σ-finite measures, separable `H` and `L²(X)`,
Parseval determining `g`, and `(1, 1)`-continuous MG frames for `mgSpace g A` and `mgSpace g B`). -/
theorem not_thm_1_3_iii_to_ii :
    ¬ ∀ (X M H ι κ : Type) [MeasurableSpace X] [MeasurableSpace M]
      [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (μX : Measure X) (μM : Measure M)
      [IsFiniteMeasure μX] [SigmaFinite μX] [SigmaFinite μM]
      [TopologicalSpace.SeparableSpace H] [TopologicalSpace.SeparableSpace (Lp ℂ 2 μX)]
      [Fintype ι] [Fintype κ] [MeasurableSpace ι] [MeasurableSpace κ]
      (g : M → Lp ℂ ∞ μX) (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX),
      IsParsevalDetermining μX μM g →
      IsContinuousFrame (μM.prod Measure.count) (mgSystem g A) (mgSpace g A) 1 1 →
      IsContinuousFrame (μM.prod Measure.count) (mgSystem g B) (mgSpace g B) 1 1 →
      LocalFramesReproducingExists μX A B →
      0 < (mgSpace g A).infCosineAngle (mgSpace g B) ∧
        0 < (mgSpace g B).infCosineAngle (mgSpace g A) := fun hAll ↦
  witness_iii_not_to_ii.2.1
    (@hAll XDual Γℤ HCoset (Fin 1) (Fin 1) _ _ _ _ _ μDual (Measure.count : Measure Γℤ)
      inferInstance inferInstance inferInstance separableSpace_HCoset separableSpace_lp_μDual
      inferInstance inferInstance inferInstance inferInstance
      (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A_e₀ B_sqrt_dFun
      isParsevalDetermining_XDual isContinuousFrame_mgSpace_A_e₀
      (isContinuousFrame_mgSpace_B_rot (fun α ↦ Real.sqrt (dFun α))
        measurable_dFun.sqrt.aestronglyMeasurable
        fun α ↦ ⟨Real.sqrt_nonneg _, (Real.sqrt_le_sqrt (dFun_le_one α)).trans_eq Real.sqrt_one⟩)
      witness_iii_not_to_ii.1)

end Counterexamples

section RepairedTFAEAndWitness

/-- Existence of `L²` generator families `f', g'` forming a.e. pointwise finite Hilbert frames
with uniform global frame bounds `0 < A₀ ≤ B₀` and mutually reproducing `rangeFunction A x` and
`rangeFunction B x` a.e. -/
def UniformLocalFramesReproducingExists {X H ι κ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μX : Measure X)
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) : Prop :=
  ∃ (r : ℕ) (f' g' : Fin r → Lp H 2 μX) (A₀ B₀ : ℝ), 0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ᵐ x ∂μX,
    (∀ hmem : ∀ i, (f' i : X → H) x ∈ rangeFunction A x,
      InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ (⟨(f' i : X → H) x, hmem i⟩ : rangeFunction A x)) A₀ B₀) ∧
    (∀ hmem : ∀ i, (g' i : X → H) x ∈ rangeFunction B x,
      InnerProductSpace.IsHilbertFrame ℂ
        (fun i ↦ (⟨(g' i : X → H) x, hmem i⟩ : rangeFunction B x)) A₀ B₀) ∧
    (∀ i, (f' i : X → H) x ∈ rangeFunction A x ∧ (g' i : X → H) x ∈ rangeFunction B x) ∧
    (∀ u ∈ rangeFunction A x,
      u = ∑ i : Fin r, ⟪(g' i : X → H) x, u⟫_ℂ • (f' i : X → H) x) ∧
    (∀ v ∈ rangeFunction B x,
      v = ∑ i : Fin r, ⟪(f' i : X → H) x, v⟫_ℂ • (g' i : X → H) x)

/-- Definitional characterization of `UniformLocalFramesReproducingExists`. -/
theorem uniformLocalFramesReproducingExists_def {X H ι κ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] (μX : Measure X)
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    UniformLocalFramesReproducingExists μX A B =
      (∃ (r : ℕ) (f' g' : Fin r → Lp H 2 μX) (A₀ B₀ : ℝ), 0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ᵐ x ∂μX,
        (∀ hmem : ∀ i, (f' i : X → H) x ∈ rangeFunction A x,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(f' i : X → H) x, hmem i⟩ : rangeFunction A x)) A₀ B₀) ∧
        (∀ hmem : ∀ i, (g' i : X → H) x ∈ rangeFunction B x,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(g' i : X → H) x, hmem i⟩ : rangeFunction B x)) A₀ B₀) ∧
        (∀ i, (f' i : X → H) x ∈ rangeFunction A x ∧ (g' i : X → H) x ∈ rangeFunction B x) ∧
        (∀ u ∈ rangeFunction A x,
          u = ∑ i : Fin r, ⟪(g' i : X → H) x, u⟫_ℂ • (f' i : X → H) x) ∧
        (∀ v ∈ rangeFunction B x,
          v = ∑ i : Fin r, ⟪(f' i : X → H) x, v⟫_ℂ • (g' i : X → H) x)) := by
  rfl

/-- Characterization of `UniformLocalFramesReproducingExists`. -/
@[simp, grind =]
theorem uniformLocalFramesReproducingExists_iff {X H ι κ : Type*} [MeasurableSpace X]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {μX : Measure X}
    {A : ι → Lp H 2 μX} {B : κ → Lp H 2 μX} :
    UniformLocalFramesReproducingExists μX A B ↔
      ∃ (r : ℕ) (f' g' : Fin r → Lp H 2 μX) (A₀ B₀ : ℝ), 0 < A₀ ∧ A₀ ≤ B₀ ∧ ∀ᵐ x ∂μX,
        (∀ hmem : ∀ i, (f' i : X → H) x ∈ rangeFunction A x,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(f' i : X → H) x, hmem i⟩ : rangeFunction A x)) A₀ B₀) ∧
        (∀ hmem : ∀ i, (g' i : X → H) x ∈ rangeFunction B x,
          InnerProductSpace.IsHilbertFrame ℂ
            (fun i ↦ (⟨(g' i : X → H) x, hmem i⟩ : rangeFunction B x)) A₀ B₀) ∧
        (∀ i, (f' i : X → H) x ∈ rangeFunction A x ∧ (g' i : X → H) x ∈ rangeFunction B x) ∧
        (∀ u ∈ rangeFunction A x,
          u = ∑ i : Fin r, ⟪(g' i : X → H) x, u⟫_ℂ • (f' i : X → H) x) ∧
        (∀ v ∈ rangeFunction B x,
          v = ∑ i : Fin r, ⟪(f' i : X → H) x, v⟫_ℂ • (g' i : X → H) x) := by
  rfl

private lemma norm_sum_smul_le_of_bessel_on_submodule {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V : Submodule ℂ H) {r : ℕ} (f : Fin r → H) {A₀ B₀ : ℝ}
    (hfmem : ∀ i, f i ∈ V)
    (hframe : InnerProductSpace.IsHilbertFrame ℂ
      (fun i ↦ (⟨f i, hfmem i⟩ : V)) A₀ B₀)
    (c : Fin r → ℂ) :
    ‖∑ i : Fin r, c i • f i‖ ≤ √B₀ * √(∑ i : Fin r, ‖c i‖ ^ 2) := by
  let v : H := ∑ i : Fin r, c i • f i
  have hv_mem : v ∈ V := sum_mem fun i _ ↦ Submodule.smul_mem _ _ (hfmem i)
  have hfr := InnerProductSpace.isHilbertFrame_iff.mp hframe
  have hB₀ : 0 ≤ B₀ := (hfr.1.trans_le hfr.2.1).le
  by_cases hv0 : v = 0
  · change ‖v‖ ≤ _
    rw [hv0, norm_zero]
    positivity
  · have hv_pos : 0 < ‖v‖ := norm_pos_iff.mpr hv0
    have hupper : ∑ i : Fin r, ‖⟪f i, v⟫_ℂ‖ ^ 2 ≤ B₀ * ‖v‖ ^ 2 := by
      have hts := (hfr.2.2 ⟨v, hv_mem⟩).2.2
      rwa [tsum_fintype] at hts
    have hcs : ‖v‖ ^ 2 ≤ √(∑ i : Fin r, ‖c i‖ ^ 2) * √(∑ i : Fin r, ‖⟪f i, v⟫_ℂ‖ ^ 2) := by
      have heq : ‖v‖ ^ 2 = RCLike.re (∑ i : Fin r, star (c i) * ⟪f i, v⟫_ℂ) := by
        rw [← inner_self_eq_norm_sq (𝕜 := ℂ) v]
        congr 1
        conv_lhs => rw [show v = ∑ i : Fin r, c i • f i from rfl]
        rw [sum_inner]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [inner_smul_left, starRingEnd_apply]
      calc ‖v‖ ^ 2 = RCLike.re (∑ i : Fin r, star (c i) * ⟪f i, v⟫_ℂ) := heq
        _ ≤ ‖∑ i : Fin r, star (c i) * ⟪f i, v⟫_ℂ‖ := RCLike.re_le_norm _
        _ ≤ ∑ i : Fin r, ‖c i‖ * ‖⟪f i, v⟫_ℂ‖ :=
              (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ by
                rw [norm_mul, norm_star])
        _ = √((∑ i : Fin r, ‖c i‖ * ‖⟪f i, v⟫_ℂ‖) ^ 2) :=
              (Real.sqrt_sq (Finset.sum_nonneg fun _ _ ↦ by positivity)).symm
        _ ≤ √((∑ i : Fin r, ‖c i‖ ^ 2) * (∑ i : Fin r, ‖⟪f i, v⟫_ℂ‖ ^ 2)) :=
              Real.sqrt_le_sqrt (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _)
        _ = √(∑ i : Fin r, ‖c i‖ ^ 2) * √(∑ i : Fin r, ‖⟪f i, v⟫_ℂ‖ ^ 2) :=
              Real.sqrt_mul (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) _
    have hprod : ‖v‖ ^ 2 ≤ (√B₀ * √(∑ i : Fin r, ‖c i‖ ^ 2)) * ‖v‖ := by
      calc ‖v‖ ^ 2 ≤ √(∑ i : Fin r, ‖c i‖ ^ 2) * √(∑ i : Fin r, ‖⟪f i, v⟫_ℂ‖ ^ 2) := hcs
        _ ≤ √(∑ i : Fin r, ‖c i‖ ^ 2) * √(B₀ * ‖v‖ ^ 2) := by
              gcongr
        _ = √(∑ i : Fin r, ‖c i‖ ^ 2) * (√B₀ * ‖v‖) := by
              rw [Real.sqrt_mul hB₀, Real.sqrt_sq (norm_nonneg _)]
        _ = (√B₀ * √(∑ i : Fin r, ‖c i‖ ^ 2)) * ‖v‖ := by ring
    exact le_of_mul_le_mul_right (by simpa [sq] using hprod) hv_pos

private lemma infCosineAngle_ge_inv_of_uniform_frames {H : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (V W : Submodule ℂ H) [W.HasOrthogonalProjection] {r : ℕ}
    (f g : Fin r → H) {A₀ B₀ : ℝ} (hfmem : ∀ i, f i ∈ V) (hgmem : ∀ i, g i ∈ W)
    (hfframe : InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨f i, hfmem i⟩ : V)) A₀ B₀)
    (hgframe : InnerProductSpace.IsHilbertFrame ℂ (fun i ↦ (⟨g i, hgmem i⟩ : W)) A₀ B₀)
    (hrep : ∀ u ∈ V, u = ∑ i : Fin r, ⟪g i, u⟫_ℂ • f i) :
    min B₀⁻¹ 1 ≤ V.infCosineAngle W := by
  by_cases hV : V = ⊥
  · rw [hV, Submodule.infCosineAngle_bot_left]
    exact min_le_right _ _
  · have hfr := InnerProductSpace.isHilbertFrame_iff.mp hfframe
    have hB₀ : 0 < B₀ := hfr.1.trans_le hfr.2.1
    refine (min_le_left _ _).trans ((Submodule.le_infCosineAngle_iff V W hV).2 fun u hu ↦ ?_)
    refine (inv_mul_le_iff₀ hB₀).mpr ?_
    have hP : ∀ i : Fin r, ⟪g i, u⟫_ℂ = ⟪g i, W.starProjection u⟫_ℂ := fun i ↦ by
      rw [← W.inner_starProjection_left_eq_right,
        Submodule.starProjection_eq_self_iff.2 (hgmem i)]
    have hsyn := norm_sum_smul_le_of_bessel_on_submodule V f hfmem hfframe
      (fun i ↦ ⟪g i, W.starProjection u⟫_ℂ)
    have hana :
        ∑ i : Fin r, ‖⟪g i, W.starProjection u⟫_ℂ‖ ^ 2 ≤ B₀ * ‖W.starProjection u‖ ^ 2 := by
      have hts := ((InnerProductSpace.isHilbertFrame_iff.mp hgframe).2.2
        ⟨W.starProjection u, Submodule.starProjection_apply_mem _ _⟩).2.2
      rwa [tsum_fintype] at hts
    calc ‖u‖ = ‖∑ i : Fin r, ⟪g i, W.starProjection u⟫_ℂ • f i‖ := by
            conv_lhs => rw [hrep u hu]
            simp_rw [hP]
      _ ≤ √B₀ * √(∑ i : Fin r, ‖⟪g i, W.starProjection u⟫_ℂ‖ ^ 2) := hsyn
      _ ≤ √B₀ * √(B₀ * ‖W.starProjection u‖ ^ 2) := by gcongr
      _ = √B₀ * (√B₀ * ‖W.starProjection u‖) := by
            rw [Real.sqrt_mul hB₀.le, Real.sqrt_sq (norm_nonneg _)]
      _ = B₀ * ‖W.starProjection u‖ := by
            rw [← mul_assoc, Real.mul_self_sqrt hB₀.le]

/-- Repaired sharp four-way equivalence for oblique MG-duals: global oblique MG-dual existence,
global positive infimum cosine angles, uniform-bound local reproducing frames, and uniform a.e.
positive local infimum cosine angles are equivalent. -/
theorem thm_1_3_repaired_tfae {X M H ι κ : Type*} [MeasurableSpace X] [MeasurableSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {μX : Measure X} {μM : Measure M} [IsFiniteMeasure μX] [SigmaFinite μM]
    {g : M → Lp ℂ ∞ μX} (hg : IsParsevalDetermining μX μM g) [Finite ι] [Finite κ]
    (A : ι → Lp H 2 μX) (B : κ → Lp H 2 μX) :
    [ObliqueMGDualExists μM g A B,
     0 < (mgSpace g A).infCosineAngle (mgSpace g B) ∧
       0 < (mgSpace g B).infCosineAngle (mgSpace g A),
     UniformLocalFramesReproducingExists μX A B,
     ∃ δ > 0, ∀ᵐ x ∂μX,
       δ ≤ (rangeFunction A x).infCosineAngle (rangeFunction B x) ∧
         δ ≤ (rangeFunction B x).infCosineAngle (rangeFunction A x)].TFAE := by
  tfae_have 1 ↔ 2 := thm_1_3_i_iff_ii hg A B
  tfae_have 1 → 3 := by
    rintro ⟨r, f', g', hObl, hspA, hspB⟩
    obtain ⟨A₁, B₁, _, hf'_frame, hg'_bess, _⟩ :=
      isAlternateMGDual_iff.1 (isObliqueMGDual_iff.1 hObl).1
    obtain ⟨A₂, B₂, _, hg'_frame, hf'_bess, _⟩ :=
      isAlternateMGDual_iff.1 (isObliqueMGDual_iff.1 hObl).2
    have hA₀ : 0 < min A₁ A₂ := lt_min hf'_frame.pos hg'_frame.pos
    have hAB : min A₁ A₂ ≤ max B₁ B₂ :=
      (min_le_left _ _).trans (hf'_frame.le.trans (le_max_left _ _))
    have hf_ae := (isContinuousFrame_mgSpace_iff_isHilbertFrame_ae hg f' A₁ B₁).1 hf'_frame
    have hg_ae := (isContinuousFrame_mgSpace_iff_isHilbertFrame_ae hg g' A₂ B₂).1 hg'_frame
    have hrep_f := ((prop_2_4_isAlternateMGDual_tfae hg hf'_frame hg'_bess).out 1 2).1
      (isObliqueMGDual_iff.1 hObl).1
    have hrep_g := ((prop_2_4_isAlternateMGDual_tfae hg hg'_frame hf'_bess).out 1 2).1
      (isObliqueMGDual_iff.1 hObl).2
    have hrf := rangeFunction_eq_ae_of_mgSpace_eq hg hspA
    have hrg := rangeFunction_eq_ae_of_mgSpace_eq hg hspB
    refine ⟨r, f', g', min A₁ A₂, max B₁ B₂, hA₀, hAB, ?_⟩
    filter_upwards [hf_ae.2.2, hg_ae.2.2, hrep_f, hrep_g, hrf, hrg]
      with x hfx hgx hrx_f hrx_g heq_f heq_g
    refine ⟨fun hmem ↦ isHilbertFrame_mono (isHilbertFrame_subtype_congr heq_f hfx)
        hA₀ (min_le_left _ _) (le_max_left _ _),
      fun hmem ↦ isHilbertFrame_mono (isHilbertFrame_subtype_congr heq_g hgx)
        hA₀ (min_le_right _ _) (le_max_right _ _),
      fun i ↦ ⟨heq_f ▸ generator_mem_rangeFunction f' x i,
        heq_g ▸ generator_mem_rangeFunction g' x i⟩,
      fun u hu ↦ ?_, fun v hv ↦ ?_⟩
    · have h := hrx_f u (heq_f.symm ▸ hu)
      rw [localSynthesis_apply] at h
      simpa [localAnalysis_apply] using h.symm
    · have h := hrx_g v (heq_g.symm ▸ hv)
      rw [localSynthesis_apply] at h
      simpa [localAnalysis_apply] using h.symm
  tfae_have 3 → 4 := by
    rintro ⟨r, f', g', A₀, B₀, hA₀, hAB, hae⟩
    have hB₀ : 0 < B₀ := hA₀.trans_le hAB
    refine ⟨min B₀⁻¹ 1, lt_min (inv_pos.mpr hB₀) zero_lt_one, ?_⟩
    filter_upwards [hae] with x ⟨hfx, hgx, hmem, hrepA, hrepB⟩
    have hfmem : ∀ i, (f' i : X → H) x ∈ rangeFunction A x := fun i ↦ (hmem i).1
    have hgmem : ∀ i, (g' i : X → H) x ∈ rangeFunction B x := fun i ↦ (hmem i).2
    exact ⟨infCosineAngle_ge_inv_of_uniform_frames (rangeFunction A x) (rangeFunction B x)
        (fun i ↦ (f' i : X → H) x) (fun i ↦ (g' i : X → H) x) hfmem hgmem
        (hfx hfmem) (hgx hgmem) hrepA,
      infCosineAngle_ge_inv_of_uniform_frames (rangeFunction B x) (rangeFunction A x)
        (fun i ↦ (g' i : X → H) x) (fun i ↦ (f' i : X → H) x) hgmem hfmem
        (hgx hgmem) (hfx hfmem) hrepB⟩
  tfae_have 4 → 2 := by
    rintro ⟨δ, hδ, hae⟩
    exact ⟨(infCosineAngle_mgSpace_pos_iff hg A B).2 ⟨δ, hδ, Eventually.mono hae fun _ h ↦ h.1⟩,
      (infCosineAngle_mgSpace_pos_iff hg B A).2 ⟨δ, hδ, Eventually.mono hae fun _ h ↦ h.2⟩⟩
  tfae_finish

/-- Non-degenerate oblique MG-dual witness on `XDual` with strictly intermediate infimum cosine
angles `R(S_D(A), S_D(B)) = R(S_D(B), S_D(A)) = 2⁻¹` and distinct subspaces `S_D(A) ≠ S_D(B)`. -/
theorem exists_nondegenerate_obliqueDual_witness :
    ∃ A B : Fin 1 → Lp HCoset 2 μDual,
      IsParsevalDetermining μDual (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) ∧
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A).infCosineAngle
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B) = 2⁻¹ ∧
      (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B).infCosineAngle
        (mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A) = 2⁻¹ ∧
      mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A ≠
        mgSpace (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) B ∧
      ObliqueMGDualExists (Measure.count : Measure Γℤ)
        (fun γ : Γℤ ↦ PontryaginDual.dualEvalLp γ) A B := by
  let g : Γℤ → Lp ℂ ∞ μDual := fun γ ↦ PontryaginDual.dualEvalLp γ
  let w : XDual → ℝ := fun _ ↦ 2⁻¹
  have hw_meas : AEStronglyMeasurable w μDual := aestronglyMeasurable_const
  have hw_bnd : ∀ α, 0 ≤ w α ∧ w α ≤ 1 := fun _ ↦ ⟨by norm_num, by norm_num⟩
  let A : Fin 1 → Lp HCoset 2 μDual := A_e₀
  let B : Fin 1 → Lp HCoset 2 μDual := B_rot w hw_meas hw_bnd
  have hsupp_ae : ∀ᵐ α ∂μDual, α ∈ mgSupport A := by
    filter_upwards [rangeFunction_A_e₀_ae] with α hα
    rw [mem_mgSupport_iff, hα]
    intro hbot
    have he0 : e₀ = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ Submodule.mem_span_singleton_self e₀)
    have hnorm0 := norm_e₀
    rw [he0, norm_zero] at hnorm0
    exact zero_ne_one hnorm0
  have hinfAB_ae := infCosineAngle_rangeFunction_A_e₀_B_rot_ae w hw_meas hw_bnd
  have hinfBA_ae := infCosineAngle_rangeFunction_B_rot_A_e₀_ae w hw_meas hw_bnd
  have hgeAB : 2⁻¹ ≤ (mgSpace g A).infCosineAngle (mgSpace g B) := by
    refine (le_infCosineAngle_mgSpace_iff_ae isParsevalDetermining_XDual A B
      (by norm_num) (by norm_num)).2 ?_
    filter_upwards [hinfAB_ae] with α hα _
    exact hα.ge
  have hleAB : (mgSpace g A).infCosineAngle (mgSpace g B) ≤ 2⁻¹ := by
    by_contra! hlt
    have hae := (le_infCosineAngle_mgSpace_iff_ae isParsevalDetermining_XDual A B
      (Submodule.infCosineAngle_nonneg _ _) (Submodule.infCosineAngle_le_one _ _)).1 le_rfl
    obtain ⟨α, hα1, hα2, hα3⟩ := (hae.and (hsupp_ae.and hinfAB_ae)).exists
    have hle := hα1 hα2
    rw [hα3] at hle
    exact (hle.trans_lt hlt).false
  have hAB : (mgSpace g A).infCosineAngle (mgSpace g B) = 2⁻¹ := le_antisymm hleAB hgeAB
  have hgeBA : 2⁻¹ ≤ (mgSpace g B).infCosineAngle (mgSpace g A) := by
    refine (le_infCosineAngle_mgSpace_iff_ae isParsevalDetermining_XDual B A
      (by norm_num) (by norm_num)).2 ?_
    filter_upwards [hinfBA_ae] with α hα _
    exact hα.ge
  have hBA : (mgSpace g B).infCosineAngle (mgSpace g A) = 2⁻¹ := by
    have hposAB : 0 < (mgSpace g A).infCosineAngle (mgSpace g B) := hAB ▸ by norm_num
    have hposBA : 0 < (mgSpace g B).infCosineAngle (mgSpace g A) :=
      (by norm_num : (0 : ℝ) < 2⁻¹).trans_le hgeBA
    rw [Submodule.infCosineAngle_comm_of_pos _ _ hposBA hposAB, hAB]
  have hne : mgSpace g A ≠ mgSpace g B := fun heq ↦ by
    have h1 := hAB
    rw [heq, Submodule.infCosineAngle_self] at h1
    norm_num at h1
  have hObl : ObliqueMGDualExists (Measure.count : Measure Γℤ) g A B :=
    (thm_1_3_i_iff_ii isParsevalDetermining_XDual A B).2
      ⟨hAB ▸ by norm_num, hBA ▸ by norm_num⟩
  exact ⟨A, B, isParsevalDetermining_XDual, hAB, hBA, hne, hObl⟩

end RepairedTFAEAndWitness

end Papers.arxiv_2301_07448
