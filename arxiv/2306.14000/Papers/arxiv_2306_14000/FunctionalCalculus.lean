module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: E. Liflyand, A. Mirotin, "Algebras of
   Hausdorff Operators on the Real Line", arXiv:2306.14000, https://arxiv.org/abs/2306.14000,
   DOI: https://doi.org/10.1007/s10958-023-06275-7. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14000.BanachAlgebra

/-!
# Holomorphic Functional Calculus for Generalized Hausdorff Operator Algebras

This module formalizes Section 3 of E. Liflyand and A. Mirotin, *On Algebras of Hausdorff
Operators on the Real Line* (`main.tex`, `arXiv:2306.14000`):

1. **Spectrum characterization under `IsAdmissibleScale`**:
   Every generalized Hausdorff operator `hausdorffOp K a ...` with admissible scaling `a` contains
   `0` in its spectrum, and its spectrum equals
   `Set.range (φ₊ + φ₋) ∪ Set.range (φ₊ - φ₋) ∪ {0}` (and analogously for elements of
   `hausdorffSubalgebra a ha` in terms of the `(0, 0)` and `(0, 1)` entries of `hausdorffSymbol`).
2. **Closure under $0$-preserving holomorphic functional calculus**:
   If $T \in \mathcal{A}_a$ and $F$ is holomorphic on an open neighborhood $N$ of
   $\sigma(T) \cup \{0\}$ (or, equivalently, of $\sigma(T)$) with $F(0) = 0$, then
   $F(T) \in \mathcal{A}_a$ for both `ContinuousLinearMap.holoCalc` and
   `TauCeti.holomorphicCalculusOn`. We construct the explicit pullback kernels
   `(qPos, qNeg) : L1ConvStarAlgebra ℝ × L1ConvStarAlgebra ℝ` via the $0$-preserving continuous
   Wiener--Lévy theorem for `fourierC₀Angle`, establish the symbol formula for
   `holoCalcSubalgebra`, and connect the diagonal and off-diagonal symbol entries to the
   partial-fraction Cauchy contour integrals `cauchyIntegral_circulant_diag` and
   `cauchyIntegral_circulant_offDiag`.
3. **Classical specialization and concrete nonlinear witness**:
   Specialization to the classical Hausdorff operator algebra `classicalHausdorffAlgebraSet`
   (`a(u) = u⁻¹`), together with a concrete non-degenerate witness `witnessInvCubeScaledOp` on the
   nonlinear admissible scale `a(u) = u⁻¹ + u⁻¹ ^ 3` showing that
   `ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z ↦ z / (1 + z)) T₀` is a nonzero
   member of $\mathcal{A}_a$ with nonzero negative symbol component and nonzero off-diagonal
   output symbol entry.

## Main declarations

* `zero_mem_spectrum_hausdorffOp`,
  `spectrum_hausdorffOp_eq_range_union_zero`,
  `zero_mem_spectrum_of_mem_hausdorffAlgebraSet`,
  `zero_mem_spectrum_hausdorffSubalgebra`,
  `spectrum_hausdorffSubalgebra_eq`: spectrum characterization under
  `IsAdmissibleScale`.
* `holoCalc_hausdorffOp_eq_pullback`,
  `holoCalc_mem_hausdorffAlgebraSet`,
  `holoCalc_mem_hausdorffAlgebraSet_of_spectrum_subset`,
  `holoCalcSubalgebra`,
  `coe_holoCalcSubalgebra`,
  `hausdorffSymbol_holoCalc`,
  `holomorphicCalculusOn_mem_hausdorffAlgebraSet`,
  `holomorphicCalculusOn_mem_hausdorffSubalgebra`: closure of $\mathcal{A}_a$
  under $0$-preserving holomorphic functional calculus and symbol computation.
* `holoCalc_symbol_diag_eq_cauchyIntegral`,
  `holoCalc_symbol_offDiag_eq_cauchyIntegral`: Cauchy contour integral formulas
  for the diagonal and off-diagonal entries of
  `hausdorffSymbol a ha (holoCalcSubalgebra ...)`.
* `holoCalc_mem_classicalHausdorffAlgebraSet`,
  `zero_mem_spectrum_of_mem_classicalHausdorffAlgebraSet`,
  `holomorphicCalculusOn_mem_classicalHausdorffAlgebraSet`: specialization to
  the classical Hausdorff operator algebra `a(u) = u⁻¹`.
* `witnessScaledKernel`, `measurable_witnessScaledKernel`,
  `hasHausdorffWeight_witnessScaledKernel`,
  `witnessInvCubeScaledOp`,
  `norm_witnessInvCubeScaledOp_lt_half`,
  `spectrum_witnessInvCubeScaledOp_subset_ball_one`,
  `witnessInvCubeScaledOp_holoCalc_mem`,
  `witnessInvCubeScaledOp_ne_zero`,
  `truePhiNegC₀_witnessScaledKernel_ne_zero`,
  `witnessInvCubeScaledOp_holoCalc_ne_zero`,
  `hausdorffSymbol_witnessInvCubeScaledOp_holoCalc_offDiag_ne_zero`: concrete
  non-degenerate witness on `u ↦ u⁻¹ + u⁻¹ ^ 3`.

## Source correspondence

* `main.tex` (`arXiv:2306.14000`):
  * Section 3 (lines 250–339, citing `\cite[Theorem 2]{faa}` for the spectrum formula):
    `zero_mem_spectrum_hausdorffOp`,
    `spectrum_hausdorffOp_eq_range_union_zero`,
    `spectrum_hausdorffSubalgebra_eq`,
    `holoCalc_hausdorffOp_eq_pullback`,
    `holoCalc_mem_hausdorffAlgebraSet`,
    `holoCalc_mem_hausdorffAlgebraSet_of_spectrum_subset`,
    `holoCalcSubalgebra`,
    `hausdorffSymbol_holoCalc`,
    `holomorphicCalculusOn_mem_hausdorffAlgebraSet`,
    `holomorphicCalculusOn_mem_hausdorffSubalgebra`,
    `holoCalc_symbol_diag_eq_cauchyIntegral`,
    `holoCalc_symbol_offDiag_eq_cauchyIntegral`,
    `holoCalc_mem_classicalHausdorffAlgebraSet`,
    `holomorphicCalculusOn_mem_classicalHausdorffAlgebraSet`.

## Formalization notes

* Statement discrepancies in `main.tex` (`arXiv:2306.14000`),
  Section 3 (lines 273–297): the paper writes the off-diagonal entry of $(\lambda - \Phi)^{-1}$ as
  $-\varphi_- / \Delta$ and $F_2(z_1, z_2)$ with prefactor $-z_1 / (2\pi i)$, whereas the
  adjugate of $\lambda I_2 - \Phi$ has off-diagonal entry $+\varphi_-$, so the true off-diagonal
  contour representation `holoCalc_symbol_offDiag_eq_cauchyIntegral` uses $+\varphi_-$
  (`cauchyIntegral_circulant_offDiag`). In addition, under a general `IsAdmissibleScale a`, the
  Mellin symbol carries $|a(u)|^{-is}$ (`truePhiPosC₀`, `truePhiNegC₀`), reducing to $|u|^{is}$
  in the classical case `a(u) = u⁻¹`.
-/

public section

noncomputable section

open Complex Filter MeasureTheory Metric Set TopologicalSpace Topology TauCeti.Contour
open scoped BoundedContinuousFunction ENNReal InnerProductSpace Matrix
  Matrix.Norms.L2Operator ZeroAtInfty

namespace Papers.arxiv_2306_14000

/-! ### Spectrum Characterization under `IsAdmissibleScale` -/

section Spectrum

private theorem range_fourierC₀Angle_eq_fourierTransformC₀ (x : L1ConvStarAlgebra ℝ) :
    Set.range (fourierC₀Angle x) = Set.range (Real.fourierTransformC₀ x) := by
  ext z
  constructor
  · rintro ⟨s, rfl⟩
    exact ⟨s / (2 * Real.pi), (fourierC₀Angle_eq_fourierTransformC₀ x s).symm⟩
  · rintro ⟨ξ, rfl⟩
    refine ⟨2 * Real.pi * ξ, ?_⟩
    rw [fourierC₀Angle_eq_fourierTransformC₀, mul_div_cancel_left₀ _ Real.two_pi_pos.ne']

private theorem isClosed_range_fourierC₀Angle_union_zero (x : L1ConvStarAlgebra ℝ) :
    IsClosed (Set.range (fourierC₀Angle x) ∪ {0}) := by
  rw [range_fourierC₀Angle_eq_fourierTransformC₀]
  exact Real.isClosed_range_fourierTransformC₀_union_zero x

/-- Zero belongs to the spectrum of every generalized Hausdorff operator with admissible scaling
`a`. -/
theorem zero_mem_spectrum_hausdorffOp (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    (0 : ℂ) ∈ spectrum ℂ (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) := by
  have hconj := conj_mellinSplitEquiv_hausdorffOp K a hK ha.measurable ha.ae_odd ha.ae_pos_Ioi
    hK_int
  have hspec := AlgEquiv.spectrum_eq mellinSplitEquiv.conjStarAlgEquiv.toAlgEquiv
    (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int)
  change spectrum ℂ (mellinSplitEquiv.conjStarAlgEquiv _) = _ at hspec
  have hsym : trueSymbolBCF K a hK ha.measurable ha.ae_ne_zero hK_int =
      (circulantC₀ (truePhiPosC₀ a ha K hK hK_int) (truePhiNegC₀ a ha K hK hK_int)).toBCF := by
    rw [← toBCF_trueSymbolC₀ a ha K hK hK_int]
    congr 1
    ext s i j
    rw [trueSymbolC₀_apply, circulantC₀_apply]
  rw [← hspec, hconj, hsym, ← matrixMulOp_eq_matrixMulOpBCF]
  exact zero_mem_spectrum_matrixMulOp_circulant _ _

/-- Exact spectrum formula for generalized Hausdorff operators with admissible scaling `a`:
`σ(hausdorffOp K a ...) = range (φ₊ + φ₋) ∪ range (φ₊ - φ₋) ∪ {0}`. -/
theorem spectrum_hausdorffOp_eq_range_union_zero (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a) :
    spectrum ℂ (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) =
      Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) ∪
        Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s) ∪
        {0} := by
  have hspec := spectrum_hausdorffOp K a hK ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int
  have hpos_eq : ∀ s : ℝ, truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int s =
      truePhiPosC₀ a ha K hK hK_int s := fun s ↦ by
    rw [← toBCF_truePhiPosC₀ a ha K hK hK_int, ZeroAtInftyContinuousMap.toBCF_apply]
  have hneg_eq : ∀ s : ℝ, truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int s =
      truePhiNegC₀ a ha K hK hK_int s := fun s ↦ by
    rw [← toBCF_truePhiNegC₀ a ha K hK hK_int, ZeroAtInftyContinuousMap.toBCF_apply]
  simp_rw [hpos_eq, hneg_eq] at hspec
  have h0 : (0 : ℂ) ∈ closure
      (Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) ∪
        Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s)) := by
    rw [← hspec]
    exact zero_mem_spectrum_hausdorffOp a ha K hK hK_int
  have hclosed : IsClosed
      (Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) ∪
        Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s) ∪
        {0}) := by
    let kPos := pushforwardKernelPos a ha K hK hK_int
    let kNeg := pushforwardKernelNeg a ha K hK hK_int
    have h1 : Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s +
        truePhiNegC₀ a ha K hK hK_int s) = Set.range (fourierC₀Angle (kPos + kNeg)) := by
      congr 1
      funext s
      rw [truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle, map_add, add_apply]
    have h2 : Set.range (fun s ↦ truePhiPosC₀ a ha K hK hK_int s -
        truePhiNegC₀ a ha K hK hK_int s) = Set.range (fourierC₀Angle (kPos - kNeg)) := by
      congr 1
      funext s
      rw [truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle, map_sub, sub_apply]
    have hunion :
        Set.range (fourierC₀Angle (kPos + kNeg)) ∪ Set.range (fourierC₀Angle (kPos - kNeg)) ∪
            {0} =
          (Set.range (fourierC₀Angle (kPos + kNeg)) ∪ {0}) ∪
            (Set.range (fourierC₀Angle (kPos - kNeg)) ∪ {0}) := by
      ext z
      simp only [Set.mem_union, Set.mem_singleton_iff]
      tauto
    rw [h1, h2, hunion]
    exact (isClosed_range_fourierC₀Angle_union_zero (kPos + kNeg)).union
      (isClosed_range_fourierC₀Angle_union_zero (kPos - kNeg))
  rw [hspec]
  exact subset_antisymm
    (hclosed.closure_subset_iff.mpr Set.subset_union_left)
    (Set.union_subset subset_closure (Set.singleton_subset_iff.mpr h0))

/-- Zero belongs to the spectrum of every operator in `hausdorffAlgebraSet` under
`IsAdmissibleScale`. -/
theorem zero_mem_spectrum_of_mem_hausdorffAlgebraSet (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero) :
    (0 : ℂ) ∈ spectrum ℂ T := by
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hT with ⟨K, hK, hK_int, rfl⟩
  exact zero_mem_spectrum_hausdorffOp a ha K hK hK_int

/-- Zero belongs to the spectrum of every element of `hausdorffSubalgebra a ha`. -/
theorem zero_mem_spectrum_hausdorffSubalgebra (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) :
    (0 : ℂ) ∈ spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) :=
  zero_mem_spectrum_of_mem_hausdorffAlgebraSet a ha ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)

/-- Exact spectrum formula for any `T : hausdorffSubalgebra a ha` in terms of the `(0, 0)` and
`(0, 1)` entries of `hausdorffSymbol a ha T`. -/
theorem spectrum_hausdorffSubalgebra_eq (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) :
    spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      Set.range (fun s ↦ hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1) ∪
        Set.range (fun s ↦ hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1) ∪
        {0} := by
  rcases T with ⟨T₀, hT₀⟩
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp hT₀)
    with ⟨K, hK, hK_int, rfl⟩
  change spectrum ℂ (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) = _
  rw [spectrum_hausdorffOp_eq_range_union_zero a ha K hK hK_int]
  simp only [hausdorffSymbol_hausdorffOp, trueSymbolC₀_apply, circulantMat_apply, ↓reduceIte,
    Fin.isValue, Fin.reduceEq]

end Spectrum

/-! ### Holomorphic Functional Calculus Closure and Contour Representations -/

section HolomorphicClosure

/-- Explicit $L^1(\mathbb{R})$ pullback construction for `ContinuousLinearMap.holoCalc`: if
`F` is holomorphic on an open neighborhood `N` of `spectrum ℂ (hausdorffOp K a ...) ∪ {0}` with
`F 0 = 0`, then there exist `qPos, qNeg : L1ConvStarAlgebra ℝ` whose angular Fourier transforms give
the diagonal and off-diagonal entries of `F(Φ)` and whose pullback kernel realizes
`holoCalc N F`. -/
theorem holoCalc_hausdorffOp_eq_pullback (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a)
    {N : Set ℂ} (hN : IsOpen N)
    (hTN : spectrum ℂ (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) ∪ {0} ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0) :
    ∃ qPos qNeg : L1ConvStarAlgebra ℝ,
      (∀ s : ℝ, fourierC₀Angle qPos s =
        (F (truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) +
          F (truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s)) / 2) ∧
      (∀ s : ℝ, fourierC₀Angle qNeg s =
        (F (truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) -
          F (truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s)) / 2) ∧
      ContinuousLinearMap.holoCalc N F (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) =
        hausdorffOp (pullbackKernel a ha qPos qNeg) a (measurable_pullbackKernel a ha qPos qNeg)
          ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha qPos qNeg) := by
  let U : Opens ℂ := ⟨N, hN⟩
  let FHolo : TauCeti.holomorphicFunctions U := TauCeti.HolomorphicFunctions.of U F hF
  let kPos : L1ConvStarAlgebra ℝ := pushforwardKernelPos a ha K hK hK_int
  let kNeg : L1ConvStarAlgebra ℝ := pushforwardKernelNeg a ha K hK hK_int
  have hSpec := spectrum_hausdorffOp_eq_range_union_zero a ha K hK hK_int
  have hUPlus : Set.range (fourierC₀Angle (kPos + kNeg)) ∪ {0} ⊆ (U : Set ℂ) := by
    rintro z (⟨s, rfl⟩ | rfl)
    · have hEq : fourierC₀Angle (kPos + kNeg) s =
          truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s := by
        rw [map_add, add_apply, truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle]
      rw [hEq]
      exact hTN (Or.inl (hSpec ▸ Or.inl (Or.inl ⟨s, rfl⟩)))
    · exact hTN (Or.inr rfl)
  have hUMinus : Set.range (fourierC₀Angle (kPos - kNeg)) ∪ {0} ⊆ (U : Set ℂ) := by
    rintro z (⟨s, rfl⟩ | rfl)
    · have hEq : fourierC₀Angle (kPos - kNeg) s =
          truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s := by
        rw [map_sub, sub_apply, truePhiPosC₀_eq_fourierC₀Angle, truePhiNegC₀_eq_fourierC₀Angle]
      rw [hEq]
      exact hTN (Or.inl (hSpec ▸ Or.inl (Or.inr ⟨s, rfl⟩)))
    · exact hTN (Or.inr rfl)
  obtain ⟨bPlus, hbPlus, _⟩ := exists_l1Conv_fourierC₀Angle_comp_of_holomorphic (kPos + kNeg)
    hUPlus FHolo ((TauCeti.HolomorphicFunctions.of_apply F hF _).trans hF0)
  obtain ⟨bMinus, hbMinus, _⟩ := exists_l1Conv_fourierC₀Angle_comp_of_holomorphic (kPos - kNeg)
    hUMinus FHolo ((TauCeti.HolomorphicFunctions.of_apply F hF _).trans hF0)
  have hbPlus_eq : ∀ s : ℝ, fourierC₀Angle bPlus s =
      F (truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) := fun s ↦ by
    have h1 : fourierC₀Angle bPlus s = F (fourierC₀Angle (kPos + kNeg) s) :=
      (hbPlus s).trans (TauCeti.HolomorphicFunctions.of_apply F hF _)
    rw [map_add, add_apply, ← truePhiPosC₀_eq_fourierC₀Angle,
      ← truePhiNegC₀_eq_fourierC₀Angle] at h1; exact h1
  have hbMinus_eq : ∀ s : ℝ, fourierC₀Angle bMinus s =
      F (truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s) := fun s ↦ by
    have h1 : fourierC₀Angle bMinus s = F (fourierC₀Angle (kPos - kNeg) s) :=
      (hbMinus s).trans (TauCeti.HolomorphicFunctions.of_apply F hF _)
    rw [map_sub, sub_apply, ← truePhiPosC₀_eq_fourierC₀Angle,
      ← truePhiNegC₀_eq_fourierC₀Angle] at h1; exact h1
  let qPos : L1ConvStarAlgebra ℝ := (1 / 2 : ℂ) • (bPlus + bMinus)
  let qNeg : L1ConvStarAlgebra ℝ := (1 / 2 : ℂ) • (bPlus - bMinus)
  have hqPos : ∀ s : ℝ, fourierC₀Angle qPos s =
      (F (truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) +
        F (truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s)) / 2 := fun s ↦ by
    simp only [qPos, map_smul, map_add, smul_apply, add_apply, smul_eq_mul,
      hbPlus_eq s, hbMinus_eq s]
    ring
  have hqNeg : ∀ s : ℝ, fourierC₀Angle qNeg s =
      (F (truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) -
        F (truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s)) / 2 := fun s ↦ by
    simp only [qNeg, map_smul, map_sub, smul_apply, sub_apply, smul_eq_mul,
      hbPlus_eq s, hbMinus_eq s]
    ring
  refine ⟨qPos, qNeg, hqPos, hqNeg, ?_⟩
  have hqPosBCF : ∀ s : ℝ, (fourierC₀Angle qPos).toBCF s =
      (F (truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int s +
            truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int s) +
        F (truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int s -
            truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int s)) / 2 := fun s ↦ by
    rw [ZeroAtInftyContinuousMap.toBCF_apply, hqPos s,
      ← toBCF_truePhiPosC₀ a ha K hK hK_int, ← toBCF_truePhiNegC₀ a ha K hK hK_int,
      ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.toBCF_apply]
  have hqNegBCF : ∀ s : ℝ, (fourierC₀Angle qNeg).toBCF s =
      (F (truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int s +
            truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int s) -
        F (truePhiPos K a hK ha.measurable ha.ae_ne_zero hK_int s -
            truePhiNeg K a hK ha.measurable ha.ae_ne_zero hK_int s)) / 2 := fun s ↦ by
    rw [ZeroAtInftyContinuousMap.toBCF_apply, hqNeg s,
      ← toBCF_truePhiPosC₀ a ha K hK hK_int, ← toBCF_truePhiNegC₀ a ha K hK hK_int,
      ZeroAtInftyContinuousMap.toBCF_apply, ZeroAtInftyContinuousMap.toBCF_apply]
  have hLHS := holoCalc_hausdorffOp K a hK ha.measurable ha.ae_odd ha.ae_pos_Ioi hK_int hN
    (Set.subset_union_left.trans hTN) hF
    (fourierC₀Angle qPos).toBCF (fourierC₀Angle qNeg).toBCF hqPosBCF hqNegBCF
  refine EquivLike.injective mellinSplitEquiv.conjStarAlgEquiv ?_
  rw [hLHS, mellinSplitEquiv_conj_hausdorffOp_eq_matrixMulOp a ha, trueSymbolC₀_pullbackKernel,
    matrixMulOp_eq_matrixMulOpBCF, circulantC₀_toBCF]

/-- Closure of `hausdorffAlgebraSet` under $0$-preserving holomorphic functional calculus: if
`T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero` and `F` is holomorphic on an open
neighborhood `N` of `spectrum ℂ T ∪ {0}` with `F 0 = 0`, then
`ContinuousLinearMap.holoCalc N F T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero`. -/
theorem holoCalc_mem_hausdorffAlgebraSet (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    {N : Set ℂ} (hN : IsOpen N) (hTN : spectrum ℂ T ∪ {0} ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0) :
    ContinuousLinearMap.holoCalc N F T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  rcases (mem_hausdorffAlgebraSet_iff _ _ _ _).mp hT with ⟨K, hK, hK_int, rfl⟩
  obtain ⟨qPos, qNeg, _, _, hEq⟩ :=
    holoCalc_hausdorffOp_eq_pullback a ha K hK hK_int hN hTN hF hF0
  rw [hEq]
  exact hausdorffOp_mem_hausdorffAlgebraSet _ a (measurable_pullbackKernel a ha qPos qNeg)
    ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha qPos qNeg)

/-- Sharp closure of `hausdorffAlgebraSet` under $0$-preserving holomorphic functional calculus,
requiring only `spectrum ℂ T ⊆ N` since `(0 : ℂ) ∈ spectrum ℂ T`. -/
theorem holoCalc_mem_hausdorffAlgebraSet_of_spectrum_subset (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    {N : Set ℂ} (hN : IsOpen N) (hTN : spectrum ℂ T ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0) :
    ContinuousLinearMap.holoCalc N F T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero :=
  holoCalc_mem_hausdorffAlgebraSet a ha hT hN
    (Set.union_subset hTN
      (Set.singleton_subset_iff.mpr (hTN (zero_mem_spectrum_of_mem_hausdorffAlgebraSet a ha hT))))
    hF hF0

/-- Bundled holomorphic functional calculus operation on `hausdorffSubalgebra a ha` for any
holomorphic function `F` on an open neighborhood `N` of `spectrum ℂ (T : ...)` satisfying
`F 0 = 0`. -/
def holoCalcSubalgebra (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) {N : Set ℂ} (hN : IsOpen N)
    (hTN : spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0) :
    hausdorffSubalgebra a ha :=
  ⟨ContinuousLinearMap.holoCalc N F
      (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
    (mem_hausdorffSubalgebra_iff a ha _).mpr
      (holoCalc_mem_hausdorffAlgebraSet_of_spectrum_subset a ha
        ((mem_hausdorffSubalgebra_iff a ha _).mp T.2) hN hTN hF hF0)⟩

/-- Coercion of `holoCalcSubalgebra` to `L²(ℝ) →L[ℂ] L²(ℝ)` is
`ContinuousLinearMap.holoCalc`. -/
@[simp]
theorem coe_holoCalcSubalgebra (a : ℝ → ℝ) (_ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a _ha) {N : Set ℂ} (hN : IsOpen N)
    (hTN : spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0) :
    (holoCalcSubalgebra a _ha T hN hTN hF hF0 :
        Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      ContinuousLinearMap.holoCalc N F
        (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
  rw [holoCalcSubalgebra]

private lemma hausdorffSymbol_eq_of_eq_hausdorffOp (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) (K : ℝ → ℂ) (hK : Measurable K)
    (hK_int : HasHausdorffWeight K a)
    (hEq : (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) :
    hausdorffSymbol a ha T = trueSymbolC₀ a ha K hK hK_int := by
  have hSub : T = ⟨hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int,
      (mem_hausdorffSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet K a hK ha.measurable ha.ae_ne_zero hK_int)⟩ :=
    Subtype.ext hEq
  rw [hSub]
  exact hausdorffSymbol_hausdorffOp a ha K hK hK_int

private lemma hausdorffSymbol_holoCalc_raw (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T Tcalc : hausdorffSubalgebra a ha) {N : Set ℂ} (hN : IsOpen N)
    (hTN : spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0)
    (hTcalc : (Tcalc : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      ContinuousLinearMap.holoCalc N F
        (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))) :
    ∃ (K : ℝ → ℂ) (hK : Measurable K) (hK_int : HasHausdorffWeight K a)
      (qPos qNeg : L1ConvStarAlgebra ℝ),
      (∀ s : ℝ, fourierC₀Angle qPos s =
        (F (truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) +
          F (truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s)) / 2) ∧
      (∀ s : ℝ, fourierC₀Angle qNeg s =
        (F (truePhiPosC₀ a ha K hK hK_int s + truePhiNegC₀ a ha K hK hK_int s) -
          F (truePhiPosC₀ a ha K hK hK_int s - truePhiNegC₀ a ha K hK hK_int s)) / 2) ∧
      hausdorffSymbol a ha T = trueSymbolC₀ a ha K hK hK_int ∧
      hausdorffSymbol a ha Tcalc = circulantC₀ (fourierC₀Angle qPos) (fourierC₀Angle qNeg) := by
  obtain ⟨K, hK, hK_int, hTEq⟩ :=
    (mem_hausdorffAlgebraSet_iff _ _ _ _).mp ((mem_hausdorffSubalgebra_iff a ha _).mp T.2)
  have hTN' : spectrum ℂ (hausdorffOp K a hK ha.measurable ha.ae_ne_zero hK_int) ∪ {0} ⊆ N := by
    rw [← hTEq]
    exact Set.union_subset hTN
      (Set.singleton_subset_iff.mpr (hTN (zero_mem_spectrum_hausdorffSubalgebra a ha T)))
  obtain ⟨qPos, qNeg, hqPos, hqNeg, hEq⟩ :=
    holoCalc_hausdorffOp_eq_pullback a ha K hK hK_int hN hTN' hF hF0
  have hCalcEq : (Tcalc : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
      hausdorffOp (pullbackKernel a ha qPos qNeg) a (measurable_pullbackKernel a ha qPos qNeg)
        ha.measurable ha.ae_ne_zero (hasHausdorffWeight_pullbackKernel a ha qPos qNeg) := by
    rw [hTcalc, hTEq]
    exact hEq
  have hSymCalc := hausdorffSymbol_eq_of_eq_hausdorffOp a ha Tcalc
    (pullbackKernel a ha qPos qNeg) (measurable_pullbackKernel a ha qPos qNeg)
    (hasHausdorffWeight_pullbackKernel a ha qPos qNeg) hCalcEq
  rw [trueSymbolC₀_pullbackKernel] at hSymCalc
  have hSymT := hausdorffSymbol_eq_of_eq_hausdorffOp a ha T K hK hK_int hTEq
  exact ⟨K, hK, hK_int, qPos, qNeg, hqPos, hqNeg, hSymT, hSymCalc⟩

/-- Symbol formula for `holoCalcSubalgebra`: at each frequency `s : ℝ`, the circulant
symbol of `F(T)` has entries `(F (φ₊ + φ₋) ± F (φ₊ - φ₋)) / 2` where `φ₊ = Smb(T) s 0 0` and
`φ₋ = Smb(T) s 0 1`. -/
theorem hausdorffSymbol_holoCalc (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) {N : Set ℂ} (hN : IsOpen N)
    (hTN : spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0) (s : ℝ) :
    hausdorffSymbol a ha (holoCalcSubalgebra a ha T hN hTN hF hF0) s =
      circulantMat
        ((F (hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1) +
          F (hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1)) / 2)
        ((F (hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1) -
          F (hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1)) / 2) := by
  obtain ⟨K, hK, hK_int, qPos, qNeg, hqPos, hqNeg, hSymT, hSymCalc⟩ :=
    hausdorffSymbol_holoCalc_raw a ha T (holoCalcSubalgebra a ha T hN hTN hF hF0)
      hN hTN hF hF0 (coe_holoCalcSubalgebra a ha T hN hTN hF hF0)
  have h00 : hausdorffSymbol a ha T s 0 0 = truePhiPosC₀ a ha K hK hK_int s := by
    rw [hSymT, trueSymbolC₀_apply, circulantMat_apply]; simp only [↓reduceIte]
  have h01 : hausdorffSymbol a ha T s 0 1 = truePhiNegC₀ a ha K hK hK_int s := by
    rw [hSymT, trueSymbolC₀_apply, circulantMat_apply]; simp only [Fin.reduceEq, ↓reduceIte]
  have h1 := congrArg (fun Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ↦ Φ s) hSymCalc
  have h2 := circulantC₀_apply (fourierC₀Angle qPos) (fourierC₀Angle qNeg) s
  have hqPos' : fourierC₀Angle qPos s =
      (F (hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1) +
        F (hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1)) / 2 :=
    (hqPos s).trans (congrArg (fun x : ℂ ↦ x / 2) (congrArg₂ (fun x y : ℂ ↦ x + y)
      (congrArg F (congrArg₂ (fun x y : ℂ ↦ x + y) h00.symm h01.symm))
      (congrArg F (congrArg₂ (fun x y : ℂ ↦ x - y) h00.symm h01.symm))))
  have hqNeg' : fourierC₀Angle qNeg s =
      (F (hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1) -
        F (hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1)) / 2 :=
    (hqNeg s).trans (congrArg (fun x : ℂ ↦ x / 2) (congrArg₂ (fun x y : ℂ ↦ x - y)
      (congrArg F (congrArg₂ (fun x y : ℂ ↦ x + y) h00.symm h01.symm))
      (congrArg F (congrArg₂ (fun x y : ℂ ↦ x - y) h00.symm h01.symm))))
  exact (h1.trans h2).trans (congrArg₂ circulantMat hqPos' hqNeg')

/-- Closure of `hausdorffAlgebraSet` under `TauCeti.holomorphicCalculusOn` for $0$-preserving
holomorphic functions on an open neighborhood `U : Opens ℂ` of `spectrum ℂ T`. -/
theorem holomorphicCalculusOn_mem_hausdorffAlgebraSet (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero)
    (U : Opens ℂ) (hTU : spectrum ℂ T ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hTU (zero_mem_spectrum_of_mem_hausdorffAlgebraSet a ha hT)⟩ = 0) :
    TauCeti.holomorphicCalculusOn T U hTU F ∈
      hausdorffAlgebraSet a ha.measurable ha.ae_ne_zero := by
  rw [← holoCalc_eq_holomorphicCalculusOn T U hTU F]
  have h0U : (0 : ℂ) ∈ (U : Set ℂ) := hTU (zero_mem_spectrum_of_mem_hausdorffAlgebraSet a ha hT)
  have hExt0 : TauCeti.HolomorphicFunctions.extend F 0 = 0 := by
    rw [TauCeti.HolomorphicFunctions.extend_apply F ⟨0, h0U⟩]
    exact hF0
  exact holoCalc_mem_hausdorffAlgebraSet_of_spectrum_subset a ha hT U.isOpen hTU
    (TauCeti.HolomorphicFunctions.differentiableOn_extend F) hExt0

/-- Closure of `hausdorffSubalgebra a ha` under `TauCeti.holomorphicCalculusOn` for
$0$-preserving holomorphic functions on an open neighborhood `U : Opens ℂ` of
`spectrum ℂ (T : ...)`. -/
theorem holomorphicCalculusOn_mem_hausdorffSubalgebra (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) (U : Opens ℂ)
    (hTU : spectrum ℂ
      (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hTU (zero_mem_spectrum_hausdorffSubalgebra a ha T)⟩ = 0) :
    TauCeti.holomorphicCalculusOn
        (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) U hTU F ∈
      hausdorffSubalgebra a ha :=
  (mem_hausdorffSubalgebra_iff a ha _).mpr
    (holomorphicCalculusOn_mem_hausdorffAlgebraSet a ha
      ((mem_hausdorffSubalgebra_iff a ha _).mp T.2) U hTU F hF0)

private lemma hausdorffSubalgebra_symbol_mem_spectrum_and_off_trace
    (a : ℝ → ℝ) (ha : IsAdmissibleScale a) (T : hausdorffSubalgebra a ha)
    {N : Set ℂ} {C : Cycle}
    (hCin : C.IsIn (N \ spectrum ℂ
      (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))))
    (hw : ∀ z ∈ spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
      Cycle.windingNumber z C = 1)
    (s : ℝ) :
    C.IsIn N ∧
      hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1 ∉ C.trace ∧
      hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1 ∉ C.trace ∧
      Cycle.windingNumber (hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1) C = 1 ∧
      Cycle.windingNumber (hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1) C = 1 := by
  have hSpec := spectrum_hausdorffSubalgebra_eq a ha T
  have hplus_spec : hausdorffSymbol a ha T s 0 0 + hausdorffSymbol a ha T s 0 1 ∈
      spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [hSpec]; exact Or.inl (Or.inl ⟨s, rfl⟩)
  have hminus_spec : hausdorffSymbol a ha T s 0 0 - hausdorffSymbol a ha T s 0 1 ∈
      spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) := by
    rw [hSpec]; exact Or.inl (Or.inr ⟨s, rfl⟩)
  exact ⟨Cycle.isIn_iff.mpr ((Cycle.isIn_iff.mp hCin).trans Set.sdiff_subset),
    fun htr ↦ (Cycle.isIn_iff.mp hCin htr).2 hplus_spec,
    fun htr ↦ (Cycle.isIn_iff.mp hCin htr).2 hminus_spec,
    hw _ hplus_spec, hw _ hminus_spec⟩

/-- Cauchy contour integral representation for the diagonal entry of
`hausdorffSymbol a ha (holoCalcSubalgebra ...)` at `s : ℝ`, connecting it to
`cauchyIntegral_circulant_diag`. -/
theorem holoCalc_symbol_diag_eq_cauchyIntegral (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) {N : Set ℂ} (hN : IsOpen N)
    (hTN : spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0)
    {C : Cycle}
    (hCin : C.IsIn (N \ spectrum ℂ
      (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))))
    (hnull : C.IsNullHomologous N)
    (hw : ∀ z ∈ spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
      Cycle.windingNumber z C = 1)
    (s : ℝ) :
    hausdorffSymbol a ha (holoCalcSubalgebra a ha T hN hTN hF hF0) s 0 0 =
      (2 * Real.pi * Complex.I)⁻¹ • Cycle.integral
        (fun w ↦ F w * ((w - hausdorffSymbol a ha T s 0 0) /
          ((w - hausdorffSymbol a ha T s 0 0) ^ 2 - (hausdorffSymbol a ha T s 0 1) ^ 2))) C := by
  obtain ⟨hCN, hplus_off, hminus_off, hw_plus, hw_minus⟩ :=
    hausdorffSubalgebra_symbol_mem_spectrum_and_off_trace a ha T hCin hw s
  rw [hausdorffSymbol_holoCalc a ha T hN hTN hF hF0 s, circulantMat_apply]
  simp only [↓reduceIte]
  exact (cauchyIntegral_circulant_diag hN hF hCN hnull hplus_off hminus_off
    hw_plus hw_minus).symm

/-- Cauchy contour integral representation for the off-diagonal entry of
`hausdorffSymbol a ha (holoCalcSubalgebra ...)` at `s : ℝ`, using
`cauchyIntegral_circulant_offDiag` with the corrected `+φ₋` sign in the integrand. -/
theorem holoCalc_symbol_offDiag_eq_cauchyIntegral (a : ℝ → ℝ) (ha : IsAdmissibleScale a)
    (T : hausdorffSubalgebra a ha) {N : Set ℂ} (hN : IsOpen N)
    (hTN : spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0)
    {C : Cycle}
    (hCin : C.IsIn (N \ spectrum ℂ
      (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ))))
    (hnull : C.IsNullHomologous N)
    (hw : ∀ z ∈ spectrum ℂ (T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)),
      Cycle.windingNumber z C = 1)
    (s : ℝ) :
    hausdorffSymbol a ha (holoCalcSubalgebra a ha T hN hTN hF hF0) s 0 1 =
      (2 * Real.pi * Complex.I)⁻¹ • Cycle.integral
        (fun w ↦ F w * (hausdorffSymbol a ha T s 0 1 /
          ((w - hausdorffSymbol a ha T s 0 0) ^ 2 - (hausdorffSymbol a ha T s 0 1) ^ 2))) C := by
  obtain ⟨hCN, hplus_off, hminus_off, hw_plus, hw_minus⟩ :=
    hausdorffSubalgebra_symbol_mem_spectrum_and_off_trace a ha T hCin hw s
  rw [hausdorffSymbol_holoCalc a ha T hN hTN hF hF0 s, circulantMat_apply]
  simp only [Fin.reduceEq, ↓reduceIte]
  exact (cauchyIntegral_circulant_offDiag hN hF hCN hnull hplus_off hminus_off
    hw_plus hw_minus).symm

end HolomorphicClosure

/-! ### Classical Specialization and Non-Degenerate Nonlinear Witness -/

section ClassicalAndWitness

/-- Closure of `classicalHausdorffAlgebraSet` (`a(u) = u⁻¹`) under $0$-preserving holomorphic
functional calculus via `ContinuousLinearMap.holoCalc`. -/
theorem holoCalc_mem_classicalHausdorffAlgebraSet
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ classicalHausdorffAlgebraSet)
    {N : Set ℂ} (hN : IsOpen N) (hTN : spectrum ℂ T ∪ {0} ⊆ N)
    {F : ℂ → ℂ} (hF : DifferentiableOn ℂ F N) (hF0 : F 0 = 0) :
    ContinuousLinearMap.holoCalc N F T ∈ classicalHausdorffAlgebraSet := by
  rw [classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero] at hT ⊢
  exact holoCalc_mem_hausdorffAlgebraSet (fun u ↦ u⁻¹) isAdmissibleScale_inv hT hN hTN hF hF0

/-- Zero belongs to the spectrum of every operator in `classicalHausdorffAlgebraSet`. -/
theorem zero_mem_spectrum_of_mem_classicalHausdorffAlgebraSet
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ classicalHausdorffAlgebraSet) :
    (0 : ℂ) ∈ spectrum ℂ T := by
  rw [classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero] at hT
  exact zero_mem_spectrum_of_mem_hausdorffAlgebraSet (fun u ↦ u⁻¹) isAdmissibleScale_inv hT

/-- Closure of `classicalHausdorffAlgebraSet` (`a(u) = u⁻¹`) under $0$-preserving holomorphic
functional calculus via `TauCeti.holomorphicCalculusOn`. -/
theorem holomorphicCalculusOn_mem_classicalHausdorffAlgebraSet
    {T : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)}
    (hT : T ∈ classicalHausdorffAlgebraSet)
    (U : Opens ℂ) (hTU : spectrum ℂ T ⊆ (U : Set ℂ))
    (F : TauCeti.holomorphicFunctions U)
    (hF0 : F.val ⟨0, hTU (zero_mem_spectrum_of_mem_classicalHausdorffAlgebraSet hT)⟩ = 0) :
    TauCeti.holomorphicCalculusOn T U hTU F ∈ classicalHausdorffAlgebraSet := by
  rw [classicalHausdorffAlgebraSet_eq isAdmissibleScale_inv.ae_ne_zero] at hT ⊢
  exact holomorphicCalculusOn_mem_hausdorffAlgebraSet (fun u ↦ u⁻¹) isAdmissibleScale_inv hT
    U hTU F hF0

/-- Explicit `1 / 8`-rescaled non-degenerate witness kernel
$K_0(u) = \frac{1}{8} \mathbf{1}_{[1, 2]}(u) + \frac{1}{16} \mathbf{1}_{[-2, -1]}(u)$
(matching `(1 / 8 : ℂ) • witnessKernel`). -/
def witnessScaledKernel (u : ℝ) : ℂ :=
  Set.indicator (Set.Icc (1 : ℝ) 2) (fun _ ↦ (1 / 8 : ℂ)) u +
    Set.indicator (Set.Icc (-2 : ℝ) (-1)) (fun _ ↦ (1 / 16 : ℂ)) u

/-- Borel measurability of `witnessScaledKernel`. -/
theorem measurable_witnessScaledKernel : Measurable witnessScaledKernel :=
  (measurable_const.indicator measurableSet_Icc).add
    (measurable_const.indicator measurableSet_Icc)

private theorem integrable_witnessScaledKernel_norm (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    Integrable (fun u : ℝ ↦ ‖witnessScaledKernel u‖ / Real.sqrt |a u|) volume ∧
      ∫ u : ℝ, ‖witnessScaledKernel u‖ / Real.sqrt |a u| ≤ (1 / 4 : ℝ) * (Real.sqrt (a 2))⁻¹ := by
  let B : Set ℝ := Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2
  have hB_meas : MeasurableSet B := measurableSet_Icc.union measurableSet_Icc
  have hB_vol : volume B < ∞ := measure_union_lt_top measure_Icc_lt_top measure_Icc_lt_top
  let C : ℝ := (1 / 8 : ℝ) * (Real.sqrt (a 2))⁻¹
  have hC_int : Integrable (Set.indicator B (fun _ : ℝ ↦ C)) volume :=
    (integrableOn_const hB_vol.ne).integrable_indicator hB_meas
  have hmeas : Measurable (fun u : ℝ ↦ ‖witnessScaledKernel u‖ / Real.sqrt |a u|) :=
    measurable_witnessScaledKernel.norm.div (continuous_abs.measurable.comp ha.measurable).sqrt
  have ha2_pos : 0 < a 2 := ha.pos_of_pos (by norm_num)
  have hpt : ∀ u : ℝ,
      ‖witnessScaledKernel u‖ / Real.sqrt |a u| ≤ Set.indicator B (fun _ : ℝ ↦ C) u := by
    intro u
    by_cases hu : u ∈ B
    · rw [Set.indicator_of_mem hu]
      have hsq : Real.sqrt (a 2) ≤ Real.sqrt |a u| := by
        refine Real.sqrt_le_sqrt ?_
        rcases hu with hu_neg | hu_pos
        · have hmu_pos : 0 < -u := by linarith [hu_neg.2]
          rw [← ha.abs_neg (by linarith [hu_neg.2]), abs_of_pos (ha.pos_of_pos hmu_pos)]
          exact ha.strictAntiOn.antitoneOn (Set.mem_Ioi.2 hmu_pos) (Set.mem_Ioi.2 (by norm_num))
            (by linarith [hu_neg.1])
        · have hu_pos' : 0 < u := by linarith [hu_pos.1]
          rw [abs_of_pos (ha.pos_of_pos hu_pos')]
          exact ha.strictAntiOn.antitoneOn (Set.mem_Ioi.2 hu_pos') (Set.mem_Ioi.2 (by norm_num))
            hu_pos.2
      have hinv : (Real.sqrt |a u|)⁻¹ ≤ (Real.sqrt (a 2))⁻¹ :=
        inv_anti₀ (Real.sqrt_pos.2 ha2_pos) hsq
      rcases hu with hu_neg | hu_pos
      · have hnot : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [hu_neg.2, h.1]
        have hK_norm : ‖witnessScaledKernel u‖ = 1 / 16 := by
          rw [witnessScaledKernel, Set.indicator_of_notMem hnot, Set.indicator_of_mem hu_neg,
            zero_add]; norm_num
        rw [hK_norm, div_eq_mul_inv]
        exact (mul_le_mul_of_nonneg_right (by norm_num : (1 / 16 : ℝ) ≤ 1 / 8)
          (inv_nonneg.2 (Real.sqrt_nonneg _))).trans
          (mul_le_mul_of_nonneg_left hinv (by norm_num))
      · have hnot : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [hu_pos.1, h.2]
        have hK_norm : ‖witnessScaledKernel u‖ = 1 / 8 := by
          rw [witnessScaledKernel, Set.indicator_of_mem hu_pos, Set.indicator_of_notMem hnot,
            add_zero]; norm_num
        rw [hK_norm, div_eq_mul_inv]
        exact mul_le_mul_of_nonneg_left hinv (by norm_num)
    · rw [Set.indicator_of_notMem hu]
      have h1 : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ hu (Or.inr h)
      have h2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ hu (Or.inl h)
      simp [witnessScaledKernel, h1, h2]
  have hint : Integrable (fun u : ℝ ↦ ‖witnessScaledKernel u‖ / Real.sqrt |a u|) volume :=
    hC_int.mono' hmeas.aestronglyMeasurable (.of_forall fun u ↦ by
      rw [Real.norm_of_nonneg (div_nonneg (norm_nonneg _) (Real.sqrt_nonneg _))]; exact hpt u)
  have hmono := integral_mono hint hC_int hpt
  have hdisj : Disjoint (Set.Icc (-2 : ℝ) (-1)) (Set.Icc (1 : ℝ) 2) :=
    disjoint_left.2 fun _ h1 h2 ↦ by linarith [h1.2, h2.1]
  have hvol : volume.real B = 2 := by
    rw [measureReal_def, show B = Set.Icc (-2 : ℝ) (-1) ∪ Set.Icc (1 : ℝ) 2 from rfl,
      measure_union hdisj measurableSet_Icc, Real.volume_Icc, Real.volume_Icc]
    norm_num
  have hind : ∫ u : ℝ, Set.indicator B (fun _ : ℝ ↦ C) u =
      (1 / 4 : ℝ) * (Real.sqrt (a 2))⁻¹ := by
    rw [integral_indicator hB_meas, setIntegral_const, smul_eq_mul, hvol]
    dsimp only [C]
    ring
  exact ⟨hint, hmono.trans_eq hind⟩

/-- `witnessScaledKernel` satisfies `HasHausdorffWeight` for every admissible scaling function `a`.
-/
theorem hasHausdorffWeight_witnessScaledKernel (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    HasHausdorffWeight witnessScaledKernel a := by
  rw [hasHausdorffWeight_def]
  have hmeas :
      AEStronglyMeasurable (fun u : ℝ ↦ witnessScaledKernel u / ((Real.sqrt |a u| : ℝ) : ℂ))
        volume :=
    (measurable_witnessScaledKernel.div
      (Complex.continuous_ofReal.measurable.comp
        (continuous_abs.measurable.comp ha.measurable).sqrt)).aestronglyMeasurable
  refine (integrable_witnessScaledKernel_norm a ha).1.mono' hmeas (.of_forall fun u ↦ ?_)
  rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (Real.sqrt_nonneg _)]

/-- Concrete generalized Hausdorff operator `T₀` with scaled kernel `witnessScaledKernel` and
nonlinear admissible scaling `a(u) = u⁻¹ + u⁻¹ ^ 3`. -/
def witnessInvCubeScaledOp :
    Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ) :=
  hausdorffOp witnessScaledKernel (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3)
    measurable_witnessScaledKernel
    isAdmissibleScale_inv_add_inv_cube.measurable
    isAdmissibleScale_inv_add_inv_cube.ae_ne_zero
    (hasHausdorffWeight_witnessScaledKernel _ isAdmissibleScale_inv_add_inv_cube)

/-- Operator norm bound `‖witnessInvCubeScaledOp‖ < 1 / 2`. -/
theorem norm_witnessInvCubeScaledOp_lt_half : ‖witnessInvCubeScaledOp‖ < 1 / 2 := by
  let a : ℝ → ℝ := fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3
  have ha := isAdmissibleScale_inv_add_inv_cube
  have hnorm_le := norm_hausdorffOp_le witnessScaledKernel a measurable_witnessScaledKernel
    ha.measurable ha.ae_ne_zero (hasHausdorffWeight_witnessScaledKernel a ha)
  have ha2_val : a 2 = 5 / 8 := by dsimp only [a]; norm_num
  have hsqrt_gt : (1 / 2 : ℝ) < Real.sqrt (a 2) := by
    rw [ha2_val, Real.lt_sqrt (by norm_num)]; norm_num
  have hinv_lt : (Real.sqrt (a 2))⁻¹ < 2 := by
    rw [inv_lt_comm₀ (Real.sqrt_pos.2 (ha.pos_of_pos (by norm_num))) (by norm_num)]
    simpa only [one_div] using hsqrt_gt
  calc ‖witnessInvCubeScaledOp‖
      ≤ ∫ u : ℝ, ‖witnessScaledKernel u‖ / Real.sqrt |a u| := hnorm_le
    _ ≤ (1 / 4 : ℝ) * (Real.sqrt (a 2))⁻¹ := (integrable_witnessScaledKernel_norm a ha).2
    _ < (1 / 4 : ℝ) * 2 := by gcongr
    _ = 1 / 2 := by norm_num

/-- Spectrum inclusion `spectrum ℂ witnessInvCubeScaledOp ∪ {0} ⊆ Metric.ball 0 1`. -/
theorem spectrum_witnessInvCubeScaledOp_subset_ball_one :
    spectrum ℂ witnessInvCubeScaledOp ∪ {0} ⊆ Metric.ball 0 1 := by
  rintro z (hz | rfl)
  · have hz_norm : ‖z‖ ≤ ‖witnessInvCubeScaledOp‖ :=
      (_root_.spectrum.norm_le_norm_mul_of_mem hz).trans
        (mul_le_of_le_one_right (norm_nonneg _) ContinuousLinearMap.norm_id_le)
    rw [Metric.mem_ball, dist_zero_right]
    exact hz_norm.trans_lt (norm_witnessInvCubeScaledOp_lt_half.trans (by norm_num))
  · simp

private lemma one_add_ne_zero_of_mem_ball {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    1 + z ≠ 0 := fun h0 ↦ by
  have hz1 : z = -1 := eq_neg_of_add_eq_zero_right h0
  rw [Metric.mem_ball, dist_zero_right, hz1, norm_neg, norm_one] at hz
  exact lt_irrefl (1 : ℝ) hz

private lemma differentiableOn_div_one_add_ball :
    DifferentiableOn ℂ (fun z : ℂ ↦ z / (1 + z)) (Metric.ball 0 1) :=
  differentiableOn_id.div ((differentiableOn_const 1).add differentiableOn_id)
    (fun _ hz ↦ one_add_ne_zero_of_mem_ball hz)

/-- Membership of `ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z ↦ z / (1 + z))
witnessInvCubeScaledOp` in `hausdorffAlgebraSet` for the nonlinear admissible scale
`u ↦ u⁻¹ + u⁻¹ ^ 3`. -/
theorem witnessInvCubeScaledOp_holoCalc_mem :
    ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z : ℂ ↦ z / (1 + z))
        witnessInvCubeScaledOp ∈
      hausdorffAlgebraSet (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3)
        isAdmissibleScale_inv_add_inv_cube.measurable
        isAdmissibleScale_inv_add_inv_cube.ae_ne_zero := by
  have hmem : witnessInvCubeScaledOp ∈
      hausdorffAlgebraSet (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3)
        isAdmissibleScale_inv_add_inv_cube.measurable
        isAdmissibleScale_inv_add_inv_cube.ae_ne_zero :=
    hausdorffOp_mem_hausdorffAlgebraSet witnessScaledKernel (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3)
      measurable_witnessScaledKernel
      isAdmissibleScale_inv_add_inv_cube.measurable
      isAdmissibleScale_inv_add_inv_cube.ae_ne_zero
      (hasHausdorffWeight_witnessScaledKernel _ isAdmissibleScale_inv_add_inv_cube)
  exact holoCalc_mem_hausdorffAlgebraSet (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3)
    isAdmissibleScale_inv_add_inv_cube hmem Metric.isOpen_ball
    spectrum_witnessInvCubeScaledOp_subset_ball_one differentiableOn_div_one_add_ball
    (by norm_num)

private lemma witnessScaledKernel_zero_eval (a : ℝ → ℝ) (ha : IsAdmissibleScale a) :
    ∃ r : ℝ, 0 < r ∧
      truePhiPosC₀ a ha witnessScaledKernel measurable_witnessScaledKernel
        (hasHausdorffWeight_witnessScaledKernel a ha) 0 = (r : ℂ) ∧
      truePhiNegC₀ a ha witnessScaledKernel measurable_witnessScaledKernel
        (hasHausdorffWeight_witnessScaledKernel a ha) 0 = ((1 / 2 * r : ℝ) : ℂ) := by
  let gR : ℝ → ℝ := Set.indicator (Set.Icc (1 : ℝ) 2) (fun u ↦ (1 / 8 : ℝ) * (Real.sqrt (a u))⁻¹)
  let g : ℝ → ℂ := fun u ↦ (gR u : ℂ)
  have hint : IntegrableOn (fun u : ℝ ↦ (1 / 8 : ℝ) * (Real.sqrt (a u))⁻¹)
      (Set.Icc (1 : ℝ) 2) volume := by
    refine ((integrable_witnessScaledKernel_norm a ha).1.integrableOn).congr_fun
      (fun u hu ↦ ?_) measurableSet_Icc
    dsimp only
    have hnot : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [hu.1, h.2]
    rw [witnessScaledKernel, Set.indicator_of_mem hu, Set.indicator_of_notMem hnot, add_zero,
      abs_of_pos (ha.pos_of_pos (by linarith [hu.1])), div_eq_mul_inv]
    norm_num
  have hpos_eq : truePhiPosC₀ a ha witnessScaledKernel measurable_witnessScaledKernel
      (hasHausdorffWeight_witnessScaledKernel a ha) 0 = ∫ u : ℝ, g u := by
    rw [truePhiPosC₀_apply]
    have hsub : Set.Icc (1 : ℝ) 2 ⊆ Set.Ioi (0 : ℝ) := fun u hu ↦ Set.mem_Ioi.2 (by linarith [hu.1])
    have heq_set : Set.Ioi (0 : ℝ) ∩ Set.Icc (1 : ℝ) 2 = Set.Icc (1 : ℝ) 2 :=
      Set.inter_eq_right.2 hsub
    have hind : Set.EqOn
        (fun u : ℝ ↦ (witnessScaledKernel u / ((Real.sqrt |a u| : ℝ) : ℂ)) *
          ((|a u| : ℝ) : ℂ) ^ (-((0 : ℝ) : ℂ) * Complex.I))
        g (Set.Ioi 0) := by
      intro u hu
      by_cases hu1 : u ∈ Set.Icc (1 : ℝ) 2
      · have hnot2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [hu1.1, h.2]
        simp [g, gR, witnessScaledKernel, hu1, hnot2,
          abs_of_pos (ha.pos_of_pos (by linarith [hu1.1])), Complex.cpow_zero, div_eq_mul_inv]
      · have hnot2 : u ∉ Set.Icc (-2 : ℝ) (-1) := fun h ↦ by linarith [Set.mem_Ioi.mp hu, h.2]
        simp [g, gR, witnessScaledKernel, hu1, hnot2]
    have hg_ind : Set.indicator (Set.Icc (1 : ℝ) 2) g = g := by
      ext u
      by_cases hu1 : u ∈ Set.Icc (1 : ℝ) 2 <;> simp [g, gR, hu1]
    rw [setIntegral_congr_fun measurableSet_Ioi hind, ← hg_ind,
      setIntegral_indicator measurableSet_Icc, heq_set, ← integral_indicator measurableSet_Icc,
      hg_ind]
  have hneg_eq : truePhiNegC₀ a ha witnessScaledKernel measurable_witnessScaledKernel
      (hasHausdorffWeight_witnessScaledKernel a ha) 0 = (1 / 2 : ℂ) * ∫ u : ℝ, g u := by
    have h1 : truePhiNegC₀ a ha witnessScaledKernel measurable_witnessScaledKernel
        (hasHausdorffWeight_witnessScaledKernel a ha) 0 = ∫ u : ℝ, (1 / 2 : ℂ) * g (-u) := by
      rw [truePhiNegC₀_apply, ← integral_indicator measurableSet_Iio]
      refine integral_congr_ae (.of_forall fun u ↦ ?_)
      by_cases hu0 : u ∈ Set.Iio (0 : ℝ)
      · rw [Set.indicator_of_mem hu0]
        by_cases hu2 : u ∈ Set.Icc (-2 : ℝ) (-1)
        · have hnot1 : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [hu2.2, h.1]
          have hmu1 : -u ∈ Set.Icc (1 : ℝ) 2 := ⟨by linarith [hu2.2], by linarith [hu2.1]⟩
          have habs : |a u| = a (-u) := by
            rw [← ha.abs_neg (ne_of_lt (Set.mem_Iio.mp hu0)),
              abs_of_pos (ha.pos_of_pos (by linarith [hu2.2]))]
          simp [g, gR, witnessScaledKernel, hnot1, hu2, hmu1, habs, Complex.cpow_zero,
            div_eq_mul_inv]
          ring
        · have hnot1 : u ∉ Set.Icc (1 : ℝ) 2 := fun h ↦ by linarith [Set.mem_Iio.mp hu0, h.1]
          have hmu_not : -u ∉ Set.Icc (1 : ℝ) 2 :=
            fun h ↦ hu2 ⟨by linarith [h.2], by linarith [h.1]⟩
          simp [g, gR, witnessScaledKernel, hnot1, hu2, hmu_not]
      · have hmu_not : -u ∉ Set.Icc (1 : ℝ) 2 := by
          have h0le : 0 ≤ u := not_lt.mp (Set.mem_Iio.not.mp hu0)
          intro h; linarith [h.1]
        simp [g, gR, Set.indicator_of_notMem hu0, hmu_not]
    rw [h1, integral_const_mul, integral_neg_eq_self]
  let r : ℝ := ∫ u : ℝ, gR u
  have hr_pos : 0 < r := by
    have ha1_pos : 0 < Real.sqrt (a 1) := Real.sqrt_pos.2 (ha.pos_of_pos (by norm_num))
    have hconst : IntegrableOn (fun _ : ℝ ↦ (1 / 8 : ℝ) * (Real.sqrt (a 1))⁻¹)
        (Set.Icc (1 : ℝ) 2) volume := integrableOn_const measure_Icc_lt_top.ne
    have hle : ∫ _ in Set.Icc (1 : ℝ) 2, (1 / 8 : ℝ) * (Real.sqrt (a 1))⁻¹ ≤ r := by
      dsimp only [r, gR]; rw [integral_indicator measurableSet_Icc]
      refine setIntegral_mono_on hconst hint measurableSet_Icc fun u hu ↦ ?_
      have hau_le : a u ≤ a 1 := ha.strictAntiOn.antitoneOn
        (Set.mem_Ioi.2 (by norm_num)) (Set.mem_Ioi.2 (by linarith [hu.1])) hu.1
      exact mul_le_mul_of_nonneg_left (inv_anti₀
        (Real.sqrt_pos.2 (ha.pos_of_pos (by linarith [hu.1]))) (Real.sqrt_le_sqrt hau_le))
        (by norm_num)
    have hvol : ∫ _ in Set.Icc (1 : ℝ) 2, (1 / 8 : ℝ) * (Real.sqrt (a 1))⁻¹ =
        (1 / 8 : ℝ) * (Real.sqrt (a 1))⁻¹ := by
      rw [setIntegral_const, smul_eq_mul, measureReal_def, Real.volume_Icc]; norm_num
    rw [hvol] at hle
    exact lt_of_lt_of_le (mul_pos (by norm_num) (inv_pos.2 ha1_pos)) hle
  have hg_int : ∫ u : ℝ, g u = (r : ℂ) := integral_ofReal
  refine ⟨r, hr_pos, hpos_eq.trans hg_int, ?_⟩
  rw [hneg_eq, hg_int]; push_cast; ring

/-- Non-vanishing of the negative symbol component `truePhiNegC₀` of `witnessInvCubeScaledOp`. -/
theorem truePhiNegC₀_witnessScaledKernel_ne_zero :
    truePhiNegC₀ (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube
        witnessScaledKernel measurable_witnessScaledKernel
        (hasHausdorffWeight_witnessScaledKernel _ isAdmissibleScale_inv_add_inv_cube) ≠ 0 := by
  obtain ⟨r, hr_pos, _, hneg⟩ := witnessScaledKernel_zero_eval
    (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube
  intro h0
  have hval := congrArg (fun f : C₀(ℝ, ℂ) ↦ f 0) h0
  rw [hneg, zero_apply, Complex.ofReal_eq_zero] at hval
  linarith

/-- Non-vanishing of `witnessInvCubeScaledOp`. -/
theorem witnessInvCubeScaledOp_ne_zero : witnessInvCubeScaledOp ≠ 0 := by
  let a : ℝ → ℝ := fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3
  have ha := isAdmissibleScale_inv_add_inv_cube
  intro h0
  apply truePhiNegC₀_witnessScaledKernel_ne_zero
  let Tsub : hausdorffSubalgebra a ha :=
    ⟨witnessInvCubeScaledOp,
      (mem_hausdorffSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet witnessScaledKernel a measurable_witnessScaledKernel
          ha.measurable ha.ae_ne_zero (hasHausdorffWeight_witnessScaledKernel a ha))⟩
  have hT0 : Tsub = 0 := Subtype.ext h0
  have hsym := congrArg (fun S : hausdorffSubalgebra a ha ↦ hausdorffSymbol a ha S) hT0
  change hausdorffSymbol a ha ⟨hausdorffOp witnessScaledKernel a measurable_witnessScaledKernel
      ha.measurable ha.ae_ne_zero (hasHausdorffWeight_witnessScaledKernel a ha), _⟩ = _ at hsym
  rw [hausdorffSymbol_hausdorffOp, map_zero] at hsym
  ext s
  have h01 := congrArg (fun Φ : C₀(ℝ, Matrix (Fin 2) (Fin 2) ℂ) ↦ Φ s 0 1) hsym
  simpa only [trueSymbolC₀_apply, circulantMat_apply, Fin.reduceEq, ↓reduceIte, zero_apply,
    Matrix.zero_apply] using h01

/-- Non-vanishing of `ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z ↦ z / (1 + z))
witnessInvCubeScaledOp`. -/
theorem witnessInvCubeScaledOp_holoCalc_ne_zero :
    ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z : ℂ ↦ z / (1 + z))
        witnessInvCubeScaledOp ≠ 0 := by
  have hTU : spectrum ℂ witnessInvCubeScaledOp ⊆ Metric.ball 0 1 :=
    Set.subset_union_left.trans spectrum_witnessInvCubeScaledOp_subset_ball_one
  have hF1 : DifferentiableOn ℂ (fun z : ℂ ↦ 1 + z) (Metric.ball 0 1) :=
    (differentiableOn_const 1).add differentiableOn_id
  have heq : Set.EqOn (fun z : ℂ ↦ (1 + z) * (z / (1 + z))) id (Metric.ball 0 1) := fun z hz ↦ by
    simp only [id_eq]
    exact mul_div_cancel₀ z (one_add_ne_zero_of_mem_ball hz)
  have hprod : (1 + witnessInvCubeScaledOp) *
      ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z : ℂ ↦ z / (1 + z))
        witnessInvCubeScaledOp = witnessInvCubeScaledOp := by
    have hid := ContinuousLinearMap.holoCalc_id Metric.isOpen_ball hTU
    have hadd := ContinuousLinearMap.holoCalc_add Metric.isOpen_ball hTU
      (differentiableOn_const (1 : ℂ)) differentiableOn_id
    change ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z : ℂ ↦ 1 + z)
        witnessInvCubeScaledOp = _ at hadd
    have hmul := ContinuousLinearMap.holoCalc_mul Metric.isOpen_ball hTU hF1
      differentiableOn_div_one_add_ball
    rw [ContinuousLinearMap.holoCalc_congr Metric.isOpen_ball hTU heq, hid] at hmul
    rw [ContinuousLinearMap.holoCalc_one Metric.isOpen_ball hTU, hid] at hadd
    rw [← hadd, ← hmul]
  intro h0
  rw [h0, mul_zero] at hprod
  exact witnessInvCubeScaledOp_ne_zero hprod.symm

/-- Non-vanishing of the off-diagonal symbol entry `(0, 1)` at `s = 0` for
`ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z ↦ z / (1 + z)) witnessInvCubeScaledOp`. -/
theorem hausdorffSymbol_witnessInvCubeScaledOp_holoCalc_offDiag_ne_zero :
    ∃ Tsub : hausdorffSubalgebra (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube,
      (Tsub : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) =
        ContinuousLinearMap.holoCalc (Metric.ball 0 1) (fun z : ℂ ↦ z / (1 + z))
          witnessInvCubeScaledOp ∧
      hausdorffSymbol (fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3) isAdmissibleScale_inv_add_inv_cube
        Tsub 0 0 1 ≠ 0 := by
  let a : ℝ → ℝ := fun u : ℝ ↦ u⁻¹ + u⁻¹ ^ 3
  have ha := isAdmissibleScale_inv_add_inv_cube
  let T₀ : hausdorffSubalgebra a ha :=
    ⟨witnessInvCubeScaledOp,
      (mem_hausdorffSubalgebra_iff a ha _).mpr
        (hausdorffOp_mem_hausdorffAlgebraSet witnessScaledKernel a measurable_witnessScaledKernel
          ha.measurable ha.ae_ne_zero (hasHausdorffWeight_witnessScaledKernel a ha))⟩
  have hTU : spectrum ℂ
      (T₀ : Lp ℂ 2 (volume : Measure ℝ) →L[ℂ] Lp ℂ 2 (volume : Measure ℝ)) ⊆ Metric.ball 0 1 :=
    Set.subset_union_left.trans spectrum_witnessInvCubeScaledOp_subset_ball_one
  let Tcalc := holoCalcSubalgebra a ha T₀ Metric.isOpen_ball hTU
    differentiableOn_div_one_add_ball (by norm_num)
  refine ⟨Tcalc, coe_holoCalcSubalgebra a ha T₀ Metric.isOpen_ball hTU
    differentiableOn_div_one_add_ball (by norm_num), ?_⟩
  rw [hausdorffSymbol_holoCalc a ha T₀ Metric.isOpen_ball hTU
    differentiableOn_div_one_add_ball (by norm_num) 0, circulantMat_apply]
  simp only [Fin.reduceEq, ↓reduceIte]
  have hSymT₀ : hausdorffSymbol a ha T₀ = trueSymbolC₀ a ha witnessScaledKernel
      measurable_witnessScaledKernel (hasHausdorffWeight_witnessScaledKernel a ha) :=
    hausdorffSymbol_hausdorffOp a ha witnessScaledKernel measurable_witnessScaledKernel
      (hasHausdorffWeight_witnessScaledKernel a ha)
  obtain ⟨r, hr_pos, hpos, hneg⟩ := witnessScaledKernel_zero_eval a ha
  have h00 : hausdorffSymbol a ha T₀ 0 0 0 = (r : ℂ) := by
    rw [hSymT₀, trueSymbolC₀_apply, circulantMat_apply]; simp only [↓reduceIte, hpos]
  have h01 : hausdorffSymbol a ha T₀ 0 0 1 = ((1 / 2 * r : ℝ) : ℂ) := by
    rw [hSymT₀, trueSymbolC₀_apply, circulantMat_apply]; simp only [Fin.reduceEq, ↓reduceIte, hneg]
  rw [h00, h01]
  have hre_diff :
      (((r : ℂ) + ((1 / 2 * r : ℝ) : ℂ)) / (1 + ((r : ℂ) + ((1 / 2 * r : ℝ) : ℂ))) -
        ((r : ℂ) - ((1 / 2 * r : ℝ) : ℂ)) / (1 + ((r : ℂ) - ((1 / 2 * r : ℝ) : ℂ)))) / 2 =
      ((((r + 1 / 2 * r) / (1 + (r + 1 / 2 * r)) -
        (r - 1 / 2 * r) / (1 + (r - 1 / 2 * r))) / 2 : ℝ) : ℂ) := by
    push_cast; ring
  rw [hre_diff, ne_eq, Complex.ofReal_eq_zero]
  have hden1 : 0 < 1 + (r + 1 / 2 * r) := by linarith
  have hden2 : 0 < 1 + (r - 1 / 2 * r) := by linarith
  have hgt : (r - 1 / 2 * r) / (1 + (r - 1 / 2 * r)) <
      (r + 1 / 2 * r) / (1 + (r + 1 / 2 * r)) := by
    rw [div_lt_div_iff₀ hden2 hden1]; nlinarith
  linarith

end ClassicalAndWitness

end Papers.arxiv_2306_14000

end
