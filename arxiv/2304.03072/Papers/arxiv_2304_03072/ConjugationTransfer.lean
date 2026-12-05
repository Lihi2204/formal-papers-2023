module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Linus Bergqvist, "Necessary conditions on
   the support of RP-measures", arXiv:2304.03072 (v1), https://arxiv.org/abs/2304.03072v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.LinearMeasureZero
public import PaperLib.Analysis.SeveralComplexVariables.PolydiscBoundary.RPMeasure
public import Mathlib.MeasureTheory.Measure.Support

/-!
# Zero-Axes Duality and Conjugation Transfer for RP-Measures

This module formalizes Section 1 and Section 2 (through Lemma 2) of Linus Bergqvist, *Necessary
conditions on the support of RP-measures* (`arXiv:2304.03072v1`,
`main.tex`), under standard Lean axioms. All declarations live in
`namespace Papers.arxiv_2304_03072`.

## Main declarations and source correspondence (`main.tex`, `arXiv:2304.03072v1`)

* Theorem 1 (`\label{6.1.2. for A_00}`, lines 177--181):
  `isInterpolationSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule`,
  `isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule`,
  `isInterpolationSet_polydiscZeroAxesSubmodule_iff_isAnnihilatorNullSet`,
  `exists_domainAlg_zeroAxes_restrict_eq_iff_isAnnihilatorNullSet`.
* Lemma 1 (`\label{A_00 support level sets}`, lines 205--214):
  `not_support_subset_levelSet_of_isPosAnnihilatingMeasure`.
* Pushforward and Remark (lines 236--251):
  `isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure`,
  `isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure`,
  `isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map`,
  `isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map`.
* Lemma 2 (`\label{Transform support}`, lines 256--264):
  `no_isRPMeasure_support_subset_preimage_of_no_isSignedAnnihilatingMeasure`,
  `no_isRPMeasure_two_support_subset_preimage_iff`,
  `no_isPosRPMeasure_support_subset_preimage_of_no_isPosAnnihilatingMeasure`,
  `no_isPosRPMeasure_two_support_subset_preimage_iff`,
  `apply_preimage_eq_zero_of_isRPMeasure`,
  `forall_isRPMeasure_two_apply_preimage_eq_zero_iff`,
  `variation_preimage_eq_zero_of_isRPMeasure`,
  `forall_isRPMeasure_two_variation_preimage_eq_zero_iff`,
  `measure_preimage_eq_zero_of_isPosRPMeasure`,
  `forall_isPosRPMeasure_two_measure_preimage_eq_zero_iff`.
* Dimension $n = 1$ erratum counterexample (Lemma 2 omits $n \ge 2$ in `main.tex` lines
  256--264; repaired by requiring `2 ≤ n`):
  `exists_counterexample_transform_support_dim_one`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_03072

open Complex MeasureTheory Metric PaperLib.PolydiscBoundary Set Topology
open scoped ENNReal NNReal

/-! ### Rudin Interpolation--Annihilator Duality for $A_{\vec{0}}(\mathbb{T}^n)$ -/

section ZeroAxesDuality

/-- A subset $K \subseteq \mathbb{T}^n$ is an interpolation set for the polydisc algebra
$A(\mathbb{T}^n)$ if and only if it is an interpolation set for the zero-axes boundary ideal
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isInterpolationSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule {n : ℕ}
    {K : Set (Fin n → Circle)} :
    IsInterpolationSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K ↔
      IsInterpolationSet (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) K :=
  PaperLib.PolydiscBoundary.isInterpolationSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule

/-- A subset $K \subseteq \mathbb{T}^n$ is an annihilator-null set for the polydisc algebra
$A(\mathbb{T}^n)$ if and only if it is an annihilator-null set for the zero-axes boundary ideal
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule {n : ℕ}
    {K : Set (Fin n → Circle)} :
    IsAnnihilatorNullSet (polydiscBoundaryAlg n : Set C(Fin n → Circle, ℂ)) K ↔
      IsAnnihilatorNullSet (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) K :=
  PaperLib.PolydiscBoundary.isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule

/-- A compact subset $S \subseteq \mathbb{T}^n$ is an interpolation set for the zero-axes boundary
ideal $A_{\vec{0}}(\mathbb{T}^n)$ if and only if $S$ is an annihilator-null set for
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isInterpolationSet_polydiscZeroAxesSubmodule_iff_isAnnihilatorNullSet {n : ℕ}
    {S : Set (Fin n → Circle)} (hS : IsCompact S) :
    IsInterpolationSet (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) S ↔
      IsAnnihilatorNullSet (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) S := by
  rw [← isInterpolationSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule,
    isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet hS,
    isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule]

/-- A compact subset $S \subseteq \mathbb{T}^n$ has the property that every continuous function
$\varphi \in C(S, \mathbb{C})$ is the boundary restriction to $S$ of $z_1 \cdots z_n f(z)$ for
some $f$ in the polydisc algebra $A(\mathbb{D}^n)$ if and only if $S$ is an annihilator-null set
for $A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem exists_domainAlg_zeroAxes_restrict_eq_iff_isAnnihilatorNullSet {n : ℕ}
    {S : Set (Fin n → Circle)} (hS : IsCompact S) :
    (∀ φ : C(S, ℂ), ∃ f : DomainAlg (ball (0 : Fin n → ℂ) 1),
      (polydiscToBoundary n
        ((∏ i : Fin n, DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)) i) *
          f)).restrict S = φ) ↔
      IsAnnihilatorNullSet (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) S := by
  rw [← isInterpolationSet_polydiscZeroAxesSubmodule_iff_isAnnihilatorNullSet hS,
    isInterpolationSet_iff]
  have hdiag : polydiscToBoundary n
      (∏ i : Fin n, DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)) i) =
      polytorusDiagChar n := by
    ext ζ
    simp [map_prod]
  refine ⟨fun h φ ↦ ?_, fun h φ ↦ ?_⟩
  · obtain ⟨f, hf⟩ := h φ
    refine ⟨polydiscToBoundary n
      ((∏ i : Fin n, DomainAlg.coord (isBounded_ball (x := (0 : Fin n → ℂ)) (r := 1)) i) * f),
      ?_, hf⟩
    rw [SetLike.mem_coe, mem_polydiscZeroAxesSubmodule_iff]
    exact ⟨polydiscToBoundary n f, mem_polydiscBoundaryAlg_iff.mpr ⟨f, rfl⟩,
      by rw [map_mul, hdiag]⟩
  · obtain ⟨g, hg, hres⟩ := h φ
    rw [SetLike.mem_coe, mem_polydiscZeroAxesSubmodule_iff] at hg
    obtain ⟨k, hk, rfl⟩ := hg
    obtain ⟨f, rfl⟩ := mem_polydiscBoundaryAlg_iff.mp hk
    refine ⟨f, ?_⟩
    rw [map_mul, hdiag]
    exact hres

end ZeroAxesDuality

/-! ### Level-Set Obstruction for Positive Annihilators of $A_{\vec{0}}(\mathbb{T}^n)$ -/

section LevelSetObstruction

/-- The support of a non-zero positive Borel measure annihilating $A_{\vec{0}}(\mathbb{T}^n)$
cannot be contained in the $\alpha$-level set $\{ \zeta \in \mathbb{T}^n : f(\zeta) = \alpha \}$
of any $f \in A_{\vec{0}}(\mathbb{T}^n)$ with $\alpha \ne 0$. -/
theorem not_support_subset_levelSet_of_isPosAnnihilatingMeasure {n : ℕ}
    {μ : Measure (Fin n → Circle)} (hμ_ne : μ ≠ 0)
    (hμ : IsPosAnnihilatingMeasure
      (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ)
    {f : C(Fin n → Circle, ℂ)} (hf : f ∈ polydiscZeroAxesSubmodule n)
    {α : ℂ} (hα : α ≠ 0) :
    ¬ μ.support ⊆ {ζ : Fin n → Circle | f ζ = α} := fun hsub ↦ by
  rw [isPosAnnihilatingMeasure_iff] at hμ
  obtain ⟨hfin, hann⟩ := hμ
  have hzero : ∫ ζ, f ζ ∂μ = 0 := hann f hf
  have hsupp_ae : ∀ᵐ ζ ∂μ, ζ ∈ μ.support := Measure.measure_compl_support
  have hae : (fun ζ ↦ f ζ) =ᵐ[μ] fun _ ↦ α :=
    hsupp_ae.mono fun ζ hζ ↦ hsub hζ
  rw [integral_congr_ae hae, integral_const, Complex.real_smul] at hzero
  have huniv_pos : 0 < μ.real Set.univ :=
    ENNReal.toReal_pos (Measure.measure_univ_ne_zero.mpr hμ_ne) (measure_ne_top μ Set.univ)
  exact mul_ne_zero (Complex.ofReal_ne_zero.mpr huniv_pos.ne') hα hzero

end LevelSetObstruction

/-! ### Pushforward of RP-Measures under Last-Coordinate Conjugation -/

section ConjugationPushforward

/-- For $n \ge 2$, the pushforward of a signed RP-measure on $\mathbb{T}^n$ under last-coordinate
conjugation $T_n$ annihilates the zero-axes boundary ideal $A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {σ : SignedMeasure (Fin n → Circle)} (hσ : IsRPMeasure σ) :
    IsSignedAnnihilatingMeasure (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ))
      (VectorMeasure.map σ (polytorusLastConj n)) :=
  PaperLib.PolydiscBoundary.isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure hn hσ

/-- For $n \ge 2$, the pushforward of a positive RP-measure on $\mathbb{T}^n$ under
last-coordinate conjugation $T_n$ is a positive Borel measure annihilating
$A_{\vec{0}}(\mathbb{T}^n)$. -/
theorem isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {μ : Measure (Fin n → Circle)} (hμ : IsPosRPMeasure μ) :
    IsPosAnnihilatingMeasure (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ))
      (Measure.map (polytorusLastConj n) μ) :=
  PaperLib.PolydiscBoundary.isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure hn hμ

/-- In dimension $n = 2$, a signed Borel measure $\sigma$ on $\mathbb{T}^2$ is an RP-measure if
and only if its pushforward under $T_2$ annihilates $A_{\vec{0}}(\mathbb{T}^2)$. -/
theorem isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map
    {σ : SignedMeasure (Fin 2 → Circle)} :
    IsRPMeasure σ ↔
      IsSignedAnnihilatingMeasure (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ))
        (VectorMeasure.map σ (polytorusLastConj 2)) :=
  PaperLib.PolydiscBoundary.isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map

/-- In dimension $n = 2$, a positive Borel measure $\mu$ on $\mathbb{T}^2$ is a positive
RP-measure if and only if its pushforward under $T_2$ is a positive Borel measure annihilating
$A_{\vec{0}}(\mathbb{T}^2)$. -/
theorem isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map {μ : Measure (Fin 2 → Circle)} :
    IsPosRPMeasure μ ↔
      IsPosAnnihilatingMeasure (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ))
        (Measure.map (polytorusLastConj 2) μ) :=
  PaperLib.PolydiscBoundary.isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map

end ConjugationPushforward

/-! ### Support and Null-Set Transfer under Last-Coordinate Conjugation -/

section ConjugationTransfer

private lemma preimage_preimage_polytorusLastConj {n : ℕ} (S : Set (Fin n → Circle)) :
    polytorusLastConj n ⁻¹' (polytorusLastConj n ⁻¹' S) = S := by
  ext ζ; rw [mem_preimage, mem_preimage, polytorusLastConj_apply_polytorusLastConj]

private lemma map_map_polytorusLastConj_measure {n : ℕ} (μ : Measure (Fin n → Circle)) :
    Measure.map (polytorusLastConj n) (Measure.map (polytorusLastConj n) μ) = μ := by
  have hm := (polytorusLastConj n).continuous.measurable
  rw [Measure.map_map hm hm, show (polytorusLastConj n ∘ polytorusLastConj n) = id
    from funext (polytorusLastConj_apply_polytorusLastConj n), Measure.map_id]

private lemma map_polytorusLastConj_measure_ne_zero_iff {n : ℕ} {μ : Measure (Fin n → Circle)} :
    Measure.map (polytorusLastConj n) μ ≠ 0 ↔ μ ≠ 0 := by
  refine ⟨fun h h0 ↦ h (by rw [h0, Measure.map_zero]), fun h h0 ↦ h ?_⟩
  rw [← map_map_polytorusLastConj_measure μ, h0, Measure.map_zero]

private lemma map_map_polytorusLastConj_vectorMeasure {n : ℕ}
    (σ : SignedMeasure (Fin n → Circle)) :
    VectorMeasure.map (VectorMeasure.map σ (polytorusLastConj n)) (polytorusLastConj n) = σ := by
  have hm := (polytorusLastConj n).continuous.measurable
  ext s hs
  rw [VectorMeasure.map_apply _ hm hs, VectorMeasure.map_apply _ hm (hs.preimage hm),
    preimage_preimage_polytorusLastConj]

private lemma map_polytorusLastConj_vectorMeasure_ne_zero_iff {n : ℕ}
    {σ : SignedMeasure (Fin n → Circle)} :
    VectorMeasure.map σ (polytorusLastConj n) ≠ 0 ↔ σ ≠ 0 := by
  refine ⟨fun h h0 ↦ h (by rw [h0, VectorMeasure.map_zero]), fun h h0 ↦ h ?_⟩
  rw [← map_map_polytorusLastConj_vectorMeasure σ, h0, VectorMeasure.map_zero]

private lemma support_map_polytorusLastConj {n : ℕ} (ρ : Measure (Fin n → Circle)) :
    (Measure.map (polytorusLastConj n) ρ).support = polytorusLastConj n ⁻¹' ρ.support := by
  ext ζ
  simp only [Measure.support_eq_forall_isOpen, mem_ofPred_eq, mem_preimage]
  have hm := (polytorusLastConj n).continuous.measurable
  refine ⟨fun h u hζu hu ↦ ?_, fun h u hζu hu ↦ ?_⟩
  · have hopen := hu.preimage (polytorusLastConj n).continuous
    have hpos := h (polytorusLastConj n ⁻¹' u) hζu hopen
    rwa [Measure.map_apply hm hopen.measurableSet, preimage_preimage_polytorusLastConj] at hpos
  · rw [Measure.map_apply hm hu.measurableSet]
    have hmem : polytorusLastConj n ζ ∈ polytorusLastConj n ⁻¹' u := by
      rwa [mem_preimage, polytorusLastConj_apply_polytorusLastConj]
    exact h _ hmem (hu.preimage (polytorusLastConj n).continuous)

private lemma support_map_polytorusLastConj_subset_iff {n : ℕ} {ρ : Measure (Fin n → Circle)}
    {S : Set (Fin n → Circle)} :
    (Measure.map (polytorusLastConj n) ρ).support ⊆ S ↔
      ρ.support ⊆ polytorusLastConj n ⁻¹' S := by
  rw [support_map_polytorusLastConj]
  refine ⟨fun h ζ hζ ↦ h ?_, fun h ζ hζ ↦ ?_⟩
  · rwa [mem_preimage, polytorusLastConj_apply_polytorusLastConj]
  · have hmem := h hζ
    rwa [mem_preimage, polytorusLastConj_apply_polytorusLastConj] at hmem

/-- For $n \ge 2$, if no non-zero signed Borel measure annihilating $A_{\vec{0}}(\mathbb{T}^n)$ has
total-variation support contained in $S \subseteq \mathbb{T}^n$, then no non-zero signed RP-measure
has total-variation support contained in $T_n^{-1}(S)$. -/
theorem no_isRPMeasure_support_subset_preimage_of_no_isSignedAnnihilatingMeasure {n : ℕ}
    (hn : 2 ≤ n) {S : Set (Fin n → Circle)}
    (hS : ∀ μ : SignedMeasure (Fin n → Circle), μ ≠ 0 →
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ →
      ¬ μ.variation.support ⊆ S)
    {ν : SignedMeasure (Fin n → Circle)} (hν_ne : ν ≠ 0) (hν : IsRPMeasure ν) :
    ¬ ν.variation.support ⊆ polytorusLastConj n ⁻¹' S := fun hsub ↦ by
  refine hS (VectorMeasure.map ν (polytorusLastConj n))
    (map_polytorusLastConj_vectorMeasure_ne_zero_iff.mpr hν_ne)
    (isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure hn hν) ?_
  rwa [variation_map_polytorusLastConj, support_map_polytorusLastConj_subset_iff]

/-- In dimension $n = 2$, no non-zero signed RP-measure has total-variation support contained in
$T_2^{-1}(S)$ if and only if no non-zero signed measure annihilating $A_{\vec{0}}(\mathbb{T}^2)$
has total-variation support contained in $S$. -/
theorem no_isRPMeasure_two_support_subset_preimage_iff {S : Set (Fin 2 → Circle)} :
    (∀ ν : SignedMeasure (Fin 2 → Circle), ν ≠ 0 → IsRPMeasure ν →
      ¬ ν.variation.support ⊆ polytorusLastConj 2 ⁻¹' S) ↔
    (∀ μ : SignedMeasure (Fin 2 → Circle), μ ≠ 0 →
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ)) μ →
      ¬ μ.variation.support ⊆ S) := by
  refine ⟨fun h μ hμ_ne hμ hsub ↦ ?_, fun h _ hν_ne hν ↦
    no_isRPMeasure_support_subset_preimage_of_no_isSignedAnnihilatingMeasure
      (by decide) h hν_ne hν⟩
  have hν_rp : IsRPMeasure (VectorMeasure.map μ (polytorusLastConj 2)) :=
    isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map.mpr
      (by rwa [map_map_polytorusLastConj_vectorMeasure])
  refine h (VectorMeasure.map μ (polytorusLastConj 2))
    (map_polytorusLastConj_vectorMeasure_ne_zero_iff.mpr hμ_ne) hν_rp ?_
  rwa [variation_map_polytorusLastConj, support_map_polytorusLastConj_subset_iff,
    preimage_preimage_polytorusLastConj]

/-- For $n \ge 2$, if no non-zero positive Borel measure annihilating $A_{\vec{0}}(\mathbb{T}^n)$
has support contained in $S \subseteq \mathbb{T}^n$, then no non-zero positive RP-measure has
support contained in $T_n^{-1}(S)$. -/
theorem no_isPosRPMeasure_support_subset_preimage_of_no_isPosAnnihilatingMeasure {n : ℕ}
    (hn : 2 ≤ n) {S : Set (Fin n → Circle)}
    (hS : ∀ μ : Measure (Fin n → Circle), μ ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ →
      ¬ μ.support ⊆ S)
    {ν : Measure (Fin n → Circle)} (hν_ne : ν ≠ 0) (hν : IsPosRPMeasure ν) :
    ¬ ν.support ⊆ polytorusLastConj n ⁻¹' S := fun hsub ↦
  hS (Measure.map (polytorusLastConj n) ν)
    (map_polytorusLastConj_measure_ne_zero_iff.mpr hν_ne)
    (isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure hn hν)
    (support_map_polytorusLastConj_subset_iff.mpr hsub)

/-- In dimension $n = 2$, no non-zero positive RP-measure has support contained in $T_2^{-1}(S)$
if and only if no non-zero positive Borel measure annihilating $A_{\vec{0}}(\mathbb{T}^2)$ has
support contained in $S$. -/
theorem no_isPosRPMeasure_two_support_subset_preimage_iff {S : Set (Fin 2 → Circle)} :
    (∀ ν : Measure (Fin 2 → Circle), ν ≠ 0 → IsPosRPMeasure ν →
      ¬ ν.support ⊆ polytorusLastConj 2 ⁻¹' S) ↔
    (∀ μ : Measure (Fin 2 → Circle), μ ≠ 0 →
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ)) μ →
      ¬ μ.support ⊆ S) := by
  refine ⟨fun h μ hμ_ne hμ hsub ↦ ?_, fun h _ hν_ne hν ↦
    no_isPosRPMeasure_support_subset_preimage_of_no_isPosAnnihilatingMeasure
      (by decide) h hν_ne hν⟩
  have hν_rp : IsPosRPMeasure (Measure.map (polytorusLastConj 2) μ) :=
    isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map.mpr
      (by rwa [map_map_polytorusLastConj_measure])
  refine h (Measure.map (polytorusLastConj 2) μ)
    (map_polytorusLastConj_measure_ne_zero_iff.mpr hμ_ne) hν_rp ?_
  rwa [support_map_polytorusLastConj_subset_iff, preimage_preimage_polytorusLastConj]

/-- For $n \ge 2$ and any compact subset $S \subseteq \mathbb{T}^n$, if $\mu(S) = 0$ for every
signed Borel measure $\mu$ annihilating $A_{\vec{0}}(\mathbb{T}^n)$, then $\nu(T_n^{-1}(S)) = 0$
for every signed RP-measure $\nu$ on $\mathbb{T}^n$. -/
theorem apply_preimage_eq_zero_of_isRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {S : Set (Fin n → Circle)} (hS : IsCompact S)
    (hnull : ∀ μ : SignedMeasure (Fin n → Circle),
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ →
      μ S = 0)
    {ν : SignedMeasure (Fin n → Circle)} (hν : IsRPMeasure ν) :
    ν (polytorusLastConj n ⁻¹' S) = 0 := by
  have h0 := hnull (VectorMeasure.map ν (polytorusLastConj n))
    (isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure hn hν)
  rwa [VectorMeasure.map_apply ν (polytorusLastConj n).continuous.measurable
    hS.isClosed.measurableSet] at h0

/-- In dimension $n = 2$, for any compact subset $S \subseteq \mathbb{T}^2$, every signed
RP-measure vanishes on $T_2^{-1}(S)$ if and only if every signed Borel measure annihilating
$A_{\vec{0}}(\mathbb{T}^2)$ vanishes on $S$. -/
theorem forall_isRPMeasure_two_apply_preimage_eq_zero_iff {S : Set (Fin 2 → Circle)}
    (hS : IsCompact S) :
    (∀ ν : SignedMeasure (Fin 2 → Circle), IsRPMeasure ν →
      ν (polytorusLastConj 2 ⁻¹' S) = 0) ↔
    (∀ μ : SignedMeasure (Fin 2 → Circle),
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ)) μ →
      μ S = 0) := by
  refine ⟨fun h μ hμ ↦ ?_, fun h _ hν ↦
    apply_preimage_eq_zero_of_isRPMeasure (by decide) hS h hν⟩
  have hν : IsRPMeasure (VectorMeasure.map μ (polytorusLastConj 2)) :=
    isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map.mpr
      (by rwa [map_map_polytorusLastConj_vectorMeasure])
  have h0 := h (VectorMeasure.map μ (polytorusLastConj 2)) hν
  have hm := (polytorusLastConj 2).continuous.measurable
  rwa [VectorMeasure.map_apply μ hm (hS.isClosed.measurableSet.preimage hm),
    preimage_preimage_polytorusLastConj] at h0

/-- For $n \ge 2$ and any compact subset $S \subseteq \mathbb{T}^n$, if $|\mu|(S) = 0$ for every
signed Borel measure $\mu$ annihilating $A_{\vec{0}}(\mathbb{T}^n)$, then $|\nu|(T_n^{-1}(S)) = 0$
for every signed RP-measure $\nu$ on $\mathbb{T}^n$. -/
theorem variation_preimage_eq_zero_of_isRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {S : Set (Fin n → Circle)} (hS : IsCompact S)
    (hnull : ∀ μ : SignedMeasure (Fin n → Circle),
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ →
      μ.variation S = 0)
    {ν : SignedMeasure (Fin n → Circle)} (hν : IsRPMeasure ν) :
    ν.variation (polytorusLastConj n ⁻¹' S) = 0 := by
  have h0 := hnull (VectorMeasure.map ν (polytorusLastConj n))
    (isSignedAnnihilatingMeasure_map_polytorusLastConj_of_isRPMeasure hn hν)
  rwa [variation_map_polytorusLastConj,
    Measure.map_apply (polytorusLastConj n).continuous.measurable
      hS.isClosed.measurableSet] at h0

/-- In dimension $n = 2$, for any compact subset $S \subseteq \mathbb{T}^2$, the total variation
$|\nu|(T_2^{-1}(S))$ vanishes for every signed RP-measure $\nu$ if and only if $|\mu|(S) = 0$ for
every signed Borel measure $\mu$ annihilating $A_{\vec{0}}(\mathbb{T}^2)$. -/
theorem forall_isRPMeasure_two_variation_preimage_eq_zero_iff {S : Set (Fin 2 → Circle)}
    (hS : IsCompact S) :
    (∀ ν : SignedMeasure (Fin 2 → Circle), IsRPMeasure ν →
      ν.variation (polytorusLastConj 2 ⁻¹' S) = 0) ↔
    (∀ μ : SignedMeasure (Fin 2 → Circle),
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ)) μ →
      μ.variation S = 0) := by
  refine ⟨fun h μ hμ ↦ ?_, fun h _ hν ↦
    variation_preimage_eq_zero_of_isRPMeasure (by decide) hS h hν⟩
  have hν : IsRPMeasure (VectorMeasure.map μ (polytorusLastConj 2)) :=
    isRPMeasure_two_iff_isSignedAnnihilatingMeasure_map.mpr
      (by rwa [map_map_polytorusLastConj_vectorMeasure])
  have h0 := h (VectorMeasure.map μ (polytorusLastConj 2)) hν
  have hm := (polytorusLastConj 2).continuous.measurable
  rwa [variation_map_polytorusLastConj,
    Measure.map_apply hm (hS.isClosed.measurableSet.preimage hm),
    preimage_preimage_polytorusLastConj] at h0

/-- For $n \ge 2$ and any compact subset $S \subseteq \mathbb{T}^n$, if $\mu(S) = 0$ for every
positive Borel measure $\mu$ annihilating $A_{\vec{0}}(\mathbb{T}^n)$, then $\nu(T_n^{-1}(S)) = 0$
for every positive RP-measure $\nu$ on $\mathbb{T}^n$. -/
theorem measure_preimage_eq_zero_of_isPosRPMeasure {n : ℕ} (hn : 2 ≤ n)
    {S : Set (Fin n → Circle)} (hS : IsCompact S)
    (hnull : ∀ μ : Measure (Fin n → Circle),
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule n : Set C(Fin n → Circle, ℂ)) μ →
      μ S = 0)
    {ν : Measure (Fin n → Circle)} (hν : IsPosRPMeasure ν) :
    ν (polytorusLastConj n ⁻¹' S) = 0 := by
  have h0 := hnull (Measure.map (polytorusLastConj n) ν)
    (isPosAnnihilatingMeasure_map_polytorusLastConj_of_isPosRPMeasure hn hν)
  rwa [Measure.map_apply (polytorusLastConj n).continuous.measurable
    hS.isClosed.measurableSet] at h0

/-- In dimension $n = 2$, for any compact subset $S \subseteq \mathbb{T}^2$, every positive
RP-measure vanishes on $T_2^{-1}(S)$ if and only if every positive Borel measure annihilating
$A_{\vec{0}}(\mathbb{T}^2)$ vanishes on $S$. -/
theorem forall_isPosRPMeasure_two_measure_preimage_eq_zero_iff {S : Set (Fin 2 → Circle)}
    (hS : IsCompact S) :
    (∀ ν : Measure (Fin 2 → Circle), IsPosRPMeasure ν →
      ν (polytorusLastConj 2 ⁻¹' S) = 0) ↔
    (∀ μ : Measure (Fin 2 → Circle),
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 2 : Set C(Fin 2 → Circle, ℂ)) μ →
      μ S = 0) := by
  refine ⟨fun h μ hμ ↦ ?_, fun h _ hν ↦
    measure_preimage_eq_zero_of_isPosRPMeasure (by decide) hS h hν⟩
  have hν : IsPosRPMeasure (Measure.map (polytorusLastConj 2) μ) :=
    isPosRPMeasure_two_iff_isPosAnnihilatingMeasure_map.mpr
      (by rwa [map_map_polytorusLastConj_measure])
  have h0 := h (Measure.map (polytorusLastConj 2) μ) hν
  have hm := (polytorusLastConj 2).continuous.measurable
  rwa [Measure.map_apply hm (hS.isClosed.measurableSet.preimage hm),
    preimage_preimage_polytorusLastConj] at h0

end ConjugationTransfer

/-! ### Dimension $n = 1$ Sharpness Counterexample -/

section ErrataCounterexample

/-- At dimension $n = 1$, the singleton $S = \{1\} \subseteq \mathbb{T}^1$ is compact, every signed
or positive Borel measure annihilating $A_{\vec{0}}(\mathbb{T}^1)$ vanishes on $S$, and no non-zero
signed or positive annihilator of $A_{\vec{0}}(\mathbb{T}^1)$ has support contained in $S$, yet
the unit point mass $\nu = \delta_1$ is a non-zero positive RP-measure with
$\mathrm{supp}(\nu) \subseteq T_1^{-1}(S)$ and $\nu(T_1^{-1}(S)) \ne 0$. -/
theorem exists_counterexample_transform_support_dim_one :
    ∃ (S : Set (Fin 1 → Circle)) (ν : Measure (Fin 1 → Circle)),
      IsCompact S ∧
      (∀ μ : SignedMeasure (Fin 1 → Circle), μ ≠ 0 →
        IsSignedAnnihilatingMeasure
          (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ)) μ →
        ¬ μ.variation.support ⊆ S) ∧
      (∀ μ : Measure (Fin 1 → Circle), μ ≠ 0 →
        IsPosAnnihilatingMeasure
          (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ)) μ →
        ¬ μ.support ⊆ S) ∧
      (∀ μ : SignedMeasure (Fin 1 → Circle),
        IsSignedAnnihilatingMeasure
          (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ)) μ →
        μ.variation S = 0 ∧ μ S = 0) ∧
      (∀ μ : Measure (Fin 1 → Circle),
        IsPosAnnihilatingMeasure
          (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ)) μ →
        μ S = 0) ∧
      ν ≠ 0 ∧ IsPosRPMeasure ν ∧
      ν.support ⊆ polytorusLastConj 1 ⁻¹' S ∧
      ν (polytorusLastConj 1 ⁻¹' S) ≠ 0 := by
  have hnull_S : IsAnnihilatorNullSet
      (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ))
      ({1} : Set (Fin 1 → Circle)) := by
    rw [← isAnnihilatorNullSet_polydiscBoundaryAlg_iff_polydiscZeroAxesSubmodule,
      ← isInterpolationSet_polydiscBoundaryAlg_iff_isAnnihilatorNullSet isCompact_singleton]
    exact isInterpolationSet_polydiscBoundaryAlg_singleton 1
  have hsigned_zero : ∀ μ : SignedMeasure (Fin 1 → Circle),
      IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ)) μ →
      μ.variation ({1} : Set (Fin 1 → Circle)) = 0 ∧ μ ({1} : Set (Fin 1 → Circle)) = 0 := by
    intro μ hμ
    rw [isSignedAnnihilatingMeasure_iff] at hμ
    have hvar : μ.variation ({1} : Set (Fin 1 → Circle)) = 0 := by
      have h := isAnnihilatorNullSet_iff.mp hnull_S (VectorMeasure.scalarMeasureOfReal μ) hμ
      rwa [VectorMeasure.variation_scalarMeasureOfReal] at h
    refine ⟨hvar, ?_⟩
    exact (VectorMeasure.variation_apply_eq_zero (measurableSet_singleton 1)).mp hvar
      {1} Subset.rfl (measurableSet_singleton 1)
  have hpos_zero : ∀ μ : Measure (Fin 1 → Circle),
      IsPosAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ)) μ →
      μ ({1} : Set (Fin 1 → Circle)) = 0 := by
    intro μ hμ
    have hfin : IsFiniteMeasure μ := (isPosAnnihilatingMeasure_iff.mp hμ).1
    have hμs : IsSignedAnnihilatingMeasure
        (polydiscZeroAxesSubmodule 1 : Set C(Fin 1 → Circle, ℂ)) μ.toSignedMeasure :=
      (isPosAnnihilatingMeasure_iff_isSignedAnnihilatingMeasure _ μ).mp hμ
    have h0 : μ.toSignedMeasure ({1} : Set (Fin 1 → Circle)) = 0 := (hsigned_zero _ hμs).2
    rw [Measure.toSignedMeasure_apply_measurable (measurableSet_singleton 1),
      measureReal_eq_zero_iff] at h0
    exact h0
  have hempty_of_supp : ∀ ρ : Measure (Fin 1 → Circle),
      ρ ({1} : Set (Fin 1 → Circle)) = 0 → ρ.support ⊆ {1} → ρ = 0 := by
    intro ρ hρ1 hsupp
    rw [← Measure.measure_univ_eq_zero]
    have hcompl : ρ ({1} : Set (Fin 1 → Circle))ᶜ = 0 :=
      measure_mono_null (compl_subset_compl.mpr hsupp) Measure.measure_compl_support
    exact nonpos_iff_eq_zero.mp (by
      calc ρ Set.univ = ρ ({1} ∪ ({1} : Set (Fin 1 → Circle))ᶜ) := by rw [union_compl_self]
        _ ≤ ρ {1} + ρ ({1} : Set (Fin 1 → Circle))ᶜ := measure_union_le _ _
        _ = 0 := by rw [hρ1, hcompl, add_zero])
  have hpre_one : (1 : Fin 1 → Circle) ∈
      polytorusLastConj 1 ⁻¹' ({1} : Set (Fin 1 → Circle)) := by
    rw [mem_preimage, mem_singleton_iff]
    ext i; simp
  refine ⟨{1}, Measure.dirac 1, isCompact_singleton,
    fun μ hμ_ne hμ hsupp ↦ hμ_ne (VectorMeasure.variation_eq_zero.mp
      (hempty_of_supp μ.variation (hsigned_zero μ hμ).1 hsupp)),
    fun μ hμ_ne hμ hsupp ↦ hμ_ne (hempty_of_supp μ (hpos_zero μ hμ) hsupp),
    hsigned_zero, hpos_zero, Measure.dirac_ne_zero, isPosRPMeasure_dirac_one, ?_, ?_⟩
  · refine (Measure.support_subset_of_isClosed isClosed_singleton ?_).trans
      (singleton_subset_iff.mpr hpre_one)
    rw [mem_ae_iff, Measure.dirac_apply' 1 isClosed_singleton.isOpen_compl.measurableSet]
    simp
  · have hmeas : MeasurableSet
        (polytorusLastConj 1 ⁻¹' ({1} : Set (Fin 1 → Circle))) :=
      (measurableSet_singleton 1).preimage (polytorusLastConj 1).continuous.measurable
    rw [Measure.dirac_apply' 1 hmeas, indicator_of_mem hpre_one]
    exact one_ne_zero

end ErrataCounterexample

end Papers.arxiv_2304_03072
