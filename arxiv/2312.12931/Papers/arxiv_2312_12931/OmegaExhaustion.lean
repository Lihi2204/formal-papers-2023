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

public import Mathlib.Analysis.Complex.UnitDisc.Basic
public import Papers.arxiv_2312_12931.OmegaGeometry

/-!
# Diagonals and Four-Type Compact Exhaustion of $\Omega$

Formalization of the embedded Riemann sphere and unit-disk diagonals in $\Omega$, together with
the four-type compact box cover $K_a..K_d$ used in the Schauder-basis convergence proof of
Annika Moucha, *Spectral synthesis of the invariant Laplacian and complexified spherical harmonics*
(`arXiv:2312.12931`): the rotated diagonal $\mathrm{L}_{\widehat{\mathbb{C}}}$ (`ellHatC`),
the half-diagonal $\mathrm{L}_{\mathbb{D}}$ (`ellDisc`), and `omegaBoxA`–`omegaBoxD`.

## Main declarations

- `Papers.arxiv_2312_12931.rotDiagonalSet`, `rotDiagonal`, `ellHatC`,
  `isClosedEmbedding_ellHatC`, `range_ellHatC`
- `Papers.arxiv_2312_12931.diagonalSet`, `diagonal`, `discProdToOmega`, `ellDisc`,
  `isEmbedding_ellDisc`, `range_ellDisc`
- `Papers.arxiv_2312_12931.closedDiskOnePoint`, `outerDiskOnePoint`,
  `omegaBoxA`–`omegaBoxD`, `exists_omegaBox_four_cover`, `exists_finite_omegaBox_cover`

## Source correspondence

- `\label{eq:rotdiagonal}`: `rotDiagonalSet`, `rotDiagonal`, `ellHatC`,
  `isClosedEmbedding_ellHatC`, `range_ellHatC`.
- `\label{eq:diagonal}`: `diagonalSet`, `diagonal`, `discProdToOmega`, `ellDisc`,
  `isEmbedding_ellDisc`, `range_ellDisc`.
- Proof of `\label{thm:SchauderbasisIntro}`: `omegaBoxA`–`omegaBoxD`, `exists_omegaBox_four_cover`,
  `exists_finite_omegaBox_cover`.

## Formalization Notes

None.
-/

public section

open OnePoint Set TopologicalSpace
open scoped ComplexConjugate

namespace Papers.arxiv_2312_12931

noncomputable section

/-! ### 1. Rotated diagonal $\mathrm{L}_{\widehat{\mathbb{C}}}$ and half-diagonal
$\mathrm{L}_{\mathbb{D}}$ -/

/-- Underlying set of $\mathrm{L}_{\widehat{\mathbb{C}}} = \{(z, -\bar{z}) \mid z \in
\widehat{\mathbb{C}}\}$ in $\widehat{\mathbb{C}}^2$. -/
@[expose] def rotDiagonalSet : Set (OnePoint ℂ × OnePoint ℂ) := {p | p.2 = negConjOnePoint p.1}
/-- Every point of the rotated diagonal lies in `omegaSet`. -/
theorem rotDiagonalSet_subset_omegaSet : rotDiagonalSet ⊆ omegaSet := by
  rintro ⟨a, b⟩ hab; rw [rotDiagonalSet, Set.mem_ofPred_eq] at hab; rw [mem_omegaSet_iff, hab]
  intro h; exact OnePoint.antipode_ne_self a (by
    rw [← invOnePoint_negConjOnePoint, h, invOnePoint_invOnePoint])
/-- The rotated diagonal $\mathrm{L}_{\widehat{\mathbb{C}}}$ as a subset of $\Omega$. -/
@[expose] def rotDiagonal : Set OmegaDomain := {p | p.snd = negConjOnePoint p.fst}
/-- Embedding $\ell_{\widehat{\mathbb{C}}} : \widehat{\mathbb{C}} \to \Omega$, $z \mapsto
(z, -\bar{z})$. -/
@[expose] def ellHatC (z : OnePoint ℂ) : OmegaDomain :=
  OmegaDomain.mk (z, negConjOnePoint z) (rotDiagonalSet_subset_omegaSet rfl)
@[simp] theorem val_ellHatC (z : OnePoint ℂ) :
    (ellHatC z : OnePoint ℂ × OnePoint ℂ) = (z, negConjOnePoint z) := rfl
@[simp] theorem fst_ellHatC (z : OnePoint ℂ) : (ellHatC z).fst = z := rfl
@[simp] theorem snd_ellHatC (z : OnePoint ℂ) : (ellHatC z).snd = negConjOnePoint z := rfl
/-- `ellHatC` is continuous on `OnePoint ℂ`. -/
theorem continuous_ellHatC : Continuous ellHatC :=
  continuous_induced_rng.mpr (continuous_id.prodMk continuous_negConjOnePoint)
/-- `ellHatC` is injective on `OnePoint ℂ`. -/
theorem ellHatC_injective : Function.Injective ellHatC := fun _ _ h ↦ congrArg OmegaDomain.fst h
/-- `ellHatC` is a closed topological embedding of `OnePoint ℂ` into `OmegaDomain`. -/
theorem isClosedEmbedding_ellHatC : Topology.IsClosedEmbedding ellHatC :=
  continuous_ellHatC.isClosedEmbedding ellHatC_injective
@[simp] theorem range_ellHatC : Set.range ellHatC = rotDiagonal := by
  ext p; exact ⟨fun ⟨z, hz⟩ ↦ hz ▸ rfl, fun hp ↦ ⟨p.fst, OmegaDomain.ext (Prod.ext rfl hp.symm)⟩⟩
/-- `rotDiagonal` is closed in `OmegaDomain`. -/
theorem isClosed_rotDiagonal : IsClosed rotDiagonal := by
  rw [← range_ellHatC]; exact isClosedEmbedding_ellHatC.isClosed_range
/-- `rotDiagonal` is compact in `OmegaDomain`. -/
theorem isCompact_rotDiagonal : IsCompact rotDiagonal := by
  rw [← range_ellHatC, ← Set.image_univ]; exact isCompact_univ.image continuous_ellHatC
@[simp] theorem omegaSwap_ellHatC (z : OnePoint ℂ) :
    omegaSwap (ellHatC z) = ellHatC (negConjOnePoint z) := by ext1; simp
@[simp] theorem omegaFlip_ellHatC (z : OnePoint ℂ) :
    omegaFlip (ellHatC z) = ellHatC (OnePoint.antipode z) := by
  have hsnd : negConjOnePoint (OnePoint.antipode z) = invOnePoint z := by
    rw [← invOnePoint_invOnePoint (negConjOnePoint (OnePoint.antipode z)),
      invOnePoint_negConjOnePoint, OnePoint.antipode_antipode]
  ext1; simp [hsnd]

/-- Underlying set of $\mathrm{L}_{\mathbb{D}} = \{(z, \bar{z}) \mid z \in \mathbb{D}\}$
in $\widehat{\mathbb{C}}^2$. -/
@[expose] def diagonalSet : Set (OnePoint ℂ × OnePoint ℂ) :=
  {p | ∃ z : Complex.UnitDisc,
    p = (((z : ℂ) : OnePoint ℂ), ((conj (z : ℂ) : ℂ) : OnePoint ℂ))}
/-- The half-diagonal $\mathrm{L}_{\mathbb{D}}$ as a subset of $\Omega$. -/
@[expose] def diagonal : Set OmegaDomain := {p | (p : OnePoint ℂ × OnePoint ℂ) ∈ diagonalSet}
/-- Embed a pair of points `(z, w) ∈ 𝔻 × 𝔻` into `OmegaDomain`. -/
@[expose] def discProdToOmega (z w : Complex.UnitDisc) : OmegaDomain :=
  coeProdOmega (z : ℂ) (w : ℂ)
    (mem_omegaSet_coe_coe_iff.mp (mem_omegaSet_of_norm_lt_one z.norm_lt_one w.norm_lt_one))
@[simp] theorem val_discProdToOmega (z w : Complex.UnitDisc) : (discProdToOmega z w : OnePoint ℂ ×
    OnePoint ℂ) = (((z : ℂ) : OnePoint ℂ), ((w : ℂ) : OnePoint ℂ)) := rfl
@[simp] theorem fst_discProdToOmega (z w : Complex.UnitDisc) :
    (discProdToOmega z w).fst = ((z : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem snd_discProdToOmega (z w : Complex.UnitDisc) :
    (discProdToOmega z w).snd = ((w : ℂ) : OnePoint ℂ) := rfl
/-- `discProdToOmega` is continuous on `Complex.UnitDisc × Complex.UnitDisc`. -/
theorem continuous_discProdToOmega :
    Continuous (fun p : Complex.UnitDisc × Complex.UnitDisc ↦ discProdToOmega p.1 p.2) :=
  continuous_induced_rng.mpr
    ((OnePoint.continuous_coe.comp (Complex.UnitDisc.continuous_coe.comp continuous_fst)).prodMk
      (OnePoint.continuous_coe.comp (Complex.UnitDisc.continuous_coe.comp continuous_snd)))
/-- Canonical embedding $\ell_{\mathbb{D}} : \mathbb{D} \to \Omega$, $z \mapsto (z, \bar{z})$. -/
@[expose] def ellDisc (z : Complex.UnitDisc) : OmegaDomain := discProdToOmega z (star z)
theorem ellDisc_eq_discProdToOmega (z : Complex.UnitDisc) :
    ellDisc z = discProdToOmega z (star z) := rfl
@[simp] theorem val_ellDisc (z : Complex.UnitDisc) : (ellDisc z : OnePoint ℂ × OnePoint ℂ) =
    (((z : ℂ) : OnePoint ℂ), ((conj (z : ℂ) : ℂ) : OnePoint ℂ)) := rfl
@[simp] theorem fst_ellDisc (z : Complex.UnitDisc) :
    (ellDisc z).fst = ((z : ℂ) : OnePoint ℂ) := rfl
@[simp] theorem snd_ellDisc (z : Complex.UnitDisc) :
    (ellDisc z).snd = ((conj (z : ℂ) : ℂ) : OnePoint ℂ) := rfl
/-- `ellDisc` is continuous on `Complex.UnitDisc`. -/
theorem continuous_ellDisc : Continuous ellDisc :=
  continuous_induced_rng.mpr ((OnePoint.continuous_coe.comp Complex.UnitDisc.continuous_coe).prodMk
    (OnePoint.continuous_coe.comp (Complex.continuous_conj.comp Complex.UnitDisc.continuous_coe)))
/-- `ellDisc` is injective on `Complex.UnitDisc`. -/
theorem ellDisc_injective : Function.Injective ellDisc := fun _ _ h ↦
  Complex.UnitDisc.coe_injective (OnePoint.coe_injective (congrArg OmegaDomain.fst h))
/-- `ellDisc` is a topological embedding of `Complex.UnitDisc` into `OmegaDomain`. -/
theorem isEmbedding_ellDisc : Topology.IsEmbedding ellDisc :=
  Topology.IsEmbedding.of_comp continuous_ellDisc OmegaDomain.continuous_fst
    (OnePoint.isOpenEmbedding_coe.isEmbedding.comp Complex.UnitDisc.isEmbedding_coe)
@[simp] theorem range_ellDisc : Set.range ellDisc = diagonal := by
  ext p; exact ⟨fun ⟨z, hz⟩ ↦ ⟨z, hz ▸ rfl⟩, fun ⟨z, hz⟩ ↦ ⟨z, OmegaDomain.ext hz.symm⟩⟩
@[simp] theorem omegaSwap_ellDisc (z : Complex.UnitDisc) :
    omegaSwap (ellDisc z) = ellDisc (star z) := by ext1; simp

/-! ### 2. Canonical four-type compact exhaustion $K_a, K_b, K_c, K_d$ -/

/-- Image of the closed disk `Metric.closedBall 0 R ⊆ ℂ` inside `OnePoint ℂ`. -/
@[expose] def closedDiskOnePoint (R : ℝ) : Set (OnePoint ℂ) :=
  ((↑) : ℂ → OnePoint ℂ) '' Metric.closedBall 0 R
/-- Complement in `OnePoint ℂ` of the open disk `Metric.ball 0 R ⊆ ℂ`. -/
@[expose] def outerDiskOnePoint (R : ℝ) : Set (OnePoint ℂ) :=
  (((↑) : ℂ → OnePoint ℂ) '' Metric.ball 0 R)ᶜ
@[simp] theorem mem_closedDiskOnePoint_iff {R : ℝ} {x : OnePoint ℂ} :
    x ∈ closedDiskOnePoint R ↔ ∃ z : ℂ, ‖z‖ ≤ R ∧ x = (z : OnePoint ℂ) := by
  simp [closedDiskOnePoint, eq_comm]
@[simp] theorem mem_outerDiskOnePoint_iff {R : ℝ} {x : OnePoint ℂ} :
    x ∈ outerDiskOnePoint R ↔ ∀ z : ℂ, x = (z : OnePoint ℂ) → R ≤ ‖z‖ := by
  simp only [outerDiskOnePoint, Set.mem_compl_iff, Set.mem_image, Metric.mem_ball,
    dist_zero_right, not_exists, not_and]
  exact ⟨fun h z hxz ↦ not_lt.mp fun hz ↦ h z hz hxz.symm,
    fun h z hz hzx ↦ (not_le.mpr hz) (h z hzx.symm)⟩
/-- `closedDiskOnePoint R` is closed in `OnePoint ℂ`. -/
theorem isClosed_closedDiskOnePoint (R : ℝ) : IsClosed (closedDiskOnePoint R) :=
  OnePoint.isClosed_image_coe.mpr ⟨Metric.isClosed_closedBall, isCompact_closedBall 0 R⟩
/-- `outerDiskOnePoint R` is closed in `OnePoint ℂ`. -/
theorem isClosed_outerDiskOnePoint (R : ℝ) : IsClosed (outerDiskOnePoint R) :=
  (OnePoint.isOpen_image_coe.mpr Metric.isOpen_ball).isClosed_compl
/-- Every point of `OnePoint ℂ` lies in `closedDiskOnePoint R` or `outerDiskOnePoint R`. -/
theorem closedDiskOnePoint_union_outerDiskOnePoint (R : ℝ) :
    closedDiskOnePoint R ∪ outerDiskOnePoint R = Set.univ := by
  refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases hx : x ∈ outerDiskOnePoint R
  · exact Or.inr hx
  · obtain ⟨z, hz, rfl⟩ := by simpa [outerDiskOnePoint] using hx
    exact Or.inl (mem_closedDiskOnePoint_iff.mpr ⟨z, le_of_lt hz, rfl⟩)

/-- Compact box type (a): `K_a(R) = {(z, w) ∈ Ω | ‖z‖ ≤ R ∧ ‖w‖ ≤ R}`. -/
@[expose] def omegaBoxA (R : ℝ) : Set OmegaDomain :=
  {p | p.fst ∈ closedDiskOnePoint R ∧ p.snd ∈ closedDiskOnePoint R}
/-- Compact box type (b): `K_b(R) = {(z, w) ∈ Ω | |z| ≥ R ∧ |w| ≥ R}` (including `∞`). -/
@[expose] def omegaBoxB (R : ℝ) : Set OmegaDomain :=
  {p | p.fst ∈ outerDiskOnePoint R ∧ p.snd ∈ outerDiskOnePoint R}
/-- Compact box type (c): `K_c(R) = {(z, w) ∈ Ω | ‖z‖ ≤ R ∧ |w| ≥ R}` (including `w = ∞`). -/
@[expose] def omegaBoxC (R : ℝ) : Set OmegaDomain :=
  {p | p.fst ∈ closedDiskOnePoint R ∧ p.snd ∈ outerDiskOnePoint R}
/-- Compact box type (d): `K_d(R) = {(z, w) ∈ Ω | |z| ≥ R ∧ ‖w‖ ≤ R}` (including `z = ∞`). -/
@[expose] def omegaBoxD (R : ℝ) : Set OmegaDomain :=
  {p | p.fst ∈ outerDiskOnePoint R ∧ p.snd ∈ closedDiskOnePoint R}

theorem mem_omegaBoxA_iff {R : ℝ} {p : OmegaDomain} :
    p ∈ omegaBoxA R ↔ ∃ z w : ℂ, ‖z‖ ≤ R ∧ ‖w‖ ≤ R ∧
      (p : OnePoint ℂ × OnePoint ℂ) = ((z : OnePoint ℂ), (w : OnePoint ℂ)) := by
  simp only [omegaBoxA, Set.mem_ofPred_eq, mem_closedDiskOnePoint_iff]
  exact ⟨fun ⟨⟨z, hz, hzf⟩, ⟨w, hw, hws⟩⟩ ↦ ⟨z, w, hz, hw, Prod.ext hzf hws⟩,
    fun ⟨z, w, hz, hw, hp⟩ ↦ ⟨⟨z, hz, congrArg Prod.fst hp⟩, ⟨w, hw, congrArg Prod.snd hp⟩⟩⟩
theorem mem_omegaBoxB_iff {R : ℝ} {p : OmegaDomain} :
    p ∈ omegaBoxB R ↔ (∀ z : ℂ, p.fst = (z : OnePoint ℂ) → R ≤ ‖z‖) ∧
      (∀ w : ℂ, p.snd = (w : OnePoint ℂ) → R ≤ ‖w‖) := by simp [omegaBoxB]
theorem mem_omegaBoxC_iff {R : ℝ} {p : OmegaDomain} :
    p ∈ omegaBoxC R ↔ (∃ z : ℂ, ‖z‖ ≤ R ∧ p.fst = (z : OnePoint ℂ)) ∧
      (∀ w : ℂ, p.snd = (w : OnePoint ℂ) → R ≤ ‖w‖) := by simp [omegaBoxC]
theorem mem_omegaBoxD_iff {R : ℝ} {p : OmegaDomain} :
    p ∈ omegaBoxD R ↔ (∀ z : ℂ, p.fst = (z : OnePoint ℂ) → R ≤ ‖z‖) ∧
      (∃ w : ℂ, ‖w‖ ≤ R ∧ p.snd = (w : OnePoint ℂ)) := by simp [omegaBoxD]

private theorem isClosed_omegaBox_prod {A B : Set (OnePoint ℂ)}
    (hA : IsClosed A) (hB : IsClosed B) :
    IsClosed {p : OmegaDomain | p.fst ∈ A ∧ p.snd ∈ B} :=
  (hA.preimage OmegaDomain.continuous_fst).inter (hB.preimage OmegaDomain.continuous_snd)
/-- `omegaBoxA R` is closed in `OmegaDomain`. -/
theorem isClosed_omegaBoxA (R : ℝ) : IsClosed (omegaBoxA R) :=
  isClosed_omegaBox_prod (isClosed_closedDiskOnePoint R) (isClosed_closedDiskOnePoint R)
/-- `omegaBoxB R` is closed in `OmegaDomain`. -/
theorem isClosed_omegaBoxB (R : ℝ) : IsClosed (omegaBoxB R) :=
  isClosed_omegaBox_prod (isClosed_outerDiskOnePoint R) (isClosed_outerDiskOnePoint R)
/-- `omegaBoxC R` is closed in `OmegaDomain`. -/
theorem isClosed_omegaBoxC (R : ℝ) : IsClosed (omegaBoxC R) :=
  isClosed_omegaBox_prod (isClosed_closedDiskOnePoint R) (isClosed_outerDiskOnePoint R)
/-- `omegaBoxD R` is closed in `OmegaDomain`. -/
theorem isClosed_omegaBoxD (R : ℝ) : IsClosed (omegaBoxD R) :=
  isClosed_omegaBox_prod (isClosed_outerDiskOnePoint R) (isClosed_closedDiskOnePoint R)

/-- For every radius `R`, the four box types cover `OmegaDomain`. -/
theorem omegaBox_union_eq_univ (R : ℝ) :
    omegaBoxA R ∪ omegaBoxB R ∪ omegaBoxC R ∪ omegaBoxD R = Set.univ := by
  refine Set.eq_univ_of_forall fun p ↦ ?_
  rcases (closedDiskOnePoint_union_outerDiskOnePoint R).ge (Set.mem_univ p.fst) with h1 | h1 <;>
    rcases (closedDiskOnePoint_union_outerDiskOnePoint R).ge (Set.mem_univ p.snd) with h2 | h2
  · exact Or.inl (Or.inl (Or.inl ⟨h1, h2⟩))
  · exact Or.inl (Or.inr ⟨h1, h2⟩)
  · exact Or.inr ⟨h1, h2⟩
  · exact Or.inl (Or.inl (Or.inr ⟨h1, h2⟩))

private theorem invOnePoint_mem_closedDiskOnePoint_of_mem_outerDiskOnePoint {R : ℝ} (hR : 1 < R)
    {x : OnePoint ℂ} (hx : x ∈ outerDiskOnePoint R) : invOnePoint x ∈ closedDiskOnePoint R := by
  rw [mem_closedDiskOnePoint_iff]
  induction x using OnePoint.rec with
  | infty => exact ⟨0, by simp; linarith, rfl⟩
  | coe z =>
    have hRz : R ≤ ‖z‖ := mem_outerDiskOnePoint_iff.mp hx z rfl
    have hz0 : z ≠ 0 := fun h ↦ by simp only [h, norm_zero] at hRz; linarith
    refine ⟨z⁻¹, ?_, invOnePoint_coe hz0⟩; rw [norm_inv]
    exact le_trans (inv_anti₀ (by linarith) hRz) (le_trans (inv_le_one_of_one_le₀ hR.le) hR.le)

/-- For `R > 1`, `omegaFlip` maps `omegaBoxB R` into `omegaBoxA R`. -/
theorem mapsTo_omegaFlip_omegaBoxB_omegaBoxA {R : ℝ} (hR : 1 < R) :
    Set.MapsTo omegaFlip (omegaBoxB R) (omegaBoxA R) := fun _ hp ↦
  ⟨invOnePoint_mem_closedDiskOnePoint_of_mem_outerDiskOnePoint hR hp.2,
    invOnePoint_mem_closedDiskOnePoint_of_mem_outerDiskOnePoint hR hp.1⟩
/-- `omegaSwap` maps `omegaBoxC R` into `omegaBoxD R`. -/
theorem mapsTo_omegaSwap_omegaBoxC_omegaBoxD (R : ℝ) :
    Set.MapsTo omegaSwap (omegaBoxC R) (omegaBoxD R) := fun _ hp ↦ ⟨hp.2, hp.1⟩
/-- `omegaSwap` maps `omegaBoxD R` into `omegaBoxC R`. -/
theorem mapsTo_omegaSwap_omegaBoxD_omegaBoxC (R : ℝ) :
    Set.MapsTo omegaSwap (omegaBoxD R) (omegaBoxC R) := fun _ hp ↦ ⟨hp.2, hp.1⟩

/-- Compact subset `K ⊆ OmegaDomain` splits into four compact pieces in `omegaBoxA`..`omegaBoxD`. -/
theorem exists_omegaBox_four_cover {K : Set OmegaDomain} (hK : IsCompact K) (R : ℝ) :
    ∃ Kₐ K_b K_c K_d : Set OmegaDomain,
      IsCompact Kₐ ∧ IsCompact K_b ∧ IsCompact K_c ∧ IsCompact K_d ∧
      Kₐ ⊆ K ∧ K_b ⊆ K ∧ K_c ⊆ K ∧ K_d ⊆ K ∧
      Kₐ ⊆ omegaBoxA R ∧ K_b ⊆ omegaBoxB R ∧ K_c ⊆ omegaBoxC R ∧ K_d ⊆ omegaBoxD R ∧
      K = Kₐ ∪ K_b ∪ K_c ∪ K_d :=
  ⟨K ∩ omegaBoxA R, K ∩ omegaBoxB R, K ∩ omegaBoxC R, K ∩ omegaBoxD R,
    hK.inter_right (isClosed_omegaBoxA R), hK.inter_right (isClosed_omegaBoxB R),
    hK.inter_right (isClosed_omegaBoxC R), hK.inter_right (isClosed_omegaBoxD R),
    Set.inter_subset_left, Set.inter_subset_left, Set.inter_subset_left, Set.inter_subset_left,
    Set.inter_subset_right, Set.inter_subset_right, Set.inter_subset_right, Set.inter_subset_right,
    by rw [← Set.inter_union_distrib_left, ← Set.inter_union_distrib_left,
      ← Set.inter_union_distrib_left, omegaBox_union_eq_univ, Set.inter_univ]⟩

/-- Any compact `K ⊆ OmegaDomain` has a finite cover by compact pieces in `omegaBoxA`..`D`. -/
theorem exists_finite_omegaBox_cover {K : Set OmegaDomain} (hK : IsCompact K) :
    ∃ 𝔉 : Finset (Set OmegaDomain), K ⊆ ⋃ L ∈ 𝔉, L ∧ ∀ L ∈ 𝔉, IsCompact L ∧ L ⊆ K ∧
      ∃ R > (1 : ℝ), L ⊆ omegaBoxA R ∨ L ⊆ omegaBoxB R ∨ L ⊆ omegaBoxC R ∨ L ⊆ omegaBoxD R := by
  classical
  obtain ⟨Kₐ, K_b, K_c, K_d, hKa, hKb, hKc, hKd, hKaK, hKbK, hKcK, hKdK,
    hKaA, hKbB, hKcC, hKdD, hunion⟩ := exists_omegaBox_four_cover hK 2
  refine ⟨{Kₐ, K_b, K_c, K_d}, fun p hp ↦ ?_, fun L hL ↦ ?_⟩
  · rw [hunion] at hp; rcases hp with ((hp | hp) | hp) | hp <;> exact Set.mem_biUnion (by simp) hp
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hL
    rcases hL with rfl | rfl | rfl | rfl
    · exact ⟨hKa, hKaK, ⟨2, one_lt_two, Or.inl hKaA⟩⟩
    · exact ⟨hKb, hKbK, ⟨2, one_lt_two, Or.inr (Or.inl hKbB)⟩⟩
    · exact ⟨hKc, hKcK, ⟨2, one_lt_two, Or.inr (Or.inr (Or.inl hKcC))⟩⟩
    · exact ⟨hKd, hKdK, ⟨2, one_lt_two, Or.inr (Or.inr (Or.inr hKdD))⟩⟩

end

end Papers.arxiv_2312_12931

end
