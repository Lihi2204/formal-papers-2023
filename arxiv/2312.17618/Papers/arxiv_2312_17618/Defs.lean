module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Abdelilah Karara and Khadija Mabrouk,
"Bessel sequences in Hilbert C*-modules", arXiv:2312.17618 (v1),
https://arxiv.org/abs/2312.17618. Original paper copyright (c) 2023 Abdelilah Karara and
Khadija Mabrouk, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is
implied. See README.md. -/

public import PaperLib.Analysis.KasparovAssembly.Adjointable.Compact
public import Papers.arxiv_2312_17618.StandardModule

/-!
# Frames, Bessel Sequences, Weaving, and Compact-Tight Frames in Hilbert `C*`-Modules

This module develops the core definitions and operator-theoretic infrastructure for Karara and
Mabrouk, *Bessel sequences in Hilbert `C*`-modules* (arXiv:2312.17618v1): Bessel sequences, frames,
tight and Parseval frames; bundled adjointable analysis, synthesis, and frame operators over a
unital `C*`-algebra `A`; Arambašić norm-to-order transfer criteria; invertibility of the frame
operator and the canonical dual frame; `μ`-perturbations; indexed partitions and frame weaving;
module orthonormal bases; and compact-tight and finite-rank-tight frames.

On `CStarModule A H`, `⟪y, x⟫_A` is `A`-linear in its second slot (`⟪y, a • x⟫_A = a * ⟪y, x⟫_A`),
matching the paper's left-`A`-linear inner product `⟨x, y⟩_A`. Hence `⟨x, f_k⟩_A ⟨f_k, x⟩_A` is
`⟪f k, x⟫_A * ⟪x, f k⟫_A` and `⟨x, f_k⟩_A f_k` is `⟪f k, x⟫_A • f k`.

## Main declarations

* `Papers.arxiv_2312_17618.IsBesselWithBound`, `Papers.arxiv_2312_17618.IsBesselSequence`,
  `Papers.arxiv_2312_17618.IsFrameWithBounds`, `Papers.arxiv_2312_17618.IsFrame`,
  `Papers.arxiv_2312_17618.IsTightFrameWithBound`, `Papers.arxiv_2312_17618.IsTightFrame`,
  `Papers.arxiv_2312_17618.IsParsevalFrame`.
* `Papers.arxiv_2312_17618.analysisOp`, `Papers.arxiv_2312_17618.synthesisOp`,
  `Papers.arxiv_2312_17618.frameOp`, `Papers.arxiv_2312_17618.inner_tsum_le_of_norm_tsum_le`,
  `Papers.arxiv_2312_17618.isUnit_frameOp`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_of_norm_analysisOp_bounds`,
  `Papers.arxiv_2312_17618.frameInv`, `Papers.arxiv_2312_17618.canonicalDual`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_canonicalDual`,
  `Papers.arxiv_2312_17618.frameOp_canonicalDual`.
* `Papers.arxiv_2312_17618.IsMuPerturbation`, `Papers.arxiv_2312_17618.IsIndexedPartition`,
  `Papers.arxiv_2312_17618.weaving`, `Papers.arxiv_2312_17618.IsWovenWithBounds`,
  `Papers.arxiv_2312_17618.IsWoven`, `Papers.arxiv_2312_17618.AreTwoWoven`,
  `Papers.arxiv_2312_17618.IsModuleOrthonormal`,
  `Papers.arxiv_2312_17618.IsModuleOrthonormalBasis`,
  `Papers.arxiv_2312_17618.IsCompactTightFrameWith`, `Papers.arxiv_2312_17618.IsCompactTightFrame`,
  `Papers.arxiv_2312_17618.IsFiniteRankTightFrameWith`,
  `Papers.arxiv_2312_17618.IsFiniteRankTightFrame`.

## Source correspondence

* Section 1, Definition 1.3 (Equation (1.1), lines 87–92) —
  `Papers.arxiv_2312_17618.IsBesselWithBound`, `Papers.arxiv_2312_17618.IsBesselSequence`,
  `Papers.arxiv_2312_17618.IsFrameWithBounds`, `Papers.arxiv_2312_17618.IsFrame`,
  `Papers.arxiv_2312_17618.IsTightFrameWithBound`, `Papers.arxiv_2312_17618.IsTightFrame`,
  `Papers.arxiv_2312_17618.IsParsevalFrame`.
* Section 1, operators (Equation (1.2), lines 93–106) and Section 3, canonical dual
  (lines 355–377) — `Papers.arxiv_2312_17618.analysisOp`, `Papers.arxiv_2312_17618.synthesisOp`,
  `Papers.arxiv_2312_17618.frameOp`, `Papers.arxiv_2312_17618.isPositive_frameOp`,
  `Papers.arxiv_2312_17618.isSelfAdjoint_frameOp`, `Papers.arxiv_2312_17618.isUnit_frameOp`,
  `Papers.arxiv_2312_17618.frameInv`, `Papers.arxiv_2312_17618.canonicalDual`,
  `Papers.arxiv_2312_17618.isFrameWithBounds_canonicalDual`,
  `Papers.arxiv_2312_17618.frameOp_canonicalDual`.
* Section 1, Definitions 1.4–1.5 (lines 108–118) — `Papers.arxiv_2312_17618.IsMuPerturbation`,
  `Papers.arxiv_2312_17618.IsIndexedPartition`, `Papers.arxiv_2312_17618.weaving`,
  `Papers.arxiv_2312_17618.IsWovenWithBounds`, `Papers.arxiv_2312_17618.IsWoven`,
  `Papers.arxiv_2312_17618.AreTwoWoven`.
* Section 3, Definition 3.2 (Equation (3.2), lines 236, 266–288, 378–380) —
  `Papers.arxiv_2312_17618.IsModuleOrthonormal`,
  `Papers.arxiv_2312_17618.IsModuleOrthonormalBasis`,
  `Papers.arxiv_2312_17618.IsCompactTightFrameWith`, `Papers.arxiv_2312_17618.IsCompactTightFrame`,
  `Papers.arxiv_2312_17618.IsFiniteRankTightFrameWith`,
  `Papers.arxiv_2312_17618.IsFiniteRankTightFrame`.
-/

@[expose] public section

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open Filter Topology CStarModule

namespace Papers.arxiv_2312_17618

section Helpers
variable {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H]

private lemma smul_inner_self_nonneg {c : ℝ} (hc : 0 ≤ c) (x : H) : 0 ≤ c • ⟪x, x⟫_A := by
  have heq : c • ⟪x, x⟫_A = ⟪(√c : ℂ) • x, (√c : ℂ) • x⟫_A := by
    rw [inner_smul_left_complex, inner_smul_right_complex, Complex.star_def, Complex.conj_ofReal,
      smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hc, Complex.coe_smul]
  exact heq ▸ inner_self_nonneg

private lemma smul_inner_self_mono [StarOrderedRing A] {c d : ℝ} (hcd : c ≤ d) (x : H) :
    c • ⟪x, x⟫_A ≤ d • ⟪x, x⟫_A := by
  rw [← sub_nonneg, ← sub_smul]; exact smul_inner_self_nonneg (sub_nonneg.mpr hcd) x

private lemma inner_mul_inner_nonneg [StarOrderedRing A] (x y : H) :
    0 ≤ ⟪x, y⟫_A * ⟪y, x⟫_A := by
  rw [← star_inner]; exact star_mul_self_nonneg ⟪y, x⟫_A

end Helpers

/-! ### Bessel Sequences, Frames, Tight Frames, and Parseval Frames -/

section BesselAndFrames
variable (A : Type*) {ι κ H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H]

/-- A family `f : ι → H` is a Bessel sequence with upper bound `B > 0` if for every `x : H` the
series `∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A` is summable in `A` and bounded above by `B • ⟪x, x⟫_A`. -/
def IsBesselWithBound (f : ι → H) (B : ℝ) : Prop :=
  0 < B ∧ ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
    (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B • ⟪x, x⟫_A

/-- A family `f : ι → H` is a Bessel sequence if it admits some positive Bessel bound `B > 0`. -/
def IsBesselSequence (f : ι → H) : Prop := ∃ B, IsBesselWithBound A f B

/-- A family `f : ι → H` is a frame with positive bounds `(A₀, B₀)` if for every `x : H`,
`∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A` is summable and lies in `[A₀ • ⟪x, x⟫_A, B₀ • ⟪x, x⟫_A]`. -/
def IsFrameWithBounds (f : ι → H) (A₀ B₀ : ℝ) : Prop :=
  0 < A₀ ∧ 0 < B₀ ∧ ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
    A₀ • ⟪x, x⟫_A ≤ (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
    (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B₀ • ⟪x, x⟫_A

/-- A family `f : ι → H` is a frame if it admits positive frame bounds `A₀, B₀ > 0`. -/
def IsFrame (f : ι → H) : Prop := ∃ A₀ B₀, IsFrameWithBounds A f A₀ B₀
/-- A family `f : ι → H` is an `α`-tight frame if `IsFrameWithBounds A f α α`. -/
def IsTightFrameWithBound (f : ι → H) (α : ℝ) : Prop := IsFrameWithBounds A f α α
/-- A family `f : ι → H` is a tight frame if it is `α`-tight for some `α > 0`. -/
def IsTightFrame (f : ι → H) : Prop := ∃ α, IsTightFrameWithBound A f α
/-- A family `f : ι → H` is a Parseval (normalized tight) frame if it is `1`-tight. -/
def IsParsevalFrame (f : ι → H) : Prop := IsTightFrameWithBound A f 1

variable {A}

lemma isBesselWithBound_def (f : ι → H) (B : ℝ) :
    IsBesselWithBound A f B = (0 < B ∧ ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B • ⟪x, x⟫_A) := rfl
@[simp, grind =] lemma isBesselWithBound_iff {f : ι → H} {B : ℝ} :
    IsBesselWithBound A f B ↔ 0 < B ∧ ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B • ⟪x, x⟫_A := Iff.rfl
lemma isBesselSequence_def (f : ι → H) :
    IsBesselSequence A f = ∃ B, IsBesselWithBound A f B := rfl
@[simp, grind =] lemma isBesselSequence_iff {f : ι → H} :
    IsBesselSequence A f ↔ ∃ B, IsBesselWithBound A f B := Iff.rfl
lemma isFrameWithBounds_def (f : ι → H) (A₀ B₀ : ℝ) :
    IsFrameWithBounds A f A₀ B₀ = (0 < A₀ ∧ 0 < B₀ ∧ ∀ x : H,
      Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      A₀ • ⟪x, x⟫_A ≤ (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B₀ • ⟪x, x⟫_A) := rfl
@[simp, grind =] lemma isFrameWithBounds_iff {f : ι → H} {A₀ B₀ : ℝ} :
    IsFrameWithBounds A f A₀ B₀ ↔ 0 < A₀ ∧ 0 < B₀ ∧ ∀ x : H,
      Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      A₀ • ⟪x, x⟫_A ≤ (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B₀ • ⟪x, x⟫_A := Iff.rfl
lemma isFrame_def (f : ι → H) : IsFrame A f = ∃ A₀ B₀, IsFrameWithBounds A f A₀ B₀ := rfl
@[simp, grind =] lemma isFrame_iff {f : ι → H} :
    IsFrame A f ↔ ∃ A₀ B₀, IsFrameWithBounds A f A₀ B₀ := Iff.rfl
lemma isTightFrameWithBound_def (f : ι → H) (α : ℝ) :
    IsTightFrameWithBound A f α = IsFrameWithBounds A f α α := rfl
@[simp, grind =] lemma isTightFrameWithBound_iff {f : ι → H} {α : ℝ} :
    IsTightFrameWithBound A f α ↔ 0 < α ∧ ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) = α • ⟪x, x⟫_A := by
  rw [isTightFrameWithBound_def, isFrameWithBounds_iff]
  exact ⟨fun ⟨hα, _, h⟩ ↦ ⟨hα, fun x ↦ ⟨(h x).1, le_antisymm (h x).2.2 (h x).2.1⟩⟩,
    fun ⟨hα, h⟩ ↦ ⟨hα, hα, fun x ↦ ⟨(h x).1, (h x).2.ge, (h x).2.le⟩⟩⟩
lemma isTightFrame_def (f : ι → H) :
    IsTightFrame A f = ∃ α, IsTightFrameWithBound A f α := rfl
@[simp, grind =] lemma isTightFrame_iff {f : ι → H} :
    IsTightFrame A f ↔ ∃ α, IsTightFrameWithBound A f α := Iff.rfl
lemma isParsevalFrame_def (f : ι → H) : IsParsevalFrame A f = IsTightFrameWithBound A f 1 := rfl
@[simp, grind =] lemma isParsevalFrame_iff {f : ι → H} :
    IsParsevalFrame A f ↔ ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) = ⟪x, x⟫_A := by
  rw [isParsevalFrame_def, isTightFrameWithBound_iff, and_iff_right one_pos]; simp only [one_smul]

lemma IsBesselWithBound.pos {f : ι → H} {B : ℝ} (h : IsBesselWithBound A f B) : 0 < B := h.1
lemma IsBesselWithBound.summable {f : ι → H} {B : ℝ} (h : IsBesselWithBound A f B) (x : H) :
    Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) := (h.2 x).1
lemma IsBesselWithBound.tsum_le {f : ι → H} {B : ℝ} (h : IsBesselWithBound A f B) (x : H) :
    (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B • ⟪x, x⟫_A := (h.2 x).2
lemma IsBesselWithBound.isBesselSequence {f : ι → H} {B : ℝ} (h : IsBesselWithBound A f B) :
    IsBesselSequence A f := ⟨B, h⟩

/-- Monotonicity of Bessel bounds: any `B' ≥ B` is also a Bessel bound. -/
theorem IsBesselWithBound.mono [StarOrderedRing A] {f : ι → H} {B B' : ℝ}
    (h : IsBesselWithBound A f B) (hBB' : B ≤ B') : IsBesselWithBound A f B' :=
  ⟨h.pos.trans_le hBB', fun x ↦ ⟨h.summable x, (h.tsum_le x).trans (smul_inner_self_mono hBB' x)⟩⟩

lemma IsBesselSequence.summable {f : ι → H} (h : IsBesselSequence A f) (x : H) :
    Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) := let ⟨_, hB⟩ := h; hB.summable x

lemma IsFrameWithBounds.lower_pos {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) : 0 < A₀ := h.1
lemma IsFrameWithBounds.upper_pos {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) : 0 < B₀ := h.2.1
lemma IsFrameWithBounds.summable {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) (x : H) :
    Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) := (h.2.2 x).1
lemma IsFrameWithBounds.le_tsum {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) (x : H) :
    A₀ • ⟪x, x⟫_A ≤ ∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A := (h.2.2 x).2.1
lemma IsFrameWithBounds.tsum_le {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) (x : H) :
    (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ B₀ • ⟪x, x⟫_A := (h.2.2 x).2.2
lemma IsFrameWithBounds.isBesselWithBound {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) : IsBesselWithBound A f B₀ :=
  ⟨h.upper_pos, fun x ↦ ⟨h.summable x, h.tsum_le x⟩⟩
lemma IsFrameWithBounds.isBesselSequence {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) : IsBesselSequence A f :=
  h.isBesselWithBound.isBesselSequence
lemma IsFrameWithBounds.isFrame {f : ι → H} {A₀ B₀ : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) : IsFrame A f := ⟨A₀, B₀, h⟩

/-- Monotonicity of lower and upper frame bounds. -/
theorem IsFrameWithBounds.mono [StarOrderedRing A] {f : ι → H} {A₀ B₀ A₀' B₀' : ℝ}
    (h : IsFrameWithBounds A f A₀ B₀) (hA₀' : 0 < A₀') (hA : A₀' ≤ A₀) (hB : B₀ ≤ B₀') :
    IsFrameWithBounds A f A₀' B₀' :=
  ⟨hA₀', h.upper_pos.trans_le hB, fun x ↦ ⟨h.summable x,
    (smul_inner_self_mono hA x).trans (h.le_tsum x),
    (h.tsum_le x).trans (smul_inner_self_mono hB x)⟩⟩

/-- On any nontrivial Hilbert `C*`-module `H`, frame bounds satisfy `A₀ ≤ B₀`. -/
theorem IsFrameWithBounds.le_of_nontrivial [StarOrderedRing A] [Nontrivial H]
    {f : ι → H} {A₀ B₀ : ℝ} (h : IsFrameWithBounds A f A₀ B₀) : A₀ ≤ B₀ := by
  by_contra! hlt
  obtain ⟨x, hx⟩ := exists_ne (0 : H)
  have hle : (A₀ - B₀) • ⟪x, x⟫_A ≤ 0 := by
    rw [sub_smul, sub_nonpos]; exact (h.le_tsum x).trans (h.tsum_le x)
  have hpos : 0 < A₀ - B₀ := sub_pos.mpr hlt
  have hzero : (A₀ - B₀) • ⟪x, x⟫_A = 0 := le_antisymm hle (smul_inner_self_nonneg hpos.le x)
  let r : ℂ := √(A₀ - B₀)
  have hr_ne : r ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr hpos)
  have hrx : ⟪r • x, r • x⟫_A = 0 := by
    rw [inner_smul_left_complex, inner_smul_right_complex, Complex.star_def, Complex.conj_ofReal,
      smul_smul, ← Complex.ofReal_mul, Real.mul_self_sqrt hpos.le, Complex.coe_smul]
    exact hzero
  exact hx (by simpa [hr_ne] using congrArg (r⁻¹ • ·) (inner_self.mp hrx))

lemma IsFrame.isBesselSequence {f : ι → H} (h : IsFrame A f) : IsBesselSequence A f :=
  let ⟨_, _, hAB⟩ := h; hAB.isBesselSequence

lemma IsTightFrameWithBound.pos {f : ι → H} {α : ℝ}
    (h : IsTightFrameWithBound A f α) : 0 < α := h.lower_pos
lemma IsTightFrameWithBound.isFrame {f : ι → H} {α : ℝ}
    (h : IsTightFrameWithBound A f α) : IsFrame A f := IsFrameWithBounds.isFrame h
lemma IsTightFrameWithBound.isBesselSequence {f : ι → H} {α : ℝ}
    (h : IsTightFrameWithBound A f α) : IsBesselSequence A f := h.isFrame.isBesselSequence

/-- Exact Parseval-type identity `(∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) = α • ⟪x, x⟫_A` for an `α`-tight
frame. -/
theorem IsTightFrameWithBound.tsum_eq {f : ι → H} {α : ℝ}
    (h : IsTightFrameWithBound A f α) (x : H) :
    (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) = α • ⟪x, x⟫_A := ((isTightFrameWithBound_iff.mp h).2 x).2

lemma IsTightFrame.isFrame {f : ι → H} (h : IsTightFrame A f) : IsFrame A f :=
  let ⟨_, hα⟩ := h; hα.isFrame
lemma IsParsevalFrame.isFrame {f : ι → H} (h : IsParsevalFrame A f) : IsFrame A f :=
  IsTightFrameWithBound.isFrame h
lemma IsParsevalFrame.isBesselSequence {f : ι → H}
    (h : IsParsevalFrame A f) : IsBesselSequence A f := h.isFrame.isBesselSequence

/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `IsBesselWithBound`. -/
@[grind =] theorem isBesselWithBound_comp_equiv_iff {f : ι → H} {B : ℝ} (e : κ ≃ ι) :
    IsBesselWithBound A (f ∘ e) B ↔ IsBesselWithBound A f B := by
  simp only [isBesselWithBound_iff, Function.comp_apply]
  refine and_congr_right' <| forall_congr' fun x ↦ ?_
  let g : ι → A := fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A
  exact and_congr (e.summable_iff (f := g))
    (by rw [show (∑' k, g (e k)) = ∑' k, g k from e.tsum_eq g])
/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `IsBesselSequence`. -/
@[grind =] theorem isBesselSequence_comp_equiv_iff {f : ι → H} (e : κ ≃ ι) :
    IsBesselSequence A (f ∘ e) ↔ IsBesselSequence A f :=
  exists_congr fun _ ↦ isBesselWithBound_comp_equiv_iff e
/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `IsFrameWithBounds`. -/
@[grind =] theorem isFrameWithBounds_comp_equiv_iff {f : ι → H} {A₀ B₀ : ℝ} (e : κ ≃ ι) :
    IsFrameWithBounds A (f ∘ e) A₀ B₀ ↔ IsFrameWithBounds A f A₀ B₀ := by
  simp only [isFrameWithBounds_iff, Function.comp_apply]
  refine and_congr_right' <| and_congr_right' <| forall_congr' fun x ↦ ?_
  let g : ι → A := fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A
  exact and_congr (e.summable_iff (f := g))
    (by rw [show (∑' k, g (e k)) = ∑' k, g k from e.tsum_eq g])
/-- Reindexing along an equivalence `e : κ ≃ ι` preserves `IsFrame`. -/
@[grind =] theorem isFrame_comp_equiv_iff {f : ι → H} (e : κ ≃ ι) :
    IsFrame A (f ∘ e) ↔ IsFrame A f :=
  exists_congr fun _ ↦ exists_congr fun _ ↦ isFrameWithBounds_comp_equiv_iff e

end BesselAndFrames

/-! ### Analysis, Synthesis, and Frame Operators, Arambašić Criteria, and Canonical Duals -/

section OperatorsAndDual
variable {A H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

open WithCStarModule in
private lemma norm_sum_op_smul_le_of_isBesselWithBound {f : ι → H} {B : ℝ}
    (hB : IsBesselWithBound A f B) (t : Finset ι) (u : ι → A) :
    ‖∑ k ∈ t, u k • f k‖ ≤ √B * √‖∑ k ∈ t, u k * star (u k)‖ := by
  let v : H := ∑ k ∈ t, u k • f k
  let U₁ : C⋆ᵐᵒᵈ(A, t → A) := (WithCStarModule.equiv A (t → A)).symm (fun k ↦ ⟪f k.1, v⟫_A)
  let U₂ : C⋆ᵐᵒᵈ(A, t → A) := (WithCStarModule.equiv A (t → A)).symm (fun k ↦ u k.1)
  have hinner : ⟪v, v⟫_A = ⟪U₁, U₂⟫_A := by
    calc ⟪v, v⟫_A = ∑ k ∈ t, u k * star ⟪f k, v⟫_A := by simp [v]
      _ = ∑ k : t, u k.1 * star ⟪f k.1, v⟫_A :=
          (Finset.sum_coe_sort t (fun k ↦ u k * star ⟪f k, v⟫_A)).symm
      _ = ⟪U₁, U₂⟫_A := rfl
  have hU₁_le : ‖U₁‖ ≤ √B * ‖v‖ := by
    rw [WithCStarModule.pi_norm]
    have hsum_coe : (∑ k : t, ⟪f k.1, v⟫_A * star ⟪f k.1, v⟫_A) =
        ∑ k ∈ t, ⟪f k, v⟫_A * ⟪v, f k⟫_A := by
      simpa only [star_inner] using Finset.sum_coe_sort t (fun k ↦ ⟪f k, v⟫_A * star ⟪f k, v⟫_A)
    change √‖∑ k : t, ⟪f k.1, v⟫_A * star ⟪f k.1, v⟫_A‖ ≤ √B * ‖v‖
    rw [hsum_coe]
    have hle : ∑ k ∈ t, ⟪f k, v⟫_A * ⟪v, f k⟫_A ≤ B • ⟪v, v⟫_A :=
      (sum_le_hasSum t (fun k _ ↦ inner_mul_inner_nonneg (f k) v)
        (hB.summable v).hasSum).trans (hB.tsum_le v)
    have hnorm : ‖∑ k ∈ t, ⟪f k, v⟫_A * ⟪v, f k⟫_A‖ ≤ B * ‖v‖ ^ 2 :=
      (CStarAlgebra.norm_le_norm_of_le_of_nonneg hle
        (Finset.sum_nonneg fun k _ ↦ inner_mul_inner_nonneg (f k) v)).trans_eq
        (by rw [norm_smul, Real.norm_of_nonneg hB.pos.le, CStarModule.norm_sq_eq A])
    exact (Real.sqrt_le_sqrt hnorm).trans_eq
      (by rw [Real.sqrt_mul hB.pos.le, Real.sqrt_sq (norm_nonneg v)])
  have hU₂ : ‖U₂‖ = √‖∑ k ∈ t, u k * star (u k)‖ := by
    rw [WithCStarModule.pi_norm]; congr 2; exact Finset.sum_coe_sort t (fun k ↦ u k * star (u k))
  have hsq : ‖v‖ ^ 2 ≤ (√B * √‖∑ k ∈ t, u k * star (u k)‖) * ‖v‖ := by
    calc ‖v‖ ^ 2 = ‖⟪U₁, U₂⟫_A‖ := by rw [CStarModule.norm_sq_eq A, hinner]
      _ ≤ ‖U₁‖ * ‖U₂‖ := CStarModule.norm_inner_le C⋆ᵐᵒᵈ(A, t → A)
      _ ≤ (√B * ‖v‖) * √‖∑ k ∈ t, u k * star (u k)‖ := by
          rw [← hU₂]; exact mul_le_mul_of_nonneg_right hU₁_le (norm_nonneg U₂)
      _ = (√B * √‖∑ k ∈ t, u k * star (u k)‖) * ‖v‖ := by ring
  by_cases hv : ‖v‖ = 0
  · change ‖v‖ ≤ _; rw [hv]; positivity
  · have hv_pos : 0 < ‖v‖ := lt_of_le_of_ne (norm_nonneg v) (Ne.symm hv)
    change ‖v‖ ≤ _; nlinarith

variable [CompleteSpace H]

/-- Unconditional convergence in `H` of the synthesis series `∑' k, ξ k • f k` for any Bessel
sequence `f` and `ξ : StandardModule A ι`. -/
theorem summable_synthesis {f : ι → H} (hf : IsBesselSequence A f)
    (ξ : StandardModule A ι) : Summable (fun k ↦ ξ k • f k) := by
  obtain ⟨B, hB⟩ := hf
  refine summable_iff_vanishing_norm.mpr fun ε hε ↦ ?_
  have hB1 : 0 < √B + 1 := by positivity
  obtain ⟨s, hs⟩ := summable_iff_vanishing_norm.mp ξ.summable_mul_star ((ε / (√B + 1)) ^ 2)
    (sq_pos_of_pos (div_pos hε hB1))
  refine ⟨s, fun t ht ↦ ?_⟩
  have h1 : √‖∑ k ∈ t, ξ k * star (ξ k)‖ ≤ ε / (√B + 1) := by
    rw [← Real.sqrt_sq (div_nonneg hε.le hB1.le)]; exact Real.sqrt_le_sqrt (hs t ht).le
  calc ‖∑ k ∈ t, ξ k • f k‖
      ≤ √B * √‖∑ k ∈ t, ξ k * star (ξ k)‖ := norm_sum_op_smul_le_of_isBesselWithBound hB t ξ
    _ ≤ √B * (ε / (√B + 1)) := mul_le_mul_of_nonneg_left h1 (Real.sqrt_nonneg B)
    _ < (√B + 1) * (ε / (√B + 1)) := mul_lt_mul_of_pos_right (lt_add_one √B) (div_pos hε hB1)
    _ = ε := mul_div_cancel₀ ε hB1.ne'

/-- Adjointness relation between coordinate analysis `x ↦ (⟪f k, x⟫_A)_k` and synthesis
`ξ ↦ ∑' k, ξ k • f k` for a Bessel sequence `f`. -/
theorem isAdjointPair_analysis {f : ι → H} (hf : IsBesselSequence A f) :
    IsAdjointPair A
      (fun x : H ↦ (⟨fun k ↦ ⟪f k, x⟫_A, by simpa only [star_inner] using hf.summable x⟩ :
        StandardModule A ι))
      (fun ξ : StandardModule A ι ↦ ∑' k, ξ k • f k) := by
  rw [isAdjointPair_iff]; intro x ξ; rw [StandardModule.inner_def]
  have hmap := (summable_synthesis hf ξ).hasSum.map (innerSL (A := A) x)
    (innerSL (A := A) x).continuous
  have hterm : (⇑(innerSL (A := A) x) ∘ fun k ↦ ξ k • f k) =
      fun k ↦ ξ k * star ⟪f k, x⟫_A := by funext k; simp [innerSL_apply]
  rw [hterm] at hmap
  simpa only [innerSL_apply, StandardModule.mk_apply] using hmap.tsum_eq

variable (A) in
/-- Bundled adjointable analysis operator `T_F^* : H → StandardModule A ι` of a Bessel sequence
`f : ι → H`, mapping `x : H` to `k ↦ ⟪f k, x⟫_A`. -/
noncomputable def analysisOp (f : ι → H) (hf : IsBesselSequence A f) :
    AdjointableMap A H (StandardModule A ι) :=
  AdjointableMap.ofIsAdjointPair
    (fun x : H ↦ ⟨fun k ↦ ⟪f k, x⟫_A, by simpa only [star_inner] using hf.summable x⟩)
    (fun ξ : StandardModule A ι ↦ ∑' k, ξ k • f k) (isAdjointPair_analysis hf)

lemma analysisOp_def (f : ι → H) (hf : IsBesselSequence A f) :
    analysisOp A f hf = AdjointableMap.ofIsAdjointPair
      (fun x : H ↦ ⟨fun k ↦ ⟪f k, x⟫_A, by simpa only [star_inner] using hf.summable x⟩)
      (fun ξ : StandardModule A ι ↦ ∑' k, ξ k • f k) (isAdjointPair_analysis hf) := rfl
@[simp, grind =] lemma analysisOp_apply_coe {f : ι → H} (hf : IsBesselSequence A f) (x : H)
    (k : ι) : analysisOp A f hf x k = ⟪f k, x⟫_A := by
  rw [analysisOp_def, AdjointableMap.ofIsAdjointPair_apply, StandardModule.mk_apply]

variable (A) in
/-- Bundled adjointable synthesis operator `T_F : StandardModule A ι → H` of a Bessel sequence
`f : ι → H`, defined as `(analysisOp A f hf).symm` and acting by `ξ ↦ ∑' k, ξ k • f k`. -/
noncomputable def synthesisOp (f : ι → H) (hf : IsBesselSequence A f) :
    AdjointableMap A (StandardModule A ι) H := (analysisOp A f hf).symm

lemma synthesisOp_def (f : ι → H) (hf : IsBesselSequence A f) :
    synthesisOp A f hf = (analysisOp A f hf).symm := rfl
@[simp, grind =] lemma symm_analysisOp {f : ι → H} (hf : IsBesselSequence A f) :
    (analysisOp A f hf).symm = synthesisOp A f hf := rfl
@[simp, grind =] lemma symm_synthesisOp {f : ι → H} (hf : IsBesselSequence A f) :
    (synthesisOp A f hf).symm = analysisOp A f hf := AdjointableMap.symm_symm _

/-- Pointwise series formula `synthesisOp A f hf ξ = ∑' k, ξ k • f k`. -/
theorem synthesisOp_apply {f : ι → H} (hf : IsBesselSequence A f)
    (ξ : StandardModule A ι) : synthesisOp A f hf ξ = ∑' k, ξ k • f k := by
  rw [synthesisOp_def, analysisOp_def, AdjointableMap.symm_apply,
    AdjointableMap.adjoint_ofIsAdjointPair_apply]
/-- Unconditional convergence `HasSum (fun k ↦ ξ k • f k) (synthesisOp A f hf ξ)`. -/
theorem hasSum_synthesisOp {f : ι → H} (hf : IsBesselSequence A f)
    (ξ : StandardModule A ι) : HasSum (fun k ↦ ξ k • f k) (synthesisOp A f hf ξ) := by
  rw [synthesisOp_apply]; exact (summable_synthesis hf ξ).hasSum

variable (A) in
/-- Bundled adjointable frame operator `S_F := T_F ∘ T_F^* : AdjointableEnd A H` of a Bessel
sequence `f : ι → H`, acting by `x ↦ ∑' k, ⟪f k, x⟫_A • f k`. -/
noncomputable def frameOp (f : ι → H) (hf : IsBesselSequence A f) : AdjointableEnd A H :=
  (synthesisOp A f hf).comp (analysisOp A f hf)

lemma frameOp_def (f : ι → H) (hf : IsBesselSequence A f) :
    frameOp A f hf = (synthesisOp A f hf).comp (analysisOp A f hf) := rfl
/-- Unconditional convergence `HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (frameOp A f hf x)`. -/
theorem hasSum_frameOp {f : ι → H} (hf : IsBesselSequence A f) (x : H) :
    HasSum (fun k ↦ ⟪f k, x⟫_A • f k) (frameOp A f hf x) := by
  simpa only [frameOp_def, AdjointableMap.comp_apply, analysisOp_apply_coe] using
    hasSum_synthesisOp hf (analysisOp A f hf x)
/-- Pointwise series expansion `frameOp A f hf x = ∑' k, ⟪f k, x⟫_A • f k`. -/
theorem frameOp_apply {f : ι → H} (hf : IsBesselSequence A f) (x : H) :
    frameOp A f hf x = ∑' k, ⟪f k, x⟫_A • f k := (hasSum_frameOp hf x).tsum_eq.symm
@[simp, grind =] lemma inner_frameOp_self {f : ι → H} (hf : IsBesselSequence A f) (x : H) :
    ⟪x, frameOp A f hf x⟫_A = ∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A := by
  rw [frameOp_def, AdjointableMap.comp_apply, synthesisOp_def, AdjointableMap.symm_apply,
    ← (analysisOp A f hf).inner_map_left]
  simp [StandardModule.inner_def]
/-- Norm-squared identity `‖analysisOp A f hf x‖ ^ 2 = ‖⟪x, frameOp A f hf x⟫_A‖`. -/
theorem norm_analysisOp_sq_eq {f : ι → H} (hf : IsBesselSequence A f) (x : H) :
    ‖analysisOp A f hf x‖ ^ 2 = ‖⟪x, frameOp A f hf x⟫_A‖ := by
  rw [CStarModule.norm_sq_eq A, (analysisOp A f hf).inner_map_left, frameOp_def,
    AdjointableMap.comp_apply, synthesisOp_def, AdjointableMap.symm_apply]
/-- The frame operator `frameOp A f hf` of any Bessel sequence is self-adjoint. -/
theorem isSelfAdjoint_frameOp {f : ι → H} (hf : IsBesselSequence A f) :
    IsSelfAdjoint (frameOp A f hf) := AdjointableMap.ext fun _ ↦ rfl
/-- The frame operator `frameOp A f hf` of any Bessel sequence is inner-product positive. -/
theorem isPositive_frameOp {f : ι → H} (hf : IsBesselSequence A f) :
    IsPositive (frameOp A f hf) := by
  rw [isPositive_iff]
  refine ⟨isSelfAdjoint_frameOp hf, fun x ↦ ?_⟩
  rw [inner_frameOp_self]; exact tsum_nonneg fun k ↦ inner_mul_inner_nonneg (f k) x
/-- Spectral nonnegativity `0 ≤ frameOp A f hf`. -/
theorem frameOp_nonneg {f : ι → H} (hf : IsBesselSequence A f) : 0 ≤ frameOp A f hf :=
  isPositive_iff_nonneg.mp (isPositive_frameOp hf)

/-- Pointwise norm upper bound `‖analysisOp A f hB.isBesselSequence x‖ ≤ √B * ‖x‖`. -/
theorem norm_analysisOp_apply_le {f : ι → H} {B : ℝ}
    (hB : IsBesselWithBound A f B) (x : H) :
    ‖analysisOp A f hB.isBesselSequence x‖ ≤ √B * ‖x‖ := by
  have hsq : ‖analysisOp A f hB.isBesselSequence x‖ ^ 2 ≤ (√B * ‖x‖) ^ 2 := by
    calc ‖analysisOp A f hB.isBesselSequence x‖ ^ 2
        = ‖∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A‖ := by rw [norm_analysisOp_sq_eq, inner_frameOp_self]
      _ ≤ ‖B • ⟪x, x⟫_A‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg (hB.tsum_le x)
            (tsum_nonneg fun k ↦ inner_mul_inner_nonneg (f k) x)
      _ = (√B * ‖x‖) ^ 2 := by
          rw [norm_smul, Real.norm_of_nonneg hB.pos.le, ← CStarModule.norm_sq_eq A, mul_pow,
            Real.sq_sqrt hB.pos.le]
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq

/-- Operator norm bound `‖analysisOp A f hB.isBesselSequence‖ ≤ √B`. -/
theorem norm_analysisOp_le {f : ι → H} {B : ℝ} (hB : IsBesselWithBound A f B) :
    ‖analysisOp A f hB.isBesselSequence‖ ≤ √B :=
  AdjointableMap.opNorm_le_bound _ (Real.sqrt_nonneg B) (norm_analysisOp_apply_le hB)
/-- Operator norm bound `‖synthesisOp A f hB.isBesselSequence‖ ≤ √B`. -/
theorem norm_synthesisOp_le {f : ι → H} {B : ℝ} (hB : IsBesselWithBound A f B) :
    ‖synthesisOp A f hB.isBesselSequence‖ ≤ √B := by
  rw [synthesisOp_def, AdjointableMap.norm_symm]; exact norm_analysisOp_le hB
/-- Operator norm bound `‖frameOp A f hB.isBesselSequence‖ ≤ B`. -/
theorem norm_frameOp_le {f : ι → H} {B : ℝ} (hB : IsBesselWithBound A f B) :
    ‖frameOp A f hB.isBesselSequence‖ ≤ B :=
  (AdjointableMap.norm_comp_le _ _).trans <|
    (mul_le_mul (norm_synthesisOp_le hB) (norm_analysisOp_le hB)
      (norm_nonneg _) (Real.sqrt_nonneg B)).trans_eq (Real.mul_self_sqrt hB.pos.le)

/-- Pointwise norm lower bound `√A₀ * ‖x‖ ≤ ‖analysisOp A f hAB.isBesselSequence x‖`. -/
theorem le_norm_analysisOp_apply {f : ι → H} {A₀ B₀ : ℝ}
    (hAB : IsFrameWithBounds A f A₀ B₀) (x : H) :
    √A₀ * ‖x‖ ≤ ‖analysisOp A f hAB.isBesselSequence x‖ := by
  have hsq : (√A₀ * ‖x‖) ^ 2 ≤ ‖analysisOp A f hAB.isBesselSequence x‖ ^ 2 := by
    calc (√A₀ * ‖x‖) ^ 2 = ‖A₀ • ⟪x, x⟫_A‖ := by
          rw [mul_pow, Real.sq_sqrt hAB.lower_pos.le, norm_smul,
            Real.norm_of_nonneg hAB.lower_pos.le, CStarModule.norm_sq_eq A]
      _ ≤ ‖∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A‖ :=
          CStarAlgebra.norm_le_norm_of_le_of_nonneg (hAB.le_tsum x)
            (smul_inner_self_nonneg hAB.lower_pos.le x)
      _ = ‖analysisOp A f hAB.isBesselSequence x‖ ^ 2 := by
          rw [norm_analysisOp_sq_eq, inner_frameOp_self]
  exact (pow_le_pow_iff_left₀ (by positivity) (norm_nonneg _) two_ne_zero).mp hsq

/-- Spectral lower bound `algebraMap ℝ _ A₀ ≤ frameOp A f hAB.isBesselSequence`. -/
theorem algebraMap_le_frameOp {f : ι → H} {A₀ B₀ : ℝ}
    (hAB : IsFrameWithBounds A f A₀ B₀) :
    algebraMap ℝ (AdjointableEnd A H) A₀ ≤ frameOp A f hAB.isBesselSequence := by
  rw [← forall_smul_inner_le_iff (isSelfAdjoint_frameOp _) A₀]
  intro x; rw [inner_frameOp_self]; exact hAB.le_tsum x
/-- Spectral upper bound `frameOp A f hAB.isBesselSequence ≤ algebraMap ℝ _ B₀`. -/
theorem frameOp_le_algebraMap {f : ι → H} {A₀ B₀ : ℝ}
    (hAB : IsFrameWithBounds A f A₀ B₀) :
    frameOp A f hAB.isBesselSequence ≤ algebraMap ℝ (AdjointableEnd A H) B₀ := by
  rw [← forall_inner_le_smul_iff (isSelfAdjoint_frameOp _) B₀]
  intro x; rw [inner_frameOp_self]; exact hAB.tsum_le x

/-- Arambašić norm-to-order upper bound: if `0 ≤ C` and for every `x : H` the series
`∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A` is summable with norm at most `C * ‖x‖ ^ 2`, then
`(∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ C • ⟪x, x⟫_A` for every `x : H`. -/
theorem inner_tsum_le_of_norm_tsum_le {f : ι → H} {C : ℝ} (hC : 0 ≤ C)
    (h : ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      ‖∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A‖ ≤ C * ‖x‖ ^ 2)
    (x : H) : (∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A) ≤ C • ⟪x, x⟫_A := by
  refine le_of_tendsto' (h x).1.hasSum fun s ↦ ?_
  let Ts : H → StandardModule A ι := fun y ↦ ∑ k ∈ s, StandardModule.single k ⟪f k, y⟫_A
  let Ss : StandardModule A ι → H := fun ξ ↦ ∑ k ∈ s, ξ k • f k
  have hadj : IsAdjointPair A Ts Ss := by rw [isAdjointPair_iff]; intro y ξ; simp [Ts, Ss]
  let Ls : AdjointableMap A H (StandardModule A ι) := AdjointableMap.ofIsAdjointPair Ts Ss hadj
  have hLs_inner : ∀ y : H, ⟪Ls y, Ls y⟫_A = ∑ k ∈ s, ⟪f k, y⟫_A * ⟪y, f k⟫_A := fun y ↦ by
    have hval : ∀ k ∈ s, Ls y k = ⟪f k, y⟫_A := fun k hk ↦ by
      rw [AdjointableMap.ofIsAdjointPair_apply]
      have hcoe : Ts y k = ∑ j ∈ s, StandardModule.single j ⟪f j, y⟫_A k := by
        simpa only [StandardModule.coeAddHom_apply, Finset.sum_apply] using
          congrFun (map_sum StandardModule.coeAddHom
            (fun j ↦ StandardModule.single j ⟪f j, y⟫_A) s) k
      rw [hcoe, Finset.sum_eq_single k]
      · exact StandardModule.single_apply_self k _
      · exact fun j _ hjk ↦ StandardModule.single_apply_of_ne _ hjk.symm
      · exact fun hk' ↦ absurd hk hk'
    calc ⟪Ls y, Ls y⟫_A = ⟪y, Ls.adjoint (Ls y)⟫_A := Ls.inner_map_left y (Ls y)
      _ = ∑ k ∈ s, Ls y k * ⟪y, f k⟫_A := by
          rw [AdjointableMap.adjoint_ofIsAdjointPair_apply]; simp [Ss]
      _ = ∑ k ∈ s, ⟪f k, y⟫_A * ⟪y, f k⟫_A := Finset.sum_congr rfl fun k hk ↦ by rw [hval k hk]
  have hLs_norm : ‖Ls‖ ≤ √C := by
    refine AdjointableMap.opNorm_le_bound Ls (Real.sqrt_nonneg C) fun y ↦ ?_
    have hsq : ‖Ls y‖ ^ 2 ≤ (√C * ‖y‖) ^ 2 := by
      calc ‖Ls y‖ ^ 2 = ‖∑ k ∈ s, ⟪f k, y⟫_A * ⟪y, f k⟫_A‖ := by
            rw [CStarModule.norm_sq_eq A, hLs_inner]
        _ ≤ ‖∑' k, ⟪f k, y⟫_A * ⟪y, f k⟫_A‖ :=
            CStarAlgebra.norm_le_norm_of_le_of_nonneg
              (sum_le_hasSum s (fun k _ ↦ inner_mul_inner_nonneg (f k) y) (h y).1.hasSum)
              (Finset.sum_nonneg fun k _ ↦ inner_mul_inner_nonneg (f k) y)
        _ ≤ (√C * ‖y‖) ^ 2 := ((h y).2).trans_eq (by rw [mul_pow, Real.sq_sqrt hC])
    exact (pow_le_pow_iff_left₀ (norm_nonneg _) (by positivity) two_ne_zero).mp hsq
  have hsq_le : ‖Ls‖ ^ 2 ≤ C :=
    (pow_le_pow_left₀ (norm_nonneg _) hLs_norm 2).trans_eq (Real.sq_sqrt hC)
  exact (hLs_inner x).symm.trans_le
    ((inner_map_self_le_general Ls x).trans (smul_inner_self_mono hsq_le x))

/-- Norm-bound criterion for Bessel sequences (`0 < B` and `‖∑' k, ...‖ ≤ B * ‖x‖ ^ 2`). -/
theorem isBesselWithBound_of_norm_tsum_le {f : ι → H} {B : ℝ} (hB : 0 < B)
    (h : ∀ x : H, Summable (fun k ↦ ⟪f k, x⟫_A * ⟪x, f k⟫_A) ∧
      ‖∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A‖ ≤ B * ‖x‖ ^ 2) :
    IsBesselWithBound A f B :=
  ⟨hB, fun x ↦ ⟨(h x).1, inner_tsum_le_of_norm_tsum_le hB.le h x⟩⟩

/-- Arambašić analysis-norm characterization of frame bounds: if `f` is a Bessel sequence satisfying
`c * ‖x‖ ≤ ‖analysisOp A f hf x‖ ≤ d * ‖x‖` with `0 < c` and `0 < d`, then
`IsFrameWithBounds A f (c ^ 2) (d ^ 2)`. -/
theorem isFrameWithBounds_of_norm_analysisOp_bounds {f : ι → H}
    (hf : IsBesselSequence A f) {c d : ℝ} (hc : 0 < c) (hd : 0 < d)
    (hlow : ∀ x : H, c * ‖x‖ ≤ ‖analysisOp A f hf x‖)
    (hup : ∀ x : H, ‖analysisOp A f hf x‖ ≤ d * ‖x‖) :
    IsFrameWithBounds A f (c ^ 2) (d ^ 2) := by
  refine ⟨sq_pos_of_pos hc, sq_pos_of_pos hd, fun x ↦ ⟨hf.summable x, ?_, ?_⟩⟩
  · have hlow' : ∀ y : H, c * ‖y‖ ≤ √‖⟪y, frameOp A f hf y⟫_A‖ := fun y ↦ by
      rw [← norm_analysisOp_sq_eq, Real.sqrt_sq (norm_nonneg _)]; exact hlow y
    simpa only [inner_frameOp_self] using
      smul_inner_self_le_of_le_sqrt_norm_inner (isPositive_frameOp hf) hc hlow' x
  · have hsq_le : ‖analysisOp A f hf‖ ^ 2 ≤ d ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (AdjointableMap.opNorm_le_bound _ hd.le hup) 2
    calc ∑' k, ⟪f k, x⟫_A * ⟪x, f k⟫_A
        = ⟪analysisOp A f hf x, analysisOp A f hf x⟫_A := by
          rw [← inner_frameOp_self hf x, frameOp_def, AdjointableMap.comp_apply, synthesisOp_def,
            AdjointableMap.symm_apply, ← (analysisOp A f hf).inner_map_left]
      _ ≤ ‖analysisOp A f hf‖ ^ 2 • ⟪x, x⟫_A :=
          inner_map_self_le_general (analysisOp A f hf) x
      _ ≤ d ^ 2 • ⟪x, x⟫_A := smul_inner_self_mono hsq_le x

/-- The frame operator of a frame with bounds `(A₀, B₀)` is bounded from below by `A₀`. -/
theorem isBoundedBelowBy_frameOp {f : ι → H} {A₀ B₀ : ℝ}
    (hf : IsFrameWithBounds A f A₀ B₀) :
    IsBoundedBelowBy (frameOp A f hf.isBesselSequence) A₀ := by
  rw [isBoundedBelowBy_iff]
  refine ⟨hf.lower_pos.le, fun x ↦ ?_⟩
  by_cases hx : ‖x‖ = 0
  · rw [hx, mul_zero]; exact norm_nonneg _
  · have hx_pos : 0 < ‖x‖ := lt_of_le_of_ne (norm_nonneg x) (Ne.symm hx)
    have hsq : A₀ * ‖x‖ ^ 2 ≤ ‖x‖ * ‖frameOp A f hf.isBesselSequence x‖ := by
      calc A₀ * ‖x‖ ^ 2 = ‖A₀ • ⟪x, x⟫_A‖ := by
            rw [norm_smul, Real.norm_of_nonneg hf.lower_pos.le, CStarModule.norm_sq_eq A]
        _ ≤ ‖⟪x, frameOp A f hf.isBesselSequence x⟫_A‖ := by
            rw [inner_frameOp_self]
            exact CStarAlgebra.norm_le_norm_of_le_of_nonneg (hf.le_tsum x)
              (smul_inner_self_nonneg hf.lower_pos.le x)
        _ ≤ ‖x‖ * ‖frameOp A f hf.isBesselSequence x‖ := CStarModule.norm_inner_le H
    nlinarith

/-- The frame operator `frameOp A f hf.isBesselSequence` of any frame `f` is invertible in
`AdjointableEnd A H`. -/
theorem isUnit_frameOp {f : ι → H} (hf : IsFrame A f) :
    IsUnit (frameOp A f hf.isBesselSequence) := by
  obtain ⟨A₀, B₀, hf₀⟩ := hf
  exact (isUnit_and_norm_ringInverse_le_of_isBoundedBelowBy
    (isSelfAdjoint_frameOp _) (isBoundedBelowBy_frameOp hf₀) hf₀.lower_pos).1

variable (A) in
/-- Inverse `S_F⁻¹ : AdjointableEnd A H` of the frame operator of a frame `f : ι → H`. -/
noncomputable def frameInv (f : ι → H) (hf : IsFrame A f) : AdjointableEnd A H :=
  ((isUnit_frameOp hf).unit⁻¹ : (AdjointableEnd A H)ˣ)

lemma frameInv_def (f : ι → H) (hf : IsFrame A f) :
    frameInv A f hf = ((isUnit_frameOp hf).unit⁻¹ : (AdjointableEnd A H)ˣ) := rfl
@[simp, grind =] lemma frameInv_mul_frameOp {f : ι → H} (hf : IsFrame A f) :
    frameInv A f hf * frameOp A f hf.isBesselSequence = 1 := (isUnit_frameOp hf).val_inv_mul
@[simp, grind =] lemma frameOp_mul_frameInv {f : ι → H} (hf : IsFrame A f) :
    frameOp A f hf.isBesselSequence * frameInv A f hf = 1 := (isUnit_frameOp hf).mul_val_inv
@[simp, grind =] lemma frameInv_apply_frameOp {f : ι → H} (hf : IsFrame A f) (x : H) :
    frameInv A f hf (frameOp A f hf.isBesselSequence x) = x :=
  DFunLike.congr_fun (frameInv_mul_frameOp hf) x
@[simp, grind =] lemma frameOp_apply_frameInv {f : ι → H} (hf : IsFrame A f) (x : H) :
    frameOp A f hf.isBesselSequence (frameInv A f hf x) = x :=
  DFunLike.congr_fun (frameOp_mul_frameInv hf) x

/-- Spectral nonnegativity `0 ≤ frameInv A f hf` of the inverse frame operator. -/
theorem frameInv_nonneg {f : ι → H} (hf : IsFrame A f) : 0 ≤ frameInv A f hf :=
  CFC.inv_nonneg_of_nonneg (isUnit_frameOp hf).unit (frameOp_nonneg _)
/-- Inner-product positivity of the inverse frame operator `frameInv A f hf`. -/
theorem isPositive_frameInv {f : ι → H} (hf : IsFrame A f) : IsPositive (frameInv A f hf) :=
  isPositive_iff_nonneg.mpr (frameInv_nonneg hf)
/-- Self-adjointness of the inverse frame operator `frameInv A f hf`. -/
theorem isSelfAdjoint_frameInv {f : ι → H} (hf : IsFrame A f) :
    IsSelfAdjoint (frameInv A f hf) := (isPositive_frameInv hf).isSelfAdjoint
@[simp, grind =] lemma adjoint_frameInv {f : ι → H} (hf : IsFrame A f) :
    (frameInv A f hf).adjoint = (frameInv A f hf).toContinuousLinearMap :=
  congrArg AdjointableMap.toContinuousLinearMap (isSelfAdjoint_frameInv hf).star_eq

/-- Spectral order bounds `B₀⁻¹ • 1 ≤ S_F⁻¹ ≤ A₀⁻¹ • 1` for the inverse frame operator. -/
theorem algebraMap_le_frameInv_and_le_algebraMap {f : ι → H} {A₀ B₀ : ℝ}
    (hf₀ : IsFrameWithBounds A f A₀ B₀) :
    algebraMap ℝ (AdjointableEnd A H) B₀⁻¹ ≤ frameInv A f hf₀.isFrame ∧
      frameInv A f hf₀.isFrame ≤ algebraMap ℝ (AdjointableEnd A H) A₀⁻¹ := by
  let uA : (AdjointableEnd A H)ˣ :=
    Units.map (algebraMap ℝ (AdjointableEnd A H)).toMonoidHom (Units.mk0 A₀ hf₀.lower_pos.ne')
  let uB : (AdjointableEnd A H)ˣ :=
    Units.map (algebraMap ℝ (AdjointableEnd A H)).toMonoidHom (Units.mk0 B₀ hf₀.upper_pos.ne')
  let uS : (AdjointableEnd A H)ˣ := (isUnit_frameOp hf₀.isFrame).unit
  have huA_nonneg : 0 ≤ (uA : AdjointableEnd A H) :=
    isPositive_iff_nonneg.mp ⟨isSelfAdjoint_algebraMap_real A₀,
      fun x ↦ by
        change 0 ≤ ⟪x, algebraMap ℝ (AdjointableEnd A H) A₀ x⟫_A
        rw [algebraMap_real_apply, inner_smul_right_real]
        exact smul_inner_self_nonneg hf₀.lower_pos.le x⟩
  have h1 : (↑uB⁻¹ : AdjointableEnd A H) ≤ (↑uS⁻¹ : AdjointableEnd A H) :=
    CStarAlgebra.inv_le_inv (frameOp_nonneg _) (frameOp_le_algebraMap hf₀)
  have h2 : (↑uS⁻¹ : AdjointableEnd A H) ≤ (↑uA⁻¹ : AdjointableEnd A H) :=
    CStarAlgebra.inv_le_inv huA_nonneg (algebraMap_le_frameOp hf₀)
  have huA_inv : (↑uA⁻¹ : AdjointableEnd A H) = algebraMap ℝ (AdjointableEnd A H) A₀⁻¹ :=
    uA.inv_eq_of_mul_eq_one_right (by
      change algebraMap ℝ _ A₀ * algebraMap ℝ _ A₀⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hf₀.lower_pos.ne', map_one])
  have huB_inv : (↑uB⁻¹ : AdjointableEnd A H) = algebraMap ℝ (AdjointableEnd A H) B₀⁻¹ :=
    uB.inv_eq_of_mul_eq_one_right (by
      change algebraMap ℝ _ B₀ * algebraMap ℝ _ B₀⁻¹ = 1
      rw [← map_mul, mul_inv_cancel₀ hf₀.upper_pos.ne', map_one])
  exact ⟨huB_inv ▸ h1, huA_inv ▸ h2⟩

variable (A) in
/-- Canonical dual sequence `f̃_k := S_F⁻¹ (f_k)` associated with a frame `f : ι → H`. -/
noncomputable def canonicalDual (f : ι → H) (hf : IsFrame A f) : ι → H :=
  fun k ↦ frameInv A f hf (f k)

lemma canonicalDual_def (f : ι → H) (hf : IsFrame A f) :
    canonicalDual A f hf = fun k ↦ frameInv A f hf (f k) := rfl
@[simp, grind =] lemma canonicalDual_apply {f : ι → H} (hf : IsFrame A f) (k : ι) :
    canonicalDual A f hf k = frameInv A f hf (f k) := rfl
lemma inner_canonicalDual_left {f : ι → H} (hf : IsFrame A f) (k : ι) (x : H) :
    ⟪canonicalDual A f hf k, x⟫_A = ⟪f k, frameInv A f hf x⟫_A := by
  rw [canonicalDual_apply, (frameInv A f hf).inner_map_left, adjoint_frameInv,
    AdjointableMap.toContinuousLinearMap_apply]
lemma inner_canonicalDual_right {f : ι → H} (hf : IsFrame A f) (x : H) (k : ι) :
    ⟪x, canonicalDual A f hf k⟫_A = ⟪frameInv A f hf x, f k⟫_A := by
  rw [← star_inner, inner_canonicalDual_left, star_inner]

/-- If `f` is a frame with bounds `(A₀, B₀)`, then its canonical dual
`canonicalDual A f hf₀.isFrame` is a frame with bounds `(B₀⁻¹, A₀⁻¹)`. -/
theorem isFrameWithBounds_canonicalDual {f : ι → H} {A₀ B₀ : ℝ}
    (hf₀ : IsFrameWithBounds A f A₀ B₀) :
    IsFrameWithBounds A (canonicalDual A f hf₀.isFrame) B₀⁻¹ A₀⁻¹ := by
  obtain ⟨hlow_alg, hup_alg⟩ := algebraMap_le_frameInv_and_le_algebraMap hf₀
  have hlow := (forall_smul_inner_le_iff
    (isSelfAdjoint_frameInv hf₀.isFrame) B₀⁻¹).mpr hlow_alg
  have hup := (forall_inner_le_smul_iff
    (isSelfAdjoint_frameInv hf₀.isFrame) A₀⁻¹).mpr hup_alg
  refine ⟨inv_pos.mpr hf₀.upper_pos, inv_pos.mpr hf₀.lower_pos, fun x ↦ ?_⟩
  let y : H := frameInv A f hf₀.isFrame x
  have hterm : (fun k ↦ ⟪canonicalDual A f hf₀.isFrame k, x⟫_A *
        ⟪x, canonicalDual A f hf₀.isFrame k⟫_A) = fun k ↦ ⟪f k, y⟫_A * ⟪y, f k⟫_A := by
    funext k; rw [inner_canonicalDual_left, inner_canonicalDual_right]
  have hsum_eq : (∑' k, ⟪f k, y⟫_A * ⟪y, f k⟫_A) = ⟪x, frameInv A f hf₀.isFrame x⟫_A := by
    calc ∑' k, ⟪f k, y⟫_A * ⟪y, f k⟫_A
        = ⟪y, frameOp A f hf₀.isBesselSequence y⟫_A := (inner_frameOp_self _ y).symm
      _ = ⟪frameInv A f hf₀.isFrame x, x⟫_A := by dsimp [y]; rw [frameOp_apply_frameInv]
      _ = ⟪x, frameInv A f hf₀.isFrame x⟫_A := by
          rw [(frameInv A f hf₀.isFrame).inner_map_left, adjoint_frameInv,
            AdjointableMap.toContinuousLinearMap_apply]
  rw [hterm]; exact ⟨hf₀.summable y, hsum_eq.symm ▸ hlow x, hsum_eq.symm ▸ hup x⟩

/-- The canonical dual `canonicalDual A f hf` of any frame `f` is again a frame. -/
theorem isFrame_canonicalDual {f : ι → H} (hf : IsFrame A f) :
    IsFrame A (canonicalDual A f hf) :=
  let ⟨_, _, hf₀⟩ := hf; (isFrameWithBounds_canonicalDual hf₀).isFrame

/-- The frame operator of the canonical dual frame equals the inverse frame operator `S_F⁻¹`. -/
@[simp, grind =] theorem frameOp_canonicalDual {f : ι → H} (hf : IsFrame A f) :
    frameOp A (canonicalDual A f hf) (isFrame_canonicalDual hf).isBesselSequence =
      frameInv A f hf := by
  ext x
  have hmap := (hasSum_frameOp hf.isBesselSequence (frameInv A f hf x)).map
    (frameInv A f hf).toContinuousLinearMap (frameInv A f hf).toContinuousLinearMap.continuous
  have hterm : (⇑(frameInv A f hf).toContinuousLinearMap ∘
        fun k ↦ ⟪f k, frameInv A f hf x⟫_A • f k) =
      fun k ↦ ⟪canonicalDual A f hf k, x⟫_A • canonicalDual A f hf k := by
    funext k
    rw [Function.comp_apply, AdjointableMap.toContinuousLinearMap_apply,
      AdjointableMap.map_op_smul, ← inner_canonicalDual_left, ← canonicalDual_apply]
  rw [hterm, AdjointableMap.toContinuousLinearMap_apply, frameInv_apply_frameOp] at hmap
  exact (hasSum_frameOp _ x).unique hmap

end OperatorsAndDual

/-! ### `μ`-Perturbations of Bessel Sequences -/

section Perturbation
variable (A : Type*) {H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

/-- For Bessel sequences `f, g : ι → H` and `μ : ℝ`, `g` is a `μ`-perturbation of `f` if `0 < μ`
and `‖T_f - T_g‖ ≤ μ`. -/
def IsMuPerturbation (f g : ι → H) (μ : ℝ) : Prop :=
  0 < μ ∧ ∃ (hf : IsBesselSequence A f) (hg : IsBesselSequence A g),
    ‖synthesisOp A f hf - synthesisOp A g hg‖ ≤ μ

variable {A}

lemma isMuPerturbation_def (f g : ι → H) (μ : ℝ) :
    IsMuPerturbation A f g μ = (0 < μ ∧ ∃ (hf : IsBesselSequence A f) (hg : IsBesselSequence A g),
      ‖synthesisOp A f hf - synthesisOp A g hg‖ ≤ μ) := rfl
@[simp, grind =] lemma isMuPerturbation_iff {f g : ι → H} {μ : ℝ} :
    IsMuPerturbation A f g μ ↔ 0 < μ ∧ ∃ (hf : IsBesselSequence A f) (hg : IsBesselSequence A g),
      ‖synthesisOp A f hf - synthesisOp A g hg‖ ≤ μ := Iff.rfl
lemma IsMuPerturbation.pos {f g : ι → H} {μ : ℝ} (h : IsMuPerturbation A f g μ) : 0 < μ := h.1

/-- Symmetry of `μ`-perturbation. -/
theorem IsMuPerturbation.symm {f g : ι → H} {μ : ℝ} (h : IsMuPerturbation A f g μ) :
    IsMuPerturbation A g f μ :=
  let ⟨hμ, hf, hg, hnorm⟩ := h
  ⟨hμ, hg, hf, (norm_sub_rev (synthesisOp A g hg) (synthesisOp A f hf)).trans_le hnorm⟩
/-- Analysis-operator difference bound `‖analysisOp A f hf - analysisOp A g hg‖ ≤ μ`. -/
theorem IsMuPerturbation.norm_analysisOp_sub_le {f g : ι → H} {μ : ℝ}
    (h : IsMuPerturbation A f g μ)
    {hf : IsBesselSequence A f} {hg : IsBesselSequence A g} :
    ‖analysisOp A f hf - analysisOp A g hg‖ ≤ μ := by
  obtain ⟨_, _, _, hnorm⟩ := h
  have hsymm : analysisOp A f hf - analysisOp A g hg =
      (synthesisOp A f hf - synthesisOp A g hg).symm := AdjointableMap.ext fun _ ↦ rfl
  rwa [hsymm, AdjointableMap.norm_symm]
/-- Pointwise analysis-operator perturbation bound
`‖analysisOp A f hf x - analysisOp A g hg x‖ ≤ μ * ‖x‖`. -/
theorem IsMuPerturbation.norm_analysisOp_sub_apply_le {f g : ι → H} {μ : ℝ}
    (h : IsMuPerturbation A f g μ)
    {hf : IsBesselSequence A f} {hg : IsBesselSequence A g} (x : H) :
    ‖analysisOp A f hf x - analysisOp A g hg x‖ ≤ μ * ‖x‖ := by
  rw [← AdjointableMap.sub_apply']
  exact ((analysisOp A f hf - analysisOp A g hg).le_opNorm x).trans
    (mul_le_mul_of_nonneg_right h.norm_analysisOp_sub_le (norm_nonneg x))

end Perturbation

/-! ### Indexed Partitions and Weaving of Frames -/

section Weaving

/-- A finite family of subsets `σ : Fin m → Set J` is an indexed partition of `J` if distinct cells
are pairwise disjoint and their union equals `Set.univ`. -/
def IsIndexedPartition {m : ℕ} {J : Type*} (σ : Fin m → Set J) : Prop :=
  (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (σ i₁) (σ i₂)) ∧ (⋃ i, σ i) = Set.univ
lemma isIndexedPartition_def {m : ℕ} {J : Type*} (σ : Fin m → Set J) :
    IsIndexedPartition σ =
      ((∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (σ i₁) (σ i₂)) ∧ (⋃ i, σ i) = Set.univ) := rfl
@[simp, grind =] lemma isIndexedPartition_iff {m : ℕ} {J : Type*} {σ : Fin m → Set J} :
    IsIndexedPartition σ ↔
      (∀ i₁ i₂, i₁ ≠ i₂ → Disjoint (σ i₁) (σ i₂)) ∧ (⋃ i, σ i) = Set.univ := Iff.rfl

/-- Any subset `s : Set J` and its complement `sᶜ` form a 2-cell indexed partition `![s, sᶜ]`. -/
theorem isIndexedPartition_two_compl {J : Type*} (s : Set J) : IsIndexedPartition ![s, sᶜ] := by
  refine ⟨fun i₁ i₂ hne ↦ ?_, ?_⟩
  · fin_cases i₁ <;> fin_cases i₂
    · exact absurd rfl hne
    · exact disjoint_compl_right
    · exact disjoint_compl_left
    · exact absurd rfl hne
  · ext j
    simp only [Set.mem_iUnion, Set.mem_univ, iff_true, Fin.exists_fin_two, Matrix.cons_val_zero,
      Matrix.cons_val_one]
    exact em (j ∈ s)

/-- The weaving of `m` `J`-indexed families `x : Fin m → J → H` along `σ : Fin m → Set J`,
indexed over `Σ i : Fin m, σ i`. -/
def weaving {m : ℕ} {J H : Type*} (x : Fin m → J → H) (σ : Fin m → Set J) :
    (Σ i : Fin m, σ i) → H := fun p ↦ x p.1 p.2.1
lemma weaving_def {m : ℕ} {J H : Type*} (x : Fin m → J → H) (σ : Fin m → Set J) :
    weaving x σ = fun p : Σ i : Fin m, σ i ↦ x p.1 p.2.1 := rfl
@[simp, grind =] lemma weaving_apply {m : ℕ} {J H : Type*} (x : Fin m → J → H) (σ : Fin m → Set J)
    (p : Σ i : Fin m, σ i) : weaving x σ p = x p.1 p.2.1 := rfl

variable (A : Type*) {m : ℕ} {J H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H]

/-- A finite tuple of frames `x : Fin m → J → H` is woven with universal bounds `(C, D)` if
`0 < C`, `0 < D`, each `x i` is a frame, and for every indexed partition `σ` of `J` the weaving
`weaving x σ` is a frame with bounds `(C, D)`. -/
def IsWovenWithBounds (x : Fin m → J → H) (C D : ℝ) : Prop :=
  0 < C ∧ 0 < D ∧ (∀ i, IsFrame A (x i)) ∧
    ∀ σ : Fin m → Set J, IsIndexedPartition σ → IsFrameWithBounds A (weaving x σ) C D

/-- A tuple of families `x : Fin m → J → H` is woven if it admits universal bounds `(C, D)`. -/
def IsWoven (x : Fin m → J → H) : Prop := ∃ C D, IsWovenWithBounds A x C D
/-- Two `J`-indexed families `f, g : J → H` are woven if `![f, g]` is woven. -/
def AreTwoWoven (f g : J → H) : Prop := IsWoven A ![f, g]

variable {A}

lemma isWovenWithBounds_def (x : Fin m → J → H) (C D : ℝ) :
    IsWovenWithBounds A x C D = (0 < C ∧ 0 < D ∧ (∀ i, IsFrame A (x i)) ∧
      ∀ σ : Fin m → Set J, IsIndexedPartition σ → IsFrameWithBounds A (weaving x σ) C D) := rfl
@[simp, grind =] lemma isWovenWithBounds_iff {x : Fin m → J → H} {C D : ℝ} :
    IsWovenWithBounds A x C D ↔ 0 < C ∧ 0 < D ∧ (∀ i, IsFrame A (x i)) ∧
      ∀ σ : Fin m → Set J, IsIndexedPartition σ → IsFrameWithBounds A (weaving x σ) C D := Iff.rfl
lemma isWoven_def (x : Fin m → J → H) : IsWoven A x = ∃ C D, IsWovenWithBounds A x C D := rfl
@[simp, grind =] lemma isWoven_iff {x : Fin m → J → H} :
    IsWoven A x ↔ ∃ C D, IsWovenWithBounds A x C D := Iff.rfl
lemma areTwoWoven_def (f g : J → H) : AreTwoWoven A f g = IsWoven A ![f, g] := rfl
@[simp, grind =] lemma areTwoWoven_iff {f g : J → H} :
    AreTwoWoven A f g ↔ ∃ C D, IsWovenWithBounds A ![f, g] C D := Iff.rfl
lemma IsWovenWithBounds.isWoven {x : Fin m → J → H} {C D : ℝ}
    (h : IsWovenWithBounds A x C D) : IsWoven A x := ⟨C, D, h⟩

end Weaving

/-! ### Module Orthonormal Families and Orthonormal Bases -/

section Orthonormal
variable (A : Type*) {ι κ H : Type*} [CStarAlgebra A] [PartialOrder A]

section Family
variable [AddCommGroup H] [Module ℂ H] [SMul A H] [Norm H] [CStarModule A H]

/-- A family `e : ι → H` in a Hilbert `A`-module over a unital `C*`-algebra `A` is orthonormal if
`⟪e k, e k⟫_A = 1` for every `k` and `⟪e j, e k⟫_A = 0` for `j ≠ k`. -/
def IsModuleOrthonormal (e : ι → H) : Prop :=
  (∀ k, ⟪e k, e k⟫_A = 1) ∧ ∀ j k, j ≠ k → ⟪e j, e k⟫_A = 0

variable {A}

lemma isModuleOrthonormal_def (e : ι → H) :
    IsModuleOrthonormal A e = ((∀ k, ⟪e k, e k⟫_A = 1) ∧ ∀ j k, j ≠ k → ⟪e j, e k⟫_A = 0) := rfl
@[simp, grind =] lemma isModuleOrthonormal_iff {e : ι → H} :
    IsModuleOrthonormal A e ↔ (∀ k, ⟪e k, e k⟫_A = 1) ∧ ∀ j k, j ≠ k → ⟪e j, e k⟫_A = 0 := Iff.rfl

/-- Reindexing a module-orthonormal family along `φ : κ ≃ ι` preserves `IsModuleOrthonormal`. -/
theorem IsModuleOrthonormal.comp_equiv {e : ι → H}
    (he : IsModuleOrthonormal A e) (φ : κ ≃ ι) : IsModuleOrthonormal A (e ∘ φ) :=
  ⟨fun k ↦ he.1 (φ k), fun j k hjk ↦ he.2 (φ j) (φ k) (φ.injective.ne hjk)⟩

/-- Equivalence invariance of `IsModuleOrthonormal` under reindexing along `φ : κ ≃ ι`. -/
@[grind =] theorem isModuleOrthonormal_comp_equiv_iff {e : ι → H} (φ : κ ≃ ι) :
    IsModuleOrthonormal A (e ∘ φ) ↔ IsModuleOrthonormal A e :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv φ.symm, fun h ↦ h.comp_equiv φ⟩

end Family

section Basis
variable [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

/-- A family `e : ι → H` in a Hilbert `A`-module is an orthonormal basis if it is
module-orthonormal and every `x : H` expands unconditionally as `x = ∑' k, ⟪e k, x⟫_A • e k`. -/
def IsModuleOrthonormalBasis (e : ι → H) : Prop :=
  IsModuleOrthonormal A e ∧ ∀ x : H, HasSum (fun k ↦ ⟪e k, x⟫_A • e k) x

variable {A}

lemma isModuleOrthonormalBasis_def (e : ι → H) :
    IsModuleOrthonormalBasis A e =
      (IsModuleOrthonormal A e ∧ ∀ x : H, HasSum (fun k ↦ ⟪e k, x⟫_A • e k) x) := rfl
@[simp, grind =] lemma isModuleOrthonormalBasis_iff {e : ι → H} :
    IsModuleOrthonormalBasis A e ↔
      IsModuleOrthonormal A e ∧ ∀ x : H, HasSum (fun k ↦ ⟪e k, x⟫_A • e k) x := Iff.rfl

/-- Reindexing an orthonormal basis along `φ : κ ≃ ι` yields an orthonormal basis. -/
theorem IsModuleOrthonormalBasis.comp_equiv {e : ι → H}
    (he : IsModuleOrthonormalBasis A e) (φ : κ ≃ ι) : IsModuleOrthonormalBasis A (e ∘ φ) :=
  ⟨he.1.comp_equiv φ, fun x ↦ φ.hasSum_iff.mpr (he.2 x)⟩

/-- Equivalence invariance of `IsModuleOrthonormalBasis` under reindexing along `φ : κ ≃ ι`. -/
@[grind =] theorem isModuleOrthonormalBasis_comp_equiv_iff {e : ι → H} (φ : κ ≃ ι) :
    IsModuleOrthonormalBasis A (e ∘ φ) ↔ IsModuleOrthonormalBasis A e :=
  ⟨fun h ↦ by simpa [Function.comp_def] using h.comp_equiv φ.symm, fun h ↦ h.comp_equiv φ⟩

/-- Unconditional Parseval identity `HasSum (fun k ↦ ⟪e k, x⟫_A * ⟪x, e k⟫_A) ⟪x, x⟫_A` for any
module orthonormal basis `e`. -/
theorem IsModuleOrthonormalBasis.hasSum_inner_mul_inner [StarOrderedRing A] {e : ι → H}
    (he : IsModuleOrthonormalBasis A e) (x : H) :
    HasSum (fun k ↦ ⟪e k, x⟫_A * ⟪x, e k⟫_A) ⟪x, x⟫_A := by
  have hmap := (he.2 x).map (innerSL (A := A) x) (innerSL (A := A) x).continuous
  simpa only [Function.comp_def, innerSL_apply, inner_op_smul_right] using hmap

/-- Every module orthonormal basis is a Parseval frame. -/
theorem IsModuleOrthonormalBasis.isParsevalFrame [StarOrderedRing A] {e : ι → H}
    (he : IsModuleOrthonormalBasis A e) : IsParsevalFrame A e := by
  rw [isParsevalFrame_iff]
  exact fun x ↦ ⟨(he.hasSum_inner_mul_inner x).summable, (he.hasSum_inner_mul_inner x).tsum_eq⟩

/-- The frame operator of any module orthonormal basis equals the identity `1`. -/
@[grind =] theorem IsModuleOrthonormalBasis.frameOp_eq_one [StarOrderedRing A] [CompleteSpace H]
    {e : ι → H} (he : IsModuleOrthonormalBasis A e) :
    frameOp A e he.isParsevalFrame.isBesselSequence = 1 := by
  ext x; rw [AdjointableMap.one_apply]; exact (hasSum_frameOp _ x).unique (he.2 x)

end Basis
end Orthonormal

/-- The standard coordinate family `StandardModule.stdBasis A ι` is an orthonormal basis of
`StandardModule A ι`. -/
theorem isModuleOrthonormalBasis_stdBasis (A ι : Type*) [CStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] : IsModuleOrthonormalBasis A (StandardModule.stdBasis A ι) := by
  refine ⟨⟨fun k ↦ ?_, fun j k hjk ↦ ?_⟩, StandardModule.hasSum_stdBasis⟩
  · rw [StandardModule.inner_stdBasis_left, StandardModule.stdBasis_apply_self]
  · rw [StandardModule.inner_stdBasis_left, StandardModule.stdBasis_apply_of_ne hjk]

/-! ### Compact-Tight and Finite-Rank-Tight Frames -/

section CompactTight
variable (A : Type*) {H ι : Type*} [CStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [CompleteSpace H] [SMul A H] [CStarModule A H]

/-- A sequence `f : ι → H` is a `(ξ, K)`-compact-tight frame if `f` is a frame, `K` belongs to
`AdjointableEnd.compactIdeal A H`, and `S_f = K + ξ • 1`. -/
def IsCompactTightFrameWith (f : ι → H) (ξ : ℝ) (K : AdjointableEnd A H) : Prop :=
  ∃ hf : IsFrame A f, K ∈ AdjointableEnd.compactIdeal A H ∧
    frameOp A f hf.isBesselSequence = K + algebraMap ℝ (AdjointableEnd A H) ξ
/-- A sequence `f : ι → H` is a compact-tight frame if it is `(ξ, K)`-compact-tight for some
`ξ : ℝ` and `K ∈ AdjointableEnd.compactIdeal A H`. -/
def IsCompactTightFrame (f : ι → H) : Prop := ∃ ξ K, IsCompactTightFrameWith A f ξ K
/-- A sequence `f : ι → H` is a `(ξ, K)`-finite-rank-tight frame if `f` is a frame, `K` belongs to
`AdjointableEnd.finiteRankIdeal A H`, and `S_f = K + ξ • 1`. -/
def IsFiniteRankTightFrameWith (f : ι → H) (ξ : ℝ) (K : AdjointableEnd A H) : Prop :=
  ∃ hf : IsFrame A f, K ∈ AdjointableEnd.finiteRankIdeal A H ∧
    frameOp A f hf.isBesselSequence = K + algebraMap ℝ (AdjointableEnd A H) ξ
/-- A sequence `f : ι → H` is a finite-rank-tight frame if it is `(ξ, K)`-finite-rank-tight for
some `ξ : ℝ` and `K ∈ AdjointableEnd.finiteRankIdeal A H`. -/
def IsFiniteRankTightFrame (f : ι → H) : Prop := ∃ ξ K, IsFiniteRankTightFrameWith A f ξ K

variable {A}

lemma isCompactTightFrameWith_def (f : ι → H) (ξ : ℝ) (K : AdjointableEnd A H) :
    IsCompactTightFrameWith A f ξ K = (∃ hf : IsFrame A f, K ∈ AdjointableEnd.compactIdeal A H ∧
      frameOp A f hf.isBesselSequence = K + algebraMap ℝ (AdjointableEnd A H) ξ) := rfl
@[simp, grind =] lemma isCompactTightFrameWith_iff {f : ι → H} {ξ : ℝ} {K : AdjointableEnd A H} :
    IsCompactTightFrameWith A f ξ K ↔ ∃ hf : IsFrame A f, K ∈ AdjointableEnd.compactIdeal A H ∧
      frameOp A f hf.isBesselSequence = K + algebraMap ℝ (AdjointableEnd A H) ξ := Iff.rfl
lemma isCompactTightFrame_def (f : ι → H) :
    IsCompactTightFrame A f = ∃ ξ K, IsCompactTightFrameWith A f ξ K := rfl
@[simp, grind =] lemma isCompactTightFrame_iff {f : ι → H} :
    IsCompactTightFrame A f ↔ ∃ ξ K, IsCompactTightFrameWith A f ξ K := Iff.rfl
lemma isFiniteRankTightFrameWith_def (f : ι → H) (ξ : ℝ) (K : AdjointableEnd A H) :
    IsFiniteRankTightFrameWith A f ξ K =
      (∃ hf : IsFrame A f, K ∈ AdjointableEnd.finiteRankIdeal A H ∧
        frameOp A f hf.isBesselSequence = K + algebraMap ℝ (AdjointableEnd A H) ξ) := rfl
@[simp, grind =] lemma isFiniteRankTightFrameWith_iff {f : ι → H} {ξ : ℝ} {K : AdjointableEnd A H} :
    IsFiniteRankTightFrameWith A f ξ K ↔
      ∃ hf : IsFrame A f, K ∈ AdjointableEnd.finiteRankIdeal A H ∧
        frameOp A f hf.isBesselSequence = K + algebraMap ℝ (AdjointableEnd A H) ξ := Iff.rfl
lemma isFiniteRankTightFrame_def (f : ι → H) :
    IsFiniteRankTightFrame A f = ∃ ξ K, IsFiniteRankTightFrameWith A f ξ K := rfl
@[simp, grind =] lemma isFiniteRankTightFrame_iff {f : ι → H} :
    IsFiniteRankTightFrame A f ↔ ∃ ξ K, IsFiniteRankTightFrameWith A f ξ K := Iff.rfl
lemma IsCompactTightFrameWith.isFrame {f : ι → H} {ξ : ℝ} {K : AdjointableEnd A H}
    (h : IsCompactTightFrameWith A f ξ K) : IsFrame A f := h.choose
lemma IsCompactTightFrame.isFrame {f : ι → H} (h : IsCompactTightFrame A f) : IsFrame A f :=
  let ⟨_, _, hK⟩ := h; hK.isFrame

/-- Every `(ξ, K)`-finite-rank-tight frame is a `(ξ, K)`-compact-tight frame. -/
theorem IsFiniteRankTightFrameWith.isCompactTightFrameWith {f : ι → H} {ξ : ℝ}
    {K : AdjointableEnd A H} (h : IsFiniteRankTightFrameWith A f ξ K) :
    IsCompactTightFrameWith A f ξ K :=
  let ⟨hf, hK, hS⟩ := h; ⟨hf, AdjointableEnd.finiteRank_le_compactIdeal hK, hS⟩
/-- Every finite-rank-tight frame is a compact-tight frame. -/
theorem IsFiniteRankTightFrame.isCompactTightFrame {f : ι → H}
    (h : IsFiniteRankTightFrame A f) : IsCompactTightFrame A f :=
  let ⟨ξ, K, hK⟩ := h; ⟨ξ, K, hK.isCompactTightFrameWith⟩

end CompactTight

end Papers.arxiv_2312_17618
