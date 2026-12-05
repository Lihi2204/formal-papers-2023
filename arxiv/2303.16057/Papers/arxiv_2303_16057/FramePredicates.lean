module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Chaimae Mezzat, Samir Kabbaj, Abdelkarim
   Bourouihia, "$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator",
   arXiv:2303.16057, https://arxiv.org/abs/2303.16057. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.GeneralizedFrame.Defs
public import Papers.arxiv_2303_16057.Preliminaries

/-!
# Core $b$-Frame, $K$-$b$-Frame, and $b$-Adjoint Predicates

This module defines the core $b$-Bessel, $b$-frame, tight/Parseval $b$-frame, $K$-frame,
$K$-$b$-frame, subspace-restricted $K$-$b$-frame, and $b$-adjoint predicates for bounded
bilinear maps `b : H →L[𝕜] B →L[𝕜] Z` between complete Hilbert spaces `H`, `Z` and a normed
space `B` over `[RCLike 𝕜]`, together with equivalence bridges to generalized frames (`IsGFrame`)
via `bOperatorFamily` and explicit producer lemmas under standard Lean axioms.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

/-! ### Core $b$-frame, $K$-frame, $K$-$b$-frame, and $b$-adjoint predicates and g-frame bridges -/

section FramePredicates

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- The generalized-frame operator family `i ↦ (b.flip (x i)).adjoint : Z →L[𝕜] H` sending `z` to
the $b$-dual product `bDual b z (x i)`. -/
def bOperatorFamily (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (i : ι) : Z →L[𝕜] H :=
  (b.flip (x i)).adjoint

theorem bOperatorFamily_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (i : ι) :
    bOperatorFamily b x i = (b.flip (x i)).adjoint := by rfl

@[simp, grind =] theorem bOperatorFamily_apply (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (i : ι) (z : Z) :
    bOperatorFamily b x i z = bDual b z (x i) := by
  rw [bOperatorFamily_def, bDual_def]

@[simp, grind =] theorem adjoint_bOperatorFamily_apply (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (i : ι)
    (h : H) :
    (bOperatorFamily b x i).adjoint h = b h (x i) := by
  rw [bOperatorFamily_def, adjoint_adjoint, flip_apply]

/-- Bridge between `IsBComplete b x` and `InnerProductSpace.IsGComplete (bOperatorFamily b x)`. -/
theorem isBComplete_iff_isGComplete {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBComplete b x ↔ InnerProductSpace.IsGComplete (bOperatorFamily b x) := by
  simp only [isBComplete_iff, InnerProductSpace.isGComplete_iff, bOperatorFamily_apply]

/-- Bridge between `IsBOrthonormalBasis b x` and
`InnerProductSpace.IsGOrthonormalBasis (bOperatorFamily b x)`. -/
theorem isBOrthonormalBasis_iff_isGOrthonormalBasis {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBOrthonormalBasis b x ↔ InnerProductSpace.IsGOrthonormalBasis (bOperatorFamily b x) := by
  classical
  rw [InnerProductSpace.isGOrthonormalBasis_iff_const_ite]
  simp only [adjoint_bOperatorFamily_apply, bOperatorFamily_apply]
  refine ⟨fun hbasis ↦ ⟨fun i j h g ↦ hbasis.isBOrthonormal.inner_apply h g i j,
    hbasis.hasSum_norm_bDual_sq⟩, ?_⟩
  rintro ⟨hinner, hparseval⟩
  have horth : IsBOrthonormal b x := isBOrthonormal_iff.mpr fun h i j ↦
    ext_inner_right 𝕜 fun g ↦ by
      rw [inner_bDual_left, hinner i j h g]
      split_ifs <;> [rfl; exact (inner_zero_left g).symm]
  refine horth.isBOrthonormalBasis_of_isBComplete (isBComplete_iff.mpr fun z hz ↦ ?_)
  have hp := hparseval z
  simp only [hz, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hp
  exact norm_eq_zero.mp (sq_eq_zero_iff.mp (hasSum_zero.unique hp).symm)

/-- An indexed family `x : ι → B` is **$B₀$-$b$-Besselian** in `Z` if `0 ≤ B₀` and, for every
`z : Z`, `i ↦ ‖bDual b z (x i)‖ ^ 2` is summable with sum at most `B₀ * ‖z‖ ^ 2`. -/
def IsBBesselWithBound (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (B₀ : ℝ) : Prop :=
  0 ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
    (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2

theorem isBBesselWithBound_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (B₀ : ℝ) :
    IsBBesselWithBound b x B₀ =
      (0 ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2) := by rfl

@[simp, grind =] theorem isBBesselWithBound_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ} :
    IsBBesselWithBound b x B₀ ↔
      0 ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2 := by rfl

theorem IsBBesselWithBound.nonneg {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ}
    (hx : IsBBesselWithBound b x B₀) : 0 ≤ B₀ := by exact hx.1

theorem IsBBesselWithBound.summable {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ}
    (hx : IsBBesselWithBound b x B₀) (z : Z) :
    Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) := by exact (hx.2 z).1

theorem IsBBesselWithBound.tsum_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ}
    (hx : IsBBesselWithBound b x B₀) (z : Z) :
    (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2 := by exact (hx.2 z).2

/-- An indexed family `x : ι → B` is **$b$-Besselian** in `Z` if it admits some upper bound `B₀`. -/
def IsBBessel (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop :=
  ∃ B₀ : ℝ, IsBBesselWithBound b x B₀

theorem isBBessel_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsBBessel b x = ∃ B₀ : ℝ, IsBBesselWithBound b x B₀ := by rfl

@[simp, grind =] theorem isBBessel_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBBessel b x ↔ ∃ B₀ : ℝ, IsBBesselWithBound b x B₀ := by rfl

theorem IsBBesselWithBound.isBBessel {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ}
    (hx : IsBBesselWithBound b x B₀) : IsBBessel b x := ⟨B₀, hx⟩

/-- An indexed family `x : ι → B` is **$B₀$-$K$-$b$-Besselian** in `Z` if the upper $K$-$b$-frame
inequality holds with bound `B₀ ≥ 0`. -/
def IsKBBesselWithBound (b : H →L[𝕜] B →L[𝕜] Z) (_K : Z →L[𝕜] Z) (x : ι → B) (B₀ : ℝ) : Prop :=
  0 ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
    (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2

theorem isKBBesselWithBound_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) (B₀ : ℝ) :
    IsKBBesselWithBound b K x B₀ =
      (0 ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2) := by rfl

@[simp, grind =] theorem isKBBesselWithBound_iff_isBBesselWithBound {b : H →L[𝕜] B →L[𝕜] Z}
    {K : Z →L[𝕜] Z} {x : ι → B} {B₀ : ℝ} :
    IsKBBesselWithBound b K x B₀ ↔ IsBBesselWithBound b x B₀ := by rfl

/-- An indexed family `x : ι → B` is **$K$-$b$-Besselian** in `Z` if it admits some bound `B₀`. -/
def IsKBBessel (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) : Prop :=
  ∃ B₀ : ℝ, IsKBBesselWithBound b K x B₀

theorem isKBBessel_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) :
    IsKBBessel b K x = ∃ B₀ : ℝ, IsKBBesselWithBound b K x B₀ := by rfl

@[simp, grind =] theorem isKBBessel_iff_isBBessel {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} :
    IsKBBessel b K x ↔ IsBBessel b x := by rfl

/-- Bridge between `IsBBesselWithBound` and `InnerProductSpace.IsGBesselWithBound` via
`bOperatorFamily`. -/
theorem isBBesselWithBound_iff_isGBesselWithBound {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ} :
    IsBBesselWithBound b x B₀ ↔ InnerProductSpace.IsGBesselWithBound (bOperatorFamily b x) B₀ := by
  simp only [isBBesselWithBound_iff, InnerProductSpace.isGBesselWithBound_iff,
    bOperatorFamily_apply]

/-- Bridge between `IsBBessel` and `InnerProductSpace.IsGBessel` via `bOperatorFamily`. -/
theorem isBBessel_iff_isGBessel {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBBessel b x ↔ InnerProductSpace.IsGBessel (bOperatorFamily b x) := by
  rw [isBBessel_iff, InnerProductSpace.isGBessel_iff]
  exact exists_congr fun _ ↦ isBBesselWithBound_iff_isGBesselWithBound

/-- Every $b$-orthonormal family is `1`-$b$-Besselian. -/
theorem IsBOrthonormal.isBBesselWithBound {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormal b x) : IsBBesselWithBound b x 1 :=
  ⟨zero_le_one, fun z ↦ ⟨hx.summable_norm_bDual_sq z, by simpa using hx.tsum_norm_bDual_sq_le z⟩⟩

/-- An indexed family `x : ι → B` is an **`(A, B₀)`-$b$-frame** for `Z` if `0 < A ≤ B₀` and, for
every `z : Z`, `i ↦ ‖bDual b z (x i)‖ ^ 2` is summable with sum in `[A * ‖z‖ ^ 2, B₀ * ‖z‖ ^ 2]`. -/
def IsBFrameWithBounds (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (A B₀ : ℝ) : Prop :=
  0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
    A * ‖z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧ (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2

theorem isBFrameWithBounds_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (A B₀ : ℝ) :
    IsBFrameWithBounds b x A B₀ =
      (0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        A * ‖z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
          (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2) := by rfl

@[simp, grind =] theorem isBFrameWithBounds_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ} :
    IsBFrameWithBounds b x A B₀ ↔
      0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        A * ‖z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
          (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2 := by rfl

/-- Bridge between `IsBFrameWithBounds` and `InnerProductSpace.IsGFrameWithBounds` via
`bOperatorFamily`. -/
theorem isBFrameWithBounds_iff_isGFrameWithBounds {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} :
    IsBFrameWithBounds b x A B₀ ↔
      InnerProductSpace.IsGFrameWithBounds (bOperatorFamily b x) A B₀ := by
  simp only [isBFrameWithBounds_iff, InnerProductSpace.isGFrameWithBounds_iff,
    bOperatorFamily_apply]

theorem IsBFrameWithBounds.isBBesselWithBound {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) : IsBBesselWithBound b x B₀ :=
  isBBesselWithBound_iff_isGBesselWithBound.mpr
    (isBFrameWithBounds_iff_isGFrameWithBounds.mp hx).isGBesselWithBound

theorem IsBFrameWithBounds.isBComplete {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) : IsBComplete b x :=
  isBComplete_iff_isGComplete.mpr (isBFrameWithBounds_iff_isGFrameWithBounds.mp hx).isGComplete

/-- An indexed family `x : ι → B` is a **$b$-frame** for `Z` if it admits bounds `0 < A ≤ B₀`. -/
def IsBFrame (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop :=
  ∃ A B₀ : ℝ, IsBFrameWithBounds b x A B₀

theorem isBFrame_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsBFrame b x = ∃ A B₀ : ℝ, IsBFrameWithBounds b x A B₀ := by rfl

@[simp, grind =] theorem isBFrame_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBFrame b x ↔ ∃ A B₀ : ℝ, IsBFrameWithBounds b x A B₀ := by rfl

/-- Bridge between `IsBFrame` and `InnerProductSpace.IsGFrame` via `bOperatorFamily`. -/
theorem isBFrame_iff_isGFrame {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsBFrame b x ↔ InnerProductSpace.IsGFrame (bOperatorFamily b x) := by
  rw [isBFrame_iff, InnerProductSpace.isGFrame_iff]
  exact exists_congr fun _ ↦ exists_congr fun _ ↦ isBFrameWithBounds_iff_isGFrameWithBounds

theorem IsBFrameWithBounds.isBFrame {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsBFrameWithBounds b x A B₀) : IsBFrame b x := ⟨A, B₀, hx⟩

/-- An **`A`-tight $b$-frame** is an `(A, A)`-$b$-frame. -/
def IsTightBFrameWithBound (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (A : ℝ) : Prop :=
  IsBFrameWithBounds b x A A

theorem isTightBFrameWithBound_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (A : ℝ) :
    IsTightBFrameWithBound b x A = IsBFrameWithBounds b x A A := by rfl

@[simp, grind =] theorem isTightBFrameWithBound_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {A : ℝ} :
    IsTightBFrameWithBound b x A ↔ IsBFrameWithBounds b x A A := by rfl

/-- Bridge between `IsTightBFrameWithBound` and `InnerProductSpace.IsTightGFrameWithBound`. -/
theorem isTightBFrameWithBound_iff_isTightGFrameWithBound {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {A : ℝ} :
    IsTightBFrameWithBound b x A ↔
      InnerProductSpace.IsTightGFrameWithBound (bOperatorFamily b x) A := by
  rw [isTightBFrameWithBound_iff, InnerProductSpace.isTightGFrameWithBound_iff,
    isBFrameWithBounds_iff_isGFrameWithBounds]

/-- A **tight $b$-frame** is an `A`-tight $b$-frame for some `A > 0`. -/
def IsTightBFrame (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop :=
  ∃ A : ℝ, IsTightBFrameWithBound b x A

theorem isTightBFrame_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsTightBFrame b x = ∃ A : ℝ, IsTightBFrameWithBound b x A := by rfl

@[simp, grind =] theorem isTightBFrame_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsTightBFrame b x ↔ ∃ A : ℝ, IsTightBFrameWithBound b x A := by rfl

theorem IsTightBFrameWithBound.isTightBFrame {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {A : ℝ}
    (hx : IsTightBFrameWithBound b x A) : IsTightBFrame b x := ⟨A, hx⟩

/-- A **Parseval $b$-frame** is a `(1, 1)`-$b$-frame. -/
def IsParsevalBFrame (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Prop :=
  IsBFrameWithBounds b x 1 1

theorem isParsevalBFrame_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsParsevalBFrame b x = IsBFrameWithBounds b x 1 1 := by rfl

@[simp, grind =] theorem isParsevalBFrame_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsParsevalBFrame b x ↔ IsBFrameWithBounds b x 1 1 := by rfl

theorem IsParsevalBFrame.isTightBFrame {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsParsevalBFrame b x) : IsTightBFrame b x := ⟨1, hx⟩

/-- Bridge between `IsParsevalBFrame` and `InnerProductSpace.IsParsevalGFrame`. -/
theorem isParsevalBFrame_iff_isParsevalGFrame {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsParsevalBFrame b x ↔ InnerProductSpace.IsParsevalGFrame (bOperatorFamily b x) := by
  rw [isParsevalBFrame_iff, InnerProductSpace.isParsevalGFrame_iff,
    isBFrameWithBounds_iff_isGFrameWithBounds]

/-- Every $b$-orthonormal basis is a Parseval $b$-frame. -/
theorem IsBOrthonormalBasis.isParsevalBFrame {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBOrthonormalBasis b x) : IsParsevalBFrame b x :=
  isParsevalBFrame_iff_isParsevalGFrame.mpr
    (isBOrthonormalBasis_iff_isGOrthonormalBasis.mp hx).isParsevalGFrame

/-- A vector family `v : ι → Z` is an **`(A, B₀)`-$K$-frame** for `Z` (`K : Z →L[𝕜] Z`) if
`0 < A ≤ B₀` and, for every `z : Z`, `i ↦ ‖⟪z, v i⟫_𝕜‖ ^ 2` is summable with sum in
`[A * ‖K.adjoint z‖ ^ 2, B₀ * ‖z‖ ^ 2]`. -/
def IsKFrameWithBounds (K : Z →L[𝕜] Z) (v : ι → Z) (A B₀ : ℝ) : Prop :=
  0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖⟪z, v i⟫_𝕜‖ ^ 2) ∧
    A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖⟪z, v i⟫_𝕜‖ ^ 2) ∧ (∑' i, ‖⟪z, v i⟫_𝕜‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2

theorem isKFrameWithBounds_def (K : Z →L[𝕜] Z) (v : ι → Z) (A B₀ : ℝ) :
    IsKFrameWithBounds K v A B₀ =
      (0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖⟪z, v i⟫_𝕜‖ ^ 2) ∧
        A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖⟪z, v i⟫_𝕜‖ ^ 2) ∧
          (∑' i, ‖⟪z, v i⟫_𝕜‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2) := by rfl

@[simp, grind =] theorem isKFrameWithBounds_iff {K : Z →L[𝕜] Z} {v : ι → Z} {A B₀ : ℝ} :
    IsKFrameWithBounds K v A B₀ ↔
      0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖⟪z, v i⟫_𝕜‖ ^ 2) ∧
        A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖⟪z, v i⟫_𝕜‖ ^ 2) ∧
          (∑' i, ‖⟪z, v i⟫_𝕜‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2 := by rfl

/-- For `K = ContinuousLinearMap.id 𝕜 Z`, `IsKFrameWithBounds` coincides with
`InnerProductSpace.IsHilbertFrame`. -/
theorem isKFrameWithBounds_id_iff_isHilbertFrame {v : ι → Z} {A B₀ : ℝ} :
    IsKFrameWithBounds (ContinuousLinearMap.id 𝕜 Z) v A B₀ ↔
      InnerProductSpace.IsHilbertFrame 𝕜 v A B₀ := by
  simp only [isKFrameWithBounds_iff, InnerProductSpace.isHilbertFrame_iff, adjoint_id, id_apply,
    norm_inner_symm]

/-- A vector family `v : ι → Z` is a **$K$-frame** for `Z` if it admits bounds `0 < A ≤ B₀`. -/
def IsKFrame (K : Z →L[𝕜] Z) (v : ι → Z) : Prop :=
  ∃ A B₀ : ℝ, IsKFrameWithBounds K v A B₀

theorem isKFrame_def (K : Z →L[𝕜] Z) (v : ι → Z) :
    IsKFrame K v = ∃ A B₀ : ℝ, IsKFrameWithBounds K v A B₀ := by rfl

@[simp, grind =] theorem isKFrame_iff {K : Z →L[𝕜] Z} {v : ι → Z} :
    IsKFrame K v ↔ ∃ A B₀ : ℝ, IsKFrameWithBounds K v A B₀ := by rfl

theorem IsKFrameWithBounds.isKFrame {K : Z →L[𝕜] Z} {v : ι → Z} {A B₀ : ℝ}
    (hx : IsKFrameWithBounds K v A B₀) : IsKFrame K v := ⟨A, B₀, hx⟩

/-- An indexed family `x : ι → B` is an **`(A, B₀)`-$K$-$b$-frame** for `Z` if `0 < A ≤ B₀` and,
for every `z : Z`, `i ↦ ‖bDual b z (x i)‖ ^ 2` is summable with sum in
`[A * ‖K.adjoint z‖ ^ 2, B₀ * ‖z‖ ^ 2]`. -/
def IsKBFrameWithBounds (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) (A B₀ : ℝ) : Prop :=
  0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
    A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
      (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2

theorem isKBFrameWithBounds_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) (A B₀ : ℝ) :
    IsKBFrameWithBounds b K x A B₀ =
      (0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
          (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2) := by rfl

@[simp, grind =] theorem isKBFrameWithBounds_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} :
    IsKBFrameWithBounds b K x A B₀ ↔
      0 < A ∧ A ≤ B₀ ∧ ∀ z : Z, Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
          (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2 := by rfl

/-- An `(A, B₀)`-$K$-$b$-frame with `K = ContinuousLinearMap.id 𝕜 Z` is an `(A, B₀)`-$b$-frame. -/
theorem isKBFrameWithBounds_id_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ} :
    IsKBFrameWithBounds b (ContinuousLinearMap.id 𝕜 Z) x A B₀ ↔ IsBFrameWithBounds b x A B₀ := by
  simp only [isKBFrameWithBounds_iff, isBFrameWithBounds_iff, adjoint_id, id_apply]

theorem IsKBFrameWithBounds.lower_pos {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) : 0 < A := by exact hx.1

theorem IsKBFrameWithBounds.le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) : A ≤ B₀ := by exact hx.2.1

theorem IsKBFrameWithBounds.upper_pos {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) : 0 < B₀ := by exact hx.1.trans_le hx.2.1

theorem IsKBFrameWithBounds.summable {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (z : Z) :
    Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) := by exact (hx.2.2 z).1

theorem IsKBFrameWithBounds.lower_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (z : Z) :
    A * ‖K.adjoint z‖ ^ 2 ≤ ∑' i, ‖bDual b z (x i)‖ ^ 2 := by exact (hx.2.2 z).2.1

theorem IsKBFrameWithBounds.le_upper {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (z : Z) :
    (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2 := by exact (hx.2.2 z).2.2

/-- Every `(A, B₀)`-$K$-$b$-frame is `B₀`-$b$-Besselian. -/
theorem IsKBFrameWithBounds.isBBesselWithBound {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) :
    IsBBesselWithBound b x B₀ :=
  ⟨hx.upper_pos.le, fun z ↦ ⟨hx.summable z, hx.le_upper z⟩⟩

/-- Every `(A, B₀)`-$K$-$b$-frame is `B₀`-$K$-$b$-Besselian. -/
theorem IsKBFrameWithBounds.isKBBesselWithBound {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) :
    IsKBBesselWithBound b K x B₀ := by exact hx.isBBesselWithBound

/-- An indexed family `x : ι → B` is a **$K$-$b$-frame** for `Z` `(K : Z →L[𝕜] Z)` if it admits
bounds `0 < A ≤ B₀`. -/
def IsKBFrame (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) : Prop :=
  ∃ A B₀ : ℝ, IsKBFrameWithBounds b K x A B₀

theorem isKBFrame_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) :
    IsKBFrame b K x = ∃ A B₀ : ℝ, IsKBFrameWithBounds b K x A B₀ := by rfl

@[simp, grind =] theorem isKBFrame_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B} :
    IsKBFrame b K x ↔ ∃ A B₀ : ℝ, IsKBFrameWithBounds b K x A B₀ := by rfl

/-- A $K$-$b$-frame with `K = ContinuousLinearMap.id 𝕜 Z` is a $b$-frame. -/
theorem isKBFrame_id_iff {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} :
    IsKBFrame b (ContinuousLinearMap.id 𝕜 Z) x ↔ IsBFrame b x := by
  simp only [isKBFrame_iff, isBFrame_iff, isKBFrameWithBounds_id_iff]

theorem IsKBFrameWithBounds.isKBFrame {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) : IsKBFrame b K x := ⟨A, B₀, hx⟩

/-- An **`A`-tight $K$-$b$-frame** is an `(A, A)`-$K$-$b$-frame. -/
def IsTightKBFrameWithBound (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) (A : ℝ) : Prop :=
  IsKBFrameWithBounds b K x A A

theorem isTightKBFrameWithBound_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) (A : ℝ) :
    IsTightKBFrameWithBound b K x A = IsKBFrameWithBounds b K x A A := by rfl

@[simp, grind =] theorem isTightKBFrameWithBound_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A : ℝ} :
    IsTightKBFrameWithBound b K x A ↔ IsKBFrameWithBounds b K x A A := by rfl

/-- A **tight $K$-$b$-frame** is an `A`-tight $K$-$b$-frame for some `A > 0`. -/
def IsTightKBFrame (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) : Prop :=
  ∃ A : ℝ, IsTightKBFrameWithBound b K x A

theorem isTightKBFrame_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) :
    IsTightKBFrame b K x = ∃ A : ℝ, IsTightKBFrameWithBound b K x A := by rfl

@[simp, grind =] theorem isTightKBFrame_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B} :
    IsTightKBFrame b K x ↔ ∃ A : ℝ, IsTightKBFrameWithBound b K x A := by rfl

theorem IsTightKBFrameWithBound.isTightKBFrame {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A : ℝ} (hx : IsTightKBFrameWithBound b K x A) : IsTightKBFrame b K x := ⟨A, hx⟩

/-- A **Parseval $K$-$b$-frame** is a `(1, 1)`-$K$-$b$-frame. -/
def IsParsevalKBFrame (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) : Prop :=
  IsKBFrameWithBounds b K x 1 1

theorem isParsevalKBFrame_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (x : ι → B) :
    IsParsevalKBFrame b K x = IsKBFrameWithBounds b K x 1 1 := by rfl

@[simp, grind =] theorem isParsevalKBFrame_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} :
    IsParsevalKBFrame b K x ↔ IsKBFrameWithBounds b K x 1 1 := by rfl

theorem IsParsevalKBFrame.isTightKBFrame {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    (hx : IsParsevalKBFrame b K x) : IsTightKBFrame b K x := ⟨1, hx⟩

/-- Subspace-restricted **`(A, B₀)`-$K$-$b$-frame on `W ≤ Z`**: `0 < A ≤ B₀` and every `z ∈ W`
satisfies the `(A, B₀)`-$K$-$b$-frame inequalities. -/
def IsKBFrameOnWithBounds (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (W : Submodule 𝕜 Z)
    (x : ι → B) (A B₀ : ℝ) : Prop :=
  0 < A ∧ A ≤ B₀ ∧ ∀ ⦃z : Z⦄, z ∈ W → Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
    A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
      (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2

theorem isKBFrameOnWithBounds_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (W : Submodule 𝕜 Z)
    (x : ι → B) (A B₀ : ℝ) :
    IsKBFrameOnWithBounds b K W x A B₀ =
      (0 < A ∧ A ≤ B₀ ∧ ∀ ⦃z : Z⦄, z ∈ W → Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
          (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2) := by rfl

@[simp, grind =] theorem isKBFrameOnWithBounds_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {W : Submodule 𝕜 Z} {x : ι → B} {A B₀ : ℝ} :
    IsKBFrameOnWithBounds b K W x A B₀ ↔
      0 < A ∧ A ≤ B₀ ∧ ∀ ⦃z : Z⦄, z ∈ W → Summable (fun i ↦ ‖bDual b z (x i)‖ ^ 2) ∧
        A * ‖K.adjoint z‖ ^ 2 ≤ (∑' i, ‖bDual b z (x i)‖ ^ 2) ∧
          (∑' i, ‖bDual b z (x i)‖ ^ 2) ≤ B₀ * ‖z‖ ^ 2 := by rfl

/-- Subspace `(A, B₀)`-$K$-$b$-frame bounds on `⊤` coincide with global `(A, B₀)`-$K$-$b$-frame
bounds. -/
theorem isKBFrameOnWithBounds_top_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} :
    IsKBFrameOnWithBounds b K ⊤ x A B₀ ↔ IsKBFrameWithBounds b K x A B₀ := by
  simp only [isKBFrameOnWithBounds_iff, isKBFrameWithBounds_iff, Submodule.mem_top,
    forall_true_left]

theorem IsKBFrameWithBounds.isKBFrameOnWithBounds {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (W : Submodule 𝕜 Z) :
    IsKBFrameOnWithBounds b K W x A B₀ :=
  ⟨hx.1, hx.2.1, fun z _ ↦ hx.2.2 z⟩

/-- Subspace-restricted **$K$-$b$-frame on `W ≤ Z`**. -/
def IsKBFrameOn (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (W : Submodule 𝕜 Z) (x : ι → B) : Prop :=
  ∃ A B₀ : ℝ, IsKBFrameOnWithBounds b K W x A B₀

theorem isKBFrameOn_def (b : H →L[𝕜] B →L[𝕜] Z) (K : Z →L[𝕜] Z) (W : Submodule 𝕜 Z) (x : ι → B) :
    IsKBFrameOn b K W x = ∃ A B₀ : ℝ, IsKBFrameOnWithBounds b K W x A B₀ := by rfl

@[simp, grind =] theorem isKBFrameOn_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {W : Submodule 𝕜 Z} {x : ι → B} :
    IsKBFrameOn b K W x ↔ ∃ A B₀ : ℝ, IsKBFrameOnWithBounds b K W x A B₀ := by rfl

/-- Subspace $K$-$b$-frame property on `⊤` coincides with the global $K$-$b$-frame property. -/
theorem isKBFrameOn_top_iff {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B} :
    IsKBFrameOn b K ⊤ x ↔ IsKBFrame b K x := by
  simp only [isKBFrameOn_iff, isKBFrame_iff, isKBFrameOnWithBounds_top_iff]

theorem IsKBFrameOnWithBounds.isKBFrameOn {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {W : Submodule 𝕜 Z} {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameOnWithBounds b K W x A B₀) :
    IsKBFrameOn b K W x := ⟨A, B₀, hx⟩

end FramePredicates

section BAdjointPredicates

variable {𝕜 H B Z : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- A bounded operator `V : Z →L[𝕜] Z` is a **$b$-adjoint** of `U : B →L[𝕜] B` on `B` if
`bDual b (V z) x = bDual b z (U x)` for all `x : B` and `z : Z`. -/
def IsBAdjoint (b : H →L[𝕜] B →L[𝕜] Z) (U : B →L[𝕜] B) (V : Z →L[𝕜] Z) : Prop :=
  ∀ (x : B) (z : Z), bDual b (V z) x = bDual b z (U x)

theorem isBAdjoint_def (b : H →L[𝕜] B →L[𝕜] Z) (U : B →L[𝕜] B) (V : Z →L[𝕜] Z) :
    IsBAdjoint b U V = ∀ (x : B) (z : Z), bDual b (V z) x = bDual b z (U x) := by rfl

@[simp, grind =] theorem isBAdjoint_iff {b : H →L[𝕜] B →L[𝕜] Z} {U : B →L[𝕜] B} {V : Z →L[𝕜] Z} :
    IsBAdjoint b U V ↔ ∀ (x : B) (z : Z), bDual b (V z) x = bDual b z (U x) := by rfl

/-- A bounded operator `V : Z →L[𝕜] Z` is a **$b$-adjoint** of `U : X →L[𝕜] X` on a submodule
`X : Submodule 𝕜 B` if `bDual b (V z) (x : B) = bDual b z (U x : B)` for all `x : X` and `z : Z`. -/
def IsBAdjointOn (b : H →L[𝕜] B →L[𝕜] Z) (X : Submodule 𝕜 B) (U : X →L[𝕜] X)
    (V : Z →L[𝕜] Z) : Prop :=
  ∀ (x : X) (z : Z), bDual b (V z) (x : B) = bDual b z (U x : B)

theorem isBAdjointOn_def (b : H →L[𝕜] B →L[𝕜] Z) (X : Submodule 𝕜 B) (U : X →L[𝕜] X)
    (V : Z →L[𝕜] Z) :
    IsBAdjointOn b X U V = ∀ (x : X) (z : Z), bDual b (V z) (x : B) = bDual b z (U x : B) := by rfl

@[simp, grind =] theorem isBAdjointOn_iff {b : H →L[𝕜] B →L[𝕜] Z} {X : Submodule 𝕜 B}
    {U : X →L[𝕜] X} {V : Z →L[𝕜] Z} :
    IsBAdjointOn b X U V ↔ ∀ (x : X) (z : Z), bDual b (V z) (x : B) = bDual b z (U x : B) := by rfl

end BAdjointPredicates

end Papers.arxiv_2303_16057
