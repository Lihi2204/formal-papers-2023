/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, "Integral Operator Frames on
Hilbert C*-modules", arXiv:2301.07217 (v1), https://arxiv.org/abs/2301.07217v1. Original paper
copyright (c) 2023 Hatim Labrigui, Mohamed Rossafi, Abdeslam Touri, and Nadia Assila, licensed
under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
Section 5 at https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
statements and proofs translated and formalized in Lean 4; no endorsement by or affiliation with
the original authors or copyright holders is implied. See README.md. -/

public import PaperLib.Analysis.HilbertCStarModule.AdjointableRange
public import PaperLib.Analysis.HilbertCStarModule.L2Space
public import Mathlib.Analysis.Normed.Ring.Units

import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Section 1 Preliminaries: Hilbert `C*`-Module Frames, Operator Range Criteria, and Hille's Theorem

This module formalizes Section 1 (`\section{Introduction and preliminaries}`) of Labrigui,
Rossafi, Touri, and Assila, *Integral Operator Frames on Hilbert C*-modules*
(`arXiv:2301.07217v1`, `main.tex`), lines 56–141, on canonical
Mathlib and `PaperLib.Analysis.HilbertCStarModule` carriers.

Throughout, `CStarModule A E` uses Mathlib's right `A`-linear inner product convention
`⟪x, a • y⟫_A = a * ⟪x, y⟫_A`, so the discrete rank-one quadratic term corresponding to
`\langle x, x_i \rangle_{\mathcal{A}} \langle x_i, x \rangle_{\mathcal{A}}` is
`⟪x i, v⟫_A * ⟪v, x i⟫_A`.

## Main declarations

* `Papers.arxiv_2301_07217.IsLeftInverse`, `Papers.arxiv_2301_07217.IsRightInverse`,
  `Papers.arxiv_2301_07217.IsTwoSidedInverse`: left, right, and two-sided inverses in
  `CStarModule.AdjointableEnd A H`.
* `Papers.arxiv_2301_07217.IsDiscreteBesselWithBound`,
  `Papers.arxiv_2301_07217.IsDiscreteBessel`,
  `Papers.arxiv_2301_07217.IsDiscreteFrameWithBounds`,
  `Papers.arxiv_2301_07217.IsDiscreteFrame`,
  `Papers.arxiv_2301_07217.IsTightDiscreteFrameWithBound`,
  `Papers.arxiv_2301_07217.IsTightDiscreteFrame`,
  `Papers.arxiv_2301_07217.IsParsevalDiscreteFrame`,
  `Papers.arxiv_2301_07217.IsDiscreteKFrameWithBounds`,
  `Papers.arxiv_2301_07217.IsDiscreteKFrame`.
* `Papers.arxiv_2301_07217.adjointable_inner_self_le`,
  `Papers.arxiv_2301_07217.erratum_lemma_sb_norm_not_surjective`,
  `Papers.arxiv_2301_07217.erratum_lemma_sb_surjective_not_boundedBelow`,
  `Papers.arxiv_2301_07217.repaired_lemma_sb_surjective_adjoint_tfae`,
  `Papers.arxiv_2301_07217.repaired_lemma_sb_selfAdjoint_tfae`,
  `Papers.arxiv_2301_07217.adjointable_range_subset_range_iff`,
  `Papers.arxiv_2301_07217.isUnit_symm_comp_self_and_bounds`,
  `Papers.arxiv_2301_07217.isUnit_comp_symm_and_bounds`,
  `Papers.arxiv_2301_07217.integral_comp_continuousLinearMap`,
  `Papers.arxiv_2301_07217.isUnit_of_norm_one_sub_lt_one`.

## Source correspondence

* Left/right/two-sided inverses (`main.tex` L64–66): `IsLeftInverse`, `IsRightInverse`,
  `IsTwoSidedInverse`.
* `l^2(\Omega, \mathcal{H})` (`main.tex` L68–75): `CStarModule.L2CStarModule A H μ`.
* Hilbert `C*`-modules (`main.tex` Def 1.1, L79–86): `CStarModule A H`.
* Discrete frames and Bessel sequences (`main.tex` Def 1.2, , L92–99):
  `IsDiscreteFrameWithBounds`, `IsDiscreteBesselWithBound`, `IsTightDiscreteFrameWithBound`,
  `IsParsevalDiscreteFrame`.
* Discrete `K`-frames (`main.tex` Def 1.3, , L101–106):
  `IsDiscreteKFrameWithBounds`, `IsDiscreteKFrame`.
* `main.tex` Lemma 1.4 (, L108–110): `adjointable_inner_self_le`.
* `main.tex` Lemma 1.5 (, L111–118): disproved in `erratum_lemma_sb_norm_not_surjective`
  and `erratum_lemma_sb_surjective_not_boundedBelow`; repaired in
  `repaired_lemma_sb_surjective_adjoint_tfae` and `repaired_lemma_sb_selfAdjoint_tfae`.
* `main.tex` Lemma 1.6 (, L119–125): `adjointable_range_subset_range_iff`.
* `main.tex` Lemma 1.7 (, L126–132): `isUnit_symm_comp_self_and_bounds`,
  `isUnit_comp_symm_and_bounds`.
* `main.tex` Lemma 1.8 (, L133–138): `integral_comp_continuousLinearMap`.
* `main.tex` Theorem 1.9 (, L139–141): `isUnit_of_norm_one_sub_lt_one`.

## Formalization Notes

* Lemma 1.5 (, `main.tex` L111–118) asserts equivalence between surjectivity of `T` and
  two-sided norm / inner-product bounds for arbitrary `T : AdjointableMap A H K`. Both directions
  fail for non-self-adjoint maps (`embedFirstC2`, `projFirstC2`); the valid equivalence requires
  surjectivity of `T.adjoint` (or `IsSelfAdjoint T`). See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2301_07217

open scoped InnerProductSpace ComplexOrder CStarAlgebra
open CStarModule MeasureTheory

/-! ### Left, Right, and Two-Sided Inverses in `AdjointableEnd` -/

section Inverses

variable {A H : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

/-- `T` is a left inverse of `K` in `AdjointableEnd A H` if `T * K = 1`. -/
def IsLeftInverse (T K : AdjointableEnd A H) : Prop := T * K = 1

/-- `T` is a right inverse of `K` in `AdjointableEnd A H` if `K * T = 1`. -/
def IsRightInverse (T K : AdjointableEnd A H) : Prop := K * T = 1

/-- `T` and `K` are two-sided inverses of each other in `AdjointableEnd A H` if
`K * T = 1` and `T * K = 1`. -/
def IsTwoSidedInverse (T K : AdjointableEnd A H) : Prop := K * T = 1 ∧ T * K = 1

lemma isLeftInverse_def (T K : AdjointableEnd A H) :
    IsLeftInverse T K = (T * K = 1) := rfl

lemma isRightInverse_def (T K : AdjointableEnd A H) :
    IsRightInverse T K = (K * T = 1) := rfl

lemma isTwoSidedInverse_def (T K : AdjointableEnd A H) :
    IsTwoSidedInverse T K = (K * T = 1 ∧ T * K = 1) := rfl

@[simp, grind =] lemma isLeftInverse_iff {T K : AdjointableEnd A H} :
    IsLeftInverse T K ↔ T * K = 1 := Iff.rfl

@[simp, grind =] lemma isRightInverse_iff {T K : AdjointableEnd A H} :
    IsRightInverse T K ↔ K * T = 1 := Iff.rfl

@[simp, grind =] lemma isTwoSidedInverse_iff {T K : AdjointableEnd A H} :
    IsTwoSidedInverse T K ↔ K * T = 1 ∧ T * K = 1 := Iff.rfl

/-- `T` is a left inverse of `K` if and only if `K` is a right inverse of `T`. -/
theorem isLeftInverse_iff_rightInverse (T K : AdjointableEnd A H) :
    IsLeftInverse T K ↔ IsRightInverse K T := Iff.rfl

/-- An operator `K` admits a two-sided inverse `T` if and only if `K` is a unit in
`AdjointableEnd A H`. -/
theorem exists_isTwoSidedInverse_iff_isUnit (K : AdjointableEnd A H) :
    (∃ T : AdjointableEnd A H, IsTwoSidedInverse T K) ↔ IsUnit K := by
  refine ⟨fun ⟨T, hKT, hTK⟩ ↦ isUnit_iff_exists.mpr ⟨T, hKT, hTK⟩, fun hu ↦ ?_⟩
  exact ⟨(↑hu.unit⁻¹ : AdjointableEnd A H), hu.mul_val_inv, hu.val_inv_mul⟩

end Inverses

/-! ### Discrete Frames, Tight/Parseval Frames, and `K`-Frames in Hilbert `C*`-Modules -/

section DiscreteFrames

variable (A : Type*) {H ι : Type*} [CStarAlgebra A] [PartialOrder A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H]

/-- `x : ι → H` is a discrete Bessel sequence in `H` with Bessel bound `B > 0` when the
rank-one series `∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A` is summable in `A` and bounded above by
`B • ⟪v, v⟫_A` for every `v : H`. -/
def IsDiscreteBesselWithBound (x : ι → H) (B : ℝ) : Prop :=
  0 < B ∧ ∀ v : H, Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
    (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A

/-- `x : ι → H` is a discrete Bessel sequence for `H`. -/
def IsDiscreteBessel (x : ι → H) : Prop :=
  ∃ B : ℝ, IsDiscreteBesselWithBound A x B

/-- `x : ι → H` is a discrete frame for `H` with frame bounds `A₀, B > 0`. -/
def IsDiscreteFrameWithBounds (x : ι → H) (A₀ B : ℝ) : Prop :=
  0 < A₀ ∧ 0 < B ∧ ∀ v : H, Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
    A₀ • ⟪v, v⟫_A ≤ (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
    (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A

/-- `x : ι → H` is a discrete frame for `H`. -/
def IsDiscreteFrame (x : ι → H) : Prop :=
  ∃ A₀ B : ℝ, IsDiscreteFrameWithBounds A x A₀ B

/-- `x : ι → H` is a `lam`-tight discrete frame (`lam > 0`). -/
def IsTightDiscreteFrameWithBound (x : ι → H) (lam : ℝ) : Prop :=
  0 < lam ∧ ∀ v : H, Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
    (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) = lam • ⟪v, v⟫_A

/-- `x : ι → H` is a tight discrete frame for `H`. -/
def IsTightDiscreteFrame (x : ι → H) : Prop :=
  ∃ lam : ℝ, IsTightDiscreteFrameWithBound A x lam

/-- `x : ι → H` is a normalized tight (Parseval) discrete frame for `H`. -/
def IsParsevalDiscreteFrame (x : ι → H) : Prop :=
  IsTightDiscreteFrameWithBound A x 1

/-- `x : ι → H` is a discrete `K`-frame for `H` with bounds `A₀, B > 0`. -/
def IsDiscreteKFrameWithBounds (K : AdjointableEnd A H) (x : ι → H) (A₀ B : ℝ) : Prop :=
  0 < A₀ ∧ 0 < B ∧ ∀ v : H, Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
    A₀ • ⟪K.adjoint v, K.adjoint v⟫_A ≤ (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
    (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A

/-- `x : ι → H` is a discrete `K`-frame for `H`. -/
def IsDiscreteKFrame (K : AdjointableEnd A H) (x : ι → H) : Prop :=
  ∃ A₀ B : ℝ, IsDiscreteKFrameWithBounds A K x A₀ B

lemma isDiscreteBesselWithBound_def (x : ι → H) (B : ℝ) :
    IsDiscreteBesselWithBound A x B = (0 < B ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A) := rfl

lemma isDiscreteBessel_def (x : ι → H) :
    IsDiscreteBessel A x = (∃ B : ℝ, IsDiscreteBesselWithBound A x B) := rfl

lemma isDiscreteFrameWithBounds_def (x : ι → H) (A₀ B : ℝ) :
    IsDiscreteFrameWithBounds A x A₀ B = (0 < A₀ ∧ 0 < B ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      A₀ • ⟪v, v⟫_A ≤ (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A) := rfl

lemma isDiscreteFrame_def (x : ι → H) :
    IsDiscreteFrame A x = (∃ A₀ B : ℝ, IsDiscreteFrameWithBounds A x A₀ B) := rfl

lemma isTightDiscreteFrameWithBound_def (x : ι → H) (lam : ℝ) :
    IsTightDiscreteFrameWithBound A x lam = (0 < lam ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) = lam • ⟪v, v⟫_A) := rfl

lemma isTightDiscreteFrame_def (x : ι → H) :
    IsTightDiscreteFrame A x = (∃ lam : ℝ, IsTightDiscreteFrameWithBound A x lam) := rfl

lemma isParsevalDiscreteFrame_def (x : ι → H) :
    IsParsevalDiscreteFrame A x = IsTightDiscreteFrameWithBound A x 1 := rfl

lemma isDiscreteKFrameWithBounds_def (K : AdjointableEnd A H) (x : ι → H) (A₀ B : ℝ) :
    IsDiscreteKFrameWithBounds A K x A₀ B = (0 < A₀ ∧ 0 < B ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      A₀ • ⟪K.adjoint v, K.adjoint v⟫_A ≤ (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A) := rfl

lemma isDiscreteKFrame_def (K : AdjointableEnd A H) (x : ι → H) :
    IsDiscreteKFrame A K x = (∃ A₀ B : ℝ, IsDiscreteKFrameWithBounds A K x A₀ B) := rfl

@[simp, grind =] lemma isDiscreteBesselWithBound_iff {x : ι → H} {B : ℝ} :
    IsDiscreteBesselWithBound A x B ↔ 0 < B ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A := Iff.rfl

@[simp, grind =] lemma isDiscreteBessel_iff {x : ι → H} :
    IsDiscreteBessel A x ↔ ∃ B : ℝ, IsDiscreteBesselWithBound A x B := Iff.rfl

@[simp, grind =] lemma isDiscreteFrameWithBounds_iff {x : ι → H} {A₀ B : ℝ} :
    IsDiscreteFrameWithBounds A x A₀ B ↔ 0 < A₀ ∧ 0 < B ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      A₀ • ⟪v, v⟫_A ≤ (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A := Iff.rfl

@[simp, grind =] lemma isDiscreteFrame_iff {x : ι → H} :
    IsDiscreteFrame A x ↔ ∃ A₀ B : ℝ, IsDiscreteFrameWithBounds A x A₀ B := Iff.rfl

@[simp, grind =] lemma isTightDiscreteFrameWithBound_iff {x : ι → H} {lam : ℝ} :
    IsTightDiscreteFrameWithBound A x lam ↔ 0 < lam ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) = lam • ⟪v, v⟫_A := Iff.rfl

@[simp, grind =] lemma isTightDiscreteFrame_iff {x : ι → H} :
    IsTightDiscreteFrame A x ↔ ∃ lam : ℝ, IsTightDiscreteFrameWithBound A x lam := Iff.rfl

@[simp, grind =] lemma isParsevalDiscreteFrame_iff {x : ι → H} :
    IsParsevalDiscreteFrame A x ↔ IsTightDiscreteFrameWithBound A x 1 := Iff.rfl

@[simp, grind =] lemma isDiscreteKFrameWithBounds_iff {K : AdjointableEnd A H} {x : ι → H}
    {A₀ B : ℝ} :
    IsDiscreteKFrameWithBounds A K x A₀ B ↔ 0 < A₀ ∧ 0 < B ∧ ∀ v : H,
      Summable (fun i ↦ ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      A₀ • ⟪K.adjoint v, K.adjoint v⟫_A ≤ (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ∧
      (∑' i, ⟪x i, v⟫_A * ⟪v, x i⟫_A) ≤ B • ⟪v, v⟫_A := Iff.rfl

@[simp, grind =] lemma isDiscreteKFrame_iff {K : AdjointableEnd A H} {x : ι → H} :
    IsDiscreteKFrame A K x ↔ ∃ A₀ B : ℝ, IsDiscreteKFrameWithBounds A K x A₀ B := Iff.rfl

variable {A}

/-- Every discrete frame with bounds `A₀, B` is a discrete Bessel sequence with bound `B`. -/
theorem IsDiscreteFrameWithBounds.isDiscreteBesselWithBound {x : ι → H} {A₀ B : ℝ}
    (hx : IsDiscreteFrameWithBounds A x A₀ B) : IsDiscreteBesselWithBound A x B :=
  ⟨hx.2.1, fun v ↦ ⟨(hx.2.2 v).1, (hx.2.2 v).2.2⟩⟩

/-- Every `lam`-tight discrete frame is a discrete frame with bounds `lam, lam`. -/
theorem IsTightDiscreteFrameWithBound.isDiscreteFrameWithBounds {x : ι → H} {lam : ℝ}
    (hx : IsTightDiscreteFrameWithBound A x lam) : IsDiscreteFrameWithBounds A x lam lam :=
  ⟨hx.1, hx.1, fun v ↦ ⟨(hx.2 v).1, (hx.2 v).2.symm.le, (hx.2 v).2.le⟩⟩

/-- Every discrete frame is a discrete `K`-frame for `K = 1` with the same bounds. -/
theorem IsDiscreteFrameWithBounds.isDiscreteKFrameWithBounds_one {x : ι → H} {A₀ B : ℝ}
    (hx : IsDiscreteFrameWithBounds A x A₀ B) :
    IsDiscreteKFrameWithBounds A (1 : AdjointableEnd A H) x A₀ B := by
  refine ⟨hx.1, hx.2.1, fun v ↦ ?_⟩
  obtain ⟨hsum, hlo, hhi⟩ := hx.2.2 v
  exact ⟨hsum, by simpa using hlo, hhi⟩

/-- Non-vacuity witness: the standard orthonormal basis on `EuclideanSpace ℂ (Fin 2)` over `ℂ`
is a Parseval discrete frame (hence a discrete frame and `1`-frame). -/
theorem discreteFrame_euclideanC2_witness :
    let e : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
      fun i ↦ (WithLp.equiv 2 (Fin 2 → ℂ)).symm (Pi.single i 1)
    IsParsevalDiscreteFrame ℂ e ∧ IsDiscreteFrame ℂ e ∧
      IsDiscreteKFrame ℂ (1 : AdjointableEnd ℂ (EuclideanSpace ℂ (Fin 2))) e := by
  let e : Fin 2 → EuclideanSpace ℂ (Fin 2) :=
    fun i ↦ (WithLp.equiv 2 (Fin 2 → ℂ)).symm (Pi.single i 1)
  have htight : IsTightDiscreteFrameWithBound ℂ e 1 := by
    refine ⟨one_pos, fun v ↦ ⟨Summable.of_finite, ?_⟩⟩
    rw [tsum_fintype, one_smul, Fin.sum_univ_two]
    have h0 : ⟪e 0, v⟫_ℂ = v.ofLp 0 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e]
    have h1 : ⟪e 1, v⟫_ℂ = v.ofLp 1 := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [e]
    have hv0 : ⟪v, e 0⟫_ℂ = star (v.ofLp 0) := by
      rw [← star_inner, h0]
    have hv1 : ⟪v, e 1⟫_ℂ = star (v.ofLp 1) := by
      rw [← star_inner, h1]
    have hvv : ⟪v, v⟫_ℂ = v.ofLp 0 * star (v.ofLp 0) + v.ofLp 1 * star (v.ofLp 1) := by
      rw [PiLp.inner_apply, Fin.sum_univ_two]
      simp [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [h0, h1, hv0, hv1, hvv]
  refine ⟨htight, ⟨1, 1, IsTightDiscreteFrameWithBound.isDiscreteFrameWithBounds htight⟩,
    ⟨1, 1, (IsTightDiscreteFrameWithBound.isDiscreteFrameWithBounds
      htight).isDiscreteKFrameWithBounds_one⟩⟩

end DiscreteFrames

/-! ### Section 1 Operator Lemmas (`l1`, `sb`, `l2`, `l3`, `l4`, `t0`) -/

section PreliminaryLemmas

variable {A H K : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A]
  [NormedAddCommGroup H] [NormedSpace ℂ H] [SMul A H] [CStarModule A H] [CompleteSpace H]
  [NormedAddCommGroup K] [NormedSpace ℂ K] [SMul A K] [CStarModule A K] [CompleteSpace K]

omit [CompleteSpace K] in
/-- For any adjointable endomorphism `T : AdjointableEnd A H` and `x : H`,
`⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A`. -/
theorem adjointable_inner_self_le (T : AdjointableEnd A H) (x : H) :
    ⟪T x, T x⟫_A ≤ ‖T‖ ^ 2 • ⟪x, x⟫_A :=
  T.inner_map_self_le x

/-- Counterexample showing two-sided norm and `ℂ`-inner-product bounds do not imply surjectivity:
the canonical isometric inclusion `embedFirstC2` from `ℂ` into `EuclideanSpace ℂ (Fin 2)` satisfies
two-sided norm and `ℂ`-inner-product bounds with constant `1`, yet is not surjective. -/
theorem erratum_lemma_sb_norm_not_surjective :
    (∀ z : ℂ, 1 * ‖z‖ ≤ ‖embedFirstC2 z‖ ∧ ‖embedFirstC2 z‖ ≤ 1 * ‖z‖) ∧
      (∀ z : ℂ, (1 : ℝ) • ⟪z, z⟫_ℂ ≤ ⟪embedFirstC2 z, embedFirstC2 z⟫_ℂ ∧
        ⟪embedFirstC2 z, embedFirstC2 z⟫_ℂ ≤ (1 : ℝ) • ⟪z, z⟫_ℂ) ∧
      ¬ Function.Surjective embedFirstC2 := by
  refine ⟨not_surjective_of_twoSided_norm_bounds_witness.1, fun z ↦ ?_,
    not_surjective_of_twoSided_norm_bounds_witness.2⟩
  have hinner : ⟪embedFirstC2 z, embedFirstC2 z⟫_ℂ = ⟪z, z⟫_ℂ := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [embedFirstC2_apply]
  rw [hinner, one_smul]
  exact ⟨le_rfl, le_rfl⟩

/-- Counterexample showing surjectivity does not imply lower norm or `ℂ`-inner-product bounds:
the coordinate projection `projFirstC2` from `EuclideanSpace ℂ (Fin 2)` onto `ℂ` is surjective,
yet fails both two-sided norm bounds and two-sided `ℂ`-inner-product bounds. -/
theorem erratum_lemma_sb_surjective_not_boundedBelow :
    Function.Surjective projFirstC2 ∧
      (¬ ∃ m : ℝ, 0 < m ∧ ∀ v : EuclideanSpace ℂ (Fin 2), m * ‖v‖ ≤ ‖projFirstC2 v‖) ∧
      (¬ ∃ m' : ℝ, 0 < m' ∧
        ∀ v : EuclideanSpace ℂ (Fin 2), m' • ⟪v, v⟫_ℂ ≤ ⟪projFirstC2 v, projFirstC2 v⟫_ℂ) := by
  refine ⟨not_boundedBelow_of_surjective_witness.1,
    not_boundedBelow_of_surjective_witness.2, fun ⟨m', hm', hbound⟩ ↦ ?_⟩
  let v : EuclideanSpace ℂ (Fin 2) := (WithLp.equiv 2 (Fin 2 → ℂ)).symm ![0, 1]
  have hvv : ⟪v, v⟫_ℂ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [v]
  have hpv : projFirstC2 v = 0 := by simp [v]
  have hle := hbound v
  rw [hvv, hpv, _root_.inner_zero_left, Complex.real_smul, mul_one, Complex.le_def] at hle
  simp only [Complex.zero_re, Complex.ofReal_re] at hle
  linarith

/-- For any adjointable map `T : AdjointableMap A H K` between complete Hilbert `C*`-modules,
surjectivity of `T.adjoint` is equivalent to two-sided norm bounds and to two-sided
`A`-inner-product bounds for `T`. -/
theorem repaired_lemma_sb_surjective_adjoint_tfae (T : AdjointableMap A H K) :
    List.TFAE
      [ Function.Surjective T.adjoint,
        ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : H, m * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ M * ‖x‖,
        ∃ m' M' : ℝ, 0 < m' ∧ 0 < M' ∧
          ∀ x : H, m' • ⟪x, x⟫_A ≤ ⟪T x, T x⟫_A ∧ ⟪T x, T x⟫_A ≤ M' • ⟪x, x⟫_A ] :=
  AdjointableMap.surjective_adjoint_tfae T

omit [CompleteSpace K] in
/-- When `T : AdjointableEnd A H` is self-adjoint, surjectivity of `T` itself is equivalent to
two-sided norm and `A`-inner-product bounds. -/
theorem repaired_lemma_sb_selfAdjoint_tfae {T : AdjointableEnd A H} (hsa : IsSelfAdjoint T) :
    List.TFAE
      [ Function.Surjective T,
        ∃ m M : ℝ, 0 < m ∧ 0 < M ∧ ∀ x : H, m * ‖x‖ ≤ ‖T x‖ ∧ ‖T x‖ ≤ M * ‖x‖,
        ∃ m' M' : ℝ, 0 < m' ∧ 0 < M' ∧
          ∀ x : H, m' • ⟪x, x⟫_A ≤ ⟪T x, T x⟫_A ∧ ⟪T x, T x⟫_A ≤ M' • ⟪x, x⟫_A ] :=
  AdjointableEnd.surjective_tfae_of_isSelfAdjoint hsa

open scoped AdjointableEnd in
omit [CompleteSpace K] in
/-- Douglas factorization criterion: if `S : AdjointableEnd A H` has closed range and
`T : AdjointableEnd A H`, then `Set.range T ⊆ Set.range S` if and only if
`T * star T ≤ algebraMap ℝ (AdjointableEnd A H) lam * (S * star S)` for some `lam > 0`. -/
theorem adjointable_range_subset_range_iff (S : AdjointableEnd A H)
    (hclosed : IsClosed (Set.range S)) (T : AdjointableEnd A H) :
    Set.range T ⊆ Set.range S ↔
      ∃ lam : ℝ, 0 < lam ∧
        T * star T ≤ algebraMap ℝ (AdjointableEnd A H) lam * (S * star S) :=
  AdjointableMap.range_subset_range_iff_exists_mul_le S hclosed T

open scoped AdjointableEnd in
/-- If `T : AdjointableMap A H K` is injective and has closed range, then
`T.symm.comp T : AdjointableEnd A H` is a unit satisfying the two-sided spectral-order bounds
`‖(T^* T)⁻¹‖⁻¹ ≤ T^* T ≤ ‖T‖ ^ 2`. -/
theorem isUnit_symm_comp_self_and_bounds (T : AdjointableMap A H K)
    (hinj : Function.Injective T) (hclosed : IsClosed (Set.range T)) :
    ∃ hu : IsUnit (T.symm.comp T : AdjointableEnd A H),
      algebraMap ℝ (AdjointableEnd A H) (‖(↑hu.unit⁻¹ : AdjointableEnd A H)‖⁻¹) ≤
          (T.symm.comp T : AdjointableEnd A H) ∧
        (T.symm.comp T : AdjointableEnd A H) ≤ algebraMap ℝ (AdjointableEnd A H) (‖T‖ ^ 2) :=
  let hu := T.isUnit_symm_comp_self_of_injective_isClosed_range hinj hclosed
  ⟨hu, T.symm_comp_self_bounds_of_isUnit hu⟩

open scoped AdjointableEnd in
/-- If `T : AdjointableMap A H K` is surjective, then `T.comp T.symm : AdjointableEnd A K` is a
unit satisfying `‖(T T^*)⁻¹‖⁻¹ ≤ T T^* ≤ ‖T‖ ^ 2`. -/
theorem isUnit_comp_symm_and_bounds (T : AdjointableMap A H K)
    (hsurj : Function.Surjective T) :
    ∃ hu : IsUnit (T.comp T.symm : AdjointableEnd A K),
      algebraMap ℝ (AdjointableEnd A K) (‖(↑hu.unit⁻¹ : AdjointableEnd A K)‖⁻¹) ≤
          (T.comp T.symm : AdjointableEnd A K) ∧
        (T.comp T.symm : AdjointableEnd A K) ≤ algebraMap ℝ (AdjointableEnd A K) (‖T‖ ^ 2) :=
  let hu := T.isUnit_comp_symm_of_surjective hsurj
  ⟨hu, T.comp_symm_bounds_of_isUnit hu⟩

end PreliminaryLemmas

section BanachTools

/-- Hille's theorem: any continuous `ℂ`-linear operator `lam : X →L[ℂ] Y` between complex Banach
spaces commutes with the Bochner integral of an integrable function `f : Ω → X`. -/
theorem integral_comp_continuousLinearMap {Ω X Y : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℂ Y] [CompleteSpace Y]
    (lam : X →L[ℂ] Y) {f : Ω → X} (hf : Integrable f μ) :
    lam (∫ ω, f ω ∂μ) = ∫ ω, lam (f ω) ∂μ :=
  (lam.integral_comp_comm hf).symm

/-- Neumann-series invertibility criterion: if `U : X →L[ℂ] X` is a bounded linear operator on a
complex Banach space `X` with `‖1 - U‖ < 1`, then `U` is invertible in `X →L[ℂ] X`. -/
theorem isUnit_of_norm_one_sub_lt_one {X : Type*} [NormedAddCommGroup X] [NormedSpace ℂ X]
    [CompleteSpace X] {U : X →L[ℂ] X} (h : ‖(1 : X →L[ℂ] X) - U‖ < 1) :
    IsUnit U := by
  have hu := (Units.oneSub ((1 : X →L[ℂ] X) - U) h).isUnit
  simpa [sub_sub_cancel] using hu

end BanachTools

end Papers.arxiv_2301_07217
