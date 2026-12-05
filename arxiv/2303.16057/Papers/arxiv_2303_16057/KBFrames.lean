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

public import PaperLib.Analysis.GeneralizedFrame.Operators
public import Papers.arxiv_2303_16057.FramePredicates

/-!
# $K$-$b$-Analysis, $K$-$b$-Synthesis, and $K$-$b$-Frame Operators

This module formalizes Section 2.1–2.2 (`main.tex` lines 509–605) of Chaimae Mezzat, Samir Kabbaj,
and Abdelkarim Bourouihia, *"$K$-$b$-frames for Hilbert spaces and the $b$-adjoint operator"*
(`arXiv:2303.16057`), under standard Lean axioms.

Over an `RCLike` scalar field `𝕜`, complete Hilbert spaces `H` and `Z`, a normed space `B`, and an
index type `ι`, it constructs the $K$-$b$-analysis operator (`bAnalysisCLM`), the $K$-$b$-synthesis
operator (`bSynthesisCLM`), and the $K$-$b$-frame operator (`bFrameCLM`), establishing the Bessel
synthesis characterization (`eq_bSynthesisCLM_and_adjoint_apply`,
`isKBBesselWithBound_iff_exists_synthesisCLM`), self-adjointness, positivity, and Loewner order
bounds (`(A : 𝕜) • (K ∘L K.adjoint) ≤ bFrameCLM b x ≤ (B₀ : 𝕜) • id`), closed-range Moore–Penrose
coercivity (`IsKBFrameWithBounds.le_norm_bFrameCLM_of_mem_range`), topological linear isomorphisms
and automorphisms (`bFrameRangeEquiv`, `bFrameSubmoduleEquiv`, `bFrameEquiv`) with two-sided
inverse norm bounds and unconditional series reconstruction (`hasSum_bFrameRangeEquiv_symm`,
`hasSum_bFrameSubmoduleEquiv_symm_left`, `hasSum_bFrameSubmoduleEquiv_symm_right`,
`hasSum_bFrameEquiv_symm_left`, `hasSum_bFrameEquiv_symm_right`), and counterexamples on
`lp (fun _ : ℕ ↦ ℂ) 2` and `EuclideanSpace ℝ (Fin 2)`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

/-! ### $K$-$b$-analysis, $K$-$b$-synthesis, and $K$-$b$-frame operators -/

section Operators

/-- The Hilbert space `ℓ²(ι; H)` of square-summable `H`-valued families. -/
abbrev bL2Seq (ι H : Type*) [NormedAddCommGroup H] := lp (fun _ : ι ↦ H) 2

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- The **$K$-$b$-analysis operator** `T^* : Z →L[𝕜] lp (fun _ : ι ↦ H) 2` sending `z` to
`i ↦ bDual b z (x i)` when `x` is $b$-Besselian (and `0` otherwise). -/
def bAnalysisCLM (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Z →L[𝕜] bL2Seq ι H :=
  InnerProductSpace.gAnalysisCLM (bOperatorFamily b x)

theorem bAnalysisCLM_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    bAnalysisCLM b x = InnerProductSpace.gAnalysisCLM (bOperatorFamily b x) := by rfl

/-- Coordinate evaluation `(bAnalysisCLM b x z) i = bDual b z (x i)` for a $b$-Bessel family `x`. -/
@[simp, grind =]
theorem bAnalysisCLM_apply {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBBessel b x)
    (z : Z) (i : ι) :
    (bAnalysisCLM b x z : ι → H) i = bDual b z (x i) := by
  rw [bAnalysisCLM_def, InnerProductSpace.gAnalysisCLM_apply (isBBessel_iff_isGBessel.mp hx),
    bOperatorFamily_apply]

/-- Outside the $b$-Bessel regime, `bAnalysisCLM b x` vanishes identically. -/
theorem bAnalysisCLM_of_not_isBBessel {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : ¬ IsBBessel b x) :
    bAnalysisCLM b x = 0 := by
  rw [bAnalysisCLM_def]
  exact InnerProductSpace.gAnalysisCLM_of_not_isGBessel (hx ∘ isBBessel_iff_isGBessel.mpr)

/-- Squared `ℓ²`-norm identity `‖bAnalysisCLM b x z‖ ^ 2 = ∑' i, ‖bDual b z (x i)‖ ^ 2` for a
$b$-Bessel family `x`. -/
theorem norm_bAnalysisCLM_apply_sq {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBBessel b x)
    (z : Z) :
    ‖bAnalysisCLM b x z‖ ^ 2 = ∑' i, ‖bDual b z (x i)‖ ^ 2 := by
  rw [bAnalysisCLM_def,
    InnerProductSpace.norm_gAnalysisCLM_apply_sq (isBBessel_iff_isGBessel.mp hx)]
  simp only [bOperatorFamily_apply]

/-- Operator-norm bound `‖bAnalysisCLM b x‖ ≤ √B₀` for a `B₀`-$b$-Bessel family `x`. -/
theorem IsBBesselWithBound.opNorm_bAnalysisCLM_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ}
    (hx : IsBBesselWithBound b x B₀) :
    ‖bAnalysisCLM b x‖ ≤ Real.sqrt B₀ := by
  rw [bAnalysisCLM_def]
  exact (isBBesselWithBound_iff_isGBesselWithBound.mp hx).opNorm_gAnalysisCLM_le

/-- Operator-norm bound `‖bAnalysisCLM b x‖ ≤ √B₀` for a `B₀`-$K$-$b$-Bessel family `x`. -/
theorem IsKBBesselWithBound.opNorm_bAnalysisCLM_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {B₀ : ℝ} (hx : IsKBBesselWithBound b K x B₀) :
    ‖bAnalysisCLM b x‖ ≤ Real.sqrt B₀ :=
  (isKBBesselWithBound_iff_isBBesselWithBound.mp hx).opNorm_bAnalysisCLM_le

/-- The **$K$-$b$-synthesis operator** `T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z`, defined as the Hilbert
adjoint of `bAnalysisCLM b x`. -/
def bSynthesisCLM (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : bL2Seq ι H →L[𝕜] Z :=
  InnerProductSpace.gSynthesisCLM (bOperatorFamily b x)

theorem bSynthesisCLM_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    bSynthesisCLM b x = InnerProductSpace.gSynthesisCLM (bOperatorFamily b x) := by rfl

/-- The Hilbert-space adjoint of `bSynthesisCLM b x` is `bAnalysisCLM b x`. -/
@[simp, grind =]
theorem adjoint_bSynthesisCLM (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    (bSynthesisCLM b x).adjoint = bAnalysisCLM b x := by
  rw [bSynthesisCLM_def, bAnalysisCLM_def, InnerProductSpace.adjoint_gSynthesisCLM]

/-- The Hilbert-space adjoint of `bAnalysisCLM b x` is `bSynthesisCLM b x`. -/
@[simp, grind =]
theorem adjoint_bAnalysisCLM (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    (bAnalysisCLM b x).adjoint = bSynthesisCLM b x := by
  rw [← adjoint_bSynthesisCLM, adjoint_adjoint]

/-- Adjointness pairing `⟪bSynthesisCLM b x c, z⟫_𝕜 = ⟪c, bAnalysisCLM b x z⟫_𝕜`. -/
theorem inner_bSynthesisCLM_left (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B)
    (c : lp (fun _ : ι ↦ H) 2) (z : Z) :
    ⟪bSynthesisCLM b x c, z⟫_𝕜 = ⟪c, bAnalysisCLM b x z⟫_𝕜 :=
  InnerProductSpace.inner_gSynthesisCLM_left (bOperatorFamily b x) c z

/-- Action of `bSynthesisCLM b x` on a single-coordinate vector `lp.single 2 i h`. -/
theorem bSynthesisCLM_single [DecidableEq ι] {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    (hx : IsBBessel b x) (i : ι) (h : H) :
    bSynthesisCLM b x (lp.single 2 i h) = b h (x i) := by
  rw [bSynthesisCLM_def,
    InnerProductSpace.gSynthesisCLM_single (isBBessel_iff_isGBessel.mp hx) i h,
    adjoint_bOperatorFamily_apply]

/-- Unconditional series representation `HasSum (fun i ↦ b (c i) (x i)) (bSynthesisCLM b x c)` for
any $b$-Bessel family `x` and `c : lp (fun _ : ι ↦ H) 2`. -/
theorem hasSum_bSynthesisCLM {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBBessel b x)
    (c : lp (fun _ : ι ↦ H) 2) :
    HasSum (fun i ↦ b (c i) (x i)) (bSynthesisCLM b x c) := by
  simpa only [bSynthesisCLM_def, adjoint_bOperatorFamily_apply] using
    InnerProductSpace.hasSum_gSynthesisCLM (isBBessel_iff_isGBessel.mp hx) c

/-- Operator-norm bound `‖bSynthesisCLM b x‖ ≤ √B₀` for a `B₀`-$b$-Bessel family `x`. -/
theorem IsBBesselWithBound.opNorm_bSynthesisCLM_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ}
    (hx : IsBBesselWithBound b x B₀) :
    ‖bSynthesisCLM b x‖ ≤ Real.sqrt B₀ := by
  rw [bSynthesisCLM_def]
  exact (isBBesselWithBound_iff_isGBesselWithBound.mp hx).opNorm_gSynthesisCLM_le

/-- Operator-norm bound `‖bSynthesisCLM b x‖ ≤ √B₀` for a `B₀`-$K$-$b$-Bessel family `x`. -/
theorem IsKBBesselWithBound.opNorm_bSynthesisCLM_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {B₀ : ℝ} (hx : IsKBBesselWithBound b K x B₀) :
    ‖bSynthesisCLM b x‖ ≤ Real.sqrt B₀ :=
  (isKBBesselWithBound_iff_isBBesselWithBound.mp hx).opNorm_bSynthesisCLM_le

/-- Any bounded operator `T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z` representing the unconditional series
`c ↦ ∑ i, b (c i) (x i)` forces `x` to be `‖T‖ ^ 2`-$b$-Besselian, coincides with
`bSynthesisCLM b x`, and has adjoint coordinates `(T.adjoint z) i = bDual b z (x i)`. -/
theorem eq_bSynthesisCLM_and_adjoint_apply {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z}
    (hT : ∀ c : lp (fun _ : ι ↦ H) 2, HasSum (fun i ↦ b (c i) (x i)) (T c)) :
    T = bSynthesisCLM b x ∧
      (∀ (z : Z) (i : ι), (T.adjoint z : ι → H) i = bDual b z (x i)) ∧
      IsBBesselWithBound b x (‖T‖ ^ 2) := by
  classical
  have hadj : ∀ (z : Z) (i : ι), (T.adjoint z : ι → H) i = bDual b z (x i) := fun z i ↦ by
    refine eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_
    have hsingle : HasSum (fun j ↦ b ((lp.single 2 i h : lp (fun _ : ι ↦ H) 2) j) (x j))
        (b h (x i)) := by
      have hf : (fun j ↦ b ((lp.single 2 i h : lp (fun _ : ι ↦ H) 2) j) (x j)) i = b h (x i) := by
        simp
      rw [← hf]
      exact hasSum_single i fun j hij ↦ by simp [hij]
    have hTeq : T (lp.single 2 i h) = b h (x i) := (hT (lp.single 2 i h)).unique hsingle
    calc ⟪h, (T.adjoint z : ι → H) i⟫_𝕜
        = ⟪(lp.single 2 i h : lp (fun _ : ι ↦ H) 2), T.adjoint z⟫_𝕜 :=
          (lp.inner_single_left i h (T.adjoint z)).symm
      _ = ⟪T (lp.single 2 i h), z⟫_𝕜 := ContinuousLinearMap.adjoint_inner_right T _ z
      _ = ⟪b h (x i), z⟫_𝕜 := by rw [hTeq]
  have hBessel : IsBBesselWithBound b x (‖T‖ ^ 2) := by
    rw [isBBesselWithBound_iff]
    refine ⟨sq_nonneg ‖T‖, fun z ↦ ?_⟩
    have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
    have hlp := lp.hasSum_norm (p := 2) (by rw [h2]; positivity) (T.adjoint z)
    rw [h2] at hlp
    have hsum : HasSum (fun i ↦ ‖bDual b z (x i)‖ ^ 2) (‖T.adjoint z‖ ^ 2) := by
      simpa only [Real.rpow_two, hadj z] using hlp
    refine ⟨hsum.summable, hsum.tsum_eq.trans_le ?_⟩
    calc ‖T.adjoint z‖ ^ 2 ≤ (‖T.adjoint‖ * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (T.adjoint.le_opNorm z) 2
      _ = ‖T‖ ^ 2 * ‖z‖ ^ 2 := by rw [opNorm_adjoint_eq, mul_pow]
  have hTeq : T = bSynthesisCLM b x := by
    have h1 : T.adjoint = bAnalysisCLM b x := by
      ext z i; rw [hadj z i, bAnalysisCLM_apply hBessel.isBBessel z i]
    simpa only [adjoint_adjoint, adjoint_bAnalysisCLM] using congrArg adjoint h1
  exact ⟨hTeq, hadj, hBessel⟩

/-- **Synthesis Characterization of $b$-Bessel Sequences.** For `0 ≤ B₀`, `x` is
`B₀`-$b$-Besselian if and only if there exists a bounded operator
`T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z` summing `∑ i, b (c i) (x i)` unconditionally with
`‖T‖ ≤ √B₀`. -/
theorem isBBesselWithBound_iff_exists_synthesisCLM {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    IsBBesselWithBound b x B₀ ↔
      ∃ T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z,
        (∀ c : lp (fun _ : ι ↦ H) 2, HasSum (fun i ↦ b (c i) (x i)) (T c)) ∧
          ‖T‖ ≤ Real.sqrt B₀ := by
  refine ⟨fun hx ↦ ⟨bSynthesisCLM b x, hasSum_bSynthesisCLM hx.isBBessel,
    hx.opNorm_bSynthesisCLM_le⟩, ?_⟩
  rintro ⟨T, hT, hnorm⟩
  have hle : ‖T‖ ^ 2 ≤ B₀ :=
    (pow_le_pow_left₀ (norm_nonneg T) hnorm 2).trans_eq (Real.sq_sqrt hB₀)
  exact isBBesselWithBound_iff_isGBesselWithBound.mpr
    ((isBBesselWithBound_iff_isGBesselWithBound.mp
      (eq_bSynthesisCLM_and_adjoint_apply hT).2.2).mono hle)

/-- **Synthesis Characterization of $K$-$b$-Bessel Sequences.** For `0 ≤ B₀`, `x` is
`B₀`-$K$-$b$-Besselian in `Z` if and only if there exists `T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z`
summing `∑ i, b (c i) (x i)` unconditionally with `‖T‖ ≤ √B₀`. -/
theorem isKBBesselWithBound_iff_exists_synthesisCLM {b : H →L[𝕜] B →L[𝕜] Z}
    (K : Z →L[𝕜] Z) {x : ι → B} {B₀ : ℝ} (hB₀ : 0 ≤ B₀) :
    IsKBBesselWithBound b K x B₀ ↔
      ∃ T : lp (fun _ : ι ↦ H) 2 →L[𝕜] Z,
        (∀ c : lp (fun _ : ι ↦ H) 2, HasSum (fun i ↦ b (c i) (x i)) (T c)) ∧
          ‖T‖ ≤ Real.sqrt B₀ :=
  isKBBesselWithBound_iff_isBBesselWithBound.trans (isBBesselWithBound_iff_exists_synthesisCLM hB₀)

/-- The **$K$-$b$-frame operator** `S := T ∘L T^* : Z →L[𝕜] Z`. -/
def bFrameCLM (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) : Z →L[𝕜] Z :=
  InnerProductSpace.gFrameCLM (bOperatorFamily b x)

theorem bFrameCLM_def (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    bFrameCLM b x = InnerProductSpace.gFrameCLM (bOperatorFamily b x) := by rfl

/-- Pointwise evaluation `bFrameCLM b x z = bSynthesisCLM b x (bAnalysisCLM b x z)`. -/
theorem bFrameCLM_apply (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (z : Z) :
    bFrameCLM b x z = bSynthesisCLM b x (bAnalysisCLM b x z) :=
  InnerProductSpace.gFrameCLM_apply (bOperatorFamily b x) z

/-- Factorization `bFrameCLM b x = bSynthesisCLM b x ∘L (bSynthesisCLM b x).adjoint`. -/
theorem bFrameCLM_eq_comp (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    bFrameCLM b x = bSynthesisCLM b x ∘L (bSynthesisCLM b x).adjoint := by
  rw [adjoint_bSynthesisCLM, bFrameCLM_def, bSynthesisCLM_def, bAnalysisCLM_def,
    InnerProductSpace.gFrameCLM_def]

/-- Unconditional series representation
`HasSum (fun i ↦ b (bDual b z (x i)) (x i)) (bFrameCLM b x z)` for a $b$-Bessel family `x`. -/
theorem hasSum_bFrameCLM {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBBessel b x) (z : Z) :
    HasSum (fun i ↦ b (bDual b z (x i)) (x i)) (bFrameCLM b x z) := by
  simpa only [bFrameCLM_def, adjoint_bOperatorFamily_apply, bOperatorFamily_apply] using
    InnerProductSpace.hasSum_gFrameCLM (isBBessel_iff_isGBessel.mp hx) z

/-- Sesquilinear form identity
`⟪bFrameCLM b x z, w⟫_𝕜 = ⟪bAnalysisCLM b x z, bAnalysisCLM b x w⟫_𝕜`. -/
theorem inner_bFrameCLM_left (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) (z w : Z) :
    ⟪bFrameCLM b x z, w⟫_𝕜 = ⟪bAnalysisCLM b x z, bAnalysisCLM b x w⟫_𝕜 :=
  InnerProductSpace.inner_gFrameCLM_left (bOperatorFamily b x) z w

/-- Real quadratic-form identity `RCLike.re ⟪bFrameCLM b x z, z⟫_𝕜 = ∑' i, ‖bDual b z (x i)‖ ^ 2`
for a $b$-Bessel family `x`. -/
theorem re_inner_bFrameCLM_self {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBBessel b x)
    (z : Z) :
    RCLike.re ⟪bFrameCLM b x z, z⟫_𝕜 = ∑' i, ‖bDual b z (x i)‖ ^ 2 := by
  simpa only [bFrameCLM_def, bOperatorFamily_apply] using
    InnerProductSpace.re_inner_gFrameCLM_self (isBBessel_iff_isGBessel.mp hx) z

/-- Scalar quadratic-form identity
`⟪bFrameCLM b x z, z⟫_𝕜 = ((∑' i, ‖bDual b z (x i)‖ ^ 2 : ℝ) : 𝕜)` for a $b$-Bessel family `x`. -/
theorem inner_bFrameCLM_self {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBBessel b x) (z : Z) :
    ⟪bFrameCLM b x z, z⟫_𝕜 = ((∑' i, ‖bDual b z (x i)‖ ^ 2 : ℝ) : 𝕜) := by
  rw [inner_bFrameCLM_left, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    norm_bAnalysisCLM_apply_sq hx]

end Operators

/-- Explicit counterexample on `Z = lp (fun _ : ℕ ↦ ℂ) 2` showing that a `1`-$K$-$b$-Bessel
sequence need not have closed synthesis range: taking `H = ℂ`, `B = Z`, `b h y = h • y`, and
`x n = lp.single 2 n ((n + 1 : ℂ)⁻¹)` yields `bSynthesisCLM b x = invSuccDiagLp`, whose range is
dense and not closed in `ℓ²(ℕ; ℂ)`. -/
theorem exists_isKBBesselWithBound_not_isClosed_range_bSynthesisCLM :
    ∃ (b : ℂ →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (K : lp (fun _ : ℕ ↦ ℂ) 2 →L[ℂ] lp (fun _ : ℕ ↦ ℂ) 2)
      (x : ℕ → lp (fun _ : ℕ ↦ ℂ) 2),
      IsKBBesselWithBound b K x 1 ∧
        Dense ((bSynthesisCLM b x).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) ∧
        ¬ IsClosed ((bSynthesisCLM b x).range : Set (lp (fun _ : ℕ ↦ ℂ) 2)) := by
  let Z₀ := lp (fun _ : ℕ ↦ ℂ) 2
  let b : ℂ →L[ℂ] Z₀ →L[ℂ] Z₀ := ContinuousLinearMap.lsmul ℂ ℂ
  let K : Z₀ →L[ℂ] Z₀ := ContinuousLinearMap.id ℂ Z₀
  let x : ℕ → Z₀ := fun n ↦ lp.single 2 n ((n + 1 : ℂ)⁻¹)
  let T : Z₀ →L[ℂ] Z₀ := ContinuousLinearMap.invSuccDiagLp (𝕜 := ℂ)
  have hsum : ∀ c : Z₀, HasSum (fun n ↦ b (c n) (x n)) (T c) := fun c ↦ by
    have hsingle := lp.hasSum_single (E := fun _ : ℕ ↦ ℂ) (p := 2) ENNReal.ofNat_ne_top (T c)
    have hfg : (fun n : ℕ ↦ b (c n) (x n)) = fun n : ℕ ↦ lp.single 2 n ((T c) n) := by
      funext n; apply lp.ext; funext m
      change (c n • x n) m = (lp.single 2 n ((T c) n) : Z₀) m
      rw [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul]
      by_cases hmn : m = n
      · subst hmn; simp only [x, T, lp.single_apply, Pi.single_eq_same]
        rw [ContinuousLinearMap.invSuccDiagLp_apply, mul_comm]
      · simp [x, hmn]
    rwa [hfg]
  have hnorm : ‖T‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun c ↦ ?_
    have hp : 0 < (2 : ℝ≥0∞).toReal := by norm_num
    rw [one_mul]; refine lp.norm_le_of_tsum_le hp (norm_nonneg c) ?_; rw [lp.norm_rpow_eq_tsum hp c]
    have hsum_c := (lp.memℓp c).summable hp
    have hle_term : ∀ n : ℕ, ‖(T c) n‖ ^ (2 : ℝ≥0∞).toReal ≤ ‖c n‖ ^ (2 : ℝ≥0∞).toReal := fun n ↦ by
      rw [ContinuousLinearMap.invSuccDiagLp_apply, norm_mul, norm_inv]
      have hn1 : 1 ≤ ‖(n + 1 : ℂ)‖ := by
        have hcast : ((n + 1 : ℕ) : ℂ) = (n + 1 : ℂ) := by push_cast; rfl
        rw [← hcast, RCLike.norm_natCast]; exact_mod_cast Nat.succ_pos n
      exact Real.rpow_le_rpow (by positivity)
        (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hn1)) hp.le
    exact (hsum_c.of_nonneg_of_le (fun _ ↦ by positivity) hle_term).tsum_le_tsum hle_term hsum_c
  have hBess : IsKBBesselWithBound b K x 1 :=
    (isKBBesselWithBound_iff_exists_synthesisCLM K zero_le_one).mpr ⟨T, hsum, by simpa using hnorm⟩
  have hTeq : T = bSynthesisCLM b x := (eq_bSynthesisCLM_and_adjoint_apply hsum).1
  exact ⟨b, K, x, hBess, hTeq ▸ ContinuousLinearMap.dense_range_invSuccDiagLp (𝕜 := ℂ),
    hTeq ▸ ContinuousLinearMap.not_isClosed_range_invSuccDiagLp (𝕜 := ℂ)⟩

/-! ### Positivity, self-adjointness, and Loewner order bounds -/

section ClosedRangeAndReconstruction

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- The $K$-$b$-frame operator `bFrameCLM b x` is self-adjoint. -/
theorem isSelfAdjoint_bFrameCLM (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    IsSelfAdjoint (bFrameCLM b x) :=
  InnerProductSpace.isSelfAdjoint_gFrameCLM (bOperatorFamily b x)

/-- The $K$-$b$-frame operator `bFrameCLM b x` is positive in the operator sense. -/
theorem isPositive_bFrameCLM (b : H →L[𝕜] B →L[𝕜] Z) (x : ι → B) :
    (bFrameCLM b x).IsPositive :=
  InnerProductSpace.isPositive_gFrameCLM (bOperatorFamily b x)

/-- Operator-norm bound `‖bFrameCLM b x‖ ≤ B₀` for a `B₀`-$b$-Bessel family `x`. -/
theorem IsBBesselWithBound.opNorm_bFrameCLM_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} {B₀ : ℝ}
    (hx : IsBBesselWithBound b x B₀) : ‖bFrameCLM b x‖ ≤ B₀ :=
  (isBBesselWithBound_iff_isGBesselWithBound.mp hx).opNorm_gFrameCLM_le

/-- Operator-norm bound `‖bFrameCLM b x‖ ≤ B₀` for an `(A, B₀)`-$K$-$b$-frame `x`. -/
theorem IsKBFrameWithBounds.opNorm_bFrameCLM_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) : ‖bFrameCLM b x‖ ≤ B₀ :=
  hx.isBBesselWithBound.opNorm_bFrameCLM_le

/-- Lower Loewner order bound `(A : 𝕜) • (K ∘L K.adjoint) ≤ bFrameCLM b x` for an
`(A, B₀)`-$K$-$b$-frame `x`. -/
theorem IsKBFrameWithBounds.smul_comp_adjoint_le_bFrameCLM {b : H →L[𝕜] B →L[𝕜] Z}
    {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) :
    (A : 𝕜) • (K ∘L K.adjoint) ≤ bFrameCLM b x := by
  have hsaK : IsSelfAdjoint ((A : 𝕜) • (K ∘L K.adjoint)) := by
    simpa only [adjoint_adjoint] using ((isPositive_adjoint_comp_self K.adjoint).smul_of_nonneg
      (RCLike.ofReal_nonneg.mpr hx.lower_pos.le)).isSelfAdjoint
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨(isSelfAdjoint_bFrameCLM b x).sub hsaK, fun z ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪(bFrameCLM b x - (A : 𝕜) • (K ∘L K.adjoint)) z, z⟫_𝕜
  rw [sub_apply, smul_apply, comp_apply, inner_sub_left, inner_smul_left, RCLike.conj_ofReal,
    ← K.adjoint_inner_right (K.adjoint z) z, inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow,
    ← RCLike.ofReal_mul, map_sub, RCLike.ofReal_re,
    re_inner_bFrameCLM_self hx.isBBesselWithBound.isBBessel]
  exact sub_nonneg.mpr (hx.lower_le z)

/-- Upper Loewner order bound `bFrameCLM b x ≤ (B₀ : 𝕜) • ContinuousLinearMap.id 𝕜 Z` for an
`(A, B₀)`-$K$-$b$-frame `x`. -/
theorem IsKBFrameWithBounds.bFrameCLM_le_smul_id {b : H →L[𝕜] B →L[𝕜] Z}
    {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) :
    bFrameCLM b x ≤ (B₀ : 𝕜) • ContinuousLinearMap.id 𝕜 Z := by
  have hsaB : IsSelfAdjoint ((B₀ : 𝕜) • ContinuousLinearMap.id 𝕜 Z) := by
    rw [IsSelfAdjoint, star_smul, ContinuousLinearMap.star_eq_adjoint, adjoint_id, RCLike.star_def,
      RCLike.conj_ofReal]
  rw [ContinuousLinearMap.le_def, ContinuousLinearMap.isPositive_def']
  refine ⟨hsaB.sub (isSelfAdjoint_bFrameCLM b x), fun z ↦ ?_⟩
  change 0 ≤ RCLike.re ⟪((B₀ : 𝕜) • ContinuousLinearMap.id 𝕜 Z - bFrameCLM b x) z, z⟫_𝕜
  rw [sub_apply, smul_apply, id_apply, inner_sub_left, inner_smul_left, RCLike.conj_ofReal,
    inner_self_eq_norm_sq_to_K, ← RCLike.ofReal_pow, ← RCLike.ofReal_mul, map_sub,
    RCLike.ofReal_re, re_inner_bFrameCLM_self hx.isBBesselWithBound.isBBessel]
  exact sub_nonneg.mpr (hx.le_upper z)

/-! ### Closed-range coercivity, subspace invertibility, and dual reconstruction -/

private lemma norm_le_opNorm_moorePenrose_mul_norm_adjoint {K : Z →L[𝕜] Z}
    (hK : IsClosed (K.range : Set Z)) {z : Z} (hz : z ∈ K.range) :
    ‖z‖ ≤ ‖K.moorePenrose hK‖ * ‖K.adjoint z‖ := by
  have hsym := (K.isMoorePenroseInverse_moorePenrose hK).isSymmetric_comp
  have hz_eq : (K.moorePenrose hK).adjoint (K.adjoint z) = z := ext_inner_left 𝕜 fun w ↦ by
    rw [adjoint_inner_right, adjoint_inner_right]
    simpa only [LinearMap.comp_apply, coe_coe, K.apply_moorePenrose_of_mem_range hK hz] using
      hsym w z
  calc ‖z‖ = ‖(K.moorePenrose hK).adjoint (K.adjoint z)‖ := by rw [hz_eq]
    _ ≤ ‖(K.moorePenrose hK).adjoint‖ * ‖K.adjoint z‖ := (K.moorePenrose hK).adjoint.le_opNorm _
    _ = ‖K.moorePenrose hK‖ * ‖K.adjoint z‖ := by rw [opNorm_adjoint_eq]

/-- Coercive lower bound `A * ‖z‖ ≤ ‖K.moorePenrose hK‖ ^ 2 * ‖bFrameCLM b x z‖` on `K.range` for
an `(A, B₀)`-$K$-$b$-frame when `K` has closed range. -/
theorem IsKBFrameWithBounds.le_norm_bFrameCLM_of_mem_range {b : H →L[𝕜] B →L[𝕜] Z}
    {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀)
    (hK : IsClosed (K.range : Set Z)) {z : Z} (hz : z ∈ K.range) :
    A * ‖z‖ ≤ ‖K.moorePenrose hK‖ ^ 2 * ‖bFrameCLM b x z‖ := by
  by_cases hz0 : z = 0
  · simp [hz0]
  have hmp := norm_le_opNorm_moorePenrose_mul_norm_adjoint hK hz
  have hsq : ‖z‖ ^ 2 ≤ ‖K.moorePenrose hK‖ ^ 2 * ‖K.adjoint z‖ ^ 2 :=
    (pow_le_pow_left₀ (norm_nonneg z) hmp 2).trans_eq (mul_pow _ _ 2)
  have hprod : (A * ‖z‖) * ‖z‖ ≤ (‖K.moorePenrose hK‖ ^ 2 * ‖bFrameCLM b x z‖) * ‖z‖ := by
    calc (A * ‖z‖) * ‖z‖ = A * ‖z‖ ^ 2 := by ring
      _ ≤ A * (‖K.moorePenrose hK‖ ^ 2 * ‖K.adjoint z‖ ^ 2) :=
          mul_le_mul_of_nonneg_left hsq hx.lower_pos.le
      _ = ‖K.moorePenrose hK‖ ^ 2 * (A * ‖K.adjoint z‖ ^ 2) := by ring
      _ ≤ ‖K.moorePenrose hK‖ ^ 2 * ∑' i, ‖bDual b z (x i)‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (hx.lower_le z) (sq_nonneg _)
      _ = ‖K.moorePenrose hK‖ ^ 2 * RCLike.re ⟪bFrameCLM b x z, z⟫_𝕜 := by
          rw [re_inner_bFrameCLM_self hx.isBBesselWithBound.isBBessel]
      _ ≤ ‖K.moorePenrose hK‖ ^ 2 * (‖bFrameCLM b x z‖ * ‖z‖) :=
          mul_le_mul_of_nonneg_left
            ((RCLike.re_le_norm _).trans (norm_inner_le_norm _ _)) (sq_nonneg _)
      _ = (‖K.moorePenrose hK‖ ^ 2 * ‖bFrameCLM b x z‖) * ‖z‖ := by ring
  exact le_of_mul_le_mul_right hprod (norm_pos_iff.mpr hz0)

private lemma antilipschitz_bFrameCLM_comp_subtypeL {b : H →L[𝕜] B →L[𝕜] Z}
    {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀)
    (hK : IsClosed (K.range : Set Z)) :
    ∃ c : ℝ≥0, AntilipschitzWith c ((bFrameCLM b x).comp K.range.subtypeL) := by
  let M : ℝ := max (‖K.moorePenrose hK‖ ^ 2) 1
  have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  let c : ℝ≥0 := ⟨M / A, div_nonneg hM.le hx.lower_pos.le⟩
  refine ⟨c, ((bFrameCLM b x).comp K.range.subtypeL).antilipschitz_of_bound (K := c) fun u ↦ ?_⟩
  change ‖(u : Z)‖ ≤ (M / A) * ‖bFrameCLM b x (u : Z)‖
  rw [div_mul_eq_mul_div, le_div_iff₀ hx.lower_pos, mul_comm]
  exact (hx.le_norm_bFrameCLM_of_mem_range hK u.2).trans
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _))

/-- Topological linear isomorphism from `K.range` onto its image under `bFrameCLM b x` for an
`(A, B₀)`-$K$-$b$-frame when `K` has closed range. -/
def bFrameRangeEquiv {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsKBFrameWithBounds b K x A B₀) (hK : IsClosed (K.range : Set Z)) :
    K.range ≃L[𝕜] ((bFrameCLM b x).comp K.range.subtypeL).range :=
  let S₀ : K.range →L[𝕜] Z := (bFrameCLM b x).comp K.range.subtypeL
  have _ : CompleteSpace K.range := hK.completeSpace_coe
  have hanti := antilipschitz_bFrameCLM_comp_subtypeL hx hK
  have hclosed : IsClosed (S₀.range : Set Z) := by
    rw [LinearMap.coe_range]
    exact hanti.choose_spec.isClosed_range S₀.uniformContinuous
  have _ : CompleteSpace S₀.range := hclosed.completeSpace_coe
  let S₁ : K.range →L[𝕜] S₀.range := S₀.codRestrict S₀.range fun u ↦ ⟨u, rfl⟩
  have hinj : Function.Injective S₁ := fun u₁ u₂ h ↦
    hanti.choose_spec.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective S₁ := fun ⟨_, u, hu⟩ ↦ ⟨u, Subtype.ext hu⟩
  ContinuousLinearEquiv.ofBijective S₁
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)

@[grind =]
theorem coe_bFrameRangeEquiv_apply {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (hK : IsClosed (K.range : Set Z))
    (u : K.range) :
    ((bFrameRangeEquiv hx hK u : ((bFrameCLM b x).comp K.range.subtypeL).range) : Z) =
      bFrameCLM b x (u : Z) := by rfl

/-- Upper inverse-norm bound `‖(bFrameRangeEquiv hx hK).symm‖ ≤ A⁻¹ * ‖K.moorePenrose hK‖ ^ 2`. -/
theorem opNorm_bFrameRangeEquiv_symm_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (hK : IsClosed (K.range : Set Z)) :
    ‖((bFrameRangeEquiv hx hK).symm :
        ((bFrameCLM b x).comp K.range.subtypeL).range →L[𝕜] K.range)‖ ≤
      A⁻¹ * ‖K.moorePenrose hK‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.mpr hx.lower_pos.le) (sq_nonneg _)) fun y ↦ ?_
  let u : K.range := (bFrameRangeEquiv hx hK).symm y
  have hu : bFrameCLM b x (u : Z) = (y : Z) := by
    simpa only [coe_bFrameRangeEquiv_apply] using
      congrArg Subtype.val ((bFrameRangeEquiv hx hK).apply_symm_apply y)
  have hcoerc := hx.le_norm_bFrameCLM_of_mem_range hK u.2
  rw [hu] at hcoerc
  change ‖(u : Z)‖ ≤ (A⁻¹ * ‖K.moorePenrose hK‖ ^ 2) * ‖(y : Z)‖
  rw [mul_assoc]
  exact (le_inv_mul_iff₀ hx.lower_pos).mpr hcoerc

private lemma inv_le_opNorm_symm_of_norm_le {E₁ E₂ : Type*} [NormedAddCommGroup E₁]
    [NormedSpace 𝕜 E₁] [Nontrivial E₁] [NormedAddCommGroup E₂] [NormedSpace 𝕜 E₂]
    (e : E₁ ≃L[𝕜] E₂) {B₀ : ℝ} (hB₀ : 0 < B₀) (hbound : ∀ u : E₁, ‖e u‖ ≤ B₀ * ‖u‖) :
    B₀⁻¹ ≤ ‖(e.symm : E₂ →L[𝕜] E₁)‖ := by
  obtain ⟨u, hu⟩ := exists_ne (0 : E₁)
  let y : E₂ := e u
  have hy : 0 < ‖y‖ := norm_pos_iff.mpr fun hy0 ↦ hu (e.injective (hy0.trans (map_zero e).symm))
  have h1 : ‖y‖ ≤ (B₀ * ‖(e.symm : E₂ →L[𝕜] E₁)‖) * ‖y‖ := by
    calc ‖y‖ ≤ B₀ * ‖u‖ := hbound u
      _ = B₀ * ‖e.symm y‖ := by rw [e.symm_apply_apply]
      _ ≤ B₀ * (‖(e.symm : E₂ →L[𝕜] E₁)‖ * ‖y‖) :=
          mul_le_mul_of_nonneg_left ((e.symm : E₂ →L[𝕜] E₁).le_opNorm y) hB₀.le
      _ = (B₀ * ‖(e.symm : E₂ →L[𝕜] E₁)‖) * ‖y‖ := (mul_assoc _ _ _).symm
  exact (inv_le_iff_one_le_mul₀' hB₀).mpr
    (le_of_mul_le_mul_right (by simpa only [one_mul] using h1) hy)

/-- Lower inverse-norm bound `B₀⁻¹ ≤ ‖(bFrameRangeEquiv hx hK).symm‖` when `K.range` is
nontrivial. -/
theorem inv_le_opNorm_bFrameRangeEquiv_symm {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (hK : IsClosed (K.range : Set Z))
    [Nontrivial K.range] :
    B₀⁻¹ ≤ ‖((bFrameRangeEquiv hx hK).symm :
      ((bFrameCLM b x).comp K.range.subtypeL).range →L[𝕜] K.range)‖ :=
  inv_le_opNorm_symm_of_norm_le (bFrameRangeEquiv hx hK) hx.upper_pos fun u ↦
    ((bFrameCLM b x).le_opNorm (u : Z)).trans
      (mul_le_mul_of_nonneg_right hx.opNorm_bFrameCLM_le (norm_nonneg u))

/-- Range-image reconstruction `y = ∑ i, b (bDual b (S_R⁻¹ y) (x i)) (x i)` in `Z` for any
`y` in the image of `K.range` under `bFrameCLM b x` when `K` has closed range. -/
theorem hasSum_bFrameRangeEquiv_symm {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀)
    (hK : IsClosed (K.range : Set Z))
    (y : ((bFrameCLM b x).comp K.range.subtypeL).range) :
    HasSum (fun i ↦ b (bDual b ((bFrameRangeEquiv hx hK).symm y : Z) (x i)) (x i))
      (y : Z) := by
  have hy : bFrameCLM b x ((bFrameRangeEquiv hx hK).symm y : Z) = (y : Z) := by
    simpa only [coe_bFrameRangeEquiv_apply] using
      congrArg Subtype.val ((bFrameRangeEquiv hx hK).apply_symm_apply y)
  simpa only [hy] using
    hasSum_bFrameCLM hx.isBBesselWithBound.isBBessel ((bFrameRangeEquiv hx hK).symm y : Z)

/-- When `bFrameCLM b x` maps `K.range` into `K.range` and `K` has closed range, `bFrameCLM b x`
restricts to a continuous linear automorphism `K.range ≃L[𝕜] K.range`. -/
def bFrameSubmoduleEquiv {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B} {A B₀ : ℝ}
    (hx : IsKBFrameWithBounds b K x A B₀) (hK : IsClosed (K.range : Set Z))
    (hinv : ∀ z ∈ K.range, bFrameCLM b x z ∈ K.range) :
    K.range ≃L[𝕜] K.range :=
  have _ : CompleteSpace K.range := hK.completeSpace_coe
  let SW : K.range →L[𝕜] K.range :=
    ((bFrameCLM b x).comp K.range.subtypeL).codRestrict K.range fun u ↦ hinv u.1 u.2
  have hsa : IsSelfAdjoint SW := ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun u v ↦
    (isSelfAdjoint_bFrameCLM b x).isSymmetric u.1 v.1
  have hanti := antilipschitz_bFrameCLM_comp_subtypeL hx hK
  have hinj : Function.Injective SW := fun u₁ u₂ h ↦
    hanti.choose_spec.injective (congrArg Subtype.val h)
  have hsurj : Function.Surjective SW := by
    rw [surjective_iff_exists_pos_le_norm_adjoint]
    let M : ℝ := max (‖K.moorePenrose hK‖ ^ 2) 1
    have hM : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
    refine ⟨A / M, div_pos hx.lower_pos hM, fun u ↦ ?_⟩
    rw [hsa.adjoint_eq]
    change (A / M) * ‖(u : Z)‖ ≤ ‖bFrameCLM b x (u : Z)‖
    rw [div_mul_eq_mul_div, div_le_iff₀ hM]
    calc A * ‖(u : Z)‖ ≤ ‖K.moorePenrose hK‖ ^ 2 * ‖bFrameCLM b x (u : Z)‖ :=
          hx.le_norm_bFrameCLM_of_mem_range hK u.2
      _ ≤ M * ‖bFrameCLM b x (u : Z)‖ :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (norm_nonneg _)
      _ = ‖bFrameCLM b x (u : Z)‖ * M := mul_comm _ _
  ContinuousLinearEquiv.ofBijective SW
    (LinearMap.ker_eq_bot.mpr hinj) (LinearMap.range_eq_top.mpr hsurj)

@[simp, grind =]
theorem coe_bFrameSubmoduleEquiv_apply {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (hK : IsClosed (K.range : Set Z))
    (hinv : ∀ z ∈ K.range, bFrameCLM b x z ∈ K.range) (u : K.range) :
    ((bFrameSubmoduleEquiv hx hK hinv u : K.range) : Z) = bFrameCLM b x (u : Z) := by rfl

/-- Upper inverse-norm bound
`‖(bFrameSubmoduleEquiv hx hK hinv).symm‖ ≤ A⁻¹ * ‖K.moorePenrose hK‖ ^ 2`. -/
theorem opNorm_bFrameSubmoduleEquiv_symm_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (hK : IsClosed (K.range : Set Z))
    (hinv : ∀ z ∈ K.range, bFrameCLM b x z ∈ K.range) :
    ‖((bFrameSubmoduleEquiv hx hK hinv).symm : K.range →L[𝕜] K.range)‖ ≤
      A⁻¹ * ‖K.moorePenrose hK‖ ^ 2 := by
  refine ContinuousLinearMap.opNorm_le_bound _
    (mul_nonneg (inv_nonneg.mpr hx.lower_pos.le) (sq_nonneg _)) fun y ↦ ?_
  let u : K.range := (bFrameSubmoduleEquiv hx hK hinv).symm y
  have hu : bFrameCLM b x (u : Z) = (y : Z) := by
    simpa only [coe_bFrameSubmoduleEquiv_apply] using
      congrArg Subtype.val ((bFrameSubmoduleEquiv hx hK hinv).apply_symm_apply y)
  have hcoerc := hx.le_norm_bFrameCLM_of_mem_range hK u.2
  rw [hu] at hcoerc
  change ‖(u : Z)‖ ≤ (A⁻¹ * ‖K.moorePenrose hK‖ ^ 2) * ‖(y : Z)‖
  rw [mul_assoc]
  exact (le_inv_mul_iff₀ hx.lower_pos).mpr hcoerc

/-- Lower inverse-norm bound `B₀⁻¹ ≤ ‖(bFrameSubmoduleEquiv hx hK hinv).symm‖` when `K.range` is
nontrivial. -/
theorem inv_le_opNorm_bFrameSubmoduleEquiv_symm {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀)
    (hK : IsClosed (K.range : Set Z)) (hinv : ∀ z ∈ K.range, bFrameCLM b x z ∈ K.range)
    [Nontrivial K.range] :
    B₀⁻¹ ≤ ‖((bFrameSubmoduleEquiv hx hK hinv).symm : K.range →L[𝕜] K.range)‖ :=
  inv_le_opNorm_symm_of_norm_le (bFrameSubmoduleEquiv hx hK hinv) hx.upper_pos fun u ↦
    ((bFrameCLM b x).le_opNorm (u : Z)).trans
      (mul_le_mul_of_nonneg_right hx.opNorm_bFrameCLM_le (norm_nonneg u))

/-- Subspace reconstruction `u = ∑ i, b (bDual b (S_W⁻¹ u) (x i)) (x i)` in `Z` when `K.range` is
closed and invariant under `bFrameCLM b x`. -/
theorem hasSum_bFrameSubmoduleEquiv_symm_left {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀)
    (hK : IsClosed (K.range : Set Z)) (hinv : ∀ z ∈ K.range, bFrameCLM b x z ∈ K.range)
    (u : K.range) :
    HasSum (fun i ↦ b (bDual b ((bFrameSubmoduleEquiv hx hK hinv).symm u : Z) (x i)) (x i))
      (u : Z) := by
  have hu : bFrameCLM b x ((bFrameSubmoduleEquiv hx hK hinv).symm u : Z) = (u : Z) := by
    simpa only [coe_bFrameSubmoduleEquiv_apply] using
      congrArg Subtype.val ((bFrameSubmoduleEquiv hx hK hinv).apply_symm_apply u)
  simpa only [hu] using
    hasSum_bFrameCLM hx.isBBesselWithBound.isBBessel ((bFrameSubmoduleEquiv hx hK hinv).symm u : Z)

/-- Dual subspace reconstruction `u = ∑ i, S_W⁻¹ (b (bDual b u (x i)) (x i))` in `K.range` when
each summand lies in `K.range`. -/
theorem hasSum_bFrameSubmoduleEquiv_symm_right {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {x : ι → B} {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀)
    (hK : IsClosed (K.range : Set Z)) (hinv : ∀ z ∈ K.range, bFrameCLM b x z ∈ K.range)
    (u : K.range) (hmem : ∀ i : ι, b (bDual b (u : Z) (x i)) (x i) ∈ K.range) :
    HasSum (fun i ↦ (bFrameSubmoduleEquiv hx hK hinv).symm
      ⟨b (bDual b (u : Z) (x i)) (x i), hmem i⟩) u := by
  let e := bFrameSubmoduleEquiv hx hK hinv
  have hsub : HasSum (fun i ↦ (⟨b (bDual b (u : Z) (x i)) (x i), hmem i⟩ : K.range)) (e u) := by
    rw [HasSum, Metric.tendsto_nhds]
    intro ε hε
    refine (Metric.tendsto_nhds.mp
      (hasSum_bFrameCLM hx.isBBesselWithBound.isBBessel (u : Z)) ε hε).mono fun s hs ↦ ?_
    change dist (K.range.subtype (∑ i ∈ s, ⟨b (bDual b (u : Z) (x i)) (x i), hmem i⟩))
      (bFrameCLM b x (u : Z)) < ε
    rwa [map_sum]
  have hmap := (e.symm : K.range →L[𝕜] K.range).hasSum hsub
  simpa only [ContinuousLinearEquiv.coe_coe, e.symm_apply_apply] using hmap

/-- Topological linear automorphism `Z ≃L[𝕜] Z` induced by `bFrameCLM b x` for a $b$-frame `x`. -/
def bFrameEquiv {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBFrame b x) : Z ≃L[𝕜] Z :=
  InnerProductSpace.gFrameEquiv (isBFrame_iff_isGFrame.mp hx)

@[simp, grind =]
theorem coe_bFrameEquiv {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBFrame b x) :
    (bFrameEquiv hx : Z →L[𝕜] Z) = bFrameCLM b x :=
  InnerProductSpace.coe_gFrameEquiv (isBFrame_iff_isGFrame.mp hx)

@[simp, grind =]
theorem bFrameEquiv_apply {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBFrame b x) (z : Z) :
    bFrameEquiv hx z = bFrameCLM b x z :=
  InnerProductSpace.gFrameEquiv_apply (isBFrame_iff_isGFrame.mp hx) z

/-- Upper inverse-norm bound `‖(bFrameEquiv hx.isBFrame).symm‖ ≤ A⁻¹` for an `(A, B₀)`-$b$-frame. -/
theorem IsBFrameWithBounds.opNorm_bFrameEquiv_symm_le {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsBFrameWithBounds b x A B₀) :
    ‖((bFrameEquiv hx.isBFrame).symm : Z →L[𝕜] Z)‖ ≤ A⁻¹ := by
  have hg := isBFrameWithBounds_iff_isGFrameWithBounds.mp hx
  rw [bFrameEquiv, InnerProductSpace.coe_gFrameEquiv_symm_eq_ringInverse]
  exact hg.opNorm_ringInverse_gFrameCLM_le

/-- Lower inverse-norm bound `B₀⁻¹ ≤ ‖(bFrameEquiv hx.isBFrame).symm‖` on nontrivial `Z`. -/
theorem IsBFrameWithBounds.inv_le_opNorm_bFrameEquiv_symm {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsBFrameWithBounds b x A B₀) [Nontrivial Z] :
    B₀⁻¹ ≤ ‖((bFrameEquiv hx.isBFrame).symm : Z →L[𝕜] Z)‖ := by
  have hg := isBFrameWithBounds_iff_isGFrameWithBounds.mp hx
  refine inv_le_opNorm_symm_of_norm_le (bFrameEquiv hx.isBFrame) hg.upper_pos fun z ↦ ?_
  rw [bFrameEquiv_apply]
  exact ((bFrameCLM b x).le_opNorm z).trans
    (mul_le_mul_of_nonneg_right hx.isBBesselWithBound.opNorm_bFrameCLM_le (norm_nonneg z))

/-- Dual frame reconstruction `z = ∑ i, b (bDual b (S⁻¹ z) (x i)) (x i)` for a $b$-frame `x`. -/
theorem hasSum_bFrameEquiv_symm_left {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBFrame b x)
    (z : Z) :
    HasSum (fun i ↦ b (bDual b ((bFrameEquiv hx).symm z) (x i)) (x i)) z := by
  obtain ⟨_, _, hAB⟩ := isBFrame_iff.mp hx
  simpa only [← bFrameEquiv_apply hx, (bFrameEquiv hx).apply_symm_apply] using
    hasSum_bFrameCLM hAB.isBBesselWithBound.isBBessel ((bFrameEquiv hx).symm z)

/-- Dual frame reconstruction `z = ∑ i, S⁻¹ (b (bDual b z (x i)) (x i))` for a $b$-frame `x`. -/
theorem hasSum_bFrameEquiv_symm_right {b : H →L[𝕜] B →L[𝕜] Z} {x : ι → B} (hx : IsBFrame b x)
    (z : Z) :
    HasSum (fun i ↦ (bFrameEquiv hx).symm (b (bDual b z (x i)) (x i))) z := by
  obtain ⟨_, _, hAB⟩ := isBFrame_iff.mp hx
  have hmap := ((bFrameEquiv hx).symm : Z →L[𝕜] Z).hasSum
    (hasSum_bFrameCLM hAB.isBBesselWithBound.isBBessel z)
  simpa only [ContinuousLinearEquiv.coe_coe, ← bFrameEquiv_apply hx,
    (bFrameEquiv hx).symm_apply_apply] using hmap

end ClosedRangeAndReconstruction

private def finTwoProj0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearMap.toContinuousLinearMap
    { toFun := fun z ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then z 0 else 0)
      map_add' := fun _ _ ↦ by ext i; fin_cases i <;> simp
      map_smul' := fun _ _ ↦ by ext i; fin_cases i <;> simp }

@[simp] private lemma finTwoProj0_apply (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (finTwoProj0 z).ofLp i = if i = 0 then z.ofLp 0 else 0 := rfl

@[simp] private lemma ofLp_euclideanSingle (i j : Fin 2) (r : ℝ) :
    (EuclideanSpace.single i r).ofLp j = Pi.single (M := fun _ : Fin 2 ↦ ℝ) i r j := rfl

@[simp] private lemma ofLp_euclideanAdd (u v : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (u + v).ofLp i = u.ofLp i + v.ofLp i := rfl

@[simp] private lemma ofLp_euclideanSmul (c : ℝ) (u : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    (c • u).ofLp i = c * u.ofLp i := rfl

private lemma finTwo_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖z‖ ^ 2 = z.ofLp 0 ^ 2 + z.ofLp 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs,
    sq_abs]

private lemma finTwoProj0_norm_sq (z : EuclideanSpace ℝ (Fin 2)) :
    ‖finTwoProj0 z‖ ^ 2 = z.ofLp 0 ^ 2 := by
  rw [finTwo_norm_sq, finTwoProj0_apply, finTwoProj0_apply]; simp

private lemma isSelfAdjoint_finTwoProj0 : IsSelfAdjoint finTwoProj0 :=
  ContinuousLinearMap.isSelfAdjoint_iff_isSymmetric.mpr fun z w ↦ by
    simp only [coe_coe, EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct,
      Fin.sum_univ_two, finTwoProj0_apply, Fin.isValue, ↓reduceIte, Fin.one_eq_zero_iff,
      OfNat.ofNat_ne_one]; ring

private lemma bDual_lsmul_real {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (z v : E) :
    bDual (ContinuousLinearMap.lsmul ℝ ℝ : ℝ →L[ℝ] E →L[ℝ] E) z v = ⟪v, z⟫_ℝ := by
  refine (eq_bDual_iff_forall_inner_eq.mpr fun h ↦ ?_).symm
  simp only [ContinuousLinearMap.lsmul_apply, inner_smul_left, RCLike.conj_to_real]
  change ⟪v, z⟫_ℝ * h = h * ⟪v, z⟫_ℝ; ring

private lemma bDual_lsmul_single (z : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    bDual (ContinuousLinearMap.lsmul ℝ ℝ :
      ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      z (EuclideanSpace.single i 1) = z.ofLp i := by
  rw [bDual_lsmul_real, EuclideanSpace.inner_single_left]; simp

private lemma hasSum_nat_two {E : Type*} [AddCommMonoid E] [TopologicalSpace E]
    [ContinuousAdd E] (f : ℕ → E) (hf : ∀ n, n ≠ 0 → n ≠ 1 → f n = 0) :
    HasSum f (f 0 + f 1) := by
  let g : ℕ → E := fun n ↦ (if n = 0 then f 0 else 0) + (if n = 1 then f 1 else 0)
  have hg : g = f := by
    funext n; by_cases hn0 : n = 0
    · subst hn0; simp [g]
    · by_cases hn1 : n = 1
      · subst hn1; simp [g]
      · simp [g, hn0, hn1, hf n hn0 hn1]
  have hs : HasSum g (f 0 + f 1) := (hasSum_ite_eq 0 (f 0)).add (hasSum_ite_eq 1 (f 1))
  rwa [hg] at hs

/-- Counterexample on `EuclideanSpace ℝ (Fin 2)` showing that for a `(1/2, 3)`-$K$-$b$-frame
with closed-range `K`, `bFrameCLM b x` need not map `K.range` into `K.range` (so `bFrameCLM b x`
is not an endomorphism of `K.range`). -/
theorem exists_isKBFrame_not_mapsTo_range_bFrameCLM :
    ∃ (b : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsClosed (K.range : Set (EuclideanSpace ℝ (Fin 2))) ∧ IsKBFrameWithBounds b K x (1 / 2) 3 ∧
        ∃ z ∈ K.range, bFrameCLM b x z ∉ K.range := by
  let Z₀ := EuclideanSpace ℝ (Fin 2)
  let b : ℝ →L[ℝ] Z₀ →L[ℝ] Z₀ := ContinuousLinearMap.lsmul ℝ ℝ
  let e₀ : Z₀ := EuclideanSpace.single 0 1
  let e₁ : Z₀ := EuclideanSpace.single 1 1
  let x : ℕ → Z₀ := fun n ↦ if n = 0 then e₀ + e₁ else if n = 1 then e₁ else 0
  have hK : IsClosed (finTwoProj0.range : Set Z₀) := Submodule.isClosed_of_finiteDimensional _
  have hsum_z : ∀ z : Z₀, HasSum (fun n ↦ ‖bDual b z (x n)‖ ^ 2)
      ((z.ofLp 0 + z.ofLp 1) ^ 2 + z.ofLp 1 ^ 2) := fun z ↦ by
    have hs := hasSum_nat_two (fun n ↦ ‖bDual b z (x n)‖ ^ 2) fun n hn0 hn1 ↦ by simp [x, hn0, hn1]
    have hval : ‖bDual b z (x 0)‖ ^ 2 + ‖bDual b z (x 1)‖ ^ 2 =
        (z.ofLp 0 + z.ofLp 1) ^ 2 + z.ofLp 1 ^ 2 := by
      rw [show x 0 = e₀ + e₁ from rfl, show x 1 = e₁ from rfl, bDual_add_right,
        bDual_lsmul_single, bDual_lsmul_single, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]
    exact hval ▸ hs
  have hframe : IsKBFrameWithBounds b finTwoProj0 x (1 / 2) 3 := by
    rw [isKBFrameWithBounds_iff]
    refine ⟨by norm_num, by norm_num, fun z ↦ ⟨(hsum_z z).summable, ?_, ?_⟩⟩
    · rw [(hsum_z z).tsum_eq, isSelfAdjoint_finTwoProj0.adjoint_eq, finTwoProj0_norm_sq]
      nlinarith [sq_nonneg (z.ofLp 0 + 2 * z.ofLp 1)]
    · rw [(hsum_z z).tsum_eq, finTwo_norm_sq]
      nlinarith [sq_nonneg (z.ofLp 0 - z.ofLp 1), sq_nonneg (z.ofLp 0)]
  have he₀_mem : e₀ ∈ finTwoProj0.range := ⟨e₀, by ext i; fin_cases i <;> simp [e₀]⟩
  have hSe₀ : bFrameCLM b x e₀ = e₀ + e₁ := by
    have h1 := hasSum_bFrameCLM hframe.isBBesselWithBound.isBBessel e₀
    have h2 := hasSum_nat_two (fun n ↦ b (bDual b e₀ (x n)) (x n)) fun n hn0 hn1 ↦ by
      simp [x, hn0, hn1]
    have hval : b (bDual b e₀ (x 0)) (x 0) + b (bDual b e₀ (x 1)) (x 1) = e₀ + e₁ := by
      rw [show x 0 = e₀ + e₁ from rfl, show x 1 = e₁ from rfl, bDual_add_right,
        bDual_lsmul_single, bDual_lsmul_single]; simp [b, e₀]
    exact h1.unique (hval ▸ h2)
  have hnot_mem : bFrameCLM b x e₀ ∉ finTwoProj0.range := by
    rw [hSe₀]; rintro ⟨w, hw⟩
    have hcoord := congrArg (fun v : Z₀ ↦ v.ofLp 1) hw
    rw [WithLp.ofLp_add, Pi.add_apply] at hcoord; simp [e₀, e₁] at hcoord
  exact ⟨b, finTwoProj0, x, hK, hframe, e₀, he₀_mem, hnot_mem⟩

/-- Explicit counterexample on `EuclideanSpace ℝ (Fin 2)` showing that for a `(1, 1)`-$K$-$b$-frame
with nontrivial closed range `K.range ≠ ⊤`, `bFrameCLM b x` is not globally injective on `Z`. -/
theorem exists_isKBFrame_not_injective_bFrameCLM :
    ∃ (b : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (K : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2))
      (x : ℕ → EuclideanSpace ℝ (Fin 2)),
      IsClosed (K.range : Set (EuclideanSpace ℝ (Fin 2))) ∧ K.range ≠ ⊥ ∧
        IsKBFrameWithBounds b K x 1 1 ∧ ¬ Function.Injective (bFrameCLM b x) := by
  let Z₀ := EuclideanSpace ℝ (Fin 2)
  let b : ℝ →L[ℝ] Z₀ →L[ℝ] Z₀ := ContinuousLinearMap.lsmul ℝ ℝ
  let e₀ : Z₀ := EuclideanSpace.single 0 1
  let e₁ : Z₀ := EuclideanSpace.single 1 1
  let x : ℕ → Z₀ := fun n ↦ if n = 0 then e₀ else 0
  have hK : IsClosed (finTwoProj0.range : Set Z₀) := Submodule.isClosed_of_finiteDimensional _
  have hsum_z : ∀ z : Z₀, HasSum (fun n ↦ ‖bDual b z (x n)‖ ^ 2) (z.ofLp 0 ^ 2) := fun z ↦ by
    have hf : ‖bDual b z (x 0)‖ ^ 2 = z.ofLp 0 ^ 2 := by
      rw [show x 0 = e₀ from rfl, bDual_lsmul_single, Real.norm_eq_abs, sq_abs]
    exact hf ▸ hasSum_single 0 fun n hn ↦ by simp [x, hn]
  have hframe : IsKBFrameWithBounds b finTwoProj0 x 1 1 := by
    rw [isKBFrameWithBounds_iff]
    refine ⟨zero_lt_one, le_rfl, fun z ↦ ⟨(hsum_z z).summable, ?_, ?_⟩⟩
    · rw [(hsum_z z).tsum_eq, one_mul, isSelfAdjoint_finTwoProj0.adjoint_eq, finTwoProj0_norm_sq]
    · rw [(hsum_z z).tsum_eq, one_mul, finTwo_norm_sq]; linarith [sq_nonneg (z.ofLp 1)]
  have hrange_ne : finTwoProj0.range ≠ ⊥ := fun hbot ↦ by
    have hmem : finTwoProj0 e₀ ∈ finTwoProj0.range := LinearMap.mem_range_self _ e₀
    rw [hbot, Submodule.mem_bot] at hmem
    have hcoord := congrArg (fun v : Z₀ ↦ v.ofLp 0) hmem; simp [e₀] at hcoord
  have hnot_inj : ¬ Function.Injective (bFrameCLM b x) := fun hinj ↦ by
    have hSe₁ : bFrameCLM b x e₁ = 0 := by
      have h1 := hasSum_bFrameCLM hframe.isBBesselWithBound.isBBessel e₁
      have hfun : (fun n ↦ b (bDual b e₁ (x n)) (x n)) = 0 := by
        funext n; by_cases hn : n = 0
        · subst hn; rw [show x 0 = e₀ from rfl, show b = ContinuousLinearMap.lsmul ℝ ℝ from rfl,
            bDual_lsmul_single]; simp [e₁]
        · simp [x, hn]
      exact (hfun ▸ h1).unique hasSum_zero
    have hcoord := congrArg (fun v : Z₀ ↦ v.ofLp 1)
      (hinj (hSe₁.trans (map_zero (bFrameCLM b x)).symm)); simp [e₁] at hcoord
  exact ⟨b, finTwoProj0, x, hK, hrange_ne, hframe, hnot_inj⟩

end Papers.arxiv_2303_16057
