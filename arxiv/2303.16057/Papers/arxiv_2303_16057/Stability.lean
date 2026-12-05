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

public import Papers.arxiv_2303_16057.BAdjointExamples
public import Papers.arxiv_2303_16057.KBFrameCharacterizations

/-!
# Stability of $b$-Frames and $K$-$b$-Frames

This module formalizes the first part of Section 2.4 (*Stability and Preserving*, `main.tex` lines
818–890) of Chaimae Mezzat, Samir Kabbaj, and Abdelkarim Bourouihia, *"$K$-$b$-frames for Hilbert
spaces and the $b$-adjoint operator"* (`arXiv:2303.16057v1`), under standard Lean axioms.
Preservation under operators admitting a $b$-adjoint (`main.tex` lines 892–930) lives in
`Papers.arxiv_2303_16057.BAdjointPreservation`.

## Main results and source correspondence

* **Sums of $b$-Bessel, $b$-frame, and $K$-$b$-frame families** (Proposition 2.3, `main.tex`
  lines 821–847; Corollary 2.2, `main.tex` lines 850–856):
  `bAnalysisCLM_add`, `IsBBesselWithBound.add`, `IsBBessel.add`, `IsKBBesselWithBound.add`,
  `bSynthesisCLM_add`, `opNorm_bSynthesisCLM_add_le`, `isKBFrame_add_of_range_le`,
  `isBFrame_add_of_surjective`, `IsBFrameWithBounds.add_of_lt`, `IsKBFrameWithBounds.add_of_lt`,
  and counterexamples `exists_isBFrame_add_not_isBFrame` and
  `exists_isBFrame_add_isBComplete_not_isBFrame` showing that sums of $b$-frames need not satisfy
  a lower frame bound even when `DenseRange (fun p ↦ b p.1 p.2)`, `bLinearSpan b = ⊤`, and
  `x + y` is $b$-complete.
* **Range dominance** (Proposition 2.4, `main.tex` lines 858–874):
  `IsKBFrameWithBounds.of_range_le` and `IsKBFrame.of_range_le`.
* **Intertwining operator characterization via a $b$-orthonormal basis** (Theorem 2.6,
  `main.tex` lines 876–890): `bIntertwiner`, `bIntertwiner_def`,
  `bIntertwiner_apply`, `bIntertwiner_apply_b`,
  `IsBOrthonormalBasis.bSynthesisCLM_comp_bAnalysisCLM`, `range_bIntertwiner`,
  `isKBFrame_of_exists_surjective_intertwiner`, `isKBFrame_iff_exists_intertwiner_range_le`,
  `isBFrame_iff_exists_surjective_intertwiner`, and counterexample
  `exists_isKBFrame_not_exists_surjective_intertwiner` showing that a $K$-$b$-frame with
  `K.range ≠ ⊤` need not admit a globally surjective intertwiner `Ω : Z →L[𝕜] Z`.
-/

public section

noncomputable section

open Filter Set Topology ContinuousLinearMap
open scoped ComplexOrder ENNReal InnerProduct InnerProductSpace NNReal ComplexConjugate lp

namespace Papers.arxiv_2303_16057

/-! ### Sums of $b$-Bessel, $b$-frame, and $K$-$b$-frame families -/

section FrameSum

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

private lemma summable_norm_bDual_add_sq {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B}
    (hx : IsBBessel b x) (hy : IsBBessel b y) (z : Z) :
    Summable (fun i ↦ ‖bDual b z (x i + y i)‖ ^ 2) := by
  obtain ⟨Bx, hBx⟩ := isBBessel_iff.mp hx
  obtain ⟨By, hBy⟩ := isBBessel_iff.mp hy
  refine Summable.of_nonneg_of_le (fun _ ↦ sq_nonneg _) (fun i ↦ ?_)
    (((hBx.summable z).add (hBy.summable z)).mul_left 2)
  rw [bDual_add_right]
  have htri : ‖bDual b z (x i) + bDual b z (y i)‖ ≤ ‖bDual b z (x i)‖ + ‖bDual b z (y i)‖ :=
    norm_add_le _ _
  have h1 : ‖bDual b z (x i) + bDual b z (y i)‖ ^ 2 ≤
      (‖bDual b z (x i)‖ + ‖bDual b z (y i)‖) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) htri 2
  have h2 : (‖bDual b z (x i)‖ + ‖bDual b z (y i)‖) ^ 2 ≤
      2 * (‖bDual b z (x i)‖ ^ 2 + ‖bDual b z (y i)‖ ^ 2) := by
    nlinarith [sq_nonneg (‖bDual b z (x i)‖ - ‖bDual b z (y i)‖)]
  exact h1.trans h2

private lemma isBBessel_add_aux {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B}
    (hx : IsBBessel b x) (hy : IsBBessel b y) :
    IsBBessel b (fun i ↦ x i + y i) := by
  obtain ⟨Bx, hBx⟩ := isBBessel_iff.mp hx
  obtain ⟨By, hBy⟩ := isBBessel_iff.mp hy
  refine isBBessel_iff.mpr
    ⟨2 * (Bx + By), isBBesselWithBound_iff.mpr
      ⟨mul_nonneg zero_le_two (add_nonneg hBx.nonneg hBy.nonneg), fun z ↦
        ⟨summable_norm_bDual_add_sq hx hy z, ?_⟩⟩⟩
  have hsum : Summable (fun i ↦ 2 * (‖bDual b z (x i)‖ ^ 2 + ‖bDual b z (y i)‖ ^ 2)) :=
    ((hBx.summable z).add (hBy.summable z)).mul_left 2
  calc
    (∑' i, ‖bDual b z (x i + y i)‖ ^ 2)
        ≤ ∑' i, 2 * (‖bDual b z (x i)‖ ^ 2 + ‖bDual b z (y i)‖ ^ 2) := by
          refine (summable_norm_bDual_add_sq hx hy z).tsum_le_tsum (fun i ↦ ?_) hsum
          rw [bDual_add_right]
          have htri : ‖bDual b z (x i) + bDual b z (y i)‖ ≤ ‖bDual b z (x i)‖ + ‖bDual b z (y i)‖ :=
            norm_add_le _ _
          nlinarith [norm_nonneg (bDual b z (x i) + bDual b z (y i)),
            sq_nonneg (‖bDual b z (x i)‖ - ‖bDual b z (y i)‖)]
    _ = 2 * ((∑' i, ‖bDual b z (x i)‖ ^ 2) + (∑' i, ‖bDual b z (y i)‖ ^ 2)) := by
          rw [tsum_mul_left, ((hBx.summable z).tsum_add (hBy.summable z))]
    _ ≤ 2 * (Bx * ‖z‖ ^ 2 + By * ‖z‖ ^ 2) := by
          gcongr
          · exact hBx.tsum_le z
          · exact hBy.tsum_le z
    _ = 2 * (Bx + By) * ‖z‖ ^ 2 := by ring

/-- Pointwise addition of two $b$-Bessel families satisfies
`bAnalysisCLM b (fun i ↦ x i + y i) = bAnalysisCLM b x + bAnalysisCLM b y`. -/
theorem bAnalysisCLM_add {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B}
    (hx : IsBBessel b x) (hy : IsBBessel b y) :
    bAnalysisCLM b (fun i ↦ x i + y i) = bAnalysisCLM b x + bAnalysisCLM b y := by
  have hxy := isBBessel_add_aux hx hy
  ext z i
  simp [bAnalysisCLM_apply hxy, bAnalysisCLM_apply hx, bAnalysisCLM_apply hy, bDual_add_right]

/-- **Sharp Bessel Bound for Sums.** If `x` is `B_x`-$b$-Besselian and `y` is `B_y`-$b$-Besselian,
then `fun i ↦ x i + y i` is `(√B_x + √B_y) ^ 2`-$b$-Besselian. -/
theorem IsBBesselWithBound.add {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B} {Bx By : ℝ}
    (hx : IsBBesselWithBound b x Bx) (hy : IsBBesselWithBound b y By) :
    IsBBesselWithBound b (fun i ↦ x i + y i) ((Real.sqrt Bx + Real.sqrt By) ^ 2) := by
  have hxy := isBBessel_add_aux hx.isBBessel hy.isBBessel
  refine isBBesselWithBound_iff.mpr
    ⟨sq_nonneg _, fun z ↦ ⟨summable_norm_bDual_add_sq hx.isBBessel hy.isBBessel z, ?_⟩⟩
  have hnorm : ‖bAnalysisCLM b (fun i ↦ x i + y i) z‖ ≤
      (Real.sqrt Bx + Real.sqrt By) * ‖z‖ := by
    rw [bAnalysisCLM_add hx.isBBessel hy.isBBessel, add_apply]
    calc
      ‖bAnalysisCLM b x z + bAnalysisCLM b y z‖
          ≤ ‖bAnalysisCLM b x z‖ + ‖bAnalysisCLM b y z‖ := norm_add_le _ _
      _ ≤ ‖bAnalysisCLM b x‖ * ‖z‖ + ‖bAnalysisCLM b y‖ * ‖z‖ :=
          add_le_add ((bAnalysisCLM b x).le_opNorm z) ((bAnalysisCLM b y).le_opNorm z)
      _ ≤ Real.sqrt Bx * ‖z‖ + Real.sqrt By * ‖z‖ := by
          gcongr
          · exact hx.opNorm_bAnalysisCLM_le
          · exact hy.opNorm_bAnalysisCLM_le
      _ = (Real.sqrt Bx + Real.sqrt By) * ‖z‖ := by ring
  rw [← norm_bAnalysisCLM_apply_sq hxy z]
  calc
    ‖bAnalysisCLM b (fun i ↦ x i + y i) z‖ ^ 2
        ≤ ((Real.sqrt Bx + Real.sqrt By) * ‖z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hnorm 2
    _ = (Real.sqrt Bx + Real.sqrt By) ^ 2 * ‖z‖ ^ 2 := by ring

/-- The pointwise sum of two $b$-Besselian families is $b$-Besselian. -/
theorem IsBBessel.add {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B}
    (hx : IsBBessel b x) (hy : IsBBessel b y) :
    IsBBessel b (fun i ↦ x i + y i) :=
  isBBessel_add_aux hx hy

/-- If `x` is `B_x`-$K$-$b$-Besselian and `y` is `B_y`-$K$-$b$-Besselian, then `fun i ↦ x i + y i`
is `(√B_x + √B_y) ^ 2`-$K$-$b$-Besselian. -/
theorem IsKBBesselWithBound.add {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x y : ι → B}
    {Bx By : ℝ} (hx : IsKBBesselWithBound b K x Bx) (hy : IsKBBesselWithBound b K y By) :
    IsKBBesselWithBound b K (fun i ↦ x i + y i) ((Real.sqrt Bx + Real.sqrt By) ^ 2) :=
  isKBBesselWithBound_iff_isBBesselWithBound.mpr
    (IsBBesselWithBound.add (isKBBesselWithBound_iff_isBBesselWithBound.mp hx)
      (isKBBesselWithBound_iff_isBBesselWithBound.mp hy))

/-- **Synthesis Operator Additivity.** For two $b$-Bessel families `x` and `y`,
`bSynthesisCLM b (fun i ↦ x i + y i) = bSynthesisCLM b x + bSynthesisCLM b y`. -/
theorem bSynthesisCLM_add {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B}
    (hx : IsBBessel b x) (hy : IsBBessel b y) :
    bSynthesisCLM b (fun i ↦ x i + y i) = bSynthesisCLM b x + bSynthesisCLM b y := by
  rw [← adjoint_bAnalysisCLM, ← adjoint_bAnalysisCLM, ← adjoint_bAnalysisCLM,
    bAnalysisCLM_add hx hy, map_add]

/-- Operator norm bound `‖bSynthesisCLM b (fun i ↦ x i + y i)‖ ≤ √B_x + √B_y` for the sum of two
$b$-Bessel families with bounds `B_x` and `B_y`. -/
theorem opNorm_bSynthesisCLM_add_le {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B} {Bx By : ℝ}
    (hx : IsBBesselWithBound b x Bx) (hy : IsBBesselWithBound b y By) :
    ‖bSynthesisCLM b (fun i ↦ x i + y i)‖ ≤ Real.sqrt Bx + Real.sqrt By := by
  rw [bSynthesisCLM_add hx.isBBessel hy.isBBessel]
  exact (norm_add_le _ _).trans
    (add_le_add hx.opNorm_bSynthesisCLM_le hy.opNorm_bSynthesisCLM_le)

/-- **Repaired Sum Theorem for $K$-$b$-Frames.** If `x` and `y` are $K$-$b$-frames and
`K.range ≤ (bSynthesisCLM b (fun i ↦ x i + y i)).range`, then `fun i ↦ x i + y i` is a
$K$-$b$-frame for `Z`. -/
theorem isKBFrame_add_of_range_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x y : ι → B}
    (hx : IsKBFrame b K x) (hy : IsKBFrame b K y)
    (hrange : K.range ≤ (bSynthesisCLM b (fun i ↦ x i + y i)).range) :
    IsKBFrame b K (fun i ↦ x i + y i) := by
  obtain ⟨Ax, Bx, hBx⟩ := isKBFrame_iff.mp hx
  obtain ⟨Ay, By, hBy⟩ := isKBFrame_iff.mp hy
  exact isKBFrame_iff_range_le_bSynthesisCLM.mpr
    ⟨hBx.isBBesselWithBound.isBBessel.add hBy.isBBesselWithBound.isBBessel, hrange⟩

/-- **Repaired Sum Theorem for $b$-Frames.** If `x` and `y` are $b$-frames and
`bSynthesisCLM b (fun i ↦ x i + y i)` is surjective, then `fun i ↦ x i + y i` is a $b$-frame. -/
theorem isBFrame_add_of_surjective {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B}
    (hx : IsBFrame b x) (hy : IsBFrame b y)
    (hsurj : Function.Surjective (bSynthesisCLM b (fun i ↦ x i + y i))) :
    IsBFrame b (fun i ↦ x i + y i) := by
  rw [← isKBFrame_id_iff] at hx hy ⊢
  refine isKBFrame_add_of_range_le hx hy fun z _ ↦ ?_
  obtain ⟨c, rfl⟩ := hsurj z
  exact ⟨c, rfl⟩

/-- **Perturbation Bound for Sums of $b$-Frames.** If `x` is an `(A_x, B_x)`-$b$-frame and `y` is
`B_y`-$b$-Besselian with `B_y < A_x`, then `fun i ↦ x i + y i` is a
`((√A_x - √B_y) ^ 2, (√B_x + √B_y) ^ 2)`-$b$-frame. -/
theorem IsBFrameWithBounds.add_of_lt {b : H →L[𝕜] B →L[𝕜] Z} {x y : ι → B} {Ax Bx By : ℝ}
    (hx : IsBFrameWithBounds b x Ax Bx) (hy : IsBBesselWithBound b y By) (hlt : By < Ax) :
    IsBFrameWithBounds b (fun i ↦ x i + y i)
      ((Real.sqrt Ax - Real.sqrt By) ^ 2) ((Real.sqrt Bx + Real.sqrt By) ^ 2) := by
  obtain ⟨hAx_pos, hAxBx_le, hbound_x⟩ := isBFrameWithBounds_iff.mp hx
  have hub := hx.isBBesselWithBound.add hy
  have hxy := hub.isBBessel
  have hdiff_pos : 0 < Real.sqrt Ax - Real.sqrt By :=
    sub_pos.mpr (Real.sqrt_lt_sqrt hy.nonneg hlt)
  have hle_bounds : (Real.sqrt Ax - Real.sqrt By) ^ 2 ≤ (Real.sqrt Bx + Real.sqrt By) ^ 2 := by
    refine pow_le_pow_left₀ hdiff_pos.le ?_ 2
    have hAxBx : Real.sqrt Ax ≤ Real.sqrt Bx := Real.sqrt_le_sqrt hAxBx_le
    linarith [Real.sqrt_nonneg By]
  refine isBFrameWithBounds_iff.mpr
    ⟨sq_pos_of_pos hdiff_pos, hle_bounds, fun z ↦ ⟨hub.summable z, ?_, hub.tsum_le z⟩⟩
  have hAx_le : Real.sqrt Ax * ‖z‖ ≤ ‖bAnalysisCLM b x z‖ := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg Ax) (norm_nonneg z)),
      ← Real.sqrt_sq (norm_nonneg (bAnalysisCLM b x z))]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_bAnalysisCLM_apply_sq hx.isBBesselWithBound.isBBessel z, mul_pow,
      Real.sq_sqrt hAx_pos.le]
    exact (hbound_x z).2.1
  have hBy_le : ‖bAnalysisCLM b y z‖ ≤ Real.sqrt By * ‖z‖ :=
    ((bAnalysisCLM b y).le_opNorm z).trans
      (mul_le_mul_of_nonneg_right hy.opNorm_bAnalysisCLM_le (norm_nonneg z))
  have hlow_norm : (Real.sqrt Ax - Real.sqrt By) * ‖z‖ ≤
      ‖bAnalysisCLM b (fun i ↦ x i + y i) z‖ := by
    rw [bAnalysisCLM_add hx.isBBesselWithBound.isBBessel hy.isBBessel, add_apply]
    have hrev : ‖bAnalysisCLM b x z‖ - ‖bAnalysisCLM b y z‖ ≤
        ‖bAnalysisCLM b x z + bAnalysisCLM b y z‖ := by
      simpa using norm_sub_norm_le (bAnalysisCLM b x z) (-bAnalysisCLM b y z)
    linarith
  rw [← norm_bAnalysisCLM_apply_sq hxy z]
  calc
    (Real.sqrt Ax - Real.sqrt By) ^ 2 * ‖z‖ ^ 2
        = ((Real.sqrt Ax - Real.sqrt By) * ‖z‖) ^ 2 := by ring
    _ ≤ ‖bAnalysisCLM b (fun i ↦ x i + y i) z‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hdiff_pos.le (norm_nonneg z)) hlow_norm 2

/-- **Perturbation Bound on `K.range` for Sums of $K$-$b$-Frames.** If `x` is an
`(A_x, B_x)`-$K$-$b$-frame with `K.range` closed and `y` is `B_y`-$b$-Besselian with
`B_y * ‖K.moorePenrose hK‖ ^ 2 < A_x`, then `fun i ↦ x i + y i` is a $K$-$b$-frame on `K.range`. -/
theorem IsKBFrameWithBounds.add_of_lt {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z} {x y : ι → B}
    {Ax Bx By : ℝ} (hx : IsKBFrameWithBounds b K x Ax Bx)
    (hK : IsClosed (K.range : Set Z)) (hy : IsBBesselWithBound b y By)
    (hlt : By * ‖K.moorePenrose hK‖ ^ 2 < Ax) :
    IsKBFrameOnWithBounds b K K.range (fun i ↦ x i + y i)
      ((Real.sqrt Ax - Real.sqrt By * ‖K.moorePenrose hK‖) ^ 2)
      ((Real.sqrt Bx + Real.sqrt By) ^ 2) := by
  have hub := hx.isBBesselWithBound.add hy
  have hxy := hub.isBBessel
  set c : ℝ := Real.sqrt By * ‖K.moorePenrose hK‖
  have hc_nonneg : 0 ≤ c := mul_nonneg (Real.sqrt_nonneg By) (norm_nonneg _)
  have hc_sq : c ^ 2 = By * ‖K.moorePenrose hK‖ ^ 2 := by
    dsimp [c]; rw [mul_pow, Real.sq_sqrt hy.nonneg]
  have hdiff_pos : 0 < Real.sqrt Ax - c := by
    refine sub_pos.mpr ?_
    rw [← Real.sqrt_sq hc_nonneg, hc_sq]
    exact Real.sqrt_lt_sqrt (mul_nonneg hy.nonneg (sq_nonneg _)) hlt
  have hle_bounds : (Real.sqrt Ax - c) ^ 2 ≤ (Real.sqrt Bx + Real.sqrt By) ^ 2 := by
    refine pow_le_pow_left₀ hdiff_pos.le ?_ 2
    have hAxBx : Real.sqrt Ax ≤ Real.sqrt Bx := Real.sqrt_le_sqrt hx.le
    linarith [Real.sqrt_nonneg By]
  refine isKBFrameOnWithBounds_iff.mpr
    ⟨sq_pos_of_pos hdiff_pos, hle_bounds, fun z hz ↦ ⟨hub.summable z, ?_, hub.tsum_le z⟩⟩
  have hAx_le : Real.sqrt Ax * ‖K.adjoint z‖ ≤ ‖bAnalysisCLM b x z‖ := by
    rw [← Real.sqrt_sq (mul_nonneg (Real.sqrt_nonneg Ax) (norm_nonneg (K.adjoint z))),
      ← Real.sqrt_sq (norm_nonneg (bAnalysisCLM b x z))]
    refine Real.sqrt_le_sqrt ?_
    rw [norm_bAnalysisCLM_apply_sq hx.isBBesselWithBound.isBBessel z, mul_pow,
      Real.sq_sqrt hx.lower_pos.le]
    exact hx.lower_le z
  have hz_eq : z = K (K.moorePenrose hK z) := (K.apply_moorePenrose_of_mem_range hK hz).symm
  have hz_le : ‖z‖ ≤ ‖K.moorePenrose hK‖ * ‖K.adjoint z‖ := by
    have hinner : ‖z‖ ^ 2 ≤ ‖K.moorePenrose hK z‖ * ‖K.adjoint z‖ := by
      calc
        ‖z‖ ^ 2 = RCLike.re ⟪z, z⟫_𝕜 := (inner_self_eq_norm_sq (𝕜 := 𝕜) z).symm
        _ = RCLike.re ⟪K (K.moorePenrose hK z), z⟫_𝕜 := by rw [← hz_eq]
        _ = RCLike.re ⟪K.moorePenrose hK z, K.adjoint z⟫_𝕜 := by rw [adjoint_inner_right]
        _ ≤ ‖⟪K.moorePenrose hK z, K.adjoint z⟫_𝕜‖ := RCLike.re_le_norm _
        _ ≤ ‖K.moorePenrose hK z‖ * ‖K.adjoint z‖ := norm_inner_le_norm _ _
    have hmp : ‖K.moorePenrose hK z‖ ≤ ‖K.moorePenrose hK‖ * ‖z‖ :=
      (K.moorePenrose hK).le_opNorm z
    by_cases hz0 : z = 0
    · simp [hz0]
    · have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hz0
      have hsq : ‖z‖ ^ 2 ≤ ‖z‖ * (‖K.moorePenrose hK‖ * ‖K.adjoint z‖) := by
        nlinarith [norm_nonneg (K.adjoint z)]
      nlinarith [sq ‖z‖]
  have hBy_le : ‖bAnalysisCLM b y z‖ ≤ c * ‖K.adjoint z‖ := by
    calc
      ‖bAnalysisCLM b y z‖ ≤ ‖bAnalysisCLM b y‖ * ‖z‖ := (bAnalysisCLM b y).le_opNorm z
      _ ≤ Real.sqrt By * (‖K.moorePenrose hK‖ * ‖K.adjoint z‖) :=
          mul_le_mul hy.opNorm_bAnalysisCLM_le hz_le (norm_nonneg z) (Real.sqrt_nonneg By)
      _ = c * ‖K.adjoint z‖ := by dsimp [c]; ring
  have hlow_norm : (Real.sqrt Ax - c) * ‖K.adjoint z‖ ≤
      ‖bAnalysisCLM b (fun i ↦ x i + y i) z‖ := by
    rw [bAnalysisCLM_add hx.isBBesselWithBound.isBBessel hy.isBBessel, add_apply]
    have hrev : ‖bAnalysisCLM b x z‖ - ‖bAnalysisCLM b y z‖ ≤
        ‖bAnalysisCLM b x z + bAnalysisCLM b y z‖ := by
      simpa using norm_sub_norm_le (bAnalysisCLM b x z) (-bAnalysisCLM b y z)
    linarith
  rw [← norm_bAnalysisCLM_apply_sq hxy z]
  calc
    (Real.sqrt Ax - c) ^ 2 * ‖K.adjoint z‖ ^ 2
        = ((Real.sqrt Ax - c) * ‖K.adjoint z‖) ^ 2 := by ring
    _ ≤ ‖bAnalysisCLM b (fun i ↦ x i + y i) z‖ ^ 2 :=
        pow_le_pow_left₀ (mul_nonneg hdiff_pos.le (norm_nonneg _)) hlow_norm 2

/-- **Counterexample to Unrestricted Frame Additivity.** Even when
`DenseRange (fun p ↦ b p.1 p.2)` and `bLinearSpan b = ⊤` is dense, the sum `x + (-x) = 0` of two
`(1, 1)`-$b$-frames fails to be a $b$-frame (and fails to be a $K$-$b$-frame on `K.range` for
every nonzero `K`). -/
theorem exists_isBFrame_add_not_isBFrame :
    ∃ (b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ) (x y : ℕ → ℂ),
      DenseRange (fun p : ℂ × ℂ ↦ b p.1 p.2) ∧
      Dense (bLinearSpan b : Set ℂ) ∧
      IsBFrameWithBounds b x 1 1 ∧
      IsBFrameWithBounds b y 1 1 ∧
      ¬ IsBFrame b (fun i ↦ x i + y i) := by
  let b : ℂ →L[ℂ] ℂ →L[ℂ] ℂ := ContinuousLinearMap.mul ℂ ℂ
  let x : ℕ → ℂ := fun n ↦ if n = 0 then 1 else 0
  let y : ℕ → ℂ := fun n ↦ -x n
  have hdenseRange : DenseRange (fun p : ℂ × ℂ ↦ b p.1 p.2) :=
    Function.Surjective.denseRange fun z ↦ ⟨(z, 1), by simp [b]⟩
  have hdense : Dense (bLinearSpan b : Set ℂ) := by
    refine dense_iff_closure_eq.mpr (Set.eq_univ_of_forall fun z ↦ subset_closure ?_)
    have hb : b z 1 = z := by simp [b]
    exact hb ▸ apply_mem_bLinearSpan b z 1
  have hbDual : ∀ (z u : ℂ), bDual b z u = starRingEnd ℂ u * z := fun z u ↦
    ext_inner_right ℂ fun h ↦ by
      rw [inner_bDual_left]
      simp [b, RCLike.inner_apply]
      ring
  have hx : IsBFrameWithBounds b x 1 1 := by
    refine isBFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦ ?_⟩
    have hterm : (fun i : ℕ ↦ ‖bDual b z (x i)‖ ^ 2) =
        fun i : ℕ ↦ if i = 0 then ‖z‖ ^ 2 else 0 := by
      ext i; by_cases hi : i = 0 <;> simp [x, hbDual, hi]
    rw [hterm]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun i hi ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.notMem_singleton.mp hi),
      ?_, ?_⟩ <;> simp
  have hy : IsBFrameWithBounds b y 1 1 := by
    refine isBFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦ ?_⟩
    have hterm : (fun i : ℕ ↦ ‖bDual b z (y i)‖ ^ 2) =
        fun i : ℕ ↦ if i = 0 then ‖z‖ ^ 2 else 0 := by
      ext i; by_cases hi : i = 0 <;> simp [y, x, hbDual, hi]
    rw [hterm]
    refine ⟨summable_of_ne_finset_zero (s := {0}) fun i hi ↦
      ite_eq_right_iff.mpr fun h0 ↦ absurd h0 (Finset.notMem_singleton.mp hi),
      ?_, ?_⟩ <;> simp
  refine ⟨b, x, y, hdenseRange, hdense, hx, hy, fun hframe ↦ ?_⟩
  obtain ⟨A, B₀, hframeAB⟩ := isBFrame_iff.mp hframe
  obtain ⟨hA, _, hbound⟩ := isBFrameWithBounds_iff.mp hframeAB
  have hzero : ∀ i : ℕ, x i + y i = 0 := fun i ↦ add_neg_cancel (x i)
  have h1 := (hbound (1 : ℂ)).2.1
  simp only [hzero, bDual_zero_right, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, tsum_zero, norm_one, one_pow, mul_one] at h1
  linarith

/-- **Infinite-Dimensional Counterexample Even Under $b$-Completeness.** On `H = ℂ`,
`B = lp (fun _ : ℕ ↦ ℂ) 1`, and `Z = lp (fun _ : ℕ ↦ ℂ) 2` with `lpOneScalarBilinear` (which has
`DenseRange`), taking `x n = lp.single 1 n 1` and `y n = lp.single 1 n (-(1 - 1 / (n + 2 : ℂ)))`
gives two $b$-frames whose sum `x + y` is $b$-complete (`IsBComplete b (fun i ↦ x i + y i)`), yet
fails to be a $b$-frame because its frame operator spectrum accumulates at `0`. -/
theorem exists_isBFrame_add_isBComplete_not_isBFrame :
    ∃ (x y : ℕ → lp (fun _ : ℕ ↦ ℂ) 1),
      DenseRange (fun p : ℂ × lp (fun _ : ℕ ↦ ℂ) 1 ↦ lpOneScalarBilinear p.1 p.2) ∧
      IsBFrameWithBounds lpOneScalarBilinear x 1 1 ∧
      IsBFrameWithBounds lpOneScalarBilinear y (1 / 4) 1 ∧
      IsBComplete lpOneScalarBilinear (fun i ↦ x i + y i) ∧
      ¬ IsBFrame lpOneScalarBilinear (fun i ↦ x i + y i) := by
  let x : ℕ → lp (fun _ : ℕ ↦ ℂ) 1 := fun n ↦ lp.single 1 n (1 : ℂ)
  let c : ℕ → ℂ := fun n ↦ -(1 - 1 / ((n : ℂ) + 2))
  let y : ℕ → lp (fun _ : ℕ ↦ ℂ) 1 := fun n ↦ lp.single 1 n (c n)
  have hbDual_single : ∀ (z : lp (fun _ : ℕ ↦ ℂ) 2) (n : ℕ) (a : ℂ),
      bDual lpOneScalarBilinear z (lp.single 1 n a) = starRingEnd ℂ a * z n := by
    intro z n a
    refine ext_inner_right ℂ fun h ↦ ?_
    rw [inner_bDual_left, lp.inner_eq_tsum]
    have hterm : (fun k : ℕ ↦ ⟪z k, lpOneScalarBilinear h (lp.single 1 n a) k⟫_ℂ) =
        fun k : ℕ ↦ if k = n then ⟪z n, h * a⟫_ℂ else 0 := by
      ext k
      rw [lpOneScalarBilinear_apply]
      by_cases hk : k = n
      · subst hk; simp [lp.single_apply]
      · simp [lp.single_apply, hk]
    rw [hterm, tsum_ite_eq n]
    simp only [RCLike.inner_apply, map_mul, starRingEnd_self_apply]
    ring
  have h2 : ((2 : ℝ≥0∞).toReal : ℝ) = 2 := by norm_num
  have hsum_z : ∀ z : lp (fun _ : ℕ ↦ ℂ) 2,
      HasSum (fun n : ℕ ↦ ‖z n‖ ^ 2) (‖z‖ ^ 2) := by
    intro z
    have hs := lp.hasSum_norm (by norm_num : 0 < (2 : ℝ≥0∞).toReal) z
    rw [h2] at hs
    simpa [Real.rpow_two] using hs
  have hx : IsBFrameWithBounds lpOneScalarBilinear x 1 1 := by
    refine isBFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦ ?_⟩
    have hterm : (fun n : ℕ ↦ ‖bDual lpOneScalarBilinear z (x n)‖ ^ 2) =
        fun n : ℕ ↦ ‖z n‖ ^ 2 := by
      ext n; simp [x, hbDual_single]
    rw [hterm]
    exact ⟨(hsum_z z).summable, by rw [(hsum_z z).tsum_eq, one_mul],
      by rw [(hsum_z z).tsum_eq, one_mul]⟩
  have hc_bounds : ∀ n : ℕ, (1 / 2 : ℝ) ≤ ‖c n‖ ∧ ‖c n‖ ≤ 1 := by
    intro n
    have hreal : c n = ((-(1 - 1 / ((n : ℝ) + 2)) : ℝ) : ℂ) := by
      dsimp [c]; push_cast; rfl
    rw [hreal, Complex.norm_real, Real.norm_eq_abs, abs_neg]
    have hn_pos : (0 : ℝ) < (n : ℝ) + 2 := by positivity
    have hfrac_pos : 0 < 1 / ((n : ℝ) + 2) := one_div_pos.mpr hn_pos
    have hfrac_le : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := by
      rw [one_div_le_one_div hn_pos (by norm_num : (0 : ℝ) < 2)]
      linarith [Nat.cast_nonneg (α := ℝ) n]
    rw [abs_of_nonneg (by linarith)]
    exact ⟨by linarith, by linarith⟩
  have hy : IsBFrameWithBounds lpOneScalarBilinear y (1 / 4) 1 := by
    refine isBFrameWithBounds_iff.mpr ⟨by norm_num, by norm_num, fun z ↦ ?_⟩
    have hterm : (fun n : ℕ ↦ ‖bDual lpOneScalarBilinear z (y n)‖ ^ 2) =
        fun n : ℕ ↦ ‖c n‖ ^ 2 * ‖z n‖ ^ 2 := by
      ext n
      simp [y, hbDual_single, mul_pow]
    rw [hterm]
    have hsumm : Summable (fun n : ℕ ↦ ‖c n‖ ^ 2 * ‖z n‖ ^ 2) :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun n ↦ mul_le_of_le_one_left (sq_nonneg _)
          (pow_le_one₀ (norm_nonneg _) (hc_bounds n).2))
        (hsum_z z).summable
    refine ⟨hsumm, ?_, ?_⟩
    · calc
        (1 / 4 : ℝ) * ‖z‖ ^ 2 = ∑' n, (1 / 4 : ℝ) * ‖z n‖ ^ 2 := by
              rw [tsum_mul_left, (hsum_z z).tsum_eq]
        _ ≤ ∑' n, ‖c n‖ ^ 2 * ‖z n‖ ^ 2 := by
              refine ((hsum_z z).summable.mul_left (1 / 4)).tsum_le_tsum (fun n ↦ ?_) hsumm
              refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
              nlinarith [(hc_bounds n).1]
    · calc
        (∑' n, ‖c n‖ ^ 2 * ‖z n‖ ^ 2) ≤ ∑' n, ‖z n‖ ^ 2 :=
              hsumm.tsum_le_tsum (fun n ↦ mul_le_of_le_one_left (sq_nonneg _)
                (pow_le_one₀ (norm_nonneg _) (hc_bounds n).2)) (hsum_z z).summable
        _ = 1 * ‖z‖ ^ 2 := by rw [one_mul, (hsum_z z).tsum_eq]
  have hsum_single : ∀ n : ℕ, x n + y n = lp.single 1 n (1 / ((n : ℂ) + 2)) := by
    intro n
    dsimp [x, y, c]
    rw [← lp.single_add]
    congr 1
    ring
  have hcomp : IsBComplete lpOneScalarBilinear (fun i ↦ x i + y i) := by
    rw [isBComplete_iff]
    intro z hz
    ext n
    have hn := hz n
    rw [hsum_single n, hbDual_single] at hn
    have hne : (starRingEnd ℂ) (1 / ((n : ℂ) + 2)) ≠ 0 := by
      refine (map_ne_zero (starRingEnd ℂ)).mpr (one_div_ne_zero ?_)
      exact_mod_cast (by omega : n + 2 ≠ 0)
    exact (mul_eq_zero.mp hn).resolve_left hne
  refine ⟨x, y, denseRange_lpOneScalarBilinear, hx, hy, hcomp, fun hframe ↦ ?_⟩
  obtain ⟨A, B₀, hframeAB⟩ := isBFrame_iff.mp hframe
  obtain ⟨hA, _, hbound⟩ := isBFrameWithBounds_iff.mp hframeAB
  obtain ⟨N, hN⟩ := exists_nat_gt (1 / Real.sqrt A)
  have hN_pos : (0 : ℝ) < (N : ℝ) + 2 := by positivity
  have hN_gt : 1 / Real.sqrt A < (N : ℝ) + 2 := lt_trans hN (by linarith)
  have h1 := (hbound (lp.single 2 N 1)).2.1
  have htermN : (fun i : ℕ ↦ ‖bDual lpOneScalarBilinear (lp.single 2 N 1) (x i + y i)‖ ^ 2) =
      fun i : ℕ ↦ if i = N then (1 / ((N : ℝ) + 2)) ^ 2 else 0 := by
    ext i
    rw [hsum_single i, hbDual_single]
    by_cases hi : i = N
    · subst hi
      simp only [lp.coeFn_single, Pi.single_eq_same, mul_one, RCLike.norm_conj]
      rw [norm_div, norm_one]
      have hcast : ((i + 2 : ℕ) : ℂ) = (i : ℂ) + 2 := by push_cast; rfl
      rw [← hcast, RCLike.norm_natCast]; push_cast; rfl
    · simp [lp.single_apply, hi]
  rw [htermN, tsum_ite_eq,
    lp.norm_single (E := fun _ : ℕ ↦ ℂ) (by norm_num : (0 : ℝ≥0∞) < 2) N (1 : ℂ),
    norm_one, one_pow, mul_one] at h1
  have hsqrt_le : Real.sqrt A ≤ 1 / ((N : ℝ) + 2) := by
    rw [← Real.sqrt_sq (by positivity : 0 ≤ 1 / ((N : ℝ) + 2))]
    exact Real.sqrt_le_sqrt h1
  have hcontra : (1 : ℝ) < 1 := by
    calc
      (1 : ℝ) = Real.sqrt A * (1 / Real.sqrt A) :=
            (mul_one_div_cancel (Real.sqrt_pos.mpr hA).ne').symm
      _ ≤ (1 / ((N : ℝ) + 2)) * (1 / Real.sqrt A) :=
            mul_le_mul_of_nonneg_right hsqrt_le (by positivity)
      _ < (1 / ((N : ℝ) + 2)) * ((N : ℝ) + 2) :=
            mul_lt_mul_of_pos_left hN_gt (one_div_pos.mpr hN_pos)
      _ = 1 := one_div_mul_cancel hN_pos.ne'
  exact lt_irrefl 1 hcontra

end FrameSum

/-! ### Range dominance -/

section RangeDominance

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- **Range Dominance with Explicit Bounds.** If `x` is an `(A, B₀)`-$K$-$b$-frame for `Z` and
`Q.range ≤ K.range`, then there exists `lam > 0` such that `x` is an
`(A / lam ^ 2, B₀)`-$Q$-$b$-frame for `Z`. -/
theorem IsKBFrameWithBounds.of_range_le {b : H →L[𝕜] B →L[𝕜] Z} {K Q : Z →L[𝕜] Z} {x : ι → B}
    {A B₀ : ℝ} (hx : IsKBFrameWithBounds b K x A B₀) (hQK : Q.range ≤ K.range) :
    ∃ lam : ℝ, 0 < lam ∧ IsKBFrameWithBounds b Q x (A / lam ^ 2) B₀ := by
  obtain ⟨c, hc, hnorm_c⟩ := (Q.range_le_iff_exists_adjoint_norm_le K).mp hQK
  have hle_c : ∀ z : Z, ‖Q.adjoint z‖ ^ 2 ≤ c ^ 2 * ‖K.adjoint z‖ ^ 2 := fun z ↦ by
    calc ‖Q.adjoint z‖ ^ 2 ≤ (c * ‖K.adjoint z‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (hnorm_c z) 2
      _ = c ^ 2 * ‖K.adjoint z‖ ^ 2 := by ring
  set lam : ℝ := max c (Real.sqrt (A / B₀))
  have hlam_pos : 0 < lam :=
    lt_of_lt_of_le (Real.sqrt_pos.mpr (div_pos hx.lower_pos hx.upper_pos)) (le_max_right _ _)
  have hlam_ge_c : c ≤ lam := le_max_left _ _
  have hlam_ge_ratio : Real.sqrt (A / B₀) ≤ lam := le_max_right _ _
  have hA_le : A / lam ^ 2 ≤ B₀ := by
    rw [div_le_iff₀ (sq_pos_of_pos hlam_pos)]
    have hratio_sq : A / B₀ ≤ lam ^ 2 := by
      rw [← Real.sqrt_sq hlam_pos.le] at hlam_ge_ratio
      exact (Real.sqrt_le_sqrt_iff (sq_nonneg lam)).mp hlam_ge_ratio
    have hmul := mul_le_mul_of_nonneg_left hratio_sq hx.upper_pos.le
    rw [mul_div_cancel₀ _ hx.upper_pos.ne'] at hmul
    linarith
  have hc_sq_le : c ^ 2 ≤ lam ^ 2 := pow_le_pow_left₀ hc hlam_ge_c 2
  refine ⟨lam, hlam_pos, isKBFrameWithBounds_iff.mpr
    ⟨div_pos hx.lower_pos (sq_pos_of_pos hlam_pos), hA_le, fun z ↦
      ⟨hx.summable z, ?_, hx.le_upper z⟩⟩⟩
  have hdiv_le : ‖Q.adjoint z‖ ^ 2 / lam ^ 2 ≤ ‖K.adjoint z‖ ^ 2 := by
    rw [div_le_iff₀ (sq_pos_of_pos hlam_pos)]
    exact (hle_c z).trans
      ((mul_le_mul_of_nonneg_right hc_sq_le (sq_nonneg _)).trans_eq (mul_comm _ _))
  calc
    A / lam ^ 2 * ‖Q.adjoint z‖ ^ 2
        = A * (‖Q.adjoint z‖ ^ 2 / lam ^ 2) := by ring
    _ ≤ A * ‖K.adjoint z‖ ^ 2 := mul_le_mul_of_nonneg_left hdiv_le hx.lower_pos.le
    _ ≤ ∑' i, ‖bDual b z (x i)‖ ^ 2 := hx.lower_le z

/-- **Range Dominance for $K$-$b$-Frames.** If `x` is a $K$-$b$-frame for `Z` and
`Q.range ≤ K.range`, then `x` is a $Q$-$b$-frame for `Z`. -/
theorem IsKBFrame.of_range_le {b : H →L[𝕜] B →L[𝕜] Z} {K Q : Z →L[𝕜] Z} {x : ι → B}
    (hx : IsKBFrame b K x) (hQK : Q.range ≤ K.range) :
    IsKBFrame b Q x := by
  obtain ⟨A, B₀, hBx⟩ := isKBFrame_iff.mp hx
  obtain ⟨lam, _, hBQ⟩ := hBx.of_range_le hQK
  exact hBQ.isKBFrame

end RangeDominance

/-! ### Intertwining operator characterization via a $b$-orthonormal basis -/

section Intertwiner

variable {𝕜 H B Z ι : Type*} [RCLike 𝕜]
  [NormedAddCommGroup H] [InnerProductSpace 𝕜 H] [CompleteSpace H]
  [NormedAddCommGroup B] [NormedSpace 𝕜 B]
  [NormedAddCommGroup Z] [InnerProductSpace 𝕜 Z] [CompleteSpace Z]

/-- Given a reference family `y : ι → B` and a target family `x : ι → B`, the canonical
intertwining operator `Ω = bSynthesisCLM b x ∘L bAnalysisCLM b y : Z →L[𝕜] Z`. -/
def bIntertwiner (b : H →L[𝕜] B →L[𝕜] Z) (y x : ι → B) : Z →L[𝕜] Z :=
  (bSynthesisCLM b x).comp (bAnalysisCLM b y)

theorem bIntertwiner_def (b : H →L[𝕜] B →L[𝕜] Z) (y x : ι → B) :
    bIntertwiner b y x = (bSynthesisCLM b x).comp (bAnalysisCLM b y) := by rfl

theorem bIntertwiner_apply (b : H →L[𝕜] B →L[𝕜] Z) (y x : ι → B) (z : Z) :
    bIntertwiner b y x z = bSynthesisCLM b x (bAnalysisCLM b y z) := by rfl

/-- When `y` is $b$-orthonormal and `x` is $b$-Besselian, `bIntertwiner b y x` maps `b h (y i)` to
`b h (x i)` for all `h : H` and `i : ι`. -/
theorem bIntertwiner_apply_b {b : H →L[𝕜] B →L[𝕜] Z} {y x : ι → B}
    (hy : IsBOrthonormal b y) (hx : IsBBessel b x) (h : H) (i : ι) :
    bIntertwiner b y x (b h (y i)) = b h (x i) := by
  classical
  have hy_bessel : IsBBessel b y := hy.isBBesselWithBound.isBBessel
  have hsingle : bAnalysisCLM b y (b h (y i)) = lp.single 2 i h := by
    ext j
    rw [bAnalysisCLM_apply hy_bessel, isBOrthonormal_iff.mp hy h i j, lp.single_apply,
      Pi.single_apply]
    by_cases hij : i = j
    · subst hij; simp
    · simp [hij, Ne.symm hij]
  rw [bIntertwiner_apply, hsingle, bSynthesisCLM_single hx]

/-- When `y` is a $b$-orthonormal basis, `bSynthesisCLM b y ∘L bAnalysisCLM b y = 1`. -/
theorem IsBOrthonormalBasis.bSynthesisCLM_comp_bAnalysisCLM {b : H →L[𝕜] B →L[𝕜] Z} {y : ι → B}
    (hy : IsBOrthonormalBasis b y) :
    (bSynthesisCLM b y).comp (bAnalysisCLM b y) = ContinuousLinearMap.id 𝕜 Z := by
  have hy_bessel : IsBBessel b y := hy.isBOrthonormal.isBBesselWithBound.isBBessel
  ext z
  rw [comp_apply, ContinuousLinearMap.id_apply]
  have hs1 := hasSum_bSynthesisCLM hy_bessel (bAnalysisCLM b y z)
  simp_rw [bAnalysisCLM_apply hy_bessel] at hs1
  exact hs1.unique (hy.hasSum_bDual z)

/-- When `y` is a $b$-orthonormal basis, the range of `bIntertwiner b y x` coincides with the range
of `bSynthesisCLM b x`. -/
theorem range_bIntertwiner {b : H →L[𝕜] B →L[𝕜] Z} {y x : ι → B}
    (hy : IsBOrthonormalBasis b y) :
    (bIntertwiner b y x).range = (bSynthesisCLM b x).range := by
  refine le_antisymm ?_ ?_
  · rintro _ ⟨z, rfl⟩
    exact ⟨bAnalysisCLM b y z, rfl⟩
  · rintro _ ⟨c, rfl⟩
    refine ⟨bSynthesisCLM b y c, ?_⟩
    change bSynthesisCLM b x (bAnalysisCLM b y (bSynthesisCLM b y c)) = bSynthesisCLM b x c
    congr 1
    have hy_bessel : IsBBessel b y := hy.isBOrthonormal.isBBesselWithBound.isBBessel
    ext j
    rw [bAnalysisCLM_apply hy_bessel]
    exact (hy.isBOrthonormal.eq_bDual_of_hasSum (hasSum_bSynthesisCLM hy_bessel c) j).symm

/-- **Sufficient Intertwiner Condition.** If `y` is a $b$-orthonormal basis and there exists a
surjective bounded operator `Ω : Z →L[𝕜] Z` satisfying `Ω (b h (y i)) = b h (x i)` for all `h`
and `i`, then `x` is a $K$-$b$-frame for `Z` (and hence on `K.range`) for every `K : Z →L[𝕜] Z`. -/
theorem isKBFrame_of_exists_surjective_intertwiner {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {y x : ι → B} (hy : IsBOrthonormalBasis b y)
    (hΩ : ∃ Ω : Z →L[𝕜] Z, Function.Surjective Ω ∧ ∀ (h : H) (i : ι), Ω (b h (y i)) = b h (x i)) :
    IsKBFrame b K x := by
  obtain ⟨Ω, hsurj, hinter⟩ := hΩ
  have hbDual_eq : ∀ (z : Z) (i : ι), bDual b z (x i) = bDual b (Ω.adjoint z) (y i) := by
    intro z i
    refine ext_inner_right 𝕜 fun h ↦ ?_
    rw [inner_bDual_left, inner_bDual_left, ← hinter h i, adjoint_inner_left]
  obtain ⟨c, hc, hlow⟩ := (surjective_iff_exists_pos_le_norm_adjoint Ω).mp hsurj
  set A : ℝ := c ^ 2 / (‖K‖ ^ 2 + 1)
  set B₀ : ℝ := max A (‖Ω‖ ^ 2)
  have hA_pos : 0 < A := div_pos (sq_pos_of_pos hc) (by positivity)
  refine isKBFrame_iff.mpr
    ⟨A, B₀, isKBFrameWithBounds_iff.mpr ⟨hA_pos, le_max_left _ _, fun z ↦ ?_⟩⟩
  have hsum_eq : (fun i : ι ↦ ‖bDual b z (x i)‖ ^ 2) =
      fun i : ι ↦ ‖bDual b (Ω.adjoint z) (y i)‖ ^ 2 := by
    ext i; rw [hbDual_eq]
  rw [hsum_eq]
  refine ⟨hy.isBOrthonormal.summable_norm_bDual_sq (Ω.adjoint z), ?_, ?_⟩
  · rw [hy.tsum_norm_bDual_sq (Ω.adjoint z)]
    have hK_le : ‖K.adjoint z‖ ^ 2 ≤ (‖K‖ ^ 2 + 1) * ‖z‖ ^ 2 := by
      have h1 : ‖K.adjoint z‖ ≤ ‖K‖ * ‖z‖ := by
        rw [← opNorm_adjoint_eq K]; exact K.adjoint.le_opNorm z
      calc
        ‖K.adjoint z‖ ^ 2 ≤ (‖K‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ = ‖K‖ ^ 2 * ‖z‖ ^ 2 := by ring
        _ ≤ (‖K‖ ^ 2 + 1) * ‖z‖ ^ 2 := by nlinarith [sq_nonneg ‖z‖]
    calc
      A * ‖K.adjoint z‖ ^ 2
          ≤ A * ((‖K‖ ^ 2 + 1) * ‖z‖ ^ 2) :=
            mul_le_mul_of_nonneg_left hK_le hA_pos.le
      _ = c ^ 2 * ‖z‖ ^ 2 := by
            dsimp [A]
            have hne : ‖K‖ ^ 2 + 1 ≠ 0 := by positivity
            field_simp [hne]
      _ = (c * ‖z‖) ^ 2 := by ring
      _ ≤ ‖Ω.adjoint z‖ ^ 2 := pow_le_pow_left₀ (mul_nonneg hc.le (norm_nonneg z)) (hlow z) 2
  · rw [hy.tsum_norm_bDual_sq (Ω.adjoint z)]
    have hΩ_le : ‖Ω.adjoint z‖ ≤ ‖Ω‖ * ‖z‖ := by
      rw [← opNorm_adjoint_eq Ω]; exact Ω.adjoint.le_opNorm z
    calc
      ‖Ω.adjoint z‖ ^ 2 ≤ (‖Ω‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΩ_le 2
      _ = ‖Ω‖ ^ 2 * ‖z‖ ^ 2 := by ring
      _ ≤ B₀ * ‖z‖ ^ 2 := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)

/-- **Repaired Intertwining Characterization for $K$-$b$-Frames.** Let `y` be a
$b$-orthonormal basis in `Z` and let `K : Z →L[𝕜] Z`. Then `x` is a $K$-$b$-frame for `Z` if and
only if there exists `Ω : Z →L[𝕜] Z` intertwining `b h (y i)` and `b h (x i)` whose range
contains `K.range`. -/
theorem isKBFrame_iff_exists_intertwiner_range_le {b : H →L[𝕜] B →L[𝕜] Z} {K : Z →L[𝕜] Z}
    {y x : ι → B} (hy : IsBOrthonormalBasis b y) :
    IsKBFrame b K x ↔
      ∃ Ω : Z →L[𝕜] Z, (∀ (h : H) (i : ι), Ω (b h (y i)) = b h (x i)) ∧ K.range ≤ Ω.range := by
  constructor
  · intro hx
    obtain ⟨hbessel, hrange⟩ := isKBFrame_iff_range_le_bSynthesisCLM.mp hx
    refine ⟨bIntertwiner b y x, fun h i ↦ bIntertwiner_apply_b hy.isBOrthonormal hbessel h i, ?_⟩
    rwa [range_bIntertwiner hy]
  · rintro ⟨Ω, hinter, hrange⟩
    have hbDual_eq : ∀ (z : Z) (i : ι), bDual b z (x i) = bDual b (Ω.adjoint z) (y i) := by
      intro z i
      refine ext_inner_right 𝕜 fun h ↦ ?_
      rw [inner_bDual_left, inner_bDual_left, ← hinter h i, adjoint_inner_left]
    have hbessel : IsBBessel b x := by
      refine isBBessel_iff.mpr ⟨‖Ω‖ ^ 2, isBBesselWithBound_iff.mpr ⟨sq_nonneg _, fun z ↦ ?_⟩⟩
      have hterm : (fun i : ι ↦ ‖bDual b z (x i)‖ ^ 2) =
          fun i : ι ↦ ‖bDual b (Ω.adjoint z) (y i)‖ ^ 2 := by
        ext i; rw [hbDual_eq]
      rw [hterm]
      refine ⟨hy.isBOrthonormal.summable_norm_bDual_sq (Ω.adjoint z), ?_⟩
      rw [hy.tsum_norm_bDual_sq (Ω.adjoint z)]
      have hΩ_le : ‖Ω.adjoint z‖ ≤ ‖Ω‖ * ‖z‖ := by
        rw [← opNorm_adjoint_eq Ω]; exact Ω.adjoint.le_opNorm z
      calc
        ‖Ω.adjoint z‖ ^ 2 ≤ (‖Ω‖ * ‖z‖) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hΩ_le 2
        _ = ‖Ω‖ ^ 2 * ‖z‖ ^ 2 := by ring
    refine isKBFrame_iff_range_le_bSynthesisCLM.mpr ⟨hbessel, ?_⟩
    have hΩ_eq : Ω = bIntertwiner b y x := ContinuousLinearMap.ext fun z ↦ by
      have hm : HasSum (fun i ↦ Ω (b (bDual b z (y i)) (y i))) (Ω z) :=
        (hy.hasSum_bDual z).map Ω Ω.continuous
      have hfun : (fun i ↦ Ω (b (bDual b z (y i)) (y i))) =
          fun i ↦ b (bDual b z (y i)) (x i) :=
        funext fun i ↦ hinter (bDual b z (y i)) i
      have hs1 : HasSum (fun i ↦ b (bDual b z (y i)) (x i)) (Ω z) := hfun ▸ hm
      have hs2 := hasSum_bSynthesisCLM hbessel (bAnalysisCLM b y z)
      simp_rw [bAnalysisCLM_apply hy.isBOrthonormal.isBBesselWithBound.isBBessel] at hs2
      exact hs1.unique hs2
    rw [← range_bIntertwiner hy, ← hΩ_eq]
    exact hrange

/-- **Intertwining Characterization for $b$-Frames (`K = id`).** Let `y` be a
$b$-orthonormal basis in `Z`. Then `x` is a $b$-frame for `Z` if and only if there exists a
surjective operator `Ω : Z →L[𝕜] Z` satisfying `Ω (b h (y i)) = b h (x i)` for all `h` and `i`. -/
theorem isBFrame_iff_exists_surjective_intertwiner {b : H →L[𝕜] B →L[𝕜] Z} {y x : ι → B}
    (hy : IsBOrthonormalBasis b y) :
    IsBFrame b x ↔
      ∃ Ω : Z →L[𝕜] Z, Function.Surjective Ω ∧ ∀ (h : H) (i : ι), Ω (b h (y i)) = b h (x i) := by
  rw [← isKBFrame_id_iff, isKBFrame_iff_exists_intertwiner_range_le hy]
  refine ⟨fun ⟨Ω, hinter, htop⟩ ↦ ⟨Ω, fun z ↦ ?_, hinter⟩,
    fun ⟨Ω, hsurj, hinter⟩ ↦ ⟨Ω, hinter, fun z _ ↦ hsurj z⟩⟩
  have hmem : z ∈ (ContinuousLinearMap.id 𝕜 Z).range := ⟨z, rfl⟩
  exact htop hmem

/-- **Counterexample to Unrestricted Intertwiner Necessity.** When `K` is a nontrivial
orthogonal projection with `K.range ≠ ⊤`, a $K$-$b$-frame `x` on `K.range` (and globally) need not
admit a globally surjective operator `Ω : Z →L[𝕜] Z` satisfying `Ω (b h (y i)) = b h (x i)`. -/
theorem exists_isKBFrame_not_exists_surjective_intertwiner :
    ∃ (b : ℂ →L[ℂ] EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (K : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2))
      (y x : Fin 2 → EuclideanSpace ℂ (Fin 2)),
      DenseRange (fun p : ℂ × EuclideanSpace ℂ (Fin 2) ↦ b p.1 p.2) ∧
      IsBOrthonormalBasis b y ∧
      IsClosed (K.range : Set (EuclideanSpace ℂ (Fin 2))) ∧
      IsKBFrame b K x ∧
      IsKBFrameOn b K K.range x ∧
      ¬ ∃ Ω : EuclideanSpace ℂ (Fin 2) →L[ℂ] EuclideanSpace ℂ (Fin 2),
          Function.Surjective Ω ∧ ∀ h i, Ω (b h (y i)) = b h (x i) := by
  let E := EuclideanSpace ℂ (Fin 2)
  let e₀ : E := WithLp.toLp 2 ![1, 0]
  let e₁ : E := WithLp.toLp 2 ![0, 1]
  have hproj0 : ∀ w : E, EuclideanSpace.proj 0 w = w 0 := fun _ ↦ rfl
  have hadd_apply : ∀ (u v : E) (i : Fin 2), (u + v) i = u i + v i := fun _ _ _ ↦ rfl
  have hsmul_apply : ∀ (c : ℂ) (u : E) (i : Fin 2), (c • u) i = c * u i := fun _ _ _ ↦ rfl
  let b : ℂ →L[ℂ] E →L[ℂ] E := (ContinuousLinearMap.id ℂ ℂ).smulRight (ContinuousLinearMap.id ℂ E)
  let K : E →L[ℂ] E := (EuclideanSpace.proj 0).smulRight e₀
  let y : Fin 2 → E := ![e₀, e₁]
  let x : Fin 2 → E := ![e₀, 0]
  have hdenseRange : DenseRange (fun p : ℂ × E ↦ b p.1 p.2) :=
    Function.Surjective.denseRange fun z ↦ ⟨(1, z), by simp [b]⟩
  have hK_apply : ∀ z : E, K z = WithLp.toLp 2 ![z 0, 0] := fun z ↦ by
    ext i; fin_cases i <;> simp [K, e₀, hproj0, hsmul_apply]
  have hbDual_apply : ∀ (z u : E), bDual b z u = ⟪u, z⟫_ℂ := fun z u ↦
    ext_inner_right ℂ fun h ↦ by
      rw [inner_bDual_left]
      simp [b, inner_smul_right]
  have hy_orth : IsBOrthonormal b y := isBOrthonormal_iff.mpr fun h i j ↦ by
    fin_cases i <;> fin_cases j <;>
      · simp only [y, e₀, e₁, b, hbDual_apply,
          ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.id_apply]
        rw [PiLp.inner_apply, Fin.sum_univ_two]
        simp [hsmul_apply]
  have hy_basis : IsBOrthonormalBasis b y := isBOrthonormalBasis_iff.mpr ⟨isBBasis_iff.mpr fun z ↦
    ⟨fun i ↦ z i, by
      convert hasSum_fintype (fun i : Fin 2 ↦ b (z i) (y i))
      rw [Fin.sum_univ_two]; ext k; fin_cases k <;> simp [y, e₀, e₁, b, hadd_apply, hsmul_apply],
    fun h' hsum' ↦ by
      have heq := (hasSum_fintype _).unique hsum'
      rw [Fin.sum_univ_two] at heq
      have h0 := congrArg (fun v : E ↦ v 0) heq
      have h1 := congrArg (fun v : E ↦ v 1) heq
      simp [y, e₀, e₁, b, hadd_apply, hsmul_apply] at h0 h1
      ext i; fin_cases i <;> simp [h0, h1]⟩,
    hy_orth⟩
  have hK_adj : K.adjoint = K := ContinuousLinearMap.ext fun z ↦ ext_inner_right ℂ fun w ↦ by
    rw [adjoint_inner_left, hK_apply, hK_apply, PiLp.inner_apply, PiLp.inner_apply,
      Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, RCLike.inner_apply,
      map_zero, zero_mul, mul_zero, add_zero]
  have hx0 : ∀ z : E, bDual b z (x 0) = z 0 := fun z ↦ by
    simp only [x, e₀, Matrix.cons_val_zero, hbDual_apply]
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp
  have hx1 : ∀ z : E, bDual b z (x 1) = 0 := fun z ↦ by simp [x, bDual_zero_right]
  have hx_kb : IsKBFrameWithBounds b K x 1 1 := by
    refine isKBFrameWithBounds_iff.mpr ⟨zero_lt_one, le_rfl, fun z ↦ ⟨Summable.of_finite, ?_, ?_⟩⟩
    · rw [tsum_fintype, Fin.sum_univ_two, hK_adj, hK_apply, hx0, hx1, one_mul,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp
    · rw [tsum_fintype, Fin.sum_univ_two, hx0, hx1, one_mul,
        EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
      nlinarith [sq_nonneg ‖z 0‖, sq_nonneg ‖z 1‖]
  have he1_norm : ‖e₁‖ = 1 := by
    have hsq : ‖e₁‖ ^ 2 = 1 := by
      rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
      simp [e₁]
    nlinarith [norm_nonneg e₁]
  refine ⟨b, K, y, x, hdenseRange, hy_basis, Submodule.isClosed_of_finiteDimensional _,
    isKBFrame_iff.mpr ⟨1, 1, hx_kb⟩,
    isKBFrameOn_iff.mpr ⟨1, 1, hx_kb.isKBFrameOnWithBounds K.range⟩, fun hΩ ↦ ?_⟩
  obtain ⟨A, B₀, hframeAB⟩ := isBFrame_iff.mp
    ((isBFrame_iff_exists_surjective_intertwiner hy_basis).mpr hΩ)
  obtain ⟨hA, _, hbound⟩ := isBFrameWithBounds_iff.mp hframeAB
  have h1 := (hbound e₁).2.1
  rw [tsum_fintype, Fin.sum_univ_two, hx0, hx1, he1_norm] at h1
  simp [e₁] at h1
  linarith

end Intertwiner

end Papers.arxiv_2303_16057
