module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barbara Kaltenbacher and William Rundell,
   "Regularising the Cauchy problem for Laplace's equation by fractional operators",
   arXiv:2309.13617v1, https://arxiv.org/abs/2309.13617. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_13617.Defs
public import Papers.arxiv_2309_13617.Cauchy3Operators
public import Papers.arxiv_2309_13617.Cauchy3Forward
public import Papers.arxiv_2309_13617.Cauchy3LinearUniq

/-!
# Problem 3a (Joint Range Invariance): Pointwise Expansion and Exact Differential Identity

Formalizes the paper's range-invariance construction `r_{γ,j}` and its `(I_j, II_j, III_j)`
decomposition (`fracCauchy.tex:983–1050`), proves discrepancy witnesses showing the three exact
remainder terms missing from `I_j`, `II_j`, and `III_j`, and constructs the Wronskian-coupled
`P₀`-preserving range-invariance operator `rangeInvarMap3` satisfying both
`ftilOp_sub_eq_ftilLinCLM_rangeInvarMap3` (`rangeinvar_diff`) and `penaltyOp3_rangeInvarMap3`
for Kaltenbacher and Rundell (`arXiv:2309.13617v1`, Section 3).

All declarations reside in `namespace Papers.«arxiv-2309.13617»` inside a plain `public`
`noncomputable section`, proved under standard Lean axioms.
-/

public noncomputable section

namespace Papers.arxiv_2309_13617

open Filter MeasureTheory Metric Set
open scoped ContDiff ENNReal InnerProductSpace NNReal Real Topology

/-! ### 1. Pointwise `r_{γ,j}`, Expansion `(I_j, II_j, III_j)`, and Discrepancies -/

/-- Numerator `(B_{ℓ,γ̃} - B_{ℓ₀,γ̃₀}) u + G(u₀, ℓ₀, γ̃₀)(ℓ - ℓ₀, 0)` of the paper's per-component
range-invariance formula `r_{γ,j}` (`fracCauchy.tex:995–1001`). -/
def paperRangeInvarGamNum (u u₀ : ℝ × ℝ → ℝ) (ℓ ℓ₀ dℓ dℓ₀ gam gam₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -(partialYY u₀ (x, ℓ₀ x) - dℓ₀ x * partialXY u₀ (x, ℓ₀ x) + gam₀ x * partialY u₀ (x, ℓ₀ x)) *
      (ℓ x - ℓ₀ x) +
    (dℓ x - dℓ₀ x) * partialX u₀ (x, ℓ₀ x) +
    (partialY u (x, ℓ x) - dℓ x * partialX u (x, ℓ x) + gam x * u (x, ℓ x)) -
    (partialY u (x, ℓ₀ x) - dℓ₀ x * partialX u (x, ℓ₀ x) + gam₀ x * u (x, ℓ₀ x))

/-- Pointwise paper range-invariance map `r_{γ,j}` (`fracCauchy.tex:995–1001`). -/
def paperRangeInvarGam (u u₀ : ℝ × ℝ → ℝ) (ℓ ℓ₀ dℓ dℓ₀ gam gam₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  (u₀ (x, ℓ₀ x))⁻¹ * paperRangeInvarGamNum u u₀ ℓ ℓ₀ dℓ dℓ₀ gam gam₀ x

/-- Paper's printed term `I_j` (`fracCauchy.tex:1031–1033`), omitting
`+(γ̃_j - γ̃₀j)(u_j(ℓ₀) - u₀j(ℓ₀))`. -/
def paperRawIJ (u u₀ : ℝ × ℝ → ℝ) (ℓ ℓ₀ gam gam₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  gam x * ((u (x, ℓ x) - u₀ (x, ℓ x)) - (u (x, ℓ₀ x) - u₀ (x, ℓ₀ x))) +
    (gam x - gam₀ x) * (u₀ (x, ℓ x) - u₀ (x, ℓ₀ x)) +
    gam₀ x * (u₀ (x, ℓ x) - u₀ (x, ℓ₀ x) - partialY u₀ (x, ℓ₀ x) * (ℓ x - ℓ₀ x))

/-- Paper's printed term `II_j` (`fracCauchy.tex:1039`), omitting
`+(u_{j,y} - u₀_{j,y})(ℓ) - (u_{j,y} - u₀_{j,y})(ℓ₀)`. -/
def paperRawIIJ (u₀ : ℝ × ℝ → ℝ) (ℓ ℓ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  partialY u₀ (x, ℓ x) - partialY u₀ (x, ℓ₀ x) - partialYY u₀ (x, ℓ₀ x) * (ℓ x - ℓ₀ x)

/-- Paper's printed term `III_j` (`fracCauchy.tex:1045–1049`, with `ℓ'_{0,j}` corrected to
`dℓ₀`). -/
def paperRawIIIJ (u u₀ : ℝ × ℝ → ℝ) (ℓ ℓ₀ dℓ dℓ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  -dℓ₀ x * (partialX u₀ (x, ℓ x) - partialX u₀ (x, ℓ₀ x) -
      partialXY u₀ (x, ℓ₀ x) * (ℓ x - ℓ₀ x)) -
    dℓ x * ((partialX u (x, ℓ x) - partialX u₀ (x, ℓ x)) -
      (partialX u (x, ℓ₀ x) - partialX u₀ (x, ℓ₀ x))) -
    (dℓ x - dℓ₀ x) * ((partialX u₀ (x, ℓ x) - partialX u₀ (x, ℓ₀ x)) +
      (partialX u (x, ℓ₀ x) - partialX u₀ (x, ℓ₀ x)))

/-- Repaired exact term `I_j` including `+(γ̃_j - γ̃₀j)(u_j(ℓ₀) - u₀j(ℓ₀))`. -/
def exactIJ (u u₀ : ℝ × ℝ → ℝ) (ℓ ℓ₀ gam gam₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  paperRawIJ u u₀ ℓ ℓ₀ gam gam₀ x + (gam x - gam₀ x) * (u (x, ℓ₀ x) - u₀ (x, ℓ₀ x))

/-- Repaired exact term `II_j` including `+(u_{j,y} - u₀_{j,y})(ℓ) - (u_{j,y} - u₀_{j,y})(ℓ₀)`. -/
def exactIIJ (u u₀ : ℝ × ℝ → ℝ) (ℓ ℓ₀ : ℝ → ℝ) (x : ℝ) : ℝ :=
  paperRawIIJ u₀ ℓ ℓ₀ x +
    ((partialY u (x, ℓ x) - partialY u₀ (x, ℓ x)) -
      (partialY u (x, ℓ₀ x) - partialY u₀ (x, ℓ₀ x)))

/-- Exact algebraic decomposition of `(r_{γ,j} - (γ̃_j - γ̃₀j)) u₀j(ℓ₀)`. -/
theorem paperRangeInvarGamNum_sub_eq_exact_sum (u u₀ : ℝ × ℝ → ℝ)
    (ℓ ℓ₀ dℓ dℓ₀ gam gam₀ : ℝ → ℝ) (x : ℝ) :
    paperRangeInvarGamNum u u₀ ℓ ℓ₀ dℓ dℓ₀ gam gam₀ x -
        (gam x - gam₀ x) * u₀ (x, ℓ₀ x) =
      exactIJ u u₀ ℓ ℓ₀ gam gam₀ x + exactIIJ u u₀ ℓ ℓ₀ x +
        paperRawIIIJ u u₀ ℓ ℓ₀ dℓ dℓ₀ x := by
  dsimp only [paperRangeInvarGamNum, exactIJ, exactIIJ, paperRawIJ, paperRawIIJ, paperRawIIIJ]
  ring

/-- Exact remainder separating the repaired decomposition from the paper's printed `I_j + II_j +
III_j` (`fracCauchy.tex:1030–1050`). -/
theorem paperRangeInvarGam_sub_paperRaw_eq (u u₀ : ℝ × ℝ → ℝ)
    (ℓ ℓ₀ dℓ dℓ₀ gam gam₀ : ℝ → ℝ) {x : ℝ} (hu₀ : u₀ (x, ℓ₀ x) ≠ 0) :
    (paperRangeInvarGam u u₀ ℓ ℓ₀ dℓ dℓ₀ gam gam₀ x - (gam x - gam₀ x)) -
        (u₀ (x, ℓ₀ x))⁻¹ *
          (paperRawIJ u u₀ ℓ ℓ₀ gam gam₀ x + paperRawIIJ u₀ ℓ ℓ₀ x +
            paperRawIIIJ u u₀ ℓ ℓ₀ dℓ dℓ₀ x) =
      (u₀ (x, ℓ₀ x))⁻¹ *
        ((gam x - gam₀ x) * (u (x, ℓ₀ x) - u₀ (x, ℓ₀ x)) +
          ((partialY u (x, ℓ x) - partialY u₀ (x, ℓ x)) -
            (partialY u (x, ℓ₀ x) - partialY u₀ (x, ℓ₀ x)))) := by
  have hnum := sub_eq_iff_eq_add'.mp
    (paperRangeInvarGamNum_sub_eq_exact_sum u u₀ ℓ ℓ₀ dℓ dℓ₀ gam gam₀ x)
  dsimp only [paperRangeInvarGam]
  rw [hnum]
  dsimp only [exactIJ, exactIIJ]
  field_simp [hu₀]
  ring

/-- Remainder counterexample on smooth harmonic functions (`Δu = Δu₀ = 0`, `u₀(ℓ₀) ≡ 1 ≠ 0`):
shows the literal paper decomposition `I_j + II_j + III_j` (`fracCauchy.tex:1030–1050`) fails to
equal `(r_{γ,j} - (γ̃_j - γ̃₀j)) u₀j(ℓ₀)`. -/
theorem paperRawResidual_discrepancy_witness :
    let u : ℝ × ℝ → ℝ := fun p ↦ p.1 ^ 2 - p.2 ^ 2 + 4
    let u₀ : ℝ × ℝ → ℝ := fun _ ↦ 1
    let ℓ : ℝ → ℝ := fun _ ↦ 2
    let ℓ₀ : ℝ → ℝ := fun _ ↦ 1
    let gam : ℝ → ℝ := fun _ ↦ 3
    let gam₀ : ℝ → ℝ := fun _ ↦ 1
    ContDiff ℝ (⊤ : ℕ∞) u ∧ ContDiff ℝ (⊤ : ℕ∞) u₀ ∧
      (∀ p, planarLaplacian u p = 0 ∧ planarLaplacian u₀ p = 0) ∧
      (∀ x, u₀ (x, ℓ₀ x) = 1) ∧
      (∀ x, paperRangeInvarGam u u₀ ℓ ℓ₀ 0 0 gam gam₀ x - (gam x - gam₀ x) ≠
        (u₀ (x, ℓ₀ x))⁻¹ *
          (paperRawIJ u u₀ ℓ ℓ₀ gam gam₀ x + paperRawIIJ u₀ ℓ ℓ₀ x +
            paperRawIIIJ u u₀ ℓ ℓ₀ 0 0 x)) := by
  intro u u₀ ℓ ℓ₀ gam gam₀
  have hu_cd : ContDiff ℝ (⊤ : ℕ∞) u :=
    ((contDiff_fst.pow 2).sub (contDiff_snd.pow 2)).add contDiff_const
  have hu₀_cd : ContDiff ℝ (⊤ : ℕ∞) u₀ := contDiff_const
  refine ⟨hu_cd, hu₀_cd, fun ⟨x, y⟩ ↦ ⟨?_, ?_⟩, fun _ ↦ rfl, fun x h_eq ↦ ?_⟩
  · have hpx : ∀ x' y', partialX u (x', y') = 2 * x' := fun x' y' ↦ by
      rw [partialX_def]
      exact (((hasDerivAt_pow 2 x').sub_const (y' ^ 2)).add_const 4).deriv.trans
        (by norm_num)
    have hpy : ∀ x' y', partialY u (x', y') = -2 * y' := fun x' y' ↦ by
      rw [partialY_def]
      exact (((hasDerivAt_const y' (x' ^ 2)).sub (hasDerivAt_pow 2 y')).add_const 4).deriv.trans
        (by norm_num)
    have hxx : partialXX u (x, y) = 2 := by
      rw [partialXX_def]; simp_rw [hpx]
      exact ((hasDerivAt_id x).const_mul (2 : ℝ)).deriv.trans (by norm_num)
    have hyy : partialYY u (x, y) = -2 := by
      rw [partialYY_def]; simp_rw [hpy]
      exact ((hasDerivAt_id y).const_mul (-2 : ℝ)).deriv.trans (by norm_num)
    rw [planarLaplacian_def, hxx, hyy]; ring
  · have hpx0 : ∀ x' y', partialX u₀ (x', y') = 0 := fun _ _ ↦ by
      rw [partialX_def, deriv_const]
    have hpy0 : ∀ x' y', partialY u₀ (x', y') = 0 := fun _ _ ↦ by
      rw [partialY_def, deriv_const]
    rw [planarLaplacian_def, partialXX_def, partialYY_def]
    simp_rw [hpx0, hpy0, deriv_const, add_zero]
  · have hdiff := paperRangeInvarGam_sub_paperRaw_eq u u₀ ℓ ℓ₀ 0 0 gam gam₀ (x := x)
      (by simp [u₀])
    rw [sub_eq_zero.mpr h_eq] at hdiff
    have hpy1 : partialY u (x, 2) = -4 := by
      rw [partialY_def]
      exact (((hasDerivAt_const (2 : ℝ) (x ^ 2)).sub (hasDerivAt_pow 2 2)).add_const 4).deriv.trans
        (by norm_num)
    have hpy2 : partialY u (x, 1) = -2 := by
      rw [partialY_def]
      exact (((hasDerivAt_const (1 : ℝ) (x ^ 2)).sub (hasDerivAt_pow 2 1)).add_const 4).deriv.trans
        (by norm_num)
    have hpy0 : ∀ y', partialY u₀ (x, y') = 0 := fun y' ↦ by rw [partialY_def, deriv_const]
    dsimp only [u₀, ℓ, ℓ₀, gam, gam₀] at hdiff
    rw [hpy1, hpy2, hpy0, hpy0] at hdiff
    dsimp only [u] at hdiff
    norm_num at hdiff
    nlinarith [sq_nonneg x]

/-! ### 2. Wronskian-Coupled `P₀`-Preserving Range Invariance Map -/

/-- Graph impedance residual `-(B_{ℓ,γ̃} u - B_{ℓ₀,γ̃₀} u + G(u₀, ℓ₀, γ̃₀)(ℓ - ℓ₀, γ̃ - γ̃₀))` for
a single excitation in `IntervalL2 L`. -/
def resTopSingle {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u : StripSobolev L l_lo l_hi s) (ℓ₀ ℓ : IntervalH1 L) (gam₀ gam : IntervalL2 L) :
    IntervalL2 L :=
  -(impedanceGraphL2 hL hs u ℓ gam - impedanceGraphL2 hL hs u ℓ₀ gam₀ +
    shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (ℓ - ℓ₀, gam - gam₀)))

theorem resTopSingle_def {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u : StripSobolev L l_lo l_hi s) (ℓ₀ ℓ : IntervalH1 L) (gam₀ gam : IntervalL2 L) :
    resTopSingle hL hs u₀ u ℓ₀ ℓ gam₀ gam =
      -(impedanceGraphL2 hL hs u ℓ gam - impedanceGraphL2 hL hs u ℓ₀ gam₀ +
        shapeImpedanceLinCLM hL hs u₀ ℓ₀ gam₀ (WithLp.toLp 2 (ℓ - ℓ₀, gam - gam₀))) := by rfl

@[simp]
theorem resTopSingle_self {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ : StripSobolev L l_lo l_hi s) (ℓ₀ : IntervalH1 L) (gam₀ : IntervalL2 L) :
    resTopSingle hL hs u₀ u₀ ℓ₀ ℓ₀ gam₀ gam₀ = 0 := by
  have hz : WithLp.toLp 2 ((ℓ₀ - ℓ₀ : IntervalH1 L), (gam₀ - gam₀ : IntervalL2 L)) = 0 := by
    simp
  rw [resTopSingle, sub_self, hz, map_zero, add_zero, neg_zero]

/-- Two-excitation top-boundary residual pair for `rangeInvarMap3`. -/
def rangeInvarTopRes {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ ξ : StripState3 L l_lo l_hi s) : WithLp 2 (IntervalL2 L × IntervalL2 L) :=
  WithLp.toLp 2
    (resTopSingle hL hs (stripState3U1 ξ₀) (stripState3U1 ξ)
        (stripState3Ell ξ₀) (stripState3Ell ξ) (stripState3Gam1 ξ₀) (stripState3Gam1 ξ),
      resTopSingle hL hs (stripState3U2 ξ₀) (stripState3U2 ξ)
        (stripState3Ell ξ₀) (stripState3Ell ξ) (stripState3Gam2 ξ₀) (stripState3Gam2 ξ))

@[simp]
theorem rangeInvarTopRes_fst {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ ξ : StripState3 L l_lo l_hi s) :
    (rangeInvarTopRes hL hs ξ₀ ξ).fst =
      resTopSingle hL hs (stripState3U1 ξ₀) (stripState3U1 ξ)
        (stripState3Ell ξ₀) (stripState3Ell ξ) (stripState3Gam1 ξ₀) (stripState3Gam1 ξ) := by
  rw [rangeInvarTopRes, WithLp.toLp_fst]

@[simp]
theorem rangeInvarTopRes_snd {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ ξ : StripState3 L l_lo l_hi s) :
    (rangeInvarTopRes hL hs ξ₀ ξ).snd =
      resTopSingle hL hs (stripState3U2 ξ₀) (stripState3U2 ξ)
        (stripState3Ell ξ₀) (stripState3Ell ξ) (stripState3Gam2 ξ₀) (stripState3Gam2 ξ) := by
  rw [rangeInvarTopRes, WithLp.toLp_snd]

@[simp]
theorem rangeInvarTopRes_self {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s) :
    rangeInvarTopRes hL hs ξ₀ ξ₀ = 0 := by
  simp [rangeInvarTopRes]

/-- Wronskian-coupled correction `(Δl, Δγ̃)` in `H¹(0, L) × L²(0, L)` with `Δl(0) = 0`. -/
def rangeInvarCorr {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) : WithLp 2 (IntervalH1 L × IntervalL2 L) :=
  wronskianSystemCLM hL hs (stripState3U1 ξ₀) (stripState3U2 ξ₀)
    (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne
    (rangeInvarTopRes hL hs ξ₀ ξ)

theorem rangeInvarCorr_def {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    rangeInvarCorr hL hs ξ₀ hW_ne ξ =
      wronskianSystemCLM hL hs (stripState3U1 ξ₀) (stripState3U2 ξ₀)
        (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne
        (rangeInvarTopRes hL hs ξ₀ ξ) := by rfl

@[simp]
theorem rangeInvarCorr_self {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0) :
    rangeInvarCorr hL hs ξ₀ hW_ne ξ₀ = 0 := by
  rw [rangeInvarCorr, rangeInvarTopRes_self, map_zero]

/-- Wronskian-coupled, `P₀`-preserving joint range-invariance operator
`r(ξ) = (ξ - ξ₀) + (0, 0, Δl, Δγ̃, Δγ̃)` on `StripState3 L l_lo l_hi s`. -/
def rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) : StripState3 L l_lo l_hi s :=
  let corr := rangeInvarCorr hL hs ξ₀ hW_ne ξ
  (ξ - ξ₀) + mkStripState3 0 0 corr.fst corr.snd corr.snd

theorem rangeInvarMap3_def {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    rangeInvarMap3 hL hs ξ₀ hW_ne ξ =
      (ξ - ξ₀) + mkStripState3 0 0 (rangeInvarCorr hL hs ξ₀ hW_ne ξ).fst
        (rangeInvarCorr hL hs ξ₀ hW_ne ξ).snd (rangeInvarCorr hL hs ξ₀ hW_ne ξ).snd := by rfl

@[simp]
theorem rangeInvarMap3_self {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0) :
    rangeInvarMap3 hL hs ξ₀ hW_ne ξ₀ = 0 := by
  dsimp only [rangeInvarMap3]
  rw [rangeInvarCorr_self, sub_self, zero_add]
  change mkStripState3 (0 : StripSobolev L l_lo l_hi s) 0 0 0 0 = 0
  have heta := mkStripState3_eta (0 : StripState3 L l_lo l_hi s)
  simpa only [map_zero] using heta

private lemma withLp_prod_ext {α β : Type*} {x y : WithLp 2 (α × β)}
    (h1 : x.fst = y.fst) (h2 : x.snd = y.snd) : x = y := by
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · simpa only [WithLp.ofLp_fst] using h1
  · simpa only [WithLp.ofLp_snd] using h2

private lemma rangeInvarPair_eq {α β : Type*} [NormedAddCommGroup α] [NormedAddCommGroup β]
    {a b : α} {c d : β} {corr : WithLp 2 (α × β)}
    (ha : a = b + corr.fst) (hc : c = d + corr.snd) :
    WithLp.toLp 2 (a, c) = WithLp.toLp 2 (b, d) + corr := by
  rw [ha, hc]
  refine withLp_prod_ext ?_ ?_
  · simp only [WithLp.toLp_fst, WithLp.add_fst]
  · simp only [WithLp.toLp_snd, WithLp.add_snd]

private lemma ftilSingleRawOp_sub_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (u₀ u : StripSobolev L l_lo l_hi s) (ℓ₀ ℓ : IntervalH1 L) (g₀ g : IntervalL2 L)
    (ru : StripSobolev L l_lo l_hi s) (rℓ : IntervalH1 L) (rg : IntervalL2 L)
    (hru : ru = u - u₀) (corr : WithLp 2 (IntervalH1 L × IntervalL2 L))
    (hrℓ : rℓ = (ℓ - ℓ₀) + corr.fst) (hrg : rg = (g - g₀) + corr.snd)
    (hcorr : shapeImpedanceLinCLM hL hs u₀ ℓ₀ g₀ corr = resTopSingle hL hs u₀ u ℓ₀ ℓ g₀ g) :
    ftilSingleRawOp hL hl hs α₀ β₀ α_L β_L u ℓ g -
        ftilSingleRawOp hL hl hs α₀ β₀ α_L β_L u₀ ℓ₀ g₀ =
      ftilSingleLinCLM hL hl hs α₀ β₀ α_L β_L u₀ ℓ₀ g₀
        (WithLp.toLp 2 (ru, WithLp.toLp 2 (rℓ, rg))) := by
  have hpair : WithLp.toLp 2 (rℓ, rg) = WithLp.toLp 2 (ℓ - ℓ₀, g - g₀) + corr :=
    rangeInvarPair_eq hrℓ hrg
  have himp_add : impedanceGraphL2 hL hs u ℓ₀ g₀ - impedanceGraphL2 hL hs u₀ ℓ₀ g₀ =
      impedanceGraphLinU hL hs ℓ₀ g₀ (u - u₀) := by
    rw [ContinuousLinearMap.map_sub, impedanceGraphLinU_apply, impedanceGraphLinU_apply]
  rw [ftilSingleRawOp_def, ftilSingleRawOp_def]
  refine withLp_prod_ext ?_ ?_
  · simp only [WithLp.sub_fst, WithLp.toLp_fst, ftilSingleLinCLM_pde, hru,
      ContinuousLinearMap.map_sub]
  · refine withLp_prod_ext ?_ ?_
    · refine withLp_prod_ext ?_ ?_
      · simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst,
          ftilSingleLinCLM_b0, hru, ContinuousLinearMap.map_sub]
      · simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst,
          ftilSingleLinCLM_b1, hru, ContinuousLinearMap.map_sub]
    · refine withLp_prod_ext ?_ ?_
      · simp only [WithLp.sub_snd, WithLp.sub_fst, WithLp.toLp_snd, WithLp.toLp_fst,
          ftilSingleLinCLM_lat, hru, ContinuousLinearMap.map_sub]
      · simp only [WithLp.sub_snd, WithLp.toLp_snd, ftilSingleLinCLM_top]
        rw [hru, ← himp_add, hpair, ContinuousLinearMap.map_add, hcorr, resTopSingle]
        abel

private lemma stripState3U1_rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    stripState3U1 (rangeInvarMap3 hL hs ξ₀ hW_ne ξ) = stripState3U1 ξ - stripState3U1 ξ₀ := by
  dsimp only [rangeInvarMap3]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, stripState3U1_mk, add_zero]

private lemma stripState3U2_rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    stripState3U2 (rangeInvarMap3 hL hs ξ₀ hW_ne ξ) = stripState3U2 ξ - stripState3U2 ξ₀ := by
  dsimp only [rangeInvarMap3]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, stripState3U2_mk, add_zero]

private lemma stripState3Ell_rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    stripState3Ell (rangeInvarMap3 hL hs ξ₀ hW_ne ξ) =
      (stripState3Ell ξ - stripState3Ell ξ₀) + (rangeInvarCorr hL hs ξ₀ hW_ne ξ).fst := by
  dsimp only [rangeInvarMap3]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, stripState3Ell_mk]

private lemma stripState3Gam1_rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    stripState3Gam1 (rangeInvarMap3 hL hs ξ₀ hW_ne ξ) =
      (stripState3Gam1 ξ - stripState3Gam1 ξ₀) + (rangeInvarCorr hL hs ξ₀ hW_ne ξ).snd := by
  dsimp only [rangeInvarMap3]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, stripState3Gam1_mk]

private lemma stripState3Gam2_rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    stripState3Gam2 (rangeInvarMap3 hL hs ξ₀ hW_ne ξ) =
      (stripState3Gam2 ξ - stripState3Gam2 ξ₀) + (rangeInvarCorr hL hs ξ₀ hW_ne ξ).snd := by
  dsimp only [rangeInvarMap3]
  rw [ContinuousLinearMap.map_add, ContinuousLinearMap.map_sub, stripState3Gam2_mk]

private lemma rangeInvarCorr_fst_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    shapeImpedanceLinCLM hL hs (stripState3U1 ξ₀) (stripState3Ell ξ₀) (stripState3Gam1 ξ₀)
        (rangeInvarCorr hL hs ξ₀ hW_ne ξ) =
      resTopSingle hL hs (stripState3U1 ξ₀) (stripState3U1 ξ)
        (stripState3Ell ξ₀) (stripState3Ell ξ) (stripState3Gam1 ξ₀) (stripState3Gam1 ξ) := by
  have h := wronskianSystemCLM_fst_eq hL hs (stripState3U1 ξ₀) (stripState3U2 ξ₀)
    (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne
    (rangeInvarTopRes hL hs ξ₀ ξ)
  dsimp only [rangeInvarTopRes] at h
  rwa [WithLp.toLp_fst] at h

private lemma rangeInvarCorr_snd_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    shapeImpedanceLinCLM hL hs (stripState3U2 ξ₀) (stripState3Ell ξ₀) (stripState3Gam2 ξ₀)
        (rangeInvarCorr hL hs ξ₀ hW_ne ξ) =
      resTopSingle hL hs (stripState3U2 ξ₀) (stripState3U2 ξ)
        (stripState3Ell ξ₀) (stripState3Ell ξ) (stripState3Gam2 ξ₀) (stripState3Gam2 ξ) := by
  have h := wronskianSystemCLM_snd_eq hL hs (stripState3U1 ξ₀) (stripState3U2 ξ₀)
    (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀) hW_ne
    (rangeInvarTopRes hL hs ξ₀ ξ)
  dsimp only [rangeInvarTopRes] at h
  rwa [WithLp.toLp_snd] at h

private lemma ftilRawOp_sub_fst_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ ξ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0) :
    (ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ - ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ₀).fst =
      (ftilLinCLM hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ₀) (stripState3U2 ξ₀)
          (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀)
        (rangeInvarMap3 hL hs ξ₀ hW_ne ξ)).fst := by
  rw [ftilRawOp_def, ftilRawOp_def, WithLp.sub_fst, WithLp.toLp_fst, WithLp.toLp_fst,
    ftilLinCLM_fst_apply]
  dsimp only
  exact ftilSingleRawOp_sub_eq hL hl hs α₀ β₀ α_L β_L _ _ _ _ _ _ _ _ _
    (stripState3U1_rangeInvarMap3 hL hs ξ₀ hW_ne ξ) _
    (stripState3Ell_rangeInvarMap3 hL hs ξ₀ hW_ne ξ)
    (stripState3Gam1_rangeInvarMap3 hL hs ξ₀ hW_ne ξ)
    (rangeInvarCorr_fst_eq hL hs ξ₀ hW_ne ξ)

private lemma ftilRawOp_sub_snd_eq {L l_lo l_hi s : ℝ} (hL : 0 < L) (hl : l_lo < l_hi)
    (hs : 3 < s) (α₀ β₀ α_L β_L : ℝ) [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (ξ₀ ξ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0) :
    (ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ - ftilRawOp hL hl hs α₀ β₀ α_L β_L ξ₀).snd =
      (ftilLinCLM hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ₀) (stripState3U2 ξ₀)
          (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀)
        (rangeInvarMap3 hL hs ξ₀ hW_ne ξ)).snd := by
  rw [ftilRawOp_def, ftilRawOp_def, WithLp.sub_snd, WithLp.toLp_snd, WithLp.toLp_snd,
    ftilLinCLM_snd_apply]
  dsimp only
  exact ftilSingleRawOp_sub_eq hL hl hs α₀ β₀ α_L β_L _ _ _ _ _ _ _ _ _
    (stripState3U2_rangeInvarMap3 hL hs ξ₀ hW_ne ξ) _
    (stripState3Ell_rangeInvarMap3 hL hs ξ₀ hW_ne ξ)
    (stripState3Gam2_rangeInvarMap3 hL hs ξ₀ hW_ne ξ)
    (rangeInvarCorr_snd_eq hL hs ξ₀ hW_ne ξ)

/-- Exact differential range-invariance identity (`rangeinvar_diff`, `fracCauchy.tex:1005–1013`):
`F̃(ξ) - F̃(ξ₀) = F̃'(ξ₀) r(ξ)` holds globally on `StripState3 L l_lo l_hi s`. -/
theorem ftilOp_sub_eq_ftilLinCLM_rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L)
    (hl : l_lo < l_hi) (hs : 3 < s) (α₀ β₀ α_L β_L : ℝ)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)]
    (f₁ g₁ f₂ g₂ : IntervalL2 L) (h_lat₁ h_lat₂ : LateralL2 l_lo l_hi)
    (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ -
        ftilOp hL hl hs α₀ β₀ α_L β_L f₁ g₁ f₂ g₂ h_lat₁ h_lat₂ ξ₀ =
      ftilLinCLM hL hl hs α₀ β₀ α_L β_L (stripState3U1 ξ₀) (stripState3U2 ξ₀)
          (stripState3Ell ξ₀) (stripState3Gam1 ξ₀) (stripState3Gam2 ξ₀)
        (rangeInvarMap3 hL hs ξ₀ hW_ne ξ) := by
  rw [ftilOp_sub_eq_ftilRawOp_sub]
  exact withLp_prod_ext
    (ftilRawOp_sub_fst_eq hL hl hs α₀ β₀ α_L β_L ξ₀ ξ hW_ne)
    (ftilRawOp_sub_snd_eq hL hl hs α₀ β₀ α_L β_L ξ₀ ξ hW_ne)

/-- Penalty invariance `P₀(ξ - ξ₀) = P₀(rangeInvarMap3 ξ)` holding globally on `StripState3`. -/
theorem penaltyOp3_rangeInvarMap3 {L l_lo l_hi s : ℝ} (hL : 0 < L) (hs : 3 < s)
    [Fact ((Module.finrank ℝ Plane2 : ℝ) / 2 < s)] (ξ₀ : StripState3 L l_lo l_hi s)
    (hW_ne : ∀ x ∈ Icc 0 L,
      stripWronskianA hL (stripState3U1 ξ₀) (stripState3U2 ξ₀) (stripState3Ell ξ₀) x ≠ 0)
    (ξ : StripState3 L l_lo l_hi s) :
    penaltyOp3 hL l_lo l_hi s (ξ - ξ₀) =
      penaltyOp3 hL l_lo l_hi s (rangeInvarMap3 hL hs ξ₀ hW_ne ξ) := by
  dsimp only [rangeInvarMap3]
  rw [map_add]
  suffices h0 : penaltyOp3 hL l_lo l_hi s
      (mkStripState3 0 0 (rangeInvarCorr hL hs ξ₀ hW_ne ξ).fst
        (rangeInvarCorr hL hs ξ₀ hW_ne ξ).snd (rangeInvarCorr hL hs ξ₀ hW_ne ξ).snd) = 0 by
    rw [h0, add_zero]
  refine WithLp.ofLp_injective 2 (Prod.ext ?_ ?_)
  · rw [WithLp.ofLp_fst, fst_penaltyOp3_apply, stripState3Gam1_mk, stripState3Gam2_mk, sub_self,
      WithLp.ofLp_zero, Prod.fst_zero]
  · rw [WithLp.ofLp_snd, snd_penaltyOp3_apply, stripState3Ell_mk, WithLp.ofLp_zero, Prod.snd_zero]
    exact wronskianSystemCLM_dl0 hL hs _ _ _ _ _ hW_ne _

end Papers.arxiv_2309_13617
