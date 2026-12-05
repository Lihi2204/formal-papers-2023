module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sandra May, Fabian Laakmann, "Accuracy
   analysis for explicit-implicit finite volume schemes on cut cell meshes", arXiv:2310.16101v1,
   https://arxiv.org/abs/2310.16101. Original paper copyright (c) 2023 Sandra May, Fabian
   Laakmann, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16101.TemporalQuad1D
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse

/-!
# 1D `MUSCLmod` and `MUSCLmod-Trap` Schemes: Truncation Error and Von Neumann Stability

Formalizes the `MUSCLmod` and `MUSCLmod-Trap` subsection of Section 2.2.2 (`paper.tex:1079-1125`) of
`arXiv:2310.16101v1` (*Accuracy analysis for explicit-implicit finite volume schemes on cut cell
meshes* by Sandra May and Fabian Laakmann) under standard Lean axioms:

1. **Modified MUSCL and mixed `MUSCLmod-Trap` operators** (`paper.tex:1083-1095`): second-order
   central second difference `centralSecondDiff1D`, modified flux `musclModFlux1D`, explicit update
   `musclModStep1D`, and flux-bounded `MUSCLmod-Trap` on $\alpha = 1$.
2. **Uniform $O(h^3)$ one-step truncation error** (`paper.tex:1088-1091`): established for both
   fully explicit `MUSCLmod` (`abs_musclModOneStepError1D_le`) and mixed `MUSCLmod-Trap`
   (`abs_musclModTrapOneStepError1D_le`) on $C^3$ advection solutions.
3. **Von Neumann stability analysis** (`paper.tex:1093`): Fourier eigenmode amplification factor
   `musclModAmpFactor`, exact dissipation identity `one_sub_normSq_musclModAmpFactor`, linear
   stability under `0 ≤ λ ≤ 1`, sharp threshold `λ^2 - λ ≤ 1` for `λ > 0`, and instability for
   negative CFL numbers `λ < 0` (`λ ≠ -1`).

## Main declarations

- `Papers.arxiv_2310_16101.centralSecondDiff1D`, `musclModFlux1D`, `musclModStep1D`,
  `musclModOneStepError1D`, `musclModTrapFlux1D`, `musclModTrapPhi1D`, `musclModTrapOneStepError1D`
- `Papers.arxiv_2310_16101.abs_musclModOneStepError1D_le`, `abs_musclModTrapOneStepError1D_le`
- `Papers.arxiv_2310_16101.musclModAmpFactor`, `musclModStep1D_fourierMode`,
  `one_sub_normSq_musclModAmpFactor`, `norm_musclModAmpFactor_le_one`,
  `musclModAmpFactor_stable_iff_of_pos`, `exists_one_lt_norm_musclModAmpFactor_of_neg`

## Source correspondence

- `paper.tex` (`arXiv:2310.16101v1`):
  - L1079-1125: `MUSCLmod` and `MUSCLmod-Trap` definitions, $O(h^3)$ one-step error, stability.

## Formalization Notes

None in this module.
-/

public section

namespace Papers.arxiv_2310_16101

open NumericalAnalysis.FiniteVolume

/-! ### 1. `MUSCLmod` and `MUSCLmod-Trap` Operators -/

/-- Second-order central second difference $(S_{i+1} - 2 S_i + S_{i-1}) / h^2$
(`paper.tex:1095`). -/
noncomputable def centralSecondDiff1D (h : ℝ) (S : ℤ → ℝ) (i : ℤ) : ℝ :=
  (S (i + 1) - 2 * S i + S (i - 1)) / h ^ 2

theorem centralSecondDiff1D_def (h : ℝ) (S : ℤ → ℝ) (i : ℤ) :
    centralSecondDiff1D h S i = (S (i + 1) - 2 * S i + S (i - 1)) / h ^ 2 := by rfl

/-- Modified MUSCL flux $F_{i+1/2}^{n+1/2, M\mathrm{mod}} = u(S_i^n + (1 - \lambda) S_{i, x}^n
\frac{h}{2} - \frac{1}{4}\lambda(1 - \lambda) h^2 S_{i, xx}^n)$ (`paper.tex:1083`). -/
noncomputable def musclModFlux1D (u lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (S : ℤ → ℝ) (i : ℤ) : ℝ :=
  u * (S i + (1 - lam) * slope S i * (h / 2) -
    (1 / 4) * lam * (1 - lam) * h ^ 2 * centralSecondDiff1D h S i)

theorem musclModFlux1D_def (u lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (S : ℤ → ℝ) (i : ℤ) :
    musclModFlux1D u lam h slope S i =
      u * (S i + (1 - lam) * slope S i * (h / 2) -
        (1 / 4) * lam * (1 - lam) * h ^ 2 * centralSecondDiff1D h S i) := by rfl

/-- Fully explicit one-step `MUSCLmod` update on a uniform 1D mesh (`paper.tex:1088`). -/
noncomputable def musclModStep1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / h) * (musclModFlux1D u lam h slope Sn i - musclModFlux1D u lam h slope Sn (i - 1))

theorem musclModStep1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ) (Sn : ℤ → ℝ) (i : ℤ) :
    musclModStep1D u dt lam h slope Sn i =
      Sn i - (dt / h) *
        (musclModFlux1D u lam h slope Sn i - musclModFlux1D u lam h slope Sn (i - 1)) := by rfl

/-- One-step truncation error for fully explicit `MUSCLmod` (`paper.tex:1089`). -/
noncomputable def musclModOneStepError1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  musclModStep1D u dt lam h slope Sn i - Snp1 i

theorem musclModOneStepError1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    musclModOneStepError1D u dt lam h slope Sn Snp1 i =
      musclModStep1D u dt lam h slope Sn i - Snp1 i := by rfl

/-- Flux-bounded `MUSCLmod-Trap` flux on $\alpha = 1$ (implicit Trapezoidal on $i \in \{-1, 0\}$,
explicit `MUSCLmod` elsewhere, `paper.tex:1090-1095`). -/
noncomputable def musclModTrapFlux1D (u lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  if i = -1 ∨ i = 0 then trapFlux1D u 1 h slope Sn Snp1 i
  else musclModFlux1D u lam h slope Sn i

theorem musclModTrapFlux1D_def (u lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    musclModTrapFlux1D u lam h slope Sn Snp1 i =
      if i = -1 ∨ i = 0 then trapFlux1D u 1 h slope Sn Snp1 i
      else musclModFlux1D u lam h slope Sn i := by rfl

/-- Mixed `MUSCLmod-Trap` update operator on $\alpha = 1$. -/
noncomputable def musclModTrapPhi1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  Sn i - (dt / h) *
    (musclModTrapFlux1D u lam h slope Sn Snp1 i - musclModTrapFlux1D u lam h slope Sn Snp1 (i - 1))

theorem musclModTrapPhi1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    musclModTrapPhi1D u dt lam h slope Sn Snp1 i =
      Sn i - (dt / h) *
        (musclModTrapFlux1D u lam h slope Sn Snp1 i -
          musclModTrapFlux1D u lam h slope Sn Snp1 (i - 1)) := by rfl

/-- One-step truncation error for mixed `MUSCLmod-Trap` on $\alpha = 1$ (`paper.tex:1091`). -/
noncomputable def musclModTrapOneStepError1D (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) : ℝ :=
  musclModTrapPhi1D u dt lam h slope Sn Snp1 i - Snp1 i

theorem musclModTrapOneStepError1D_def (u dt lam h : ℝ) (slope : (ℤ → ℝ) → ℤ → ℝ)
    (Sn Snp1 : ℤ → ℝ) (i : ℤ) :
    musclModTrapOneStepError1D u dt lam h slope Sn Snp1 i =
      musclModTrapPhi1D u dt lam h slope Sn Snp1 i - Snp1 i := by rfl

/-! ### 2. Uniform $O(h^3)$ One-Step Truncation Error -/

private theorem musclModFlux1D_quad (u lam a₀ a₁ a₂ : ℝ) {h : ℝ} (hh : h ≠ 0) (i k : ℤ) :
    let z₀ := ((i : ℝ) + 1 / 2) * h
    let p := fun x ↦ a₀ + a₁ * (x - z₀) + a₂ * (x - z₀) ^ 2
    musclModFlux1D u lam h (centralDiff h) (cutCellAverage 1 h p) k =
      quadExactFlux u lam h a₀ a₁ a₂ i k := by
  intro z₀ p
  have h0 : ∀ j, cutCellAverage 1 h p j =
      a₀ + a₁ * ((j - i : ℝ) * h) + a₂ * (((j - i : ℝ) * h) ^ 2 + h ^ 2 / 12) := fun j ↦ by
    have hq := quad_cellAvg_shift a₀ a₁ a₂ hh 0 i j
    simp only [sub_zero] at hq; rw [hq]
  rw [musclModFlux1D_def, centralDiff_def, smul_eq_mul, centralSecondDiff1D_def,
    h0 k, h0 (k + 1), h0 (k - 1), quadExactFlux_def]
  push_cast; field_simp; ring

private theorem abs_musclModFlux1D_le {u lam h B : ℝ} (hh : h ≠ 0) (hB : 0 ≤ B) {U : ℤ → ℝ}
    {k : ℤ} (hUk : |U k| ≤ B) (hU1 : |U (k + 1)| ≤ B) (hUm1 : |U (k - 1)| ≤ B) :
    |musclModFlux1D u lam h (centralDiff h) U k| ≤
      |u| * (3 / 2 + |1 - lam| / 2 + |lam * (1 - lam)|) * B := by
  rw [musclModFlux1D_def, abs_mul]
  have hcU := abs_centralDiff_mul_half_le hh hU1 hUm1
  have h2abs : |(1 / 4) * lam * (1 - lam) * h ^ 2 * centralSecondDiff1D h U k| ≤
      |lam * (1 - lam)| * B := by
    rw [show (1 / 4) * lam * (1 - lam) * h ^ 2 * centralSecondDiff1D h U k =
        (lam * (1 - lam)) * ((U (k + 1) - 2 * U k + U (k - 1)) / 4) by
      rw [centralSecondDiff1D_def]; field_simp,
      abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 4)]
    have htri : |U (k + 1) - 2 * U k + U (k - 1)| / 4 ≤ B := by
      have h1 := abs_add_le (U (k + 1) - 2 * U k) (U (k - 1))
      have h2 := abs_sub (U (k + 1)) (2 * U k)
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h2; linarith
    exact mul_le_mul_of_nonneg_left htri (abs_nonneg _)
  have h1abs : |(1 - lam) * centralDiff h U k * (h / 2)| ≤ |1 - lam| / 2 * B := by
    rw [mul_assoc, abs_mul]
    calc |1 - lam| * |centralDiff h U k * (h / 2)| ≤ |1 - lam| * (B / 2) :=
          mul_le_mul_of_nonneg_left hcU (abs_nonneg _)
      _ = |1 - lam| / 2 * B := by ring
  have htot : |U k + (1 - lam) * centralDiff h U k * (h / 2) -
      (1 / 4) * lam * (1 - lam) * h ^ 2 * centralSecondDiff1D h U k| ≤
      (3 / 2 + |1 - lam| / 2 + |lam * (1 - lam)|) * B := by
    have h1 := abs_sub (U k + (1 - lam) * centralDiff h U k * (h / 2))
      ((1 / 4) * lam * (1 - lam) * h ^ 2 * centralSecondDiff1D h U k)
    have h2 := abs_add_le (U k) ((1 - lam) * centralDiff h U k * (h / 2))
    nlinarith
  calc |u| * |U k + (1 - lam) * centralDiff h U k * (h / 2) -
        (1 / 4) * lam * (1 - lam) * h ^ 2 * centralSecondDiff1D h U k|
      ≤ |u| * ((3 / 2 + |1 - lam| / 2 + |lam * (1 - lam)|) * B) :=
        mul_le_mul_of_nonneg_left htot (abs_nonneg _)
    _ = |u| * (3 / 2 + |1 - lam| / 2 + |lam * (1 - lam)|) * B := by ring

private theorem musclMod_add (u lam h : ℝ) (U₁ U₂ : ℤ → ℝ) (k : ℤ) :
    musclModFlux1D u lam h (centralDiff h) (U₁ + U₂) k =
      musclModFlux1D u lam h (centralDiff h) U₁ k +
        musclModFlux1D u lam h (centralDiff h) U₂ k := by
  simp only [musclModFlux1D_def, centralDiff_def, smul_eq_mul, centralSecondDiff1D_def,
    Pi.add_apply]; ring

/-- Third-order $O(h^3)$ one-step truncation error for fully explicit `MUSCLmod`
(`paper.tex:1088-1089`). -/
theorem abs_musclModOneStepError1D_le {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 3 s₀)
    {u dt lam h M₃ : ℝ} (hu : 0 < u) (hh : 0 < h) (hdt : dt = lam * h / u)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃) (t₀ : ℝ) (i : ℤ) :
    let Sn := cutCellAverage 1 h (advectionSol1D u t₀ s₀ t₀)
    let Snp1 := cutCellAverage 1 h (advectionSol1D u t₀ s₀ (t₀ + dt))
    let K := 3 / 2 + |1 - lam| / 2 + |lam * (1 - lam)|
    |musclModOneStepError1D u dt lam h (centralDiff h) Sn Snp1 i| ≤
      (2 + 2 * |lam| * K) * (5 + |lam|) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 K
  have hK : 3 / 2 ≤ K := by
    dsimp [K]; linarith [abs_nonneg (1 - lam), abs_nonneg (lam * (1 - lam))]
  simpa [musclModOneStepError1D_def, musclModStep1D_def] using
    abs_switched_oneStepError_le hs₀ hu hh hdt hM₃ hK t₀ (fun _ ↦ False)
      (musclModFlux1D u lam h (centralDiff h)) (musclMod_add u lam h)
      (fun a₀ a₁ a₂ j k ↦ musclModFlux1D_quad u lam a₀ a₁ a₂ (ne_of_gt hh) j k)
      (fun U j k B hB hk hU ↦ abs_musclModFlux1D_le (ne_of_gt hh) hB
        (hU k (by omega)) (hU (k + 1) (by omega)) (hU (k - 1) (by omega))) i

/-- Third-order $O(h^3)$ one-step truncation error for mixed `MUSCLmod-Trap` on $\alpha = 1$
(`paper.tex:1090-1091`). -/
theorem abs_musclModTrapOneStepError1D_le {s₀ : ℝ → ℝ} (hs₀ : ContDiff ℝ 3 s₀)
    {u dt lam h M₃ : ℝ} (hu : 0 < u) (hh : 0 < h) (hdt : dt = lam * h / u)
    (hM₃ : ∀ y : ℝ, |iteratedDeriv 3 s₀ y| ≤ M₃) (t₀ : ℝ) (i : ℤ) :
    let Sn := cutCellAverage 1 h (advectionSol1D u t₀ s₀ t₀)
    let Snp1 := cutCellAverage 1 h (advectionSol1D u t₀ s₀ (t₀ + dt))
    let K := 3 / 2 + |1 - lam| / 2 + |lam * (1 - lam)|
    |musclModTrapOneStepError1D u dt lam h (centralDiff h) Sn Snp1 i| ≤
      (2 + 2 * |lam| * K) * (5 + |lam|) ^ 3 / 6 * M₃ * h ^ 3 := by
  intro Sn Snp1 K
  have hK : 3 / 2 ≤ K := by
    dsimp [K]; linarith [abs_nonneg (1 - lam), abs_nonneg (lam * (1 - lam))]
  simpa [musclModTrapOneStepError1D_def, musclModTrapPhi1D_def, musclModTrapFlux1D_def] using
    abs_switched_oneStepError_le hs₀ hu hh hdt hM₃ hK t₀ (fun k ↦ k = -1 ∨ k = 0)
      (musclModFlux1D u lam h (centralDiff h)) (musclMod_add u lam h)
      (fun a₀ a₁ a₂ j k ↦ musclModFlux1D_quad u lam a₀ a₁ a₂ (ne_of_gt hh) j k)
      (fun U j k B hB hk hU ↦ abs_musclModFlux1D_le (ne_of_gt hh) hB
        (hU k (by omega)) (hU (k + 1) (by omega)) (hU (k - 1) (by omega))) i

/-! ### 3. Von Neumann Stability of `MUSCLmod` (`paper.tex:1093`) -/

/-- Von Neumann amplification factor $G_{\mathrm{Mmod}}(\lambda, \theta)$ of `MUSCLmod`. -/
noncomputable def musclModAmpFactor (lam θ : ℝ) : ℂ :=
  let z := Complex.exp (Complex.I * (θ : ℂ))
  let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
  1 - (lam : ℂ) * (1 - zm) *
    (1 + ((1 - lam) / 4 : ℂ) * (z - zm) - ((lam * (1 - lam)) / 4 : ℂ) * (z - 2 + zm))

theorem musclModAmpFactor_def (lam θ : ℝ) :
    musclModAmpFactor lam θ =
      let z := Complex.exp (Complex.I * (θ : ℂ))
      let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
      1 - (lam : ℂ) * (1 - zm) *
        (1 + ((1 - lam) / 4 : ℂ) * (z - zm) - ((lam * (1 - lam)) / 4 : ℂ) * (z - 2 + zm)) := by
  rfl

/-- Exact Fourier eigenmode action of `musclModStep1D`. -/
theorem musclModStep1D_fourierMode {u dt lam h : ℝ} (hu : u ≠ 0) (hh : h ≠ 0)
    (hdt : dt = lam * h / u) (θ : ℝ) (j : ℤ) :
    let c : ℤ → ℝ := fun k ↦ Real.cos (θ * (k : ℝ))
    let s : ℤ → ℝ := fun k ↦ Real.sin (θ * (k : ℝ))
    (musclModStep1D u dt lam h (centralDiff h) c j : ℂ) +
        Complex.I * (musclModStep1D u dt lam h (centralDiff h) s j : ℂ) =
      musclModAmpFactor lam θ * ((c j : ℂ) + Complex.I * (s j : ℂ)) := by
  intro c s
  let e : ℤ → ℂ := fun k ↦ (c k : ℂ) + Complex.I * (s k : ℂ)
  let z := Complex.exp (Complex.I * (θ : ℂ))
  let zm := Complex.exp (-(Complex.I * (θ : ℂ)))
  have hp1 : e (j + 1) = z * e j := by
    have h1 := fourierMode_shift θ j 1; push_cast at h1; simpa [e, c, s, z] using h1
  have hm1 : e (j - 1) = zm * e j := by
    have h1 := fourierMode_shift θ j (-1)
    rw [show Complex.I * ((θ * ((-1 : ℤ) : ℝ) : ℝ) : ℂ) = -(Complex.I * (θ : ℂ)) by
      push_cast; ring] at h1
    simpa [e, c, s, zm, sub_eq_add_neg] using h1
  have hm2 : e (j - 2) = zm ^ 2 * e j := by
    have h1 := fourierMode_shift θ j (-2)
    rw [show Complex.exp (Complex.I * ((θ * ((-2 : ℤ) : ℝ) : ℝ) : ℂ)) = zm ^ 2 by
      rw [sq, ← Complex.exp_add]; congr 1; push_cast; ring] at h1
    simpa [e, c, s, sub_eq_add_neg] using h1
  have hzzm : z * zm = 1 := by
    dsimp [z, zm]; rw [← Complex.exp_add, add_neg_cancel, Complex.exp_zero]
  have hstep : ∀ U : ℤ → ℝ, musclModStep1D u dt lam h (centralDiff h) U j =
      U j - lam * ((U j + (1 - lam) / 4 * (U (j + 1) - U (j - 1)) -
        lam * (1 - lam) / 4 * (U (j + 1) - 2 * U j + U (j - 1))) -
      (U (j - 1) + (1 - lam) / 4 * (U j - U (j - 2)) -
        lam * (1 - lam) / 4 * (U j - 2 * U (j - 1) + U (j - 2)))) := fun U ↦ by
    rw [musclModStep1D_def, musclModFlux1D_def, musclModFlux1D_def, centralDiff_def,
      centralDiff_def, smul_eq_mul, smul_eq_mul, centralSecondDiff1D_def, centralSecondDiff1D_def,
      hdt, show j - 1 + 1 = j by omega, show j - 1 - 1 = j - 2 by omega]
    field_simp; ring
  rw [hstep c, hstep s, musclModAmpFactor_def]; push_cast
  have hcomb :
      ((c j : ℂ) - (lam : ℂ) * (((c j : ℂ) + (1 - (lam : ℂ)) / 4 *
          ((c (j + 1) : ℂ) - (c (j - 1) : ℂ)) - (lam : ℂ) * (1 - (lam : ℂ)) / 4 *
          ((c (j + 1) : ℂ) - 2 * (c j : ℂ) + (c (j - 1) : ℂ))) -
        ((c (j - 1) : ℂ) + (1 - (lam : ℂ)) / 4 * ((c j : ℂ) - (c (j - 2) : ℂ)) -
          (lam : ℂ) * (1 - (lam : ℂ)) / 4 * ((c j : ℂ) - 2 * (c (j - 1) : ℂ) +
          (c (j - 2) : ℂ))))) +
      Complex.I * ((s j : ℂ) - (lam : ℂ) * (((s j : ℂ) + (1 - (lam : ℂ)) / 4 *
          ((s (j + 1) : ℂ) - (s (j - 1) : ℂ)) - (lam : ℂ) * (1 - (lam : ℂ)) / 4 *
          ((s (j + 1) : ℂ) - 2 * (s j : ℂ) + (s (j - 1) : ℂ))) -
        ((s (j - 1) : ℂ) + (1 - (lam : ℂ)) / 4 * ((s j : ℂ) - (s (j - 2) : ℂ)) -
          (lam : ℂ) * (1 - (lam : ℂ)) / 4 * ((s j : ℂ) - 2 * (s (j - 1) : ℂ) +
          (s (j - 2) : ℂ))))) =
      e j - (lam : ℂ) * ((e j + (1 - (lam : ℂ)) / 4 * (e (j + 1) - e (j - 1)) -
        (lam : ℂ) * (1 - (lam : ℂ)) / 4 * (e (j + 1) - 2 * e j + e (j - 1))) -
      (e (j - 1) + (1 - (lam : ℂ)) / 4 * (e j - e (j - 2)) -
        (lam : ℂ) * (1 - (lam : ℂ)) / 4 * (e j - 2 * e (j - 1) + e (j - 2)))) := by
    dsimp [e]; ring
  rw [hcomb, hp1, hm1, hm2]
  change _ = (1 - (lam : ℂ) * (1 - zm) *
    (1 + ((1 - (lam : ℂ)) / 4) * (z - zm) - ((lam : ℂ) * (1 - (lam : ℂ)) / 4) * (z - 2 + zm))) *
    e j
  linear_combination
    -((lam : ℂ) * ((1 - (lam : ℂ)) / 4 - (lam : ℂ) * (1 - (lam : ℂ)) / 4) * e j) * hzzm

/-- Exact dissipation identity for `musclModAmpFactor`:
$1 - |G_{\mathrm{Mmod}}(\lambda, \theta)|^2 = 4 \lambda x^2 (1 - \lambda)^2 (1 + \lambda)
(1 + \lambda(1 - \lambda) x)$ with $x = \frac{1 - \cos\theta}{2}$. -/
theorem one_sub_normSq_musclModAmpFactor (lam θ : ℝ) :
    let x := (1 - Real.cos θ) / 2
    1 - Complex.normSq (musclModAmpFactor lam θ) =
      4 * lam * x ^ 2 * (1 - lam) ^ 2 * (1 + lam) * (1 + lam * (1 - lam) * x) := by
  intro x
  let c := Real.cos θ; let s := Real.sin θ
  have hs2 : s ^ 2 = 4 * x * (1 - x) := by
    have := Real.sin_sq_add_cos_sq θ; dsimp [s, c, x] at this ⊢; nlinarith
  have hc : c = 1 - 2 * x := by dsimp [c, x]; ring
  let A := 1 - 2 * lam * x ^ 2 - 2 * lam ^ 2 * x + 2 * lam ^ 3 * x ^ 2
  let B := lam * (lam ^ 2 * x - x - 1)
  have hG : musclModAmpFactor lam θ = (A : ℂ) + Complex.I * ((s * B : ℝ) : ℂ) := by
    rw [musclModAmpFactor_def]; dsimp only
    rw [exp_I_mul_real, exp_neg_I_mul_real]
    apply Complex.ext
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.re_ofNat, Complex.im_ofNat]
      dsimp [A, B, s]; rw [show Real.cos θ = 1 - 2 * x from hc]
      ring_nf; rw [show Real.sin θ ^ 2 = 4 * x * (1 - x) from hs2]; ring
    · simp only [Complex.add_re, Complex.sub_re, Complex.mul_re, Complex.one_re, Complex.ofReal_re,
        Complex.I_re, Complex.I_im, Complex.ofReal_im, Complex.one_im, Complex.add_im,
        Complex.sub_im, Complex.mul_im, Complex.div_ofNat_re, Complex.div_ofNat_im,
        Complex.re_ofNat, Complex.im_ofNat]
      dsimp [A, B, s]; rw [show Real.cos θ = 1 - 2 * x from hc]; ring
  rw [hG, normSq_ofReal_add_I]
  dsimp [A, B]; ring_nf; rw [hs2]; ring

/-- Linear stability of `MUSCLmod` under $0 \le \lambda \le 1$ (`paper.tex:1093`). -/
theorem norm_musclModAmpFactor_le_one {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) (θ : ℝ) :
    ‖musclModAmpFactor lam θ‖ ≤ 1 := by
  have h := one_sub_normSq_musclModAmpFactor lam θ; dsimp only at h
  have hx0 : 0 ≤ (1 - Real.cos θ) / 2 := by linarith [Real.cos_le_one θ]
  have h1lam : 0 ≤ 1 - lam := sub_nonneg.2 h1
  have hpos : 0 ≤ 4 * lam * ((1 - Real.cos θ) / 2) ^ 2 * (1 - lam) ^ 2 * (1 + lam) *
      (1 + lam * (1 - lam) * ((1 - Real.cos θ) / 2)) := by positivity
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg (musclModAmpFactor lam θ)]

/-- Exact sharp von Neumann stability threshold for `MUSCLmod` with $\lambda > 0$:
$|G_{\mathrm{Mmod}}(\lambda, \theta)| \le 1$ for all $\theta$ iff $\lambda^2 - \lambda \le 1$
(i.e. $0 < \lambda \le \frac{1 + \sqrt{5}}{2}$, containing the CFL range $0 < \lambda \le 1$). -/
theorem musclModAmpFactor_stable_iff_of_pos {lam : ℝ} (hpos : 0 < lam) :
    (∀ θ : ℝ, ‖musclModAmpFactor lam θ‖ ≤ 1) ↔ lam ^ 2 - lam ≤ 1 := by
  constructor
  · intro hstab
    by_contra hgt; push Not at hgt
    have hpi := hstab Real.pi
    have hns := one_sub_normSq_musclModAmpFactor lam Real.pi; dsimp only at hns
    rw [Real.cos_pi, Complex.normSq_eq_norm_sq] at hns
    have hsq : 0 < (1 - lam) ^ 2 := sq_pos_of_ne_zero (by nlinarith)
    have hfac : 0 < 4 * lam * (1 - lam) ^ 2 * (1 + lam) := by positivity
    have hneg : 1 + lam * (1 - lam) < 0 := by nlinarith
    have hprod : 4 * lam * ((1 - -1) / 2) ^ 2 * (1 - lam) ^ 2 * (1 + lam) *
        (1 + lam * (1 - lam) * ((1 - -1) / 2)) < 0 := by
      have : ((1 - (-1 : ℝ)) / 2) = 1 := by norm_num
      rw [this]; nlinarith
    nlinarith [norm_nonneg (musclModAmpFactor lam Real.pi)]
  · intro hle θ
    have h := one_sub_normSq_musclModAmpFactor lam θ; dsimp only at h
    have hx0 : 0 ≤ (1 - Real.cos θ) / 2 := by linarith [Real.cos_le_one θ]
    have hx1 : (1 - Real.cos θ) / 2 ≤ 1 := by linarith [Real.neg_one_le_cos θ]
    have hfac : 0 ≤ 1 + lam * (1 - lam) * ((1 - Real.cos θ) / 2) := by
      have : (lam ^ 2 - lam) * ((1 - Real.cos θ) / 2) ≤ 1 := by nlinarith
      nlinarith
    have h1 : 0 ≤ 4 * lam * ((1 - Real.cos θ) / 2) ^ 2 * (1 - lam) ^ 2 * (1 + lam) := by positivity
    have hnonneg : 0 ≤ 4 * lam * ((1 - Real.cos θ) / 2) ^ 2 * (1 - lam) ^ 2 * (1 + lam) *
        (1 + lam * (1 - lam) * ((1 - Real.cos θ) / 2)) := mul_nonneg h1 hfac
    rw [Complex.normSq_eq_norm_sq] at h
    nlinarith [norm_nonneg (musclModAmpFactor lam θ)]

/-- Instability of `MUSCLmod` for negative CFL numbers $\lambda < 0$ ($\lambda \neq -1$). -/
theorem exists_one_lt_norm_musclModAmpFactor_of_neg {lam : ℝ} (hneg : lam < 0) (hne : lam ≠ -1) :
    ∃ θ : ℝ, 1 < ‖musclModAmpFactor lam θ‖ := by
  by_cases hlt : lam < -1
  · refine ⟨Real.pi, ?_⟩
    have hns := one_sub_normSq_musclModAmpFactor lam Real.pi; dsimp only at hns
    rw [Real.cos_pi, Complex.normSq_eq_norm_sq] at hns
    have h1 : 0 < 4 * lam * (1 + lam) * (1 - lam) ^ 2 := by
      have : 0 < lam * (1 + lam) := by nlinarith
      have : 0 < (1 - lam) ^ 2 := by nlinarith
      nlinarith
    have h2 : 1 + lam * (1 - lam) < 0 := by nlinarith
    have hprod : 4 * lam * ((1 - -1) / 2) ^ 2 * (1 - lam) ^ 2 * (1 + lam) *
        (1 + lam * (1 - lam) * ((1 - -1) / 2)) < 0 := by
      have : ((1 - (-1 : ℝ)) / 2) = 1 := by norm_num
      rw [this]; nlinarith
    nlinarith [norm_nonneg (musclModAmpFactor lam Real.pi)]
  · have hgt : -1 < lam := lt_of_le_of_ne (not_lt.1 hlt) hne.symm
    let x := 1 / (2 * (1 + lam * (lam - 1)))
    have hden : 0 < 1 + lam * (lam - 1) := by nlinarith
    have hx_pos : 0 < x := by positivity
    have hx_lt1 : x < 1 := by dsimp [x]; rw [div_lt_one (by linarith)]; nlinarith
    let θ := Real.arccos (1 - 2 * x)
    refine ⟨θ, ?_⟩
    have hcos : Real.cos θ = 1 - 2 * x := Real.cos_arccos (by linarith) (by linarith)
    have hns := one_sub_normSq_musclModAmpFactor lam θ; dsimp only at hns
    rw [hcos, show (1 - (1 - 2 * x)) / 2 = x by ring, Complex.normSq_eq_norm_sq] at hns
    have hfac : 0 < 1 + lam * (1 - lam) * x := by
      rw [show 1 + lam * (1 - lam) * x = (2 + lam * (lam - 1)) / (2 * (1 + lam * (lam - 1))) by
        dsimp [x]; field_simp; ring]
      exact div_pos (by nlinarith) (by linarith)
    have hpos1 : 0 < x ^ 2 * (1 - lam) ^ 2 * (1 + lam) * (1 + lam * (1 - lam) * x) := by
      have : 0 < 1 - lam := by linarith
      have : 0 < 1 + lam := by linarith
      positivity
    nlinarith [norm_nonneg (musclModAmpFactor lam θ)]

end Papers.arxiv_2310_16101
