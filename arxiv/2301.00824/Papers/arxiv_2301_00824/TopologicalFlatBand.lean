module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Parhizkar, Victor Galitski, "A
   Generic Topological Criterion for Flat Bands in Two Dimensions", arXiv:2301.00824 (v2),
   https://arxiv.org/abs/2301.00824, DOI: https://doi.org/10.1103/PhysRevB.110.L121111. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_00824.Defs
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.MeasureTheory.Function.Jacobian
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Topological Flat-Band Criterion, Magic-Angle Series, and Magnetic Splitting

Formalizes the area and emergent magnetic flux integral over the fundamental nodal triangle
$\triangledown$, the phase-consistency index quantization condition, the zero-field magic-angle
series, the external magnetic field splitting and small-$H$ asymptotic expansions, and the
combined uniform-twist and uniform-strain flat-band criterion. All results are proved under
standard Lean axioms.

## Main declarations

- `simplex2Pi`, `phiMap`: Standard $2\pi$-simplex in $\mathbb{R}^2$ and linear coordinate map
  $r \mapsto (\mathbf{q}_1 \cdot \mathbf{r}, \mathbf{q}_2 \cdot \mathbf{r})$.
- `det_phiMap`, `volume_real_nodalTriangle`: Jacobian determinant
  $\frac{\sqrt{3}}{2}|\mathbf{q}|^2$ and area $\frac{3\sqrt{3}}{4}L^2$ of $\triangledown$.
- `integral_emergentB_nodalTriangle`, `fluxIndex_uniformTwist`: Exact emergent magnetic flux
  integral over $\triangledown$ and uniform-twist index
  $n_\circlearrowright = \frac{3\sqrt{3}u}{4\pi\nu}L$.
- `phase_consistency_iff`: Anomaly phase-consistency criterion
  $I_\triangledown = I_\triangledown e^{2\pi i \chi} \iff
  I_\triangledown = 0 \lor \chi \in \mathbb{Z}$.
- `firstMagicLength`, `fluxIndex_eq_one_iff`, `fluxIndex_eq_int_iff`, `twistAngle_eq_iff`:
  First magic length $L_0 = \frac{4\pi\nu}{3\sqrt{3}u}$, quantized magic-length series
  $L_n = n L_0$, and exact twist-angle inversion $\theta = 2\arcsin(a / 2L)$.
- `magneticSplitting_iff`, `magicLengthH1`, `magicLengthH2`, `magicLengthH1_asymptotic`,
  `magicLengthH2_asymptotic`: Exact external-field quadratic splitting and small-$H$ asymptotic
  expansions.
- `fluxIndex_twistStrain_eq_one_iff`: Combined twist-and-strain flat-band criterion
  $L = L_0 \sqrt{1 + \sinh^2(\omega/2)/\sin^2(\theta/2)}$.

## Source correspondence

- `main.tex` (`arXiv:2301.00824v2`), Section on $(2+0)$D reduction and magic-angle quantization,
  Eqs. (15)–(21). See `Papers/arxiv_2301_00824/ErrataCounterexamples.lean` and
  `README.md#formalization-notes` for counterexamples and analysis regarding the $L_1^-$ $O(H)$
  sign in Eq. (20) and the superseded `v1` $\theta = 2\arcsin(L/2)$ inversion formula (fixed in
  `v2`).
-/

public section

namespace Papers.arxiv_2301_00824

open Complex Real Matrix MeasureTheory Filter Set

/-! ### Coordinate Map and Exact Area / Flux Integrals over $\triangledown$ -/

/-- Standard $2\pi$-simplex in $\mathbb{R}^2$:
$\Delta_{2\pi} = \{ (u_1, u_2) \in \mathbb{R}^2 \mid u_1 \ge 0,\; u_2 \ge 0,\;
u_1 + u_2 \le 2\pi \}$. -/
def simplex2Pi : Set Plane :=
  { p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 2 * Real.pi }

theorem simplex2Pi_def :
    simplex2Pi = { p : Plane | 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 2 * Real.pi } := by
  unfold simplex2Pi; rfl

@[simp]
theorem mem_simplex2Pi_iff (p : Plane) :
    p ∈ simplex2Pi ↔ 0 ≤ p 0 ∧ 0 ≤ p 1 ∧ p 0 + p 1 ≤ 2 * Real.pi := by
  unfold simplex2Pi; rfl

/-- Linear coordinate map $\Phi_{K_D, \omega, \theta} : \mathbb{R}^2 \to \mathbb{R}^2$
sending $\mathbf{r} \mapsto (\mathbf{q}_1 \cdot \mathbf{r}, \mathbf{q}_2 \cdot \mathbf{r})$. -/
noncomputable def phiMap (K_D ω θ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun r := mkPlane (inner ℝ (qVec1 K_D ω θ) r) (inner ℝ (qVec2 K_D ω θ) r)
  map_add' r₁ r₂ := by
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero, inner_add_right]
    | 1 => simp [mkPlane_apply_one, inner_add_right]
  map_smul' c r := by
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero, inner_smul_right]
    | 1 => simp [mkPlane_apply_one, inner_smul_right]

theorem phiMap_apply (K_D ω θ : ℝ) (r : Plane) :
    phiMap K_D ω θ r = mkPlane (inner ℝ (qVec1 K_D ω θ) r) (inner ℝ (qVec2 K_D ω θ) r) := by
  unfold phiMap; rfl

@[simp]
theorem phiMap_apply_zero (K_D ω θ : ℝ) (r : Plane) :
    phiMap K_D ω θ r 0 = inner ℝ (qVec1 K_D ω θ) r := by
  simp [phiMap_apply]

@[simp]
theorem phiMap_apply_one (K_D ω θ : ℝ) (r : Plane) :
    phiMap K_D ω θ r 1 = inner ℝ (qVec2 K_D ω θ) r := by
  simp [phiMap_apply]

theorem preimage_simplex2Pi_eq_nodalTriangle (K_D ω θ : ℝ) :
    phiMap K_D ω θ ⁻¹' simplex2Pi = nodalTriangle K_D ω θ := by
  ext r
  simp [mem_nodalTriangle_iff]

private lemma inner_plane_eq (u v : Plane) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 := by
  simp [EuclideanSpace.inner_eq_star_dotProduct, mul_comm]

private lemma qVec1_zero (K_D ω θ : ℝ) :
    qVec1 K_D ω θ 0 = 2 * K_D * Real.sinh (ω / 2) := by
  rw [qVec1_def, mkPlane_apply_zero]

private lemma qVec1_one (K_D ω θ : ℝ) :
    qVec1 K_D ω θ 1 = -2 * K_D * Real.sin (θ / 2) := by
  rw [qVec1_def, mkPlane_apply_one]

private lemma qVec2_zero (K_D ω θ : ℝ) :
    qVec2 K_D ω θ 0 =
      -(1 / 2 : ℝ) * (2 * K_D * Real.sinh (ω / 2)) -
        (Real.sqrt 3 / 2) * (-2 * K_D * Real.sin (θ / 2)) := by
  rw [qVec2_def, rot120_def, mkPlane_apply_zero, qVec1_zero, qVec1_one]

private lemma qVec2_one (K_D ω θ : ℝ) :
    qVec2 K_D ω θ 1 =
      (Real.sqrt 3 / 2) * (2 * K_D * Real.sinh (ω / 2)) -
        (1 / 2 : ℝ) * (-2 * K_D * Real.sin (θ / 2)) := by
  rw [qVec2_def, rot120_def, mkPlane_apply_one, qVec1_zero, qVec1_one]

private lemma qVec3_zero (K_D ω θ : ℝ) :
    qVec3 K_D ω θ 0 =
      -(1 / 2 : ℝ) * qVec2 K_D ω θ 0 - (Real.sqrt 3 / 2) * qVec2 K_D ω θ 1 := by
  rw [qVec3_def, rot120_def, mkPlane_apply_zero]

private lemma qVec3_one (K_D ω θ : ℝ) :
    qVec3 K_D ω θ 1 =
      (Real.sqrt 3 / 2) * qVec2 K_D ω θ 0 - (1 / 2 : ℝ) * qVec2 K_D ω θ 1 := by
  rw [qVec3_def, rot120_def, mkPlane_apply_one]

private lemma qVec_sum_zero (K_D ω θ : ℝ) :
    qVec1 K_D ω θ + qVec2 K_D ω θ + qVec3 K_D ω θ = 0 := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext i
  match i with
  | 0 =>
    simp [qVec3_zero, qVec2_zero, qVec2_one, qVec1_zero]
    ring_nf
    simp only [h3]
    ring
  | 1 =>
    simp [qVec3_one, qVec2_zero, qVec2_one, qVec1_one]
    ring_nf
    simp only [h3]
    ring

private lemma inner_qVec3_eq (K_D ω θ : ℝ) (r : Plane) :
    inner ℝ (qVec3 K_D ω θ) r =
      -(inner ℝ (qVec1 K_D ω θ) r + inner ℝ (qVec2 K_D ω θ) r) := by
  have h0 : inner ℝ (qVec1 K_D ω θ + qVec2 K_D ω θ + qVec3 K_D ω θ) r = 0 := by
    rw [qVec_sum_zero, inner_zero_left]
  rw [inner_add_left, inner_add_left] at h0
  linarith

private lemma sin_two_pi_div_three_val : Real.sin (2 * Real.pi / 3) = Real.sqrt 3 / 2 := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.sin_pi_sub, Real.sin_pi_div_three]

private lemma cos_two_pi_div_three_val : Real.cos (2 * Real.pi / 3) = -(1 / 2 : ℝ) := by
  have h : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  rw [h, Real.cos_pi_sub, Real.cos_pi_div_three]

private lemma inner_unitTwistVec_qVec (K_D ω θ : ℝ) (j : Fin 3) :
    inner ℝ (unitTwistVec j) (qVec K_D ω θ j) = 2 * K_D * Real.sin (θ / 2) := by
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : Real.sqrt 3 ^ 3 = 3 * Real.sqrt 3 := by
    calc Real.sqrt 3 ^ 3 = Real.sqrt 3 ^ 2 * Real.sqrt 3 := by ring
      _ = 3 * Real.sqrt 3 := by rw [h3]
  match j with
  | 0 =>
    simp [qVec_zero, inner_plane_eq, unitTwistVec_def, mkPlane_apply_zero, mkPlane_apply_one,
      qVec1_zero, qVec1_one]
  | 1 =>
    simp [qVec_one, inner_plane_eq, unitTwistVec_def, mkPlane_apply_zero, mkPlane_apply_one,
      qVec2_zero, qVec2_one, sin_two_pi_div_three_val, cos_two_pi_div_three_val]
    ring_nf
    simp only [h3]
    ring
  | 2 =>
    simp only [qVec_two, inner_plane_eq, unitTwistVec_def, mkPlane_apply_zero, mkPlane_apply_one,
      qVec3_zero, qVec3_one, qVec2_zero, qVec2_one, Fin.isValue, Fin.val_two, Nat.cast_ofNat]
    have h4pi : 2 * Real.pi * 2 / 3 = 2 * Real.pi - 2 * Real.pi / 3 := by ring
    rw [h4pi, Real.sin_two_pi_sub, Real.cos_two_pi_sub,
      sin_two_pi_div_three_val, cos_two_pi_div_three_val]
    ring_nf
    simp only [h3, h3']
    ring

private lemma emergentB_eq_of_phi (u ν K_D ω θ : ℝ) (r : Plane) :
    emergentB u ν K_D ω θ r =
      (u / ν) * (2 * K_D * Real.sin (θ / 2)) *
        (Real.sin (phiMap K_D ω θ r 0) + Real.sin (phiMap K_D ω θ r 1) -
          Real.sin (phiMap K_D ω θ r 0 + phiMap K_D ω θ r 1)) := by
  rw [emergentB_def, Fin.sum_univ_three]
  simp_rw [inner_unitTwistVec_qVec]
  simp only [qVec_zero, qVec_one, qVec_two, phiMap_apply_zero,
    phiMap_apply_one, inner_qVec3_eq, Real.sin_neg]
  ring

/-- Determinant of the linear coordinate transformation $\Phi_{K_D, \omega, \theta}$:
$\det \Phi_{K_D, \omega, \theta} = \frac{\sqrt{3}}{2} |\mathbf{q}|^2$. -/
theorem det_phiMap (K_D ω θ : ℝ) :
    LinearMap.det (phiMap K_D ω θ) =
      (Real.sqrt 3 / 2) * moireWavevectorNorm K_D ω θ ^ 2 := by
  let e : Plane ≃ₗ[ℝ] (Fin 2 → ℝ) := WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ)
  suffices hdet :
      LinearMap.det (phiMap K_D ω θ) =
        (Real.sqrt 3 / 2) * (4 * K_D ^ 2 * (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2)) by
    rw [hdet, moireWavevectorNorm_def, mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
    ring
  rw [← LinearMap.det_conj (phiMap K_D ω θ) e,
    ← LinearMap.det_toMatrix (Pi.basisFun ℝ (Fin 2)), Matrix.det_fin_two]
  suffices hmat :
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (phiMap K_D ω θ ∘ₗ ↑e.symm |> (↑e ∘ₗ ·)) 0 0 *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (phiMap K_D ω θ ∘ₗ ↑e.symm |> (↑e ∘ₗ ·)) 1 1 -
      LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (phiMap K_D ω θ ∘ₗ ↑e.symm |> (↑e ∘ₗ ·)) 0 1 *
        LinearMap.toMatrix (Pi.basisFun ℝ (Fin 2)) (Pi.basisFun ℝ (Fin 2))
          (phiMap K_D ω θ ∘ₗ ↑e.symm |> (↑e ∘ₗ ·)) 1 0 =
        qVec1 K_D ω θ 0 * qVec2 K_D ω θ 1 - qVec1 K_D ω θ 1 * qVec2 K_D ω θ 0 by
    rw [hmat, qVec1_zero, qVec1_one, qVec2_zero, qVec2_one]
    ring
  simp [e, phiMap_apply_zero, phiMap_apply_one, inner_plane_eq]

theorem det_phiMap_pos {K_D ω θ : ℝ} (hK : K_D ≠ 0) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    0 < LinearMap.det (phiMap K_D ω θ) := by
  rw [det_phiMap, moireWavevectorNorm_def]
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hq : 0 < 2 * |K_D| * Real.sqrt (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by
    positivity
  positivity

private def simplex2PiProd : Set (ℝ × ℝ) :=
  { p : ℝ × ℝ | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ p.1 + p.2 ≤ 2 * Real.pi }

private lemma simplex2PiProd_measurableSet : MeasurableSet simplex2PiProd := by
  have h1 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.1 } :=
    isClosed_le continuous_const continuous_fst |>.measurableSet
  have h2 : MeasurableSet { p : ℝ × ℝ | 0 ≤ p.2 } :=
    isClosed_le continuous_const continuous_snd |>.measurableSet
  have h3 : MeasurableSet { p : ℝ × ℝ | p.1 + p.2 ≤ 2 * Real.pi } :=
    isClosed_le (continuous_fst.add continuous_snd) continuous_const |>.measurableSet
  exact h1.inter (h2.inter h3)

private lemma integral_simplex2PiProd (f : ℝ × ℝ → ℝ) (hf : Continuous f) :
    ∫ z in simplex2PiProd, f z =
      ∫ x in (0 : ℝ)..(2 * Real.pi), ∫ y in (0 : ℝ)..(2 * Real.pi - x), f (x, y) := by
  have hpi : (0 : ℝ) ≤ 2 * Real.pi := by positivity
  let box : Set (ℝ × ℝ) := Set.Icc (0 : ℝ) (2 * Real.pi) ×ˢ Set.Icc (0 : ℝ) (2 * Real.pi)
  have hsub : simplex2PiProd ⊆ box := by
    rintro ⟨x, y⟩ ⟨hx, hy, hxy⟩
    exact ⟨⟨hx, by linarith⟩, ⟨hy, by linarith⟩⟩
  rw [← MeasureTheory.integral_indicator simplex2PiProd_measurableSet]
  have hind : Set.indicator simplex2PiProd f =
      Set.indicator box (Set.indicator simplex2PiProd f) := by
    ext z
    by_cases hz : z ∈ simplex2PiProd
    · simp [hz, hsub hz]
    · rw [Set.indicator_of_notMem hz, Set.indicator_apply]
      split_ifs <;> simp [hz]
  rw [hind, MeasureTheory.integral_indicator (measurableSet_Icc.prod measurableSet_Icc)]
  have hint_box : IntegrableOn (Set.indicator simplex2PiProd f) box (volume.prod volume) := by
    refine (hf.continuousOn.integrableOn_compact
      (isCompact_Icc.prod isCompact_Icc)).indicator simplex2PiProd_measurableSet
  rw [MeasureTheory.Measure.volume_eq_prod, MeasureTheory.setIntegral_prod _ hint_box]
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hpi]
  refine intervalIntegral.integral_congr fun x hx ↦ ?_
  rw [Set.uIcc_of_le hpi] at hx
  have hx2 : 0 ≤ 2 * Real.pi - x := by linarith [hx.2]
  have hslice :
      (fun y : ℝ ↦ Set.indicator simplex2PiProd f (x, y)) =
        Set.indicator (Set.Icc (0 : ℝ) (2 * Real.pi - x)) (fun y ↦ f (x, y)) := by
    ext y
    by_cases hy : y ∈ Set.Icc (0 : ℝ) (2 * Real.pi - x)
    · have hmem : (x, y) ∈ simplex2PiProd := ⟨hx.1, hy.1, by linarith [hy.2]⟩
      simp [hy, hmem]
    · have hmem : (x, y) ∉ simplex2PiProd := by
        rintro ⟨_, hy0, hxy⟩
        exact hy ⟨hy0, by linarith⟩
      simp [hy, hmem]
  have hsub_y : Set.Icc (0 : ℝ) (2 * Real.pi - x) ⊆ Set.Icc (0 : ℝ) (2 * Real.pi) :=
    Set.Icc_subset_Icc_right (by linarith [hx.1])
  rw [hslice, MeasureTheory.setIntegral_indicator measurableSet_Icc,
    Set.inter_eq_right.mpr hsub_y, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le hx2]

private lemma volume_real_simplex2PiProd :
    volume.real simplex2PiProd = 2 * Real.pi ^ 2 := by
  have h1 : ∫ _z in simplex2PiProd, (1 : ℝ) = volume.real simplex2PiProd := by
    simp [Measure.real]
  rw [← h1, integral_simplex2PiProd _ continuous_const]
  have hinner : ∀ x : ℝ, (∫ _y in (0 : ℝ)..(2 * Real.pi - x), (1 : ℝ)) = 2 * Real.pi - x := by
    intro x
    simp [intervalIntegral.integral_const]
  simp_rw [hinner]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t ↦ 2 * Real.pi * t - t ^ 2 / 2) (2 * Real.pi - x) x := by
    intro x _
    have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t) (2 * Real.pi) x := by
      simpa using (hasDerivAt_id x).const_mul (2 * Real.pi)
    have hd2 : HasDerivAt (fun t : ℝ ↦ t ^ 2 / 2) x x := by
      convert ((hasDerivAt_pow 2 x).div_const 2) using 1
      ring
    exact hd1.sub hd2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
  ring

private lemma integral_sin_simplex2PiProd :
    ∫ z in simplex2PiProd, (Real.sin z.1 + Real.sin z.2 - Real.sin (z.1 + z.2)) =
      6 * Real.pi := by
  have hcont : Continuous (fun z : ℝ × ℝ ↦ Real.sin z.1 + Real.sin z.2 - Real.sin (z.1 + z.2)) :=
    (Real.continuous_sin.comp continuous_fst).add (Real.continuous_sin.comp continuous_snd)
      |>.sub (Real.continuous_sin.comp (continuous_fst.add continuous_snd))
  rw [integral_simplex2PiProd _ hcont]
  have hinner : ∀ x : ℝ,
      (∫ y in (0 : ℝ)..(2 * Real.pi - x),
        (Real.sin x + Real.sin y - Real.sin (x + y))) =
      (2 * Real.pi - x) * Real.sin x + (1 - Real.cos (2 * Real.pi - x)) +
        (Real.cos (2 * Real.pi) - Real.cos x) := by
    intro x
    have hi1 : IntervalIntegrable (fun _ : ℝ ↦ Real.sin x) volume 0 (2 * Real.pi - x) :=
      intervalIntegrable_const
    have hi2 : IntervalIntegrable Real.sin volume 0 (2 * Real.pi - x) :=
      Real.continuous_sin.intervalIntegrable _ _
    have hi3 : IntervalIntegrable (fun y : ℝ ↦ Real.sin (x + y)) volume 0 (2 * Real.pi - x) :=
      (Real.continuous_sin.comp (continuous_const.add continuous_id)).intervalIntegrable _ _
    rw [intervalIntegral.integral_sub (hi1.add hi2) hi3, intervalIntegral.integral_add hi1 hi2]
    rw [intervalIntegral.integral_const, integral_sin]
    have hshift : (∫ y in (0 : ℝ)..(2 * Real.pi - x), Real.sin (x + y)) =
        ∫ u in (x + 0)..(x + (2 * Real.pi - x)), Real.sin u := by
      simp [intervalIntegral.integral_comp_add_left]
    rw [hshift, integral_sin]
    simp only [smul_eq_mul, sub_zero, Real.cos_zero, add_zero, add_sub_cancel]
    ring
  simp_rw [hinner]
  have hterm1 : (∫ x in (0 : ℝ)..(2 * Real.pi), (2 * Real.pi - x) * Real.sin x) = 2 * Real.pi := by
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun t ↦ -(2 * Real.pi - t) * Real.cos t - Real.sin t)
          ((2 * Real.pi - x) * Real.sin x) x := by
      intro x _
      have hd1 : HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi - t)) (-(0 - 1)) x :=
        ((hasDerivAt_const x (2 * Real.pi)).sub (hasDerivAt_id x)).neg
      have hd2 : HasDerivAt (fun t : ℝ ↦ -(2 * Real.pi - t) * Real.cos t)
          (-(0 - 1) * Real.cos x + -(2 * Real.pi - x) * (-Real.sin x)) x :=
        hd1.mul (Real.hasDerivAt_cos x)
      convert hd2.sub (Real.hasDerivAt_sin x) using 1
      ring
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hterm2 :
      (∫ x in (0 : ℝ)..(2 * Real.pi), (1 - Real.cos (2 * Real.pi - x))) = 2 * Real.pi := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi))]
    have hsub_cos : (∫ x in (0 : ℝ)..(2 * Real.pi), Real.cos (2 * Real.pi - x)) =
        ∫ u in (2 * Real.pi - 2 * Real.pi)..(2 * Real.pi - 0), Real.cos u := by
      simp
    rw [hsub_cos, integral_cos]
    simp [Real.sin_two_pi]
  have hterm3 :
      (∫ x in (0 : ℝ)..(2 * Real.pi), (Real.cos (2 * Real.pi) - Real.cos x)) = 2 * Real.pi := by
    rw [intervalIntegral.integral_sub intervalIntegrable_const
      (Real.continuous_cos.intervalIntegrable _ _), integral_cos]
    simp [Real.cos_two_pi, Real.sin_two_pi]
  have hi_a :
      IntervalIntegrable (fun x ↦ (2 * Real.pi - x) * Real.sin x) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi_b :
      IntervalIntegrable (fun x ↦ 1 - Real.cos (2 * Real.pi - x)) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  have hi_c :
      IntervalIntegrable (fun x ↦ Real.cos (2 * Real.pi) - Real.cos x) volume 0 (2 * Real.pi) :=
    Continuous.intervalIntegrable (by fun_prop) 0 (2 * Real.pi)
  rw [intervalIntegral.integral_add (hi_a.add hi_b) hi_c,
    intervalIntegral.integral_add hi_a hi_b, hterm1, hterm2, hterm3]
  ring

private noncomputable def planeToProd : Plane ≃ᵐ ℝ × ℝ :=
  (MeasurableEquiv.toLp 2 (Fin 2 → ℝ)).symm.trans MeasurableEquiv.finTwoArrow

private lemma volume_preserving_planeToProd :
    MeasurePreserving planeToProd volume volume :=
  (volume_preserving_finTwoArrow ℝ).comp
    (EuclideanSpace.volume_preserving_symm_measurableEquiv_toLp (Fin 2))

private lemma preimage_simplex2PiProd_eq :
    planeToProd ⁻¹' simplex2PiProd = simplex2Pi := by
  ext p
  simp [planeToProd, simplex2PiProd, simplex2Pi]

private lemma volume_real_simplex2Pi :
    volume.real simplex2Pi = 2 * Real.pi ^ 2 := by
  rw [Measure.real, ← preimage_simplex2PiProd_eq,
    volume_preserving_planeToProd.measure_preimage simplex2PiProd_measurableSet.nullMeasurableSet]
  exact volume_real_simplex2PiProd

private lemma integral_sin_simplex2Pi :
    ∫ p in simplex2Pi, (Real.sin (p 0) + Real.sin (p 1) - Real.sin (p 0 + p 1)) =
      6 * Real.pi := by
  rw [← preimage_simplex2PiProd_eq]
  have h := volume_preserving_planeToProd.setIntegral_preimage_emb
    planeToProd.measurableEmbedding
    (fun z : ℝ × ℝ ↦ Real.sin z.1 + Real.sin z.2 - Real.sin (z.1 + z.2))
    simplex2PiProd
  simpa [planeToProd] using h.trans integral_sin_simplex2PiProd

private lemma simplex2Pi_measurableSet : MeasurableSet simplex2Pi := by
  rw [← preimage_simplex2PiProd_eq]
  exact planeToProd.measurable simplex2PiProd_measurableSet

/-- Exact area of the fundamental nodal triangle $\triangledown$:
$\mathrm{Area}(\triangledown) = \frac{4\pi^2}{\sqrt{3}|\mathbf{q}|^2} =
\frac{3\sqrt{3}}{4}L^2$. -/
theorem volume_real_nodalTriangle {K_D ω θ : ℝ} (hK : K_D ≠ 0) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    volume.real (nodalTriangle K_D ω θ) =
      (3 * Real.sqrt 3 / 4) * moireLength K_D ω θ ^ 2 := by
  have hdet_pos : 0 < LinearMap.det (phiMap K_D ω θ) := det_phiMap_pos hK hθ₀ hθπ
  rw [← preimage_simplex2Pi_eq_nodalTriangle, Measure.real,
    MeasureTheory.Measure.addHaar_preimage_linearMap volume hdet_pos.ne' simplex2Pi,
    ENNReal.toReal_mul, ENNReal.toReal_ofReal (abs_nonneg _), abs_inv,
    abs_of_pos hdet_pos]
  change (LinearMap.det (phiMap K_D ω θ))⁻¹ * volume.real simplex2Pi = _
  rw [volume_real_simplex2Pi, det_phiMap, moireLength_def]
  have hq_pos : 0 < moireWavevectorNorm K_D ω θ := by
    rw [moireWavevectorNorm_def]
    have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hq_ne : moireWavevectorNorm K_D ω θ ≠ 0 := hq_pos.ne'
  field_simp [hsqrt3_ne, hq_ne]
  nlinarith [h3]

private noncomputable def psiMap (K_D ω θ : ℝ) : Plane →ₗ[ℝ] Plane where
  toFun p :=
    let d := LinearMap.det (phiMap K_D ω θ)
    mkPlane
      ((qVec2 K_D ω θ 1 * p 0 - qVec1 K_D ω θ 1 * p 1) / d)
      ((-qVec2 K_D ω θ 0 * p 0 + qVec1 K_D ω θ 0 * p 1) / d)
  map_add' p₁ p₂ := by
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero]; ring
    | 1 => simp [mkPlane_apply_one]; ring
  map_smul' c p := by
    ext i
    match i with
    | 0 => simp [mkPlane_apply_zero]; ring
    | 1 => simp [mkPlane_apply_one]; ring

private lemma phiMap_psiMap {K_D ω θ : ℝ} (hdet : LinearMap.det (phiMap K_D ω θ) ≠ 0)
    (p : Plane) : phiMap K_D ω θ (psiMap K_D ω θ p) = p := by
  have hdet_eq :
      qVec1 K_D ω θ 0 * qVec2 K_D ω θ 1 - qVec1 K_D ω θ 1 * qVec2 K_D ω θ 0 =
        LinearMap.det (phiMap K_D ω θ) := by
    rw [det_phiMap, moireWavevectorNorm_def, qVec1_zero, qVec1_one, qVec2_zero, qVec2_one]
    have hsq :
        (2 * |K_D| * Real.sqrt (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2)) ^ 2 =
          4 * K_D ^ 2 * (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq]
    ring_nf
  ext i
  match i with
  | 0 =>
    simp only [phiMap_apply_zero, inner_plane_eq]
    dsimp [psiMap]
    rw [mkPlane_apply_zero, mkPlane_apply_one]
    field_simp [hdet]
    linear_combination p 0 * hdet_eq
  | 1 =>
    simp only [phiMap_apply_one, inner_plane_eq]
    dsimp [psiMap]
    rw [mkPlane_apply_zero, mkPlane_apply_one]
    field_simp [hdet]
    linear_combination p 1 * hdet_eq

private lemma psiMap_phiMap {K_D ω θ : ℝ} (hdet : LinearMap.det (phiMap K_D ω θ) ≠ 0)
    (r : Plane) : psiMap K_D ω θ (phiMap K_D ω θ r) = r := by
  have hdet_eq :
      qVec1 K_D ω θ 0 * qVec2 K_D ω θ 1 - qVec1 K_D ω θ 1 * qVec2 K_D ω θ 0 =
        LinearMap.det (phiMap K_D ω θ) := by
    rw [det_phiMap, moireWavevectorNorm_def, qVec1_zero, qVec1_one, qVec2_zero, qVec2_one]
    have hsq :
        (2 * |K_D| * Real.sqrt (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2)) ^ 2 =
          4 * K_D ^ 2 * (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2) := by
      rw [mul_pow, mul_pow, sq_abs, Real.sq_sqrt (by positivity)]
      ring
    rw [hsq]
    ring_nf
  ext i
  match i with
  | 0 =>
    dsimp [psiMap]
    rw [mkPlane_apply_zero]
    simp only [phiMap_apply_zero, phiMap_apply_one, inner_plane_eq]
    field_simp [hdet]
    linear_combination r 0 * hdet_eq
  | 1 =>
    dsimp [psiMap]
    rw [mkPlane_apply_one]
    simp only [phiMap_apply_zero, phiMap_apply_one, inner_plane_eq]
    field_simp [hdet]
    linear_combination r 1 * hdet_eq

/-- Exact emergent magnetic flux integral over the fundamental nodal triangle $\triangledown$
for general uniform twist $\theta$ and uniform strain $\omega$:
$\int_\triangledown B(\mathbf{r})\,d^2r =
\frac{12\pi u (2K_D \sin(\theta/2))}{\sqrt{3}\nu |\mathbf{q}|^2}$. -/
theorem integral_emergentB_nodalTriangle {u ν K_D ω θ : ℝ}
    (hν : ν ≠ 0) (hK : K_D ≠ 0) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    ∫ r in nodalTriangle K_D ω θ, emergentB u ν K_D ω θ r =
      12 * Real.pi * u * (2 * K_D * Real.sin (θ / 2)) /
        (Real.sqrt 3 * ν * moireWavevectorNorm K_D ω θ ^ 2) := by
  have hdet_pos : 0 < LinearMap.det (phiMap K_D ω θ) := det_phiMap_pos hK hθ₀ hθπ
  let einv : Plane →L[ℝ] Plane := (psiMap K_D ω θ).toContinuousLinearMap
  have hinj : Function.Injective (psiMap K_D ω θ) :=
    Function.LeftInverse.injective (phiMap_psiMap hdet_pos.ne')
  have himg : einv '' simplex2Pi = nodalTriangle K_D ω θ := by
    ext r
    simp only [Set.mem_image, einv, LinearMap.coe_toContinuousLinearMap',
      ← preimage_simplex2Pi_eq_nodalTriangle, Set.mem_preimage]
    constructor
    · rintro ⟨p, hp, rfl⟩
      rwa [phiMap_psiMap hdet_pos.ne']
    · intro hr
      exact ⟨phiMap K_D ω θ r, hr, psiMap_phiMap hdet_pos.ne' r⟩
  rw [← himg, MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul volume
    simplex2Pi_measurableSet (fun p _ ↦ einv.hasFDerivWithinAt) hinj.injOn]
  have hdet_inv : |(einv : Plane →ₗ[ℝ] Plane).det| = (LinearMap.det (phiMap K_D ω θ))⁻¹ := by
    have hcomp : (phiMap K_D ω θ).comp (einv : Plane →ₗ[ℝ] Plane) = LinearMap.id :=
      LinearMap.ext (phiMap_psiMap hdet_pos.ne')
    have hmul : LinearMap.det (phiMap K_D ω θ) * LinearMap.det (einv : Plane →ₗ[ℝ] Plane) = 1 := by
      rw [← LinearMap.det_comp, hcomp, LinearMap.det_id]
    have heinv_pos : 0 < LinearMap.det (einv : Plane →ₗ[ℝ] Plane) := by
      nlinarith
    rw [abs_of_pos heinv_pos]
    exact eq_inv_of_mul_eq_one_right hmul
  simp_rw [hdet_inv, smul_eq_mul]
  rw [MeasureTheory.integral_const_mul]
  have hcomp_B : ∀ p : Plane, emergentB u ν K_D ω θ (einv p) =
      ((u / ν) * (2 * K_D * Real.sin (θ / 2))) *
        (Real.sin (p 0) + Real.sin (p 1) - Real.sin (p 0 + p 1)) := by
    intro p
    have hep : phiMap K_D ω θ (einv p) = p := phiMap_psiMap hdet_pos.ne' p
    rw [emergentB_eq_of_phi, hep]
  simp_rw [hcomp_B, MeasureTheory.integral_const_mul, integral_sin_simplex2Pi, det_phiMap]
  have hq_pos : 0 < moireWavevectorNorm K_D ω θ := by
    rw [moireWavevectorNorm_def]
    have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
    positivity
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hq_ne : moireWavevectorNorm K_D ω θ ≠ 0 := hq_pos.ne'
  field_simp [hsqrt3_ne, hq_ne, hν]
  ring

/-- Uniform-twist emergent magnetic flux index:
$n_\circlearrowright = \frac{1}{4\pi}\int_\triangledown B(\mathbf{r})\,d^2r =
\frac{3\sqrt{3}u}{4\pi\nu} L$. -/
theorem fluxIndex_uniformTwist {u ν K_D θ : ℝ}
    (hν : ν ≠ 0) (hK : 0 < K_D) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    (1 / (4 * Real.pi)) * ∫ r in nodalTriangle K_D 0 θ, emergentB u ν K_D 0 θ r =
      3 * Real.sqrt 3 * u * moireLength K_D 0 θ / (4 * Real.pi * ν) := by
  rw [integral_emergentB_nodalTriangle hν hK.ne' hθ₀ hθπ, moireLength_def]
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hq : moireWavevectorNorm K_D 0 θ = 2 * K_D * Real.sin (θ / 2) := by
    rw [moireWavevectorNorm_def, zero_div, Real.sinh_zero, sq, mul_zero, zero_add,
      Real.sqrt_sq hsin.le, abs_of_pos hK]
  rw [hq]
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hsqrt3_ne, hpi_ne, hK.ne', hsin.ne', hν]
  ring_nf
  simp only [h3]
  ring

/-! ### Anomaly Phase-Consistency and Zero-Field Magic-Angle Series (Eqs. (15)–(17)) -/

/-- Anomaly phase-consistency condition: under a $2\pi$ chiral rotation,
$I_\triangledown = I_\triangledown e^{2\pi i \chi}$ holds if and only if either the partition
function vanishes ($I_\triangledown = 0$) or the index $\chi$ is an integer. -/
theorem phase_consistency_iff (I_tri : ℂ) (χ : ℝ) :
    I_tri = I_tri * Complex.exp (2 * Real.pi * Complex.I * (χ : ℂ)) ↔
      I_tri = 0 ∨ ∃ n : ℤ, χ = n := by
  have hexp : Complex.exp (2 * Real.pi * Complex.I * (χ : ℂ)) = 1 ↔ ∃ n : ℤ, χ = n := by
    rw [Complex.exp_eq_one_iff]
    constructor
    · rintro ⟨n, hn⟩
      refine ⟨n, ?_⟩
      have h2pi : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hcast : (χ : ℂ) = (n : ℂ) := mul_left_cancel₀ h2pi (by linear_combination hn)
      exact Complex.ofReal_inj.mp hcast
    · rintro ⟨n, rfl⟩
      exact ⟨n, by push_cast; ring⟩
  constructor
  · intro h
    by_cases hI : I_tri = 0
    · exact Or.inl hI
    · refine Or.inr (hexp.mp ?_)
      exact mul_left_cancel₀ hI (h.symm.trans (mul_one I_tri).symm)
  · rintro (rfl | hn)
    · simp
    · rw [hexp.mpr hn, mul_one]

/-- First magic moiré length scale $L_0 = \frac{4\pi\nu}{3\sqrt{3}u}$. -/
noncomputable def firstMagicLength (u ν : ℝ) : ℝ :=
  4 * Real.pi * ν / (3 * Real.sqrt 3 * u)

theorem firstMagicLength_def (u ν : ℝ) :
    firstMagicLength u ν = 4 * Real.pi * ν / (3 * Real.sqrt 3 * u) := by
  unfold firstMagicLength; rfl

theorem firstMagicLength_pos {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    0 < firstMagicLength u ν := by
  rw [firstMagicLength_def]
  positivity

/-- First magic-angle condition $n_\circlearrowright = 1 \iff L = L_0$. -/
theorem fluxIndex_eq_one_iff {u ν L : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    3 * Real.sqrt 3 * u * L / (4 * Real.pi * ν) = 1 ↔ L = firstMagicLength u ν := by
  rw [firstMagicLength_def]
  have hden : 4 * Real.pi * ν ≠ 0 := by positivity
  have hu_ne : 3 * Real.sqrt 3 * u ≠ 0 := by positivity
  rw [div_eq_one_iff_eq hden, eq_div_iff hu_ne]
  constructor <;> intro h <;> linarith

/-- Quantized magic-length series $n_\circlearrowright = n \iff L = n L_0$
for $n \in \mathbb{Z}$. -/
theorem fluxIndex_eq_int_iff {u ν L : ℝ} (hu : 0 < u) (hν : 0 < ν) (n : ℤ) :
    3 * Real.sqrt 3 * u * L / (4 * Real.pi * ν) = (n : ℝ) ↔
      L = (n : ℝ) * firstMagicLength u ν := by
  rw [firstMagicLength_def]
  have hden : 4 * Real.pi * ν ≠ 0 := by positivity
  have hu_ne : 3 * Real.sqrt 3 * u ≠ 0 := by positivity
  rw [div_eq_iff hden, mul_div_assoc', eq_div_iff hu_ne]
  constructor
  · intro h
    calc L * (3 * Real.sqrt 3 * u) = 3 * Real.sqrt 3 * u * L := by ring
      _ = (n : ℝ) * (4 * Real.pi * ν) := h
  · intro h
    calc 3 * Real.sqrt 3 * u * L = L * (3 * Real.sqrt 3 * u) := by ring
      _ = (n : ℝ) * (4 * Real.pi * ν) := h

/-- Exact uniform spacing $L_{n+1} - L_n = L_0$ between consecutive quantized magic lengths. -/
theorem magicLengthSeries_spacing (u ν : ℝ) (n : ℤ) :
    ((n + 1 : ℤ) : ℝ) * firstMagicLength u ν - (n : ℝ) * firstMagicLength u ν =
      firstMagicLength u ν := by
  push_cast
  ring

/-- Exact twist-angle inversion $L = \frac{a}{2\sin(\theta/2)} \iff \theta = 2\arcsin(a/(2L))$
for $\theta \in (0, \pi)$ and $a > 0$. -/
theorem twistAngle_eq_iff {a θ L : ℝ} (ha : 0 < a) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    L = a / (2 * Real.sin (θ / 2)) ↔ θ = 2 * Real.arcsin (a / (2 * L)) := by
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  constructor
  · rintro rfl
    have hL : 0 < a / (2 * Real.sin (θ / 2)) := by positivity
    have harg : a / (2 * (a / (2 * Real.sin (θ / 2)))) = Real.sin (θ / 2) := by
      field_simp [ha.ne', hsin.ne']
    rw [harg, Real.arcsin_sin (by linarith) (by linarith)]
    ring
  · rintro rfl
    have harg_pos : 0 < a / (2 * L) := by
      have harcsin_pos : 0 < Real.arcsin (a / (2 * L)) := by linarith
      exact Real.arcsin_pos.mp harcsin_pos
    have harg_lt : a / (2 * L) < 1 := by
      have harcsin_lt : Real.arcsin (a / (2 * L)) < Real.pi / 2 := by linarith
      exact Real.arcsin_lt_pi_div_two.mp harcsin_lt
    have hL_pos : 0 < L := by
      by_contra hL
      push Not at hL
      have : a / (2 * L) ≤ 0 := div_nonpos_of_nonneg_of_nonpos ha.le (by linarith)
      linarith
    have hhalf : 2 * Real.arcsin (a / (2 * L)) / 2 = Real.arcsin (a / (2 * L)) := by ring
    rw [hhalf, Real.sin_arcsin (by linarith) (by linarith)]
    field_simp [hL_pos.ne', harg_pos.ne']

/-! ### External Magnetic Field Splitting & Small-$H$ Asymptotics (Eqs. (18)–(20)) -/

/-- Exact quadratic equivalence between the external-field index condition
$\frac{H}{4\pi}\frac{3\sqrt{3}}{4}L^2 + s_1 \frac{3\sqrt{3}u}{4\pi\nu}L = s_2$
and the split square-root branches for $s_1, s_2 \in \{-1, 1\}$ and
$0 < H < \frac{3\sqrt{3}}{4\pi}\frac{u^2}{\nu^2}$. -/
theorem magneticSplitting_iff {u ν H L s₁ s₂ : ℝ}
    (hu : 0 < u) (hν : 0 < ν) (hH₀ : 0 < H)
    (hH_crit : H < (3 * Real.sqrt 3 / (4 * Real.pi)) * (u ^ 2 / ν ^ 2))
    (hs₁ : s₁ = 1 ∨ s₁ = -1) (hs₂ : s₂ = 1 ∨ s₂ = -1) :
    (H / (4 * Real.pi)) * ((3 * Real.sqrt 3 / 4) * L ^ 2) +
        s₁ * (3 * Real.sqrt 3 * u / (4 * Real.pi * ν)) * L = s₂ ↔
      ∃ s₃ : ℝ, (s₃ = 1 ∨ s₃ = -1) ∧
        L = -s₁ * (2 * u / (ν * H)) +
          s₃ * Real.sqrt ((2 * u / (ν * H)) ^ 2 + s₂ * (16 * Real.pi / (3 * Real.sqrt 3 * H))) := by
  have hs₁_sq : s₁ ^ 2 = 1 := by rcases hs₁ with rfl | rfl <;> norm_num
  have hs₂_ge : -1 ≤ s₂ := by rcases hs₂ with rfl | rfl <;> norm_num
  let A : ℝ := 2 * u / (ν * H)
  let B : ℝ := s₂ * (16 * Real.pi / (3 * Real.sqrt 3 * H))
  have hD_pos : 0 < A ^ 2 + B := by
    have h1 : (2 * u / (ν * H)) ^ 2 - 16 * Real.pi / (3 * Real.sqrt 3 * H) =
        (4 / H ^ 2) * (u ^ 2 / ν ^ 2 - 4 * Real.pi * H / (3 * Real.sqrt 3)) := by
      have hH_ne : H ≠ 0 := hH₀.ne'
      have hν_ne : ν ≠ 0 := hν.ne'
      have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
      field_simp [hH_ne, hν_ne, h3_ne]
      ring
    have h2 : 0 < u ^ 2 / ν ^ 2 - 4 * Real.pi * H / (3 * Real.sqrt 3) := by
      have hmul := mul_lt_mul_of_pos_right hH_crit (show 0 < 4 * Real.pi * ν ^ 2 by positivity)
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have hν_ne : ν ≠ 0 := hν.ne'
      field_simp [hpi_ne, hν_ne] at hmul
      rw [sub_pos, div_lt_div_iff₀ (show 0 < 3 * Real.sqrt 3 by positivity) (sq_pos_of_pos hν)]
      rw [show u ^ 2 = |u| ^ 2 by rw [sq_abs], abs_of_pos hu]
      nlinarith [sq_nonneg u, sq_nonneg ν]
    have h3 : (2 * u / (ν * H)) ^ 2 - 16 * Real.pi / (3 * Real.sqrt 3 * H) ≤ A ^ 2 + B := by
      dsimp [A, B]
      have hterm : 0 ≤ 16 * Real.pi / (3 * Real.sqrt 3 * H) := by positivity
      nlinarith
    have hpos_prod :
        0 < (4 / H ^ 2) * (u ^ 2 / ν ^ 2 - 4 * Real.pi * H / (3 * Real.sqrt 3)) := by positivity
    linarith
  have hquad :
      ((H / (4 * Real.pi)) * ((3 * Real.sqrt 3 / 4) * L ^ 2) +
        s₁ * (3 * Real.sqrt 3 * u / (4 * Real.pi * ν)) * L = s₂) ↔
      (L + s₁ * A) ^ 2 = A ^ 2 + B := by
    dsimp [A, B]
    have hcoeff : 0 < 3 * Real.sqrt 3 * H / (16 * Real.pi) := by positivity
    have hrew :
        (H / (4 * Real.pi)) * ((3 * Real.sqrt 3 / 4) * L ^ 2) +
          s₁ * (3 * Real.sqrt 3 * u / (4 * Real.pi * ν)) * L - s₂ =
        (3 * Real.sqrt 3 * H / (16 * Real.pi)) * ((L + s₁ * (2 * u / (ν * H))) ^ 2 -
          ((2 * u / (ν * H)) ^ 2 + s₂ * (16 * Real.pi / (3 * Real.sqrt 3 * H)))) := by
      have hH_ne : H ≠ 0 := hH₀.ne'
      have hν_ne : ν ≠ 0 := hν.ne'
      have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
      have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
      calc
        (H / (4 * Real.pi)) * ((3 * Real.sqrt 3 / 4) * L ^ 2) +
            s₁ * (3 * Real.sqrt 3 * u / (4 * Real.pi * ν)) * L - s₂ =
          (3 * Real.sqrt 3 * H / (16 * Real.pi)) *
            (L ^ 2 + 2 * L * (s₁ * (2 * u / (ν * H))) +
              s₁ ^ 2 * (2 * u / (ν * H)) ^ 2 -
              ((2 * u / (ν * H)) ^ 2 + s₂ * (16 * Real.pi / (3 * Real.sqrt 3 * H)))) := by
          rw [hs₁_sq]
          field_simp [hH_ne, hν_ne, hpi_ne, h3_ne]
          ring
        _ = (3 * Real.sqrt 3 * H / (16 * Real.pi)) * ((L + s₁ * (2 * u / (ν * H))) ^ 2 -
              ((2 * u / (ν * H)) ^ 2 + s₂ * (16 * Real.pi / (3 * Real.sqrt 3 * H)))) := by
          ring
    constructor
    · intro h
      have : (3 * Real.sqrt 3 * H / (16 * Real.pi)) * ((L + s₁ * (2 * u / (ν * H))) ^ 2 -
          ((2 * u / (ν * H)) ^ 2 + s₂ * (16 * Real.pi / (3 * Real.sqrt 3 * H)))) = 0 := by
        linarith
      rcases mul_eq_zero.mp this with h0 | h0
      · linarith
      · linarith
    · intro h
      have : (3 * Real.sqrt 3 * H / (16 * Real.pi)) * ((L + s₁ * (2 * u / (ν * H))) ^ 2 -
          ((2 * u / (ν * H)) ^ 2 + s₂ * (16 * Real.pi / (3 * Real.sqrt 3 * H)))) = 0 := by
        rw [h, sub_self, mul_zero]
      linarith
  rw [hquad]
  constructor
  · intro hsq
    have hsq' : (L + s₁ * A) ^ 2 = Real.sqrt (A ^ 2 + B) ^ 2 := by
      rw [hsq, Real.sq_sqrt hD_pos.le]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq' with hpos | hneg
    · exact ⟨1, Or.inl rfl, by dsimp [A, B] at hpos ⊢; linarith⟩
    · exact ⟨-1, Or.inr rfl, by dsimp [A, B] at hneg ⊢; linarith⟩
  · rintro ⟨s₃, hs₃, rfl⟩
    have hs₃_sq : s₃ ^ 2 = 1 := by rcases hs₃ with rfl | rfl <;> norm_num
    have hcancel : -s₁ * A + s₃ * Real.sqrt (A ^ 2 + B) + s₁ * A = s₃ * Real.sqrt (A ^ 2 + B) := by
      ring
    dsimp [A, B] at hcancel ⊢
    rw [hcancel, mul_pow, hs₃_sq, one_mul, Real.sq_sqrt hD_pos.le]

/-- First family of split magic lengths $L_1^\pm(H)$ in an external magnetic field $H$:
$L_1^s(H) = -\frac{2u}{\nu H} + \sqrt{\left(\frac{2u}{\nu H}\right)^2 +
s\frac{16\pi}{3\sqrt{3}H}}$ for $s \in \{-1, 1\}$. -/
noncomputable def magicLengthH1 (s u ν H : ℝ) : ℝ :=
  -(2 * u / (ν * H)) +
    Real.sqrt ((2 * u / (ν * H)) ^ 2 + s * (16 * Real.pi / (3 * Real.sqrt 3 * H)))

theorem magicLengthH1_def (s u ν H : ℝ) :
    magicLengthH1 s u ν H =
      -(2 * u / (ν * H)) +
        Real.sqrt ((2 * u / (ν * H)) ^ 2 + s * (16 * Real.pi / (3 * Real.sqrt 3 * H))) := by
  unfold magicLengthH1; rfl

/-- Second family of split magic lengths $L_2^\pm(H)$ in an external magnetic field $H$:
$L_2^s(H) = \frac{2u}{\nu H} + \sqrt{\left(\frac{2u}{\nu H}\right)^2 +
s\frac{16\pi}{3\sqrt{3}H}}$ for $s \in \{-1, 1\}$. -/
noncomputable def magicLengthH2 (s u ν H : ℝ) : ℝ :=
  2 * u / (ν * H) +
    Real.sqrt ((2 * u / (ν * H)) ^ 2 + s * (16 * Real.pi / (3 * Real.sqrt 3 * H)))

theorem magicLengthH2_def (s u ν H : ℝ) :
    magicLengthH2 s u ν H =
      2 * u / (ν * H) +
        Real.sqrt ((2 * u / (ν * H)) ^ 2 + s * (16 * Real.pi / (3 * Real.sqrt 3 * H))) := by
  unfold magicLengthH2; rfl

theorem magicLengthH2_eq_add_magicLengthH1 (s u ν H : ℝ) :
    magicLengthH2 s u ν H = 4 * u / (ν * H) + magicLengthH1 s u ν H := by
  rw [magicLengthH2_def, magicLengthH1_def]
  ring

private lemma magicLengthH1_remainder_bound {s u ν H : ℝ}
    (hu : 0 < u) (hν : 0 < ν) (hH₀ : 0 < H)
    (hH_half : H ≤ (3 * Real.sqrt 3 / (8 * Real.pi)) * (u ^ 2 / ν ^ 2))
    (hs : s = 1 ∨ s = -1) :
    |magicLengthH1 s u ν H -
        (s * firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H)| ≤
      (80 * Real.pi ^ 3 / (81 * Real.sqrt 3)) * (ν ^ 5 / u ^ 5) * H ^ 2 := by
  have hs_sq : s ^ 2 = 1 := by rcases hs with rfl | rfl <;> norm_num
  have hs_abs : |s| = 1 := by rcases hs with rfl | rfl <;> norm_num
  let A : ℝ := 2 * u / (ν * H)
  let B : ℝ := s * (16 * Real.pi / (3 * Real.sqrt 3 * H))
  let R : ℝ := Real.sqrt (A ^ 2 + B)
  have hA_pos : 0 < A := by dsimp [A]; positivity
  have hB_abs : |B| = 16 * Real.pi / (3 * Real.sqrt 3 * H) := by
    dsimp [B]
    rw [abs_mul, hs_abs, one_mul, abs_of_pos (by positivity)]
  have hB_le : |B| ≤ A ^ 2 / 2 := by
    rw [hB_abs]
    dsimp [A]
    have hmul := mul_le_mul_of_nonneg_right hH_half (show 0 ≤ 8 * Real.pi * ν ^ 2 by positivity)
    have hH_ne : H ≠ 0 := hH₀.ne'
    have hν_ne : ν ≠ 0 := hν.ne'
    have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hpi_ne, hν_ne] at hmul
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    calc
      16 * Real.pi * 2 = 32 * Real.pi := by ring
      _ ≤ (3 * Real.sqrt 3) * ((2 * u / (ν * H)) ^ 2 * H) := by
        have h1 : (2 * u / (ν * H)) ^ 2 * H = 4 * u ^ 2 / (ν ^ 2 * H) := by
          field_simp [hH_ne, hν_ne]
          norm_num
        rw [h1, ← mul_div_assoc, le_div_iff₀ (by positivity)]
        nlinarith [sq_nonneg u, sq_nonneg ν]
      _ = (2 * u / (ν * H)) ^ 2 * (3 * Real.sqrt 3 * H) := by ring
  have hAB_pos : 0 < A ^ 2 + B := by
    have := neg_abs_le B
    linarith [sq_pos_of_pos hA_pos]
  have hR_sq : R ^ 2 = A ^ 2 + B := Real.sq_sqrt hAB_pos.le
  have hR_nonneg : 0 ≤ R := Real.sqrt_nonneg _
  have hAR_pos : 0 < A + R := by linarith
  have hR_le : R ≤ 2 * A := by
    have hR2 : R ^ 2 ≤ (2 * A) ^ 2 := by
      have := le_abs_self B
      nlinarith
    nlinarith
  have h_rat1 : -A + R = B / (A + R) := by
    rw [eq_div_iff hAR_pos.ne']
    nlinarith [hR_sq]
  have h_L0 : s * firstMagicLength u ν = B / (2 * A) := by
    dsimp [A, B]
    rw [firstMagicLength_def]
    have hH_ne : H ≠ 0 := hH₀.ne'
    have hν_ne : ν ≠ 0 := hν.ne'
    have hu_ne : u ≠ 0 := hu.ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hH_ne, hν_ne, hu_ne, h3_ne]
    ring
  have h_lead : B ^ 2 / (8 * A ^ 3) = (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H := by
    dsimp [A, B]
    rw [mul_pow, hs_sq, one_mul]
    have hH_ne : H ≠ 0 := hH₀.ne'
    have hν_ne : ν ≠ 0 := hν.ne'
    have hu_ne : u ≠ 0 := hu.ne'
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hH_ne, hν_ne, hu_ne, h3_ne]
    nlinarith [h3]
  have h_exact :
      magicLengthH1 s u ν H -
          (s * firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H) =
        (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H *
          (B * (3 * A + R) / (A + R) ^ 3) := by
    rw [magicLengthH1_def]
    change -A + R - (s * firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H) = _
    rw [h_rat1, h_L0, ← h_lead]
    have h1 : B / (A + R) - B / (2 * A) = B * (A - R) / (2 * A * (A + R)) := by
      field_simp [hA_pos.ne', hAR_pos.ne']
      ring
    have h2 : A - R = -B / (A + R) := by
      rw [eq_div_iff hAR_pos.ne']
      nlinarith [hR_sq]
    rw [sub_sub_eq_add_sub, ← sub_add_eq_add_sub, h1, h2]
    field_simp [hA_pos.ne', hAR_pos.ne']
    linear_combination (2 * B ^ 2 * (3 * A + R)) * hR_sq
  rw [h_exact, abs_mul, abs_of_pos (by positivity)]
  rw [abs_div, abs_mul, abs_of_pos (by linarith : 0 < 3 * A + R),
    abs_of_pos (pow_pos hAR_pos 3)]
  have hfrac_le : |B| * (3 * A + R) / (A + R) ^ 3 ≤ |B| * (5 * A) / A ^ 3 := by
    have hnum : |B| * (3 * A + R) ≤ |B| * (5 * A) := by
      gcongr
      linarith
    have hden : A ^ 3 ≤ (A + R) ^ 3 := by gcongr; linarith
    exact div_le_div₀ (by positivity) hnum (pow_pos hA_pos 3) hden
  have hsimp :
      (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H * (|B| * (5 * A) / A ^ 3) =
        (80 * Real.pi ^ 3 / (81 * Real.sqrt 3)) * (ν ^ 5 / u ^ 5) * H ^ 2 := by
    rw [hB_abs]
    dsimp [A]
    have hH_ne : H ≠ 0 := hH₀.ne'
    have hν_ne : ν ≠ 0 := hν.ne'
    have hu_ne : u ≠ 0 := hu.ne'
    have h3_ne : Real.sqrt 3 ≠ 0 := by positivity
    field_simp [hH_ne, hν_ne, hu_ne, h3_ne]
    ring
  nlinarith [show 0 < (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H by positivity]

/-- Small-$H$ asymptotic expansion of $L_1^s(H)$ ($s \in \{-1, 1\}$):
$L_1^s(H) = s L_0 - \frac{4\pi^2}{27}\frac{\nu^3}{u^3} H + O(H^2)$ as $H \to 0^+$. -/
theorem magicLengthH1_asymptotic {s u ν : ℝ}
    (hu : 0 < u) (hν : 0 < ν) (hs : s = 1 ∨ s = -1) :
    ∃ C > 0, ∀ H : ℝ, 0 < H → H ≤ (3 * Real.sqrt 3 / (8 * Real.pi)) * (u ^ 2 / ν ^ 2) →
      |magicLengthH1 s u ν H -
          (s * firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H)| ≤
        C * H ^ 2 := by
  refine ⟨(80 * Real.pi ^ 3 / (81 * Real.sqrt 3)) * (ν ^ 5 / u ^ 5), by positivity, ?_⟩
  intro H hH₀ hH_half
  exact magicLengthH1_remainder_bound hu hν hH₀ hH_half hs

/-- Small-$H$ asymptotic expansion of $L_2^s(H)$ ($s \in \{-1, 1\}$):
$L_2^s(H) = \frac{4u}{\nu H} + s L_0 - \frac{4\pi^2}{27}\frac{\nu^3}{u^3} H + O(H^2)$
as $H \to 0^+$. -/
theorem magicLengthH2_asymptotic {s u ν : ℝ}
    (hu : 0 < u) (hν : 0 < ν) (hs : s = 1 ∨ s = -1) :
    ∃ C > 0, ∀ H : ℝ, 0 < H → H ≤ (3 * Real.sqrt 3 / (8 * Real.pi)) * (u ^ 2 / ν ^ 2) →
      |magicLengthH2 s u ν H -
          (4 * u / (ν * H) + s * firstMagicLength u ν -
            (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H)| ≤
        C * H ^ 2 := by
  refine ⟨(80 * Real.pi ^ 3 / (81 * Real.sqrt 3)) * (ν ^ 5 / u ^ 5), by positivity, ?_⟩
  intro H hH₀ hH_half
  have hdiff :
      magicLengthH2 s u ν H -
          (4 * u / (ν * H) + s * firstMagicLength u ν -
            (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H) =
        magicLengthH1 s u ν H -
          (s * firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H) := by
    rw [magicLengthH2_eq_add_magicLengthH1]
    ring
  rw [hdiff]
  exact magicLengthH1_remainder_bound hu hν hH₀ hH_half hs

/-- Zero-field limit $L_1^+(H) \to L_0$ as $H \to 0^+$. -/
theorem tendsto_magicLengthH1_plus {u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    Tendsto (magicLengthH1 1 u ν) (nhdsWithin 0 (Ioi 0)) (nhds (firstMagicLength u ν)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨C, hC, hbound⟩ := magicLengthH1_asymptotic hu hν (Or.inl rfl)
  let H0 : ℝ := (3 * Real.sqrt 3 / (8 * Real.pi)) * (u ^ 2 / ν ^ 2)
  let B0 : ℝ := (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) + C * H0
  have hH0_pos : 0 < H0 := by dsimp [H0]; positivity
  have hB0_pos : 0 < B0 := by dsimp [B0]; positivity
  refine ⟨min H0 (ε / B0), lt_min hH0_pos (div_pos hε hB0_pos), ?_⟩
  intro H hH_mem hH_dist
  have hH_pos : 0 < H := hH_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hH_pos] at hH_dist
  have hH_le1 : H ≤ H0 := le_of_lt (lt_of_lt_of_le hH_dist (min_le_left _ _))
  have hH_lt2 : H < ε / B0 := lt_of_lt_of_le hH_dist (min_le_right _ _)
  rw [Real.dist_eq]
  have hrem := hbound H hH_pos hH_le1
  rw [one_mul] at hrem
  have htri : |magicLengthH1 1 u ν H - firstMagicLength u ν| ≤ B0 * H := by
    have hsplit : magicLengthH1 1 u ν H - firstMagicLength u ν =
        (magicLengthH1 1 u ν H -
            (firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H)) -
          (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H := by ring
    rw [hsplit]
    have hle1 := abs_sub (magicLengthH1 1 u ν H -
        (firstMagicLength u ν - (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H))
      ((4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H)
    have hlin : |(4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H| =
        (4 * Real.pi ^ 2 / 27) * (ν ^ 3 / u ^ 3) * H := abs_of_pos (by positivity)
    have hquad : C * H ^ 2 ≤ C * H0 * H := by
      have : H ^ 2 ≤ H0 * H := by nlinarith
      nlinarith
    dsimp [B0]
    linarith
  have hBH : B0 * H < ε := (lt_div_iff₀' hB0_pos).mp hH_lt2
  linarith

/-- Untwisted divergence $L_2^s(H) \to +\infty$ as $H \to 0^+$. -/
theorem tendsto_magicLengthH2_atTop {s u ν : ℝ} (hu : 0 < u) (hν : 0 < ν) :
    Tendsto (magicLengthH2 s u ν) (nhdsWithin 0 (Ioi 0)) atTop := by
  rw [tendsto_atTop]
  intro M
  let M' : ℝ := max M 1
  have hM'_pos : 0 < M' := lt_of_lt_of_le zero_lt_one (le_max_right M 1)
  rw [eventually_nhdsWithin_iff]
  refine Metric.eventually_nhds_iff.mpr ⟨2 * u / (ν * M'), by positivity, ?_⟩
  intro H hH_dist hH_mem
  have hH_pos : 0 < H := hH_mem
  rw [Real.dist_eq, sub_zero, abs_of_pos hH_pos] at hH_dist
  have hlow : M' ≤ 2 * u / (ν * H) := by
    rw [le_div_iff₀ (by positivity)]
    rw [lt_div_iff₀ (by positivity)] at hH_dist
    nlinarith
  have hsqrt : 0 ≤ Real.sqrt ((2 * u / (ν * H)) ^ 2 + s * (16 * Real.pi / (3 * Real.sqrt 3 * H))) :=
    Real.sqrt_nonneg _
  rw [magicLengthH2_def]
  exact le_trans (le_max_left M 1) (by linarith)

/-! ### Combined Uniform Twist and Strain Flat-Band Criterion (Eq. (18)) -/

/-- Exact flux index under combined uniform twist $\theta$ and uniform strain $\omega$:
$\frac{1}{4\pi}\int_\triangledown B(\mathbf{r})\,d^2r =
\frac{2K_D\sin(\theta/2)}{|\mathbf{q}|}\frac{L}{L_0}$. -/
theorem fluxIndex_twistStrain {u ν K_D ω θ : ℝ}
    (hK : 0 < K_D) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) (hu : u ≠ 0) (hν : ν ≠ 0) :
    (1 / (4 * Real.pi)) * ∫ r in nodalTriangle K_D ω θ, emergentB u ν K_D ω θ r =
      (2 * K_D * Real.sin (θ / 2) / moireWavevectorNorm K_D ω θ) *
        (moireLength K_D ω θ / firstMagicLength u ν) := by
  rw [integral_emergentB_nodalTriangle hν hK.ne' hθ₀ hθπ, moireLength_def, firstMagicLength_def]
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hq : 0 < moireWavevectorNorm K_D ω θ := by
    rw [moireWavevectorNorm_def]
    positivity
  have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsqrt3_ne : Real.sqrt 3 ≠ 0 := by positivity
  have hpi_ne : Real.pi ≠ 0 := Real.pi_ne_zero
  field_simp [hsqrt3_ne, hpi_ne, hq.ne', hu, hν]
  nlinarith [h3]

/-- Combined uniform twist and strain flat-band criterion:
the emergent magnetic flux index over $\triangledown$ equals $1$ if and only if
$L = L_0 \sqrt{1 + \frac{\sinh^2(\omega/2)}{\sin^2(\theta/2)}}$. -/
theorem fluxIndex_twistStrain_eq_one_iff {u ν K_D ω θ : ℝ}
    (hu : 0 < u) (hν : 0 < ν) (hK : 0 < K_D) (hθ₀ : 0 < θ) (hθπ : θ < Real.pi) :
    (1 / (4 * Real.pi)) * ∫ r in nodalTriangle K_D ω θ, emergentB u ν K_D ω θ r = 1 ↔
      moireLength K_D ω θ =
        firstMagicLength u ν * Real.sqrt (1 + Real.sinh (ω / 2) ^ 2 / Real.sin (θ / 2) ^ 2) := by
  rw [fluxIndex_twistStrain hK hθ₀ hθπ hu.ne' hν.ne']
  have hsin : 0 < Real.sin (θ / 2) := Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hq_pos : 0 < moireWavevectorNorm K_D ω θ := by
    rw [moireWavevectorNorm_def]
    positivity
  have hL0_pos : 0 < firstMagicLength u ν := firstMagicLength_pos hu hν
  have hratio :
      moireWavevectorNorm K_D ω θ / (2 * K_D * Real.sin (θ / 2)) =
        Real.sqrt (1 + Real.sinh (ω / 2) ^ 2 / Real.sin (θ / 2) ^ 2) := by
    rw [moireWavevectorNorm_def, abs_of_pos hK]
    have h1 :
        (2 * K_D * Real.sqrt (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2)) /
          (2 * K_D * Real.sin (θ / 2)) =
        Real.sqrt (Real.sinh (ω / 2) ^ 2 + Real.sin (θ / 2) ^ 2) /
          Real.sqrt (Real.sin (θ / 2) ^ 2) := by
      rw [Real.sqrt_sq hsin.le]
      field_simp [hK.ne', hsin.ne']
    rw [h1, ← Real.sqrt_div (by positivity), add_div, div_self (sq_pos_of_pos hsin).ne', add_comm]
  rw [← hratio]
  have hqt_pos : 0 < 2 * K_D * Real.sin (θ / 2) := by positivity
  have hden_ne : moireWavevectorNorm K_D ω θ * firstMagicLength u ν ≠ 0 := by positivity
  have hmul :
      (2 * K_D * Real.sin (θ / 2) / moireWavevectorNorm K_D ω θ) *
          (moireLength K_D ω θ / firstMagicLength u ν) =
        ((2 * K_D * Real.sin (θ / 2)) * moireLength K_D ω θ) /
          (moireWavevectorNorm K_D ω θ * firstMagicLength u ν) := by ring
  rw [hmul, div_eq_one_iff_eq hden_ne, mul_div_assoc', eq_div_iff hqt_pos.ne']
  constructor
  · intro h
    calc moireLength K_D ω θ * (2 * K_D * Real.sin (θ / 2)) =
          2 * K_D * Real.sin (θ / 2) * moireLength K_D ω θ := by ring
      _ = moireWavevectorNorm K_D ω θ * firstMagicLength u ν := h
      _ = firstMagicLength u ν * moireWavevectorNorm K_D ω θ := by ring
  · intro h
    calc 2 * K_D * Real.sin (θ / 2) * moireLength K_D ω θ =
          moireLength K_D ω θ * (2 * K_D * Real.sin (θ / 2)) := by ring
      _ = firstMagicLength u ν * moireWavevectorNorm K_D ω θ := h
      _ = moireWavevectorNorm K_D ω θ * firstMagicLength u ν := by ring

end Papers.arxiv_2301_00824
