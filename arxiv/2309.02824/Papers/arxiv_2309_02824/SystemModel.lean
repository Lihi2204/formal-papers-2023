module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrea Bedin, Andrea Zanella, "Geometry and
   Wideband Performance of a Maximal Ratio Combining Beam", arXiv:2309.02824 (v1),
   https://arxiv.org/abs/2309.02824. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Norm
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Tactic

/-!
# System Model and Deterministic Beam Geometry for MRC Beamforming

Formalization of Section 2 (System model), Section 3 (deterministic Beam Geometry), Figure 1
(`fig:array`), and Table 1 (`tab:example_chparams`) of Andrea Bedin and Andrea Zanella,
"Geometry and Wideband Performance of a Maximal Ratio Combining Beam" (`arXiv:2309.02824v1`).

## Main declarations

* `Papers.arxiv_2309_02824.waveProjection` — orthogonal projection $P_{n, \vec{k}}$ of antenna
  position $A_n$ onto $\mathrm{span}\{\vec{k}\}$, proved equal to `Submodule.starProjection`.
* `Papers.arxiv_2309_02824.antennaPhase` — signed phase shift $\phi_{n, \vec{k}}$ at antenna
  $n$ for wavelength $\lambda$.
* `Papers.arxiv_2309_02824.channelResponse` — frequency-domain multipath channel $H_n(f)$.
* `Papers.arxiv_2309_02824.mrcWeight` — maximal ratio combining beamforming weight $\beta_n$.
* `Papers.arxiv_2309_02824.arrayFactor` — array factor $F(\vec{r})$.
* `Papers.arxiv_2309_02824.componentArrayFactor` — component array factor $F_m(\vec{r})$.
* `Papers.arxiv_2309_02824.mrcArrayFactor_eq_sum_componentArrayFactor` — decomposition of the
  MRC array factor into directional components.
* `Papers.arxiv_2309_02824.norm_componentArrayFactor_le_one`,
  `Papers.arxiv_2309_02824.componentArrayFactor_self` — unit upper bound and directional peak.
* `Papers.arxiv_2309_02824.sidelobeInterference`,
  `Papers.arxiv_2309_02824.IsEffectiveComponent` — sidelobe interference and component
  effectiveness criterion.

## Source correspondence

* `MRC_arxiv.tex:96-132` (Section 2, Eqs. (1)-(4)): `waveProjection`,
  `waveProjection_eq_starProjection`, `antennaPhase`,
  `norm_waveProjection_div_eq_abs_antennaPhase`, `channelResponse`, `mrcWeight`, `mrcWeight_eq`.
* `MRC_arxiv.tex:103-110` (`\label{fig:array}`, `figures/array.tex`):
  `figArray_projections`.
* `MRC_arxiv.tex:135-176` (Section 3, Eqs. (5)-(14)):
  `arrayFactor`, `componentArrayFactor`, `mrcArrayFactor_eq_sum_componentArrayFactor`,
  `norm_componentArrayFactor_le_one`, `componentArrayFactor_self`, `mrcArrayFactor_dir_eq`,
  `sidelobeInterference`, `IsEffectiveComponent`,
  `mrcArrayFactor_dir_eq_add_sidelobeInterference`, `componentContribution_eq`,
  `norm_sq_ge_norm_mul_sidelobe_iff`.
* `MRC_arxiv.tex:179-192`: `tableExampleDirections`,
  `norm_tableExampleDirections`.

## Formalization Notes

* `MRC_arxiv.tex:113` (Eq. (2)): writes
  $\phi_{n, \vec{k}} = \frac{\lvert P_{n, \vec{k}}\rvert}{\lambda} =
  \frac{A_n^T \vec{k}}{\|\vec{k}\| \lambda}$; since $\lvert P_{n,\vec{k}}\rvert \ge 0$, the
  first equality fails whenever $A_n^T \vec{k} < 0$ (e.g., for $A_n = (-2, 1, -1)$ and
  $\vec{k} = (1, 0, 1)$ from Figure 1), as proved in `eq2_sign_discrepancy`. We use the signed
  formula $\frac{\langle A_n, \vec{k}\rangle}{\|\vec{k}\| \lambda}$.
* `MRC_arxiv.tex:151`: writes $F_m(\vec{r}) \le 1$ for the complex-valued function
  $F_m(\vec{r})$; we formalize the modulus bound $\|F_m(\vec{r})\| \le 1$.
* `MRC_arxiv.tex:165` (Eq. (12)): prints $\vec{r}_1$ instead of $\vec{k}_h$ in the definition of
  $X_h$; `sidelobeInterference` uses $\vec{k}_h$ consistently with Eq. (10) and Eq. (15).
-/

public section

noncomputable section

open Complex InnerProductSpace Real
open scoped ComplexConjugate RealInnerProductSpace

namespace Papers.arxiv_2309_02824

section SystemModelDefs

variable {d N M : ℕ}

/-- Orthogonal projection `P_{n, k}` of antenna position `A n` onto `span {k}`. -/
def waveProjection (A : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N)
    (k : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  (⟪A n, k⟫_ℝ / ⟪k, k⟫_ℝ) • k

/-- Definitional expansion of `waveProjection`. -/
theorem waveProjection_def (A : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N)
    (k : EuclideanSpace ℝ (Fin d)) :
    waveProjection A n k = (⟪A n, k⟫_ℝ / ⟪k, k⟫_ℝ) • k := (rfl)

/-- `waveProjection A n k` agrees with Mathlib's orthogonal projection `Submodule.starProjection`
onto the 1-dimensional subspace spanned by `k` (for every `k`, including `k = 0`). -/
theorem waveProjection_eq_starProjection (A : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N)
    (k : EuclideanSpace ℝ (Fin d)) :
    waveProjection A n k = (Submodule.span ℝ {k}).starProjection (A n) := by
  symm
  apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero
  · rw [waveProjection_def]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_singleton k))
  · intro w hw
    rw [Submodule.mem_span_singleton] at hw
    rcases hw with ⟨c, rfl⟩
    rw [waveProjection_def, inner_smul_right, inner_sub_left, inner_smul_left,
      real_inner_comm k (A n)]
    simp only [starRingEnd_apply, star_trivial]
    by_cases hk : ⟪k, k⟫_ℝ = 0
    · have hk0 : k = 0 := inner_self_eq_zero.mp hk
      subst hk0
      simp
    · field_simp
      ring

/-- Signed phase shift `φ_{n, k} = ⟪A n, k⟫ / (‖k‖ * wl)` observed at antenna `n` for an
impinging wave in direction `k` and wavelength `wl`. -/
def antennaPhase (A : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) (wl : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ⟪A n, k⟫_ℝ / (‖k‖ * wl)

/-- Definitional expansion of `antennaPhase`. -/
theorem antennaPhase_def (A : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) (wl : ℝ)
    (k : EuclideanSpace ℝ (Fin d)) :
    antennaPhase A n wl k = ⟪A n, k⟫_ℝ / (‖k‖ * wl) := (rfl)

/-- For `k ≠ 0` and `0 < wl`, the normalized projection length `‖P_{n, k}‖ / wl` equals the
absolute value `|antennaPhase A n wl k|`. -/
theorem norm_waveProjection_div_eq_abs_antennaPhase
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (n : Fin N) {wl : ℝ} (hwl : 0 < wl)
    {k : EuclideanSpace ℝ (Fin d)} (hk : k ≠ 0) :
    ‖waveProjection A n k‖ / wl = |antennaPhase A n wl k| := by
  have hk_norm : 0 < ‖k‖ := norm_pos_iff.mpr hk
  have hkk : ⟪k, k⟫_ℝ = ‖k‖ ^ 2 := real_inner_self_eq_norm_sq k
  rw [waveProjection_def, antennaPhase_def, norm_smul, Real.norm_eq_abs, abs_div, hkk,
    abs_of_pos (sq_pos_of_pos hk_norm), abs_div, abs_of_pos (mul_pos hk_norm hwl)]
  field_simp

/-- Channel frequency response `H_n(f)` at antenna `n` for `M` multipath components with
amplitudes `α`, directions `k`, and delays `τ`. -/
def channelResponse (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) (n : Fin N) : ℂ :=
  ∑ m : Fin M, α m *
    Complex.exp (Complex.I * (antennaPhase A n wl (k m) : ℂ)) *
    Complex.exp (-Complex.I * (2 * Real.pi * f * τ m : ℂ))

/-- Definitional expansion of `channelResponse`. -/
theorem channelResponse_def (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl f : ℝ) (n : Fin N) :
    channelResponse α k τ A wl f n =
      ∑ m : Fin M, α m *
        Complex.exp (Complex.I * (antennaPhase A n wl (k m) : ℂ)) *
        Complex.exp (-Complex.I * (2 * Real.pi * f * τ m : ℂ)) := (rfl)

/-- Maximal ratio combining (MRC) beamforming coefficient `β_n = H_n(0)^* / N` at antenna `n`. -/
def mrcWeight (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N) : ℂ :=
  ((N : ℂ)⁻¹) * star (channelResponse α k (fun _ ↦ 0) A wl 0 n)

/-- Definitional expansion of `mrcWeight`. -/
theorem mrcWeight_def (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N) :
    mrcWeight α k A wl n =
      ((N : ℂ)⁻¹) * star (channelResponse α k (fun _ ↦ 0) A wl 0 n) := (rfl)

/-- Explicit sum representation `β_n = (1 / N) * ∑ m, α_m^* * exp (-j φ_{n, k_m})`, independent
of the path delays `τ` because the weights are evaluated at center frequency `0`. -/
theorem mrcWeight_eq (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (τ : Fin M → ℝ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N) :
    ((N : ℂ)⁻¹) * star (channelResponse α k τ A wl 0 n) =
      ((N : ℂ)⁻¹) * ∑ m : Fin M,
        star (α m) * Complex.exp (-Complex.I * (antennaPhase A n wl (k m) : ℂ)) := by
  rw [channelResponse_def]
  simp only [mul_zero, Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one,
    map_sum, map_mul, Complex.star_def, ← Complex.exp_conj, Complex.conj_I,
    Complex.conj_ofReal, neg_mul]

/-- `mrcWeight` expanded as a sum over multipath components. -/
theorem mrcWeight_eq_sum (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (n : Fin N) :
    mrcWeight α k A wl n =
      ((N : ℂ)⁻¹) * ∑ m : Fin M,
        star (α m) * Complex.exp (-Complex.I * (antennaPhase A n wl (k m) : ℂ)) := by
  rw [mrcWeight_def]
  exact mrcWeight_eq α k (fun _ ↦ 0) A wl n

/-- Array factor `F(r) = ∑ n, β_n * exp (j φ_{n, r})` for beamforming weights `β` and direction
`r`. -/
def arrayFactor (β : Fin N → ℂ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ n : Fin N, β n * Complex.exp (Complex.I * (antennaPhase A n wl r : ℂ))

/-- Definitional expansion of `arrayFactor`. -/
theorem arrayFactor_def (β : Fin N → ℂ) (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (r : EuclideanSpace ℝ (Fin d)) :
    arrayFactor β A wl r =
      ∑ n : Fin N, β n * Complex.exp (Complex.I * (antennaPhase A n wl r : ℂ)) := (rfl)

/-- Component array factor `F_m(r) = (1 / N) * ∑ n, exp (-j φ_{n, k_m}) * exp (j φ_{n, r})`
associated to a single plane-wave direction `k_m`. -/
def componentArrayFactor (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (k_m r : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ((N : ℂ)⁻¹) * ∑ n : Fin N,
    Complex.exp (-Complex.I * (antennaPhase A n wl k_m : ℂ)) *
      Complex.exp (Complex.I * (antennaPhase A n wl r : ℂ))

/-- Definitional expansion of `componentArrayFactor`. -/
theorem componentArrayFactor_def (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ)
    (k_m r : EuclideanSpace ℝ (Fin d)) :
    componentArrayFactor A wl k_m r =
      ((N : ℂ)⁻¹) * ∑ n : Fin N,
        Complex.exp (-Complex.I * (antennaPhase A n wl k_m : ℂ)) *
          Complex.exp (Complex.I * (antennaPhase A n wl r : ℂ)) := (rfl)

end SystemModelDefs

section BeamGeometry

variable {d N M : ℕ}

/-- Decomposition of the MRC array factor into a linear combination of directional component
array factors: `F(r) = ∑ m, α_m^* * F_m(r)`. -/
theorem mrcArrayFactor_eq_sum_componentArrayFactor
    (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (r : EuclideanSpace ℝ (Fin d)) :
    arrayFactor (mrcWeight α k A wl) A wl r =
      ∑ m : Fin M, star (α m) * componentArrayFactor A wl (k m) r := by
  rw [arrayFactor_def]
  simp_rw [mrcWeight_eq_sum, componentArrayFactor_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  refine Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-- Each component array factor has modulus at most `1`: `‖F_m(r)‖ ≤ 1`. -/
theorem norm_componentArrayFactor_le_one (hN : 0 < N)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (k_m r : EuclideanSpace ℝ (Fin d)) :
    ‖componentArrayFactor A wl k_m r‖ ≤ 1 := by
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr hN
  rw [componentArrayFactor_def, norm_mul, norm_inv, Complex.norm_natCast]
  calc
    (N : ℝ)⁻¹ * ‖∑ n : Fin N,
        Complex.exp (-Complex.I * (antennaPhase A n wl k_m : ℂ)) *
          Complex.exp (Complex.I * (antennaPhase A n wl r : ℂ))‖
      ≤ (N : ℝ)⁻¹ * ∑ n : Fin N,
          ‖Complex.exp (-Complex.I * (antennaPhase A n wl k_m : ℂ)) *
            Complex.exp (Complex.I * (antennaPhase A n wl r : ℂ))‖ := by
        gcongr
        exact norm_sum_le _ _
    _ = (N : ℝ)⁻¹ * ∑ _n : Fin N, (1 : ℝ) := by
        congr 1
        refine Finset.sum_congr rfl fun n _ ↦ ?_
        rw [norm_mul, show (-Complex.I * (antennaPhase A n wl k_m : ℂ)) =
            ((-antennaPhase A n wl k_m : ℝ) : ℂ) * Complex.I by push_cast; ring,
          show (Complex.I * (antennaPhase A n wl r : ℂ)) =
            ((antennaPhase A n wl r : ℝ) : ℂ) * Complex.I by ring,
          Complex.norm_exp_ofReal_mul_I, Complex.norm_exp_ofReal_mul_I, one_mul]
    _ = 1 := by
        rw [Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
          inv_mul_cancel₀ hN_pos.ne']

/-- Each component array factor attains exact value `1` in its own plane-wave direction `k_m`. -/
theorem componentArrayFactor_self (hN : 0 < N)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (k_m : EuclideanSpace ℝ (Fin d)) :
    componentArrayFactor A wl k_m k_m = 1 := by
  have hN_ne : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hN.ne'
  rw [componentArrayFactor_def]
  have hterm : ∀ n : Fin N,
      Complex.exp (-Complex.I * (antennaPhase A n wl k_m : ℂ)) *
        Complex.exp (Complex.I * (antennaPhase A n wl k_m : ℂ)) = 1 := fun n ↦ by
    rw [← Complex.exp_add]
    simp
  simp_rw [hterm, Finset.sum_const, Finset.card_fin, nsmul_eq_mul, mul_one,
    inv_mul_cancel₀ hN_ne]

/-- Every component array factor achieves its global modulus maximum at `r = k_m`. -/
theorem norm_componentArrayFactor_le_self (hN : 0 < N)
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (k_m r : EuclideanSpace ℝ (Fin d)) :
    ‖componentArrayFactor A wl k_m r‖ ≤ ‖componentArrayFactor A wl k_m k_m‖ := by
  rw [componentArrayFactor_self hN, norm_one]
  exact norm_componentArrayFactor_le_one hN A wl k_m r

/-- Sidelobe interference term `X_h` experienced in the direction of multipath component `h`. -/
def sidelobeInterference (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) : ℂ :=
  ∑ m ∈ Finset.univ.erase h, star (α m) * componentArrayFactor A wl (k m) (k h)

/-- Definitional expansion of `sidelobeInterference`. -/
theorem sidelobeInterference_def (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) :
    sidelobeInterference α k A wl h =
      ∑ m ∈ Finset.univ.erase h, star (α m) * componentArrayFactor A wl (k m) (k h) := (rfl)

/-- Gain decomposition `F(k_h) = α_h^* + ∑_{m ≠ h} α_m^* * F_m(k_h)` in direction `k_h`. -/
theorem mrcArrayFactor_dir_eq (hN : 0 < N)
    (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) :
    arrayFactor (mrcWeight α k A wl) A wl (k h) =
      star (α h) +
        ∑ m ∈ Finset.univ.erase h, star (α m) * componentArrayFactor A wl (k m) (k h) := by
  rw [mrcArrayFactor_eq_sum_componentArrayFactor,
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ h),
    componentArrayFactor_self hN, mul_one]

/-- Gain decomposition in direction `k_h` written via `sidelobeInterference`. -/
theorem mrcArrayFactor_dir_eq_add_sidelobeInterference (hN : 0 < N)
    (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) :
    arrayFactor (mrcWeight α k A wl) A wl (k h) =
      star (α h) + sidelobeInterference α k A wl h := by
  rw [mrcArrayFactor_dir_eq hN, sidelobeInterference_def]

/-- Effectiveness predicate for component `h`: `‖α_h^*‖ ≥ ‖X_h‖`. -/
def IsEffectiveComponent (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) : Prop :=
  ‖sidelobeInterference α k A wl h‖ ≤ ‖star (α h)‖

/-- Definitional expansion of `IsEffectiveComponent`. -/
theorem isEffectiveComponent_iff (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) :
    IsEffectiveComponent α k A wl h ↔
      ‖sidelobeInterference α k A wl h‖ ≤ ‖star (α h)‖ := Iff.rfl

/-- Exact algebraic contribution `F(k_h) * α_h = ‖α_h‖^2 + X_h * α_h` of component `h`. -/
theorem componentContribution_eq (hN : 0 < N)
    (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) :
    arrayFactor (mrcWeight α k A wl) A wl (k h) * α h =
      ((‖α h‖ ^ 2 : ℝ) : ℂ) + sidelobeInterference α k A wl h * α h := by
  rw [mrcArrayFactor_dir_eq_add_sidelobeInterference hN, add_mul]
  congr 1
  rw [Complex.star_def, Complex.conj_mul']
  norm_cast

/-- When `α_h ≠ 0`, component `h` is effective if and only if its quadratic self-term dominates
the cross-interference magnitude: `‖X_h * α_h‖ ≤ ‖α_h‖^2`. -/
theorem norm_sq_ge_norm_mul_sidelobe_iff
    (α : Fin M → ℂ) (k : Fin M → EuclideanSpace ℝ (Fin d))
    (A : Fin N → EuclideanSpace ℝ (Fin d)) (wl : ℝ) (h : Fin M) (hα : α h ≠ 0) :
    IsEffectiveComponent α k A wl h ↔
      ‖sidelobeInterference α k A wl h * α h‖ ≤ ‖α h‖ ^ 2 := by
  rw [isEffectiveComponent_iff, norm_star, norm_mul, sq]
  have hpos : 0 < ‖α h‖ := norm_pos_iff.mpr hα
  exact ⟨fun hle ↦ mul_le_mul_of_nonneg_right hle hpos.le,
    fun hle ↦ le_of_mul_le_mul_right hle hpos⟩

end BeamGeometry

section FiguresAndErrata

private lemma inner_toLp_fin3 (x₁ y₁ z₁ x₂ y₂ z₂ : ℝ) :
    ⟪WithLp.toLp 2 ![x₁, y₁, z₁], WithLp.toLp 2 ![x₂, y₂, z₂]⟫_ℝ =
      x₁ * x₂ + y₁ * y₂ + z₁ * z₂ := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [Fin.sum_univ_three, dotProduct]
  ring

/-- Orthogonal projections onto direction `(1, 0, 1)` for the three-antenna configuration
`A = ![ (0, 1, 1/2), (4, -1/2, 3/2), (-2, 1, -1) ]` in `ℝ^3`. -/
theorem figArray_projections :
    let A : Fin 3 → EuclideanSpace ℝ (Fin 3) :=
      ![WithLp.toLp 2 ![0, 1, 1 / 2],
        WithLp.toLp 2 ![4, -1 / 2, 3 / 2],
        WithLp.toLp 2 ![-2, 1, -1]]
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    waveProjection A 0 k = WithLp.toLp 2 ![1 / 4, 0, 1 / 4] ∧
      waveProjection A 1 k = WithLp.toLp 2 ![11 / 4, 0, 11 / 4] ∧
      waveProjection A 2 k = WithLp.toLp 2 ![-3 / 2, 0, -3 / 2] := by
  intro A k
  have hk2 : ⟪k, k⟫_ℝ = 2 := by
    simp only [k, inner_toLp_fin3]
    norm_num
  have h0 : ⟪A 0, k⟫_ℝ = 1 / 2 := by
    simp only [A, k, Matrix.cons_val_zero, inner_toLp_fin3]
    norm_num
  have h1 : ⟪A 1, k⟫_ℝ = 11 / 2 := by
    simp only [A, k, Matrix.cons_val_one, Matrix.cons_val_zero, inner_toLp_fin3]
    norm_num
  have h2 : ⟪A 2, k⟫_ℝ = -3 := by
    change ⟪WithLp.toLp 2 ![-2, 1, -1], WithLp.toLp 2 ![1, 0, 1]⟫_ℝ = -3
    rw [inner_toLp_fin3]
    norm_num
  refine ⟨?_, ?_, ?_⟩
  · rw [waveProjection_def, h0, hk2]
    ext i
    fin_cases i <;> simp [k] <;> norm_num
  · rw [waveProjection_def, h1, hk2]
    ext i
    fin_cases i <;> simp [k] <;> norm_num
  · rw [waveProjection_def, h2, hk2]
    ext i
    fin_cases i <;> simp [k]

/-- Counterexample showing that the nonnegative projection length `‖P_{n, k}‖ / wl` can differ
from the signed expression `⟪A_n, k⟫ * ‖k‖ / (⟪k, k⟫ * wl)` whenever `⟪A_n, k⟫ < 0`,
instantiated at `A_0 = (-2, 1, -1)` and `k = (1, 0, 1)` for any `wl > 0`. -/
theorem eq2_sign_discrepancy {wl : ℝ} (hwl : 0 < wl) :
    let A : Fin 1 → EuclideanSpace ℝ (Fin 3) := ![WithLp.toLp 2 ![-2, 1, -1]]
    let k : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![1, 0, 1]
    ‖waveProjection A 0 k‖ / wl ≠ (⟪A 0, k⟫_ℝ / (⟪k, k⟫_ℝ * wl)) * ‖k‖ := by
  intro A k
  have hk_ne : k ≠ 0 := by
    intro hk0
    have h := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) hk0
    simp [k] at h
  have hinner : ⟪A 0, k⟫_ℝ = -3 := by
    simp only [A, k, Matrix.cons_val_zero, inner_toLp_fin3]
    norm_num
  have hkk : ⟪k, k⟫_ℝ = 2 := by
    simp only [k, inner_toLp_fin3]
    norm_num
  have hkn : 0 < ‖k‖ := norm_pos_iff.mpr hk_ne
  have hnorm_pos : 0 < ‖waveProjection A 0 k‖ / wl := by
    rw [norm_waveProjection_div_eq_abs_antennaPhase A 0 hwl hk_ne, antennaPhase_def, abs_div,
      hinner, abs_of_pos (mul_pos hkn hwl)]
    positivity
  have hrhs_neg : (⟪A 0, k⟫_ℝ / (⟪k, k⟫_ℝ * wl)) * ‖k‖ < 0 := by
    rw [hinner, hkk]
    have h1 : (-3 : ℝ) / (2 * wl) < 0 := div_neg_of_neg_of_pos (by norm_num) (by positivity)
    exact mul_neg_of_neg_of_pos h1 hkn
  linarith

/-- Explicit four-component direction family in `ℝ^3` from the example array pattern. -/
def tableExampleDirections : Fin 4 → EuclideanSpace ℝ (Fin 3)
  | 0 => WithLp.toLp 2 ![-1, 0, 0]
  | 1 => WithLp.toLp 2 ![1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3]
  | 2 => WithLp.toLp 2 ![-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]
  | 3 => WithLp.toLp 2 ![-1 / Real.sqrt 3, -Real.sqrt (2 / 3), 0]

/-- Definitional expansion of `tableExampleDirections`. -/
theorem tableExampleDirections_def (m : Fin 4) :
    tableExampleDirections m = match m with
      | 0 => WithLp.toLp 2 ![-1, 0, 0]
      | 1 => WithLp.toLp 2 ![1 / Real.sqrt 3, -1 / Real.sqrt 3, -1 / Real.sqrt 3]
      | 2 => WithLp.toLp 2 ![-1 / Real.sqrt 2, 0, 1 / Real.sqrt 2]
      | 3 => WithLp.toLp 2 ![-1 / Real.sqrt 3, -Real.sqrt (2 / 3), 0] := by
  fin_cases m <;> rfl

/-- Every direction vector in `tableExampleDirections` has unit Euclidean norm. -/
theorem norm_tableExampleDirections (m : Fin 4) : ‖tableExampleDirections m‖ = 1 := by
  have hsq : ‖tableExampleDirections m‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, tableExampleDirections_def]
    fin_cases m
    · rw [inner_toLp_fin3]
      norm_num
    · rw [inner_toLp_fin3]
      ring_nf
      norm_num
    · rw [inner_toLp_fin3]
      ring_nf
      norm_num
    · rw [inner_toLp_fin3]
      have h23 : Real.sqrt (2 / 3) * Real.sqrt (2 / 3) = 2 / 3 :=
        Real.mul_self_sqrt (by norm_num)
      ring_nf
      rw [show (Real.sqrt (2 / 3)) ^ 2 = 2 / 3 by rw [sq, h23]]
      norm_num
  nlinarith [norm_nonneg (tableExampleDirections m)]

end FiguresAndErrata

end Papers.arxiv_2309_02824
