module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jack Keeler, Darren Crowdy, "Exact
   solutions for submerged von K\'arm\'an point vortex streets cotravelling with a wave on a
   linear shear current", arXiv:2303.18030 (v1), https://arxiv.org/abs/2303.18030v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_18030.Defs
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity

/-!
# Classical Vortex Streets and Case 1 Modified Schwarz Streamfunction

Formalization of Sections 1–3 (`(1)`–`(19)`) of `arXiv:2303.18030v1` under standard Lean
axioms, establishing:

1. Flat wave profile (, Eq. `(1)`): `flatSchwarz_on_real` and
   `flatSchwarz_eq_conj_iff` show `S = id` restricts to complex conjugation on `y = 0`, and
   `flat_waveSpeed` gives zero cotravelling wave speed `waveSpeed ω₀ 0 0 = 0`.
2. Far-field asymptotics of the generalized Schwarz velocity field (, ,
   Eqs. `(4)`–`(6)`): `schwarzVelocity_add_shear_add_waveSpeed` and `tendsto_schwarzVelocity_atBot`
   prove `schwarzVelocity ω₀ q S S' z + ω₀ y + U_f → 0` as `y → -∞`.
3. Case 1 (`q = 0`) specialization (, , Eqs. `(7)`–`(9)`):
   `schwarzVelocity_zero_eq_case1Velocity`, `modifiedSchwarzPotential_im_eq_zero`,
   `hasDerivAt_modifiedSchwarzPotential_comp`, `hasDerivAt_modifiedSchwarzPotential_line`,
   `hasDerivAt_modifiedSchwarzPotential_along_jump` (`dψ = 0`), and
   `case1Velocity_eq_zero_of_vortexJump` (`u - i v = 0`).
4. Single periodic vortex row (, Eqs. `(10)`–`(11)`):
   `hasDerivAt_singleVortexRowPotential`, `tendsto_singleVortexRowVelocity_atTop`, and
   `tendsto_singleVortexRowVelocity_atBot`.
5. Classical staggered von Kármán vortex street in unbounded irrotational flow (Eqs. `(12)`–`(14)`):
   `tendsto_classicalStaggeredVelocity_atTop`, `tendsto_classicalStaggeredVelocity_atBot`,
   `classicalStaggered_farField_vanish_iff`, `classicalStaggered_upperVortex_inducedSpeed`, and
   `classicalStaggered_lowerVortex_inducedSpeed`.
6. Non-existence of non-degenerate von Kármán vortex streets in unbounded simple shear
   (, –, Eqs. `(15)`–`(19)`):
   `shearStaggeredVelocity_eq`, `shearStaggeredUpperSpeed_eq_lowerSpeed_iff`,
   `shearInlineUpperSpeed_eq_lowerSpeed_iff`, and `no_nondegenerate_shearInlineStreet`.

## Source correspondence

- `multiple_vortices_submitted.tex` (`arXiv:2303.18030v1`),
  Sections 1–3, Equations `(1)`–`(19)`.
-/

public section

namespace Papers.arxiv_2303_18030

open Complex Filter Topology

/-! ### Section 1: Flat Wave Profile and Far-Field Wave Speed (`(1)`–`(6)`) -/

/-- For the flat wave profile `y = 0`, the identity Schwarz function `S(z) = z` agrees with
complex conjugation `z̄` (, Eq. `(1)`). -/
theorem flatSchwarz_on_real {z : ℂ} (hz : z.im = 0) : (id : ℂ → ℂ) z = starRingEnd ℂ z := by
  apply Complex.ext <;> simp [hz]

/-- The identity Schwarz function `S = id` equals `starRingEnd ℂ` precisely on `z.im = 0`
(, Eq. `(1)`). -/
theorem flatSchwarz_eq_conj_iff (z : ℂ) : (id : ℂ → ℂ) z = starRingEnd ℂ z ↔ z.im = 0 := by
  constructor
  · intro h
    have him := congrArg Complex.im h
    simp only [id_eq, conj_im] at him
    linarith
  · exact flatSchwarz_on_real

/-- For a flat interface (`Λ = 0`) with zero surface speed (`q = 0`), the cotravelling wave
speed vanishes (, Eq. `(6)`). -/
theorem flat_waveSpeed (ω₀ : ℝ) : waveSpeed ω₀ 0 0 = 0 := by
  simp [waveSpeed_apply]

/-- Exact algebraic decomposition of `schwarzVelocity ω₀ q S S' z + ω₀ z.im + waveSpeed ω₀ q Λ`
when `S(z) = z + i Λ + r(z)` (, , Eqs. `(4)`–`(6)`). -/
theorem schwarzVelocity_add_shear_add_waveSpeed {ω₀ q Λ : ℝ} {S S' r : ℂ → ℂ} {z : ℂ}
    (hS : S z = z + Complex.I * (Λ : ℂ) + r z) :
    schwarzVelocity ω₀ q S S' z + (ω₀ : ℂ) * (z.im : ℂ) + (waveSpeed ω₀ q Λ : ℂ) =
      ((Complex.I * (ω₀ : ℂ)) / 2) * r z + (q : ℂ) * (Complex.sqrt (S' z) - 1) := by
  have hz : z - starRingEnd ℂ z = 2 * Complex.I * (z.im : ℂ) := by
    apply Complex.ext <;> simp
    ring
  rw [schwarzVelocity_apply, waveSpeed_apply, hS]
  push_cast
  calc
    -((Complex.I * (ω₀ : ℂ)) / 2) * starRingEnd ℂ z + (q : ℂ) * Complex.sqrt (S' z) +
        ((Complex.I * (ω₀ : ℂ)) / 2) * (z + Complex.I * (Λ : ℂ) + r z) +
        (ω₀ : ℂ) * (z.im : ℂ) + ((Λ : ℂ) * (ω₀ : ℂ) / 2 - (q : ℂ))
      = ((Complex.I * (ω₀ : ℂ)) / 2) * (z - starRingEnd ℂ z) +
          ((Complex.I ^ 2 * (ω₀ : ℂ) * (Λ : ℂ)) / 2 + (Λ : ℂ) * (ω₀ : ℂ) / 2) +
          (ω₀ : ℂ) * (z.im : ℂ) + ((Complex.I * (ω₀ : ℂ)) / 2) * r z +
          (q : ℂ) * (Complex.sqrt (S' z) - 1) := by ring
    _ = ((Complex.I * (ω₀ : ℂ)) / 2) * (2 * Complex.I * (z.im : ℂ)) +
          ((-1 * (ω₀ : ℂ) * (Λ : ℂ)) / 2 + (Λ : ℂ) * (ω₀ : ℂ) / 2) +
          (ω₀ : ℂ) * (z.im : ℂ) + ((Complex.I * (ω₀ : ℂ)) / 2) * r z +
          (q : ℂ) * (Complex.sqrt (S' z) - 1) := by rw [hz, Complex.I_sq]
    _ = (Complex.I ^ 2 * (ω₀ : ℂ) * (z.im : ℂ) + (ω₀ : ℂ) * (z.im : ℂ)) +
          ((Complex.I * (ω₀ : ℂ)) / 2) * r z + (q : ℂ) * (Complex.sqrt (S' z) - 1) := by ring
    _ = ((Complex.I * (ω₀ : ℂ)) / 2) * r z + (q : ℂ) * (Complex.sqrt (S' z) - 1) := by
          rw [Complex.I_sq]; ring

/-- Far-field deep-water asymptotics of the generalized Schwarz velocity field: if
`S(z) = z + i Λ + r(z)` with `r(z) → 0` and `S'(z) → 1` as `y = z.im → -∞`, then
`schwarzVelocity ω₀ q S S' z + ω₀ y + waveSpeed ω₀ q Λ → 0` (, ,
Eqs. `(4)`–`(6)`). -/
theorem tendsto_schwarzVelocity_atBot {ω₀ q Λ : ℝ} {S S' r : ℂ → ℂ} (x : ℝ)
    (hS : ∀ y : ℝ, S ((x : ℂ) + Complex.I * (y : ℂ)) =
      (x : ℂ) + Complex.I * (y : ℂ) + Complex.I * (Λ : ℂ) +
        r ((x : ℂ) + Complex.I * (y : ℂ)))
    (hr : Tendsto (fun y : ℝ ↦ r ((x : ℂ) + Complex.I * (y : ℂ))) atBot (nhds 0))
    (hS' : Tendsto (fun y : ℝ ↦ S' ((x : ℂ) + Complex.I * (y : ℂ))) atBot (nhds 1)) :
    Tendsto
      (fun y : ℝ ↦
        schwarzVelocity ω₀ q S S' ((x : ℂ) + Complex.I * (y : ℂ)) +
          (ω₀ : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)).im : ℂ) +
          (waveSpeed ω₀ q Λ : ℂ))
      atBot (nhds 0) := by
  have hrew :
      (fun y : ℝ ↦
        schwarzVelocity ω₀ q S S' ((x : ℂ) + Complex.I * (y : ℂ)) +
          (ω₀ : ℂ) * (((x : ℂ) + Complex.I * (y : ℂ)).im : ℂ) +
          (waveSpeed ω₀ q Λ : ℂ)) =
      fun y : ℝ ↦
        ((Complex.I * (ω₀ : ℂ)) / 2) * r ((x : ℂ) + Complex.I * (y : ℂ)) +
          (q : ℂ) * (Complex.sqrt (S' ((x : ℂ) + Complex.I * (y : ℂ))) - 1) := by
    ext y
    exact schwarzVelocity_add_shear_add_waveSpeed (hS y)
  rw [hrew]
  have hsqrt :
      Tendsto (fun y : ℝ ↦ Complex.sqrt (S' ((x : ℂ) + Complex.I * (y : ℂ))) - 1)
        atBot (nhds 0) := by
    have hcont : ContinuousAt Complex.sqrt 1 :=
      continuousAt_cpow_const (by norm_num : (1 : ℂ) ∈ Complex.slitPlane)
    have hlim1 :
        Tendsto (fun y : ℝ ↦ Complex.sqrt (S' ((x : ℂ) + Complex.I * (y : ℂ))))
          atBot (nhds (Complex.sqrt 1)) := hcont.tendsto.comp hS'
    rw [Complex.sqrt_one] at hlim1
    simpa using hlim1.sub (tendsto_const_nhds (x := (1 : ℂ)))
  have hterm1 :
      Tendsto (fun y : ℝ ↦ ((Complex.I * (ω₀ : ℂ)) / 2) * r ((x : ℂ) + Complex.I * (y : ℂ)))
        atBot (nhds 0) := by
    simpa using hr.const_mul ((Complex.I * (ω₀ : ℂ)) / 2)
  have hterm2 :
      Tendsto
        (fun y : ℝ ↦ (q : ℂ) * (Complex.sqrt (S' ((x : ℂ) + Complex.I * (y : ℂ))) - 1))
        atBot (nhds 0) := by
    simpa using hsqrt.const_mul (q : ℂ)
  simpa using hterm1.add hterm2

/-! ### Section 2: Case 1 (`q = 0`) Specialization and Modified Schwarz Potential (`(7)`–`(9)`) -/

/-- Setting `q = 0` in the generalized Schwarz velocity `(4)` yields the Case 1 velocity field
`case1Velocity ω₀ S` (, Eq. `(8)`). -/
theorem schwarzVelocity_zero_eq_case1Velocity (ω₀ : ℝ) (S S' : ℂ → ℂ) (z : ℂ) :
    schwarzVelocity ω₀ 0 S S' z = case1Velocity ω₀ S z := by
  simp only [schwarzVelocity_apply, case1Velocity_apply, ofReal_zero, zero_mul, add_zero]
  ring

/-- The modified Schwarz potential `ψ(z, z̄)` is real-valued for all `z : ℂ`
(, Eq. `(7)`). -/
theorem modifiedSchwarzPotential_im_eq_zero (ω₀ : ℝ) (F : ℂ → ℂ) (z : ℂ) :
    (modifiedSchwarzPotential ω₀ F z).im = 0 := by
  simp only [modifiedSchwarzPotential_apply, neg_mul, neg_im, div_ofNat, mul_im, ofReal_re,
    sub_im, conj_im, ofReal_im, sub_re, conj_re]
  ring

/-- Along any real-differentiable curve `γ : ℝ → ℂ`, the derivative of the modified Schwarz
streamfunction `ψ(γ(t), \overline{γ(t)})` satisfies the differential identity `(9)` when `F' = S`
(, Eq. `(9)`). -/
theorem hasDerivAt_modifiedSchwarzPotential_comp {ω₀ : ℝ} {S F : ℂ → ℂ} {γ : ℝ → ℂ}
    {v : ℂ} {t : ℝ} (hγ : HasDerivAt γ v t) (hF : HasDerivAt F (S (γ t)) (γ t)) :
    HasDerivAt (fun s : ℝ ↦ modifiedSchwarzPotential ω₀ F (γ s))
      (-((ω₀ : ℂ) / 4) *
        ((starRingEnd ℂ (γ t) - S (γ t)) * v +
          (γ t - starRingEnd ℂ (S (γ t))) * starRingEnd ℂ v)) t := by
  have hγ_conj : HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (γ s)) (starRingEnd ℂ v) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hγ
  have hprod :
      HasDerivAt (fun s : ℝ ↦ γ s * starRingEnd ℂ (γ s))
        (v * starRingEnd ℂ (γ t) + γ t * starRingEnd ℂ v) t :=
    hγ.mul hγ_conj
  have hF_comp : HasDerivAt (fun s : ℝ ↦ F (γ s)) (S (γ t) * v) t :=
    HasDerivAt.comp t hF hγ
  have hF_conj :
      HasDerivAt (fun s : ℝ ↦ starRingEnd ℂ (F (γ s)))
        (starRingEnd ℂ (S (γ t) * v)) t :=
    Complex.conjCLE.hasFDerivAt.comp_hasDerivAt t hF_comp
  have hsum :
      HasDerivAt (fun s : ℝ ↦ γ s * starRingEnd ℂ (γ s) - F (γ s) - starRingEnd ℂ (F (γ s)))
        ((v * starRingEnd ℂ (γ t) + γ t * starRingEnd ℂ v) -
          S (γ t) * v - starRingEnd ℂ (S (γ t) * v)) t :=
    (hprod.sub hF_comp).sub hF_conj
  have hscaled := hsum.const_mul (-((ω₀ : ℂ) / 4))
  have hval :
      -((ω₀ : ℂ) / 4) *
          ((v * starRingEnd ℂ (γ t) + γ t * starRingEnd ℂ v) -
            S (γ t) * v - starRingEnd ℂ (S (γ t) * v)) =
        -((ω₀ : ℂ) / 4) *
          ((starRingEnd ℂ (γ t) - S (γ t)) * v +
            (γ t - starRingEnd ℂ (S (γ t))) * starRingEnd ℂ v) := by
    rw [map_mul]
    ring
  rw [hval] at hscaled
  simpa only [modifiedSchwarzPotential_apply] using hscaled

/-- Wirtinger relation between the directional derivative of `modifiedSchwarzPotential ω₀ F` and
the Case 1 complex velocity `case1Velocity ω₀ S` (, ,
Eqs. `(7)`–`(9)`). -/
theorem hasDerivAt_modifiedSchwarzPotential_comp_case1Velocity {ω₀ : ℝ} {S F : ℂ → ℂ}
    {γ : ℝ → ℂ} {v : ℂ} {t : ℝ} (hγ : HasDerivAt γ v t) (hF : HasDerivAt F (S (γ t)) (γ t)) :
    HasDerivAt (fun s : ℝ ↦ modifiedSchwarzPotential ω₀ F (γ s))
      (-(Complex.I / 2) * case1Velocity ω₀ S (γ t) * v +
        (Complex.I / 2) * starRingEnd ℂ (case1Velocity ω₀ S (γ t)) * starRingEnd ℂ v) t := by
  have h := hasDerivAt_modifiedSchwarzPotential_comp (ω₀ := ω₀) hγ hF
  have hvel1 :
      -(Complex.I / 2) * case1Velocity ω₀ S (γ t) =
        -((ω₀ : ℂ) / 4) * (starRingEnd ℂ (γ t) - S (γ t)) := by
    rw [case1Velocity_apply]
    calc
      -(Complex.I / 2) * (-((Complex.I * (ω₀ : ℂ)) / 2) * (starRingEnd ℂ (γ t) - S (γ t))) =
          (Complex.I ^ 2 * (ω₀ : ℂ) / 4) * (starRingEnd ℂ (γ t) - S (γ t)) := by ring
      _ = -((ω₀ : ℂ) / 4) * (starRingEnd ℂ (γ t) - S (γ t)) := by rw [Complex.I_sq]; ring
  have hvel2 :
      (Complex.I / 2) * starRingEnd ℂ (case1Velocity ω₀ S (γ t)) =
        -((ω₀ : ℂ) / 4) * (γ t - starRingEnd ℂ (S (γ t))) := by
    rw [case1Velocity_apply, map_mul, map_neg, map_div₀, map_mul, map_ofNat, Complex.conj_I,
      Complex.conj_ofReal, map_sub, starRingEnd_self_apply]
    calc
      (Complex.I / 2) * (-((-Complex.I * (ω₀ : ℂ)) / 2) * (γ t - starRingEnd ℂ (S (γ t)))) =
          (Complex.I ^ 2 * (ω₀ : ℂ) / 4) * (γ t - starRingEnd ℂ (S (γ t))) := by ring
      _ = -((ω₀ : ℂ) / 4) * (γ t - starRingEnd ℂ (S (γ t))) := by rw [Complex.I_sq]; ring
  have hrew :
      -((ω₀ : ℂ) / 4) *
          ((starRingEnd ℂ (γ t) - S (γ t)) * v +
            (γ t - starRingEnd ℂ (S (γ t))) * starRingEnd ℂ v) =
        -(Complex.I / 2) * case1Velocity ω₀ S (γ t) * v +
          (Complex.I / 2) * starRingEnd ℂ (case1Velocity ω₀ S (γ t)) * starRingEnd ℂ v := by
    calc
      -((ω₀ : ℂ) / 4) *
          ((starRingEnd ℂ (γ t) - S (γ t)) * v +
            (γ t - starRingEnd ℂ (S (γ t))) * starRingEnd ℂ v) =
          (-((ω₀ : ℂ) / 4) * (starRingEnd ℂ (γ t) - S (γ t))) * v +
            (-((ω₀ : ℂ) / 4) * (γ t - starRingEnd ℂ (S (γ t)))) * starRingEnd ℂ v := by ring
      _ = -(Complex.I / 2) * case1Velocity ω₀ S (γ t) * v +
            (Complex.I / 2) * starRingEnd ℂ (case1Velocity ω₀ S (γ t)) * starRingEnd ℂ v := by
          rw [← hvel1, ← hvel2]
  rwa [hrew] at h

/-- Directional derivative of `modifiedSchwarzPotential ω₀ F` at `z` in direction `v : ℂ` in
terms of `case1Velocity ω₀ S z` (, , Eqs. `(7)`–`(9)`). -/
theorem hasDerivAt_modifiedSchwarzPotential_line {ω₀ : ℝ} {S F : ℂ → ℂ} {z v : ℂ}
    (hF : HasDerivAt F (S z) z) :
    HasDerivAt (fun t : ℝ ↦ modifiedSchwarzPotential ω₀ F (z + (t : ℂ) * v))
      (-(Complex.I / 2) * case1Velocity ω₀ S z * v +
        (Complex.I / 2) * starRingEnd ℂ (case1Velocity ω₀ S z) * starRingEnd ℂ v) 0 := by
  have hline : HasDerivAt (fun t : ℝ ↦ z + (t : ℂ) * v) v 0 := by
    simpa using ((Complex.ofRealCLM.hasDerivAt (x := (0 : ℝ))).mul_const v).const_add z
  have hF0 : HasDerivAt F (S (z + ((0 : ℝ) : ℂ) * v)) (z + ((0 : ℝ) : ℂ) * v) := by
    simpa using hF
  simpa using hasDerivAt_modifiedSchwarzPotential_comp_case1Velocity hline hF0

/-- Kinematic boundary condition: along any differentiable curve `γ : ℝ → ℂ` lying on the vortex
jump `z̄ = S(z)`, the modified Schwarz streamfunction has zero derivative (`dψ = 0`, Eq. `(9)`). -/
theorem hasDerivAt_modifiedSchwarzPotential_along_jump {ω₀ : ℝ} {S F : ℂ → ℂ} {γ : ℝ → ℂ}
    (hγ : ∀ t : ℝ, DifferentiableAt ℝ γ t) (hjump : ∀ t : ℝ, starRingEnd ℂ (γ t) = S (γ t))
    (hF : ∀ t : ℝ, HasDerivAt F (S (γ t)) (γ t)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ modifiedSchwarzPotential ω₀ F (γ s)) 0 t := by
  have h := hasDerivAt_modifiedSchwarzPotential_comp (ω₀ := ω₀) (hγ t).hasDerivAt (hF t)
  have hconj : γ t = starRingEnd ℂ (S (γ t)) := by
    rw [← hjump t, starRingEnd_self_apply]
  have hzero :
      -((ω₀ : ℂ) / 4) *
          ((starRingEnd ℂ (γ t) - S (γ t)) * deriv γ t +
            (γ t - starRingEnd ℂ (S (γ t))) * starRingEnd ℂ (deriv γ t)) = 0 := by
    rw [hjump t, ← hconj]
    ring
  rwa [hzero] at h

/-- Dynamic boundary condition: on the vortex jump `z̄ = S(z)`, the Case 1 complex velocity
vanishes (`u - i v = 0`, Eq. `(8)`). -/
theorem case1Velocity_eq_zero_of_vortexJump {ω₀ : ℝ} {S : ℂ → ℂ} {z : ℂ}
    (hz : starRingEnd ℂ z = S z) : case1Velocity ω₀ S z = 0 := by
  simp [case1Velocity_apply, hz]

/-! ### Section 3: Single Periodic Vortex Row and Classical von Kármán Streets (`(10)`–`(19)`) -/

/-- Complex differentiability `dw/dz = -(i Γ / (2 c)) cot(π z / c)` of the complex potential for a
single `c`-periodic row of point vortices (, Eqs. `(10)`–`(11)`). -/
theorem hasDerivAt_singleVortexRowPotential {Γ c : ℝ} {z : ℂ} (hc : c ≠ 0)
    (hslit : Complex.sin ((Real.pi : ℂ) * z / (c : ℂ)) ∈ Complex.slitPlane) :
    HasDerivAt (singleVortexRowPotential Γ c) (singleVortexRowVelocity Γ c z) z := by
  have harg :
      HasDerivAt (fun w : ℂ ↦ (Real.pi : ℂ) * w / (c : ℂ)) ((Real.pi : ℂ) / (c : ℂ)) z := by
    simpa using ((hasDerivAt_id z).const_mul (Real.pi : ℂ)).div_const (c : ℂ)
  have hsin :
      HasDerivAt (fun w : ℂ ↦ Complex.sin ((Real.pi : ℂ) * w / (c : ℂ)))
        (Complex.cos ((Real.pi : ℂ) * z / (c : ℂ)) * ((Real.pi : ℂ) / (c : ℂ))) z :=
    (Complex.hasDerivAt_sin _).comp z harg
  have hlog :
      HasDerivAt (fun w : ℂ ↦ Complex.log (Complex.sin ((Real.pi : ℂ) * w / (c : ℂ))))
        ((Complex.cos ((Real.pi : ℂ) * z / (c : ℂ)) * ((Real.pi : ℂ) / (c : ℂ))) /
          Complex.sin ((Real.pi : ℂ) * z / (c : ℂ))) z :=
    hsin.clog hslit
  have hscaled := hlog.const_mul (-((Complex.I * (Γ : ℂ)) / (2 * (Real.pi : ℂ))))
  have hc_ne : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc
  have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have hval :
      -((Complex.I * (Γ : ℂ)) / (2 * (Real.pi : ℂ))) *
          ((Complex.cos ((Real.pi : ℂ) * z / (c : ℂ)) * ((Real.pi : ℂ) / (c : ℂ))) /
            Complex.sin ((Real.pi : ℂ) * z / (c : ℂ))) =
        singleVortexRowVelocity Γ c z := by
    rw [singleVortexRowVelocity_apply, Complex.cot]
    field_simp [hpi_ne, hc_ne]
  rw [hval] at hscaled
  simpa only [singleVortexRowPotential_def] using hscaled

private lemma cot_add_mul_I_eq_coth_ratio (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I) =
      ((Real.cos a : ℂ) * (Real.coth b : ℂ) - (Real.sin a : ℂ) * Complex.I) /
        ((Real.sin a : ℂ) * (Real.coth b : ℂ) + (Real.cos a : ℂ) * Complex.I) := by
  have hsinh : Complex.sinh (b : ℂ) ≠ 0 := by
    rw [← Complex.ofReal_sinh]
    exact Complex.ofReal_ne_zero.mpr (Real.sinh_ne_zero.mpr hb)
  have hcosh :
      Complex.cosh (b : ℂ) =
        (Complex.cosh (b : ℂ) / Complex.sinh (b : ℂ)) * Complex.sinh (b : ℂ) :=
    (div_mul_cancel₀ _ hsinh).symm
  rw [Complex.cot, Complex.cos_add_mul_I, Complex.sin_add_mul_I, Real.coth_def]
  push_cast
  calc
    (Complex.cos (a : ℂ) * Complex.cosh (b : ℂ) -
          Complex.sin (a : ℂ) * Complex.sinh (b : ℂ) * Complex.I) /
        (Complex.sin (a : ℂ) * Complex.cosh (b : ℂ) +
          Complex.cos (a : ℂ) * Complex.sinh (b : ℂ) * Complex.I)
      = ((Complex.cos (a : ℂ) * (Complex.cosh (b : ℂ) / Complex.sinh (b : ℂ)) -
            Complex.sin (a : ℂ) * Complex.I) * Complex.sinh (b : ℂ)) /
          ((Complex.sin (a : ℂ) * (Complex.cosh (b : ℂ) / Complex.sinh (b : ℂ)) +
            Complex.cos (a : ℂ) * Complex.I) * Complex.sinh (b : ℂ)) := by
        rw [hcosh]; field_simp [hsinh]
    _ = (Complex.cos (a : ℂ) * (Complex.cosh (b : ℂ) / Complex.sinh (b : ℂ)) -
            Complex.sin (a : ℂ) * Complex.I) /
          (Complex.sin (a : ℂ) * (Complex.cosh (b : ℂ) / Complex.sinh (b : ℂ)) +
            Complex.cos (a : ℂ) * Complex.I) :=
        mul_div_mul_right _ _ hsinh

private lemma sin_add_cos_mul_I_ne_zero (a : ℝ) :
    (Real.sin a : ℂ) + (Real.cos a : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one, sub_self, add_zero,
    zero_re, add_im, ofReal_im, mul_im, zero_add, zero_im] at hre him
  have hunit := Real.sin_sq_add_cos_sq a
  rw [hre, him] at hunit
  norm_num at hunit

private lemma neg_sin_add_cos_mul_I_ne_zero (a : ℝ) :
    -(Real.sin a : ℂ) + (Real.cos a : ℂ) * Complex.I ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [add_re, neg_re, ofReal_re, mul_re, I_re, mul_zero, I_im, mul_one, sub_self, add_zero,
    zero_re, add_im, neg_im, ofReal_im, neg_zero, mul_im, zero_add, zero_im] at hre him
  have hunit := Real.sin_sq_add_cos_sq a
  have hsin : Real.sin a = 0 := by linarith
  rw [hsin, him] at hunit
  norm_num at hunit

/-- Upper vertical far-field limit `cot(a + i b) → -i` as `b → +∞`
(, Eq. `(11)`). -/
theorem tendsto_cot_add_mul_I_atTop (a : ℝ) :
    Tendsto (fun b : ℝ ↦ Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I))
      atTop (nhds (-Complex.I)) := by
  have hev :
      (fun b : ℝ ↦ Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I)) =ᶠ[atTop]
        fun b : ℝ ↦
          ((Real.cos a : ℂ) * (Real.coth b : ℂ) - (Real.sin a : ℂ) * Complex.I) /
            ((Real.sin a : ℂ) * (Real.coth b : ℂ) + (Real.cos a : ℂ) * Complex.I) := by
    filter_upwards [eventually_ne_atTop (0 : ℝ)] with b hb
    exact cot_add_mul_I_eq_coth_ratio a hb
  rw [tendsto_congr' hev]
  have hcoth : Tendsto (fun b : ℝ ↦ (Real.coth b : ℂ)) atTop (nhds 1) :=
    (Complex.continuous_ofReal.tendsto 1).comp Real.tendsto_coth_atTop
  have hnum :
      Tendsto (fun b : ℝ ↦ (Real.cos a : ℂ) * (Real.coth b : ℂ) - (Real.sin a : ℂ) * Complex.I)
        atTop (nhds ((Real.cos a : ℂ) * 1 - (Real.sin a : ℂ) * Complex.I)) :=
    (hcoth.const_mul (Real.cos a : ℂ)).sub tendsto_const_nhds
  have hden :
      Tendsto (fun b : ℝ ↦ (Real.sin a : ℂ) * (Real.coth b : ℂ) + (Real.cos a : ℂ) * Complex.I)
        atTop (nhds ((Real.sin a : ℂ) * 1 + (Real.cos a : ℂ) * Complex.I)) :=
    (hcoth.const_mul (Real.sin a : ℂ)).add tendsto_const_nhds
  have hden_ne : (Real.sin a : ℂ) * 1 + (Real.cos a : ℂ) * Complex.I ≠ 0 := by
    simpa using sin_add_cos_mul_I_ne_zero a
  have hdiv := hnum.div hden hden_ne
  have hval :
      ((Real.cos a : ℂ) * 1 - (Real.sin a : ℂ) * Complex.I) /
        ((Real.sin a : ℂ) * 1 + (Real.cos a : ℂ) * Complex.I) = -Complex.I := by
    rw [div_eq_iff hden_ne]
    calc
      (Real.cos a : ℂ) * 1 - (Real.sin a : ℂ) * Complex.I =
          -Complex.I * ((Real.sin a : ℂ) * 1 + (Real.cos a : ℂ) * Complex.I) +
            (Complex.I ^ 2 + 1) * (Real.cos a : ℂ) := by ring
      _ = -Complex.I * ((Real.sin a : ℂ) * 1 + (Real.cos a : ℂ) * Complex.I) := by
          rw [Complex.I_sq]; ring
  rwa [hval] at hdiv

/-- Lower vertical far-field limit `cot(a + i b) → i` as `b → -∞`
(, Eq. `(11)`). -/
theorem tendsto_cot_add_mul_I_atBot (a : ℝ) :
    Tendsto (fun b : ℝ ↦ Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I)) atBot (nhds Complex.I) := by
  have hev :
      (fun b : ℝ ↦ Complex.cot ((a : ℂ) + (b : ℂ) * Complex.I)) =ᶠ[atBot]
        fun b : ℝ ↦
          ((Real.cos a : ℂ) * (Real.coth b : ℂ) - (Real.sin a : ℂ) * Complex.I) /
            ((Real.sin a : ℂ) * (Real.coth b : ℂ) + (Real.cos a : ℂ) * Complex.I) := by
    filter_upwards [eventually_ne_atBot (0 : ℝ)] with b hb
    exact cot_add_mul_I_eq_coth_ratio a hb
  rw [tendsto_congr' hev]
  have hcoth : Tendsto (fun b : ℝ ↦ (Real.coth b : ℂ)) atBot (nhds (-1)) := by
    simpa only [Function.comp_def, Complex.ofReal_neg, Complex.ofReal_one] using
      (Complex.continuous_ofReal.tendsto (-1)).comp Real.tendsto_coth_atBot
  have hnum :
      Tendsto (fun b : ℝ ↦ (Real.cos a : ℂ) * (Real.coth b : ℂ) - (Real.sin a : ℂ) * Complex.I)
        atBot (nhds ((Real.cos a : ℂ) * (-1) - (Real.sin a : ℂ) * Complex.I)) :=
    (hcoth.const_mul (Real.cos a : ℂ)).sub tendsto_const_nhds
  have hden :
      Tendsto (fun b : ℝ ↦ (Real.sin a : ℂ) * (Real.coth b : ℂ) + (Real.cos a : ℂ) * Complex.I)
        atBot (nhds ((Real.sin a : ℂ) * (-1) + (Real.cos a : ℂ) * Complex.I)) :=
    (hcoth.const_mul (Real.sin a : ℂ)).add tendsto_const_nhds
  have hden_ne : (Real.sin a : ℂ) * (-1) + (Real.cos a : ℂ) * Complex.I ≠ 0 := by
    simpa using neg_sin_add_cos_mul_I_ne_zero a
  have hdiv := hnum.div hden hden_ne
  have hval :
      ((Real.cos a : ℂ) * (-1) - (Real.sin a : ℂ) * Complex.I) /
        ((Real.sin a : ℂ) * (-1) + (Real.cos a : ℂ) * Complex.I) = Complex.I := by
    rw [div_eq_iff hden_ne]
    calc
      (Real.cos a : ℂ) * (-1) - (Real.sin a : ℂ) * Complex.I =
          Complex.I * ((Real.sin a : ℂ) * (-1) + (Real.cos a : ℂ) * Complex.I) -
            (Complex.I ^ 2 + 1) * (Real.cos a : ℂ) := by ring
      _ = Complex.I * ((Real.sin a : ℂ) * (-1) + (Real.cos a : ℂ) * Complex.I) := by
          rw [Complex.I_sq]; ring
  rwa [hval] at hdiv

private lemma pi_mul_add_I_div_eq (c x y : ℝ) :
    (Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) / (c : ℂ) =
      ((Real.pi * x / c : ℝ) : ℂ) + ((Real.pi * y / c : ℝ) : ℂ) * Complex.I := by
  push_cast
  ring

/-- Upper far-field velocity limit `u - i v → -Γ / (2 c)` as `y → +∞` for a single periodic vortex
row (, Eq. `(11)`). -/
theorem tendsto_singleVortexRowVelocity_atTop {Γ c : ℝ} (hc : 0 < c) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ singleVortexRowVelocity Γ c ((x : ℂ) + Complex.I * (y : ℂ)))
      atTop (nhds (-(Γ : ℂ) / (2 * (c : ℂ)))) := by
  have hscale : Tendsto (fun y : ℝ ↦ Real.pi * y / c) atTop atTop :=
    (tendsto_id.const_mul_atTop Real.pi_pos).atTop_div_const hc
  have hcot :
      Tendsto
        (fun y : ℝ ↦ Complex.cot ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) / (c : ℂ)))
        atTop (nhds (-Complex.I)) := by
    have hcomp := (tendsto_cot_add_mul_I_atTop (Real.pi * x / c)).comp hscale
    simpa only [Function.comp_def, pi_mul_add_I_div_eq] using hcomp
  have hmul := hcot.const_mul (-((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))))
  have hval :
      -((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))) * (-Complex.I) = -(Γ : ℂ) / (2 * (c : ℂ)) := by
    calc
      -((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))) * (-Complex.I) =
          (Complex.I ^ 2 * (Γ : ℂ)) / (2 * (c : ℂ)) := by ring
      _ = -(Γ : ℂ) / (2 * (c : ℂ)) := by rw [Complex.I_sq]; ring
  rw [hval] at hmul
  simpa only [singleVortexRowVelocity_apply] using hmul

/-- Lower far-field velocity limit `u - i v → Γ / (2 c)` as `y → -∞` for a single periodic vortex
row (, Eq. `(11)`). -/
theorem tendsto_singleVortexRowVelocity_atBot {Γ c : ℝ} (hc : 0 < c) (x : ℝ) :
    Tendsto (fun y : ℝ ↦ singleVortexRowVelocity Γ c ((x : ℂ) + Complex.I * (y : ℂ)))
      atBot (nhds ((Γ : ℂ) / (2 * (c : ℂ)))) := by
  have hscale : Tendsto (fun y : ℝ ↦ Real.pi * y / c) atBot atBot :=
    (tendsto_id.const_mul_atBot Real.pi_pos).atBot_div_const hc
  have hcot :
      Tendsto
        (fun y : ℝ ↦ Complex.cot ((Real.pi : ℂ) * ((x : ℂ) + Complex.I * (y : ℂ)) / (c : ℂ)))
        atBot (nhds Complex.I) := by
    have hcomp := (tendsto_cot_add_mul_I_atBot (Real.pi * x / c)).comp hscale
    simpa only [Function.comp_def, pi_mul_add_I_div_eq] using hcomp
  have hmul := hcot.const_mul (-((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))))
  have hval :
      -((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))) * Complex.I = (Γ : ℂ) / (2 * (c : ℂ)) := by
    calc
      -((Complex.I * (Γ : ℂ)) / (2 * (c : ℂ))) * Complex.I =
          -(Complex.I ^ 2 * (Γ : ℂ)) / (2 * (c : ℂ)) := by ring
      _ = (Γ : ℂ) / (2 * (c : ℂ)) := by rw [Complex.I_sq]; ring
  rw [hval] at hmul
  simpa only [singleVortexRowVelocity_apply] using hmul

private lemma tendsto_singleVortexRowVelocity_shift_atTop {Γ c : ℝ} (hc : 0 < c) (x Δx Δy : ℝ) :
    Tendsto
      (fun y : ℝ ↦
        singleVortexRowVelocity Γ c
          (((x : ℂ) + Complex.I * (y : ℂ)) + (Δx : ℂ) + Complex.I * (Δy : ℂ)))
      atTop (nhds (-(Γ : ℂ) / (2 * (c : ℂ)))) := by
  have hshift : Tendsto (fun y : ℝ ↦ y + Δy) atTop atTop :=
    tendsto_atTop_add_const_right atTop Δy tendsto_id
  have hrew :
      (fun y : ℝ ↦
        singleVortexRowVelocity Γ c
          (((x : ℂ) + Complex.I * (y : ℂ)) + (Δx : ℂ) + Complex.I * (Δy : ℂ))) =
      fun y : ℝ ↦
        singleVortexRowVelocity Γ c (((x + Δx : ℝ) : ℂ) + Complex.I * ((y + Δy : ℝ) : ℂ)) := by
    ext y; congr 1; push_cast; ring
  rw [hrew]
  exact (tendsto_singleVortexRowVelocity_atTop hc (x + Δx)).comp hshift

private lemma tendsto_singleVortexRowVelocity_shift_atBot {Γ c : ℝ} (hc : 0 < c) (x Δx Δy : ℝ) :
    Tendsto
      (fun y : ℝ ↦
        singleVortexRowVelocity Γ c
          (((x : ℂ) + Complex.I * (y : ℂ)) + (Δx : ℂ) + Complex.I * (Δy : ℂ)))
      atBot (nhds ((Γ : ℂ) / (2 * (c : ℂ)))) := by
  have hshift : Tendsto (fun y : ℝ ↦ y + Δy) atBot atBot :=
    tendsto_atBot_add_const_right atBot Δy tendsto_id
  have hrew :
      (fun y : ℝ ↦
        singleVortexRowVelocity Γ c
          (((x : ℂ) + Complex.I * (y : ℂ)) + (Δx : ℂ) + Complex.I * (Δy : ℂ))) =
      fun y : ℝ ↦
        singleVortexRowVelocity Γ c (((x + Δx : ℝ) : ℂ) + Complex.I * ((y + Δy : ℝ) : ℂ)) := by
    ext y; congr 1; push_cast; ring
  rw [hrew]
  exact (tendsto_singleVortexRowVelocity_atBot hc (x + Δx)).comp hshift

/-- Upper far-field velocity limit `-(Γ_u + Γ_l) / (4 π)` as `y → +∞` for the classical staggered
von Kármán vortex street (, Eq. `(13)`). -/
theorem tendsto_classicalStaggeredVelocity_atTop (Γ_u Γ_l lam x : ℝ) :
    Tendsto (fun y : ℝ ↦ classicalStaggeredVelocity Γ_u Γ_l lam ((x : ℂ) + Complex.I * (y : ℂ)))
      atTop (nhds (-(((Γ_u + Γ_l : ℝ) : ℂ) / (4 * (Real.pi : ℂ))))) := by
  have hc : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 := tendsto_singleVortexRowVelocity_shift_atTop (Γ := Γ_u) hc x 0 1
  have h2 := tendsto_singleVortexRowVelocity_shift_atTop (Γ := Γ_l) hc x (-Real.pi) (1 + lam)
  have hsum := h1.add h2
  have hval :
      -(Γ_u : ℂ) / (2 * ((2 * Real.pi : ℝ) : ℂ)) + -(Γ_l : ℂ) / (2 * ((2 * Real.pi : ℝ) : ℂ)) =
        -(((Γ_u + Γ_l : ℝ) : ℂ) / (4 * (Real.pi : ℂ))) := by
    push_cast; ring
  rw [hval] at hsum
  convert hsum using 2 with y
  simp only [classicalStaggeredVelocity_apply, ofReal_zero, add_zero, ofReal_one, mul_one,
    ofReal_neg, ofReal_add, sub_eq_add_neg]

/-- Lower far-field velocity limit `(Γ_u + Γ_l) / (4 π)` as `y → -∞` for the classical staggered
von Kármán vortex street (, Eq. `(13)`). -/
theorem tendsto_classicalStaggeredVelocity_atBot (Γ_u Γ_l lam x : ℝ) :
    Tendsto (fun y : ℝ ↦ classicalStaggeredVelocity Γ_u Γ_l lam ((x : ℂ) + Complex.I * (y : ℂ)))
      atBot (nhds (((Γ_u + Γ_l : ℝ) : ℂ) / (4 * (Real.pi : ℂ)))) := by
  have hc : (0 : ℝ) < 2 * Real.pi := by positivity
  have h1 := tendsto_singleVortexRowVelocity_shift_atBot (Γ := Γ_u) hc x 0 1
  have h2 := tendsto_singleVortexRowVelocity_shift_atBot (Γ := Γ_l) hc x (-Real.pi) (1 + lam)
  have hsum := h1.add h2
  have hval :
      (Γ_u : ℂ) / (2 * ((2 * Real.pi : ℝ) : ℂ)) + (Γ_l : ℂ) / (2 * ((2 * Real.pi : ℝ) : ℂ)) =
        (((Γ_u + Γ_l : ℝ) : ℂ) / (4 * (Real.pi : ℂ))) := by
    push_cast; ring
  rw [hval] at hsum
  convert hsum using 2 with y
  simp only [classicalStaggeredVelocity_apply, ofReal_zero, add_zero, ofReal_one, mul_one,
    ofReal_neg, ofReal_add, sub_eq_add_neg]

/-- Both far-field limits of the classical staggered vortex street vanish if and only if the
circulations are equal and opposite: `Γ_u + Γ_l = 0` (, Eq. `(13)`). -/
theorem classicalStaggered_farField_vanish_iff (Γ_u Γ_l : ℝ) :
    (-(((Γ_u + Γ_l : ℝ) : ℂ) / (4 * (Real.pi : ℂ))) = 0 ∧
      (((Γ_u + Γ_l : ℝ) : ℂ) / (4 * (Real.pi : ℂ))) = 0) ↔ Γ_u + Γ_l = 0 := by
  have hden : (4 * (Real.pi : ℂ)) ≠ 0 := by
    have : (4 * Real.pi : ℝ) ≠ 0 := by positivity
    exact_mod_cast this
  rw [neg_eq_zero, and_self, div_eq_zero_iff, or_iff_left hden, Complex.ofReal_eq_zero]

private lemma cot_neg_pi_div_two_add (w : ℂ) :
    Complex.cot (-(Real.pi : ℂ) / 2 + w) = -Complex.tan w := by
  rw [Complex.cot, Complex.tan, Complex.cos_add, Complex.sin_add]
  have hcos : Complex.cos (-(Real.pi : ℂ) / 2) = 0 := by
    rw [neg_div, Complex.cos_neg, Complex.cos_pi_div_two]
  have hsin : Complex.sin (-(Real.pi : ℂ) / 2) = -1 := by
    rw [neg_div, Complex.sin_neg, Complex.sin_pi_div_two]
  rw [hcos, hsin]
  ring

private lemma cot_pi_div_two_sub (w : ℂ) :
    Complex.cot ((Real.pi : ℂ) / 2 - w) = Complex.tan w := by
  rw [Complex.cot, Complex.tan, Complex.cos_pi_div_two_sub, Complex.sin_pi_div_two_sub]

/-- When `Γ_u = Γ` and `Γ_l = -Γ`, the velocity induced at the upper vortex `z = -i` by the
lower vortex row equals the classical staggered translation speed `(Γ / (4 π)) tanh(λ / 2)`
(, Eq. `(14)`). -/
theorem classicalStaggered_upperVortex_inducedSpeed (Γ lam : ℝ) :
    singleVortexRowVelocity (-Γ) (2 * Real.pi)
      (-Complex.I - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) =
      (staggeredIrrotationalSpeed Γ lam : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg :
      (Real.pi : ℂ) * (-Complex.I - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) /
          ((2 * Real.pi : ℝ) : ℂ) =
        -(Real.pi : ℂ) / 2 + ((lam / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
    ring
  rw [singleVortexRowVelocity_apply, harg, cot_neg_pi_div_two_add, Complex.tan_mul_I,
    staggeredIrrotationalSpeed_apply]
  push_cast
  calc
    -((Complex.I * -(Γ : ℂ)) / (2 * (2 * (Real.pi : ℂ)))) *
          -(Complex.tanh ((lam : ℂ) / 2) * Complex.I) =
        -(Complex.I ^ 2) *
          ((Γ : ℂ) / (4 * (Real.pi : ℂ)) * Complex.tanh ((lam : ℂ) / 2)) := by ring
    _ = (Γ : ℂ) / (4 * (Real.pi : ℂ)) * Complex.tanh ((lam : ℂ) / 2) := by
        rw [Complex.I_sq]; ring

/-- When `Γ_u = Γ` and `Γ_l = -Γ`, the velocity induced at the lower vortex `z = π - i (1 + λ)`
by the upper vortex row equals the classical staggered translation speed `(Γ / (4 π)) tanh(λ / 2)`
(, Eq. `(14)`). -/
theorem classicalStaggered_lowerVortex_inducedSpeed (Γ lam : ℝ) :
    singleVortexRowVelocity Γ (2 * Real.pi)
      ((Real.pi : ℂ) - Complex.I * (1 + (lam : ℂ)) + Complex.I) =
      (staggeredIrrotationalSpeed Γ lam : ℂ) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  have harg :
      (Real.pi : ℂ) * ((Real.pi : ℂ) - Complex.I * (1 + (lam : ℂ)) + Complex.I) /
          ((2 * Real.pi : ℝ) : ℂ) =
        (Real.pi : ℂ) / 2 - ((lam / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast
    field_simp [hpi]
    ring
  rw [singleVortexRowVelocity_apply, harg, cot_pi_div_two_sub, Complex.tan_mul_I,
    staggeredIrrotationalSpeed_apply]
  push_cast
  calc
    -((Complex.I * (Γ : ℂ)) / (2 * (2 * (Real.pi : ℂ)))) *
          (Complex.tanh ((lam : ℂ) / 2) * Complex.I) =
        -(Complex.I ^ 2) *
          ((Γ : ℂ) / (4 * (Real.pi : ℂ)) * Complex.tanh ((lam : ℂ) / 2)) := by ring
    _ = (Γ : ℂ) / (4 * (Real.pi : ℂ)) * Complex.tanh ((lam : ℂ) / 2) := by
        rw [Complex.I_sq]; ring

/-- Complex velocity field of a staggered von Kármán vortex street embedded in an unbounded simple
shear flow `(-y, 0)` (, Eq. `(15)`). -/
theorem shearStaggeredVelocity_eq (Γ lam : ℝ) (z : ℂ) :
    -(z.im : ℂ) + classicalStaggeredVelocity Γ (-Γ) lam z =
      -(z.im : ℂ) -
        ((Complex.I * (Γ : ℂ)) / (4 * (Real.pi : ℂ))) * Complex.cot ((z + Complex.I) / 2) +
        ((Complex.I * (Γ : ℂ)) / (4 * (Real.pi : ℂ))) *
          Complex.cot ((z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) / 2) := by
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [classicalStaggeredVelocity_apply, singleVortexRowVelocity_apply,
    singleVortexRowVelocity_apply]
  have h1 : (Real.pi : ℂ) * (z + Complex.I) / ((2 * Real.pi : ℝ) : ℂ) = (z + Complex.I) / 2 := by
    push_cast; field_simp [hpi]
  have h2 :
      (Real.pi : ℂ) * (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) /
          ((2 * Real.pi : ℝ) : ℂ) =
        (z - (Real.pi : ℂ) + Complex.I * (1 + (lam : ℂ))) / 2 := by
    push_cast; field_simp [hpi]
  rw [h1, h2]
  push_cast
  ring

/-- Consistency of the upper and lower equilibrium speed conditions `(16)` and `(17)` for a
staggered von Kármán vortex street in unbounded simple shear forces `λ = 0` (the degenerate
single alternating row) (, , Eqs. `(16)`–`(17)`). -/
theorem shearStaggeredUpperSpeed_eq_lowerSpeed_iff (Γ lam : ℝ) :
    shearStaggeredUpperSpeed Γ lam = shearStaggeredLowerSpeed Γ lam ↔ lam = 0 := by
  simp only [shearStaggeredUpperSpeed_apply, shearStaggeredLowerSpeed_apply]
  constructor <;> intro h <;> linarith

/-- Consistency of the upper and lower equilibrium speed conditions `(18)` and `(19)` for an
inline (symmetric) von Kármán vortex street in unbounded simple shear forces `λ = 0`
(, , Eqs. `(18)`–`(19)`). -/
theorem shearInlineUpperSpeed_eq_lowerSpeed_iff (Γ lam : ℝ) :
    shearInlineUpperSpeed Γ lam = shearInlineLowerSpeed Γ lam ↔ lam = 0 := by
  simp only [shearInlineUpperSpeed_apply, shearInlineLowerSpeed_apply]
  constructor <;> intro h <;> linarith

/-- Non-existence of non-degenerate (`λ ≠ 0`) inline von Kármán vortex streets in unbounded
simple shear (, , Eqs. `(18)`–`(19)`). -/
theorem no_nondegenerate_shearInlineStreet {Γ lam : ℝ} (hlam : lam ≠ 0) :
    shearInlineUpperSpeed Γ lam ≠ shearInlineLowerSpeed Γ lam :=
  mt (shearInlineUpperSpeed_eq_lowerSpeed_iff Γ lam).mp hlam

end Papers.arxiv_2303_18030
end
