module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Heinrich Freistühler,
   "On Phase Boundaries in Relativistic Korteweg Fluids", arXiv:2308.12135 (v1),
   https://arxiv.org/abs/2308.12135. Original paper copyright (c) 2023 Heinrich Freistühler,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by
   the original author is implied. See README.md.
-/

public import Papers.arxiv_2308_12135.KortewegPDE
public import Papers.arxiv_2308_12135.KortewegPotential

/-!
# One-Dimensional Traveling-Wave Reduction and First-Order Profile ODE

Formalization of the one-dimensional stationary traveling-wave reduction of the barotropic
relativistic Euler–Korteweg system, the first-order profile ODE system, and conservation of the
first integral $J_{mc}$ (`\label{profilebarf}`, Lemma 4.3,
`lines 559–590`) from Section 4.2 of Heinrich Freistühler, *On Phase Boundaries in Relativistic
Korteweg Fluids* (`arXiv:2308.12135v1`, `main.tex`). All results are
proved under standard Lean axioms.

## Main declarations

* **1D traveling-wave kinematics & extended Lichnerowicz operator**:
  * `Papers.arxiv_2308_12135.travelingWaveVel` ($x \mapsto (U^0(x^1), U^1(x^1), 0, 0)$), with
    coordinate `@[simp]` lemmas, `isFutureTimelike_travelingWaveVel_iff`, and
    `contDiff_travelingWaveVel`.
  * `Papers.arxiv_2308_12135.extendedLichnerowicz1D` and bridge
    `extendedLichnerowicz_comp_one_eq_extendedLichnerowicz1D`.
* **Part (i) — Traveling-wave PDE reduction**:
  * `Papers.arxiv_2308_12135.travelingWave_eom_iff`: unconditional equivalence between the 4D
    $(\bar f, \nu)$ system on $(x \mapsto \nu(x^1), \mathrm{travelingWaveVel}\,U^0\,U^1)$ and
    $U^1 = m/\nu$ together with $\bar f_{\mathrm{1D}}\sqrt{1 + (m/\nu)^2} = c$.
  * `Papers.arxiv_2308_12135.travelingWave_korteweg_sufficiency`: unconditional sufficiency for
    $\bar T^{\alpha\beta}_{,\beta} = 0$ and $(\nu U^\beta)_{,\beta} = 0$.
  * `Papers.arxiv_2308_12135.travelingWave_korteweg_iff_of_dense_ne_zero` and counterexample
    `Papers.arxiv_2308_12135.not_travelingWave_korteweg_forward_of_barf_zero`.
* **Part (ii) — First-order profile ODE & first integral**:
  * `Papers.arxiv_2308_12135.profileODE_iff_firstOrderSystem`: equivalence of
    `\eqref{profilebarf}` with `\eqref{fods}`.
  * `Papers.arxiv_2308_12135.hasDerivAt_kortewegFirstIntegral_eq_zero` and
    `Papers.arxiv_2308_12135.kortewegFirstIntegral_const_of_firstOrderSystem`: conservation of
    $J_{mc}(\nu(s), \omega(s))$ along solutions of `\eqref{fods}`.
  * `Papers.arxiv_2308_12135.not_exists_heteroclinic_of_kappa_nonpos`: non-existence of
    heteroclinic orbits across a potential barrier when $\kappa \le 0$.

## Source correspondence

* Lemma 4.3(i) (`\label{profilebarf}`, `lines 559–575`): `travelingWave_eom_iff`,
  `travelingWave_korteweg_sufficiency`, `travelingWave_korteweg_iff_of_dense_ne_zero`,
  `not_travelingWave_korteweg_forward_of_barf_zero`.
* Lemma 4.3(ii) (`\label{fods}`, `lines 576–595`):
  `profileODE_iff_firstOrderSystem`, `hasDerivAt_kortewegFirstIntegral_eq_zero`,
  `kortewegFirstIntegral_const_of_firstOrderSystem`, `not_exists_heteroclinic_of_kappa_nonpos`.

## Formalization Notes

Because Lemma 4.3(i) reduces $\bar T^{\alpha\beta}_{,\beta} = 0$ via the Section 3 $(\bar f, \nu)$
equivalence (Erratum 2), its forward direction inherits the requirement that $\bar f$ not vanish on
a nonempty open interval (`travelingWave_korteweg_iff_of_dense_ne_zero`), as witnessed in 1D by
$\nu(s) = \exp(\sqrt{2}\,s)$, $U^0 = \sqrt{2}$, $U^1 = 1$ on $r(\nu) = \nu^2$, $\kappa \equiv 1$
(`not_travelingWave_korteweg_forward_of_barf_zero`). Both the $(\bar f, \nu)$-system equivalence
(`travelingWave_eom_iff`) and the sufficiency direction (`travelingWave_korteweg_sufficiency`) hold
unconditionally.
-/

@[expose] public section

noncomputable section

open Filter PseudoEuclidean Set Topology
open scoped BigOperators

namespace Papers.arxiv_2308_12135

section TravelingWaveKinematics

/-- One-dimensional stationary 4-velocity field $x \mapsto (U^0(x^1), U^1(x^1), 0, 0)$ aligned with
the $x^1$-axis. -/
def travelingWaveVel (U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U0 (x 1), U1 (x 1), 0, 0]

/-- Definitional unfolding lemma for `travelingWaveVel`. -/
theorem travelingWaveVel_def (U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    travelingWaveVel U0 U1 x = ![U0 (x 1), U1 (x 1), 0, 0] := rfl

@[simp, grind =]
theorem travelingWaveVel_zero (U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    travelingWaveVel U0 U1 x 0 = U0 (x 1) := rfl

@[simp, grind =]
theorem travelingWaveVel_one (U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    travelingWaveVel U0 U1 x 1 = U1 (x 1) := rfl

@[simp, grind =]
theorem travelingWaveVel_two (U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    travelingWaveVel U0 U1 x 2 = 0 := rfl

@[simp, grind =]
theorem travelingWaveVel_three (U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    travelingWaveVel U0 U1 x 3 = 0 := rfl

/-- Characterization of future-directed unit timelikeness for `travelingWaveVel U0 U1 x`:
$U^0(x^1) = \sqrt{1 + U^1(x^1)^2}$. -/
theorem isFutureTimelike_travelingWaveVel_iff (U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    IsFutureTimelike (travelingWaveVel U0 U1 x) ↔ U0 (x 1) = Real.sqrt (1 + U1 (x 1) ^ 2) := by
  simpa using isFutureTimelike_iff_u0_eq (travelingWaveVel_two U0 U1 x)
    (travelingWaveVel_three U0 U1 x)

/-- Smoothness of `travelingWaveVel U0 U1` from smoothness of its profile components `U0` and `U1`.
-/
theorem contDiff_travelingWaveVel {n : WithTop ℕ∞} {U0 U1 : ℝ → ℝ}
    (h0 : ContDiff ℝ n U0) (h1 : ContDiff ℝ n U1) :
    ContDiff ℝ n (travelingWaveVel U0 U1) := by
  refine contDiff_pi.mpr fun i ↦ ?_
  fin_cases i
  · simpa [travelingWaveVel_zero] using contDiff_comp_one h0
  · simpa [travelingWaveVel_one] using contDiff_comp_one h1
  · simpa [travelingWaveVel_two] using (contDiff_const : ContDiff ℝ n (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)))
  · simpa [travelingWaveVel_three] using
      (contDiff_const : ContDiff ℝ n (fun _ : Fin 4 → ℝ ↦ (0 : ℝ)))

/-- Smoothness of the Lorentz factor profile $s \mapsto \sqrt{1 + U_1(s)^2}$ from smoothness of
$U_1$. -/
theorem contDiff_sqrt_one_add_sq {n : WithTop ℕ∞} {U1 : ℝ → ℝ} (h1 : ContDiff ℝ n U1) :
    ContDiff ℝ n (fun s ↦ Real.sqrt (1 + U1 s ^ 2)) :=
  contDiff_iff_contDiffAt.mpr fun s ↦
    (contDiffAt_const.add (h1.contDiffAt.pow 2)).sqrt (by positivity : (1 + U1 s ^ 2 : ℝ) ≠ 0)

/-- One-dimensional extended Lichnerowicz operator
$\bar f_{\mathrm{1D}}(s) = r'(\nu(s)) - \frac{1}{2}\kappa'(\nu(s))\dot\nu(s)^2 -
\kappa(\nu(s))\ddot\nu(s)$. -/
def extendedLichnerowicz1D (r κ ν : ℝ → ℝ) (s : ℝ) : ℝ :=
  deriv r (ν s) - (1 / 2) * deriv κ (ν s) * (deriv ν s) ^ 2 - κ (ν s) * deriv (deriv ν) s

/-- Definitional unfolding lemma for `extendedLichnerowicz1D`. -/
theorem extendedLichnerowicz1D_def (r κ ν : ℝ → ℝ) (s : ℝ) :
    extendedLichnerowicz1D r κ ν s =
      deriv r (ν s) - (1 / 2) * deriv κ (ν s) * (deriv ν s) ^ 2 -
        κ (ν s) * deriv (deriv ν) s := rfl

/-- Evaluation of the 4D `extendedLichnerowicz` operator on a 1D profile $x \mapsto \nu(x^1)$
coincides with `extendedLichnerowicz1D` at $x^1$. -/
theorem extendedLichnerowicz_comp_one_eq_extendedLichnerowicz1D
    (r κ ν : ℝ → ℝ) (x : Fin 4 → ℝ) :
    extendedLichnerowicz r κ (fun y ↦ ν (y 1)) x = extendedLichnerowicz1D r κ ν (x 1) :=
  extendedLichnerowicz_comp_one r κ ν x

private lemma contDiff_one_extendedLichnerowicz1D {r κ ν : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0))
    (hν : ContDiff ℝ 3 ν) (hν_pos : ∀ s : ℝ, 0 < ν s) :
    ContDiff ℝ 1 (extendedLichnerowicz1D r κ ν) := by
  have hr1 : ContDiffOn ℝ 1 (deriv r) (Ioi 0) := hr.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hκ1 : ContDiffOn ℝ 1 (deriv κ) (Ioi 0) := hκ.deriv_of_isOpen isOpen_Ioi (by norm_num)
  have hν_cd1 : ContDiff ℝ 1 ν := hν.of_le (by norm_num)
  have hdr_comp : ContDiff ℝ 1 (fun s ↦ deriv r (ν s)) :=
    contDiff_iff_contDiffAt.mpr fun s ↦
      (hr1.contDiffAt (isOpen_Ioi.mem_nhds (hν_pos s))).comp s hν_cd1.contDiffAt
  have hdκ_comp : ContDiff ℝ 1 (fun s ↦ deriv κ (ν s)) :=
    contDiff_iff_contDiffAt.mpr fun s ↦
      (hκ1.contDiffAt (isOpen_Ioi.mem_nhds (hν_pos s))).comp s hν_cd1.contDiffAt
  have hκ_comp : ContDiff ℝ 1 (fun s ↦ κ (ν s)) :=
    contDiff_iff_contDiffAt.mpr fun s ↦
      ((hκ.of_le (by norm_num)).contDiffAt (isOpen_Ioi.mem_nhds (hν_pos s))).comp s
        hν_cd1.contDiffAt
  have hdν2 : ContDiff ℝ 2 (deriv ν) :=
    contDiffOn_univ.mp (hν.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  have hddν1 : ContDiff ℝ 1 (deriv (deriv ν)) :=
    contDiffOn_univ.mp (hdν2.contDiffOn.deriv_of_isOpen isOpen_univ (by norm_num))
  exact (hdr_comp.sub ((contDiff_const.mul hdκ_comp).mul ((hdν2.of_le (by norm_num)).pow 2))).sub
    (hκ_comp.mul hddν1)

end TravelingWaveKinematics

section TravelingWavePDEReduction

/-- Divergence of the 1D particle current $x \mapsto \nu(x^1) \cdot \mathrm{travelingWaveVel}\,U^0\,
U^1(x)$ reduces to $(\nu U^1)'(x^1)$. -/
theorem vecDiv_travelingWaveVel (ν U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) :
    vecDiv (fun y ↦ ν (y 1) • travelingWaveVel U0 U1 y) x =
      deriv (fun t ↦ ν t * U1 t) (x 1) := by
  have hV : (fun y ↦ ν (y 1) • travelingWaveVel U0 U1 y) =
      fun y ↦ (fun t ↦ ν t • ![U0 t, U1 t, 0, 0]) (y 1) := rfl
  rw [hV, vecDiv_comp_one (fun t ↦ ν t • ![U0 t, U1 t, 0, 0]) x]
  rfl

private lemma eulerEOM_travelingWaveVel_eq (f U0 U1 : ℝ → ℝ) (x : Fin 4 → ℝ) (α : Fin 4) :
    eulerEOM (fun y ↦ f (y 1)) (travelingWaveVel U0 U1) x α =
      U1 (x 1) * deriv (fun t ↦ f t * (![U0 t, U1 t, 0, 0] : Fin 4 → ℝ) α) (x 1) +
        (if α = 1 then deriv f (x 1) else 0) := by
  let gα : ℝ → ℝ := fun t ↦ f t * (![U0 t, U1 t, 0, 0] : Fin 4 → ℝ) α
  have hfun : (fun y : Fin 4 → ℝ ↦ f (y 1) * travelingWaveVel U0 U1 y α) = fun y ↦ gα (y 1) := rfl
  rw [eulerEOM_def, hfun, gradContravariant_comp_one, Fin.sum_univ_four,
    partialDeriv_comp_one_zero gα x, partialDeriv_comp_one_one gα x,
    partialDeriv_comp_one_two gα x, partialDeriv_comp_one_three gα x, travelingWaveVel_one]
  ring

private lemma eulerEOM_one_eq_u0_mul_deriv {f U0 U1 : ℝ → ℝ}
    (hf : Differentiable ℝ f) (hU1 : Differentiable ℝ U1)
    (hU0_eq : ∀ s : ℝ, U0 s = Real.sqrt (1 + U1 s ^ 2)) (s : ℝ) :
    U1 s * deriv (fun t ↦ f t * U1 t) s + deriv f s =
      U0 s * deriv (fun t ↦ f t * U0 t) s := by
  have hpos : 0 < 1 + U1 s ^ 2 := by positivity
  have hsqrt_pos : 0 < Real.sqrt (1 + U1 s ^ 2) := Real.sqrt_pos.mpr hpos
  have hU0_s : U0 s = Real.sqrt (1 + U1 s ^ 2) := hU0_eq s
  have hU0_sq : U0 s ^ 2 = 1 + U1 s ^ 2 := by rw [hU0_s, Real.sq_sqrt hpos.le]
  have hd_inner : HasDerivAt (fun t ↦ 1 + U1 t ^ 2) (2 * U1 s * deriv U1 s) s := by
    have hpow := (hU1 s).hasDerivAt.pow 2
    simpa [mul_assoc, mul_comm, mul_left_comm] using hpow.const_add (1 : ℝ)
  have hd_U0 : HasDerivAt U0 (U1 s * deriv U1 s / U0 s) s := by
    rw [funext hU0_eq]
    refine (hd_inner.sqrt hpos.ne').congr_deriv ?_
    field_simp [hsqrt_pos.ne']
  have hd_fU1 : deriv (fun t ↦ f t * U1 t) s = deriv f s * U1 s + f s * deriv U1 s :=
    ((hf s).hasDerivAt.mul (hU1 s).hasDerivAt).deriv
  have hd_fU0 : deriv (fun t ↦ f t * U0 t) s =
      deriv f s * U0 s + f s * (U1 s * deriv U1 s / U0 s) :=
    ((hf s).hasDerivAt.mul hd_U0).deriv
  have hU0_ne : U0 s ≠ 0 := by rw [hU0_s]; exact hsqrt_pos.ne'
  have hmul : U0 s * (U1 s * deriv U1 s / U0 s) = U1 s * deriv U1 s :=
    mul_div_cancel₀ _ hU0_ne
  rw [hd_fU1, hd_fU0]
  calc U1 s * (deriv f s * U1 s + f s * deriv U1 s) + deriv f s
      = deriv f s * (1 + U1 s ^ 2) + f s * (U1 s * deriv U1 s) := by ring
    _ = deriv f s * U0 s ^ 2 + f s * (U0 s * (U1 s * deriv U1 s / U0 s)) := by rw [hU0_sq, hmul]
    _ = U0 s * (deriv f s * U0 s + f s * (U1 s * deriv U1 s / U0 s)) := by ring

/-- Unconditional 1D traveling-wave equivalence for the $(\bar f, \nu)$ system: on $(x \mapsto
\nu(x^1), \mathrm{travelingWaveVel}\,U^0\,U^1)$ with
$\nu > 0$ and $U^0 = \sqrt{1 + (U^1)^2}$, particle conservation and the $\bar f$ Euler equations of
motion hold everywhere on $\mathbb{R}^4$ iff there exist constants $m, c \in \mathbb{R}$ such that
$U^1 = m/\nu$ and $\bar f_{\mathrm{1D}} \sqrt{1 + (m/\nu)^2} = c$. -/
theorem travelingWave_eom_iff {r κ ν U0 U1 : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0))
    (hν : ContDiff ℝ 3 ν) (hU0 : ContDiff ℝ 1 U0) (hU1 : ContDiff ℝ 1 U1)
    (hν_pos : ∀ s : ℝ, 0 < ν s) (hU0_eq : ∀ s : ℝ, U0 s = Real.sqrt (1 + U1 s ^ 2)) :
    (∀ x : Fin 4 → ℝ, vecDiv (fun y ↦ ν (y 1) • travelingWaveVel U0 U1 y) x = 0 ∧
        ∀ α : Fin 4,
          eulerEOM (extendedLichnerowicz r κ (fun y ↦ ν (y 1))) (travelingWaveVel U0 U1) x α = 0) ↔
      ∃ m c : ℝ, (∀ s : ℝ, U1 s = m / ν s) ∧
        (∀ s : ℝ, extendedLichnerowicz1D r κ ν s * Real.sqrt (1 + (m / ν s) ^ 2) = c) := by
  let f : ℝ → ℝ := extendedLichnerowicz1D r κ ν
  have hf_diff : Differentiable ℝ f :=
    (contDiff_one_extendedLichnerowicz1D hr hκ hν hν_pos).differentiable one_ne_zero
  have hν_diff : Differentiable ℝ ν := (hν.of_le (by norm_num)).differentiable one_ne_zero
  have hU0_diff : Differentiable ℝ U0 := hU0.differentiable one_ne_zero
  have hU1_diff : Differentiable ℝ U1 := hU1.differentiable one_ne_zero
  have hbarf_eq : extendedLichnerowicz r κ (fun y ↦ ν (y 1)) = fun y ↦ f (y 1) :=
    funext fun y ↦ extendedLichnerowicz_comp_one_eq_extendedLichnerowicz1D r κ ν y
  constructor
  · intro h4D
    have hd_mass : deriv (fun t ↦ ν t * U1 t) = 0 := by
      ext s
      have h0 := (h4D (fun _ ↦ s)).1
      rwa [vecDiv_travelingWaveVel] at h0
    have hmass_const : ∀ s : ℝ, ν s * U1 s = ν 0 * U1 0 := fun s ↦
      is_const_of_deriv_eq_zero (hν_diff.mul hU1_diff) (fun t ↦ congr_fun hd_mass t) s 0
    let m : ℝ := ν 0 * U1 0
    have hU1_m : ∀ s : ℝ, U1 s = m / ν s := fun s ↦
      (eq_div_iff (hν_pos s).ne').mpr (by rw [mul_comm]; exact hmass_const s)
    have hd_fU0 : deriv (fun t ↦ f t * U0 t) = 0 := by
      ext s
      simp only [Pi.zero_apply]
      have he1 := (h4D (fun _ ↦ s)).2 1
      rw [hbarf_eq, eulerEOM_travelingWaveVel_eq] at he1
      simp only [Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte] at he1
      rw [eulerEOM_one_eq_u0_mul_deriv hf_diff hU1_diff hU0_eq s] at he1
      have hU0_pos : 0 < U0 s := by rw [hU0_eq s]; exact Real.sqrt_pos.mpr (by positivity)
      exact (mul_eq_zero.mp he1).resolve_left hU0_pos.ne'
    have hfU0_const : ∀ s : ℝ, f s * U0 s = f 0 * U0 0 := fun s ↦
      is_const_of_deriv_eq_zero (hf_diff.mul hU0_diff) (fun t ↦ congr_fun hd_fU0 t) s 0
    refine ⟨m, f 0 * U0 0, hU1_m, fun s ↦ ?_⟩
    rw [← hU1_m s, ← hU0_eq s]
    exact hfU0_const s
  · rintro ⟨m, c, hU1_m, hf_c⟩ x
    have hmass_fun : (fun t ↦ ν t * U1 t) = fun _ ↦ m := by
      ext t; rw [hU1_m t, mul_div_cancel₀ m (hν_pos t).ne']
    have hfU0_fun : (fun t ↦ f t * U0 t) = fun _ ↦ c := by
      ext t; rw [hU0_eq t, hU1_m t]; exact hf_c t
    refine ⟨by rw [vecDiv_travelingWaveVel, hmass_fun, deriv_const], fun α ↦ ?_⟩
    rw [hbarf_eq, eulerEOM_travelingWaveVel_eq]
    fin_cases α
    · simp only [Fin.zero_eta, Matrix.cons_val_zero, (by decide : (0 : Fin 4) ≠ 1), ↓reduceIte,
        add_zero, hfU0_fun, deriv_const, mul_zero]
    · simp only [Fin.mk_one, Matrix.cons_val_one, Matrix.cons_val_zero, ↓reduceIte]
      rw [eulerEOM_one_eq_u0_mul_deriv hf_diff hU1_diff hU0_eq (x 1), hfU0_fun, deriv_const,
        mul_zero]
    · simp [(by decide : (2 : Fin 4) ≠ 1)]
    · simp [(by decide : (3 : Fin 4) ≠ 1)]

/-- Unconditional traveling-wave sufficiency for the barotropic Euler–Korteweg system: if
$U^1 = m/\nu$, $U^0 = \sqrt{1 + (U^1)^2}$, and $\bar f_{\mathrm{1D}}\sqrt{1 + (m/\nu)^2} = c$, then
$(x \mapsto \nu(x^1), \mathrm{travelingWaveVel}\,U^0\,U^1)$ satisfies both
$\bar T^{\alpha\beta}_{,\beta} = 0$ and $(\nu U^\beta)_{,\beta} = 0$ on $\mathbb{R}^4$. -/
theorem travelingWave_korteweg_sufficiency {r κ ν U0 U1 : ℝ → ℝ} {m c : ℝ}
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0))
    (hν : ContDiff ℝ 3 ν) (hν_pos : ∀ s : ℝ, 0 < ν s)
    (hU1 : ∀ s : ℝ, U1 s = m / ν s) (hU0 : ∀ s : ℝ, U0 s = Real.sqrt (1 + U1 s ^ 2))
    (hbarf : ∀ s : ℝ, extendedLichnerowicz1D r κ ν s * Real.sqrt (1 + (m / ν s) ^ 2) = c) :
    (∀ x : Fin 4 → ℝ, ∀ α : Fin 4,
        tensorDiv (kortewegStressTensor r κ (fun y ↦ ν (y 1)) (travelingWaveVel U0 U1)) x α = 0) ∧
      (∀ x : Fin 4 → ℝ, vecDiv (fun y ↦ ν (y 1) • travelingWaveVel U0 U1 y) x = 0) := by
  have hU1_cd : ContDiff ℝ 1 U1 := by
    rw [funext hU1]
    exact contDiff_const.div (hν.of_le (by norm_num)) fun s ↦ (hν_pos s).ne'
  have hU0_cd : ContDiff ℝ 1 U0 := by
    rw [funext hU0]; exact contDiff_sqrt_one_add_sq hU1_cd
  have heom := (travelingWave_eom_iff hr hκ hν hU0_cd hU1_cd hν_pos hU0).mpr
    ⟨m, c, hU1, hbarf⟩
  have hU_cd : ContDiff ℝ 1 (travelingWaveVel U0 U1) := contDiff_travelingWaveVel hU0_cd hU1_cd
  refine ⟨fun x α ↦ ?_, fun x ↦ (heom x).1⟩
  exact korteweg_sufficiency (hν_pos (x 1)) (contDiff_comp_one hν).contDiffAt
    (fun γ ↦ ((contDiff_pi.mp hU_cd γ).differentiable one_ne_zero) x)
    hr hκ (heom x).1 (heom x).2 α

/-- Full 1D traveling-wave equivalence for $\bar T^{\alpha\beta}_{,\beta} = 0$ under dense
non-vanishing of `extendedLichnerowicz1D`. -/
theorem travelingWave_korteweg_iff_of_dense_ne_zero {r κ ν U0 U1 : ℝ → ℝ}
    (hr : ContDiffOn ℝ 2 r (Ioi 0)) (hκ : ContDiffOn ℝ 2 κ (Ioi 0))
    (hν : ContDiff ℝ 3 ν) (hU0 : ContDiff ℝ 1 U0) (hU1 : ContDiff ℝ 1 U1)
    (hν_pos : ∀ s : ℝ, 0 < ν s) (hU0_eq : ∀ s : ℝ, U0 s = Real.sqrt (1 + U1 s ^ 2))
    (hdense : Dense {s : ℝ | extendedLichnerowicz1D r κ ν s ≠ 0}) :
    (∀ x : Fin 4 → ℝ, ∀ α : Fin 4,
        tensorDiv (kortewegStressTensor r κ (fun y ↦ ν (y 1)) (travelingWaveVel U0 U1)) x α = 0) ↔
      ∃ m c : ℝ, (∀ s : ℝ, U1 s = m / ν s) ∧
        (∀ s : ℝ, extendedLichnerowicz1D r κ ν s * Real.sqrt (1 + (m / ν s) ^ 2) = c) := by
  have hdom : ∀ y ∈ (univ : Set (Fin 4 → ℝ)),
      0 < ν (y 1) ∧ IsUnitTimelike (travelingWaveVel U0 U1 y) := fun y _ ↦
    ⟨hν_pos (y 1), ((isFutureTimelike_travelingWaveVel_iff U0 U1 y).mpr (hU0_eq (y 1))).1⟩
  have hdense4D : ∀ x ∈ (univ : Set (Fin 4 → ℝ)),
      x ∈ closure {y ∈ univ | extendedLichnerowicz r κ (fun z ↦ ν (z 1)) y ≠ 0} := fun x _ ↦ by
    rw [Metric.mem_closure_iff]
    intro ε hε
    obtain ⟨t, ht_ne, hdist⟩ := Metric.mem_closure_iff.mp (hdense (x 1)) ε hε
    refine ⟨Function.update x 1 t, ⟨trivial, ?_⟩, ?_⟩
    · rw [extendedLichnerowicz_comp_one_eq_extendedLichnerowicz1D, Function.update_self]
      exact ht_ne
    · refine (dist_pi_lt_iff hε).mpr fun i ↦ ?_
      by_cases hi : i = 1
      · subst hi; simpa [Function.update_self, dist_comm] using hdist
      · simp [Function.update_of_ne hi, hε]
  have hk := korteweg_iff_of_dense_ne_zero isOpen_univ (contDiff_comp_one hν).contDiffOn
    (contDiff_travelingWaveVel hU0 hU1).contDiffOn hdom hr hκ hdense4D
  simp only [mem_univ, forall_true_left] at hk
  exact hk.trans (travelingWave_eom_iff hr hκ hν hU0 hU1 hν_pos hU0_eq)

/-- One-dimensional stationary counterexample showing that without dense non-vanishing of
`extendedLichnerowicz1D`, $\bar T^{\alpha\beta}_{,\beta} = 0$ does not imply $U^1 = m/\nu$:
for $r(\nu) = \nu^2$, $\kappa \equiv 1$, $\nu(s) = \exp(\sqrt{2}\,s)$, $U^0 \equiv \sqrt{2}$, and
$U^1 \equiv 1$, $\bar T^{\alpha\beta}_{,\beta} = 0$ holds everywhere while no $m \in \mathbb{R}$
satisfies $U^1 = m/\nu$. -/
theorem not_travelingWave_korteweg_forward_of_barf_zero :
    let r : ℝ → ℝ := energyOfConjIndex id
    let κ : ℝ → ℝ := fun _ ↦ 1
    let ν : ℝ → ℝ := fun s ↦ Real.exp (√2 * s)
    let U0 : ℝ → ℝ := fun _ ↦ √2
    let U1 : ℝ → ℝ := fun _ ↦ 1
    ContDiff ℝ 3 ν ∧ ContDiff ℝ 1 U0 ∧ ContDiff ℝ 1 U1 ∧
      (∀ s : ℝ, 0 < ν s ∧ U0 s = Real.sqrt (1 + U1 s ^ 2)) ∧
      (ContDiffOn ℝ 2 r (Ioi 0) ∧ ContDiffOn ℝ 2 κ (Ioi 0)) ∧
      (∀ s : ℝ, extendedLichnerowicz1D r κ ν s = 0) ∧
      (∀ x : Fin 4 → ℝ, ∀ α : Fin 4,
        tensorDiv (kortewegStressTensor r κ (fun y ↦ ν (y 1)) (travelingWaveVel U0 U1)) x α = 0) ∧
      ¬ ∃ m : ℝ, ∀ s : ℝ, U1 s = m / ν s := by
  intro r κ ν U0 U1
  obtain ⟨_, _, ⟨hr_cd, hκ_cd⟩, hbarf4, hT, _⟩ :=
    not_korteweg_forward_of_extendedLichnerowicz_eq_zero
  have hν_cd : ContDiff ℝ 3 ν := (contDiff_const.mul contDiff_id).exp
  refine ⟨hν_cd, contDiff_const, contDiff_const, fun s ↦ ⟨Real.exp_pos _, ?_⟩,
    ⟨hr_cd, hκ_cd⟩, fun s ↦ ?_, hT, ?_⟩
  · norm_num [U0, U1]
  · rw [← extendedLichnerowicz_comp_one_eq_extendedLichnerowicz1D r κ ν (fun _ ↦ s)]
    exact hbarf4 (fun _ ↦ s)
  · rintro ⟨m, hm⟩
    have hm0 : 1 = m := by simpa [U1, ν] using hm 0
    have hm1 : 1 = m / Real.exp (√2) := by simpa [U1, ν] using hm 1
    rw [← hm0, eq_div_iff (Real.exp_pos (√2)).ne', one_mul] at hm1
    have hgt : 1 < Real.exp (√2) := Real.one_lt_exp_iff.mpr (Real.sqrt_pos.mpr two_pos)
    linarith

end TravelingWavePDEReduction

section ProfileODEAndFirstIntegral

/-- Equivalence between the 1D traveling-wave profile equation
$\bar f_{\mathrm{1D}}(s)\sqrt{1 + (m/\nu(s))^2} = c$ and the second
equation $\kappa(\nu)\dot\omega = r'(\nu) - \frac{1}{2}\kappa'(\nu)\omega^2 - a_{mc}'(\nu)$ of the
first-order ODE system `\label{fods}` when $\dot\nu = \omega$. -/
theorem profileODE_iff_firstOrderSystem {r κ ν ω : ℝ → ℝ} {m c s : ℝ}
    (hν_pos : 0 < ν s) (hν : ∀ t : ℝ, HasDerivAt ν (ω t) t) :
    extendedLichnerowicz1D r κ ν s * Real.sqrt (1 + (m / ν s) ^ 2) = c ↔
      κ (ν s) * deriv ω s =
        deriv r (ν s) - (deriv κ (ν s) / 2) * (ω s) ^ 2 - deriv (kortewegRelTerm m c) (ν s) := by
  have hdν : deriv ν = ω := funext fun t ↦ (hν t).deriv
  have hsqrt_pos : 0 < Real.sqrt (1 + (m / ν s) ^ 2) := Real.sqrt_pos.mpr (by positivity)
  rw [extendedLichnerowicz1D_def, hdν, ← eq_div_iff hsqrt_pos.ne',
    ← deriv_kortewegRelTerm_eq_div_sqrt hν_pos]
  constructor <;> intro h <;> linarith

/-- Along any differentiable trajectory $(\nu(s), \omega(s))$ satisfying the first-order profile
ODE `\label{fods}` at $s$ with $\nu(s) > 0$, the first integral $J_{mc}(\nu(s), \omega(s))$ has
derivative $0$ at $s$. -/
theorem hasDerivAt_kortewegFirstIntegral_eq_zero {r κ ν ω : ℝ → ℝ} {m c s ω' : ℝ}
    (hν_pos : 0 < ν s) (hr : DifferentiableAt ℝ r (ν s)) (hκ : DifferentiableAt ℝ κ (ν s))
    (hν : HasDerivAt ν (ω s) s) (hω : HasDerivAt ω ω' s)
    (pode : κ (ν s) * ω' =
      deriv r (ν s) - (deriv κ (ν s) / 2) * (ω s) ^ 2 - deriv (kortewegRelTerm m c) (ν s)) :
    HasDerivAt (fun t ↦ kortewegFirstIntegral r κ m c (ν t) (ω t)) 0 s := by
  have hdr : HasDerivAt (fun t ↦ r (ν t)) (deriv r (ν s) * ω s) s := hr.hasDerivAt.comp s hν
  have hdκ : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * κ (ν t)) ((1 / 2) * (deriv κ (ν s) * ω s)) s :=
    (hκ.hasDerivAt.comp s hν).const_mul (1 / 2 : ℝ)
  have hdω2 : HasDerivAt (fun t ↦ ω t ^ 2) (2 * ω s ^ (2 - 1) * ω') s := hω.pow 2
  have hd_kin : HasDerivAt (fun t ↦ (1 / 2 : ℝ) * κ (ν t) * ω t ^ 2)
      (((1 / 2) * (deriv κ (ν s) * ω s)) * ω s ^ 2 +
        (1 / 2) * κ (ν s) * (2 * ω s ^ (2 - 1) * ω')) s :=
    hdκ.mul hdω2
  have hd_rel : HasDerivAt (fun t ↦ kortewegRelTerm m c (ν t))
      (deriv (kortewegRelTerm m c) (ν s) * ω s) s := by
    rw [deriv_kortewegRelTerm hν_pos]
    exact (hasDerivAt_kortewegRelTerm hν_pos).comp s hν
  refine ((hdr.sub hd_kin).sub hd_rel).congr_deriv ?_
  calc deriv r (ν s) * ω s -
        (((1 / 2) * (deriv κ (ν s) * ω s)) * ω s ^ 2 +
          (1 / 2) * κ (ν s) * (2 * ω s ^ (2 - 1) * ω')) -
        deriv (kortewegRelTerm m c) (ν s) * ω s
      = (deriv r (ν s) - (deriv κ (ν s) / 2) * ω s ^ 2 - deriv (kortewegRelTerm m c) (ν s) -
          κ (ν s) * ω') * ω s := by ring
    _ = 0 := by rw [← pode, sub_self, zero_mul]

/-- Conservation of the first integral $J_{mc}(\nu(s), \omega(s))$ along any global
solution $(\nu, \omega)$ of `\label{fods}` in $(0, \infty) \times \mathbb{R}$. -/
theorem kortewegFirstIntegral_const_of_firstOrderSystem {r κ ν ω : ℝ → ℝ} {m c : ℝ}
    (hν_pos : ∀ s : ℝ, 0 < ν s)
    (hr : ∀ s : ℝ, DifferentiableAt ℝ r (ν s)) (hκ : ∀ s : ℝ, DifferentiableAt ℝ κ (ν s))
    (hν : ∀ s : ℝ, HasDerivAt ν (ω s) s) (hω : Differentiable ℝ ω)
    (pode : ∀ s : ℝ, κ (ν s) * deriv ω s =
      deriv r (ν s) - (deriv κ (ν s) / 2) * (ω s) ^ 2 - deriv (kortewegRelTerm m c) (ν s))
    (s₁ s₂ : ℝ) :
    kortewegFirstIntegral r κ m c (ν s₁) (ω s₁) =
      kortewegFirstIntegral r κ m c (ν s₂) (ω s₂) := by
  let F : ℝ → ℝ := fun t ↦ kortewegFirstIntegral r κ m c (ν t) (ω t)
  have hdF : ∀ t : ℝ, HasDerivAt F 0 t := fun t ↦
    hasDerivAt_kortewegFirstIntegral_eq_zero (hν_pos t) (hr t) (hκ t) (hν t)
      (hω t).hasDerivAt (pode t)
  exact is_const_of_deriv_eq_zero (fun t ↦ (hdF t).differentiableAt)
    (fun t ↦ (hdF t).deriv) s₁ s₂

/-- Necessity of positive capillarity: if $\kappa(\nu) \le 0$ for all $\nu > 0$ and the effective
potential $j_{mc}$ strictly exceeds $j_{mc}(a)$ at some intermediate point $z \in (a, b)$ ($a > 0$),
then no solution $(\nu, \omega)$ of `\label{fods}` in $(0, \infty) \times \mathbb{R}$ can satisfy
$\lim_{s \to -\infty} (\nu(s), \omega(s)) = (a, 0)$ and $\lim_{s \to +\infty} \nu(s) = b$. -/
theorem not_exists_heteroclinic_of_kappa_nonpos {r κ : ℝ → ℝ} {m c a b : ℝ}
    (hr : DifferentiableOn ℝ r (Ioi 0)) (hκ : DifferentiableOn ℝ κ (Ioi 0))
    (hκ_nonpos : ∀ x > 0, κ x ≤ 0) (ha : 0 < a)
    (hbarrier : ∃ z ∈ Ioo a b, kortewegPotential1D r m c a < kortewegPotential1D r m c z) :
    ¬ ∃ ν ω : ℝ → ℝ, (∀ s : ℝ, 0 < ν s) ∧ (∀ s : ℝ, HasDerivAt ν (ω s) s) ∧
      Differentiable ℝ ω ∧
      (∀ s : ℝ, κ (ν s) * deriv ω s =
        deriv r (ν s) - (deriv κ (ν s) / 2) * (ω s) ^ 2 - deriv (kortewegRelTerm m c) (ν s)) ∧
      Tendsto ν atBot (𝓝 a) ∧ Tendsto ω atBot (𝓝 0) ∧ Tendsto ν atTop (𝓝 b) := by
  rintro ⟨ν, ω, hν_pos, hν, hω, pode, hν_bot, hω_bot, hν_top⟩
  obtain ⟨z, ⟨haz, hzb⟩, hj_lt⟩ := hbarrier
  have hr_at : ∀ s : ℝ, DifferentiableAt ℝ r (ν s) := fun s ↦
    hr.differentiableAt (isOpen_Ioi.mem_nhds (hν_pos s))
  have hκ_at : ∀ s : ℝ, DifferentiableAt ℝ κ (ν s) := fun s ↦
    hκ.differentiableAt (isOpen_Ioi.mem_nhds (hν_pos s))
  have hF_const : ∀ s : ℝ, kortewegFirstIntegral r κ m c (ν s) (ω s) =
      kortewegFirstIntegral r κ m c (ν 0) (ω 0) := fun s ↦
    kortewegFirstIntegral_const_of_firstOrderSystem hν_pos hr_at hκ_at hν hω pode s 0
  have hr_cont : ContinuousAt r a := (hr.differentiableAt (isOpen_Ioi.mem_nhds ha)).continuousAt
  have hκ_cont : ContinuousAt κ a := (hκ.differentiableAt (isOpen_Ioi.mem_nhds ha)).continuousAt
  have hrel_cont : Continuous (kortewegRelTerm m c) :=
    continuous_const.mul ((continuous_const.add (continuous_pow 2)).sqrt)
  have hF_lim : Tendsto (fun s ↦ kortewegFirstIntegral r κ m c (ν s) (ω s)) atBot
      (𝓝 (kortewegFirstIntegral r κ m c a 0)) :=
    ((hr_cont.tendsto.comp hν_bot).sub
      ((tendsto_const_nhds.mul (hκ_cont.tendsto.comp hν_bot)).mul (hω_bot.pow 2))).sub
      (hrel_cont.continuousAt.tendsto.comp hν_bot)
  have hF0 : kortewegFirstIntegral r κ m c (ν 0) (ω 0) = kortewegPotential1D r m c a := by
    have hconst_lim : Tendsto (fun s ↦ kortewegFirstIntegral r κ m c (ν s) (ω s)) atBot
        (𝓝 (kortewegFirstIntegral r κ m c (ν 0) (ω 0))) := by
      simp [funext hF_const]
    rw [tendsto_nhds_unique hconst_lim hF_lim, kortewegFirstIntegral_zero_right]
  obtain ⟨s₁, hs₁⟩ := (hν_bot.eventually (gt_mem_nhds haz)).exists
  obtain ⟨s₂, hs₂⟩ := (hν_top.eventually (lt_mem_nhds hzb)).exists
  have hν_cont : Continuous ν := continuous_iff_continuousAt.mpr fun s ↦ (hν s).continuousAt
  have hz_hit : ∃ s₀ : ℝ, ν s₀ = z := by
    rcases le_total s₁ s₂ with hle | hle
    · obtain ⟨s₀, _, hs₀⟩ := intermediate_value_Icc hle hν_cont.continuousOn ⟨hs₁.le, hs₂.le⟩
      exact ⟨s₀, hs₀⟩
    · obtain ⟨s₀, _, hs₀⟩ := intermediate_value_Icc' hle hν_cont.continuousOn ⟨hs₁.le, hs₂.le⟩
      exact ⟨s₀, hs₀⟩
  obtain ⟨s₀, hs₀⟩ := hz_hit
  have hJ_s0 : kortewegFirstIntegral r κ m c (ν s₀) (ω s₀) = kortewegPotential1D r m c a :=
    (hF_const s₀).trans hF0
  rw [kortewegFirstIntegral_eq_potential_sub, hs₀] at hJ_s0
  have hnonpos : (1 / 2 : ℝ) * κ z * (ω s₀) ^ 2 ≤ 0 := by
    have hκz : κ z ≤ 0 := hκ_nonpos z (hs₀ ▸ hν_pos s₀)
    exact mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)
  linarith

end ProfileODEAndFirstIntegral

end Papers.arxiv_2308_12135

end
