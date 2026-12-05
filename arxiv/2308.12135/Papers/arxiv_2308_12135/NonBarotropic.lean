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

public import Papers.arxiv_2308_12135.NonBarotropicPDE
public import Papers.arxiv_2308_12135.PhaseBoundaries

/-!
# Co-existing Phase Boundaries in Non-Barotropic Relativistic Korteweg Fluids

Formalization of the main existence theorem for co-existing isentropic phase boundaries in
non-barotropic relativistic Korteweg fluids (`\label{EPBnonbaro}`, Theorem 5.1, `lines 723–756`),
its concrete instantiation on $\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ at arbitrary specific
entropy $s_* \in \mathbb{R}$, and a theorem-level necessity check on vapor-branch pressure
reachability from Section 5 of Heinrich Freistühler, *On Phase Boundaries in Relativistic Korteweg
Fluids* (`arXiv:2308.12135v1`, `main.tex`). All results are proved
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_12135.exists_nonBarotropicPhaseBoundaries`: for any non-barotropic equation
  of state $\tilde\rho$ that is of Van der Waals type with vapor-branch pressure reachability at
  specific entropy $s_*$ and any capillarity $\kappa_{\mathrm{NB}}(\cdot, s_*) > 0$ of class $C^2$
  on $(0, \infty)$, there exist $\bar m > 0$, a continuous injective 1-parameter family of distinct
  liquid/vapor Rankine–Hugoniot end states on $[0, \bar m)$, and monotone $C^3(\mathbb{R})$
  right-facing and left-facing heteroclinic profiles solving the full 4D non-barotropic
  Euler–Korteweg system `\eqref{EulerKortewegnonbaro}` at constant specific entropy $s \equiv s_*$.
* `Papers.arxiv_2308_12135.nonBarotropicPhaseBoundaries_expPolyVdW`: concrete intended-domain
  instantiation on $\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ and $\kappa_{\mathrm{NB}} \equiv 1$
  for every $s_* \in \mathbb{R}$.
* `Papers.arxiv_2308_12135.instIsVanDerWaalsEOSExpMulRBoundedVdW`,
  `Papers.arxiv_2308_12135.not_exists_vapor_pressure_ge_exp_mul_rBoundedVdW`, and
  `Papers.arxiv_2308_12135.not_exists_staticNonBarotropicPhaseBoundary_rBoundedVdW`: theorem-level
  necessity of vapor-branch pressure reachability on
  $\tilde\rho(n, s) = e^s\,\mathrm{rBoundedVdW}(n)$.

## Source correspondence

* Theorem 5.1 (`\label{EPBnonbaro}`, `lines 723–756`):
  `exists_nonBarotropicPhaseBoundaries`, `nonBarotropicPhaseBoundaries_expPolyVdW`,
  `not_exists_staticNonBarotropicPhaseBoundary_rBoundedVdW`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology

namespace Papers.arxiv_2308_12135

/-- Existence of a continuous 1-parameter family of co-existing right-facing and left-facing
isentropic phase boundaries solving the 4D non-barotropic relativistic
Euler–Korteweg system `\label{EulerKortewegnonbaro}` at constant specific entropy $s \equiv s_*$
for every $m \in [0, \bar m)$. -/
theorem exists_nonBarotropicPhaseBoundaries {ρTilde κNB : ℝ → ℝ → ℝ} {sStar nA nB : ℝ}
    [IsVanDerWaalsEOS (fun n ↦ ρTilde n sStar) nA nB]
    (hvapor : ∃ n > nB, barotropicPressure (fun m ↦ ρTilde m sStar) nA ≤
      barotropicPressure (fun m ↦ ρTilde m sStar) n)
    (hκ_reg : ContDiffOn ℝ 2 (fun n ↦ κNB n sStar) (Ioi 0))
    (hκ_pos : ∀ n ∈ Ioi (0 : ℝ), 0 < κNB n sStar) :
    ∃ (mBar : ℝ) (nUnder U0Under U1Under nOver U0Over U1Over : ℝ → ℝ)
      (nRight U0Right U1Right nLeft U0Left U1Left : ℝ → ℝ → ℝ),
      0 < mBar ∧
      ContinuousOn (fun m ↦ (nUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ContinuousOn (fun m ↦ (nOver m, U0Over m, U1Over m)) (Ico 0 mBar) ∧
      InjOn (fun m ↦ (nUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ∀ m ∈ Ico 0 mBar,
        nUnder m ∈ Ioo 0 nA ∧ nOver m ∈ Ioi nB ∧
        (nUnder m, U0Under m, U1Under m) ≠ (nOver m, U0Over m, U1Over m) ∧
        IsFutureTimelike ![U0Under m, U1Under m, 0, 0] ∧
        IsFutureTimelike ![U0Over m, U1Over m, 0, 0] ∧
        (∃ q0 ≥ 0, ∃ q1 > 0,
          rankineHugoniotEuler (fun n ↦ ρTilde n sStar) q0 q1
            (nUnder m) (U0Under m) (U1Under m) ∧
          rankineHugoniotMass m (nUnder m) (U1Under m) ∧
          rankineHugoniotEuler (fun n ↦ ρTilde n sStar) q0 q1
            (nOver m) (U0Over m) (U1Over m) ∧
          rankineHugoniotMass m (nOver m) (U1Over m)) ∧
        ContDiff ℝ 3 (nRight m) ∧ ContDiff ℝ 3 (U0Right m) ∧ ContDiff ℝ 3 (U1Right m) ∧
        StrictMono (nRight m) ∧ (∀ s, 0 < nRight m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Right m) (U1Right m) x)) ∧
        ContDiff ℝ 3 (nLeft m) ∧ ContDiff ℝ 3 (U0Left m) ∧ ContDiff ℝ 3 (U1Left m) ∧
        StrictAnti (nLeft m) ∧ (∀ s, 0 < nLeft m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Left m) (U1Left m) x)) ∧
        (∀ x α, tensorDiv (nonBarotropicKortewegStressTensor ρTilde κNB
          (fun y ↦ nRight m (y 1)) (fun _ ↦ sStar)
          (travelingWaveVel (U0Right m) (U1Right m))) x α = 0) ∧
        (∀ x, vecDiv (particleCurrent (fun y ↦ nRight m (y 1))
          (travelingWaveVel (U0Right m) (U1Right m))) x = 0) ∧
        (∀ x α, tensorDiv (nonBarotropicKortewegStressTensor ρTilde κNB
          (fun y ↦ nLeft m (y 1)) (fun _ ↦ sStar)
          (travelingWaveVel (U0Left m) (U1Left m))) x α = 0) ∧
        (∀ x, vecDiv (particleCurrent (fun y ↦ nLeft m (y 1))
          (travelingWaveVel (U0Left m) (U1Left m))) x = 0) ∧
        Tendsto (fun s ↦ (nRight m s, U0Right m s, U1Right m s)) atBot
          (𝓝 (nUnder m, U0Under m, U1Under m)) ∧
        Tendsto (fun s ↦ (nRight m s, U0Right m s, U1Right m s)) atTop
          (𝓝 (nOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (nLeft m s, U0Left m s, U1Left m s)) atBot
          (𝓝 (nOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (nLeft m s, U0Left m s, U1Left m s)) atTop
          (𝓝 (nUnder m, U0Under m, U1Under m)) := by
  have hκ_diff : DifferentiableOn ℝ (fun n ↦ κNB n sStar) (Ioi 0) :=
    (hκ_reg.of_le (by norm_num)).differentiableOn one_ne_zero
  obtain ⟨mBar, nUnder, U0Under, U1Under, nOver, U0Over, U1Over,
    nRight, U0Right, U1Right, nLeft, U0Left, U1Left,
    hmBar, hcont_under, hcont_over, hinj_under, hmain⟩ :=
    exists_barotropicPhaseBoundaries (r := fun n ↦ ρTilde n sStar) (κ := fun n ↦ κNB n sStar)
      hvapor hκ_reg hκ_pos
  refine ⟨mBar, nUnder, U0Under, U1Under, nOver, U0Over, U1Over,
    nRight, U0Right, U1Right, nLeft, U0Left, U1Left,
    hmBar, hcont_under, hcont_over, hinj_under, fun m hm ↦ ?_⟩
  obtain ⟨hUnder_in, hOver_in, hne_end, hft_U, hft_O, hrh,
    hR_C3, hU0R_C3, hU1R_C3, hR_mono, hR_pos, hR_ft,
    hL_C3, hU0L_C3, hU1L_C3, hL_anti, hL_pos, hL_ft,
    hR_divT, hR_divN, hL_divT, hL_divN,
    hR_bot, hR_top, hL_bot, hL_top⟩ := hmain m hm
  have hR_C2_4D : ContDiffOn ℝ 2 (fun y : Fin 4 → ℝ ↦ nRight m (y 1)) univ :=
    ((contDiff_comp_one hR_C3).of_le (by norm_num)).contDiffOn
  have hL_C2_4D : ContDiffOn ℝ 2 (fun y : Fin 4 → ℝ ↦ nLeft m (y 1)) univ :=
    ((contDiff_comp_one hL_C3).of_le (by norm_num)).contDiffOn
  refine ⟨hUnder_in, hOver_in, hne_end, hft_U, hft_O, hrh,
    hR_C3, hU0R_C3, hU1R_C3, hR_mono, hR_pos, hR_ft,
    hL_C3, hU0L_C3, hU1L_C3, hL_anti, hL_pos, hL_ft,
    fun x α ↦ ?_, fun x ↦ ?_, fun x α ↦ ?_, fun x ↦ ?_,
    hR_bot, hR_top, hL_bot, hL_top⟩
  · rw [tensorDiv_nonBarotropicKortewegStressTensor_const_entropy isOpen_univ (mem_univ x)
      hR_C2_4D (fun y _ ↦ hR_pos (y 1)) hκ_diff α]
    exact hR_divT x α
  · rw [vecDiv_particleCurrent_eq]
    exact hR_divN x
  · rw [tensorDiv_nonBarotropicKortewegStressTensor_const_entropy isOpen_univ (mem_univ x)
      hL_C2_4D (fun y _ ↦ hL_pos (y 1)) hκ_diff α]
    exact hL_divT x α
  · rw [vecDiv_particleCurrent_eq]
    exact hL_divN x

/-- Concrete intended-domain instantiation of `exists_nonBarotropicPhaseBoundaries` on
$\tilde\rho(n, s) = e^s\,\mathrm{polyVdW}(n)$ ($n_A = 2$, $n_B = 3$) and $\kappa_{\mathrm{NB}}
\equiv 1$ at arbitrary specific entropy $s_* \in \mathbb{R}$. -/
theorem nonBarotropicPhaseBoundaries_expPolyVdW (sStar : ℝ) :
    let ρTilde : ℝ → ℝ → ℝ := fun n s ↦ Real.exp s * polyVdW n
    let κNB : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    ∃ (mBar : ℝ) (nUnder U0Under U1Under nOver U0Over U1Over : ℝ → ℝ)
      (nRight U0Right U1Right nLeft U0Left U1Left : ℝ → ℝ → ℝ),
      0 < mBar ∧
      ContinuousOn (fun m ↦ (nUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ContinuousOn (fun m ↦ (nOver m, U0Over m, U1Over m)) (Ico 0 mBar) ∧
      InjOn (fun m ↦ (nUnder m, U0Under m, U1Under m)) (Ico 0 mBar) ∧
      ∀ m ∈ Ico 0 mBar,
        nUnder m ∈ Ioo 0 2 ∧ nOver m ∈ Ioi 3 ∧
        (nUnder m, U0Under m, U1Under m) ≠ (nOver m, U0Over m, U1Over m) ∧
        IsFutureTimelike ![U0Under m, U1Under m, 0, 0] ∧
        IsFutureTimelike ![U0Over m, U1Over m, 0, 0] ∧
        (∃ q0 ≥ 0, ∃ q1 > 0,
          rankineHugoniotEuler (fun n ↦ ρTilde n sStar) q0 q1
            (nUnder m) (U0Under m) (U1Under m) ∧
          rankineHugoniotMass m (nUnder m) (U1Under m) ∧
          rankineHugoniotEuler (fun n ↦ ρTilde n sStar) q0 q1
            (nOver m) (U0Over m) (U1Over m) ∧
          rankineHugoniotMass m (nOver m) (U1Over m)) ∧
        ContDiff ℝ 3 (nRight m) ∧ ContDiff ℝ 3 (U0Right m) ∧ ContDiff ℝ 3 (U1Right m) ∧
        StrictMono (nRight m) ∧ (∀ s, 0 < nRight m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Right m) (U1Right m) x)) ∧
        ContDiff ℝ 3 (nLeft m) ∧ ContDiff ℝ 3 (U0Left m) ∧ ContDiff ℝ 3 (U1Left m) ∧
        StrictAnti (nLeft m) ∧ (∀ s, 0 < nLeft m s) ∧
        (∀ x, IsFutureTimelike (travelingWaveVel (U0Left m) (U1Left m) x)) ∧
        (∀ x α, tensorDiv (nonBarotropicKortewegStressTensor ρTilde κNB
          (fun y ↦ nRight m (y 1)) (fun _ ↦ sStar)
          (travelingWaveVel (U0Right m) (U1Right m))) x α = 0) ∧
        (∀ x, vecDiv (particleCurrent (fun y ↦ nRight m (y 1))
          (travelingWaveVel (U0Right m) (U1Right m))) x = 0) ∧
        (∀ x α, tensorDiv (nonBarotropicKortewegStressTensor ρTilde κNB
          (fun y ↦ nLeft m (y 1)) (fun _ ↦ sStar)
          (travelingWaveVel (U0Left m) (U1Left m))) x α = 0) ∧
        (∀ x, vecDiv (particleCurrent (fun y ↦ nLeft m (y 1))
          (travelingWaveVel (U0Left m) (U1Left m))) x = 0) ∧
        Tendsto (fun s ↦ (nRight m s, U0Right m s, U1Right m s)) atBot
          (𝓝 (nUnder m, U0Under m, U1Under m)) ∧
        Tendsto (fun s ↦ (nRight m s, U0Right m s, U1Right m s)) atTop
          (𝓝 (nOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (nLeft m s, U0Left m s, U1Left m s)) atBot
          (𝓝 (nOver m, U0Over m, U1Over m)) ∧
        Tendsto (fun s ↦ (nLeft m s, U0Left m s, U1Left m s)) atTop
          (𝓝 (nUnder m, U0Under m, U1Under m)) := by
  intro ρTilde κNB
  exact exists_nonBarotropicPhaseBoundaries (exists_vapor_pressure_ge_exp_mul_polyVdW sStar)
    contDiffOn_const (fun _ _ ↦ one_pos)

/-- For every specific entropy $s_* \in \mathbb{R}$, the bounded-vapor non-barotropic energy law
$\tilde\rho(n, s) = e^s\,\mathrm{rBoundedVdW}(n)$ is of Van der Waals type on $(2, 3)$. -/
instance instIsVanDerWaalsEOSExpMulRBoundedVdW (sStar : ℝ) :
    IsVanDerWaalsEOS (fun n ↦ Real.exp sStar * rBoundedVdW n) 2 3 :=
  isVanDerWaalsEOS_const_mul (Real.exp_pos sStar)

/-- For every specific entropy $s_* \in \mathbb{R}$, the bounded-vapor non-barotropic energy law
$\tilde\rho(n, s) = e^s\,\mathrm{rBoundedVdW}(n)$ fails vapor-branch pressure reachability above
$n = 3$. -/
theorem not_exists_vapor_pressure_ge_exp_mul_rBoundedVdW (sStar : ℝ) :
    ¬ ∃ n > (3 : ℝ), barotropicPressure (fun m ↦ Real.exp sStar * rBoundedVdW m) 2 ≤
      barotropicPressure (fun m ↦ Real.exp sStar * rBoundedVdW m) n := by
  rintro ⟨n, hn, hle⟩
  rw [barotropicPressure_const_mul, barotropicPressure_const_mul] at hle
  exact not_exists_vapor_pressure_ge_rBoundedVdW
    ⟨n, hn, le_of_mul_le_mul_left hle (Real.exp_pos sStar)⟩

/-- Theorem-level necessity of vapor-branch pressure reachability for `\label{EPBnonbaro}`: for
$\tilde\rho(n, s) = e^s\,\mathrm{rBoundedVdW}(n)$ and $\kappa_{\mathrm{NB}} \equiv 1$, at
$s \equiv 0$ no $C^3$ static non-barotropic Korteweg phase boundary ($U^0 \equiv 1$,
$U^1 \equiv 0$) connects a liquid density $n_0^- \in (0, 2)$ to a vapor density
$n_0^+ \in (3, \infty)$ with asymptotically vanishing first and second derivatives. -/
theorem not_exists_staticNonBarotropicPhaseBoundary_rBoundedVdW :
    let ρTilde : ℝ → ℝ → ℝ := fun n s ↦ Real.exp s * rBoundedVdW n
    let κNB : ℝ → ℝ → ℝ := fun _ _ ↦ 1
    ¬ ∃ (n₀L n₀R : ℝ) (n : ℝ → ℝ),
      n₀L ∈ Ioo 0 2 ∧ n₀R ∈ Ioi 3 ∧
      ContDiff ℝ 3 n ∧ (∀ s : ℝ, 0 < n s) ∧
      (∀ x : Fin 4 → ℝ, ∀ α : Fin 4,
        tensorDiv (nonBarotropicKortewegStressTensor ρTilde κNB (fun y ↦ n (y 1)) (fun _ ↦ 0)
          (travelingWaveVel (fun _ ↦ 1) (fun _ ↦ 0))) x α = 0) ∧
      Tendsto n atBot (𝓝 n₀L) ∧ Tendsto n atTop (𝓝 n₀R) ∧
      Tendsto (deriv n) atBot (𝓝 0) ∧ Tendsto (deriv n) atTop (𝓝 0) ∧
      Tendsto (deriv (deriv n)) atBot (𝓝 0) ∧ Tendsto (deriv (deriv n)) atTop (𝓝 0) := by
  intro ρTilde κNB
  rintro ⟨n₀L, n₀R, n, hL_mem, hR_mem, hn_C3, hn_pos, hT_div,
    hn_bot, hn_top, hd1_bot, hd1_top, hd2_bot, hd2_top⟩
  have hn_C2_4D : ContDiffOn ℝ 2 (fun y : Fin 4 → ℝ ↦ n (y 1)) univ :=
    ((contDiff_comp_one hn_C3).of_le (by norm_num)).contDiffOn
  have hr0 : (fun m ↦ ρTilde m 0) = rBoundedVdW := by ext m; simp [ρTilde]
  have hT_baro : ∀ x : Fin 4 → ℝ, ∀ α : Fin 4,
      tensorDiv (kortewegStressTensor rBoundedVdW (fun _ ↦ 1) (fun y ↦ n (y 1))
        (travelingWaveVel (fun _ ↦ 1) (fun _ ↦ 0))) x α = 0 := fun x α ↦ by
    have h0 := hT_div x α
    rw [tensorDiv_nonBarotropicKortewegStressTensor_const_entropy isOpen_univ (mem_univ x)
      hn_C2_4D (fun y _ ↦ hn_pos (y 1)) (differentiableOn_const (1 : ℝ)) α, hr0] at h0
    exact h0
  exact not_exists_staticPhaseBoundary_rBoundedVdW
    ⟨n₀L, n₀R, n, hL_mem, hR_mem, hn_C3, hn_pos, hT_baro,
      hn_bot, hn_top, hd1_bot, hd1_top, hd2_bot, hd2_top⟩

end Papers.arxiv_2308_12135

end
