module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dogan Kutay Pekcan, Ender Ayanoglu,
   "Achieving Optimum Received Power with Elementwise Updates in the Least Number of Steps for
   Discrete-Phase RISs", arXiv:2311.07686 (v1), https://arxiv.org/abs/2311.07686, DOI:
   https://doi.org/10.1109/OJCOMS.2024.3386559. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import «Papers».arxiv_2311_07686.Defs

/-!
# Optimality Conditions and Unit-Circle Arc Partition

Formalization of the polar decomposition of the received channel gain, the cosine-maximization
necessity lemma, Proposition 1 (unique cosine maximizer on open unit-circle arcs), the
boundary-tie analysis, the no-boundary theorem for optimal discrete RIS phase configurations, and
the unit-circle arc partition.

## Main declarations

- `optUnitDir`, `optUnitDirCircle`, `optUnitPhase`: unit-circle direction $\mu = g / |g|$ and
  nonnegative phase $\angle\mu \in [0, 2\pi)$.
- `receivedGain_mul_conj_unitPhasor`, `norm_receivedGain_eq_cos_sum`,
  `receivedGain_sin_sum_eq_zero`, `cos_sum_le_norm_receivedGain`: polar real/imaginary
  decomposition of the rotated received channel gain.
- `lemma_necessity`: necessary cosine-maximization condition for optimal discrete phases.
- `cos_discretePhase_strict_max_of_mem_Ioo`, `leftPhaseIdx_eq_of_mem_openArc`,
  `prop1_unique_cos_max`, `optimal_eq_of_mem_openArc`: strict cosine maximization on open arcs and
  Proposition 1.
- `boundary_two_cos_maximizers`, `optimal_mu_ne_boundary`, `circle_mem_openArc_or_eq_boundary`,
  `optimal_eq_leftPhaseIdx`: boundary-tie resolution, impossibility of an optimal direction
  landing on a boundary point, arc partition of the unit circle, and unconditional equality with
  `leftPhaseIdx`.

## Source correspondence

- `problem.tex`: equations `(eqn:eqn3)`–`(eqn:eqn4)`,
  `(eqn:absg)`, Lemma (`(eqn:lemma2)`), Proposition 1 (`(eqn:eqn8)`–`(eqn:suffRange)`), and
  boundary-tie discussion.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real

/-! ### Optimal Direction and Phase Helpers -/

/-- Normalized unit-circle direction $\mu = g / |g|$ of a complex channel gain $g$. -/
def optUnitDir (g : ℂ) : ℂ := g / (‖g‖ : ℂ)

theorem optUnitDir_def (g : ℂ) : optUnitDir g = g / (‖g‖ : ℂ) := by
  unfold optUnitDir; rfl

lemma norm_optUnitDir {g : ℂ} (hg : g ≠ 0) : ‖optUnitDir g‖ = 1 := by
  rw [optUnitDir_def, norm_div, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg g),
    div_self (norm_ne_zero_iff.mpr hg)]

/-- Nonnegative phase $\angle\mu \in [0, 2\pi)$ of a complex number $g$. -/
def optUnitPhase (g : ℂ) : ℝ := realMod (2 * Real.pi) (Complex.arg g)

theorem optUnitPhase_def (g : ℂ) :
    optUnitPhase g = realMod (2 * Real.pi) (Complex.arg g) := by
  unfold optUnitPhase; rfl

lemma optUnitPhase_mem_Ico (g : ℂ) : optUnitPhase g ∈ Set.Ico 0 (2 * Real.pi) := by
  rw [optUnitPhase_def]
  exact realMod_mem_Ico Real.two_pi_pos _

lemma unitPhasor_optUnitPhase_mul_norm (g : ℂ) :
    (‖g‖ : ℂ) * unitPhasor (optUnitPhase g) = g := by
  rw [optUnitPhase_def, unitPhasor_realMod_two_pi, unitPhasor_def]
  exact Complex.norm_mul_exp_arg_mul_I g

lemma optUnitDir_eq_unitPhasor {g : ℂ} (hg : g ≠ 0) :
    optUnitDir g = unitPhasor (optUnitPhase g) := by
  rw [optUnitDir_def, div_eq_iff (Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr hg)), mul_comm]
  exact (unitPhasor_optUnitPhase_mul_norm g).symm

/-- Unit-circle element $\mu = g / |g| \in \mathbb{S}^1$ for nonzero $g$. -/
def optUnitDirCircle (g : ℂ) (hg : g ≠ 0) : Circle :=
  ⟨optUnitDir g, mem_sphere_zero_iff_norm.mpr (norm_optUnitDir hg)⟩

theorem optUnitDirCircle_def (g : ℂ) (hg : g ≠ 0) :
    optUnitDirCircle g hg =
      ⟨optUnitDir g, mem_sphere_zero_iff_norm.mpr (norm_optUnitDir hg)⟩ := by
  unfold optUnitDirCircle; rfl

@[simp]
lemma coe_optUnitDirCircle (g : ℂ) (hg : g ≠ 0) :
    (optUnitDirCircle g hg : ℂ) = optUnitDir g := by
  unfold optUnitDirCircle; rfl

lemma optUnitDirCircle_eq_exp (g : ℂ) (hg : g ≠ 0) :
    optUnitDirCircle g hg = Circle.exp (optUnitPhase g) := by
  ext
  rw [coe_optUnitDirCircle, Circle.coe_exp, ← unitPhasor_def]
  exact optUnitDir_eq_unitPhasor hg

lemma optUnitDirCircle_eq_unitCirclePhasor (g : ℂ) (hg : g ≠ 0) :
    optUnitDirCircle g hg = unitCirclePhasor (optUnitPhase g) := by
  rw [unitCirclePhasor_def]
  exact optUnitDirCircle_eq_exp g hg

/-! ### Polar Decomposition of the Received Channel Gain -/

private lemma ofReal_mul_unitPhasor_re (r x : ℝ) :
    ((r : ℂ) * unitPhasor x).re = r * Real.cos x := by
  simp [unitPhasor_def, Complex.mul_re, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

private lemma ofReal_mul_unitPhasor_im (r x : ℝ) :
    ((r : ℂ) * unitPhasor x).im = r * Real.sin x := by
  simp [unitPhasor_def, Complex.mul_im, Complex.exp_ofReal_mul_I_re,
    Complex.exp_ofReal_mul_I_im]

lemma receivedGain_mul_conj_unitPhasor {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ)
    (ψ : ℝ) :
    receivedGain h₀ h θ * unitPhasor (-ψ) =
      (‖h₀‖ : ℂ) * unitPhasor (realMod (2 * Real.pi) (Complex.arg h₀) - ψ) +
        ∑ n : Fin N, (chanMag h n : ℂ) * unitPhasor (θ n + chanPhase h n - ψ) := by
  rw [receivedGain_def, cascadedGain_def, add_mul, Finset.sum_mul]
  congr 1
  · have hh₀ : h₀ = (‖h₀‖ : ℂ) * unitPhasor (realMod (2 * Real.pi) (Complex.arg h₀)) := by
      rw [unitPhasor_realMod_two_pi, unitPhasor_def]
      exact (Complex.norm_mul_exp_arg_mul_I h₀).symm
    conv_lhs => rw [hh₀]
    rw [mul_assoc, ← unitPhasor_add, ← sub_eq_add_neg]
  · refine Finset.sum_congr rfl fun n _ ↦ ?_
    conv_lhs => rw [← chanMag_mul_unitPhasor h n]
    rw [mul_assoc, mul_assoc, ← unitPhasor_add, ← unitPhasor_add]
    congr 2
    ring

lemma receivedGain_mul_conj_unitPhasor_re {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ)
    (ψ : ℝ) :
    (receivedGain h₀ h θ * unitPhasor (-ψ)).re =
      ‖h₀‖ * Real.cos (realMod (2 * Real.pi) (Complex.arg h₀) - ψ) +
        ∑ n : Fin N, chanMag h n * Real.cos (θ n + chanPhase h n - ψ) := by
  rw [receivedGain_mul_conj_unitPhasor, Complex.add_re, Complex.re_sum, ofReal_mul_unitPhasor_re]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ ofReal_mul_unitPhasor_re _ _

lemma receivedGain_mul_conj_unitPhasor_im {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ)
    (ψ : ℝ) :
    (receivedGain h₀ h θ * unitPhasor (-ψ)).im =
      ‖h₀‖ * Real.sin (realMod (2 * Real.pi) (Complex.arg h₀) - ψ) +
        ∑ n : Fin N, chanMag h n * Real.sin (θ n + chanPhase h n - ψ) := by
  rw [receivedGain_mul_conj_unitPhasor, Complex.add_im, Complex.im_sum, ofReal_mul_unitPhasor_im]
  congr 1
  exact Finset.sum_congr rfl fun _ _ ↦ ofReal_mul_unitPhasor_im _ _

private lemma receivedGain_mul_conj_optUnitPhase {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ)
    (θ : Fin N → ℝ) :
    receivedGain h₀ h θ * unitPhasor (-optUnitPhase (receivedGain h₀ h θ)) =
      (‖receivedGain h₀ h θ‖ : ℂ) := by
  set g := receivedGain h₀ h θ
  conv_lhs => arg 1; rw [← unitPhasor_optUnitPhase_mul_norm g]
  rw [mul_assoc, ← unitPhasor_add, add_neg_cancel, unitPhasor_zero, mul_one]

lemma norm_receivedGain_eq_cos_sum {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖receivedGain h₀ h θ‖ =
      ‖h₀‖ * Real.cos (realMod (2 * Real.pi) (Complex.arg h₀) -
          optUnitPhase (receivedGain h₀ h θ)) +
        ∑ n : Fin N,
          chanMag h n * Real.cos (θ n + chanPhase h n - optUnitPhase (receivedGain h₀ h θ)) := by
  have hre := congrArg Complex.re (receivedGain_mul_conj_optUnitPhase h₀ h θ)
  rw [Complex.ofReal_re, receivedGain_mul_conj_unitPhasor_re] at hre
  exact hre.symm

lemma receivedGain_sin_sum_eq_zero {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    ‖h₀‖ * Real.sin (realMod (2 * Real.pi) (Complex.arg h₀) -
        optUnitPhase (receivedGain h₀ h θ)) +
      ∑ n : Fin N,
        chanMag h n * Real.sin (θ n + chanPhase h n -
          optUnitPhase (receivedGain h₀ h θ)) = 0 := by
  have him := congrArg Complex.im (receivedGain_mul_conj_optUnitPhase h₀ h θ)
  rw [Complex.ofReal_im, receivedGain_mul_conj_unitPhasor_im] at him
  exact him

lemma cos_sum_le_norm_receivedGain {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) (ψ : ℝ) :
    (receivedGain h₀ h θ * unitPhasor (-ψ)).re ≤ ‖receivedGain h₀ h θ‖ := by
  calc
    (receivedGain h₀ h θ * unitPhasor (-ψ)).re
      ≤ ‖receivedGain h₀ h θ * unitPhasor (-ψ)‖ := Complex.re_le_norm _
    _ = ‖receivedGain h₀ h θ‖ * ‖unitPhasor (-ψ)‖ := norm_mul _ _
    _ = ‖receivedGain h₀ h θ‖ := by rw [norm_unitPhasor, mul_one]

/-! ### Single-Coordinate Update Differences and Necessity Lemma -/

private lemma receivedGain_update_mul_conj_re {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ)
    (k : Fin N → Fin K) (n : Fin N) (k' : Fin K) (ψ : ℝ) :
    (receivedGain h₀ h (configPhases K (Function.update k n k')) * unitPhasor (-ψ)).re -
        (receivedGain h₀ h (configPhases K k) * unitPhasor (-ψ)).re =
      chanMag h n *
        (Real.cos (discretePhase K k' + chanPhase h n - ψ) -
          Real.cos (discretePhase K (k n) + chanPhase h n - ψ)) := by
  rw [receivedGain_mul_conj_unitPhasor_re, receivedGain_mul_conj_unitPhasor_re]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  have hsum :
      ∑ m ∈ Finset.univ.erase n,
          chanMag h m * Real.cos (configPhases K (Function.update k n k') m + chanPhase h m - ψ) =
        ∑ m ∈ Finset.univ.erase n,
          chanMag h m * Real.cos (configPhases K k m + chanPhase h m - ψ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
    rw [configPhases_apply, configPhases_apply, Function.update_of_ne hmn]
  rw [hsum, configPhases_apply, configPhases_apply, Function.update_self]
  ring

private lemma receivedGain_update_mul_conj_im {N K : ℕ} (h₀ : ℂ) (h : Fin N → ℂ)
    (k : Fin N → Fin K) (n : Fin N) (k' : Fin K) (ψ : ℝ) :
    (receivedGain h₀ h (configPhases K (Function.update k n k')) * unitPhasor (-ψ)).im -
        (receivedGain h₀ h (configPhases K k) * unitPhasor (-ψ)).im =
      chanMag h n *
        (Real.sin (discretePhase K k' + chanPhase h n - ψ) -
          Real.sin (discretePhase K (k n) + chanPhase h n - ψ)) := by
  rw [receivedGain_mul_conj_unitPhasor_im, receivedGain_mul_conj_unitPhasor_im]
  rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n),
    ← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ n)]
  have hsum :
      ∑ m ∈ Finset.univ.erase n,
          chanMag h m * Real.sin (configPhases K (Function.update k n k') m + chanPhase h m - ψ) =
        ∑ m ∈ Finset.univ.erase n,
          chanMag h m * Real.sin (configPhases K k m + chanPhase h m - ψ) := by
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hmn : m ≠ n := (Finset.mem_erase.mp hm).1
    rw [configPhases_apply, configPhases_apply, Function.update_of_ne hmn]
  rw [hsum, configPhases_apply, configPhases_apply, Function.update_self]
  ring

/-- Necessary cosine-maximization condition for each active RIS phase shift at an optimal
configuration. -/
theorem lemma_necessity {N K : ℕ} {h₀ : ℂ} {h : Fin N → ℂ}
    {k : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h k)
    (hg : receivedGain h₀ h (configPhases K k) ≠ 0) {n : Fin N} (hn : h n ≠ 0)
    (k' : Fin K) :
    Real.cos (discretePhase K k' + chanPhase h n -
        optUnitPhase (receivedGain h₀ h (configPhases K k))) ≤
      Real.cos (discretePhase K (k n) + chanPhase h n -
        optUnitPhase (receivedGain h₀ h (configPhases K k))) := by
  by_contra hlt
  push Not at hlt
  set g := receivedGain h₀ h (configPhases K k)
  set ψ := optUnitPhase g
  set k_new := Function.update k n k'
  set g' := receivedGain h₀ h (configPhases K k_new)
  have hmag : 0 < chanMag h n := by
    rw [chanMag_def]
    exact norm_pos_iff.mpr hn
  have hdiff : 0 < (g' * unitPhasor (-ψ)).re - (g * unitPhasor (-ψ)).re := by
    rw [receivedGain_update_mul_conj_re]
    exact mul_pos hmag (sub_pos.mpr hlt)
  have hgre : (g * unitPhasor (-ψ)).re = ‖g‖ := by
    have hunit : unitPhasor (-ψ) = star (optUnitDir g) := by
      rw [optUnitDir_eq_unitPhasor hg, unitPhasor_neg]
    have hmul : g * star (optUnitDir g) = (‖g‖ : ℂ) := by
      have hgn : ‖g‖ ≠ 0 := norm_ne_zero_iff.mpr hg
      rw [optUnitDir_def, Complex.star_def, map_div₀, Complex.conj_ofReal, ← mul_div_assoc,
        Complex.mul_conj']
      field_simp [hgn]
    rw [hunit, hmul, Complex.ofReal_re]
  have hnorm_lt : ‖g‖ < ‖g'‖ := by
    have hle := cos_sum_le_norm_receivedGain h₀ h (configPhases K k_new) ψ
    linarith
  have hpow_lt : receivedPower h₀ h (configPhases K k) <
      receivedPower h₀ h (configPhases K k_new) := by
    rw [receivedPower_def, receivedPower_def]
    nlinarith [norm_nonneg g, norm_nonneg g']
  rw [isOptimalPhaseConfig_def] at hk
  have hopt := hk k_new
  linarith

/-! ### Modular Arithmetic and Cosine Slice Maximization -/

private lemma cos_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    Real.cos (x + (m : ℝ) * (2 * Real.pi)) = Real.cos x := by
  have h := congrArg Complex.re (unitPhasor_add_int_mul_two_pi x m)
  simp only [unitPhasor_def, Complex.exp_ofReal_mul_I_re] at h
  exact h

private lemma sin_add_int_mul_two_pi (x : ℝ) (m : ℤ) :
    Real.sin (x + (m : ℝ) * (2 * Real.pi)) = Real.sin x := by
  have h := congrArg Complex.im (unitPhasor_add_int_mul_two_pi x m)
  simp only [unitPhasor_def, Complex.exp_ofReal_mul_I_im] at h
  exact h

private lemma int_cast_natMod_sub (K : ℕ) (hK : 0 < K) (m : ℤ) :
    ((⟨m.natMod K, Int.natMod_lt hK.ne'⟩ : Fin K) : ℤ) = m - (m / (K : ℤ)) * (K : ℤ) := by
  have hnonneg : 0 ≤ m % (K : ℤ) := Int.emod_nonneg m (Int.natCast_ne_zero.mpr hK.ne')
  have hmod : ((m.natMod K : ℕ) : ℤ) = m % (K : ℤ) := Int.toNat_of_nonneg hnonneg
  change ((m.natMod K : ℕ) : ℤ) = m - (m / (K : ℤ)) * (K : ℤ)
  rw [hmod]
  linarith [Int.ediv_mul_add_emod m (K : ℤ)]

private lemma natMod_add_mul (K : ℕ) (a b : ℤ) :
    (a + b * (K : ℤ)).natMod K = a.natMod K := by
  simp only [Int.natMod, Int.add_mul_emod_self_right]

private lemma fin_eq_natMod_iff_dvd {K : ℕ} (hK : 0 < K) (k' : Fin K) (m : ℤ) :
    k' = ⟨m.natMod K, Int.natMod_lt hK.ne'⟩ ↔ (K : ℤ) ∣ (k' : ℤ) - m := by
  have hnonneg2 : 0 ≤ m % (K : ℤ) :=
    Int.emod_nonneg _ (Int.natCast_ne_zero.mpr hK.ne')
  have hk_emod : (k' : ℤ) % (K : ℤ) = (k' : ℤ) :=
    Int.emod_eq_of_lt (Int.natCast_nonneg _) (Int.ofNat_lt.mpr k'.isLt)
  rw [Fin.ext_iff]
  dsimp only [Int.natMod]
  constructor
  · intro h
    have hcast : (((k' : ℕ) : ℤ)) = ((m % (K : ℤ)).toNat : ℤ) := by exact_mod_cast h
    rw [Int.toNat_of_nonneg hnonneg2, ← hk_emod] at hcast
    exact Int.dvd_iff_emod_eq_zero.mpr (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hcast)
  · intro hdvd
    have heq : (k' : ℤ) % (K : ℤ) = m % (K : ℤ) :=
      Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.dvd_iff_emod_eq_zero.mp hdvd)
    rw [hk_emod] at heq
    have htoNat := congrArg Int.toNat heq
    simpa [Int.toNat_natCast] using htoNat

private lemma boundaryCircle_eq_of_dvd {K : ℕ} (hK : 0 < K) (α : ℝ) {a b : ℤ}
    (h : (K : ℤ) ∣ a - b) :
    boundaryCircle K α a = boundaryCircle K α b := by
  obtain ⟨q, hq⟩ := h
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [boundaryCircle_def, boundaryCircle_def, Circle.exp_eq_exp]
  refine ⟨q, ?_⟩
  have hq' : (a : ℝ) - (b : ℝ) = (K : ℝ) * (q : ℝ) := by exact_mod_cast hq
  rw [boundaryAngle_def, boundaryAngle_def, phaseStep_def]
  have hdiff : ((a : ℝ) - 1 / 2) * (2 * Real.pi / K) -
      ((b : ℝ) - 1 / 2) * (2 * Real.pi / K) = (q : ℝ) * (2 * Real.pi) := by
    calc
      ((a : ℝ) - 1 / 2) * (2 * Real.pi / K) - ((b : ℝ) - 1 / 2) * (2 * Real.pi / K)
        = ((a : ℝ) - (b : ℝ)) * (2 * Real.pi / K) := by ring
      _ = ((K : ℝ) * (q : ℝ)) * (2 * Real.pi / K) := by rw [hq']
      _ = (q : ℝ) * (2 * Real.pi) := by field_simp
  linarith

private lemma leftStepIdx_add_int_mul_two_pi {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) (m : ℤ) :
    leftStepIdx K α (ϕ + (m : ℝ) * (2 * Real.pi)) = leftStepIdx K α ϕ + m * (K : ℤ) := by
  have hω : phaseStep K ≠ 0 := (phaseStep_pos hK).ne'
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [leftStepIdx_def, leftStepIdx_def]
  have hdiv : (ϕ + (m : ℝ) * (2 * Real.pi) - α) / phaseStep K - 1 / 2 =
      ((ϕ - α) / phaseStep K - 1 / 2) + ((m * (K : ℤ) : ℤ) : ℝ) := by
    rw [phaseStep_def]
    push_cast
    field_simp
    ring
  rw [hdiv, Int.ceil_add_intCast]

private lemma cos_add_int_mul_phaseStep_lt_or_eq {K : ℕ} (hK : 2 ≤ K) {δ : ℝ}
    (hδ_lo : -Real.pi / K ≤ δ) (hδ_hi : δ ≤ Real.pi / K) (r : ℤ) (hr : ¬ (K : ℤ) ∣ r) :
    ∃ s m : ℤ, r = s + m * (K : ℤ) ∧ s ≠ 0 ∧
      Real.cos (δ + (r : ℝ) * phaseStep K) = Real.cos (δ + (s : ℝ) * phaseStep K) ∧
      |δ + (s : ℝ) * phaseStep K| ≤ Real.pi ∧
      Real.pi / K ≤ |δ + (s : ℝ) * phaseStep K| ∧
      (|δ + (s : ℝ) * phaseStep K| = Real.pi / K ↔
        (s = 1 ∧ δ = -Real.pi / K) ∨ (s = -1 ∧ δ = Real.pi / K)) := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  rw [neg_div] at hδ_lo
  set u := δ + (r : ℝ) * phaseStep K
  set m : ℤ := ⌊(u + Real.pi) / (2 * Real.pi)⌋
  set s : ℤ := r - m * (K : ℤ)
  set y := δ + (s : ℝ) * phaseStep K
  have hrs : r = s + m * (K : ℤ) := by ring
  have hs_ne : s ≠ 0 := by
    intro hs0
    apply hr
    exact ⟨m, by linarith⟩
  have hy_eq : y = u - (m : ℝ) * (2 * Real.pi) := by
    simp only [y, u, s]
    rw [phaseStep_def]
    push_cast
    field_simp
    ring
  have hcos : Real.cos u = Real.cos y := by
    have hu : u = y + (m : ℝ) * (2 * Real.pi) := by linarith
    rw [hu]
    exact cos_add_int_mul_two_pi y m
  have hm_le : (m : ℝ) ≤ (u + Real.pi) / (2 * Real.pi) := Int.floor_le _
  have hm_lt : (u + Real.pi) / (2 * Real.pi) < (m : ℝ) + 1 := Int.lt_floor_add_one _
  have h2pi : (0 : ℝ) < 2 * Real.pi := Real.two_pi_pos
  have hy_lo : -Real.pi ≤ y := by
    have hmul : (m : ℝ) * (2 * Real.pi) ≤ u + Real.pi := (le_div_iff₀ h2pi).mp hm_le
    linarith
  have hy_hi : y < Real.pi := by
    have hmul : u + Real.pi < ((m : ℝ) + 1) * (2 * Real.pi) := (div_lt_iff₀ h2pi).mp hm_lt
    linarith
  have hy_abs : |y| ≤ Real.pi := abs_le.mpr ⟨hy_lo, hy_hi.le⟩
  have hpiK_pos : 0 < Real.pi / K := div_pos Real.pi_pos hKreal
  have hω_eq : phaseStep K = 2 * (Real.pi / K) := by
    rw [phaseStep_def]
    ring
  have hy_lower : Real.pi / K ≤ |y| ∧
      (|y| = Real.pi / K ↔ (s = 1 ∧ δ = -Real.pi / K) ∨ (s = -1 ∧ δ = Real.pi / K)) := by
    rcases Int.lt_or_lt_of_ne hs_ne with hs_neg | hs_pos
    · have hs_le : (s : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hs_neg
      have hy_nonpos : y ≤ -(Real.pi / K) := by
        rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hω_eq]
        nlinarith [hpiK_pos]
      have hy_lt0 : y < 0 := lt_of_le_of_lt hy_nonpos (neg_lt_zero.mpr hpiK_pos)
      rw [abs_of_neg hy_lt0]
      refine ⟨by linarith, ?_⟩
      constructor
      · intro heq
        have hs_gt : -2 < s := by
          by_contra hs_le2
          push Not at hs_le2
          have hs_real : (s : ℝ) ≤ -2 := by exact_mod_cast hs_le2
          have hy_le3 : y ≤ -3 * (Real.pi / K) := by
            rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hω_eq]
            nlinarith [hpiK_pos]
          linarith
        have hs_eq : s = -1 := by omega
        refine Or.inr ⟨hs_eq, ?_⟩
        rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hs_eq, Int.cast_neg, Int.cast_one,
          hω_eq] at heq
        linarith
      · rintro (⟨hs1, _⟩ | ⟨hs1, hδ⟩)
        · omega
        · rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hs1, hδ, Int.cast_neg, Int.cast_one,
            hω_eq]
          ring
    · have hs_ge : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hs_pos
      have hy_ge : Real.pi / K ≤ y := by
        rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hω_eq]
        nlinarith [hpiK_pos]
      have hy_pos : 0 < y := lt_of_lt_of_le hpiK_pos hy_ge
      rw [abs_of_pos hy_pos]
      refine ⟨hy_ge, ?_⟩
      constructor
      · intro heq
        have hs_lt2 : s < 2 := by
          by_contra hs_ge2
          push Not at hs_ge2
          have hs_real : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
          have hy_ge3 : 3 * (Real.pi / K) ≤ y := by
            rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hω_eq]
            nlinarith [hpiK_pos]
          linarith
        have hs_eq : s = 1 := by omega
        refine Or.inl ⟨hs_eq, ?_⟩
        rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hs_eq, Int.cast_one, hω_eq] at heq
        rw [neg_div]
        linarith
      · rintro (⟨hs1, hδ⟩ | ⟨hs1, _⟩)
        · rw [show y = δ + (s : ℝ) * phaseStep K from rfl, hs1, hδ, Int.cast_one, hω_eq,
            neg_div]
          ring
        · omega
  exact ⟨s, m, hrs, hs_ne, hcos, hy_abs, hy_lower.1, hy_lower.2⟩

/-- Strict cosine maximization on the open slice $(-\pi/K, \pi/K)$ (Proposition 1 core bound). -/
theorem cos_discretePhase_strict_max_of_mem_Ioo {K : ℕ} (hK : 2 ≤ K) {k₀ : Fin K}
    {α ψ : ℝ} {m : ℤ}
    (hδ : discretePhase K k₀ + α - ψ - m * (2 * Real.pi) ∈
      Set.Ioo (-Real.pi / K) (Real.pi / K))
    {k' : Fin K} (hk' : k' ≠ k₀) :
    Real.cos (discretePhase K k' + α - ψ) < Real.cos (discretePhase K k₀ + α - ψ) := by
  set δ := discretePhase K k₀ + α - ψ - (m : ℝ) * (2 * Real.pi)
  have hcos0 : Real.cos (discretePhase K k₀ + α - ψ) = Real.cos δ := by
    have h0 : discretePhase K k₀ + α - ψ = δ + (m : ℝ) * (2 * Real.pi) := by ring
    rw [h0]
    exact cos_add_int_mul_two_pi δ m
  set r : ℤ := (k' : ℤ) - (k₀ : ℤ)
  have hcos' : Real.cos (discretePhase K k' + α - ψ) = Real.cos (δ + (r : ℝ) * phaseStep K) := by
    have h' : discretePhase K k' + α - ψ =
        (δ + (r : ℝ) * phaseStep K) + (m : ℝ) * (2 * Real.pi) := by
      simp only [δ, r]
      rw [discretePhase_def, discretePhase_def]
      push_cast
      ring
    rw [h']
    exact cos_add_int_mul_two_pi _ m
  have hr_ne : r ≠ 0 := by
    intro h0
    apply hk'
    apply Fin.ext
    omega
  have hr_ndvd : ¬ (K : ℤ) ∣ r := by
    rintro ⟨q, hq⟩
    have hk'_lt : (k' : ℤ) < K := Int.ofNat_lt.mpr k'.isLt
    have hk₀_lt : (k₀ : ℤ) < K := Int.ofNat_lt.mpr k₀.isLt
    have hk'_ge : (0 : ℤ) ≤ k' := Int.natCast_nonneg _
    have hk₀_ge : (0 : ℤ) ≤ k₀ := Int.natCast_nonneg _
    have hq0 : q = 0 := by nlinarith
    rw [hq0, mul_zero] at hq
    exact hr_ne hq
  obtain ⟨s, _, _, _, hcos_s, hy_le, hy_ge, _⟩ :=
    cos_add_int_mul_phaseStep_lt_or_eq hK hδ.1.le hδ.2.le r hr_ndvd
  have hδ_abs : |δ| < Real.pi / K := by
    rw [abs_lt]
    have h1 := hδ.1
    rw [neg_div] at h1
    exact ⟨h1, hδ.2⟩
  rw [hcos0, hcos', hcos_s, ← Real.cos_abs δ, ← Real.cos_abs (δ + (s : ℝ) * phaseStep K)]
  exact Real.cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg δ) hy_le (lt_of_lt_of_le hδ_abs hy_ge)

/-- On the open arc between boundaries $k_0$ and $k_0 + 1$, `leftPhaseIdx` equals
$k_0 \bmod K$. -/
theorem leftPhaseIdx_eq_of_mem_openArc {K : ℕ} (hK : 2 ≤ K) {α ψ : ℝ} {k₀ : ℤ}
    (hμ : unitCirclePhasor ψ ∈
      openArc (boundaryCircle K α k₀) (boundaryCircle K α (k₀ + 1))) :
    leftPhaseIdx K (by omega) α ψ = ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩ := by
  have hKpos : 0 < K := by omega
  rw [unitCirclePhasor_def, mem_openArc_boundary_iff hK α k₀ ψ] at hμ
  obtain ⟨m, hm1, hm2⟩ := hμ
  rw [neg_div] at hm1
  have hω : phaseStep K = 2 * Real.pi / K := phaseStep_def K
  have h1 : boundaryAngle K α k₀ < ψ - (m : ℝ) * (2 * Real.pi) := by
    rw [boundaryAngle_def, hω]
    rw [hω] at hm1
    have : Real.pi / K = (1 / 2 : ℝ) * (2 * Real.pi / K) := by ring
    linarith
  have h2 : ψ - (m : ℝ) * (2 * Real.pi) ≤ boundaryAngle K α (k₀ + 1) := by
    rw [boundaryAngle_def, hω]
    rw [hω] at hm2
    push_cast
    have : Real.pi / K = (1 / 2 : ℝ) * (2 * Real.pi / K) := by ring
    linarith
  have hleft_sub : leftStepIdx K α (ψ - (m : ℝ) * (2 * Real.pi)) = k₀ :=
    leftStepIdx_eq_of_mem_Ioc hKpos α k₀ h1 h2
  have hleft : leftStepIdx K α ψ = k₀ + m * (K : ℤ) := by
    have hψ : ψ = (ψ - (m : ℝ) * (2 * Real.pi)) + (m : ℝ) * (2 * Real.pi) := by ring
    conv_lhs => rw [hψ]
    rw [leftStepIdx_add_int_mul_two_pi hKpos, hleft_sub]
  apply Fin.ext
  rw [leftPhaseIdx_def]
  dsimp only
  rw [hleft, natMod_add_mul]

/-- Proposition 1: when $\mu = e^{j\psi}$ lies in `openArc (s_{n,k₀} : s_{n,k₀+1})`,
$k^* = k_0 \bmod K$ strictly maximizes $\cos(\theta_n + \alpha_n - \psi)$ and equals
`leftPhaseIdx`. -/
theorem prop1_unique_cos_max {K : ℕ} (hK : 2 ≤ K) {α ψ : ℝ} {k₀ : ℤ}
    (hμ : unitCirclePhasor ψ ∈
      openArc (boundaryCircle K α k₀) (boundaryCircle K α (k₀ + 1))) :
    (∀ k' : Fin K, k' ≠ ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩ →
      Real.cos (discretePhase K k' + α - ψ) <
        Real.cos (discretePhase K ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩ + α - ψ)) ∧
      (⟨k₀.natMod K, Int.natMod_lt (by omega)⟩ : Fin K) = leftPhaseIdx K (by omega) α ψ := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hμ' := hμ
  rw [unitCirclePhasor_def, mem_openArc_boundary_iff hK α k₀ ψ] at hμ'
  obtain ⟨m, hm1, hm2⟩ := hμ'
  rw [neg_div] at hm1
  set kStar : Fin K := ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩
  have hkStar_phase : discretePhase K kStar =
      (k₀ : ℝ) * phaseStep K - ((k₀ / (K : ℤ) : ℤ) : ℝ) * (2 * Real.pi) := by
    rw [discretePhase_def]
    have hcast : ((kStar : ℕ) : ℝ) = (k₀ : ℝ) - ((k₀ / (K : ℤ) : ℤ) : ℝ) * (K : ℝ) := by
      exact_mod_cast int_cast_natMod_sub K hKpos k₀
    rw [hcast, phaseStep_def]
    field_simp
  set q : ℤ := -(m + k₀ / (K : ℤ))
  have hδ : discretePhase K kStar + α - ψ - (q : ℝ) * (2 * Real.pi) ∈
      Set.Ioo (-Real.pi / K) (Real.pi / K) := by
    have heq : discretePhase K kStar + α - ψ - (q : ℝ) * (2 * Real.pi) =
        -(ψ - (α + (k₀ : ℝ) * phaseStep K + (m : ℝ) * (2 * Real.pi))) := by
      rw [hkStar_phase]
      simp only [q]
      push_cast
      ring
    rw [heq, Set.mem_Ioo, neg_div]
    exact ⟨by linarith, by linarith⟩
  refine ⟨fun k' hk' ↦ cos_discretePhase_strict_max_of_mem_Ioo hK hδ hk', ?_⟩
  exact (leftPhaseIdx_eq_of_mem_openArc hK hμ).symm

/-- Combining `lemma_necessity` and `prop1_unique_cos_max`: an optimal discrete phase lying in an
open arc around $s_{n,k_0}$ must equal $k_0 \bmod K$. -/
theorem optimal_eq_of_mem_openArc {N K : ℕ} (hK : 2 ≤ K) {h₀ : ℂ} {h : Fin N → ℂ}
    {k : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h k)
    (hg : receivedGain h₀ h (configPhases K k) ≠ 0) {n : Fin N} (hn : h n ≠ 0) {k₀ : ℤ}
    (hμ : optUnitDirCircle (receivedGain h₀ h (configPhases K k)) hg ∈
      openArc (boundaryCircle K (chanPhase h n) k₀)
        (boundaryCircle K (chanPhase h n) (k₀ + 1))) :
    k n = ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩ := by
  set g := receivedGain h₀ h (configPhases K k)
  rw [optUnitDirCircle_eq_unitCirclePhasor g hg] at hμ
  obtain ⟨hstrict, _⟩ := prop1_unique_cos_max hK hμ
  by_contra hne
  have hlt := hstrict (k n) hne
  have hle := lemma_necessity hk hg hn ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩
  linarith

/-! ### Boundary Tie Analysis, No-Boundary Theorem, and Arc Partition -/

/-- When $\mu$ lands on the boundary point $s_{n, k_0}$, the cosine objective has exactly two
maximizers $k_1 = k_0 \bmod K$ and $k_2 = (k_0 - 1) \bmod K$, achieving $\cos(\pi/K)$ with
opposite sines $\pm\sin(\pi/K)$. -/
theorem boundary_two_cos_maximizers {K : ℕ} (hK : 2 ≤ K) {α ψ : ℝ} {k₀ : ℤ}
    (hψ : unitCirclePhasor ψ = boundaryCircle K α k₀) :
    let k₁ : Fin K := ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩
    let k₂ : Fin K := ⟨(k₀ - 1).natMod K, Int.natMod_lt (by omega)⟩
    k₁ ≠ k₂ ∧
      Real.cos (discretePhase K k₁ + α - ψ) = Real.cos (Real.pi / K) ∧
      Real.cos (discretePhase K k₂ + α - ψ) = Real.cos (Real.pi / K) ∧
      Real.sin (discretePhase K k₁ + α - ψ) = Real.sin (Real.pi / K) ∧
      0 < Real.sin (Real.pi / K) ∧
      Real.sin (discretePhase K k₂ + α - ψ) = -Real.sin (Real.pi / K) ∧
      Real.sin (discretePhase K k₂ + α - ψ) < 0 ∧
      (∀ k' : Fin K, Real.cos (discretePhase K k' + α - ψ) ≤ Real.cos (Real.pi / K)) ∧
      (∀ k' : Fin K,
        (∀ j : Fin K,
          Real.cos (discretePhase K j + α - ψ) ≤ Real.cos (discretePhase K k' + α - ψ)) ↔
          k' = k₁ ∨ k' = k₂) := by
  have hKpos : 0 < K := by omega
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hKpos.ne'
  have hKreal : (0 : ℝ) < K := Nat.cast_pos.mpr hKpos
  rw [unitCirclePhasor_def, boundaryCircle_def, Circle.exp_eq_exp] at hψ
  obtain ⟨m₀, hm₀⟩ := hψ
  set k₁ : Fin K := ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩
  set k₂ : Fin K := ⟨(k₀ - 1).natMod K, Int.natMod_lt (by omega)⟩
  have hangle_eq : ∀ k' : Fin K,
      discretePhase K k' + α - ψ =
        Real.pi / K + (((k' : ℤ) - k₀ : ℤ) : ℝ) * phaseStep K +
          ((-m₀ : ℤ) : ℝ) * (2 * Real.pi) := by
    intro k'
    rw [hm₀, boundaryAngle_def, discretePhase_def, phaseStep_def]
    push_cast
    field_simp
    ring
  have hcos_eq : ∀ k' : Fin K,
      Real.cos (discretePhase K k' + α - ψ) =
        Real.cos (Real.pi / K + (((k' : ℤ) - k₀ : ℤ) : ℝ) * phaseStep K) := by
    intro k'
    rw [hangle_eq k']
    exact cos_add_int_mul_two_pi _ (-m₀)
  have hsin_eq : ∀ k' : Fin K,
      Real.sin (discretePhase K k' + α - ψ) =
        Real.sin (Real.pi / K + (((k' : ℤ) - k₀ : ℤ) : ℝ) * phaseStep K) := by
    intro k'
    rw [hangle_eq k']
    exact sin_add_int_mul_two_pi _ (-m₀)
  have hk₁_diff : ((k₁ : ℤ) - k₀) = -(k₀ / (K : ℤ)) * (K : ℤ) := by
    have h1 := int_cast_natMod_sub K hKpos k₀
    change (k₁ : ℤ) = k₀ - (k₀ / (K : ℤ)) * (K : ℤ) at h1
    linarith
  have hk₂_diff : ((k₂ : ℤ) - k₀) = -1 - ((k₀ - 1) / (K : ℤ)) * (K : ℤ) := by
    have h2 := int_cast_natMod_sub K hKpos (k₀ - 1)
    change (k₂ : ℤ) = (k₀ - 1) - ((k₀ - 1) / (K : ℤ)) * (K : ℤ) at h2
    linarith
  have hcos1 : Real.cos (discretePhase K k₁ + α - ψ) = Real.cos (Real.pi / K) := by
    rw [hcos_eq k₁, hk₁_diff]
    have hexpr : Real.pi / K + ((-(k₀ / (K : ℤ)) * (K : ℤ) : ℤ) : ℝ) * phaseStep K =
        Real.pi / K + ((-(k₀ / (K : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [phaseStep_def]
      push_cast
      field_simp
    rw [hexpr]
    exact cos_add_int_mul_two_pi _ _
  have hsin1 : Real.sin (discretePhase K k₁ + α - ψ) = Real.sin (Real.pi / K) := by
    rw [hsin_eq k₁, hk₁_diff]
    have hexpr : Real.pi / K + ((-(k₀ / (K : ℤ)) * (K : ℤ) : ℤ) : ℝ) * phaseStep K =
        Real.pi / K + ((-(k₀ / (K : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [phaseStep_def]
      push_cast
      field_simp
    rw [hexpr]
    exact sin_add_int_mul_two_pi _ _
  have hcos2 : Real.cos (discretePhase K k₂ + α - ψ) = Real.cos (Real.pi / K) := by
    rw [hcos_eq k₂, hk₂_diff]
    have hexpr : Real.pi / K + ((-1 - ((k₀ - 1) / (K : ℤ)) * (K : ℤ) : ℤ) : ℝ) * phaseStep K =
        -Real.pi / K + ((-((k₀ - 1) / (K : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [phaseStep_def]
      push_cast
      field_simp
      ring
    rw [hexpr, cos_add_int_mul_two_pi, neg_div, Real.cos_neg]
  have hsin2 : Real.sin (discretePhase K k₂ + α - ψ) = -Real.sin (Real.pi / K) := by
    rw [hsin_eq k₂, hk₂_diff]
    have hexpr : Real.pi / K + ((-1 - ((k₀ - 1) / (K : ℤ)) * (K : ℤ) : ℤ) : ℝ) * phaseStep K =
        -Real.pi / K + ((-((k₀ - 1) / (K : ℤ)) : ℤ) : ℝ) * (2 * Real.pi) := by
      rw [phaseStep_def]
      push_cast
      field_simp
      ring
    rw [hexpr, sin_add_int_mul_two_pi, neg_div, Real.sin_neg]
  have hsin_pos : 0 < Real.sin (Real.pi / K) := by
    have hlt_pi : Real.pi / K < Real.pi := by
      rw [div_lt_iff₀ hKreal]
      have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
      nlinarith [Real.pi_pos]
    exact Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos hKreal) hlt_pi
  have hsin2_neg : Real.sin (discretePhase K k₂ + α - ψ) < 0 := by
    rw [hsin2]
    exact neg_lt_zero.mpr hsin_pos
  have hne : k₁ ≠ k₂ := by
    intro heq
    have hdvd1 : (K : ℤ) ∣ (k₁ : ℤ) - k₀ := ⟨-(k₀ / (K : ℤ)), by linarith⟩
    have hdvd2 : (K : ℤ) ∣ (k₁ : ℤ) - (k₀ - 1) := (fin_eq_natMod_iff_dvd hKpos k₁ (k₀ - 1)).mp heq
    have hdvd_one : (K : ℤ) ∣ 1 := by
      have hsub : ((k₁ : ℤ) - (k₀ - 1)) - ((k₁ : ℤ) - k₀) = 1 := by ring
      rw [← hsub]
      exact dvd_sub hdvd2 hdvd1
    have hle1 : (K : ℤ) ≤ 1 := Int.le_of_dvd one_pos hdvd_one
    omega
  have hpiK_nonneg : 0 ≤ Real.pi / K := (div_pos Real.pi_pos hKreal).le
  have hpiK_lo : -Real.pi / K ≤ Real.pi / K := by
    rw [neg_div]
    linarith [hpiK_nonneg]
  have hle_all :
      ∀ k' : Fin K, Real.cos (discretePhase K k' + α - ψ) ≤ Real.cos (Real.pi / K) := by
    intro k'
    by_cases hk1 : k' = k₁
    · rw [hk1, hcos1]
    · have hr_ndvd : ¬ (K : ℤ) ∣ ((k' : ℤ) - k₀) := fun hdvd ↦
        hk1 ((fin_eq_natMod_iff_dvd hKpos k' k₀).mpr hdvd)
      obtain ⟨s, _, _, _, hcos_s, hy_le, hy_ge, _⟩ :=
        cos_add_int_mul_phaseStep_lt_or_eq hK hpiK_lo le_rfl ((k' : ℤ) - k₀) hr_ndvd
      rw [hcos_eq k', hcos_s, ← Real.cos_abs (Real.pi / K + (s : ℝ) * phaseStep K)]
      exact Real.cos_le_cos_of_nonneg_of_le_pi hpiK_nonneg hy_le hy_ge
  have hlt_other : ∀ k' : Fin K, k' ≠ k₁ → k' ≠ k₂ →
      Real.cos (discretePhase K k' + α - ψ) < Real.cos (Real.pi / K) := by
    intro k' hk1 hk2
    have hr_ndvd : ¬ (K : ℤ) ∣ ((k' : ℤ) - k₀) := fun hdvd ↦
      hk1 ((fin_eq_natMod_iff_dvd hKpos k' k₀).mpr hdvd)
    have hr1_ndvd : ¬ (K : ℤ) ∣ ((k' : ℤ) - (k₀ - 1)) := fun hdvd ↦
      hk2 ((fin_eq_natMod_iff_dvd hKpos k' (k₀ - 1)).mpr hdvd)
    obtain ⟨s, m, hrs, _, hcos_s, hy_le, hy_ge, hy_eq⟩ :=
      cos_add_int_mul_phaseStep_lt_or_eq hK hpiK_lo le_rfl ((k' : ℤ) - k₀) hr_ndvd
    have hs_ne_neg1 : s ≠ -1 := by
      intro hs1
      apply hr1_ndvd
      refine ⟨m, ?_⟩
      linarith
    have hnot_eq : |Real.pi / K + (s : ℝ) * phaseStep K| ≠ Real.pi / K := by
      intro heq
      rcases hy_eq.mp heq with ⟨_, hneg⟩ | ⟨hs1, _⟩
      · have hpos : 0 < Real.pi / K := div_pos Real.pi_pos hKreal
        rw [neg_div] at hneg
        linarith
      · exact hs_ne_neg1 hs1
    have hlt_abs : Real.pi / K < |Real.pi / K + (s : ℝ) * phaseStep K| :=
      lt_of_le_of_ne hy_ge hnot_eq.symm
    rw [hcos_eq k', hcos_s, ← Real.cos_abs (Real.pi / K + (s : ℝ) * phaseStep K)]
    exact Real.cos_lt_cos_of_nonneg_of_le_pi hpiK_nonneg hy_le hlt_abs
  refine ⟨hne, hcos1, hcos2, hsin1, hsin_pos, hsin2, hsin2_neg, hle_all, fun k' ↦ ?_⟩
  constructor
  · intro hmax
    by_contra hnot
    push Not at hnot
    have hlt := hlt_other k' hnot.1 hnot.2
    have hle := hmax k₁
    rw [hcos1] at hle
    linarith
  · rintro (rfl | rfl) j
    · rw [hcos1]; exact hle_all j
    · rw [hcos2]; exact hle_all j

/-- No-boundary theorem: for $K \ge 2$ and an optimal phase configuration with $g \ne 0$, whenever
$h_n \ne 0$ the optimal direction $\mu = g/|g|$ cannot lie on any boundary point $s_{n, k_0}$. -/
theorem optimal_mu_ne_boundary {N K : ℕ} (hK : 2 ≤ K) {h₀ : ℂ} {h : Fin N → ℂ}
    {k : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h k)
    (hg : receivedGain h₀ h (configPhases K k) ≠ 0) {n : Fin N} (hn : h n ≠ 0) (k₀ : ℤ) :
    optUnitDirCircle (receivedGain h₀ h (configPhases K k)) hg ≠
      boundaryCircle K (chanPhase h n) k₀ := by
  intro heq
  set g := receivedGain h₀ h (configPhases K k)
  set ψ := optUnitPhase g
  have hψ : unitCirclePhasor ψ = boundaryCircle K (chanPhase h n) k₀ := by
    rwa [← optUnitDirCircle_eq_unitCirclePhasor g hg]
  obtain ⟨hne, hcos1, hcos2, hsin1, hsin_pos, hsin2, _, _, hmax_iff⟩ :=
    boundary_two_cos_maximizers hK hψ
  set k₁ : Fin K := ⟨k₀.natMod K, Int.natMod_lt (by omega)⟩
  set k₂ : Fin K := ⟨(k₀ - 1).natMod K, Int.natMod_lt (by omega)⟩
  have hkn_mem : k n = k₁ ∨ k n = k₂ :=
    (hmax_iff (k n)).mp fun j ↦ lemma_necessity hk hg hn j
  set k_alt : Fin K := if k n = k₁ then k₂ else k₁
  have hcos_eq : Real.cos (discretePhase K k_alt + chanPhase h n - ψ) =
      Real.cos (discretePhase K (k n) + chanPhase h n - ψ) := by
    rcases hkn_mem with h1 | h2
    · simp only [k_alt, h1, ↓reduceIte, hcos1, hcos2]
    · have h21 : k n ≠ k₁ := by rw [h2]; exact hne.symm
      dsimp only [k_alt]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h21), h2, hcos1, hcos2]
  have hsin_ne : Real.sin (discretePhase K k_alt + chanPhase h n - ψ) -
      Real.sin (discretePhase K (k n) + chanPhase h n - ψ) ≠ 0 := by
    rcases hkn_mem with h1 | h2
    · simp only [k_alt, h1, ↓reduceIte, hsin1, hsin2]
      linarith
    · have h21 : k n ≠ k₁ := by rw [h2]; exact hne.symm
      dsimp only [k_alt]
      rw [ite_eq_right_iff.mpr (fun h ↦ absurd h h21), h2, hsin1, hsin2]
      linarith
  set k_new := Function.update k n k_alt
  set g' := receivedGain h₀ h (configPhases K k_new)
  have hmul_g : g * unitPhasor (-ψ) = (‖g‖ : ℂ) := receivedGain_mul_conj_optUnitPhase h₀ h _
  have hre_g' : (g' * unitPhasor (-ψ)).re = ‖g‖ := by
    have hdiff := receivedGain_update_mul_conj_re h₀ h k n k_alt ψ
    rw [hcos_eq, sub_self, mul_zero, sub_eq_zero] at hdiff
    rw [hdiff, hmul_g, Complex.ofReal_re]
  have him_g' : (g' * unitPhasor (-ψ)).im ≠ 0 := by
    have hdiff := receivedGain_update_mul_conj_im h₀ h k n k_alt ψ
    have him_g : (g * unitPhasor (-ψ)).im = 0 := by rw [hmul_g, Complex.ofReal_im]
    rw [him_g, sub_zero] at hdiff
    rw [hdiff]
    exact mul_ne_zero (by rw [chanMag_def]; exact norm_ne_zero_iff.mpr hn) hsin_ne
  have hnorm_g' : ‖g‖ ^ 2 < ‖g'‖ ^ 2 := by
    have hnorm_mul : ‖g'‖ ^ 2 = ‖g' * unitPhasor (-ψ)‖ ^ 2 := by
      rw [norm_mul, norm_unitPhasor, mul_one]
    conv_rhs => rw [hnorm_mul, Complex.sq_norm, Complex.normSq_apply, ← sq, ← sq, hre_g']
    have him_sq : 0 < (g' * unitPhasor (-ψ)).im ^ 2 := sq_pos_iff.mpr him_g'
    linarith
  rw [isOptimalPhaseConfig_def] at hk
  have hopt := hk k_new
  rw [receivedPower_def, receivedPower_def] at hopt
  linarith

/-- Partition of the unit circle into $K$ open arcs and $K$ boundary points ($K \ge 2$). -/
theorem circle_mem_openArc_or_eq_boundary {K : ℕ} (hK : 2 ≤ K) (z : Circle) (α : ℝ) :
    (∃! m : Fin K, z ∈ openArc (boundaryCircle K α m) (boundaryCircle K α (m + 1))) ∨
      (∃ m : Fin K, z = boundaryCircle K α m) := by
  have hKpos : 0 < K := by omega
  set ϕ : ℝ := (z : ℂ).arg
  have hz : Circle.exp ϕ = z := Circle.exp_arg z
  set s : ℤ := leftStepIdx K α ϕ
  have hmem := leftStepIdx_mem_Ico hKpos α ϕ
  change (s : ℝ) * phaseStep K + α - ϕ ∈ Set.Ico (-Real.pi / K) (Real.pi / K) at hmem
  have hlo : -Real.pi / K < ϕ - (α + (s : ℝ) * phaseStep K) := by
    rw [neg_div]
    linarith [hmem.2]
  have hhi : ϕ - (α + (s : ℝ) * phaseStep K) ≤ Real.pi / K := by
    have h1 := hmem.1
    rw [neg_div] at h1
    linarith
  rcases lt_or_eq_of_le hhi with hlt | heq
  · refine Or.inl ?_
    set m : Fin K := ⟨s.natMod K, Int.natMod_lt (by omega)⟩
    have hdvd0 : (K : ℤ) ∣ (m : ℤ) - s :=
      ⟨-(s / (K : ℤ)), by linarith [int_cast_natMod_sub K hKpos s]⟩
    have hdvd1 : (K : ℤ) ∣ ((m : ℤ) + 1) - (s + 1) := by
      simpa [add_sub_add_right_eq_sub] using hdvd0
    have hbc0 : boundaryCircle K α m = boundaryCircle K α s :=
      boundaryCircle_eq_of_dvd hKpos α hdvd0
    have hbc1 : boundaryCircle K α (m + 1) = boundaryCircle K α (s + 1) :=
      boundaryCircle_eq_of_dvd hKpos α hdvd1
    have harc_s : z ∈ openArc (boundaryCircle K α s) (boundaryCircle K α (s + 1)) := by
      rw [← hz, mem_openArc_boundary_iff hK α s ϕ]
      exact ⟨0, by simpa [Set.mem_Ioo] using ⟨hlo, hlt⟩⟩
    have harc_m : z ∈ openArc (boundaryCircle K α m) (boundaryCircle K α (m + 1)) := by
      rwa [hbc0, hbc1]
    refine ⟨m, harc_m, fun m' hm' ↦ ?_⟩
    have hleft_m : leftPhaseIdx K hKpos α ϕ = m := by
      rw [← hz, ← unitCirclePhasor_def] at harc_s
      exact leftPhaseIdx_eq_of_mem_openArc hK harc_s
    have hleft_m' :
        leftPhaseIdx K hKpos α ϕ = ⟨(m' : ℤ).natMod K, Int.natMod_lt (by omega)⟩ := by
      rw [← hz, ← unitCirclePhasor_def] at hm'
      exact leftPhaseIdx_eq_of_mem_openArc hK hm'
    have hm'_eq : (⟨(m' : ℤ).natMod K, Int.natMod_lt (by omega)⟩ : Fin K) = m' :=
      ((fin_eq_natMod_iff_dvd hKpos m' (m' : ℤ)).mpr ⟨0, by simp⟩).symm
    rw [← hleft_m, hleft_m', hm'_eq]
  · refine Or.inr ?_
    set m : Fin K := ⟨(s + 1).natMod K, Int.natMod_lt (by omega)⟩
    have hϕ : ϕ = boundaryAngle K α (s + 1) := by
      rw [boundaryAngle_def, phaseStep_def]
      rw [phaseStep_def] at heq
      push_cast
      have hpi : Real.pi / K = (1 / 2 : ℝ) * (2 * Real.pi / K) := by ring
      linarith
    have hz_eq : z = boundaryCircle K α (s + 1) := by
      rw [← hz, hϕ, boundaryCircle_def]
    have hdvd : (K : ℤ) ∣ (m : ℤ) - (s + 1) :=
      ⟨-((s + 1) / (K : ℤ)), by linarith [int_cast_natMod_sub K hKpos (s + 1)]⟩
    exact ⟨m, by rw [hz_eq, boundaryCircle_eq_of_dvd hKpos α hdvd]⟩

/-- For $K \ge 2$ and an optimal phase configuration with $g \ne 0$, every active phase shift
($h_n \ne 0$) equals `leftPhaseIdx` at $\alpha_n$ and $\angle\mu$. -/
theorem optimal_eq_leftPhaseIdx {N K : ℕ} (hK : 2 ≤ K) {h₀ : ℂ} {h : Fin N → ℂ}
    {k : Fin N → Fin K} (hk : IsOptimalPhaseConfig K h₀ h k)
    (hg : receivedGain h₀ h (configPhases K k) ≠ 0) {n : Fin N} (hn : h n ≠ 0) :
    k n =
      leftPhaseIdx K (by omega) (chanPhase h n)
        (optUnitPhase (receivedGain h₀ h (configPhases K k))) := by
  set g := receivedGain h₀ h (configPhases K k)
  rcases circle_mem_openArc_or_eq_boundary hK (optUnitDirCircle g hg) (chanPhase h n) with
    ⟨m, hm, _⟩ | ⟨m, hm⟩
  · have hkn : k n = ⟨(m : ℤ).natMod K, Int.natMod_lt (by omega)⟩ :=
      optimal_eq_of_mem_openArc hK hk hg hn hm
    rw [optUnitDirCircle_eq_unitCirclePhasor g hg] at hm
    have hleft := leftPhaseIdx_eq_of_mem_openArc hK hm
    exact hkn.trans hleft.symm
  · exact absurd hm (optimal_mu_ne_boundary hK hk hg hn (m : ℤ))

end Papers.arxiv_2311_07686
