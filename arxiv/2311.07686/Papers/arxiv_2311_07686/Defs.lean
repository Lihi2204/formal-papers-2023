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

public import Mathlib.Analysis.SpecialFunctions.Complex.Circle

import Mathlib.Data.Finset.Max

/-!
# Discrete Phase Grid, Optimization Problem, Modulus, and Circular Arcs

Core mathematical definitions and foundational API for Pekcan and Ayanoglu,
"Achieving Optimum Received Power for Discrete-Phase RISs with Elementwise Updates in the Least
Number of Steps" (`arXiv:2311.07686v1`).

## Main declarations

- `phaseStep`, `discretePhase`, `unitPhasor`, `phiSet`, `phiSetAlt`: the $K$-ary discrete phase
  grid $\Phi_K$ and its equivalence on the unit circle.
- `cascadedGain`, `receivedGain`, `receivedPower`, `normalizedGain`, `IsOptimalPhaseConfig`:
  the RIS cascaded channel gain and received-power maximization problem `(P1)`.
- `realMod`, `chanMag`, `chanPhase`: nonnegative modulo arithmetic and polar channel parameters.
- `boundaryAngle`, `boundaryCircle`, `openArc`, `leftStepIdx`, `leftPhaseIdx`: unit-circle
  boundary points $s_{nk}$, open arcs, and left-limit cosine-maximizing discrete phase selection.

## Source correspondence

- `SystemModel.tex` (`\label{sec:signalmodel}`, `\label{eq:P1}`)
- `problem.tex` (`\label{eqn:eqn1}`–`\label{eqn:eqn12}`)

## Source discrepancies

See `Papers/arxiv-2311.07686/README.md` (`## Formalization Notes`) and
`Papers/arxiv-2311.07686/Errata.lean`.
-/

public section
noncomputable section

namespace Papers.arxiv_2311_07686

open Complex Real

/-! ### Discrete Phase Grid -/

/-- The discrete phase step $\omega = 2\pi / K$. -/
def phaseStep (K : ℕ) : ℝ := 2 * Real.pi / K

theorem phaseStep_def (K : ℕ) : phaseStep K = 2 * Real.pi / K := by unfold phaseStep; rfl

lemma phaseStep_pos {K : ℕ} (hK : 0 < K) : 0 < phaseStep K := by
  rw [phaseStep_def]
  positivity

/-- The canonical $0$-based discrete phase $k \omega \in \{0, \omega, \dots, (K-1)\omega\}$. -/
def discretePhase (K : ℕ) (k : Fin K) : ℝ := (k : ℝ) * phaseStep K

theorem discretePhase_def (K : ℕ) (k : Fin K) : discretePhase K k = (k : ℝ) * phaseStep K := by
  unfold discretePhase; rfl

/-- The $1$-based discrete phase $(k+1)\omega \in \{\omega, 2\omega, \dots, K\omega\}$. -/
def discretePhaseOneBased (K : ℕ) (k : Fin K) : ℝ := ((k : ℕ) + 1 : ℝ) * phaseStep K

theorem discretePhaseOneBased_def (K : ℕ) (k : Fin K) :
    discretePhaseOneBased K k = ((k : ℕ) + 1 : ℝ) * phaseStep K := by
  unfold discretePhaseOneBased; rfl

/-- The discrete phase grid $\Phi_K = \{0, \omega, \dots, (K-1)\omega\}$. -/
def phiSet (K : ℕ) : Set ℝ := Set.range (discretePhase K)

theorem phiSet_def (K : ℕ) : phiSet K = Set.range (discretePhase K) := by unfold phiSet; rfl

/-- The $1$-based discrete phase grid $\{\omega, 2\omega, \dots, K\omega\}$. -/
def phiSetAlt (K : ℕ) : Set ℝ := Set.range (discretePhaseOneBased K)

theorem phiSetAlt_def (K : ℕ) : phiSetAlt K = Set.range (discretePhaseOneBased K) := by
  unfold phiSetAlt; rfl

/-- The unit-modulus complex phasor $e^{j\theta}$. -/
def unitPhasor (θ : ℝ) : ℂ := Complex.exp (θ * Complex.I)

theorem unitPhasor_def (θ : ℝ) : unitPhasor θ = Complex.exp (θ * Complex.I) := by
  unfold unitPhasor; rfl

/-- The unit-circle element $\exp(\theta) \in \mathbb{S}^1$. -/
def unitCirclePhasor (θ : ℝ) : Circle := Circle.exp θ

theorem unitCirclePhasor_def (θ : ℝ) : unitCirclePhasor θ = Circle.exp θ := by
  unfold unitCirclePhasor; rfl

@[simp]
lemma coe_unitCirclePhasor (θ : ℝ) : (unitCirclePhasor θ : ℂ) = unitPhasor θ := by
  rw [unitCirclePhasor_def, unitPhasor_def, Circle.coe_exp]

@[simp]
lemma unitPhasor_zero : unitPhasor 0 = 1 := by
  simp [unitPhasor_def]

@[simp]
lemma norm_unitPhasor (θ : ℝ) : ‖unitPhasor θ‖ = 1 := by
  rw [unitPhasor_def]
  exact Complex.norm_exp_ofReal_mul_I θ

lemma unitPhasor_add (θ₁ θ₂ : ℝ) :
    unitPhasor (θ₁ + θ₂) = unitPhasor θ₁ * unitPhasor θ₂ := by
  simp [unitPhasor_def, add_mul, Complex.exp_add]

lemma unitPhasor_neg (θ : ℝ) : unitPhasor (-θ) = star (unitPhasor θ) := by
  rw [Complex.star_def, unitPhasor_def, unitPhasor_def, ← Complex.exp_conj]
  simp

lemma unitPhasor_sub (θ₁ θ₂ : ℝ) :
    unitPhasor (θ₁ - θ₂) = unitPhasor θ₁ / unitPhasor θ₂ := by
  simp [unitPhasor_def, sub_mul, Complex.exp_sub]

@[simp]
lemma unitPhasor_two_pi : unitPhasor (2 * Real.pi) = 1 := by
  rw [← coe_unitCirclePhasor, unitCirclePhasor_def, Circle.exp_two_pi, Circle.coe_one]

lemma unitPhasor_periodic : Function.Periodic unitPhasor (2 * Real.pi) := by
  intro θ
  rw [unitPhasor_add, unitPhasor_two_pi, mul_one]

lemma unitPhasor_add_int_mul_two_pi (θ : ℝ) (m : ℤ) :
    unitPhasor (θ + m * (2 * Real.pi)) = unitPhasor θ := by
  rw [← coe_unitCirclePhasor, ← coe_unitCirclePhasor, unitCirclePhasor_def, unitCirclePhasor_def,
    Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

lemma unitPhasor_mul_phaseStep_nat (K n : ℕ) (hK : 0 < K) :
    unitPhasor ((n : ℝ) * phaseStep K) =
      unitPhasor (discretePhase K ⟨n % K, Nat.mod_lt n hK⟩) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hdiv : (n : ℝ) = ((n / K : ℕ) : ℝ) * (K : ℝ) + ((n % K : ℕ) : ℝ) := by
    rw [← Nat.cast_mul, ← Nat.cast_add, Nat.div_add_mod' n K]
  rw [discretePhase_def]
  calc
    unitPhasor ((n : ℝ) * phaseStep K)
      = unitPhasor ((((n % K : ℕ) : ℝ) * phaseStep K) +
          ((n / K : ℕ) : ℤ) * (2 * Real.pi)) := by
        congr 1
        rw [hdiv, phaseStep_def, Int.cast_natCast]
        field_simp
        ring
    _ = unitPhasor (((n % K : ℕ) : ℝ) * phaseStep K) := unitPhasor_add_int_mul_two_pi _ _

lemma unitPhasor_mul_phaseStep_int (K : ℕ) (m : ℤ) (hK : 0 < K) :
    unitPhasor ((m : ℝ) * phaseStep K) =
      unitPhasor (discretePhase K ⟨m.natMod K, Int.natMod_lt hK.ne'⟩) := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  have hnatMod : ((m.natMod K : ℕ) : ℤ) = m % (K : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg m (Int.natCast_ne_zero.mpr hK.ne'))
  have hdiv : (m : ℝ) = ((m / (K : ℤ) : ℤ) : ℝ) * (K : ℝ) + ((m.natMod K : ℕ) : ℝ) := by
    have h : m / (K : ℤ) * (K : ℤ) + (m.natMod K : ℤ) = m := by
      rw [hnatMod]
      exact Int.ediv_mul_add_emod m (K : ℤ)
    exact_mod_cast h.symm
  rw [discretePhase_def]
  calc
    unitPhasor ((m : ℝ) * phaseStep K)
      = unitPhasor ((((m.natMod K : ℕ) : ℝ) * phaseStep K) +
          (m / (K : ℤ) : ℤ) * (2 * Real.pi)) := by
        congr 1
        rw [hdiv, phaseStep_def]
        field_simp
        ring
    _ = unitPhasor (((m.natMod K : ℕ) : ℝ) * phaseStep K) := unitPhasor_add_int_mul_two_pi _ _

lemma unitPhasor_phiSetAlt_eq_phiSet {K : ℕ} (hK : 0 < K) :
    unitPhasor '' phiSetAlt K = unitPhasor '' phiSet K := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  ext z
  simp only [phiSetAlt_def, phiSet_def, Set.mem_image, Set.mem_range]
  constructor
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    refine ⟨_, ⟨⟨(k + 1) % K, Nat.mod_lt _ hK⟩, rfl⟩, ?_⟩
    rw [discretePhaseOneBased_def, ← Nat.cast_add_one]
    exact (unitPhasor_mul_phaseStep_nat K (k + 1) hK).symm
  · rintro ⟨_, ⟨k, rfl⟩, rfl⟩
    by_cases hk0 : (k : ℕ) = 0
    · refine ⟨_, ⟨⟨K - 1, Nat.sub_lt hK zero_lt_one⟩, rfl⟩, ?_⟩
      have hval : (⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ : Fin K).val = K - 1 := rfl
      rw [discretePhaseOneBased_def, discretePhase_def, hk0, hval, Nat.cast_zero, zero_mul,
        ← Nat.cast_add_one, Nat.sub_add_cancel hK, phaseStep_def, mul_div_cancel₀ _ hKne,
        unitPhasor_two_pi, unitPhasor_zero]
    · refine ⟨_, ⟨⟨(k : ℕ) - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) k.isLt⟩, rfl⟩, ?_⟩
      have hpos : 1 ≤ (k : ℕ) := Nat.one_le_iff_ne_zero.mpr hk0
      rw [discretePhaseOneBased_def, discretePhase_def, ← Nat.cast_add_one,
        Nat.sub_add_cancel hpos]

lemma discretePhase_injective {K : ℕ} (hK : 0 < K) : Function.Injective (discretePhase K) := by
  intro k₁ k₂ h
  have hω : phaseStep K ≠ 0 := (phaseStep_pos hK).ne'
  rw [discretePhase_def, discretePhase_def, mul_left_inj' hω] at h
  exact Fin.ext (Nat.cast_injective h)

lemma discretePhase_nonneg (K : ℕ) (k : Fin K) : 0 ≤ discretePhase K k := by
  rw [discretePhase_def, phaseStep_def]
  positivity

lemma discretePhase_lt_two_pi {K : ℕ} (k : Fin K) : discretePhase K k < 2 * Real.pi := by
  have hK : 0 < K := Fin.pos k
  have hKpos : (0 : ℝ) < K := Nat.cast_pos.mpr hK
  rw [discretePhase_def, phaseStep_def, mul_div_assoc', div_lt_iff₀ hKpos]
  nlinarith [show (k : ℝ) < K from Nat.cast_lt.mpr k.isLt, Real.pi_pos]

lemma unitPhasor_discretePhase_injective {K : ℕ} (hK : 0 < K) :
    Function.Injective (fun k : Fin K ↦ unitPhasor (discretePhase K k)) := by
  intro k₁ k₂ h
  have hcirc : unitCirclePhasor (discretePhase K k₁) = unitCirclePhasor (discretePhase K k₂) := by
    ext
    simpa [coe_unitCirclePhasor] using h
  rw [unitCirclePhasor_def, unitCirclePhasor_def] at hcirc
  have hinj := Circle.exp_injOn_Ico (a := 0) (b := 2 * Real.pi) (by linarith)
  have hmem₁ : discretePhase K k₁ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨discretePhase_nonneg K k₁, discretePhase_lt_two_pi k₁⟩
  have hmem₂ : discretePhase K k₂ ∈ Set.Ico 0 (2 * Real.pi) :=
    ⟨discretePhase_nonneg K k₂, discretePhase_lt_two_pi k₂⟩
  exact discretePhase_injective hK (hinj hmem₁ hmem₂ hcirc)

/-- Phase vector in $\mathbb{R}^N$ corresponding to discrete index choice `k : Fin N → Fin K`. -/
def configPhases {N : ℕ} (K : ℕ) (k : Fin N → Fin K) : Fin N → ℝ :=
  fun n ↦ discretePhase K (k n)

@[simp]
theorem configPhases_apply {N : ℕ} (K : ℕ) (k : Fin N → Fin K) (n : Fin N) :
    configPhases K k n = discretePhase K (k n) := by
  unfold configPhases; rfl

/-! ### Received Gain, Received Power, (P1), and (P2) -/

/-- The cascaded reflection sum $g_c(\boldsymbol{\theta}) = \sum_{n=1}^N h_n e^{j\theta_n}$. -/
def cascadedGain {N : ℕ} (h : Fin N → ℂ) (θ : Fin N → ℝ) : ℂ :=
  ∑ n : Fin N, h n * unitPhasor (θ n)

theorem cascadedGain_def {N : ℕ} (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    cascadedGain h θ = ∑ n : Fin N, h n * unitPhasor (θ n) := by
  unfold cascadedGain; rfl

/-- Total received channel $g(\boldsymbol{\theta}) = h_0 + \sum_{n=1}^N h_n e^{j\theta_n}$. -/
def receivedGain {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) : ℂ :=
  h₀ + cascadedGain h θ

theorem receivedGain_def {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    receivedGain h₀ h θ = h₀ + cascadedGain h θ := by
  unfold receivedGain; rfl

/-- Total received power $f_{\mathrm{rx}}(\boldsymbol{\theta}) = |g(\boldsymbol{\theta})|^2$. -/
def receivedPower {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  ‖receivedGain h₀ h θ‖ ^ 2

theorem receivedPower_def {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    receivedPower h₀ h θ = ‖receivedGain h₀ h θ‖ ^ 2 := by
  unfold receivedPower; rfl

/-- Normalized channel power gain
$f(\boldsymbol{\theta}) = f_{\mathrm{rx}}(\boldsymbol{\theta}) / |h_0|^2$. -/
def normalizedGain {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) : ℝ :=
  receivedPower h₀ h θ / ‖h₀‖ ^ 2

theorem normalizedGain_def {N : ℕ} (h₀ : ℂ) (h : Fin N → ℂ) (θ : Fin N → ℝ) :
    normalizedGain h₀ h θ = receivedPower h₀ h θ / ‖h₀‖ ^ 2 := by
  unfold normalizedGain; rfl

/-- Global optimality of discrete phase indices `k : Fin N → Fin K` for `(P1)`. -/
def IsOptimalPhaseConfig {N : ℕ} (K : ℕ) (h₀ : ℂ) (h : Fin N → ℂ) (k : Fin N → Fin K) : Prop :=
  ∀ k' : Fin N → Fin K,
    receivedPower h₀ h (configPhases K k') ≤ receivedPower h₀ h (configPhases K k)

theorem isOptimalPhaseConfig_def {N : ℕ} (K : ℕ) (h₀ : ℂ) (h : Fin N → ℂ)
    (k : Fin N → Fin K) :
    IsOptimalPhaseConfig K h₀ h k =
      (∀ k' : Fin N → Fin K,
        receivedPower h₀ h (configPhases K k') ≤ receivedPower h₀ h (configPhases K k)) := by
  unfold IsOptimalPhaseConfig; rfl

lemma isOptimalPhaseConfig_iff_normalizedGain {N : ℕ} {K : ℕ} {h₀ : ℂ} (hh₀ : h₀ ≠ 0)
    {h : Fin N → ℂ} {k : Fin N → Fin K} :
    IsOptimalPhaseConfig K h₀ h k ↔
      ∀ k' : Fin N → Fin K,
        normalizedGain h₀ h (configPhases K k') ≤ normalizedGain h₀ h (configPhases K k) := by
  have hpos : 0 < ‖h₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hh₀)
  simp [isOptimalPhaseConfig_def, normalizedGain_def, div_le_div_iff_of_pos_right hpos]

lemma exists_isOptimalPhaseConfig {N : ℕ} {K : ℕ} (hK : 0 < K) (h₀ : ℂ) (h : Fin N → ℂ) :
    ∃ k : Fin N → Fin K, IsOptimalPhaseConfig K h₀ h k := by
  have : Nonempty (Fin K) := ⟨⟨0, hK⟩⟩
  have hne : (Finset.univ : Finset (Fin N → Fin K)).Nonempty := Finset.univ_nonempty
  obtain ⟨k, _, hk⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin N → Fin K))
      (fun k' ↦ receivedPower h₀ h (configPhases K k')) hne
  exact ⟨k, fun k' ↦ hk k' (Finset.mem_univ k')⟩

/-! ### Nonnegative Modulus `realMod`, Polar Channel, Boundary Points, and Arcs -/

/-- Nonnegative remainder $x \bmod p$ for $p > 0$ (`problem.tex` fn. 2). -/
def realMod (p x : ℝ) : ℝ := x - p * ↑⌊x / p⌋

theorem realMod_def (p x : ℝ) : realMod p x = x - p * ↑⌊x / p⌋ := by unfold realMod; rfl

lemma realMod_nonneg {p : ℝ} (hp : 0 < p) (x : ℝ) : 0 ≤ realMod p x := by
  rw [realMod_def]
  have h := Int.floor_le (x / p)
  have hp' : p * ↑⌊x / p⌋ ≤ x := by rwa [← le_div_iff₀' hp]
  linarith

lemma realMod_lt {p : ℝ} (hp : 0 < p) (x : ℝ) : realMod p x < p := by
  rw [realMod_def]
  have h := Int.lt_floor_add_one (x / p)
  have hp' : x < p * (↑⌊x / p⌋ + 1) := by rwa [← div_lt_iff₀' hp]
  linarith

lemma realMod_mem_Ico {p : ℝ} (hp : 0 < p) (x : ℝ) : realMod p x ∈ Set.Ico 0 p :=
  ⟨realMod_nonneg hp x, realMod_lt hp x⟩

lemma realMod_eq_self {p x : ℝ} (hx0 : 0 ≤ x) (hxp : x < p) : realMod p x = x := by
  have hp : 0 < p := lt_of_le_of_lt hx0 hxp
  have hfl : ⌊x / p⌋ = 0 :=
    Int.floor_eq_zero_iff.mpr ⟨div_nonneg hx0 hp.le, (div_lt_one hp).mpr hxp⟩
  simp [realMod_def, hfl]

lemma realMod_add_int_mul {p : ℝ} (hp : 0 < p) (x : ℝ) (m : ℤ) :
    realMod p (x + m * p) = realMod p x := by
  rw [realMod_def, realMod_def]
  have hdiv : (x + (m : ℝ) * p) / p = x / p + (m : ℝ) := by
    field_simp [hp.ne']
  rw [hdiv, Int.floor_add_intCast]
  push_cast
  ring

lemma realMod_sub_int_mul {p : ℝ} (hp : 0 < p) (x : ℝ) (m : ℤ) :
    realMod p (x - m * p) = realMod p x := by
  simpa [sub_eq_add_neg, neg_mul] using realMod_add_int_mul hp x (-m)

@[simp]
lemma realMod_realMod {p : ℝ} (hp : 0 < p) (x : ℝ) : realMod p (realMod p x) = realMod p x :=
  realMod_eq_self (realMod_nonneg hp x) (realMod_lt hp x)

lemma realMod_eq_iff_exists_int {p : ℝ} (hp : 0 < p) (x y : ℝ) :
    realMod p x = realMod p y ↔ ∃ m : ℤ, x - y = m * p := by
  constructor
  · intro h
    refine ⟨⌊x / p⌋ - ⌊y / p⌋, ?_⟩
    rw [realMod_def, realMod_def] at h
    push_cast
    linarith
  · rintro ⟨m, hm⟩
    have hx : x = y + m * p := by linarith
    rw [hx, realMod_add_int_mul hp]

lemma unitPhasor_realMod_two_pi (x : ℝ) :
    unitPhasor (realMod (2 * Real.pi) x) = unitPhasor x := by
  rw [realMod_def, sub_eq_add_neg]
  convert unitPhasor_add_int_mul_two_pi x (-⌊x / (2 * Real.pi)⌋) using 2
  push_cast
  ring

lemma realMod_two_pi_add_mod {K : ℕ} (hK : 0 < K) (x : ℝ) :
    realMod (phaseStep K) (realMod (2 * Real.pi) x) = realMod (phaseStep K) x := by
  have hω : 0 < phaseStep K := phaseStep_pos hK
  rw [realMod_def (2 * Real.pi) x]
  have hm : (2 * Real.pi) * ↑⌊x / (2 * Real.pi)⌋ =
      ((K : ℤ) * ⌊x / (2 * Real.pi)⌋ : ℤ) * phaseStep K := by
    have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
    rw [phaseStep_def]
    push_cast
    field_simp
  rw [hm]
  exact realMod_sub_int_mul hω x ((K : ℤ) * ⌊x / (2 * Real.pi)⌋)

/-- Magnitude $\beta_n = |h_n|$ of channel coefficient $h_n$. -/
def chanMag {N : ℕ} (h : Fin N → ℂ) (n : Fin N) : ℝ := ‖h n‖

theorem chanMag_def {N : ℕ} (h : Fin N → ℂ) (n : Fin N) : chanMag h n = ‖h n‖ := by
  unfold chanMag; rfl

/-- Phase $\alpha_n \in [0, 2\pi)$ of channel coefficient $h_n$. -/
def chanPhase {N : ℕ} (h : Fin N → ℂ) (n : Fin N) : ℝ :=
  realMod (2 * Real.pi) (Complex.arg (h n))

theorem chanPhase_def {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    chanPhase h n = realMod (2 * Real.pi) (Complex.arg (h n)) := by
  unfold chanPhase; rfl

lemma chanPhase_mem_Ico {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    chanPhase h n ∈ Set.Ico 0 (2 * Real.pi) :=
  realMod_mem_Ico Real.two_pi_pos _

lemma chanMag_mul_unitPhasor {N : ℕ} (h : Fin N → ℂ) (n : Fin N) :
    (chanMag h n : ℂ) * unitPhasor (chanPhase h n) = h n := by
  rw [chanMag_def, chanPhase_def, unitPhasor_realMod_two_pi, unitPhasor_def]
  exact Complex.norm_mul_exp_arg_mul_I (h n)

/-- Boundary angle $\alpha + (k - 1/2)\omega$. -/
def boundaryAngle (K : ℕ) (α : ℝ) (k : ℤ) : ℝ :=
  α + ((k : ℝ) - 1 / 2) * phaseStep K

theorem boundaryAngle_def (K : ℕ) (α : ℝ) (k : ℤ) :
    boundaryAngle K α k = α + ((k : ℝ) - 1 / 2) * phaseStep K := by
  unfold boundaryAngle; rfl

/-- Boundary point $s_{nk} = \exp(j(\alpha + (k - 1/2)\omega))$ on `Circle`. -/
def boundaryCircle (K : ℕ) (α : ℝ) (k : ℤ) : Circle :=
  Circle.exp (boundaryAngle K α k)

theorem boundaryCircle_def (K : ℕ) (α : ℝ) (k : ℤ) :
    boundaryCircle K α k = Circle.exp (boundaryAngle K α k) := by
  unfold boundaryCircle; rfl

/-- Boundary point $s_{nk}$ in `ℂ`. -/
def boundaryPhasor (K : ℕ) (α : ℝ) (k : ℤ) : ℂ :=
  unitPhasor (boundaryAngle K α k)

theorem boundaryPhasor_def (K : ℕ) (α : ℝ) (k : ℤ) :
    boundaryPhasor K α k = unitPhasor (boundaryAngle K α k) := by
  unfold boundaryPhasor; rfl

@[simp]
lemma coe_boundaryCircle (K : ℕ) (α : ℝ) (k : ℤ) :
    (boundaryCircle K α k : ℂ) = boundaryPhasor K α k := by
  rw [boundaryCircle_def, boundaryPhasor_def, unitPhasor_def, Circle.coe_exp]

lemma boundaryCircle_add_K (K : ℕ) (α : ℝ) (k : ℤ) (hK : 0 < K) :
    boundaryCircle K α (k + K) = boundaryCircle K α k := by
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [boundaryCircle_def, boundaryCircle_def, Circle.exp_eq_exp]
  refine ⟨1, ?_⟩
  rw [boundaryAngle_def, boundaryAngle_def, phaseStep_def]
  push_cast
  field_simp
  ring

lemma boundaryCircle_ne_succ {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (k : ℤ) :
    boundaryCircle K α k ≠ boundaryCircle K α (k + 1) := by
  rw [boundaryCircle_def, boundaryCircle_def, Ne, Circle.exp_eq_exp]
  rintro ⟨m, hm⟩
  rw [boundaryAngle_def, boundaryAngle_def, phaseStep_def] at hm
  have hKpos : (0 : ℝ) < K := by positivity
  have hm_eq : (m : ℝ) * K = -1 := by
    have hmul : 2 * Real.pi / K = -((m : ℝ) * (2 * Real.pi)) := by
      push_cast at hm
      linarith
    have hpi : 2 * Real.pi ≠ 0 := Real.two_pi_pos.ne'
    field_simp at hmul
    linarith
  have hm_int : m * (K : ℤ) = -1 := by exact_mod_cast hm_eq
  have hKdiv : (K : ℤ) ∣ 1 := ⟨-m, by linarith⟩
  have hK1 : (K : ℤ) ≤ 1 := Int.le_of_dvd one_pos hKdiv
  omega

/-- Open counterclockwise unit circular arc `arc(a : b)` (`problem.tex`). -/
def openArc (a b : Circle) : Set Circle :=
  Circle.path a b '' Set.Ioo (0 : unitInterval) 1

theorem openArc_def (a b : Circle) :
    openArc a b = Circle.path a b '' Set.Ioo (0 : unitInterval) 1 := by
  unfold openArc; rfl

lemma mem_openArc_iff_angleDiff {a b z : Circle} (hab : a ≠ b) :
    z ∈ openArc a b ↔ 0 < Circle.angleDiff a z ∧ Circle.angleDiff a z < Circle.angleDiff a b := by
  have hpos : 0 < Circle.angleDiff a b := Circle.angleDiff_pos hab
  have hlt : Circle.angleDiff a b < 2 * Real.pi := Circle.angleDiff_lt_two_pi a b
  rw [openArc_def]
  constructor
  · rintro ⟨t, ht, rfl⟩
    have ht0 : 0 < (t : ℝ) := ht.1
    have ht1 : (t : ℝ) < 1 := ht.2
    have hline : (Path.segment a.val.arg (a.angleDiff b + a.val.arg)) t =
        a.val.arg + (t : ℝ) * Circle.angleDiff a b := by
      simp [Path.segment_apply, AffineMap.lineMap_apply_module]
      ring
    have hdiff_eq : Circle.angleDiff a (Circle.path a b t) = (t : ℝ) * Circle.angleDiff a b := by
      rw [Circle.path_apply, hline]
      set δ := (t : ℝ) * Circle.angleDiff a b
      have hδ0 : 0 < δ := mul_pos ht0 hpos
      have hδ1 : δ < 2 * Real.pi := lt_trans (mul_lt_of_lt_one_left hpos ht1) hlt
      have harg_a1 : -Real.pi < a.val.arg := Complex.neg_pi_lt_arg a.val
      have harg_a2 : a.val.arg ≤ Real.pi := Complex.arg_le_pi a.val
      by_cases hle : a.val.arg + δ ≤ Real.pi
      · have harg_val : (Circle.exp (a.val.arg + δ)).val.arg = a.val.arg + δ := by
          rw [Circle.coe_exp, Complex.exp_mul_I]
          exact Complex.arg_cos_add_sin_mul_I ⟨by linarith, hle⟩
        rw [Circle.angleDiff, harg_val, ite_eq_left_iff.mpr (fun h ↦ absurd (by linarith) h)]
        ring
      · have hgt : Real.pi < a.val.arg + δ := lt_of_not_ge hle
        have hshift1 : -Real.pi < a.val.arg + δ - 2 * Real.pi := by linarith
        have hshift2 : a.val.arg + δ - 2 * Real.pi ≤ Real.pi := by linarith
        have hexp : Circle.exp (a.val.arg + δ) = Circle.exp (a.val.arg + δ - 2 * Real.pi) :=
          (Circle.exp_sub_two_pi _).symm
        have harg_val : (Circle.exp (a.val.arg + δ)).val.arg = a.val.arg + δ - 2 * Real.pi := by
          rw [hexp, Circle.coe_exp, Complex.exp_mul_I]
          exact Complex.arg_cos_add_sin_mul_I ⟨hshift1, hshift2⟩
        have hnot : ¬ (a.val.arg ≤ a.val.arg + δ - 2 * Real.pi) := by linarith
        rw [Circle.angleDiff, harg_val, ite_eq_right_iff.mpr (fun h ↦ absurd h hnot)]
        ring
    rw [hdiff_eq]
    exact ⟨mul_pos ht0 hpos, mul_lt_of_lt_one_left hpos ht1⟩
  · rintro ⟨hz0, hzb⟩
    set t_val : ℝ := Circle.angleDiff a z / Circle.angleDiff a b
    have ht_mem : t_val ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨div_nonneg hz0.le hpos.le, (div_le_one hpos).mpr hzb.le⟩
    refine ⟨⟨t_val, ht_mem⟩, ⟨div_pos hz0 hpos, (div_lt_one hpos).mpr hzb⟩, ?_⟩
    rw [Circle.path_apply]
    have hline : (Path.segment a.val.arg (a.angleDiff b + a.val.arg)) ⟨t_val, ht_mem⟩ =
        a.angleDiff z + a.val.arg := by
      simp only [Path.segment_apply, AffineMap.lineMap_apply_module, smul_eq_mul, t_val]
      field_simp [hpos.ne']
      ring
    rw [hline, Circle.exp_add, Circle.exp_arg, Circle.exp_angleDiff_mul]

lemma mem_openArc_iff_exists_Ioo {a b : Circle} (hab : a ≠ b) (α β : ℝ)
    (ha : a = Circle.exp α) (hb : b = Circle.exp β)
    (hαβ : 0 < β - α) (hβα : β - α < 2 * Real.pi) (ϕ : ℝ) :
    Circle.exp ϕ ∈ openArc a b ↔ ∃ m : ℤ, ϕ - m * (2 * Real.pi) ∈ Set.Ioo α β := by
  rw [mem_openArc_iff_angleDiff hab]
  have hadiff : Circle.angleDiff a b = β - α := by
    have hmul : Circle.exp (β - α) * a = b := by
      rw [ha, hb, ← Circle.exp_add]
      congr 1; ring
    have h1 : Circle.exp (Circle.angleDiff a b) = Circle.exp (β - α) := by
      rw [← mul_left_inj a, Circle.exp_angleDiff_mul, hmul]
    rw [Circle.exp_eq_exp] at h1
    obtain ⟨m, hm⟩ := h1
    have h0a : 0 ≤ Circle.angleDiff a b := Circle.angleDiff_nonneg a b
    have h2a : Circle.angleDiff a b < 2 * Real.pi := Circle.angleDiff_lt_two_pi a b
    have hm0 : m = 0 := by
      by_contra hm_ne
      rcases lt_or_gt_of_ne hm_ne with hm_lt | hm_gt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hm_lt
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hm_gt
        nlinarith [Real.pi_pos]
    rw [hm, hm0, Int.cast_zero, zero_mul, add_zero]
  rw [hadiff]
  constructor
  · intro ⟨h0, hlt⟩
    set δ := Circle.angleDiff a (Circle.exp ϕ)
    have hexp : Circle.exp (α + δ) = Circle.exp ϕ := by
      rw [Circle.exp_add, mul_comm, ← ha, Circle.exp_angleDiff_mul]
    rw [Circle.exp_eq_exp] at hexp
    obtain ⟨m, hm⟩ := hexp
    refine ⟨-m, ?_⟩
    have hsub : ϕ - (-m : ℤ) * (2 * Real.pi) = α + δ := by push_cast; linarith
    rw [hsub]
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨m, hm1, hm2⟩
    set δ := ϕ - m * (2 * Real.pi) - α
    have hδ0 : 0 < δ := by linarith
    have hδ_lt : δ < β - α := by linarith
    have hδ_2pi : δ < 2 * Real.pi := lt_trans hδ_lt hβα
    have hexp : Circle.exp (Circle.angleDiff a (Circle.exp ϕ)) = Circle.exp δ := by
      rw [← mul_left_inj a, Circle.exp_angleDiff_mul, ha, ← Circle.exp_add]
      have hϕ : δ + α = ϕ - m * (2 * Real.pi) := by simp only [δ]; ring
      rw [hϕ, Circle.exp_eq_exp]
      exact ⟨m, by ring⟩
    rw [Circle.exp_eq_exp] at hexp
    obtain ⟨n, hn⟩ := hexp
    have h0z : 0 ≤ Circle.angleDiff a (Circle.exp ϕ) := Circle.angleDiff_nonneg a (Circle.exp ϕ)
    have h2z : Circle.angleDiff a (Circle.exp ϕ) < 2 * Real.pi :=
      Circle.angleDiff_lt_two_pi a (Circle.exp ϕ)
    have hn0 : n = 0 := by
      by_contra hn_ne
      rcases lt_or_gt_of_ne hn_ne with hn_lt | hn_gt
      · have : (n : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hn_lt
        nlinarith [Real.pi_pos]
      · have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast Int.add_one_le_of_lt hn_gt
        nlinarith [Real.pi_pos]
    rw [hn, hn0, Int.cast_zero, zero_mul, add_zero]
    exact ⟨hδ0, hδ_lt⟩

lemma mem_openArc_boundary_iff {K : ℕ} (hK : 2 ≤ K) (α : ℝ) (k : ℤ) (ϕ : ℝ) :
    Circle.exp ϕ ∈ openArc (boundaryCircle K α k) (boundaryCircle K α (k + 1)) ↔
      ∃ m : ℤ,
        ϕ - (α + (k : ℝ) * phaseStep K + m * (2 * Real.pi)) ∈
          Set.Ioo (-Real.pi / K) (Real.pi / K) := by
  have hω : 0 < phaseStep K := phaseStep_pos (by omega)
  have hKpos : (0 : ℝ) < K := by positivity
  have hgap1 : 0 < boundaryAngle K α (k + 1) - boundaryAngle K α k := by
    rw [boundaryAngle_def, boundaryAngle_def]
    push_cast
    linarith
  have hgap2 : boundaryAngle K α (k + 1) - boundaryAngle K α k < 2 * Real.pi := by
    rw [boundaryAngle_def, boundaryAngle_def, phaseStep_def]
    push_cast
    have hdiff : α + ((k : ℝ) + 1 - 1 / 2) * (2 * Real.pi / K) -
        (α + ((k : ℝ) - 1 / 2) * (2 * Real.pi / K)) = 2 * Real.pi / K := by ring
    rw [hdiff, div_lt_iff₀ hKpos]
    have hK2 : (2 : ℝ) ≤ K := by exact_mod_cast hK
    nlinarith [Real.pi_pos]
  rw [mem_openArc_iff_exists_Ioo (boundaryCircle_ne_succ hK α k)
    (boundaryAngle K α k) (boundaryAngle K α (k + 1))
    (boundaryCircle_def K α k) (boundaryCircle_def K α (k + 1)) hgap1 hgap2 ϕ]
  refine exists_congr fun m ↦ ?_
  have h1 : α + (k : ℝ) * phaseStep K - Real.pi / K = boundaryAngle K α k := by
    rw [boundaryAngle_def, phaseStep_def]
    ring
  have h2 : α + (k : ℝ) * phaseStep K + Real.pi / K = boundaryAngle K α (k + 1) := by
    rw [boundaryAngle_def, phaseStep_def]
    push_cast
    ring
  have hneg : (-Real.pi) / (K : ℝ) = -(Real.pi / K) := neg_div _ _
  simp only [Set.mem_Ioo, hneg]
  constructor <;> rintro ⟨ha, hb⟩ <;> constructor <;> linarith

/-- Left-limit integer step index $\lceil (\phi - \alpha)/\omega - 1/2 \rceil$, giving the
unique left-continuous discrete phase selection in $[-\pi/K, \pi/K) \pmod{2\pi}$. -/
def leftStepIdx (K : ℕ) (α ϕ : ℝ) : ℤ :=
  ⌈(ϕ - α) / phaseStep K - 1 / 2⌉

theorem leftStepIdx_def (K : ℕ) (α ϕ : ℝ) :
    leftStepIdx K α ϕ = ⌈(ϕ - α) / phaseStep K - 1 / 2⌉ := by
  unfold leftStepIdx; rfl

/-- Left-limit discrete phase index in `Fin K`. -/
def leftPhaseIdx (K : ℕ) (hK : 0 < K) (α ϕ : ℝ) : Fin K :=
  ⟨(leftStepIdx K α ϕ).natMod K, Int.natMod_lt hK.ne'⟩

theorem leftPhaseIdx_def (K : ℕ) (hK : 0 < K) (α ϕ : ℝ) :
    leftPhaseIdx K hK α ϕ = ⟨(leftStepIdx K α ϕ).natMod K, Int.natMod_lt hK.ne'⟩ := by
  unfold leftPhaseIdx; rfl

lemma leftStepIdx_mem_Ico {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) :
    (leftStepIdx K α ϕ : ℝ) * phaseStep K + α - ϕ ∈
      Set.Ico (-Real.pi / K) (Real.pi / K) := by
  have hω : 0 < phaseStep K := phaseStep_pos hK
  set x := (ϕ - α) / phaseStep K
  have hceil_le : x - 1 / 2 ≤ (⌈x - 1 / 2⌉ : ℝ) := Int.le_ceil _
  have hceil_lt : (⌈x - 1 / 2⌉ : ℝ) < x - 1 / 2 + 1 := Int.ceil_lt_add_one _
  have hlo : -(1 / 2 : ℝ) ≤ (⌈x - 1 / 2⌉ : ℝ) - x := by linarith
  have hhi : (⌈x - 1 / 2⌉ : ℝ) - x < 1 / 2 := by linarith
  have hmul_eq : (leftStepIdx K α ϕ : ℝ) * phaseStep K + α - ϕ =
      ((⌈x - 1 / 2⌉ : ℝ) - x) * phaseStep K := by
    rw [leftStepIdx_def]
    simp only [x]
    field_simp [hω.ne']
    ring
  rw [hmul_eq, Set.mem_Ico, neg_div]
  have hpi : phaseStep K / 2 = Real.pi / K := by
    rw [phaseStep_def]
    ring
  constructor <;> nlinarith

lemma unitPhasor_leftPhaseIdx {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) :
    unitPhasor (discretePhase K (leftPhaseIdx K hK α ϕ)) =
      unitPhasor ((leftStepIdx K α ϕ : ℝ) * phaseStep K) := by
  rw [leftPhaseIdx_def]
  exact (unitPhasor_mul_phaseStep_int K (leftStepIdx K α ϕ) hK).symm

lemma cos_leftPhaseIdx_eq {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) :
    Real.cos (discretePhase K (leftPhaseIdx K hK α ϕ) + α - ϕ) =
      Real.cos ((leftStepIdx K α ϕ : ℝ) * phaseStep K + α - ϕ) := by
  have hcmp : unitPhasor (discretePhase K (leftPhaseIdx K hK α ϕ) + (α - ϕ)) =
      unitPhasor ((leftStepIdx K α ϕ : ℝ) * phaseStep K + (α - ϕ)) := by
    rw [unitPhasor_add, unitPhasor_leftPhaseIdx hK α ϕ, ← unitPhasor_add]
  have hre := congrArg Complex.re hcmp
  simp only [unitPhasor_def, Complex.exp_ofReal_mul_I_re] at hre
  simpa [add_sub_assoc] using hre

lemma sin_leftPhaseIdx_eq {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) :
    Real.sin (discretePhase K (leftPhaseIdx K hK α ϕ) + α - ϕ) =
      Real.sin ((leftStepIdx K α ϕ : ℝ) * phaseStep K + α - ϕ) := by
  have hcmp : unitPhasor (discretePhase K (leftPhaseIdx K hK α ϕ) + (α - ϕ)) =
      unitPhasor ((leftStepIdx K α ϕ : ℝ) * phaseStep K + (α - ϕ)) := by
    rw [unitPhasor_add, unitPhasor_leftPhaseIdx hK α ϕ, ← unitPhasor_add]
  have him := congrArg Complex.im hcmp
  simp only [unitPhasor_def, Complex.exp_ofReal_mul_I_im] at him
  simpa [add_sub_assoc] using him

lemma leftStepIdx_add_phaseStep {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) :
    leftStepIdx K α (ϕ + phaseStep K) = leftStepIdx K α ϕ + 1 := by
  have hω : (phaseStep K) ≠ 0 := (phaseStep_pos hK).ne'
  rw [leftStepIdx_def, leftStepIdx_def]
  have hdiv : (ϕ + phaseStep K - α) / phaseStep K - 1 / 2 =
      ((ϕ - α) / phaseStep K - 1 / 2) + (1 : ℤ) := by
    field_simp
    ring
  rw [hdiv, Int.ceil_add_intCast]

lemma leftStepIdx_add_two_pi {K : ℕ} (hK : 0 < K) (α ϕ : ℝ) :
    leftStepIdx K α (ϕ + 2 * Real.pi) = leftStepIdx K α ϕ + K := by
  have hω : (phaseStep K) ≠ 0 := (phaseStep_pos hK).ne'
  have hKne : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hK.ne'
  rw [leftStepIdx_def, leftStepIdx_def]
  have hdiv : (ϕ + 2 * Real.pi - α) / phaseStep K - 1 / 2 =
      ((ϕ - α) / phaseStep K - 1 / 2) + (K : ℤ) := by
    rw [phaseStep_def]
    push_cast
    field_simp
    ring
  rw [hdiv, Int.ceil_add_intCast]

lemma leftStepIdx_mono {K : ℕ} (hK : 0 < K) (α : ℝ) {ϕ₁ ϕ₂ : ℝ} (hϕ : ϕ₁ ≤ ϕ₂) :
    leftStepIdx K α ϕ₁ ≤ leftStepIdx K α ϕ₂ := by
  have hω : 0 < phaseStep K := phaseStep_pos hK
  rw [leftStepIdx_def, leftStepIdx_def]
  exact Int.ceil_le_ceil (by gcongr)

lemma leftStepIdx_eq_of_mem_Ioc {K : ℕ} (hK : 0 < K) (α : ℝ) (m : ℤ) {ϕ : ℝ}
    (h1 : boundaryAngle K α m < ϕ) (h2 : ϕ ≤ boundaryAngle K α (m + 1)) :
    leftStepIdx K α ϕ = m := by
  have hω : 0 < phaseStep K := phaseStep_pos hK
  rw [leftStepIdx_def, Int.ceil_eq_iff]
  rw [boundaryAngle_def] at h1 h2
  have hlo : (m : ℝ) - 1 < (ϕ - α) / phaseStep K - 1 / 2 := by
    rw [lt_sub_iff_add_lt, lt_div_iff₀' hω]
    linarith
  have hhi : (ϕ - α) / phaseStep K - 1 / 2 ≤ (m : ℝ) := by
    rw [sub_le_iff_le_add, div_le_iff₀' hω]
    push_cast at h2
    linarith
  exact ⟨hlo, hhi⟩

end Papers.arxiv_2311_07686
