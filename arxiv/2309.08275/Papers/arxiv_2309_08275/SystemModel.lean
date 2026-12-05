module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: He Sun, Weidong Mei, Lipeng Zhu, Rui Zhang,
   "User Power Measurement Based IRS Channel Estimation via Single-Layer Neural Network",
   arXiv:2309.08275 (v1), https://arxiv.org/abs/2309.08275v1. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

import Mathlib.Analysis.SpecialFunctions.Complex.Arg
import Mathlib.Data.Fintype.Pi

/-!
# IRS-Aided Multiuser Multicast System Model and Discrete Phase Optimization

This module formalizes Section II (System Model and Problem Formulation) of He Sun, Weidong Mei,
Lipeng Zhu, and Rui Zhang, *"User Power Measurement Based IRS Channel Estimation via Single-Layer
Neural Network"* (`arXiv:2309.08275v1`):

1. **Discrete phase shift alphabet**: uniform $\alpha$-bit phase quantization step
   $\omega = 2\pi / 2^\alpha$ (`quantizationStep`) and discrete phase set
   $\Phi_\alpha = \{\omega, 2\omega, \dots, 2^\alpha \omega\} \subset (0, 2\pi]$ (`phaseAlphabet`),
   including cardinality, positivity, upper bound $2\pi$, $2^\alpha$-th root-of-unity property,
   unit-modulus exponential property, and the $1$-bit specialization $\Phi_1 = \{\pi, 2\pi\}$.
2. **IRS reflection matrix and steering vectors**: discrete reflection configuration structure
   `IRSReflection` (equipped with `Inhabited` and `Fintype` instances), diagonal reflection matrix
   $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots, e^{j\theta_N})$ (`reflectionMatrix`),
   passive reflection vector $\bar{\boldsymbol{v}}$ (`passiveReflectionVec`), and extended
   reflection vector $\boldsymbol{v}$ (`extReflectionVec`), together with coordinate norms,
   squared norm $\|\boldsymbol{v}\|^2 = N + 1$, and injectivity on $\Phi_\alpha^N$.
3. **Cascaded and effective channels**: direct and IRS-user channels (`UserChannel`), network
   parameters (`IrsMulticastNetwork`), cascaded BS-IRS-user channel $\bar{\boldsymbol{h}}_k$
   (`cascadedChannel`), power-scaled stacked channel $\boldsymbol{h}_k$ (`stackedChannel`), and
   effective channel $g_k$ (`effectiveChannel`), together with the cascaded inner-product
   decomposition and extended inner-product identity $g_k = \langle \boldsymbol{v}, \boldsymbol{h}_k
   \rangle_{\mathbb{C}}$.
4. **Channel covariance, SNR, and discrete max-min problem**: rank-one channel covariance matrix
   $\boldsymbol{G}_k = \boldsymbol{h}_k \boldsymbol{h}_k^H$ (`channelCov`), Hermiticity and
   positive semidefiniteness (`isHermitian_channelCov`, `posSemidef_channelCov`), desired signal
   power $p_k(\boldsymbol{v}) = |\langle \boldsymbol{v}, \boldsymbol{h}_k \rangle_{\mathbb{C}}|^2$
   (`signalPower`), quadratic-form identity $\boldsymbol{v}^H \boldsymbol{G}_k \boldsymbol{v} =
   p_k(\boldsymbol{v})$ (`quadForm_channelCov_eq`), user SNR (`userSNR`), minimum user signal power
   (`minSignalPower`), discrete feasibility (`IsP1Feasible`) and optimality (`IsP1Optimal`),
   existence of optimal configurations (`exists_isP1Optimal`), optimal value characterization
   (`p1OptVal`, `isGreatest_p1OptVal`), and a non-degenerate $2$-user $2$-element benchmark.

## Main declarations

- `quantizationStep`, `phaseAlphabet`, `mem_phaseAlphabet_iff`, `card_phaseAlphabet`,
  `exp_two_pow_mul_I_eq_one`, `norm_exp_phase_eq_one`, `phaseAlphabet_one_eq`,
  `exp_mul_I_mem_neg_one_one_of_mem_phaseAlphabet_one`
- `IRSReflection`, `reflectionMatrix`, `passiveReflectionVec`, `extReflectionVec`,
  `norm_sq_extReflectionVec`, `extReflectionVec_injective_on_phaseAlphabet`
- `UserChannel`, `IrsMulticastNetwork`, `cascadedChannel`, `cascadedChannel_eq_diagonal_mulVec`,
  `stackedChannel`, `effectiveChannel`, `effectiveChannel_eq_direct_add_cascaded`,
  `effectiveChannel_eq_inner`
- `channelCov`, `isHermitian_channelCov`, `posSemidef_channelCov`, `signalPower`,
  `quadForm_channelCov_eq`, `signalPower_eq_re_quadForm`, `userSNR`,
  `userSNR_eq_signalPower_div`, `userSNR_eq_quadForm_div`, `minSignalPower`, `IsP1Feasible`,
  `IsP1Optimal`, `exists_isP1Optimal`, `p1OptVal`, `isGreatest_p1OptVal`,
  `le_p1OptVal_of_isP1Feasible`

## Source correspondence

- Section II (`System Model and Problem Formulation`, `arXiv:2309.08275v1`):
  - Discrete phase alphabet $\Phi_\alpha$: `quantizationStep`, `phaseAlphabet`.
  - IRS reflection $\boldsymbol{\Theta}$, $\bar{\boldsymbol{v}}$, $\boldsymbol{v}$:
    `IRSReflection`, `reflectionMatrix`, `passiveReflectionVec`, `extReflectionVec`.
  - Effective channel equations:
    `effectiveChannel`, `effectiveChannel_eq_direct_add_cascaded`, `effectiveChannel_eq_inner`.
  - Received SNR: `channelCov`, `signalPower`, `quadForm_channelCov_eq`,
    `userSNR`, `userSNR_eq_signalPower_div`, `userSNR_eq_quadForm_div`.
  - Max-min discrete optimization formulation (–):
    `minSignalPower`, `IsP1Feasible`, `IsP1Optimal`, `exists_isP1Optimal`, `p1OptVal`,
    `isGreatest_p1OptVal`, `le_p1OptVal_of_isP1Feasible`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped ComplexOrder InnerProductSpace

namespace Papers.arxiv_2309_08275

section PhaseAlphabet

/-- The uniform phase quantization step size $\omega = \frac{2\pi}{2^\alpha}$ for $\alpha$-bit
discrete IRS phase shifts. -/
noncomputable def quantizationStep (α : ℕ) : ℝ :=
  2 * Real.pi / (2 ^ α : ℝ)

/-- Definitional unfolding of `quantizationStep`. -/
lemma quantizationStep_def (α : ℕ) :
    quantizationStep α = 2 * Real.pi / (2 ^ α : ℝ) :=
  rfl

/-- The phase quantization step size $\omega = \frac{2\pi}{2^\alpha}$ is strictly positive for
every bit resolution $\alpha \in \mathbb{N}$. -/
lemma quantizationStep_pos (α : ℕ) : 0 < quantizationStep α :=
  div_pos Real.two_pi_pos (by positivity)

/-- Multiplying the quantization step $\omega = \frac{2\pi}{2^\alpha}$ on the left by $2^\alpha$
recovers $2\pi$. -/
lemma two_pow_mul_quantizationStep (α : ℕ) :
    (2 ^ α : ℝ) * quantizationStep α = 2 * Real.pi := by
  rw [quantizationStep_def, mul_div_cancel₀ _ (by positivity)]

/-- The discrete phase shift alphabet $\Phi_\alpha = \{\omega, 2\omega, \dots, 2^\alpha \omega\}$
obtained by uniformly quantizing $(0, 2\pi]$ with $\alpha$ bits. -/
noncomputable def phaseAlphabet (α : ℕ) : Finset ℝ :=
  Finset.univ.image fun m : Fin (2 ^ α) ↦ ((m : ℕ) + 1 : ℝ) * quantizationStep α

/-- Definitional unfolding of `phaseAlphabet`. -/
lemma phaseAlphabet_def (α : ℕ) :
    phaseAlphabet α =
      Finset.univ.image fun m : Fin (2 ^ α) ↦ ((m : ℕ) + 1 : ℝ) * quantizationStep α :=
  rfl

/-- Membership characterization for the discrete phase shift alphabet $\Phi_\alpha$. -/
@[simp, grind =]
lemma mem_phaseAlphabet_iff {α : ℕ} {θ : ℝ} :
    θ ∈ phaseAlphabet α ↔ ∃ m : Fin (2 ^ α), ((m : ℕ) + 1 : ℝ) * quantizationStep α = θ := by
  simp [phaseAlphabet_def]

/-- The full-period angle $2\pi$ always belongs to $\Phi_\alpha$ (corresponding to index
$2^\alpha - 1$). -/
lemma two_pi_mem_phaseAlphabet (α : ℕ) : 2 * Real.pi ∈ phaseAlphabet α := by
  rw [mem_phaseAlphabet_iff]
  refine ⟨⟨2 ^ α - 1, Nat.sub_lt (Nat.two_pow_pos α) zero_lt_one⟩, ?_⟩
  have hcast : ((2 ^ α - 1 : ℕ) + 1 : ℝ) = (2 ^ α : ℝ) := by
    exact_mod_cast Nat.sub_add_cancel (Nat.one_le_two_pow (n := α))
  rw [hcast, two_pow_mul_quantizationStep]

/-- Every discrete phase shift $\theta \in \Phi_\alpha$ is strictly positive. -/
lemma pos_of_mem_phaseAlphabet {α : ℕ} {θ : ℝ} (hθ : θ ∈ phaseAlphabet α) : 0 < θ := by
  obtain ⟨m, rfl⟩ := mem_phaseAlphabet_iff.mp hθ
  exact mul_pos (by positivity) (quantizationStep_pos α)

/-- Every discrete phase shift $\theta \in \Phi_\alpha$ is bounded above by $2\pi$. -/
lemma le_two_pi_of_mem_phaseAlphabet {α : ℕ} {θ : ℝ} (hθ : θ ∈ phaseAlphabet α) :
    θ ≤ 2 * Real.pi := by
  obtain ⟨m, rfl⟩ := mem_phaseAlphabet_iff.mp hθ
  have hm : ((m : ℕ) + 1 : ℝ) ≤ (2 ^ α : ℝ) := by exact_mod_cast m.isLt
  calc ((m : ℕ) + 1 : ℝ) * quantizationStep α
    _ ≤ (2 ^ α : ℝ) * quantizationStep α :=
      mul_le_mul_of_nonneg_right hm (quantizationStep_pos α).le
    _ = 2 * Real.pi := two_pow_mul_quantizationStep α

/-- The discrete phase shift alphabet $\Phi_\alpha$ has cardinality $2^\alpha$. -/
lemma card_phaseAlphabet (α : ℕ) : (phaseAlphabet α).card = 2 ^ α := by
  rw [phaseAlphabet_def, Finset.card_image_of_injective _ ?_, Finset.card_fin]
  intro m₁ m₂ h
  have hstep : quantizationStep α ≠ 0 := (quantizationStep_pos α).ne'
  have h1 : ((m₁ : ℕ) + 1 : ℝ) = ((m₂ : ℕ) + 1 : ℝ) := mul_right_cancel₀ hstep h
  exact Fin.ext (by exact_mod_cast add_right_cancel h1)

/-- The discrete phase shift alphabet $\Phi_\alpha$ is nonempty for every bit resolution
$\alpha \in \mathbb{N}$. -/
lemma phaseAlphabet_nonempty (α : ℕ) : (phaseAlphabet α).Nonempty :=
  ⟨2 * Real.pi, two_pi_mem_phaseAlphabet α⟩

/-- Every phase shift $\theta \in \Phi_\alpha$ yields a $2^\alpha$-th root of unity
$(e^{j\theta})^{2^\alpha} = 1$. -/
lemma exp_two_pow_mul_I_eq_one {α : ℕ} {θ : ℝ} (hθ : θ ∈ phaseAlphabet α) :
    Complex.exp ((θ : ℂ) * Complex.I) ^ (2 ^ α) = 1 := by
  obtain ⟨m, rfl⟩ := mem_phaseAlphabet_iff.mp hθ
  rw [← Complex.exp_nat_mul, ← mul_assoc]
  have harg : ((2 ^ α : ℕ) : ℂ) *
      ((((m : ℕ) + 1 : ℝ) * quantizationStep α : ℝ) : ℂ) * Complex.I =
      (((m : ℕ) + 1 : ℕ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    push_cast
    have hstep : (2 : ℂ) ^ α * (quantizationStep α : ℂ) = 2 * (Real.pi : ℂ) := by
      exact_mod_cast two_pow_mul_quantizationStep α
    calc (2 : ℂ) ^ α * ((((m : ℕ) : ℂ) + 1) * (quantizationStep α : ℂ)) * Complex.I
      _ = ((((m : ℕ) : ℂ) + 1) * ((2 : ℂ) ^ α * (quantizationStep α : ℂ))) *
          Complex.I := by ring
      _ = ((((m : ℕ) : ℂ) + 1) * (2 * (Real.pi : ℂ))) * Complex.I := by rw [hstep]
      _ = (((m : ℕ) : ℂ) + 1) * (2 * (Real.pi : ℂ) * Complex.I) := by ring
  rw [harg, Complex.exp_nat_mul, Complex.exp_two_pi_mul_I, one_pow]

/-- Every unit-modulus phase factor $e^{j\theta}$ ($\theta \in \mathbb{R}$) has Euclidean norm
equal to $1$. -/
lemma norm_exp_phase_eq_one (θ : ℝ) : ‖Complex.exp ((θ : ℂ) * Complex.I)‖ = 1 :=
  Complex.norm_exp_ofReal_mul_I θ

/-- For $1$-bit phase quantization ($\alpha = 1$), the phase alphabet is
$\Phi_1 = \{\pi, 2\pi\}$. -/
lemma phaseAlphabet_one_eq : phaseAlphabet 1 = {Real.pi, 2 * Real.pi} := by
  ext θ
  simp only [mem_phaseAlphabet_iff, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨m, rfl⟩
    rcases m with ⟨_ | _ | k, hk⟩
    · left
      simp [quantizationStep_def]
    · right
      simp [quantizationStep_def]
      ring
    · exfalso
      omega
  · rintro (rfl | rfl)
    · refine ⟨⟨0, by decide⟩, ?_⟩
      simp [quantizationStep_def]
    · refine ⟨⟨1, by decide⟩, ?_⟩
      simp [quantizationStep_def]
      ring

/-- For $1$-bit phase quantization ($\alpha = 1$), every phase factor $e^{j\theta}$ with
$\theta \in \Phi_1$ lies in $\{-1, 1\}$. -/
lemma exp_mul_I_mem_neg_one_one_of_mem_phaseAlphabet_one {θ : ℝ} (hθ : θ ∈ phaseAlphabet 1) :
    Complex.exp ((θ : ℂ) * Complex.I) = -1 ∨ Complex.exp ((θ : ℂ) * Complex.I) = 1 := by
  rw [phaseAlphabet_one_eq, Finset.mem_insert, Finset.mem_singleton] at hθ
  rcases hθ with rfl | rfl
  · left
    exact Complex.exp_pi_mul_I
  · right
    push_cast
    exact Complex.exp_two_pi_mul_I

end PhaseAlphabet

section IRSReflection

/-- A discrete passive reflection configuration for an $N$-element IRS with $\alpha$-bit phase
quantization, assigning each reflecting element $i \in \mathrm{Fin}\,N$ a phase shift
$\theta_i \in \Phi_\alpha$. -/
@[ext]
structure IRSReflection (N α : ℕ) where
  /-- Phase shift $\theta_i \in \mathbb{R}$ at the $i$-th reflecting element. -/
  phase : Fin N → ℝ
  /-- Hardware quantization constraint $\theta_i \in \Phi_\alpha$ for every element $i$. -/
  mem_alphabet : ∀ i : Fin N, phase i ∈ phaseAlphabet α

/-- Default discrete IRS reflection configuration setting every phase shift to $2\pi \in
\Phi_\alpha$. -/
noncomputable instance (N α : ℕ) : Inhabited (IRSReflection N α) where
  default := ⟨fun _ ↦ 2 * Real.pi, fun _ ↦ two_pi_mem_phaseAlphabet α⟩

/-- Equivalence between discrete IRS reflection configurations `IRSReflection N α` and functions
from `Fin N` into the subtype `{θ : ℝ // θ ∈ phaseAlphabet α}`. -/
noncomputable def irsReflectionEquiv (N α : ℕ) :
    IRSReflection N α ≃ (Fin N → phaseAlphabet α) where
  toFun r i := ⟨r.phase i, r.mem_alphabet i⟩
  invFun f := ⟨fun i ↦ (f i).1, fun i ↦ (f i).2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Finite type instance on `IRSReflection N α` induced by `irsReflectionEquiv N α`. -/
noncomputable instance (N α : ℕ) : Fintype (IRSReflection N α) := by
  classical
  exact Fintype.ofEquiv (Fin N → phaseAlphabet α) (irsReflectionEquiv N α).symm

/-- Total number of discrete $N$-element IRS reflection configurations under $\alpha$-bit
quantization is $(2^\alpha)^N$. -/
lemma card_irsReflection (N α : ℕ) :
    Fintype.card (IRSReflection N α) = (2 ^ α) ^ N := by
  rw [Fintype.card_congr (irsReflectionEquiv N α), Fintype.card_fun, Fintype.card_coe,
    card_phaseAlphabet, Fintype.card_fin]

/-- The diagonal IRS reflection matrix $\boldsymbol{\Theta} = \mathrm{diag}(e^{j\theta_1}, \dots,
e^{j\theta_N}) \in \mathbb{C}^{N \times N}$. -/
noncomputable def reflectionMatrix {N : ℕ} (θ : Fin N → ℝ) : Matrix (Fin N) (Fin N) ℂ :=
  Matrix.diagonal fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I)

/-- Definitional unfolding of `reflectionMatrix`. -/
lemma reflectionMatrix_def {N : ℕ} (θ : Fin N → ℝ) :
    reflectionMatrix θ = Matrix.diagonal fun i ↦ Complex.exp ((θ i : ℂ) * Complex.I) :=
  rfl

/-- Diagonal entries of `reflectionMatrix θ`. -/
@[simp, grind =]
lemma reflectionMatrix_apply_same {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    reflectionMatrix θ i i = Complex.exp ((θ i : ℂ) * Complex.I) :=
  Matrix.diagonal_apply_eq _ i

/-- Off-diagonal entries of `reflectionMatrix θ` vanish. -/
lemma reflectionMatrix_apply_ne {N : ℕ} (θ : Fin N → ℝ) {i j : Fin N} (h : i ≠ j) :
    reflectionMatrix θ i j = 0 :=
  Matrix.diagonal_apply_ne _ h

/-- The $N$-dimensional IRS passive reflection vector $\bar{\boldsymbol{v}} \in \mathbb{C}^N$
satisfying $\bar{\boldsymbol{v}}^H = [e^{j\theta_1}, \dots, e^{j\theta_N}]$, i.e.,
$\bar{v}_i = e^{-j\theta_i}$. -/
noncomputable def passiveReflectionVec {N : ℕ} (θ : Fin N → ℝ) : EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ Complex.exp (-(θ i : ℂ) * Complex.I)

/-- Definitional unfolding of `passiveReflectionVec`. -/
lemma passiveReflectionVec_def {N : ℕ} (θ : Fin N → ℝ) :
    passiveReflectionVec θ = WithLp.toLp 2 fun i : Fin N ↦ Complex.exp (-(θ i : ℂ) * Complex.I) :=
  rfl

/-- Coordinate evaluation of `passiveReflectionVec θ`. -/
@[simp, grind =]
lemma passiveReflectionVec_apply {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    passiveReflectionVec θ i = Complex.exp (-(θ i : ℂ) * Complex.I) :=
  rfl

/-- Complex conjugate of the $i$-th entry of `passiveReflectionVec θ` equals $e^{j\theta_i}$. -/
private lemma star_passiveReflectionVec_apply {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    star (passiveReflectionVec θ i) = Complex.exp ((θ i : ℂ) * Complex.I) := by
  rw [passiveReflectionVec_apply, ← starRingEnd_apply, ← Complex.exp_conj]
  simp

/-- The $(N + 1)$-dimensional extended IRS reflection vector $\boldsymbol{v} \in \mathbb{C}^{N+1}$
with $\boldsymbol{v}^H = [1, \bar{\boldsymbol{v}}^H]$, so $v_0 = 1$ and
$v_{i+1} = e^{-j\theta_i}$. -/
noncomputable def extReflectionVec {N : ℕ} (θ : Fin N → ℝ) : EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2 (Fin.cases (1 : ℂ) fun i : Fin N ↦ Complex.exp (-(θ i : ℂ) * Complex.I))

/-- Definitional unfolding of `extReflectionVec`. -/
lemma extReflectionVec_def {N : ℕ} (θ : Fin N → ℝ) :
    extReflectionVec θ =
      WithLp.toLp 2 (Fin.cases (1 : ℂ) fun i : Fin N ↦ Complex.exp (-(θ i : ℂ) * Complex.I)) :=
  rfl

/-- The leading entry of `extReflectionVec θ` equals $1$. -/
@[simp, grind =]
lemma extReflectionVec_zero {N : ℕ} (θ : Fin N → ℝ) :
    extReflectionVec θ 0 = 1 :=
  rfl

/-- The $(i + 1)$-th entry of `extReflectionVec θ` equals $e^{-j\theta_i}$. -/
@[simp, grind =]
lemma extReflectionVec_succ {N : ℕ} (θ : Fin N → ℝ) (i : Fin N) :
    extReflectionVec θ i.succ = Complex.exp (-(θ i : ℂ) * Complex.I) :=
  rfl

/-- Every coordinate of `extReflectionVec θ` has unit modulus. -/
lemma norm_extReflectionVec_apply {N : ℕ} (θ : Fin N → ℝ) (k : Fin (N + 1)) :
    ‖extReflectionVec θ k‖ = 1 := by
  refine Fin.cases ?_ ?_ k
  · simp
  · intro i
    rw [extReflectionVec_succ]
    have harg : -(θ i : ℂ) * Complex.I = ((-θ i : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [harg, norm_exp_phase_eq_one (-θ i)]

/-- The squared Euclidean norm of the extended reflection vector satisfies
$\|\boldsymbol{v}\|^2 = N + 1$. -/
lemma norm_sq_extReflectionVec {N : ℕ} (θ : Fin N → ℝ) :
    ‖extReflectionVec θ‖ ^ 2 = (N : ℝ) + 1 := by
  rw [PiLp.norm_sq_eq_of_L2]
  simp [norm_extReflectionVec_apply]

/-- Uniqueness of phases in $\Phi_\alpha \subset (0, 2\pi]$ having equal complex exponentials. -/
private lemma eq_of_mem_phaseAlphabet_of_exp_eq {α : ℕ} {a b : ℝ}
    (ha : a ∈ phaseAlphabet α) (hb : b ∈ phaseAlphabet α)
    (hexp : Complex.exp ((a : ℂ) * Complex.I) = Complex.exp ((b : ℂ) * Complex.I)) :
    a = b := by
  obtain ⟨k, hk⟩ := Complex.exp_eq_exp_iff_exists_int.mp hexp
  have him : a = b + 2 * Real.pi * (k : ℝ) := by
    have h := congr_arg Complex.im hk
    simpa [mul_comm, mul_assoc] using h
  have ha0 : 0 < a := pos_of_mem_phaseAlphabet ha
  have ha2pi : a ≤ 2 * Real.pi := le_two_pi_of_mem_phaseAlphabet ha
  have hb0 : 0 < b := pos_of_mem_phaseAlphabet hb
  have hb2pi : b ≤ 2 * Real.pi := le_two_pi_of_mem_phaseAlphabet hb
  rcases lt_trichotomy k 0 with hk_neg | rfl | hk_pos
  · have hk' : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    have hmul : 2 * Real.pi * (k : ℝ) ≤ -(2 * Real.pi) := by nlinarith [Real.pi_pos]
    linarith
  · simpa using him
  · have hk' : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (by omega : 1 ≤ k)
    have hmul : 2 * Real.pi ≤ 2 * Real.pi * (k : ℝ) := by nlinarith [Real.pi_pos]
    linarith

/-- The map $\boldsymbol{\theta} \mapsto \boldsymbol{v}(\boldsymbol{\theta})$ is injective on
discrete phase configurations $\Phi_\alpha^N$. -/
theorem extReflectionVec_injective_on_phaseAlphabet {N α : ℕ}
    {θ₁ θ₂ : Fin N → ℝ} (h₁ : ∀ i : Fin N, θ₁ i ∈ phaseAlphabet α)
    (h₂ : ∀ i : Fin N, θ₂ i ∈ phaseAlphabet α)
    (hEq : extReflectionVec θ₁ = extReflectionVec θ₂) :
    θ₁ = θ₂ := by
  ext i
  have hi : extReflectionVec θ₁ i.succ = extReflectionVec θ₂ i.succ :=
    congr_arg (fun v : EuclideanSpace ℂ (Fin (N + 1)) ↦ v i.succ) hEq
  rw [extReflectionVec_succ, extReflectionVec_succ] at hi
  have hstar : Complex.exp ((θ₁ i : ℂ) * Complex.I) = Complex.exp ((θ₂ i : ℂ) * Complex.I) := by
    have hs := congr_arg star hi
    simpa [← Complex.exp_conj] using hs
  exact eq_of_mem_phaseAlphabet_of_exp_eq (h₁ i) (h₂ i) hstar

/-- Injectivity of `extReflectionVec` on `IRSReflection N α`. -/
theorem extReflectionVec_irsReflection_injective (N α : ℕ) :
    Function.Injective fun r : IRSReflection N α ↦ extReflectionVec r.phase :=
  fun r₁ r₂ h ↦ IRSReflection.ext
    (extReflectionVec_injective_on_phaseAlphabet r₁.mem_alphabet r₂.mem_alphabet h)

end IRSReflection

section ChannelModel

/-- Baseband equivalent direct BS-user channel $h_{BU_k} \in \mathbb{C}$ and IRS-user channel
$\boldsymbol{h}_{IU_k} \in \mathbb{C}^N$ for a single user $U_k$. -/
@[ext]
structure UserChannel (N : ℕ) where
  /-- Direct BS-to-user baseband channel coefficient $h_{BU_k} \in \mathbb{C}$. -/
  direct : ℂ
  /-- IRS-to-user baseband channel vector $\boldsymbol{h}_{IU_k} \in \mathbb{C}^N$. -/
  irsToUser : EuclideanSpace ℂ (Fin N)

/-- IRS-aided $K$-user multicast communication network with an $N$-element IRS, specifying the
BS-IRS channel $\boldsymbol{h}_{BI}$, per-user channels $(h_{BU_k}, \boldsymbol{h}_{IU_k})$,
BS transmit power $P \ge 0$, and AWGN variance $\sigma^2 > 0$. -/
@[ext]
structure IrsMulticastNetwork (K N : ℕ) where
  /-- BS-to-IRS baseband channel vector $\boldsymbol{h}_{BI} \in \mathbb{C}^N$. -/
  bsToIrs : EuclideanSpace ℂ (Fin N)
  /-- Per-user direct and IRS-assisted channels for $k \in \mathrm{Fin}\,K$. -/
  userChannel : Fin K → UserChannel N
  /-- BS transmit power $P \ge 0$. -/
  transmitPower : ℝ
  /-- Nonnegativity of the BS transmit power $P \ge 0$. -/
  transmitPower_nonneg : 0 ≤ transmitPower
  /-- Complex additive white Gaussian noise variance $\sigma^2 > 0$ at each user receiver. -/
  noisePower : ℝ
  /-- Strict positivity of the receiver noise power $\sigma^2 > 0$. -/
  noisePower_pos : 0 < noisePower

/-- The cascaded BS-IRS-$U_k$ channel $\bar{\boldsymbol{h}}_k =
\mathrm{diag}(\boldsymbol{h}_{IU_k}^H) \boldsymbol{h}_{BI} \in \mathbb{C}^N$, with $i$-th
coordinate $h_{IU_k, i}^* h_{BI, i}$. -/
def cascadedChannel {N : ℕ} (hBI : EuclideanSpace ℂ (Fin N)) (u : UserChannel N) :
    EuclideanSpace ℂ (Fin N) :=
  WithLp.toLp 2 fun i : Fin N ↦ star (u.irsToUser i) * hBI i

/-- Definitional unfolding of `cascadedChannel`. -/
lemma cascadedChannel_def {N : ℕ} (hBI : EuclideanSpace ℂ (Fin N)) (u : UserChannel N) :
    cascadedChannel hBI u = WithLp.toLp 2 fun i : Fin N ↦ star (u.irsToUser i) * hBI i :=
  rfl

/-- Coordinate evaluation of `cascadedChannel hBI u`. -/
@[simp, grind =]
lemma cascadedChannel_apply {N : ℕ} (hBI : EuclideanSpace ℂ (Fin N)) (u : UserChannel N)
    (i : Fin N) :
    cascadedChannel hBI u i = star (u.irsToUser i) * hBI i :=
  rfl

/-- Matrix-vector form of the cascaded channel:
$\bar{\boldsymbol{h}}_k = \mathrm{diag}(\boldsymbol{h}_{IU_k}^H)\boldsymbol{h}_{BI}$. -/
lemma cascadedChannel_eq_diagonal_mulVec {N : ℕ} (hBI : EuclideanSpace ℂ (Fin N))
    (u : UserChannel N) :
    (cascadedChannel hBI u).ofLp =
      (Matrix.diagonal (star u.irsToUser.ofLp)).mulVec hBI.ofLp := by
  ext i
  simp [Matrix.mulVec_diagonal]

/-- The power-scaled stacked channel $\boldsymbol{h}_k \in \mathbb{C}^{N+1}$ defined by
$\boldsymbol{h}_k^H = \sqrt{P}[h_{BU_k}^*, \bar{\boldsymbol{h}}_k^H]$, so
$h_{k,0} = \sqrt{P} h_{BU_k}$ and $h_{k, i+1} = \sqrt{P} \bar{h}_{k, i}$. -/
noncomputable def stackedChannel {K N : ℕ} (net : IrsMulticastNetwork K N) (k : Fin K) :
    EuclideanSpace ℂ (Fin (N + 1)) :=
  WithLp.toLp 2
    (Fin.cases ((Real.sqrt net.transmitPower : ℂ) * (net.userChannel k).direct)
      fun i : Fin N ↦
        (Real.sqrt net.transmitPower : ℂ) * cascadedChannel net.bsToIrs (net.userChannel k) i)

/-- Definitional unfolding of `stackedChannel`. -/
lemma stackedChannel_def {K N : ℕ} (net : IrsMulticastNetwork K N) (k : Fin K) :
    stackedChannel net k =
      WithLp.toLp 2
        (Fin.cases ((Real.sqrt net.transmitPower : ℂ) * (net.userChannel k).direct)
          fun i : Fin N ↦
            (Real.sqrt net.transmitPower : ℂ) *
              cascadedChannel net.bsToIrs (net.userChannel k) i) :=
  rfl

/-- Leading entry of `stackedChannel net k` equals $\sqrt{P} h_{BU_k}$. -/
@[simp, grind =]
lemma stackedChannel_zero {K N : ℕ} (net : IrsMulticastNetwork K N) (k : Fin K) :
    stackedChannel net k 0 = (Real.sqrt net.transmitPower : ℂ) * (net.userChannel k).direct :=
  rfl

/-- Trailing entries of `stackedChannel net k` equal $\sqrt{P} \bar{h}_{k, i}$. -/
@[simp, grind =]
lemma stackedChannel_succ {K N : ℕ} (net : IrsMulticastNetwork K N) (k : Fin K) (i : Fin N) :
    stackedChannel net k i.succ =
      (Real.sqrt net.transmitPower : ℂ) * cascadedChannel net.bsToIrs (net.userChannel k) i :=
  rfl

/-- The effective baseband channel $g_k = \sqrt{P}(h_{BU_k} + \boldsymbol{h}_{IU_k}^H
\boldsymbol{\Theta} \boldsymbol{h}_{BI})$ from the BS to user $U_k$. -/
noncomputable def effectiveChannel {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ)
    (k : Fin K) : ℂ :=
  (Real.sqrt net.transmitPower : ℂ) *
    ((net.userChannel k).direct +
      star (net.userChannel k).irsToUser.ofLp ⬝ᵥ (reflectionMatrix θ).mulVec net.bsToIrs.ofLp)

/-- Definitional unfolding of `effectiveChannel`. -/
lemma effectiveChannel_def {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ)
    (k : Fin K) :
    effectiveChannel net θ k =
      (Real.sqrt net.transmitPower : ℂ) *
        ((net.userChannel k).direct +
          star (net.userChannel k).irsToUser.ofLp ⬝ᵥ
            (reflectionMatrix θ).mulVec net.bsToIrs.ofLp) :=
  rfl

/-- Cascaded-channel inner-product decomposition of the effective channel:
$g_k = \sqrt{P} h_{BU_k} + \sqrt{P} \langle \bar{\boldsymbol{v}}, \bar{\boldsymbol{h}}_k
\rangle_{\mathbb{C}}$. -/
theorem effectiveChannel_eq_direct_add_cascaded {K N : ℕ} (net : IrsMulticastNetwork K N)
    (θ : Fin N → ℝ) (k : Fin K) :
    effectiveChannel net θ k =
      (Real.sqrt net.transmitPower : ℂ) * (net.userChannel k).direct +
        (Real.sqrt net.transmitPower : ℂ) *
          ⟪passiveReflectionVec θ, cascadedChannel net.bsToIrs (net.userChannel k)⟫_ℂ := by
  have hinner :
      star (net.userChannel k).irsToUser.ofLp ⬝ᵥ (reflectionMatrix θ).mulVec net.bsToIrs.ofLp =
        ⟪passiveReflectionVec θ, cascadedChannel net.bsToIrs (net.userChannel k)⟫_ℂ := by
    rw [PiLp.inner_apply]
    simp only [dotProduct, reflectionMatrix_def, Matrix.mulVec_diagonal,
      RCLike.inner_apply, starRingEnd_apply, Pi.star_apply, star_passiveReflectionVec_apply,
      cascadedChannel_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  rw [effectiveChannel_def, hinner, mul_add]

/-- Stacked inner-product representation of the effective channel:
$g_k = \langle \boldsymbol{v}, \boldsymbol{h}_k \rangle_{\mathbb{C}}$. -/
theorem effectiveChannel_eq_inner {K N : ℕ} (net : IrsMulticastNetwork K N)
    (θ : Fin N → ℝ) (k : Fin K) :
    effectiveChannel net θ k = ⟪extReflectionVec θ, stackedChannel net k⟫_ℂ := by
  rw [effectiveChannel_eq_direct_add_cascaded]
  conv_rhs => rw [PiLp.inner_apply, Fin.sum_univ_succ]
  simp only [extReflectionVec_zero, stackedChannel_zero, extReflectionVec_succ,
    stackedChannel_succ, RCLike.inner_apply, starRingEnd_apply, star_one, mul_one]
  congr 1
  rw [PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [RCLike.inner_apply, starRingEnd_apply, passiveReflectionVec_apply]
  ring

end ChannelModel

section OptimizationProblem

/-- Rank-one channel covariance matrix $\boldsymbol{G} = \boldsymbol{h} \boldsymbol{h}^H \in
\mathbb{C}^{(N+1) \times (N+1)}$ associated with a stacked channel vector
$\boldsymbol{h} \in \mathbb{C}^{N+1}$. -/
def channelCov {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℂ :=
  Matrix.vecMulVec h.ofLp (star h.ofLp)

/-- Definitional unfolding of `channelCov`. -/
lemma channelCov_def {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    channelCov h = Matrix.vecMulVec h.ofLp (star h.ofLp) :=
  rfl

/-- Entrywise evaluation of the rank-one channel covariance matrix:
$(\boldsymbol{h} \boldsymbol{h}^H)_{i, j} = h_i h_j^*$. -/
@[simp, grind =]
lemma channelCov_apply {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) (i j : Fin (N + 1)) :
    channelCov h i j = h i * star (h j) :=
  rfl

/-- The rank-one channel covariance matrix $\boldsymbol{G} = \boldsymbol{h} \boldsymbol{h}^H$
is Hermitian. -/
theorem isHermitian_channelCov {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    (channelCov h).IsHermitian := by
  ext i j
  simp [Matrix.conjTranspose_apply, mul_comm]

/-- Desired received signal power $p(\boldsymbol{v}) = |\langle \boldsymbol{v}, \boldsymbol{h}
\rangle_{\mathbb{C}}|^2$ for reflection vector $\boldsymbol{v}$ and stacked channel
$\boldsymbol{h}$. -/
noncomputable def signalPower {N : ℕ} (h v : EuclideanSpace ℂ (Fin (N + 1))) : ℝ :=
  ‖⟪v, h⟫_ℂ‖ ^ 2

/-- Definitional unfolding of `signalPower`. -/
lemma signalPower_def {N : ℕ} (h v : EuclideanSpace ℂ (Fin (N + 1))) :
    signalPower h v = ‖⟪v, h⟫_ℂ‖ ^ 2 :=
  rfl

/-- Evaluation lemma for `signalPower`. -/
@[simp, grind =]
lemma signalPower_apply {N : ℕ} (h v : EuclideanSpace ℂ (Fin (N + 1))) :
    signalPower h v = ‖⟪v, h⟫_ℂ‖ ^ 2 :=
  rfl

/-- Desired signal power $p(\boldsymbol{v}) \ge 0$ is always nonnegative. -/
lemma signalPower_nonneg {N : ℕ} (h v : EuclideanSpace ℂ (Fin (N + 1))) :
    0 ≤ signalPower h v :=
  sq_nonneg _

/-- Quadratic-form identity $\boldsymbol{v}^H (\boldsymbol{h} \boldsymbol{h}^H) \boldsymbol{v} =
|\langle \boldsymbol{v}, \boldsymbol{h} \rangle_{\mathbb{C}}|^2$ in $\mathbb{C}$. -/
theorem quadForm_channelCov_eq {N : ℕ} (h v : EuclideanSpace ℂ (Fin (N + 1))) :
    star v.ofLp ⬝ᵥ (channelCov h).mulVec v.ofLp = (signalPower h v : ℂ) := by
  have hnorm : (signalPower h v : ℂ) = ⟪v, h⟫_ℂ * star ⟪v, h⟫_ℂ := by
    rw [signalPower_apply, ← Complex.normSq_eq_norm_sq, ← starRingEnd_apply, Complex.mul_conj]
  rw [hnorm, PiLp.inner_apply, star_sum, Finset.sum_mul_sum]
  simp only [dotProduct, Matrix.mulVec, channelCov_apply, RCLike.inner_apply,
    starRingEnd_apply, Pi.star_apply, star_mul, star_star, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- Real quadratic-form identity $p(\boldsymbol{v}) = \mathrm{Re}(\boldsymbol{v}^H
\boldsymbol{G} \boldsymbol{v})$. -/
theorem signalPower_eq_re_quadForm {N : ℕ} (h v : EuclideanSpace ℂ (Fin (N + 1))) :
    signalPower h v = (star v.ofLp ⬝ᵥ (channelCov h).mulVec v.ofLp).re := by
  rw [quadForm_channelCov_eq, Complex.ofReal_re]

/-- The rank-one channel covariance matrix $\boldsymbol{G} = \boldsymbol{h} \boldsymbol{h}^H$
is positive semidefinite. -/
theorem posSemidef_channelCov {N : ℕ} (h : EuclideanSpace ℂ (Fin (N + 1))) :
    (channelCov h).PosSemidef := by
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg (isHermitian_channelCov h) fun x ↦ ?_
  have hx : star x ⬝ᵥ (channelCov h).mulVec x = (signalPower h (WithLp.toLp 2 x) : ℂ) :=
    quadForm_channelCov_eq h (WithLp.toLp 2 x)
  rw [hx]
  exact Complex.zero_le_real.mpr (signalPower_nonneg h (WithLp.toLp 2 x))

/-- Received signal-to-noise ratio $\mathrm{SNR}_k = |g_k|^2 / \sigma^2$ at user $U_k$ under
IRS phase shift vector $\boldsymbol{\theta}$. -/
noncomputable def userSNR {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ)
    (k : Fin K) : ℝ :=
  ‖effectiveChannel net θ k‖ ^ 2 / net.noisePower

/-- Definitional unfolding of `userSNR`. -/
lemma userSNR_def {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ) (k : Fin K) :
    userSNR net θ k = ‖effectiveChannel net θ k‖ ^ 2 / net.noisePower :=
  rfl

/-- Evaluation lemma for `userSNR`. -/
@[simp, grind =]
lemma userSNR_apply {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ) (k : Fin K) :
    userSNR net θ k = ‖effectiveChannel net θ k‖ ^ 2 / net.noisePower :=
  rfl

/-- Received user SNR is always nonnegative. -/
lemma userSNR_nonneg {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ) (k : Fin K) :
    0 ≤ userSNR net θ k :=
  div_nonneg (sq_nonneg _) net.noisePower_pos.le

/-- Expression of user SNR in terms of `signalPower`:
$\mathrm{SNR}_k = p_k(\boldsymbol{v}) / \sigma^2$. -/
theorem userSNR_eq_signalPower_div {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ)
    (k : Fin K) :
    userSNR net θ k = signalPower (stackedChannel net k) (extReflectionVec θ) / net.noisePower := by
  rw [userSNR_def, effectiveChannel_eq_inner, signalPower_apply]

/-- Quadratic-form expression for user SNR:
$\mathrm{SNR}_k = \mathrm{Re}(\boldsymbol{v}^H \boldsymbol{G}_k \boldsymbol{v}) / \sigma^2$. -/
theorem userSNR_eq_quadForm_div {K N : ℕ} (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ)
    (k : Fin K) :
    userSNR net θ k =
      (star (extReflectionVec θ).ofLp ⬝ᵥ
        (channelCov (stackedChannel net k)).mulVec (extReflectionVec θ).ofLp).re /
        net.noisePower := by
  rw [userSNR_eq_signalPower_div, signalPower_eq_re_quadForm]

/-- Minimum received signal power $\min_{k \in \mathcal{K}} p_k(\boldsymbol{v})$ across all
$K$ users (for $K \ge 1$). -/
noncomputable def minSignalPower {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N)
    (θ : Fin N → ℝ) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
    signalPower (stackedChannel net k) (extReflectionVec θ)

/-- Definitional unfolding of `minSignalPower`. -/
lemma minSignalPower_def {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ) :
    minSignalPower net θ =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦
        signalPower (stackedChannel net k) (extReflectionVec θ) :=
  rfl

/-- The minimum signal power across all users bounds each user's signal power from below. -/
lemma minSignalPower_le {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (θ : Fin N → ℝ)
    (k : Fin K) :
    minSignalPower net θ ≤ signalPower (stackedChannel net k) (extReflectionVec θ) :=
  Finset.inf'_le _ (Finset.mem_univ k)

/-- Universal lower-bound characterization of `minSignalPower`. -/
lemma le_minSignalPower_iff {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N)
    (θ : Fin N → ℝ) {r : ℝ} :
    r ≤ minSignalPower net θ ↔
      ∀ k : Fin K, r ≤ signalPower (stackedChannel net k) (extReflectionVec θ) := by
  rw [minSignalPower_def, Finset.le_inf'_iff]
  simp

/-- Minimum received signal power is always nonnegative. -/
lemma minSignalPower_nonneg {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N)
    (θ : Fin N → ℝ) :
    0 ≤ minSignalPower net θ :=
  (le_minSignalPower_iff net θ).mpr fun _ ↦ signalPower_nonneg _ _

/-- Scaling `minSignalPower` by $1/\sigma^2$ yields the minimum user SNR across all users. -/
theorem minSignalPower_div_noisePower_eq {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N)
    (θ : Fin N → ℝ) :
    minSignalPower net θ / net.noisePower =
      Finset.univ.inf' Finset.univ_nonempty fun k : Fin K ↦ userSNR net θ k := by
  have hpos : 0 < net.noisePower := net.noisePower_pos
  refine le_antisymm ?_ ?_
  · rw [Finset.le_inf'_iff]
    intro k _
    rw [userSNR_eq_signalPower_div]
    exact div_le_div_of_nonneg_right (minSignalPower_le net θ k) hpos.le
  · rw [le_div_iff₀ hpos, le_minSignalPower_iff]
    intro k
    rw [← le_div_iff₀ hpos, ← userSNR_eq_signalPower_div]
    exact Finset.inf'_le _ (Finset.mem_univ k)

/-- Discrete phase-shift feasibility predicate: $\theta_i \in \Phi_\alpha$ for all
$i \in \mathrm{Fin}\,N$. -/
def IsP1Feasible {N : ℕ} (α : ℕ) (θ : Fin N → ℝ) : Prop :=
  ∀ i : Fin N, θ i ∈ phaseAlphabet α

/-- Definitional unfolding of `IsP1Feasible`. -/
lemma isP1Feasible_def {N : ℕ} (α : ℕ) (θ : Fin N → ℝ) :
    IsP1Feasible α θ ↔ ∀ i : Fin N, θ i ∈ phaseAlphabet α :=
  Iff.rfl

/-- Characterization of `IsP1Feasible`. -/
@[simp, grind =]
lemma isP1Feasible_iff {N : ℕ} (α : ℕ) (θ : Fin N → ℝ) :
    IsP1Feasible α θ ↔ ∀ i : Fin N, θ i ∈ phaseAlphabet α :=
  Iff.rfl

/-- The constant phase configuration $\theta_i = 2\pi$ is always feasible for any $N$ and
$\alpha$. -/
lemma isP1Feasible_const_two_pi (N α : ℕ) :
    IsP1Feasible α (fun _ : Fin N ↦ 2 * Real.pi) :=
  fun _ ↦ two_pi_mem_phaseAlphabet α

/-- Global optimality predicate for the discrete max-min IRS reflection optimization problem:
$\boldsymbol{\theta}$ is feasible ($\theta_i \in \Phi_\alpha$) and maximizes
$\min_{k \in \mathcal{K}} \boldsymbol{v}^H \boldsymbol{G}_k \boldsymbol{v}$ over all feasible
phase configurations. -/
def IsP1Optimal {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ)
    (θ : Fin N → ℝ) : Prop :=
  IsP1Feasible α θ ∧
    ∀ θ' : Fin N → ℝ, IsP1Feasible α θ' → minSignalPower net θ' ≤ minSignalPower net θ

/-- Definitional unfolding of `IsP1Optimal`. -/
lemma isP1Optimal_def {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ)
    (θ : Fin N → ℝ) :
    IsP1Optimal net α θ ↔
      IsP1Feasible α θ ∧
        ∀ θ' : Fin N → ℝ, IsP1Feasible α θ' → minSignalPower net θ' ≤ minSignalPower net θ :=
  Iff.rfl

/-- Characterization of `IsP1Optimal`. -/
@[simp, grind =]
lemma isP1Optimal_iff {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ)
    (θ : Fin N → ℝ) :
    IsP1Optimal net α θ ↔
      IsP1Feasible α θ ∧
        ∀ θ' : Fin N → ℝ, IsP1Feasible α θ' → minSignalPower net θ' ≤ minSignalPower net θ :=
  Iff.rfl

/-- Existence of a globally optimal discrete phase shift vector for any $K \ge 1$, $N \ge 0$, and
quantization bit resolution $\alpha \ge 0$. -/
theorem exists_isP1Optimal {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ) :
    ∃ θ : Fin N → ℝ, IsP1Optimal net α θ := by
  obtain ⟨r₀, _, hr₀⟩ := Finset.exists_max_image (Finset.univ : Finset (IRSReflection N α))
    (fun r ↦ minSignalPower net r.phase) Finset.univ_nonempty
  refine ⟨r₀.phase, r₀.mem_alphabet, fun θ' hθ' ↦ ?_⟩
  exact hr₀ ⟨θ', hθ'⟩ (Finset.mem_univ _)

/-- The optimal objective value of the discrete max-min IRS reflection optimization problem. -/
noncomputable def p1OptVal {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ) : ℝ :=
  (Finset.univ : Finset (IRSReflection N α)).sup' Finset.univ_nonempty
    fun r ↦ minSignalPower net r.phase

/-- Definitional unfolding of `p1OptVal`. -/
lemma p1OptVal_def {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ) :
    p1OptVal net α =
      (Finset.univ : Finset (IRSReflection N α)).sup' Finset.univ_nonempty
        fun r ↦ minSignalPower net r.phase :=
  rfl

/-- Every feasible discrete phase configuration achieves minimum signal power at most `p1OptVal`. -/
theorem le_p1OptVal_of_isP1Feasible {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N)
    {α : ℕ} {θ : Fin N → ℝ} (hθ : IsP1Feasible α θ) :
    minSignalPower net θ ≤ p1OptVal net α :=
  Finset.le_sup' (fun r : IRSReflection N α ↦ minSignalPower net r.phase)
    (Finset.mem_univ (⟨θ, hθ⟩ : IRSReflection N α))

/-- `p1OptVal net α` is the greatest achievable minimum user signal power over all feasible
$\alpha$-bit phase configurations. -/
theorem isGreatest_p1OptVal {K N : ℕ} [NeZero K] (net : IrsMulticastNetwork K N) (α : ℕ) :
    IsGreatest {val : ℝ | ∃ θ : Fin N → ℝ, IsP1Feasible α θ ∧ minSignalPower net θ = val}
      (p1OptVal net α) := by
  refine ⟨?_, ?_⟩
  · obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun x : IRSReflection N α ↦ minSignalPower net x.phase
    exact ⟨r.phase, r.mem_alphabet, hr.symm⟩
  · rintro val ⟨θ, hθ, rfl⟩
    exact le_p1OptVal_of_isP1Feasible net hθ

/-- Equivalence between `IsP1Optimal` and attaining `p1OptVal`. -/
theorem isP1Optimal_iff_minSignalPower_eq_p1OptVal {K N : ℕ} [NeZero K]
    (net : IrsMulticastNetwork K N) (α : ℕ) (θ : Fin N → ℝ) :
    IsP1Optimal net α θ ↔ IsP1Feasible α θ ∧ minSignalPower net θ = p1OptVal net α := by
  constructor
  · rintro ⟨hθ, hmax⟩
    refine ⟨hθ, le_antisymm (le_p1OptVal_of_isP1Feasible net hθ) ?_⟩
    obtain ⟨r, _, hr⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      fun x : IRSReflection N α ↦ minSignalPower net x.phase
    rw [p1OptVal_def, hr]
    exact hmax r.phase r.mem_alphabet
  · rintro ⟨hθ, heq⟩
    exact ⟨hθ, fun θ' hθ' ↦ heq ▸ le_p1OptVal_of_isP1Feasible net hθ'⟩

end OptimizationProblem

section BenchmarkWitness

/-- Non-degenerate $2$-user, $2$-element IRS multicast benchmark network with unit transmit power,
unit noise power, BS-IRS channel $[1, j]^T$, and user channels $(1, [1, 0]^T)$ and
$(-1, [0, j]^T)$. -/
noncomputable def benchmarkNetwork : IrsMulticastNetwork 2 2 where
  bsToIrs := WithLp.toLp 2 ![1, Complex.I]
  userChannel := ![⟨1, WithLp.toLp 2 ![1, 0]⟩, ⟨-1, WithLp.toLp 2 ![0, Complex.I]⟩]
  transmitPower := 1
  transmitPower_nonneg := zero_le_one
  noisePower := 1
  noisePower_pos := zero_lt_one

/-- On `benchmarkNetwork` under $1$-bit phase quantization ($\alpha = 1$), the phase shift vector
$[2\pi, \pi]^T$ is globally optimal and attains optimal minimum signal power $4$. -/
theorem benchmarkNetwork_optimal_and_optVal :
    IsP1Optimal benchmarkNetwork 1 ![2 * Real.pi, Real.pi] ∧
      p1OptVal benchmarkNetwork 1 = 4 := by
  set θ₀ : Fin 2 → ℝ := ![2 * Real.pi, Real.pi]
  have hfeas : IsP1Feasible 1 θ₀ := by
    intro i
    fin_cases i
    · simp [θ₀, phaseAlphabet_one_eq]
    · simp [θ₀, phaseAlphabet_one_eq]
  have hpow0 : signalPower (stackedChannel benchmarkNetwork 0) (extReflectionVec θ₀) = 4 := by
    rw [signalPower_apply, ← effectiveChannel_eq_inner, effectiveChannel_def]
    simp [benchmarkNetwork, θ₀, reflectionMatrix_def, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Complex.exp_two_pi_mul_I]
    norm_num
  have hpow1 : signalPower (stackedChannel benchmarkNetwork 1) (extReflectionVec θ₀) = 4 := by
    rw [signalPower_apply, ← effectiveChannel_eq_inner, effectiveChannel_def]
    simp only [benchmarkNetwork, θ₀, reflectionMatrix_def, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, Real.sqrt_one, Complex.ofReal_one, one_mul, dotProduct,
      Matrix.mulVec_diagonal, Fin.sum_univ_two, Fin.isValue, Matrix.cons_val_zero,
      Pi.star_apply, Complex.star_def, map_zero, zero_mul, zero_add, Complex.conj_I,
      Complex.ofReal_mul, Complex.ofReal_ofNat, Complex.exp_two_pi_mul_I,
      Complex.exp_pi_mul_I]
    have hval : (-1 : ℂ) + -Complex.I * (-1 * Complex.I) = -2 := by
      calc (-1 : ℂ) + -Complex.I * (-1 * Complex.I)
        _ = -1 + Complex.I * Complex.I := by ring
        _ = -1 + (-1) := by rw [Complex.I_mul_I]
        _ = -2 := by ring
    rw [hval, norm_neg]
    norm_num
  have hmin0 : minSignalPower benchmarkNetwork θ₀ = 4 := by
    refine le_antisymm ?_ ?_
    · exact (minSignalPower_le benchmarkNetwork θ₀ 0).trans hpow0.le
    · rw [le_minSignalPower_iff]
      intro k
      fin_cases k
      · exact hpow0.ge
      · exact hpow1.ge
  have hopt : IsP1Optimal benchmarkNetwork 1 θ₀ := by
    refine ⟨hfeas, fun θ' hθ' ↦ ?_⟩
    rw [hmin0]
    refine (minSignalPower_le benchmarkNetwork θ' 0).trans ?_
    rw [signalPower_apply, ← effectiveChannel_eq_inner, effectiveChannel_def]
    have h01 := exp_mul_I_mem_neg_one_one_of_mem_phaseAlphabet_one (hθ' 0)
    simp only [benchmarkNetwork, reflectionMatrix_def, Matrix.cons_val_zero, Real.sqrt_one,
      Complex.ofReal_one, one_mul, dotProduct, Matrix.mulVec_diagonal,
      Fin.sum_univ_two, Fin.isValue, Pi.star_apply, star_one, mul_one,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, star_zero, zero_mul, add_zero]
    rcases h01 with hneg | hpos
    · rw [hneg]
      norm_num
    · rw [hpos]
      norm_num
  refine ⟨hopt, ?_⟩
  exact ((isP1Optimal_iff_minSignalPower_eq_p1OptVal benchmarkNetwork 1 θ₀).mp hopt).2.symm.trans
    hmin0

end BenchmarkWitness

end Papers.arxiv_2309_08275
