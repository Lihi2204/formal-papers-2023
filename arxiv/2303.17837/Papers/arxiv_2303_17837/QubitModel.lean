module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: W J P van Tonder, J Links, "Supersymmetry
   and integrability for a class of XY central spin models", arXiv:2303.17837 (v1),
   https://arxiv.org/abs/2303.17837. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.QuantumInformation.Basic
public import Papers.arxiv_2303_17837.Defs
public import Mathlib.Analysis.InnerProductSpace.Adjoint

/-!
# Concrete Multi-Qubit Spin-$1/2$ Hilbert Space Realization

This module constructs the canonical $(L + 1)$-qubit Hilbert space realization of
`CentralSpinSystem L` and `CentralSpinSystem.IsSpinHalfBath` on
`QuantumInformation.QubitSpace (L + 1)` via scaled Pauli operators
$S_j^\alpha = \frac{1}{2}\sigma_j^\alpha$ from `PaperLib.LinearAlgebra.QuantumInformation`.
-/

public section

namespace Papers.arxiv_2303_17837

open Complex BigOperators Finset QuantumInformation

/-- The spin-$1/2$ operator $S_i^\alpha = \frac{1}{2}\sigma_i^\alpha$ acting on site
$i \in \mathrm{Fin}(L + 1)$ of the $(L + 1)$-qubit Hilbert space
`QuantumInformation.QubitSpace (L + 1)`. -/
noncomputable def qubitSpinOp (n : ℕ) (i : Fin n) :
    SpinAxis → (QubitSpace n →ₗ[ℂ] QubitSpace n)
  | .x => ((1 / 2 : ℝ) : ℂ) • pauliXOp i
  | .y => ((1 / 2 : ℝ) : ℂ) • pauliYOp i
  | .z => ((1 / 2 : ℝ) : ℂ) • pauliZOp i

@[simp]
theorem qubitSpinOp_x (n : ℕ) (i : Fin n) :
    qubitSpinOp n i .x = ((1 / 2 : ℝ) : ℂ) • pauliXOp i := by rfl

@[simp]
theorem qubitSpinOp_y (n : ℕ) (i : Fin n) :
    qubitSpinOp n i .y = ((1 / 2 : ℝ) : ℂ) • pauliYOp i := by rfl

@[simp]
theorem qubitSpinOp_z (n : ℕ) (i : Fin n) :
    qubitSpinOp n i .z = ((1 / 2 : ℝ) : ℂ) • pauliZOp i := by rfl

@[simp]
private lemma end_mul_apply {n : ℕ} (f g : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (f * g) ψ = f (g ψ) := rfl

@[simp]
private lemma end_one_apply {n : ℕ} (ψ : QubitSpace n) :
    (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) ψ = ψ := rfl

private lemma bitSpin_sq (b : Bool) : (bitSpin b : ℂ) * (bitSpin b : ℂ) = 1 := by
  cases b <;> simp [bitSpin]

private lemma bitSpin_not (b : Bool) : (bitSpin (!b) : ℂ) = -(bitSpin b : ℂ) := by
  cases b <;> simp [bitSpin]

private lemma qubitSpinOp_sq (n : ℕ) (i : Fin n) (a : SpinAxis) :
    qubitSpinOp n i a * qubitSpinOp n i a =
      ((1 / 4 : ℝ) : ℂ) • (1 : QubitSpace n →ₗ[ℂ] QubitSpace n) := by
  ext ψ x
  cases a with
  | x =>
    simp only [qubitSpinOp, end_mul_apply, end_one_apply, LinearMap.smul_apply, pauliXOp_apply,
      bitFlip_bitFlip, PiLp.smul_apply, smul_eq_mul]
    push_cast
    ring
  | y =>
    simp only [qubitSpinOp, end_mul_apply, end_one_apply, LinearMap.smul_apply, pauliYOp_apply,
      bitFlip_same, bitFlip_bitFlip, bitSpin_not, PiLp.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    have hbs : (bitSpin (x i) : ℂ) * (bitSpin (x i) : ℂ) = 1 := bitSpin_sq (x i)
    push_cast
    linear_combination (-(1 / 4 : ℂ) * (bitSpin (x i) : ℂ) ^ 2 * ψ.ofLp x) * hI +
      ((1 / 4 : ℂ) * ψ.ofLp x) * hbs
  | z =>
    simp only [qubitSpinOp, end_mul_apply, end_one_apply, LinearMap.smul_apply, pauliZOp_apply,
      PiLp.smul_apply, smul_eq_mul]
    have hbs : (bitSpin (x i) : ℂ) * (bitSpin (x i) : ℂ) = 1 := bitSpin_sq (x i)
    push_cast
    linear_combination ((1 / 4 : ℂ) * ψ.ofLp x) * hbs

private lemma qubitSpinOp_anticomm (n : ℕ) (i : Fin n) {a b : SpinAxis} (hab : a ≠ b) :
    qubitSpinOp n i a * qubitSpinOp n i b + qubitSpinOp n i b * qubitSpinOp n i a = 0 := by
  ext ψ x
  cases a <;> cases b
  · contradiction
  · simp only [qubitSpinOp, LinearMap.add_apply, end_mul_apply, LinearMap.smul_apply,
      pauliXOp_apply, pauliYOp_apply, bitFlip_same, bitSpin_not, LinearMap.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul]
    ring
  · simp only [qubitSpinOp, LinearMap.add_apply, end_mul_apply, LinearMap.smul_apply,
      pauliXOp_apply, pauliZOp_apply, bitFlip_same, bitSpin_not, LinearMap.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul]
    ring
  · simp only [qubitSpinOp, LinearMap.add_apply, end_mul_apply, LinearMap.smul_apply,
      pauliXOp_apply, pauliYOp_apply, bitFlip_same, bitSpin_not, LinearMap.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul]
    ring
  · contradiction
  · simp only [qubitSpinOp, LinearMap.add_apply, end_mul_apply, LinearMap.smul_apply,
      pauliYOp_apply, pauliZOp_apply, bitFlip_same, bitSpin_not, LinearMap.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul]
    ring
  · simp only [qubitSpinOp, LinearMap.add_apply, end_mul_apply, LinearMap.smul_apply,
      pauliXOp_apply, pauliZOp_apply, bitFlip_same, bitSpin_not, LinearMap.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul]
    ring
  · simp only [qubitSpinOp, LinearMap.add_apply, end_mul_apply, LinearMap.smul_apply,
      pauliYOp_apply, pauliZOp_apply, bitFlip_same, bitSpin_not, LinearMap.zero_apply,
      PiLp.add_apply, PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul]
    ring
  · contradiction

private lemma qubitSpinOp_comm_same (n : ℕ) (i : Fin n) (a b : SpinAxis) :
    qubitSpinOp n i a * qubitSpinOp n i b - qubitSpinOp n i b * qubitSpinOp n i a =
      Complex.I • ∑ c : SpinAxis, (leviCivita a b c : ℂ) • qubitSpinOp n i c := by
  ext ψ x
  rw [sum_spinAxis]
  cases a <;> cases b
  · simp
  · simp only [qubitSpinOp_x, qubitSpinOp_y, qubitSpinOp_z, leviCivita_x_y_z,
      leviCivita_self_right, leviCivita_self_outer, LinearMap.sub_apply, end_mul_apply,
      LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
      bitFlip_same, bitFlip_bitFlip, bitSpin_not, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  · simp only [qubitSpinOp_x, qubitSpinOp_y, qubitSpinOp_z, leviCivita_x_z_y,
      leviCivita_self_right, leviCivita_self_outer, LinearMap.sub_apply, end_mul_apply,
      LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
      bitFlip_same, bitSpin_not, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination (-(1 / 2 : ℂ) * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x)) * hI
  · simp only [qubitSpinOp_x, qubitSpinOp_y, qubitSpinOp_z, leviCivita_y_x_z,
      leviCivita_self_right, leviCivita_self_outer, LinearMap.sub_apply, end_mul_apply,
      LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
      bitFlip_same, bitFlip_bitFlip, bitSpin_not, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul]
    push_cast
    ring
  · simp
  · simp only [qubitSpinOp_x, qubitSpinOp_y, qubitSpinOp_z, leviCivita_y_z_x,
      leviCivita_self_right, leviCivita_self_outer, LinearMap.sub_apply, end_mul_apply,
      LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
      bitFlip_same, bitSpin_not, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hbs : (bitSpin (x i) : ℂ) * (bitSpin (x i) : ℂ) = 1 := bitSpin_sq (x i)
    push_cast
    linear_combination ((1 / 2 : ℂ) * Complex.I * ψ.ofLp (bitFlip i x)) * hbs
  · simp only [qubitSpinOp_x, qubitSpinOp_y, qubitSpinOp_z, leviCivita_z_x_y,
      leviCivita_self_right, leviCivita_self_outer, LinearMap.sub_apply, end_mul_apply,
      LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
      bitFlip_same, bitSpin_not, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
    push_cast
    linear_combination ((1 / 2 : ℂ) * (bitSpin (x i) : ℂ) * ψ.ofLp (bitFlip i x)) * hI
  · simp only [qubitSpinOp_x, qubitSpinOp_y, qubitSpinOp_z, leviCivita_z_y_x,
      leviCivita_self_right, leviCivita_self_outer, LinearMap.sub_apply, end_mul_apply,
      LinearMap.smul_apply, LinearMap.add_apply, pauliXOp_apply, pauliYOp_apply, pauliZOp_apply,
      bitFlip_same, bitSpin_not, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    have hbs : (bitSpin (x i) : ℂ) * (bitSpin (x i) : ℂ) = 1 := bitSpin_sq (x i)
    push_cast
    linear_combination (-(1 / 2 : ℂ) * Complex.I * ψ.ofLp (bitFlip i x)) * hbs
  · simp

private lemma bitFlip_comm {n : ℕ} {i j : Fin n} (hij : i ≠ j) (x : Fin n → Bool) :
    bitFlip i (bitFlip j x) = bitFlip j (bitFlip i x) := by
  ext k
  by_cases hki : k = i
  · subst hki
    rw [bitFlip_same, bitFlip_ne _ hij, bitFlip_ne _ hij, bitFlip_same]
  · by_cases hkj : k = j
    · subst hkj
      rw [bitFlip_ne _ hij.symm, bitFlip_same, bitFlip_same, bitFlip_ne _ hij.symm]
    · rw [bitFlip_ne _ hki, bitFlip_ne _ hkj, bitFlip_ne _ hkj, bitFlip_ne _ hki]

private lemma qubitSpinOp_comm_ne (n : ℕ) {i j : Fin n} (hij : i ≠ j) (a b : SpinAxis) :
    qubitSpinOp n i a * qubitSpinOp n j b - qubitSpinOp n j b * qubitSpinOp n i a = 0 := by
  ext ψ x
  have hflip : bitFlip j (bitFlip i x) = bitFlip i (bitFlip j x) := bitFlip_comm hij.symm x
  cases a <;> cases b <;>
    simp only [qubitSpinOp, LinearMap.sub_apply, end_mul_apply, LinearMap.smul_apply,
      pauliXOp_apply, pauliYOp_apply, pauliZOp_apply, LinearMap.zero_apply, PiLp.sub_apply,
      PiLp.smul_apply, WithLp.ofLp_zero, Pi.zero_apply, smul_eq_mul, bitFlip_ne _ hij,
      bitFlip_ne _ hij.symm, hflip] <;>
    ring

/-- The canonical multi-qubit realization of `CentralSpinSystem L` on the $(L + 1)$-qubit Hilbert
space `QuantumInformation.QubitSpace (L + 1)`, with central spin at site $0$ and bath spins at
sites $j.succ$ for $j \in \mathrm{Fin}\,L$. -/
noncomputable def qubitCentralSpinSystem (L : ℕ) :
    CentralSpinSystem L (QubitSpace (L + 1) →ₗ[ℂ] QubitSpace (L + 1)) where
  S0 := qubitSpinOp (L + 1) 0
  S j := qubitSpinOp (L + 1) j.succ
  comm_S0 := qubitSpinOp_comm_same (L + 1) 0
  comm_S0_S a b j := qubitSpinOp_comm_ne (L + 1) (Fin.succ_ne_zero j).symm a b
  comm_S j k a b := by
    by_cases hjk : j = k
    · subst hjk
      simp [qubitSpinOp_comm_same (L + 1) j.succ a b]
    · have hsucc : j.succ ≠ k.succ := fun h => hjk (Fin.succ_inj.mp h)
      simp [hjk, qubitSpinOp_comm_ne (L + 1) hsucc a b]
  S0_sq := qubitSpinOp_sq (L + 1) 0
  S0_anticomm := qubitSpinOp_anticomm (L + 1) 0

@[simp]
theorem qubitCentralSpinSystem_S0 (L : ℕ) (a : SpinAxis) :
    (qubitCentralSpinSystem L).S0 a = qubitSpinOp (L + 1) 0 a := by rfl

@[simp]
theorem qubitCentralSpinSystem_S (L : ℕ) (j : Fin L) (a : SpinAxis) :
    (qubitCentralSpinSystem L).S j a = qubitSpinOp (L + 1) j.succ a := by rfl

/-- The canonical multi-qubit realization `qubitCentralSpinSystem L` satisfies the spin-$1/2$ bath
condition `IsSpinHalfBath`. -/
theorem qubitCentralSpinSystem_isSpinHalfBath (L : ℕ) :
    (qubitCentralSpinSystem L).IsSpinHalfBath where
  S_sq j := qubitSpinOp_sq (L + 1) j.succ
  S_anticomm j _ _ hab := qubitSpinOp_anticomm (L + 1) j.succ hab

/-! ## Anti-Linear Parity-Time Symmetry and Same-Hamiltonian $\pm E$ Spectral Pairing -/

/-- The anti-linear parity-time (PT) operator $\Theta = (\sigma_0^y \prod_{j=1}^L \sigma_j^x) K$ on
`QuantumInformation.QubitSpace (L + 1)`, acting on basis amplitudes by
$$(\Theta \psi)(x) = i\,\mathrm{bitSpin}(x_0)\,\overline{\psi(\neg x)},$$
where $(\neg x)_k = \neg(x_k)$ flips every qubit (Section 2, line 114; Section 4, line 309). -/
noncomputable def qubitPTMap (L : ℕ) (ψ : QubitSpace (L + 1)) : QubitSpace (L + 1) :=
  WithLp.toLp 2 fun x =>
    Complex.I * (bitSpin (x 0) : ℂ) * star (ψ.ofLp (fun k => !x k))

theorem qubitPTMap_apply (L : ℕ) (ψ : QubitSpace (L + 1)) (x : Fin (L + 1) → Bool) :
    (qubitPTMap L ψ).ofLp x =
      Complex.I * (bitSpin (x 0) : ℂ) * star (ψ.ofLp (fun k => !x k)) := by rfl

theorem qubitPTMap_add (L : ℕ) (ψ φ : QubitSpace (L + 1)) :
    qubitPTMap L (ψ + φ) = qubitPTMap L ψ + qubitPTMap L φ := by
  ext x
  simp only [qubitPTMap_apply, PiLp.add_apply, star_add]
  ring

theorem qubitPTMap_smul (L : ℕ) (z : ℂ) (ψ : QubitSpace (L + 1)) :
    qubitPTMap L (z • ψ) = star z • qubitPTMap L ψ := by
  ext x
  simp only [qubitPTMap_apply, PiLp.smul_apply, smul_eq_mul, star_mul']
  ring

theorem qubitPTMap_sum {ι : Type*} (L : ℕ) (s : Finset ι) (f : ι → QubitSpace (L + 1)) :
    qubitPTMap L (∑ i ∈ s, f i) = ∑ i ∈ s, qubitPTMap L (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    ext x
    simp [qubitPTMap_apply]
  | @insert a s ha ih =>
    rw [Finset.sum_insert ha, qubitPTMap_add, ih, Finset.sum_insert ha]

/-- $\Theta^2 = -I$ on `QubitSpace (L + 1)`, so $\Theta$ is bijective and preserves
non-vanishing. -/
theorem qubitPTMap_invol (L : ℕ) (ψ : QubitSpace (L + 1)) :
    qubitPTMap L (qubitPTMap L ψ) = -ψ := by
  ext x
  simp only [qubitPTMap_apply, Bool.not_not, star_mul', Complex.star_def,
    Complex.conj_conj, map_neg, Complex.conj_I, Complex.conj_ofReal, bitSpin_not, PiLp.neg_apply]
  have hI : Complex.I * Complex.I = -1 := Complex.I_mul_I
  have hbs : (bitSpin (x 0) : ℂ) * (bitSpin (x 0) : ℂ) = 1 := bitSpin_sq (x 0)
  have hfun : (fun k => x k) = x := rfl
  rw [hfun]
  linear_combination ((bitSpin (x 0) : ℂ) ^ 2 * ψ.ofLp x) * hI + (-(ψ.ofLp x)) * hbs

theorem qubitPTMap_ne_zero {L : ℕ} {ψ : QubitSpace (L + 1)} (hψ : ψ ≠ 0) :
    qubitPTMap L ψ ≠ 0 := by
  intro h0
  apply hψ
  have h1 : qubitPTMap L (qubitPTMap L ψ) = 0 := by
    rw [h0]
    ext x
    simp [qubitPTMap_apply]
  rw [qubitPTMap_invol] at h1
  exact neg_eq_zero.mp h1

private lemma bitFlip_comp_not {n : ℕ} (i : Fin n) (x : Fin n → Bool) :
    (fun k => !(bitFlip i x k)) = bitFlip i (fun k => !x k) := by
  ext k
  by_cases hki : k = i
  · subst hki; simp [bitFlip_same]
  · simp [bitFlip_ne _ hki]

private lemma qubitPTMap_S0 (L : ℕ) (a : SpinAxis) (ψ : QubitSpace (L + 1)) :
    qubitPTMap L ((qubitCentralSpinSystem L).S0 a ψ) =
      -((qubitCentralSpinSystem L).S0 a (qubitPTMap L ψ)) := by
  ext x
  cases a with
  | x =>
    simp only [qubitCentralSpinSystem_S0, qubitSpinOp_x, LinearMap.smul_apply,
      qubitPTMap_apply, pauliXOp_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      star_mul', Complex.star_def, Complex.conj_ofReal, bitFlip_same, bitSpin_not,
      bitFlip_comp_not]
    ring
  | y =>
    simp only [qubitCentralSpinSystem_S0, qubitSpinOp_y, LinearMap.smul_apply,
      qubitPTMap_apply, pauliYOp_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal, bitFlip_same,
      bitSpin_not, bitFlip_comp_not]
    ring
  | z =>
    simp only [qubitCentralSpinSystem_S0, qubitSpinOp_z, LinearMap.smul_apply,
      qubitPTMap_apply, pauliZOp_apply, PiLp.smul_apply, PiLp.neg_apply, smul_eq_mul,
      star_mul', Complex.star_def, map_neg, Complex.conj_ofReal, bitSpin_not]
    ring

private lemma qubitPTMap_S_x (L : ℕ) (j : Fin L) (ψ : QubitSpace (L + 1)) :
    qubitPTMap L ((qubitCentralSpinSystem L).S j .x ψ) =
      (qubitCentralSpinSystem L).S j .x (qubitPTMap L ψ) := by
  ext x
  have hne : (0 : Fin (L + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp only [qubitCentralSpinSystem_S, qubitSpinOp_x, LinearMap.smul_apply,
    qubitPTMap_apply, pauliXOp_apply, PiLp.smul_apply, smul_eq_mul,
    star_mul', Complex.star_def, Complex.conj_ofReal, bitFlip_ne _ hne, bitFlip_comp_not]
  ring

private lemma qubitPTMap_S_y (L : ℕ) (j : Fin L) (ψ : QubitSpace (L + 1)) :
    qubitPTMap L ((qubitCentralSpinSystem L).S j .y ψ) =
      (qubitCentralSpinSystem L).S j .y (qubitPTMap L ψ) := by
  ext x
  have hne : (0 : Fin (L + 1)) ≠ j.succ := (Fin.succ_ne_zero j).symm
  simp only [qubitCentralSpinSystem_S, qubitSpinOp_y, LinearMap.smul_apply,
    qubitPTMap_apply, pauliYOp_apply, PiLp.smul_apply, smul_eq_mul,
    star_mul', Complex.star_def, map_neg, Complex.conj_I, Complex.conj_ofReal, bitFlip_ne _ hne,
    bitSpin_not, bitFlip_comp_not]
  ring

/-- The anti-linear parity-time operator $\Theta$ anticommutes with the $XY$ central spin
Hamiltonian $H$ for **every** choice of coupling parameters `c : CouplingParams L`:
$$\Theta(H \psi) = -H(\Theta \psi)$$
(Section 2, line 114; Section 4, line 309). -/
theorem qubitPTMap_hamiltonian (L : ℕ) (c : CouplingParams L) (ψ : QubitSpace (L + 1)) :
    qubitPTMap L (hamiltonian (qubitCentralSpinSystem L) c ψ) =
      -(hamiltonian (qubitCentralSpinSystem L) c (qubitPTMap L ψ)) := by
  rw [hamiltonian_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply, end_mul_apply,
    qubitPTMap_add, qubitPTMap_smul, qubitPTMap_sum,
    Complex.star_def, Complex.conj_ofReal,
    qubitPTMap_S0, qubitPTMap_S_x, qubitPTMap_S_y,
    smul_neg, neg_add, ← Finset.sum_neg_distrib]

/-- **Same-Hamiltonian $\pm E$ spectral pairing theorem** (Section 4, line 309): on the multi-qubit
Hilbert space `QuantumInformation.QubitSpace (L + 1)`, if $\psi \ne 0$ is an eigenstate of $H$ with
real eigenvalue $E \in \mathbb{R}$, then $\Theta \psi \ne 0$ is an eigenstate of the **same**
Hamiltonian $H$ with eigenvalue $-E$. -/
theorem qubit_spectrum_pairing_neg_eigenvalue (L : ℕ) (c : CouplingParams L)
    (ψ : QubitSpace (L + 1)) (E : ℝ)
    (hψ : hamiltonian (qubitCentralSpinSystem L) c ψ = (E : ℂ) • ψ) :
    hamiltonian (qubitCentralSpinSystem L) c (qubitPTMap L ψ) = ((-E : ℝ) : ℂ) • qubitPTMap L ψ ∧
      (ψ ≠ 0 → qubitPTMap L ψ ≠ 0) := by
  refine ⟨?_, qubitPTMap_ne_zero⟩
  have h1 := qubitPTMap_hamiltonian L c ψ
  rw [hψ, qubitPTMap_smul, Complex.star_def, Complex.conj_ofReal] at h1
  have h2 := congr_arg Neg.neg h1
  simpa only [neg_neg, ← neg_smul, Complex.ofReal_neg] using h2.symm

/-! ## Hilbert-Space Adjointness and Non-Negativity of $H^2 - \mu^2 I$ (Section 2, line 149) -/

private def bitFlipEquiv {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := bitFlip i
  invFun := bitFlip i
  left_inv := bitFlip_bitFlip i
  right_inv := bitFlip_bitFlip i

private lemma inner_qubitSpinOp_self (n : ℕ) (i : Fin n) (a : SpinAxis)
    (φ ψ : QubitSpace n) :
    inner ℂ (qubitSpinOp n i a φ) ψ = inner ℂ φ (qubitSpinOp n i a ψ) := by
  cases a with
  | x =>
    simp only [PiLp.inner_apply, qubitSpinOp_x, LinearMap.smul_apply, pauliXOp_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    refine Fintype.sum_equiv (bitFlipEquiv i) _ _ fun x => ?_
    simp only [bitFlipEquiv, Equiv.coe_fn_mk, bitFlip_bitFlip]
    ring
  | y =>
    simp only [PiLp.inner_apply, qubitSpinOp_y, LinearMap.smul_apply, pauliYOp_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I]
    refine Fintype.sum_equiv (bitFlipEquiv i) _ _ fun x => ?_
    simp only [bitFlipEquiv, Equiv.coe_fn_mk, bitFlip_bitFlip, bitFlip_same, bitSpin_not]
    ring
  | z =>
    simp only [PiLp.inner_apply, qubitSpinOp_z, LinearMap.smul_apply, pauliZOp_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

private lemma inner_centralMinus_eq_centralPlus (L : ℕ) (φ ψ : QubitSpace (L + 1)) :
    inner ℂ (centralMinus (qubitCentralSpinSystem L) φ) ψ =
      inner ℂ φ (centralPlus (qubitCentralSpinSystem L) ψ) := by
  rw [centralMinus_def, centralPlus_def]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_I, qubitCentralSpinSystem_S0, inner_qubitSpinOp_self]
  ring

private lemma inner_bathFactorPlus_eq_bathFactorMinus (L : ℕ) (p : ModelParams L)
    (φ ψ : QubitSpace (L + 1)) :
    inner ℂ (bathFactorPlus (qubitCentralSpinSystem L) p φ) ψ =
      inner ℂ φ (bathFactorMinus (qubitCentralSpinSystem L) p ψ) := by
  rw [bathFactorPlus_def, bathFactorMinus_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, end_one_apply, inner_add_left, inner_add_right, inner_sum, sum_inner,
    inner_sub_right, inner_smul_left, inner_smul_right, map_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal, qubitCentralSpinSystem_S, inner_qubitSpinOp_self]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- On `QuantumInformation.QubitSpace (L + 1)`, the supercharges $\mathcal{A}^+$ and $\mathcal{A}^-$
are Hermitian adjoints of one another:
$$\langle \mathcal{A}^+ \varphi, \psi \rangle = \langle \varphi, \mathcal{A}^- \psi \rangle$$
(Section 2, Eq. (3) and line 149). -/
theorem inner_superchargePlus_eq_superchargeMinus (L : ℕ) (p : ModelParams L)
    (φ ψ : QubitSpace (L + 1)) :
    inner ℂ (superchargePlus (qubitCentralSpinSystem L) p φ) ψ =
      inner ℂ φ (superchargeMinus (qubitCentralSpinSystem L) p ψ) := by
  rw [superchargePlus_def, superchargeMinus_def, end_mul_apply, end_mul_apply]
  have hS0_bath : ∀ a : SpinAxis,
      (qubitCentralSpinSystem L).S0 a * bathFactorMinus (qubitCentralSpinSystem L) p =
        bathFactorMinus (qubitCentralSpinSystem L) p *
          (qubitCentralSpinSystem L).S0 a := fun a => by
    rw [bathFactorMinus_def]
    have hS : ∀ (b : SpinAxis) (j : Fin L),
        (qubitCentralSpinSystem L).S0 a * (qubitCentralSpinSystem L).S j b =
          (qubitCentralSpinSystem L).S j b * (qubitCentralSpinSystem L).S0 a := fun b j =>
      sub_eq_zero.mp ((qubitCentralSpinSystem L).comm_S0_S a b j)
    simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc,
      Finset.mul_sum, Finset.sum_mul, mul_one, one_mul, hS]
  have hcomm :
      centralPlus (qubitCentralSpinSystem L) * bathFactorMinus (qubitCentralSpinSystem L) p =
        bathFactorMinus (qubitCentralSpinSystem L) p * centralPlus (qubitCentralSpinSystem L) := by
    rw [centralPlus_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, hS0_bath .x, hS0_bath .y]
  calc inner ℂ
        (centralMinus (qubitCentralSpinSystem L)
          (bathFactorPlus (qubitCentralSpinSystem L) p φ)) ψ
      = inner ℂ (bathFactorPlus (qubitCentralSpinSystem L) p φ)
          (centralPlus (qubitCentralSpinSystem L) ψ) :=
        inner_centralMinus_eq_centralPlus L _ _
    _ = inner ℂ φ
          (bathFactorMinus (qubitCentralSpinSystem L) p
            (centralPlus (qubitCentralSpinSystem L) ψ)) :=
        inner_bathFactorPlus_eq_bathFactorMinus L p _ _
    _ = inner ℂ φ
          (centralPlus (qubitCentralSpinSystem L)
            (bathFactorMinus (qubitCentralSpinSystem L) p ψ)) := by
        rw [← end_mul_apply, ← hcomm, end_mul_apply]

/-- On `QuantumInformation.QubitSpace (L + 1)`, the supersymmetric anticommutator
$\{\mathcal{A}^+, \mathcal{A}^-\}$ has non-negative expectation value
$$\langle \psi, \{\mathcal{A}^+, \mathcal{A}^-\} \psi \rangle
= \|\mathcal{A}^- \psi\|^2 + \|\mathcal{A}^+ \psi\|^2 \ge 0$$
(Section 2, line 149). -/
theorem inner_supercharge_anticommutator_eq_norm_sq (L : ℕ) (p : ModelParams L)
    (ψ : QubitSpace (L + 1)) :
    inner ℂ ψ
        ((superchargePlus (qubitCentralSpinSystem L) p *
            superchargeMinus (qubitCentralSpinSystem L) p +
          superchargeMinus (qubitCentralSpinSystem L) p *
            superchargePlus (qubitCentralSpinSystem L) p) ψ) =
      ((‖superchargeMinus (qubitCentralSpinSystem L) p ψ‖ ^ 2 +
        ‖superchargePlus (qubitCentralSpinSystem L) p ψ‖ ^ 2 : ℝ) : ℂ) := by
  simp only [LinearMap.add_apply, end_mul_apply, inner_add_right]
  have h1 : inner ℂ ψ
      (superchargePlus (qubitCentralSpinSystem L) p
        (superchargeMinus (qubitCentralSpinSystem L) p ψ)) =
      inner ℂ (superchargeMinus (qubitCentralSpinSystem L) p ψ)
        (superchargeMinus (qubitCentralSpinSystem L) p ψ) := by
    rw [← inner_conj_symm, inner_superchargePlus_eq_superchargeMinus, inner_conj_symm]
  have h2 : inner ℂ ψ
      (superchargeMinus (qubitCentralSpinSystem L) p
        (superchargePlus (qubitCentralSpinSystem L) p ψ)) =
      inner ℂ (superchargePlus (qubitCentralSpinSystem L) p ψ)
        (superchargePlus (qubitCentralSpinSystem L) p ψ) :=
    (inner_superchargePlus_eq_superchargeMinus L p ψ _).symm
  rw [h1, h2, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

end Papers.arxiv_2303_17837
