module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v5), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.PerronFrobenius

/-!
# Double-Commutator Perturbation Identity and Single Mode Approximation

This module formalizes Corollary `cor:Pert` and Corollary `cor:SMA` from Section 2 of Heson,
Starr, and Thornton (`arXiv:2307.12773v5`), together with the spin-$1$ variational upper bound
from Section 4 and a concrete intended-domain witness at $L = 6, \ell = 1$.

## Main declarations

* `Papers.arxiv_2307_12773.singlet_perturbation_doubleCommutator`: Corollary `cor:Pert`,
  expressing $\langle\Theta_L, A^*(H^{\mathrm{FM}}(T_L) - E_0)A\Theta_L\rangle$ as
  $\frac{1}{2}\langle\Theta_L, [A^*, [H^{\mathrm{FM}}(T_L), A]]\Theta_L\rangle$ for any
  operator $A$ intertwined with $A^*$ by a symmetry unitary $U$.
* `Papers.arxiv_2307_12773.smaStructureFactor`, `Papers.arxiv_2307_12773.smaTrialEnergy`:
  structure factor $Z_L(\ell) = \|\widehat{S}^+_\ell \Theta_L\|^2$ and SMA trial energy
  $\mathcal{E}^{\mathrm{SMA}}_L(\ell)$.
* `Papers.arxiv_2307_12773.sma_numerator_formula`,
  `Papers.arxiv_2307_12773.sma_trial_energy_formula`,
  `Papers.arxiv_2307_12773.sma_trial_energy_pos`: Corollary `cor:SMA` (unconditional numerator
  identity, denominator-guarded normalized quotient identity, and strict positivity when
  $E_{\min}^{\mathrm{FM}}(0; T_L) < L/4$).
* `Papers.arxiv_2307_12773.widehatSpinPlus_singlet_mem_spinSector_one`,
  `Papers.arxiv_2307_12773.ringMinEnergy_one_sub_zero_le_smaTrialEnergy`: proof that
  $\widehat{S}^+_\ell \Theta_L \in \mathcal{H}_{\mathrm{tot}}(1)$ and yields a variational upper
  bound on $E_{\min}^{\mathrm{FM}}(1; T_L) - E_{\min}^{\mathrm{FM}}(0; T_L)$.
* `Papers.arxiv_2307_12773.sma_six_one_witness`: joint non-vacuity witness at $L = 6, \ell = 1$.

## Source correspondence

* Section 2 (Corollary `cor:Pert`, lines 712–773): double-commutator perturbation identity.
* Section 2 (Corollary `cor:SMA`, lines 511–556, 774–791): SMA energy formula on the spin ring.
* Section 4 (lines 1276–1279): spin-$1$ membership of the SMA trial vector $\widehat{S}^+_\ell
  \Theta_L$.

## Formalization Notes

* Line 556 claims $Z_L(\ell) > 0$ for all even $L$ and $\ell \in \{1, \dots, L - 1\}$, which fails
  at $L = 4, \ell = 2$ (see `Papers.arxiv_2307_12773.Counterexamples`); here the quotient
  formula explicitly guards `widehatSpinPlus L ℓ (singletGroundState hL) ≠ 0`, while the numerator
  identity holds unconditionally.
* Lines 708–709 and 774 use $U = \mathcal{R}\mathcal{F}$, which satisfies $U^* \widehat{S}^+_\ell
  U = e^{2\pi i\ell/L} \widehat{S}^-_{-\ell}$; here Corollary `cor:SMA` applies Corollary `cor:Pert`
  with the self-adjoint unitary $U = \mathcal{T}\mathcal{R}\mathcal{F}$ (`shiftedReflectFlipOp L`).
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

section DoubleCommutatorPerturbation

private lemma adjoint_comp_self_of_isometry {L : ℕ} {U : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hU : ∀ φ ψ : QubitSpace L, ⟪U φ, U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ) :
    LinearMap.adjoint U ∘ₗ U = LinearMap.id := by
  refine LinearMap.ext fun ψ ↦ ext_inner_left ℂ fun φ ↦ ?_
  rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right, hU, LinearMap.id_apply]

private lemma self_comp_adjoint_of_isometry {L : ℕ} {U : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hU : ∀ φ ψ : QubitSpace L, ⟪U φ, U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ) :
    U ∘ₗ LinearMap.adjoint U = LinearMap.id := by
  have hU1 := adjoint_comp_self_of_isometry hU
  have hinj : Function.Injective U := fun x y hxy ↦ by
    have h := congrArg (LinearMap.adjoint U) hxy
    simpa only [← LinearMap.comp_apply, hU1, LinearMap.id_apply] using h
  have hsurj : Function.Surjective U := LinearMap.injective_iff_surjective.mp hinj
  refine LinearMap.ext fun ψ ↦ ?_
  obtain ⟨φ, rfl⟩ := hsurj ψ
  have h : LinearMap.adjoint U (U φ) = φ := by
    simpa only [LinearMap.comp_apply, LinearMap.id_apply] using LinearMap.congr_fun hU1 φ
  simp only [LinearMap.comp_apply, LinearMap.id_apply, h]

private lemma adjoint_conj_swap {L : ℕ} {A U : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hA : LinearMap.adjoint A = LinearMap.adjoint U ∘ₗ A ∘ₗ U) :
    A = LinearMap.adjoint U ∘ₗ LinearMap.adjoint A ∘ₗ U := by
  have h1 := congrArg LinearMap.adjoint hA
  simpa only [LinearMap.adjoint_adjoint, LinearMap.adjoint_comp, LinearMap.comp_assoc] using h1

private lemma comm_of_unitary_conj {L : ℕ} {T U : QubitSpace L →ₗ[ℂ] QubitSpace L}
    (hU : ∀ φ ψ : QubitSpace L, ⟪U φ, U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hT : T = LinearMap.adjoint U ∘ₗ T ∘ₗ U) :
    U ∘ₗ T = T ∘ₗ U := by
  have hU2 := self_comp_adjoint_of_isometry hU
  calc
    U ∘ₗ T = U ∘ₗ (LinearMap.adjoint U ∘ₗ T ∘ₗ U) := by rw [← hT]
    _ = (U ∘ₗ LinearMap.adjoint U) ∘ₗ (T ∘ₗ U) := by simp only [LinearMap.comp_assoc]
    _ = T ∘ₗ U := by rw [hU2, LinearMap.id_comp]

private lemma inner_doubleCommutator_ground {L : ℕ} {H A : QubitSpace L →ₗ[ℂ] QubitSpace L}
    {Θ : QubitSpace L} {E : ℝ} (hHsym : H.IsSymmetric) (heig : H Θ = (E : ℂ) • Θ) :
    ⟪Θ, commutatorOp (LinearMap.adjoint A) (commutatorOp H A) Θ⟫_ℂ =
      ⟪Θ, LinearMap.adjoint A
          (((H - (E : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L))) (A Θ))⟫_ℂ +
        ⟪Θ, A
          (((H - (E : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L)))
            (LinearMap.adjoint A Θ))⟫_ℂ := by
  set H0 : QubitSpace L →ₗ[ℂ] QubitSpace L :=
    H - (E : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L)
  have hH0_comm : commutatorOp H0 A = commutatorOp H A := by
    rw [commutatorOp_def, commutatorOp_def]
    ext ψ x
    simp [H0, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.comp_apply, LinearMap.id_apply,
      map_sub]
  have hH0_Θ : H0 Θ = 0 := by
    simp [H0, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, heig]
  have hH0_sym : H0.IsSymmetric := by
    intro φ ψ
    simp only [H0, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_left,
      inner_sub_right, inner_smul_left, inner_smul_right, hHsym φ ψ, Complex.conj_ofReal]
  have hH0_left : ∀ φ : QubitSpace L, ⟪Θ, H0 φ⟫_ℂ = 0 := fun φ ↦ by
    rw [← hH0_sym, hH0_Θ, inner_zero_left]
  rw [← hH0_comm, commutatorOp_def, commutatorOp_def]
  simp only [LinearMap.sub_apply, LinearMap.comp_apply, map_sub, inner_sub_right, hH0_Θ, map_zero,
    inner_zero_right, hH0_left]
  ring

/-- **Corollary `cor:Pert`** (Section 2, lines 712–728): if a unitary $U$ on `QubitSpace L`
commutes with both $H^{\mathrm{FM}}(T_L)$ and $\mathcal{C}_{\mathrm{tot}}$ and satisfies
$A^* = U^* A U$, then for even $L$ the first-order perturbation numerator on the unique singlet
ground state $\Theta_L$ is given by the double-commutator identity
$$\langle \Theta_L, A^*(H^{\mathrm{FM}}(T_L) - E_{\min}^{\mathrm{FM}}(0; T_L))A\Theta_L\rangle
= \frac{1}{2}\langle \Theta_L, [A^*, [H^{\mathrm{FM}}(T_L), A]]\Theta_L\rangle.$$ -/
theorem singlet_perturbation_doubleCommutator {L : ℕ} (hL : Even L)
    (A U : QubitSpace L →ₗ[ℂ] QubitSpace L)
    (hU_unit : ∀ φ ψ : QubitSpace L, ⟪U φ, U ψ⟫_ℂ = ⟪φ, ψ⟫_ℂ)
    (hA : LinearMap.adjoint A = LinearMap.adjoint U ∘ₗ A ∘ₗ U)
    (hH : ringHamiltonian L = LinearMap.adjoint U ∘ₗ ringHamiltonian L ∘ₗ U)
    (hC : casimirOp L = LinearMap.adjoint U ∘ₗ casimirOp L ∘ₗ U) :
    ⟪singletGroundState hL,
        LinearMap.adjoint A
          ((ringHamiltonian L -
              (ringMinEnergy L 0 : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L))
            (A (singletGroundState hL)))⟫_ℂ =
      (1 / 2 : ℂ) *
        ⟪singletGroundState hL,
          commutatorOp (LinearMap.adjoint A) (commutatorOp (ringHamiltonian L) A)
            (singletGroundState hL)⟫_ℂ := by
  set Θ := singletGroundState hL
  set E0 := ringMinEnergy L 0
  set H0 : QubitSpace L →ₗ[ℂ] QubitSpace L :=
    ringHamiltonian L - (E0 : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L)
  have hUH : U ∘ₗ ringHamiltonian L = ringHamiltonian L ∘ₗ U := comm_of_unitary_conj hU_unit hH
  have hUC : U ∘ₗ casimirOp L = casimirOp L ∘ₗ U := comm_of_unitary_conj hU_unit hC
  have hUΘ_sing : U Θ ∈ spinSector L 0 := by
    rw [mem_spinSector_zero_iff]
    have h0 : casimirOp L Θ = 0 :=
      mem_spinSector_zero_iff.mp (singletGroundState_mem_spinSector hL)
    calc
      casimirOp L (U Θ) = (casimirOp L ∘ₗ U) Θ := rfl
      _ = (U ∘ₗ casimirOp L) Θ := by rw [hUC]
      _ = U (casimirOp L Θ) := rfl
      _ = 0 := by rw [h0, map_zero]
  have hUΘ_eig : ringHamiltonian L (U Θ) = (E0 : ℂ) • U Θ := by
    calc
      ringHamiltonian L (U Θ) = (ringHamiltonian L ∘ₗ U) Θ := rfl
      _ = (U ∘ₗ ringHamiltonian L) Θ := by rw [hUH]
      _ = U (ringHamiltonian L Θ) := rfl
      _ = U ((E0 : ℂ) • Θ) := by rw [ringHamiltonian_singletGroundState hL]
      _ = (E0 : ℂ) • U Θ := map_smul U (E0 : ℂ) Θ
  have hspan : U Θ ∈ Submodule.span ℂ {Θ} := by
    have hset := singlet_ground_eigenspace_eq_span hL
    have hmem : U Θ ∈ {ψ : QubitSpace L | ψ ∈ spinSector L 0 ∧
        ringHamiltonian L ψ = (E0 : ℂ) • ψ} := ⟨hUΘ_sing, hUΘ_eig⟩
    rw [hset] at hmem
    exact hmem
  obtain ⟨c, hc⟩ := Submodule.mem_span_singleton.mp hspan
  have hc_norm : ‖c‖ = 1 := by
    have hnormU : ‖U Θ‖ = ‖Θ‖ := by
      have hsq : ‖U Θ‖ ^ 2 = ‖Θ‖ ^ 2 := by
        have h1 : ((‖U Θ‖ ^ 2 : ℝ) : ℂ) = ⟪U Θ, U Θ⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        have h2 : ((‖Θ‖ ^ 2 : ℝ) : ℂ) = ⟪Θ, Θ⟫_ℂ := by
          rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
        exact Complex.ofReal_inj.mp (by rw [h1, hU_unit, ← h2])
      nlinarith [norm_nonneg (U Θ), norm_nonneg Θ]
    rw [← hc, norm_smul, singletGroundState_norm hL, mul_one] at hnormU
    exact hnormU
  have hc_mul : star c * c = 1 := by
    rw [Complex.star_def, Complex.conj_mul', hc_norm]
    norm_num
  have hA_conj : A = LinearMap.adjoint U ∘ₗ LinearMap.adjoint A ∘ₗ U := adjoint_conj_swap hA
  have hU2 := self_comp_adjoint_of_isometry hU_unit
  have hH0_conj : H0 = LinearMap.adjoint U ∘ₗ H0 ∘ₗ U := by
    have hU1 := adjoint_comp_self_of_isometry hU_unit
    simp only [H0, LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.smul_comp, LinearMap.comp_smul,
      LinearMap.id_comp, hU1]
    rw [← hH]
  have hsym_term : ⟪Θ, A (H0 (LinearMap.adjoint A Θ))⟫_ℂ =
      ⟪Θ, LinearMap.adjoint A (H0 (A Θ))⟫_ℂ := by
    have hconj : A ∘ₗ H0 ∘ₗ LinearMap.adjoint A =
        LinearMap.adjoint U ∘ₗ (LinearMap.adjoint A ∘ₗ H0 ∘ₗ A) ∘ₗ U := by
      have hstep : A ∘ₗ H0 ∘ₗ LinearMap.adjoint A =
          (LinearMap.adjoint U ∘ₗ LinearMap.adjoint A ∘ₗ U) ∘ₗ
            (LinearMap.adjoint U ∘ₗ H0 ∘ₗ U) ∘ₗ (LinearMap.adjoint U ∘ₗ A ∘ₗ U) :=
        congrArg₂ LinearMap.comp hA_conj (congrArg₂ LinearMap.comp hH0_conj hA)
      calc
        A ∘ₗ H0 ∘ₗ LinearMap.adjoint A
            = (LinearMap.adjoint U ∘ₗ LinearMap.adjoint A ∘ₗ U) ∘ₗ
                (LinearMap.adjoint U ∘ₗ H0 ∘ₗ U) ∘ₗ (LinearMap.adjoint U ∘ₗ A ∘ₗ U) := hstep
        _ = LinearMap.adjoint U ∘ₗ LinearMap.adjoint A ∘ₗ (U ∘ₗ LinearMap.adjoint U) ∘ₗ H0 ∘ₗ
              (U ∘ₗ LinearMap.adjoint U) ∘ₗ A ∘ₗ U := by
              simp only [LinearMap.comp_assoc]
        _ = LinearMap.adjoint U ∘ₗ (LinearMap.adjoint A ∘ₗ H0 ∘ₗ A) ∘ₗ U := by
              rw [hU2]; simp only [LinearMap.id_comp, LinearMap.comp_assoc]
    calc
      ⟪Θ, A (H0 (LinearMap.adjoint A Θ))⟫_ℂ
          = ⟪Θ, (A ∘ₗ H0 ∘ₗ LinearMap.adjoint A) Θ⟫_ℂ := rfl
      _ = ⟪Θ, (LinearMap.adjoint U ∘ₗ (LinearMap.adjoint A ∘ₗ H0 ∘ₗ A) ∘ₗ U) Θ⟫_ℂ := by
            rw [hconj]
      _ = ⟪U Θ, LinearMap.adjoint A (H0 (A (U Θ)))⟫_ℂ := by
            simp only [LinearMap.comp_apply, LinearMap.adjoint_inner_right]
      _ = ⟪c • Θ, LinearMap.adjoint A (H0 (A (c • Θ)))⟫_ℂ := by rw [← hc]
      _ = star c * c * ⟪Θ, LinearMap.adjoint A (H0 (A Θ))⟫_ℂ := by
            simp only [map_smul, inner_smul_left, inner_smul_right, RCLike.star_def]
            ring
      _ = ⟪Θ, LinearMap.adjoint A (H0 (A Θ))⟫_ℂ := by rw [hc_mul, one_mul]
  have hdouble := inner_doubleCommutator_ground (A := A) (isSymmetric_ringHamiltonian L)
    (ringHamiltonian_singletGroundState hL)
  rw [hsym_term] at hdouble
  linear_combination -(1 / 2 : ℂ) * hdouble

end DoubleCommutatorPerturbation

section SingleModeApproximation

/-- The single-mode-approximation structure factor
$Z_L(\ell) = \|\widehat{S}^+_\ell \Theta_L\|^2$ (Section 2, line 547). -/
noncomputable def smaStructureFactor {L : ℕ} (hL : Even L) (ℓ : ℤ) : ℝ :=
  ‖widehatSpinPlus L ℓ (singletGroundState hL)‖ ^ 2

/-- Unfolding lemma for `smaStructureFactor`. -/
lemma smaStructureFactor_def {L : ℕ} (hL : Even L) (ℓ : ℤ) :
    smaStructureFactor hL ℓ = ‖widehatSpinPlus L ℓ (singletGroundState hL)‖ ^ 2 := by rfl

/-- The single-mode-approximation trial energy above the singlet ground state
$$\mathcal{E}^{\mathrm{SMA}}_L(\ell) =
\frac{\langle \Theta_L, \widehat{S}^-_{-\ell}(H^{\mathrm{FM}}(T_L) -
E_{\min}^{\mathrm{FM}}(0; T_L))\widehat{S}^+_\ell \Theta_L\rangle}
{\|\widehat{S}^+_\ell \Theta_L\|^2}$$
(Section 2, Corollary `cor:SMA`, lines 515–520). -/
noncomputable def smaTrialEnergy {L : ℕ} (hL : Even L) (ℓ : ℤ) : ℝ :=
  (⟪singletGroundState hL,
      widehatSpinMinus L (-ℓ)
        ((ringHamiltonian L -
            (ringMinEnergy L 0 : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L))
          (widehatSpinPlus L ℓ (singletGroundState hL)))⟫_ℂ).re /
    smaStructureFactor hL ℓ

/-- Unfolding lemma for `smaTrialEnergy`. -/
lemma smaTrialEnergy_def {L : ℕ} (hL : Even L) (ℓ : ℤ) :
    smaTrialEnergy hL ℓ =
      (⟪singletGroundState hL,
          widehatSpinMinus L (-ℓ)
            ((ringHamiltonian L -
                (ringMinEnergy L 0 : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L))
              (widehatSpinPlus L ℓ (singletGroundState hL)))⟫_ℂ).re /
        smaStructureFactor hL ℓ := by rfl

/-- Unconditional SMA numerator identity (Corollary `cor:SMA`, Section 2, lines 511–528):
for every even $L \ge 2$ and $\ell \in \mathbb{Z}$,
$$\langle \Theta_L, \widehat{S}^-_{-\ell}(H^{\mathrm{FM}}(T_L) -
E_{\min}^{\mathrm{FM}}(0; T_L))\widehat{S}^+_\ell \Theta_L\rangle
= \frac{8}{3}\left(\frac{L}{4} - E_{\min}^{\mathrm{FM}}(0; T_L)\right)
\sin^2\!\left(\frac{\pi \ell}{L}\right).$$ -/
theorem sma_numerator_formula {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) (ℓ : ℤ) :
    ⟪singletGroundState hL,
        widehatSpinMinus L (-ℓ)
          ((ringHamiltonian L -
              (ringMinEnergy L 0 : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L))
            (widehatSpinPlus L ℓ (singletGroundState hL)))⟫_ℂ =
      (((8 / 3 : ℝ) * ((L : ℝ) / 4 - ringMinEnergy L 0) *
        Real.sin (Real.pi * (ℓ : ℝ) / (L : ℝ)) ^ 2 : ℝ) : ℂ) := by
  have hU_adj : LinearMap.adjoint (shiftedReflectFlipOp L) = shiftedReflectFlipOp L :=
    adjoint_shiftedReflectFlipOp_of_even hL
  have hU_sq : shiftedReflectFlipOp L ∘ₗ shiftedReflectFlipOp L = LinearMap.id :=
    shiftedReflectFlipOp_comp_self_of_even hL
  have hA : LinearMap.adjoint (widehatSpinPlus L ℓ) =
      LinearMap.adjoint (shiftedReflectFlipOp L) ∘ₗ widehatSpinPlus L ℓ ∘ₗ
        shiftedReflectFlipOp L := by
    rw [adjoint_widehatSpinPlus, hU_adj,
      shiftedReflectFlipOp_conj_widehatSpinPlus hL (by omega) ℓ]
  have hH : ringHamiltonian L =
      LinearMap.adjoint (shiftedReflectFlipOp L) ∘ₗ ringHamiltonian L ∘ₗ
        shiftedReflectFlipOp L := by
    rw [hU_adj, ← LinearMap.comp_assoc, shiftedReflectFlipOp_comp_ringHamiltonian,
      LinearMap.comp_assoc, hU_sq, LinearMap.comp_id]
  have hC : casimirOp L =
      LinearMap.adjoint (shiftedReflectFlipOp L) ∘ₗ casimirOp L ∘ₗ
        shiftedReflectFlipOp L := by
    rw [hU_adj, ← LinearMap.comp_assoc, shiftedReflectFlipOp_comp_casimirOp,
      LinearMap.comp_assoc, hU_sq, LinearMap.comp_id]
  have hpert := singlet_perturbation_doubleCommutator hL (widehatSpinPlus L ℓ)
    (shiftedReflectFlipOp L) (inner_shiftedReflectFlipOp L) hA hH hC
  rw [adjoint_widehatSpinPlus] at hpert
  rw [hpert, doubleCommutator_widehatSpinMinus_ringHamiltonian_widehatSpinPlus hL2 ℓ]
  set Θ := singletGroundState hL
  have hΘ_sing : Θ ∈ spinSector L 0 := singletGroundState_mem_spinSector hL
  set q : ℂ := Complex.exp (2 * Real.pi * Complex.I * (ℓ : ℂ) / (L : ℂ))
  set qinv : ℂ := Complex.exp (2 * Real.pi * Complex.I * ((-ℓ : ℤ) : ℂ) / (L : ℂ))
  set s : ℝ := Real.sin (Real.pi * (ℓ : ℝ) / (L : ℝ)) ^ 2
  have hmul : (1 - q) * (1 - qinv) = ((4 * s : ℝ) : ℂ) := by
    simpa [q, qinv, s] using one_sub_qRoot_mul_inv L ℓ
  have hadd : (1 - q) + (1 - qinv) = ((4 * s : ℝ) : ℂ) := by
    simpa [q, qinv, s] using one_sub_qRoot_add_inv L ℓ
  have hsum :
      ⟪Θ, (∑ α : Fin L,
            ((2 * (1 - q) * (1 - qinv)) • (spinZ α ∘ₗ spinZ (finRotate L α)) +
              (1 - q) • (spinMinus α ∘ₗ spinPlus (finRotate L α)) +
              (1 - qinv) • (spinPlus α ∘ₗ spinMinus (finRotate L α)))) Θ⟫_ℂ =
        (16 * (s : ℂ)) * ∑ α : Fin L, ⟪Θ, spinZ α (spinZ (finRotate L α) Θ)⟫_ℂ := by
    rw [LinearMap.sum_apply, inner_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ ↦ ?_
    simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.comp_apply, inner_add_right,
      inner_smul_right, singlet_inner_spinMinus_spinPlus_eq_two_spinZ hΘ_sing,
      singlet_inner_spinPlus_spinMinus_eq_two_spinZ hΘ_sing]
    have hcoeff : 2 * (1 - q) * (1 - qinv) + (1 - q) * 2 + (1 - qinv) * 2 = 16 * (s : ℂ) := by
      have hmul' : (1 - q) * (1 - qinv) = 4 * (s : ℂ) := by simpa using hmul
      have hadd' : (1 - q) + (1 - qinv) = 4 * (s : ℂ) := by simpa using hadd
      linear_combination 2 * hmul' + 2 * hadd'
    linear_combination ⟪Θ, spinZ α (spinZ (finRotate L α) Θ)⟫_ℂ * hcoeff
  rw [hsum, singlet_sum_spinZ_ring hΘ_sing (singletGroundState_norm hL)
    (ringHamiltonian_singletGroundState hL)]
  push_cast
  ring

/-- **Corollary `cor:SMA`** (Section 2, lines 511–555): for even $L \ge 2$ and $\ell \in \mathbb{Z}$
with nonvanishing trial state $\widehat{S}^+_\ell \Theta_L \ne 0$, the denominator
$Z_L(\ell) = \|\widehat{S}^+_\ell \Theta_L\|^2$ is strictly positive and the
single-mode-approximation trial energy equals
$$\mathcal{E}^{\mathrm{SMA}}_L(\ell) =
\frac{8}{3}\left(\frac{L}{4} - E_{\min}^{\mathrm{FM}}(0; T_L)\right)
\frac{\sin^2(\pi \ell / L)}{Z_L(\ell)}.$$ -/
theorem sma_trial_energy_formula {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) (ℓ : ℤ)
    (hZ : widehatSpinPlus L ℓ (singletGroundState hL) ≠ 0) :
    0 < smaStructureFactor hL ℓ ∧
      smaTrialEnergy hL ℓ =
        (8 / 3 : ℝ) * ((L : ℝ) / 4 - ringMinEnergy L 0) *
          (Real.sin (Real.pi * (ℓ : ℝ) / (L : ℝ)) ^ 2 / smaStructureFactor hL ℓ) := by
  refine ⟨by rw [smaStructureFactor_def]; exact pow_pos (norm_pos_iff.mpr hZ) 2, ?_⟩
  rw [smaTrialEnergy_def, sma_numerator_formula hL hL2 ℓ, Complex.ofReal_re]
  ring

/-- Strict positivity of the SMA trial energy $\mathcal{E}^{\mathrm{SMA}}_L(\ell) > 0$ whenever
$E_{\min}^{\mathrm{FM}}(0; T_L) < L/4$, $1 \le \ell < L$, and
$\widehat{S}^+_\ell \Theta_L \ne 0$. -/
theorem sma_trial_energy_pos {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) {ℓ : ℤ}
    (hℓ1 : 1 ≤ ℓ) (hℓ2 : ℓ < (L : ℤ))
    (hE : ringMinEnergy L 0 < (L : ℝ) / 4)
    (hZ : widehatSpinPlus L ℓ (singletGroundState hL) ≠ 0) :
    0 < smaTrialEnergy hL ℓ := by
  obtain ⟨hZ_pos, hform⟩ := sma_trial_energy_formula hL hL2 ℓ hZ
  rw [hform]
  have hLpos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  have hℓpos : (0 : ℝ) < (ℓ : ℝ) := by exact_mod_cast (show (0 : ℤ) < ℓ by omega)
  have hℓlt : (ℓ : ℝ) < (L : ℝ) := by exact_mod_cast hℓ2
  have harg_pos : 0 < Real.pi * (ℓ : ℝ) / (L : ℝ) := by positivity
  have harg_lt : Real.pi * (ℓ : ℝ) / (L : ℝ) < Real.pi := by
    rw [div_lt_iff₀ hLpos]
    nlinarith [Real.pi_pos]
  have hsin_pos : 0 < Real.sin (Real.pi * (ℓ : ℝ) / (L : ℝ)) :=
    Real.sin_pos_of_pos_of_lt_pi harg_pos harg_lt
  have hE_pos : 0 < (L : ℝ) / 4 - ringMinEnergy L 0 := sub_pos.mpr hE
  positivity

/-- The momentum-$\ell$ spin-raising operator maps any spin singlet $\Theta \in
\mathcal{H}_{\mathrm{tot}}(0)$ into the spin-$1$ highest-weight sector
$\mathcal{H}_{\mathrm{hw}}(2) \subseteq \mathcal{H}_{\mathrm{tot}}(1)$ (Section 4, line 1279). -/
theorem widehatSpinPlus_singlet_mem_spinSector_one {L : ℕ} {Θ : QubitSpace L}
    (hΘ : Θ ∈ spinSector L 0) (ℓ : ℤ) :
    widehatSpinPlus L ℓ Θ ∈ spinSector L 1 := by
  have hmem_hw : widehatSpinPlus L ℓ Θ ∈ highestWeightSector L 2 := by
    rw [mem_highestWeightSector_iff]
    obtain ⟨hP, hZ⟩ := mem_spinSector_zero_iff_plus_and_z.mp hΘ
    constructor
    · have hcomm := commutatorOp_widehatSpinPlus L 0 ℓ
      rw [widehatSpinPlus_zero, commutatorOp_def] at hcomm
      have happly := LinearMap.congr_fun hcomm Θ
      simp only [LinearMap.sub_apply, LinearMap.comp_apply, LinearMap.zero_apply, hP, map_zero,
        sub_zero] at happly
      exact happly
    · have hcommZ : commutatorOp (totalSpinZ L) (widehatSpinPlus L ℓ) = widehatSpinPlus L ℓ := by
        rw [widehatSpinPlus_def, commutatorOp_def, linearMap_comp_sum, linearMap_sum_comp,
          ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        rw [LinearMap.comp_smul, LinearMap.smul_comp, ← smul_sub]
        congr 1
        have hsite : commutatorOp (totalSpinZ L) (spinPlus α) = spinPlus α := by
          rw [totalSpinZ_def, commutatorOp_def, linearMap_sum_comp, linearMap_comp_sum,
            ← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single α
            (fun β _ hβα ↦ by
              have h := spinZ_spinPlus_comm hβα
              exact sub_eq_zero.mpr h)
            (fun h ↦ absurd (Finset.mem_univ α) h)]
          exact commutatorOp_spinZ_spinPlus_same α
        exact hsite
      have happly := LinearMap.congr_fun hcommZ Θ
      rw [commutatorOp_apply, hZ, map_zero, sub_zero] at happly
      rw [happly]
      norm_num
  have hle := highestWeightSector_le_spinSectorHalf L 2 hmem_hw
  rwa [spinSector_eq_spinSectorHalf]

/-- Variational spin-$1$ upper bound from the single mode approximation: whenever
$\widehat{S}^+_\ell \Theta_L \ne 0$,
$$E_{\min}^{\mathrm{FM}}(1; T_L) - E_{\min}^{\mathrm{FM}}(0; T_L) \le
\mathcal{E}^{\mathrm{SMA}}_L(\ell).$$ -/
theorem ringMinEnergy_one_sub_zero_le_smaTrialEnergy {L : ℕ} (hL : Even L) (ℓ : ℤ)
    (hZ : widehatSpinPlus L ℓ (singletGroundState hL) ≠ 0) :
    ringMinEnergy L 1 - ringMinEnergy L 0 ≤ smaTrialEnergy hL ℓ := by
  set Θ := singletGroundState hL
  set φ := widehatSpinPlus L ℓ Θ
  set H0 : QubitSpace L →ₗ[ℂ] QubitSpace L :=
    ringHamiltonian L - (ringMinEnergy L 0 : ℂ) • (LinearMap.id : QubitSpace L →ₗ[ℂ] QubitSpace L)
  have hφ_mem : φ ∈ spinSector L 1 :=
    widehatSpinPlus_singlet_mem_spinSector_one (singletGroundState_mem_spinSector hL) ℓ
  have hle : ringMinEnergy L 1 ≤ rayleighQuotient (ringHamiltonian L) φ := by
    rw [ringMinEnergy_def]
    exact minEnergy_le_rayleighQuotient (isSymmetric_ringHamiltonian L)
      (mapsTo_spinSector_ringHamiltonian L 1) hφ_mem hZ
  have hsma_eq : smaTrialEnergy hL ℓ =
      rayleighQuotient (ringHamiltonian L) φ - ringMinEnergy L 0 := by
    rw [smaTrialEnergy_def, smaStructureFactor_def, rayleighQuotient_def]
    have hinner :
        ⟪Θ, widehatSpinMinus L (-ℓ) (H0 φ)⟫_ℂ =
          ⟪φ, ringHamiltonian L φ⟫_ℂ - (ringMinEnergy L 0 : ℂ) * ⟪φ, φ⟫_ℂ := by
      have hadj := LinearMap.adjoint_inner_right (widehatSpinPlus L ℓ) Θ (H0 φ)
      rw [adjoint_widehatSpinPlus] at hadj
      rw [hadj]
      simp only [H0, LinearMap.sub_apply, LinearMap.smul_apply, LinearMap.id_apply, inner_sub_right,
        inner_smul_right]
      rfl
    have hnorm_sq : (⟪φ, φ⟫_ℂ).re = ‖φ‖ ^ 2 := by
      have h : ⟪φ, φ⟫_ℂ = ((‖φ‖ ^ 2 : ℝ) : ℂ) := by
        rw [inner_self_eq_norm_sq_to_K]; push_cast; rfl
      rw [h, Complex.ofReal_re]
    have hre : (⟪Θ, widehatSpinMinus L (-ℓ) (H0 φ)⟫_ℂ).re =
        (⟪φ, ringHamiltonian L φ⟫_ℂ).re - ringMinEnergy L 0 * ‖φ‖ ^ 2 := by
      rw [hinner, Complex.sub_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero, hnorm_sq]
    have hφ_pos : ‖φ‖ ^ 2 ≠ 0 := (pow_pos (norm_pos_iff.mpr hZ) 2).ne'
    change (⟪Θ, widehatSpinMinus L (-ℓ) (H0 φ)⟫_ℂ).re / ‖φ‖ ^ 2 =
      (⟪φ, ringHamiltonian L φ⟫_ℂ).re / ‖φ‖ ^ 2 - ringMinEnergy L 0
    rw [hre, sub_div, mul_div_cancel_right₀ _ hφ_pos]
  linarith

/-- Joint intended-domain non-vacuity witness at $L = 6, \ell = 1$: all hypotheses of
`sma_trial_energy_formula`, `sma_trial_energy_pos`, and
`ringMinEnergy_one_sub_zero_le_smaTrialEnergy` are simultaneously satisfied on the genuine
$6$-site ferromagnetic Heisenberg spin ring $T_6$, with
$E_{\min}^{\mathrm{FM}}(0; T_6) = (5 - \sqrt{13})/2 < 3/2$, $Z_6(1) > 0$, and
$\mathcal{E}^{\mathrm{SMA}}_6(1) > 0$. -/
theorem sma_six_one_witness :
    let h6 : Even 6 := by decide
    0 < smaStructureFactor h6 1 ∧
      ringMinEnergy 6 0 < (6 : ℝ) / 4 ∧
      0 < smaTrialEnergy h6 1 ∧
      ringMinEnergy 6 1 - ringMinEnergy 6 0 ≤ smaTrialEnergy h6 1 := by
  intro h6
  have hZne : widehatSpinPlus 6 1 (singletGroundState h6) ≠ 0 :=
    widehatSpinPlus_one_singletGroundState_six_ne_zero
  have hZpos : 0 < smaStructureFactor h6 1 := by
    rw [smaStructureFactor_def]
    exact pow_pos (norm_pos_iff.mpr hZne) 2
  have hElt : ringMinEnergy 6 0 < (6 : ℝ) / 4 := ringMinEnergy_six_zero_lt_quarter
  have hpos : 0 < smaTrialEnergy h6 1 :=
    sma_trial_energy_pos h6 (by omega) (by omega) (by omega) hElt hZne
  have hbound : ringMinEnergy 6 1 - ringMinEnergy 6 0 ≤ smaTrialEnergy h6 1 :=
    ringMinEnergy_one_sub_zero_le_smaTrialEnergy h6 1 hZne
  exact ⟨hZpos, hElt, hpos, hbound⟩

end SingleModeApproximation

end Papers.arxiv_2307_12773
