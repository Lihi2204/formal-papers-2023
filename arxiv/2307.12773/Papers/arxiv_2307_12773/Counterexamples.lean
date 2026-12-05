module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: David Heson, Shannon Starr, Jacob Thornton,
   "Violation of Ferromagnetic Ordering of Energy Levels in Spin Rings for the Singlet",
   arXiv:2307.12773 (v1), https://arxiv.org/abs/2307.12773. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2307_12773.Spectrum
public import Papers.arxiv_2307_12773.HulthenBasis
public import Papers.arxiv_2307_12773.MomentumCommutators

/-!
# Exact Small-System Spectra and Compiled-Source Discrepancy Witnesses

This module computes exact spectra of the ferromagnetic Heisenberg model on $C_2$ and $T_4$,
evaluates the $L = 4$ Bloch wall trial state, and constructs concrete counterexamples on
`QuantumInformation.QubitSpace L` documenting five mathematical discrepancies in the compiled
source of Heson, Starr, and Thornton (`arXiv:2307.12773v1`).

## Main declarations

* `openChainMinEnergy_two_zero`, `openChainMinEnergy_two_one`,
  `erratum_nssfoel_direction_counterexample`: exact $C_2$ spectrum and direction witness for the
  open-chain FOEL inequality (Section 2, lines 367 and 386–387).
* `singletGroundState4`, `ringMinEnergy_four_zero`, `ringMinEnergy_four_one`,
  `ringMinEnergy_four_two`, `ringMinEnergy_four_zero_eq_one`,
  `erratum_sma_denominator_zero_counterexample`: exact $T_4$ spectrum, $L = 4$ equality boundary,
  and vanishing of $Z_4(2)$ (Section 2, lines 342–344 and 556).
* `erratum_rf_conj_counterexample`: phase witness for $\mathcal{R}\mathcal{F}$ conjugation at
  $L = 2, \ell = 1$ (Section 2, lines 708–709).
* `erratum_fourier_double_commutator_counterexample`: witness for the Fourier double commutator at
  $L = 2, k = \ell = 1$ (Section 4, lines 1341–1342).
* `blochWallState_four_not_mem_spinSector`, `blochWallState_four_norm_sq`,
  `blochWallState_four_structureFactor_one`, `blochWallState_four_structureFactor_three`,
  `erratum_bloch_wall_peak_counterexample`: non-singlet check (Section 3, line 851) and
  structure-factor peak index witness for $\Xi_4^{\mathrm{Bloch}}(0)$ (Section 3, line 863).

## Source correspondence & errata

Section 2 (lines 342–344, 367, 386–387, 556, 708–709), Section 3 (lines 851, 863), and Section 4
(lines 1341–1342); see `README.md#formalization-notes`.
-/

public section

open QuantumInformation
open scoped InnerProductSpace

namespace Papers.arxiv_2307_12773

section SmallSizeHelpers

private lemma eq_vec2 (x : Fin 2 → Bool) : x = ![x 0, x 1] := by funext i; fin_cases i <;> rfl
private lemma eq_vec4 (x : Fin 4 → Bool) : x = ![x 0, x 1, x 2, x 3] := by
  funext i; fin_cases i <;> rfl
private lemma forall_fin4 {P : Fin 4 → Prop} : (∀ α : Fin 4, P α) ↔ P 0 ∧ P 1 ∧ P 2 ∧ P 3 :=
  ⟨fun h ↦ ⟨h 0, h 1, h 2, h 3⟩, fun ⟨h0, h1, h2, h3⟩ α ↦ by fin_cases α <;> assumption⟩
private lemma downCount_vec2 (a b : Bool) :
    downCount ![a, b] = (if a = true then 1 else 0) + (if b = true then 1 else 0) := by
  rw [downCount_def, Finset.card_filter, Fin.sum_univ_two]; rfl
private lemma downCount_vec4 (a b c d : Bool) :
    downCount ![a, b, c, d] = (if a = true then 1 else 0) + (if b = true then 1 else 0) +
      (if c = true then 1 else 0) + (if d = true then 1 else 0) := by
  rw [downCount_def, Finset.card_filter, Fin.sum_univ_four]; rfl

private lemma sum_fin4_bool {α : Type*} [AddCommMonoid α] (f : (Fin 4 → Bool) → α) :
    ∑ x : Fin 4 → Bool, f x = f ![true, true, true, true] + f ![true, true, true, false] +
      f ![true, true, false, true] + f ![true, true, false, false] + f ![true, false, true, true] +
      f ![true, false, true, false] + f ![true, false, false, true] +
      f ![true, false, false, false] + f ![false, true, true, true] +
      f ![false, true, true, false] + f ![false, true, false, true] +
      f ![false, true, false, false] + f ![false, false, true, true] +
      f ![false, false, true, false] + f ![false, false, false, true] +
      f ![false, false, false, false] := by
  let e : ((Bool × Bool) × (Bool × Bool)) ≃ (Fin 4 → Bool) :=
    ⟨fun ⟨⟨a, b⟩, ⟨c, d⟩⟩ ↦ ![a, b, c, d], fun x ↦ ((x 0, x 1), (x 2, x 3)),
      fun ⟨⟨_, _⟩, ⟨_, _⟩⟩ ↦ rfl, fun x ↦ by funext i; fin_cases i <;> rfl⟩
  rw [← Fintype.sum_equiv e (fun p ↦ f (e p)) f (fun _ ↦ rfl)]
  simp only [Fintype.sum_prod_type, Fintype.sum_bool, e, Equiv.coe_fn_mk, add_assoc]

private lemma re_inner_eq_sum_fin4 (φ ψ : QubitSpace 4) :
    (⟪φ, ψ⟫_ℂ).re = ∑ x : Fin 4 → Bool, (ψ.ofLp x * starRingEnd ℂ (φ.ofLp x)).re := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct, Complex.re_sum]; rfl
private lemma norm_sq_complex (z : ℂ) : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
  rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; ring

private lemma fourierPhase_two_eq (ℓ : ℤ) (α : Fin 2) :
    fourierPhase 2 ℓ α = (-1 : ℂ) ^ (ℓ * (α.val + 1 : ℤ)) := by
  rw [fourierPhase_eq_qRoot_zpow, qRoot_def, show (2 : ℂ) * Real.pi * Complex.I / ((2 : ℕ) : ℂ) =
    Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]

private lemma fourierPhase_four_eq (ℓ : ℤ) (α : Fin 4) :
    fourierPhase 4 ℓ α = Complex.I ^ (ℓ * (α.val + 1 : ℤ)) := by
  rw [fourierPhase_eq_qRoot_zpow, qRoot_def, show (2 : ℂ) * Real.pi * Complex.I / ((4 : ℕ) : ℂ) =
    ((Real.pi / 2 : ℝ) : ℂ) * Complex.I by push_cast; ring, Complex.exp_mul_I,
    ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_two, Real.sin_pi_div_two]; simp

private lemma fourierPhase_four_one_vals : fourierPhase 4 1 0 = Complex.I ∧
    fourierPhase 4 1 1 = -1 ∧ fourierPhase 4 1 2 = -Complex.I ∧ fourierPhase 4 1 3 = 1 :=
  ⟨by rw [fourierPhase_four_eq]; norm_num, by rw [fourierPhase_four_eq]; norm_num,
   by rw [fourierPhase_four_eq]; change Complex.I ^ (3 : ℕ) = _
      linear_combination Complex.I * Complex.I_sq,
   by rw [fourierPhase_four_eq]; change Complex.I ^ (4 : ℕ) = _
      linear_combination (Complex.I ^ 2 - 1) * Complex.I_sq⟩

private lemma bitFlip2 (a b : Bool) :
    bitFlip (0 : Fin 2) ![a, b] = ![!a, b] ∧ bitFlip (1 : Fin 2) ![a, b] = ![a, !b] :=
  ⟨by funext i; fin_cases i <;> simp [bitFlip_eval],
   by funext i; fin_cases i <;> simp [bitFlip_eval]⟩

private lemma bitFlip4 (a b c d : Bool) :
    bitFlip (0 : Fin 4) ![a, b, c, d] = ![!a, b, c, d] ∧
    bitFlip (1 : Fin 4) ![a, b, c, d] = ![a, !b, c, d] ∧
    bitFlip (2 : Fin 4) ![a, b, c, d] = ![a, b, !c, d] ∧
    bitFlip (3 : Fin 4) ![a, b, c, d] = ![a, b, c, !d] :=
  ⟨by funext i; fin_cases i <;> simp [bitFlip_eval],
   by funext i; fin_cases i <;> simp [bitFlip_eval],
   by funext i; fin_cases i <;> simp [bitFlip_eval],
   by funext i; fin_cases i <;> simp [bitFlip_eval]⟩

private lemma openChainHamiltonian_two_apply (ψ : QubitSpace 2) (a b : Bool) :
    (openChainHamiltonian 2 ψ).ofLp ![a, b] = (1 / 2 : ℂ) * (ψ.ofLp ![a, b] - ψ.ofLp ![b, a]) := by
  rw [openChainHamiltonian_def, LinearMap.sum_apply, Fin.sum_univ_one]
  change (heisenbergBond (0 : Fin 2) 1 ψ).ofLp ![a, b] = _
  rw [heisenbergBond_apply (by decide),
    show ![a, b] ∘ Equiv.swap (0 : Fin 2) 1 = ![b, a] by funext i; fin_cases i <;> rfl]

private lemma widehatSpinPlus_two_apply (ℓ : ℤ) (ψ : QubitSpace 2) (a b : Bool) :
    (widehatSpinPlus 2 ℓ ψ).ofLp ![a, b] =
      fourierPhase 2 ℓ 0 * (if a then 0 else ψ.ofLp ![!a, b]) +
      fourierPhase 2 ℓ 1 * (if b then 0 else ψ.ofLp ![a, !b]) := by
  rw [widehatSpinPlus_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two]
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, spinPlus_apply,
    (bitFlip2 a b).1, (bitFlip2 a b).2]; rfl

private lemma totalSpinPlus_two_apply (ψ : QubitSpace 2) (a b : Bool) :
    (totalSpinPlus 2 ψ).ofLp ![a, b] =
      (if a then 0 else ψ.ofLp ![!a, b]) + (if b then 0 else ψ.ofLp ![a, !b]) := by
  rw [← widehatSpinPlus_zero, widehatSpinPlus_two_apply]; simp [fourierPhase_zero]

private lemma ringHamiltonian_four_apply (ψ : QubitSpace 4) (a b c d : Bool) :
    (ringHamiltonian 4 ψ).ofLp ![a, b, c, d] =
      (1 / 2 : ℂ) * (ψ.ofLp ![a, b, c, d] - ψ.ofLp ![b, a, c, d]) +
      (1 / 2 : ℂ) * (ψ.ofLp ![a, b, c, d] - ψ.ofLp ![a, c, b, d]) +
      (1 / 2 : ℂ) * (ψ.ofLp ![a, b, c, d] - ψ.ofLp ![a, b, d, c]) +
      (1 / 2 : ℂ) * (ψ.ofLp ![a, b, c, d] - ψ.ofLp ![d, b, c, a]) := by
  rw [ringHamiltonian_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Fin.sum_univ_four, show finRotate 4 0 = 1 by decide, show finRotate 4 1 = 2 by decide,
    show finRotate 4 2 = 3 by decide, show finRotate 4 3 = 0 by decide,
    heisenbergBond_apply (by decide), heisenbergBond_apply (by decide),
    heisenbergBond_apply (by decide), heisenbergBond_apply (by decide),
    show ![a, b, c, d] ∘ Equiv.swap (0 : Fin 4) 1 = ![b, a, c, d] by funext i; fin_cases i <;> rfl,
    show ![a, b, c, d] ∘ Equiv.swap (1 : Fin 4) 2 = ![a, c, b, d] by funext i; fin_cases i <;> rfl,
    show ![a, b, c, d] ∘ Equiv.swap (2 : Fin 4) 3 = ![a, b, d, c] by funext i; fin_cases i <;> rfl,
    show ![a, b, c, d] ∘ Equiv.swap (3 : Fin 4) 0 = ![d, b, c, a] by funext i; fin_cases i <;> rfl]

private lemma widehatSpinPlus_four_apply (ℓ : ℤ) (ψ : QubitSpace 4) (a b c d : Bool) :
    (widehatSpinPlus 4 ℓ ψ).ofLp ![a, b, c, d] =
      fourierPhase 4 ℓ 0 * (if a then 0 else ψ.ofLp ![!a, b, c, d]) +
      fourierPhase 4 ℓ 1 * (if b then 0 else ψ.ofLp ![a, !b, c, d]) +
      fourierPhase 4 ℓ 2 * (if c then 0 else ψ.ofLp ![a, b, !c, d]) +
      fourierPhase 4 ℓ 3 * (if d then 0 else ψ.ofLp ![a, b, c, !d]) := by
  obtain ⟨h0, h1, h2, h3⟩ := bitFlip4 a b c d
  rw [widehatSpinPlus_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Fin.sum_univ_four]; simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    spinPlus_apply, h0, h1, h2, h3]; rfl

private lemma totalSpinPlus_four_apply (ψ : QubitSpace 4) (a b c d : Bool) :
    (totalSpinPlus 4 ψ).ofLp ![a, b, c, d] =
      (if a then 0 else ψ.ofLp ![!a, b, c, d]) + (if b then 0 else ψ.ofLp ![a, !b, c, d]) +
      (if c then 0 else ψ.ofLp ![a, b, !c, d]) + (if d then 0 else ψ.ofLp ![a, b, c, !d]) := by
  rw [← widehatSpinPlus_zero, widehatSpinPlus_four_apply]; simp [fourierPhase_zero]

private lemma widehatSpinMinus_four_apply (ℓ : ℤ) (ψ : QubitSpace 4) (a b c d : Bool) :
    (widehatSpinMinus 4 ℓ ψ).ofLp ![a, b, c, d] =
      fourierPhase 4 ℓ 0 * (if a then ψ.ofLp ![!a, b, c, d] else 0) +
      fourierPhase 4 ℓ 1 * (if b then ψ.ofLp ![a, !b, c, d] else 0) +
      fourierPhase 4 ℓ 2 * (if c then ψ.ofLp ![a, b, !c, d] else 0) +
      fourierPhase 4 ℓ 3 * (if d then ψ.ofLp ![a, b, c, !d] else 0) := by
  obtain ⟨h0, h1, h2, h3⟩ := bitFlip4 a b c d
  rw [widehatSpinMinus_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
    Fin.sum_univ_four]; simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul,
    spinMinus_apply, h0, h1, h2, h3]; rfl

end SmallSizeHelpers

/-! ### 1. Exact $L = 2$ open chain spectrum and Erratum 1 -/

section OpenChainTwo

private lemma openChainHamiltonian_two_eq_on_singlet {ψ : QubitSpace 2}
    (hψ : ψ ∈ spinSector 2 0) : openChainHamiltonian 2 ψ = (1 : ℂ) • ψ := by
  obtain ⟨hp, hz⟩ := mem_spinSector_zero_iff_plus_and_z.mp hψ
  have hz_at (x : Fin 2 → Bool) : ((2 : ℂ) / 2 - (downCount x : ℂ)) * ψ.ofLp x = 0 := by
    simpa [totalSpinZ_apply] using congr_arg (fun φ : QubitSpace 2 ↦ φ.ofLp x) hz
  have h00 : ψ.ofLp ![false, false] = 0 := by
    have h := hz_at ![false, false]; rw [downCount_vec2] at h; norm_num at h; exact h
  have h11 : ψ.ofLp ![true, true] = 0 := by
    have h := hz_at ![true, true]; rw [downCount_vec2] at h; norm_num at h; exact h
  have hanti : ψ.ofLp ![false, true] = -ψ.ofLp ![true, false] := eq_neg_of_add_eq_zero_right <| by
    simpa [totalSpinPlus_two_apply] using
      congr_arg (fun φ : QubitSpace 2 ↦ φ.ofLp ![false, false]) hp
  ext x; rw [eq_vec2 x]; cases x 0 <;> cases x 1 <;>
    · simp only [openChainHamiltonian_two_apply, PiLp.smul_apply, smul_eq_mul, h00, h11, hanti]
      ring

/-- Exact singlet minimum energy of the $L = 2$ open chain: $E_{\min}^{\mathrm{FM}}(0; C_2) = 1$. -/
theorem openChainMinEnergy_two_zero : openChainMinEnergy 2 0 = 1 := by
  let ψ₀ : QubitSpace 2 := ket ![true, false] - ket ![false, true]
  have hψ₀_ne : ψ₀ ≠ 0 := fun h0 ↦ by
    simpa [ψ₀, ket_apply] using congr_arg (fun φ : QubitSpace 2 ↦ φ.ofLp ![true, false]) h0
  have hψ₀_mem : ψ₀ ∈ spinSector 2 0 := mem_spinSector_zero_iff_plus_and_z.mpr
    ⟨by ext x; rw [eq_vec2 x]; cases x 0 <;> cases x 1 <;>
        simp [ψ₀, totalSpinPlus_two_apply, ket_apply],
     by ext x; rw [eq_vec2 x]; cases x 0 <;> cases x 1 <;>
        simp [ψ₀, totalSpinZ_apply, downCount_vec2, ket_apply]⟩
  rw [openChainMinEnergy_def]
  exact eq_minEnergy_of_le_rayleighQuotient hψ₀_mem hψ₀_ne
    (by rw [rayleighQuotient_eq_of_eigenvector hψ₀_ne
      (by rw [Complex.ofReal_one]; exact openChainHamiltonian_two_eq_on_singlet hψ₀_mem)])
    fun ψ hψW hψne ↦ by rw [rayleighQuotient_eq_of_eigenvector hψne
      (by rw [Complex.ofReal_one]; exact openChainHamiltonian_two_eq_on_singlet hψW)]

/-- Exact triplet minimum energy of the $L = 2$ open chain: $E_{\min}^{\mathrm{FM}}(1; C_2) = 0$. -/
theorem openChainMinEnergy_two_one : openChainMinEnergy 2 1 = 0 :=
  openChainMinEnergy_top_eq_zero (L := 2) (by decide)

/-- Counterexample for the printed `<` inequality direction in Proposition `[NSSfoel]` (Section 2,
line 367) and the FOEL-$n$ display (lines 386–387): at $L = 2$ and $S = 0$, the open-chain
ferromagnet satisfies $E_{\min}^{\mathrm{FM}}(1; C_2) = 0 < 1 = E_{\min}^{\mathrm{FM}}(0; C_2)$. -/
theorem erratum_nssfoel_direction_counterexample :
    ¬ (openChainMinEnergy 2 0 < openChainMinEnergy 2 1) ∧
      openChainMinEnergy 2 1 < openChainMinEnergy 2 0 := by
  rw [openChainMinEnergy_two_zero, openChainMinEnergy_two_one]; norm_num

end OpenChainTwo

/-! ### 2. Exact $L = 4$ spin ring spectrum and Erratum 2 -/

section SpinRingFour

/-- Explicit unit-norm singlet ground state of the $4$-site ferromagnetic spin ring $T_4$:
$\Theta_4 = \frac{1}{2}(|\downarrow\downarrow\uparrow\uparrow\rangle +
|\uparrow\uparrow\downarrow\downarrow\rangle - |\downarrow\uparrow\uparrow\downarrow\rangle -
|\uparrow\downarrow\downarrow\uparrow\rangle)$. -/
noncomputable def singletGroundState4 : QubitSpace 4 :=
  ((1 / 2 : ℂ)) • (ket ![true, true, false, false] + ket ![false, false, true, true] -
    ket ![true, false, false, true] - ket ![false, true, true, false])

/-- Definitional unfolding of `singletGroundState4`. -/
lemma singletGroundState4_def : singletGroundState4 = ((1 / 2 : ℂ)) •
    (ket ![true, true, false, false] + ket ![false, false, true, true] -
      ket ![true, false, false, true] - ket ![false, true, true, false]) := by rfl

private lemma singletGroundState4_apply (x : Fin 4 → Bool) :
    singletGroundState4.ofLp x = (1 / 2 : ℂ) *
      ((if x = ![true, true, false, false] then 1 else 0) +
       (if x = ![false, false, true, true] then 1 else 0) -
       (if x = ![true, false, false, true] then 1 else 0) -
       (if x = ![false, true, true, false] then 1 else 0)) := by
  simp [singletGroundState4_def, ket_apply]

/-- Identification of `singletGroundState4` with the sum of the two $L = 4$ singlet Hulthén
bracket vectors for matchings $\{(0,1),(2,3)\}$ and $\{(0,3),(1,2)\}$. -/
theorem singletGroundState4_eq_sum_hulthenSingletVec : singletGroundState4 =
    hulthenSingletVec (TauCeti.PlanarMatching.rotate 4 (TauCeti.PlanarMatching.nested 2)) +
      hulthenSingletVec (TauCeti.PlanarMatching.nested 2) := by
  let M₂ : TauCeti.PlanarMatching 4 := TauCeti.PlanarMatching.nested 2
  let M₁ : TauCeti.PlanarMatching 4 := TauCeti.PlanarMatching.rotate 4 M₂
  have hM₂ : M₂.1.val = Fin.revPerm := TauCeti.PlanarMatching.nested_val 2
  have hM₁ : M₁.1.val = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 2 3 := by
    change (TauCeti.PlanarMatching.rotate 4 M₂).1.val = _
    rw [TauCeti.PlanarMatching.coe_rotate_apply, TauCeti.PerfectMatching.congr_val, hM₂]; decide
  have hL₂ : leftEndpoints ((TauCeti.HalfDiagram.zeroEquivPlanarMatching 4).symm M₂) = {0, 1} := by
    ext α; simp only [mem_leftEndpoints, TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val,
      hM₂, Finset.mem_insert, Finset.mem_singleton]; fin_cases α <;> decide
  have hL₁ : leftEndpoints ((TauCeti.HalfDiagram.zeroEquivPlanarMatching 4).symm M₁) = {0, 2} := by
    ext α; simp only [mem_leftEndpoints, TauCeti.HalfDiagram.zeroEquivPlanarMatching_symm_apply_val,
      hM₁, Finset.mem_insert, Finset.mem_singleton]; fin_cases α <;> decide
  have hm₁ : M₁.1.val 0 = 1 ∧ M₁.1.val 1 = 0 ∧ M₁.1.val 2 = 3 ∧ M₁.1.val 3 = 2 := by
    rw [hM₁]; decide
  have hm₂ : M₂.1.val 0 = 3 ∧ M₂.1.val 1 = 2 ∧ M₂.1.val 2 = 1 ∧ M₂.1.val 3 = 0 := by
    rw [hM₂]; decide
  have hc₁ (y : Fin 4 → Bool) : (∀ α, α < M₁.1.val α → y α ≠ y (M₁.1.val α)) ↔
      (y 0 ≠ y 1 ∧ y 2 ≠ y 3) := by rw [forall_fin4, hm₁.1, hm₁.2.1, hm₁.2.2.1, hm₁.2.2.2]; simp
  have hc₂ (y : Fin 4 → Bool) : (∀ α, α < M₂.1.val α → y α ≠ y (M₂.1.val α)) ↔
      (y 0 ≠ y 3 ∧ y 1 ≠ y 2) := by rw [forall_fin4, hm₂.1, hm₂.2.1, hm₂.2.2.1, hm₂.2.2.2]; simp
  have hsq : ((Real.sqrt 2 : ℂ)⁻¹) ^ 2 = (1 / 2 : ℂ) := by
    rw [inv_pow, one_div]; congr 1; exact_mod_cast Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  ext x
  change singletGroundState4.ofLp x = (hulthenSingletVec M₁).ofLp x + (hulthenSingletVec M₂).ofLp x
  rw [singletGroundState4_apply, hulthenSingletVec_apply, hulthenSingletVec_apply, hL₁, hL₂,
    show ({(0 : Fin 4), 2} : Finset (Fin 4)).card = 2 by decide,
    show ({(0 : Fin 4), 1} : Finset (Fin 4)).card = 2 by decide, hsq, Finset.card_filter,
    Finset.card_filter, Finset.sum_pair (by decide : (0 : Fin 4) ≠ 2),
    Finset.sum_pair (by decide : (0 : Fin 4) ≠ 1), hm₁.1, hm₁.2.2.1, hm₂.1, hm₂.2.1]
  simp only [hc₁, hc₂]; rw [eq_vec4 x]
  cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;> simp

/-- `singletGroundState4` has unit norm: $\|\Theta_4\| = 1$. -/
theorem singletGroundState4_norm : ‖singletGroundState4‖ = 1 := by
  have hsq : ‖singletGroundState4‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq, sum_fin4_bool]; simp only [singletGroundState4_apply]; norm_num
  nlinarith [norm_nonneg singletGroundState4]

/-- `singletGroundState4` lies in the spin-singlet subspace $\mathcal{H}_{\mathrm{tot}}(0)$. -/
theorem singletGroundState4_mem_spinSector : singletGroundState4 ∈ spinSector 4 0 := by
  rw [mem_spinSector_zero_iff, singletGroundState4_eq_sum_hulthenSingletVec, map_add,
    casimirOp_hulthenSingletVec, casimirOp_hulthenSingletVec, add_zero]

/-- `singletGroundState4` is an eigenvector of $H^{\mathrm{FM}}(T_4)$ with eigenvalue $1$. -/
theorem ringHamiltonian_singletGroundState4 :
    ringHamiltonian 4 singletGroundState4 = (1 : ℂ) • singletGroundState4 := by
  ext x; rw [eq_vec4 x]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
    · simp only [ringHamiltonian_four_apply, singletGroundState4_apply, PiLp.smul_apply,
        smul_eq_mul]; norm_num

private lemma ofLp_eq_zero_of_totalSpinZ_eq {ψ : QubitSpace 4} {d : ℕ}
    (hz : totalSpinZ 4 ψ = ((2 : ℂ) - (d : ℂ)) • ψ) {a b c e : Bool}
    (hx : downCount ![a, b, c, e] ≠ d) : ψ.ofLp ![a, b, c, e] = 0 := by
  have h := congr_arg (fun φ : QubitSpace 4 ↦ φ.ofLp ![a, b, c, e]) hz
  simp only [totalSpinZ_apply, PiLp.smul_apply, smul_eq_mul] at h
  exact (mul_eq_zero.mp (by linear_combination h :
    ((d : ℂ) - (downCount ![a, b, c, e] : ℂ)) * ψ.ofLp ![a, b, c, e] = 0)).resolve_left <|
    sub_ne_zero.mpr <| by exact_mod_cast hx.symm

private lemma re_inner_ringHamiltonian_four_singlet {ψ : QubitSpace 4}
    (hψ : ψ ∈ spinSector 4 0) : (⟪ψ, ringHamiltonian 4 ψ⟫_ℂ).re = ‖ψ‖ ^ 2 +
      6 * ‖ψ.ofLp ![true, true, false, false] + ψ.ofLp ![true, false, false, true]‖ ^ 2 := by
  obtain ⟨hp, hz⟩ := mem_spinSector_zero_iff_plus_and_z.mp hψ
  let z := fun a b c d (h : ((if a = true then 1 else 0) + (if b = true then 1 else 0) +
    (if c = true then 1 else 0) + (if d = true then 1 else 0)) ≠ 2) ↦
    ofLp_eq_zero_of_totalSpinZ_eq (d := 2) (by simpa using hz) (by rwa [downCount_vec4])
  have hp_at (a b c d : Bool) := congr_arg (fun φ : QubitSpace 4 ↦ φ.ofLp ![a, b, c, d]) hp
  have heq1 : ψ.ofLp ![true, true, false, false] + ψ.ofLp ![true, false, true, false] +
      ψ.ofLp ![true, false, false, true] = 0 := by
    simpa [totalSpinPlus_four_apply] using hp_at true false false false
  have heq2 : ψ.ofLp ![true, true, false, false] + ψ.ofLp ![false, true, true, false] +
      ψ.ofLp ![false, true, false, true] = 0 := by
    simpa [totalSpinPlus_four_apply] using hp_at false true false false
  have heq3 : ψ.ofLp ![true, false, true, false] + ψ.ofLp ![false, true, true, false] +
      ψ.ofLp ![false, false, true, true] = 0 := by
    simpa [totalSpinPlus_four_apply] using hp_at false false true false
  have heq4 : ψ.ofLp ![true, false, false, true] + ψ.ofLp ![false, true, false, true] +
      ψ.ofLp ![false, false, true, true] = 0 := by
    simpa [totalSpinPlus_four_apply] using hp_at false false false true
  have h0011 : ψ.ofLp ![false, false, true, true] = ψ.ofLp ![true, true, false, false] := by
    linear_combination (1 / 2 : ℂ) * (heq3 + heq4 - heq1 - heq2)
  have h0110 : ψ.ofLp ![false, true, true, false] = ψ.ofLp ![true, false, false, true] := by
    linear_combination (1 / 2 : ℂ) * (heq2 + heq3 - heq1 - heq4)
  have h1010 : ψ.ofLp ![true, false, true, false] =
      -(ψ.ofLp ![true, true, false, false] + ψ.ofLp ![true, false, false, true]) := by
    linear_combination heq1
  have h0101 : ψ.ofLp ![false, true, false, true] =
      -(ψ.ofLp ![true, true, false, false] + ψ.ofLp ![true, false, false, true]) := by
    linear_combination heq2 - h0110
  rw [re_inner_eq_sum_fin4, EuclideanSpace.norm_sq_eq, sum_fin4_bool, sum_fin4_bool]
  simp only [ringHamiltonian_four_apply, z true true true true (by decide),
    z true true true false (by decide), z true true false true (by decide),
    z true false true true (by decide), z false true true true (by decide),
    z true false false false (by decide), z false true false false (by decide),
    z false false true false (by decide), z false false false true (by decide),
    z false false false false (by decide), h0011, h0110, h1010, h0101, map_zero, mul_zero,
    Complex.zero_re, norm_zero, zero_pow two_ne_zero, add_zero, zero_add, norm_sq_complex,
    Complex.add_re, Complex.add_im, Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im,
    Complex.mul_re, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re,
    Complex.div_ofNat_im, Complex.one_re, Complex.one_im]; ring

/-- Exact singlet minimum energy on $T_4$: $E_{\min}^{\mathrm{FM}}(0; T_4) = 1$. -/
theorem ringMinEnergy_four_zero : ringMinEnergy 4 0 = 1 := by
  have hne : singletGroundState4 ≠ 0 := fun h0 ↦ by
    have hn := singletGroundState4_norm; rw [h0, norm_zero] at hn; norm_num at hn
  rw [ringMinEnergy_def]
  refine eq_minEnergy_of_le_rayleighQuotient singletGroundState4_mem_spinSector hne
    (by rw [rayleighQuotient_eq_of_eigenvector hne
      (by rw [Complex.ofReal_one]; exact ringHamiltonian_singletGroundState4)]) fun ψ hψW _ ↦ ?_
  rw [rayleighQuotient_def, le_div_iff₀ (by positivity), one_mul,
    re_inner_ringHamiltonian_four_singlet hψW]
  linarith [sq_nonneg ‖ψ.ofLp ![true, true, false, false] + ψ.ofLp ![true, false, false, true]‖]

private lemma re_inner_ringHamiltonian_four_triplet_hw {ψ : QubitSpace 4}
    (hψ : ψ ∈ highestWeightSector 4 2) : (⟪ψ, ringHamiltonian 4 ψ⟫_ℂ).re = ‖ψ‖ ^ 2 +
      ‖ψ.ofLp ![true, false, false, false] + ψ.ofLp ![false, false, true, false]‖ ^ 2 := by
  obtain ⟨hp, hz⟩ := mem_highestWeightSector_iff.mp hψ
  let z := fun a b c d (h : ((if a = true then 1 else 0) + (if b = true then 1 else 0) +
    (if c = true then 1 else 0) + (if d = true then 1 else 0)) ≠ 1) ↦
    ofLp_eq_zero_of_totalSpinZ_eq (d := 1) (by norm_num; simpa using hz) (by rwa [downCount_vec4])
  have hsum : ψ.ofLp ![true, false, false, false] + ψ.ofLp ![false, true, false, false] +
      ψ.ofLp ![false, false, true, false] + ψ.ofLp ![false, false, false, true] = 0 := by
    simpa [totalSpinPlus_four_apply] using
      congr_arg (fun φ : QubitSpace 4 ↦ φ.ofLp ![false, false, false, false]) hp
  have hc₃ : ψ.ofLp ![false, false, false, true] =
      -(ψ.ofLp ![true, false, false, false] + ψ.ofLp ![false, true, false, false] +
        ψ.ofLp ![false, false, true, false]) := by linear_combination hsum
  rw [re_inner_eq_sum_fin4, EuclideanSpace.norm_sq_eq, sum_fin4_bool, sum_fin4_bool]
  simp only [ringHamiltonian_four_apply, z true true true true (by decide),
    z true true true false (by decide), z true true false true (by decide),
    z true true false false (by decide), z true false true true (by decide),
    z true false true false (by decide), z true false false true (by decide),
    z false true true true (by decide), z false true true false (by decide),
    z false true false true (by decide), z false false true true (by decide),
    z false false false false (by decide), hc₃, map_zero, mul_zero, Complex.zero_re, norm_zero,
    zero_pow two_ne_zero, add_zero, zero_add, norm_sq_complex, Complex.add_re, Complex.add_im,
    Complex.sub_re, Complex.sub_im, Complex.neg_re, Complex.neg_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.one_re,
    Complex.one_im]; ring

/-- Exact spin-$1$ minimum energy on $T_4$: $E_{\min}^{\mathrm{FM}}(1; T_4) = 1$. -/
theorem ringMinEnergy_four_one : ringMinEnergy 4 1 = 1 := by
  let φ : QubitSpace 4 := ket ![true, false, false, false] - ket ![false, false, true, false]
  have hφ_ne : φ ≠ 0 := fun h0 ↦ by
    simpa [φ, ket_apply] using
      congr_arg (fun ψ : QubitSpace 4 ↦ ψ.ofLp ![true, false, false, false]) h0
  have hφ_mem : φ ∈ highestWeightSector 4 2 := by
    rw [mem_highestWeightSector_iff]
    exact ⟨by ext x; rw [eq_vec4 x]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
        simp [φ, totalSpinPlus_four_apply, ket_apply],
      by ext x; rw [eq_vec4 x]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
        simp [φ, totalSpinZ_apply, downCount_vec4, ket_apply] <;> norm_num⟩
  have hφ_eig : ringHamiltonian 4 φ = ((1 : ℝ) : ℂ) • φ := by
    ext x; rw [eq_vec4 x]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
      · simp only [φ, ringHamiltonian_four_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
          ket_apply]; norm_num
  rw [ringMinEnergy_eq_highestWeightSector fun hbot ↦ hφ_ne (by simpa [hbot] using hφ_mem)]
  refine eq_minEnergy_of_le_rayleighQuotient hφ_mem hφ_ne
    (by rw [rayleighQuotient_eq_of_eigenvector hφ_ne hφ_eig]) fun ψ hψW _ ↦ ?_
  rw [rayleighQuotient_def, le_div_iff₀ (by positivity), one_mul,
    re_inner_ringHamiltonian_four_triplet_hw hψW]
  linarith [sq_nonneg ‖ψ.ofLp ![true, false, false, false] + ψ.ofLp ![false, false, true, false]‖]

/-- Exact spin-$2$ minimum energy on $T_4$: $E_{\min}^{\mathrm{FM}}(2; T_4) = 0$. -/
theorem ringMinEnergy_four_two : ringMinEnergy 4 2 = 0 :=
  ringMinEnergy_top_eq_zero (L := 4) (by decide) (by decide)

/-- Equality boundary $L = 4$ of the singlet FOEL-violation conjecture (Section 2, lines 342–344
and Figure 1): $E_{\min}^{\mathrm{FM}}(0; T_4) = E_{\min}^{\mathrm{FM}}(1; T_4) = 1$. -/
theorem ringMinEnergy_four_zero_eq_one : ringMinEnergy 4 0 = ringMinEnergy 4 1 := by
  rw [ringMinEnergy_four_zero, ringMinEnergy_four_one]

/-- The momentum-$\pi$ raising operator $\widehat{S}^+_2$ annihilates `singletGroundState4`. -/
theorem widehatSpinPlus_two_singletGroundState4 :
    widehatSpinPlus 4 2 singletGroundState4 = 0 := by
  have hp : fourierPhase 4 2 0 = -1 ∧ fourierPhase 4 2 1 = 1 ∧
      fourierPhase 4 2 2 = -1 ∧ fourierPhase 4 2 3 = 1 :=
    ⟨by rw [fourierPhase_four_eq]; norm_num, by rw [fourierPhase_four_eq]; norm_num,
      by rw [fourierPhase_four_eq]; norm_num, by rw [fourierPhase_four_eq]; norm_num⟩
  ext x; rw [eq_vec4 x]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
    · simp only [widehatSpinPlus_four_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2,
        singletGroundState4_apply, WithLp.ofLp_zero, Pi.zero_apply]; norm_num

/-- Counterexample for the unguarded denominator-positivity statement $Z_L(\ell) > 0$ in Section 2
(line 556): at $L = 4$ and $\ell = 2$, the unit singlet ground state `singletGroundState4` satisfies
$Z_4(2) = \|\widehat{S}^+_2 \Theta_4\|^2 = 0$. -/
theorem erratum_sma_denominator_zero_counterexample :
    ‖singletGroundState4‖ = 1 ∧ singletGroundState4 ∈ spinSector 4 0 ∧
      ringHamiltonian 4 singletGroundState4 = (ringMinEnergy 4 0 : ℂ) • singletGroundState4 ∧
      ‖widehatSpinPlus 4 2 singletGroundState4‖ ^ 2 = 0 :=
  ⟨singletGroundState4_norm, singletGroundState4_mem_spinSector,
    by rw [ringMinEnergy_four_zero, Complex.ofReal_one, ringHamiltonian_singletGroundState4],
    by rw [widehatSpinPlus_two_singletGroundState4]; simp⟩

end SpinRingFour

/-! ### 3. Erratum 3: spin-flip and reflection conjugation -/

section ReflectionFlipErratum

/-- Counterexample for $\widehat{S}^-_{-\ell} = \mathcal{R}\mathcal{F}\widehat{S}^+_\ell
\mathcal{F}\mathcal{R}$ printed in Section 2 (lines 708–709): at $L = 2$ and $\ell = 1$, the exact
conjugation carries the phase $e^{2\pi i/2} = -1$, while $\widehat{S}^-_{-1} \ne 0$. -/
theorem erratum_rf_conj_counterexample :
    reflectionOp 2 ∘ₗ spinFlipOp 2 ∘ₗ widehatSpinPlus 2 1 ∘ₗ spinFlipOp 2 ∘ₗ reflectionOp 2 ≠
      widehatSpinMinus 2 (-1) := by
  intro h
  have hconj := reflectionOp_spinFlipOp_conj_widehatSpinPlus (L := 2) (by decide) (by decide) 1
  rw [h, show Complex.exp (2 * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ)) = -1 by
    rw [show (2 : ℂ) * Real.pi * Complex.I * ((1 : ℤ) : ℂ) / ((2 : ℕ) : ℂ) =
      Real.pi * Complex.I by push_cast; ring, Complex.exp_pi_mul_I]] at hconj
  have heval := congr_arg (fun φ : QubitSpace 2 ↦ φ.ofLp ![true, false])
    (LinearMap.congr_fun hconj (ket ![false, false]))
  have hval : (widehatSpinMinus 2 (-1) (ket ![false, false])).ofLp ![true, false] =
      fourierPhase 2 (-1) 0 := by
    rw [widehatSpinMinus_def, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply,
      Fin.sum_univ_two]
    simp [spinMinus_apply, (bitFlip2 true false).1, ket_apply]
  rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, hval] at heval
  exact (by rw [fourierPhase_def]; exact Complex.exp_ne_zero _ : fourierPhase 2 (-1) 0 ≠ 0)
    ((mul_eq_zero.mp (by linear_combination heval : (2 : ℂ) * fourierPhase 2 (-1) 0 = 0))
      |>.resolve_left (by norm_num))

end ReflectionFlipErratum

/-! ### 4. Erratum 4: Fourier form of the raising double commutator -/

section FourierDoubleCommutatorErratum

/-- Counterexample for the Fourier-space double commutator display in Section 4 (lines 1341–1342):
at $L = 2$ and $k = \ell = 1$, applying both sides to $|\downarrow\downarrow\rangle$ and taking the
$|\uparrow\uparrow\rangle$ matrix element yields $8$ on the left and $8(1 - e^{-\pi}) \ne 8$ on the
right, reflecting the omitted $1/L$ factor and imaginary unit $i$. -/
theorem erratum_fourier_double_commutator_counterexample :
    commutatorOp (widehatSpinPlus 2 1)
        (commutatorOp (widehatSpinPlus 2 1) (ringHamiltonian 2)) ≠
      ((1 - Complex.exp (2 * Real.pi * Complex.I * 1 / 2)) *
        (1 - Complex.exp (2 * Real.pi * Complex.I * 1 / 2))) •
        ∑ m : Fin 2, Complex.exp (-2 * Real.pi * (m.val : ℂ) / 2) •
          (widehatSpinPlus 2 (m.val : ℤ) ∘ₗ widehatSpinPlus 2 (1 + 1 - m.val)) := by
  intro h
  have hp : fourierPhase 2 1 0 = -1 ∧ fourierPhase 2 1 1 = 1 ∧
      fourierPhase 2 2 0 = 1 ∧ fourierPhase 2 2 1 = 1 :=
    ⟨by rw [fourierPhase_two_eq]; norm_num, by rw [fourierPhase_two_eq]; norm_num,
      by rw [fourierPhase_two_eq]; norm_num, by rw [fourierPhase_two_eq]; norm_num⟩
  have hpair (k₁ k₂ : ℤ) : ((widehatSpinPlus 2 k₁ ∘ₗ widehatSpinPlus 2 k₂)
      (ket ![true, true])).ofLp ![false, false] =
      fourierPhase 2 k₁ 0 * fourierPhase 2 k₂ 1 + fourierPhase 2 k₁ 1 * fourierPhase 2 k₂ 0 := by
    rw [LinearMap.comp_apply, widehatSpinPlus_two_apply]
    simp [widehatSpinPlus_two_apply, ket_apply]
  have hlhs : (commutatorOp (widehatSpinPlus 2 1)
      (commutatorOp (widehatSpinPlus 2 1) (ringHamiltonian 2))
      (ket ![true, true])).ofLp ![false, false] = 8 := by
    rw [doubleCommutator_widehatSpinPlus_ringHamiltonian (L := 2) (by decide) 1 1,
      LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two,
      show finRotate 2 0 = 1 by decide, show finRotate 2 1 = 0 by decide, hp.1, hp.2.1]
    simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, LinearMap.comp_apply,
      spinPlus_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Bool.false_eq_true, ↓reduceIte,
      (bitFlip2 false false).1, (bitFlip2 false false).2, (bitFlip2 true false).2,
      (bitFlip2 false true).1, Bool.not_false, ket_apply]; norm_num
  have hexp_pi : Complex.exp (2 * Real.pi * Complex.I * 1 / 2) = -1 := by
    rw [show (2 : ℂ) * Real.pi * Complex.I * 1 / 2 = Real.pi * Complex.I by ring,
      Complex.exp_pi_mul_I]
  have heval := congr_arg (fun φ : QubitSpace 2 ↦ φ.ofLp ![false, false])
    (LinearMap.congr_fun h (ket ![true, true]))
  rw [hlhs, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, hexp_pi,
    LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, Fin.sum_univ_two] at heval
  simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, Fin.val_zero, Fin.val_one,
    Nat.cast_zero, Nat.cast_one, mul_zero, zero_div, Complex.exp_zero, one_mul, sub_zero,
    show (1 : ℤ) + 1 = 2 by norm_num, show (2 : ℤ) - 1 = 1 by norm_num] at heval
  rw [hpair 0 2, hpair 1 1, fourierPhase_zero, fourierPhase_zero, hp.2.2.1, hp.2.2.2,
    hp.1, hp.2.1] at heval
  exact Complex.exp_ne_zero _ ((mul_eq_zero.mp
    (by linear_combination heval : (8 : ℂ) * Complex.exp (-2 * Real.pi * 1 / 2) = 0))
    |>.resolve_left (by norm_num))

end FourierDoubleCommutatorErratum

/-! ### 5. Section 3 Bloch wall non-eigenstate check and Erratum 5 -/

section BlochWallFour

/-- Explicit computational-basis expansion of the $L = 4$ Dhar–Shastry Bloch wall state
$\Xi_4^{\mathrm{Bloch}}(0) = (\widehat{S}^-_1)^2 |\uparrow\uparrow\uparrow\uparrow\rangle$. -/
theorem blochWallState_four_eq :
    blochWallState 4 0 = (-(2 : ℂ) * Complex.I) • ket ![true, true, false, false] +
      (2 : ℂ) • ket ![true, false, true, false] +
      ((2 : ℂ) * Complex.I) • ket ![true, false, false, true] +
      ((2 : ℂ) * Complex.I) • ket ![false, true, true, false] +
      (-(2 : ℂ)) • ket ![false, true, false, true] +
      (-(2 : ℂ) * Complex.I) • ket ![false, false, true, true] := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := fourierPhase_four_one_vals
  have hstep1 : widehatSpinMinus 4 1 (ket (fun _ : Fin 4 ↦ false)) =
      Complex.I • ket ![true, false, false, false] - ket ![false, true, false, false] -
      Complex.I • ket ![false, false, true, false] + ket ![false, false, false, true] := by
    ext x; rw [eq_vec4 x]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
      simp [widehatSpinMinus_four_apply, hp0, hp1, hp2, hp3, ket_apply,
        show (fun _ : Fin 4 ↦ false) = ![false, false, false, false] by
          funext i; fin_cases i <;> rfl]
  rw [blochWallState_def, show (4 : ℕ) / 2 - 0 = 2 by rfl, pow_two, Module.End.mul_eq_comp,
    LinearMap.comp_apply, hstep1]
  ext x; rw [eq_vec4 x]; cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
    simp [widehatSpinMinus_four_apply, hp0, hp1, hp2, hp3, ket_apply, Complex.ext_iff] <;> norm_num

/-- Verification of Section 3 (line 851) at $L = 4$: the Bloch wall state
$\Xi_4^{\mathrm{Bloch}}(0)$ is not an exact spin singlet ($S^+_{\mathrm{tot}}
\Xi_4^{\mathrm{Bloch}}(0) \ne 0$). -/
theorem blochWallState_four_not_mem_spinSector : blochWallState 4 0 ∉ spinSector 4 0 :=
  fun hmem ↦ by
    have hval := congr_arg (fun φ : QubitSpace 4 ↦ φ.ofLp ![true, false, false, false])
      (mem_spinSector_zero_iff_plus_and_z.mp hmem).1
    rw [blochWallState_four_eq, totalSpinPlus_four_apply] at hval; simp [ket_apply] at hval

/-- Exact squared norm of the $L = 4$ Bloch wall state: $\|\Xi_4^{\mathrm{Bloch}}(0)\|^2 = 24$. -/
theorem blochWallState_four_norm_sq : ‖blochWallState 4 0‖ ^ 2 = 24 := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin4_bool, blochWallState_four_eq]; simp [ket_apply]; norm_num

private lemma norm_sq_ket_weight1 (c₀ c₁ c₂ c₃ : ℂ) :
    ‖c₀ • ket ![true, false, false, false] + c₁ • ket ![false, true, false, false] +
      c₂ • ket ![false, false, true, false] + c₃ • ket ![false, false, false, true]‖ ^ 2 =
      ‖c₀‖ ^ 2 + ‖c₁‖ ^ 2 + ‖c₂‖ ^ 2 + ‖c₃‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, sum_fin4_bool]; simp [ket_apply]

/-- Exact normalized structure factor of $\Xi_4^{\mathrm{Bloch}}(0)$ at momentum $\ell = 1$:
$\|\widehat{S}^+_1 \Xi_4^{\mathrm{Bloch}}(0)\|^2 / \|\Xi_4^{\mathrm{Bloch}}(0)\|^2 = 2/3$. -/
theorem blochWallState_four_structureFactor_one :
    ‖widehatSpinPlus 4 1 (blochWallState 4 0)‖ ^ 2 / ‖blochWallState 4 0‖ ^ 2 = 2 / 3 := by
  obtain ⟨hp0, hp1, hp2, hp3⟩ := fourierPhase_four_one_vals
  have hvec : widehatSpinPlus 4 1 (blochWallState 4 0) =
      ((2 : ℂ) * Complex.I) • ket ![true, false, false, false] +
      (2 : ℂ) • ket ![false, true, false, false] +
      (-(2 : ℂ) * Complex.I) • ket ![false, false, true, false] +
      (-(2 : ℂ)) • ket ![false, false, false, true] := by
    rw [blochWallState_four_eq]; ext x; rw [eq_vec4 x]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
      simp [widehatSpinPlus_four_apply, hp0, hp1, hp2, hp3, ket_apply, Complex.ext_iff]
  rw [hvec, norm_sq_ket_weight1, blochWallState_four_norm_sq]; simp; norm_num

/-- Exact normalized structure factor of $\Xi_4^{\mathrm{Bloch}}(0)$ at momentum $\ell = 3$:
$\|\widehat{S}^+_3 \Xi_4^{\mathrm{Bloch}}(0)\|^2 / \|\Xi_4^{\mathrm{Bloch}}(0)\|^2 = 6 =
(L/2)(L/2 + 1)$. -/
theorem blochWallState_four_structureFactor_three :
    ‖widehatSpinPlus 4 3 (blochWallState 4 0)‖ ^ 2 / ‖blochWallState 4 0‖ ^ 2 = 6 := by
  obtain ⟨_, _, hp2, hp3⟩ := fourierPhase_four_one_vals
  have hI4 : Complex.I ^ (4 : ℕ) = 1 := by rwa [fourierPhase_four_eq] at hp3
  have hsqI (k : ℕ) : Complex.I ^ (4 * k) = 1 := by rw [pow_mul, hI4, one_pow]
  have hp : fourierPhase 4 3 0 = -Complex.I ∧ fourierPhase 4 3 1 = -1 ∧
      fourierPhase 4 3 2 = Complex.I ∧ fourierPhase 4 3 3 = 1 :=
    ⟨by rw [fourierPhase_four_eq] at hp2 ⊢; exact hp2,
     by rw [fourierPhase_four_eq]; change Complex.I ^ (4 * 1 + 2 : ℕ) = -1
        rw [pow_add, hsqI 1, one_mul, Complex.I_sq],
     by rw [fourierPhase_four_eq]; change Complex.I ^ (4 * 2 + 1 : ℕ) = Complex.I
        rw [pow_add, hsqI 2, one_mul, pow_one],
     by rw [fourierPhase_four_eq]; exact hsqI 3⟩
  have hvec : widehatSpinPlus 4 3 (blochWallState 4 0) =
      ((6 : ℂ) * Complex.I) • ket ![true, false, false, false] +
      (-(6 : ℂ)) • ket ![false, true, false, false] +
      (-(6 : ℂ) * Complex.I) • ket ![false, false, true, false] +
      (6 : ℂ) • ket ![false, false, false, true] := by
    rw [blochWallState_four_eq]; ext x; rw [eq_vec4 x]
    cases x 0 <;> cases x 1 <;> cases x 2 <;> cases x 3 <;>
      simp [widehatSpinPlus_four_apply, hp.1, hp.2.1, hp.2.2.1, hp.2.2.2, ket_apply,
        Complex.ext_iff] <;> norm_num
  rw [hvec, norm_sq_ket_weight1, blochWallState_four_norm_sq]; simp; norm_num

/-- Counterexample for the Bloch wall structure-factor peak index printed in Section 3 (line 863):
for $\Xi_4^{\mathrm{Bloch}}(0) = (\widehat{S}^-_1)^2 |\uparrow\uparrow\uparrow\uparrow\rangle$,
the normalized structure factor at $\ell = 1$ equals $2/3 \ne 6 = (4/2)(4/2 + 1)$, while the peak
value $6$ occurs at $\ell = 3 \equiv -1 \pmod{4}$. -/
theorem erratum_bloch_wall_peak_counterexample :
    ‖widehatSpinPlus 4 1 (blochWallState 4 0)‖ ^ 2 / ‖blochWallState 4 0‖ ^ 2 ≠
      (4 / 2 : ℝ) * (4 / 2 + 1) := by rw [blochWallState_four_structureFactor_one]; norm_num

end BlochWallFour

/-! ### General-$L$ repaired Bloch-wall structure-factor identity -/

section BlochWallGeneral

private lemma norm_fourierPhase (L : ℕ) (ℓ : ℤ) (α : Fin L) : ‖fourierPhase L ℓ α‖ = 1 := by
  rw [fourierPhase_def]
  have h : 2 * (Real.pi : ℂ) * Complex.I * (ℓ : ℂ) * (((α.val + 1 : ℕ) : ℂ)) / (L : ℂ) =
      (((2 * Real.pi * (ℓ : ℝ) * ((α.val + 1 : ℕ) : ℝ) / (L : ℝ)) : ℝ) : ℂ) * Complex.I := by
    push_cast; ring
  rw [h, Complex.norm_exp_ofReal_mul_I]

private lemma fourierPhase_add (L : ℕ) (ℓ₁ ℓ₂ : ℤ) (α : Fin L) :
    fourierPhase L ℓ₁ α * fourierPhase L ℓ₂ α = fourierPhase L (ℓ₁ + ℓ₂) α := by
  simp only [fourierPhase_def, ← Complex.exp_add]
  congr 1; push_cast; ring

private lemma fourierPhase_eq_one_of_dvd {L : ℕ} (hL0 : 0 < L) {k : ℤ} (hdvd : (L : ℤ) ∣ k)
    (α : Fin L) : fourierPhase L k α = 1 := by
  obtain ⟨t, rfl⟩ := hdvd
  rw [fourierPhase_def]
  have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
  have h : 2 * (Real.pi : ℂ) * Complex.I * ((L : ℤ) * t : ℤ) * (((α.val + 1 : ℕ) : ℂ)) / (L : ℂ) =
      ((t * ((α.val + 1 : ℕ) : ℤ) : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; field_simp [hLne]
  rw [h, Complex.exp_int_mul_two_pi_mul_I]

private lemma sum_fourierPhase_eq_zero_of_not_dvd {L : ℕ} (hL0 : 0 < L) {k : ℤ}
    (hndvd : ¬ ((L : ℤ) ∣ k)) :
    ∑ α : Fin L, fourierPhase L k α = 0 := by
  set z : ℂ := Complex.exp (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ))
  have hzL : z ^ L = 1 := by
    dsimp only [z]
    rw [← Complex.exp_nat_mul]
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
    have h : (L : ℂ) * (2 * Real.pi * Complex.I * (k : ℂ) / (L : ℂ)) =
        (k : ℂ) * (2 * Real.pi * Complex.I) := by field_simp [hLne]
    rw [h, Complex.exp_int_mul_two_pi_mul_I]
  have hz_ne : z ≠ 1 := by
    intro h1
    rw [Complex.exp_eq_one_iff] at h1
    obtain ⟨n, hn⟩ := h1
    have hLne : (L : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hL0.ne'
    have hpi : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have heq : (k : ℂ) = (n : ℂ) * (L : ℂ) := by
      have h' : (k : ℂ) * (2 * Real.pi * Complex.I) =
          (n : ℂ) * (L : ℂ) * (2 * Real.pi * Complex.I) := by
        have hmul := congrArg (· * (L : ℂ)) hn
        have h1 : 2 * (Real.pi : ℂ) * Complex.I * (k : ℂ) / (L : ℂ) * (L : ℂ) =
            (k : ℂ) * (2 * Real.pi * Complex.I) := by
          rw [div_mul_cancel₀ _ hLne]; ring
        rw [h1] at hmul
        linear_combination hmul
      exact mul_right_cancel₀ hpi h'
    have hkz : k = n * (L : ℤ) := by exact_mod_cast heq
    exact hndvd ⟨n, by linarith⟩
  have hterm : ∀ α : Fin L, fourierPhase L k α = z * z ^ α.val := fun α ↦ by
    rw [fourierPhase_def]
    dsimp only [z]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; push_cast; ring
  simp_rw [hterm, ← Finset.mul_sum, Fin.sum_univ_eq_sum_range (fun i ↦ z ^ i),
    geom_sum_eq hz_ne, hzL, sub_self, zero_div, mul_zero]

private lemma widehatSpinMinus_pow_allUp_apply (L k : ℕ) (x : Fin L → Bool) :
    (((widehatSpinMinus L 1) ^ k) (ket (fun _ : Fin L ↦ false))).ofLp x =
      if downCount x = k then
        (k.factorial : ℂ) *
          ∏ α ∈ Finset.univ.filter (fun α : Fin L ↦ x α = true), fourierPhase L 1 α
      else 0 := by
  induction k generalizing x with
  | zero =>
    rw [pow_zero, one_apply_eq_self, ket_apply]
    have hiff : downCount x = 0 ↔ x = fun _ ↦ false := by
      rw [downCount_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
      constructor
      · intro h; funext α; cases hx : x α
        · rfl
        · exact absurd hx (h (Finset.mem_univ α))
      · intro h α _; simp [h]
    by_cases hx : downCount x = 0
    · have hxeq := hiff.mp hx
      have hemp : Finset.univ.filter (fun α : Fin L ↦ x α = true) = ∅ :=
        Finset.card_eq_zero.mp (by rwa [← downCount_def])
      rw [hemp]
      simp only [hx, ↓reduceIte]
      simp [hxeq]
    · have hxne : x ≠ fun _ ↦ false := fun h ↦ hx (hiff.mpr h)
      simp [hx, hxne]
  | succ k ih =>
    rw [pow_succ', Module.End.mul_eq_comp, LinearMap.comp_apply]
    nth_rw 1 [widehatSpinMinus_def]
    rw [LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply]
    have hterm_eq : ∀ α : Fin L,
        ((fourierPhase L 1 α • spinMinus α)
          (((widehatSpinMinus L 1) ^ k) (ket (fun _ : Fin L ↦ false)))).ofLp x =
          fourierPhase L 1 α *
            (if x α = true then
              if downCount (bitFlip α x) = k then
                (k.factorial : ℂ) *
                  ∏ β ∈ Finset.univ.filter (fun β : Fin L ↦ bitFlip α x β = true),
                    fourierPhase L 1 β
              else 0
            else 0) := fun α ↦ by
      simp only [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, spinMinus_apply]
      rw [ih]
    simp_rw [hterm_eq]
    set S : Finset (Fin L) := Finset.univ.filter (fun α : Fin L ↦ x α = true)
    have hcardS : S.card = downCount x := by rw [downCount_def]
    have hbit : ∀ α ∈ S,
        Finset.univ.filter (fun β : Fin L ↦ bitFlip α x β = true) = S.erase α := by
      intro α hα; ext β
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, S] at hα ⊢
      by_cases hβα : β = α
      · subst hβα; simp [bitFlip_same, hα]
      · simp [hβα, bitFlip_ne _ hβα]
    have hdown : ∀ α ∈ S, downCount (bitFlip α x) + 1 = downCount x := fun α hα ↦ by
      rw [downCount_def, hbit α hα, Finset.card_erase_add_one hα, hcardS]
    by_cases hdx : downCount x = k + 1
    · simp only [hdx, ↓reduceIte]
      have hsum :
          ∑ α : Fin L, fourierPhase L 1 α *
            (if x α = true then
              if downCount (bitFlip α x) = k then
                (k.factorial : ℂ) *
                  ∏ β ∈ Finset.univ.filter (fun β ↦ bitFlip α x β = true), fourierPhase L 1 β
              else 0
            else 0) =
          ∑ α ∈ S, (k.factorial : ℂ) * ∏ β ∈ S, fourierPhase L 1 β := by
        have hstep : ∀ α : Fin L,
            fourierPhase L 1 α *
              (if x α = true then
                if downCount (bitFlip α x) = k then
                  (k.factorial : ℂ) *
                    ∏ β ∈ Finset.univ.filter (fun β ↦ bitFlip α x β = true), fourierPhase L 1 β
                else 0
              else 0) =
            if x α = true then (k.factorial : ℂ) * ∏ β ∈ S, fourierPhase L 1 β else 0 := by
          intro α
          by_cases hxa : x α = true
          · have hα : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hxa⟩
            have hdk : downCount (bitFlip α x) = k := by have := hdown α hα; omega
            simp only [hxa, hdk, ↓reduceIte, hbit α hα]
            calc
              fourierPhase L 1 α * ((k.factorial : ℂ) * ∏ β ∈ S.erase α, fourierPhase L 1 β)
                  = (k.factorial : ℂ) *
                      (fourierPhase L 1 α * ∏ β ∈ S.erase α, fourierPhase L 1 β) := by ring
              _ = (k.factorial : ℂ) * ∏ β ∈ S, fourierPhase L 1 β := by
                    rw [Finset.mul_prod_erase _ _ hα]
          · simp [hxa]
        simp_rw [hstep]
        rw [← Finset.sum_filter]
      rw [hsum, Finset.sum_const, hcardS, hdx, nsmul_eq_mul, Nat.factorial_succ]
      push_cast; ring
    · simp only [hdx, ↓reduceIte]
      refine Finset.sum_eq_zero fun α _ ↦ ?_
      by_cases hxa : x α = true
      · have hαS : α ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ α, hxa⟩
        have hdk : downCount (bitFlip α x) ≠ k := by have := hdown α hαS; omega
        simp only [hxa, hdk, ↓reduceIte, mul_zero]
      · simp [hxa]

private lemma norm_sq_blochWallState_zero (L : ℕ) :
    ‖blochWallState L 0‖ ^ 2 = ((L / 2).factorial : ℝ) ^ 2 * (L.choose (L / 2) : ℝ) := by
  set m := L / 2
  rw [blochWallState_def, Nat.sub_zero, EuclideanSpace.norm_sq_eq]
  change ∑ x : Fin L → Bool,
    ‖(((widehatSpinMinus L 1) ^ m) (ket (fun _ : Fin L ↦ false))).ofLp x‖ ^ 2 = _
  simp_rw [widehatSpinMinus_pow_allUp_apply L m]
  let e : (Fin L → Bool) ≃ Finset (Fin L) :=
    { toFun := fun x ↦ Finset.univ.filter (fun α ↦ x α = true)
      invFun := fun S α ↦ decide (α ∈ S)
      left_inv := fun x ↦ by funext α; cases hx : x α <;> simp [hx]
      right_inv := fun S ↦ by ext α; simp }
  have hsum :
      ∑ x : Fin L → Bool,
        ‖if downCount x = m then
          (m.factorial : ℂ) *
            ∏ α ∈ Finset.univ.filter (fun α : Fin L ↦ x α = true), fourierPhase L 1 α
        else 0‖ ^ 2 =
      ∑ S : Finset (Fin L), if S.card = m then ((m.factorial : ℝ) ^ 2) else 0 := by
    refine Fintype.sum_equiv e _ _ fun x ↦ ?_
    have hcard : (e x).card = downCount x := by rw [downCount_def]; rfl
    by_cases hx : downCount x = m
    · have hxc : (e x).card = m := hcard.trans hx
      simp only [hx, hxc, ↓reduceIte, norm_mul, norm_prod]
      have hprod : ∏ α ∈ e x, ‖fourierPhase L 1 α‖ = 1 :=
        Finset.prod_eq_one fun α _ ↦ norm_fourierPhase L 1 α
      change (‖(m.factorial : ℂ)‖ * ∏ α ∈ e x, ‖fourierPhase L 1 α‖) ^ 2 = _
      rw [hprod, mul_one, Complex.norm_natCast]
    · have hxc : (e x).card ≠ m := by rwa [hcard]
      simp only [hx, hxc, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
  rw [hsum, ← Finset.sum_filter]
  have hfilt : Finset.univ.filter (fun S : Finset (Fin L) ↦ S.card = m) =
      Finset.powersetCard m (Finset.univ : Finset (Fin L)) := by
    ext S; simp [Finset.mem_powersetCard]
  rw [hfilt, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_comm]

private lemma widehatSpinPlus_blochWallState_zero_apply {L : ℕ} (hL2 : 2 ≤ L) (ℓ : ℤ)
    (y : Fin L → Bool) :
    (widehatSpinPlus L ℓ (blochWallState L 0)).ofLp y =
      if downCount y = L / 2 - 1 then
        ((L / 2).factorial : ℂ) *
          (∏ β ∈ Finset.univ.filter (fun β : Fin L ↦ y β = true), fourierPhase L 1 β) *
          (∑ α ∈ Finset.univ \ Finset.univ.filter (fun β : Fin L ↦ y β = true),
            fourierPhase L (ℓ + 1) α)
      else 0 := by
  set m := L / 2
  have hm1 : 1 ≤ m := by omega
  rw [blochWallState_def, Nat.sub_zero, widehatSpinPlus_def, LinearMap.sum_apply,
    WithLp.ofLp_sum, Finset.sum_apply]
  have hterm_eq : ∀ α : Fin L,
      ((fourierPhase L ℓ α • spinPlus α)
        (((widehatSpinMinus L 1) ^ (L / 2)) (ket (fun _ : Fin L ↦ false)))).ofLp y =
      fourierPhase L ℓ α *
        (if y α = true then 0
        else if downCount (bitFlip α y) = m then
          (m.factorial : ℂ) *
            ∏ β ∈ Finset.univ.filter (fun β : Fin L ↦ bitFlip α y β = true), fourierPhase L 1 β
        else 0) := fun α ↦ by
    rw [LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, spinPlus_apply]
    change fourierPhase L ℓ α *
      (if y α = true then 0
      else (((widehatSpinMinus L 1) ^ m) (ket (fun _ : Fin L ↦ false))).ofLp (bitFlip α y)) = _
    rw [widehatSpinMinus_pow_allUp_apply L m]
  simp_rw [hterm_eq]
  set S : Finset (Fin L) := Finset.univ.filter (fun β : Fin L ↦ y β = true)
  have hcardS : S.card = downCount y := by rw [downCount_def]
  have hbit : ∀ α ∈ Finset.univ \ S,
      Finset.univ.filter (fun β : Fin L ↦ bitFlip α y β = true) = insert α S := by
    intro α hα; ext β
    have hya : y α = false := by
      simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, S] at hα
      cases h : y α <;> simp_all
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, S]
    by_cases hβα : β = α
    · subst hβα; simp [bitFlip_same, hya]
    · simp [hβα, bitFlip_ne _ hβα]
  have hdown : ∀ α ∈ Finset.univ \ S, downCount (bitFlip α y) = downCount y + 1 := fun α hα ↦ by
    have hnot : α ∉ S := (Finset.mem_sdiff.mp hα).2
    rw [downCount_def, hbit α hα, Finset.card_insert_of_notMem hnot, hcardS]
  by_cases hdy : downCount y = m - 1
  · simp only [hdy, ↓reduceIte]
    have hfilt : Finset.univ \ S = Finset.univ.filter (fun α : Fin L ↦ y α = false) := by
      ext α; simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, S]
      cases y α <;> simp
    have hsum :
        ∑ α : Fin L, fourierPhase L ℓ α *
          (if y α = true then 0
          else if downCount (bitFlip α y) = m then
            (m.factorial : ℂ) *
              ∏ β ∈ Finset.univ.filter (fun β ↦ bitFlip α y β = true), fourierPhase L 1 β
          else 0) =
        ∑ α ∈ Finset.univ \ S,
          ((m.factorial : ℂ) * ∏ β ∈ S, fourierPhase L 1 β) * fourierPhase L (ℓ + 1) α := by
      have hstep : ∀ α : Fin L,
          fourierPhase L ℓ α *
            (if y α = true then 0
            else if downCount (bitFlip α y) = m then
              (m.factorial : ℂ) *
                ∏ β ∈ Finset.univ.filter (fun β ↦ bitFlip α y β = true), fourierPhase L 1 β
            else 0) =
          if α ∈ Finset.univ \ S then
            ((m.factorial : ℂ) * ∏ β ∈ S, fourierPhase L 1 β) * fourierPhase L (ℓ + 1) α
          else 0 := by
        intro α
        by_cases hα : α ∈ Finset.univ \ S
        · have hnot : α ∉ S := (Finset.mem_sdiff.mp hα).2
          have hya : y α = false := by
            simp only [Finset.mem_filter, Finset.mem_univ, true_and, S] at hnot
            cases h : y α <;> simp_all
          have hya_ne : ¬ (y α = true) := by simp [hya]
          have hdm : downCount (bitFlip α y) = m := by have := hdown α hα; omega
          simp only [hα, hya_ne, hdm, ↓reduceIte, hbit α hα, Finset.prod_insert hnot]
          calc
            fourierPhase L ℓ α *
                ((m.factorial : ℂ) * (fourierPhase L 1 α * ∏ β ∈ S, fourierPhase L 1 β))
                = ((m.factorial : ℂ) * ∏ β ∈ S, fourierPhase L 1 β) *
                    (fourierPhase L ℓ α * fourierPhase L 1 α) := by ring
            _ = ((m.factorial : ℂ) * ∏ β ∈ S, fourierPhase L 1 β) *
                    fourierPhase L (ℓ + 1) α := by rw [fourierPhase_add]
        · have hya : y α = true := by
            simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and,
              not_not, S] at hα
            exact hα
          simp only [hα, hya, ↓reduceIte, mul_zero]
      simp_rw [hstep]
      rw [← Finset.sum_filter]
      congr 1; ext α; simp
    rw [hsum, ← Finset.mul_sum]
  · simp only [hdy, ↓reduceIte]
    refine Finset.sum_eq_zero fun α _ ↦ ?_
    by_cases hya : y α = true
    · simp only [hya, ↓reduceIte, mul_zero]
    · have hαS : α ∈ Finset.univ \ S := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, Finset.mem_filter, true_and, S, hya]
        decide
      have hdm : downCount (bitFlip α y) ≠ m := by have := hdown α hαS; omega
      simp [hya, hdm]

private lemma card_powersetCard_mem {L r : ℕ} (hr : 1 ≤ r) (β : Fin L) :
    ((Finset.powersetCard r (Finset.univ : Finset (Fin L))).filter (fun S ↦ β ∈ S)).card =
      (L - 1).choose (r - 1) := by
  have hbij :
      ((Finset.powersetCard r (Finset.univ : Finset (Fin L))).filter (fun S ↦ β ∈ S)).card =
      (Finset.powersetCard (r - 1) ((Finset.univ : Finset (Fin L)).erase β)).card := by
    refine Finset.card_bij (fun S _ ↦ S.erase β) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSp, hβ⟩ := Finset.mem_filter.mp hS
      rw [Finset.mem_powersetCard] at hSp ⊢
      exact ⟨fun x hx ↦ Finset.mem_erase.mpr ⟨(Finset.mem_erase.mp hx).1, Finset.mem_univ x⟩,
        by rw [Finset.card_erase_of_mem hβ, hSp.2]⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      have h1 := (Finset.mem_filter.mp hS₁).2
      have h2 := (Finset.mem_filter.mp hS₂).2
      rw [← Finset.insert_erase h1, ← Finset.insert_erase h2, heq]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hβT : β ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      refine ⟨insert β T, Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by rw [Finset.card_insert_of_notMem hβT, hT.2]; omega⟩,
        Finset.mem_insert_self β T⟩, Finset.erase_insert hβT⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem (Finset.mem_univ β),
    Finset.card_univ, Fintype.card_fin]

private lemma card_powersetCard_mem_two {L r : ℕ} (hr : 2 ≤ r) {β γ : Fin L} (hne : β ≠ γ) :
    ((Finset.powersetCard r (Finset.univ : Finset (Fin L))).filter
        (fun S ↦ β ∈ S ∧ γ ∈ S)).card = (L - 2).choose (r - 2) := by
  have hbij :
      ((Finset.powersetCard r (Finset.univ : Finset (Fin L))).filter
        (fun S ↦ β ∈ S ∧ γ ∈ S)).card =
      (Finset.powersetCard (r - 2)
        (((Finset.univ : Finset (Fin L)).erase β).erase γ)).card := by
    refine Finset.card_bij (fun S _ ↦ (S.erase β).erase γ) ?_ ?_ ?_
    · intro S hS
      obtain ⟨hSp, hβ, hγ⟩ := Finset.mem_filter.mp hS
      rw [Finset.mem_powersetCard] at hSp ⊢
      have hγ' : γ ∈ S.erase β := Finset.mem_erase.mpr ⟨hne.symm, hγ⟩
      refine ⟨fun x hx ↦ ?_, by
        rw [Finset.card_erase_of_mem hγ', Finset.card_erase_of_mem hβ, hSp.2]; omega⟩
      obtain ⟨hxγ, hx'⟩ := Finset.mem_erase.mp hx
      obtain ⟨hxβ, _⟩ := Finset.mem_erase.mp hx'
      exact Finset.mem_erase.mpr ⟨hxγ, Finset.mem_erase.mpr ⟨hxβ, Finset.mem_univ x⟩⟩
    · intro S₁ hS₁ S₂ hS₂ heq
      obtain ⟨_, hβ1, hγ1⟩ := Finset.mem_filter.mp hS₁
      obtain ⟨_, hβ2, hγ2⟩ := Finset.mem_filter.mp hS₂
      have hγ1' : γ ∈ S₁.erase β := Finset.mem_erase.mpr ⟨hne.symm, hγ1⟩
      have hγ2' : γ ∈ S₂.erase β := Finset.mem_erase.mpr ⟨hne.symm, hγ2⟩
      have her : S₁.erase β = S₂.erase β := by
        rw [← Finset.insert_erase hγ1', ← Finset.insert_erase hγ2', heq]
      rw [← Finset.insert_erase hβ1, ← Finset.insert_erase hβ2, her]
    · intro T hT
      rw [Finset.mem_powersetCard] at hT
      have hγT : γ ∉ T := fun h ↦ (Finset.mem_erase.mp (hT.1 h)).1 rfl
      have hβT : β ∉ T := fun h ↦ (Finset.mem_erase.mp (Finset.mem_erase.mp (hT.1 h)).2).1 rfl
      have hβi : β ∉ insert γ T := by simp [hne, hβT]
      refine ⟨insert β (insert γ T), Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr
        ⟨Finset.subset_univ _, by
          rw [Finset.card_insert_of_notMem hβi, Finset.card_insert_of_notMem hγT, hT.2]; omega⟩,
        ⟨Finset.mem_insert_self _ _, Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)⟩⟩, by
        rw [Finset.erase_insert hβi, Finset.erase_insert hγT]⟩
  have hγu : γ ∈ (Finset.univ : Finset (Fin L)).erase β :=
    Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ γ⟩
  rw [hbij, Finset.card_powersetCard, Finset.card_erase_of_mem hγu,
    Finset.card_erase_of_mem (Finset.mem_univ β), Finset.card_univ, Fintype.card_fin]
  rfl

/-- Exact repaired Bloch-wall normalized structure-factor identity for all even $L \ge 2$ and
$\ell \in \mathbb{Z}$ (Section 3, line 863): for
$\Xi_L^{\mathrm{Bloch}}(0) = (\widehat{S}^-_1)^{L/2}|\uparrow\cdots\uparrow\rangle$,
$$\frac{\|\widehat{S}^+_\ell \Xi_L^{\mathrm{Bloch}}(0)\|^2}{\|\Xi_L^{\mathrm{Bloch}}(0)\|^2}
= \begin{cases}
(L/2)(L/2 + 1) & \text{if } L \mid (\ell + 1), \\
\dfrac{(L/2)(L/2 - 1)}{L - 1} & \text{if } L \nmid (\ell + 1).
\end{cases}$$ -/
theorem blochWallState_structureFactor {L : ℕ} (hL : Even L) (hL2 : 2 ≤ L) (ℓ : ℤ) :
    ‖widehatSpinPlus L ℓ (blochWallState L 0)‖ ^ 2 / ‖blochWallState L 0‖ ^ 2 =
      if ((L : ℤ) ∣ ℓ + 1) then
        ((L / 2 : ℕ) : ℝ) * (((L / 2 : ℕ) : ℝ) + 1)
      else
        ((L / 2 : ℕ) : ℝ) * (((L / 2 : ℕ) : ℝ) - 1) / ((L : ℝ) - 1) := by
  obtain ⟨m, rfl⟩ := hL
  have hm1 : 1 ≤ m := by omega
  have hL0 : 0 < m + m := by omega
  have hdiv2 : (m + m) / 2 = m := by omega
  have hnorm_den : ‖blochWallState (m + m) 0‖ ^ 2 =
      (m.factorial : ℝ) ^ 2 * ((m + m).choose m : ℝ) := by
    rw [norm_sq_blochWallState_zero, hdiv2]
  have hnum_eq : ‖widehatSpinPlus (m + m) ℓ (blochWallState (m + m) 0)‖ ^ 2 =
      (m.factorial : ℝ) ^ 2 *
        ∑ S ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m))),
          ‖∑ α ∈ Finset.univ \ S, fourierPhase (m + m) (ℓ + 1) α‖ ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp_rw [widehatSpinPlus_blochWallState_zero_apply hL2 ℓ, hdiv2]
    let e : (Fin (m + m) → Bool) ≃ Finset (Fin (m + m)) :=
      { toFun := fun x ↦ Finset.univ.filter (fun α ↦ x α = true)
        invFun := fun S α ↦ decide (α ∈ S)
        left_inv := fun x ↦ by funext α; cases hx : x α <;> simp [hx]
        right_inv := fun S ↦ by ext α; simp }
    have hsum :
        ∑ y : Fin (m + m) → Bool,
          ‖if downCount y = m - 1 then
            (m.factorial : ℂ) *
              (∏ β ∈ Finset.univ.filter (fun β : Fin (m + m) ↦ y β = true),
                fourierPhase (m + m) 1 β) *
              (∑ α ∈ Finset.univ \ Finset.univ.filter (fun β : Fin (m + m) ↦ y β = true),
                fourierPhase (m + m) (ℓ + 1) α)
          else 0‖ ^ 2 =
        ∑ S : Finset (Fin (m + m)),
          if S.card = m - 1 then
            (m.factorial : ℝ) ^ 2 *
              ‖∑ α ∈ Finset.univ \ S, fourierPhase (m + m) (ℓ + 1) α‖ ^ 2
          else 0 := by
      refine Fintype.sum_equiv e _ _ fun y ↦ ?_
      have hcard : (e y).card = downCount y := by rw [downCount_def]; rfl
      by_cases hy : downCount y = m - 1
      · have hyc : (e y).card = m - 1 := hcard.trans hy
        simp only [hy, hyc, ↓reduceIte, norm_mul, norm_prod]
        have hprod : ∏ β ∈ e y, ‖fourierPhase (m + m) 1 β‖ = 1 :=
          Finset.prod_eq_one fun β _ ↦ norm_fourierPhase (m + m) 1 β
        change ((‖(m.factorial : ℂ)‖ * ∏ β ∈ e y, ‖fourierPhase (m + m) 1 β‖) *
            ‖∑ α ∈ Finset.univ \ e y, fourierPhase (m + m) (ℓ + 1) α‖) ^ 2 = _
        rw [hprod, mul_one, Complex.norm_natCast, mul_pow]
      · have hyc : (e y).card ≠ m - 1 := by rwa [hcard]
        simp only [hy, hyc, ↓reduceIte, norm_zero, zero_pow (by norm_num : 2 ≠ 0)]
    rw [hsum, ← Finset.sum_filter, ← Finset.mul_sum]
    congr 1
    have hfilt : Finset.univ.filter (fun S : Finset (Fin (m + m)) ↦ S.card = m - 1) =
        Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m))) := by
      ext S; simp [Finset.mem_powersetCard]
    rw [hfilt]
  have hfac_ne : (m.factorial : ℝ) ^ 2 ≠ 0 := by positivity
  have hchoose_pos : (0 : ℝ) < ((m + m).choose m : ℝ) := by
    exact_mod_cast Nat.choose_pos (by omega : m ≤ m + m)
  rw [hnum_eq, hnorm_den, mul_div_mul_left _ _ hfac_ne, hdiv2]
  by_cases hdvd : ((m + m : ℕ) : ℤ) ∣ ℓ + 1
  · simp only [hdvd, ↓reduceIte]
    have hterm : ∀ S ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m))),
        ‖∑ α ∈ Finset.univ \ S, fourierPhase (m + m) (ℓ + 1) α‖ ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 := by
      intro S hS
      have hSc : S.card = m - 1 := (Finset.mem_powersetCard.mp hS).2
      have h1 : ∑ α ∈ Finset.univ \ S, fourierPhase (m + m) (ℓ + 1) α =
          (((Finset.univ \ S).card : ℕ) : ℂ) := by
        rw [Finset.sum_congr rfl fun α _ ↦ fourierPhase_eq_one_of_dvd hL0 hdvd α,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      have hcard : (Finset.univ \ S).card = m + 1 := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin,
          hSc]
        omega
      rw [h1, hcard, Complex.norm_natCast]
    rw [Finset.sum_congr rfl hterm, Finset.sum_const, Finset.card_powersetCard, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hbin : m * (m + m).choose m = (m + 1) * (m + m).choose (m - 1) := by
      have hsucc := Nat.choose_succ_right_eq (m + m) (m - 1)
      rw [show m - 1 + 1 = m by omega, show m + m - (m - 1) = m + 1 by omega] at hsucc
      linarith
    have hbinR : (m : ℝ) * ((m + m).choose m : ℝ) =
        ((m + 1 : ℕ) : ℝ) * ((m + m).choose (m - 1) : ℝ) := by exact_mod_cast hbin
    rw [div_eq_iff hchoose_pos.ne']
    push_cast at hbinR ⊢
    nlinarith [hbinR]
  · simp only [hdvd, ↓reduceIte]
    have hzero := sum_fourierPhase_eq_zero_of_not_dvd hL0 hdvd
    set z : Fin (m + m) → ℂ := fun α ↦ fourierPhase (m + m) (ℓ + 1) α
    have hcomp : ∀ S : Finset (Fin (m + m)),
        ‖∑ α ∈ Finset.univ \ S, z α‖ ^ 2 = ‖∑ β ∈ S, z β‖ ^ 2 := fun S ↦ by
      have hadd : (∑ α ∈ Finset.univ \ S, z α) + (∑ β ∈ S, z β) = 0 := by
        rw [Finset.sum_sdiff (Finset.subset_univ S)]; exact hzero
      have heq : ∑ α ∈ Finset.univ \ S, z α = -(∑ β ∈ S, z β) := eq_neg_of_add_eq_zero_left hadd
      rw [heq, norm_neg]
    have hre_sq : ∀ S : Finset (Fin (m + m)),
        ‖∑ β ∈ S, z β‖ ^ 2 = ∑ β ∈ S, ∑ γ ∈ S, (z β * star (z γ)).re := fun S ↦ by
      have hsq : ((‖∑ β ∈ S, z β‖ ^ 2 : ℝ) : ℂ) = (∑ β ∈ S, z β) * star (∑ γ ∈ S, z γ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      have hre := congrArg Complex.re hsq
      rw [Complex.ofReal_re, star_sum, Finset.sum_mul] at hre
      simp_rw [Finset.mul_sum, Complex.re_sum] at hre
      exact hre
    have hswap :
        ∑ S ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m))),
          ‖∑ α ∈ Finset.univ \ S, z α‖ ^ 2 =
        ∑ β : Fin (m + m), ∑ γ : Fin (m + m),
          (((Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m)))).filter
              (fun S ↦ β ∈ S ∧ γ ∈ S)).card : ℝ) * (z β * star (z γ)).re := by
      simp_rw [hcomp, hre_sq]
      calc
        ∑ S ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m))),
            ∑ β ∈ S, ∑ γ ∈ S, (z β * star (z γ)).re
            = ∑ S ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m))),
                ∑ β : Fin (m + m), ∑ γ : Fin (m + m),
                  if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0 := by
              refine Finset.sum_congr rfl fun S _ ↦ ?_
              have hSinner : ∀ β ∈ S, ∑ γ ∈ S, (z β * star (z γ)).re =
                  ∑ γ : Fin (m + m), if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0 := by
                intro β hβ
                have hif : ∀ γ : Fin (m + m),
                    (if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0) =
                      if γ ∈ S then (z β * star (z γ)).re else 0 := fun γ ↦ by
                  by_cases hγ : γ ∈ S <;> simp [hβ, hγ]
                simp_rw [hif, Finset.sum_ite_mem, Finset.univ_inter]
              rw [Finset.sum_congr rfl hSinner]
              have houter : ∀ β : Fin (m + m),
                  (∑ γ : Fin (m + m), if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0) =
                    if β ∈ S then
                      ∑ γ : Fin (m + m), if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0
                    else 0 := fun β ↦ by
                by_cases hβ : β ∈ S
                · simp only [hβ, ↓reduceIte]
                · simp only [hβ, ↓reduceIte]
                  exact Finset.sum_eq_zero fun γ _ ↦ by simp
              calc
                ∑ β ∈ S, ∑ γ : Fin (m + m),
                    (if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0)
                    = ∑ β : Fin (m + m), if β ∈ S then
                        ∑ γ : Fin (m + m), if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0
                      else 0 := by rw [Finset.sum_ite_mem, Finset.univ_inter]
                _ = ∑ β : Fin (m + m), ∑ γ : Fin (m + m),
                      if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0 := by
                    refine Finset.sum_congr rfl fun β _ ↦ (houter β).symm
        _ = ∑ β : Fin (m + m), ∑ γ : Fin (m + m),
              ∑ S ∈ Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m))),
                if β ∈ S ∧ γ ∈ S then (z β * star (z γ)).re else 0 := by
              rw [Finset.sum_comm]
              refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_comm
        _ = _ := by
              refine Finset.sum_congr rfl fun β _ ↦ Finset.sum_congr rfl fun γ _ ↦ ?_
              rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
    rw [hswap]
    have hdiag_val : ∀ β : Fin (m + m), (z β * star (z β)).re = 1 := fun β ↦ by
      have h : z β * star (z β) = ((‖z β‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow]
      rw [h, Complex.ofReal_re, norm_fourierPhase, one_pow]
    have hoff_sum : ∑ β : Fin (m + m), ∑ γ ∈ Finset.univ.erase β, (z β * star (z γ)).re =
        -((m + m : ℕ) : ℝ) := by
      have htot : ∑ β : Fin (m + m), ∑ γ : Fin (m + m), (z β * star (z γ)).re = 0 := by
        have h := hre_sq Finset.univ
        rw [hzero, norm_zero, zero_pow (by norm_num)] at h
        exact h.symm
      have hsplit : ∑ β : Fin (m + m), ∑ γ : Fin (m + m), (z β * star (z γ)).re =
          ∑ β : Fin (m + m), ((z β * star (z β)).re +
            ∑ γ ∈ Finset.univ.erase β, (z β * star (z γ)).re) :=
        Finset.sum_congr rfl fun β _ ↦ (Finset.add_sum_erase _ _ (Finset.mem_univ β)).symm
      rw [hsplit, Finset.sum_add_distrib] at htot
      simp_rw [hdiag_val, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        mul_one] at htot
      linarith
    have hL1_ne : ((m + m : ℕ) : ℝ) - 1 ≠ 0 := by
      have : (2 : ℝ) ≤ ((m + m : ℕ) : ℝ) := by exact_mod_cast hL2
      linarith
    by_cases hm1eq : m = 1
    · subst hm1eq
      have hzero_sum :
          ∑ β : Fin (1 + 1), ∑ γ : Fin (1 + 1),
            (((Finset.powersetCard (1 - 1) (Finset.univ : Finset (Fin (1 + 1)))).filter
                (fun S ↦ β ∈ S ∧ γ ∈ S)).card : ℝ) * (z β * star (z γ)).re = 0 := by
        refine Finset.sum_eq_zero fun β _ ↦ Finset.sum_eq_zero fun γ _ ↦ ?_
        have hcard : ((Finset.powersetCard (1 - 1) (Finset.univ : Finset (Fin (1 + 1)))).filter
            (fun S ↦ β ∈ S ∧ γ ∈ S)).card = 0 :=
          Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun S hS ⟨hβ, _⟩ ↦ by
            have hSc : S.card = 0 := (Finset.mem_powersetCard.mp hS).2
            rw [Finset.card_eq_zero.mp hSc] at hβ
            exact Finset.notMem_empty β hβ)
        rw [hcard, Nat.cast_zero, zero_mul]
      rw [hzero_sum]; simp
    · by_cases hm2eq : m = 2
      · subst hm2eq
        have hsplit :
            ∑ β : Fin 4, ∑ γ : Fin 4,
              (((Finset.powersetCard 1 (Finset.univ : Finset (Fin 4))).filter
                  (fun S ↦ β ∈ S ∧ γ ∈ S)).card : ℝ) * (z β * star (z γ)).re = 4 := by
          have hinner : ∀ β : Fin 4,
              ∑ γ : Fin 4,
                (((Finset.powersetCard 1 (Finset.univ : Finset (Fin 4))).filter
                    (fun S ↦ β ∈ S ∧ γ ∈ S)).card : ℝ) * (z β * star (z γ)).re = 1 := by
            intro β
            rw [Finset.sum_eq_single β]
            · have hcard : ((Finset.powersetCard 1 (Finset.univ : Finset (Fin 4))).filter
                  (fun S ↦ β ∈ S ∧ β ∈ S)).card = 1 := by
                have := card_powersetCard_mem (L := 4) (r := 1) le_rfl β
                simpa [and_self] using this
              rw [hcard, hdiag_val]; norm_num
            · intro γ _ hγβ
              have hcard0 : ((Finset.powersetCard 1 (Finset.univ : Finset (Fin 4))).filter
                  (fun S ↦ β ∈ S ∧ γ ∈ S)).card = 0 :=
                Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun S hS ⟨hβ, hγ⟩ ↦ by
                  have h1 := (Finset.mem_powersetCard.mp hS).2
                  have h2 : 2 ≤ S.card := by
                    have hsub : ({β, γ} : Finset (Fin 4)) ⊆ S := by
                      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                      rcases hx with rfl | rfl <;> assumption
                    calc 2 = ({β, γ} : Finset (Fin 4)).card :=
                          (Finset.card_pair (Ne.symm hγβ)).symm
                      _ ≤ S.card := Finset.card_le_card hsub
                  omega)
              simp [hcard0]
            · intro h; exact absurd (Finset.mem_univ β) h
          simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
          norm_num
        rw [hsplit]
        norm_num [Nat.choose]
      · have hm3 : 3 ≤ m := by omega
        have hr2 : 2 ≤ m - 1 := by omega
        have htotal :
            ∑ β : Fin (m + m), ∑ γ : Fin (m + m),
              (((Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m)))).filter
                  (fun S ↦ β ∈ S ∧ γ ∈ S)).card : ℝ) * (z β * star (z γ)).re =
            ((m + m : ℕ) : ℝ) * (((m + m - 2).choose (m - 2) : ℕ) : ℝ) := by
          have hrow : ∀ β : Fin (m + m),
              ∑ γ : Fin (m + m),
                (((Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m)))).filter
                    (fun S ↦ β ∈ S ∧ γ ∈ S)).card : ℝ) * (z β * star (z γ)).re =
              (((m + m - 1).choose (m - 2) : ℕ) : ℝ) +
                (((m + m - 2).choose (m - 3) : ℕ) : ℝ) *
                  ∑ γ ∈ Finset.univ.erase β, (z β * star (z γ)).re := by
            intro β
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ β), Finset.mul_sum]
            congr 1
            · have hc := card_powersetCard_mem (L := m + m) (r := m - 1) (by omega) β
              have hc' : ((Finset.powersetCard (m - 1) (Finset.univ : Finset (Fin (m + m)))).filter
                  (fun S ↦ β ∈ S ∧ β ∈ S)).card = (m + m - 1).choose (m - 2) := by
                simpa [and_self, show m - 1 - 1 = m - 2 by omega] using hc
              rw [hc', hdiag_val, mul_one]
            · refine Finset.sum_congr rfl fun γ hγ ↦ ?_
              have hne : β ≠ γ := (Finset.mem_erase.mp hγ).1.symm
              have hc := card_powersetCard_mem_two (L := m + m) (r := m - 1) hr2 hne
              rw [hc, show m - 1 - 2 = m - 3 by omega]
          simp_rw [hrow, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, hoff_sum]
          have hpascal : (m + m - 1).choose (m - 2) =
              (m + m - 2).choose (m - 3) + (m + m - 2).choose (m - 2) := by
            have h1 := Nat.choose_succ_succ (m + m - 2) (m - 3)
            have ha : (m + m - 2) + 1 = m + m - 1 := by omega
            have hb : (m - 3) + 1 = m - 2 := by omega
            simpa only [Nat.succ_eq_add_one, ha, hb] using h1
          have hpascalR : (((m + m - 1).choose (m - 2) : ℕ) : ℝ) =
              (((m + m - 2).choose (m - 3) : ℕ) : ℝ) +
                (((m + m - 2).choose (m - 2) : ℕ) : ℝ) := by exact_mod_cast hpascal
          rw [hpascalR]
          ring
        rw [htotal]
        have hbin : (m + m - 1) * ((m + m) * (m + m - 2).choose (m - 2)) =
            m * (m - 1) * (m + m).choose m := by
          have h1 : (m + m) * (m + m - 1).choose (m - 1) = m * (m + m).choose m := by
            have h := Nat.add_one_mul_choose_eq (m + m - 1) (m - 1)
            have ha : (m + m - 1) + 1 = m + m := by omega
            have hb : (m - 1) + 1 = m := by omega
            have h' : (m + m) * (m + m - 1).choose (m - 1) = (m + m).choose m * m := by
              simpa only [ha, hb] using h
            linarith
          have h2 : (m + m - 1) * (m + m - 2).choose (m - 2) =
              (m - 1) * (m + m - 1).choose (m - 1) := by
            have h := Nat.add_one_mul_choose_eq (m + m - 2) (m - 2)
            have ha : (m + m - 2) + 1 = m + m - 1 := by omega
            have hb : (m - 2) + 1 = m - 1 := by omega
            have h' : (m + m - 1) * (m + m - 2).choose (m - 2) =
                (m + m - 1).choose (m - 1) * (m - 1) := by
              simpa only [ha, hb] using h
            linarith
          calc
            (m + m - 1) * ((m + m) * (m + m - 2).choose (m - 2))
                = (m + m) * ((m + m - 1) * (m + m - 2).choose (m - 2)) := by ring
            _ = (m + m) * ((m - 1) * (m + m - 1).choose (m - 1)) := by rw [h2]
            _ = (m - 1) * ((m + m) * (m + m - 1).choose (m - 1)) := by ring
            _ = (m - 1) * (m * (m + m).choose m) := by rw [h1]
            _ = m * (m - 1) * (m + m).choose m := by ring
        have hbinR : (((m + m : ℕ) : ℝ) - 1) *
            (((m + m : ℕ) : ℝ) * (((m + m - 2).choose (m - 2) : ℕ) : ℝ)) =
            (m : ℝ) * ((m : ℝ) - 1) * ((m + m).choose m : ℝ) := by
          have h1 : (((m + m - 1 : ℕ) : ℝ)) = ((m + m : ℕ) : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have h2 : (((m - 1 : ℕ) : ℝ)) = (m : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega)]; simp
          have hbin' : (((m + m - 1 : ℕ) : ℝ)) *
              (((m + m : ℕ) : ℝ) * (((m + m - 2).choose (m - 2) : ℕ) : ℝ)) =
              (m : ℝ) * (((m - 1 : ℕ) : ℝ)) * ((m + m).choose m : ℝ) := by exact_mod_cast hbin
          rwa [h1, h2] at hbin'
        rw [div_eq_div_iff hchoose_pos.ne' hL1_ne]
        linarith [hbinR]

end BlochWallGeneral

end Papers.arxiv_2307_12773
