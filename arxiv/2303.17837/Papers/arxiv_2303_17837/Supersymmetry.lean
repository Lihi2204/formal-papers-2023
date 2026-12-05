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

public import Papers.arxiv_2303_17837.Defs
public import Papers.arxiv_2303_17837.QubitModel
public import Papers.arxiv_2303_17837.Symmetries

/-!
# Supercharges, Hamiltonian Decomposition, and $\mathfrak{sl}(1|1)$ Supersymmetry

This module formalizes the supercharge algebra and supersymmetric decomposition of the $XY$ central
spin Hamiltonian from Section 2 of W. J. P. van Tonder and J. Links, *"Supersymmetry and
integrability for a class of $XY$ central spin models"*, `arXiv:2303.17837v1`:

1. **Supercharge nilpotency and chirality** (Eq. (3)): $(\mathcal{A}^\pm)^2 = 0$ and
   $S_0^z \mathcal{A}^\pm = -\mathcal{A}^\pm S_0^z$.
2. **Supercharge sum and Hamiltonian decomposition**:
   $\mathcal{A}^+ + \mathcal{A}^- = H - 2\mu S_0^z$, the rescaled coupling identifications
   $(Y_j/2)^2 \pm (X_j/2)^2 = 2\epsilon_j, 2\beta$, and an explicit counterexample on
   `qubitCentralSpinSystem 1` refuting the unscaled literal relation.
3. **Supersymmetric square of the Hamiltonian** (Eq. (4)):
   $H^2 = \mu^2 I + (\mathcal{A}^+ + \mathcal{A}^-)^2 = \mu^2 I + \{\mathcal{A}^+, \mathcal{A}^-\}
   = (\gamma^2 + \lambda^2 + \mu^2)I + Q$.
4. **$\mathfrak{sl}(1|1)$ superalgebra realization, boson/fermion partner pairing, and
   non-negativity**: $[H^2 - \mu^2 I, \mathcal{A}^\pm] = 0$, the induced pairing of
   nonzero-eigenvalue $S_0^z$-chirality eigenstates under $\mathcal{A}^\pm$, and arbitrary-bath-spin
   Hilbert-space non-negativity of $H^2 - \mu^2 I$ (specialized to `QubitSpace (L + 1)`).
-/

public section

namespace Papers.arxiv_2303_17837

open Complex BigOperators Finset QuantumInformation

variable {L : ℕ} {A : Type*} [Ring A] [Algebra ℂ A]

/-! ## Section 2.3: Supercharge Nilpotency and Chirality (Eq. (3)) -/

/-- The raising operator $S_0^+$ commutes with every bath spin operator $S_j^\beta$. -/
theorem centralPlus_mul_S (sys : CentralSpinSystem L A) (j : Fin L) (b : SpinAxis) :
    centralPlus sys * sys.S j b = sys.S j b * centralPlus sys := by
  rw [centralPlus_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm, S0_mul_S, S0_mul_S]

/-- The lowering operator $S_0^-$ commutes with every bath spin operator $S_j^\beta$. -/
theorem centralMinus_mul_S (sys : CentralSpinSystem L A) (j : Fin L) (b : SpinAxis) :
    centralMinus sys * sys.S j b = sys.S j b * centralMinus sys := by
  rw [centralMinus_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm, S0_mul_S, S0_mul_S]

/-- Every central spin component $S_0^\alpha$ commutes with `bathFactorPlus`. -/
theorem S0_mul_bathFactorPlus (sys : CentralSpinSystem L A) (p : ModelParams L) (a : SpinAxis) :
    sys.S0 a * bathFactorPlus sys p = bathFactorPlus sys p * sys.S0 a := by
  rw [bathFactorPlus_def]
  simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    Finset.mul_sum, Finset.sum_mul, S0_mul_S]

/-- Every central spin component $S_0^\alpha$ commutes with `bathFactorMinus`. -/
theorem S0_mul_bathFactorMinus (sys : CentralSpinSystem L A) (p : ModelParams L) (a : SpinAxis) :
    sys.S0 a * bathFactorMinus sys p = bathFactorMinus sys p * sys.S0 a := by
  rw [bathFactorMinus_def]
  simp only [mul_add, add_mul, mul_sub, sub_mul, mul_smul_comm, smul_mul_assoc, mul_one, one_mul,
    Finset.mul_sum, Finset.sum_mul, S0_mul_S]

/-- $S_0^+$ commutes with `bathFactorPlus`. -/
theorem centralPlus_mul_bathFactorPlus (sys : CentralSpinSystem L A) (p : ModelParams L) :
    centralPlus sys * bathFactorPlus sys p = bathFactorPlus sys p * centralPlus sys := by
  rw [centralPlus_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    S0_mul_bathFactorPlus, S0_mul_bathFactorPlus]

/-- $S_0^+$ commutes with `bathFactorMinus`. -/
theorem centralPlus_mul_bathFactorMinus (sys : CentralSpinSystem L A) (p : ModelParams L) :
    centralPlus sys * bathFactorMinus sys p = bathFactorMinus sys p * centralPlus sys := by
  rw [centralPlus_def, add_mul, mul_add, smul_mul_assoc, mul_smul_comm,
    S0_mul_bathFactorMinus, S0_mul_bathFactorMinus]

/-- $S_0^-$ commutes with `bathFactorPlus`. -/
theorem centralMinus_mul_bathFactorPlus (sys : CentralSpinSystem L A) (p : ModelParams L) :
    centralMinus sys * bathFactorPlus sys p = bathFactorPlus sys p * centralMinus sys := by
  rw [centralMinus_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    S0_mul_bathFactorPlus, S0_mul_bathFactorPlus]

/-- $S_0^-$ commutes with `bathFactorMinus`. -/
theorem centralMinus_mul_bathFactorMinus (sys : CentralSpinSystem L A) (p : ModelParams L) :
    centralMinus sys * bathFactorMinus sys p = bathFactorMinus sys p * centralMinus sys := by
  rw [centralMinus_def, sub_mul, mul_sub, smul_mul_assoc, mul_smul_comm,
    S0_mul_bathFactorMinus, S0_mul_bathFactorMinus]

/-- Nilpotency of the supercharge $\mathcal{A}^+$: $(\mathcal{A}^+)^2 = 0$ (Section 2, line 125). -/
@[simp]
theorem superchargePlus_sq (sys : CentralSpinSystem L A) (p : ModelParams L) :
    superchargePlus sys p * superchargePlus sys p = 0 := by
  rw [superchargePlus_def]
  calc (centralMinus sys * bathFactorPlus sys p) * (centralMinus sys * bathFactorPlus sys p)
      = centralMinus sys * (bathFactorPlus sys p * centralMinus sys) * bathFactorPlus sys p := by
        simp only [mul_assoc]
    _ = centralMinus sys * (centralMinus sys * bathFactorPlus sys p) * bathFactorPlus sys p := by
        rw [← centralMinus_mul_bathFactorPlus]
    _ = (centralMinus sys * centralMinus sys) * bathFactorPlus sys p * bathFactorPlus sys p := by
        simp only [mul_assoc]
    _ = 0 := by simp

/-- Nilpotency of the conjugate supercharge $\mathcal{A}^-$: $(\mathcal{A}^-)^2 = 0$
(Section 2, line 125). -/
@[simp]
theorem superchargeMinus_sq (sys : CentralSpinSystem L A) (p : ModelParams L) :
    superchargeMinus sys p * superchargeMinus sys p = 0 := by
  rw [superchargeMinus_def]
  calc (centralPlus sys * bathFactorMinus sys p) * (centralPlus sys * bathFactorMinus sys p)
      = centralPlus sys * (bathFactorMinus sys p * centralPlus sys) * bathFactorMinus sys p := by
        simp only [mul_assoc]
    _ = centralPlus sys * (centralPlus sys * bathFactorMinus sys p) * bathFactorMinus sys p := by
        rw [← centralPlus_mul_bathFactorMinus]
    _ = (centralPlus sys * centralPlus sys) * bathFactorMinus sys p * bathFactorMinus sys p := by
        simp only [mul_assoc]
    _ = 0 := by simp

/-- Chirality anticommutation $S_0^z \mathcal{A}^+ = -\mathcal{A}^+ S_0^z$ (Section 2, line 126). -/
theorem S0_z_mul_superchargePlus (sys : CentralSpinSystem L A) (p : ModelParams L) :
    sys.S0 .z * superchargePlus sys p = -(superchargePlus sys p * sys.S0 .z) := by
  rw [superchargePlus_def, ← mul_assoc, S0_z_mul_centralMinus_eq_neg, neg_mul, mul_assoc,
    S0_mul_bathFactorPlus, mul_assoc]

/-- Chirality anticommutation $S_0^z \mathcal{A}^- = -\mathcal{A}^- S_0^z$ (Section 2, line 126). -/
theorem S0_z_mul_superchargeMinus (sys : CentralSpinSystem L A) (p : ModelParams L) :
    sys.S0 .z * superchargeMinus sys p = -(superchargeMinus sys p * sys.S0 .z) := by
  rw [superchargeMinus_def, ← mul_assoc, S0_z_mul_centralPlus_eq_neg, neg_mul, mul_assoc,
    S0_mul_bathFactorMinus, mul_assoc]

/-! ## Section 2.4: Supercharge Sum, Coupling Identifications, and Erratum Verification -/

/-- Explicit expansion of $\mathcal{A}^+ + \mathcal{A}^-$ (Section 2, line 128):
$$\mathcal{A}^+ + \mathcal{A}^- = 2\gamma S_0^x + 2\lambda S_0^y
+ 2\sum_{j=1}^L (f_j^- S_0^x S_j^x + f_j^+ S_0^y S_j^y).$$ -/
theorem superchargePlus_add_superchargeMinus (sys : CentralSpinSystem L A) (p : ModelParams L) :
    superchargePlus sys p + superchargeMinus sys p =
      ((2 * p.γ : ℝ) : ℂ) • sys.S0 .x + ((2 * p.«λ» : ℝ) : ℂ) • sys.S0 .y +
        (2 : ℂ) • ∑ j : Fin L,
          ((p.fMinus j : ℂ) • (sys.S0 .x * sys.S j .x) +
            (p.fPlus j : ℂ) • (sys.S0 .y * sys.S j .y)) := by
  have hhead :
      centralMinus sys * (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) • (1 : A)) +
          centralPlus sys * (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) • (1 : A)) =
        ((2 * p.γ : ℝ) : ℂ) • sys.S0 .x + ((2 * p.«λ» : ℝ) : ℂ) • sys.S0 .y := by
    rw [centralMinus_def, centralPlus_def, mul_smul_comm, mul_smul_comm, mul_one, mul_one,
      smul_sub, smul_add, smul_smul, smul_smul]
    have h1 : ((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) +
        ((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) = ((2 * p.γ : ℝ) : ℂ) := by
      push_cast; ring
    have h2 : (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) * Complex.I) -
        (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) * Complex.I) = ((2 * p.«λ» : ℝ) : ℂ) := by
      calc (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) * Complex.I) -
            (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) * Complex.I)
          = -(2 : ℂ) * (p.«λ» : ℂ) * (Complex.I * Complex.I) := by ring
        _ = ((2 * p.«λ» : ℝ) : ℂ) := by rw [Complex.I_mul_I]; push_cast; ring
    calc ((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) • sys.S0 .x -
          (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) * Complex.I) • sys.S0 .y +
          (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) • sys.S0 .x +
            (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) * Complex.I) • sys.S0 .y)
        = (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) +
            ((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ))) • sys.S0 .x +
          ((((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) * Complex.I) -
            (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) * Complex.I)) • sys.S0 .y := by
          simp only [add_smul, sub_smul]; abel
      _ = ((2 * p.γ : ℝ) : ℂ) • sys.S0 .x + ((2 * p.«λ» : ℝ) : ℂ) • sys.S0 .y := by
          rw [h1, h2]
  have hterm : ∀ j : Fin L,
      centralMinus sys *
          ((p.fMinus j : ℂ) • sys.S j .x + (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y) +
        centralPlus sys *
          ((p.fMinus j : ℂ) • sys.S j .x - (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y) =
      (2 : ℂ) • ((p.fMinus j : ℂ) • (sys.S0 .x * sys.S j .x) +
        (p.fPlus j : ℂ) • (sys.S0 .y * sys.S j .y)) := by
    intro j
    rw [centralMinus_def, centralPlus_def, mul_add, mul_sub, sub_mul, sub_mul, add_mul, add_mul]
    simp only [mul_smul_comm, smul_mul_assoc, smul_smul]
    have hI2 : (Complex.I * (p.fPlus j : ℂ) * Complex.I) = -(p.fPlus j : ℂ) := by
      calc Complex.I * (p.fPlus j : ℂ) * Complex.I
          = (p.fPlus j : ℂ) * (Complex.I * Complex.I) := by ring
        _ = -(p.fPlus j : ℂ) := by rw [Complex.I_mul_I]; ring
    rw [hI2, neg_smul, sub_neg_eq_add, smul_add, smul_smul, smul_smul]
    have htwo : ∀ (z : ℂ) (x : A), z • x + z • x = ((2 : ℂ) * z) • x := fun z x => by
      rw [← add_smul]; ring_nf
    rw [← htwo (p.fMinus j : ℂ) (sys.S0 .x * sys.S j .x),
      ← htwo (p.fPlus j : ℂ) (sys.S0 .y * sys.S j .y)]
    abel
  rw [superchargePlus_def, superchargeMinus_def, bathFactorPlus_def, bathFactorMinus_def,
    mul_add, mul_add, Finset.mul_sum, Finset.mul_sum]
  calc (centralMinus sys * (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) • (1 : A)) +
        ∑ j : Fin L, centralMinus sys *
          ((p.fMinus j : ℂ) • sys.S j .x + (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y)) +
      (centralPlus sys * (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) • (1 : A)) +
        ∑ j : Fin L, centralPlus sys *
          ((p.fMinus j : ℂ) • sys.S j .x - (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y))
      = (centralMinus sys * (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) • (1 : A)) +
          centralPlus sys * (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) • (1 : A))) +
        (∑ j : Fin L, centralMinus sys *
            ((p.fMinus j : ℂ) • sys.S j .x + (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y) +
          ∑ j : Fin L, centralPlus sys *
            ((p.fMinus j : ℂ) • sys.S j .x - (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y)) := by
        abel
    _ = (centralMinus sys * (((p.γ : ℂ) + Complex.I * (p.«λ» : ℂ)) • (1 : A)) +
          centralPlus sys * (((p.γ : ℂ) - Complex.I * (p.«λ» : ℂ)) • (1 : A))) +
        ∑ j : Fin L, (centralMinus sys *
            ((p.fMinus j : ℂ) • sys.S j .x + (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y) +
          centralPlus sys *
            ((p.fMinus j : ℂ) • sys.S j .x - (Complex.I * (p.fPlus j : ℂ)) • sys.S j .y)) := by
        rw [Finset.sum_add_distrib]
    _ = ((2 * p.γ : ℝ) : ℂ) • sys.S0 .x + ((2 * p.«λ» : ℝ) : ℂ) • sys.S0 .y +
        (2 : ℂ) • ∑ j : Fin L,
          ((p.fMinus j : ℂ) • (sys.S0 .x * sys.S j .x) +
            (p.fPlus j : ℂ) • (sys.S0 .y * sys.S j .y)) := by
        simp only [hhead, hterm, Finset.smul_sum, add_assoc]

/-- Decomposition of the Hamiltonian into the supercharge sum and central Zeeman term
(Section 2, line 129):
$$\mathcal{A}^+ + \mathcal{A}^- = H - 2\mu S_0^z.$$ -/
theorem superchargePlus_add_superchargeMinus_eq_hamiltonian_sub
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    superchargePlus sys p + superchargeMinus sys p =
      hamiltonian sys p.toCouplingParams - ((2 * p.μ : ℝ) : ℂ) • sys.S0 .z := by
  rw [superchargePlus_add_superchargeMinus, hamiltonian_def]
  simp only [ModelParams.toCouplingParams_Bx, ModelParams.toCouplingParams_By,
    ModelParams.toCouplingParams_Bz, ModelParams.toCouplingParams_X,
    ModelParams.toCouplingParams_Y, Finset.smul_sum, smul_add, smul_smul]
  push_cast
  abel

/-- Rescaled coupling parameter sum identity $(Y_j / 2)^2 + (X_j / 2)^2 = 2\epsilon_j$
(Section 2, line 133). -/
theorem toCouplingParams_Y_sq_add_X_sq {p : ModelParams L} (hp : p.WellFormed) (j : Fin L) :
    (p.toCouplingParams.Y j / 2) ^ 2 + (p.toCouplingParams.X j / 2) ^ 2 = 2 * p.ε j := by
  simp only [ModelParams.toCouplingParams_Y, ModelParams.toCouplingParams_X,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ), p.fPlus_sq (hp := hp), p.fMinus_sq (hp := hp)]
  ring

/-- Direct squared coupling sum identity $Y_j^2 + X_j^2 = 8\epsilon_j$ under $X_j = 2 f_j^-$,
$Y_j = 2 f_j^+$. -/
theorem toCouplingParams_Y_sq_add_X_sq_scaled {p : ModelParams L} (hp : p.WellFormed) (j : Fin L) :
    p.toCouplingParams.Y j ^ 2 + p.toCouplingParams.X j ^ 2 = 8 * p.ε j := by
  simp only [ModelParams.toCouplingParams_Y, ModelParams.toCouplingParams_X, mul_pow,
    p.fPlus_sq (hp := hp), p.fMinus_sq (hp := hp)]
  ring

/-- Rescaled coupling parameter difference identity $(Y_j / 2)^2 - (X_j / 2)^2 = 2\beta$
(Section 2, line 134). -/
theorem toCouplingParams_Y_sq_sub_X_sq {p : ModelParams L} (hp : p.WellFormed) (j : Fin L) :
    (p.toCouplingParams.Y j / 2) ^ 2 - (p.toCouplingParams.X j / 2) ^ 2 = 2 * p.β := by
  simp only [ModelParams.toCouplingParams_Y, ModelParams.toCouplingParams_X,
    mul_div_cancel_left₀ _ (two_ne_zero' ℝ), p.fPlus_sq (hp := hp), p.fMinus_sq (hp := hp)]
  ring

/-- Direct squared coupling difference identity $Y_j^2 - X_j^2 = 8\beta$ under $X_j = 2 f_j^-$,
$Y_j = 2 f_j^+$. -/
theorem toCouplingParams_Y_sq_sub_X_sq_scaled {p : ModelParams L} (hp : p.WellFormed) (j : Fin L) :
    p.toCouplingParams.Y j ^ 2 - p.toCouplingParams.X j ^ 2 = 8 * p.β := by
  simp only [ModelParams.toCouplingParams_Y, ModelParams.toCouplingParams_X, mul_pow,
    p.fPlus_sq (hp := hp), p.fMinus_sq (hp := hp)]
  ring

@[simp]
private lemma end_mul_apply {n : ℕ} (f g : QubitSpace n →ₗ[ℂ] QubitSpace n) (ψ : QubitSpace n) :
    (f * g) ψ = f (g ψ) := rfl

/-- **Transverse coupling normalization counterexample** (Section 2, lines 129–135; see
`README.md` `## Formalization Notes`): on the concrete
2-qubit Hilbert space `qubitCentralSpinSystem 1` ($L = 1$) with well-formed parameters
$\gamma = \lambda = \mu = 0$, $\beta = 1$, $\epsilon_0 = 2$, the literal unscaled positive couplings
$X_0 = f_0^- = 1$ and $Y_0 = f_0^+ = \sqrt{3}$ satisfy $Y_0^2 + X_0^2 = 2\epsilon_0$ and
$Y_0^2 - X_0^2 = 2\beta$, yet violate $\mathcal{A}^+ + \mathcal{A}^- = H - 2\mu S_0^z$ by a factor
of $2$ on the interaction sum. -/
theorem erratum_literal_unscaled_coupling_ne :
    let sys := qubitCentralSpinSystem 1
    let p : ModelParams 1 := ⟨0, 0, 0, 1, fun _ => 2⟩
    let c_lit : CouplingParams 1 := ⟨0, 0, 0, fun _ => 1, fun _ => Real.sqrt 3⟩
    p.WellFormed ∧
      c_lit.Y 0 ^ 2 + c_lit.X 0 ^ 2 = 2 * p.ε 0 ∧
      c_lit.Y 0 ^ 2 - c_lit.X 0 ^ 2 = 2 * p.β ∧
      superchargePlus sys p + superchargeMinus sys p ≠
        hamiltonian sys c_lit - ((2 * p.μ : ℝ) : ℂ) • sys.S0 .z := by
  dsimp only
  refine ⟨⟨fun _ => by norm_num, fun _ => by norm_num, fun i j _ => Subsingleton.elim i j⟩,
    by norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)],
    by norm_num [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)], ?_⟩
  intro hEq
  let sys := qubitCentralSpinSystem 1
  let p : ModelParams 1 := ⟨0, 0, 0, 1, fun _ => 2⟩
  let c_lit : CouplingParams 1 := ⟨0, 0, 0, fun _ => 1, fun _ => Real.sqrt 3⟩
  have hfM : p.fMinus 0 = 1 := by rw [ModelParams.fMinus_def]; norm_num
  have hfP : p.fPlus 0 = Real.sqrt 3 := by rw [ModelParams.fPlus_def]; norm_num
  have hflip : bitFlip (0 : Fin 1).succ (bitFlip (0 : Fin (1 + 1)) (fun _ => true)) =
      (fun _ => false) := by ext i; fin_cases i <;> rfl
  have hflip1 : bitFlip (0 : Fin (1 + 1)) (fun _ => true) (0 : Fin 1).succ = true := rfl
  have hLHS :
      ((superchargePlus sys p + superchargeMinus sys p) (ket (fun _ => false))).ofLp
        (fun _ => true) = ((1 - Real.sqrt 3) / 2 : ℝ) := by
    rw [superchargePlus_add_superchargeMinus]
    simp only [p, sys, Fin.sum_univ_one, hfM, hfP, MulZeroClass.mul_zero, Complex.ofReal_zero,
      zero_smul, add_zero, zero_add, qubitCentralSpinSystem_S0, qubitCentralSpinSystem_S,
      qubitSpinOp_x, qubitSpinOp_y, LinearMap.smul_apply, LinearMap.add_apply,
      end_mul_apply, pauliXOp_apply, pauliYOp_apply, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, hflip, hflip1, ket_apply, ↓reduceIte, bitSpin_true, Complex.ofReal_neg,
      Complex.ofReal_one]
    push_cast
    linear_combination ((Real.sqrt 3 : ℂ) / 2) * Complex.I_mul_I
  have hRHS :
      ((hamiltonian sys c_lit - ((2 * p.μ : ℝ) : ℂ) • sys.S0 .z) (ket (fun _ => false))).ofLp
        (fun _ => true) = ((1 - Real.sqrt 3) / 4 : ℝ) := by
    rw [hamiltonian_def]
    simp only [p, c_lit, sys, Fin.sum_univ_one, MulZeroClass.mul_zero, Complex.ofReal_zero,
      zero_smul, add_zero, zero_add, sub_zero, qubitCentralSpinSystem_S0,
      qubitCentralSpinSystem_S, qubitSpinOp_x, qubitSpinOp_y, LinearMap.smul_apply,
      LinearMap.add_apply, end_mul_apply, pauliXOp_apply, pauliYOp_apply, PiLp.add_apply,
      PiLp.smul_apply, smul_eq_mul, hflip, hflip1, ket_apply, ↓reduceIte, bitSpin_true,
      Complex.ofReal_neg, Complex.ofReal_one]
    push_cast
    linear_combination ((Real.sqrt 3 : ℂ) / 4) * Complex.I_mul_I
  have hval : (((1 - Real.sqrt 3) / 2 : ℝ) : ℂ) = (((1 - Real.sqrt 3) / 4 : ℝ) : ℂ) := by
    rw [← hLHS, ← hRHS, hEq]
  have hreal : (1 - Real.sqrt 3) / 2 = (1 - Real.sqrt 3) / 4 :=
    Complex.ofReal_injective hval
  have hsqrt3 : Real.sqrt 3 = 1 := by linarith
  have h3 : (3 : ℝ) = 1 := by
    calc (3 : ℝ) = Real.sqrt 3 ^ 2 := (Real.sq_sqrt (by norm_num)).symm
      _ = 1 := by rw [hsqrt3]; norm_num
  norm_num at h3

/-! ## Section 2.5: Supersymmetric Square of the Hamiltonian $H^2$ (Eq. (4)) -/

/-- First identity in Eq. (4) (Section 2, line 139):
$$H^2 = \mu^2 I + (\mathcal{A}^+ + \mathcal{A}^-)^2.$$ -/
theorem hamiltonian_sq_eq_mu_sq_add_supercharge_sum_sq
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams =
      ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A) +
        (superchargePlus sys p + superchargeMinus sys p) *
          (superchargePlus sys p + superchargeMinus sys p) := by
  have hH : hamiltonian sys p.toCouplingParams =
      ((2 * p.μ : ℝ) : ℂ) • sys.S0 .z + (superchargePlus sys p + superchargeMinus sys p) := by
    rw [superchargePlus_add_superchargeMinus_eq_hamiltonian_sub]
    abel
  have hanticomm :
      sys.S0 .z * (superchargePlus sys p + superchargeMinus sys p) +
        (superchargePlus sys p + superchargeMinus sys p) * sys.S0 .z = 0 := by
    rw [mul_add, add_mul, S0_z_mul_superchargePlus, S0_z_mul_superchargeMinus]
    abel
  have hZsq : (((2 * p.μ : ℝ) : ℂ) • sys.S0 .z) * (((2 * p.μ : ℝ) : ℂ) • sys.S0 .z) =
      ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A) := by
    rw [smul_mul_smul_comm, sys.S0_sq .z, smul_smul]
    congr 1
    push_cast
    ring
  generalize superchargePlus sys p + superchargeMinus sys p = A_sum at hH hanticomm ⊢
  calc hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams
      = (((2 * p.μ : ℝ) : ℂ) • sys.S0 .z + A_sum) *
          (((2 * p.μ : ℝ) : ℂ) • sys.S0 .z + A_sum) := by
        rw [← hH]
    _ = (((2 * p.μ : ℝ) : ℂ) • sys.S0 .z) * (((2 * p.μ : ℝ) : ℂ) • sys.S0 .z) +
          ((2 * p.μ : ℝ) : ℂ) • (sys.S0 .z * A_sum + A_sum * sys.S0 .z) +
          A_sum * A_sum := by
        simp only [add_mul, mul_add, smul_mul_assoc, mul_smul_comm, smul_add]
        abel
    _ = ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A) + A_sum * A_sum := by
        rw [hZsq, hanticomm, smul_zero, add_zero]

/-- Nilpotency $(\mathcal{A}^\pm)^2 = 0$ reduces $(\mathcal{A}^+ + \mathcal{A}^-)^2$ to the
anticommutator $\{\mathcal{A}^+, \mathcal{A}^-\}$ (Section 2, line 140). -/
theorem supercharge_sum_sq_eq_anticommutator
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    (superchargePlus sys p + superchargeMinus sys p) *
        (superchargePlus sys p + superchargeMinus sys p) =
      superchargePlus sys p * superchargeMinus sys p +
        superchargeMinus sys p * superchargePlus sys p := by
  simp only [mul_add, add_mul, superchargePlus_sq, superchargeMinus_sq, zero_add, add_zero]
  abel

/-- Second identity in Eq. (4) (Section 2, line 140):
$$H^2 = \mu^2 I + \mathcal{A}^+ \mathcal{A}^- + \mathcal{A}^- \mathcal{A}^+.$$ -/
theorem hamiltonian_sq_eq_mu_sq_add_anticommutator
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams =
      ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A) +
        (superchargePlus sys p * superchargeMinus sys p +
          superchargeMinus sys p * superchargePlus sys p) := by
  rw [hamiltonian_sq_eq_mu_sq_add_supercharge_sum_sq, supercharge_sum_sq_eq_anticommutator]

private noncomputable def bathX (sys : CentralSpinSystem L A) (p : ModelParams L) : A :=
  (p.γ : ℂ) • (1 : A) + ∑ j : Fin L, (p.fMinus j : ℂ) • sys.S j .x

private noncomputable def bathY (sys : CentralSpinSystem L A) (p : ModelParams L) : A :=
  (p.«λ» : ℂ) • (1 : A) + ∑ j : Fin L, (p.fPlus j : ℂ) • sys.S j .y

private lemma bathFactorPlus_eq_bathX_add (sys : CentralSpinSystem L A) (p : ModelParams L) :
    bathFactorPlus sys p = bathX sys p + Complex.I • bathY sys p := by
  rw [bathFactorPlus_def, bathX, bathY, smul_add, Finset.smul_sum]
  simp only [add_smul, mul_smul, Finset.sum_add_distrib]
  abel

private lemma bathFactorMinus_eq_bathX_sub (sys : CentralSpinSystem L A) (p : ModelParams L) :
    bathFactorMinus sys p = bathX sys p - Complex.I • bathY sys p := by
  rw [bathFactorMinus_def, bathX, bathY, smul_add, Finset.smul_sum]
  simp only [sub_smul, mul_smul, Finset.sum_sub_distrib]
  abel

private lemma add_sum_mul_add_sum (c d : ℂ) (a b : Fin L → A) :
    (c • (1 : A) + ∑ j : Fin L, a j) * (d • (1 : A) + ∑ k : Fin L, b k) =
      (c * d) • (1 : A) + d • ∑ j : Fin L, a j + c • ∑ k : Fin L, b k +
        ∑ j : Fin L, ∑ k : Fin L, a j * b k := by
  rw [add_mul, mul_add, mul_add, smul_mul_smul_comm, mul_one, smul_mul_assoc, one_mul,
    mul_smul_comm, mul_one, Finset.sum_mul]
  simp only [Finset.mul_sum]
  abel

private lemma bathX_sq_add_bathY_sq (sys : CentralSpinSystem L A) (p : ModelParams L) :
    bathX sys p * bathX sys p + bathY sys p * bathY sys p =
      ((p.γ ^ 2 + p.«λ» ^ 2 : ℝ) : ℂ) • (1 : A) +
        (2 : ℂ) • ∑ j : Fin L, (((p.γ * p.fMinus j : ℝ) : ℂ) • sys.S j .x +
          ((p.«λ» * p.fPlus j : ℝ) : ℂ) • sys.S j .y) +
        ∑ j : Fin L, ∑ k : Fin L,
          (((p.fMinus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) +
            ((p.fPlus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y)) := by
  have htwo : ∀ (c : ℂ) (x : A), c • x + c • x = (2 : ℂ) • (c • x) := fun c x => by
    rw [← add_smul, ← mul_smul]; ring_nf
  have hX : bathX sys p * bathX sys p =
      ((p.γ ^ 2 : ℝ) : ℂ) • (1 : A) +
        (2 : ℂ) • ∑ j : Fin L, ((p.γ * p.fMinus j : ℝ) : ℂ) • sys.S j .x +
        ∑ j : Fin L, ∑ k : Fin L,
          ((p.fMinus j * p.fMinus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .x) := by
    rw [bathX, add_sum_mul_add_sum, add_assoc (((p.γ : ℂ) * (p.γ : ℂ)) • (1 : A)),
      htwo (p.γ : ℂ) (∑ j : Fin L, (p.fMinus j : ℂ) • sys.S j .x)]
    push_cast
    simp only [Finset.smul_sum, smul_smul, sq, smul_mul_smul_comm]
  have hY : bathY sys p * bathY sys p =
      ((p.«λ» ^ 2 : ℝ) : ℂ) • (1 : A) +
        (2 : ℂ) • ∑ j : Fin L, ((p.«λ» * p.fPlus j : ℝ) : ℂ) • sys.S j .y +
        ∑ j : Fin L, ∑ k : Fin L,
          ((p.fPlus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .y * sys.S k .y) := by
    rw [bathY, add_sum_mul_add_sum, add_assoc (((p.«λ» : ℂ) * (p.«λ» : ℂ)) • (1 : A)),
      htwo (p.«λ» : ℂ) (∑ j : Fin L, (p.fPlus j : ℂ) • sys.S j .y)]
    push_cast
    simp only [Finset.smul_sum, smul_smul, sq, smul_mul_smul_comm]
  rw [hX, hY]
  simp only [Finset.sum_add_distrib, smul_add, Complex.ofReal_add, add_smul]
  abel

private lemma bathX_comm_bathY (sys : CentralSpinSystem L A) (p : ModelParams L) :
    bathX sys p * bathY sys p - bathY sys p * bathX sys p =
      Complex.I • ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • sys.S j .z := by
  have hexpand :
      bathX sys p * bathY sys p - bathY sys p * bathX sys p =
        ∑ j : Fin L, ∑ k : Fin L,
          ((p.fMinus j * p.fPlus k : ℝ) : ℂ) •
            (sys.S j .x * sys.S k .y - sys.S k .y * sys.S j .x) := by
    rw [bathX, bathY, add_sum_mul_add_sum, add_sum_mul_add_sum,
      mul_comm (p.«λ» : ℂ) (p.γ : ℂ)]
    have hcomm_sum :
        ∑ k : Fin L, ∑ j : Fin L,
            ((p.fPlus k : ℂ) • sys.S k .y) * ((p.fMinus j : ℂ) • sys.S j .x) =
          ∑ j : Fin L, ∑ k : Fin L,
            ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S k .y * sys.S j .x) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      rw [smul_mul_smul_comm, mul_comm (p.fPlus k : ℂ)]
      push_cast
      rfl
    have hprod_sum :
        ∑ j : Fin L, ∑ k : Fin L,
            ((p.fMinus j : ℂ) • sys.S j .x) * ((p.fPlus k : ℂ) • sys.S k .y) =
          ∑ j : Fin L, ∑ k : Fin L,
            ((p.fMinus j * p.fPlus k : ℝ) : ℂ) • (sys.S j .x * sys.S k .y) :=
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => by
        rw [smul_mul_smul_comm]; push_cast; rfl
    rw [hcomm_sum, hprod_sum]
    simp only [smul_sub, Finset.sum_sub_distrib]
    abel
  rw [hexpand, Finset.smul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · have hcomm := sys.comm_S j j .x .y
    simp only [↓reduceIte, sum_spinAxis, leviCivita_self_outer, leviCivita_self_right,
      leviCivita_x_y_z, Complex.ofReal_zero, zero_smul, zero_add, Complex.ofReal_one,
      one_smul] at hcomm
    rw [hcomm, smul_comm Complex.I]
    congr 2
    exact mul_comm (p.fMinus j) (p.fPlus j)
  · intro k _ hkj
    have hcomm := sys.comm_S j k .x .y
    simp only [hkj.symm, ↓reduceIte] at hcomm
    rw [hcomm, smul_zero]
  · intro hj
    exact False.elim (hj (Finset.mem_univ j))

/-- Evaluation of the supercharge anticommutator
$\mathcal{A}^+ \mathcal{A}^- + \mathcal{A}^- \mathcal{A}^+ = (\gamma^2 + \lambda^2)I + Q$
(Section 2, lines 140–148). -/
theorem supercharge_anticommutator_eq_operatorQ
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    superchargePlus sys p * superchargeMinus sys p +
        superchargeMinus sys p * superchargePlus sys p =
      ((p.γ ^ 2 + p.«λ» ^ 2 : ℝ) : ℂ) • (1 : A) + operatorQ sys p := by
  have h1 : superchargePlus sys p * superchargeMinus sys p =
      (centralMinus sys * centralPlus sys) * (bathFactorPlus sys p * bathFactorMinus sys p) := by
    rw [superchargePlus_def, superchargeMinus_def, mul_assoc, ← mul_assoc (bathFactorPlus sys p),
      ← centralPlus_mul_bathFactorPlus, mul_assoc, mul_assoc]
  have h2 : superchargeMinus sys p * superchargePlus sys p =
      (centralPlus sys * centralMinus sys) * (bathFactorMinus sys p * bathFactorPlus sys p) := by
    rw [superchargePlus_def, superchargeMinus_def, mul_assoc, ← mul_assoc (bathFactorMinus sys p),
      ← centralMinus_mul_bathFactorMinus, mul_assoc, mul_assoc]
  have hBpBm :
      bathFactorPlus sys p * bathFactorMinus sys p =
        (bathX sys p * bathX sys p + bathY sys p * bathY sys p) -
          Complex.I • (bathX sys p * bathY sys p - bathY sys p * bathX sys p) := by
    rw [bathFactorPlus_eq_bathX_add, bathFactorMinus_eq_bathX_sub]
    simp only [mul_sub, add_mul, smul_mul_assoc, mul_smul_comm, smul_add, smul_sub, smul_smul]
    rw [Complex.I_mul_I, neg_one_smul]
    abel
  have hBmBp :
      bathFactorMinus sys p * bathFactorPlus sys p =
        (bathX sys p * bathX sys p + bathY sys p * bathY sys p) +
          Complex.I • (bathX sys p * bathY sys p - bathY sys p * bathX sys p) := by
    rw [bathFactorPlus_eq_bathX_add, bathFactorMinus_eq_bathX_sub]
    simp only [mul_add, sub_mul, smul_mul_assoc, mul_smul_comm, smul_sub, smul_smul]
    rw [Complex.I_mul_I, neg_one_smul]
    abel
  rw [h1, h2, centralMinus_mul_centralPlus, centralPlus_mul_centralMinus, hBpBm, hBmBp]
  set S := bathX sys p * bathX sys p + bathY sys p * bathY sys p
  set D := bathX sys p * bathY sys p - bathY sys p * bathX sys p
  have hhalf : ((1 / 2 : ℝ) : ℂ) • S + ((1 / 2 : ℝ) : ℂ) • S = S := by
    rw [← add_smul]; push_cast; norm_num
  have htwo : sys.S0 .z * (Complex.I • D) + sys.S0 .z * (Complex.I • D) =
      (2 : ℂ) • (sys.S0 .z * (Complex.I • D)) := by
    calc sys.S0 .z * (Complex.I • D) + sys.S0 .z * (Complex.I • D)
        = (1 : ℂ) • (sys.S0 .z * (Complex.I • D)) + (1 : ℂ) • (sys.S0 .z * (Complex.I • D)) := by
          rw [one_smul]
      _ = (2 : ℂ) • (sys.S0 .z * (Complex.I • D)) := by rw [← add_smul]; norm_num
  have halg :
      (((1 / 2 : ℝ) : ℂ) • (1 : A) - sys.S0 .z) * (S - Complex.I • D) +
        (((1 / 2 : ℝ) : ℂ) • (1 : A) + sys.S0 .z) * (S + Complex.I • D) =
      S + (2 : ℂ) • (sys.S0 .z * (Complex.I • D)) := by
    calc (((1 / 2 : ℝ) : ℂ) • (1 : A) - sys.S0 .z) * (S - Complex.I • D) +
          (((1 / 2 : ℝ) : ℂ) • (1 : A) + sys.S0 .z) * (S + Complex.I • D)
        = (((1 / 2 : ℝ) : ℂ) • S + ((1 / 2 : ℝ) : ℂ) • S) +
            (sys.S0 .z * (Complex.I • D) + sys.S0 .z * (Complex.I • D)) := by
          simp only [sub_mul, add_mul, smul_mul_assoc, one_mul, mul_sub, mul_add]
          abel
      _ = S + (2 : ℂ) • (sys.S0 .z * (Complex.I • D)) := by rw [hhalf, htwo]
  rw [halg]
  have hZD : (2 : ℂ) • (sys.S0 .z * (Complex.I • D)) =
      -((2 : ℂ) • (sys.S0 .z * ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • sys.S j .z)) := by
    rw [show D = Complex.I • ∑ j : Fin L, ((p.fPlus j * p.fMinus j : ℝ) : ℂ) • sys.S j .z from
      bathX_comm_bathY sys p, smul_smul, Complex.I_mul_I, neg_one_smul, mul_neg, smul_neg]
  rw [hZD, show S = _ from bathX_sq_add_bathY_sq sys p, operatorQ_def]
  abel

/-- **Supersymmetric Square of the Hamiltonian** (Section 2, Eq. (4), line 141):
$$H^2 = (\gamma^2 + \lambda^2 + \mu^2)I + Q.$$ -/
theorem hamiltonian_sq_eq_operatorQ (sys : CentralSpinSystem L A) (p : ModelParams L) :
    hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams =
      ((p.γ ^ 2 + p.«λ» ^ 2 + p.μ ^ 2 : ℝ) : ℂ) • (1 : A) + operatorQ sys p := by
  rw [hamiltonian_sq_eq_mu_sq_add_anticommutator, supercharge_anticommutator_eq_operatorQ]
  push_cast
  simp only [add_smul]
  abel

/-! ## Section 2.6: $\mathfrak{sl}(1|1)$ Superalgebra Realization & Boson/Fermion Partner Pairing -/

/-- The supersymmetric operator $H^2 - \mu^2 I = \{\mathcal{A}^+, \mathcal{A}^-\}$ commutes with
$\mathcal{A}^+$ (Section 2, line 149). -/
theorem comm_hamiltonian_sq_sub_mu_sq_superchargePlus
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    (hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
        ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)) * superchargePlus sys p -
      superchargePlus sys p *
        (hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)) = 0 := by
  have hsub : hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
      ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A) =
    superchargePlus sys p * superchargeMinus sys p +
      superchargeMinus sys p * superchargePlus sys p := by
    rw [hamiltonian_sq_eq_mu_sq_add_anticommutator, add_sub_cancel_left]
  rw [hsub, add_mul, mul_add, mul_assoc (superchargeMinus sys p), superchargePlus_sq, mul_zero,
    add_zero, ← mul_assoc (superchargePlus sys p), superchargePlus_sq, zero_mul, zero_add,
    mul_assoc, sub_self]

/-- The supersymmetric operator $H^2 - \mu^2 I = \{\mathcal{A}^+, \mathcal{A}^-\}$ commutes with
$\mathcal{A}^-$ (Section 2, line 149). -/
theorem comm_hamiltonian_sq_sub_mu_sq_superchargeMinus
    (sys : CentralSpinSystem L A) (p : ModelParams L) :
    (hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
        ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)) * superchargeMinus sys p -
      superchargeMinus sys p *
        (hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)) = 0 := by
  have hsub : hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
      ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A) =
    superchargePlus sys p * superchargeMinus sys p +
      superchargeMinus sys p * superchargePlus sys p := by
    rw [hamiltonian_sq_eq_mu_sq_add_anticommutator, add_sub_cancel_left]
  rw [hsub, add_mul, mul_add, mul_assoc (superchargePlus sys p), superchargeMinus_sq, mul_zero,
    zero_add, ← mul_assoc (superchargeMinus sys p) (superchargeMinus sys p), superchargeMinus_sq,
    zero_mul, add_zero, mul_assoc, sub_self]

/-- **Boson/fermion supersymmetric partner theorem** (Section 2, line 149): if $\psi \in V$ is a
joint eigenstate of $H^2 - \mu^2 I$ with eigenvalue $\Lambda \in \mathbb{C}$ and of $S_0^z$ with
chirality eigenvalue $c \in \mathbb{C}$, then $\mathcal{A}^+ \psi$ and $\mathcal{A}^- \psi$ are
joint eigenstates of $H^2 - \mu^2 I$ with the same eigenvalue $\Lambda$ and of $S_0^z$ with flipped
chirality eigenvalue $-c$; moreover, if $\Lambda \ne 0$ and $\psi \ne 0$, at least one of the
superpartner vectors $\mathcal{A}^+ \psi, \mathcal{A}^- \psi$ is nonzero. -/
theorem superpartner_eigenstate_pairing {V : Type*} [AddCommGroup V] [Module ℂ V] [Module A V]
    [IsScalarTower ℂ A V] (sys : CentralSpinSystem L A) (p : ModelParams L)
    (ψ : V) (Λ c : ℂ)
    (hH : (hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
        ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)) • ψ = Λ • ψ)
    (hZ : sys.S0 .z • ψ = c • ψ) :
    ((hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)) • (superchargePlus sys p • ψ) =
        Λ • (superchargePlus sys p • ψ) ∧
      sys.S0 .z • (superchargePlus sys p • ψ) = (-c) • (superchargePlus sys p • ψ)) ∧
    ((hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)) • (superchargeMinus sys p • ψ) =
        Λ • (superchargeMinus sys p • ψ) ∧
      sys.S0 .z • (superchargeMinus sys p • ψ) = (-c) • (superchargeMinus sys p • ψ)) ∧
    (Λ ≠ 0 → ψ ≠ 0 → superchargePlus sys p • ψ ≠ 0 ∨ superchargeMinus sys p • ψ ≠ 0) := by
  set H0 := hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
    ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A)
  have hcommP : H0 * superchargePlus sys p = superchargePlus sys p * H0 :=
    sub_eq_zero.mp (comm_hamiltonian_sq_sub_mu_sq_superchargePlus sys p)
  have hcommM : H0 * superchargeMinus sys p = superchargeMinus sys p * H0 :=
    sub_eq_zero.mp (comm_hamiltonian_sq_sub_mu_sq_superchargeMinus sys p)
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_⟩
  · calc H0 • (superchargePlus sys p • ψ)
        = (H0 * superchargePlus sys p) • ψ := (mul_smul _ _ _).symm
      _ = superchargePlus sys p • (H0 • ψ) := by rw [hcommP, mul_smul]
      _ = Λ • (superchargePlus sys p • ψ) := by rw [hH, smul_comm_of_tower]
  · calc sys.S0 .z • (superchargePlus sys p • ψ)
        = (sys.S0 .z * superchargePlus sys p) • ψ := (mul_smul _ _ _).symm
      _ = -(superchargePlus sys p • (sys.S0 .z • ψ)) := by
        rw [S0_z_mul_superchargePlus, neg_smul, mul_smul]
      _ = (-c) • (superchargePlus sys p • ψ) := by rw [hZ, smul_comm_of_tower, neg_smul]
  · calc H0 • (superchargeMinus sys p • ψ)
        = (H0 * superchargeMinus sys p) • ψ := (mul_smul _ _ _).symm
      _ = superchargeMinus sys p • (H0 • ψ) := by rw [hcommM, mul_smul]
      _ = Λ • (superchargeMinus sys p • ψ) := by rw [hH, smul_comm_of_tower]
  · calc sys.S0 .z • (superchargeMinus sys p • ψ)
        = (sys.S0 .z * superchargeMinus sys p) • ψ := (mul_smul _ _ _).symm
      _ = -(superchargeMinus sys p • (sys.S0 .z • ψ)) := by
        rw [S0_z_mul_superchargeMinus, neg_smul, mul_smul]
      _ = (-c) • (superchargeMinus sys p • ψ) := by rw [hZ, smul_comm_of_tower, neg_smul]
  · intro hΛ hψ
    by_contra hboth
    rw [not_or, not_not, not_not] at hboth
    have hH0 : H0 = superchargePlus sys p * superchargeMinus sys p +
        superchargeMinus sys p * superchargePlus sys p := by
      change hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : A) = _
      rw [hamiltonian_sq_eq_mu_sq_add_anticommutator, add_sub_cancel_left]
    have hzero : Λ • ψ = 0 := by
      calc Λ • ψ = H0 • ψ := hH.symm
        _ = superchargePlus sys p • (superchargeMinus sys p • ψ) +
              superchargeMinus sys p • (superchargePlus sys p • ψ) := by
          rw [hH0, add_smul, mul_smul, mul_smul]
        _ = 0 := by rw [hboth.1, hboth.2, smul_zero, smul_zero, add_zero]
    have hψ0 : ψ = 0 := by
      calc ψ = (Λ⁻¹ * Λ) • ψ := by rw [inv_mul_cancel₀ hΛ, one_smul]
        _ = Λ⁻¹ • (Λ • ψ) := mul_smul _ _ _
        _ = 0 := by rw [hzero, smul_zero]
    exact hψ hψ0

/-! ## Section 2.7: Arbitrary-Bath-Spin Hilbert-Space Adjointness and Non-Negativity -/

private lemma linearMap_mul_apply {V : Type*} [AddCommGroup V] [Module ℂ V]
    (f g : V →ₗ[ℂ] V) (ψ : V) : (f * g) ψ = f (g ψ) := rfl

private lemma linearMap_one_apply {V : Type*} [AddCommGroup V] [Module ℂ V] (ψ : V) :
    (1 : V →ₗ[ℂ] V) ψ = ψ := rfl

private lemma inner_centralMinus_eq_centralPlus_of_selfAdj
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (sys : CentralSpinSystem L (V →ₗ[ℂ] V))
    (hS0 : ∀ (a : SpinAxis) (φ ψ : V), inner ℂ (sys.S0 a φ) ψ = inner ℂ φ (sys.S0 a ψ))
    (φ ψ : V) :
    inner ℂ (centralMinus sys φ) ψ = inner ℂ φ (centralPlus sys ψ) := by
  rw [centralMinus_def, centralPlus_def]
  simp only [LinearMap.sub_apply, LinearMap.add_apply, LinearMap.smul_apply,
    inner_sub_left, inner_add_right, inner_smul_left, inner_smul_right,
    Complex.conj_I, hS0]
  ring

private lemma inner_bathFactorPlus_eq_bathFactorMinus_of_selfAdj
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (sys : CentralSpinSystem L (V →ₗ[ℂ] V)) (p : ModelParams L)
    (hS : ∀ (j : Fin L) (a : SpinAxis) (φ ψ : V),
      inner ℂ (sys.S j a φ) ψ = inner ℂ φ (sys.S j a ψ))
    (φ ψ : V) :
    inner ℂ (bathFactorPlus sys p φ) ψ = inner ℂ φ (bathFactorMinus sys p ψ) := by
  rw [bathFactorPlus_def, bathFactorMinus_def]
  simp only [LinearMap.add_apply, LinearMap.smul_apply, LinearMap.sum_apply,
    LinearMap.sub_apply, linearMap_one_apply, inner_add_left, inner_add_right, inner_sum,
    sum_inner, inner_sub_right, inner_smul_left, inner_smul_right, map_add, map_mul,
    Complex.conj_I, Complex.conj_ofReal, hS]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun j _ => ?_
    ring

/-- On any complex inner-product space $V$ carrying a `CentralSpinSystem L (V →ₗ[ℂ] V)` with
self-adjoint spin operators $S_0^\alpha$ and $S_j^\alpha$ (for arbitrary bath spins), the
supercharges $\mathcal{A}^+$ and $\mathcal{A}^-$ are formal adjoints:
$$\langle \mathcal{A}^+ \varphi, \psi \rangle = \langle \varphi, \mathcal{A}^- \psi \rangle$$
(Section 2, Eq. (3) and lines 114, 149). -/
theorem inner_superchargePlus_eq_superchargeMinus_of_selfAdj
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (sys : CentralSpinSystem L (V →ₗ[ℂ] V)) (p : ModelParams L)
    (hS0 : ∀ (a : SpinAxis) (φ ψ : V), inner ℂ (sys.S0 a φ) ψ = inner ℂ φ (sys.S0 a ψ))
    (hS : ∀ (j : Fin L) (a : SpinAxis) (φ ψ : V),
      inner ℂ (sys.S j a φ) ψ = inner ℂ φ (sys.S j a ψ))
    (φ ψ : V) :
    inner ℂ (superchargePlus sys p φ) ψ = inner ℂ φ (superchargeMinus sys p ψ) := by
  rw [superchargePlus_def, superchargeMinus_def, linearMap_mul_apply, linearMap_mul_apply]
  calc inner ℂ (centralMinus sys (bathFactorPlus sys p φ)) ψ
      = inner ℂ (bathFactorPlus sys p φ) (centralPlus sys ψ) :=
        inner_centralMinus_eq_centralPlus_of_selfAdj sys hS0 _ _
    _ = inner ℂ φ (bathFactorMinus sys p (centralPlus sys ψ)) :=
        inner_bathFactorPlus_eq_bathFactorMinus_of_selfAdj sys p hS _ _
    _ = inner ℂ φ (centralPlus sys (bathFactorMinus sys p ψ)) := by
        rw [← linearMap_mul_apply, ← centralPlus_mul_bathFactorMinus, linearMap_mul_apply]

/-- **Arbitrary-bath-spin Hilbert-space non-negativity of $H^2 - \mu^2 I$** (Section 2,
lines 114 and 149): on any complex inner-product space $V$ with self-adjoint central and bath
spin operators, for every state $\psi \in V$,
$$\langle \psi, (H^2 - \mu^2 I)\psi \rangle
= \|\mathcal{A}^- \psi\|^2 + \|\mathcal{A}^+ \psi\|^2 \in \mathbb{R}_{\ge 0}.$$ -/
theorem hamiltonian_sq_sub_mu_sq_inner_nonneg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (sys : CentralSpinSystem L (V →ₗ[ℂ] V)) (p : ModelParams L)
    (hS0 : ∀ (a : SpinAxis) (φ ψ : V), inner ℂ (sys.S0 a φ) ψ = inner ℂ φ (sys.S0 a ψ))
    (hS : ∀ (j : Fin L) (a : SpinAxis) (φ ψ : V),
      inner ℂ (sys.S j a φ) ψ = inner ℂ φ (sys.S j a ψ))
    (ψ : V) :
    inner ℂ ψ
        (((hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams) -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V)) ψ) =
      ((‖superchargeMinus sys p ψ‖ ^ 2 + ‖superchargePlus sys p ψ‖ ^ 2 : ℝ) : ℂ) ∧
    0 ≤ (inner ℂ ψ
        (((hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams) -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V)) ψ)).re := by
  have hsub :
      hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams -
        ((p.μ ^ 2 : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V) =
      superchargePlus sys p * superchargeMinus sys p +
        superchargeMinus sys p * superchargePlus sys p := by
    rw [hamiltonian_sq_eq_mu_sq_add_anticommutator, add_sub_cancel_left]
  have hinter :
      inner ℂ ψ
          (((hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams) -
            ((p.μ ^ 2 : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V)) ψ) =
        ((‖superchargeMinus sys p ψ‖ ^ 2 + ‖superchargePlus sys p ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [hsub]
    simp only [LinearMap.add_apply, linearMap_mul_apply, inner_add_right]
    have h1 : inner ℂ ψ (superchargePlus sys p (superchargeMinus sys p ψ)) =
        inner ℂ (superchargeMinus sys p ψ) (superchargeMinus sys p ψ) := by
      rw [← inner_conj_symm, inner_superchargePlus_eq_superchargeMinus_of_selfAdj sys p hS0 hS,
        inner_conj_symm]
    have h2 : inner ℂ ψ (superchargeMinus sys p (superchargePlus sys p ψ)) =
        inner ℂ (superchargePlus sys p ψ) (superchargePlus sys p ψ) :=
      (inner_superchargePlus_eq_superchargeMinus_of_selfAdj sys p hS0 hS ψ _).symm
    rw [h1, h2, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K]
    push_cast
    rfl
  refine ⟨hinter, ?_⟩
  rw [hinter, Complex.ofReal_re]
  positivity

/-- **Arbitrary-bath-spin eigenvalue non-negativity for $H^2 - \mu^2 I$** (Section 2,
lines 114 and 149): on any complex inner-product space $V$ with self-adjoint central and bath
spin operators, every eigenvalue $\Lambda \in \mathbb{C}$ of $H^2 - \mu^2 I$ satisfies
$\Lambda.\mathrm{im} = 0$ and $0 \le \Lambda.\mathrm{re}$. -/
theorem hamiltonian_sq_sub_mu_sq_eigenvalue_nonneg
    {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℂ V]
    (sys : CentralSpinSystem L (V →ₗ[ℂ] V)) (p : ModelParams L)
    (hS0 : ∀ (a : SpinAxis) (φ ψ : V), inner ℂ (sys.S0 a φ) ψ = inner ℂ φ (sys.S0 a ψ))
    (hS : ∀ (j : Fin L) (a : SpinAxis) (φ ψ : V),
      inner ℂ (sys.S j a φ) ψ = inner ℂ φ (sys.S j a ψ))
    (ψ : V) (hψ : ψ ≠ 0) (Λ : ℂ)
    (hH :
      ((hamiltonian sys p.toCouplingParams * hamiltonian sys p.toCouplingParams) -
        ((p.μ ^ 2 : ℝ) : ℂ) • (1 : V →ₗ[ℂ] V)) ψ =
      Λ • ψ) :
    Λ.im = 0 ∧ 0 ≤ Λ.re := by
  have hpos := (hamiltonian_sq_sub_mu_sq_inner_nonneg sys p hS0 hS ψ).1
  rw [hH, inner_smul_right, inner_self_eq_norm_sq_to_K] at hpos
  have hpos' : Λ * ((‖ψ‖ ^ 2 : ℝ) : ℂ) =
      ((‖superchargeMinus sys p ψ‖ ^ 2 + ‖superchargePlus sys p ψ‖ ^ 2 : ℝ) : ℂ) := by
    simpa [RCLike.ofReal_real_eq_id] using hpos
  have hnorm_pos : 0 < ‖ψ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hψ)
  have him := congr_arg Complex.im hpos'
  have hre := congr_arg Complex.re hpos'
  simp only [Complex.mul_im, Complex.mul_re, Complex.ofReal_im, Complex.ofReal_re,
    mul_zero, zero_add, sub_zero] at him hre
  refine ⟨?_, ?_⟩
  · exact (mul_eq_zero.mp him).resolve_right (ne_of_gt hnorm_pos)
  · have hnonneg : 0 ≤ Λ.re * ‖ψ‖ ^ 2 := by
      rw [hre]
      positivity
    exact nonneg_of_mul_nonneg_left hnonneg hnorm_pos

private def qubitBitFlipEquiv {n : ℕ} (i : Fin n) : (Fin n → Bool) ≃ (Fin n → Bool) where
  toFun := bitFlip i
  invFun := bitFlip i
  left_inv := bitFlip_bitFlip i
  right_inv := bitFlip_bitFlip i

private lemma qubitBitSpin_not (b : Bool) : (bitSpin (!b) : ℂ) = -(bitSpin b : ℂ) := by
  cases b <;> simp [bitSpin]

private lemma qubitSpinOp_inner_self (n : ℕ) (i : Fin n) (a : SpinAxis)
    (φ ψ : QubitSpace n) :
    inner ℂ (qubitSpinOp n i a φ) ψ = inner ℂ φ (qubitSpinOp n i a ψ) := by
  cases a with
  | x =>
    simp only [PiLp.inner_apply, qubitSpinOp_x, LinearMap.smul_apply, pauliXOp_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    refine Fintype.sum_equiv (qubitBitFlipEquiv i) _ _ fun x => ?_
    simp only [qubitBitFlipEquiv, Equiv.coe_fn_mk, bitFlip_bitFlip]
    ring
  | y =>
    simp only [PiLp.inner_apply, qubitSpinOp_y, LinearMap.smul_apply, pauliYOp_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, map_neg, Complex.conj_ofReal,
      Complex.conj_I]
    refine Fintype.sum_equiv (qubitBitFlipEquiv i) _ _ fun x => ?_
    simp only [qubitBitFlipEquiv, Equiv.coe_fn_mk, bitFlip_bitFlip, bitFlip_same,
      qubitBitSpin_not]
    ring
  | z =>
    simp only [PiLp.inner_apply, qubitSpinOp_z, LinearMap.smul_apply, pauliZOp_apply,
      PiLp.smul_apply, smul_eq_mul, RCLike.inner_apply, map_mul, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun x _ => ?_
    ring

/-- **Non-negativity of $H^2 - \mu^2 I$ on `QubitSpace (L + 1)`** (Section 2, line 149):
for every state $\psi \in \mathrm{QubitSpace}(L + 1)$,
$$\langle \psi, (H^2 - \mu^2 I)\psi \rangle
= \|\mathcal{A}^- \psi\|^2 + \|\mathcal{A}^+ \psi\|^2 \in \mathbb{R}_{\ge 0}.$$ -/
theorem qubit_hamiltonian_sq_sub_mu_sq_inner_nonneg (L : ℕ) (p : ModelParams L)
    (ψ : QubitSpace (L + 1)) :
    inner ℂ ψ
        (((hamiltonian (qubitCentralSpinSystem L) p.toCouplingParams *
            hamiltonian (qubitCentralSpinSystem L) p.toCouplingParams) -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : QubitSpace (L + 1) →ₗ[ℂ] QubitSpace (L + 1))) ψ) =
      ((‖superchargeMinus (qubitCentralSpinSystem L) p ψ‖ ^ 2 +
        ‖superchargePlus (qubitCentralSpinSystem L) p ψ‖ ^ 2 : ℝ) : ℂ) ∧
    0 ≤ (inner ℂ ψ
        (((hamiltonian (qubitCentralSpinSystem L) p.toCouplingParams *
            hamiltonian (qubitCentralSpinSystem L) p.toCouplingParams) -
          ((p.μ ^ 2 : ℝ) : ℂ) • (1 : QubitSpace (L + 1) →ₗ[ℂ] QubitSpace (L + 1))) ψ)).re :=
  hamiltonian_sq_sub_mu_sq_inner_nonneg (qubitCentralSpinSystem L) p
    (fun a φ₁ ψ₁ => by
      rw [qubitCentralSpinSystem_S0]
      exact qubitSpinOp_inner_self (L + 1) 0 a φ₁ ψ₁)
    (fun j a φ₁ ψ₁ => by
      rw [qubitCentralSpinSystem_S]
      exact qubitSpinOp_inner_self (L + 1) j.succ a φ₁ ψ₁)
    ψ

/-- Every eigenvalue $\Lambda \in \mathbb{C}$ of $H^2 - \mu^2 I$ on `QubitSpace (L + 1)` is real
and non-negative ($\Lambda.\mathrm{im} = 0$ and $0 \le \Lambda.\mathrm{re}$)
(Section 2, line 149). -/
theorem qubit_hamiltonian_sq_sub_mu_sq_eigenvalue_nonneg (L : ℕ) (p : ModelParams L)
    (ψ : QubitSpace (L + 1)) (hψ : ψ ≠ 0) (Λ : ℂ)
    (hH :
      ((hamiltonian (qubitCentralSpinSystem L) p.toCouplingParams *
          hamiltonian (qubitCentralSpinSystem L) p.toCouplingParams) -
        ((p.μ ^ 2 : ℝ) : ℂ) • (1 : QubitSpace (L + 1) →ₗ[ℂ] QubitSpace (L + 1))) ψ =
      Λ • ψ) :
    Λ.im = 0 ∧ 0 ≤ Λ.re :=
  hamiltonian_sq_sub_mu_sq_eigenvalue_nonneg (qubitCentralSpinSystem L) p
    (fun a φ₁ ψ₁ => by
      rw [qubitCentralSpinSystem_S0]
      exact qubitSpinOp_inner_self (L + 1) 0 a φ₁ ψ₁)
    (fun j a φ₁ ψ₁ => by
      rw [qubitCentralSpinSystem_S]
      exact qubitSpinOp_inner_self (L + 1) j.succ a φ₁ ψ₁)
    ψ hψ Λ hH

end Papers.arxiv_2303_17837
