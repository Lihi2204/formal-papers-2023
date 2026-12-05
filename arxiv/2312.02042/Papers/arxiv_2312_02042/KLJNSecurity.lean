module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ertugrul Basar, "Kirchhoff Meets Johnson:
   In Pursuit of Unconditionally Secure Communication", arXiv:2312.02042 (v1),
   https://arxiv.org/abs/2312.02042, DOI: https://doi.org/10.1002/eng2.12958. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02042.KLJNCircuit
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Independence.Basic

/-!
# KLJN Security Variants, Passive Vulnerabilities, and Active Attack Defenses

Formalization under standard Lean axioms of the security variants, passive eavesdropping
vulnerabilities, and active attack defenses of the Kirchhoff-Law-Johnson-Noise (KLJN) key
exchange scheme:

1. **Generalized four-resistor KLJN and passive current-variance attacks**: arbitrary positive
   resistor pairs $(R_{A,0}, R_{A,1})$ and $(R_{B,0}, R_{B,1})$ can match wire voltage noise
   variances on mixed-bit rounds (`01` and `10`) iff
   $1/R_{A,0} + 1/R_{B,1} = 1/R_{A,1} + 1/R_{B,0}$,
   but whenever $R_{A,0} \ne R_{A,1}$, the loop current variances on `01` and `10` coincide iff
   the resistor pairs are symmetric ($R_{A,0} = R_{B,0}$ and $R_{A,1} = R_{B,1}$).
2. **Non-zero wire resistance asymmetry**: a connecting wire with resistance $R_w \ge 0$ and
   independent Johnson thermal noise source $V_w \sim \mathcal{N}(0, 4 k T R_w \Delta f)$ induces
   distinct Gaussian terminal voltage laws at Alice's and Bob's ends of the wire on mixed-bit
   rounds whenever $R_w > 0$, with opposite variance ordering between `01` and `10`.
3. **Active current-injection attack detection via Kirchhoff's current law (KCL)**: comparing the
   loop currents $I_A$ and $I_B$ measured at Alice's and Bob's terminals detects any net injected
   current $I_A - I_B$ and recovers the exact Gaussian law of an injected attack current.

## Main declarations

* `KLJNGeneralizedCircuit`, `genWireVoltageVar_mixed_eq_iff`,
  `genWireCurrentVar_mixed_eq_iff_symmetric`, `asymmetricGeneralizedWitness`: generalized
  four-resistor KLJN parameters, exact mixed-round voltage-variance matching characterization,
  current-variance symmetry theorem, and concrete asymmetric resistor witness.
* `KLJNResistiveWireCircuit`, `aliceEndVoltageVar`, `bobEndVoltageVar`, `resistiveLoopCurrent`,
  `aliceEndWireVoltage`, `bobEndWireVoltage`, `hasLaw_aliceEndWireVoltage`,
  `hasLaw_bobEndWireVoltage`, `wireEndVoltageVar_sub_eq`, `wireEndVoltageVar_eq_iff`,
  `wireEndVoltageVar_mixed_sign_reversal`: resistive-wire KLJN circuit model, Kirchhoff loop
  derivation of terminal Gaussian voltage laws, exact terminal variance difference, equality
  characterization, and mixed-round sign-reversal theorem.
* `kclInjectedCurrent`, `kcl_active_attack_detection`, `hasLaw_kclInjectedCurrent`,
  `roomTempResistiveWireCircuit`: KCL active attack detector, current-injection Gaussian law
  preservation, and room-temperature resistive-wire witness with $R_w = 50\ \Omega$.

## Source correspondence

* `arXiv:2312.02042v1`, Section III.A and Section VI: generalized four-resistor KLJN passive
  current-variance vulnerability, non-zero wire resistance terminal voltage asymmetry, and KCL
  current-comparison defense against active current-injection attacks.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory
open scoped NNReal

namespace Papers.arxiv_2312_02042

section GeneralizedKLJN

/-- Physical parameters of a generalized four-resistor KLJN circuit in thermal equilibrium with
Boltzmann constant $k > 0$, absolute temperature $T > 0$, bandwidth $\Delta f > 0$, Alice's
bit-indexed resistors $R_{A,0}, R_{A,1} > 0$, and Bob's bit-indexed resistors
$R_{B,0}, R_{B,1} > 0$. -/
@[ext]
structure KLJNGeneralizedCircuit where
  /-- Boltzmann constant $k$ (in $\mathrm{J}/\mathrm{K}$). -/
  boltzmannK : ℝ
  /-- Absolute temperature $T$ (in $\mathrm{K}$). -/
  temperature : ℝ
  /-- Noise bandwidth $\Delta f$ (in $\mathrm{Hz}$). -/
  bandwidth : ℝ
  /-- Alice's resistor $R_{A,0}$ representing bit $0$ (in $\Omega$). -/
  resA0 : ℝ
  /-- Alice's resistor $R_{A,1}$ representing bit $1$ (in $\Omega$). -/
  resA1 : ℝ
  /-- Bob's resistor $R_{B,0}$ representing bit $0$ (in $\Omega$). -/
  resB0 : ℝ
  /-- Bob's resistor $R_{B,1}$ representing bit $1$ (in $\Omega$). -/
  resB1 : ℝ
  /-- Positivity of Boltzmann's constant $k > 0$. -/
  boltzmannK_pos : 0 < boltzmannK
  /-- Positivity of absolute temperature $T > 0$. -/
  temperature_pos : 0 < temperature
  /-- Positivity of the noise bandwidth $\Delta f > 0$. -/
  bandwidth_pos : 0 < bandwidth
  /-- Positivity of Alice's bit-0 resistor $R_{A,0} > 0$. -/
  resA0_pos : 0 < resA0
  /-- Positivity of Alice's bit-1 resistor $R_{A,1} > 0$. -/
  resA1_pos : 0 < resA1
  /-- Positivity of Bob's bit-0 resistor $R_{B,0} > 0$. -/
  resB0_pos : 0 < resB0
  /-- Positivity of Bob's bit-1 resistor $R_{B,1} > 0$. -/
  resB1_pos : 0 < resB1

namespace KLJNGeneralizedCircuit

/-- Resistor selected by Alice for bit `b` (`false` maps to $R_{A,0}$, `true` maps to
$R_{A,1}$). -/
def resA (g : KLJNGeneralizedCircuit) (b : Bool) : ℝ :=
  cond b g.resA1 g.resA0

/-- Definitional unfolding of `KLJNGeneralizedCircuit.resA`. -/
lemma resA_def (g : KLJNGeneralizedCircuit) (b : Bool) :
    g.resA b = cond b g.resA1 g.resA0 := rfl

/-- Bit `false` selects Alice's resistor $R_{A,0}$. -/
@[simp, grind =]
lemma resA_false (g : KLJNGeneralizedCircuit) : g.resA false = g.resA0 := rfl

/-- Bit `true` selects Alice's resistor $R_{A,1}$. -/
@[simp, grind =]
lemma resA_true (g : KLJNGeneralizedCircuit) : g.resA true = g.resA1 := rfl

/-- Positivity of Alice's selected resistor for any bit `b`. -/
lemma resA_pos (g : KLJNGeneralizedCircuit) (b : Bool) : 0 < g.resA b := by
  cases b <;> simp [g.resA0_pos, g.resA1_pos]

/-- Resistor selected by Bob for bit `b` (`false` maps to $R_{B,0}$, `true` maps to
$R_{B,1}$). -/
def resB (g : KLJNGeneralizedCircuit) (b : Bool) : ℝ :=
  cond b g.resB1 g.resB0

/-- Definitional unfolding of `KLJNGeneralizedCircuit.resB`. -/
lemma resB_def (g : KLJNGeneralizedCircuit) (b : Bool) :
    g.resB b = cond b g.resB1 g.resB0 := rfl

/-- Bit `false` selects Bob's resistor $R_{B,0}$. -/
@[simp, grind =]
lemma resB_false (g : KLJNGeneralizedCircuit) : g.resB false = g.resB0 := rfl

/-- Bit `true` selects Bob's resistor $R_{B,1}$. -/
@[simp, grind =]
lemma resB_true (g : KLJNGeneralizedCircuit) : g.resB true = g.resB1 := rfl

/-- Positivity of Bob's selected resistor for any bit `b`. -/
lemma resB_pos (g : KLJNGeneralizedCircuit) (b : Bool) : 0 < g.resB b := by
  cases b <;> simp [g.resB0_pos, g.resB1_pos]

/-- Thermal noise voltage variance $4 k T R_A(b_A) \Delta f$ of Alice's branch for bit `bA`. -/
def sourceNoiseVarA (g : KLJNGeneralizedCircuit) (bA : Bool) : ℝ :=
  johnsonNoisePSD g.boltzmannK g.temperature (g.resA bA) * g.bandwidth

/-- Definitional unfolding of `KLJNGeneralizedCircuit.sourceNoiseVarA`. -/
lemma sourceNoiseVarA_def (g : KLJNGeneralizedCircuit) (bA : Bool) :
    g.sourceNoiseVarA bA = 4 * g.boltzmannK * g.temperature * g.resA bA * g.bandwidth := rfl

/-- Positivity of Alice's branch thermal noise variance. -/
lemma sourceNoiseVarA_pos (g : KLJNGeneralizedCircuit) (bA : Bool) : 0 < g.sourceNoiseVarA bA := by
  rw [sourceNoiseVarA_def]
  have hk := g.boltzmannK_pos
  have hT := g.temperature_pos
  have hr := g.resA_pos bA
  have hf := g.bandwidth_pos
  positivity

/-- Nonnegativity of Alice's branch thermal noise variance. -/
lemma sourceNoiseVarA_nonneg (g : KLJNGeneralizedCircuit) (bA : Bool) :
    0 ≤ g.sourceNoiseVarA bA :=
  (g.sourceNoiseVarA_pos bA).le

/-- Nonnegative-real thermal noise variance of Alice's branch for bit `bA`. -/
def sourceNoiseVarANN (g : KLJNGeneralizedCircuit) (bA : Bool) : ℝ≥0 :=
  NNReal.mk (g.sourceNoiseVarA bA) (g.sourceNoiseVarA_nonneg bA)

/-- Coercion of `sourceNoiseVarANN` to `ℝ`. -/
@[simp, grind =]
lemma coe_sourceNoiseVarANN (g : KLJNGeneralizedCircuit) (bA : Bool) :
    (g.sourceNoiseVarANN bA : ℝ) = g.sourceNoiseVarA bA := rfl

/-- Thermal noise voltage variance $4 k T R_B(b_B) \Delta f$ of Bob's branch for bit `bB`. -/
def sourceNoiseVarB (g : KLJNGeneralizedCircuit) (bB : Bool) : ℝ :=
  johnsonNoisePSD g.boltzmannK g.temperature (g.resB bB) * g.bandwidth

/-- Definitional unfolding of `KLJNGeneralizedCircuit.sourceNoiseVarB`. -/
lemma sourceNoiseVarB_def (g : KLJNGeneralizedCircuit) (bB : Bool) :
    g.sourceNoiseVarB bB = 4 * g.boltzmannK * g.temperature * g.resB bB * g.bandwidth := rfl

/-- Positivity of Bob's branch thermal noise variance. -/
lemma sourceNoiseVarB_pos (g : KLJNGeneralizedCircuit) (bB : Bool) : 0 < g.sourceNoiseVarB bB := by
  rw [sourceNoiseVarB_def]
  have hk := g.boltzmannK_pos
  have hT := g.temperature_pos
  have hr := g.resB_pos bB
  have hf := g.bandwidth_pos
  positivity

/-- Nonnegativity of Bob's branch thermal noise variance. -/
lemma sourceNoiseVarB_nonneg (g : KLJNGeneralizedCircuit) (bB : Bool) :
    0 ≤ g.sourceNoiseVarB bB :=
  (g.sourceNoiseVarB_pos bB).le

/-- Nonnegative-real thermal noise variance of Bob's branch for bit `bB`. -/
def sourceNoiseVarBNN (g : KLJNGeneralizedCircuit) (bB : Bool) : ℝ≥0 :=
  NNReal.mk (g.sourceNoiseVarB bB) (g.sourceNoiseVarB_nonneg bB)

/-- Coercion of `sourceNoiseVarBNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_sourceNoiseVarBNN (g : KLJNGeneralizedCircuit) (bB : Bool) :
    (g.sourceNoiseVarBNN bB : ℝ) = g.sourceNoiseVarB bB := rfl

/-- Wire noise voltage variance
$\sigma_{b_A b_B}^2 = 4 k T \frac{R_A(b_A) R_B(b_B)}{R_A(b_A) + R_B(b_B)} \Delta f$
in a generalized four-resistor KLJN circuit. -/
noncomputable def wireVoltageVar (g : KLJNGeneralizedCircuit) (bA bB : Bool) : ℝ :=
  johnsonNoisePSD g.boltzmannK g.temperature (parallelResistance (g.resA bA) (g.resB bB)) *
    g.bandwidth

/-- Definitional unfolding of `KLJNGeneralizedCircuit.wireVoltageVar`. -/
lemma wireVoltageVar_def (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    g.wireVoltageVar bA bB =
      4 * g.boltzmannK * g.temperature *
        (g.resA bA * g.resB bB / (g.resA bA + g.resB bB)) * g.bandwidth := rfl

/-- Positivity of wire noise voltage variance in a generalized KLJN circuit. -/
lemma wireVoltageVar_pos (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    0 < g.wireVoltageVar bA bB := by
  rw [wireVoltageVar_def]
  have hk := g.boltzmannK_pos
  have hT := g.temperature_pos
  have hrA := g.resA_pos bA
  have hrB := g.resB_pos bB
  have hf := g.bandwidth_pos
  positivity

/-- Nonnegativity of wire noise voltage variance in a generalized KLJN circuit. -/
lemma wireVoltageVar_nonneg (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    0 ≤ g.wireVoltageVar bA bB :=
  (g.wireVoltageVar_pos bA bB).le

/-- Nonnegative-real wire noise voltage variance in a generalized KLJN circuit. -/
noncomputable def wireVoltageVarNN (g : KLJNGeneralizedCircuit) (bA bB : Bool) : ℝ≥0 :=
  NNReal.mk (g.wireVoltageVar bA bB) (g.wireVoltageVar_nonneg bA bB)

/-- Coercion of `KLJNGeneralizedCircuit.wireVoltageVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_wireVoltageVarNN (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    (g.wireVoltageVarNN bA bB : ℝ) = g.wireVoltageVar bA bB := rfl

/-- Wire noise loop current variance
$\sigma_{i, b_A b_B}^2 = \frac{4 k T \Delta f}{R_A(b_A) + R_B(b_B)}$
in a generalized four-resistor KLJN circuit. -/
noncomputable def wireCurrentVar (g : KLJNGeneralizedCircuit) (bA bB : Bool) : ℝ :=
  4 * g.boltzmannK * g.temperature * g.bandwidth / (g.resA bA + g.resB bB)

/-- Definitional unfolding of `KLJNGeneralizedCircuit.wireCurrentVar`. -/
lemma wireCurrentVar_def (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    g.wireCurrentVar bA bB =
      4 * g.boltzmannK * g.temperature * g.bandwidth / (g.resA bA + g.resB bB) := rfl

/-- Positivity of wire noise loop current variance in a generalized KLJN circuit. -/
lemma wireCurrentVar_pos (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    0 < g.wireCurrentVar bA bB := by
  rw [wireCurrentVar_def]
  have hk := g.boltzmannK_pos
  have hT := g.temperature_pos
  have hrA := g.resA_pos bA
  have hrB := g.resB_pos bB
  have hf := g.bandwidth_pos
  positivity

/-- Nonnegativity of wire noise loop current variance in a generalized KLJN circuit. -/
lemma wireCurrentVar_nonneg (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    0 ≤ g.wireCurrentVar bA bB :=
  (g.wireCurrentVar_pos bA bB).le

/-- Nonnegative-real wire noise loop current variance in a generalized KLJN circuit. -/
noncomputable def wireCurrentVarNN (g : KLJNGeneralizedCircuit) (bA bB : Bool) : ℝ≥0 :=
  NNReal.mk (g.wireCurrentVar bA bB) (g.wireCurrentVar_nonneg bA bB)

/-- Coercion of `KLJNGeneralizedCircuit.wireCurrentVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_wireCurrentVarNN (g : KLJNGeneralizedCircuit) (bA bB : Bool) :
    (g.wireCurrentVarNN bA bB : ℝ) = g.wireCurrentVar bA bB := rfl

end KLJNGeneralizedCircuit

private lemma hasLaw_two_gaussianReal_linearComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vA vB : Ω → ℝ} {varA varB : ℝ≥0} (cA cB : ℝ) (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 varA) P)
    (hvB : HasLaw vB (gaussianReal 0 varB) P) :
    HasLaw (fun ω ↦ cA * vA ω + cB * vB ω)
      (gaussianReal 0
        (NNReal.mk (cA ^ 2) (sq_nonneg cA) * varA +
          NNReal.mk (cB ^ 2) (sq_nonneg cB) * varB)) P := by
  have hvA_mul := gaussianReal_const_mul hvA cA
  have hvB_mul := gaussianReal_const_mul hvB cB
  have hind_mul : IndepFun (fun ω ↦ cA * vA ω) (fun ω ↦ cB * vB ω) P :=
    hind.comp (measurable_const_mul cA) (measurable_const_mul cB)
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_mul hvA_mul hvB_mul
  refine ⟨hvA_mul.aemeasurable.add hvB_mul.aemeasurable, ?_⟩
  change P.map ((fun ω ↦ cA * vA ω) + (fun ω ↦ cB * vB ω)) = _
  rw [hmap, mul_zero, mul_zero, add_zero]

/-- Exact Gaussian law of the wire voltage in a generalized four-resistor KLJN circuit:
$V_{\mathrm{wire}} \sim \mathcal{N}(0, \sigma_{b_A b_B}^2)$. -/
theorem hasLaw_genWireVoltage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (g : KLJNGeneralizedCircuit) (bA bB : Bool) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (g.sourceNoiseVarANN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (g.sourceNoiseVarBNN bB)) P) :
    HasLaw (kljnWireVoltage (g.resA bA) (g.resB bB) vA vB)
      (gaussianReal 0 (g.wireVoltageVarNN bA bB)) P := by
  set rA := g.resA bA
  set rB := g.resB bB
  have h := hasLaw_two_gaussianReal_linearComb (rB / (rA + rB)) (rA / (rA + rB)) hind hvA hvB
  have hfun : (fun ω ↦ rB / (rA + rB) * vA ω + rA / (rA + rB) * vB ω) =
      kljnWireVoltage rA rB vA vB := by
    ext ω
    rw [kljnWireVoltage_def]
    ring
  have hvar : NNReal.mk ((rB / (rA + rB)) ^ 2) (sq_nonneg _) * g.sourceNoiseVarANN bA +
      NNReal.mk ((rA / (rA + rB)) ^ 2) (sq_nonneg _) * g.sourceNoiseVarBNN bB =
      g.wireVoltageVarNN bA bB := by
    rw [← NNReal.coe_inj]
    change (rB / (rA + rB)) ^ 2 * g.sourceNoiseVarA bA +
        (rA / (rA + rB)) ^ 2 * g.sourceNoiseVarB bB =
      g.wireVoltageVar bA bB
    rw [KLJNGeneralizedCircuit.sourceNoiseVarA_def, KLJNGeneralizedCircuit.sourceNoiseVarB_def,
      KLJNGeneralizedCircuit.wireVoltageVar_def]
    have hsum : g.resA bA + g.resB bB ≠ 0 := (add_pos (g.resA_pos bA) (g.resB_pos bB)).ne'
    dsimp only [rA, rB]
    field_simp
    ring
  rwa [hfun, hvar] at h

/-- Exact Gaussian law of the loop current in a generalized four-resistor KLJN circuit:
$I_{\mathrm{wire}} \sim \mathcal{N}(0, \sigma_{i, b_A b_B}^2)$. -/
theorem hasLaw_genLoopCurrent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (g : KLJNGeneralizedCircuit) (bA bB : Bool) {vA vB : Ω → ℝ} (hind : IndepFun vA vB P)
    (hvA : HasLaw vA (gaussianReal 0 (g.sourceNoiseVarANN bA)) P)
    (hvB : HasLaw vB (gaussianReal 0 (g.sourceNoiseVarBNN bB)) P) :
    HasLaw (kljnLoopCurrent (g.resA bA) (g.resB bB) vA vB)
      (gaussianReal 0 (g.wireCurrentVarNN bA bB)) P := by
  set rA := g.resA bA
  set rB := g.resB bB
  have h := hasLaw_two_gaussianReal_linearComb (1 / (rA + rB)) (-1 / (rA + rB)) hind hvA hvB
  have hfun : (fun ω ↦ 1 / (rA + rB) * vA ω + -1 / (rA + rB) * vB ω) =
      kljnLoopCurrent rA rB vA vB := by
    ext ω
    rw [kljnLoopCurrent_def]
    ring
  have hvar : NNReal.mk ((1 / (rA + rB)) ^ 2) (sq_nonneg _) * g.sourceNoiseVarANN bA +
      NNReal.mk ((-1 / (rA + rB)) ^ 2) (sq_nonneg _) * g.sourceNoiseVarBNN bB =
      g.wireCurrentVarNN bA bB := by
    rw [← NNReal.coe_inj]
    change (1 / (rA + rB)) ^ 2 * g.sourceNoiseVarA bA +
        (-1 / (rA + rB)) ^ 2 * g.sourceNoiseVarB bB =
      g.wireCurrentVar bA bB
    rw [KLJNGeneralizedCircuit.sourceNoiseVarA_def, KLJNGeneralizedCircuit.sourceNoiseVarB_def,
      KLJNGeneralizedCircuit.wireCurrentVar_def]
    have hsum : g.resA bA + g.resB bB ≠ 0 := (add_pos (g.resA_pos bA) (g.resB_pos bB)).ne'
    dsimp only [rA, rB]
    field_simp
  rwa [hfun, hvar] at h

/-- Characterization of mixed-round wire voltage variance matching in a generalized four-resistor
KLJN circuit: $\sigma_{01}^2 = \sigma_{10}^2$ if and only if
$1 / R_{A,0} + 1 / R_{B,1} = 1 / R_{A,1} + 1 / R_{B,0}$. -/
theorem genWireVoltageVar_mixed_eq_iff (g : KLJNGeneralizedCircuit) :
    g.wireVoltageVar false true = g.wireVoltageVar true false ↔
      1 / g.resA0 + 1 / g.resB1 = 1 / g.resA1 + 1 / g.resB0 := by
  rw [KLJNGeneralizedCircuit.wireVoltageVar_def, KLJNGeneralizedCircuit.wireVoltageVar_def]
  simp only [KLJNGeneralizedCircuit.resA_false, KLJNGeneralizedCircuit.resB_true,
    KLJNGeneralizedCircuit.resA_true, KLJNGeneralizedCircuit.resB_false]
  have hk : g.boltzmannK ≠ 0 := g.boltzmannK_pos.ne'
  have hT : g.temperature ≠ 0 := g.temperature_pos.ne'
  have hf : g.bandwidth ≠ 0 := g.bandwidth_pos.ne'
  have ha0 : g.resA0 ≠ 0 := g.resA0_pos.ne'
  have ha1 : g.resA1 ≠ 0 := g.resA1_pos.ne'
  have hb0 : g.resB0 ≠ 0 := g.resB0_pos.ne'
  have hb1 : g.resB1 ≠ 0 := g.resB1_pos.ne'
  have h01 : g.resA0 + g.resB1 ≠ 0 := (add_pos g.resA0_pos g.resB1_pos).ne'
  have h10 : g.resA1 + g.resB0 ≠ 0 := (add_pos g.resA1_pos g.resB0_pos).ne'
  constructor
  · intro h
    have hpar : g.resA0 * g.resB1 / (g.resA0 + g.resB1) =
        g.resA1 * g.resB0 / (g.resA1 + g.resB0) := by
      have hscale : 4 * g.boltzmannK * g.temperature * g.bandwidth ≠ 0 := by positivity
      apply mul_left_cancel₀ hscale
      linear_combination h
    field_simp at hpar ⊢
    linear_combination -hpar
  · intro h
    have hpar : g.resA0 * g.resB1 / (g.resA0 + g.resB1) =
        g.resA1 * g.resB0 / (g.resA1 + g.resB0) := by
      field_simp at h ⊢
      linear_combination -h
    rw [hpar]

/-- Characterization of mixed-round loop current variance matching in a generalized four-resistor
KLJN circuit: $\sigma_{i, 01}^2 = \sigma_{i, 10}^2$ if and only if
$R_{A,0} + R_{B,1} = R_{A,1} + R_{B,0}$. -/
theorem genWireCurrentVar_mixed_eq_iff (g : KLJNGeneralizedCircuit) :
    g.wireCurrentVar false true = g.wireCurrentVar true false ↔
      g.resA0 + g.resB1 = g.resA1 + g.resB0 := by
  rw [KLJNGeneralizedCircuit.wireCurrentVar_def, KLJNGeneralizedCircuit.wireCurrentVar_def]
  simp only [KLJNGeneralizedCircuit.resA_false, KLJNGeneralizedCircuit.resB_true,
    KLJNGeneralizedCircuit.resA_true, KLJNGeneralizedCircuit.resB_false]
  have hk : g.boltzmannK ≠ 0 := g.boltzmannK_pos.ne'
  have hT : g.temperature ≠ 0 := g.temperature_pos.ne'
  have hf : g.bandwidth ≠ 0 := g.bandwidth_pos.ne'
  have h01 : g.resA0 + g.resB1 ≠ 0 := (add_pos g.resA0_pos g.resB1_pos).ne'
  have h10 : g.resA1 + g.resB0 ≠ 0 := (add_pos g.resA1_pos g.resB0_pos).ne'
  constructor
  · intro h
    field_simp at h
    exact h.symm
  · intro h
    rw [h]

/-- **Passive current-variance vulnerability of generalized four-resistor KLJN**: whenever Alice's
two resistors are distinct ($R_{A,0} \ne R_{A,1}$) and mixed-bit wire voltage variances match
($\sigma_{01}^2 = \sigma_{10}^2$), the loop current variances on `01` and `10` coincide if and
only if Bob uses the exact same resistor pair ($R_{A,0} = R_{B,0}$ and $R_{A,1} = R_{B,1}$). -/
theorem genWireCurrentVar_mixed_eq_iff_symmetric (g : KLJNGeneralizedCircuit)
    (hneq : g.resA0 ≠ g.resA1)
    (hV : g.wireVoltageVar false true = g.wireVoltageVar true false) :
    g.wireCurrentVar false true = g.wireCurrentVar true false ↔
      g.resA0 = g.resB0 ∧ g.resA1 = g.resB1 := by
  rw [genWireCurrentVar_mixed_eq_iff]
  have ha0 : g.resA0 ≠ 0 := g.resA0_pos.ne'
  have ha1 : g.resA1 ≠ 0 := g.resA1_pos.ne'
  have hb0 : g.resB0 ≠ 0 := g.resB0_pos.ne'
  have hb1 : g.resB1 ≠ 0 := g.resB1_pos.ne'
  have hinv := (genWireVoltageVar_mixed_eq_iff g).1 hV
  field_simp at hinv
  constructor
  · intro hsum
    have hS : g.resA0 + g.resB1 ≠ 0 := (add_pos g.resA0_pos g.resB1_pos).ne'
    have hprod : g.resA0 * g.resB1 = g.resA1 * g.resB0 := by
      apply mul_left_cancel₀ hS
      calc (g.resA0 + g.resB1) * (g.resA0 * g.resB1)
        _ = g.resA0 * g.resB1 * (g.resB0 + g.resA1) := by rw [hsum]; ring
        _ = (g.resB1 + g.resA0) * g.resA1 * g.resB0 := hinv.symm
        _ = (g.resA0 + g.resB1) * (g.resA1 * g.resB0) := by ring
    have hfac : (g.resA0 - g.resA1) * (g.resB0 - g.resA0) = 0 := by
      calc (g.resA0 - g.resA1) * (g.resB0 - g.resA0)
        _ = (g.resA0 * g.resB1 - g.resA1 * g.resB0) -
              g.resA0 * ((g.resA0 + g.resB1) - (g.resA1 + g.resB0)) := by ring
        _ = 0 := by rw [hprod, hsum]; ring
    have hb0_eq : g.resB0 - g.resA0 = 0 :=
      (mul_eq_zero.1 hfac).resolve_left (sub_ne_zero.2 hneq)
    have ha0_eq : g.resA0 = g.resB0 := (sub_eq_zero.1 hb0_eq).symm
    refine ⟨ha0_eq, ?_⟩
    linarith
  · rintro ⟨h0, h1⟩
    rw [h0, h1, add_comm]

/-- Distinct loop current variances on mixed-bit rounds induce distinct Gaussian loop current laws
between `01` and `10`. -/
theorem genLoopCurrent_law_ne_of_asymmetric (g : KLJNGeneralizedCircuit)
    (hneq : g.resA0 ≠ g.resA1)
    (hV : g.wireVoltageVar false true = g.wireVoltageVar true false)
    (hasym : ¬ (g.resA0 = g.resB0 ∧ g.resA1 = g.resB1)) :
    gaussianReal 0 (g.wireCurrentVarNN false true) ≠
      gaussianReal 0 (g.wireCurrentVarNN true false) := by
  intro heq
  rw [gaussianReal_ext_iff, ← NNReal.coe_inj] at heq
  exact hasym ((genWireCurrentVar_mixed_eq_iff_symmetric g hneq hV).1 heq.2)

/-- Concrete generalized four-resistor KLJN circuit at room temperature with four distinct
resistors $R_{A,0} = 3000\ \Omega$, $R_{A,1} = 4000\ \Omega$, $R_{B,0} = 6000\ \Omega$, and
$R_{B,1} = 12000\ \Omega$ satisfying $1 / R_{A,0} + 1 / R_{B,1} = 1 / R_{A,1} + 1 / R_{B,0}$. -/
def asymmetricGeneralizedWitness : KLJNGeneralizedCircuit where
  boltzmannK := 1.380649e-23
  temperature := 300
  bandwidth := 10000
  resA0 := 3000
  resA1 := 4000
  resB0 := 6000
  resB1 := 12000
  boltzmannK_pos := by norm_num
  temperature_pos := by norm_num
  bandwidth_pos := by norm_num
  resA0_pos := by norm_num
  resA1_pos := by norm_num
  resB0_pos := by norm_num
  resB1_pos := by norm_num

/-- Verification of `asymmetricGeneralizedWitness`: mixed-bit wire voltage variances match
($\sigma_{01}^2 = \sigma_{10}^2$), yet loop current variances differ
($\sigma_{i, 01}^2 \ne \sigma_{i, 10}^2$). -/
theorem asymmetricGeneralizedWitness_spec :
    asymmetricGeneralizedWitness.wireVoltageVar false true =
        asymmetricGeneralizedWitness.wireVoltageVar true false ∧
      asymmetricGeneralizedWitness.wireCurrentVar false true ≠
        asymmetricGeneralizedWitness.wireCurrentVar true false := by
  refine ⟨(genWireVoltageVar_mixed_eq_iff asymmetricGeneralizedWitness).2 ?_, ?_⟩
  · norm_num [asymmetricGeneralizedWitness]
  · intro hI
    have h := (genWireCurrentVar_mixed_eq_iff asymmetricGeneralizedWitness).1 hI
    norm_num [asymmetricGeneralizedWitness] at h

end GeneralizedKLJN

section ResistiveWireKLJN

/-- KLJN circuit connected by a non-ideal wire of series resistance $R_w \ge 0$. -/
@[ext]
structure KLJNResistiveWireCircuit where
  /-- Underlying ideal KLJN circuit parameters. -/
  circuit : KLJNCircuit
  /-- Series resistance $R_w$ of the connecting wire (in $\Omega$). -/
  resWire : ℝ
  /-- Nonnegativity of the connecting wire resistance $R_w \ge 0$. -/
  resWire_nonneg : 0 ≤ resWire

namespace KLJNResistiveWireCircuit

/-- Thermal noise voltage variance $4 k T R_w \Delta f$ generated by the connecting wire. -/
def wireNoiseVar (w : KLJNResistiveWireCircuit) : ℝ :=
  johnsonNoisePSD w.circuit.boltzmannK w.circuit.temperature w.resWire * w.circuit.bandwidth

/-- Definitional unfolding of `KLJNResistiveWireCircuit.wireNoiseVar`. -/
lemma wireNoiseVar_def (w : KLJNResistiveWireCircuit) :
    w.wireNoiseVar =
      4 * w.circuit.boltzmannK * w.circuit.temperature * w.resWire * w.circuit.bandwidth := rfl

/-- Nonnegativity of the connecting wire thermal noise variance. -/
lemma wireNoiseVar_nonneg (w : KLJNResistiveWireCircuit) : 0 ≤ w.wireNoiseVar := by
  rw [wireNoiseVar_def]
  have hk := w.circuit.boltzmannK_pos
  have hT := w.circuit.temperature_pos
  have hw := w.resWire_nonneg
  have hf := w.circuit.bandwidth_pos
  positivity

/-- Nonnegative-real thermal noise variance of the connecting wire. -/
def wireNoiseVarNN (w : KLJNResistiveWireCircuit) : ℝ≥0 :=
  NNReal.mk w.wireNoiseVar w.wireNoiseVar_nonneg

/-- Coercion of `KLJNResistiveWireCircuit.wireNoiseVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_wireNoiseVarNN (w : KLJNResistiveWireCircuit) :
    (w.wireNoiseVarNN : ℝ) = w.wireNoiseVar := rfl

private lemma totalResistance_pos (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    0 < w.circuit.resistor bA + w.resWire + w.circuit.resistor bB :=
  add_pos (add_pos_of_pos_of_nonneg (w.circuit.resistor_pos bA) w.resWire_nonneg)
    (w.circuit.resistor_pos bB)

private lemma thermalScale_pos (w : KLJNResistiveWireCircuit) :
    0 < 4 * w.circuit.boltzmannK * w.circuit.temperature :=
  mul_pos (mul_pos (by norm_num) w.circuit.boltzmannK_pos) w.circuit.temperature_pos

/-- Wire noise voltage variance observed at Alice's terminal:
$\sigma_{V, A, b_A b_B}^2 = 4 k T \frac{R_A (R_B + R_w)}{R_A + R_w + R_B} \Delta f$. -/
noncomputable def aliceEndVoltageVar (w : KLJNResistiveWireCircuit) (bA bB : Bool) : ℝ :=
  4 * w.circuit.boltzmannK * w.circuit.temperature *
    (w.circuit.resistor bA * (w.circuit.resistor bB + w.resWire) /
      (w.circuit.resistor bA + w.resWire + w.circuit.resistor bB)) *
    w.circuit.bandwidth

/-- Definitional unfolding of `KLJNResistiveWireCircuit.aliceEndVoltageVar`. -/
lemma aliceEndVoltageVar_def (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    w.aliceEndVoltageVar bA bB =
      4 * w.circuit.boltzmannK * w.circuit.temperature *
        (w.circuit.resistor bA * (w.circuit.resistor bB + w.resWire) /
          (w.circuit.resistor bA + w.resWire + w.circuit.resistor bB)) *
        w.circuit.bandwidth := rfl

/-- Positivity of the wire noise voltage variance at Alice's terminal. -/
lemma aliceEndVoltageVar_pos (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    0 < w.aliceEndVoltageVar bA bB := by
  rw [aliceEndVoltageVar_def]
  exact mul_pos
    (mul_pos w.thermalScale_pos
      (div_pos
        (mul_pos (w.circuit.resistor_pos bA)
          (add_pos_of_pos_of_nonneg (w.circuit.resistor_pos bB) w.resWire_nonneg))
        (w.totalResistance_pos bA bB)))
    w.circuit.bandwidth_pos

/-- Nonnegativity of the wire noise voltage variance at Alice's terminal. -/
lemma aliceEndVoltageVar_nonneg (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    0 ≤ w.aliceEndVoltageVar bA bB :=
  (w.aliceEndVoltageVar_pos bA bB).le

/-- Nonnegative-real wire noise voltage variance at Alice's terminal. -/
noncomputable def aliceEndVoltageVarNN (w : KLJNResistiveWireCircuit) (bA bB : Bool) : ℝ≥0 :=
  NNReal.mk (w.aliceEndVoltageVar bA bB) (w.aliceEndVoltageVar_nonneg bA bB)

/-- Coercion of `KLJNResistiveWireCircuit.aliceEndVoltageVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_aliceEndVoltageVarNN (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    (w.aliceEndVoltageVarNN bA bB : ℝ) = w.aliceEndVoltageVar bA bB := rfl

/-- Wire noise voltage variance observed at Bob's terminal:
$\sigma_{V, B, b_A b_B}^2 = 4 k T \frac{(R_A + R_w) R_B}{R_A + R_w + R_B} \Delta f$. -/
noncomputable def bobEndVoltageVar (w : KLJNResistiveWireCircuit) (bA bB : Bool) : ℝ :=
  4 * w.circuit.boltzmannK * w.circuit.temperature *
    ((w.circuit.resistor bA + w.resWire) * w.circuit.resistor bB /
      (w.circuit.resistor bA + w.resWire + w.circuit.resistor bB)) *
    w.circuit.bandwidth

/-- Definitional unfolding of `KLJNResistiveWireCircuit.bobEndVoltageVar`. -/
lemma bobEndVoltageVar_def (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    w.bobEndVoltageVar bA bB =
      4 * w.circuit.boltzmannK * w.circuit.temperature *
        ((w.circuit.resistor bA + w.resWire) * w.circuit.resistor bB /
          (w.circuit.resistor bA + w.resWire + w.circuit.resistor bB)) *
        w.circuit.bandwidth := rfl

/-- Positivity of the wire noise voltage variance at Bob's terminal. -/
lemma bobEndVoltageVar_pos (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    0 < w.bobEndVoltageVar bA bB := by
  rw [bobEndVoltageVar_def]
  exact mul_pos
    (mul_pos w.thermalScale_pos
      (div_pos
        (mul_pos (add_pos_of_pos_of_nonneg (w.circuit.resistor_pos bA) w.resWire_nonneg)
          (w.circuit.resistor_pos bB))
        (w.totalResistance_pos bA bB)))
    w.circuit.bandwidth_pos

/-- Nonnegativity of the wire noise voltage variance at Bob's terminal. -/
lemma bobEndVoltageVar_nonneg (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    0 ≤ w.bobEndVoltageVar bA bB :=
  (w.bobEndVoltageVar_pos bA bB).le

/-- Nonnegative-real wire noise voltage variance at Bob's terminal. -/
noncomputable def bobEndVoltageVarNN (w : KLJNResistiveWireCircuit) (bA bB : Bool) : ℝ≥0 :=
  NNReal.mk (w.bobEndVoltageVar bA bB) (w.bobEndVoltageVar_nonneg bA bB)

/-- Coercion of `KLJNResistiveWireCircuit.bobEndVoltageVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_bobEndVoltageVarNN (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    (w.bobEndVoltageVarNN bA bB : ℝ) = w.bobEndVoltageVar bA bB := rfl

/-- Loop current variance in a resistive-wire KLJN circuit:
$\sigma_{i, w, b_A b_B}^2 = \frac{4 k T \Delta f}{R_A + R_w + R_B}$. -/
noncomputable def resistiveLoopCurrentVar (w : KLJNResistiveWireCircuit) (bA bB : Bool) : ℝ :=
  4 * w.circuit.boltzmannK * w.circuit.temperature * w.circuit.bandwidth /
    (w.circuit.resistor bA + w.resWire + w.circuit.resistor bB)

/-- Definitional unfolding of `KLJNResistiveWireCircuit.resistiveLoopCurrentVar`. -/
lemma resistiveLoopCurrentVar_def (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    w.resistiveLoopCurrentVar bA bB =
      4 * w.circuit.boltzmannK * w.circuit.temperature * w.circuit.bandwidth /
        (w.circuit.resistor bA + w.resWire + w.circuit.resistor bB) := rfl

/-- Positivity of the resistive-wire loop current variance. -/
lemma resistiveLoopCurrentVar_pos (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    0 < w.resistiveLoopCurrentVar bA bB := by
  rw [resistiveLoopCurrentVar_def]
  exact div_pos (mul_pos w.thermalScale_pos w.circuit.bandwidth_pos)
    (w.totalResistance_pos bA bB)

/-- Nonnegativity of the resistive-wire loop current variance. -/
lemma resistiveLoopCurrentVar_nonneg (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    0 ≤ w.resistiveLoopCurrentVar bA bB :=
  (w.resistiveLoopCurrentVar_pos bA bB).le

/-- Nonnegative-real loop current variance in a resistive-wire KLJN circuit. -/
noncomputable def resistiveLoopCurrentVarNN (w : KLJNResistiveWireCircuit) (bA bB : Bool) : ℝ≥0 :=
  NNReal.mk (w.resistiveLoopCurrentVar bA bB) (w.resistiveLoopCurrentVar_nonneg bA bB)

/-- Coercion of `KLJNResistiveWireCircuit.resistiveLoopCurrentVarNN` to `ℝ`. -/
@[simp, grind =]
lemma coe_resistiveLoopCurrentVarNN (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    (w.resistiveLoopCurrentVarNN bA bB : ℝ) = w.resistiveLoopCurrentVar bA bB := rfl

/-- At zero wire resistance $R_w = 0$, Alice's terminal voltage variance reduces to the ideal
KLJN wire voltage variance. -/
lemma aliceEndVoltageVar_zero_resWire (w : KLJNResistiveWireCircuit) (hw : w.resWire = 0)
    (bA bB : Bool) :
    w.aliceEndVoltageVar bA bB = w.circuit.wireVoltageVar bA bB := by
  rw [aliceEndVoltageVar_def, KLJNCircuit.wireVoltageVar_def, hw]
  ring

/-- At zero wire resistance $R_w = 0$, Bob's terminal voltage variance reduces to the ideal
KLJN wire voltage variance. -/
lemma bobEndVoltageVar_zero_resWire (w : KLJNResistiveWireCircuit) (hw : w.resWire = 0)
    (bA bB : Bool) :
    w.bobEndVoltageVar bA bB = w.circuit.wireVoltageVar bA bB := by
  rw [bobEndVoltageVar_def, KLJNCircuit.wireVoltageVar_def, hw]
  ring

end KLJNResistiveWireCircuit

/-- Loop current $I(\omega) = (v_A(\omega) - v_w(\omega) - v_B(\omega)) / (R_A + R_w + R_B)$
in a KLJN circuit with wire resistance $R_w$ and series wire thermal noise source $v_w$. -/
noncomputable def resistiveLoopCurrent {Ω : Type*} (rA rW rB : ℝ)
    (vA vW vB : Ω → ℝ) (ω : Ω) : ℝ :=
  (vA ω - vW ω - vB ω) / (rA + rW + rB)

/-- Definitional unfolding of `resistiveLoopCurrent`. -/
lemma resistiveLoopCurrent_def {Ω : Type*} (rA rW rB : ℝ)
    (vA vW vB : Ω → ℝ) (ω : Ω) :
    resistiveLoopCurrent rA rW rB vA vW vB ω = (vA ω - vW ω - vB ω) / (rA + rW + rB) := rfl

/-- Equal terminal source voltages with zero wire noise produce zero loop current. -/
@[simp, grind =]
lemma resistiveLoopCurrent_self {Ω : Type*} (rA rW rB : ℝ) (v : Ω → ℝ) (ω : Ω) :
    resistiveLoopCurrent rA rW rB v 0 v ω = 0 := by
  simp [resistiveLoopCurrent_def]

/-- Wire voltage at Alice's terminal:
$V_{A,\mathrm{wire}}(\omega) = ((R_B + R_w) v_A(\omega) + R_A v_w(\omega) + R_A v_B(\omega)) /
(R_A + R_w + R_B)$. -/
noncomputable def aliceEndWireVoltage {Ω : Type*} (rA rW rB : ℝ)
    (vA vW vB : Ω → ℝ) (ω : Ω) : ℝ :=
  ((rB + rW) * vA ω + rA * vW ω + rA * vB ω) / (rA + rW + rB)

/-- Definitional unfolding of `aliceEndWireVoltage`. -/
lemma aliceEndWireVoltage_def {Ω : Type*} (rA rW rB : ℝ)
    (vA vW vB : Ω → ℝ) (ω : Ω) :
    aliceEndWireVoltage rA rW rB vA vW vB ω =
      ((rB + rW) * vA ω + rA * vW ω + rA * vB ω) / (rA + rW + rB) := rfl

/-- Wire voltage at Bob's terminal:
$V_{B,\mathrm{wire}}(\omega) = (R_B v_A(\omega) - R_B v_w(\omega) + (R_A + R_w) v_B(\omega)) /
(R_A + R_w + R_B)$. -/
noncomputable def bobEndWireVoltage {Ω : Type*} (rA rW rB : ℝ)
    (vA vW vB : Ω → ℝ) (ω : Ω) : ℝ :=
  (rB * vA ω - rB * vW ω + (rA + rW) * vB ω) / (rA + rW + rB)

/-- Definitional unfolding of `bobEndWireVoltage`. -/
lemma bobEndWireVoltage_def {Ω : Type*} (rA rW rB : ℝ)
    (vA vW vB : Ω → ℝ) (ω : Ω) :
    bobEndWireVoltage rA rW rB vA vW vB ω =
      (rB * vA ω - rB * vW ω + (rA + rW) * vB ω) / (rA + rW + rB) := rfl

/-- Kirchhoff voltage law at Alice's terminal: $V_{A,\mathrm{wire}} = v_A - R_A I$. -/
lemma aliceEndWireVoltage_eq_sub_mul_loopCurrent {Ω : Type*} {rA rW rB : ℝ}
    (hr : rA + rW + rB ≠ 0) (vA vW vB : Ω → ℝ) (ω : Ω) :
    aliceEndWireVoltage rA rW rB vA vW vB ω =
      vA ω - rA * resistiveLoopCurrent rA rW rB vA vW vB ω := by
  rw [aliceEndWireVoltage_def, resistiveLoopCurrent_def]
  field_simp
  ring

/-- Kirchhoff voltage law at Bob's terminal: $V_{B,\mathrm{wire}} = v_B + R_B I$. -/
lemma bobEndWireVoltage_eq_add_mul_loopCurrent {Ω : Type*} {rA rW rB : ℝ}
    (hr : rA + rW + rB ≠ 0) (vA vW vB : Ω → ℝ) (ω : Ω) :
    bobEndWireVoltage rA rW rB vA vW vB ω =
      vB ω + rB * resistiveLoopCurrent rA rW rB vA vW vB ω := by
  rw [bobEndWireVoltage_def, resistiveLoopCurrent_def]
  field_simp
  ring

/-- Kirchhoff voltage drop across the resistive wire:
$V_{A,\mathrm{wire}} - V_{B,\mathrm{wire}} = R_w I + v_w$. -/
lemma aliceEndWireVoltage_sub_bobEndWireVoltage {Ω : Type*} {rA rW rB : ℝ}
    (hr : rA + rW + rB ≠ 0) (vA vW vB : Ω → ℝ) (ω : Ω) :
    aliceEndWireVoltage rA rW rB vA vW vB ω - bobEndWireVoltage rA rW rB vA vW vB ω =
      rW * resistiveLoopCurrent rA rW rB vA vW vB ω + vW ω := by
  rw [aliceEndWireVoltage_def, bobEndWireVoltage_def, resistiveLoopCurrent_def]
  field_simp
  ring

private lemma hasLaw_three_gaussianReal_linearComb {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {vA vW vB : Ω → ℝ} {varA varW varB : ℝ≥0} (cA cW cB : ℝ)
    (hind : iIndepFun ![vA, vW, vB] P)
    (hvA : HasLaw vA (gaussianReal 0 varA) P)
    (hvW : HasLaw vW (gaussianReal 0 varW) P)
    (hvB : HasLaw vB (gaussianReal 0 varB) P) :
    HasLaw (fun ω ↦ cA * vA ω + cW * vW ω + cB * vB ω)
      (gaussianReal 0
        (NNReal.mk (cA ^ 2) (sq_nonneg cA) * varA +
          NNReal.mk (cW ^ 2) (sq_nonneg cW) * varW +
          NNReal.mk (cB ^ 2) (sq_nonneg cB) * varB)) P := by
  have hind01 : IndepFun vA vW P := hind.indepFun (by decide : (0 : Fin 3) ≠ 1)
  have h12 := hasLaw_two_gaussianReal_linearComb cA cW hind01 hvA hvW
  have hmeas : ∀ i : Fin 3, AEMeasurable (![vA, vW, vB] i) P
    | ⟨0, _⟩ => hvA.aemeasurable
    | ⟨1, _⟩ => hvW.aemeasurable
    | ⟨2, _⟩ => hvB.aemeasurable
  have hind01_2 : IndepFun (fun ω ↦ (vA ω, vW ω)) vB P :=
    hind.indepFun_prodMk₀ hmeas 0 1 2 (by decide) (by decide)
  have hind_comb : IndepFun (fun ω ↦ cA * vA ω + cW * vW ω) (fun ω ↦ cB * vB ω) P :=
    hind01_2.comp
      (((measurable_const_mul cA).comp measurable_fst).add
        ((measurable_const_mul cW).comp measurable_snd))
      (measurable_const_mul cB)
  have hvB_mul := gaussianReal_const_mul hvB cB
  have hmap := gaussianReal_add_gaussianReal_of_indepFun hind_comb h12 hvB_mul
  refine ⟨h12.aemeasurable.add hvB_mul.aemeasurable, ?_⟩
  change P.map ((fun ω ↦ cA * vA ω + cW * vW ω) + (fun ω ↦ cB * vB ω)) = _
  rw [hmap, mul_zero, add_zero]

/-- Exact Gaussian law of the wire voltage observed at Alice's terminal in a resistive-wire KLJN
circuit: $V_{A,\mathrm{wire}} \sim \mathcal{N}(0, \sigma_{V, A, b_A b_B}^2)$. -/
theorem hasLaw_aliceEndWireVoltage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (w : KLJNResistiveWireCircuit) (bA bB : Bool) {vA vW vB : Ω → ℝ}
    (hind : iIndepFun ![vA, vW, vB] P)
    (hvA : HasLaw vA (gaussianReal 0 (w.circuit.sourceNoiseVarNN bA)) P)
    (hvW : HasLaw vW (gaussianReal 0 w.wireNoiseVarNN) P)
    (hvB : HasLaw vB (gaussianReal 0 (w.circuit.sourceNoiseVarNN bB)) P) :
    HasLaw
      (aliceEndWireVoltage (w.circuit.resistor bA) w.resWire (w.circuit.resistor bB) vA vW vB)
      (gaussianReal 0 (w.aliceEndVoltageVarNN bA bB)) P := by
  set rA := w.circuit.resistor bA
  set rB := w.circuit.resistor bB
  set rW := w.resWire
  have h := hasLaw_three_gaussianReal_linearComb
    ((rB + rW) / (rA + rW + rB)) (rA / (rA + rW + rB)) (rA / (rA + rW + rB))
    hind hvA hvW hvB
  have hfun : (fun ω ↦ (rB + rW) / (rA + rW + rB) * vA ω + rA / (rA + rW + rB) * vW ω +
      rA / (rA + rW + rB) * vB ω) = aliceEndWireVoltage rA rW rB vA vW vB := by
    ext ω
    rw [aliceEndWireVoltage_def]
    ring
  have hvar : NNReal.mk (((rB + rW) / (rA + rW + rB)) ^ 2) (sq_nonneg _) *
        w.circuit.sourceNoiseVarNN bA +
      NNReal.mk ((rA / (rA + rW + rB)) ^ 2) (sq_nonneg _) * w.wireNoiseVarNN +
      NNReal.mk ((rA / (rA + rW + rB)) ^ 2) (sq_nonneg _) * w.circuit.sourceNoiseVarNN bB =
      w.aliceEndVoltageVarNN bA bB := by
    rw [← NNReal.coe_inj]
    change ((rB + rW) / (rA + rW + rB)) ^ 2 * w.circuit.sourceNoiseVar bA +
        (rA / (rA + rW + rB)) ^ 2 * w.wireNoiseVar +
        (rA / (rA + rW + rB)) ^ 2 * w.circuit.sourceNoiseVar bB =
      w.aliceEndVoltageVar bA bB
    rw [KLJNCircuit.sourceNoiseVar_def, KLJNCircuit.sourceNoiseVar_def,
      KLJNResistiveWireCircuit.wireNoiseVar_def, KLJNResistiveWireCircuit.aliceEndVoltageVar_def]
    have hsum : rA + rW + rB ≠ 0 := by
      have hrA := w.circuit.resistor_pos bA
      have hrB := w.circuit.resistor_pos bB
      have hw := w.resWire_nonneg
      positivity
    change ((rB + rW) / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rA * w.circuit.bandwidth) +
        (rA / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rW * w.circuit.bandwidth) +
        (rA / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rB * w.circuit.bandwidth) =
      4 * w.circuit.boltzmannK * w.circuit.temperature * (rA * (rB + rW) / (rA + rW + rB)) *
        w.circuit.bandwidth
    field_simp
    ring
  rwa [hfun, hvar] at h

/-- Exact Gaussian law of the wire voltage observed at Bob's terminal in a resistive-wire KLJN
circuit: $V_{B,\mathrm{wire}} \sim \mathcal{N}(0, \sigma_{V, B, b_A b_B}^2)$. -/
theorem hasLaw_bobEndWireVoltage {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (w : KLJNResistiveWireCircuit) (bA bB : Bool) {vA vW vB : Ω → ℝ}
    (hind : iIndepFun ![vA, vW, vB] P)
    (hvA : HasLaw vA (gaussianReal 0 (w.circuit.sourceNoiseVarNN bA)) P)
    (hvW : HasLaw vW (gaussianReal 0 w.wireNoiseVarNN) P)
    (hvB : HasLaw vB (gaussianReal 0 (w.circuit.sourceNoiseVarNN bB)) P) :
    HasLaw
      (bobEndWireVoltage (w.circuit.resistor bA) w.resWire (w.circuit.resistor bB) vA vW vB)
      (gaussianReal 0 (w.bobEndVoltageVarNN bA bB)) P := by
  set rA := w.circuit.resistor bA
  set rB := w.circuit.resistor bB
  set rW := w.resWire
  have h := hasLaw_three_gaussianReal_linearComb
    (rB / (rA + rW + rB)) (-rB / (rA + rW + rB)) ((rA + rW) / (rA + rW + rB))
    hind hvA hvW hvB
  have hfun : (fun ω ↦ rB / (rA + rW + rB) * vA ω + -rB / (rA + rW + rB) * vW ω +
      (rA + rW) / (rA + rW + rB) * vB ω) = bobEndWireVoltage rA rW rB vA vW vB := by
    ext ω
    rw [bobEndWireVoltage_def]
    ring
  have hvar : NNReal.mk ((rB / (rA + rW + rB)) ^ 2) (sq_nonneg _) *
        w.circuit.sourceNoiseVarNN bA +
      NNReal.mk ((-rB / (rA + rW + rB)) ^ 2) (sq_nonneg _) * w.wireNoiseVarNN +
      NNReal.mk (((rA + rW) / (rA + rW + rB)) ^ 2) (sq_nonneg _) *
        w.circuit.sourceNoiseVarNN bB =
      w.bobEndVoltageVarNN bA bB := by
    rw [← NNReal.coe_inj]
    change (rB / (rA + rW + rB)) ^ 2 * w.circuit.sourceNoiseVar bA +
        (-rB / (rA + rW + rB)) ^ 2 * w.wireNoiseVar +
        ((rA + rW) / (rA + rW + rB)) ^ 2 * w.circuit.sourceNoiseVar bB =
      w.bobEndVoltageVar bA bB
    rw [KLJNCircuit.sourceNoiseVar_def, KLJNCircuit.sourceNoiseVar_def,
      KLJNResistiveWireCircuit.wireNoiseVar_def, KLJNResistiveWireCircuit.bobEndVoltageVar_def]
    have hsum : rA + rW + rB ≠ 0 := by
      have hrA := w.circuit.resistor_pos bA
      have hrB := w.circuit.resistor_pos bB
      have hw := w.resWire_nonneg
      positivity
    change (rB / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rA * w.circuit.bandwidth) +
        (-rB / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rW * w.circuit.bandwidth) +
        ((rA + rW) / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rB * w.circuit.bandwidth) =
      4 * w.circuit.boltzmannK * w.circuit.temperature * ((rA + rW) * rB / (rA + rW + rB)) *
        w.circuit.bandwidth
    field_simp
    ring
  rwa [hfun, hvar] at h

/-- Exact Gaussian law of the loop current in a resistive-wire KLJN circuit:
$I \sim \mathcal{N}(0, \sigma_{i, w, b_A b_B}^2)$. -/
theorem hasLaw_resistiveLoopCurrent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    (w : KLJNResistiveWireCircuit) (bA bB : Bool) {vA vW vB : Ω → ℝ}
    (hind : iIndepFun ![vA, vW, vB] P)
    (hvA : HasLaw vA (gaussianReal 0 (w.circuit.sourceNoiseVarNN bA)) P)
    (hvW : HasLaw vW (gaussianReal 0 w.wireNoiseVarNN) P)
    (hvB : HasLaw vB (gaussianReal 0 (w.circuit.sourceNoiseVarNN bB)) P) :
    HasLaw
      (resistiveLoopCurrent (w.circuit.resistor bA) w.resWire (w.circuit.resistor bB) vA vW vB)
      (gaussianReal 0 (w.resistiveLoopCurrentVarNN bA bB)) P := by
  set rA := w.circuit.resistor bA
  set rB := w.circuit.resistor bB
  set rW := w.resWire
  have h := hasLaw_three_gaussianReal_linearComb
    (1 / (rA + rW + rB)) (-1 / (rA + rW + rB)) (-1 / (rA + rW + rB))
    hind hvA hvW hvB
  have hfun : (fun ω ↦ 1 / (rA + rW + rB) * vA ω + -1 / (rA + rW + rB) * vW ω +
      -1 / (rA + rW + rB) * vB ω) = resistiveLoopCurrent rA rW rB vA vW vB := by
    ext ω
    rw [resistiveLoopCurrent_def]
    ring
  have hvar : NNReal.mk ((1 / (rA + rW + rB)) ^ 2) (sq_nonneg _) *
        w.circuit.sourceNoiseVarNN bA +
      NNReal.mk ((-1 / (rA + rW + rB)) ^ 2) (sq_nonneg _) * w.wireNoiseVarNN +
      NNReal.mk ((-1 / (rA + rW + rB)) ^ 2) (sq_nonneg _) * w.circuit.sourceNoiseVarNN bB =
      w.resistiveLoopCurrentVarNN bA bB := by
    rw [← NNReal.coe_inj]
    change (1 / (rA + rW + rB)) ^ 2 * w.circuit.sourceNoiseVar bA +
        (-1 / (rA + rW + rB)) ^ 2 * w.wireNoiseVar +
        (-1 / (rA + rW + rB)) ^ 2 * w.circuit.sourceNoiseVar bB =
      w.resistiveLoopCurrentVar bA bB
    rw [KLJNCircuit.sourceNoiseVar_def, KLJNCircuit.sourceNoiseVar_def,
      KLJNResistiveWireCircuit.wireNoiseVar_def,
      KLJNResistiveWireCircuit.resistiveLoopCurrentVar_def]
    have hsum : rA + rW + rB ≠ 0 := by
      have hrA := w.circuit.resistor_pos bA
      have hrB := w.circuit.resistor_pos bB
      have hw := w.resWire_nonneg
      positivity
    change (1 / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rA * w.circuit.bandwidth) +
        (-1 / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rW * w.circuit.bandwidth) +
        (-1 / (rA + rW + rB)) ^ 2 *
          (4 * w.circuit.boltzmannK * w.circuit.temperature * rB * w.circuit.bandwidth) =
      4 * w.circuit.boltzmannK * w.circuit.temperature * w.circuit.bandwidth / (rA + rW + rB)
    field_simp
  rwa [hfun, hvar] at h

/-- Exact difference between Alice's and Bob's terminal wire noise voltage variances:
$\sigma_{V, A, b_A b_B}^2 - \sigma_{V, B, b_A b_B}^2 =
4 k T \frac{R_w (R_A - R_B)}{R_A + R_w + R_B} \Delta f$. -/
theorem wireEndVoltageVar_sub_eq (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    w.aliceEndVoltageVar bA bB - w.bobEndVoltageVar bA bB =
      4 * w.circuit.boltzmannK * w.circuit.temperature *
        (w.resWire * (w.circuit.resistor bA - w.circuit.resistor bB) /
          (w.circuit.resistor bA + w.resWire + w.circuit.resistor bB)) *
        w.circuit.bandwidth := by
  rw [KLJNResistiveWireCircuit.aliceEndVoltageVar_def,
    KLJNResistiveWireCircuit.bobEndVoltageVar_def]
  ring

/-- Characterization of terminal wire voltage variance symmetry in a resistive-wire KLJN circuit:
$\sigma_{V, A, b_A b_B}^2 = \sigma_{V, B, b_A b_B}^2$ if and only if $R_w = 0$ or $b_A = b_B$. -/
theorem wireEndVoltageVar_eq_iff (w : KLJNResistiveWireCircuit) (bA bB : Bool) :
    w.aliceEndVoltageVar bA bB = w.bobEndVoltageVar bA bB ↔ w.resWire = 0 ∨ bA = bB := by
  rw [← sub_eq_zero, wireEndVoltageVar_sub_eq]
  have hk : w.circuit.boltzmannK ≠ 0 := w.circuit.boltzmannK_pos.ne'
  have hT : w.circuit.temperature ≠ 0 := w.circuit.temperature_pos.ne'
  have hf : w.circuit.bandwidth ≠ 0 := w.circuit.bandwidth_pos.ne'
  have hsum : w.circuit.resistor bA + w.resWire + w.circuit.resistor bB ≠ 0 := by
    have hrA := w.circuit.resistor_pos bA
    have hrB := w.circuit.resistor_pos bB
    have hw := w.resWire_nonneg
    positivity
  have hres : w.circuit.resistor bA - w.circuit.resistor bB = 0 ↔ bA = bB := by
    rw [sub_eq_zero]
    cases bA <;> cases bB <;>
      simp [w.circuit.resLow_lt_resHigh.ne, w.circuit.resLow_lt_resHigh.ne']
  simp only [mul_eq_zero, div_eq_zero_iff, OfNat.ofNat_ne_zero, hk, hT, hf, hsum, or_false,
    false_or, hres]

/-- **Wire resistance asymmetry sign reversal**: when $R_w > 0$, Alice's terminal voltage variance
is strictly smaller than Bob's on `01` ($\sigma_{V, A, 01}^2 < \sigma_{V, B, 01}^2$), whereas
Bob's terminal voltage variance is strictly smaller than Alice's on `10`
($\sigma_{V, B, 10}^2 < \sigma_{V, A, 10}^2$). -/
theorem wireEndVoltageVar_mixed_sign_reversal (w : KLJNResistiveWireCircuit)
    (hw : 0 < w.resWire) :
    w.aliceEndVoltageVar false true < w.bobEndVoltageVar false true ∧
      w.bobEndVoltageVar true false < w.aliceEndVoltageVar true false := by
  have hk := w.circuit.boltzmannK_pos
  have hT := w.circuit.temperature_pos
  have hf := w.circuit.bandwidth_pos
  have hrL := w.circuit.resLow_pos
  have hrH := w.circuit.resHigh_pos
  have hLH := w.circuit.resLow_lt_resHigh
  constructor
  · rw [← sub_lt_zero, wireEndVoltageVar_sub_eq, KLJNCircuit.resistor_false,
      KLJNCircuit.resistor_true]
    have hneg : w.circuit.resLow - w.circuit.resHigh < 0 := sub_lt_zero.2 hLH
    have hnum : w.resWire * (w.circuit.resLow - w.circuit.resHigh) < 0 :=
      mul_neg_of_pos_of_neg hw hneg
    have hden : 0 < w.circuit.resLow + w.resWire + w.circuit.resHigh := by positivity
    have hdiv : w.resWire * (w.circuit.resLow - w.circuit.resHigh) /
        (w.circuit.resLow + w.resWire + w.circuit.resHigh) < 0 :=
      div_neg_of_neg_of_pos hnum hden
    have hscale : 0 < 4 * w.circuit.boltzmannK * w.circuit.temperature := by positivity
    exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg hscale hdiv) hf
  · rw [← sub_pos, wireEndVoltageVar_sub_eq, KLJNCircuit.resistor_true,
      KLJNCircuit.resistor_false]
    have hpos : 0 < w.circuit.resHigh - w.circuit.resLow := sub_pos.2 hLH
    have hden : 0 < w.circuit.resHigh + w.resWire + w.circuit.resLow := by positivity
    positivity

/-- Exchange symmetry of terminal wire voltage variances under swapping bits and endpoints:
$\sigma_{V, A, 01}^2 = \sigma_{V, B, 10}^2$ and $\sigma_{V, B, 01}^2 = \sigma_{V, A, 10}^2$. -/
theorem wireEndVoltageVar_mixed_swap (w : KLJNResistiveWireCircuit) :
    w.aliceEndVoltageVar false true = w.bobEndVoltageVar true false ∧
      w.bobEndVoltageVar false true = w.aliceEndVoltageVar true false := by
  rw [KLJNResistiveWireCircuit.aliceEndVoltageVar_def,
    KLJNResistiveWireCircuit.bobEndVoltageVar_def,
    KLJNResistiveWireCircuit.bobEndVoltageVar_def,
    KLJNResistiveWireCircuit.aliceEndVoltageVar_def]
  simp only [KLJNCircuit.resistor_false, KLJNCircuit.resistor_true]
  constructor <;> ring

/-- When $R_w > 0$, Alice's terminal wire voltage variance strictly distinguishes `01` from `10`:
$\sigma_{V, A, 01}^2 < \sigma_{V, A, 10}^2$. -/
theorem aliceEndVoltageVar_mixed_lt (w : KLJNResistiveWireCircuit) (hw : 0 < w.resWire) :
    w.aliceEndVoltageVar false true < w.aliceEndVoltageVar true false := by
  have hrev := (wireEndVoltageVar_mixed_sign_reversal w hw).1
  rwa [(wireEndVoltageVar_mixed_swap w).2] at hrev

end ResistiveWireKLJN

section ActiveCurrentInjectionDefense

/-- Kirchhoff's current law (KCL) net injected current $I_{\mathrm{inj}}(\omega) = i_A(\omega) -
i_B(\omega)$ obtained by comparing the loop currents $i_A$ and $i_B$ measured at Alice's and
Bob's terminals. -/
def kclInjectedCurrent {Ω : Type*} (iA iB : Ω → ℝ) (ω : Ω) : ℝ :=
  iA ω - iB ω

/-- Definitional unfolding of `kclInjectedCurrent`. -/
lemma kclInjectedCurrent_def {Ω : Type*} (iA iB : Ω → ℝ) (ω : Ω) :
    kclInjectedCurrent iA iB ω = iA ω - iB ω := rfl

/-- Identical terminal currents produce zero KCL injected current. -/
@[simp, grind =]
lemma kclInjectedCurrent_self {Ω : Type*} (i : Ω → ℝ) (ω : Ω) :
    kclInjectedCurrent i i ω = 0 := by
  simp [kclInjectedCurrent_def]

/-- **Active current-injection detection via KCL**: Alice's and Bob's terminal currents agree at
outcome `ω` if and only if the KCL injected current vanishes. -/
theorem kcl_active_attack_detection {Ω : Type*} (iA iB : Ω → ℝ) (ω : Ω) :
    iA ω = iB ω ↔ kclInjectedCurrent iA iB ω = 0 := by
  rw [kclInjectedCurrent_def, sub_eq_zero]

/-- Exact cancellation of the loop current under an active current-injection attack: when
$i_A = i_{\mathrm{loop}} + c_A i_{\mathrm{Eve}}$ and
$i_B = i_{\mathrm{loop}} - c_B i_{\mathrm{Eve}}$ with $c_A + c_B = 1$,
`kclInjectedCurrent iA iB` equals $i_{\mathrm{Eve}}$. -/
lemma kclInjectedCurrent_eq_of_injection {Ω : Type*} {iA iB iLoop iEve : Ω → ℝ} {cA cB : ℝ}
    (hiA : iA = iLoop + cA • iEve) (hiB : iB = iLoop - cB • iEve) (hc : cA + cB = 1) :
    kclInjectedCurrent iA iB = iEve := by
  ext ω
  rw [kclInjectedCurrent_def, hiA, hiB]
  change (iLoop ω + cA * iEve ω) - (iLoop ω - cB * iEve ω) = iEve ω
  calc (iLoop ω + cA * iEve ω) - (iLoop ω - cB * iEve ω)
    _ = (cA + cB) * iEve ω := by ring
    _ = 1 * iEve ω := by rw [hc]
    _ = iEve ω := one_mul _

/-- **Gaussian law preservation under KCL active-attack detection**: if an active attacker injects
a zero-mean Gaussian current $I_{\mathrm{Eve}} \sim \mathcal{N}(0, v_{\mathrm{Eve}})$ splitting
across Alice's and Bob's ends as $i_A = i_{\mathrm{loop}} + c_A i_{\mathrm{Eve}}$ and
$i_B = i_{\mathrm{loop}} - c_B i_{\mathrm{Eve}}$ with $c_A + c_B = 1$, then the KCL difference
$i_A - i_B$ has exact law $\mathcal{N}(0, v_{\mathrm{Eve}})$. -/
theorem hasLaw_kclInjectedCurrent {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {iA iB iLoop iEve : Ω → ℝ} {cA cB : ℝ} {vEve : ℝ≥0}
    (hiA : iA = iLoop + cA • iEve) (hiB : iB = iLoop - cB • iEve)
    (hc : cA + cB = 1) (hvEve : HasLaw iEve (gaussianReal 0 vEve) P) :
    HasLaw (kclInjectedCurrent iA iB) (gaussianReal 0 vEve) P := by
  rwa [kclInjectedCurrent_eq_of_injection hiA hiB hc]

/-- Concrete resistive-wire KLJN circuit witness built on `roomTempKLJNCircuit` with connecting
wire resistance $R_w = 50\ \Omega$. -/
def roomTempResistiveWireCircuit : KLJNResistiveWireCircuit where
  circuit := roomTempKLJNCircuit
  resWire := 50
  resWire_nonneg := by norm_num

/-- Verification of terminal wire voltage variance asymmetry and sign reversal on
`roomTempResistiveWireCircuit`: terminal variances agree on `00` and `11`, while
$\sigma_{V, A, 01}^2 < \sigma_{V, B, 01}^2$ on `01` and
$\sigma_{V, B, 10}^2 < \sigma_{V, A, 10}^2$ on `10`. -/
theorem roomTempResistiveWireCircuit_asymmetry :
    roomTempResistiveWireCircuit.aliceEndVoltageVar false false =
        roomTempResistiveWireCircuit.bobEndVoltageVar false false ∧
      roomTempResistiveWireCircuit.aliceEndVoltageVar true true =
        roomTempResistiveWireCircuit.bobEndVoltageVar true true ∧
      roomTempResistiveWireCircuit.aliceEndVoltageVar false true <
        roomTempResistiveWireCircuit.bobEndVoltageVar false true ∧
      roomTempResistiveWireCircuit.bobEndVoltageVar true false <
        roomTempResistiveWireCircuit.aliceEndVoltageVar true false := by
  have hw : 0 < roomTempResistiveWireCircuit.resWire := by
    change (0 : ℝ) < 50
    norm_num
  have hrev := wireEndVoltageVar_mixed_sign_reversal roomTempResistiveWireCircuit hw
  exact ⟨(wireEndVoltageVar_eq_iff roomTempResistiveWireCircuit false false).2 (Or.inr rfl),
    (wireEndVoltageVar_eq_iff roomTempResistiveWireCircuit true true).2 (Or.inr rfl),
    hrev.1, hrev.2⟩

end ActiveCurrentInjectionDefense

end Papers.arxiv_2312_02042
