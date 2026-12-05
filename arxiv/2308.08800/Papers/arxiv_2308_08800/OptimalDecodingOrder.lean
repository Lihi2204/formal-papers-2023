module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Sapna Thapar, Deepak Mishra, and Ravikant Saini, "Secure Transmission in NOMA-enabled Industrial
IoT with Resource-Constrained Untrusted Devices", arXiv:2308.08800 (v1),
https://arxiv.org/abs/2308.08800v1. Original paper copyright (c) 2023 Sapna Thapar, Deepak Mishra,
and Ravikant Saini, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2308_08800.SystemModel

/-!
# Optimal Secure Decoding Order and Secrecy Fairness Reformulations (`arXiv:2308.08800v1`)

Formalization of Section IV-A (*Problem Formulation*), Section IV-B (*Solution Methodology*),
Section IV-C1 (*Optimal Secure Decoding Order*, Lemma 1), and the optimization problem
reformulations $\mathcal{P}_1, \mathcal{P}_{1a}, \mathcal{P}_{1b}, \mathcal{P}_{1c}$
in Section IV-C2 of Sapna Thapar, Deepak Mishra, and Ravikant Saini, *Secure Transmission in
NOMA-enabled Industrial IoT with Resource-Constrained Untrusted Devices*, `arXiv:2308.08800v1`
(`R1.tex`).

## Main declarations

* `InformationTheory.NOMA.ProblemP1Feasible`, `InformationTheory.NOMA.IsProblemP1Optimal`:
  joint feasibility and global optimality for the max-min secrecy fairness problem $\mathcal{P}_1$
  over `secureDecodingOrders` ($\mathbb{S} = \{\mathbf{D}_2, \mathbf{D}_4\}$) and power allocation
  `α`.
* `InformationTheory.NOMA.sinr_d4_le_d2_u1`, `InformationTheory.NOMA.sinr_d2_01_eq_d4_01`,
  `InformationTheory.NOMA.sinr_d2_11_eq_d4_11`, `InformationTheory.NOMA.sinr_d2_le_d4_u2`:
  device-by-device SINR comparisons between decoding orders $\mathbf{D}_2$ and $\mathbf{D}_4$.
* `InformationTheory.NOMA.secrecyRate_d4_le_d2`, `InformationTheory.NOMA.minSecrecyRate_d4_le_d2`,
  `InformationTheory.NOMA.minSecrecyRate_le_d2`,
  `InformationTheory.NOMA.problemP1Feasible_d2_of_isJointlySecure`,
  `InformationTheory.NOMA.optimal_secure_decoding_order`,
  `InformationTheory.NOMA.isProblemP1Optimal_d2_of_exists`:
  proof that $\mathbf{D}_2$ dominates $\mathbf{D}_4$ in each device's secrecy rate and achieves the
  maximum minimum secrecy rate across all four decoding orders in $\mathbb{D}$.
* `InformationTheory.NOMA.ProblemP1aFeasible`, `InformationTheory.NOMA.IsProblemP1aOptimal`,
  `InformationTheory.NOMA.isProblemP1Optimal_d2_iff_p1a`:
  reduced single-variable optimization problem $\mathcal{P}_{1a}$ fixing $\mathbf{D}_2$.
* `InformationTheory.NOMA.ProblemP1bFeasible`, `InformationTheory.NOMA.IsProblemP1bOptimal`,
  `InformationTheory.NOMA.problemP1bFeasible_iff_p1a`,
  `InformationTheory.NOMA.isProblemP1bOptimal_iff_p1a`:
  explicit open-interval power allocation reformulation $\mathcal{P}_{1b}$ and its equivalence
  with $\mathcal{P}_{1a}$.
* `InformationTheory.NOMA.ProblemP1cFeasible`, `InformationTheory.NOMA.IsProblemP1cOptimal`,
  `InformationTheory.NOMA.isProblemP1cOptimal_iff`,
  `InformationTheory.NOMA.isProblemP1Optimal_d2_iff_p1c`:
  epigraph reformulation $\mathcal{P}_{1c}$ introducing auxiliary variable $x_c$ and its
  equivalence with $\mathcal{P}_{1b}$ and $\mathcal{P}_1$.

## Source correspondence

* Section IV-A (lines 252–259, problem $\mathcal{P}_1$): `ProblemP1Feasible`, `IsProblemP1Optimal`.
* Section IV-B and Section IV-C1, Lemma `\label{optimal_secure_decoding_order}` (lines 260–277):
  `sinr_d4_le_d2_u1`, `sinr_d2_01_eq_d4_01`, `sinr_d2_11_eq_d4_11`, `sinr_d2_le_d4_u2`,
  `secrecyRate_d4_le_d2`, `minSecrecyRate_d4_le_d2`, `minSecrecyRate_le_d2`,
  `problemP1Feasible_d2_of_isJointlySecure`, `optimal_secure_decoding_order`,
  `isProblemP1Optimal_d2_of_exists`.
* Section IV-C2, problems $\mathcal{P}_{1a}, \mathcal{P}_{1b}, \mathcal{P}_{1c}$ up to
  `\label{problem_re_formulation}` (lines 279–300): `ProblemP1aFeasible`, `IsProblemP1aOptimal`,
  `isProblemP1Optimal_d2_iff_p1a`, `ProblemP1bFeasible`, `IsProblemP1bOptimal`,
  `problemP1bFeasible_iff_p1a`, `isProblemP1bOptimal_iff_p1a`, `ProblemP1cFeasible`,
  `IsProblemP1cOptimal`, `isProblemP1cOptimal_iff`, `isProblemP1Optimal_d2_iff_p1c`.

## Formalization Notes

None.
-/

@[expose] public section

namespace InformationTheory.NOMA

/-! ### Problem $\mathcal{P}_1$ Formulation -/

/-- Feasibility predicate for the joint secrecy fairness optimization problem $\mathcal{P}_1$:
`D ∈ secureDecodingOrders` and `(D, α)` satisfies `IsJointlySecure`. -/
def ProblemP1Feasible (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (α : ℝ) : Prop :=
  D ∈ secureDecodingOrders ∧ IsJointlySecure g ρt α β D

/-- Definitional equation for `ProblemP1Feasible`. -/
theorem problemP1Feasible_def (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (α : ℝ) :
    ProblemP1Feasible g ρt β D α =
      (D ∈ secureDecodingOrders ∧ IsJointlySecure g ρt α β D) := rfl

/-- Characterization of `ProblemP1Feasible` via membership in `secureDecodingOrders` and
`IsJointlySecure`. -/
@[simp, grind =]
theorem problemP1Feasible_iff (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (α : ℝ) :
    ProblemP1Feasible g ρt β D α ↔
      D ∈ secureDecodingOrders ∧ IsJointlySecure g ρt α β D :=
  Iff.rfl

/-- Global optimality predicate for the joint secrecy fairness optimization problem
$\mathcal{P}_1$: `(D, α)` is $\mathcal{P}_1$-feasible and maximizes `minSecrecyRate` over all
$\mathcal{P}_1$-feasible pairs `(D', α')`. -/
def IsProblemP1Optimal (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (α : ℝ) : Prop :=
  ProblemP1Feasible g ρt β D α ∧
    ∀ D' α', ProblemP1Feasible g ρt β D' α' →
      minSecrecyRate g ρt α' β D' ≤ minSecrecyRate g ρt α β D

/-- Definitional equation for `IsProblemP1Optimal`. -/
theorem isProblemP1Optimal_def (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (α : ℝ) :
    IsProblemP1Optimal g ρt β D α =
      (ProblemP1Feasible g ρt β D α ∧
        ∀ D' α', ProblemP1Feasible g ρt β D' α' →
          minSecrecyRate g ρt α' β D' ≤ minSecrecyRate g ρt α β D) := rfl

/-- Characterization of `IsProblemP1Optimal` via `ProblemP1Feasible` and objective dominance. -/
@[simp, grind =]
theorem isProblemP1Optimal_iff (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (D : DecodingOrder) (α : ℝ) :
    IsProblemP1Optimal g ρt β D α ↔
      ProblemP1Feasible g ρt β D α ∧
        ∀ D' α', ProblemP1Feasible g ρt β D' α' →
          minSecrecyRate g ρt α' β D' ≤ minSecrecyRate g ρt α β D :=
  Iff.rfl

/-! ### Optimal Secure Decoding Order (Lemma 1) -/

private lemma sinr_le_sinr_of_interf_le {g : Fin 2 → ℝ} {m : Fin 2} (hgm : 0 ≤ g m)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} {D₁ D₂ : DecodingOrder} {n : Fin 2}
    (hI2 : 0 ≤ interfPowerCoeff α β D₂ n m)
    (hI : interfPowerCoeff α β D₂ n m ≤ interfPowerCoeff α β D₁ n m) :
    sinr g ρt α β D₁ n m ≤ sinr g ρt α β D₂ n m := by
  rw [sinr_def, sinr_def]
  have hnum : 0 ≤ sigPowerCoeff α n * g m :=
    mul_nonneg (sigPowerCoeff_nonneg hα0 hα1 n) hgm
  have hden2 : 0 < interfPowerCoeff α β D₂ n m * g m + 1 / ρt :=
    add_pos_of_nonneg_of_pos (mul_nonneg hI2 hgm) (one_div_pos.mpr hρ)
  have hmul : interfPowerCoeff α β D₂ n m * g m ≤ interfPowerCoeff α β D₁ n m * g m :=
    mul_le_mul_of_nonneg_right hI hgm
  exact div_le_div_of_nonneg_left hnum hden2 (by linarith)

/-- Legitimate SINR comparison at device $U_1$ (`0`) between $\mathbf{D}_4$ and $\mathbf{D}_2$:
$\Gamma^{[4]}_{11} \le \Gamma^{[2]}_{11}$ whenever `0 ≤ g 0`, `0 ≤ g 1`, `0 < ρt`, `0 ≤ α ≤ 1`, and
`∀ i j, 0 ≤ β i j ∧ β i j ≤ 1`. -/
theorem sinr_d4_le_d2_u1 {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (_hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) :
    sinr g ρt α β decodingOrderFour 0 0 ≤ sinr g ρt α β decodingOrderTwo 0 0 := by
  refine sinr_le_sinr_of_interf_le hg0 hρ hα0 hα1 ?_ ?_
  · simp only [interfPowerCoeff_d2_00]
    exact mul_nonneg (sub_nonneg.mpr hα1) (hβ 1 0).1
  · simp only [interfPowerCoeff_d2_00, interfPowerCoeff_d4_00]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hα1) (hβ 1 0).2

/-- Eavesdropping SINR equality when device $U_2$ (`1`) decodes $U_1$ (`0`) under $\mathbf{D}_2$
and $\mathbf{D}_4$: $\Gamma^{[2]}_{12} = \Gamma^{[4]}_{12}$. -/
theorem sinr_d2_01_eq_d4_01 (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    sinr g ρt α β decodingOrderTwo 0 1 = sinr g ρt α β decodingOrderFour 0 1 := by
  simp only [sinr_def, interfPowerCoeff_d2_01, interfPowerCoeff_d4_01]

/-- Legitimate SINR equality when device $U_2$ (`1`) decodes its own signal under $\mathbf{D}_2$
and $\mathbf{D}_4$: $\Gamma^{[2]}_{22} = \Gamma^{[4]}_{22}$. -/
theorem sinr_d2_11_eq_d4_11 (g : Fin 2 → ℝ) (ρt α : ℝ) (β : Fin 2 → Fin 2 → ℝ) :
    sinr g ρt α β decodingOrderTwo 1 1 = sinr g ρt α β decodingOrderFour 1 1 := by
  simp only [sinr_def, interfPowerCoeff_d2_11, interfPowerCoeff_d4_11]

/-- Eavesdropping SINR comparison when device $U_1$ (`0`) decodes $U_2$ (`1`) between
$\mathbf{D}_2$ and $\mathbf{D}_4$: $\Gamma^{[2]}_{21} \le \Gamma^{[4]}_{21}$ whenever `0 ≤ g 0`,
`0 ≤ g 1`, `0 < ρt`, `0 ≤ α ≤ 1`, and `∀ i j, 0 ≤ β i j ∧ β i j ≤ 1`. -/
theorem sinr_d2_le_d4_u2 {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (_hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) :
    sinr g ρt α β decodingOrderTwo 1 0 ≤ sinr g ρt α β decodingOrderFour 1 0 := by
  refine sinr_le_sinr_of_interf_le hg0 hρ hα0 hα1 ?_ ?_
  · simp only [interfPowerCoeff_d4_10]
    exact mul_nonneg hα0 (hβ 0 0).1
  · simp only [interfPowerCoeff_d4_10, interfPowerCoeff_d2_10]
    exact mul_le_of_le_one_right hα0 (hβ 0 0).2

/-- Secrecy rate dominance of $\mathbf{D}_2$ over $\mathbf{D}_4$ for each device `n : Fin 2`:
$R^{[4]}_{sn} \le R^{[2]}_{sn}$ whenever `0 ≤ g 0`, `0 ≤ g 1`, `0 < ρt`, `0 ≤ α ≤ 1`, and
`∀ i j, 0 ≤ β i j ∧ β i j ≤ 1`. -/
theorem secrecyRate_d4_le_d2 {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) (n : Fin 2) :
    secrecyRate g ρt α β decodingOrderFour n ≤
      secrecyRate g ρt α β decodingOrderTwo n := by
  have hg : ∀ m : Fin 2, 0 ≤ g m := fun m ↦ by fin_cases m <;> assumption
  have hβ0 : ∀ i j, 0 ≤ β i j := fun i j ↦ (hβ i j).1
  refine secrecyRate_le_secrecyRate_of_sinr hg hρ hα0 hα1 hβ0 ?_ ?_
  · fin_cases n <;> dsimp
    · exact sinr_d4_le_d2_u1 hg0 hg1 hρ hα0 hα1 hβ
    · exact (sinr_d2_11_eq_d4_11 g ρt α β).symm.le
  · fin_cases n <;> dsimp
    · exact (sinr_d2_01_eq_d4_01 g ρt α β).le
    · exact sinr_d2_le_d4_u2 hg0 hg1 hρ hα0 hα1 hβ

/-- Minimum secrecy rate dominance of $\mathbf{D}_2$ over $\mathbf{D}_4$:
$\min\{R^{[4]}_{s1}, R^{[4]}_{s2}\} \le \min\{R^{[2]}_{s1}, R^{[2]}_{s2}\}$. -/
theorem minSecrecyRate_d4_le_d2 {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) :
    minSecrecyRate g ρt α β decodingOrderFour ≤
      minSecrecyRate g ρt α β decodingOrderTwo :=
  minSecrecyRate_le_minSecrecyRate_of_le
    (secrecyRate_d4_le_d2 hg0 hg1 hρ hα0 hα1 hβ 0)
    (secrecyRate_d4_le_d2 hg0 hg1 hρ hα0 hα1 hβ 1)

private lemma u2_sinr_ratio_le {g0 g1 ρt α b : ℝ} (hg1 : 0 ≤ g1) (hg : g1 ≤ g0)
    (hρ : 0 < ρt) (hα1 : α ≤ 1) (hb0 : 0 ≤ b) (hbα : b ≤ α) :
    ((1 - α) * g1) / (α * g1 + 1 / ρt) ≤ ((1 - α) * g0) / (b * g0 + 1 / ρt) := by
  have hg0 : 0 ≤ g0 := le_trans hg1 hg
  have hα0 : 0 ≤ α := le_trans hb0 hbα
  have hinv : 0 < 1 / ρt := one_div_pos.mpr hρ
  have hd1 : 0 < α * g1 + 1 / ρt := add_pos_of_nonneg_of_pos (mul_nonneg hα0 hg1) hinv
  have hd0 : 0 < b * g0 + 1 / ρt := add_pos_of_nonneg_of_pos (mul_nonneg hb0 hg0) hinv
  rw [div_le_div_iff₀ hd1 hd0]
  have hdiff :
      0 ≤ (1 - α) * ((α - b) * g0 * g1 + (g0 - g1) * (1 / ρt)) := by
    have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
    have h2 : 0 ≤ α - b := sub_nonneg.mpr hbα
    have h3 : 0 ≤ g0 - g1 := sub_nonneg.mpr hg
    positivity
  linarith

/-- Global decoding order dominance across all four decoding orders in $\mathbb{D}$:
for every `D : DecodingOrder`,
`minSecrecyRate g ρt α β D ≤ minSecrecyRate g ρt α β decodingOrderTwo`
when `0 < g 1`, `g 1 < g 0`, `0 < ρt`, `0 ≤ α ≤ 1`, and `∀ i j, 0 ≤ β i j ∧ β i j ≤ 1`. -/
theorem minSecrecyRate_le_d2 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1)
    (D : DecodingOrder) :
    minSecrecyRate g ρt α β D ≤ minSecrecyRate g ρt α β decodingOrderTwo := by
  have hg0 : 0 ≤ g 0 := (hg1.trans hg).le
  have hg_all : ∀ m : Fin 2, 0 ≤ g m := fun m ↦ by fin_cases m <;> simp [hg0, hg1.le]
  have hβ0 : ∀ i j, 0 ≤ β i j := fun i j ↦ (hβ i j).1
  rcases decodingOrder_cases D with rfl | rfl | rfl | rfl
  · have hsinr :
        sinr g ρt α β decodingOrderOne 1 1 ≤
          sinr g ρt α β decodingOrderOne 1 (otherDevice 1) := by
      rw [otherDevice_one, sinr_def, sinr_def]
      simp only [sigPowerCoeff_one, interfPowerCoeff_d1_11, interfPowerCoeff_d1_10]
      exact u2_sinr_ratio_le hg1.le hg.le hρ hα1 hα0 le_rfl
    have hs1 : secrecyRate g ρt α β decodingOrderOne 1 = 0 :=
      secrecyRate_eq_zero_of_sinr_le hg_all hρ hα0 hα1 hβ0 hsinr
    have hmin : minSecrecyRate g ρt α β decodingOrderOne ≤ 0 := by
      simpa [hs1] using minSecrecyRate_le g ρt α β decodingOrderOne 1
    exact le_trans hmin (minSecrecyRate_nonneg g ρt α β decodingOrderTwo)
  · exact le_rfl
  · have hsinr :
        sinr g ρt α β decodingOrderThree 1 1 ≤
          sinr g ρt α β decodingOrderThree 1 (otherDevice 1) := by
      rw [otherDevice_one, sinr_def, sinr_def]
      simp only [sigPowerCoeff_one, interfPowerCoeff_d3_11, interfPowerCoeff_d3_10]
      exact u2_sinr_ratio_le hg1.le hg.le hρ hα1 (mul_nonneg hα0 (hβ 0 0).1)
        (mul_le_of_le_one_right hα0 (hβ 0 0).2)
    have hs1 : secrecyRate g ρt α β decodingOrderThree 1 = 0 :=
      secrecyRate_eq_zero_of_sinr_le hg_all hρ hα0 hα1 hβ0 hsinr
    have hmin : minSecrecyRate g ρt α β decodingOrderThree ≤ 0 := by
      simpa [hs1] using minSecrecyRate_le g ρt α β decodingOrderThree 1
    exact le_trans hmin (minSecrecyRate_nonneg g ρt α β decodingOrderTwo)
  · exact minSecrecyRate_d4_le_d2 hg0 hg1.le hρ hα0 hα1 hβ

/-- If any decoding order `D : DecodingOrder` achieves joint security at power allocation `α`,
then `(decodingOrderTwo, α)` is feasible for $\mathcal{P}_1$. -/
theorem problemP1Feasible_d2_of_isJointlySecure {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ}
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1)
    {D : DecodingOrder} (hD : IsJointlySecure g ρt α β D) :
    ProblemP1Feasible g ρt β decodingOrderTwo α := by
  rw [isJointlySecure_iff_minSecrecyRate_pos] at hD
  rcases hD with ⟨⟨hα0, hα1⟩, hmin_pos⟩
  have hmin_le :
      minSecrecyRate g ρt α β D ≤ minSecrecyRate g ρt α β decodingOrderTwo :=
    minSecrecyRate_le_d2 hg1 hg hρ hα0 hα1 hβ D
  have hd2_sec : IsJointlySecure g ρt α β decodingOrderTwo :=
    (isJointlySecure_iff_minSecrecyRate_pos g ρt α β decodingOrderTwo).mpr
      ⟨⟨hα0, hα1⟩, lt_of_lt_of_le hmin_pos hmin_le⟩
  exact ⟨by simp, hd2_sec⟩

/-- Optimal secure decoding order theorem (Lemma 1): for any $\mathcal{P}_1$-feasible pair
`(D, α)`, the pair `(decodingOrderTwo, α)` is also $\mathcal{P}_1$-feasible and achieves at
least as large a minimum secrecy rate. -/
theorem optimal_secure_decoding_order {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) {D : DecodingOrder} {α : ℝ}
    (hfeas : ProblemP1Feasible g ρt β D α) :
    ProblemP1Feasible g ρt β decodingOrderTwo α ∧
      minSecrecyRate g ρt α β D ≤ minSecrecyRate g ρt α β decodingOrderTwo := by
  rcases hfeas with ⟨hD_mem, hD_sec⟩
  rcases (isJointlySecure_iff g ρt α β D).mp hD_sec with ⟨⟨hα0, hα1⟩, hs0, hs1⟩
  rcases (mem_secureDecodingOrders D).mp hD_mem with rfl | rfl
  · exact ⟨⟨hD_mem, hD_sec⟩, le_rfl⟩
  · have hs0' : 0 < secrecyRate g ρt α β decodingOrderTwo 0 :=
      lt_of_lt_of_le hs0 (secrecyRate_d4_le_d2 hg0 hg1 hρ hα0 hα1 hβ 0)
    have hs1' : 0 < secrecyRate g ρt α β decodingOrderTwo 1 :=
      lt_of_lt_of_le hs1 (secrecyRate_d4_le_d2 hg0 hg1 hρ hα0 hα1 hβ 1)
    have hd2_sec : IsJointlySecure g ρt α β decodingOrderTwo :=
      (isJointlySecure_iff g ρt α β decodingOrderTwo).mpr ⟨⟨hα0, hα1⟩, hs0', hs1'⟩
    exact ⟨⟨by simp, hd2_sec⟩, minSecrecyRate_d4_le_d2 hg0 hg1 hρ hα0 hα1 hβ⟩

/-- If `(D, α)` is globally optimal for $\mathcal{P}_1$, then `(decodingOrderTwo, α)` is also
globally optimal for $\mathcal{P}_1$. -/
theorem isProblemP1Optimal_d2_of_exists {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) {D : DecodingOrder} {α : ℝ}
    (hopt : IsProblemP1Optimal g ρt β D α) :
    IsProblemP1Optimal g ρt β decodingOrderTwo α := by
  rcases hopt with ⟨hfeas, hmax⟩
  obtain ⟨hfeas2, hle⟩ := optimal_secure_decoding_order hg0 hg1 hρ hβ hfeas
  exact ⟨hfeas2, fun D' α' hfeas' ↦ le_trans (hmax D' α' hfeas') hle⟩

/-! ### Problem Reformulations $\mathcal{P}_{1a}, \mathcal{P}_{1b}, \mathcal{P}_{1c}$ -/

/-- Feasibility predicate for the reduced power-allocation problem $\mathcal{P}_{1a}$ with
decoding order fixed to $\mathbf{D}_2$: `IsJointlySecure g ρt α β decodingOrderTwo`. -/
def ProblemP1aFeasible (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) : Prop :=
  IsJointlySecure g ρt α β decodingOrderTwo

/-- Definitional equation for `ProblemP1aFeasible`. -/
theorem problemP1aFeasible_def (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) :
    ProblemP1aFeasible g ρt β α = IsJointlySecure g ρt α β decodingOrderTwo := rfl

/-- Characterization of `ProblemP1aFeasible` via `IsJointlySecure`. -/
@[simp, grind =]
theorem problemP1aFeasible_iff (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) :
    ProblemP1aFeasible g ρt β α ↔ IsJointlySecure g ρt α β decodingOrderTwo :=
  Iff.rfl

/-- Global optimality predicate for the reduced power-allocation problem $\mathcal{P}_{1a}$:
`α` is $\mathcal{P}_{1a}$-feasible and maximizes `minSecrecyRate g ρt · β decodingOrderTwo`. -/
def IsProblemP1aOptimal (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) : Prop :=
  ProblemP1aFeasible g ρt β α ∧
    ∀ α', ProblemP1aFeasible g ρt β α' →
      minSecrecyRate g ρt α' β decodingOrderTwo ≤ minSecrecyRate g ρt α β decodingOrderTwo

/-- Definitional equation for `IsProblemP1aOptimal`. -/
theorem isProblemP1aOptimal_def (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) :
    IsProblemP1aOptimal g ρt β α =
      (ProblemP1aFeasible g ρt β α ∧
        ∀ α', ProblemP1aFeasible g ρt β α' →
          minSecrecyRate g ρt α' β decodingOrderTwo ≤
            minSecrecyRate g ρt α β decodingOrderTwo) := rfl

/-- Characterization of `IsProblemP1aOptimal` via `ProblemP1aFeasible` and objective
dominance. -/
@[simp, grind =]
theorem isProblemP1aOptimal_iff (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) :
    IsProblemP1aOptimal g ρt β α ↔
      ProblemP1aFeasible g ρt β α ∧
        ∀ α', ProblemP1aFeasible g ρt β α' →
          minSecrecyRate g ρt α' β decodingOrderTwo ≤
            minSecrecyRate g ρt α β decodingOrderTwo :=
  Iff.rfl

/-- Equivalence between optimality of `(decodingOrderTwo, α)` in $\mathcal{P}_1$ and optimality
of `α` in $\mathcal{P}_{1a}$. -/
theorem isProblemP1Optimal_d2_iff_p1a {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) (α : ℝ) :
    IsProblemP1Optimal g ρt β decodingOrderTwo α ↔ IsProblemP1aOptimal g ρt β α := by
  constructor
  · rintro ⟨⟨_, hsec⟩, hmax⟩
    exact ⟨hsec, fun α' hsec' ↦ hmax decodingOrderTwo α' ⟨by simp, hsec'⟩⟩
  · rintro ⟨hsec, hmax⟩
    refine ⟨⟨by simp, hsec⟩, fun D' α' hfeas' ↦ ?_⟩
    obtain ⟨⟨_, hsec'⟩, hle⟩ := optimal_secure_decoding_order hg0 hg1 hρ hβ hfeas'
    exact le_trans hle (hmax α' hsec')

/-- Explicit open-interval power allocation constraint $\mathcal{C}_6$ for reformulation
$\mathcal{P}_{1b}$: $\frac{g_0 - g_1}{g_0 g_1 \rho_t (1 - \beta_{12})} < \alpha < 1$. -/
def ProblemP1bFeasible (g : Fin 2 → ℝ) (ρt β12 α : ℝ) : Prop :=
  (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β12)) < α ∧ α < 1

/-- Definitional equation for `ProblemP1bFeasible`. -/
theorem problemP1bFeasible_def (g : Fin 2 → ℝ) (ρt β12 α : ℝ) :
    ProblemP1bFeasible g ρt β12 α =
      ((g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β12)) < α ∧ α < 1) := rfl

/-- Characterization of `ProblemP1bFeasible` as the open interval bound $\mathcal{C}_6$. -/
@[simp, grind =]
theorem problemP1bFeasible_iff (g : Fin 2 → ℝ) (ρt β12 α : ℝ) :
    ProblemP1bFeasible g ρt β12 α ↔
      (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β12)) < α ∧ α < 1 :=
  Iff.rfl

/-- Global optimality predicate for the open-interval power-allocation problem $\mathcal{P}_{1b}$:
`ProblemP1bFeasible g ρt (β 0 1) α` and `α` maximizes
`minSecrecyRate g ρt · β decodingOrderTwo`. -/
def IsProblemP1bOptimal (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) : Prop :=
  ProblemP1bFeasible g ρt (β 0 1) α ∧
    ∀ α', ProblemP1bFeasible g ρt (β 0 1) α' →
      minSecrecyRate g ρt α' β decodingOrderTwo ≤ minSecrecyRate g ρt α β decodingOrderTwo

/-- Definitional equation for `IsProblemP1bOptimal`. -/
theorem isProblemP1bOptimal_def (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) :
    IsProblemP1bOptimal g ρt β α =
      (ProblemP1bFeasible g ρt (β 0 1) α ∧
        ∀ α', ProblemP1bFeasible g ρt (β 0 1) α' →
          minSecrecyRate g ρt α' β decodingOrderTwo ≤
            minSecrecyRate g ρt α β decodingOrderTwo) := rfl

/-- Characterization of `IsProblemP1bOptimal` via `ProblemP1bFeasible` and objective
dominance. -/
@[simp, grind =]
theorem isProblemP1bOptimal_iff (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ) (α : ℝ) :
    IsProblemP1bOptimal g ρt β α ↔
      ProblemP1bFeasible g ρt (β 0 1) α ∧
        ∀ α', ProblemP1bFeasible g ρt (β 0 1) α' →
          minSecrecyRate g ρt α' β decodingOrderTwo ≤
            minSecrecyRate g ρt α β decodingOrderTwo :=
  Iff.rfl

private lemma sinr_d2_nonneg_of_bounds {g : Fin 2 → ℝ} (hg0 : 0 ≤ g 0) (hg1 : 0 ≤ g 1)
    {ρt : ℝ} (hρ : 0 < ρt) {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ01 : 0 ≤ β 0 1) (hβ10 : 0 ≤ β 1 0) (n m : Fin 2) :
    0 ≤ sinr g ρt α β decodingOrderTwo n m := by
  have h1 : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  fin_cases n <;> fin_cases m <;> dsimp
  · simp only [sinr_def, sigPowerCoeff_zero, interfPowerCoeff_d2_00]
    positivity
  · simp only [sinr_def, sigPowerCoeff_zero, interfPowerCoeff_d2_01]
    positivity
  · simp only [sinr_def, sigPowerCoeff_one, interfPowerCoeff_d2_10]
    positivity
  · simp only [sinr_def, sigPowerCoeff_one, interfPowerCoeff_d2_11]
    positivity

/-- Equivalence of feasible power allocations between $\mathcal{P}_{1b}$ and $\mathcal{P}_{1a}$
under `0 < g 1 < g 0`, `0 < ρt`, `0 ≤ β 0 1 < 1`, and `0 ≤ β 1 0 ≤ 1`. -/
theorem problemP1bFeasible_iff_p1a {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ01_nonneg : 0 ≤ β 0 1) (hβ01_lt : β 0 1 < 1)
    (hβ10_nonneg : 0 ≤ β 1 0) (hβ10_le : β 1 0 ≤ 1) (α : ℝ) :
    ProblemP1bFeasible g ρt (β 0 1) α ↔ ProblemP1aFeasible g ρt β α := by
  have hg0 : 0 < g 0 := hg1.trans hg
  have hinv : 0 < 1 / ρt := one_div_pos.mpr hρ
  have hdenK : 0 < g 0 * g 1 * ρt * (1 - β 0 1) := by
    have h1 : 0 < 1 - β 0 1 := sub_pos.mpr hβ01_lt
    positivity
  rw [problemP1bFeasible_iff, problemP1aFeasible_iff, isJointlySecure_iff]
  constructor
  · rintro ⟨hlow, hhigh⟩
    have hlow_pos : 0 < (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 0 1)) :=
      div_pos (sub_pos.mpr hg) hdenK
    have hα0 : 0 < α := lt_trans hlow_pos hlow
    have h1α : 0 < 1 - α := sub_pos.mpr hhigh
    have hs0 : 0 < secrecyRate g ρt α β decodingOrderTwo 0 := by
      rw [secrecyRate_pos_iff, otherDevice_zero, dataRate_lt_dataRate_iff_of_nonneg
        (sinr_d2_nonneg_of_bounds hg0.le hg1.le hρ hα0.le hhigh.le hβ01_nonneg hβ10_nonneg 0 1)
        (sinr_d2_nonneg_of_bounds hg0.le hg1.le hρ hα0.le hhigh.le hβ01_nonneg hβ10_nonneg 0 0)]
      rw [sinr_def, sinr_def]
      simp only [sigPowerCoeff_zero, interfPowerCoeff_d2_01, interfPowerCoeff_d2_00]
      have hd01 : 0 < (1 - α) * g 1 + 1 / ρt := by positivity
      have hd00 : 0 < (1 - α) * β 1 0 * g 0 + 1 / ρt := by positivity
      rw [div_lt_div_iff₀ hd01 hd00]
      have hdiff :
          0 < α * (1 - α) * g 0 * g 1 * (1 - β 1 0) + α * (g 0 - g 1) * (1 / ρt) := by
        have ht1 : 0 ≤ α * (1 - α) * g 0 * g 1 * (1 - β 1 0) := by
          have h1 : 0 ≤ 1 - β 1 0 := sub_nonneg.mpr hβ10_le
          positivity
        have ht2 : 0 < α * (g 0 - g 1) * (1 / ρt) := by
          have h1 : 0 < g 0 - g 1 := sub_pos.mpr hg
          positivity
        exact add_pos_of_nonneg_of_pos ht1 ht2
      linarith
    have hs1 : 0 < secrecyRate g ρt α β decodingOrderTwo 1 := by
      rw [secrecyRate_pos_iff, otherDevice_one, dataRate_lt_dataRate_iff_of_nonneg
        (sinr_d2_nonneg_of_bounds hg0.le hg1.le hρ hα0.le hhigh.le hβ01_nonneg hβ10_nonneg 1 0)
        (sinr_d2_nonneg_of_bounds hg0.le hg1.le hρ hα0.le hhigh.le hβ01_nonneg hβ10_nonneg 1 1)]
      rw [sinr_def, sinr_def]
      simp only [sigPowerCoeff_one, interfPowerCoeff_d2_10, interfPowerCoeff_d2_11]
      have hd10 : 0 < α * g 0 + 1 / ρt := by positivity
      have hd11 : 0 < α * β 0 1 * g 1 + 1 / ρt := by positivity
      rw [div_lt_div_iff₀ hd10 hd11]
      have hmul : (g 0 - g 1) * (1 / ρt) < α * g 0 * g 1 * (1 - β 0 1) := by
        have h' : g 0 - g 1 < α * (g 0 * g 1 * ρt * (1 - β 0 1)) :=
          (div_lt_iff₀ hdenK).mp hlow
        rw [← div_eq_mul_one_div, div_lt_iff₀ hρ]
        linarith
      have hprod :
          0 < (1 - α) * (α * g 0 * g 1 * (1 - β 0 1) - (g 0 - g 1) * (1 / ρt)) :=
        mul_pos h1α (sub_pos.mpr hmul)
      have hid :
          (1 - α) * g 1 * (α * g 0 + 1 / ρt) - (1 - α) * g 0 * (α * β 0 1 * g 1 + 1 / ρt) =
            (1 - α) * (α * g 0 * g 1 * (1 - β 0 1) - (g 0 - g 1) * (1 / ρt)) := by
        ring
      linarith
    exact ⟨⟨hα0.le, hhigh.le⟩, hs0, hs1⟩
  · rintro ⟨⟨hα0, hα1⟩, _, hs1⟩
    rw [secrecyRate_pos_iff, otherDevice_one, dataRate_lt_dataRate_iff_of_nonneg
      (sinr_d2_nonneg_of_bounds hg0.le hg1.le hρ hα0 hα1 hβ01_nonneg hβ10_nonneg 1 0)
      (sinr_d2_nonneg_of_bounds hg0.le hg1.le hρ hα0 hα1 hβ01_nonneg hβ10_nonneg 1 1)] at hs1
    rw [sinr_def, sinr_def] at hs1
    simp only [sigPowerCoeff_one, interfPowerCoeff_d2_10, interfPowerCoeff_d2_11] at hs1
    have hα_ne_one : α ≠ 1 := by
      rintro rfl
      simp at hs1
    have hhigh : α < 1 := lt_of_le_of_ne hα1 hα_ne_one
    have h1α : 0 < 1 - α := sub_pos.mpr hhigh
    have hd10 : 0 < α * g 0 + 1 / ρt := by positivity
    have hd11 : 0 < α * β 0 1 * g 1 + 1 / ρt := by positivity
    rw [div_lt_div_iff₀ hd10 hd11] at hs1
    have hcancel :
        g 0 * (α * β 0 1 * g 1 + 1 / ρt) < g 1 * (α * g 0 + 1 / ρt) := by
      nlinarith
    have hbound : g 0 - g 1 < α * (g 0 * g 1 * ρt * (1 - β 0 1)) := by
      have h1 : (g 0 - g 1) * (1 / ρt) < α * g 0 * g 1 * (1 - β 0 1) := by linarith
      have h2 : ((g 0 - g 1) * (1 / ρt)) * ρt < (α * g 0 * g 1 * (1 - β 0 1)) * ρt :=
        mul_lt_mul_of_pos_right h1 hρ
      have h3 : (g 0 - g 1) * (1 / ρt) * ρt = g 0 - g 1 := by
        rw [mul_assoc, one_div_mul_cancel hρ.ne', mul_one]
      linarith
    exact ⟨(div_lt_iff₀ hdenK).mpr hbound, hhigh⟩

/-- Equivalence of global optimality between $\mathcal{P}_{1b}$ and $\mathcal{P}_{1a}$ under
`0 < g 1 < g 0`, `0 < ρt`, `0 ≤ β 0 1 < 1`, and `0 ≤ β 1 0 ≤ 1`. -/
theorem isProblemP1bOptimal_iff_p1a {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ01_nonneg : 0 ≤ β 0 1) (hβ01_lt : β 0 1 < 1)
    (hβ10_nonneg : 0 ≤ β 1 0) (hβ10_le : β 1 0 ≤ 1) (α : ℝ) :
    IsProblemP1bOptimal g ρt β α ↔ IsProblemP1aOptimal g ρt β α := by
  have hiff : ∀ x, ProblemP1bFeasible g ρt (β 0 1) x ↔ ProblemP1aFeasible g ρt β x :=
    problemP1bFeasible_iff_p1a hg1 hg hρ hβ01_nonneg hβ01_lt hβ10_nonneg hβ10_le
  simp only [isProblemP1bOptimal_iff, isProblemP1aOptimal_iff, hiff]

/-- Feasibility predicate for the epigraph reformulation $\mathcal{P}_{1c}$:
`ProblemP1bFeasible g ρt (β 0 1) α` together with epigraph bounds
`xc ≤ secrecyRate g ρt α β decodingOrderTwo 0` and
`xc ≤ secrecyRate g ρt α β decodingOrderTwo 1`. -/
def ProblemP1cFeasible (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (α xc : ℝ) : Prop :=
  ProblemP1bFeasible g ρt (β 0 1) α ∧
    xc ≤ secrecyRate g ρt α β decodingOrderTwo 0 ∧
    xc ≤ secrecyRate g ρt α β decodingOrderTwo 1

/-- Definitional equation for `ProblemP1cFeasible`. -/
theorem problemP1cFeasible_def (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (α xc : ℝ) :
    ProblemP1cFeasible g ρt β α xc =
      (ProblemP1bFeasible g ρt (β 0 1) α ∧
        xc ≤ secrecyRate g ρt α β decodingOrderTwo 0 ∧
        xc ≤ secrecyRate g ρt α β decodingOrderTwo 1) := rfl

/-- Characterization of `ProblemP1cFeasible` via `ProblemP1bFeasible` and epigraph bounds. -/
@[simp, grind =]
theorem problemP1cFeasible_iff (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (α xc : ℝ) :
    ProblemP1cFeasible g ρt β α xc ↔
      ProblemP1bFeasible g ρt (β 0 1) α ∧
        xc ≤ secrecyRate g ρt α β decodingOrderTwo 0 ∧
        xc ≤ secrecyRate g ρt α β decodingOrderTwo 1 :=
  Iff.rfl

/-- Characterization of `ProblemP1cFeasible` in terms of `minSecrecyRate`:
`ProblemP1cFeasible g ρt β α xc` holds iff `ProblemP1bFeasible g ρt (β 0 1) α` and
`xc ≤ minSecrecyRate g ρt α β decodingOrderTwo`. -/
theorem problemP1cFeasible_iff_minSecrecyRate (g : Fin 2 → ℝ) (ρt : ℝ)
    (β : Fin 2 → Fin 2 → ℝ) (α xc : ℝ) :
    ProblemP1cFeasible g ρt β α xc ↔
      ProblemP1bFeasible g ρt (β 0 1) α ∧
        xc ≤ minSecrecyRate g ρt α β decodingOrderTwo := by
  rw [problemP1cFeasible_iff, minSecrecyRate_def, le_min_iff]

/-- Global optimality predicate for the epigraph reformulation $\mathcal{P}_{1c}$:
`(α, xc)` is $\mathcal{P}_{1c}$-feasible and `xc` maximizes the epigraph variable among all
$\mathcal{P}_{1c}$-feasible pairs `(α', xc')`. -/
def IsProblemP1cOptimal (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (α xc : ℝ) : Prop :=
  ProblemP1cFeasible g ρt β α xc ∧
    ∀ α' xc', ProblemP1cFeasible g ρt β α' xc' → xc' ≤ xc

/-- Definitional equation for `IsProblemP1cOptimal`. -/
theorem isProblemP1cOptimal_def (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (α xc : ℝ) :
    IsProblemP1cOptimal g ρt β α xc =
      (ProblemP1cFeasible g ρt β α xc ∧
        ∀ α' xc', ProblemP1cFeasible g ρt β α' xc' → xc' ≤ xc) := rfl

/-- Definitional characterization of `IsProblemP1cOptimal` via `ProblemP1cFeasible` and
maximality of `xc`. -/
theorem isProblemP1cOptimal_iff_feasible (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (α xc : ℝ) :
    IsProblemP1cOptimal g ρt β α xc ↔
      ProblemP1cFeasible g ρt β α xc ∧
        ∀ α' xc', ProblemP1cFeasible g ρt β α' xc' → xc' ≤ xc :=
  Iff.rfl

/-- Epigraph equivalence between $\mathcal{P}_{1c}$ and $\mathcal{P}_{1b}$:
`(α, xc)` is optimal for $\mathcal{P}_{1c}$ if and only if `α` is optimal for $\mathcal{P}_{1b}$
and `xc = minSecrecyRate g ρt α β decodingOrderTwo`. -/
@[simp, grind =]
theorem isProblemP1cOptimal_iff (g : Fin 2 → ℝ) (ρt : ℝ) (β : Fin 2 → Fin 2 → ℝ)
    (α xc : ℝ) :
    IsProblemP1cOptimal g ρt β α xc ↔
      IsProblemP1bOptimal g ρt β α ∧ xc = minSecrecyRate g ρt α β decodingOrderTwo := by
  rw [isProblemP1cOptimal_iff_feasible, isProblemP1bOptimal_iff]
  simp only [problemP1cFeasible_iff_minSecrecyRate]
  constructor
  · rintro ⟨⟨hfeas, hxc_le⟩, hmax⟩
    have hxc_eq : xc = minSecrecyRate g ρt α β decodingOrderTwo :=
      le_antisymm hxc_le (hmax α _ ⟨hfeas, le_rfl⟩)
    refine ⟨⟨hfeas, fun α' hfeas' ↦ ?_⟩, hxc_eq⟩
    exact hxc_eq ▸ hmax α' _ ⟨hfeas', le_rfl⟩
  · rintro ⟨⟨hfeas, hopt⟩, rfl⟩
    exact ⟨⟨hfeas, le_rfl⟩, fun α' xc' ⟨hfeas', hxc'⟩ ↦ le_trans hxc' (hopt α' hfeas')⟩

/-- End-to-end equivalence between $\mathcal{P}_1$ at $\mathbf{D}_2$ and the epigraph
reformulation $\mathcal{P}_{1c}$. -/
theorem isProblemP1Optimal_d2_iff_p1c {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) (hβ01_lt : β 0 1 < 1) (α xc : ℝ) :
    IsProblemP1Optimal g ρt β decodingOrderTwo α ∧
        xc = minSecrecyRate g ρt α β decodingOrderTwo ↔
      IsProblemP1cOptimal g ρt β α xc := by
  have hg0 : 0 ≤ g 0 := (hg1.trans hg).le
  rw [isProblemP1Optimal_d2_iff_p1a hg0 hg1.le hρ hβ α,
    ← isProblemP1bOptimal_iff_p1a hg1 hg hρ (hβ 0 1).1 hβ01_lt (hβ 1 0).1 (hβ 1 0).2 α,
    isProblemP1cOptimal_iff]

end InformationTheory.NOMA
