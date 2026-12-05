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
# Secure Decoding Orders in Untrusted NOMA IIoT (`arXiv:2308.08800v1`)

Formalization of Section III (*Secure Decoding Orders*), Remarks 2–3, and Appendices A–B of Sapna
Thapar, Deepak Mishra, and Ravikant Saini, *Secure Transmission in NOMA-enabled Industrial IoT with
Resource-Constrained Untrusted Devices*, `arXiv:2308.08800v1`
(`R1.tex`).

We analyze the four canonical two-device SIC decoding orders $\mathbf{D}_1, \mathbf{D}_2,
\mathbf{D}_3, \mathbf{D}_4$ under ordered channel power gains $0 < |h_2|^2 < |h_1|^2$ (`0 < g 1`
and `g 1 < g 0`), positive transmit SNR $\rho_t > 0$, power allocation $\alpha \in [0, 1]$, and
linear residual interference factors $\beta_{ij} \in [0, 1]$.

## Main declarations

* `InformationTheory.NOMA.secrecyRate_d1_u2_eq_zero`,
  `InformationTheory.NOMA.not_isJointlySecure_d1`,
  `InformationTheory.NOMA.isPositiveSecrecy_d1_u1_iff`,
  `InformationTheory.NOMA.isPositiveSecrecy_d1_u1_iff_of_lt`,
  `InformationTheory.NOMA.isPositiveSecrecy_d1_u1_iff_of_le`,
  `InformationTheory.NOMA.exists_alpha_isPositiveSecrecy_d1_u1`:
  secrecy characterization and joint-security infeasibility for $\mathbf{D}_1$.
* `InformationTheory.NOMA.d2AlphaLowerBound`,
  `InformationTheory.NOMA.isJointlySecure_d2_iff`,
  `InformationTheory.NOMA.not_isJointlySecure_d2_of_beta12_eq_one`,
  `InformationTheory.NOMA.exists_alpha_isJointlySecure_d2_iff`:
  power allocation threshold and joint-security characterization for $\mathbf{D}_2$.
* `InformationTheory.NOMA.secrecyRate_d3_u2_eq_zero`,
  `InformationTheory.NOMA.not_isJointlySecure_d3`,
  `InformationTheory.NOMA.isPositiveSecrecy_d3_u1_iff`,
  `InformationTheory.NOMA.isPositiveSecrecy_d3_u1_iff_of_lt`:
  secrecy characterization and joint-security infeasibility for $\mathbf{D}_3$.
* `InformationTheory.NOMA.d4AlphaLowerBound`,
  `InformationTheory.NOMA.secrecyRate_d4_u2_eq_zero_of_le`,
  `InformationTheory.NOMA.not_isJointlySecure_d4_of_le`,
  `InformationTheory.NOMA.isJointlySecure_d4_iff`,
  `InformationTheory.NOMA.exists_alpha_isJointlySecure_d4_iff`,
  `InformationTheory.NOMA.mem_secureDecodingOrders_of_isJointlySecure`:
  power allocation threshold, joint-security characterization for $\mathbf{D}_4$, and reduction of
  all jointly secure decoding orders to $\mathbb{S} = \{\mathbf{D}_2, \mathbf{D}_4\}$.
* `InformationTheory.NOMA.erratum_prop1_proof_bound_counterexample`,
  `InformationTheory.NOMA.erratum_prop2_feasibility_counterexample`:
  explicit counterexamples on genuine system parameters witnessing statement discrepancies in the
  source analysis of $\mathbf{D}_1$ and $\mathbf{D}_2$.

## Source correspondence

* Section `\label{section3}`, Subsection `\label{conventional_decoding_order}`, and Proposition
  `\label{P1}` (lines 163–186, Equations `(4)`–`(5)`): `secrecyRate_d1_u2_eq_zero`,
  `not_isJointlySecure_d1`, `isPositiveSecrecy_d1_u1_iff`, `isPositiveSecrecy_d1_u1_iff_of_lt`,
  `isPositiveSecrecy_d1_u1_iff_of_le`, `exists_alpha_isPositiveSecrecy_d1_u1`.
* Subsection `\label{feasibility_check_D2}` and Proposition `\label{P2}` (lines 190–215, Equations
  `(6)`–`(8)`): `d2AlphaLowerBound`, `d2AlphaLowerBound_def`, `d2AlphaLowerBound_pos`,
  `isJointlySecure_d2_iff`, `not_isJointlySecure_d2_of_beta12_eq_one`,
  `exists_alpha_isJointlySecure_d2_iff`.
* Subsection `\label{feasibility_check_D3}`, Proposition `\label{P3}`, and Appendix A (lines
  218–229 and 435–441, Equation `(9)`): `secrecyRate_d3_u2_eq_zero`, `not_isJointlySecure_d3`,
  `isPositiveSecrecy_d3_u1_iff`, `isPositiveSecrecy_d3_u1_iff_of_lt`.
* Subsection `\label{feasibility_check_D4}`, Proposition `\label{P4}`, Remark 2, and Appendix B
  (lines 231–244 and 443–450, Equation `(10)`): `d4AlphaLowerBound`, `d4AlphaLowerBound_def`,
  `d4AlphaLowerBound_pos`, `secrecyRate_d4_u2_eq_zero_of_le`, `not_isJointlySecure_d4_of_le`,
  `isJointlySecure_d4_iff`, `exists_alpha_isJointlySecure_d4_iff`.
* Remark `\label{remark3}` (lines 245–247): `mem_secureDecodingOrders_of_isJointlySecure`.

## Formalization Notes

* **Proof of Proposition `\label{P1}`, Equations `(4)`–`(5)` (`arXiv:2308.08800v1`, lines
  176–182)**: When $\beta_{22} < \beta_{21}$, dividing
  $(1 - \alpha)|h_1|^2|h_2|^2\rho_t(\beta_{21} - \beta_{22}) < |h_1|^2 - |h_2|^2$ by the negative
  quantity $\beta_{22} - \beta_{21}$ reverses the inequality to a lower bound
  $\alpha > \max\{0,\, 1 + (|h_1|^2 - |h_2|^2)/(|h_1|^2|h_2|^2\rho_t(\beta_{22} - \beta_{21}))\}$
  rather than the upper bound in `(4)`–`(5)`; when $\beta_{21} \le \beta_{22}$, the exact
  condition on $\alpha \in [0, 1]$ is $0 < \alpha$ (whereas `(4)`–`(5)` evaluates to an upper bound
  strictly below $1$ whenever $\beta_{21} < \beta_{22}$ and $|h_1|^2 - |h_2|^2 <
  |h_1|^2|h_2|^2\rho_t(\beta_{22} - \beta_{21})$). Witnessed by
  `erratum_prop1_proof_bound_counterexample`.
* **Propositions `\label{P2}` and `\label{P4}`, Equations `(6)` and `(10)` (`arXiv:2308.08800v1`,
  lines 193–196 and 234–237)**: Joint security under $\mathbf{D}_2$ requires both
  $\beta_{12} < 1$ and `d2AlphaLowerBound < 1` (i.e.
  $|h_1|^2 - |h_2|^2 < |h_1|^2|h_2|^2\rho_t(1 - \beta_{12})$) so that the open interval in `(6)`
  is nonempty; similarly, joint security under $\mathbf{D}_4$ requires $\beta_{12} < \beta_{11}$
  and `d4AlphaLowerBound < 1` so that the open interval in `(10)` is nonempty. Witnessed on
  strictly interior parameters for $\mathbf{D}_2$ by `erratum_prop2_feasibility_counterexample`.
-/

@[expose] public section

namespace InformationTheory.NOMA

/-! ### Private SINR Comparison Helpers -/

private lemma sinr_nonneg_of_coeff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder} {n m : Fin 2}
    (hb : 0 ≤ interfPowerCoeff α β D n m) :
    0 ≤ sinr g ρt α β D n m := by
  rw [sinr_def]
  have hgm : 0 ≤ g m := by
    fin_cases m
    · exact (lt_trans hg1 hg01).le
    · exact hg1.le
  exact div_nonneg
    (mul_nonneg (sigPowerCoeff_nonneg hα0 hα1 n) hgm)
    (add_pos_of_nonneg_of_pos (mul_nonneg hb hgm) (one_div_pos.mpr hρ)).le

private lemma secrecyRate_pos_iff_sinr_of_coeff {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder} {n : Fin 2}
    (hb1 : 0 ≤ interfPowerCoeff α β D n (otherDevice n))
    (hb2 : 0 ≤ interfPowerCoeff α β D n n) :
    0 < secrecyRate g ρt α β D n ↔
      sinr g ρt α β D n (otherDevice n) < sinr g ρt α β D n n := by
  rw [secrecyRate_pos_iff]
  exact dataRate_lt_dataRate_iff_of_nonneg
    (sinr_nonneg_of_coeff hg1 hg01 hρ hα0 hα1 hb1)
    (sinr_nonneg_of_coeff hg1 hg01 hρ hα0 hα1 hb2)

private lemma secrecyRate_eq_zero_of_sinr_le_of_coeff {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder} {n : Fin 2}
    (hb1 : 0 ≤ interfPowerCoeff α β D n n)
    (hb2 : 0 ≤ interfPowerCoeff α β D n (otherDevice n))
    (h : sinr g ρt α β D n n ≤ sinr g ρt α β D n (otherDevice n)) :
    secrecyRate g ρt α β D n = 0 := by
  refine secrecyRate_eq_zero_of_le ?_
  exact (dataRate_le_dataRate_iff_of_nonneg
    (sinr_nonneg_of_coeff hg1 hg01 hρ hα0 hα1 hb1)
    (sinr_nonneg_of_coeff hg1 hg01 hρ hα0 hα1 hb2)).mpr h

private lemma sinr_u1_lt_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder}
    (hb0 : 0 ≤ interfPowerCoeff α β D 0 0)
    (hb1 : 0 ≤ interfPowerCoeff α β D 0 1) :
    sinr g ρt α β D 0 1 < sinr g ρt α β D 0 0 ↔
      0 < α ∧
        (interfPowerCoeff α β D 0 0 - interfPowerCoeff α β D 0 1) * g 0 * g 1 <
          (g 0 - g 1) / ρt := by
  rw [sinr_def, sinr_def, sigPowerCoeff_zero]
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hd0 : 0 < interfPowerCoeff α β D 0 0 * g 0 + 1 / ρt :=
    add_pos_of_nonneg_of_pos (mul_nonneg hb0 hg0.le) (one_div_pos.mpr hρ)
  have hd1 : 0 < interfPowerCoeff α β D 0 1 * g 1 + 1 / ρt :=
    add_pos_of_nonneg_of_pos (mul_nonneg hb1 hg1.le) (one_div_pos.mpr hρ)
  rw [div_lt_div_iff₀ hd1 hd0]
  have hid :
      α * g 0 * (interfPowerCoeff α β D 0 1 * g 1 + 1 / ρt) -
        α * g 1 * (interfPowerCoeff α β D 0 0 * g 0 + 1 / ρt) =
      α * ((g 0 - g 1) / ρt -
        (interfPowerCoeff α β D 0 0 - interfPowerCoeff α β D 0 1) * g 0 * g 1) := by
    ring
  constructor
  · intro hlt
    have hpos :
        0 < α * ((g 0 - g 1) / ρt -
          (interfPowerCoeff α β D 0 0 - interfPowerCoeff α β D 0 1) * g 0 * g 1) := by
      linarith
    have hαpos : 0 < α := by
      rcases eq_or_lt_of_le hα0 with rfl | hltα
      · simp at hpos
      · exact hltα
    exact ⟨hαpos, sub_pos.mp (pos_of_mul_pos_right hpos hα0)⟩
  · rintro ⟨hαpos, hgap⟩
    have hpos :
        0 < α * ((g 0 - g 1) / ρt -
          (interfPowerCoeff α β D 0 0 - interfPowerCoeff α β D 0 1) * g 0 * g 1) :=
      mul_pos hαpos (sub_pos.mpr hgap)
    linarith

private lemma sinr_u2_lt_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder}
    (hb0 : 0 ≤ interfPowerCoeff α β D 1 0)
    (hb1 : 0 ≤ interfPowerCoeff α β D 1 1) :
    sinr g ρt α β D 1 0 < sinr g ρt α β D 1 1 ↔
      α < 1 ∧
        (g 0 - g 1) / ρt <
          (interfPowerCoeff α β D 1 0 - interfPowerCoeff α β D 1 1) * g 0 * g 1 := by
  rw [sinr_def, sinr_def, sigPowerCoeff_one]
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hd0 : 0 < interfPowerCoeff α β D 1 0 * g 0 + 1 / ρt :=
    add_pos_of_nonneg_of_pos (mul_nonneg hb0 hg0.le) (one_div_pos.mpr hρ)
  have hd1 : 0 < interfPowerCoeff α β D 1 1 * g 1 + 1 / ρt :=
    add_pos_of_nonneg_of_pos (mul_nonneg hb1 hg1.le) (one_div_pos.mpr hρ)
  rw [div_lt_div_iff₀ hd0 hd1]
  have hid :
      (1 - α) * g 1 * (interfPowerCoeff α β D 1 0 * g 0 + 1 / ρt) -
        (1 - α) * g 0 * (interfPowerCoeff α β D 1 1 * g 1 + 1 / ρt) =
      (1 - α) * ((interfPowerCoeff α β D 1 0 - interfPowerCoeff α β D 1 1) * g 0 * g 1 -
        (g 0 - g 1) / ρt) := by
    ring
  have h1α : 0 ≤ 1 - α := sub_nonneg.mpr hα1
  constructor
  · intro hlt
    have hpos :
        0 < (1 - α) *
          ((interfPowerCoeff α β D 1 0 - interfPowerCoeff α β D 1 1) * g 0 * g 1 -
            (g 0 - g 1) / ρt) := by
      linarith
    have h1αpos : 0 < 1 - α := by
      rcases eq_or_lt_of_le h1α with hzero | hlt1α
      · rw [← hzero] at hpos
        simp at hpos
      · exact hlt1α
    exact ⟨sub_pos.mp h1αpos, sub_pos.mp (pos_of_mul_pos_right hpos h1α)⟩
  · rintro ⟨hαlt, hgap⟩
    have hpos :
        0 < (1 - α) *
          ((interfPowerCoeff α β D 1 0 - interfPowerCoeff α β D 1 1) * g 0 * g 1 -
            (g 0 - g 1) / ρt) :=
      mul_pos (sub_pos.mpr hαlt) (sub_pos.mpr hgap)
    linarith

private lemma secrecyRate_u2_eq_zero_of_interf_le {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder}
    (hb0 : 0 ≤ interfPowerCoeff α β D 1 0)
    (hb1 : 0 ≤ interfPowerCoeff α β D 1 1)
    (hle : interfPowerCoeff α β D 1 0 ≤ interfPowerCoeff α β D 1 1) :
    secrecyRate g ρt α β D 1 = 0 := by
  refine secrecyRate_eq_zero_of_sinr_le_of_coeff hg1 hg01 hρ hα0 hα1 hb1 hb0 ?_
  rw [otherDevice_one, ← not_lt, sinr_u2_lt_iff hg1 hg01 hρ hα1 hb0 hb1]
  rintro ⟨_, hgap⟩
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hnonpos :
      (interfPowerCoeff α β D 1 0 - interfPowerCoeff α β D 1 1) * g 0 * g 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hg0.le) hg1.le
  have hpos : 0 < (g 0 - g 1) / ρt := div_pos (sub_pos.mpr hg01) hρ
  linarith

private lemma secrecyRate_u1_pos_iff_of_interf_le {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder}
    (hb0 : 0 ≤ interfPowerCoeff α β D 0 0)
    (hb1 : 0 ≤ interfPowerCoeff α β D 0 1)
    (hle : interfPowerCoeff α β D 0 0 ≤ interfPowerCoeff α β D 0 1) :
    0 < secrecyRate g ρt α β D 0 ↔ 0 < α := by
  rw [secrecyRate_pos_iff_sinr_of_coeff hg1 hg01 hρ hα0 hα1 hb1 hb0,
    otherDevice_zero, sinr_u1_lt_iff hg1 hg01 hρ hα0 hb0 hb1]
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hnonpos :
      (interfPowerCoeff α β D 0 0 - interfPowerCoeff α β D 0 1) * g 0 * g 1 ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hle) hg0.le) hg1.le
  have hpos : 0 < (g 0 - g 1) / ρt := div_pos (sub_pos.mpr hg01) hρ
  exact and_iff_left (by linarith)

private lemma isJointlySecure_iff_lower_bound {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α Δ : ℝ} (hρ : 0 < ρt) (hΔ : 0 < Δ)
    {β : Fin 2 → Fin 2 → ℝ} {D : DecodingOrder}
    (hu1 : ∀ (_ : 0 ≤ α) (_ : α ≤ 1), 0 < secrecyRate g ρt α β D 0 ↔ 0 < α)
    (hb0 : ∀ (_ : 0 ≤ α) (_ : α ≤ 1), 0 ≤ interfPowerCoeff α β D 1 0)
    (hb1 : ∀ (_ : 0 ≤ α) (_ : α ≤ 1), 0 ≤ interfPowerCoeff α β D 1 1)
    (hdiff : interfPowerCoeff α β D 1 0 - interfPowerCoeff α β D 1 1 = α * Δ) :
    IsJointlySecure g ρt α β D ↔ (g 0 - g 1) / (g 0 * g 1 * ρt * Δ) < α ∧ α < 1 := by
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hden : 0 < g 0 * g 1 * ρt * Δ := mul_pos (mul_pos (mul_pos hg0 hg1) hρ) hΔ
  have hLpos : 0 < (g 0 - g 1) / (g 0 * g 1 * ρt * Δ) :=
    div_pos (sub_pos.mpr hg01) hden
  rw [isJointlySecure_iff]
  constructor
  · rintro ⟨⟨hα0, hα1⟩, _, hsec1⟩
    have hb1' : 0 ≤ interfPowerCoeff α β D 1 (otherDevice 1) := by
      simpa using hb0 hα0 hα1
    rw [secrecyRate_pos_iff_sinr_of_coeff hg1 hg01 hρ hα0 hα1 hb1' (hb1 hα0 hα1),
      otherDevice_one, sinr_u2_lt_iff hg1 hg01 hρ hα1 (hb0 hα0 hα1) (hb1 hα0 hα1), hdiff]
      at hsec1
    rcases hsec1 with ⟨hαlt, hgap⟩
    refine ⟨?_, hαlt⟩
    rw [div_lt_iff₀ hden]
    have hmul : g 0 - g 1 < α * Δ * g 0 * g 1 * ρt := (div_lt_iff₀ hρ).mp hgap
    linarith
  · rintro ⟨hlow, hαlt⟩
    have hα0 : 0 ≤ α := (lt_trans hLpos hlow).le
    have hα1 : α ≤ 1 := hαlt.le
    refine ⟨⟨hα0, hα1⟩, (hu1 hα0 hα1).mpr (lt_trans hLpos hlow), ?_⟩
    have hb1' : 0 ≤ interfPowerCoeff α β D 1 (otherDevice 1) := by
      simpa using hb0 hα0 hα1
    rw [secrecyRate_pos_iff_sinr_of_coeff hg1 hg01 hρ hα0 hα1 hb1' (hb1 hα0 hα1),
      otherDevice_one, sinr_u2_lt_iff hg1 hg01 hρ hα1 (hb0 hα0 hα1) (hb1 hα0 hα1), hdiff]
    refine ⟨hαlt, ?_⟩
    rw [div_lt_iff₀ hρ]
    have hmul : g 0 - g 1 < α * (g 0 * g 1 * ρt * Δ) := (div_lt_iff₀ hden).mp hlow
    linarith

/-! ### Decoding Order $\mathbf{D}_1$ -/

/-- Under decoding order $\mathbf{D}_1$, the weak device $U_2$ achieves zero secrecy rate
whenever $0 < |h_2|^2 < |h_1|^2$, $0 < \rho_t$, $0 \le \alpha \le 1$, and all residual
interference factors are nonnegative. -/
theorem secrecyRate_d1_u2_eq_zero {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) :
    secrecyRate g ρt α β decodingOrderOne 1 = 0 := by
  have hg : ∀ m, 0 ≤ g m := fun m ↦ by
    fin_cases m
    · exact (lt_trans hg1 hg01).le
    · exact hg1.le
  refine secrecyRate_eq_zero_of_sinr_le hg hρ hα0 hα1 hβ ?_
  rw [otherDevice_one, ← not_lt, sinr_u2_lt_iff hg1 hg01 hρ hα1 (by simp [hα0]) (by simp [hα0])]
  rintro ⟨_, hgap⟩
  have hpos : 0 < (g 0 - g 1) / ρt := div_pos (sub_pos.mpr hg01) hρ
  simp only [interfPowerCoeff_d1_10, interfPowerCoeff_d1_11, sub_self, zero_mul] at hgap
  linarith

/-- Decoding order $\mathbf{D}_1$ never achieves joint security when $0 < |h_2|^2 < |h_1|^2$,
$0 < \rho_t$, and all residual interference factors are nonnegative. -/
theorem not_isJointlySecure_d1 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) :
    ¬ IsJointlySecure g ρt α β decodingOrderOne := by
  intro h
  rcases (isJointlySecure_iff g ρt α β decodingOrderOne).mp h with ⟨⟨hα0, hα1⟩, _, hsec1⟩
  have hzero := secrecyRate_d1_u2_eq_zero hg1 hg01 hρ hα0 hα1 hβ
  linarith

/-- Under decoding order $\mathbf{D}_1$ with $0 \le \alpha \le 1$, $0 < |h_2|^2 < |h_1|^2$,
$0 < \rho_t$, and $\beta \ge 0$, the strong device $U_1$ achieves a positive secrecy rate if and
only if $0 < \alpha$ and $(1 - \alpha)|h_1|^2|h_2|^2(\beta_{21} - \beta_{22}) <
(|h_1|^2 - |h_2|^2)/\rho_t$. -/
theorem isPositiveSecrecy_d1_u1_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) :
    0 < secrecyRate g ρt α β decodingOrderOne 0 ↔
      0 < α ∧ (1 - α) * g 0 * g 1 * (β 1 0 - β 1 1) < (g 0 - g 1) / ρt := by
  have hb0 : 0 ≤ interfPowerCoeff α β decodingOrderOne 0 0 := by
    simp [mul_nonneg (sub_nonneg.mpr hα1) (hβ 1 0)]
  have hb1 : 0 ≤ interfPowerCoeff α β decodingOrderOne 0 1 := by
    simp [mul_nonneg (sub_nonneg.mpr hα1) (hβ 1 1)]
  rw [secrecyRate_pos_iff_sinr_of_coeff hg1 hg01 hρ hα0 hα1 hb1 hb0,
    otherDevice_zero, sinr_u1_lt_iff hg1 hg01 hρ hα0 hb0 hb1]
  simp only [interfPowerCoeff_d1_00, interfPowerCoeff_d1_01]
  have hid :
      ((1 - α) * β 1 0 - (1 - α) * β 1 1) * g 0 * g 1 =
      (1 - α) * g 0 * g 1 * (β 1 0 - β 1 1) := by
    ring
  rw [hid]

/-- Under decoding order $\mathbf{D}_1$ with $\beta_{22} < \beta_{21}$ and $0 \le \alpha \le 1$,
the strong device $U_1$ achieves a positive secrecy rate if and only if
$\max\{0, 1 + (|h_1|^2 - |h_2|^2)/(|h_1|^2|h_2|^2\rho_t(\beta_{22} - \beta_{21}))\} < \alpha$. -/
theorem isPositiveSecrecy_d1_u1_iff_of_lt {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) (hβlt : β 1 1 < β 1 0) :
    0 < secrecyRate g ρt α β decodingOrderOne 0 ↔
      max 0 (1 + (g 0 - g 1) / (g 0 * g 1 * ρt * (β 1 1 - β 1 0))) < α := by
  rw [isPositiveSecrecy_d1_u1_iff hg1 hg01 hρ hα0 hα1 hβ, max_lt_iff]
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hden : g 0 * g 1 * ρt * (β 1 1 - β 1 0) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (mul_pos hg0 hg1) hρ) (sub_neg.mpr hβlt)
  refine and_congr_right fun _ ↦ ?_
  rw [lt_div_iff₀ hρ, ← lt_sub_iff_add_lt', div_lt_iff_of_neg hden]
  have hid :
      (1 - α) * g 0 * g 1 * (β 1 0 - β 1 1) * ρt =
      (α - 1) * (g 0 * g 1 * ρt * (β 1 1 - β 1 0)) := by
    ring
  rw [hid]

/-- Under decoding order $\mathbf{D}_1$ with $\beta_{21} \le \beta_{22}$ and $0 \le \alpha \le 1$,
the strong device $U_1$ achieves a positive secrecy rate if and only if $0 < \alpha$. -/
theorem isPositiveSecrecy_d1_u1_iff_of_le {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) (hβle : β 1 0 ≤ β 1 1) :
    0 < secrecyRate g ρt α β decodingOrderOne 0 ↔ 0 < α := by
  rw [isPositiveSecrecy_d1_u1_iff hg1 hg01 hρ hα0 hα1 hβ]
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hnonpos : (1 - α) * g 0 * g 1 * (β 1 0 - β 1 1) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos
      (mul_nonneg (mul_nonneg (sub_nonneg.mpr hα1) hg0.le) hg1.le) (sub_nonpos.mpr hβle)
  have hpos : 0 < (g 0 - g 1) / ρt := div_pos (sub_pos.mpr hg01) hρ
  exact and_iff_left (by linarith)

/-- Under decoding order $\mathbf{D}_1$, there always exists a power allocation $\alpha \in [0, 1]$
yielding a positive secrecy rate for the strong device $U_1$. -/
theorem exists_alpha_isPositiveSecrecy_d1_u1 {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) :
    ∃ α, (0 ≤ α ∧ α ≤ 1) ∧ 0 < secrecyRate g ρt α β decodingOrderOne 0 := by
  refine ⟨1, ⟨zero_le_one, le_rfl⟩, ?_⟩
  rw [isPositiveSecrecy_d1_u1_iff hg1 hg01 hρ zero_le_one le_rfl hβ]
  refine ⟨zero_lt_one, ?_⟩
  simpa using div_pos (sub_pos.mpr hg01) hρ

/-- Counterexample on genuine system parameters showing that when $\beta_{22} < \beta_{21}$, the
upper bound $0 < \alpha < 1 + (|h_1|^2 - |h_2|^2)/(|h_1|^2|h_2|^2\rho_t(\beta_{22} - \beta_{21}))$
is both unsound (satisfied at $\alpha = 1/4$ where $R^{[1]}_{s1} = 0$) and incomplete (violated at
$\alpha = 3/4$ where $R^{[1]}_{s1} > 0$). -/
theorem erratum_prop1_proof_bound_counterexample :
    let g : Fin 2 → ℝ := ![2, 1]
    let ρt : ℝ := 2
    let β : Fin 2 → Fin 2 → ℝ := fun i j ↦ if i = 1 ∧ j = 0 then 1 / 2 else 0
    (0 < g 1 ∧ g 1 < g 0) ∧ 0 < ρt ∧ (∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) ∧
      (0 < (1 / 4 : ℝ) ∧
        (1 / 4 : ℝ) < 1 + (g 0 - g 1) / (g 0 * g 1 * ρt * (β 1 1 - β 1 0))) ∧
      secrecyRate g ρt (1 / 4) β decodingOrderOne 0 = 0 ∧
      ¬ (0 < (3 / 4 : ℝ) ∧
        (3 / 4 : ℝ) < 1 + (g 0 - g 1) / (g 0 * g 1 * ρt * (β 1 1 - β 1 0))) ∧
      0 < secrecyRate g ρt (3 / 4) β decodingOrderOne 0 := by
  intro g ρt β
  have hg1 : 0 < g 1 := by simp [g]
  have hg01 : g 1 < g 0 := by simp [g]
  have hρ : 0 < ρt := by simp [ρt]
  have hβ0 : ∀ i j, 0 ≤ β i j := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [β]
  have hβ1 : ∀ i j, β i j ≤ 1 := by
    intro i j
    fin_cases i <;> fin_cases j <;> simp [β]; norm_num
  have hval : 1 + (g 0 - g 1) / (g 0 * g 1 * ρt * (β 1 1 - β 1 0)) = 1 / 2 := by
    simp [g, ρt, β]
    norm_num
  have h14_zero : secrecyRate g ρt (1 / 4) β decodingOrderOne 0 = 0 := by
    have hnot : ¬ (0 < secrecyRate g ρt (1 / 4) β decodingOrderOne 0) := by
      rw [isPositiveSecrecy_d1_u1_iff hg1 hg01 hρ (by norm_num) (by norm_num) hβ0]
      simp [g, ρt, β]
      norm_num
    exact le_antisymm (not_lt.mp hnot) (secrecyRate_nonneg _ _ _ _ _ _)
  have h34_pos : 0 < secrecyRate g ρt (3 / 4) β decodingOrderOne 0 := by
    rw [isPositiveSecrecy_d1_u1_iff hg1 hg01 hρ (by norm_num) (by norm_num) hβ0]
    simp [g, ρt, β]
    norm_num
  refine ⟨⟨hg1, hg01⟩, hρ, fun i j ↦ ⟨hβ0 i j, hβ1 i j⟩, ?_, h14_zero, ?_, h34_pos⟩
  · rw [hval]
    norm_num
  · rw [hval]
    norm_num

/-! ### Decoding Order $\mathbf{D}_2$ -/

/-- Lower bound on the power allocation coefficient $\alpha$ required for positive secrecy rate of
the weak device $U_2$ under decoding order $\mathbf{D}_2$ when $\beta_{12} < 1$. -/
noncomputable def d2AlphaLowerBound (g : Fin 2 → ℝ) (ρt β12 : ℝ) : ℝ :=
  (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β12))

/-- Definitional equation for `d2AlphaLowerBound`. -/
theorem d2AlphaLowerBound_def (g : Fin 2 → ℝ) (ρt β12 : ℝ) :
    d2AlphaLowerBound g ρt β12 = (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β12)) := rfl

/-- The $\mathbf{D}_2$ power allocation lower bound is strictly positive when `0 < g 1 < g 0`,
`0 < ρt`, and `β12 < 1`. -/
theorem d2AlphaLowerBound_pos {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β12 : ℝ} (hβ12 : β12 < 1) :
    0 < d2AlphaLowerBound g ρt β12 := by
  rw [d2AlphaLowerBound_def]
  exact div_pos (sub_pos.mpr hg01)
    (mul_pos (mul_pos (mul_pos (lt_trans hg1 hg01) hg1) hρ) (sub_pos.mpr hβ12))

private lemma isPositiveSecrecy_d2_u1_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ10_0 : 0 ≤ β 1 0) (hβ10_1 : β 1 0 ≤ 1) :
    0 < secrecyRate g ρt α β decodingOrderTwo 0 ↔ 0 < α := by
  have hb0 : 0 ≤ interfPowerCoeff α β decodingOrderTwo 0 0 := by
    simp [mul_nonneg (sub_nonneg.mpr hα1) hβ10_0]
  have hb1 : 0 ≤ interfPowerCoeff α β decodingOrderTwo 0 1 := by
    simp [sub_nonneg.mpr hα1]
  have hle : interfPowerCoeff α β decodingOrderTwo 0 0 ≤
      interfPowerCoeff α β decodingOrderTwo 0 1 := by
    simp only [interfPowerCoeff_d2_00, interfPowerCoeff_d2_01]
    exact mul_le_of_le_one_right (sub_nonneg.mpr hα1) hβ10_1
  exact secrecyRate_u1_pos_iff_of_interf_le hg1 hg01 hρ hα0 hα1 hb0 hb1 hle

/-- Under decoding order $\mathbf{D}_2$ with $0 < |h_2|^2 < |h_1|^2$, $0 < \rho_t$,
$0 \le \beta_{12} < 1$, and $0 \le \beta_{21} \le 1$, the network is jointly secure if and only
if `d2AlphaLowerBound g ρt (β 0 1) < α ∧ α < 1`. -/
theorem isJointlySecure_d2_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ01_0 : 0 ≤ β 0 1) (hβ01_1 : β 0 1 < 1)
    (hβ10_0 : 0 ≤ β 1 0) (hβ10_1 : β 1 0 ≤ 1) :
    IsJointlySecure g ρt α β decodingOrderTwo ↔
      d2AlphaLowerBound g ρt (β 0 1) < α ∧ α < 1 := by
  rw [d2AlphaLowerBound_def]
  refine isJointlySecure_iff_lower_bound hg1 hg01 hρ (sub_pos.mpr hβ01_1)
    (fun hα0 hα1 ↦ isPositiveSecrecy_d2_u1_iff hg1 hg01 hρ hα0 hα1 hβ10_0 hβ10_1)
    (fun hα0 _ ↦ by simp [hα0])
    (fun hα0 _ ↦ by simp [mul_nonneg hα0 hβ01_0]) ?_
  simp only [interfPowerCoeff_d2_10, interfPowerCoeff_d2_11]
  ring

/-- Under decoding order $\mathbf{D}_2$, if $\beta_{12} = 1$, then joint security never holds. -/
theorem not_isJointlySecure_d2_of_beta12_eq_one {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ01 : β 0 1 = 1) :
    ¬ IsJointlySecure g ρt α β decodingOrderTwo := by
  intro h
  rcases (isJointlySecure_iff g ρt α β decodingOrderTwo).mp h with ⟨⟨hα0, hα1⟩, _, hsec1⟩
  have hb0 : 0 ≤ interfPowerCoeff α β decodingOrderTwo 1 0 := by simp [hα0]
  have hb1 : 0 ≤ interfPowerCoeff α β decodingOrderTwo 1 1 := by simp [hβ01, hα0]
  have hle : interfPowerCoeff α β decodingOrderTwo 1 0 ≤
      interfPowerCoeff α β decodingOrderTwo 1 1 := by
    simp [hβ01]
  have hzero := secrecyRate_u2_eq_zero_of_interf_le hg1 hg01 hρ hα0 hα1 hb0 hb1 hle
  linarith

/-- Under decoding order $\mathbf{D}_2$ with $0 < |h_2|^2 < |h_1|^2$, $0 < \rho_t$,
$0 \le \beta_{12} \le 1$, and $0 \le \beta_{21} \le 1$, there exists a jointly secure power
allocation $\alpha$ if and only if $\beta_{12} < 1$ and `d2AlphaLowerBound g ρt (β 0 1) < 1`. -/
theorem exists_alpha_isJointlySecure_d2_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ01_0 : 0 ≤ β 0 1) (hβ01_1 : β 0 1 ≤ 1)
    (hβ10_0 : 0 ≤ β 1 0) (hβ10_1 : β 1 0 ≤ 1) :
    (∃ α, IsJointlySecure g ρt α β decodingOrderTwo) ↔
      β 0 1 < 1 ∧ d2AlphaLowerBound g ρt (β 0 1) < 1 := by
  rcases eq_or_lt_of_le hβ01_1 with hβeq | hβlt
  · constructor
    · rintro ⟨α, hα⟩
      exact absurd hα (not_isJointlySecure_d2_of_beta12_eq_one hg1 hg01 hρ hβeq)
    · rintro ⟨hlt, _⟩
      linarith
  · simp only [isJointlySecure_d2_iff hg1 hg01 hρ hβ01_0 hβlt hβ10_0 hβ10_1, hβlt, true_and]
    exact ⟨fun ⟨α, h1, h2⟩ ↦ lt_trans h1 h2, exists_between⟩

/-- Counterexample on strictly interior system parameters (`g = ![2, 1]`, `ρt = 1`,
`β = fun _ _ ↦ 1 / 2`) satisfying all standing assumptions where no power allocation makes
decoding order $\mathbf{D}_2$ jointly secure. -/
theorem erratum_prop2_feasibility_counterexample :
    let g : Fin 2 → ℝ := ![2, 1]
    let ρt : ℝ := 1
    let β : Fin 2 → Fin 2 → ℝ := fun _ _ ↦ 1 / 2
    (0 < g 1 ∧ g 1 < g 0) ∧ 0 < ρt ∧ (∀ i j, 0 < β i j ∧ β i j < 1) ∧
      ¬ ∃ α, IsJointlySecure g ρt α β decodingOrderTwo := by
  intro g ρt β
  have hg1 : 0 < g 1 := by simp [g]
  have hg01 : g 1 < g 0 := by simp [g]
  have hρ : 0 < ρt := by simp [ρt]
  have hβpos : ∀ i j, 0 < β i j := fun _ _ ↦ by simp [β]
  have hβlt : ∀ i j, β i j < 1 := fun _ _ ↦ by simp [β]; norm_num
  refine ⟨⟨hg1, hg01⟩, hρ, fun i j ↦ ⟨hβpos i j, hβlt i j⟩, ?_⟩
  rw [exists_alpha_isJointlySecure_d2_iff hg1 hg01 hρ
    (hβpos 0 1).le (hβlt 0 1).le (hβpos 1 0).le (hβlt 1 0).le]
  rintro ⟨_, hlow⟩
  rw [d2AlphaLowerBound_def] at hlow
  simp [g, ρt, β] at hlow
  norm_num at hlow

/-! ### Decoding Order $\mathbf{D}_3$ -/

/-- Under decoding order $\mathbf{D}_3$, the weak device $U_2$ achieves zero secrecy rate for
all $0 \le \alpha \le 1$, $0 \le \beta_{ij} \le 1$, $0 < |h_2|^2 < |h_1|^2$, and $0 < \rho_t$. -/
theorem secrecyRate_d3_u2_eq_zero {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) :
    secrecyRate g ρt α β decodingOrderThree 1 = 0 := by
  have hb0 : 0 ≤ interfPowerCoeff α β decodingOrderThree 1 0 := by
    simp [mul_nonneg hα0 (hβ 0 0).1]
  have hb1 : 0 ≤ interfPowerCoeff α β decodingOrderThree 1 1 := by simp [hα0]
  have hle : interfPowerCoeff α β decodingOrderThree 1 0 ≤
      interfPowerCoeff α β decodingOrderThree 1 1 := by
    simp only [interfPowerCoeff_d3_10, interfPowerCoeff_d3_11]
    exact mul_le_of_le_one_right hα0 (hβ 0 0).2
  exact secrecyRate_u2_eq_zero_of_interf_le hg1 hg01 hρ hα0 hα1 hb0 hb1 hle

/-- Decoding order $\mathbf{D}_3$ never achieves joint security when $0 < |h_2|^2 < |h_1|^2$,
$0 < \rho_t$, and $0 \le \beta_{ij} \le 1$. -/
theorem not_isJointlySecure_d3 {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) :
    ¬ IsJointlySecure g ρt α β decodingOrderThree := by
  intro h
  rcases (isJointlySecure_iff g ρt α β decodingOrderThree).mp h with ⟨⟨hα0, hα1⟩, _, hsec1⟩
  have hzero := secrecyRate_d3_u2_eq_zero hg1 hg01 hρ hα0 hα1 hβ
  linarith

/-- Under decoding order $\mathbf{D}_3$ with $0 \le \alpha \le 1$, $0 < |h_2|^2 < |h_1|^2$,
$0 < \rho_t$, and $\beta \ge 0$, the strong device $U_1$ achieves a positive secrecy rate if and
only if $0 < \alpha$ and $(1 - \alpha)|h_1|^2|h_2|^2(1 - \beta_{22}) <
(|h_1|^2 - |h_2|^2)/\rho_t$. -/
theorem isPositiveSecrecy_d3_u1_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) :
    0 < secrecyRate g ρt α β decodingOrderThree 0 ↔
      0 < α ∧ (1 - α) * g 0 * g 1 * (1 - β 1 1) < (g 0 - g 1) / ρt := by
  have hb0 : 0 ≤ interfPowerCoeff α β decodingOrderThree 0 0 := by
    simp [sub_nonneg.mpr hα1]
  have hb1 : 0 ≤ interfPowerCoeff α β decodingOrderThree 0 1 := by
    simp [mul_nonneg (sub_nonneg.mpr hα1) (hβ 1 1)]
  rw [secrecyRate_pos_iff_sinr_of_coeff hg1 hg01 hρ hα0 hα1 hb1 hb0,
    otherDevice_zero, sinr_u1_lt_iff hg1 hg01 hρ hα0 hb0 hb1]
  simp only [interfPowerCoeff_d3_00, interfPowerCoeff_d3_01]
  have hid :
      ((1 - α) - (1 - α) * β 1 1) * g 0 * g 1 =
      (1 - α) * g 0 * g 1 * (1 - β 1 1) := by
    ring
  rw [hid]

/-- Under decoding order $\mathbf{D}_3$ with $\beta_{22} < 1$ and $0 \le \alpha \le 1$, the strong
device $U_1$ achieves a positive secrecy rate if and only if
$\max\{0, 1 - (|h_1|^2 - |h_2|^2)/(|h_1|^2|h_2|^2\rho_t(1 - \beta_{22}))\} < \alpha$. -/
theorem isPositiveSecrecy_d3_u1_iff_of_lt {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ : ∀ i j, 0 ≤ β i j) (hβlt : β 1 1 < 1) :
    0 < secrecyRate g ρt α β decodingOrderThree 0 ↔
      max 0 (1 - (g 0 - g 1) / (g 0 * g 1 * ρt * (1 - β 1 1))) < α := by
  rw [isPositiveSecrecy_d3_u1_iff hg1 hg01 hρ hα0 hα1 hβ, max_lt_iff]
  have hg0 : 0 < g 0 := lt_trans hg1 hg01
  have hden : 0 < g 0 * g 1 * ρt * (1 - β 1 1) :=
    mul_pos (mul_pos (mul_pos hg0 hg1) hρ) (sub_pos.mpr hβlt)
  refine and_congr_right fun _ ↦ ?_
  rw [sub_lt_comm, lt_div_iff₀ hρ, lt_div_iff₀ hden]
  have hid :
      (1 - α) * g 0 * g 1 * (1 - β 1 1) * ρt =
      (1 - α) * (g 0 * g 1 * ρt * (1 - β 1 1)) := by
    ring
  rw [hid]

/-! ### Decoding Order $\mathbf{D}_4$ and Secure Order Classification -/

/-- Lower bound on the power allocation coefficient $\alpha$ required for positive secrecy rate of
the weak device $U_2$ under decoding order $\mathbf{D}_4$ when $\beta_{12} < \beta_{11}$. -/
noncomputable def d4AlphaLowerBound (g : Fin 2 → ℝ) (ρt β00 β01 : ℝ) : ℝ :=
  (g 0 - g 1) / (g 0 * g 1 * ρt * (β00 - β01))

/-- Definitional equation for `d4AlphaLowerBound`. -/
theorem d4AlphaLowerBound_def (g : Fin 2 → ℝ) (ρt β00 β01 : ℝ) :
    d4AlphaLowerBound g ρt β00 β01 = (g 0 - g 1) / (g 0 * g 1 * ρt * (β00 - β01)) := rfl

/-- The $\mathbf{D}_4$ power allocation lower bound is strictly positive when `0 < g 1 < g 0`,
`0 < ρt`, and `β01 < β00`. -/
theorem d4AlphaLowerBound_pos {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt : ℝ} (hρ : 0 < ρt) {β00 β01 : ℝ} (hβ : β01 < β00) :
    0 < d4AlphaLowerBound g ρt β00 β01 := by
  rw [d4AlphaLowerBound_def]
  exact div_pos (sub_pos.mpr hg01)
    (mul_pos (mul_pos (mul_pos (lt_trans hg1 hg01) hg1) hρ) (sub_pos.mpr hβ))

private lemma isPositiveSecrecy_d4_u1_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (β : Fin 2 → Fin 2 → ℝ) :
    0 < secrecyRate g ρt α β decodingOrderFour 0 ↔ 0 < α := by
  have hb0 : 0 ≤ interfPowerCoeff α β decodingOrderFour 0 0 := by
    simp [sub_nonneg.mpr hα1]
  have hb1 : 0 ≤ interfPowerCoeff α β decodingOrderFour 0 1 := by
    simp [sub_nonneg.mpr hα1]
  exact secrecyRate_u1_pos_iff_of_interf_le hg1 hg01 hρ hα0 hα1 hb0 hb1 (by simp)

/-- Under decoding order $\mathbf{D}_4$, if $\beta_{11} \le \beta_{12}$, then the weak device
$U_2$ achieves zero secrecy rate. -/
theorem secrecyRate_d4_u2_eq_zero_of_le {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    {β : Fin 2 → Fin 2 → ℝ} (hβ00 : 0 ≤ β 0 0) (hβle : β 0 0 ≤ β 0 1) :
    secrecyRate g ρt α β decodingOrderFour 1 = 0 := by
  have hβ01 : 0 ≤ β 0 1 := le_trans hβ00 hβle
  have hb0 : 0 ≤ interfPowerCoeff α β decodingOrderFour 1 0 := by
    simp [mul_nonneg hα0 hβ00]
  have hb1 : 0 ≤ interfPowerCoeff α β decodingOrderFour 1 1 := by
    simp [mul_nonneg hα0 hβ01]
  have hle : interfPowerCoeff α β decodingOrderFour 1 0 ≤
      interfPowerCoeff α β decodingOrderFour 1 1 := by
    simp only [interfPowerCoeff_d4_10, interfPowerCoeff_d4_11]
    exact mul_le_mul_of_nonneg_left hβle hα0
  exact secrecyRate_u2_eq_zero_of_interf_le hg1 hg01 hρ hα0 hα1 hb0 hb1 hle

/-- Under decoding order $\mathbf{D}_4$, if $\beta_{11} \le \beta_{12}$, then joint security
never holds. -/
theorem not_isJointlySecure_d4_of_le {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ00 : 0 ≤ β 0 0) (hβle : β 0 0 ≤ β 0 1) :
    ¬ IsJointlySecure g ρt α β decodingOrderFour := by
  intro h
  rcases (isJointlySecure_iff g ρt α β decodingOrderFour).mp h with ⟨⟨hα0, hα1⟩, _, hsec1⟩
  have hzero := secrecyRate_d4_u2_eq_zero_of_le hg1 hg01 hρ hα0 hα1 hβ00 hβle
  linarith

/-- Under decoding order $\mathbf{D}_4$ with $0 < |h_2|^2 < |h_1|^2$, $0 < \rho_t$, and
$0 \le \beta_{12} < \beta_{11}$, the network is jointly secure if and only if
`d4AlphaLowerBound g ρt (β 0 0) (β 0 1) < α ∧ α < 1`. -/
theorem isJointlySecure_d4_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1) (hg01 : g 1 < g 0)
    {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ01 : 0 ≤ β 0 1) (hβlt : β 0 1 < β 0 0) :
    IsJointlySecure g ρt α β decodingOrderFour ↔
      d4AlphaLowerBound g ρt (β 0 0) (β 0 1) < α ∧ α < 1 := by
  have hβ00 : 0 ≤ β 0 0 := le_trans hβ01 hβlt.le
  rw [d4AlphaLowerBound_def]
  refine isJointlySecure_iff_lower_bound hg1 hg01 hρ (sub_pos.mpr hβlt)
    (fun hα0 hα1 ↦ isPositiveSecrecy_d4_u1_iff hg1 hg01 hρ hα0 hα1 β)
    (fun hα0 _ ↦ by simp [mul_nonneg hα0 hβ00])
    (fun hα0 _ ↦ by simp [mul_nonneg hα0 hβ01]) ?_
  simp only [interfPowerCoeff_d4_10, interfPowerCoeff_d4_11]
  ring

/-- Under decoding order $\mathbf{D}_4$ with $0 < |h_2|^2 < |h_1|^2$, $0 < \rho_t$,
$0 \le \beta_{11}$, and $0 \le \beta_{12}$, there exists a jointly secure power allocation
$\alpha$ if and only if $\beta_{12} < \beta_{11}$ and
`d4AlphaLowerBound g ρt (β 0 0) (β 0 1) < 1`. -/
theorem exists_alpha_isJointlySecure_d4_iff {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ00 : 0 ≤ β 0 0) (hβ01 : 0 ≤ β 0 1) :
    (∃ α, IsJointlySecure g ρt α β decodingOrderFour) ↔
      β 0 1 < β 0 0 ∧ d4AlphaLowerBound g ρt (β 0 0) (β 0 1) < 1 := by
  rcases le_or_gt (β 0 0) (β 0 1) with hβle | hβlt
  · constructor
    · rintro ⟨α, hα⟩
      exact absurd hα (not_isJointlySecure_d4_of_le hg1 hg01 hρ hβ00 hβle)
    · rintro ⟨hlt, _⟩
      linarith
  · simp only [isJointlySecure_d4_iff hg1 hg01 hρ hβ01 hβlt, hβlt, true_and]
    exact ⟨fun ⟨α, h1, h2⟩ ↦ lt_trans h1 h2, exists_between⟩

/-- Any decoding order achieving joint security under $0 < |h_2|^2 < |h_1|^2$, $0 < \rho_t$, and
$0 \le \beta_{ij} \le 1$ belongs to `secureDecodingOrders` ($\{\mathbf{D}_2, \mathbf{D}_4\}$). -/
theorem mem_secureDecodingOrders_of_isJointlySecure {g : Fin 2 → ℝ} (hg1 : 0 < g 1)
    (hg01 : g 1 < g 0) {ρt α : ℝ} (hρ : 0 < ρt) {β : Fin 2 → Fin 2 → ℝ}
    (hβ : ∀ i j, 0 ≤ β i j ∧ β i j ≤ 1) {D : DecodingOrder}
    (hD : IsJointlySecure g ρt α β D) :
    D ∈ secureDecodingOrders := by
  rcases decodingOrder_cases D with rfl | rfl | rfl | rfl
  · exact absurd hD (not_isJointlySecure_d1 hg1 hg01 hρ fun i j ↦ (hβ i j).1)
  · simp
  · exact absurd hD (not_isJointlySecure_d3 hg1 hg01 hρ hβ)
  · simp

end InformationTheory.NOMA
