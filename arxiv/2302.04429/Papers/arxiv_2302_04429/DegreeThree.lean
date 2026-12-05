module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Masahiro Watanabe, "On the calculation of
   the ramified Siegel series", arXiv:2302.04429 (v2), https://arxiv.org/abs/2302.04429, DOI:
   https://doi.org/10.1007/s40993-026-00708-3. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2302_04429.GeneralSiegelSeries
public import Papers.arxiv_2302_04429.DegreeTwo
public import Papers.arxiv_2302_04429.DegreeThreeZeroEven
public import Papers.arxiv_2302_04429.DegreeThreeZeroOdd
public import Papers.arxiv_2302_04429.DegreeThreeOneEven
public import Papers.arxiv_2302_04429.DegreeThreeOneOdd
public import Papers.arxiv_2302_04429.DegreeThreeTwo
import Mathlib.MeasureTheory.Integral.Bochner.Set
import TauCeti.NumberTheory.LocalField.QuadraticForm.OddResidue.Padic

/-!
# Explicit Siegel Series in Degrees 1, 2, and 3 and Intended-Domain Witness (Section 5)

This module connects the integral definition `siegelSeries` ($S_t(B, s)^\chi$) directly to all
low-degree evaluations in `v2` Section 5 (`v1` Section 6) of Masahiro Watanabe, *On the
calculation of the ramified Siegel series* (`arXiv:2302.04429v2`,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex`, lines 1332–1456):

- **`v2` Theorem 5.1** (`v1` Theorem 6.1, $n = 1$,
  `On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1336-1340`):
  `siegelSeries_one_zero_chi`, `siegelSeries_one_zero_chi_congr`, `siegelSeries_one_one_chi`.
- **`v2` Theorem 5.2** (`v1` Theorem 6.2, $n = 2$,
  `On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`):
  `siegelSeries_two_even_zero_chi`, `siegelSeries_two_odd_zero_chi`,
  `siegelSeries_two_even_one_chi_mul`, `siegelSeries_two_even_one_chi`,
  `siegelSeries_two_odd_one_chi_mul`, `siegelSeries_two_odd_one_chi` (repaired final exponent),
  and `siegelSeries_two_odd_one_paper_ne_padicThree` (disproof of the printed odd-$t = 1$
  exponent over $\mathbb{Q}_3$).
- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$,
  `On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`):
  $\mathrm{Wh}_{3, d}(B, s)^\chi = S_{3, d}(B, s + 2)^\chi$ for all $0 \le d \le 3$ and both
  parities of $e_1 + e_2$ (`siegelSeries_three_even_zero_chi`,
  `siegelSeries_three_odd_zero_chi`, `siegelSeries_three_even_one_chi`,
  `siegelSeries_three_odd_one_chi`, `siegelSeries_three_even_two_chi`,
  `siegelSeries_three_odd_two_chi`, `siegelSeries_three_three_chi`, and the unified
  `siegelSeries_three_chi`).
- **Non-vacuity witness**: `siegelSeries_intended_domain_nonvacuity_padicThree`, unconditionally
  verifying all standing and local hypotheses on a non-degenerate $3 \times 3$ matrix over
  $\mathbb{Q}_3$.
-/

public section

namespace Papers.arxiv_2302_04429

open IsLocalRing IsNonarchimedeanLocalField MeasureTheory TauCeti
open scoped ValuativeRel IsNonarchimedeanLocalField

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private lemma nonneg_of_fin2 {e : Fin 2 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (i : Fin 2) :
    0 ≤ e i := by
  fin_cases i
  · exact he0
  · exact le_trans he0 he01

private lemma nonneg_of_fin3 {e : Fin 3 → ℤ} (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (i : Fin 3) : 0 ≤ e i := by
  fin_cases i
  · exact he0
  · exact le_trans he0 he01
  · exact le_trans he0 (le_trans he01 he12)

section DegreeOneDirect

/-- **`v2` Theorem 5.1** (`v1` Theorem 6.1,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1336-1340`) for the integral Siegel
series $S_0(B, s)^\chi$ in degree $n = 1$ ($B = (\alpha_1 \pi^{e_1})$ with
$\alpha_1 \in \mathfrak{o}_F^\times$ and $e_1 \ge 0$). -/
theorem siegelSeries_one_zero_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 1 → 𝒪[F]ˣ) (e : Fin 1 → ℤ) (he : 0 ≤ e 0) (s : ℂ) :
    let B : symSubmodule F 1 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, Nat.zero_lt_succ 1⟩ B s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0) * chiUnit h2u ϖ (α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ ((1 - s) * ((e 0 : ℂ) + 1) - (1 / 2 : ℂ)) := by
  intro B
  rw [siegelSeries_zero_chi_explicit_diag h2u hψ hc hϖ α e s]
  exact explicitSiegelZeroChi_one h2u hψ ϖ α e he s

/-- **`v2` Theorem 5.1** (`v1` Theorem 6.1,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1336-1340`) for any
$\mathrm{GL}_1(\mathfrak{o}_F)$-congruent $1 \times 1$ integral matrix
$B = {}^{\mathrm{T}} U (\alpha_1 \pi^{e_1}) U$. -/
theorem siegelSeries_one_zero_chi_congr [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (U : GL (Fin 1) 𝒪[F]) (α : Fin 1 → 𝒪[F]ˣ) (e : Fin 1 → ℤ) (he : 0 ≤ e 0) (s : ℂ) :
    let B : symSubmodule F 1 := symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, Nat.zero_lt_succ 1⟩ B s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
        chiNegOne h2u ϖ ^ (e 0) * chiUnit h2u ϖ (α 0) *
        (Nat.card 𝓀[F] : ℂ) ^ ((1 - s) * ((e 0 : ℂ) + 1) - (1 / 2 : ℂ)) := by
  intro B
  rw [siegelSeries_zero_chi_explicit h2u hψ hc hϖ U α e s]
  exact explicitSiegelZeroChi_one h2u hψ ϖ α e he s

/-- Normalization $S_1(B, s)^\chi = 1$ in degree $n = 1$ for integral $B$. -/
theorem siegelSeries_one_one_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 1 → 𝒪[F]ˣ) (e : Fin 1 → ℤ) (he : 0 ≤ e 0) (s : ℂ) :
    let B : symSubmodule F 1 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨1, Nat.lt_succ_self 1⟩ B s = 1 := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, Nat.lt_succ_self 1⟩ α
    (fun i ↦ Subsingleton.elim i 0 ▸ he) s]
  exact explicitSiegelSeriesChi_one_self h2u hψ ϖ α e s

end DegreeOneDirect

section DegreeTwoDirect

/-- **`v2` Theorem 5.2** (`v1` Theorem 6.2,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`, lines 1363–1364) for the
integral Siegel series $S_0(B, s)^\chi$ in degree $n = 2$ when $e_1 + e_2$ is even. -/
theorem siegelSeries_two_even_zero_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (hev : Even (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 2 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let m : ℕ := ((e 0 + e 1) / 2).toNat
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, Nat.zero_lt_succ 2⟩ B s =
      chiNegOne h2u ϖ *
        ((q - 1) * (∑ i ∈ Finset.Icc 1 m, q ^ ((3 - 2 * s) * (i : ℂ) - 2)) -
          q ^ ((3 - 2 * s) * ((m : ℂ) + 1) - 2)) := by
  intro B
  rw [siegelSeries_zero_chi_explicit_diag h2u hψ hc hϖ α e s]
  exact explicitSiegelZeroChi_two_even h2u hψ hc ϖ hϖ α e he0 he01 hev s

/-- **`v2` Theorem 5.2** (`v1` Theorem 6.2,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`, lines 1370–1371) for the
integral Siegel series $S_0(B, s)^\chi$ in degree $n = 2$ when $e_1 + e_2$ is odd. -/
theorem siegelSeries_two_odd_zero_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 2 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    let m : ℕ := ((e 0 + e 1 + 1) / 2).toNat
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, Nat.zero_lt_succ 2⟩ B s =
      chiNegOne h2u ϖ *
        ((q - 1) * (∑ i ∈ Finset.Icc 1 m, q ^ ((3 - 2 * s) * (i : ℂ) - 2)) +
          (chiNegOne h2u ϖ * chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (α 1)) *
            q ^ ((3 - 2 * s) * (((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) - (3 / 2 : ℂ))) := by
  intro B
  rw [siegelSeries_zero_chi_explicit_diag h2u hψ hc hϖ α e s]
  exact explicitSiegelZeroChi_two_odd h2u hψ hc ϖ hϖ α e he0 he01 hodd s

/-- Cleared-denominator form of **`v2` Theorem 5.2** (`v1` Theorem 6.2,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`, lines 1365–1366) for the
integral Siegel series $S_1(B, s)^\chi$ in degree $n = 2$ when $e_1 + e_2$ is even. -/
theorem siegelSeries_two_even_one_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (hev : Even (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 2 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (3 - 2 * s)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨1, by decide⟩ B s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
        chiUnit h2u ϖ (-α 0) * q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        ((1 - q ^ (2 - 2 * s)) *
          (1 - q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ))))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α (nonneg_of_fin2 he0 he01) s]
  exact explicitSiegelSeriesChi_two_even_one_mul h2u hψ ϖ α e he0 he01 hev s

/-- **`v2` Theorem 5.2** (`v1` Theorem 6.2,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`, lines 1365–1366) for the
integral Siegel series $S_1(B, s)^\chi$ in degree $n = 2$ when $e_1 + e_2$ is even. -/
theorem siegelSeries_two_even_one_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (hev : Even (e 0 + e 1)) (s : ℂ)
    (hq3 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s) ≠ 0) :
    let B : symSubmodule F 2 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) ⟨1, by decide⟩ B s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
        chiUnit h2u ϖ (-α 0) * q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        ((1 - q ^ (2 - 2 * s)) *
          (1 - q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)))) / (1 - q ^ (3 - 2 * s))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α (nonneg_of_fin2 he0 he01) s]
  exact explicitSiegelSeriesChi_two_even_one h2u hψ ϖ α e he0 he01 hev s hq3

/-- Cleared-denominator form of repaired **`v2` Theorem 5.2** (`v1` Theorem 6.2,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`, lines
1372–1375) for the integral Siegel series $S_1(B, s)^\chi$ in degree $n = 2$ when $e_1 + e_2$ is
odd. -/
theorem siegelSeries_two_odd_one_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 2 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (3 - 2 * s)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨1, by decide⟩ B s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
        chiUnit h2u ϖ (-α 0) * q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        (1 + chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s)) *
        (1 - chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s) +
          chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)) - (1 / 2 : ℂ)) -
          q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ) + 1))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α (nonneg_of_fin2 he0 he01) s]
  exact explicitSiegelSeriesChi_two_odd_one_mul h2u hψ ϖ α e he0 he01 hodd s

/-- Repaired **`v2` Theorem 5.2** (`v1` Theorem 6.2,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`, lines 1372–1375) for the
integral Siegel series $S_1(B, s)^\chi$ in degree $n = 2$ when $e_1 + e_2$ is odd. -/
theorem siegelSeries_two_odd_one_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 2 → 𝒪[F]ˣ) (e : Fin 2 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (hodd : Odd (e 0 + e 1)) (s : ℂ)
    (hq3 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (3 - 2 * s) ≠ 0) :
    let B : symSubmodule F 2 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) ⟨1, by decide⟩ B s =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
        chiUnit h2u ϖ (-α 0) * q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
        ((1 + chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s)) / (1 - q ^ (3 - 2 * s))) *
        (1 - chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s) +
          chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)) - (1 / 2 : ℂ)) -
          q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ) + 1))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α (nonneg_of_fin2 he0 he01) s]
  exact explicitSiegelSeriesChi_two_odd_one h2u hψ ϖ α e he0 he01 hodd s hq3

/-- Direct integral counterexample over $\mathbb{Q}_3$ to the printed final exponent
$(3/2 - s)(e_2 - e_1)$ in `v2` Theorem 5.2 (`v1` Theorem 6.2,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1358-1378`, lines 1372–1375). -/
theorem siegelSeries_two_odd_one_paper_ne_padicThree :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
    let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
    let ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let α : Fin 2 → 𝒪[ℚ_[3]]ˣ := fun _ ↦ 1
    let e : Fin 2 → ℤ := ![0, 1]
    let B : symSubmodule ℚ_[3] 2 :=
      symDiagonal fun i ↦ ((α i : 𝒪[ℚ_[3]]) : ℚ_[3]) * (ϖ : ℚ_[3]) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[ℚ_[3]] : ℂ)
    let s : ℂ := 2
    addCharConductor hψ = 0 ∧ TauCeti.normalizedValuation ℚ_[3] ϖ = .ofAdd 1 ∧
      0 ≤ e 0 ∧ e 0 ≤ e 1 ∧ Odd (e 0 + e 1) ∧ 1 - q ^ (3 - 2 * s) ≠ 0 ∧
      siegelSeries h2u (padicNegStdAddChar 3) (ramifiedQuadChar h2u ϖ)
          (ramifiedQuadChar_sq h2u ϖ) ⟨1, by decide⟩ B s ≠
        weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ *
          chiNegOne h2u ϖ ^ (e 0 + 1) * chiUnit h2u ϖ (-α 0) *
          q ^ (((3 / 2 : ℂ) - s) * ((e 0 : ℂ) + 1) + (e 0 : ℂ) / 2) *
          ((1 + chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s)) / (1 - q ^ (3 - 2 * s))) *
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) * q ^ (1 - s) +
            chiUnit h2u ϖ (-(α 0 * α 1)) *
              q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)) - (1 / 2 : ℂ)) -
            q ^ (((3 / 2 : ℂ) - s) * ((e 1 : ℂ) - (e 0 : ℂ)))) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
  have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
  dsimp only
  rcases explicitSiegelSeriesChi_two_odd_one_paper_ne_padicThree with
    ⟨hc, hϖ, he0, he01, hodd, hq3, hne⟩
  refine ⟨hc, hϖ, he0, he01, hodd, hq3, ?_⟩
  rw [siegelSeries_chi_explicit_diag _ (isSmoothUnitaryAddChar_padicNegStdAddChar 3) hc hϖ
    ⟨1, by decide⟩ (fun _ ↦ 1) (nonneg_of_fin2 he0 he01) 2]
  exact hne

end DegreeTwoDirect

section DegreeThreeDirect

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 0$, $e_1 + e_2$ even,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1399–1406):
cleared-denominator evaluation of $(1 - q^{-2s-1})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 0}(B, s)^\chi$
where $\mathrm{Wh}_{3, 0}(B, s)^\chi = S_{3, 0}(B, s + 2)^\chi$. -/
theorem siegelSeries_three_even_zero_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨0, by decide⟩ B (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
        chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
        (chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) * (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) *
            (1 - q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
          chiUnit h2u ϖ (-(α 2)) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) *
            q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s) * (1 - q ^ (-2 * s + 1)) *
            (q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) * (1 - q⁻¹) -
              q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s) * (1 - q ^ (-2 * s - 2)))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨0, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_even_zero_mul h2u hψ ϖ α e he0 he01 he12 hev s

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 0$, $e_1 + e_2$ even,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1399–1406):
explicit evaluation of $\mathrm{Wh}_{3, 0}(B, s)^\chi = S_{3, 0}(B, s + 2)^\chi$. -/
theorem siegelSeries_three_even_zero_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ)
    (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, by decide⟩ B (s + 2) =
      (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
          chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
          (chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) * (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) *
              (1 - q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
            chiUnit h2u ϖ (-(α 2)) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s) * (1 - q ^ (-2 * s + 1)) *
              (q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) * (1 - q⁻¹) -
                q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s) * (1 - q ^ (-2 * s - 2))))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨0, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_even_zero h2u hψ ϖ α e he0 he01 he12 hev s hqm hqp

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 0$, $e_1 + e_2$ odd,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1407–1417):
cleared-denominator evaluation of
$(1 - q^{-2s-1})(1 - q^{-2s})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 0}(B, s)^\chi$. -/
theorem siegelSeries_three_odd_zero_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨0, by decide⟩ B (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
        chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
        (chiUnit h2u ϖ (-(α 1)) *
            q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
            (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) -
          chiUnit h2u ϖ (α 0) *
            q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) ^ 2 *
            (q * (1 - q ^ (-2 * s - 1)) +
              chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ))) * (1 - q ^ (-2 * s + 1))) +
          chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
          chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s) *
            (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s + 1))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨0, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_odd_zero_mul h2u hψ ϖ α e he0 he01 he12 hodd s

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 0$, $e_1 + e_2$ odd,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1407–1417):
explicit evaluation of $\mathrm{Wh}_{3, 0}(B, s)^\chi = S_{3, 0}(B, s + 2)^\chi$. -/
theorem siegelSeries_three_odd_zero_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ)
    (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hq0 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨0, by decide⟩ B (s + 2) =
      (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
          chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
          (chiUnit h2u ϖ (-(α 1)) *
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
              (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) -
            chiUnit h2u ϖ (α 0) *
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
              (1 - q⁻¹) ^ 2 *
              (q * (1 - q ^ (-2 * s - 1)) +
                chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                  q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ))) * (1 - q ^ (-2 * s + 1))) +
            chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
            chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s) *
              (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s + 1)))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨0, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_odd_zero h2u hψ ϖ α e he0 he01 he12 hodd s hqm hq0 hqp

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 1$, $e_1 + e_2$ even,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1418–1426):
cleared-denominator evaluation of
$(1 - q^{-2s-1})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 1}(B, s)^\chi$. -/
theorem siegelSeries_three_even_one_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨1, by decide⟩ B (s + 2) =
      q ^ (-2 * s - 1) *
        (chiNegOne h2u ϖ * q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s - 1)) -
          chiNegOne h2u ϖ *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) *
            (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s - 2)) +
          chiUnit h2u ϖ (α 1 * α 2) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2) *
            q ^ (-((e 0 : ℂ) + (e 2 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
            (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) *
            (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) - ((e 1 : ℂ) - (e 0 : ℂ)) / 2))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_even_one_mul h2u hψ hc ϖ hϖ α e he0 he01 he12 hev s

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 1$, $e_1 + e_2$ even,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1418–1426):
explicit evaluation of $\mathrm{Wh}_{3, 1}(B, s)^\chi = S_{3, 1}(B, s + 2)^\chi$. -/
theorem siegelSeries_three_even_one_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ)
    (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨1, by decide⟩ B (s + 2) =
      q ^ (-2 * s - 1) * (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (chiNegOne h2u ϖ * q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s - 1)) -
          chiNegOne h2u ϖ *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) *
            (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s - 2)) +
          chiUnit h2u ϖ (α 1 * α 2) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2) *
            q ^ (-((e 0 : ℂ) + (e 2 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
            (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) *
            (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) - ((e 1 : ℂ) - (e 0 : ℂ)) / 2))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_even_one h2u hψ hc ϖ hϖ α e he0 he01 he12 hev s hqm hqp

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 1$, $e_1 + e_2$ odd,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1427–1438):
cleared-denominator evaluation of
$(1 - q^{-2s-1})(1 - q^{-2s})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 1}(B, s)^\chi$. -/
theorem siegelSeries_three_odd_one_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨1, by decide⟩ B (s + 2) =
      chiNegOne h2u ϖ * q ^ (-2 * s - 1) *
        (q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
          q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 3) / 2) *
            (1 - q ^ (-2 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) -
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s + (e 0 : ℂ)) *
            (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_odd_one_mul h2u hψ hc ϖ hϖ α e he0 he01 he12 hodd s

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 1$, $e_1 + e_2$ odd,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1427–1438):
explicit evaluation of $\mathrm{Wh}_{3, 1}(B, s)^\chi = S_{3, 1}(B, s + 2)^\chi$. -/
theorem siegelSeries_three_odd_one_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ)
    (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hq0 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨1, by decide⟩ B (s + 2) =
      chiNegOne h2u ϖ * q ^ (-2 * s - 1) *
        (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
          q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 3) / 2) *
            (1 - q ^ (-2 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) -
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s + (e 0 : ℂ)) *
            (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨1, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_odd_one h2u hψ hc ϖ hϖ α e he0 he01 he12 hodd s hqm hq0 hqp

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 2$, $e_1 + e_2$ even,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1439–1445):
cleared-denominator evaluation of $(1 - q^{-2s+1}) \mathrm{Wh}_{3, 2}(B, s)^\chi$. -/
theorem siegelSeries_three_even_two_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s + 1)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨2, by decide⟩ B (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
        q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ) - (1 / 2 : ℂ)) *
        (chiUnit h2u ϖ (-(α 0)) * q * (1 - q ^ (-2 * s - 1)) *
            (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
          chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) * chiUnit h2u ϖ (α 2) *
            q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
            (1 - q ^ (-2 * s + 1))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨2, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_even_two_mul h2u hψ ϖ α e he0 he01 he12 hev s

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 2$, $e_1 + e_2$ even,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1439–1445):
explicit evaluation of $\mathrm{Wh}_{3, 2}(B, s)^\chi = S_{3, 2}(B, s + 2)^\chi$. -/
theorem siegelSeries_three_even_two_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hev : Even (e 0 + e 1)) (s : ℂ)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨2, by decide⟩ B (s + 2) =
      (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
          q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ) - (1 / 2 : ℂ)) *
          (chiUnit h2u ϖ (-(α 0)) * q * (1 - q ^ (-2 * s - 1)) *
              (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
            chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) * chiUnit h2u ϖ (α 2) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q ^ (-2 * s + 1)))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨2, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_even_two h2u hψ ϖ α e he0 he01 he12 hev s hqp

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 2$, $e_1 + e_2$ odd,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1446–1454):
cleared-denominator evaluation of $(1 - q^{-2s})(1 - q^{-2s+1}) \mathrm{Wh}_{3, 2}(B, s)^\chi$. -/
theorem siegelSeries_three_odd_two_chi_mul [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) *
        siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
          ⟨2, by decide⟩ B (s + 2) =
      weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ e 0 *
        q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ)) *
        (chiUnit h2u ϖ (-(α 1)) *
            q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
            (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
            (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) +
          chiUnit h2u ϖ (α 0) * q ^ (1 / 2 : ℂ) * (1 - q ^ (-2 * s - 1)) *
            ((1 - q ^ (-2 * s)) -
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s +
                ((e 1 : ℂ) - (e 0 : ℂ) + 1) / 2) * (1 - q⁻¹)) -
          chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 2 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s + 1))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨2, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_odd_two_mul h2u hψ ϖ α e he0 he01 he12 hodd s

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 2$, $e_1 + e_2$ odd,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1446–1454):
explicit evaluation of $\mathrm{Wh}_{3, 2}(B, s)^\chi = S_{3, 2}(B, s + 2)^\chi$. -/
theorem siegelSeries_three_odd_two_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (hodd : Odd (e 0 + e 1)) (s : ℂ)
    (hq0 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    let q : ℂ := (Nat.card 𝓀[F] : ℂ)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        ⟨2, by decide⟩ B (s + 2) =
      (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ e 0 *
          q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ)) *
          (chiUnit h2u ϖ (-(α 1)) *
              q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
              (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) +
            chiUnit h2u ϖ (α 0) * q ^ (1 / 2 : ℂ) * (1 - q ^ (-2 * s - 1)) *
              ((1 - q ^ (-2 * s)) -
                q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s +
                  ((e 1 : ℂ) - (e 0 : ℂ) + 1) / 2) * (1 - q⁻¹)) -
            chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s + 1)))) := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨2, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_odd_two h2u hψ ϖ α e he0 he01 he12 hodd s hq0 hqp

/-- **`v2` Theorem 5.3** (`v1` Theorem 6.3, $n = 3$, $d = 3$,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`, lines 1396–1397):
$\mathrm{Wh}_{3, 3}(B, s)^\chi = S_{3, 3}(B, s + 2)^\chi = 1$. -/
theorem siegelSeries_three_three_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1)
    (he12 : e 1 ≤ e 2) (s : ℂ) :
    let B : symSubmodule F 3 := symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
      ⟨3, by decide⟩ B (s + 2) = 1 := by
  intro B
  rw [siegelSeries_chi_explicit_diag h2u hψ hc hϖ ⟨3, by decide⟩ α
    (nonneg_of_fin3 he0 he01 he12) (s + 2)]
  exact explicitSiegelSeriesChi_three_three h2u hψ ϖ α e (s + 2)

/-- Explicit right-hand side of **`v2` Theorem 5.3** (`v1` Theorem 6.3,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`) for
$\mathrm{Wh}_{3, d}(B, s)^\chi = S_{3, d}(B, s + 2)^\chi$ across all $d \in \{0, 1, 2, 3\}$ and
both parities of $e_1 + e_2$. -/
noncomputable def whittakerSiegelThreeChi (h2u : IsUnit (2 : 𝒪[F]))
    {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ) (ϖ : Fˣ) (d : Fin 4)
    (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ) (s : ℂ) : ℂ :=
  let q : ℂ := (Nat.card 𝓀[F] : ℂ)
  match d with
  | ⟨0, _⟩ =>
    if Even (e 0 + e 1) then
      (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
          chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
          (chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) * (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) *
              (1 - q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
            chiUnit h2u ϖ (-(α 2)) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s) * (1 - q ^ (-2 * s + 1)) *
              (q ^ (((e 0 : ℂ) + (e 1 : ℂ)) / 2) * (1 - q⁻¹) -
                q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s) * (1 - q ^ (-2 * s - 2)))))
    else
      (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ ^ 3 *
          chiNegOne h2u ϖ ^ e 0 * q ^ (-((e 0 : ℂ) + 3) * s - (5 / 2 : ℂ)) *
          (chiUnit h2u ϖ (-(α 1)) *
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
              (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) -
            chiUnit h2u ϖ (α 0) *
              q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
              (1 - q⁻¹) ^ 2 *
              (q * (1 - q ^ (-2 * s - 1)) +
                chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                  q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ))) * (1 - q ^ (-2 * s + 1))) +
            chiUnit h2u ϖ (α 0) * q ^ ((e 0 : ℂ) + 1) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
            chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s) *
              (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s + 1))))
  | ⟨1, _⟩ =>
    if Even (e 0 + e 1) then
      q ^ (-2 * s - 1) * (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (chiNegOne h2u ϖ * q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s - 1)) -
          chiNegOne h2u ϖ *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2 + 1) *
            (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s - 2)) +
          chiUnit h2u ϖ (α 1 * α 2) * chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2) *
            q ^ (-((e 0 : ℂ) + (e 2 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ)) / 2) *
            (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) *
            (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) - ((e 1 : ℂ) - (e 0 : ℂ)) / 2)))
    else
      chiNegOne h2u ϖ * q ^ (-2 * s - 1) *
        (1 - q ^ (-2 * s - 1))⁻¹ * (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (q * (1 - q ^ (-3 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 1)) -
          q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 3) / 2) *
            (1 - q ^ (-2 : ℤ)) * (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s - 2)) -
          chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
            q ^ (-((e 1 : ℂ) + (e 2 : ℂ)) * s + (e 0 : ℂ)) *
            (1 - q ^ (-2 * s)) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ) + 1) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q⁻¹) * (1 - q ^ (-2 * s + 1)) * (1 - q ^ (-2 * s - 2)) +
          (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) *
            chiUnit h2u ϖ (-(α 0 * α 1)) *
            q ^ (-((e 0 : ℂ) + (e 1 : ℂ)) * s + ((e 0 : ℂ) + (e 1 : ℂ) + 1) / 2) *
            (1 - q ^ (-2 * s - 2)) * (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)))
  | ⟨2, _⟩ =>
    if Even (e 0 + e 1) then
      (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ (e 0 + 1) *
          q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ) - (1 / 2 : ℂ)) *
          (chiUnit h2u ϖ (-(α 0)) * q * (1 - q ^ (-2 * s - 1)) *
              (1 - q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2)) +
            chiUnit h2u ϖ (α 0 * α 1) ^ (e 1 + e 2 + 1) * chiUnit h2u ϖ (α 2) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ)) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q ^ (-2 * s + 1))))
    else
      (1 - q ^ (-2 * s))⁻¹ * (1 - q ^ (-2 * s + 1))⁻¹ *
        (weilConstant hψ (two_ne_zero_of_isUnit_int h2u) ϖ * chiNegOne h2u ϖ ^ e 0 *
          q ^ (-((e 0 : ℂ) + 1) * s + (e 0 : ℂ)) *
          (chiUnit h2u ϖ (-(α 1)) *
              q ^ (-s * ((e 1 : ℂ) - (e 0 : ℂ)) + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q ^ (-2 * s - 1)) * (1 - q ^ (-2 * s + 1)) *
              (1 - chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
                q ^ (-s * ((e 2 : ℂ) - (e 1 : ℂ)))) +
            chiUnit h2u ϖ (α 0) * q ^ (1 / 2 : ℂ) * (1 - q ^ (-2 * s - 1)) *
              ((1 - q ^ (-2 * s)) -
                q ^ (-((e 1 : ℂ) - (e 0 : ℂ) + 1) * s +
                  ((e 1 : ℂ) - (e 0 : ℂ) + 1) / 2) * (1 - q⁻¹)) -
            chiUnit h2u ϖ (α 0) * chiUnit h2u ϖ (-(α 0 * α 1)) ^ (e 1 + e 2) *
              q ^ (-((e 2 : ℂ) - (e 0 : ℂ) + 1) * s + ((e 1 : ℂ) - (e 0 : ℂ)) / 2) *
              (1 - q⁻¹) * (1 - q ^ (-2 * s + 1))))
  | ⟨3, _⟩ => 1

/-- **Unified `v2` Theorem 5.3** (`v1` Theorem 6.3,
`On_the_calculation_of_the_ramified_Siegel_series_250901.tex:1395-1456`): for all $0 \le d \le 3$
and any $\mathrm{GL}_3(\mathfrak{o}_F)$-congruent integral matrix
$B = {}^{\mathrm{T}} U\,\mathrm{diag}(\alpha_1 \pi^{e_1}, \alpha_2 \pi^{e_2}, \alpha_3
\pi^{e_3})\,U$
with $0 \le e_1 \le e_2 \le e_3$, $\mathrm{Wh}_{3, d}(B, s)^\chi = S_{3, d}(B, s + 2)^\chi =
\mathrm{whittakerSiegelThreeChi}(B, s)$. -/
theorem siegelSeries_three_chi [MeasurableSpace F] [BorelSpace F]
    (h2u : IsUnit (2 : 𝒪[F])) {ψ : AddChar F ℂ} (hψ : IsSmoothUnitaryAddChar ψ)
    (hc : addCharConductor hψ = 0) {ϖ : Fˣ}
    (hϖ : TauCeti.normalizedValuation F ϖ = .ofAdd 1)
    (d : Fin 4) (U : GL (Fin 3) 𝒪[F]) (α : Fin 3 → 𝒪[F]ˣ) (e : Fin 3 → ℤ)
    (he0 : 0 ≤ e 0) (he01 : e 0 ≤ e 1) (he12 : e 1 ≤ e 2) (s : ℂ)
    (hqm : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s - 1) ≠ 0)
    (hq0 : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s) ≠ 0)
    (hqp : 1 - (Nat.card 𝓀[F] : ℂ) ^ (-2 * s + 1) ≠ 0) :
    let B : symSubmodule F 3 := symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i))
    siegelSeries h2u ψ (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ) d B (s + 2) =
      whittakerSiegelThreeChi h2u hψ ϖ d α e s := by
  intro B
  rw [show B = symCongrTranspose (U.val.map (algebraMap 𝒪[F] F))
      (symDiagonal fun i ↦ ((α i : 𝒪[F]) : F) * (ϖ : F) ^ (e i)) from rfl,
    siegelSeries_symCongrTranspose]
  rcases Int.even_or_odd (e 0 + e 1) with hev | hodd
  · fin_cases d
    · simp only [whittakerSiegelThreeChi, hev, ↓reduceIte]
      exact siegelSeries_three_even_zero_chi h2u hψ hc hϖ α e he0 he01 he12 hev s hqm hqp
    · simp only [whittakerSiegelThreeChi, hev, ↓reduceIte]
      exact siegelSeries_three_even_one_chi h2u hψ hc hϖ α e he0 he01 he12 hev s hqm hqp
    · simp only [whittakerSiegelThreeChi, hev, ↓reduceIte]
      exact siegelSeries_three_even_two_chi h2u hψ hc hϖ α e he0 he01 he12 hev s hqp
    · simp only [whittakerSiegelThreeChi]
      exact siegelSeries_three_three_chi h2u hψ hc hϖ α e he0 he01 he12 s
  · have hnev : ¬ Even (e 0 + e 1) := Int.not_even_iff_odd.mpr hodd
    fin_cases d
    · simp only [whittakerSiegelThreeChi, hnev, ↓reduceIte]
      exact siegelSeries_three_odd_zero_chi h2u hψ hc hϖ α e he0 he01 he12 hodd s hqm hq0 hqp
    · simp only [whittakerSiegelThreeChi, hnev, ↓reduceIte]
      exact siegelSeries_three_odd_one_chi h2u hψ hc hϖ α e he0 he01 he12 hodd s hqm hq0 hqp
    · simp only [whittakerSiegelThreeChi, hnev, ↓reduceIte]
      exact siegelSeries_three_odd_two_chi h2u hψ hc hϖ α e he0 he01 he12 hodd s hq0 hqp
    · simp only [whittakerSiegelThreeChi]
      exact siegelSeries_three_three_chi h2u hψ hc hϖ α e he0 he01 he12 s

end DegreeThreeDirect

section NonVacuityWitness

/-- **Unconditional Non-Degenerate Intended-Domain Witness (`ℚ_[3]`, degree $n = 3$):**
simultaneously inhabits all standing and local hypotheses of the paper on a non-degenerate
$3 \times 3$ integral symmetric matrix $B \in \mathrm{Sym}_3(\mathbb{Z}_3) \cap S_3(\mathbb{Q}_3)$
with distinct exponents $e = (2, 3, 4)$, non-trivial units $\alpha = (1, 1, 2)$, non-identity
involution $\sigma = (0\; 1) \in \mathfrak{S}_3$, two-block partition $L = [\{0, 1\}, \{2\}]$,
order-zero character $\psi = \mathrm{padicNegStdAddChar}\, 3$, ramified character
$\chi = \langle 3, \cdot \rangle$, non-vanishing denominators at $s = 2$, and full Bochner
integrability at $s + 2 = 4 > 3$. -/
theorem siegelSeries_intended_domain_nonvacuity_padicThree :
    let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
    let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
    have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
    let hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
    let h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
    let ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
    let α : Fin 3 → 𝒪[ℚ_[3]]ˣ := ![1, 1, h2u.unit]
    let e : Fin 3 → ℤ := ![2, 3, 4]
    let B : symSubmodule ℚ_[3] 3 :=
      symDiagonal fun i ↦ ((α i : 𝒪[ℚ_[3]]) : ℚ_[3]) * (ϖ : ℚ_[3]) ^ (e i)
    let σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
    let L : List (Finset (Fin 3)) := [{0, 1}, {2}]
    let ν : Fin L.length → ℤ := ![-2, 1]
    let q : ℂ := (Nat.card 𝓀[ℚ_[3]] : ℂ)
    let s : ℂ := 2
    addCharConductor hψ = 0 ∧
      TauCeti.normalizedValuation ℚ_[3] ϖ = .ofAdd 1 ∧
      (∀ x : ℚ_[3]ˣ, ramifiedQuadChar h2u ϖ x ^ 2 = 1) ∧
      ramifiedQuadChar h2u ϖ ≠ 1 ∧
      B ∈ symLattice ℚ_[3] 3 0 ∩ nondegSymSet ℚ_[3] 3 ∧
      0 ≤ e 0 ∧ e 0 ≤ e 1 ∧ e 1 ≤ e 2 ∧ Odd (e 0 + e 1) ∧
      σ ∈ involutionSet 3 ∧ σ ≠ 1 ∧
      L ∈ sigmaPartitions 3 σ ∧ ν ∈ nuIndexSet σ L L.length e ∧
      (1 - q ^ (-2 * s - 1) ≠ 0 ∧ 1 - q ^ (-2 * s) ≠ 0 ∧ 1 - q ^ (-2 * s + 1) ≠ 0) ∧
      (∀ d : Fin 4,
        Integrable (siegelIntegrand (padicNegStdAddChar 3)
          (siegelBasisFun h2u 3 (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
            ((s + 2) - ((3 : ℂ) + 1) / 2) d : GLSymplectic (Fin 3) ℚ_[3] → ℂ) B)
          (symAddHaar ℚ_[3] 3) ∧
        siegelSeries h2u (padicNegStdAddChar 3) (ramifiedQuadChar h2u ϖ)
          (ramifiedQuadChar_sq h2u ϖ) d B (s + 2) =
          whittakerSiegelThreeChi h2u hψ ϖ d α e s) := by
  let _ : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  let _ : MeasurableSpace ℚ_[3] := borel ℚ_[3]
  have _ : BorelSpace ℚ_[3] := ⟨rfl⟩
  dsimp only
  set hψ := isSmoothUnitaryAddChar_padicNegStdAddChar 3
  set h2u : IsUnit (2 : 𝒪[ℚ_[3]]) := Padic.isUnit_two_integerRing (by decide)
  set ϖ : ℚ_[3]ˣ := Units.mk0 (3 : ℚ_[3]) (by norm_num)
  set α : Fin 3 → 𝒪[ℚ_[3]]ˣ := ![1, 1, h2u.unit]
  set e : Fin 3 → ℤ := ![2, 3, 4]
  set B : symSubmodule ℚ_[3] 3 :=
    symDiagonal fun i ↦ ((α i : 𝒪[ℚ_[3]]) : ℚ_[3]) * (ϖ : ℚ_[3]) ^ (e i)
  set σ : Equiv.Perm (Fin 3) := Equiv.swap 0 1
  set L : List (Finset (Fin 3)) := [{0, 1}, {2}]
  set ν : Fin L.length → ℤ := ![-2, 1]
  have hc : addCharConductor hψ = 0 := addCharConductor_padicNegStdAddChar 3
  have hϖ : TauCeti.normalizedValuation ℚ_[3] ϖ = .ofAdd 1 :=
    (isUniformizer_def ϖ).mp (TauCeti.Padic.isUniformizer_natCast_self 3)
  have hϖ_int : (ϖ : ℚ_[3]) ∈ 𝒪[ℚ_[3]] := by norm_num [ϖ]
  have hB : B ∈ symLattice ℚ_[3] 3 0 ∩ nondegSymSet ℚ_[3] 3 := by
    refine ⟨?_, ?_⟩
    · rw [symLattice_zero]; intro i j
      simp only [B, coe_symDiagonal]
      by_cases hij : i = j
      · subst hij
        simp only [Matrix.diagonal_apply_eq]
        refine Subring.mul_mem _ (α i).1.2 ?_
        fin_cases i
        · simp [e, Subring.pow_mem _ hϖ_int 2]
        · simp [e, Subring.pow_mem _ hϖ_int 3]
        · simp [e, Subring.pow_mem _ hϖ_int 4]
      · simp only [Matrix.diagonal_apply_ne _ hij, zero_mem]
    · rw [mem_nondegSymSet_iff]
      simp only [B, coe_symDiagonal, Matrix.det_diagonal, Fin.prod_univ_three]
      have hu0 : ((α 0 : 𝒪[ℚ_[3]]) : ℚ_[3]) ≠ 0 := by simp [α]
      have hu1 : ((α 1 : 𝒪[ℚ_[3]]) : ℚ_[3]) ≠ 0 := by simp [α]
      have hu2 : ((α 2 : 𝒪[ℚ_[3]]) : ℚ_[3]) ≠ 0 := by
        have h2eq : ((h2u.unit : 𝒪[ℚ_[3]]) : ℚ_[3]) = 2 := congrArg Subtype.val h2u.unit_spec
        change ((h2u.unit : 𝒪[ℚ_[3]]) : ℚ_[3]) ≠ 0
        rw [h2eq]
        norm_num
      have hϖ0 : (ϖ : ℚ_[3]) ≠ 0 := by norm_num [ϖ]
      exact mul_ne_zero (mul_ne_zero
        (mul_ne_zero hu0 (zpow_ne_zero (e 0) hϖ0))
        (mul_ne_zero hu1 (zpow_ne_zero (e 1) hϖ0)))
        (mul_ne_zero hu2 (zpow_ne_zero (e 2) hϖ0))
  have he0 : 0 ≤ e 0 := by decide
  have he01 : e 0 ≤ e 1 := by decide
  have he12 : e 1 ≤ e 2 := by decide
  have hodd : Odd (e 0 + e 1) := by decide
  have hσ : σ ∈ involutionSet 3 := by
    rw [mem_involutionSet_iff]; ext i; fin_cases i <;> rfl
  have hσ_ne : σ ≠ 1 := by
    intro h
    have h0 := congrArg (fun f : Equiv.Perm (Fin 3) ↦ f 0) h
    simp [σ] at h0
  have hL : L ∈ sigmaPartitions 3 σ := by
    rw [mem_sigmaPartitions_iff, isSigmaPartition_def]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro S hS
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl <;> decide
    · simp only [L, List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
        forall_eq, List.Pairwise.nil, and_true]
      decide
    · intro S hS i hi
      simp only [L, List.mem_cons, List.not_mem_nil, or_false] at hS
      rcases hS with rfl | rfl
      · fin_cases i <;> simp [σ] at hi ⊢
      · have hi2 : i = 2 := by simpa using hi
        subst hi2
        decide
    · decide
  have hν : ν ∈ nuIndexSet σ L L.length e := by
    rw [mem_nuIndexSet_iff]
    refine ⟨fun l hl ↦ ?_, fun l ↦ ?_⟩
    · fin_cases l
      · simp at hl
      · decide
    · have hbl0 : blockLowerBound σ (L.getD 0 ∅) e = 2 := by
        change blockLowerBound (Equiv.swap (0 : Fin 3) 1) ({0, 1} : Finset (Fin 3)) e = 2
        rw [blockLowerBound_three_pair_swap (by decide : (0 : Fin 3) < 1) e he01]
        decide
      have hbl1 : blockLowerBound σ (L.getD 1 ∅) e = 5 := by
        change blockLowerBound (Equiv.swap (0 : Fin 3) 1) ({2} : Finset (Fin 3)) e = 5
        rw [blockLowerBound_three_single (Equiv.swap (0 : Fin 3) 1) 2 (by decide) e]
        decide
      fin_cases l
      · change -blockLowerBound σ (L.getD 0 ∅) e ≤ _ ∧ _
        rw [hbl0]
        decide
      · change -blockLowerBound σ (L.getD 1 ∅) e ≤ _ ∧ _
        rw [hbl1]
        decide
  have hq_val : (Nat.card 𝓀[ℚ_[3]] : ℂ) = 3 := by
    rw [Padic.natCard_residueField]; norm_num
  have hqm : 1 - (Nat.card 𝓀[ℚ_[3]] : ℂ) ^ (-2 * (2 : ℂ) - 1) ≠ 0 := by
    rw [hq_val, show (-2 * (2 : ℂ) - 1) = (-5 : ℤ) by norm_num, Complex.cpow_intCast]
    norm_num
  have hq0 : 1 - (Nat.card 𝓀[ℚ_[3]] : ℂ) ^ (-2 * (2 : ℂ)) ≠ 0 := by
    rw [hq_val, show (-2 * (2 : ℂ)) = (-4 : ℤ) by norm_num, Complex.cpow_intCast]
    norm_num
  have hqp : 1 - (Nat.card 𝓀[ℚ_[3]] : ℂ) ^ (-2 * (2 : ℂ) + 1) ≠ 0 := by
    rw [hq_val, show (-2 * (2 : ℂ) + 1) = (-3 : ℤ) by norm_num, Complex.cpow_intCast]
    norm_num
  refine ⟨hc, hϖ, ramifiedQuadChar_sq h2u ϖ, ramifiedQuadChar_ne_one h2u hϖ,
    hB, he0, he01, he12, hodd, hσ, hσ_ne, hL, hν, ⟨hqm, hq0, hqp⟩, fun d ↦ ?_⟩
  refine ⟨integrable_siegelIntegrand_of_re_gt hψ
      (siegelBasisFun h2u 3 (ramifiedQuadChar h2u ϖ) (ramifiedQuadChar_sq h2u ϖ)
        (((2 : ℂ) + 2) - ((3 : ℂ) + 1) / 2) d).2 B (by norm_num), ?_⟩
  have hmain := siegelSeries_three_chi h2u hψ hc hϖ d 1 α e he0 he01 he12 2 hqm hq0 hqp
  dsimp only at hmain
  have hB1 : symCongrTranspose ((1 : GL (Fin 3) 𝒪[ℚ_[3]]).val.map (algebraMap 𝒪[ℚ_[3]] ℚ_[3])) B =
      B := by
    simp [symCongrTranspose_def, symCongr_one]
  rwa [hB1] at hmain

end NonVacuityWitness

end Papers.arxiv_2302_04429
