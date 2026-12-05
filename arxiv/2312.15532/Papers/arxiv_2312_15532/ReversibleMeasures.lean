module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesco Casini, Rouven Frassek, Cristian
   Giardinà, "Duality for the multispecies stirring process with open boundaries",
   arXiv:2312.15532 (v1), https://arxiv.org/abs/2312.15532. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/
public import Mathlib.Data.Nat.Choose.Multinomial
public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.ProbabilityMassFunction.Basic
public import TauCeti.Probability.Distributions.Multinomial.Basic
public import Papers.arxiv_2312_15532.ProcessGenerator

/-!
# Reversible Multinomial Measures for the Open Multispecies Stirring Process

Formalizes Section 2.3 (including Remark 1) of Francesco Casini, Rouven Frassek, and Cristian
Giardinà, *Duality for the multispecies stirring process with open boundaries*
(`arXiv:2312.15532v1`), under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2312_15532.totalReservoirRate`,
  `Papers.arxiv_2312_15532.reservoirDensity`: total reservoir rate $|\alpha^x|$ and normalized
  reservoir density $\rho_A^x = \alpha_A^x / |\alpha^x|$.
- `Papers.arxiv_2312_15532.siteMultinomialPMF`,
  `Papers.arxiv_2312_15532.reversibleMeasurePMF`: single-site multinomial probability mass
  function and homogeneous product reversible measure $\mu_{\mathrm{rev}}$, bridged to
  `Nat.multinomial` and `TauCeti.Probability.multinomialWeightReal`.
- `Papers.arxiv_2312_15532.isProbDist_reversibleMeasurePMF`: proof that $\mu_{\mathrm{rev}}$ is a
  genuine probability distribution (`ProbabilityTheory.IsProbDist`) whenever $\rho$ lies in the
  probability simplex.
- `Papers.arxiv_2312_15532.isReversibleMeasure_stirringGeneratorMatrix_of_const`: detailed-balance
  reversibility of the stirring generator under site-independent reservoir parameters.
- `Papers.arxiv_2312_15532.remark_reversibility_cond_iff_reservoirDensity_eq`,
  `Papers.arxiv_2312_15532.isReversibleMeasure_stirringGeneratorMatrix_of_proportional`:
  characterization and detailed-balance reversibility under the generalized condition of Remark 1.

## Source correspondence

- Section 2.3: `\eqref{reversibilityCondition}`, `\eqref{reversibleMeasure}`, `\eqref{rhox}`,
  and Remark 1 (`\label{rem-rev}`, `\eqref{cond-gen}`).

## Formalization Notes

None in Section 2.3.
-/

@[expose] public section

namespace Papers.arxiv_2312_15532

open Finset BigOperators Matrix ProbabilityTheory

/-! ### Reservoir densities and multinomial product measures (Section 2.3) -/

/-- Total reservoir rate $|\alpha^x| = \sum_{A=1}^N \alpha_A^x$ at site $x$. -/
def totalReservoirRate {N : ℕ} (αx : Fin N → ℝ) : ℝ :=
  ∑ A : Fin N, αx A

@[simp, grind =]
theorem totalReservoirRate_apply {N : ℕ} (αx : Fin N → ℝ) :
    totalReservoirRate αx = ∑ A : Fin N, αx A := rfl

/-- Reservoir density $\rho_A^x = \alpha_A^x / |\alpha^x|$ at site $x$ (equation `\eqref{rhox}`). -/
noncomputable def reservoirDensity {N : ℕ} (αx : Fin N → ℝ) (A : Fin N) : ℝ :=
  αx A / totalReservoirRate αx

@[simp, grind =]
theorem reservoirDensity_apply {N : ℕ} (αx : Fin N → ℝ) (A : Fin N) :
    reservoirDensity αx A = αx A / totalReservoirRate αx := rfl

theorem sum_reservoirDensity {N : ℕ} {αx : Fin N → ℝ} (hpos : totalReservoirRate αx ≠ 0) :
    ∑ A : Fin N, reservoirDensity αx A = 1 := by
  simp only [reservoirDensity_apply, ← sum_div]
  exact div_self hpos

theorem reservoirDensity_nonneg {N : ℕ} {αx : Fin N → ℝ} (hα : ∀ A : Fin N, 0 ≤ αx A)
    (A : Fin N) : 0 ≤ reservoirDensity αx A :=
  div_nonneg (hα A) (sum_nonneg fun B _ ↦ hα B)

/-- Single-site multinomial probability mass function
$\mu_{\mathrm{rev}}^x(n^x) = \binom{\nu}{n_1^x, \dots, n_N^x} \prod_{A=1}^N \rho_A^{n_A^x}$. -/
def siteMultinomialPMF {N : ℕ} (ν : ℕ) (ρ : Fin N → ℝ) (n : SiteOccupation N ν) : ℝ :=
  (Nat.multinomial univ n : ℝ) * ∏ A : Fin N, ρ A ^ n A

theorem siteMultinomialPMF_def {N : ℕ} (ν : ℕ) (ρ : Fin N → ℝ) (n : SiteOccupation N ν) :
    siteMultinomialPMF ν ρ n = (Nat.multinomial univ n : ℝ) * ∏ A : Fin N, ρ A ^ n A := rfl

/-- Explicit factorial formula
$\mu_{\mathrm{rev}}^x(n^x) = \frac{\nu!}{\prod_{A=1}^N n_A^x!} \prod_{A=1}^N \rho_A^{n_A^x}$. -/
theorem siteMultinomialPMF_eq_factorial_div {N : ℕ} (ν : ℕ) (ρ : Fin N → ℝ)
    (n : SiteOccupation N ν) :
    siteMultinomialPMF ν ρ n =
      ((ν.factorial : ℝ) / ∏ A : Fin N, ((n A).factorial : ℝ)) * ∏ A : Fin N, ρ A ^ n A := by
  rw [siteMultinomialPMF_def]
  congr 1
  have hprod_pos : (0 : ℝ) < ∏ A : Fin N, ((n A).factorial : ℝ) :=
    prod_pos fun A _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)
  rw [eq_div_iff hprod_pos.ne']
  have hspec := Nat.multinomial_spec univ n
  rw [n.sum_count, mul_comm] at hspec
  exact_mod_cast hspec

/-- Compatibility of `siteMultinomialPMF` with `TauCeti.Probability.multinomialWeightReal`. -/
theorem siteMultinomialPMF_eq_multinomialWeightReal {N : ℕ} (ν : ℕ) (w : Fin N → NNReal)
    (n : SiteOccupation N ν) :
    siteMultinomialPMF ν (fun A ↦ (w A : ℝ)) n =
      TauCeti.Probability.multinomialWeightReal w n := by
  rw [siteMultinomialPMF_def, TauCeti.Probability.multinomialWeightReal_def]

theorem sum_siteMultinomialPMF {N : ℕ} (ν : ℕ) (ρ : Fin N → ℝ) :
    ∑ n : SiteOccupation N ν, siteMultinomialPMF ν ρ n = (∑ A : Fin N, ρ A) ^ ν := by
  rw [Finset.sum_pow_eq_sum_piAntidiag univ ρ ν,
    Finset.piAntidiag_univ_fin_eq_antidiagonalTuple]
  rw [← Equiv.sum_comp (siteOccupationEquivAntidiagonalTuple N ν).symm]
  simpa [siteMultinomialPMF_def, Finset.univ_eq_attach] using
    (Finset.sum_attach (Finset.Nat.antidiagonalTuple N ν)
      (fun k ↦ (Nat.multinomial univ k : ℝ) * ∏ i : Fin N, ρ i ^ k i))

theorem isProbDist_siteMultinomialPMF {N : ℕ} (ν : ℕ) {ρ : Fin N → ℝ}
    (hρ_nonneg : ∀ A : Fin N, 0 ≤ ρ A) (hρ_sum : ∑ A : Fin N, ρ A = 1) :
    IsProbDist (siteMultinomialPMF ν ρ) := by
  refine ⟨fun n ↦ mul_nonneg (Nat.cast_nonneg _)
    (prod_nonneg fun A _ ↦ pow_nonneg (hρ_nonneg A) _), ?_⟩
  rw [sum_siteMultinomialPMF, hρ_sum, one_pow]

/-- Homogeneous product multinomial measure $\mu_{\mathrm{rev}}(\mathbf{n}) =
\prod_{x \in V} \mu_{\mathrm{rev}}^x(n^x)$ on $\Omega$ (equation `\eqref{reversibleMeasure}`). -/
def reversibleMeasurePMF {V : Type*} [Fintype V] {N : ℕ} (ν : ℕ) (ρ : Fin N → ℝ)
    (n : StirringConfig V N ν) : ℝ :=
  ∏ x : V, siteMultinomialPMF ν ρ (n x)

theorem reversibleMeasurePMF_def {V : Type*} [Fintype V] {N : ℕ} (ν : ℕ) (ρ : Fin N → ℝ)
    (n : StirringConfig V N ν) :
    reversibleMeasurePMF ν ρ n = ∏ x : V, siteMultinomialPMF ν ρ (n x) := rfl

/-- The homogeneous product multinomial distribution $\mu_{\mathrm{rev}}$ is a valid probability
distribution on $\Omega$ whenever $\rho$ lies in the probability simplex. -/
theorem isProbDist_reversibleMeasurePMF {V : Type*} [Fintype V] [DecidableEq V] {N : ℕ} (ν : ℕ)
    {ρ : Fin N → ℝ} (hρ_nonneg : ∀ A : Fin N, 0 ≤ ρ A) (hρ_sum : ∑ A : Fin N, ρ A = 1) :
    IsProbDist (reversibleMeasurePMF (V := V) ν ρ) := by
  have hsite := isProbDist_siteMultinomialPMF ν hρ_nonneg hρ_sum
  refine ⟨fun n ↦ prod_nonneg fun x _ ↦ hsite.1 (n x), ?_⟩
  simpa [reversibleMeasurePMF_def] using
    (Fintype.prod_sum (fun (_ : V) (m : SiteOccupation N ν) ↦ siteMultinomialPMF ν ρ m)).symm.trans
      (by simp [hsite.2])

/-! ### Detailed balance and Remark 1 -/

/-- Key single-site multinomial detailed-balance identity:
$\mu_{\mathrm{rev}}^x(n) \cdot \rho_A \cdot n_B =
 \mu_{\mathrm{rev}}^x(n + \delta_A - \delta_B) \cdot \rho_B \cdot (n + \delta_A - \delta_B)_A$. -/
theorem siteMultinomialPMF_mul_transfer {N ν : ℕ} (ρ : Fin N → ℝ) (n : SiteOccupation N ν)
    {A B : Fin N} (hB : 0 < n B) :
    siteMultinomialPMF ν ρ n * (ρ A * (n B : ℝ)) =
      siteMultinomialPMF ν ρ (siteTransfer n A B) * (ρ B * (siteTransfer n A B A : ℝ)) := by
  by_cases hAB : A = B
  · subst hAB; simp
  have hmA : siteTransfer n A B A = n A + 1 := by
    rw [siteTransfer_apply_of_pos hB]
    simp [hAB]
  have hmB : siteTransfer n A B B = n B - 1 := by
    rw [siteTransfer_apply_of_pos hB]
    simp [Ne.symm hAB]
  have hmC : ∀ C : Fin N, C ≠ A → C ≠ B → siteTransfer n A B C = n C := by
    intro C hCA hCB
    rw [siteTransfer_apply_of_pos hB]
    simp [hCA, hCB]
  rw [siteMultinomialPMF_eq_factorial_div, siteMultinomialPMF_eq_factorial_div, hmA]
  set s : Finset (Fin N) := (univ.erase A).erase B
  have hprod_fact_n : ∏ C : Fin N, ((n C).factorial : ℝ) =
      ((n A).factorial : ℝ) * ((n B).factorial : ℝ) * ∏ C ∈ s, ((n C).factorial : ℝ) := by
    have h1 := (Finset.mul_prod_erase univ (fun C ↦ ((n C).factorial : ℝ)) (mem_univ A)).symm
    have h2 := (Finset.mul_prod_erase (univ.erase A) (fun C ↦ ((n C).factorial : ℝ))
      (mem_erase.mpr ⟨Ne.symm hAB, mem_univ B⟩)).symm
    rw [h1, h2, mul_assoc]
  have hprod_fact_m : ∏ C : Fin N, ((siteTransfer n A B C).factorial : ℝ) =
      (((n A + 1).factorial : ℝ)) * (((n B - 1).factorial : ℝ)) *
        ∏ C ∈ s, ((n C).factorial : ℝ) := by
    have h1 := (Finset.mul_prod_erase univ
      (fun C ↦ ((siteTransfer n A B C).factorial : ℝ)) (mem_univ A)).symm
    have h2 := (Finset.mul_prod_erase (univ.erase A)
      (fun C ↦ ((siteTransfer n A B C).factorial : ℝ))
      (mem_erase.mpr ⟨Ne.symm hAB, mem_univ B⟩)).symm
    have hs : ∏ C ∈ s, ((siteTransfer n A B C).factorial : ℝ) =
        ∏ C ∈ s, ((n C).factorial : ℝ) := by
      refine prod_congr rfl fun C hC ↦ ?_
      have hCB : C ≠ B := (mem_erase.mp hC).1
      have hCA : C ≠ A := (mem_erase.mp (mem_erase.mp hC).2).1
      rw [hmC C hCA hCB]
    rw [h1, h2, hmA, hmB, hs, mul_assoc]
  have hprod_pow_n : ∏ C : Fin N, ρ C ^ n C =
      ρ A ^ n A * ρ B ^ n B * ∏ C ∈ s, ρ C ^ n C := by
    have h1 := (Finset.mul_prod_erase univ (fun C ↦ ρ C ^ n C) (mem_univ A)).symm
    have h2 := (Finset.mul_prod_erase (univ.erase A) (fun C ↦ ρ C ^ n C)
      (mem_erase.mpr ⟨Ne.symm hAB, mem_univ B⟩)).symm
    rw [h1, h2, mul_assoc]
  have hprod_pow_m : ∏ C : Fin N, ρ C ^ siteTransfer n A B C =
      ρ A ^ (n A + 1) * ρ B ^ (n B - 1) * ∏ C ∈ s, ρ C ^ n C := by
    have h1 := (Finset.mul_prod_erase univ (fun C ↦ ρ C ^ siteTransfer n A B C) (mem_univ A)).symm
    have h2 := (Finset.mul_prod_erase (univ.erase A) (fun C ↦ ρ C ^ siteTransfer n A B C)
      (mem_erase.mpr ⟨Ne.symm hAB, mem_univ B⟩)).symm
    have hs : ∏ C ∈ s, ρ C ^ siteTransfer n A B C = ∏ C ∈ s, ρ C ^ n C := by
      refine prod_congr rfl fun C hC ↦ ?_
      have hCB : C ≠ B := (mem_erase.mp hC).1
      have hCA : C ≠ A := (mem_erase.mp (mem_erase.mp hC).2).1
      rw [hmC C hCA hCB]
    rw [h1, h2, hmA, hmB, hs, mul_assoc]
  have hfA : ((n A + 1).factorial : ℝ) = ((n A : ℝ) + 1) * ((n A).factorial : ℝ) := by
    exact_mod_cast Nat.factorial_succ (n A)
  have hfB : ((n B).factorial : ℝ) = (n B : ℝ) * (((n B - 1).factorial : ℝ)) := by
    rcases k_eq : n B with _ | k
    · omega
    · simpa using (by exact_mod_cast Nat.factorial_succ k :
        (((k + 1).factorial : ℝ) = ((k + 1 : ℕ) : ℝ) * (k.factorial : ℝ)))
  have hpB : ρ B ^ (n B - 1) * ρ B = ρ B ^ n B := by
    rcases k_eq : n B with _ | k
    · omega
    · simp [pow_succ]
  have hpos1 : ((n A).factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpos2 : (((n B - 1).factorial : ℝ)) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hpos3 : (∏ C ∈ s, ((n C).factorial : ℝ)) ≠ 0 :=
    (prod_pos fun C _ ↦ Nat.cast_pos.mpr (Nat.factorial_pos _)).ne'
  have hposA1 : ((n A : ℝ) + 1) ≠ 0 := by positivity
  have hposB : (n B : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hB.ne'
  rw [hprod_fact_n, hprod_fact_m, hprod_pow_n, hprod_pow_m, hfA, hfB, Nat.cast_add, Nat.cast_one]
  field_simp
  rw [pow_succ, ← hpB]
  ring

/-- Every edge generator $\mathcal{L}_{x,y}$ satisfies detailed balance with respect to
$\mu_{\mathrm{rev}}$ for any parameter vector $\rho$. -/
theorem isReversibleMeasure_edgeGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (x y : V) (ρ : Fin N → ℝ) :
    IsReversibleMeasure (edgeGeneratorMatrix x y) (reversibleMeasurePMF (V := V) ν ρ) := by
  rw [isReversibleMeasure_iff]
  intro n m
  by_cases hnm : n = m
  · subst hnm; rfl
  rw [edgeGeneratorMatrix_def, jumpRateMatrix_of_ne _ hnm, jumpRateMatrix_of_ne _ (Ne.symm hnm)]
  by_cases hxy : x = y
  · subst hxy
    have h01 : edgeRateKernel x x n m = 0 := by
      simp [edgeRateKernel_apply, Ne.symm hnm]
    have h02 : edgeRateKernel x x m n = 0 := by
      simp [edgeRateKernel_apply, hnm]
    rw [h01, h02, mul_zero, mul_zero]
  simp only [edgeRateKernel_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
  simp only [mul_ite, mul_zero]
  by_cases hpos : 0 < n x A ∧ 0 < n y B
  · rcases hpos with ⟨hxA, hyB⟩
    by_cases hm : m = swapSites n x y A B
    · subst hm
      have hback : n = swapSites (swapSites n x y A B) x y B A :=
        (swapSites_involutive hxA hyB).symm
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hback h]
      set rest : Finset V := (univ.erase x).erase y
      have hfac : ∀ cfg : StirringConfig V N ν, reversibleMeasurePMF ν ρ cfg =
          siteMultinomialPMF ν ρ (cfg x) * siteMultinomialPMF ν ρ (cfg y) *
            ∏ z ∈ rest, siteMultinomialPMF ν ρ (cfg z) := by
        intro cfg
        rw [reversibleMeasurePMF_def]
        have h1 := (Finset.mul_prod_erase univ
          (fun z ↦ siteMultinomialPMF ν ρ (cfg z)) (mem_univ x)).symm
        have h2 := (Finset.mul_prod_erase (univ.erase x)
          (fun z ↦ siteMultinomialPMF ν ρ (cfg z))
          (mem_erase.mpr ⟨Ne.symm hxy, mem_univ y⟩)).symm
        rw [h1, h2, mul_assoc]
      rw [hfac n, hfac (swapSites n x y A B), swapSites_left n hxy, swapSites_right n hxy]
      have hrest : ∏ z ∈ rest, siteMultinomialPMF ν ρ (swapSites n x y A B z) =
          ∏ z ∈ rest, siteMultinomialPMF ν ρ (n z) := by
        refine prod_congr rfl fun z hz ↦ ?_
        have hzy : z ≠ y := (mem_erase.mp hz).1
        have hzx : z ≠ x := (mem_erase.mp (mem_erase.mp hz).2).1
        rw [swapSites_other n hzx hzy]
      rw [hrest]
      have hx_db := siteMultinomialPMF_mul_transfer ρ (n x) (A := B) hxA
      have hy_db := siteMultinomialPMF_mul_transfer ρ (n y) (A := A) hyB
      by_cases hρA : ρ A = 0
      · have h0x : siteMultinomialPMF ν ρ (n x) = 0 := by
          rw [siteMultinomialPMF_def]
          have hp : ∏ C : Fin N, ρ C ^ n x C = 0 :=
            prod_eq_zero (mem_univ A) (by rw [hρA, zero_pow hxA.ne'])
          rw [hp, mul_zero]
        have h0y : siteMultinomialPMF ν ρ (siteTransfer (n y) A B) = 0 := by
          rw [siteMultinomialPMF_def]
          have hp : ∏ C : Fin N, ρ C ^ siteTransfer (n y) A B C = 0 :=
            prod_eq_zero (mem_univ A)
              (by rw [hρA, zero_pow (siteTransfer_pos hyB).ne'])
          rw [hp, mul_zero]
        rw [h0x, h0y]; ring
      · by_cases hρB : ρ B = 0
        · have h0y : siteMultinomialPMF ν ρ (n y) = 0 := by
            rw [siteMultinomialPMF_def]
            have hp : ∏ C : Fin N, ρ C ^ n y C = 0 :=
              prod_eq_zero (mem_univ B) (by rw [hρB, zero_pow hyB.ne'])
            rw [hp, mul_zero]
          have h0x : siteMultinomialPMF ν ρ (siteTransfer (n x) B A) = 0 := by
            rw [siteMultinomialPMF_def]
            have hp : ∏ C : Fin N, ρ C ^ siteTransfer (n x) B A C = 0 :=
              prod_eq_zero (mem_univ B)
                (by rw [hρB, zero_pow (siteTransfer_pos hxA).ne'])
            rw [hp, mul_zero]
          rw [h0y, h0x]; ring
        · have hprod_db := congrArg₂ (· * ·) hx_db hy_db
          have hcancel : ρ A * ρ B ≠ 0 := mul_ne_zero hρA hρB
          apply mul_left_cancel₀ hcancel
          linear_combination hprod_db * (∏ z ∈ rest, siteMultinomialPMF ν ρ (n z))
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      by_cases hback : n = swapSites m x y B A
      · by_cases hmpos : 0 < m x B ∧ 0 < m y A
        · exfalso
          apply hm
          rw [hback, swapSites_involutive hmpos.1 hmpos.2]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hback h]
          rcases not_and_or.mp hmpos with hmB | hmA
          · simp [Nat.eq_zero_of_not_pos hmB]
          · simp [Nat.eq_zero_of_not_pos hmA]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hback]
  · have hzero_lhs : (if m = swapSites n x y A B then
        reversibleMeasurePMF ν ρ n * ((n x A : ℝ) * (n y B : ℝ)) else 0) = 0 := by
      rcases not_and_or.mp hpos with hx0 | hy0
      · simp [Nat.eq_zero_of_not_pos hx0]
      · simp [Nat.eq_zero_of_not_pos hy0]
    rw [hzero_lhs]
    by_cases hback : n = swapSites m x y B A
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hback h]
      by_cases hmpos : 0 < m x B ∧ 0 < m y A
      · exfalso
        apply hpos
        rw [hback, swapSites_left m hxy, swapSites_right m hxy]
        exact ⟨siteTransfer_pos hmpos.1, siteTransfer_pos hmpos.2⟩
      · rcases not_and_or.mp hmpos with hmB | hmA
        · simp [Nat.eq_zero_of_not_pos hmB]
        · simp [Nat.eq_zero_of_not_pos hmA]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hback]

theorem isReversibleMeasure_sym2EdgeGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} (e : Sym2 V) (ρ : Fin N → ℝ) :
    IsReversibleMeasure (sym2EdgeGeneratorMatrix e) (reversibleMeasurePMF (V := V) ν ρ) := by
  induction e using Sym2.ind with
  | _ x y => exact isReversibleMeasure_edgeGeneratorMatrix x y ρ

/-- Site generator $\mathcal{L}_x$ satisfies detailed balance with respect to
$\mu_{\mathrm{rev}}(\rho)$ whenever $\alpha_A^x = c \cdot \rho_A$ for all $A$. -/
theorem isReversibleMeasure_siteGeneratorMatrix {V : Type*} [Fintype V] [DecidableEq V]
    {N ν : ℕ} {α : V → Fin N → ℝ} {x : V} {ρ : Fin N → ℝ} {c : ℝ}
    (hα : ∀ A : Fin N, α x A = c * ρ A) :
    IsReversibleMeasure (siteGeneratorMatrix α x) (reversibleMeasurePMF (V := V) ν ρ) := by
  rw [isReversibleMeasure_iff]
  intro n m
  by_cases hnm : n = m
  · subst hnm; rfl
  rw [siteGeneratorMatrix_def, jumpRateMatrix_of_ne _ hnm, jumpRateMatrix_of_ne _ (Ne.symm hnm)]
  simp only [siteRateKernel_apply, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun B _ ↦ sum_congr rfl fun A _ ↦ ?_
  simp only [mul_ite, mul_zero]
  by_cases hxB : 0 < n x B
  · by_cases hm : m = replaceSite n x A B
    · subst hm
      have hback : n = replaceSite (replaceSite n x A B) x B A := by
        ext z C
        by_cases hzx : z = x
        · subst hzx; simp [siteTransfer_involutive hxB]
        · simp [hzx]
      rw [ite_eq_left_iff.mpr fun h ↦ absurd rfl h, ite_eq_left_iff.mpr fun h ↦ absurd hback h,
        hα A, hα B]
      have hfac : ∀ cfg : StirringConfig V N ν, reversibleMeasurePMF ν ρ cfg =
          siteMultinomialPMF ν ρ (cfg x) *
            ∏ z ∈ univ.erase x, siteMultinomialPMF ν ρ (cfg z) := by
        intro cfg
        exact (Finset.mul_prod_erase univ
          (fun z ↦ siteMultinomialPMF ν ρ (cfg z)) (mem_univ x)).symm
      rw [hfac n, hfac (replaceSite n x A B), replaceSite_same]
      have hrest : ∏ z ∈ univ.erase x, siteMultinomialPMF ν ρ (replaceSite n x A B z) =
          ∏ z ∈ univ.erase x, siteMultinomialPMF ν ρ (n z) :=
        prod_congr rfl fun z hz ↦ by rw [replaceSite_of_ne n (ne_of_mem_erase hz)]
      rw [hrest]
      have hdb := siteMultinomialPMF_mul_transfer ρ (n x) (A := A) hxB
      linear_combination c * (∏ z ∈ univ.erase x, siteMultinomialPMF ν ρ (n z)) * hdb
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hm]
      by_cases hback : n = replaceSite m x B A
      · by_cases hmA : 0 < m x A
        · exfalso
          apply hm
          rw [hback]
          ext z C
          by_cases hzx : z = x
          · subst hzx; simp [siteTransfer_involutive hmA]
          · simp [hzx]
        · rw [ite_eq_left_iff.mpr fun h ↦ absurd hback h]
          simp [Nat.eq_zero_of_not_pos hmA]
      · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hback]
  · have hzero : (if m = replaceSite n x A B then
        reversibleMeasurePMF ν ρ n * (α x A * (n x B : ℝ)) else 0) = 0 := by
      simp [Nat.eq_zero_of_not_pos hxB]
    rw [hzero]
    by_cases hback : n = replaceSite m x B A
    · rw [ite_eq_left_iff.mpr fun h ↦ absurd hback h]
      by_cases hmA : 0 < m x A
      · exfalso
        apply hxB
        rw [hback, replaceSite_same]
        exact siteTransfer_pos hmA
      · simp [Nat.eq_zero_of_not_pos hmA]
    · rw [ite_eq_right_iff.mpr fun h ↦ absurd h hback]

private lemma isReversibleMeasure_add {S : Type*} {Q₁ Q₂ : Matrix S S ℝ} {π : S → ℝ}
    (h₁ : IsReversibleMeasure Q₁ π) (h₂ : IsReversibleMeasure Q₂ π) :
    IsReversibleMeasure (Q₁ + Q₂) π := by
  rw [isReversibleMeasure_iff] at h₁ h₂ ⊢
  intro x y
  simp only [Matrix.add_apply, mul_add]
  rw [h₁ x y, h₂ x y]

private lemma isReversibleMeasure_smul {S : Type*} {Q : Matrix S S ℝ} {π : S → ℝ}
    (hQ : IsReversibleMeasure Q π) (c : ℝ) :
    IsReversibleMeasure (c • Q) π := by
  rw [isReversibleMeasure_iff] at hQ ⊢
  intro x y
  simp only [Matrix.smul_apply, smul_eq_mul]
  linear_combination c * hQ x y

/-- Homogeneous equilibrium reversibility (Section 2.3, equations `\eqref{reversibilityCondition}`
and `\eqref{reversibleMeasure}`): when $\alpha_A^x = \alpha_A$ for all $x \in V$ with
$|\alpha| \neq 0$, the full stirring generator $\mathcal{L}$ satisfies detailed balance with
respect to $\mu_{\mathrm{rev}} = \bigotimes_{x \in V} \mathrm{Multinomial}(\nu, \rho)$. -/
theorem isReversibleMeasure_stirringGeneratorMatrix_of_const {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) {α : V → Fin N → ℝ} {α₀ : Fin N → ℝ}
    (hα_eq : ∀ x : V, α x = α₀) (hpos : totalReservoirRate α₀ ≠ 0) :
    IsReversibleMeasure (stirringGeneratorMatrix (ν := ν) G ω Γ α)
      (reversibleMeasurePMF ν (reservoirDensity α₀)) := by
  rw [stirringGeneratorMatrix_def]
  refine isReversibleMeasure_add ?_ ?_
  · refine Finset.sum_induction _ (fun M ↦ IsReversibleMeasure M _)
      (fun _ _ h₁ h₂ ↦ isReversibleMeasure_add h₁ h₂) (by simp [isReversibleMeasure_iff]) ?_
    intro e _
    exact isReversibleMeasure_smul (isReversibleMeasure_sym2EdgeGeneratorMatrix e _) (ω e)
  · refine Finset.sum_induction _ (fun M ↦ IsReversibleMeasure M _)
      (fun _ _ h₁ h₂ ↦ isReversibleMeasure_add h₁ h₂) (by simp [isReversibleMeasure_iff]) ?_
    intro x _
    refine isReversibleMeasure_smul ?_ (Γ x)
    refine isReversibleMeasure_siteGeneratorMatrix (c := totalReservoirRate α₀) fun A ↦ ?_
    rw [hα_eq x, reservoirDensity_apply, mul_div_cancel₀ _ hpos]

/-- Algebraic characterization of Remark 1 (`\label{rem-rev}`, equation `\eqref{cond-gen}`):
for nonzero total reservoir rates $|\alpha^x|$ and $|\alpha^y|$, the condition
$\alpha_A^x(|\alpha^y| - \alpha_A^y) = \alpha_A^y(|\alpha^x| - \alpha_A^x)$ holds if and only if
the reservoir densities $\rho_A^x$ and $\rho_A^y$ coincide. -/
theorem remark_reversibility_cond_iff_reservoirDensity_eq {N : ℕ} {αx αy : Fin N → ℝ}
    (hx : totalReservoirRate αx ≠ 0) (hy : totalReservoirRate αy ≠ 0) (A : Fin N) :
    αx A * (totalReservoirRate αy - αy A) = αy A * (totalReservoirRate αx - αx A) ↔
      reservoirDensity αx A = reservoirDensity αy A := by
  rw [reservoirDensity_apply, reservoirDensity_apply, div_eq_div_iff hx hy]
  constructor <;> intro h <;> linarith

/-- Generalized equilibrium reversibility of Remark 1 (`\label{rem-rev}`, equation
`\eqref{cond-gen}`): if $\alpha_A^x(|\alpha^y| - \alpha_A^y) = \alpha_A^y(|\alpha^x| - \alpha_A^x)$
for all $x, y \in V$ and $A \in \{1, \dots, N\}$, then $\mathcal{L}$ satisfies detailed balance
with respect to the homogeneous product multinomial measure $\mu_{\mathrm{rev}}$. -/
theorem isReversibleMeasure_stirringGeneratorMatrix_of_proportional {V : Type*} [Fintype V]
    [DecidableEq V] {N ν : ℕ} (G : SimpleGraph V) [DecidableRel G.Adj]
    (ω : Sym2 V → ℝ) (Γ : V → ℝ) {α : V → Fin N → ℝ} (x₀ : V)
    (hpos : ∀ x : V, totalReservoirRate (α x) ≠ 0)
    (hcond : ∀ x y : V, ∀ A : Fin N,
      α x A * (totalReservoirRate (α y) - α y A) =
        α y A * (totalReservoirRate (α x) - α x A)) :
    IsReversibleMeasure (stirringGeneratorMatrix (ν := ν) G ω Γ α)
      (reversibleMeasurePMF ν (reservoirDensity (α x₀))) := by
  rw [stirringGeneratorMatrix_def]
  refine isReversibleMeasure_add ?_ ?_
  · refine Finset.sum_induction _ (fun M ↦ IsReversibleMeasure M _)
      (fun _ _ h₁ h₂ ↦ isReversibleMeasure_add h₁ h₂) (by simp [isReversibleMeasure_iff]) ?_
    intro e _
    exact isReversibleMeasure_smul (isReversibleMeasure_sym2EdgeGeneratorMatrix e _) (ω e)
  · refine Finset.sum_induction _ (fun M ↦ IsReversibleMeasure M _)
      (fun _ _ h₁ h₂ ↦ isReversibleMeasure_add h₁ h₂) (by simp [isReversibleMeasure_iff]) ?_
    intro x _
    refine isReversibleMeasure_smul ?_ (Γ x)
    refine isReversibleMeasure_siteGeneratorMatrix (c := totalReservoirRate (α x)) fun A ↦ ?_
    have hρ := (remark_reversibility_cond_iff_reservoirDensity_eq (hpos x) (hpos x₀) A).mp
      (hcond x x₀ A)
    rw [← hρ, reservoirDensity_apply, mul_div_cancel₀ _ (hpos x)]

end Papers.arxiv_2312_15532
