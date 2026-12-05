module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marcus Michelen, Xuan-Truong Vu, "Almost
   sure behavior of the zeros of iterated derivatives of random polynomials", arXiv:2307.06788,
   https://arxiv.org/abs/2307.06788v1, DOI: https://doi.org/10.1214/24-ecp596. Original paper
   copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06788.Anticoncentration
public import Papers.arxiv_2307_06788.PotentialEstimates
public import PaperLib.Analysis.Complex.MobiusPotential
public import PaperLib.Probability.Combinatorics.Decoupling

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Probability.Independence.InfinitePi
import Mathlib.Probability.ProductMeasure

/-!
# Source Statement Discrepancies and Counterexamples (`README.md`)

This module formalizes under standard Lean axioms concrete counterexamples to the three literal
under-hypothesized statements in `main.tex` (`arXiv:2307.06788`):

- `not_small_ball_n2_uniform_in_points`: refutes the literal claim in Lemma 1.3 (`main.tex:211-214`)
  that the constant $C > 0$ is independent of $(z_1, \dots, z_L)$.
- `not_ctv_decoupling_without_indep`: refutes the literal claim in Lemma 2.1 (`main.tex:244-247`)
  when $(Y_1, \dots, Y_r)$ are not assumed mutually independent.
- `not_jensen_mobius_of_deg_gt`: refutes the literal claim in Fact 3.1 (`main.tex:326-329`) when
  $\deg Q \le \deg P$ is omitted.
-/

public section

open Filter MeasureTheory Metric ProbabilityTheory Topology
open scoped BigOperators ENNReal NNReal Polynomial Real

namespace Papers.arxiv_2307_06788

/-- **Formalization note (Lemma 1.3, `main.tex:211-214`)**: Lemma 1.3 states that
$\mathbb{P}(|S_n(z_j)| \le 1 \text{ for all } j \in [L]) \le C / n^2$ with a constant $C > 0$
depending only on $k$ and $\mu$, omitting the dependence on the evaluation points $(z_1, \dots,
z_L)$. Taking $(Z_j)_{j \ge 0}$ i.i.d. uniform on $[0, 1] \subseteq \mathbb{C}$ (a continuous,
non-finitely-supported law), $k = 1$, $L = 8$, and $z_m = n + m + 2$, every term satisfies
$|z_m - Z_j| \ge n$ almost surely, so $|S_n(z_m)| \le 1$ almost surely and the small-ball
probability equals $1 > C / n^2$ for sufficiently large $n$. -/
theorem not_small_ball_n2_uniform_in_points :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Z : ℕ → Ω → ℂ),
      (∀ j, Measurable (Z j)) ∧
      iIndepFun Z P ∧
      (∀ j, IdentDistrib (Z j) (Z 0) P P) ∧
      ¬ HasFiniteSupport (P.map (Z 0)) ∧
      ∀ C : ℝ, 0 < C →
        ∃ (z : Fin (decouplingDim 1) → ℂ) (_ : Function.Injective z) (n : ℕ) (_ : 1 ≤ n),
          C / (n : ℝ) ^ 2 <
            P.real {ω | ∀ m : Fin (decouplingDim 1), IsSmallOrPole Z 1 n ω (z m)} := by
  let ν₀ : Measure ℝ := volume.restrict (Set.Icc (0 : ℝ) 1)
  have hν₀_prob : IsProbabilityMeasure ν₀ := ⟨by
    rw [Measure.restrict_apply MeasurableSet.univ, Set.univ_inter, Real.volume_Icc, sub_zero,
      ENNReal.ofReal_one]⟩
  let P : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ : ℕ ↦ ν₀)
  have hP_prob : IsProbabilityMeasure P := inferInstance
  let Z : ℕ → (ℕ → ℝ) → ℂ := fun j ω ↦ (ω j : ℂ)
  have hZ_meas : ∀ j, Measurable (Z j) := fun j ↦
    Complex.continuous_ofReal.measurable.comp (measurable_pi_apply j)
  have hZ_indep : iIndepFun Z P :=
    ProbabilityTheory.iIndepFun_infinitePi (P := fun _ : ℕ ↦ ν₀)
      (X := fun _ (x : ℝ) ↦ (x : ℂ)) (fun _ ↦ Complex.continuous_ofReal.measurable)
  have hZ_ident : ∀ j, IdentDistrib (Z j) (Z 0) P P := by
    intro j
    refine ⟨(hZ_meas j).aemeasurable, (hZ_meas 0).aemeasurable, ?_⟩
    have hj_mp : (P.map (Function.eval j)) = ν₀ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) j
    have h0_mp : (P.map (Function.eval 0)) = ν₀ :=
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) 0
    have heq_j : Z j = Complex.ofReal ∘ Function.eval j := rfl
    have heq_0 : Z 0 = Complex.ofReal ∘ Function.eval 0 := rfl
    rw [heq_j, heq_0,
      ← Measure.map_map Complex.continuous_ofReal.measurable (measurable_pi_apply j),
      ← Measure.map_map Complex.continuous_ofReal.measurable (measurable_pi_apply 0),
      hj_mp, h0_mp]
  have hnot_fin : ¬ HasFiniteSupport (P.map (Z 0)) := by
    rintro ⟨S, hS⟩
    have hS0 : (P.map (Z 0)) (S : Set ℂ) = 0 := by
      rw [Measure.map_apply (hZ_meas 0) S.measurableSet]
      have hpre : Z 0 ⁻¹' (S : Set ℂ) =
          Function.eval 0 ⁻¹' (Complex.ofReal ⁻¹' (S : Set ℂ)) := rfl
      have hm_pre : MeasurableSet (Complex.ofReal ⁻¹' (S : Set ℂ)) :=
        S.measurableSet.preimage Complex.continuous_ofReal.measurable
      rw [hpre, ← Measure.map_apply (measurable_pi_apply 0) hm_pre,
        Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) 0]
      have hfin_pre : (Complex.ofReal ⁻¹' (S : Set ℂ)).Finite :=
        S.finite_toSet.preimage Complex.ofReal_injective.injOn
      exact nonpos_iff_eq_zero.mp
        ((Measure.restrict_apply_le _ _).trans (hfin_pre.measure_zero _).le)
    have hprob_map : IsProbabilityMeasure (P.map (Z 0)) :=
      ⟨by rw [Measure.map_apply (hZ_meas 0) MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩
    have hle : (P.map (Z 0)) Set.univ ≤
        (P.map (Z 0)) (S : Set ℂ) + (P.map (Z 0)) (S : Set ℂ)ᶜ := by
      rw [← Set.union_compl_self (S : Set ℂ)]
      exact measure_union_le _ _
    rw [measure_univ, hS0, hS, add_zero] at hle
    exact absurd hle (by simp)
  refine ⟨ℕ → ℝ, inferInstance, P, hP_prob, Z, hZ_meas, hZ_indep, hZ_ident, hnot_fin, ?_⟩
  intro C hC
  obtain ⟨N₀, hN₀⟩ := exists_nat_gt C
  let N : ℕ := max N₀ 2
  have hN1 : 1 ≤ N := by omega
  have hN2 : 2 ≤ N := le_max_right N₀ 2
  let z : Fin (decouplingDim 1) → ℂ := fun m ↦ ((N + m.1 + 2 : ℕ) : ℂ)
  have hz_inj : Function.Injective z := by
    intro m₁ m₂ heq
    have hnat : N + m₁.1 + 2 = N + m₂.1 + 2 :=
      Nat.cast_injective (R := ℂ) heq
    exact Fin.ext (by omega)
  refine ⟨z, hz_inj, N, hN1, ?_⟩
  let S_box : Set (ℕ → ℝ) := {ω : ℕ → ℝ | ∀ j ∈ Finset.range N, ω j ∈ Set.Icc (0 : ℝ) 1}
  have hS_box_meas : MeasurableSet S_box := by
    have heq : S_box = ⋂ j ∈ (Finset.range N : Set ℕ), Function.eval j ⁻¹' Set.Icc (0 : ℝ) 1 := by
      ext ω; simp [S_box]
    rw [heq]
    exact MeasurableSet.biInter (Finset.range N).countable_toSet fun j _ ↦
      measurableSet_Icc.preimage (measurable_pi_apply j)
  have hS_box_compl : P S_boxᶜ = 0 := by
    have hpre : S_boxᶜ =
        ⋃ j ∈ (Finset.range N : Set ℕ), Function.eval j ⁻¹' (Set.Icc (0 : ℝ) 1)ᶜ := by
      ext ω; simp [S_box]
    rw [hpre]
    refine (measure_biUnion_null_iff (Finset.range N).countable_toSet).mpr fun j _ ↦ ?_
    rw [← Measure.map_apply (measurable_pi_apply j) measurableSet_Icc.compl,
      Measure.infinitePi_map_eval (fun _ : ℕ ↦ ν₀) j]
    simp [ν₀, Measure.restrict_apply measurableSet_Icc.compl]
  have hS_box_one : P S_box = 1 := by
    have hadd := measure_add_measure_compl hS_box_meas (μ := P)
    rw [hS_box_compl, add_zero, measure_univ] at hadd
    exact hadd
  have hbox_sub : S_box ⊆ {ω | ∀ m : Fin (decouplingDim 1), IsSmallOrPole Z 1 N ω (z m)} := by
    intro ω hω m
    have hne : ∀ j ∈ Finset.range N, z m ≠ Z j ω := by
      intro j hj heq
      have hre := congrArg Complex.re heq
      simp only [z, Z, Complex.natCast_re, Complex.ofReal_re] at hre
      have hω1 : ω j ≤ 1 := (hω j hj).2
      have hge : (N : ℝ) + m.1 + 2 ≤ 1 := by
        have hcast : ((N + m.1 + 2 : ℕ) : ℝ) = (N : ℝ) + (m.1 : ℝ) + 2 := by push_cast; ring
        linarith
      have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
      have hm_nonneg : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
      linarith
    refine ⟨hne, ?_⟩
    rw [ratDerivRatio_eq_sum_powersetCard Z 1 N ω hne]
    let e : ℕ ↪ Finset ℕ := ⟨singleton, Finset.singleton_injective⟩
    have hpow : (Finset.range N).powersetCard 1 = (Finset.range N).map e :=
      Finset.powersetCard_one (Finset.range N)
    rw [hpow, Finset.sum_map]
    simp only [e, Function.Embedding.coeFn_mk, Finset.prod_singleton]
    calc
      ‖∑ j ∈ Finset.range N, (z m - Z j ω)⁻¹‖
          ≤ ∑ j ∈ Finset.range N, ‖(z m - Z j ω)⁻¹‖ := norm_sum_le _ _
      _ ≤ ∑ _ ∈ Finset.range N, (N : ℝ)⁻¹ := by
          refine Finset.sum_le_sum fun j hj ↦ ?_
          rw [norm_inv]
          have hre_ge : (N : ℝ) ≤ ‖z m - Z j ω‖ := by
            have h1 : (N : ℝ) ≤ (z m - Z j ω).re := by
              simp only [z, Z, Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
              have hω1 : ω j ≤ 1 := (hω j hj).2
              have hcast : ((N + m.1 + 2 : ℕ) : ℝ) = (N : ℝ) + (m.1 : ℝ) + 2 := by
                push_cast; ring
              have hm_nonneg : (0 : ℝ) ≤ (m.1 : ℝ) := Nat.cast_nonneg m.1
              linarith
            exact h1.trans ((le_abs_self _).trans (Complex.abs_re_le_norm _))
          have hN_pos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
          exact inv_anti₀ hN_pos hre_ge
      _ = 1 := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
          have hN_ne : (N : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          exact mul_inv_cancel₀ hN_ne
  have hprob1 : P.real {ω | ∀ m : Fin (decouplingDim 1), IsSmallOrPole Z 1 N ω (z m)} = 1 := by
    have hmeas_one : P {ω | ∀ m : Fin (decouplingDim 1), IsSmallOrPole Z 1 N ω (z m)} = 1 := by
      refine le_antisymm ?_ ?_
      · exact (measure_mono (Set.subset_univ _)).trans_eq measure_univ
      · exact hS_box_one.symm.trans_le (measure_mono hbox_sub)
    rw [Measure.real, hmeas_one, ENNReal.toReal_one]
  rw [hprob1]
  have hN_gt : C < (N : ℝ) := lt_of_lt_of_le hN₀ (by exact_mod_cast le_max_left N₀ 2)
  have hN_ge2 : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_le_sq : (N : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
  have hC_lt_sq : C < (N : ℝ) ^ 2 := lt_of_lt_of_le hN_gt hN_le_sq
  exact (div_lt_one (by positivity)).mpr hC_lt_sq

/-- **Formalization note (Lemma 2.1, `main.tex:244-247`)**: Lemma 2.1 omits the hypothesis that
$(Y_1, \dots, Y_r)$ are mutually independent, stating only that $(Y'_1, \dots, Y'_r)$ is an
independent copy of $(Y_1, \dots, Y_r)$ with the same joint distribution. Instantiating
`ProbabilityTheory.not_ctv_decoupling_without_indep` at $r = 2$ gives a probability space where
$Y$ and $Y'$ are independent and identically distributed as $\mathrm{Bool}^2$-valued vectors, yet
$\mathbb{P}(\forall \alpha, Y^\alpha \in E)^{1/4} < \mathbb{P}(Y \in E)$. -/
theorem not_ctv_decoupling_without_indep :
    ∃ (Ω : Type) (_ : MeasurableSpace Ω) (P : Measure Ω) (_ : IsProbabilityMeasure P)
      (Y Y' : Fin 2 → Ω → Bool) (E : Set (Fin 2 → Bool)),
      (∀ i, Measurable (Y i)) ∧
      (∀ i, Measurable (Y' i)) ∧
      MeasurableSet E ∧
      IdentDistrib (fun ω i ↦ Y' i ω) (fun ω i ↦ Y i ω) P P ∧
      IndepFun (fun ω i ↦ Y i ω) (fun ω i ↦ Y' i ω) P ∧
      (P.real {ω | ∀ α : Finset (Fin 2),
        decoupledTuple (fun i ↦ Y i ω) (fun i ↦ Y' i ω) α ∈ E}) ^ ((2 ^ 2 : ℝ)⁻¹) <
        P.real {ω | (fun i ↦ Y i ω) ∈ E} := by
  have hw := ProbabilityTheory.not_ctv_decoupling_without_indep
  dsimp only at hw
  obtain ⟨hid, hind, hLHS, hRHS, _⟩ := hw
  refine ⟨Fin 2 → Bool, inferInstance, ProbabilityTheory.uniformBoolCubeMeasure (Fin 2),
    inferInstance, (fun _ ω ↦ ω 0), (fun _ ω ↦ ω 1), {y | y 0 = y 1},
    (fun _ ↦ measurable_pi_apply 0), (fun _ ↦ measurable_pi_apply 1), .of_discrete, hid, hind, ?_⟩
  rw [hLHS, hRHS]
  have h12 : (0 : ℝ) < 1 / 2 := by norm_num
  have hlt : (1 / 2 : ℝ) < 1 := by norm_num
  have hexp : (0 : ℝ) < (2 ^ 2 : ℝ)⁻¹ := by norm_num
  exact Real.rpow_lt_one h12.le hlt hexp

/-- **Formalization note (Fact 3.1, `main.tex:326-329`)**: Fact 3.1 states Jensen's inequality for
$S = Q/P$ without the degree condition $\deg Q \le \deg P$ (and omits non-degeneracy /
circle-nonvanishing assumptions on $\psi$). Taking $P(X) = X - 2$, $Q(X) = (X - 2)^2$, and
$\psi(z) = z / (10 z + 1)$ satisfies all literal hypotheses ($P(0) \ne 0$, $Q(0) \ne 0$,
$\psi^{-1}(0) = 0$, $ad - bc \ne 0$, $\|a\| \ne \|c\|$, no zeros on $\psi^{-1}(C(0, 1))$), yet
$\sum_\rho \log_-|\psi(\rho)| - \sum_\zeta \log_-|\psi(\zeta)| = \log(21/2) > \log(19/18)
\ge \max_{z \in \psi^{-1}(C(0,1))} \log|S(z)| - \log|S(\psi^{-1}(0))|$. -/
theorem not_jensen_mobius_of_deg_gt :
    let P : ℂ[X] := Polynomial.X - Polynomial.C 2
    let Q : ℂ[X] := (Polynomial.X - Polynomial.C 2) ^ 2
    let a : ℂ := 1
    let b : ℂ := 0
    let c : ℂ := 10
    let d : ℂ := 1
    P ≠ 0 ∧ Q ≠ 0 ∧
      a * d - b * c ≠ 0 ∧ a ≠ 0 ∧ c ≠ 0 ∧ ‖a‖ ≠ ‖c‖ ∧
      P.eval 0 ≠ 0 ∧ Q.eval 0 ≠ 0 ∧
      P.eval (-b / a) ≠ 0 ∧ Q.eval (-b / a) ≠ 0 ∧
      (∀ z : ℂ, z ∈ P.roots ∨ z ∈ Q.roots →
        Complex.mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1) ∧
      ∃ M : ℝ, 0 < M ∧
        (∀ w ∈ Metric.sphere (0 : ℂ) 1, a - c * w ≠ 0 →
          ‖Q.eval ((d * w - b) / (a - c * w)) /
            P.eval ((d * w - b) / (a - c * w))‖ ≤ M) ∧
        Real.log M - Real.log ‖Q.eval (-b / a) / P.eval (-b / a)‖ <
          (Q.roots.map fun ρ : ℂ ↦
              (ENNReal.logMinus (Complex.mobiusModulus a b c d (ρ : OnePoint ℂ))).toReal).sum -
            (P.roots.map fun ζ : ℂ ↦
              (ENNReal.logMinus (Complex.mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum := by
  intro P Q a b c d
  have hP0 : P ≠ 0 := Polynomial.X_sub_C_ne_zero 2
  have hQ0 : Q ≠ 0 := pow_ne_zero 2 hP0
  have hdet : a * d - b * c ≠ 0 := by simp [a, b, c, d]
  have ha0 : a ≠ 0 := by simp [a]
  have hc0 : c ≠ 0 := by simp [c]
  have hac : ‖a‖ ≠ ‖c‖ := by simp [a, c]
  have hP_eval0 : P.eval 0 ≠ 0 := by simp [P]
  have hQ_eval0 : Q.eval 0 ≠ 0 := by simp [Q]
  have hba0 : -b / a = 0 := by simp [a, b]
  have hPa : P.eval (-b / a) ≠ 0 := by rwa [hba0]
  have hQa : Q.eval (-b / a) ≠ 0 := by rwa [hba0]
  have hP_roots : P.roots = {2} := by
    simp [P, Polynomial.roots_X_sub_C]
  have hQ_roots : Q.roots = {2, 2} := by
    rw [show Q = P ^ 2 from rfl, Polynomial.roots_pow, hP_roots, two_nsmul]
    rfl
  have hmob2 : Complex.mobiusModulus a b c d ((2 : ℂ) : OnePoint ℂ) = ENNReal.ofReal (2 / 21) := by
    rw [Complex.mobiusModulus_apply]
    have hnum : ‖a * 2 + b‖ = 2 := by simp [a, b]
    have hden : ‖c * 2 + d‖ = 21 := by
      simp only [c, d]
      norm_num
    rw [hnum, hden, ENNReal.ofReal_div_of_pos (by norm_num : (0 : ℝ) < 21)]
  have hroots_circle : ∀ z : ℂ, z ∈ P.roots ∨ z ∈ Q.roots →
      Complex.mobiusModulus a b c d (z : OnePoint ℂ) ≠ 1 := by
    intro z hz hmob
    have hz2 : z = 2 := by
      rcases hz with h1 | h2
      · simpa [hP_roots] using h1
      · simpa [hQ_roots] using h2
    subst hz2
    rw [hmob2, ← ENNReal.ofReal_one] at hmob
    have h21 : (2 : ℝ) / 21 = 1 :=
      (ENNReal.ofReal_eq_ofReal_iff (by norm_num) zero_le_one).mp hmob
    norm_num at h21
  refine ⟨hP0, hQ0, hdet, ha0, hc0, hac, hP_eval0, hQ_eval0, hPa, hQa, hroots_circle, ?_⟩
  refine ⟨19 / 9, by norm_num, ?_, ?_⟩
  · intro w hw hden
    have hw_norm : ‖w‖ = 1 := by simpa using hw
    have hQ_ev : Q.eval ((d * w - b) / (a - c * w)) =
        ((d * w - b) / (a - c * w) - 2) ^ 2 := by
      simp [Q]
    have hP_ev : P.eval ((d * w - b) / (a - c * w)) =
        (d * w - b) / (a - c * w) - 2 := by
      simp [P]
    have hden_ge : (9 : ℝ) ≤ ‖a - c * w‖ := by
      have hc_norm : ‖c * w‖ = 10 := by
        simp [c, hw_norm]
      have htri : ‖c * w‖ - ‖a‖ ≤ ‖c * w - a‖ := norm_sub_norm_le _ _
      rw [norm_sub_rev, hc_norm] at htri
      have ha_norm : ‖a‖ = 1 := by simp [a]
      linarith
    have hz_ne2 : (d * w - b) / (a - c * w) - 2 ≠ 0 := by
      intro h0
      have heq : (d * w - b) / (a - c * w) = 2 := sub_eq_zero.mp h0
      have hnorm_eq : ‖(d * w - b) / (a - c * w)‖ = 2 := by
        rw [heq]; norm_num
      have hle : ‖(d * w - b) / (a - c * w)‖ ≤ 1 / 9 := by
        rw [norm_div]
        have hnum : ‖d * w - b‖ = 1 := by simp [d, b, hw_norm]
        rw [hnum]
        exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hden_ge
      linarith
    rw [hQ_ev, hP_ev, sq, mul_div_cancel_right₀ _ hz_ne2]
    have hle_z : ‖(d * w - b) / (a - c * w)‖ ≤ 1 / 9 := by
      rw [norm_div]
      have hnum : ‖d * w - b‖ = 1 := by simp [d, b, hw_norm]
      rw [hnum]
      exact div_le_div_of_nonneg_left zero_le_one (by norm_num) hden_ge
    calc
      ‖(d * w - b) / (a - c * w) - 2‖
          ≤ ‖(d * w - b) / (a - c * w)‖ + ‖(2 : ℂ)‖ := norm_sub_le _ _
      _ ≤ 1 / 9 + 2 := by
          have h2norm : ‖(2 : ℂ)‖ = 2 := by norm_num
          linarith
      _ = 19 / 9 := by norm_num
  · have heval_ba : ‖Q.eval (-b / a) / P.eval (-b / a)‖ = 2 := by
      rw [hba0]
      have hQ0' : Q.eval 0 = 4 := by norm_num [Q]
      have P0' : P.eval 0 = -2 := by simp [P]
      rw [hQ0', P0']
      norm_num
    have hlog_lhs :
        Real.log (19 / 9) - Real.log ‖Q.eval (-b / a) / P.eval (-b / a)‖ = Real.log (19 / 18) := by
      rw [heval_ba, ← Real.log_div (by norm_num) (by norm_num)]
      norm_num
    have hlog2 :
        (ENNReal.logMinus (Complex.mobiusModulus a b c d ((2 : ℂ) : OnePoint ℂ))).toReal =
          Real.log (21 / 2) := by
      rw [hmob2, ENNReal.logMinus_ofReal (by norm_num : (0 : ℝ) < 2 / 21), ENNReal.toReal_ofReal]
      · rw [← Real.log_inv]; norm_num
      · exact neg_nonneg.mpr (Real.log_nonpos (by norm_num) (by norm_num))
    have hsum_diff :
        (Q.roots.map fun ρ : ℂ ↦
            (ENNReal.logMinus (Complex.mobiusModulus a b c d (ρ : OnePoint ℂ))).toReal).sum -
          (P.roots.map fun ζ : ℂ ↦
            (ENNReal.logMinus (Complex.mobiusModulus a b c d (ζ : OnePoint ℂ))).toReal).sum =
          Real.log (21 / 2) := by
      rw [hQ_roots, hP_roots]
      simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
        Multiset.sum_cons, Multiset.sum_singleton, hlog2]
      ring
    rw [hlog_lhs, hsum_diff]
    exact Real.log_lt_log (by norm_num) (by norm_num)

end Papers.arxiv_2307_06788
