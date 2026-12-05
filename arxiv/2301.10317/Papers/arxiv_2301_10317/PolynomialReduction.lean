module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aleksandrs Belovs, "A Direct Reduction from
   the Polynomial to the Adversary Method", arXiv:2301.10317, https://arxiv.org/abs/2301.10317.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import CslibFrontier.Computability.QueryComplexity.ApproximateDegree
public import CslibFrontier.Computability.QueryComplexity.Quantum.SpectralAdversary
public import Papers.arxiv_2301_10317.AdversaryConstruction
public import Papers.arxiv_2301_10317.DualPolynomials
import CslibFrontier.Foundations.LinearAlgebra.Matrix.EuclideanOpNorm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Direct Reduction from the Polynomial Method to the Adversary Method

Formalization of Section 5 (`sec:polynomial`) of Aleksandrs Belovs, *"A Direct Reduction from the
Polynomial to the Adversary Method"* (`arXiv:2301.10317`), converting degree-`d` dual polynomials
directly into distributional adversary lower bounds (`sec:total`, `sec:partial`) and into usual
worst-case negative-weight adversary matrices `Γ = Γ̃[X, Y]` (`sec:usual`), together with a direct
bridge to `Cslib.QueryComplexity.approxDegree` and `Cslib.Quantum.generalAdversary`.

## Main definitions

* `Papers.arxiv_2301_10317.totalMu`, `Papers.arxiv_2301_10317.totalNu`: probability
  distributions `μ(x) = 2 φ⁺(x)` and `ν(y) = 2 φ⁻(y)` extracted from a total dual polynomial
  (`sec:total`).
* `Papers.arxiv_2301_10317.partialMass`, `Papers.arxiv_2301_10317.partialMu`,
  `Papers.arxiv_2301_10317.partialNu`: normalizing mass `M = ∑ φ⁻(x)` and probability
  distributions `μ(x) = φ⁺(x) / M`, `ν(y) = φ⁻(y) / M` extracted from a partial dual polynomial
  (`sec:partial`).
* `Papers.arxiv_2301_10317.symmetrizeAdvMat`: symmetric bipartite lift of an `X × Y` adversary
  matrix to a `{0, 1}^n × {0, 1}^n` matrix compatible with `Cslib.Quantum.generalAdversary`.

## Main results

* `Papers.arxiv_2301_10317.total_dualPoly_distributional_lower_bound` and
  `Papers.arxiv_2301_10317.total_inapprox_distributional_lower_bound`: Section 5.1 (`sec:total`),
  distributional adversary lower bound `(d / 2 + 1) ≤ 144 T` for total Boolean functions.
* `Papers.arxiv_2301_10317.partialMu_sub_partialNu_ge_half` and
  `Papers.arxiv_2301_10317.partial_dualPoly_distributional_lower_bound`: Section 5.2
  (`sec:partial`), equation (`eqn:mu-nu`) and distributional adversary lower bound
  `(d / 2 + 1) ≤ 256 T` for partial Boolean functions.
* `Papers.arxiv_2301_10317.norm_submatrix_ge_quarter_of_singular_vec`,
  `Papers.arxiv_2301_10317.partial_dualPoly_to_usual_adversary_matrix`, and
  `Papers.arxiv_2301_10317.partial_dualPoly_le_generalAdversary`: Section 5.3 (`sec:usual`),
  `‖Γ̃[X, Y]‖ ≥ (1 / 4) ‖Γ̃‖`, `‖Γ̃[X, Y] ∘ Δ_j‖ ≤ 1`, and
  `(d / 2 + 1) / 4 ≤ Cslib.Quantum.generalAdversary`.
* `Papers.arxiv_2301_10317.approxDegree_le_eight_mul_generalAdversary`: direct inequality
  `adeg_{1/3}(f) ≤ 8 · ADV±(f)` for every total Boolean function `f : BooleanFunction n`.
* `Papers.arxiv_2301_10317.polynomial_reduction_nonvacuity_witness`: concrete non-degenerate
  intended-domain witness on `BitString 3`.
-/

public section

namespace Papers.arxiv_2301_10317

open Finset Matrix Cslib Cslib.BitString Cslib.Quantum Cslib.QueryComplexity
open scoped RealInnerProductSpace Matrix.Norms.L2Operator NNReal

/-! ### Section 5.1: Total Functions (`sec:total`) -/

/-- The positive-part distribution `μ(x) = 2 φ⁺(x)` on `{0, 1}^n` (supported on `X̃ = {φ ≥ 0}`). -/
@[expose] noncomputable def totalMu {n : ℕ} (φ : BitString n → ℝ) : BitString n → ℝ :=
  fun x ↦ 2 * max 0 (φ x)

/-- The negative-part distribution `ν(y) = 2 φ⁻(y)` on `{0, 1}^n` (supported on `Ỹ = {φ < 0}`). -/
@[expose] noncomputable def totalNu {n : ℕ} (φ : BitString n → ℝ) : BitString n → ℝ :=
  fun y ↦ 2 * max 0 (-φ y)

private theorem sum_posPart_eq_sum_negPart_of_orth {n d : ℕ} {φ : BitString n → ℝ}
    (hφ : IsOrthogonalLowDegree d φ) :
    ∑ x, max 0 (φ x) = ∑ x, max 0 (-φ x) := by
  have hsum0 : ∑ x, φ x = 0 := by
    have := hφ ∅ (Nat.zero_le d)
    simpa [chi_empty] using this
  have hsub : ∀ x, max 0 (φ x) - max 0 (-φ x) = φ x := fun x ↦ by
    rcases le_total 0 (φ x) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
  have hdiff : ∑ x, max 0 (φ x) - ∑ x, max 0 (-φ x) = 0 := by
    rw [← sum_sub_distrib]
    simpa [hsub] using hsum0
  linarith

/-- Equation (`eqn:muandnuAreProbabilities`): `μ` and `ν` are probability distributions on
`{0, 1}^n`. -/
theorem totalMu_totalNu_isProbDist {n d : ℕ} {φ : BitString n → ℝ} (hφ : IsDualPoly d φ) :
    IsProbDist (totalMu φ) ∧ IsProbDist (totalNu φ) := by
  have heq := sum_posPart_eq_sum_negPart_of_orth hφ.2
  have hadd : ∀ x, max 0 (φ x) + max 0 (-φ x) = |φ x| := fun x ↦ by
    rcases le_total 0 (φ x) with h | h
    · rw [max_eq_right h, max_eq_left (by linarith), abs_of_nonneg h, add_zero]
    · rw [max_eq_left h, max_eq_right (by linarith), abs_of_nonpos h, zero_add]
  have hsum_add : ∑ x, max 0 (φ x) + ∑ x, max 0 (-φ x) = 1 := by
    rw [← sum_add_distrib]
    simpa [hadd] using hφ.1
  refine ⟨⟨fun x ↦ mul_nonneg zero_le_two (le_max_left 0 _), ?_⟩,
    ⟨fun y ↦ mul_nonneg zero_le_two (le_max_left 0 _), ?_⟩⟩
  · simp only [totalMu, ← mul_sum]; linarith
  · simp only [totalNu, ← mul_sum]; linarith

/-- Equation (`eqn:dualidentitical`): `totalMu φ` and `totalNu φ` are `d`-indistinguishable. -/
theorem totalMu_totalNu_indistinguishable {n d : ℕ} {φ : BitString n → ℝ}
    (hφ : IsOrthogonalLowDegree d φ) :
    IsIndistinguishable id id (totalMu φ) (totalNu φ) d := by
  classical
  intro a ha
  have hsum0 := (isOrthogonalLowDegree_iff_sum_agrees_eq_zero.mp hφ) a ha
  rw [probAgrees_eq_sum_ite, probAgrees_eq_sum_ite]
  simp only [id_eq]
  have hsub :
      (∑ x, if a.Agrees x then totalMu φ x else 0) -
        (∑ x, if a.Agrees x then totalNu φ x else 0) =
      2 * ∑ x with a.Agrees x, φ x := by
    rw [← sum_sub_distrib, sum_filter, mul_sum]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hax : a.Agrees x
    · simp only [hax, ↓reduceIte, totalMu, totalNu]
      rcases le_total 0 (φ x) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith)]; ring
      · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    · simp [hax]
  rw [hsum0, mul_zero] at hsub
  linarith

/-- **Section 5.1 (`sec:total`)**: direct reduction from a degree-`d` dual polynomial `φ`
correlating at least `1 / 3` with a total Boolean function `f` (`eqn:Totaldual1`) to the
distributional adversary lower bound `(d / 2 + 1) ≤ 144 T` for any `T`-query quantum algorithm
computing `f` with error `ε ≤ 1 / 6`. -/
theorem total_dualPoly_distributional_lower_bound {n d : ℕ} {W : Type*} [Fintype W]
    (hd : d < n) {f : BooleanFunction n} {φ : BitString n → ℝ}
    (hφ : IsDualPoly d φ) (hcorr : 1 / 3 ≤ ∑ x, φ x * bitVal ℝ (f x))
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (herr : ∀ x, |measureProb (run U ψ₀ x T) S_acc - bitVal ℝ (f x)| ≤ ε) :
    ((d / 2 + 1 : ℕ) : ℝ) ≤ 144 * T := by
  obtain ⟨hμ, hν⟩ := totalMu_totalNu_isProbDist hφ
  have hind := totalMu_totalNu_indistinguishable hφ.2
  set kMax := d / 2
  set m := kMax + 1
  have hkMax_le : kMax ≤ n := by omega
  have h2k_le : 2 * kMax ≤ d := by omega
  have hind2k : IsIndistinguishable id id (totalMu φ) (totalNu φ) (2 * kMax) :=
    fun a ha ↦ hind a (ha.trans h2k_le)
  obtain ⟨Wop, hW⟩ := exists_bindingOp id id hμ.1 hν.1 hkMax_le hind2k
  set Γ := adversaryMatOf Wop id (totalNu φ) m
  have hnorm : ‖Γ‖ = m := norm_adversaryMatOf hν hW hkMax_le le_rfl
  have hinner :
      inner ℝ (deltaVec (totalMu φ)) (Matrix.toEuclideanLin Γ (deltaVec (totalNu φ))) = m :=
    inner_deltaVec_adversaryMatOf hμ hW hkMax_le le_rfl
  have hmax : maxDeltaNormBy id id Γ ≤ 1 :=
    (maxDeltaNormBy_le_iff zero_le_one).mpr fun j ↦
      norm_deltaMaskBy_adversaryMatOf_le_one_bool hW hkMax_le le_rfl j
  set p : BitString n → ℝ := fun x ↦ measureProb (run U ψ₀ x T) S_acc
  set sμ := ∑ x, totalMu φ x * p x
  set sν := ∑ y, totalNu φ y * p y
  have hp_bounds (x : BitString n) : 0 ≤ p x ∧ p x ≤ 1 := by
    refine ⟨measureProb_nonneg _ _, ?_⟩
    have hle := measureProb_le_measureProb_univ (run U ψ₀ x T) S_acc
    rwa [measureProb_univ, norm_run, hψ₀, one_pow] at hle
  have hsμ_bounds : 0 ≤ sμ ∧ sμ ≤ 1 := by
    refine ⟨sum_nonneg fun x _ ↦ mul_nonneg (hμ.1 x) (hp_bounds x).1, ?_⟩
    calc sμ ≤ ∑ x, totalMu φ x * 1 := sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hp_bounds x).2 (hμ.1 x)
      _ = 1 := by simpa using hμ.2
  have hsν_bounds : 0 ≤ sν ∧ sν ≤ 1 := by
    refine ⟨sum_nonneg fun y _ ↦ mul_nonneg (hν.1 y) (hp_bounds y).1, ?_⟩
    calc sν ≤ ∑ y, totalNu φ y * 1 := sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hp_bounds y).2 (hν.1 y)
      _ = 1 := by simpa using hν.2
  have hideal : 2 / 3 ≤ ∑ x with f x = true, totalMu φ x - ∑ y with f y = true, totalNu φ y := by
    have hrew :
        ∑ x with f x = true, totalMu φ x - ∑ y with f y = true, totalNu φ y =
          2 * ∑ x, φ x * bitVal ℝ (f x) := by
      rw [← sum_sub_distrib, sum_filter, mul_sum]
      refine sum_congr rfl fun x _ ↦ ?_
      cases hfx : f x
      · simp [bitVal]
      · simp only [↓reduceIte, totalMu, totalNu, bitVal, mul_one]
        rcases le_total 0 (φ x) with h | h
        · rw [max_eq_right h, max_eq_left (by linarith)]; ring
        · rw [max_eq_left h, max_eq_right (by linarith)]; ring
    linarith
  have hgap : 1 / 3 ≤ sμ - sν := by
    have hsμ_ge : (1 - ε) * ∑ x with f x = true, totalMu φ x ≤ sμ := by
      rw [mul_sum]
      calc ∑ x with f x = true, (1 - ε) * totalMu φ x
          ≤ ∑ x with f x = true, totalMu φ x * p x := sum_le_sum fun x hx ↦ by
              have hfx : f x = true := (mem_filter.mp hx).2
              have hpx : 1 - ε ≤ p x := by
                have := (abs_le.mp (herr x)).1
                simp only [hfx, bitVal_true] at this
                linarith
              have := mul_le_mul_of_nonneg_left hpx (hμ.1 x)
              linarith
        _ ≤ sμ := sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hμ.1 x) (hp_bounds x).1
    have hsν_le :
        sν ≤ ∑ y with f y = true, totalNu φ y + ε * ∑ y with f y = false, totalNu φ y := by
      have hsplit : sν = ∑ y with f y = true, totalNu φ y * p y +
          ∑ y with f y = false, totalNu φ y * p y := by
        simpa [sν] using (sum_filter_add_sum_filter_not univ (fun y ↦ f y = true)
          (fun y ↦ totalNu φ y * p y)).symm
      rw [hsplit, mul_sum]
      refine add_le_add ?_ ?_
      · refine sum_le_sum fun y _ ↦ ?_
        exact (mul_le_mul_of_nonneg_left (hp_bounds y).2 (hν.1 y)).trans_eq (mul_one _)
      · refine sum_le_sum fun y hy ↦ ?_
        have hfy : f y = false := (mem_filter.mp hy).2
        have hpy : p y ≤ ε := by
          have := (abs_le.mp (herr y)).2
          simp only [hfy, bitVal_false, sub_zero] at this
          exact this
        have := mul_le_mul_of_nonneg_left hpy (hν.1 y)
        linarith
    have hμ_le1 : ∑ x with f x = true, totalMu φ x ≤ 1 :=
      (sum_le_univ_sum_of_nonneg hμ.1).trans_eq hμ.2
    have hν_le1 : ∑ y with f y = false, totalNu φ y ≤ 1 :=
      (sum_le_univ_sum_of_nonneg hν.1).trans_eq hν.2
    nlinarith
  have htau : tau sμ sν ≤ 1 - 1 / 72 := by
    have h1 := tau_le_one_sub_sq_div_eight hsμ_bounds.1 hsμ_bounds.2 hsν_bounds.1 hsν_bounds.2
    have habs : 1 / 3 ≤ |sμ - sν| := hgap.trans (le_abs_self _)
    have hsq : (1 / 3 : ℝ) ^ 2 ≤ |sμ - sν| ^ 2 :=
      sq_le_sq₀ (by norm_num) (abs_nonneg _) |>.mpr habs
    linarith
  have hadv := distributional_adversary_bound_run Γ hμ hν U hψ₀ T S_acc
  dsimp only at hadv
  rw [hinner, hnorm] at hadv
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hT0 : (0 : ℝ) ≤ 2 * T := by positivity
  have hrhs : 2 * T * maxDeltaNormBy id id Γ ≤ 2 * T := by
    calc 2 * T * maxDeltaNormBy id id Γ ≤ 2 * T * 1 := mul_le_mul_of_nonneg_left hmax hT0
      _ = 2 * T := mul_one _
  have hlhs : (1 / 72 : ℝ) * m ≤ (m : ℝ) - tau sμ sν * m := by nlinarith
  linarith

/-- **Section 5.1 (`sec:total`)**, end-to-end statement from polynomial inapproximability:
if `f : BooleanFunction n` cannot be strictly better than `1 / 3`-approximated by any degree-`d`
polynomial (`d < n`), then any `T`-query quantum algorithm computing `f` with error `≤ 1 / 6`
satisfies `(d / 2 + 1) ≤ 144 T`. -/
theorem total_inapprox_distributional_lower_bound {n d : ℕ} {W : Type*} [Fintype W]
    (hd : d < n) {f : BooleanFunction n}
    (hinapprox : ∀ p ∈ lowDegree ℝ (Fin n) d, ∃ x, 1 / 3 ≤ |bitVal ℝ (f x) - p x|)
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 6)
    (herr : ∀ x, |measureProb (run U ψ₀ x T) S_acc - bitVal ℝ (f x)| ≤ ε) :
    ((d / 2 + 1 : ℕ) : ℝ) ≤ 144 * T := by
  obtain ⟨v, hleast, hgreat⟩ := dualTotal_exists_opt hd (fun x ↦ bitVal ℝ (f x))
  obtain ⟨p, hp, hp_err⟩ := hleast.1
  obtain ⟨x₀, hx₀⟩ := hinapprox p hp
  have hv : 1 / 3 ≤ v := hx₀.trans (hp_err x₀)
  obtain ⟨φ, hφ, hφ_eq⟩ := hgreat.1
  exact total_dualPoly_distributional_lower_bound hd hφ (hφ_eq ▸ hv) U hψ₀ T S_acc hε0 hε herr

/-! ### Section 5.2: Partial Functions (`sec:partial`) -/

/-- Normalizing mass `M = ∑_x φ⁻(x)` of a partial dual polynomial (`main.tex:776-782`). -/
@[expose] noncomputable def partialMass {n : ℕ} (φ : BitString n → ℝ) : ℝ :=
  ∑ x, max 0 (-φ x)

/-- Scaled positive-part distribution `μ(x) = φ⁺(x) / M` (`main.tex:785`). -/
@[expose] noncomputable def partialMu {n : ℕ} (φ : BitString n → ℝ) : BitString n → ℝ :=
  fun x ↦ max 0 (φ x) / partialMass φ

/-- Scaled negative-part distribution `ν(y) = φ⁻(y) / M` (`main.tex:787`). -/
@[expose] noncomputable def partialNu {n : ℕ} (φ : BitString n → ℝ) : BitString n → ℝ :=
  fun y ↦ max 0 (-φ y) / partialMass φ

/-- Mass bounds `1 / 2 ≤ M ≤ 2 / 3` (`main.tex:776-782`). -/
theorem partialMass_bounds {n d : ℕ} {X Y : Finset (BitString n)} {φ : BitString n → ℝ}
    (hφ : IsPartialDualPoly X Y d φ) (hobj : 1 / 3 ≤ partialDualObj X Y φ) :
    1 / 2 ≤ partialMass φ ∧ partialMass φ ≤ 2 / 3 := by
  have heq := sum_posPart_eq_sum_negPart_of_orth hφ.2
  have hX_le : ∑ x ∈ X, max 0 (φ x) ≤ ∑ x, max 0 (φ x) :=
    sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left 0 _
  have hY_le : ∑ y ∈ Y, max 0 (-φ y) ≤ ∑ y, max 0 (-φ y) :=
    sum_le_univ_sum_of_nonneg fun _ ↦ le_max_left 0 _
  have hlower : 1 / 2 ≤ partialMass φ := by
    rw [partialMass]
    linarith [hφ.1]
  have hsplit : partialMass φ = ∑ y ∈ Y, max 0 (-φ y) + ∑ y ∈ Yᶜ, max 0 (-φ y) := by
    rw [partialMass, sum_add_sum_compl Y]
  have hupper : partialMass φ ≤ 2 / 3 := by
    rw [partialDualObj_eq] at hobj
    linarith [hφ.1, hsplit]
  exact ⟨hlower, hupper⟩

theorem partialMu_partialNu_isProbDist {n d : ℕ} {X Y : Finset (BitString n)}
    {φ : BitString n → ℝ} (hφ : IsPartialDualPoly X Y d φ)
    (hobj : 1 / 3 ≤ partialDualObj X Y φ) :
    IsProbDist (partialMu φ) ∧ IsProbDist (partialNu φ) := by
  have hMpos : 0 < partialMass φ := by linarith [(partialMass_bounds hφ hobj).1]
  have heq := sum_posPart_eq_sum_negPart_of_orth hφ.2
  refine ⟨⟨fun x ↦ div_nonneg (le_max_left 0 _) hMpos.le, ?_⟩,
    ⟨fun y ↦ div_nonneg (le_max_left 0 _) hMpos.le, ?_⟩⟩
  · simp only [partialMu, ← sum_div, heq]
    exact div_self hMpos.ne'
  · simp only [partialNu, ← sum_div]
    exact div_self hMpos.ne'

theorem partialMu_partialNu_indistinguishable {n d : ℕ} {φ : BitString n → ℝ}
    (hφ : IsOrthogonalLowDegree d φ) :
    IsIndistinguishable id id (partialMu φ) (partialNu φ) d := by
  classical
  intro a ha
  have hsum0 := (isOrthogonalLowDegree_iff_sum_agrees_eq_zero.mp hφ) a ha
  rw [probAgrees_eq_sum_ite, probAgrees_eq_sum_ite]
  simp only [id_eq]
  have hsub :
      (∑ x, if a.Agrees x then partialMu φ x else 0) -
        (∑ x, if a.Agrees x then partialNu φ x else 0) =
      (∑ x with a.Agrees x, φ x) / partialMass φ := by
    rw [← sum_sub_distrib, sum_filter, sum_div]
    refine sum_congr rfl fun x _ ↦ ?_
    by_cases hax : a.Agrees x
    · simp only [hax, ↓reduceIte, partialMu, partialNu, ← sub_div]
      congr 1
      rcases le_total 0 (φ x) with h | h
      · rw [max_eq_right h, max_eq_left (by linarith), sub_zero]
      · rw [max_eq_left h, max_eq_right (by linarith), zero_sub, neg_neg]
    · simp [hax]
  rw [hsum0, zero_div] at hsub
  linarith

/-- **Equation (`eqn:mu-nu`)**: `∑_{x ∈ X} μ_x - ∑_{y ∉ Y} ν_y ≥ 1 / 2`. -/
theorem partialMu_sub_partialNu_ge_half {n d : ℕ} {X Y : Finset (BitString n)}
    {φ : BitString n → ℝ} (hφ : IsPartialDualPoly X Y d φ)
    (hobj : 1 / 3 ≤ partialDualObj X Y φ) :
    1 / 2 ≤ ∑ x ∈ X, partialMu φ x - ∑ y ∈ Yᶜ, partialNu φ y := by
  obtain ⟨hMlo, hMhi⟩ := partialMass_bounds hφ hobj
  have hMpos : 0 < partialMass φ := by linarith
  have hrew : ∑ x ∈ X, partialMu φ x - ∑ y ∈ Yᶜ, partialNu φ y =
      partialDualObj X Y φ / partialMass φ := by
    simp only [partialMu, partialNu, partialDualObj_eq, ← sum_div, ← sub_div]
  rw [hrew, le_div_iff₀ hMpos]
  linarith

/-- **Section 5.2 (`sec:partial`)**: direct reduction from a degree-`d` partial dual polynomial
with objective `≥ 1 / 3` (`eqn:partialDual`) to the distributional adversary lower bound
`(d / 2 + 1) ≤ 256 T` for any `T`-query quantum algorithm computing `(X, Y)` with error
`ε ≤ 1 / 8`. -/
theorem partial_dualPoly_distributional_lower_bound {n d : ℕ} {W : Type*} [Fintype W]
    (hd : d < n) {X Y : Finset (BitString n)} {φ : BitString n → ℝ}
    (hφ : IsPartialDualPoly X Y d φ) (hobj : 1 / 3 ≤ partialDualObj X Y φ)
    (U : ℕ → State n W →ₗᵢ[ℂ] State n W) {ψ₀ : State n W} (hψ₀ : ‖ψ₀‖ = 1) (T : ℕ)
    (S_acc : Finset (Fin n × Bool × W)) {ε : ℝ} (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 8)
    (hX : ∀ x ∈ X, 1 - ε ≤ measureProb (run U ψ₀ x T) S_acc)
    (hY : ∀ y ∈ Y, measureProb (run U ψ₀ y T) S_acc ≤ ε) :
    ((d / 2 + 1 : ℕ) : ℝ) ≤ 256 * T := by
  obtain ⟨hμ, hν⟩ := partialMu_partialNu_isProbDist hφ hobj
  have hind := partialMu_partialNu_indistinguishable hφ.2
  set kMax := d / 2
  set m := kMax + 1
  have hkMax_le : kMax ≤ n := by omega
  have h2k_le : 2 * kMax ≤ d := by omega
  have hind2k : IsIndistinguishable id id (partialMu φ) (partialNu φ) (2 * kMax) :=
    fun a ha ↦ hind a (ha.trans h2k_le)
  obtain ⟨Wop, hW⟩ := exists_bindingOp id id hμ.1 hν.1 hkMax_le hind2k
  set Γ := adversaryMatOf Wop id (partialNu φ) m
  have hnorm : ‖Γ‖ = m := norm_adversaryMatOf hν hW hkMax_le le_rfl
  have hinner :
      inner ℝ (deltaVec (partialMu φ)) (Matrix.toEuclideanLin Γ (deltaVec (partialNu φ))) = m :=
    inner_deltaVec_adversaryMatOf hμ hW hkMax_le le_rfl
  have hmax : maxDeltaNormBy id id Γ ≤ 1 :=
    (maxDeltaNormBy_le_iff zero_le_one).mpr fun j ↦
      norm_deltaMaskBy_adversaryMatOf_le_one_bool hW hkMax_le le_rfl j
  set p : BitString n → ℝ := fun x ↦ measureProb (run U ψ₀ x T) S_acc
  set sμ := ∑ x, partialMu φ x * p x
  set sν := ∑ y, partialNu φ y * p y
  have hp_bounds (x : BitString n) : 0 ≤ p x ∧ p x ≤ 1 := by
    refine ⟨measureProb_nonneg _ _, ?_⟩
    have hle := measureProb_le_measureProb_univ (run U ψ₀ x T) S_acc
    rwa [measureProb_univ, norm_run, hψ₀, one_pow] at hle
  have hsμ_bounds : 0 ≤ sμ ∧ sμ ≤ 1 := by
    refine ⟨sum_nonneg fun x _ ↦ mul_nonneg (hμ.1 x) (hp_bounds x).1, ?_⟩
    calc sμ ≤ ∑ x, partialMu φ x * 1 := sum_le_sum fun x _ ↦
            mul_le_mul_of_nonneg_left (hp_bounds x).2 (hμ.1 x)
      _ = 1 := by simpa using hμ.2
  have hsν_bounds : 0 ≤ sν ∧ sν ≤ 1 := by
    refine ⟨sum_nonneg fun y _ ↦ mul_nonneg (hν.1 y) (hp_bounds y).1, ?_⟩
    calc sν ≤ ∑ y, partialNu φ y * 1 := sum_le_sum fun y _ ↦
            mul_le_mul_of_nonneg_left (hp_bounds y).2 (hν.1 y)
      _ = 1 := by simpa using hν.2
  have hgap : 1 / 4 ≤ sμ - sν := by
    have hsμ_ge : (1 - ε) * ∑ x ∈ X, partialMu φ x ≤ sμ := by
      rw [mul_sum]
      calc ∑ x ∈ X, (1 - ε) * partialMu φ x
          ≤ ∑ x ∈ X, partialMu φ x * p x := sum_le_sum fun x hx ↦ by
              have := mul_le_mul_of_nonneg_left (hX x hx) (hμ.1 x)
              linarith
        _ ≤ sμ := sum_le_univ_sum_of_nonneg fun x ↦ mul_nonneg (hμ.1 x) (hp_bounds x).1
    have hsν_le : sν ≤ ε * ∑ y ∈ Y, partialNu φ y + ∑ y ∈ Yᶜ, partialNu φ y := by
      change ∑ y, partialNu φ y * p y ≤ _
      rw [← sum_add_sum_compl Y, mul_sum]
      refine add_le_add ?_ ?_
      · refine sum_le_sum fun y hy ↦ ?_
        have := mul_le_mul_of_nonneg_left (hY y hy) (hν.1 y)
        linarith
      · refine sum_le_sum fun y _ ↦ ?_
        exact (mul_le_mul_of_nonneg_left (hp_bounds y).2 (hν.1 y)).trans_eq (mul_one _)
    have hμ_le1 : ∑ x ∈ X, partialMu φ x ≤ 1 := (sum_le_univ_sum_of_nonneg hμ.1).trans_eq hμ.2
    have hν_le1 : ∑ y ∈ Y, partialNu φ y ≤ 1 := (sum_le_univ_sum_of_nonneg hν.1).trans_eq hν.2
    have hhalf := partialMu_sub_partialNu_ge_half hφ hobj
    nlinarith
  have htau : tau sμ sν ≤ 1 - 1 / 128 := by
    have h1 := tau_le_one_sub_sq_div_eight hsμ_bounds.1 hsμ_bounds.2 hsν_bounds.1 hsν_bounds.2
    have habs : 1 / 4 ≤ |sμ - sν| := hgap.trans (le_abs_self _)
    have hsq : (1 / 4 : ℝ) ^ 2 ≤ |sμ - sν| ^ 2 :=
      sq_le_sq₀ (by norm_num) (abs_nonneg _) |>.mpr habs
    linarith
  have hadv := distributional_adversary_bound_run Γ hμ hν U hψ₀ T S_acc
  dsimp only at hadv
  rw [hinner, hnorm] at hadv
  have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg m
  have hT0 : (0 : ℝ) ≤ 2 * T := by positivity
  have hrhs : 2 * T * maxDeltaNormBy id id Γ ≤ 2 * T := by
    calc 2 * T * maxDeltaNormBy id id Γ ≤ 2 * T * 1 := mul_le_mul_of_nonneg_left hmax hT0
      _ = 2 * T := mul_one _
  have hlhs : (1 / 128 : ℝ) * m ≤ (m : ℝ) - tau sμ sν * m := by nlinarith
  linarith

/-! ### Section 5.3: Usual Version of the Adversary (`sec:usual`) -/

private theorem norm_toEuclideanLin_le {ι κ : Type*} [Fintype ι]
    [Fintype κ] [DecidableEq κ] (A : Matrix ι κ ℝ) (v : EuclideanSpace ℝ κ) :
    ‖Matrix.toEuclideanLin A v‖ ≤ ‖A‖ * ‖v‖ := by
  classical
  have hdef : ‖A‖ = ‖LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)‖ := by
    rw [Matrix.l2_opNorm_def]; rfl
  rw [hdef]
  exact (LinearMap.toContinuousLinearMap (Matrix.toEuclideanLin A)).le_opNorm v

/-- **Section 5.3 (`main.tex:825-854`)**: if `Γ̃ δ_ν = ‖Γ̃‖ δ_μ` for distributions `μ, ν`
on `{0, 1}^n` satisfying `∑_{x ∈ X} μ_x - ∑_{y ∉ Y} ν_y ≥ 1 / 2`, then the restricted submatrix
`Γ = Γ̃[X, Y]` satisfies `‖Γ̃[X, Y]‖ ≥ (1 / 4) ‖Γ̃‖`. -/
theorem norm_submatrix_ge_quarter_of_singular_vec {n : ℕ}
    (Γtilde : Matrix (BitString n) (BitString n) ℝ)
    {μ ν : BitString n → ℝ} (hμ : IsProbDist μ) (hν : IsProbDist ν)
    {X Y : Finset (BitString n)}
    (hsing : Matrix.toEuclideanLin Γtilde (deltaVec ν) = ‖Γtilde‖ • deltaVec μ)
    (hgap : 1 / 2 ≤ ∑ x ∈ X, μ x - ∑ y ∈ Yᶜ, ν y) :
    (1 / 4 : ℝ) * ‖Γtilde‖ ≤
      ‖Γtilde.submatrix (Subtype.val : X → BitString n) (Subtype.val : Y → BitString n)‖ := by
  let uX : EuclideanSpace ℝ X := WithLp.toLp 2 fun x : X ↦ (deltaVec μ).ofLp x.1
  let vY : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y : Y ↦ (deltaVec ν).ofLp y.1
  let vYc : EuclideanSpace ℝ ↥(Yᶜ) := WithLp.toLp 2 fun y : ↥(Yᶜ) ↦ (deltaVec ν).ofLp y.1
  have huX_sq : ‖uX‖ ^ 2 = ∑ x ∈ X, μ x := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort X]
    refine sum_congr rfl fun x _ ↦ ?_
    simpa [uX] using Real.sq_sqrt (hμ.1 x.1)
  have hvY_sq : ‖vY‖ ^ 2 = ∑ y ∈ Y, ν y := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort Y]
    refine sum_congr rfl fun y _ ↦ ?_
    simpa [vY] using Real.sq_sqrt (hν.1 y.1)
  have hvYc_sq : ‖vYc‖ ^ 2 = ∑ y ∈ Yᶜ, ν y := by
    rw [EuclideanSpace.real_norm_sq_eq, ← Finset.sum_coe_sort Yᶜ]
    refine sum_congr rfl fun y _ ↦ ?_
    simpa [vYc] using Real.sq_sqrt (hν.1 y.1)
  have huX_le1 : ‖uX‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), huX_sq]
    exact (sum_le_univ_sum_of_nonneg hμ.1).trans_eq hμ.2
  have hvY_le1 : ‖vY‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), hvY_sq]
    exact (sum_le_univ_sum_of_nonneg hν.1).trans_eq hν.2
  have hvYc_le1 : ‖vYc‖ ≤ 1 := by
    rw [← sq_le_one_iff₀ (norm_nonneg _), hvYc_sq]
    exact (sum_le_univ_sum_of_nonneg hν.1).trans_eq hν.2
  let Γ_XY := Γtilde.submatrix (Subtype.val : X → BitString n) (Subtype.val : Y → BitString n)
  let Γ_XYc := Γtilde.submatrix (Subtype.val : X → BitString n) (Subtype.val : ↥(Yᶜ) → BitString n)
  have hvec_split :
      ‖Γtilde‖ • uX =
        Matrix.toEuclideanLin Γ_XY vY + Matrix.toEuclideanLin Γ_XYc vYc := by
    ext x
    have hx := congrArg (fun w : EuclideanSpace ℝ (BitString n) ↦ w.ofLp x.1) hsing
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, WithLp.ofLp_add, Pi.add_apply,
      toEuclideanLin_apply_ofLp, Γ_XY, Γ_XYc, submatrix_apply, uX, vY, vYc] at hx ⊢
    rw [← hx, ← sum_add_sum_compl Y, ← Finset.sum_coe_sort Y, ← Finset.sum_coe_sort Yᶜ]
  have hnorm_tri :
      ‖Γtilde‖ * ‖uX‖ ≤ ‖Γ_XY‖ * ‖vY‖ + ‖Γ_XYc‖ * ‖vYc‖ := by
    have h1 : ‖Γtilde‖ * ‖uX‖ = ‖‖Γtilde‖ • uX‖ := by
      rw [norm_smul, Real.norm_of_nonneg (norm_nonneg _)]
    have h2 : ‖Matrix.toEuclideanLin Γ_XY vY‖ ≤ ‖Γ_XY‖ * ‖vY‖ :=
      norm_toEuclideanLin_le Γ_XY vY
    have h3 : ‖Matrix.toEuclideanLin Γ_XYc vYc‖ ≤ ‖Γ_XYc‖ * ‖vYc‖ :=
      norm_toEuclideanLin_le Γ_XYc vYc
    rw [h1, hvec_split]
    exact (norm_add_le _ _).trans (add_le_add h2 h3)
  have hsub_Yc : ‖Γ_XYc‖ ≤ ‖Γtilde‖ :=
    opNorm_submatrix_le Γtilde Subtype.val_injective Subtype.val_injective
  have hdiff_bound : ‖Γtilde‖ * (‖uX‖ - ‖vYc‖) ≤ ‖Γ_XY‖ := by
    have h1 : ‖Γ_XY‖ * ‖vY‖ ≤ ‖Γ_XY‖ :=
      (mul_le_mul_of_nonneg_left hvY_le1 (norm_nonneg _)).trans_eq (mul_one _)
    have h2 : ‖Γ_XYc‖ * ‖vYc‖ ≤ ‖Γtilde‖ * ‖vYc‖ :=
      mul_le_mul_of_nonneg_right hsub_Yc (norm_nonneg _)
    linarith
  have hsq_diff : 1 / 2 ≤ ‖uX‖ ^ 2 - ‖vYc‖ ^ 2 := by rw [huX_sq, hvYc_sq]; exact hgap
  have hsum_pos : 0 < ‖uX‖ + ‖vYc‖ := by
    have hu_pos : 0 < ‖uX‖ := by
      by_contra h0
      have : ‖uX‖ = 0 := le_antisymm (not_lt.mp h0) (norm_nonneg _)
      nlinarith [sq_nonneg ‖vYc‖]
    linarith [norm_nonneg vYc]
  have hdiff_ge : 1 / 4 ≤ ‖uX‖ - ‖vYc‖ := by
    have hsum_le2 : ‖uX‖ + ‖vYc‖ ≤ 2 := by linarith
    have hfact : (‖uX‖ - ‖vYc‖) * (‖uX‖ + ‖vYc‖) = ‖uX‖ ^ 2 - ‖vYc‖ ^ 2 := by ring
    nlinarith
  have hmul : (1 / 4 : ℝ) * ‖Γtilde‖ ≤ ‖Γtilde‖ * (‖uX‖ - ‖vYc‖) := by
    nlinarith [norm_nonneg Γtilde]
  exact hmul.trans hdiff_bound

/-- **Section 5.3 (`sec:usual`)**: direct reduction from a degree-`d` partial dual polynomial
(`partialDualObj X Y φ ≥ 1 / 3`) to a worst-case `X × Y` adversary matrix `Γ = Γ̃[X, Y]` with
`‖Γ ∘ Δ_j‖ ≤ 1` for all `j` and `‖Γ‖ ≥ (d / 2 + 1) / 4`. -/
theorem partial_dualPoly_to_usual_adversary_matrix {n d : ℕ} (hd : d < n)
    {X Y : Finset (BitString n)} {φ : BitString n → ℝ}
    (hφ : IsPartialDualPoly X Y d φ) (hobj : 1 / 3 ≤ partialDualObj X Y φ) :
    ∃ Γ : Matrix X Y ℝ,
      (∀ j : Fin n, ‖deltaMaskBy Subtype.val Subtype.val j Γ‖ ≤ 1) ∧
      ((d / 2 + 1 : ℕ) : ℝ) / 4 ≤ ‖Γ‖ := by
  obtain ⟨hμ, hν⟩ := partialMu_partialNu_isProbDist hφ hobj
  have hind := partialMu_partialNu_indistinguishable hφ.2
  set kMax := d / 2
  set m := kMax + 1
  have hkMax_le : kMax ≤ n := by omega
  have h2k_le : 2 * kMax ≤ d := by omega
  have hind2k : IsIndistinguishable id id (partialMu φ) (partialNu φ) (2 * kMax) :=
    fun a ha ↦ hind a (ha.trans h2k_le)
  obtain ⟨Wop, hW⟩ := exists_bindingOp id id hμ.1 hν.1 hkMax_le hind2k
  set Γtilde := adversaryMatOf Wop id (partialNu φ) m
  set Γ : Matrix X Y ℝ :=
    Γtilde.submatrix (Subtype.val : X → BitString n) (Subtype.val : Y → BitString n)
  have hnorm_tilde : ‖Γtilde‖ = m := norm_adversaryMatOf hν hW hkMax_le le_rfl
  have hsing : Matrix.toEuclideanLin Γtilde (deltaVec (partialNu φ)) =
      ‖Γtilde‖ • deltaVec (partialMu φ) := by
    rw [hnorm_tilde]
    exact adversaryMatOf_mulVec_deltaVec hW hkMax_le le_rfl
  refine ⟨Γ, fun j ↦ ?_, ?_⟩
  · have hsub_mask :
        deltaMaskBy Subtype.val Subtype.val j Γ =
          (deltaMaskBy id id j Γtilde).submatrix
            (Subtype.val : X → BitString n) (Subtype.val : Y → BitString n) := by
      ext x y; rfl
    rw [hsub_mask]
    exact (opNorm_submatrix_le (deltaMaskBy id id j Γtilde) Subtype.val_injective
      Subtype.val_injective).trans
        (norm_deltaMaskBy_adversaryMatOf_le_one_bool hW hkMax_le le_rfl j)
  · have hq := norm_submatrix_ge_quarter_of_singular_vec Γtilde hμ hν hsing
      (partialMu_sub_partialNu_ge_half hφ hobj)
    rw [hnorm_tilde] at hq
    linarith

/-! ### Bridge to `Cslib.Quantum.generalAdversary` and `Cslib.QueryComplexity.approxDegree` -/

/-- Symmetric bipartite lift of a rectangular `X × Y` matrix `Γ` to a `{0, 1}^n × {0, 1}^n`
matrix supported on `(X × Y) ∪ (Y × X)`. -/
@[expose] def symmetrizeAdvMat {n : ℕ} {X Y : Finset (BitString n)} (Γ : Matrix X Y ℝ) :
    Matrix (BitString n) (BitString n) ℝ :=
  Matrix.of fun x y ↦
    if hx : x ∈ X then
      if hy : y ∈ Y then Γ ⟨x, hx⟩ ⟨y, hy⟩ else 0
    else if hx' : x ∈ Y then
      if hy' : y ∈ X then Γ ⟨y, hy'⟩ ⟨x, hx'⟩ else 0
    else 0

theorem symmetrizeAdvMat_isSymm {n : ℕ} {X Y : Finset (BitString n)}
    (hdisj : Disjoint X Y) (Γ : Matrix X Y ℝ) :
    (symmetrizeAdvMat Γ).IsSymm := by
  ext x y
  simp only [transpose_apply, symmetrizeAdvMat, Matrix.of_apply]
  by_cases hxX : x ∈ X <;> by_cases hyY : y ∈ Y
  · have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hyY
    simp [hxX, hyY, hyX]
  · by_cases hyX : y ∈ X
    · have hxY : x ∉ Y := Finset.disjoint_left.mp hdisj hxX
      simp [hxX, hyY, hyX, hxY]
    · simp [hxX, hyY, hyX]
  · by_cases hxY : x ∈ Y
    · have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hyY
      simp [hxX, hyY, hxY, hyX]
    · simp [hxX, hyY, hxY]
  · by_cases hxY : x ∈ Y <;> by_cases hyX : y ∈ X <;> simp [hxX, hyY, hxY, hyX]

theorem symmetrizeAdvMat_isAdversaryMatrix {n : ℕ} {X Y : Finset (BitString n)}
    (hdisj : Disjoint X Y) (Γ : Matrix X Y ℝ) :
    IsAdversaryMatrix (fun x ↦ x ∈ X ∪ Y) (fun x ↦ decide (x ∈ X)) (symmetrizeAdvMat Γ) := by
  intro x y hne
  simp only [symmetrizeAdvMat, Matrix.of_apply] at hne
  by_cases hxX : x ∈ X
  · by_cases hyY : y ∈ Y
    · have hyX : y ∉ X := Finset.disjoint_right.mp hdisj hyY
      refine ⟨mem_union_left Y hxX, mem_union_right X hyY, ?_⟩
      simp [hxX, hyX]
    · simp [hxX, hyY] at hne
  · by_cases hxY : x ∈ Y
    · by_cases hyX : y ∈ X
      · refine ⟨mem_union_right X hxY, mem_union_left Y hyX, ?_⟩
        simp [hxX, hyX]
      · simp [hxX, hxY, hyX] at hne
    · simp [hxX, hxY] at hne

theorem norm_symmetrizeAdvMat {n : ℕ} {X Y : Finset (BitString n)}
    (hdisj : Disjoint X Y) (Γ : Matrix X Y ℝ) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (symmetrizeAdvMat Γ)‖ = ‖Γ‖ := by
  rw [Matrix.l2_opNorm_toEuclideanCLM]
  refine le_antisymm ?_ ?_
  · refine opNorm_le_of_inner (symmetrizeAdvMat Γ) (norm_nonneg Γ) fun u v hu hv ↦ ?_
    let uX : EuclideanSpace ℝ X := WithLp.toLp 2 fun x : X ↦ u.ofLp x.1
    let uY : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y : Y ↦ u.ofLp y.1
    let vX : EuclideanSpace ℝ X := WithLp.toLp 2 fun x : X ↦ v.ofLp x.1
    let vY : EuclideanSpace ℝ Y := WithLp.toLp 2 fun y : Y ↦ v.ofLp y.1
    have hu_sq : ‖uX‖ ^ 2 + ‖uY‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      change ∑ x : X, u.ofLp x.1 ^ 2 + ∑ y : Y, u.ofLp y.1 ^ 2 ≤ 1
      rw [Finset.sum_coe_sort X (fun x ↦ u.ofLp x ^ 2),
        Finset.sum_coe_sort Y (fun y ↦ u.ofLp y ^ 2), ← sum_union hdisj]
      exact (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one u).mp hu)
    have hv_sq : ‖vX‖ ^ 2 + ‖vY‖ ^ 2 ≤ 1 := by
      rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq]
      change ∑ x : X, v.ofLp x.1 ^ 2 + ∑ y : Y, v.ofLp y.1 ^ 2 ≤ 1
      rw [Finset.sum_coe_sort X (fun x ↦ v.ofLp x ^ 2),
        Finset.sum_coe_sort Y (fun y ↦ v.ofLp y ^ 2), ← sum_union hdisj]
      exact (sum_le_univ_sum_of_nonneg fun _ ↦ sq_nonneg _).trans
        ((EuclideanSpace.norm_le_one_iff_sum_sq_le_one v).mp hv)
    have hsplit :
        inner ℝ u (Matrix.toEuclideanLin (symmetrizeAdvMat Γ) v) =
          inner ℝ uX (Matrix.toEuclideanLin Γ vY) +
            inner ℝ vX (Matrix.toEuclideanLin Γ uY) := by
      rw [inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum, inner_toEuclideanLin_eq_sum]
      rw [← sum_add_sum_compl (X ∪ Y), sum_union hdisj]
      have hcompl : ∑ x ∈ (X ∪ Y)ᶜ, ∑ y, u.ofLp x * symmetrizeAdvMat Γ x y * v.ofLp y = 0 := by
        refine sum_eq_zero fun x hx ↦ sum_eq_zero fun y _ ↦ ?_
        have hnot : x ∉ X ∪ Y := mem_compl.mp hx
        have hnx : x ∉ X := fun h ↦ hnot (mem_union_left Y h)
        have hny : x ∉ Y := fun h ↦ hnot (mem_union_right X h)
        simp [symmetrizeAdvMat, hnx, hny]
      have hXpart : ∑ x ∈ X, ∑ y, u.ofLp x * symmetrizeAdvMat Γ x y * v.ofLp y =
          ∑ x : X, ∑ y : Y, uX.ofLp x * Γ x y * vY.ofLp y := by
        rw [← Finset.sum_coe_sort X]
        refine sum_congr rfl fun x _ ↦ ?_
        rw [← sum_add_sum_compl Y, ← Finset.sum_coe_sort Y]
        have h0 : ∑ y ∈ Yᶜ, u.ofLp x.1 * symmetrizeAdvMat Γ x.1 y * v.ofLp y = 0 := by
          refine sum_eq_zero fun y hy ↦ ?_
          simp [symmetrizeAdvMat, x.2, mem_compl.mp hy]
        rw [h0, add_zero]
        refine sum_congr rfl fun y _ ↦ ?_
        simp [symmetrizeAdvMat, x.2, y.2, uX, vY]
      have hYpart : ∑ x ∈ Y, ∑ y, u.ofLp x * symmetrizeAdvMat Γ x y * v.ofLp y =
          ∑ x : X, ∑ y : Y, vX.ofLp x * Γ x y * uY.ofLp y := by
        rw [← Finset.sum_coe_sort Y]
        have h1 : ∑ y : Y, ∑ x, u.ofLp y.1 * symmetrizeAdvMat Γ y.1 x * v.ofLp x =
            ∑ y : Y, ∑ x : X, vX.ofLp x * Γ x y * uY.ofLp y := by
          refine sum_congr rfl fun y _ ↦ ?_
          have hnyX : y.1 ∉ X := Finset.disjoint_right.mp hdisj y.2
          rw [← sum_add_sum_compl X, ← Finset.sum_coe_sort X]
          have h0 : ∑ x ∈ Xᶜ, u.ofLp y.1 * symmetrizeAdvMat Γ y.1 x * v.ofLp x = 0 := by
            refine sum_eq_zero fun x hx ↦ ?_
            simp [symmetrizeAdvMat, hnyX, y.2, mem_compl.mp hx]
          rw [h0, add_zero]
          refine sum_congr rfl fun x _ ↦ ?_
          simp only [symmetrizeAdvMat, Matrix.of_apply, hnyX, ↓reduceDIte, y.2, x.2, vX, uY]
          ring
        rw [h1, sum_comm]
      rw [hcompl, add_zero, hXpart, hYpart]
    have hcs : ‖uX‖ * ‖vY‖ + ‖vX‖ * ‖uY‖ ≤ 1 := by
      nlinarith [sq_nonneg (‖uX‖ - ‖vY‖), sq_nonneg (‖vX‖ - ‖uY‖)]
    rw [hsplit]
    calc inner ℝ uX (Matrix.toEuclideanLin Γ vY) + inner ℝ vX (Matrix.toEuclideanLin Γ uY)
        ≤ ‖Γ‖ * ‖uX‖ * ‖vY‖ + ‖Γ‖ * ‖vX‖ * ‖uY‖ :=
            add_le_add ((le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm Γ uX vY))
              ((le_abs_self _).trans (abs_inner_toEuclideanLin_le_opNorm Γ vX uY))
      _ = ‖Γ‖ * (‖uX‖ * ‖vY‖ + ‖vX‖ * ‖uY‖) := by ring
      _ ≤ ‖Γ‖ * 1 := mul_le_mul_of_nonneg_left hcs (norm_nonneg Γ)
      _ = ‖Γ‖ := mul_one _
  · have hsub : (symmetrizeAdvMat Γ).submatrix (Subtype.val : X → BitString n)
        (Subtype.val : Y → BitString n) = Γ := by
      ext x y
      simp [symmetrizeAdvMat, x.2, y.2]
    calc ‖Γ‖ = ‖(symmetrizeAdvMat Γ).submatrix (Subtype.val : X → BitString n)
              (Subtype.val : Y → BitString n)‖ := congrArg norm hsub.symm
      _ ≤ ‖symmetrizeAdvMat Γ‖ :=
          opNorm_submatrix_le (symmetrizeAdvMat Γ) Subtype.val_injective Subtype.val_injective

theorem maxDiffNorm_symmetrizeAdvMat_le {n : ℕ} {X Y : Finset (BitString n)}
    (hdisj : Disjoint X Y) (Γ : Matrix X Y ℝ) {K : ℝ} (hK : 0 ≤ K)
    (h : ∀ j : Fin n, ‖deltaMaskBy Subtype.val Subtype.val j Γ‖ ≤ K) :
    maxDiffNorm (symmetrizeAdvMat Γ) ≤ K := by
  rw [maxDiffNorm_le_iff hK]
  intro j
  have hhad : (symmetrizeAdvMat Γ).hadamard (diffMatrix j) =
      symmetrizeAdvMat (deltaMaskBy Subtype.val Subtype.val j Γ) := by
    ext x y
    simp only [Matrix.hadamard_apply, diffMatrix_apply, symmetrizeAdvMat, Matrix.of_apply,
      deltaMaskBy_apply]
    by_cases hxX : x ∈ X
    · by_cases hyY : y ∈ Y
      · by_cases hxy : x j ≠ y j <;> simp [hxX, hyY, hxy]
      · simp [hxX, hyY]
    · by_cases hxY : x ∈ Y
      · by_cases hyX : y ∈ X
        · by_cases hxy : x j ≠ y j
          · have hyx : y j ≠ x j := hxy.symm
            simp [hxX, hxY, hyX, hxy, hyx]
          · have hyx : ¬ y j ≠ x j := fun h' ↦ hxy h'.symm
            simp [hxX, hxY, hyX, hxy, hyx]
        · simp [hxX, hxY, hyX]
      · simp [hxX, hxY]
  rw [hhad, norm_symmetrizeAdvMat hdisj]
  exact h j

/-- **Section 5.3 (`sec:usual`), `ADV±` bridge**: any degree-`d` partial dual polynomial with
objective `≥ 1 / 3` yields the explicit negative-weight adversary lower bound
`(d / 2 + 1) / 4 ≤ Cslib.Quantum.generalAdversary (· ∈ X ∪ Y) (decide (· ∈ X))`. -/
theorem partial_dualPoly_le_generalAdversary {n d : ℕ} (hd : d < n)
    {X Y : Finset (BitString n)} (hdisj : Disjoint X Y) {φ : BitString n → ℝ}
    (hφ : IsPartialDualPoly X Y d φ) (hobj : 1 / 3 ≤ partialDualObj X Y φ) :
    ((d / 2 + 1 : ℕ) : ℝ) / 4 ≤
      generalAdversary (fun x ↦ x ∈ X ∪ Y) (fun x ↦ decide (x ∈ X)) := by
  obtain ⟨Γ, hΔ, hnorm⟩ := partial_dualPoly_to_usual_adversary_matrix hd hφ hobj
  have hsym := symmetrizeAdvMat_isSymm hdisj Γ
  have hadv := symmetrizeAdvMat_isAdversaryMatrix hdisj Γ
  have hmax := maxDiffNorm_symmetrizeAdvMat_le hdisj Γ zero_le_one hΔ
  have hle := le_generalAdversary hsym hadv
  rw [norm_symmetrizeAdvMat hdisj] at hle
  rcases (maxDiffNorm_nonneg (symmetrizeAdvMat Γ)).eq_or_lt with h0 | hpos
  · have hzero := eq_zero_of_maxDiffNorm_eq_zero hadv h0.symm
    have hnorm0 : ‖Γ‖ = 0 := by
      rw [← norm_symmetrizeAdvMat hdisj, hzero, map_zero, norm_zero]
    have hpos_m : (0 : ℝ) < ((d / 2 + 1 : ℕ) : ℝ) / 4 := by positivity
    linarith
  · have hdiv : ‖Γ‖ ≤ ‖Γ‖ / maxDiffNorm (symmetrizeAdvMat Γ) := by
      rw [le_div_iff₀ hpos]
      exact (mul_le_mul_of_nonneg_left hmax (norm_nonneg Γ)).trans_eq (mul_one _)
    exact hnorm.trans (hdiv.trans hle)

/-- **Direct polynomial-to-adversary inequality (`adeg_{1/3}(f) ≤ 8 · ADV±(f)`)** for every total
Boolean function `f : BooleanFunction n`, linking `Cslib.QueryComplexity.approxDegree` directly
to `Cslib.Quantum.generalAdversary`. -/
theorem approxDegree_le_eight_mul_generalAdversary {n : ℕ} (f : BooleanFunction n) :
    (approxDegree (1 / 3 : ℝ≥0) f : ℝ) ≤ 8 * generalAdversary (fun _ ↦ True) f := by
  rcases Nat.eq_zero_or_pos (approxDegree (1 / 3 : ℝ≥0) f) with h0 | hpos
  · rw [h0, Nat.cast_zero]
    exact mul_nonneg (by norm_num) (generalAdversary_nonneg _ _)
  · set d := approxDegree (1 / 3 : ℝ≥0) f - 1
    have hd_succ : approxDegree (1 / 3 : ℝ≥0) f = d + 1 := by omega
    have hd_lt : d < n := by
      have := approxDegree_le_card (ε := (1 / 3 : ℝ≥0)) (f := f)
      omega
    obtain ⟨v, hleast, hgreat⟩ := dualTotal_exists_opt hd_lt (fun x ↦ bitVal ℝ (f x))
    have hv : 1 / 3 ≤ v := by
      by_contra hlt
      obtain ⟨p, hp, hp_err⟩ := hleast.1
      have hap : ∀ x, |p x - bitVal ℝ (f x)| ≤ ((1 / 3 : ℝ≥0) : ℝ) := fun x ↦ by
        rw [abs_sub_comm]
        exact (hp_err x).trans (by norm_num; linarith)
      have hle := approxDegree_le_of_mem_lowDegree hp hap
      omega
    obtain ⟨φ, hφ, hφ_eq⟩ := hgreat.1
    obtain ⟨hμ, hν⟩ := totalMu_totalNu_isProbDist hφ
    have hind := totalMu_totalNu_indistinguishable hφ.2
    set kMax := d / 2
    set m := kMax + 1
    have hkMax_le : kMax ≤ n := by omega
    have h2k_le : 2 * kMax ≤ d := by omega
    have hind2k : IsIndistinguishable id id (totalMu φ) (totalNu φ) (2 * kMax) :=
      fun a ha ↦ hind a (ha.trans h2k_le)
    obtain ⟨Wop, hW⟩ := exists_bindingOp id id hμ.1 hν.1 hkMax_le hind2k
    set Γtilde := adversaryMatOf Wop id (totalNu φ) m
    let X : Finset (BitString n) := univ.filter fun x ↦ f x = true
    let Y : Finset (BitString n) := univ.filter fun x ↦ f x = false
    have hdisj : Disjoint X Y := by
      rw [Finset.disjoint_left]
      intro x hx hy
      have h1 := (mem_filter.mp hx).2
      have h2 := (mem_filter.mp hy).2
      rw [h1] at h2; cases h2
    have hYc : Yᶜ = X := by
      ext x
      simp only [mem_compl, mem_filter, mem_univ, true_and, X, Y]
      cases f x <;> simp
    have hgap : 1 / 2 ≤ ∑ x ∈ X, totalMu φ x - ∑ y ∈ Yᶜ, totalNu φ y := by
      rw [hYc]
      have hrew : ∑ x ∈ X, totalMu φ x - ∑ x ∈ X, totalNu φ x =
          2 * ∑ x, φ x * bitVal ℝ (f x) := by
        rw [← sum_sub_distrib, sum_filter, mul_sum]
        refine sum_congr rfl fun x _ ↦ ?_
        cases hfx : f x
        · simp [bitVal]
        · simp only [↓reduceIte, totalMu, totalNu, bitVal, mul_one]
          rcases le_total 0 (φ x) with h | h
          · rw [max_eq_right h, max_eq_left (by linarith)]; ring
          · rw [max_eq_left h, max_eq_right (by linarith)]; ring
      linarith
    have hnorm_tilde : ‖Γtilde‖ = m := norm_adversaryMatOf hν hW hkMax_le le_rfl
    have hsing : Matrix.toEuclideanLin Γtilde (deltaVec (totalNu φ)) =
        ‖Γtilde‖ • deltaVec (totalMu φ) := by
      rw [hnorm_tilde]
      exact adversaryMatOf_mulVec_deltaVec hW hkMax_le le_rfl
    set Γ : Matrix X Y ℝ :=
      Γtilde.submatrix (Subtype.val : X → BitString n) (Subtype.val : Y → BitString n)
    have hnorm_Γ : (m : ℝ) / 4 ≤ ‖Γ‖ := by
      have := norm_submatrix_ge_quarter_of_singular_vec Γtilde hμ hν hsing hgap
      rw [hnorm_tilde] at this
      linarith
    have hΔ : ∀ j : Fin n, ‖deltaMaskBy Subtype.val Subtype.val j Γ‖ ≤ 1 := fun j ↦ by
      have hsub_mask :
          deltaMaskBy Subtype.val Subtype.val j Γ =
            (deltaMaskBy id id j Γtilde).submatrix
              (Subtype.val : X → BitString n) (Subtype.val : Y → BitString n) := by
        ext x y; rfl
      rw [hsub_mask]
      exact (opNorm_submatrix_le (deltaMaskBy id id j Γtilde) Subtype.val_injective
        Subtype.val_injective).trans
        (norm_deltaMaskBy_adversaryMatOf_le_one_bool hW hkMax_le le_rfl j)
    have hsym := symmetrizeAdvMat_isSymm hdisj Γ
    have hadv : IsAdversaryMatrix (fun _ ↦ True) f (symmetrizeAdvMat Γ) := by
      intro x y hne
      have h1 := symmetrizeAdvMat_isAdversaryMatrix hdisj Γ x y hne
      refine ⟨trivial, trivial, ?_⟩
      have hfx : decide (x ∈ X) = f x := by simp [X]
      have hfy : decide (y ∈ X) = f y := by simp [X]
      rw [← hfx, ← hfy]
      exact h1.2.2
    have hmax := maxDiffNorm_symmetrizeAdvMat_le hdisj Γ zero_le_one hΔ
    have hle := le_generalAdversary hsym hadv
    rw [norm_symmetrizeAdvMat hdisj] at hle
    have hΓ_le_adv : ‖Γ‖ ≤ generalAdversary (fun _ ↦ True) f := by
      rcases (maxDiffNorm_nonneg (symmetrizeAdvMat Γ)).eq_or_lt with h0 | hpos'
      · have hzero := eq_zero_of_maxDiffNorm_eq_zero hadv h0.symm
        have hnorm0 : ‖Γ‖ = 0 := by
          rw [← norm_symmetrizeAdvMat hdisj, hzero, map_zero, norm_zero]
        have hpos_m : (0 : ℝ) < (m : ℝ) / 4 := by positivity
        linarith
      · have hdiv : ‖Γ‖ ≤ ‖Γ‖ / maxDiffNorm (symmetrizeAdvMat Γ) := by
          rw [le_div_iff₀ hpos']
          exact (mul_le_mul_of_nonneg_left hmax (norm_nonneg Γ)).trans_eq (mul_one _)
        exact hdiv.trans hle
    have hdm : ((d + 1 : ℕ) : ℝ) ≤ 2 * (m : ℝ) := by
      have : d + 1 ≤ 2 * m := by omega
      exact_mod_cast this
    rw [hd_succ]
    linarith

/-! ### Intended-domain joint non-vacuity witness -/

/-- **Intended-domain joint non-vacuity witness**: on the 3-bit parity function (`n = 3`, `d = 2`),
the normalized parity dual polynomial `φ(x) = χ_{[3]}(x) / 8` jointly satisfies `IsDualPoly 2 φ`,
`IsPartialDualPoly X Y 2 φ`, `∑ x, φ x * bitVal ℝ (parity 3 x) = 1 / 2 ≥ 1 / 3`, and
`partialDualObj X Y φ = 1 / 2 ≥ 1 / 3`, witnessing that the main reduction theorems are inhabited
on a non-degenerate Boolean function with `d = 2 < 3 = n`. -/
theorem polynomial_reduction_nonvacuity_witness :
    ∃ (X Y : Finset (BitString 3)) (φ : BitString 3 → ℝ),
      Disjoint X Y ∧ X.Nonempty ∧ Y.Nonempty ∧
      IsDualPoly 2 φ ∧
      IsPartialDualPoly X Y 2 φ ∧
      1 / 3 ≤ ∑ x, φ x * bitVal ℝ (decide (x ∈ X)) ∧
      1 / 3 ≤ partialDualObj X Y φ := by
  let X : Finset (BitString 3) := univ.filter fun x ↦ chi ℝ univ x = 1
  let Y : Finset (BitString 3) := univ.filter fun x ↦ chi ℝ univ x = -1
  let φ : BitString 3 → ℝ := fun x ↦ (1 / 8 : ℝ) * chi ℝ univ x
  have hdisj : Disjoint X Y := by
    rw [Finset.disjoint_left]
    intro x hx hy
    have h1 := (mem_filter.mp hx).2
    have h2 := (mem_filter.mp hy).2
    linarith
  have hXne : X.Nonempty := ⟨fun _ ↦ false, by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    simp [chi_eq_prod_signVal, signVal]⟩
  have hYne : Y.Nonempty := ⟨fun i ↦ i = 0, by
    rw [mem_filter]
    refine ⟨mem_univ _, ?_⟩
    rw [chi_eq_prod_signVal]
    norm_num [Fin.prod_univ_three, signVal]⟩
  have hdual : IsDualPoly 2 φ := by
    refine ⟨?_, fun S hS ↦ ?_⟩
    · calc ∑ x : BitString 3, |(1 / 8 : ℝ) * chi ℝ univ x|
          = ∑ _x : BitString 3, (1 / 8 : ℝ) := sum_congr rfl fun x _ ↦ by
              rw [abs_mul, abs_chi, mul_one, abs_of_pos (by norm_num)]
        _ = 1 := by norm_num [sum_const, Fintype.card_pi]
    · have hne : symmDiff (univ : Finset (Fin 3)) S ≠ ∅ := by
        intro hemp
        have heq : (univ : Finset (Fin 3)) = S := symmDiff_eq_bot.mp hemp
        have hcard : S.card = 3 := by rw [← heq]; simp
        omega
      calc ∑ x : BitString 3, (1 / 8 : ℝ) * chi ℝ univ x * chi ℝ S x
          = (1 / 8 : ℝ) * ∑ x : BitString 3, chi ℝ (symmDiff univ S) x := by
              rw [mul_sum]; refine sum_congr rfl fun x _ ↦ by rw [mul_assoc, chi_mul_chi]
        _ = 0 := by simp [sum_chi, hne]
  have hchi_pm (x : BitString 3) : chi ℝ univ x = 1 ∨ chi ℝ univ x = -1 := by
    have h := abs_chi (ι := Fin 3) univ x
    exact abs_eq (by norm_num) |>.mp h
  have hYc : Yᶜ = X := by
    ext x
    simp only [mem_compl, mem_filter, mem_univ, true_and, X, Y]
    rcases hchi_pm x with h | h <;> simp [h] <;> norm_num
  have hXcard : X.card = 4 := by
    have hsum0 : ∑ x : BitString 3, chi ℝ univ x = 0 := by
      rw [sum_chi]
      simp [Finset.univ_nonempty.ne_empty]
    have hsplit : ∑ x : BitString 3, chi ℝ univ x = (X.card : ℝ) - (Y.card : ℝ) := by
      rw [← sum_add_sum_compl Y, hYc]
      have h1 : ∑ x ∈ Y, chi ℝ univ x = -(Y.card : ℝ) := by
        calc ∑ x ∈ Y, chi ℝ univ x = ∑ _x ∈ Y, (-1 : ℝ) :=
                sum_congr rfl fun x hx ↦ (mem_filter.mp hx).2
          _ = -(Y.card : ℝ) := by simp
      have h2 : ∑ x ∈ X, chi ℝ univ x = (X.card : ℝ) := by
        calc ∑ x ∈ X, chi ℝ univ x = ∑ _x ∈ X, (1 : ℝ) :=
                sum_congr rfl fun x hx ↦ (mem_filter.mp hx).2
          _ = (X.card : ℝ) := by simp
      linarith
    have htot : X.card + Y.card = 8 := by
      have := Finset.card_add_card_compl Y
      rw [hYc, Fintype.card_pi] at this
      norm_num at this
      omega
    have hreal : (X.card : ℝ) = (Y.card : ℝ) := by linarith
    have hnat : X.card = Y.card := Nat.cast_injective hreal
    omega
  have hYcard : Y.card = 4 := by
    have := Finset.card_add_card_compl Y
    rw [hYc, hXcard, Fintype.card_pi] at this
    norm_num at this
    omega
  have hsumX : ∑ x ∈ X, max 0 (φ x) = 1 / 2 := by
    calc ∑ x ∈ X, max 0 (φ x) = ∑ _x ∈ X, (1 / 8 : ℝ) := sum_congr rfl fun x hx ↦ by
            have hx1 : chi ℝ univ x = 1 := (mem_filter.mp hx).2
            simp [φ, hx1]
      _ = 1 / 2 := by rw [sum_const, hXcard]; norm_num
  have hsumY : ∑ y ∈ Y, max 0 (-φ y) = 1 / 2 := by
    calc ∑ y ∈ Y, max 0 (-φ y) = ∑ _y ∈ Y, (1 / 8 : ℝ) := sum_congr rfl fun y hy ↦ by
            have hy1 : chi ℝ univ y = -1 := (mem_filter.mp hy).2
            simp [φ, hy1]
      _ = 1 / 2 := by rw [sum_const, hYcard]; norm_num
  have hsumYc_neg : ∑ x ∈ Yᶜ, max 0 (-φ x) = 0 := by
    rw [hYc]
    refine sum_eq_zero fun x hx ↦ ?_
    have hx1 : chi ℝ univ x = 1 := (mem_filter.mp hx).2
    simp [φ, hx1]
  have hcorr_eq : ∑ x, φ x * bitVal ℝ (decide (x ∈ X)) = 1 / 2 := by
    rw [← sum_add_sum_compl X]
    have h1 : ∑ x ∈ X, φ x * bitVal ℝ (decide (x ∈ X)) = 1 / 2 := by
      calc ∑ x ∈ X, φ x * bitVal ℝ (decide (x ∈ X)) = ∑ _x ∈ X, (1 / 8 : ℝ) :=
              sum_congr rfl fun x hx ↦ by
                have hx1 : chi ℝ univ x = 1 := (mem_filter.mp hx).2
                simp [φ, hx, hx1, bitVal]
        _ = 1 / 2 := by rw [sum_const, hXcard]; norm_num
    have h2 : ∑ x ∈ Xᶜ, φ x * bitVal ℝ (decide (x ∈ X)) = 0 := by
      refine sum_eq_zero fun x hx ↦ ?_
      simp [mem_compl.mp hx, bitVal]
    linarith
  refine ⟨X, Y, φ, hdisj, hXne, hYne, hdual, ⟨by linarith, hdual.2⟩, by linarith, ?_⟩
  rw [partialDualObj_eq, hsumX, hsumYc_neg]
  norm_num

end Papers.arxiv_2301_10317
