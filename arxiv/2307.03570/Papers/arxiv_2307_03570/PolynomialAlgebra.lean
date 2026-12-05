module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Miquel Oliu-Barton, "Absorbing games with
   irrational values", arXiv:2307.03570, https://arxiv.org/abs/2307.03570. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Algebra.Polynomial.SpecificDegree
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Topology.Order.IntermediateValue

/-!
# Polynomial and Algebraic Number Calculations for Absorbing Games with Irrational Values

This module formalizes the polynomial irreducibility, real root uniqueness, equalizer
algebraic identities, and quadratic algebraic number parametrization from Miquel Oliu-Barton,
*Absorbing games with irrational values* (`arXiv:2307.03570`), under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2307_03570

/-! ### Characteristic Cubic Polynomial $P(z) = z^3 - 5z^2 + 10z - 7$ -/

/-- The rational cubic polynomial $P(z) = z^3 - 5z^2 + 10z - 7$ associated with the $3 \times 3$
starred absorbing game. -/
@[expose] noncomputable def charPolyThreeRat : Polynomial ℚ :=
  Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 10 * Polynomial.X - 7

/-- Definitional unfolding of `charPolyThreeRat`. -/
theorem charPolyThreeRat_def :
    charPolyThreeRat = Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 10 * Polynomial.X - 7 :=
  rfl

/-- Evaluation formula for `charPolyThreeRat`. -/
@[simp]
theorem eval_charPolyThreeRat (q : ℚ) :
    charPolyThreeRat.eval q = q ^ 3 - 5 * q ^ 2 + 10 * q - 7 := by
  simp [charPolyThreeRat_def]

/-- The real cubic polynomial $P(z) = z^3 - 5z^2 + 10z - 7$ whose unique real root is the
limit value of the $3 \times 3$ starred absorbing game. -/
@[expose] noncomputable def charPolyThree : Polynomial ℝ :=
  Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 10 * Polynomial.X - 7

/-- Definitional unfolding of `charPolyThree`. -/
theorem charPolyThree_def :
    charPolyThree = Polynomial.X ^ 3 - 5 * Polynomial.X ^ 2 + 10 * Polynomial.X - 7 :=
  rfl

/-- Evaluation formula for `charPolyThree`. -/
@[simp]
theorem eval_charPolyThree (z : ℝ) :
    charPolyThree.eval z = z ^ 3 - 5 * z ^ 2 + 10 * z - 7 := by
  simp [charPolyThree_def]

private theorem charPolyThreeRat_eq_X_pow_sub :
    charPolyThreeRat =
      Polynomial.X ^ 3 - (5 * Polynomial.X ^ 2 - 10 * Polynomial.X + 7) := by
  rw [charPolyThreeRat_def]
  ring

private theorem degree_charPolyThreeRat_tail_lt :
    (5 * Polynomial.X ^ 2 - 10 * Polynomial.X + 7 : Polynomial ℚ).degree < (3 : ℕ) := by
  have h5 : (5 : Polynomial ℚ).degree ≤ 0 := by
    rw [← Polynomial.C_ofNat]
    exact Polynomial.degree_C_le
  have h10 : (10 : Polynomial ℚ).degree ≤ 0 := by
    rw [← Polynomial.C_ofNat]
    exact Polynomial.degree_C_le
  have h7 : (7 : Polynomial ℚ).degree ≤ 0 := by
    rw [← Polynomial.C_ofNat]
    exact Polynomial.degree_C_le
  have h1 : (5 * Polynomial.X ^ 2 : Polynomial ℚ).degree ≤ 2 :=
    (Polynomial.degree_mul_le _ _).trans (add_le_add h5 (Polynomial.degree_X_pow_le 2))
  have h2 : (10 * Polynomial.X : Polynomial ℚ).degree ≤ 1 :=
    (Polynomial.degree_mul_le _ _).trans (add_le_add h10 Polynomial.degree_X_le)
  have h12 : (5 * Polynomial.X ^ 2 - 10 * Polynomial.X : Polynomial ℚ).degree ≤ 2 :=
    (Polynomial.degree_sub_le _ _).trans (max_le h1 (h2.trans (by decide)))
  have h123 : (5 * Polynomial.X ^ 2 - 10 * Polynomial.X + 7 : Polynomial ℚ).degree ≤ 2 :=
    (Polynomial.degree_add_le _ _).trans (max_le h12 (h7.trans (by decide)))
  exact lt_of_le_of_lt h123 (by decide)

private theorem charPolyThreeRat_monic : charPolyThreeRat.Monic := by
  rw [charPolyThreeRat_eq_X_pow_sub]
  exact Polynomial.monic_X_pow_sub degree_charPolyThreeRat_tail_lt

private theorem natDegree_charPolyThreeRat : charPolyThreeRat.natDegree = 3 := by
  rw [charPolyThreeRat_eq_X_pow_sub]
  have hlt : (5 * Polynomial.X ^ 2 - 10 * Polynomial.X + 7 : Polynomial ℚ).natDegree <
      (Polynomial.X ^ 3 : Polynomial ℚ).natDegree := by
    rw [Polynomial.natDegree_X_pow]
    have hdeg := degree_charPolyThreeRat_tail_lt
    exact (Polynomial.natDegree_lt_iff_degree_lt (by
      intro h0
      have heval := congrArg (Polynomial.eval (0 : ℚ)) h0
      norm_num at heval)).mpr hdeg
  rw [Polynomial.natDegree_sub_eq_left_of_natDegree_lt hlt, Polynomial.natDegree_X_pow]

private theorem not_isRoot_charPolyThreeRat (q : ℚ) : ¬ charPolyThreeRat.IsRoot q := by
  rw [Polynomial.IsRoot, eval_charPolyThreeRat]
  intro hq
  have hq_eq : (q.num : ℚ) / (q.den : ℚ) = q := Rat.num_div_den q
  have hden_ne : (q.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr q.den_nz
  have hrat : ((q.num ^ 3 - 5 * q.num ^ 2 * (q.den : ℤ) +
      10 * q.num * (q.den : ℤ) ^ 2 - 7 * (q.den : ℤ) ^ 3 : ℤ) : ℚ) = 0 := by
    push_cast
    calc
      (q.num : ℚ) ^ 3 - 5 * (q.num : ℚ) ^ 2 * (q.den : ℚ) +
          10 * (q.num : ℚ) * (q.den : ℚ) ^ 2 - 7 * (q.den : ℚ) ^ 3
        = (q.den : ℚ) ^ 3 * (((q.num : ℚ) / (q.den : ℚ)) ^ 3 -
            5 * ((q.num : ℚ) / (q.den : ℚ)) ^ 2 +
            10 * ((q.num : ℚ) / (q.den : ℚ)) - 7) := by
          field_simp [hden_ne]
      _ = (q.den : ℚ) ^ 3 * (q ^ 3 - 5 * q ^ 2 + 10 * q - 7) := by rw [hq_eq]
      _ = 0 := by rw [hq, mul_zero]
  have hint : q.num ^ 3 - 5 * q.num ^ 2 * (q.den : ℤ) +
      10 * q.num * (q.den : ℤ) ^ 2 - 7 * (q.den : ℤ) ^ 3 = 0 :=
    Int.cast_eq_zero.mp hrat
  have hden_dvd_int : (q.den : ℤ) ∣ q.num ^ 3 :=
    ⟨5 * q.num ^ 2 - 10 * q.num * (q.den : ℤ) + 7 * (q.den : ℤ) ^ 2, by linarith⟩
  have hden_dvd_nat : q.den ∣ q.num.natAbs ^ 3 := by
    have h := Int.natAbs_dvd_natAbs.mpr hden_dvd_int
    simpa [Int.natAbs_pow] using h
  have hcop : Nat.Coprime q.den (q.num.natAbs ^ 3) := q.reduced.symm.pow_right 3
  have hden_one : q.den = 1 :=
    Nat.dvd_one.mp (hcop.dvd_of_dvd_mul_right (by simpa using hden_dvd_nat))
  have hint1 : q.num ^ 3 - 5 * q.num ^ 2 + 10 * q.num - 7 = 0 := by
    rw [hden_one] at hint
    norm_num at hint
    exact hint
  have hnum_dvd : q.num ∣ 7 := ⟨q.num ^ 2 - 5 * q.num + 10, by linarith⟩
  have hnum_abs_dvd : q.num.natAbs ∣ 7 := Int.natAbs_dvd_natAbs.mpr hnum_dvd
  have hle : q.num.natAbs ≤ 7 := Nat.le_of_dvd (by decide) hnum_abs_dvd
  have hcases : q.num = 1 ∨ q.num = -1 ∨ q.num = 7 ∨ q.num = -7 := by
    interval_cases h : q.num.natAbs <;> simp_all [Int.natAbs_eq_iff]; omega
  rcases hcases with h1 | h1 | h1 | h1 <;> { rw [h1] at hint1; norm_num at hint1 }

/-- The rational polynomial $P(z) = z^3 - 5z^2 + 10z - 7$ is irreducible over $\mathbb{Q}$. -/
theorem irreducible_charPolyThreeRat : Irreducible charPolyThreeRat := by
  refine Polynomial.irreducible_of_degree_le_three_of_not_isRoot ?_ not_isRoot_charPolyThreeRat
  rw [natDegree_charPolyThreeRat]
  decide

/-- The real polynomial function $z \mapsto z^3 - 5z^2 + 10z - 7$ is strictly increasing on
$\mathbb{R}$. -/
theorem strictMono_eval_charPolyThree : StrictMono (fun z : ℝ ↦ charPolyThree.eval z) := by
  intro z₁ z₂ hz
  simp only [eval_charPolyThree]
  have hdiff : z₂ ^ 3 - 5 * z₂ ^ 2 + 10 * z₂ - 7 - (z₁ ^ 3 - 5 * z₁ ^ 2 + 10 * z₁ - 7) =
      (z₂ - z₁) * ((z₂ - 5 / 3 + (z₁ - 5 / 3) / 2) ^ 2 +
        3 * (z₁ - 5 / 3) ^ 2 / 4 + 5 / 3) := by
    ring
  have hpos :
      0 < (z₂ - 5 / 3 + (z₁ - 5 / 3) / 2) ^ 2 + 3 * (z₁ - 5 / 3) ^ 2 / 4 + 5 / 3 := by
    positivity
  have hmul : 0 < (z₂ - z₁) *
      ((z₂ - 5 / 3 + (z₁ - 5 / 3) / 2) ^ 2 + 3 * (z₁ - 5 / 3) ^ 2 / 4 + 5 / 3) :=
    mul_pos (sub_pos.mpr hz) hpos
  linarith

/-- The cubic polynomial $P(z) = z^3 - 5z^2 + 10z - 7$ admits a unique real root. -/
theorem existsUnique_root_charPolyThree : ∃! z : ℝ, charPolyThree.eval z = 0 := by
  have hcont : ContinuousOn (fun z : ℝ ↦ charPolyThree.eval z) (Set.Icc 1 2) := by
    simp only [eval_charPolyThree]
    fun_prop
  have heval1 : charPolyThree.eval 1 ≤ 0 := by
    rw [eval_charPolyThree]
    norm_num
  have heval2 : 0 ≤ charPolyThree.eval 2 := by
    rw [eval_charPolyThree]
    norm_num
  have hzero : (0 : ℝ) ∈ Set.Icc (charPolyThree.eval 1) (charPolyThree.eval 2) :=
    ⟨heval1, heval2⟩
  obtain ⟨z, _, hz⟩ := intermediate_value_Icc (by norm_num : (1 : ℝ) ≤ 2) hcont hzero
  refine ⟨z, hz, ?_⟩
  intro y hy
  exact strictMono_eval_charPolyThree.injective (hy.trans hz.symm)

/-- Any real root $v$ of $z^3 - 5z^2 + 10z - 7 = 0$ is irrational, has minimal polynomial
$z^3 - 5z^2 + 10z - 7$ over $\mathbb{Q}$, and is algebraic of degree $3$. -/
theorem irrational_and_minpoly_of_isRoot_charPolyThree {v : ℝ} (hv : charPolyThree.eval v = 0) :
    Irrational v ∧ minpoly ℚ v = charPolyThreeRat ∧ (minpoly ℚ v).natDegree = 3 := by
  have haeval : Polynomial.aeval v charPolyThreeRat = 0 := by
    simp only [charPolyThreeRat_def, map_sub, map_add, map_mul, map_pow, map_ofNat,
      Polynomial.aeval_X]
    rw [eval_charPolyThree] at hv
    exact hv
  have hint : IsIntegral ℚ v := ⟨charPolyThreeRat, charPolyThreeRat_monic, haeval⟩
  have hmin : minpoly ℚ v = charPolyThreeRat := by
    refine (minpoly.unique (A := ℚ) (B := ℝ) (x := v) charPolyThreeRat_monic haeval ?_).symm
    intro q hq_monic hq_aeval
    have hdvd_char : minpoly ℚ v ∣ charPolyThreeRat := minpoly.dvd ℚ v haeval
    have hdvd_q : minpoly ℚ v ∣ q := minpoly.dvd ℚ v hq_aeval
    have hnot_unit : ¬ IsUnit (minpoly ℚ v) := by
      intro hunit
      have hdeg0 : (minpoly ℚ v).natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hunit
      exact (minpoly.natDegree_pos hint).ne' hdeg0
    have hassoc : Associated (minpoly ℚ v) charPolyThreeRat :=
      ((irreducible_charPolyThreeRat.dvd_iff.mp hdvd_char).resolve_left hnot_unit).symm
    have heq : minpoly ℚ v = charPolyThreeRat :=
      Polynomial.eq_of_monic_of_associated (minpoly.monic hint) charPolyThreeRat_monic hassoc
    rw [← heq]
    exact Polynomial.degree_le_of_dvd hdvd_q hq_monic.ne_zero
  have hdeg : (minpoly ℚ v).natDegree = 3 := by
    rw [hmin, natDegree_charPolyThreeRat]
  have hirr : Irrational v := by
    rintro ⟨q, rfl⟩
    have hq_min : minpoly ℚ (q : ℝ) = Polynomial.X - Polynomial.C q :=
      minpoly.eq_X_sub_C ℝ q
    rw [hq_min, Polynomial.natDegree_X_sub_C] at hdeg
    omega
  exact ⟨hirr, hmin, hdeg⟩

/-! ### Equalizer Algebraic Root $\alpha$ of $\alpha^3 + 3\alpha^2 + 2\alpha - 1 = 0$ -/

/-- The cubic polynomial $Q(\alpha) = \alpha^3 + 3\alpha^2 + 2\alpha - 1$ governing the equalizer
stationary strategy of the $3 \times 3$ starred absorbing game. -/
@[expose] noncomputable def alphaPoly : Polynomial ℝ :=
  Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1

/-- Definitional unfolding of `alphaPoly`. -/
theorem alphaPoly_def :
    alphaPoly = Polynomial.X ^ 3 + 3 * Polynomial.X ^ 2 + 2 * Polynomial.X - 1 :=
  rfl

/-- Evaluation formula for `alphaPoly`. -/
@[simp]
theorem eval_alphaPoly (z : ℝ) :
    alphaPoly.eval z = z ^ 3 + 3 * z ^ 2 + 2 * z - 1 := by
  simp [alphaPoly_def]

/-- There exists a real root $\alpha \in (0, 1/2)$ of $\alpha^3 + 3\alpha^2 + 2\alpha - 1 = 0$. -/
theorem exists_alpha_root : ∃ α : ℝ, 0 < α ∧ α < 1 / 2 ∧ alphaPoly.eval α = 0 := by
  have hcont : ContinuousOn (fun z : ℝ ↦ alphaPoly.eval z) (Set.Icc 0 (1 / 2)) := by
    simp only [eval_alphaPoly]
    fun_prop
  have heval0 : alphaPoly.eval 0 ≤ 0 := by
    rw [eval_alphaPoly]
    norm_num
  have hevalHalf : 0 ≤ alphaPoly.eval (1 / 2) := by
    rw [eval_alphaPoly]
    norm_num
  obtain ⟨α, hmem, hα⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1 / 2) hcont
    ⟨heval0, hevalHalf⟩
  have hne0 : α ≠ 0 := by
    intro h0
    dsimp only at hα
    rw [h0, eval_alphaPoly] at hα
    norm_num at hα
  have hneHalf : α ≠ 1 / 2 := by
    intro hHalf
    dsimp only at hα
    rw [hHalf, eval_alphaPoly] at hα
    norm_num at hα
  exact ⟨α, lt_of_le_of_ne hmem.1 (Ne.symm hne0), lt_of_le_of_ne hmem.2 hneHalf, hα⟩

/-- Algebraic identities satisfied by the equalizer coordinates
$x = (\alpha, 1 - 2\alpha - \alpha^2, \alpha + \alpha^2)$ and payoff $v = 1 + \alpha + \alpha^2$
whenever $\alpha \in (0, 1/2)$ satisfies $\alpha^3 + 3\alpha^2 + 2\alpha - 1 = 0$. -/
theorem equalizer_identities_of_alpha {α : ℝ} (hα₀ : 0 < α) (_hα₁ : α < 1 / 2)
    (hα : alphaPoly.eval α = 0) :
    0 < 1 - 2 * α - α ^ 2 ∧
    0 < α + α ^ 2 ∧
    α + (1 - 2 * α - α ^ 2) + (α + α ^ 2) = 1 ∧
    α + (1 - 2 * α - α ^ 2) + 2 * (α + α ^ 2) = 1 + α + α ^ 2 ∧
    (α + 2 * (1 - 2 * α - α ^ 2)) / (α + (1 - 2 * α - α ^ 2)) = 1 + α + α ^ 2 ∧
    (2 * α + (α + α ^ 2)) / (α + (α + α ^ 2)) = 1 + α + α ^ 2 ∧
    charPolyThree.eval (1 + α + α ^ 2) = 0 := by
  rw [eval_alphaPoly] at hα
  have hx2_pos : 0 < 1 - 2 * α - α ^ 2 := by
    have hpos : 0 < α ^ 3 + 2 * α ^ 2 := by positivity
    linarith
  have hx3_pos : 0 < α + α ^ 2 := by positivity
  have hsum1 : α + (1 - 2 * α - α ^ 2) + (α + α ^ 2) = 1 := by ring
  have hcol1 : α + (1 - 2 * α - α ^ 2) + 2 * (α + α ^ 2) = 1 + α + α ^ 2 := by ring
  have hcol2 :
      (α + 2 * (1 - 2 * α - α ^ 2)) / (α + (1 - 2 * α - α ^ 2)) = 1 + α + α ^ 2 := by
    have hden_ne : α + (1 - 2 * α - α ^ 2) ≠ 0 := by linarith
    rw [div_eq_iff hden_ne]
    linear_combination (α - 1) * hα
  have hcol3 :
      (2 * α + (α + α ^ 2)) / (α + (α + α ^ 2)) = 1 + α + α ^ 2 := by
    have hden_ne : α + (α + α ^ 2) ≠ 0 := by linarith
    rw [div_eq_iff hden_ne]
    linear_combination -α * hα
  have hroot : charPolyThree.eval (1 + α + α ^ 2) = 0 := by
    rw [eval_charPolyThree]
    linear_combination (α ^ 3 - α + 1) * hα
  exact ⟨hx2_pos, hx3_pos, hsum1, hcol1, hcol2, hcol3, hroot⟩

/-! ### Quadratic Algebraic Number Parametrization -/

/-- Any real algebraic number $\beta$ of degree $2$ over $\mathbb{Q}$ can be written as
$\beta = a \sqrt{k} + b$ for some integer $k \ge 2$ and rationals $a, b \in \mathbb{Q}$ with
$a \ne 0$. -/
theorem exists_rat_affine_sqrt_of_minpoly_natDegree_two {β : ℝ} (hβ : IsAlgebraic ℚ β)
    (hdeg : (minpoly ℚ β).natDegree = 2) :
    ∃ (k : ℕ) (a b : ℚ), 2 ≤ k ∧ a ≠ 0 ∧ β = (a : ℝ) * Real.sqrt k + (b : ℝ) := by
  have hint : IsIntegral ℚ β := hβ.isIntegral
  set P := minpoly ℚ β
  have hmonic : P.Monic := minpoly.monic hint
  have haeval : Polynomial.aeval β P = 0 := minpoly.aeval ℚ β
  have hP_eq : P = Polynomial.X ^ 2 + Polynomial.C (P.coeff 1) * Polynomial.X +
      Polynomial.C (P.coeff 0) := by
    ext n
    rcases n with _ | _ | _ | n
    · simp
    · simp
    · have hlc : P.coeff 2 = 1 := by
        rw [← hdeg, Polynomial.coeff_natDegree, hmonic.leadingCoeff]
      simp [hlc]
    · have hzero : P.coeff (n + 3) = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [hzero, Polynomial.coeff_X_pow]
  set p : ℚ := P.coeff 1
  set q : ℚ := P.coeff 0
  have hquad : β ^ 2 + (p : ℝ) * β + (q : ℝ) = 0 := by
    have h0 := haeval
    rw [hP_eq] at h0
    simpa [p, q, add_assoc] using h0
  set d : ℚ := p ^ 2 - 4 * q
  have hsq : (β + (p : ℝ) / 2) ^ 2 = (d : ℝ) / 4 := by
    have hd_cast : (d : ℝ) = (p : ℝ) ^ 2 - 4 * (q : ℝ) := by
      simp [d]
    rw [hd_cast]
    linear_combination hquad
  have hd_nonneg_real : 0 ≤ (d : ℝ) := by
    have h0 : 0 ≤ (β + (p : ℝ) / 2) ^ 2 := sq_nonneg _
    linarith
  have hd_nonneg : 0 ≤ d := Rat.cast_nonneg.mp hd_nonneg_real
  have hnum_nonneg : 0 ≤ d.num := Rat.num_nonneg.mpr hd_nonneg
  obtain ⟨k, hk_def⟩ : ∃ k : ℕ, k = d.num.natAbs * d.den := ⟨_, rfl⟩
  have hden_ne : (d.den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr d.den_nz
  have hd_expr : (d : ℝ) = ((k : ℕ) : ℝ) / (d.den : ℝ) ^ 2 := by
    have hd_real : (d : ℝ) = (d.num.natAbs : ℝ) / (d.den : ℝ) := by
      rw [← Int.cast_natCast, Int.natAbs_of_nonneg hnum_nonneg, ← Rat.cast_intCast,
        ← Rat.cast_natCast, ← Rat.cast_div, Rat.num_div_den]
    rw [hd_real]
    have hk_real : ((k : ℕ) : ℝ) = (d.num.natAbs : ℝ) * (d.den : ℝ) := by
      rw [hk_def, Nat.cast_mul]
    rw [hk_real]
    field_simp [hden_ne]
  have hsq_sqrt : (β + (p : ℝ) / 2) ^ 2 = (Real.sqrt k / (2 * (d.den : ℝ))) ^ 2 := by
    rw [hsq, hd_expr, div_pow, Real.sq_sqrt (Nat.cast_nonneg k)]
    ring
  have hsign :
      β + (p : ℝ) / 2 = Real.sqrt k / (2 * (d.den : ℝ)) ∨
      β + (p : ℝ) / 2 = -(Real.sqrt k / (2 * (d.den : ℝ))) :=
    sq_eq_sq_iff_eq_or_eq_neg.mp hsq_sqrt
  have hnot_rat : ∀ r : ℚ, β ≠ (r : ℝ) := by
    intro r hr
    have hmin_r : minpoly ℚ (r : ℝ) = Polynomial.X - Polynomial.C r :=
      minpoly.eq_X_sub_C ℝ r
    have hdeg1 : (minpoly ℚ β).natDegree = 1 := by
      rw [hr, hmin_r, Polynomial.natDegree_X_sub_C]
    change P.natDegree = 1 at hdeg1
    rw [hdeg1] at hdeg
    norm_num at hdeg
  have hk_ge_two : 2 ≤ k := by
    by_contra hk_lt
    have hk_cases : k = 0 ∨ k = 1 := by
      rcases k with _ | _ | k
      · exact Or.inl rfl
      · exact Or.inr rfl
      · omega
    rcases hsign with hplus | hminus
    · rcases hk_cases with hk0 | hk1
      · refine hnot_rat (-p / 2) ?_
        rw [hk0, Nat.cast_zero, Real.sqrt_zero, zero_div] at hplus
        push_cast
        linarith
      · refine hnot_rat (1 / (2 * (d.den : ℚ)) + (-p / 2)) ?_
        rw [hk1, Nat.cast_one, Real.sqrt_one] at hplus
        push_cast
        linear_combination hplus
    · rcases hk_cases with hk0 | hk1
      · refine hnot_rat (-p / 2) ?_
        rw [hk0, Nat.cast_zero, Real.sqrt_zero, zero_div, neg_zero] at hminus
        push_cast
        linarith
      · refine hnot_rat (-(1 / (2 * (d.den : ℚ))) + (-p / 2)) ?_
        rw [hk1, Nat.cast_one, Real.sqrt_one] at hminus
        push_cast
        linear_combination hminus
  rcases hsign with hplus | hminus
  · refine ⟨k, 1 / (2 * (d.den : ℚ)), -p / 2, hk_ge_two, ?_, ?_⟩
    · positivity
    · push_cast
      linear_combination hplus
  · refine ⟨k, -(1 / (2 * (d.den : ℚ))), -p / 2, hk_ge_two, ?_, ?_⟩
    · have hpos : (0 : ℚ) < 1 / (2 * (d.den : ℚ)) := by positivity
      linarith
    · push_cast
      linear_combination hminus

end Papers.arxiv_2307_03570
