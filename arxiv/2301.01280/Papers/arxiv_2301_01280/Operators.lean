module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ana-Maria Acu, Ioan Rasa, "An asymptotic
   formula for Aldaz-Kounchev-Render operators on the hypercube", arXiv:2301.01280 (v1),
   https://arxiv.org/abs/2301.01280v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.Korovkin
public import Mathlib.Order.Interval.Finset.Nat

import Mathlib.Data.Nat.Factorial.BigOperators

/-!
# Aldaz–Kounchev–Render Operators and Node-Discrepancy Asymptotics

Formalization of the univariate and bivariate Aldaz–Kounchev–Render (AKR) positive linear
operators on the unit interval and unit square, together with the bivariate classical Bernstein
operator, pure-tensor and iterated-slice factorizations, monomial reproduction, uniform
convergence, and the node-discrepancy remainder estimates and asymptotic identities for `j = 2`.

## Main declarations
- `Papers.arxiv_2301_01280.restrictUnitInterval`,
  `Papers.arxiv_2301_01280.restrictUnitSquare`,
  `Papers.arxiv_2301_01280.tensorPure`: continuous restriction and pure-tensor constructors on
  `unitInterval` and `unitInterval × unitInterval`.
- `Papers.arxiv_2301_01280.akrNode`, `Papers.arxiv_2301_01280.coe_akrNode_eq_prod_range`,
  `Papers.arxiv_2301_01280.coe_akrNode_two`: AKR nodes `t_{n, k}^j ∈ [0, 1]` and their falling
  factorial, product, power, and `j = 2` square-root representations.
- `Papers.arxiv_2301_01280.akrUnivariate`,
  `Papers.arxiv_2301_01280.akrUnivariate_monomial`,
  `Papers.arxiv_2301_01280.exists_polynomial_natDegree_le_akrUnivariate`: univariate AKR
  operator `B_{n, j}^{[1]}`, reproduction of `1` and `x^j`, endpoint interpolation, and
  polynomial degree bound.
- `Papers.arxiv_2301_01280.bernsteinBivariate`,
  `Papers.arxiv_2301_01280.tendsto_bernsteinBivariate`,
  `Papers.arxiv_2301_01280.akrBivariate`,
  `Papers.arxiv_2301_01280.akrBivariate_tensorPure`: bivariate Bernstein and AKR tensor-product
  positive linear operators `B_n^{[2]}` and `B_{n, j}^{[2]}` on `C([0, 1]^2, ℝ)`.
- `Papers.arxiv_2301_01280.akrRemainder`, `Papers.arxiv_2301_01280.akrRemainder_nonneg`,
  `Papers.arxiv_2301_01280.akrNodeTwo_sub_mem_Icc`, `Papers.arxiv_2301_01280.akrRemainder_le`,
  `Papers.arxiv_2301_01280.sum_bernstein_div_add_one`,
  `Papers.arxiv_2301_01280.tendsto_mul_sum_bernstein_akrRemainder`,
  `Papers.arxiv_2301_01280.tendsto_half_sum_one_sub_div_add_akrRemainder`: node-discrepancy
  remainder `R(n, k)` bounds and asymptotic limits for `0 < x ≤ 1`.

## Source correspondence
- `main.tex`, Section 1: univariate AKR nodes `t_{n, k}^j` and
  operator `B_{n, j}^{[1]}`, bivariate classical Bernstein operator , and
  bivariate AKR operator .
- `main.tex`, Section 2: remainder `R(n, k)`, elementary bounds
  , , , Lemma 2.1, and
  first-order shift relation .

## Formalization Notes
None.
-/

@[expose] public section

open Filter Set
open scoped Topology unitInterval Polynomial

namespace Papers.arxiv_2301_01280

/-! ### Continuous restriction and pure-tensor helpers -/

/-- Restriction of a function `f : ℝ → ℝ` continuous on `unitInterval` to `C(unitInterval, ℝ)`. -/
def restrictUnitInterval (f : ℝ → ℝ) (hf : ContinuousOn f unitInterval) : C(unitInterval, ℝ) :=
  ⟨fun x ↦ f x, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩
/-- Definitional equation for `restrictUnitInterval`. -/
lemma restrictUnitInterval_def (f : ℝ → ℝ) (hf : ContinuousOn f unitInterval) :
    restrictUnitInterval f hf =
      ⟨fun x ↦ f x, hf.comp_continuous continuous_subtype_val fun x ↦ x.2⟩ := rfl
/-- Pointwise evaluation of `restrictUnitInterval`. -/
@[simp, grind =] theorem restrictUnitInterval_apply (f : ℝ → ℝ) (hf : ContinuousOn f unitInterval)
    (x : unitInterval) : restrictUnitInterval f hf x = f x := rfl
/-- Supremum-norm bound for `restrictUnitInterval` from a uniform pointwise bound on `[0, 1]`. -/
theorem norm_restrictUnitInterval_le {f : ℝ → ℝ} (hf : ContinuousOn f unitInterval) {M : ℝ}
    (hM : 0 ≤ M) (hb : ∀ x ∈ unitInterval, |f x| ≤ M) :
    ‖restrictUnitInterval f hf‖ ≤ M :=
  (ContinuousMap.norm_le _ hM).mpr fun x ↦ by simpa [Real.norm_eq_abs] using hb x x.2

/-- Restriction of a function `f : ℝ × ℝ → ℝ` continuous on `unitInterval ×ˢ unitInterval` to
`C(unitInterval × unitInterval, ℝ)`. -/
def restrictUnitSquare (f : ℝ × ℝ → ℝ) (hf : ContinuousOn f (unitInterval ×ˢ unitInterval)) :
    C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ f (p.1, p.2),
    hf.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦
      ⟨p.1.2, p.2.2⟩⟩
/-- Definitional equation for `restrictUnitSquare`. -/
lemma restrictUnitSquare_def (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (unitInterval ×ˢ unitInterval)) :
    restrictUnitSquare f hf =
      ⟨fun p ↦ f (p.1, p.2),
        hf.comp_continuous (continuous_subtype_val.prodMap continuous_subtype_val) fun p ↦
          ⟨p.1.2, p.2.2⟩⟩ := rfl
/-- Pointwise evaluation of `restrictUnitSquare`. -/
@[simp, grind =] theorem restrictUnitSquare_apply (f : ℝ × ℝ → ℝ)
    (hf : ContinuousOn f (unitInterval ×ˢ unitInterval)) (p : unitInterval × unitInterval) :
    restrictUnitSquare f hf p = f (p.1, p.2) := rfl
/-- Supremum-norm bound for `restrictUnitSquare` from a uniform bound on `[0, 1] × [0, 1]`. -/
theorem norm_restrictUnitSquare_le {f : ℝ × ℝ → ℝ}
    (hf : ContinuousOn f (unitInterval ×ˢ unitInterval)) {M : ℝ} (hM : 0 ≤ M)
    (hb : ∀ p ∈ unitInterval ×ˢ unitInterval, |f p| ≤ M) :
    ‖restrictUnitSquare f hf‖ ≤ M :=
  (ContinuousMap.norm_le _ hM).mpr fun p ↦ by
    simpa [Real.norm_eq_abs] using hb (p.1, p.2) ⟨p.1.2, p.2.2⟩

/-- Pure tensor product `(x, y) ↦ f x * g y` in `C(unitInterval × unitInterval, ℝ)`. -/
def tensorPure (f g : C(unitInterval, ℝ)) : C(unitInterval × unitInterval, ℝ) :=
  ⟨fun p ↦ f p.1 * g p.2, (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩
/-- Definitional equation for `tensorPure`. -/
lemma tensorPure_def (f g : C(unitInterval, ℝ)) :
    tensorPure f g =
      ⟨fun p ↦ f p.1 * g p.2,
        (f.continuous.comp continuous_fst).mul (g.continuous.comp continuous_snd)⟩ := rfl
/-- Pointwise evaluation of `tensorPure`. -/
@[simp, grind =] theorem tensorPure_apply (f g : C(unitInterval, ℝ))
    (p : unitInterval × unitInterval) : tensorPure f g p = f p.1 * g p.2 := rfl
/-- The pure tensor of constant-one functions is `1`. -/
@[simp, grind =] theorem tensorPure_one_one : tensorPure 1 1 = 1 := by ext p; simp
/-- Left additivity of `tensorPure`. -/
theorem tensorPure_add_left (f₁ f₂ g : C(unitInterval, ℝ)) :
    tensorPure (f₁ + f₂) g = tensorPure f₁ g + tensorPure f₂ g := by ext p; simp [add_mul]
/-- Right additivity of `tensorPure`. -/
theorem tensorPure_add_right (f g₁ g₂ : C(unitInterval, ℝ)) :
    tensorPure f (g₁ + g₂) = tensorPure f g₁ + tensorPure f g₂ := by ext p; simp [mul_add]
/-- Left scalar-multiplication compatibility of `tensorPure`. -/
theorem tensorPure_smul_left (c : ℝ) (f g : C(unitInterval, ℝ)) :
    tensorPure (c • f) g = c • tensorPure f g := by ext p; simp [mul_assoc]
/-- Right scalar-multiplication compatibility of `tensorPure`. -/
theorem tensorPure_smul_right (c : ℝ) (f g : C(unitInterval, ℝ)) :
    tensorPure f (c • g) = c • tensorPure f g := by ext p; simp [mul_left_comm]
/-- Coordinate swap interchanges the two factors of `tensorPure`. -/
theorem tensorPure_comp_prodComm (f g : C(unitInterval, ℝ)) :
    (tensorPure f g).comp
      (Homeomorph.prodComm unitInterval unitInterval :
        C(unitInterval × unitInterval, unitInterval × unitInterval)) = tensorPure g f := by
  ext ⟨x, y⟩; dsimp [Homeomorph.prodComm]; exact mul_comm _ _

/-! ### Aldaz–Kounchev–Render nodes `t_{n, k}^j` -/

private lemma akrNode_val_mem {j n : ℕ} (k : Fin (n + 1)) :
    ((k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) ^ (1 / (j : ℝ)) ∈ unitInterval := by
  have hdiv_nonneg : 0 ≤ (k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ) := by positivity
  have hdiv_le_one : (k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ) ≤ 1 :=
    div_le_one_of_le₀
      (by exact_mod_cast Nat.descFactorial_le j (Nat.le_of_lt_succ k.2)) (by positivity)
  exact ⟨Real.rpow_nonneg hdiv_nonneg _, Real.rpow_le_one hdiv_nonneg hdiv_le_one (by positivity)⟩

/-- The Aldaz–Kounchev–Render node `t_{n, k}^j ∈ [0, 1]`, defined for `1 ≤ j ≤ n` and
`k : Fin (n + 1)` by `((k.descFactorial j) / (n.descFactorial j)) ^ (1 / j)`, and `0` outside
the range `1 ≤ j ≤ n`. -/
noncomputable def akrNode (j n : ℕ) (k : Fin (n + 1)) : unitInterval :=
  if _ : 1 ≤ j ∧ j ≤ n then
    ⟨((k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) ^ (1 / (j : ℝ)),
      by exact akrNode_val_mem k⟩
  else 0
/-- Definitional equation for `akrNode`. -/
lemma akrNode_def (j n : ℕ) (k : Fin (n + 1)) :
    akrNode j n k = if _ : 1 ≤ j ∧ j ≤ n then
      ⟨((k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) ^ (1 / (j : ℝ)),
        by exact akrNode_val_mem k⟩ else 0 := rfl
/-- Real coercion of `akrNode j n k` in the active regime `1 ≤ j ≤ n`. -/
theorem coe_akrNode {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) (k : Fin (n + 1)) :
    (akrNode j n k : ℝ) =
      ((k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) ^ (1 / (j : ℝ)) := by
  have hcond : 1 ≤ j ∧ j ≤ n := ⟨hj, hn⟩; simp [akrNode_def, hcond]

private lemma cast_descFactorial_eq_prod_range (m j : ℕ) :
    (m.descFactorial j : ℝ) = ∏ i ∈ Finset.range j, ((m : ℝ) - i) := by
  rcases lt_or_ge m j with hlt | hge
  · rw [Nat.descFactorial_of_lt hlt, Nat.cast_zero]
    exact (Finset.prod_eq_zero (Finset.mem_range.mpr hlt) (sub_self (m : ℝ))).symm
  · rw [Nat.descFactorial_eq_prod_range, Nat.cast_prod]
    exact Finset.prod_congr rfl fun i hi ↦ Nat.cast_sub ((Finset.mem_range.mp hi).le.trans hge)

/-- Falling-product representation of `akrNode j n k` for `1 ≤ j ≤ n`. -/
theorem coe_akrNode_eq_prod_range {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) (k : Fin (n + 1)) :
    (akrNode j n k : ℝ) =
      ((∏ i ∈ Finset.range j, ((k : ℝ) - i)) /
        (∏ i ∈ Finset.range j, ((n : ℝ) - i))) ^ (1 / (j : ℝ)) := by
  rw [coe_akrNode hj hn k, cast_descFactorial_eq_prod_range, cast_descFactorial_eq_prod_range]
/-- Every AKR node with index `k < j` vanishes. -/
theorem akrNode_eq_zero_of_lt {j n : ℕ} {k : Fin (n + 1)} (hk : (k : ℕ) < j) :
    akrNode j n k = 0 := by
  ext; rw [akrNode_def]; split_ifs with h
  · have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp [Nat.descFactorial_of_lt hk, Real.zero_rpow (inv_ne_zero hj0)]
  · rfl
/-- The initial AKR node `k = 0` vanishes whenever `1 ≤ j`. -/
@[simp, grind =] theorem akrNode_zero {j n : ℕ} (hj : 1 ≤ j) : akrNode j n 0 = 0 :=
  akrNode_eq_zero_of_lt (by simp; omega)
/-- The terminal AKR node `k = n` equals `1` whenever `1 ≤ j ≤ n`. -/
@[simp, grind =] theorem akrNode_last {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    akrNode j n (Fin.last n) = 1 := by
  ext; rw [coe_akrNode hj hn (Fin.last n)]
  have hpos : (n.descFactorial j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  simp [div_self hpos]
/-- For `j = 1` and `1 ≤ n`, the AKR nodes coincide with the classical Bernstein nodes `k / n`. -/
theorem akrNode_one {n : ℕ} (hn : 1 ≤ n) (k : Fin (n + 1)) : akrNode 1 n k = bernstein.z k := by
  ext; rw [coe_akrNode le_rfl hn k]; simp [bernstein.z]
/-- Monotonicity of `k ↦ akrNode j n k` with respect to the node index `k`. -/
theorem akrNode_mono (j n : ℕ) : Monotone (akrNode j n) := by
  intro k₁ k₂ hk
  change (akrNode j n k₁ : ℝ) ≤ (akrNode j n k₂ : ℝ)
  by_cases h : 1 ≤ j ∧ j ≤ n
  · rw [coe_akrNode h.1 h.2 k₁, coe_akrNode h.1 h.2 k₂]
    refine Real.rpow_le_rpow (by positivity) ?_ (by positivity)
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.descFactorial_le j hk) (by positivity)
  · simp [akrNode_def, h]
/-- Exact `j`-th power of `akrNode j n k` for `1 ≤ j ≤ n`. -/
theorem coe_akrNode_pow {j n : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) (k : Fin (n + 1)) :
    (akrNode j n k : ℝ) ^ j = (k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ) := by
  have hj0 : (j : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hnn : 0 ≤ (k.1.descFactorial j : ℝ) / (n.descFactorial j : ℝ) := by positivity
  rw [coe_akrNode hj hn k, ← Real.rpow_natCast, ← Real.rpow_mul hnn, one_div_mul_cancel hj0,
    Real.rpow_one]
/-- Square-root formula for the `j = 2` AKR nodes when `2 ≤ n`. -/
theorem coe_akrNode_two {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1)) :
    (akrNode 2 n k : ℝ) =
      Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  rw [coe_akrNode_eq_prod_range (by decide) hn k, Real.sqrt_eq_rpow]
  simp [Finset.prod_range_succ]

/-! ### Univariate Aldaz–Kounchev–Render operator `B_{n, j}^{[1]}` -/

/-- The classical Bernstein operator fixes `t ↦ t` on `unitInterval` for `n ≠ 0`. -/
theorem bernsteinPosLinearMap_restrict_id {n : ℕ} (hn : n ≠ 0) :
    bernsteinPosLinearMap n (ContinuousMap.restrict unitInterval (.id ℝ)) =
      ContinuousMap.restrict unitInterval (.id ℝ) := by
  ext x
  have hm := bernsteinPosLinearMap_centralMoment_one hn x
  rw [PositiveLinearMap.centralMoment_one, bernsteinPosLinearMap_one] at hm
  simp only [ContinuousMap.one_apply, mul_one, sub_eq_zero] at hm
  simpa using hm

/-- The univariate Aldaz–Kounchev–Render positive linear operator `B_{n, j}^{[1]}` on
`C(unitInterval, ℝ)`. -/
noncomputable def akrUnivariate (n j : ℕ) : C(unitInterval, ℝ) →ₚ[ℝ] C(unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun f ↦ ∑ k : Fin (n + 1), f (akrNode j n k) • bernstein n k
      map_add' := fun f g ↦ by ext x; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c f ↦ by ext x; simp [Finset.mul_sum, mul_assoc] }
    fun f hf ↦ ContinuousMap.le_def.mpr fun x ↦ by
      change 0 ≤ (∑ k : Fin (n + 1), f (akrNode j n k) • bernstein n k) x
      rw [ContinuousMap.sum_apply]
      exact Finset.sum_nonneg fun k _ ↦ mul_nonneg (hf (akrNode j n k)) bernstein_nonneg
/-- Definitional equation for `akrUnivariate` on `f : C(unitInterval, ℝ)`. -/
lemma akrUnivariate_def (n j : ℕ) (f : C(unitInterval, ℝ)) :
    akrUnivariate n j f = ∑ k : Fin (n + 1), f (akrNode j n k) • bernstein n k := rfl
/-- Pointwise evaluation of `akrUnivariate n j f` at `x : unitInterval`. -/
@[simp, grind =] theorem akrUnivariate_apply (n j : ℕ) (f : C(unitInterval, ℝ)) (x : unitInterval) :
    akrUnivariate n j f x = ∑ k : Fin (n + 1), f (akrNode j n k) * bernstein n k x := by
  simp [akrUnivariate_def]
/-- The univariate AKR operator fixes the constant function `1`. -/
@[simp, grind =] theorem akrUnivariate_one (n j : ℕ) : akrUnivariate n j 1 = 1 := by
  ext x; simp [bernstein.probability]
/-- Supremum-norm contractivity of `akrUnivariate n j`. -/
theorem norm_akrUnivariate_le (n j : ℕ) (f : C(unitInterval, ℝ)) :
    ‖akrUnivariate n j f‖ ≤ ‖f‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg f)).mpr fun x ↦ ?_
  rw [Real.norm_eq_abs, akrUnivariate_apply]
  calc
    |∑ k : Fin (n + 1), f (akrNode j n k) * bernstein n k x| ≤
        ∑ k : Fin (n + 1), |f (akrNode j n k)| * bernstein n k x :=
      (Finset.abs_sum_le_sum_abs _ _).trans_eq <|
        Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg bernstein_nonneg]
    _ ≤ ∑ k : Fin (n + 1), ‖f‖ * bernstein n k x := by
      gcongr with k; exact f.norm_coe_le_norm (akrNode j n k)
    _ = ‖f‖ := by rw [← Finset.mul_sum, bernstein.probability, mul_one]
/-- For `j = 1` and `1 ≤ n`, `akrUnivariate n 1` coincides with `bernsteinPosLinearMap n`. -/
theorem akrUnivariate_one_right {n : ℕ} (hn : 1 ≤ n) :
    akrUnivariate n 1 = bernsteinPosLinearMap n := by
  ext f x; simp [akrNode_one hn, mul_comm]

/-- The univariate AKR operator `B_{n, j}^{[1]}` fixes the `j`-th monomial `x ↦ x ^ j` whenever
`1 ≤ j ≤ n`. -/
theorem akrUnivariate_monomial {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    akrUnivariate n j (ContinuousMap.restrict unitInterval (.id ℝ) ^ j) =
      ContinuousMap.restrict unitInterval (.id ℝ) ^ j := by
  ext x; rw [akrUnivariate_apply]
  simp only [ContinuousMap.pow_apply, ContinuousMap.restrict_apply, ContinuousMap.id_apply]
  have hpow : (∑ k : Fin (n + 1), (akrNode j n k : ℝ) ^ j * bernstein n k x) =
      ∑ k ∈ Finset.range (n + 1),
        ((k.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) * bernstein n k x := by
    rw [← Fin.sum_univ_eq_sum_range
      (fun k ↦ ((k.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) * bernstein n k x)]
    exact Finset.sum_congr rfl fun k _ ↦ by rw [coe_akrNode_pow hj hn k]
  rw [hpow, show n + 1 = j + (n - j + 1) by omega, Finset.sum_range_add]
  have hlow : (∑ k ∈ Finset.range j,
      ((k.descFactorial j : ℝ) / (n.descFactorial j : ℝ)) * bernstein n k x) = 0 :=
    Finset.sum_eq_zero fun k hk ↦ by simp [Nat.descFactorial_of_lt (Finset.mem_range.mp hk)]
  rw [hlow, zero_add]
  have hndesc_ne : (n.descFactorial j : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hn).ne'
  have hshift : ∀ m ∈ Finset.range (n - j + 1),
      (((j + m).descFactorial j : ℝ) / (n.descFactorial j : ℝ)) *
          bernstein (j + (n - j)) (j + m) x =
        (x : ℝ) ^ j * bernstein (n - j) m x := by
    intro m _
    have hchoose_nat : (j + m).descFactorial j * (j + (n - j)).choose (j + m) =
        (n - j).choose m * n.descFactorial j := by
      have h1 := Nat.choose_mul (n := n) (k := j + m) (s := j) (Nat.le_add_right j m)
      rw [Nat.add_sub_cancel_left] at h1
      calc (j + m).descFactorial j * (j + (n - j)).choose (j + m)
          = j.factorial * (n.choose (j + m) * (j + m).choose j) := by
            rw [Nat.add_sub_of_le hn, Nat.descFactorial_eq_factorial_mul_choose]; ring
        _ = (n - j).choose m * n.descFactorial j := by
            rw [h1, Nat.descFactorial_eq_factorial_mul_choose]; ring
    have hchoose_real : ((j + m).descFactorial j : ℝ) / (n.descFactorial j : ℝ) *
        ((j + (n - j)).choose (j + m) : ℝ) = ((n - j).choose m : ℝ) := by
      rw [div_mul_eq_mul_div, div_eq_iff hndesc_ne]; exact_mod_cast hchoose_nat
    rw [bernstein_apply, bernstein_apply, show j + (n - j) - (j + m) = n - j - m by omega, pow_add]
    calc ((j + m).descFactorial j : ℝ) / (n.descFactorial j : ℝ) *
          (((j + (n - j)).choose (j + m) : ℝ) *
            ((x : ℝ) ^ j * (x : ℝ) ^ m) * (1 - (x : ℝ)) ^ (n - j - m))
        = (((j + m).descFactorial j : ℝ) / (n.descFactorial j : ℝ) *
            ((j + (n - j)).choose (j + m) : ℝ)) *
            ((x : ℝ) ^ j * ((x : ℝ) ^ m * (1 - (x : ℝ)) ^ (n - j - m))) := by ring
      _ = (x : ℝ) ^ j *
          (((n - j).choose m : ℝ) * (x : ℝ) ^ m * (1 - (x : ℝ)) ^ (n - j - m)) := by
        rw [hchoose_real]; ring
  rw [show n = j + (n - j) by omega] at hshift ⊢
  rw [Nat.add_sub_cancel_left] at hshift ⊢
  calc (∑ m ∈ Finset.range (n - j + 1),
        (((j + m).descFactorial j : ℝ) / ((j + (n - j)).descFactorial j : ℝ)) *
          bernstein (j + (n - j)) (j + m) x)
      = ∑ m ∈ Finset.range (n - j + 1), (x : ℝ) ^ j * bernstein (n - j) m x :=
        Finset.sum_congr rfl fun m hm ↦ by simpa [Nat.add_sub_of_le hn] using hshift m hm
    _ = (x : ℝ) ^ j * ∑ m : Fin (n - j + 1), bernstein (n - j) m x := by
        rw [← Finset.mul_sum, ← Fin.sum_univ_eq_sum_range (fun m ↦ bernstein (n - j) m x)]
    _ = (x : ℝ) ^ j := by rw [bernstein.probability, mul_one]
/-- Left-endpoint interpolation of `akrUnivariate n j f` at `0` for `1 ≤ j`. -/
theorem akrUnivariate_apply_zero {n j : ℕ} (hj : 1 ≤ j) (f : C(unitInterval, ℝ)) :
    akrUnivariate n j f 0 = f 0 := by
  rw [akrUnivariate_apply, Fin.sum_univ_succ]; simp [akrNode_zero hj, bernstein_apply]
/-- Right-endpoint interpolation of `akrUnivariate n j f` at `1` for `1 ≤ j ≤ n`. -/
theorem akrUnivariate_apply_one {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n)
    (f : C(unitInterval, ℝ)) : akrUnivariate n j f 1 = f 1 := by
  rw [akrUnivariate_apply, Fin.sum_univ_castSucc]
  have hzero : (∑ i : Fin n, f (akrNode j n i.castSucc) * bernstein n i.castSucc 1) = 0 :=
    Finset.sum_eq_zero fun i _ ↦ by
      simp [bernstein_apply, zero_pow (Nat.sub_ne_zero_of_lt i.2)]
  rw [hzero, zero_add, akrNode_last hj hn]; simp [bernstein_apply]
/-- Every image `akrUnivariate n j f` is the restriction of an algebraic polynomial of degree at
most `n`. -/
theorem exists_polynomial_natDegree_le_akrUnivariate (n j : ℕ) (f : C(unitInterval, ℝ)) :
    ∃ p : ℝ[X], p.natDegree ≤ n ∧ ∀ x : unitInterval, akrUnivariate n j f x = p.eval (x : ℝ) := by
  refine ⟨∑ k : Fin (n + 1), Polynomial.C (f (akrNode j n k)) * bernsteinPolynomial ℝ n k, ?_, ?_⟩
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k _ ↦
      (Polynomial.natDegree_C_mul_le _ _).trans ?_
    rw [bernsteinPolynomial]
    have h1 : (1 - Polynomial.X : ℝ[X]).natDegree ≤ 1 := by
      rw [sub_eq_add_neg]; exact (Polynomial.natDegree_add_le _ _).trans (by simp)
    have h2 : (((n.choose k : ℕ) : ℝ[X]) * Polynomial.X ^ (k : ℕ)).natDegree ≤ (k : ℕ) := by
      rw [← Polynomial.C_eq_natCast]; exact (Polynomial.natDegree_C_mul_le _ _).trans (by simp)
    have h3 : ((1 - Polynomial.X : ℝ[X]) ^ (n - (k : ℕ))).natDegree ≤ n - (k : ℕ) :=
      Polynomial.natDegree_pow_le.trans (by simpa using Nat.mul_le_mul_left (n - k) h1)
    exact Polynomial.natDegree_mul_le.trans ((Nat.add_le_add h2 h3).trans (by omega))
  · intro x; rw [akrUnivariate_apply, Polynomial.eval_finsetSum]
    exact Finset.sum_congr rfl fun k _ ↦ by simp [bernstein_apply, bernsteinPolynomial]

/-! ### Bivariate classical Bernstein `B_n^{[2]}` and AKR `B_{n, j}^{[2]}` operators -/

/-- The bivariate classical Bernstein tensor-product operator `B_n^{[2]} = B_n^{[1]} ⊗ B_n^{[1]}`
on `C(unitInterval × unitInterval, ℝ)`. -/
noncomputable def bernsteinBivariate (n : ℕ) :
    C(unitInterval × unitInterval, ℝ) →ₚ[ℝ] C(unitInterval × unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun F ↦ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        F (bernstein.z k, bernstein.z l) • tensorPure (bernstein n k) (bernstein n l)
      map_add' := fun F G ↦ by ext p; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c F ↦ by ext p; simp [Finset.mul_sum, mul_assoc] }
    fun F hF ↦ ContinuousMap.le_def.mpr fun p ↦ by
      change 0 ≤ (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        F (bernstein.z k, bernstein.z l) • tensorPure (bernstein n k) (bernstein n l)) p
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, tensorPure_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (hF (bernstein.z k, bernstein.z l)) (by positivity)
/-- Definitional equation for `bernsteinBivariate`. -/
lemma bernsteinBivariate_def (n : ℕ) (F : C(unitInterval × unitInterval, ℝ)) :
    bernsteinBivariate n F = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      F (bernstein.z k, bernstein.z l) • tensorPure (bernstein n k) (bernstein n l) := rfl
/-- Pointwise evaluation of `bernsteinBivariate n F` on `unitInterval × unitInterval`. -/
@[simp, grind =] theorem bernsteinBivariate_apply (n : ℕ) (F : C(unitInterval × unitInterval, ℝ))
    (p : unitInterval × unitInterval) : bernsteinBivariate n F p = ∑ k : Fin (n + 1),
      ∑ l : Fin (n + 1), F (bernstein.z k, bernstein.z l) * bernstein n k p.1 * bernstein n l p.2 :=
  by simp [bernsteinBivariate_def, mul_assoc]
/-- The bivariate Bernstein operator fixes the constant function `1`. -/
@[simp, grind =] theorem bernsteinBivariate_one (n : ℕ) : bernsteinBivariate n 1 = 1 := by
  ext p; simp [← Finset.mul_sum, bernstein.probability]
/-- Supremum-norm contractivity of `bernsteinBivariate n`. -/
theorem norm_bernsteinBivariate_le (n : ℕ) (F : C(unitInterval × unitInterval, ℝ)) :
    ‖bernsteinBivariate n F‖ ≤ ‖F‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun p ↦ ?_; rw [Real.norm_eq_abs]
  have hbound : |F| ≤ ‖F‖ • (1 : C(unitInterval × unitInterval, ℝ)) :=
    ContinuousMap.le_def.mpr fun q ↦ by simpa [smul_eq_mul] using F.norm_coe_le_norm q
  have hmono : bernsteinBivariate n |F| p ≤ bernsteinBivariate n (‖F‖ • 1) p :=
    (bernsteinBivariate n).monotone hbound p
  exact ((bernsteinBivariate n).abs_apply_le_apply_abs F p).trans
    (hmono.trans_eq (by rw [map_smul, bernsteinBivariate_one]; simp))
/-- Pure-tensor factorization `(B_n^{[1]} ⊗ B_n^{[1]}) (f ⊗ g) = (B_n^{[1]} f) ⊗ (B_n^{[1]} g)`. -/
theorem bernsteinBivariate_tensorPure (n : ℕ) (f g : C(unitInterval, ℝ)) :
    bernsteinBivariate n (tensorPure f g) =
      tensorPure (bernsteinPosLinearMap n f) (bernsteinPosLinearMap n g) := by
  ext p; simp only [bernsteinBivariate_apply, tensorPure_apply, bernsteinPosLinearMap_apply,
    Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
/-- Iterated univariate slice representation of `bernsteinBivariate n F (x, y)`. -/
theorem bernsteinBivariate_eq_iterated (n : ℕ) (F : C(unitInterval × unitInterval, ℝ))
    (x y : unitInterval) : bernsteinBivariate n F (x, y) = bernsteinPosLinearMap n
      ⟨fun s ↦ bernsteinPosLinearMap n ⟨fun t ↦ F (s, t), by fun_prop⟩ y, by
        have hcont : Continuous fun s : unitInterval ↦
            ∑ l : Fin (n + 1), bernstein n l y * F (s, bernstein.z l) := by fun_prop
        exact hcont.congr fun s ↦
          (bernsteinPosLinearMap_apply n ⟨fun t ↦ F (s, t), by fun_prop⟩ y).symm⟩ x := by
  simp only [bernsteinBivariate_apply, bernsteinPosLinearMap_apply, ContinuousMap.coe_mk,
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
/-- Coordinate-swap equivariance of `bernsteinBivariate n`. -/
theorem bernsteinBivariate_comp_prodComm (n : ℕ) (F : C(unitInterval × unitInterval, ℝ)) :
    bernsteinBivariate n (F.comp (Homeomorph.prodComm unitInterval unitInterval :
      C(unitInterval × unitInterval, unitInterval × unitInterval))) =
      (bernsteinBivariate n F).comp (Homeomorph.prodComm unitInterval unitInterval :
        C(unitInterval × unitInterval, unitInterval × unitInterval)) := by
  ext ⟨x, y⟩; simp only [ContinuousMap.comp_apply, bernsteinBivariate_apply]
  dsimp [Homeomorph.prodComm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
/-- Uniform Weierstrass convergence of `bernsteinBivariate n F` to `F` on
`C(unitInterval × unitInterval, ℝ)`. -/
theorem tendsto_bernsteinBivariate (F : C(unitInterval × unitInterval, ℝ)) :
    Tendsto (fun n : ℕ ↦ bernsteinBivariate n F) atTop (𝓝 F) := by
  refine PositiveLinearMap.tendsto_of_tendsto_one_and_dist_sq bernsteinBivariate ?_ ?_ F
  · simp [bernsteinBivariate_one]
  · let τ : C(unitInterval, ℝ) := ContinuousMap.restrict unitInterval (.id ℝ)
    have hnonneg : ∀ n : ℕ, 0 ≤ sSup (Set.range fun p : unitInterval × unitInterval ↦
        bernsteinBivariate n ⟨fun q ↦ dist q p ^ 2, by fun_prop⟩ p) := fun n ↦
      Real.sSup_nonneg (by
        rintro _ ⟨p, rfl⟩
        exact (bernsteinBivariate n).map_nonneg (ContinuousMap.le_def.mpr fun _ ↦ sq_nonneg _) p)
    have hupper : ∀ᶠ n : ℕ in atTop, sSup (Set.range fun p : unitInterval × unitInterval ↦
        bernsteinBivariate n ⟨fun q ↦ dist q p ^ 2, by fun_prop⟩ p) ≤ 2 / (n : ℝ) := by
      filter_upwards [eventually_ne_atTop 0] with n hn
      refine Real.sSup_le ?_ (by positivity)
      rintro _ ⟨⟨x, y⟩, rfl⟩; dsimp only
      let dx : C(unitInterval, ℝ) := (τ - .const _ (x : ℝ)) ^ 2
      let dy : C(unitInterval, ℝ) := (τ - .const _ (y : ℝ)) ^ 2
      have hdom : (⟨fun q : unitInterval × unitInterval ↦ dist q (x, y) ^ 2, by fun_prop⟩ :
          C(unitInterval × unitInterval, ℝ)) ≤ tensorPure dx 1 + tensorPure 1 dy :=
        ContinuousMap.le_def.mpr fun ⟨s, t⟩ ↦ by
          change max (dist s x) (dist t y) ^ 2 ≤ ((s : ℝ) - x) ^ 2 * 1 + 1 * ((t : ℝ) - y) ^ 2
          rcases le_total (dist s x) (dist t y) with hle | hle
          · rw [max_eq_right hle]
            have hdt : dist t y ^ 2 = ((t : ℝ) - y) ^ 2 := by
              simp [Subtype.dist_eq, Real.dist_eq, sq_abs]
            linarith [sq_nonneg ((s : ℝ) - x)]
          · rw [max_eq_left hle]
            have hds : dist s x ^ 2 = ((s : ℝ) - x) ^ 2 := by
              simp [Subtype.dist_eq, Real.dist_eq, sq_abs]
            linarith [sq_nonneg ((t : ℝ) - y)]
      have hmono : bernsteinBivariate n ⟨fun q ↦ dist q (x, y) ^ 2, by fun_prop⟩ (x, y) ≤
          bernsteinBivariate n (tensorPure dx 1 + tensorPure 1 dy) (x, y) :=
        (bernsteinBivariate n).monotone hdom (x, y)
      rw [map_add, bernsteinBivariate_tensorPure, bernsteinBivariate_tensorPure,
        bernsteinPosLinearMap_one] at hmono
      simp only [ContinuousMap.add_apply, tensorPure_apply, ContinuousMap.one_apply, mul_one,
        one_mul] at hmono
      have hmx := bernsteinPosLinearMap_centralMoment_two hn x
      have hmy := bernsteinPosLinearMap_centralMoment_two hn y
      rw [PositiveLinearMap.centralMoment_def] at hmx hmy
      rw [hmx, hmy] at hmono
      have hx1 : (x : ℝ) * (1 - x) ≤ 1 := by nlinarith [x.2.1, x.2.2]
      have hy1 : (y : ℝ) * (1 - y) ≤ 1 := by nlinarith [y.2.1, y.2.2]
      exact hmono.trans ((add_div _ _ _).symm.trans_le
        (div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)))
    exact squeeze_zero' (Eventually.of_forall hnonneg) hupper
      (tendsto_const_div_atTop_nhds_zero_nat 2)
/-- Pointwise convergence of `bernsteinBivariate n F p` to `F p` on `unitInterval × unitInterval`.
-/
theorem tendsto_bernsteinBivariate_apply (F : C(unitInterval × unitInterval, ℝ))
    (p : unitInterval × unitInterval) :
    Tendsto (fun n : ℕ ↦ bernsteinBivariate n F p) atTop (𝓝 (F p)) :=
  ((ContinuousMap.evalCLM ℝ p).continuous.tendsto F).comp (tendsto_bernsteinBivariate F)
/-- The bivariate Aldaz–Kounchev–Render tensor-product operator
`B_{n, j}^{[2]} = B_{n, j}^{[1]} ⊗ B_{n, j}^{[1]}` on `C(unitInterval × unitInterval, ℝ)`. -/
noncomputable def akrBivariate (n j : ℕ) :
    C(unitInterval × unitInterval, ℝ) →ₚ[ℝ] C(unitInterval × unitInterval, ℝ) :=
  PositiveLinearMap.mk₀
    { toFun := fun F ↦ ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        F (akrNode j n k, akrNode j n l) • tensorPure (bernstein n k) (bernstein n l)
      map_add' := fun F G ↦ by ext p; simp [Finset.sum_add_distrib, add_mul]
      map_smul' := fun c F ↦ by ext p; simp [Finset.mul_sum, mul_assoc] }
    fun F hF ↦ ContinuousMap.le_def.mpr fun p ↦ by
      change 0 ≤ (∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
        F (akrNode j n k, akrNode j n l) • tensorPure (bernstein n k) (bernstein n l)) p
      simp only [ContinuousMap.sum_apply, ContinuousMap.smul_apply, tensorPure_apply, smul_eq_mul]
      exact Finset.sum_nonneg fun k _ ↦ Finset.sum_nonneg fun l _ ↦
        mul_nonneg (hF (akrNode j n k, akrNode j n l)) (by positivity)
/-- Definitional equation for `akrBivariate`. -/
lemma akrBivariate_def (n j : ℕ) (F : C(unitInterval × unitInterval, ℝ)) :
    akrBivariate n j F = ∑ k : Fin (n + 1), ∑ l : Fin (n + 1),
      F (akrNode j n k, akrNode j n l) • tensorPure (bernstein n k) (bernstein n l) := rfl
/-- Pointwise evaluation of `akrBivariate n j F` on `unitInterval × unitInterval`. -/
@[simp, grind =] theorem akrBivariate_apply (n j : ℕ) (F : C(unitInterval × unitInterval, ℝ))
    (p : unitInterval × unitInterval) : akrBivariate n j F p = ∑ k : Fin (n + 1),
      ∑ l : Fin (n + 1), F (akrNode j n k, akrNode j n l) * bernstein n k p.1 * bernstein n l p.2 :=
  by simp [akrBivariate_def, mul_assoc]
/-- The bivariate AKR operator fixes the constant function `1`. -/
@[simp, grind =] theorem akrBivariate_one (n j : ℕ) : akrBivariate n j 1 = 1 := by
  ext p; simp [← Finset.mul_sum, bernstein.probability]
/-- Supremum-norm contractivity of `akrBivariate n j`. -/
theorem norm_akrBivariate_le (n j : ℕ) (F : C(unitInterval × unitInterval, ℝ)) :
    ‖akrBivariate n j F‖ ≤ ‖F‖ := by
  refine (ContinuousMap.norm_le _ (norm_nonneg F)).mpr fun p ↦ ?_; rw [Real.norm_eq_abs]
  have hbound : |F| ≤ ‖F‖ • (1 : C(unitInterval × unitInterval, ℝ)) :=
    ContinuousMap.le_def.mpr fun q ↦ by simpa [smul_eq_mul] using F.norm_coe_le_norm q
  have hmono : akrBivariate n j |F| p ≤ akrBivariate n j (‖F‖ • 1) p :=
    (akrBivariate n j).monotone hbound p
  exact ((akrBivariate n j).abs_apply_le_apply_abs F p).trans
    (hmono.trans_eq (by rw [map_smul, akrBivariate_one]; simp))
/-- For `j = 1` and `1 ≤ n`, `akrBivariate n 1` coincides with `bernsteinBivariate n`. -/
theorem akrBivariate_one_right {n : ℕ} (hn : 1 ≤ n) :
    akrBivariate n 1 = bernsteinBivariate n := by ext F p; simp [akrNode_one hn]
/-- Pure-tensor factorization
`(B_{n, j}^{[1]} ⊗ B_{n, j}^{[1]}) (f ⊗ g) = (B_{n, j}^{[1]} f) ⊗ (B_{n, j}^{[1]} g)`. -/
theorem akrBivariate_tensorPure (n j : ℕ) (f g : C(unitInterval, ℝ)) :
    akrBivariate n j (tensorPure f g) =
      tensorPure (akrUnivariate n j f) (akrUnivariate n j g) := by
  ext p; simp only [akrBivariate_apply, tensorPure_apply, akrUnivariate_apply, Finset.sum_mul_sum]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
/-- Iterated univariate slice representation of `akrBivariate n j F (x, y)`. -/
theorem akrBivariate_eq_iterated (n j : ℕ) (F : C(unitInterval × unitInterval, ℝ))
    (x y : unitInterval) : akrBivariate n j F (x, y) = akrUnivariate n j
      ⟨fun s ↦ akrUnivariate n j ⟨fun t ↦ F (s, t), by fun_prop⟩ y, by
        have hcont : Continuous fun s : unitInterval ↦
            ∑ l : Fin (n + 1), F (s, akrNode j n l) * bernstein n l y := by fun_prop
        exact hcont.congr fun s ↦
          (akrUnivariate_apply n j ⟨fun t ↦ F (s, t), by fun_prop⟩ y).symm⟩ x := by
  simp only [akrBivariate_apply, akrUnivariate_apply, ContinuousMap.coe_mk, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ by ring
/-- Coordinate-swap equivariance of `akrBivariate n j`. -/
theorem akrBivariate_comp_prodComm (n j : ℕ) (F : C(unitInterval × unitInterval, ℝ)) :
    akrBivariate n j (F.comp (Homeomorph.prodComm unitInterval unitInterval :
      C(unitInterval × unitInterval, unitInterval × unitInterval))) =
      (akrBivariate n j F).comp (Homeomorph.prodComm unitInterval unitInterval :
        C(unitInterval × unitInterval, unitInterval × unitInterval)) := by
  ext ⟨x, y⟩; simp only [ContinuousMap.comp_apply, akrBivariate_apply]
  dsimp [Homeomorph.prodComm]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun l _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
/-- Reproduction of `(x, y) ↦ x ^ j` under `akrBivariate n j` for `1 ≤ j ≤ n`. -/
theorem akrBivariate_monomial_fst {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    akrBivariate n j (tensorPure (ContinuousMap.restrict unitInterval (.id ℝ) ^ j) 1) =
      tensorPure (ContinuousMap.restrict unitInterval (.id ℝ) ^ j) 1 := by
  rw [akrBivariate_tensorPure, akrUnivariate_monomial hj hn, akrUnivariate_one]
/-- Reproduction of `(x, y) ↦ y ^ j` under `akrBivariate n j` for `1 ≤ j ≤ n`. -/
theorem akrBivariate_monomial_snd {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    akrBivariate n j (tensorPure 1 (ContinuousMap.restrict unitInterval (.id ℝ) ^ j)) =
      tensorPure 1 (ContinuousMap.restrict unitInterval (.id ℝ) ^ j) := by
  rw [akrBivariate_tensorPure, akrUnivariate_one, akrUnivariate_monomial hj hn]
/-- Reproduction of `(x, y) ↦ x ^ j * y ^ j` under `akrBivariate n j` for `1 ≤ j ≤ n`. -/
theorem akrBivariate_monomial_fst_mul_snd {n j : ℕ} (hj : 1 ≤ j) (hn : j ≤ n) :
    akrBivariate n j (tensorPure (ContinuousMap.restrict unitInterval (.id ℝ) ^ j)
      (ContinuousMap.restrict unitInterval (.id ℝ) ^ j)) =
      tensorPure (ContinuousMap.restrict unitInterval (.id ℝ) ^ j)
        (ContinuousMap.restrict unitInterval (.id ℝ) ^ j) := by
  rw [akrBivariate_tensorPure, akrUnivariate_monomial hj hn]

/-! ### Node-discrepancy remainder `R(n, k)` and asymptotic limits -/

/-- The second-order node-discrepancy remainder
`R(n, k) = k / n - √((k (k - 1)) / (n (n - 1))) - 1 / (2 n) + k / (2 n^2)`. -/
noncomputable def akrRemainder (n k : ℕ) : ℝ :=
  (k : ℝ) / n - Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
    1 / (2 * (n : ℝ)) + (k : ℝ) / (2 * (n : ℝ) ^ 2)
/-- Definitional equation for `akrRemainder`. -/
lemma akrRemainder_def (n k : ℕ) :
    akrRemainder n k =
      (k : ℝ) / n - Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) -
        1 / (2 * (n : ℝ)) + (k : ℝ) / (2 * (n : ℝ) ^ 2) := rfl
/-- Decomposition of the node shift `t_{n, k}^2 - k / n` in terms of `1 / (2 n) * (1 - k / n)`
and `akrRemainder n k` for `2 ≤ n`. -/
theorem coe_akrNode_two_sub_div {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1)) :
    (akrNode 2 n k : ℝ) - (k : ℝ) / n =
      -(1 / (2 * (n : ℝ)) * (1 - (k : ℝ) / n) + akrRemainder n k) := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hlin : 1 / (2 * (n : ℝ)) * (1 - (k : ℝ) / n) =
      1 / (2 * (n : ℝ)) - (k : ℝ) / (2 * (n : ℝ) ^ 2) := by field_simp
  rw [coe_akrNode_two hn k, akrRemainder_def, hlin]; ring
/-- Value of `akrRemainder n 0 = -1 / (2 n)`. -/
@[simp, grind =] theorem akrRemainder_zero (n : ℕ) : akrRemainder n 0 = -1 / (2 * (n : ℝ)) := by
  simp [akrRemainder_def, neg_div]
/-- Vanishing of the terminal remainder `akrRemainder n n = 0` for `2 ≤ n`. -/
@[simp, grind =] theorem akrRemainder_self {n : ℕ} (hn : 2 ≤ n) : akrRemainder n n = 0 := by
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) * ((n : ℝ) - 1) ≠ 0 := by
    have : (1 : ℝ) < n := by exact_mod_cast (show 1 < n by omega)
    exact mul_ne_zero hn0 (by linarith)
  rw [akrRemainder_def, div_self hn0, div_self hn1, Real.sqrt_one]; field_simp; ring

private lemma akrRemainder_sq_diff {n k : ℕ} (hn : 2 ≤ n) :
    let A : ℝ := (2 * (k : ℝ) * n - n + k) / (2 * (n : ℝ) ^ 2)
    A ^ 2 - (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) =
      (((n : ℝ) - k) * ((3 * (n : ℝ) + 1) * k + n * ((n : ℝ) - 1))) /
        (4 * (n : ℝ) ^ 4 * ((n : ℝ) - 1)) := by
  intro A
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  have hn1 : (n : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ n := by exact_mod_cast hn
    linarith
  dsimp [A]; field_simp; ring

/-- Nonnegativity `0 ≤ akrRemainder n k` for `2 ≤ n` and `1 ≤ k ≤ n`. -/
theorem akrRemainder_nonneg {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    0 ≤ akrRemainder n k := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkn_real : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  let A : ℝ := (2 * (k : ℝ) * n - n + k) / (2 * (n : ℝ) ^ 2)
  have hA_eq : (k : ℝ) / n - 1 / (2 * (n : ℝ)) + (k : ℝ) / (2 * (n : ℝ) ^ 2) = A := by
    dsimp [A]; field_simp
  have hA_nonneg : 0 ≤ A := div_nonneg (by nlinarith) (by positivity)
  have hsq : ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) ≤ A ^ 2 := by
    have hdiff := akrRemainder_sq_diff (k := k) hn; dsimp only at hdiff
    have hpos_rhs : 0 ≤ (((n : ℝ) - k) * ((3 * (n : ℝ) + 1) * k + n * ((n : ℝ) - 1))) /
        (4 * (n : ℝ) ^ 4 * ((n : ℝ) - 1)) :=
      div_nonneg (mul_nonneg (by linarith) (by nlinarith))
        (mul_nonneg (by positivity) (by linarith))
    linarith
  have hsqrt_le : Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) ≤ A :=
    Real.sqrt_le_iff.mpr ⟨hA_nonneg, hsq⟩
  rw [akrRemainder_def]; linarith
/-- Nonnegativity of `k / n - √((k (k - 1)) / (n (n - 1)))` for `2 ≤ n` and `k ≤ n`. -/
theorem akrNodeTwo_sub_nonneg {n k : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n) :
    0 ≤ (k : ℝ) / n - Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hkn_real : (k : ℝ) ≤ n := by exact_mod_cast hkn
  refine sub_nonneg.mpr (Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩)
  rw [div_pow, div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity)]
  have hid : (k : ℝ) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) - (k : ℝ) * ((k : ℝ) - 1) * (n : ℝ) ^ 2 =
      (k : ℝ) * n * ((n : ℝ) - k) := by ring
  have hnn : 0 ≤ (k : ℝ) * n * ((n : ℝ) - k) := mul_nonneg (by positivity) (by linarith)
  linarith
/-- Upper bound `k / n - √((k (k - 1)) / (n (n - 1))) ≤ 1 / n` for `2 ≤ n`. -/
theorem akrNodeTwo_sub_le_inv {n : ℕ} (hn : 2 ≤ n) (k : ℕ) :
    (k : ℝ) / n - Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) ≤
      1 / (n : ℝ) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn0 : (0 : ℝ) < n := by positivity
  have hrew : (k : ℝ) / n - 1 / (n : ℝ) = ((k : ℝ) - 1) / n := (sub_div _ _ _).symm
  suffices ((k : ℝ) - 1) / n ≤
      Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) by linarith
  rcases eq_or_ne k 0 with rfl | hk0
  · exact (div_nonpos_of_nonpos_of_nonneg (by norm_num) hn0.le).trans (Real.sqrt_nonneg _)
  · have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hk0
    refine Real.le_sqrt_of_sq_le ?_
    rw [div_pow, div_le_div_iff₀ (by positivity) (mul_pos hn0 (by linarith))]
    have hid : (k : ℝ) * ((k : ℝ) - 1) * (n : ℝ) ^ 2 -
        ((k : ℝ) - 1) ^ 2 * ((n : ℝ) * ((n : ℝ) - 1)) =
        ((k : ℝ) - 1) * n * ((n : ℝ) + k - 1) := by ring
    have hnn : 0 ≤ ((k : ℝ) - 1) * n * ((n : ℝ) + k - 1) :=
      mul_nonneg (mul_nonneg (by linarith) hn0.le) (by linarith)
    linarith
/-- Two-sided enclosure `k / n - √((k (k - 1)) / (n (n - 1))) ∈ [0, 1 / n]` for `2 ≤ n` and
`k ≤ n`. -/
theorem akrNodeTwo_sub_mem_Icc {n k : ℕ} (hn : 2 ≤ n) (hkn : k ≤ n) :
    (k : ℝ) / n - Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) ∈
      Set.Icc 0 (1 / (n : ℝ)) :=
  ⟨akrNodeTwo_sub_nonneg hn hkn, akrNodeTwo_sub_le_inv hn k⟩
/-- Uniform `1 / n` bound on `|(akrNode 2 n k : ℝ) - k / n|` for `2 ≤ n` and `k : Fin (n + 1)`. -/
theorem abs_coe_akrNode_two_sub_le {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1)) :
    |(akrNode 2 n k : ℝ) - (k : ℝ) / n| ≤ 1 / (n : ℝ) := by
  rw [coe_akrNode_two hn k, abs_sub_comm,
    abs_of_nonneg (akrNodeTwo_sub_nonneg hn (Nat.le_of_lt_succ k.2))]
  exact akrNodeTwo_sub_le_inv hn k
/-- Quadratic node-shift bound `((akrNode 2 n k : ℝ) - k / n) ^ 2 ≤ 1 / n ^ 2` for `2 ≤ n`. -/
theorem sq_coe_akrNode_two_sub_le {n : ℕ} (hn : 2 ≤ n) (k : Fin (n + 1)) :
    ((akrNode 2 n k : ℝ) - (k : ℝ) / n) ^ 2 ≤ 1 / (n : ℝ) ^ 2 := by
  simpa [sq_abs, one_div_pow] using
    pow_le_pow_left₀ (abs_nonneg _) (abs_coe_akrNode_two_sub_le hn k) 2

/-- Quantitative upper bound `akrRemainder n k ≤ 8 / (n * (k + 1))` for `2 ≤ n` and `1 ≤ k ≤ n`. -/
theorem akrRemainder_le {n k : ℕ} (hn : 2 ≤ n) (hk1 : 1 ≤ k) (hkn : k ≤ n) :
    akrRemainder n k ≤ 8 / ((n : ℝ) * ((k : ℝ) + 1)) := by
  have hn_real : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hk1_real : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkn_real : (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hn0 : (0 : ℝ) < n := by positivity
  let A : ℝ := (2 * (k : ℝ) * n - n + k) / (2 * (n : ℝ) ^ 2)
  let B : ℝ := Real.sqrt (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)))
  have hrem_eq : akrRemainder n k = A - B := by
    rw [akrRemainder_def]; dsimp [A, B]; field_simp; ring
  have hrem_nn : 0 ≤ akrRemainder n k := akrRemainder_nonneg hn hk1 hkn
  have hB_sq : B ^ 2 = ((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)) :=
    Real.sq_sqrt (div_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg hn0.le (by linarith)))
  have hA_lower : (k : ℝ) / (2 * n) ≤ A := by
    dsimp [A]; rw [div_le_div_iff₀ (by positivity) (by positivity)]; nlinarith
  have hAB_lower : (k : ℝ) / (2 * n) ≤ A + B := by
    linarith [Real.sqrt_nonneg (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1)))]
  have hprod_le :
      akrRemainder n k * ((k : ℝ) / (2 * n)) ≤ (7 * (k : ℝ) + n) / (4 * (n : ℝ) ^ 3) := by
    calc
      akrRemainder n k * ((k : ℝ) / (2 * n)) ≤ akrRemainder n k * (A + B) :=
        mul_le_mul_of_nonneg_left hAB_lower hrem_nn
      _ = A ^ 2 - (((k : ℝ) * ((k : ℝ) - 1)) / ((n : ℝ) * ((n : ℝ) - 1))) := by
        rw [hrem_eq, ← hB_sq]; ring
      _ = (((n : ℝ) - k) * ((3 * (n : ℝ) + 1) * k + n * ((n : ℝ) - 1))) /
          (4 * (n : ℝ) ^ 4 * ((n : ℝ) - 1)) := akrRemainder_sq_diff hn
      _ ≤ (7 * (k : ℝ) + n) / (4 * (n : ℝ) ^ 3) := by
        rw [div_le_div_iff₀ (mul_pos (by positivity) (by linarith)) (by positivity)]
        have hstep1 : ((n : ℝ) - k) * ((3 * (n : ℝ) + 1) * k + n * ((n : ℝ) - 1)) ≤
            n * ((3 * (n : ℝ) + 1) * k + n * ((n : ℝ) - 1)) :=
          mul_le_mul_of_nonneg_right (by linarith) (by nlinarith)
        have hstep2 : (3 * (n : ℝ) + 1) * k + n * ((n : ℝ) - 1) ≤
            ((n : ℝ) - 1) * (7 * (k : ℝ) + n) := by nlinarith
        have hcomb := mul_le_mul_of_nonneg_right
          (hstep1.trans (mul_le_mul_of_nonneg_left hstep2 hn0.le))
          (show (0 : ℝ) ≤ 4 * (n : ℝ) ^ 3 by positivity)
        exact hcomb.trans_eq (by ring)
  have hinter : akrRemainder n k ≤ (7 * (k : ℝ) + n) / (2 * (n : ℝ) ^ 2 * k) := by
    rw [le_div_iff₀ (by positivity)]
    have hmul := mul_le_mul_of_nonneg_right hprod_le (show (0 : ℝ) ≤ 4 * (n : ℝ) ^ 3 by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    have hrew : akrRemainder n k * ((k : ℝ) / (2 * n)) * (4 * (n : ℝ) ^ 3) =
        akrRemainder n k * (2 * (n : ℝ) ^ 2 * k) := by field_simp; ring
    linarith
  refine hinter.trans ?_
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hpoly : 8 * (2 * (n : ℝ) ^ 2 * k) - (7 * (k : ℝ) + n) * ((n : ℝ) * ((k : ℝ) + 1)) =
      n * (7 * (k : ℝ) * ((n : ℝ) - k) + 7 * k * ((n : ℝ) - 1) + n * ((k : ℝ) - 1)) := by ring
  have hnn : 0 ≤
      (n : ℝ) * (7 * (k : ℝ) * ((n : ℝ) - k) + 7 * k * ((n : ℝ) - 1) + n * ((k : ℝ) - 1)) :=
    mul_nonneg hn0.le (add_nonneg (add_nonneg (mul_nonneg (by positivity) (by linarith))
      (mul_nonneg (by positivity) (by linarith))) (mul_nonneg hn0.le (by linarith)))
  linarith

/-- Exact reciprocal binomial sum for Bernstein basis polynomials at `x ∈ (0, 1]`. -/
theorem sum_bernstein_div_add_one {x : unitInterval} (hx : 0 < (x : ℝ)) (n : ℕ) :
    (∑ k : Fin (n + 1), bernstein n k x / ((k : ℝ) + 1)) =
      (1 - (1 - (x : ℝ)) ^ (n + 1)) / (((n : ℝ) + 1) * (x : ℝ)) := by
  have hdenom : ((n : ℝ) + 1) * (x : ℝ) ≠ 0 := by positivity
  rw [eq_div_iff hdenom, Finset.sum_mul]
  have hterm : ∀ k : Fin (n + 1),
      bernstein n k x / ((k : ℝ) + 1) * (((n : ℝ) + 1) * (x : ℝ)) =
        bernstein (n + 1) (k.succ) x := by
    intro k
    have hk_ne : (k : ℝ) + 1 ≠ 0 := by positivity
    have hchoose : ((n : ℝ) + 1) * (n.choose k : ℝ) =
        ((n + 1).choose (k + 1) : ℝ) * ((k : ℝ) + 1) := by
      exact_mod_cast Nat.add_one_mul_choose_eq n k
    rw [bernstein_apply, bernstein_apply, Fin.val_succ, Nat.succ_sub_succ_eq_sub, pow_succ,
      div_mul_eq_mul_div, div_eq_iff hk_ne]
    calc
      (n.choose k : ℝ) * (x : ℝ) ^ (k : ℕ) * (1 - (x : ℝ)) ^ (n - (k : ℕ)) *
          (((n : ℝ) + 1) * (x : ℝ)) =
          (((n : ℝ) + 1) * (n.choose k : ℝ)) *
            ((x : ℝ) ^ (k : ℕ) * (x : ℝ) * (1 - (x : ℝ)) ^ (n - (k : ℕ))) := by ring
      _ = ((n + 1).choose ((k : ℕ) + 1) : ℝ) * ((x : ℝ) ^ (k : ℕ) * (x : ℝ)) *
          (1 - (x : ℝ)) ^ (n - (k : ℕ)) * ((k : ℝ) + 1) := by rw [hchoose]; ring
  rw [Finset.sum_congr rfl fun k _ ↦ hterm k]
  have hprob := bernstein.probability (n + 1) x
  rw [Fin.sum_univ_succ, bernstein_apply] at hprob
  simp only [Fin.val_zero, Nat.choose_zero_right, Nat.cast_one, pow_zero, mul_one,
    Nat.sub_zero] at hprob
  linarith
/-- Upper bound `∑ k, bernstein n k x / (k + 1) ≤ 1 / ((n + 1) * x)` for `0 < x ≤ 1`. -/
theorem sum_bernstein_div_add_one_le {x : unitInterval} (hx : 0 < (x : ℝ)) (n : ℕ) :
    (∑ k : Fin (n + 1), bernstein n k x / ((k : ℝ) + 1)) ≤ 1 / (((n : ℝ) + 1) * (x : ℝ)) := by
  rw [sum_bernstein_div_add_one hx n]
  refine div_le_div_of_nonneg_right ?_ (by positivity)
  linarith [pow_nonneg (sub_nonneg.mpr x.2.2) (n + 1)]
/-- Re-indexing identity between `{k : Fin (n + 1) | 1 ≤ (k : ℕ)}` and `Finset.Icc 1 n`. -/
theorem sum_fin_filter_one_le_eq_sum_Icc (n : ℕ) (g : ℕ → ℝ) :
    (∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))), g k) =
      ∑ k ∈ Finset.Icc 1 n, g k := by
  refine Finset.sum_bij (fun k _ ↦ (k : ℕ)) ?_ ?_ ?_ ?_
  · intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact Finset.mem_Icc.mpr ⟨hk, Nat.le_of_lt_succ k.2⟩
  · intro _ _ _ _ h; exact Fin.ext h
  · intro m hm; rw [Finset.mem_Icc] at hm; exact ⟨⟨m, by omega⟩, by simp [hm.1], rfl⟩
  · intro _ _; rfl

private lemma sum_fin_succ_eq_sum_filter_one_le (n : ℕ) (g : Fin (n + 1) → ℝ) :
    (∑ i : Fin n, g i.succ) =
      ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))), g k := by
  refine Finset.sum_bij (fun i _ ↦ i.succ) (fun i _ ↦ by simp)
    (fun _ _ _ _ h ↦ Fin.succ_injective n h) ?_ (fun _ _ ↦ rfl)
  intro k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
  have hk0 : k ≠ 0 := by intro h0; subst h0; simp at hk
  obtain ⟨i, rfl⟩ := Fin.eq_succ_of_ne_zero hk0
  exact ⟨i, Finset.mem_univ i, rfl⟩

/-- Asymptotic vanishing `n * ∑_{k = 1}^n p_{n, k}(x) R(n, k) → 0` for `0 < x ≤ 1`, indexed over
`{k : Fin (n + 1) | 1 ≤ (k : ℕ)}`. -/
theorem tendsto_mul_sum_fin_bernstein_akrRemainder {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
      bernstein n k x * akrRemainder n k) atTop (𝓝 0) := by
  have hnonneg : ∀ᶠ n : ℕ in atTop,
      0 ≤ (n : ℝ) * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
        bernstein n k x * akrRemainder n k := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    refine mul_nonneg (Nat.cast_nonneg n) (Finset.sum_nonneg fun k hk ↦ ?_)
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    exact mul_nonneg bernstein_nonneg (akrRemainder_nonneg hn hk (Nat.le_of_lt_succ k.2))
  have hupper : ∀ᶠ n : ℕ in atTop,
      (n : ℝ) * (∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
        bernstein n k x * akrRemainder n k) ≤ 8 / (((n : ℝ) + 1) * (x : ℝ)) := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    have hn0 : (n : ℝ) ≠ 0 := by positivity
    calc
      (n : ℝ) * (∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
          bernstein n k x * akrRemainder n k) ≤
          (n : ℝ) * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
            bernstein n k x * (8 / ((n : ℝ) * ((k : ℝ) + 1))) := by
        gcongr with k hk; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
        exact akrRemainder_le hn hk (Nat.le_of_lt_succ k.2)
      _ = 8 * ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
          bernstein n k x / ((k : ℝ) + 1) := by
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun k _ ↦ by field_simp
      _ ≤ 8 * ∑ k : Fin (n + 1), bernstein n k x / ((k : ℝ) + 1) :=
        mul_le_mul_of_nonneg_left
          (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ by positivity)
          (by norm_num)
      _ ≤ 8 * (1 / (((n : ℝ) + 1) * (x : ℝ))) :=
        mul_le_mul_of_nonneg_left (sum_bernstein_div_add_one_le hx n) (by norm_num)
      _ = 8 / (((n : ℝ) + 1) * (x : ℝ)) := by ring
  have hlim_rhs : Tendsto (fun n : ℕ ↦ 8 / (((n : ℝ) + 1) * (x : ℝ))) atTop (𝓝 0) := by
    have hinv : Tendsto (fun n : ℕ ↦ ((n : ℝ) + 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc] using hinv.const_mul (8 / (x : ℝ))
  exact squeeze_zero' hnonneg hupper hlim_rhs
/-- Asymptotic vanishing `n * ∑_{k = 1}^n p_{n, k}(x) R(n, k) → 0` for `0 < x ≤ 1`. -/
theorem tendsto_mul_sum_bernstein_akrRemainder {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, bernstein n k x * akrRemainder n k)
      atTop (𝓝 0) :=
  (tendsto_mul_sum_fin_bernstein_akrRemainder hx).congr fun n ↦ by
    rw [sum_fin_filter_one_le_eq_sum_Icc n (fun k ↦ bernstein n k x * akrRemainder n k)]
/-- Full-range absolute remainder vanishing `n * ∑_{k = 0}^n p_{n, k}(x) |R(n, k)| → 0` for
`0 < x ≤ 1`. -/
theorem tendsto_mul_sum_univ_bernstein_abs_akrRemainder {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k : Fin (n + 1), bernstein n k x * |akrRemainder n k|)
      atTop (𝓝 0) := by
  have hpow : Tendsto (fun n : ℕ ↦ (1 - (x : ℝ)) ^ n / 2) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr x.2.2) (by linarith)).div_const 2
  have hsum := hpow.add (tendsto_mul_sum_fin_bernstein_akrRemainder hx); rw [add_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (0 : ℝ) < n := by positivity
  rw [Fin.sum_univ_succ, mul_add]; congr 1
  · simp only [Fin.val_zero, akrRemainder_zero, bernstein_apply, Nat.choose_zero_right,
      Nat.cast_one, pow_zero, mul_one, Nat.sub_zero]
    rw [show |-1 / (2 * (n : ℝ))| = 1 / (2 * (n : ℝ)) by
      rw [neg_div, abs_neg, abs_of_pos (by positivity)]]; field_simp
  · congr 1
    rw [sum_fin_succ_eq_sum_filter_one_le n (fun k ↦ bernstein n k x * |akrRemainder n k|)]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk
    rw [abs_of_nonneg (akrRemainder_nonneg hn hk (Nat.le_of_lt_succ k.2))]
/-- Full-range remainder vanishing `n * ∑_{k = 0}^n p_{n, k}(x) R(n, k) → 0` for `0 < x ≤ 1`. -/
theorem tendsto_mul_sum_univ_bernstein_akrRemainder {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto (fun n : ℕ ↦ (n : ℝ) * ∑ k : Fin (n + 1), bernstein n k x * akrRemainder n k)
      atTop (𝓝 0) := by
  refine squeeze_zero_norm (fun n ↦ ?_) (tendsto_mul_sum_univ_bernstein_abs_akrRemainder hx)
  rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg n)]
  refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans_eq ?_) (Nat.cast_nonneg n)
  exact Finset.sum_congr rfl fun k _ ↦ by rw [abs_mul, abs_of_nonneg bernstein_nonneg]
/-- First-order asymptotic relation
`(1 / 2) * ∑_{k = 1}^n p_{n, k}(x) (1 - k / n) + n * ∑_{k = 1}^n p_{n, k}(x) R(n, k) → (1 - x) / 2`
for `0 < x ≤ 1`. -/
theorem tendsto_half_sum_one_sub_div_add_akrRemainder {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (1 / 2 : ℝ) * (∑ k ∈ Finset.Icc 1 n, bernstein n k x * (1 - (k : ℝ) / n)) +
        (n : ℝ) * ∑ k ∈ Finset.Icc 1 n, bernstein n k x * akrRemainder n k)
      atTop (𝓝 ((1 - (x : ℝ)) / 2)) := by
  have hfirst : Tendsto
      (fun n : ℕ ↦ (1 / 2 : ℝ) * ∑ k ∈ Finset.Icc 1 n, bernstein n k x * (1 - (k : ℝ) / n))
      atTop (𝓝 ((1 - (x : ℝ)) / 2)) := by
    have hpow : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) * ((1 - (x : ℝ)) - (1 - (x : ℝ)) ^ n))
        atTop (𝓝 ((1 - (x : ℝ)) / 2)) := by
      have hp := tendsto_pow_atTop_nhds_zero_of_lt_one (sub_nonneg.mpr x.2.2) (by linarith)
      have hsub := (tendsto_const_nhds (x := 1 - (x : ℝ))).sub hp
      simpa [sub_zero, div_eq_inv_mul] using hsub.const_mul (1 / 2 : ℝ)
    refine hpow.congr' ?_
    filter_upwards [eventually_ne_atTop 0] with n hn; congr 1
    rw [← sum_fin_filter_one_le_eq_sum_Icc n (fun k ↦ bernstein n k x * (1 - (k : ℝ) / n))]
    let g : C(unitInterval, ℝ) := 1 - ContinuousMap.restrict unitInterval (.id ℝ)
    have hfull : (∑ k : Fin (n + 1), bernstein n k x * (1 - (k : ℝ) / n)) = 1 - (x : ℝ) := by
      have hbg : bernsteinPosLinearMap n g x = 1 - (x : ℝ) := by
        rw [map_sub, bernsteinPosLinearMap_one, bernsteinPosLinearMap_restrict_id hn]; simp
      rw [← hbg, bernsteinPosLinearMap_apply]
      exact Finset.sum_congr rfl fun k _ ↦ by simp [g, bernstein.z]
    rw [Fin.sum_univ_succ,
      sum_fin_succ_eq_sum_filter_one_le n (fun k ↦ bernstein n k x * (1 - (k : ℝ) / n))] at hfull
    have hk0 : bernstein n ((0 : Fin (n + 1)) : ℕ) x *
        (1 - (((0 : Fin (n + 1)) : ℕ) : ℝ) / n) = (1 - (x : ℝ)) ^ n := by simp [bernstein_apply]
    rw [hk0] at hfull; linarith
  simpa using hfirst.add (tendsto_mul_sum_bernstein_akrRemainder hx)
/-- First-moment node-shift limit
`n * ∑_{k = 0}^n p_{n, k}(x) (t_{n, k}^2 - k / n) → -(1 - x) / 2` for `0 < x ≤ 1`. -/
theorem tendsto_mul_sum_bernstein_akrNode_two_sub {x : unitInterval} (hx : 0 < (x : ℝ)) :
    Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑ k : Fin (n + 1), bernstein n k x * ((akrNode 2 n k : ℝ) - (k : ℝ) / n))
      atTop (𝓝 (-(1 - (x : ℝ)) / 2)) := by
  have hneg := (tendsto_half_sum_one_sub_div_add_akrRemainder hx).neg; rw [neg_div'] at hneg
  refine hneg.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn0 : (n : ℝ) ≠ 0 := by positivity
  rw [← sum_fin_filter_one_le_eq_sum_Icc n (fun k ↦ bernstein n k x * (1 - (k : ℝ) / n)),
    ← sum_fin_filter_one_le_eq_sum_Icc n (fun k ↦ bernstein n k x * akrRemainder n k)]
  have hsplit : (∑ k : Fin (n + 1), bernstein n k x * ((akrNode 2 n k : ℝ) - (k : ℝ) / n)) =
      ∑ k ∈ ({k : Fin (n + 1) | 1 ≤ (k : ℕ)} : Finset (Fin (n + 1))),
        bernstein n k x * ((akrNode 2 n k : ℝ) - (k : ℝ) / n) := by
    rw [Fin.sum_univ_succ, sum_fin_succ_eq_sum_filter_one_le n
      (fun k ↦ bernstein n k x * ((akrNode 2 n k : ℝ) - (k : ℝ) / n))]
    simp [akrNode_zero (by decide : 1 ≤ 2)]
  rw [hsplit, Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
    ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_; rw [coe_akrNode_two_sub_div hn k]; field_simp
/-- Boundary sharpness at `x = 0`: the first-order node-shift limit `-(1 - x) / 2` fails when
`x = 0`, where the sequence vanishes identically rather than converging to `-1 / 2`. -/
theorem not_tendsto_mul_sum_bernstein_akrNode_two_sub_zero :
    ¬ Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑ k : Fin (n + 1), bernstein n k 0 * ((akrNode 2 n k : ℝ) - (k : ℝ) / n))
      atTop (𝓝 (-(1 - ((0 : unitInterval) : ℝ)) / 2)) := by
  intro hlim
  have hzero : Tendsto (fun n : ℕ ↦
      (n : ℝ) * ∑ k : Fin (n + 1), bernstein n k 0 * ((akrNode 2 n k : ℝ) - (k : ℝ) / n))
      atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr fun n ↦ ?_; rw [Fin.sum_univ_succ]
    have htail : (∑ i : Fin n,
        bernstein n i.succ 0 * ((akrNode 2 n i.succ : ℝ) - (i.succ : ℝ) / n)) = 0 :=
      Finset.sum_eq_zero fun i _ ↦ by simp [bernstein_apply]
    rw [htail, add_zero]; simp [akrNode_zero (by decide : 1 ≤ 2)]
  have heq := tendsto_nhds_unique hzero hlim; norm_num at heq

end Papers.arxiv_2301_01280
end
