module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Melanie Kircheis, Daniel Potts, "Optimal
   density compensation factors for the reconstruction of the Fourier transform of bandlimited
   functions", arXiv:2304.00094, https://arxiv.org/abs/2304.00094. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.AddCircleMulti
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares

/-!
# Trigonometric Polynomials and Density Compensation Factors

This module formalizes the trigonometric polynomial setting for nonequispaced Fourier
reconstruction and optimal density compensation factors in `d` dimensions:

1. **Multi-index boxes (`multiIndexBox`)**: symmetric integer grids
   `[-M / 2, M / 2)^d ∩ ℤ^d` of cardinality `M ^ d` (for even `M`) and difference closure into
   the doubled grid `multiIndexBox d (2 * M)`.
2. **Torus projection and Fourier monomials (`toTorus`, `fourierExp`, `trigPoly`,
   `trigPolyCont`)**: multivariate exponential monomials `exp (2 * π * i * ⟨k, x⟩)` on
   `EuclideanSpace ℝ (Fin d)` and `UnitAddTorus (Fin d)`, algebraic identities, and extraction of
   Fourier coefficients via `UnitAddTorus.mFourierCoeff`.
3. **Nonequispaced Fourier matrix and exact reconstruction (`nfftMatrix`, `IsDoubleExactWeights`,
   `IsDiffExactWeights`, `exact_trig_poly`)**: equivalence of exact trigonometric polynomial
   reconstruction of degree `M` with the matrix identity `Aᴴ * diagonal w * A = 1`, and
   sufficiency of doubled-grid quadrature exactness `A₂ᵀ *ᵥ w = e₀`.
4. **Normal equations of second and first kind**: minimum Euclidean norm characterization of
   solutions from the second-kind normal equations `A₂ᵀ * \overline{A₂} *ᵥ v = e₀`,
   `w = \overline{A₂} *ᵥ v`, and equivalence of the first-kind normal equations
   `\overline{A₂} * A₂ᵀ *ᵥ w = \overline{A₂} *ᵥ e₀` with `Matrix.IsLeastSquaresSol`.
5. **Frobenius norm minimization (`wcfSystemMatrix`, `wcfRhs`)**: exact quadratic expansion of
   `‖Aᴴ * diagonal u * A - 1‖_F ^ 2` and equivalence of global Frobenius minimization with the
   linear system `wcfSystemMatrix d M N x *ᵥ w = wcfRhs d M N`.
-/

@[expose] public section

open scoped ComplexConjugate ComplexOrder Matrix

namespace Papers.arxiv_2304_00094

/-! ### Multi-index sets -/

section MultiIndex

/-- The symmetric `d`-dimensional multi-index box `[-M / 2, M / 2)^d ∩ ℤ^d`. -/
def multiIndexBox (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-((M / 2 : ℕ) : ℤ)) ((M / 2 : ℕ) : ℤ)

/-- Definitional formula for `multiIndexBox`. -/
theorem multiIndexBox_def (d M : ℕ) :
    multiIndexBox d M =
      Fintype.piFinset fun _ : Fin d ↦ Finset.Ico (-((M / 2 : ℕ) : ℤ)) ((M / 2 : ℕ) : ℤ) :=
  rfl

/-- Membership characterization for `multiIndexBox`. -/
@[simp, grind =]
theorem mem_multiIndexBox_iff {d M : ℕ} {k : Fin d → ℤ} :
    k ∈ multiIndexBox d M ↔
      ∀ i : Fin d, -((M / 2 : ℕ) : ℤ) ≤ k i ∧ k i < ((M / 2 : ℕ) : ℤ) := by
  simp [multiIndexBox, Fintype.mem_piFinset, Finset.mem_Ico]

/-- Real-interval characterization of `multiIndexBox d M` when `M` is even. -/
theorem mem_multiIndexBox_real_iff {d M : ℕ} (hM : Even M) (k : Fin d → ℤ) :
    k ∈ multiIndexBox d M ↔
      ∀ i : Fin d, -((M : ℝ) / 2) ≤ (k i : ℝ) ∧ (k i : ℝ) < (M : ℝ) / 2 := by
  obtain ⟨m, rfl⟩ := hM
  have hdiv : (m + m) / 2 = m := by omega
  have hreal : ((m + m : ℕ) : ℝ) / 2 = (m : ℝ) := by
    push_cast
    ring
  rw [mem_multiIndexBox_iff, hdiv, hreal]
  refine forall_congr' fun i ↦ ?_
  exact_mod_cast Iff.rfl

/-- Cardinality of `multiIndexBox d M` for even `M`: `|multiIndexBox d M| = M ^ d`. -/
theorem card_multiIndexBox {d M : ℕ} (hM : Even M) :
    (multiIndexBox d M).card = M ^ d := by
  obtain ⟨m, rfl⟩ := hM
  have hdiv : (m + m) / 2 = m := by omega
  rw [multiIndexBox_def, hdiv, Fintype.card_piFinset]
  simp only [Int.card_Ico, sub_neg_eq_add]
  have htoNat : ((m : ℤ) + (m : ℤ)).toNat = m + m := by omega
  rw [htoNat, Finset.prod_const, Finset.card_fin]

/-- The zero multi-index belongs to `multiIndexBox d M` whenever `0 < M` and `M` is even. -/
theorem zero_mem_multiIndexBox {d M : ℕ} (hM_pos : 0 < M) (hM_even : Even M) :
    (0 : Fin d → ℤ) ∈ multiIndexBox d M := by
  obtain ⟨m, rfl⟩ := hM_even
  have hm : 0 < m := by omega
  rw [mem_multiIndexBox_iff]
  intro i
  simp only [Pi.zero_apply]
  omega

/-- Differences of multi-indices in `multiIndexBox d M` lie in `multiIndexBox d (2 * M)`. -/
theorem sub_mem_multiIndexBox_two_mul {d M : ℕ} {k l : Fin d → ℤ}
    (hk : k ∈ multiIndexBox d M) (hl : l ∈ multiIndexBox d M) :
    k - l ∈ multiIndexBox d (2 * M) := by
  rw [mem_multiIndexBox_iff] at hk hl ⊢
  intro i
  obtain ⟨hk1, hk2⟩ := hk i
  obtain ⟨hl1, hl2⟩ := hl i
  have hdiv : (2 * M) / 2 = M := Nat.mul_div_right M two_pos
  rw [hdiv, Pi.sub_apply]
  omega

/-- Sums of multi-indices in `multiIndexBox d M` lie in `multiIndexBox d (2 * M)`. -/
theorem add_mem_multiIndexBox_two_mul {d M : ℕ} {k l : Fin d → ℤ}
    (hk : k ∈ multiIndexBox d M) (hl : l ∈ multiIndexBox d M) :
    k + l ∈ multiIndexBox d (2 * M) := by
  rw [mem_multiIndexBox_iff] at hk hl ⊢
  intro i
  obtain ⟨hk1, hk2⟩ := hk i
  obtain ⟨hl1, hl2⟩ := hl i
  have hdiv : (2 * M) / 2 = M := Nat.mul_div_right M two_pos
  rw [hdiv, Pi.add_apply]
  omega

end MultiIndex

/-! ### Torus projection, Fourier monomials, and trigonometric polynomials -/

section TrigPolyDefs

/-- Canonical quotient projection from `EuclideanSpace ℝ (Fin d)` to `UnitAddTorus (Fin d)`. -/
def toTorus {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : UnitAddTorus (Fin d) :=
  fun i ↦ (x i : UnitAddCircle)

/-- Definitional formula for `toTorus`. -/
theorem toTorus_def {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    toTorus x = fun i ↦ (x i : UnitAddCircle) :=
  rfl

/-- Multivariate Fourier exponential `exp (2 * π * i * ∑ j, k j * x j)`. -/
noncomputable def fourierExp {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ))

/-- Definitional formula for `fourierExp`. -/
theorem fourierExp_def {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp k x =
      Complex.exp (2 * Real.pi * Complex.I * ∑ i : Fin d, (k i : ℂ) * (x i : ℂ)) :=
  rfl

/-- Compatibility of `fourierExp` with `UnitAddTorus.mFourier` via `toTorus`. -/
theorem fourierExp_eq_mFourier {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp k x = UnitAddTorus.mFourier k (toTorus x) := by
  rw [fourierExp_def, UnitAddTorus.mFourier, ContinuousMap.coe_mk, Finset.mul_sum,
    Complex.exp_sum]
  dsimp only [toTorus]
  refine Finset.prod_congr rfl fun i _ ↦ ?_
  rw [fourier_coe_apply]
  simp only [Complex.ofReal_one]
  congr 1
  ring

/-- Inner-product expression for `fourierExp`. -/
theorem fourierExp_eq_exp_inner {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp k x =
      Complex.exp (2 * Real.pi * Complex.I *
        (inner ℝ (WithLp.toLp 2 (fun i : Fin d ↦ (k i : ℝ))) x : ℝ)) := by
  rw [fourierExp_def, PiLp.inner_apply]
  simp only [RCLike.inner_apply, conj_trivial, Complex.ofReal_sum, Complex.ofReal_mul,
    Complex.ofReal_intCast]
  congr 2
  refine Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Evaluating `fourierExp` at frequency `0` gives `1`. -/
@[simp]
theorem fourierExp_zero {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp 0 x = 1 := by
  simp [fourierExp]

/-- Multiplicative law `fourierExp (k + l) x = fourierExp k x * fourierExp l x`. -/
theorem fourierExp_add {d : ℕ} (k l : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp (k + l) x = fourierExp k x * fourierExp l x := by
  simp only [fourierExp_eq_mFourier, UnitAddTorus.mFourier_add]

/-- Negating the frequency conjugates `fourierExp`: `fourierExp (-k) x = conj (fourierExp k x)`. -/
theorem fourierExp_neg {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp (-k) x = conj (fourierExp k x) := by
  simp only [fourierExp_eq_mFourier, UnitAddTorus.mFourier_neg]

/-- Subtraction law `fourierExp (k - l) x = fourierExp k x * conj (fourierExp l x)`. -/
theorem fourierExp_sub {d : ℕ} (k l : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    fourierExp (k - l) x = fourierExp k x * conj (fourierExp l x) := by
  rw [sub_eq_add_neg, fourierExp_add, fourierExp_neg]

/-- Every Fourier exponential has unit modulus: `‖fourierExp k x‖ = 1`. -/
@[simp]
theorem norm_fourierExp {d : ℕ} (k : Fin d → ℤ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖fourierExp k x‖ = 1 := by
  simp [fourierExp_eq_mFourier, UnitAddTorus.mFourier]

/-- Trigonometric polynomial of degree `M` in `d` variables with Fourier coefficients `c`. -/
noncomputable def trigPoly (d M : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) : ℂ :=
  ∑ k ∈ multiIndexBox d M, c k * fourierExp k x

/-- Definitional formula for `trigPoly`. -/
theorem trigPoly_def (d M : ℕ) (c : (Fin d → ℤ) → ℂ) (x : EuclideanSpace ℝ (Fin d)) :
    trigPoly d M c x = ∑ k ∈ multiIndexBox d M, c k * fourierExp k x :=
  rfl

/-- Trigonometric polynomial of degree `M` bundled as a continuous function on
`UnitAddTorus (Fin d)`. -/
noncomputable def trigPolyCont (d M : ℕ) (c : (Fin d → ℤ) → ℂ) :
    C(UnitAddTorus (Fin d), ℂ) :=
  ∑ k ∈ multiIndexBox d M, c k • UnitAddTorus.mFourier k

/-- Definitional formula for `trigPolyCont`. -/
theorem trigPolyCont_def (d M : ℕ) (c : (Fin d → ℤ) → ℂ) :
    trigPolyCont d M c = ∑ k ∈ multiIndexBox d M, c k • UnitAddTorus.mFourier k :=
  rfl

/-- Evaluation of `trigPolyCont` on `toTorus x` coincides with `trigPoly`. -/
@[simp]
theorem trigPolyCont_apply_toTorus (d M : ℕ) (c : (Fin d → ℤ) → ℂ)
    (x : EuclideanSpace ℝ (Fin d)) :
    trigPolyCont d M c (toTorus x) = trigPoly d M c x := by
  simp [trigPolyCont, trigPoly, fourierExp_eq_mFourier]

private lemma mFourierCoeff_mFourier (d : ℕ) (l k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier l) k = if l = k then 1 else 0 := by
  have h1 : UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier l) k =
      UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourierLp (d := Fin d) 2 l) k :=
    (UnitAddTorus.mFourierCoeff_toLp (UnitAddTorus.mFourier l) k).symm
  have h2 : UnitAddTorus.mFourierLp (d := Fin d) 2 l = UnitAddTorus.mFourierBasis l :=
    (congrFun (UnitAddTorus.coe_mFourierBasis (d := Fin d)) l).symm
  rw [h1, h2, ← UnitAddTorus.mFourierBasis_repr (UnitAddTorus.mFourierBasis l) k,
    UnitAddTorus.mFourierBasis.repr_self, lp.single_apply, Pi.single_apply]
  exact if_congr eq_comm rfl rfl

/-- The `k`-th Fourier coefficient of `trigPolyCont d M c` equals `c k` when
`k ∈ multiIndexBox d M` and `0` otherwise. -/
theorem mFourierCoeff_trigPolyCont (d M : ℕ) (c : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) :
    UnitAddTorus.mFourierCoeff (trigPolyCont d M c) k =
      if k ∈ multiIndexBox d M then c k else 0 := by
  classical
  rw [UnitAddTorus.mFourierCoeff_eq_integral (trigPolyCont d M c) k (fun _ ↦ 0)]
  let box : Set (Fin d → ℝ) := {x : Fin d → ℝ | ∀ i, x i ∈ Set.Ioc 0 (0 + 1)}
  let boxIcc : Set (Fin d → ℝ) := Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1
  have hbox_sub : box ⊆ boxIcc := by
    intro x hx i _
    simpa using Set.Ioc_subset_Icc_self (hx i)
  have hbox_compact : IsCompact boxIcc :=
    isCompact_univ_pi fun _ ↦ isCompact_Icc
  have hint_term : ∀ l : Fin d → ℤ,
      MeasureTheory.IntegrableOn (fun x : Fin d → ℝ ↦
        c l • (UnitAddTorus.mFourier (-k) (fun i ↦ x i) •
          UnitAddTorus.mFourier l (fun i ↦ x i))) box := by
    intro l
    have hcont : Continuous (fun x : Fin d → ℝ ↦
        c l • (UnitAddTorus.mFourier (-k) (fun i ↦ x i) •
          UnitAddTorus.mFourier l (fun i ↦ x i))) := by fun_prop
    exact (hcont.continuousOn.integrableOn_compact hbox_compact).mono_set hbox_sub
  have hint_finset : ∀ s : Finset (Fin d → ℤ),
      MeasureTheory.IntegrableOn (fun x : Fin d → ℝ ↦ ∑ l ∈ s,
        c l • (UnitAddTorus.mFourier (-k) (fun i ↦ x i) •
          UnitAddTorus.mFourier l (fun i ↦ x i))) box := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert b s hb ihs =>
      simp_rw [Finset.sum_insert hb]
      exact (hint_term b).add ihs
  have hfun : (fun x : Fin d → ℝ ↦
      UnitAddTorus.mFourier (-k) (fun i ↦ x i) • trigPolyCont d M c (fun i ↦ x i)) =
      fun x ↦ ∑ l ∈ multiIndexBox d M,
        c l • (UnitAddTorus.mFourier (-k) (fun i ↦ x i) •
          UnitAddTorus.mFourier l (fun i ↦ x i)) := by
    ext x
    simp only [trigPolyCont, ContinuousMap.coe_sum, Finset.sum_apply, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hint : ∀ s : Finset (Fin d → ℤ),
      (∫ x : Fin d → ℝ in box, ∑ l ∈ s,
        c l • (UnitAddTorus.mFourier (-k) (fun i ↦ x i) •
          UnitAddTorus.mFourier l (fun i ↦ x i))) =
      ∑ l ∈ s, c l • UnitAddTorus.mFourierCoeff (UnitAddTorus.mFourier l) k := by
    intro s
    induction s using Finset.induction with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      rw [MeasureTheory.integral_add (hint_term a) (hint_finset s), MeasureTheory.integral_smul, ih,
        UnitAddTorus.mFourierCoeff_eq_integral (UnitAddTorus.mFourier a) k (fun _ ↦ 0)]
  change (∫ x : Fin d → ℝ in box,
      UnitAddTorus.mFourier (-k) (fun i ↦ x i) • trigPolyCont d M c (fun i ↦ x i)) = _
  rw [hfun, hint]
  simp_rw [mFourierCoeff_mFourier, smul_eq_mul, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_ite_eq']

end TrigPolyDefs

/-! ### Nonequispaced Fourier matrix and exact trigonometric polynomial reconstruction -/

section ExactReconstruction

/-- Nonequispaced Fourier matrix `A = (exp (2 * π * i * ⟨k, x_j⟩))_{j, k}` of size
`N × |multiIndexBox d M|`. -/
noncomputable def nfftMatrix (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) {k : Fin d → ℤ // k ∈ multiIndexBox d M} ℂ :=
  Matrix.of fun j k ↦ fourierExp k.1 (x j)

/-- Definitional formula for `nfftMatrix`. -/
theorem nfftMatrix_def (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    nfftMatrix d M N x = Matrix.of fun j k ↦ fourierExp k.1 (x j) :=
  rfl

/-- Entrywise evaluation of `nfftMatrix`. -/
@[simp]
theorem nfftMatrix_apply (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (j : Fin N) (k : {k : Fin d → ℤ // k ∈ multiIndexBox d M}) :
    nfftMatrix d M N x j k = fourierExp k.1 (x j) :=
  rfl

/-- Density compensation weights `w` satisfy the doubled-grid exactness condition at nodes `x`
for degree `M` if `∑ j, w j * fourierExp k (x j) = δ_{0, k}` for all
`k ∈ multiIndexBox d (2 * M)`. -/
def IsDoubleExactWeights {d : ℕ} (M : ℕ) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℂ) : Prop :=
  ∀ k ∈ multiIndexBox d (2 * M), ∑ j : Fin N, w j * fourierExp k (x j) = if k = 0 then 1 else 0

/-- Definitional unfolding of `IsDoubleExactWeights`. -/
theorem isDoubleExactWeights_def {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    IsDoubleExactWeights M x w ↔
      ∀ k ∈ multiIndexBox d (2 * M),
        ∑ j : Fin N, w j * fourierExp k (x j) = if k = 0 then 1 else 0 :=
  Iff.rfl

/-- Simplification characterization of `IsDoubleExactWeights`. -/
@[simp, grind =]
theorem isDoubleExactWeights_iff {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    IsDoubleExactWeights M x w ↔
      ∀ k ∈ multiIndexBox d (2 * M),
        ∑ j : Fin N, w j * fourierExp k (x j) = if k = 0 then 1 else 0 :=
  Iff.rfl

/-- Density compensation weights `w` satisfy the difference-grid exactness condition at nodes `x`
for degree `M` if `∑ j, w j * fourierExp (l - k) (x j) = δ_{l, k}` for all
`k, l ∈ multiIndexBox d M`. -/
def IsDiffExactWeights {d : ℕ} (M : ℕ) {N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (w : Fin N → ℂ) : Prop :=
  ∀ k ∈ multiIndexBox d M, ∀ l ∈ multiIndexBox d M,
    ∑ j : Fin N, w j * fourierExp (l - k) (x j) = if l = k then 1 else 0

/-- Definitional unfolding of `IsDiffExactWeights`. -/
theorem isDiffExactWeights_def {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    IsDiffExactWeights M x w ↔
      ∀ k ∈ multiIndexBox d M, ∀ l ∈ multiIndexBox d M,
        ∑ j : Fin N, w j * fourierExp (l - k) (x j) = if l = k then 1 else 0 :=
  Iff.rfl

/-- Simplification characterization of `IsDiffExactWeights`. -/
@[simp, grind =]
theorem isDiffExactWeights_iff {d : ℕ} (M : ℕ) {N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    IsDiffExactWeights M x w ↔
      ∀ k ∈ multiIndexBox d M, ∀ l ∈ multiIndexBox d M,
        ∑ j : Fin N, w j * fourierExp (l - k) (x j) = if l = k then 1 else 0 :=
  Iff.rfl

/-- Doubled-grid exactness implies difference-grid exactness. -/
theorem IsDoubleExactWeights.isDiffExactWeights {d M N : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {w : Fin N → ℂ}
    (hw : IsDoubleExactWeights M x w) : IsDiffExactWeights M x w := by
  intro k hk l hl
  simpa [sub_eq_zero] using hw (l - k) (sub_mem_multiIndexBox_two_mul hl hk)

/-- Exact reconstruction of Fourier coefficients from difference-exact weights. -/
theorem exact_trig_poly_of_isDiffExactWeights {d M N : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)} {w : Fin N → ℂ}
    (hw : IsDiffExactWeights M x w) (fHat : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ)
    (hk : k ∈ multiIndexBox d M) :
    fHat k = ∑ j : Fin N, w j * trigPoly d M fHat (x j) * fourierExp (-k) (x j) := by
  classical
  simp_rw [trigPoly_def, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  have hterm : ∀ l ∈ multiIndexBox d M,
      (∑ j : Fin N, w j * (fHat l * fourierExp l (x j)) * fourierExp (-k) (x j)) =
        fHat l * (if l = k then 1 else 0) := by
    intro l hl
    have hmul : (∑ j : Fin N, w j * (fHat l * fourierExp l (x j)) * fourierExp (-k) (x j)) =
        fHat l * ∑ j : Fin N, w j * fourierExp (l - k) (x j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [sub_eq_add_neg, fourierExp_add]
      ring
    rw [hmul, hw k hk l hl]
  rw [Finset.sum_congr rfl hterm]
  simp [hk]

/-- Difference-grid exactness is equivalent to exact Fourier coefficient reconstruction for all
trigonometric polynomials of degree `M`. -/
theorem isDiffExactWeights_iff_forall_trigPoly {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    IsDiffExactWeights M x w ↔
      ∀ (fHat : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ), k ∈ multiIndexBox d M →
        fHat k = ∑ j : Fin N, w j * trigPoly d M fHat (x j) * fourierExp (-k) (x j) := by
  classical
  refine ⟨fun hw fHat k hk ↦ exact_trig_poly_of_isDiffExactWeights hw fHat k hk,
    fun hrec k hk l hl ↦ ?_⟩
  let fHat : (Fin d → ℤ) → ℂ := fun m ↦ if m = l then 1 else 0
  have hval := hrec fHat k hk
  have hpoly : ∀ j : Fin N, trigPoly d M fHat (x j) = fourierExp l (x j) := by
    intro j
    simp [trigPoly_def, fHat, hl]
  simp_rw [hpoly] at hval
  have hsum : (∑ j : Fin N, w j * fourierExp l (x j) * fourierExp (-k) (x j)) =
      ∑ j : Fin N, w j * fourierExp (l - k) (x j) := by
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [sub_eq_add_neg, fourierExp_add, mul_assoc]
  rw [hsum] at hval
  simpa [fHat, eq_comm] using hval.symm

/-- Exact reconstruction of Fourier coefficients of any trigonometric polynomial of degree `M`
using doubled-grid density compensation weights. -/
theorem exact_trig_poly {d M N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℂ} (hw : IsDoubleExactWeights M x w)
    (fHat : (Fin d → ℤ) → ℂ) (k : Fin d → ℤ) (hk : k ∈ multiIndexBox d M) :
    fHat k = ∑ j : Fin N, w j * trigPoly d M fHat (x j) * fourierExp (-k) (x j) :=
  exact_trig_poly_of_isDiffExactWeights hw.isDiffExactWeights fHat k hk

/-- Matrix-vector form of exact trigonometric polynomial reconstruction:
`\hat{f} = Aᴴ * diagonal w *ᵥ f`. -/
theorem exact_trig_poly_mulVec {d M N : ℕ} {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {w : Fin N → ℂ} (hw : IsDoubleExactWeights M x w) (fHat : (Fin d → ℤ) → ℂ) :
    (fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d M} ↦ fHat k.1) =
      ((nfftMatrix d M N x)ᴴ * Matrix.diagonal w) *ᵥ (fun j ↦ trigPoly d M fHat (x j)) := by
  ext k
  rw [exact_trig_poly hw fHat k.1 k.2]
  simp only [Matrix.mulVec, dotProduct, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
    nfftMatrix_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [← starRingEnd_apply, ← fourierExp_neg]
  ring

/-- Matrix-transpose characterization of doubled-grid exactness:
`IsDoubleExactWeights M x w ↔ (nfftMatrix d (2 * M) N x)ᵀ *ᵥ w = e₀`. -/
theorem isDoubleExactWeights_iff_transpose_mulVec {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    IsDoubleExactWeights M x w ↔
      (nfftMatrix d (2 * M) N x)ᵀ *ᵥ w =
        fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} ↦ if k.1 = 0 then 1 else 0 := by
  rw [isDoubleExactWeights_iff, funext_iff, Subtype.forall]
  refine forall₂_congr fun k hk ↦ ?_
  simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, nfftMatrix_apply,
    mul_comm (fourierExp k _)]

/-- Matrix characterization of difference-grid exactness:
`IsDiffExactWeights M x w ↔ Aᴴ * Matrix.diagonal w * A = 1`. -/
theorem isDiffExactWeights_iff_conjTranspose_mul_diagonal_mul {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    IsDiffExactWeights M x w ↔
      (nfftMatrix d M N x)ᴴ * Matrix.diagonal w * nfftMatrix d M N x = 1 := by
  classical
  rw [isDiffExactWeights_iff]
  refine ⟨fun h ↦ Matrix.ext fun k l ↦ ?_, fun h k hk l hl ↦ ?_⟩
  · have hkl := h k.1 k.2 l.1 l.2
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, nfftMatrix_apply,
      Matrix.one_apply, Subtype.ext_iff, eq_comm (a := k.1)]
    convert hkl using 2 with j
    rw [← starRingEnd_apply, ← fourierExp_neg, sub_eq_add_neg, fourierExp_add]
    ring
  · have hkl := congrFun (congrFun h ⟨k, hk⟩) ⟨l, hl⟩
    rw [Matrix.mul_apply] at hkl
    simp only [Matrix.mul_diagonal, Matrix.conjTranspose_apply, nfftMatrix_apply,
      Matrix.one_apply, Subtype.ext_iff, eq_comm (a := k)] at hkl
    convert hkl using 2 with j
    rw [← starRingEnd_apply, ← fourierExp_neg, sub_eq_add_neg, fourierExp_add]
    ring

end ExactReconstruction

/-! ### Normal equations of second and first kind -/

section NormalEquations

/-- Solutions of the second-kind normal equations `A₂ᵀ * \overline{A₂} *ᵥ v = e₀`,
`w = \overline{A₂} *ᵥ v` satisfy the doubled-grid exactness condition. -/
theorem isDoubleExactWeights_of_secondKindNormal {d M N : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {v : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} → ℂ} {w : Fin N → ℂ}
    (hv : ((nfftMatrix d (2 * M) N x)ᵀ *
        (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ)) *ᵥ v =
      fun k ↦ if k.1 = 0 then 1 else 0)
    (hw : (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *ᵥ v = w) :
    IsDoubleExactWeights M x w := by
  rw [isDoubleExactWeights_iff_transpose_mulVec, ← hw, Matrix.mulVec_mulVec]
  exact hv

/-- Pythagorean squared-norm decomposition for solutions `w₀ = \overline{A₂} *ᵥ v` of the
second-kind normal equations relative to any doubled-grid exact weights `w`. -/
theorem norm_sq_eq_of_secondKindNormal {d M N : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {v : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} → ℂ} {w₀ w : Fin N → ℂ}
    (hv : ((nfftMatrix d (2 * M) N x)ᵀ *
        (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ)) *ᵥ v =
      fun k ↦ if k.1 = 0 then 1 else 0)
    (hw₀ : (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *ᵥ v = w₀)
    (hw : IsDoubleExactWeights M x w) :
    ∑ j : Fin N, ‖w j‖ ^ 2 = ∑ j : Fin N, ‖w₀ j‖ ^ 2 + ∑ j : Fin N, ‖w j - w₀ j‖ ^ 2 := by
  let A := nfftMatrix d (2 * M) N x
  have hw₀_exact : IsDoubleExactWeights M x w₀ :=
    isDoubleExactWeights_of_secondKindNormal hv hw₀
  have hT₀ : Aᵀ *ᵥ w₀ = fun k ↦ if k.1 = 0 then 1 else 0 :=
    (isDoubleExactWeights_iff_transpose_mulVec x w₀).mp hw₀_exact
  have hT : Aᵀ *ᵥ w = fun k ↦ if k.1 = 0 then 1 else 0 :=
    (isDoubleExactWeights_iff_transpose_mulVec x w).mp hw
  have horth : ∑ j : Fin N, starRingEnd ℂ (w₀ j) * (w j - w₀ j) = 0 := by
    have hconj : ∀ j : Fin N, starRingEnd ℂ (w₀ j) = ∑ k, A j k * starRingEnd ℂ (v k) := by
      intro j
      rw [← hw₀]
      dsimp only [A]
      simp only [Matrix.mulVec, dotProduct, Matrix.map_apply, map_sum, map_mul,
        RingHomCompTriple.comp_apply, RingHom.id_apply, mul_comm]
    simp_rw [hconj, Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    have hdiff : (∑ j : Fin N, A j k * starRingEnd ℂ (v k) * (w j - w₀ j)) =
        starRingEnd ℂ (v k) * ((Aᵀ *ᵥ w) k - (Aᵀ *ᵥ w₀) k) := by
      simp only [Matrix.mulVec, dotProduct, Matrix.transpose_apply, Finset.mul_sum,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hdiff, hT, hT₀, sub_self, mul_zero]
  have hsplit : ∀ j : Fin N, ‖w j‖ ^ 2 =
      ‖w₀ j‖ ^ 2 + 2 * Complex.re (starRingEnd ℂ (w₀ j) * (w j - w₀ j)) + ‖w j - w₀ j‖ ^ 2 := by
    intro j
    have heq : w j = w₀ j + (w j - w₀ j) := (add_sub_cancel (w₀ j) (w j)).symm
    conv_lhs => rw [heq]
    simp_rw [← Complex.normSq_eq_norm_sq, Complex.normSq_add]
    have hre : (w₀ j * starRingEnd ℂ (w j - w₀ j)).re =
        (starRingEnd ℂ (w₀ j) * (w j - w₀ j)).re := by
      rw [← Complex.conj_re (w₀ j * starRingEnd ℂ (w j - w₀ j))]
      simp [mul_comm]
    rw [hre]
    ring
  simp_rw [hsplit, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum, horth]
  simp

/-- Minimum Euclidean norm property of the second-kind normal equation solution among all
doubled-grid exact weights. -/
theorem norm_sq_le_of_secondKindNormal {d M N : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {v : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} → ℂ} {w₀ w : Fin N → ℂ}
    (hv : ((nfftMatrix d (2 * M) N x)ᵀ *
        (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ)) *ᵥ v =
      fun k ↦ if k.1 = 0 then 1 else 0)
    (hw₀ : (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *ᵥ v = w₀)
    (hw : IsDoubleExactWeights M x w) :
    ∑ j : Fin N, ‖w₀ j‖ ^ 2 ≤ ∑ j : Fin N, ‖w j‖ ^ 2 := by
  rw [norm_sq_eq_of_secondKindNormal hv hw₀ hw]
  exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- Uniqueness of the minimum-norm doubled-grid exact weights produced by the second-kind
normal equations. -/
theorem eq_of_secondKindNormal_of_norm_sq_eq {d M N : ℕ}
    {x : Fin N → EuclideanSpace ℝ (Fin d)}
    {v : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} → ℂ} {w₀ w : Fin N → ℂ}
    (hv : ((nfftMatrix d (2 * M) N x)ᵀ *
        (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ)) *ᵥ v =
      fun k ↦ if k.1 = 0 then 1 else 0)
    (hw₀ : (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *ᵥ v = w₀)
    (hw : IsDoubleExactWeights M x w)
    (hnorm : ∑ j : Fin N, ‖w j‖ ^ 2 = ∑ j : Fin N, ‖w₀ j‖ ^ 2) :
    w = w₀ := by
  have hsq := norm_sq_eq_of_secondKindNormal hv hw₀ hw
  rw [hnorm] at hsq
  have hzero : ∑ j : Fin N, ‖w j - w₀ j‖ ^ 2 = 0 := by linarith
  rw [Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ sq_nonneg _] at hzero
  ext j
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp (hzero j (Finset.mem_univ j))))

/-- Existence and uniqueness of the solution to the second-kind normal equations when
`Matrix.vecMulLinear (nfftMatrix d (2 * M) N x)ᵀ` is injective. -/
theorem existsUnique_secondKindNormal_of_vecMul_transpose_injective {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (Matrix.vecMulLinear (nfftMatrix d (2 * M) N x)ᵀ)) :
    ∃! v : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} → ℂ,
      ((nfftMatrix d (2 * M) N x)ᵀ *
          (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ)) *ᵥ v =
        fun k ↦ if k.1 = 0 then 1 else 0 := by
  classical
  let B := (nfftMatrix d (2 * M) N x)ᵀ
  have hB : B * Bᴴ =
      (nfftMatrix d (2 * M) N x)ᵀ * (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) :=
    rfl
  have hunit : IsUnit (B * Bᴴ) :=
    (Matrix.isUnit_self_mul_conjTranspose_iff_vecMul_injective B).mpr hinj
  have hdet : IsUnit (B * Bᴴ).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [← hB]
  refine ⟨(B * Bᴴ)⁻¹ *ᵥ (fun k ↦ if k.1 = 0 then 1 else 0), ?_, fun v hv ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← hv, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

/-- Existence and uniqueness of the solution to the second-kind normal equations when
`Matrix.mulVecLin (nfftMatrix d (2 * M) N x)` is injective. -/
theorem existsUnique_secondKindNormal_of_mulVec_injective {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (Matrix.mulVecLin (nfftMatrix d (2 * M) N x))) :
    ∃! v : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} → ℂ,
      ((nfftMatrix d (2 * M) N x)ᵀ *
          (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ)) *ᵥ v =
        fun k ↦ if k.1 = 0 then 1 else 0 := by
  refine existsUnique_secondKindNormal_of_vecMul_transpose_injective x fun u₁ u₂ hu ↦ hinj ?_
  ext j
  simpa [Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using
    congrFun hu j

/-- Equivalence between the first-kind normal equations
`\overline{A₂} * A₂ᵀ *ᵥ w = \overline{A₂} *ᵥ e₀` and the Euclidean least-squares problem for
`A₂ᵀ *ᵥ w ≈ e₀`. -/
theorem firstKindNormal_iff_isLeastSquaresSol {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    ((nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *
        (nfftMatrix d (2 * M) N x)ᵀ) *ᵥ w =
      (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *ᵥ
        (fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} ↦ if k.1 = 0 then 1 else 0) ↔
      (nfftMatrix d (2 * M) N x)ᵀ.IsLeastSquaresSol
        (WithLp.toLp 2 fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} ↦
          if k.1 = 0 then 1 else 0)
        (WithLp.toLp 2 w) := by
  have hconj : ((nfftMatrix d (2 * M) N x)ᵀ)ᴴ =
      (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) := by
    ext j k
    rfl
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, hconj]

/-- Existence and uniqueness of the solution to the first-kind normal equations when
`Matrix.vecMulLinear (nfftMatrix d (2 * M) N x)` is injective. -/
theorem existsUnique_firstKindNormal_of_vecMul_injective {d M N : ℕ}
    (x : Fin N → EuclideanSpace ℝ (Fin d))
    (hinj : Function.Injective (Matrix.vecMulLinear (nfftMatrix d (2 * M) N x))) :
    ∃! w : Fin N → ℂ,
      ((nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *
          (nfftMatrix d (2 * M) N x)ᵀ) *ᵥ w =
        (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) *ᵥ
          (fun k : {k : Fin d → ℤ // k ∈ multiIndexBox d (2 * M)} ↦ if k.1 = 0 then 1 else 0) := by
  classical
  let B := (nfftMatrix d (2 * M) N x)ᵀ
  have hB : Bᴴ * B =
      (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) * (nfftMatrix d (2 * M) N x)ᵀ :=
    rfl
  have hBconj : Bᴴ = (nfftMatrix d (2 * M) N x).map (starRingEnd ℂ) := rfl
  have hmulInj : Function.Injective B.mulVec := by
    intro w₁ w₂ hw
    refine hinj ?_
    ext k
    simpa [B, Matrix.vecMulLinear_apply, Matrix.vecMul, Matrix.mulVec, dotProduct, mul_comm] using
      congrFun hw k
  have hunit : IsUnit (Bᴴ * B) :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective B).mpr hmulInj
  have hdet : IsUnit (Bᴴ * B).det := (Matrix.isUnit_iff_isUnit_det _).mp hunit
  rw [← hB, ← hBconj]
  refine ⟨(Bᴴ * B)⁻¹ *ᵥ (Bᴴ *ᵥ fun k ↦ if k.1 = 0 then 1 else 0), ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]
  · rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

end NormalEquations

/-! ### Frobenius norm minimization scheme -/

section FrobeniusScheme

/-- System matrix `S` for the Frobenius norm minimization problem `‖Aᴴ * diagonal w * A - 1‖_F`,
with entries `S_{j, s} = ‖(A * Aᴴ)_{j, s}‖ ^ 2`. -/
noncomputable def wcfSystemMatrix (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    Matrix (Fin N) (Fin N) ℂ :=
  Matrix.of fun j s ↦ ((‖((nfftMatrix d M N x) * (nfftMatrix d M N x)ᴴ) j s‖ ^ 2 : ℝ) : ℂ)

/-- Definitional formula for `wcfSystemMatrix`. -/
theorem wcfSystemMatrix_def (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d)) :
    wcfSystemMatrix d M N x =
      Matrix.of fun j s ↦
        ((‖((nfftMatrix d M N x) * (nfftMatrix d M N x)ᴴ) j s‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `wcfSystemMatrix`. -/
@[simp]
theorem wcfSystemMatrix_apply (d M N : ℕ) (x : Fin N → EuclideanSpace ℝ (Fin d))
    (j s : Fin N) :
    wcfSystemMatrix d M N x j s =
      ((‖((nfftMatrix d M N x) * (nfftMatrix d M N x)ᴴ) j s‖ ^ 2 : ℝ) : ℂ) :=
  rfl

/-- Right-hand side vector `b = (M ^ d, ..., M ^ d)` for the Frobenius minimization system. -/
noncomputable def wcfRhs (d M N : ℕ) : Fin N → ℂ :=
  fun _ ↦ ((M ^ d : ℕ) : ℂ)

/-- Definitional formula for `wcfRhs`. -/
theorem wcfRhs_def (d M N : ℕ) :
    wcfRhs d M N = fun _ ↦ ((M ^ d : ℕ) : ℂ) :=
  rfl

/-- Entrywise evaluation of `wcfRhs`. -/
@[simp]
theorem wcfRhs_apply (d M N : ℕ) (j : Fin N) :
    wcfRhs d M N j = ((M ^ d : ℕ) : ℂ) :=
  rfl

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_norm_sq {m n : Type*} [Fintype m] [Fintype n] (M : Matrix m n ℂ) :
    ‖M‖ ^ 2 = ∑ i, ∑ j, ‖M i j‖ ^ 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
  norm_num

open scoped Matrix.Norms.Frobenius in
private lemma frobenius_add_sq {m n : Type*} [Fintype m] [Fintype n] (X Y : Matrix m n ℂ) :
    ‖X + Y‖ ^ 2 =
      ‖X‖ ^ 2 + 2 * Complex.re (∑ i, ∑ j, X i j * starRingEnd ℂ (Y i j)) + ‖Y‖ ^ 2 := by
  rw [frobenius_norm_sq, frobenius_norm_sq, frobenius_norm_sq]
  have hentry : ∀ i j, ‖(X + Y) i j‖ ^ 2 =
      ‖X i j‖ ^ 2 + 2 * Complex.re (X i j * starRingEnd ℂ (Y i j)) + ‖Y i j‖ ^ 2 := by
    intro i j
    rw [Matrix.add_apply, ← Complex.normSq_eq_norm_sq, Complex.normSq_add,
      Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq]
    ring
  simp_rw [hentry, Finset.sum_add_distrib, ← Finset.mul_sum, ← Complex.re_sum]

private lemma mul_conjTranspose_entry_symm {m n : Type*} [Fintype n] (A : Matrix m n ℂ)
    (j s : m) :
    (A * Aᴴ) s j = starRingEnd ℂ ((A * Aᴴ) j s) := by
  have hh := congrFun (congrFun ((Matrix.conjTranspose_mul A Aᴴ).trans
    (by rw [Matrix.conjTranspose_conjTranspose])) s) j
  simpa [Matrix.conjTranspose_apply] using hh.symm

private lemma wcfSystemMatrix_symm {d M N : ℕ} (x : Fin N → EuclideanSpace ℝ (Fin d))
    (j s : Fin N) :
    wcfSystemMatrix d M N x j s = wcfSystemMatrix d M N x s j := by
  let A := nfftMatrix d M N x
  simp only [wcfSystemMatrix_apply]
  change ((‖(A * Aᴴ) j s‖ ^ 2 : ℝ) : ℂ) = ((‖(A * Aᴴ) s j‖ ^ 2 : ℝ) : ℂ)
  rw [mul_conjTranspose_entry_symm A j s, Complex.norm_conj]

open scoped Matrix.Norms.Frobenius in
/-- Exact quadratic expansion of `‖Aᴴ * diagonal (w₀ + h) * A - 1‖_F ^ 2` around `w₀` when
`M` is even. -/
theorem frobenius_norm_sub_one_sq_add {d M N : ℕ} (hM : Even M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w₀ h : Fin N → ℂ) :
    ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal (w₀ + h) * nfftMatrix d M N x - 1‖ ^ 2 =
      ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal w₀ * nfftMatrix d M N x - 1‖ ^ 2 +
        2 * Complex.re (∑ j : Fin N,
          (wcfSystemMatrix d M N x *ᵥ w₀ - wcfRhs d M N) j * starRingEnd ℂ (h j)) +
        ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal h * nfftMatrix d M N x‖ ^ 2 := by
  classical
  let A := nfftMatrix d M N x
  let B : (Fin N → ℂ) → Matrix {k : Fin d → ℤ // k ∈ multiIndexBox d M}
      {k : Fin d → ℤ // k ∈ multiIndexBox d M} ℂ :=
    fun u ↦ Aᴴ * Matrix.diagonal u * A
  have hsplit : B (w₀ + h) - 1 = (B w₀ - 1) + B h := by
    dsimp only [B]
    have hdiag : Matrix.diagonal (w₀ + h) = Matrix.diagonal w₀ + Matrix.diagonal h := by
      ext j s
      rcases eq_or_ne j s with rfl | hjs
      · simp
      · simp [hjs]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul]
    abel
  rw [hsplit, frobenius_add_sq]
  have hB : ∀ u k l, B u k l = ∑ j : Fin N, starRingEnd ℂ (A j k) * u j * A j l := by
    intro u k l
    dsimp only [B]
    rw [Matrix.mul_apply]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [Matrix.mul_diagonal, Matrix.conjTranspose_apply, starRingEnd_apply]
  have hBconj : ∀ u k l, starRingEnd ℂ (B u k l) =
      ∑ s : Fin N, A s k * starRingEnd ℂ (u s) * Aᴴ l s := by
    intro u k l
    rw [hB, map_sum]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [map_mul, map_mul, Complex.conj_conj, Matrix.conjTranspose_apply, starRingEnd_apply,
      starRingEnd_apply]
  have hquad : (∑ k, ∑ l, B w₀ k l * starRingEnd ℂ (B h k l)) =
      ∑ s : Fin N, (wcfSystemMatrix d M N x *ᵥ w₀) s * starRingEnd ℂ (h s) := by
    have hB₀ := hB w₀
    have hBh := hBconj h
    simp_rw [hB₀, hBh]
    have hswap : (∑ k, ∑ l,
        (∑ j : Fin N, starRingEnd ℂ (A j k) * w₀ j * A j l) *
          (∑ s : Fin N, A s k * starRingEnd ℂ (h s) * Aᴴ l s)) =
        ∑ j : Fin N, ∑ s : Fin N,
          w₀ j * starRingEnd ℂ (h s) * ((A * Aᴴ) s j * (A * Aᴴ) j s) := by
      simp_rw [Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      have h1 : ∀ l, (∑ k, ∑ j : Fin N, ∑ s : Fin N,
          starRingEnd ℂ (A j k) * w₀ j * A j l * (A s k * starRingEnd ℂ (h s) * Aᴴ l s)) =
          ∑ j : Fin N, ∑ k, ∑ s : Fin N,
          starRingEnd ℂ (A j k) * w₀ j * A j l * (A s k * starRingEnd ℂ (h s) * Aᴴ l s) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [h1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [Finset.sum_comm]
      have h2 : ∀ k, (∑ l, ∑ s : Fin N,
          starRingEnd ℂ (A j k) * w₀ j * A j l * (A s k * starRingEnd ℂ (h s) * Aᴴ l s)) =
          ∑ s : Fin N, ∑ l,
          starRingEnd ℂ (A j k) * w₀ j * A j l * (A s k * starRingEnd ℂ (h s) * Aᴴ l s) :=
        fun _ ↦ Finset.sum_comm
      simp_rw [h2]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ ?_
      rw [mul_comm ((A * Aᴴ) s j)]
      simp only [Matrix.mul_apply, Finset.sum_mul, Finset.mul_sum, Matrix.conjTranspose_apply,
        starRingEnd_apply]
      refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    rw [hswap]
    have hS : ∀ j s : Fin N, (A * Aᴴ) s j * (A * Aᴴ) j s = wcfSystemMatrix d M N x s j := by
      intro j s
      rw [wcfSystemMatrix_symm, wcfSystemMatrix_apply]
      dsimp only [A]
      rw [mul_conjTranspose_entry_symm (nfftMatrix d M N x) j s, RCLike.conj_mul]
      exact Complex.ext (by simp) (by simp)
    simp_rw [hS]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp only [Matrix.mulVec, dotProduct, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hlin : (∑ k, ∑ l, (1 : Matrix {k : Fin d → ℤ // k ∈ multiIndexBox d M}
      {k : Fin d → ℤ // k ∈ multiIndexBox d M} ℂ) k l * starRingEnd ℂ (B h k l)) =
      ∑ j : Fin N, wcfRhs d M N j * starRingEnd ℂ (h j) := by
    have hdiag : ∀ k, (∑ l, (1 : Matrix {k : Fin d → ℤ // k ∈ multiIndexBox d M}
        {k : Fin d → ℤ // k ∈ multiIndexBox d M} ℂ) k l * starRingEnd ℂ (B h k l)) =
        starRingEnd ℂ (B h k k) := by
      intro k
      simp [Matrix.one_apply]
    simp_rw [hdiag, hBconj]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have hunit : ∀ k : {k : Fin d → ℤ // k ∈ multiIndexBox d M}, A j k * Aᴴ k j = 1 := by
      intro k
      simp only [A, nfftMatrix_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        RCLike.mul_conj, norm_fourierExp]
      norm_num
    have hterm : (∑ k : {k : Fin d → ℤ // k ∈ multiIndexBox d M},
        A j k * starRingEnd ℂ (h j) * Aᴴ k j) =
        (∑ k : {k : Fin d → ℤ // k ∈ multiIndexBox d M}, A j k * Aᴴ k j) *
          starRingEnd ℂ (h j) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      ring
    rw [hterm]
    simp_rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_multiIndexBox hM, nsmul_eq_mul, mul_one, wcfRhs_apply]
  have hcross : (∑ k, ∑ l, (B w₀ - 1) k l * starRingEnd ℂ (B h k l)) =
      ∑ j : Fin N, (wcfSystemMatrix d M N x *ᵥ w₀ - wcfRhs d M N) j * starRingEnd ℂ (h j) := by
    simp_rw [Matrix.sub_apply, sub_mul, Finset.sum_sub_distrib, hquad, hlin,
      Pi.sub_apply, sub_mul, ← Finset.sum_sub_distrib]
  rw [hcross]

open scoped Matrix.Norms.Frobenius in
/-- When `wcfSystemMatrix d M N x *ᵥ w₀ = wcfRhs d M N` and `M` is even, the Frobenius objective
splits orthogonally around `w₀`. -/
theorem frobenius_norm_sub_one_sq_add_of_wcfSystem {d M N : ℕ} (hM : Even M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) {w₀ : Fin N → ℂ}
    (hw₀ : wcfSystemMatrix d M N x *ᵥ w₀ = wcfRhs d M N) (h : Fin N → ℂ) :
    ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal (w₀ + h) * nfftMatrix d M N x - 1‖ ^ 2 =
      ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal w₀ * nfftMatrix d M N x - 1‖ ^ 2 +
        ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal h * nfftMatrix d M N x‖ ^ 2 := by
  rw [frobenius_norm_sub_one_sq_add hM x w₀ h, hw₀, sub_self]
  simp

open scoped Matrix.Norms.Frobenius in
/-- For even `M`, `w` minimizes `u ↦ ‖Aᴴ * Matrix.diagonal u * A - 1‖_F ^ 2` if and only if
`wcfSystemMatrix d M N x *ᵥ w = wcfRhs d M N`. -/
theorem isMin_frobenius_iff_wcfSystem {d M N : ℕ} (hM : Even M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (w : Fin N → ℂ) :
    (∀ u : Fin N → ℂ,
      ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal w * nfftMatrix d M N x - 1‖ ^ 2 ≤
        ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal u * nfftMatrix d M N x - 1‖ ^ 2) ↔
      wcfSystemMatrix d M N x *ᵥ w = wcfRhs d M N := by
  refine ⟨fun hmin ↦ ?_, fun hw u ↦ ?_⟩
  · by_contra hne
    set r : Fin N → ℂ := wcfSystemMatrix d M N x *ᵥ w - wcfRhs d M N
    have hr_ne : r ≠ 0 := sub_ne_zero.mpr hne
    set D : ℝ := ∑ j : Fin N, ‖r j‖ ^ 2
    have hD_pos : 0 < D := by
      rw [Finset.sum_pos_iff_of_nonneg fun j _ ↦ sq_nonneg _]
      obtain ⟨j, hj⟩ := Function.ne_iff.mp hr_ne
      exact ⟨j, Finset.mem_univ j, sq_pos_of_pos (norm_pos_iff.mpr hj)⟩
    set C : ℝ := ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal r * nfftMatrix d M N x‖ ^ 2
    have hC_nn : 0 ≤ C := sq_nonneg _
    set t : ℝ := D / (C + 1)
    have ht_pos : 0 < t := div_pos hD_pos (by positivity)
    let h : Fin N → ℂ := fun j ↦ (-(t : ℂ)) * r j
    have hquad := frobenius_norm_sub_one_sq_add hM x w h
    have hcross : Complex.re (∑ j : Fin N, r j * starRingEnd ℂ (h j)) = -(t * D) := by
      have hterm : ∀ j : Fin N, r j * starRingEnd ℂ (h j) = ((-(t * ‖r j‖ ^ 2) : ℝ) : ℂ) := by
        intro j
        simp only [h, map_mul, map_neg, Complex.conj_ofReal]
        have hmul : r j * (-(t : ℂ) * starRingEnd ℂ (r j)) =
            -(t : ℂ) * (r j * starRingEnd ℂ (r j)) := by ring
        rw [hmul, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        exact Complex.ext (by simp) (by simp)
      simp_rw [hterm, ← Complex.ofReal_sum, Complex.ofReal_re, Finset.sum_neg_distrib,
        ← Finset.mul_sum]
      rfl
    have hdiag : Matrix.diagonal h = (-(t : ℂ)) • Matrix.diagonal r := by
      ext j s
      rcases eq_or_ne j s with rfl | hjs
      · simp [h]
      · simp [hjs]
    have hquad_term : ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal h * nfftMatrix d M N x‖ ^ 2 =
        t ^ 2 * C := by
      have hmat : (nfftMatrix d M N x)ᴴ * Matrix.diagonal h * nfftMatrix d M N x =
          (-(t : ℂ)) • ((nfftMatrix d M N x)ᴴ * Matrix.diagonal r * nfftMatrix d M N x) := by
        rw [hdiag, Matrix.mul_smul, Matrix.smul_mul]
      rw [hmat, norm_smul, norm_neg, Complex.norm_real, Real.norm_of_nonneg ht_pos.le, mul_pow]
    have hle := hmin (w + h)
    rw [hquad, hcross, hquad_term] at hle
    have hneg : 2 * -(t * D) + t ^ 2 * C < 0 := by
      have hCt : t * C < D := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
        nlinarith
      nlinarith
    linarith
  · have hu : u = w + (u - w) := (add_sub_cancel w u).symm
    conv_rhs => rw [hu]
    rw [frobenius_norm_sub_one_sq_add_of_wcfSystem hM x hw (u - w)]
    exact le_add_of_nonneg_right (sq_nonneg _)

open scoped Matrix.Norms.Frobenius in
/-- When `M` is even and `(wcfSystemMatrix d M N x).det ≠ 0`, there exists a unique global
minimizer of `u ↦ ‖Aᴴ * Matrix.diagonal u * A - 1‖_F ^ 2`. -/
theorem existsUnique_isMin_frobenius_of_det_ne_zero {d M N : ℕ} (hM : Even M)
    (x : Fin N → EuclideanSpace ℝ (Fin d)) (hdet : (wcfSystemMatrix d M N x).det ≠ 0) :
    ∃! w : Fin N → ℂ,
      ∀ u : Fin N → ℂ,
        ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal w * nfftMatrix d M N x - 1‖ ^ 2 ≤
          ‖(nfftMatrix d M N x)ᴴ * Matrix.diagonal u * nfftMatrix d M N x - 1‖ ^ 2 := by
  simp_rw [isMin_frobenius_iff_wcfSystem hM x]
  have hunit : IsUnit (wcfSystemMatrix d M N x).det := ⟨Units.mk0 _ hdet, rfl⟩
  refine ⟨(wcfSystemMatrix d M N x)⁻¹ *ᵥ wcfRhs d M N, ?_, fun w hw ↦ ?_⟩
  · dsimp only
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hunit, Matrix.one_mulVec]
  · rw [← hw, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hunit, Matrix.one_mulVec]

open scoped Matrix.Norms.Frobenius in
/-- Canonical benchmark sanity check for the Frobenius minimization scheme on `d = 1`, `M = 2`,
and `N = 1` at node `x = 0`: `wcfSystemMatrix` is `4`, `wcfSystemMatrix.det ≠ 0`, and
`w = fun _ ↦ 1 / 2` is the unique global Frobenius minimizer. -/
theorem benchmark_wcfSystem_one_node :
    let x : Fin 1 → EuclideanSpace ℝ (Fin 1) := fun _ ↦ 0
    (wcfSystemMatrix 1 2 1 x).det ≠ 0 ∧
      ∀ u : Fin 1 → ℂ,
        ‖(nfftMatrix 1 2 1 x)ᴴ * Matrix.diagonal (fun _ ↦ (1 / 2 : ℂ)) *
            nfftMatrix 1 2 1 x - (1 : Matrix _ _ ℂ)‖ ^ 2 ≤
          ‖(nfftMatrix 1 2 1 x)ᴴ * Matrix.diagonal u *
            nfftMatrix 1 2 1 x - (1 : Matrix _ _ ℂ)‖ ^ 2 := by
  intro x
  have hgram : ((nfftMatrix 1 2 1 x) * (nfftMatrix 1 2 1 x)ᴴ) 0 0 = 2 := by
    rw [Matrix.mul_apply]
    have hunit : ∀ k : {k : Fin 1 → ℤ // k ∈ multiIndexBox 1 2},
        (nfftMatrix 1 2 1 x) 0 k * ((nfftMatrix 1 2 1 x)ᴴ) k 0 = 1 := by
      intro k
      simp only [nfftMatrix_apply, Matrix.conjTranspose_apply, ← starRingEnd_apply,
        RCLike.mul_conj, norm_fourierExp]
      norm_num
    simp_rw [hunit, Finset.sum_const, Finset.card_univ, Fintype.card_coe,
      card_multiIndexBox (by decide : Even 2)]
    norm_num
  have hS : wcfSystemMatrix 1 2 1 x 0 0 = 4 := by
    rw [wcfSystemMatrix_apply, hgram]
    norm_num
  have hdet : (wcfSystemMatrix 1 2 1 x).det ≠ 0 := by
    rw [Matrix.det_fin_one, hS]
    norm_num
  refine ⟨hdet, (isMin_frobenius_iff_wcfSystem (by decide : Even 2) x
    (fun _ ↦ (1 / 2 : ℂ))).mpr ?_⟩
  ext j
  fin_cases j
  simp only [Matrix.mulVec, dotProduct, Finset.univ_unique, Fin.default_eq_zero,
    Finset.sum_singleton, wcfSystemMatrix_apply, wcfRhs_apply]
  change ((‖(nfftMatrix 1 2 1 x * (nfftMatrix 1 2 1 x)ᴴ) 0 0‖ ^ 2 : ℝ) : ℂ) * (1 / 2) =
    ((2 ^ 1 : ℕ) : ℂ)
  rw [hgram]
  norm_num

end FrobeniusScheme

end Papers.arxiv_2304_00094
