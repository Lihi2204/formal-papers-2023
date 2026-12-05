module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziming Liu, Patrick Obin Sturm, Saketh
   Bharadwaj, Sam Silva, Max Tegmark, "Discovering New Interpretable Conservation Laws as Sparse
   Invariants", arXiv:2305.19525, https://arxiv.org/abs/2305.19525. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2305_19525.LotkaVolterra
public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Lotka–Volterra General Polynomial Degree Sweep

Formalizes the arbitrary-degree polynomial sweep (`n ≥ 1`, and `n = 1..6`) for the 3-species
Lotka–Volterra system `x' = x(y - z), y' = y(z - x), z' = z(x - y)` (Section 3.1, line 394;
Appendix A, lines 454–466; `fig/LV_sv_poly1.pdf`–`fig/LV_sv_poly6.pdf` of `arXiv:2305.19525`),
using standard Lean axioms.
-/

public section
namespace Papers.arxiv_2305_19525
open scoped InnerProductSpace Matrix
open MvPolynomial (X C pderiv eval aeval rename homogeneousComponent)

section PolynomialDerivation

/-- Polynomial directional derivative along the cyclic 3-species Lotka–Volterra vector field. -/
@[expose] noncomputable def lvPolyDeriv :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] MvPolynomial (Fin 3) ℝ where
  toFun P := X 0 * (X 1 - X 2) * pderiv 0 P + X 1 * (X 2 - X 0) * pderiv 1 P +
    X 2 * (X 0 - X 1) * pderiv 2 P
  map_add' P Q := by simp only [map_add, mul_add]; ring
  map_smul' c P := by simp only [Derivation.map_smul, RingHom.id_apply, mul_smul_comm, smul_add]

/-- Definitional expansion of `lvPolyDeriv`. -/
theorem lvPolyDeriv_apply (P : MvPolynomial (Fin 3) ℝ) : lvPolyDeriv P =
    X 0 * (X 1 - X 2) * pderiv 0 P + X 1 * (X 2 - X 0) * pderiv 1 P +
      X 2 * (X 0 - X 1) * pderiv 2 P := rfl
/-- `lvPolyDeriv` annihilates constants. -/
@[simp] theorem lvPolyDeriv_C (c : ℝ) : lvPolyDeriv (C c) = 0 := by simp [lvPolyDeriv_apply]
/-- `lvPolyDeriv` annihilates `1`. -/
@[simp] theorem lvPolyDeriv_one : lvPolyDeriv 1 = 0 := by rw [← MvPolynomial.C_1, lvPolyDeriv_C]
/-- Product rule for `lvPolyDeriv`. -/
theorem lvPolyDeriv_mul (P Q : MvPolynomial (Fin 3) ℝ) :
    lvPolyDeriv (P * Q) = P * lvPolyDeriv Q + Q * lvPolyDeriv P := by
  simp only [lvPolyDeriv_apply, MvPolynomial.pderiv_mul]; ring
/-- Power rule for `lvPolyDeriv`. -/
theorem lvPolyDeriv_pow (P : MvPolynomial (Fin 3) ℝ) (k : ℕ) :
    lvPolyDeriv (P ^ k) = (k : MvPolynomial (Fin 3) ℝ) * P ^ (k - 1) * lvPolyDeriv P := by
  simp only [lvPolyDeriv_apply, MvPolynomial.pderiv_pow]; ring

/-- Every trivariate polynomial `P` has gradient given by its formal partial derivatives. -/
theorem hasGradientAt_mvPolynomial_eval (P : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      eval y.ofLp P) (WithLp.toLp 2 fun i : Fin 3 ↦ eval x.ofLp (pderiv i P)) x := by
  have hf : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ eval y.ofLp P) (∑ i : Fin 3,
      eval x.ofLp (pderiv i P) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) i) x := by
    induction P using MvPolynomial.induction_on with
    | C a => simpa [MvPolynomial.pderiv_C] using hasFDerivAt_const a x
    | add _ _ hp hq => simpa only [map_add, add_smul, Finset.sum_add_distrib] using hp.fun_add hq
    | mul_X p j hp =>
      have hj : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y j)
          (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) x := by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j).hasFDerivAt (x := x)
        rwa [show ⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) j) = fun y ↦ y j from
          funext fun y ↦ PiLp.proj_apply _ _ j y] at h
      refine ((hp.fun_mul hj).congr_fderiv ?_).congr_of_eventuallyEq
        (Filter.Eventually.of_forall fun y ↦ by simp)
      ext v; simp only [add_apply, smul_apply, sum_apply, PiLp.proj_apply, smul_eq_mul,
        MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_apply, map_add, map_mul,
        MvPolynomial.eval_X, apply_ite (eval x.ofLp), map_zero, add_mul, Finset.sum_add_distrib,
        mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte, Finset.mul_sum]
      rw [add_comm]; congr 1; exact Finset.sum_congr rfl fun i _ ↦ by ring
  refine hasGradientAt_iff_hasFDerivAt.mpr (hf.congr_fderiv ?_)
  ext v; simp only [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, sum_apply, smul_apply,
    PiLp.proj_apply, RCLike.inner_apply, conj_trivial, smul_eq_mul]
  exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _

/-- Every trivariate polynomial `P` is differentiable on `EuclideanSpace ℝ (Fin 3)`. -/
theorem differentiableAt_mvPolynomial_eval (P : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    DifferentiableAt ℝ (fun y : EuclideanSpace ℝ (Fin 3) ↦ eval y.ofLp P) x :=
  (hasGradientAt_mvPolynomial_eval P x).differentiableAt
/-- Gradient formula for `y ↦ MvPolynomial.eval y.ofLp P`. -/
theorem gradient_mvPolynomial_eval (P : MvPolynomial (Fin 3) ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦ eval y.ofLp P) x =
      WithLp.toLp 2 fun i : Fin 3 ↦ eval x.ofLp (pderiv i P) :=
  (hasGradientAt_mvPolynomial_eval P x).gradient
/-- Bridge between analytic gradient projection along `lvField` and `lvPolyDeriv`. -/
theorem inner_gradient_mvPolynomial_eval_lvField (P : MvPolynomial (Fin 3) ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : inner ℝ (gradient (fun y : EuclideanSpace ℝ (Fin 3) ↦
      eval y.ofLp P) x) (lvField x) = eval x.ofLp (lvPolyDeriv P) := by
  rw [gradient_mvPolynomial_eval, PiLp.inner_apply, Fin.sum_univ_three]
  simp [RCLike.inner_apply, lvField_apply, lvPolyDeriv_apply]
/-- A polynomial `P` is conserved along `lvField` iff `lvPolyDeriv P = 0`. -/
theorem isConservedAlong_mvPolynomial_eval_iff (P : MvPolynomial (Fin 3) ℝ) :
    IsConservedAlong lvField (fun y ↦ eval y.ofLp P) ↔ lvPolyDeriv P = 0 := by
  simp only [isConservedAlong_def, isConservedAt_def, inner_gradient_mvPolynomial_eval_lvField]
  exact ⟨fun h ↦ MvPolynomial.funext fun v ↦ by simpa only [map_zero] using h (WithLp.toLp 2 v),
    fun h x ↦ by simp [h]⟩

end PolynomialDerivation

section ConservedPolynomialClassification

/-- Polynomial form of `lvH1`: `H₁(x, y, z) = x + y + z`. -/
@[expose] noncomputable def lvH1Poly : MvPolynomial (Fin 3) ℝ := X 0 + X 1 + X 2
/-- Definitional expansion of `lvH1Poly`. -/
theorem lvH1Poly_def : lvH1Poly = X 0 + X 1 + X 2 := rfl
/-- Evaluation of `lvH1Poly` recovers `lvH1`. -/
@[simp] theorem lvH1Poly_eval (x : EuclideanSpace ℝ (Fin 3)) :
    eval x.ofLp lvH1Poly = lvH1 x := by simp [lvH1Poly_def, lvH1_apply]
/-- `lvH1Poly` is homogeneous of degree `1`. -/
theorem isHomogeneous_lvH1Poly : lvH1Poly.IsHomogeneous 1 :=
  ((MvPolynomial.isHomogeneous_X ℝ 0).add (MvPolynomial.isHomogeneous_X ℝ 1)).add
    (MvPolynomial.isHomogeneous_X ℝ 2)
/-- Polynomial form of `lvH2`: `H₂(x, y, z) = xyz`. -/
@[expose] noncomputable def lvH2Poly : MvPolynomial (Fin 3) ℝ := X 0 * X 1 * X 2
/-- Definitional expansion of `lvH2Poly`. -/
theorem lvH2Poly_def : lvH2Poly = X 0 * X 1 * X 2 := rfl
/-- Evaluation of `lvH2Poly` recovers `lvH2`. -/
@[simp] theorem lvH2Poly_eval (x : EuclideanSpace ℝ (Fin 3)) :
    eval x.ofLp lvH2Poly = lvH2 x := by simp [lvH2Poly_def, lvH2_apply]
/-- `lvH2Poly` is homogeneous of degree `3`. -/
theorem isHomogeneous_lvH2Poly : lvH2Poly.IsHomogeneous 3 :=
  ((MvPolynomial.isHomogeneous_X ℝ 0).mul (MvPolynomial.isHomogeneous_X ℝ 1)).mul
    (MvPolynomial.isHomogeneous_X ℝ 2)
/-- `lvH2Poly` is nonzero in `MvPolynomial (Fin 3) ℝ`. -/
theorem lvH2Poly_ne_zero : lvH2Poly ≠ 0 := by
  simp [lvH2Poly_def, mul_eq_zero, MvPolynomial.X_ne_zero]
/-- `lvPolyDeriv` annihilates `lvH1Poly`. -/
@[simp] theorem lvPolyDeriv_lvH1Poly : lvPolyDeriv lvH1Poly = 0 := by
  simp [lvPolyDeriv_apply, lvH1Poly_def]; ring
/-- `lvPolyDeriv` annihilates `lvH2Poly`. -/
@[simp] theorem lvPolyDeriv_lvH2Poly : lvPolyDeriv lvH2Poly = 0 := by
  simp [lvPolyDeriv_apply, lvH2Poly_def]; ring
/-- Every monomial `lvH1Poly ^ a * lvH2Poly ^ b` satisfies `lvPolyDeriv = 0`. -/
theorem lvPolyDeriv_lvH1_pow_mul_lvH2_pow (a b : ℕ) :
    lvPolyDeriv (lvH1Poly ^ a * lvH2Poly ^ b) = 0 := by
  rw [lvPolyDeriv_mul, lvPolyDeriv_pow, lvPolyDeriv_pow]; simp

/-- `lvPolyDeriv` shifts homogeneity degree by `+1`. -/
theorem isHomogeneous_lvPolyDeriv {P : MvPolynomial (Fin 3) ℝ} {d : ℕ}
    (hP : P.IsHomogeneous d) : (lvPolyDeriv P).IsHomogeneous (d + 1) := by
  have hXi (i : Fin 3) : (X i * pderiv i P).IsHomogeneous d := by
    rw [← P.support_sum_monomial_coeff, map_sum, Finset.mul_sum]
    refine MvPolynomial.IsHomogeneous.sum _ _ d fun s hs ↦ ?_
    rw [MvPolynomial.X_mul_pderiv_monomial, MvPolynomial.smul_monomial]
    exact MvPolynomial.isHomogeneous_monomial _
      (by rw [Finsupp.degree_eq_weight_one]; exact hP (Finsupp.mem_support_iff.mp hs))
  have hdiff (i j : Fin 3) : (X i - X j : MvPolynomial (Fin 3) ℝ).IsHomogeneous 1 :=
    (MvPolynomial.isHomogeneous_X ℝ i).sub (MvPolynomial.isHomogeneous_X ℝ j)
  rw [show lvPolyDeriv P = X 0 * pderiv 0 P * (X 1 - X 2) + X 1 * pderiv 1 P * (X 2 - X 0) +
      X 2 * pderiv 2 P * (X 0 - X 1) by rw [lvPolyDeriv_apply]; ring]
  exact (((hXi 0).mul (hdiff 1 2)).add ((hXi 1).mul (hdiff 2 0))).add ((hXi 2).mul (hdiff 0 1))

/-- `lvPolyDeriv P = 0` holds iff it holds on every homogeneous component of `P`. -/
theorem lvPolyDeriv_eq_zero_iff_homogeneousComponent (P : MvPolynomial (Fin 3) ℝ) :
    lvPolyDeriv P = 0 ↔ ∀ d : ℕ, lvPolyDeriv (homogeneousComponent d P) = 0 := by
  refine ⟨fun hP d ↦ ?_, fun h ↦ ?_⟩
  · by_cases hd : P.totalDegree < d
    · rw [MvPolynomial.homogeneousComponent_eq_zero d P hd, map_zero]
    · have hc := congrArg (homogeneousComponent (d + 1)) (by
        rw [← map_sum, MvPolynomial.sum_homogeneousComponent] : lvPolyDeriv P =
          ∑ k ∈ Finset.range (P.totalDegree + 1), lvPolyDeriv (homogeneousComponent k P))
      rw [hP, map_zero, map_sum, Finset.sum_congr rfl fun k _ ↦
        MvPolynomial.homogeneousComponent_of_mem (isHomogeneous_lvPolyDeriv
          (MvPolynomial.homogeneousComponent_isHomogeneous k P))] at hc
      simpa [Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_of_not_lt hd))] using hc.symm
  · rw [← MvPolynomial.sum_homogeneousComponent P, map_sum]; exact Finset.sum_eq_zero fun d _ ↦ h d

private noncomputable def lvDrop0 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ :=
  aeval ![0, X 0, X 1]
private lemma lvDrop0_eval (v : Fin 2 → ℝ) (Q : MvPolynomial (Fin 3) ℝ) :
    eval v (lvDrop0 Q) = eval ![0, v 0, v 1] Q := by
  induction Q using MvPolynomial.induction_on with
  | C => simp [lvDrop0] | add _ _ hp hq => simp [hp, hq]
  | mul_X _ i hp => rw [map_mul, map_mul, hp]; fin_cases i <;> simp [lvDrop0]

private lemma lvDrop0_of_isHomogeneous {d : ℕ} {Q : MvPolynomial (Fin 3) ℝ}
    (hQ : Q.IsHomogeneous d) (hQd : lvPolyDeriv Q = 0) :
    lvDrop0 Q = C (eval ![1, 0] (lvDrop0 Q)) * (X 0 + X 1) ^ d := by
  have hpd_succ (k : Fin 2) (P : MvPolynomial (Fin 3) ℝ) :
      lvDrop0 (pderiv k.succ P) = pderiv k (lvDrop0 P) := by
    induction P using MvPolynomial.induction_on with
    | C => simp | add _ _ hp hq => simp [hp, hq]
    | mul_X _ i hp => simp only [map_mul, MvPolynomial.pderiv_mul, map_add, hp]; fin_cases k <;>
        fin_cases i <;> simp [lvDrop0]
  have hpd : pderiv 0 (lvDrop0 Q) = pderiv 1 (lvDrop0 Q) := by
    have ht := congrArg lvDrop0 hQd
    simp only [lvPolyDeriv_apply, map_zero, map_add, map_sub, map_mul] at ht
    rw [show (1 : Fin 3) = (0 : Fin 2).succ from rfl, show (2 : Fin 3) = (1 : Fin 2).succ from rfl,
      hpd_succ 0 Q, hpd_succ 1 Q] at ht
    have h0 : X 0 * X 1 * (pderiv 0 (lvDrop0 Q) - pderiv 1 (lvDrop0 Q)) = 0 := by
      rw [show X 0 * X 1 * (pderiv 0 (lvDrop0 Q) - pderiv 1 (lvDrop0 Q)) =
        0 * (X 0 - X 1) * lvDrop0 (pderiv 0 Q) + X 0 * (X 1 - 0) * pderiv 0 (lvDrop0 Q) +
          X 1 * (0 - X 0) * pderiv 1 (lvDrop0 Q) by ring]; simpa [lvDrop0] using ht
    exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left
      (mul_ne_zero (MvPolynomial.X_ne_zero 0) (MvPolynomial.X_ne_zero 1)))
  let G := lvDrop0 Q - C (eval ![1, 0] (lvDrop0 Q)) * (X 0 + X 1) ^ d
  have hQ0 : (lvDrop0 Q).IsHomogeneous d := by
    have h := hQ.aeval (![0, X 0, X 1] : Fin 3 → MvPolynomial (Fin 2) ℝ) fun i ↦ by
      fin_cases i <;> first | exact MvPolynomial.isHomogeneous_zero _ _ 1 |
        exact MvPolynomial.isHomogeneous_X ℝ _
    simpa [one_mul, lvDrop0] using h
  have hG_hom : G.IsHomogeneous d := hQ0.sub (by simpa [one_mul] using
    (((MvPolynomial.isHomogeneous_X ℝ 0).add (MvPolynomial.isHomogeneous_X ℝ 1)).pow d).C_mul _)
  have hG_deg {u} (hu : G.coeff u ≠ 0) : u 0 + u 1 = d := by
    have hd := hG_hom hu
    rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (fun _ ↦ by simp), Fin.sum_univ_two] at hd
    simpa using hd
  have hG_coeff : ∀ k : ℕ, ∀ s : Fin 2 →₀ ℕ, s 0 + s 1 = d → s 1 = k → G.coeff s = 0 := by
    intro k; induction k with
    | zero =>
      intro s hdeg hs1; have hs_eq : s = Finsupp.single 0 d := by ext i; fin_cases i <;> simp_all
      have hev : eval ![1, 0] G = 0 := by simp [G]
      rw [MvPolynomial.eval_eq', Finset.sum_eq_single (Finsupp.single 0 d)] at hev
      · subst hs_eq; simpa [Fin.prod_univ_two] using hev
      · intro r hr hne; simp [Fin.prod_univ_two, show r 1 ≠ 0 from fun h0 ↦ hne (by
          have := hG_deg (MvPolynomial.mem_support_iff.mp hr); ext i; fin_cases i <;> simp_all)]
      · intro hmem; simp [MvPolynomial.notMem_support_iff.mp hmem]
    | succ k ih =>
      intro s hdeg hs1; let t := s - Finsupp.single (1 : Fin 2) 1
      have hpd_t := congrArg (fun F : MvPolynomial (Fin 2) ℝ ↦ F.coeff t)
        (show pderiv 0 G = pderiv 1 G by simp [G, hpd])
      rw [MvPolynomial.coeff_pderiv, MvPolynomial.coeff_pderiv,
        tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr (by omega)),
        ih (t + Finsupp.single 0 1) (by simp [t]; omega) (by simp [t, hs1])] at hpd_t
      simp only [zero_mul, show t 1 = k by simp [t, hs1]] at hpd_t
      exact (mul_eq_zero.mp hpd_t.symm).resolve_right (by positivity)
  refine sub_eq_zero.mp ?_; ext s; rw [AddMonoidAlgebra.coeff_zero]; by_contra hmem
  exact hmem (hG_coeff (s 1) s (hG_deg hmem) rfl)

private lemma lvPolyDeriv_rename_succ (P : MvPolynomial (Fin 3) ℝ) :
    lvPolyDeriv (rename (· + 1) P) = rename (· + 1) (lvPolyDeriv P) := by
  have hinj : Function.Injective (fun i : Fin 3 ↦ i + 1) :=
    fun a b h ↦ by fin_cases a <;> fin_cases b <;> simp_all
  simp only [lvPolyDeriv_apply, map_add, map_sub, map_mul, MvPolynomial.rename_X]
  rw [← MvPolynomial.pderiv_rename hinj 0 P, ← MvPolynomial.pderiv_rename hinj 1 P,
    ← MvPolynomial.pderiv_rename hinj 2 P, show (0 + 1 : Fin 3) = 1 from rfl,
    show (1 + 1 : Fin 3) = 2 from rfl, show (2 + 1 : Fin 3) = 0 from rfl]; ring

private lemma X_zero_dvd_of_lvDrop0_eq_zero {Q : MvPolynomial (Fin 3) ℝ}
    (hQ : lvDrop0 Q = 0) : X 0 ∣ Q := by
  have hev : (Polynomial.evalRingHom 0).comp (MvPolynomial.finSuccEquiv ℝ 2).toRingHom =
      lvDrop0.toRingHom := by
    refine MvPolynomial.ringHom_ext (fun _ ↦ by simp [lvDrop0,
      MvPolynomial.finSuccEquiv_apply, MvPolynomial.algebraMap_eq]) fun i ↦ Fin.cases ?_ ?_ i
    · simp [lvDrop0, MvPolynomial.finSuccEquiv_X_zero]
    · intro j; change Polynomial.eval 0 (MvPolynomial.finSuccEquiv ℝ 2 (X j.succ)) = _
      rw [MvPolynomial.finSuccEquiv_X_succ]; fin_cases j <;> simp [lvDrop0]
  obtain ⟨U, hU⟩ := (Polynomial.X_dvd_iff (f := MvPolynomial.finSuccEquiv ℝ 2 Q)).mpr (by
    rw [Polynomial.coeff_zero_eq_eval_zero]; exact (RingHom.congr_fun hev Q).trans hQ)
  exact ⟨(MvPolynomial.finSuccEquiv ℝ 2).symm U, (MvPolynomial.finSuccEquiv ℝ 2).injective
    (by simp [hU, MvPolynomial.finSuccEquiv_X_zero])⟩

private lemma dvd_X_of_lvDrop0_rename {k : Fin 3} {R : MvPolynomial (Fin 3) ℝ}
    (hk : lvDrop0 (rename (· + k) R) = 0) : X (0 - k) ∣ R := by
  obtain ⟨U, hU⟩ := X_zero_dvd_of_lvDrop0_eq_zero hk; refine ⟨rename (· + -k) U, ?_⟩
  have h := congrArg (rename (· + -k)) hU
  rw [MvPolynomial.rename_rename, map_mul, MvPolynomial.rename_X,
    show ((fun i : Fin 3 ↦ i + -k) ∘ (· + k)) = id from funext fun i ↦ by dsimp; abel,
    MvPolynomial.rename_id] at h; simpa [sub_eq_add_neg] using h

/-- Classification of homogeneous conserved polynomials: if `P.IsHomogeneous d` and
`lvPolyDeriv P = 0`, then `P` lies in `span {lvH1Poly ^ a * lvH2Poly ^ b | a + 3 * b = d}`. -/
theorem lvPolyDeriv_eq_zero_of_isHomogeneous :
    ∀ (d : ℕ) {P : MvPolynomial (Fin 3) ℝ}, P.IsHomogeneous d → lvPolyDeriv P = 0 →
      P ∈ Submodule.span ℝ {Q | ∃ a b : ℕ, a + 3 * b = d ∧ Q = lvH1Poly ^ a * lvH2Poly ^ b} := by
  intro d; induction d using Nat.strong_induction_on with
  | ind d ih =>
    intro P hP hderiv
    have hc₀ := lvDrop0_of_isHomogeneous hP hderiv
    have hc₁ := lvDrop0_of_isHomogeneous hP.rename_isHomogeneous
      (by rw [lvPolyDeriv_rename_succ, hderiv, map_zero])
    have hc₂ := lvDrop0_of_isHomogeneous hP.rename_isHomogeneous.rename_isHomogeneous
      (by rw [lvPolyDeriv_rename_succ, lvPolyDeriv_rename_succ, hderiv, map_zero, map_zero])
    rw [MvPolynomial.rename_rename, show ((· + 1) ∘ (· + 1) : Fin 3 → Fin 3) = (· + 2) from
      funext fun i ↦ by fin_cases i <;> rfl] at hc₂
    let c₀ := eval ![1, 0] (lvDrop0 P)
    have hc02 : eval ![1, 0] (lvDrop0 (rename (· + 2) P)) = c₀ := by
      have h := congrArg (eval ![0, 1]) hc₀
      simp only [lvDrop0_eval, Matrix.cons_val_zero, Matrix.cons_val_one, map_mul, map_pow,
        map_add, MvPolynomial.eval_X, MvPolynomial.eval_C, zero_add, one_pow, mul_one] at h
      simpa [c₀, lvDrop0_eval, MvPolynomial.eval_rename, show (![0, 1, 0] ∘ (· + 2) : Fin 3 → ℝ) =
        ![0, 0, 1] from funext fun i ↦ by fin_cases i <;> rfl] using h
    have hc01 : eval ![1, 0] (lvDrop0 (rename (· + 1) P)) = c₀ := by
      have h := congrArg (eval ![0, 1]) hc₁
      simp only [lvDrop0_eval, MvPolynomial.eval_rename, Matrix.cons_val_zero,
        Matrix.cons_val_one, map_mul, map_pow, map_add, MvPolynomial.eval_X, MvPolynomial.eval_C,
        zero_add, one_pow, mul_one] at h
      rw [show (![0, 0, 1] ∘ (· + 1) : Fin 3 → ℝ) = ![0, 1, 0] from by ext i; fin_cases i <;> rfl]
        at h; simpa [c₀, lvDrop0_eval, MvPolynomial.eval_rename] using h.symm
    rw [hc01] at hc₁; rw [hc02] at hc₂; let R := P - C c₀ * lvH1Poly ^ d
    have hR_rot (k : Fin 3) (hk : lvDrop0 (rename (· + k) P) = C c₀ * (X 0 + X 1) ^ d) :
        lvDrop0 (rename (· + k) R) = 0 := by
      have hH1 : rename (· + k) lvH1Poly = lvH1Poly := by
        fin_cases k <;> simp [lvH1Poly_def] <;> ring
      dsimp only [R]; rw [map_sub, map_mul, MvPolynomial.rename_C, map_pow, hH1, map_sub,
        map_mul, map_pow, hk]; simp [lvDrop0, lvH1Poly_def, MvPolynomial.algebraMap_eq]
    obtain ⟨Q, hQ⟩ : lvH2Poly ∣ R := by
      obtain ⟨R₁, hR₁eq⟩ := X_zero_dvd_of_lvDrop0_eq_zero (show lvDrop0 R = 0 by
        dsimp only [R]; rw [map_sub, map_mul, map_pow, hc₀]
        simp [c₀, lvDrop0, lvH1Poly_def, MvPolynomial.algebraMap_eq])
      obtain ⟨R₂, rfl⟩ := dvd_X_of_lvDrop0_rename (k := 2) (R := R₁) (by
        have h := hR_rot 2 hc₂; rw [hR₁eq, map_mul, map_mul, MvPolynomial.rename_X] at h
        simpa [lvDrop0, mul_eq_zero, MvPolynomial.X_ne_zero] using h)
      obtain ⟨R₃, rfl⟩ := dvd_X_of_lvDrop0_rename (k := 1) (R := R₂) (by
        have h := hR_rot 1 hc₁; rw [hR₁eq, show (0 - 2 : Fin 3) = 1 from rfl, map_mul, map_mul,
          map_mul, map_mul, MvPolynomial.rename_X, MvPolynomial.rename_X] at h
        simpa [lvDrop0, mul_eq_zero, MvPolynomial.X_ne_zero] using h)
      exact ⟨R₃, by rw [hR₁eq, show (0 - 1 : Fin 3) = 2 from rfl,
        show (0 - 2 : Fin 3) = 1 from rfl, lvH2Poly_def]; ring⟩
    rw [show P = C c₀ * lvH1Poly ^ d + R by simp [R]]; refine Submodule.add_mem _ ?_ ?_
    · rw [← MvPolynomial.smul_eq_C_mul]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨d, 0, by omega, by simp⟩)
    have hdmp := congrArg (homogeneousComponent d) hQ
    rw [MvPolynomial.homogeneousComponent_eq_self
      (hP.sub (by simpa [one_mul] using (isHomogeneous_lvH1Poly.pow d).C_mul c₀)),
      ← MvPolynomial.sum_homogeneousComponent Q, Finset.mul_sum, map_sum,
      Finset.sum_congr rfl fun m _ ↦ MvPolynomial.homogeneousComponent_of_mem
        (isHomogeneous_lvH2Poly.mul (MvPolynomial.homogeneousComponent_isHomogeneous m Q))] at hdmp
    by_cases hd3 : d < 3
    · rw [Finset.sum_eq_zero fun m _ ↦ ite_eq_right (fun h ↦ by omega)] at hdmp
      rw [show R = P - C c₀ * lvH1Poly ^ d from rfl, hdmp]; exact Submodule.zero_mem _
    · have hrhs : (∑ m ∈ Finset.range (Q.totalDegree + 1),
          if d = 3 + m then lvH2Poly * homogeneousComponent m Q else 0) =
          lvH2Poly * homogeneousComponent (d - 3) Q := by
        simp_rw [show ∀ m, (d = 3 + m) ↔ (d - 3 = m) from fun m ↦ by omega, Finset.sum_ite_eq,
          Finset.mem_range]
        split_ifs with hlt; · rfl
        · rw [MvPolynomial.homogeneousComponent_eq_zero (d - 3) Q (by omega), mul_zero]
      rw [hrhs] at hdmp
      have hQ'_deriv : lvPolyDeriv (homogeneousComponent (d - 3) Q) = 0 := by
        have h := congrArg lvPolyDeriv hdmp
        rw [show lvPolyDeriv R = 0 by simp [R, hderiv, lvPolyDeriv_mul, lvPolyDeriv_pow],
          lvPolyDeriv_mul, lvPolyDeriv_lvH2Poly, mul_zero, add_zero] at h
        exact (mul_eq_zero.mp h.symm).resolve_left lvH2Poly_ne_zero
      rw [show R = P - C c₀ * lvH1Poly ^ d from rfl, hdmp]
      refine Submodule.span_induction (p := fun U _ ↦ lvH2Poly * U ∈ Submodule.span ℝ
          {Q | ∃ a b : ℕ, a + 3 * b = d ∧ Q = lvH1Poly ^ a * lvH2Poly ^ b})
        (by rintro _ ⟨a, b, hab, rfl⟩; exact Submodule.subset_span ⟨a, b + 1, by omega, by ring⟩)
        (by rw [mul_zero]; exact Submodule.zero_mem _)
        (fun _ _ _ _ hU hV ↦ by rw [mul_add]; exact Submodule.add_mem _ hU hV)
        (fun r _ _ hU ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ r hU)
        (ih (d - 3) (by omega) (MvPolynomial.homogeneousComponent_isHomogeneous _ Q) hQ'_deriv)

/-- Exact characterization of all conserved polynomials: `lvPolyDeriv P = 0` iff `P` lies in the
`ℝ`-span of `{lvH1Poly ^ a * lvH2Poly ^ b | a, b : ℕ}`. -/
theorem lvPolyDeriv_eq_zero_iff_mem_span (P : MvPolynomial (Fin 3) ℝ) : lvPolyDeriv P = 0 ↔
    P ∈ Submodule.span ℝ (Set.range fun ab : ℕ × ℕ ↦ lvH1Poly ^ ab.1 * lvH2Poly ^ ab.2) := by
  refine ⟨fun hP ↦ ?_, fun hP ↦ Submodule.span_induction ?_ (by simp)
    (fun _ _ _ _ ha hb ↦ by rw [map_add, ha, hb, add_zero])
    (fun c _ _ ha ↦ by rw [map_smul, ha, smul_zero]) hP⟩
  · rw [← MvPolynomial.sum_homogeneousComponent P]; refine Submodule.sum_mem _ fun d _ ↦
      Submodule.span_mono (by rintro _ ⟨a, b, _, rfl⟩; exact ⟨(a, b), rfl⟩)
        (lvPolyDeriv_eq_zero_of_isHomogeneous d
          (MvPolynomial.homogeneousComponent_isHomogeneous d P)
          ((lvPolyDeriv_eq_zero_iff_homogeneousComponent P).mp hP d))
  · rintro _ ⟨⟨a, b⟩, rfl⟩; exact lvPolyDeriv_lvH1_pow_mul_lvH2_pow a b

/-- Every conserved polynomial is a polynomial in `lvH1Poly` and `lvH2Poly`. -/
theorem exists_mvPolynomial_of_lvPolyDeriv_eq_zero {P : MvPolynomial (Fin 3) ℝ}
    (hP : lvPolyDeriv P = 0) : ∃ g : MvPolynomial (Fin 2) ℝ, P = aeval ![lvH1Poly, lvH2Poly] g := by
  rw [lvPolyDeriv_eq_zero_iff_mem_span] at hP
  refine Submodule.span_induction ?_ ⟨0, by simp⟩
    (by rintro _ _ _ _ ⟨g₁, rfl⟩ ⟨g₂, rfl⟩; exact ⟨g₁ + g₂, by simp⟩)
    (by rintro c _ _ ⟨g, rfl⟩; exact ⟨C c * g, by simp [Algebra.smul_def]⟩) hP
  rintro _ ⟨⟨a, b⟩, rfl⟩; exact ⟨X 0 ^ a * X 1 ^ b, by simp⟩

/-- Linear independence of `{lvH1Poly ^ a * lvH2Poly ^ b | (a, b) : ℕ × ℕ}` over `ℝ`. -/
theorem lvH1_pow_mul_lvH2_pow_linearIndependent :
    LinearIndependent ℝ (fun ab : ℕ × ℕ ↦ lvH1Poly ^ ab.1 * lvH2Poly ^ ab.2) := by
  rw [linearIndependent_iff']; intro s c hsum ab hab; by_contra hcab
  let t := s.filter fun p ↦ c p ≠ 0
  obtain ⟨ab₀, hab₀_mem, hab₀_min⟩ :=
    t.exists_min_image Prod.snd ⟨ab, Finset.mem_filter.mpr ⟨hab, hcab⟩⟩
  have hsum_t : ∑ p ∈ t, c p • (lvH1Poly ^ p.1 * lvH2Poly ^ p.2) = 0 := by
    rw [← hsum, Finset.sum_filter]
    exact Finset.sum_congr rfl fun p _ ↦ by by_cases hp : c p = 0 <;> simp [hp]
  have hred : ∑ p ∈ t, c p • (lvH1Poly ^ p.1 * lvH2Poly ^ (p.2 - ab₀.2)) = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_left (pow_ne_zero ab₀.2 lvH2Poly_ne_zero)
    rw [Finset.mul_sum, ← hsum_t]; exact Finset.sum_congr rfl fun p hp ↦ by
      rw [mul_smul_comm, mul_left_comm, ← pow_add, add_tsub_cancel_of_le (hab₀_min p hp)]
  let evalZ0 : MvPolynomial (Fin 3) ℝ →ₐ[ℝ] MvPolynomial (Fin 2) ℝ := aeval ![X 0, X 1, 0]
  have hcomp := congrArg (fun P ↦ homogeneousComponent ab₀.1 (evalZ0 P)) hred
  rw [map_zero, map_sum, map_sum] at hcomp
  have hterm : ∀ p ∈ t, homogeneousComponent ab₀.1
      (evalZ0 (c p • (lvH1Poly ^ p.1 * lvH2Poly ^ (p.2 - ab₀.2)))) =
      if p = ab₀ then c p • (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ^ p.1 else 0 := fun p hp ↦ by
    by_cases hsnd : p.2 = ab₀.2
    · have hpow : ((X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ^ p.1).IsHomogeneous p.1 := by
        simpa [one_mul] using
          ((MvPolynomial.isHomogeneous_X ℝ 0).add (MvPolynomial.isHomogeneous_X ℝ 1)).pow p.1
      rw [show evalZ0 (c p • (lvH1Poly ^ p.1 * lvH2Poly ^ (p.2 - ab₀.2))) =
          c p • (X 0 + X 1 : MvPolynomial (Fin 2) ℝ) ^ p.1 by
            simp [evalZ0, lvH1Poly_def, hsnd, MvPolynomial.smul_eq_C_mul],
        MvPolynomial.homogeneousComponent_of_mem
          ((MvPolynomial.homogeneousSubmodule (Fin 2) ℝ p.1).smul_mem (c p) hpow)]
      by_cases hfst : ab₀.1 = p.1 <;> simp [Prod.ext_iff, hfst, hsnd, eq_comm]
    · simp [evalZ0, lvH2Poly_def, MvPolynomial.smul_eq_C_mul,
        zero_pow (by have := hab₀_min p hp; omega : p.2 - ab₀.2 ≠ 0),
        show p ≠ ab₀ from fun h ↦ hsnd (congrArg Prod.snd h)]
  rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq',
    ite_eq_left_iff.mpr (fun h ↦ absurd hab₀_mem h)] at hcomp
  have hev10 := congrArg (eval ![1, 0]) hcomp
  simp only [MvPolynomial.smul_eq_C_mul, map_mul, map_pow, map_add, MvPolynomial.eval_X,
    Matrix.cons_val_zero, Matrix.cons_val_one, add_zero, one_pow, mul_one, map_zero,
    MvPolynomial.eval_C] at hev10
  exact (Finset.mem_filter.mp hab₀_mem).2 hev10

/-- Linear independence of the truncated conserved polynomial basis (`1 ≤ a + 3 * b ≤ n`). -/
theorem lvConservedBasis_linearIndependent (n : ℕ) : LinearIndependent ℝ
    (fun p : {ab : ℕ × ℕ // ab.1 + 3 * ab.2 ≤ n ∧ 1 ≤ ab.1 + 3 * ab.2} ↦
      lvH1Poly ^ p.1.1 * lvH2Poly ^ p.1.2) :=
  lvH1_pow_mul_lvH2_pow_linearIndependent.comp Subtype.val Subtype.val_injective

end ConservedPolynomialClassification

section AppendixASweep

private noncomputable def lvExponentsLe (n : ℕ) : Finset (Fin 3 →₀ ℕ) :=
  ((Finset.range (n + 1)).sigma fun d ↦
    (Finset.range (d + 1)).sigma fun k ↦ Finset.range (k + 1)).image
      fun ⟨d, k, a⟩ ↦ Finsupp.single 0 a + Finsupp.single 1 (k - a) + Finsupp.single 2 (d - k)

private lemma mem_lvExponentsLe {n : ℕ} {s : Fin 3 →₀ ℕ} :
    s ∈ lvExponentsLe n ↔ s 0 + s 1 + s 2 ≤ n := by
  simp only [lvExponentsLe, Finset.mem_image, Finset.mem_sigma, Finset.mem_range, Sigma.exists]
  refine ⟨fun ⟨d, k, a, ⟨hd, hk, ha⟩, h⟩ ↦ ?_, fun hle ↦ ⟨s 0 + s 1 + s 2, s 0 + s 1, s 0,
    ⟨by omega, by omega, by omega⟩, by ext i; fin_cases i <;> simp⟩⟩
  rw [← h]; simp only [Finsupp.add_apply, Finsupp.single_apply, Fin.isValue, Fin.reduceEq,
    ↓reduceIte, add_zero, zero_add]; omega

private lemma lvExponentsLe_card (n : ℕ) : (lvExponentsLe n).card = Nat.choose (n + 3) 3 := by
  have h1 (d : ℕ) : ∑ k ∈ Finset.range (d + 1), (k + 1) = Nat.choose (d + 2) 2 := by
    induction d with | zero => decide | succ d ih =>
      rw [Finset.sum_range_succ, ih, show d + 1 + 2 = d + 3 by omega,
        Nat.choose_succ_succ (d + 2) 1, Nat.choose_one_right]; ring
  have h2 (m : ℕ) : ∑ d ∈ Finset.range (m + 1), Nat.choose (d + 2) 2 = Nat.choose (m + 3) 3 := by
    induction m with | zero => decide | succ m ih =>
      rw [Finset.sum_range_succ, ih, show m + 1 + 3 = m + 4 by omega,
        Nat.choose_succ_succ (m + 3) 2, show m + 1 + 2 = m + 3 by omega, add_comm]
  have hinj : Set.InjOn (fun p : (d : ℕ) × (k : ℕ) × ℕ ↦ Finsupp.single (0 : Fin 3) p.2.2 +
        Finsupp.single 1 (p.2.1 - p.2.2) + Finsupp.single 2 (p.1 - p.2.1))
      ((Finset.range (n + 1)).sigma fun d ↦
        (Finset.range (d + 1)).sigma fun k ↦ Finset.range (k + 1)) := by
    rintro ⟨d₁, k₁, a₁⟩ h₁ ⟨d₂, k₂, a₂⟩ h₂ h
    simp only [Finset.coe_sigma, Set.mem_sigma_iff, Finset.mem_coe, Finset.mem_range] at h₁ h₂
    have c0 : a₁ = a₂ := by simpa using DFunLike.congr_fun h 0
    have c1 : k₁ - a₁ = k₂ - a₂ := by simpa using DFunLike.congr_fun h 1
    have c2 : d₁ - k₁ = d₂ - k₂ := by simpa using DFunLike.congr_fun h 2
    subst c0; obtain rfl : k₁ = k₂ := (by omega); obtain rfl : d₁ = d₂ := (by omega); rfl
  rw [lvExponentsLe, Finset.card_image_of_injOn hinj]
  simp only [Finset.card_sigma, Finset.card_range, h1, h2 n]

/-- Finset of all non-constant trivariate monomial exponents of total degree `≤ n`. -/
noncomputable def lvNonConstExponents (n : ℕ) : Finset (Fin 3 →₀ ℕ) := (lvExponentsLe n).erase 0
/-- Membership characterization for `lvNonConstExponents`. -/
@[simp] theorem mem_lvNonConstExponents {n : ℕ} {s : Fin 3 →₀ ℕ} :
    s ∈ lvNonConstExponents n ↔ s ≠ 0 ∧ s.sum (fun _ e ↦ e) ≤ n := by
  rw [lvNonConstExponents, Finset.mem_erase, mem_lvExponentsLe,
    Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_three, add_assoc]
/-- Exact non-constant monomial count `K(n) = Nat.choose (n + 3) 3 - 1`. -/
theorem lvNonConstExponents_card (n : ℕ) :
    (lvNonConstExponents n).card = Nat.choose (n + 3) 3 - 1 := by
  rw [lvNonConstExponents, Finset.card_erase_of_mem (mem_lvExponentsLe.mpr (by simp)),
    lvExponentsLe_card]

/-- Subspace of trivariate polynomials with zero constant term and total degree `≤ n`. -/
@[expose] noncomputable def lvNonConstPolySubspace (n : ℕ) :
    Submodule ℝ (MvPolynomial (Fin 3) ℝ) where
  carrier := {P | eval 0 P = 0 ∧ P.totalDegree ≤ n}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := ⟨by rw [map_add, hP.1, hQ.1, add_zero],
    (MvPolynomial.totalDegree_add P Q).trans (max_le hP.2 hQ.2)⟩
  smul_mem' c {P} hP := ⟨by rw [MvPolynomial.smul_eq_C_mul, map_mul, hP.1, mul_zero],
    (MvPolynomial.totalDegree_smul_le c P).trans hP.2⟩
/-- Membership characterization for `lvNonConstPolySubspace`. -/
@[simp] theorem mem_lvNonConstPolySubspace {n : ℕ} {P : MvPolynomial (Fin 3) ℝ} :
    P ∈ lvNonConstPolySubspace n ↔ eval 0 P = 0 ∧ P.totalDegree ≤ n := Iff.rfl

/-- Exact dimension `K(n) = Nat.choose (n + 3) 3 - 1` of the zero-constant candidate space. -/
theorem lvNonConstPolySubspace_finrank (n : ℕ) :
    Module.finrank ℝ (lvNonConstPolySubspace n) = Nat.choose (n + 3) 3 - 1 := by
  have hspan : lvNonConstPolySubspace n = Submodule.span ℝ
      (Set.range fun s : ↥(lvNonConstExponents n) ↦ MvPolynomial.monomial s.1 (1 : ℝ)) := by
    refine le_antisymm (fun P hP ↦ ?_) (Submodule.span_le.mpr ?_)
    · rw [← P.support_sum_monomial_coeff]; refine Submodule.sum_mem _ fun s hs ↦ ?_
      rw [← mul_one (P.coeff s), ← smul_eq_mul, ← MvPolynomial.smul_monomial]
      exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨⟨s, mem_lvNonConstExponents.mpr
        ⟨fun h0 ↦ MvPolynomial.mem_support_iff.mp hs (by
          rw [h0, ← MvPolynomial.constantCoeff_eq, ← MvPolynomial.eval_zero, hP.1]),
          (MvPolynomial.le_totalDegree hs).trans hP.2⟩⟩, rfl⟩)
    · rintro _ ⟨s, rfl⟩; obtain ⟨hs_ne, hs_le⟩ := mem_lvNonConstExponents.mp s.2
      exact ⟨by rw [MvPolynomial.eval_zero, MvPolynomial.constantCoeff_monomial,
        ite_eq_right (fun h ↦ absurd h hs_ne)],
        by rw [MvPolynomial.totalDegree_monomial s.1 one_ne_zero]; exact hs_le⟩
  have hli : LinearIndependent ℝ
      (fun s : ↥(lvNonConstExponents n) ↦ MvPolynomial.monomial s.1 (1 : ℝ)) := by
    simpa [Function.comp_def, MvPolynomial.coe_basisMonomials] using
      (MvPolynomial.basisMonomials (Fin 3) ℝ).linearIndependent.comp
        Subtype.val Subtype.val_injective
  rw [hspan, finrank_span_eq_card hli, Fintype.card_coe, lvNonConstExponents_card]

/-- Candidate polynomial basis counts `K(n)` for `n = 1, ..., 6` (`3, 9, 19, 34, 55, 83`). -/
theorem lvNonConstPolySubspace_finrank_sweep_one_to_six :
    Module.finrank ℝ (lvNonConstPolySubspace 1) = 3 ∧
    Module.finrank ℝ (lvNonConstPolySubspace 2) = 9 ∧
    Module.finrank ℝ (lvNonConstPolySubspace 3) = 19 ∧
    Module.finrank ℝ (lvNonConstPolySubspace 4) = 34 ∧
    Module.finrank ℝ (lvNonConstPolySubspace 5) = 55 ∧
    Module.finrank ℝ (lvNonConstPolySubspace 6) = 83 := by
  simp only [lvNonConstPolySubspace_finrank]; norm_num [Nat.choose]

/-- Finset of invariant exponent pairs `(a, b)` with `1 ≤ a + 3 * b ≤ n`. -/
@[expose] def lvConservedExponents (n : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (n + 1) ×ˢ Finset.range (n + 1)).filter
    fun ab ↦ ab.1 + 3 * ab.2 ≤ n ∧ 1 ≤ ab.1 + 3 * ab.2
/-- Membership characterization for `lvConservedExponents`. -/
@[simp] theorem mem_lvConservedExponents {n : ℕ} {ab : ℕ × ℕ} :
    ab ∈ lvConservedExponents n ↔ ab.1 + 3 * ab.2 ≤ n ∧ 1 ≤ ab.1 + 3 * ab.2 := by
  simp only [lvConservedExponents, Finset.mem_filter, Finset.mem_product, Finset.mem_range,
    and_iff_right_iff_imp]; intro h; omega

/-- Cardinality of `lvConservedExponents n` is `∑ d ∈ Finset.Icc 1 n, (d / 3 + 1)`. -/
theorem lvConservedExponents_card (n : ℕ) :
    (lvConservedExponents n).card = ∑ d ∈ Finset.Icc 1 n, (d / 3 + 1) := by
  induction n with
  | zero => rw [show lvConservedExponents 0 = ∅ by ext ab; simp]; simp
  | succ n ih =>
    let slice := (Finset.range ((n + 1) / 3 + 1)).image fun b ↦ (n + 1 - 3 * b, b)
    have hsplit : lvConservedExponents (n + 1) = lvConservedExponents n ∪ slice := by
      ext ⟨a, b⟩; simp only [Finset.mem_union, mem_lvConservedExponents, slice, Finset.mem_image,
        Finset.mem_range]
      exact ⟨fun ⟨hle, hge⟩ ↦ if h : a + 3 * b ≤ n then Or.inl ⟨h, hge⟩ else
          Or.inr ⟨b, by omega, Prod.ext (by omega) rfl⟩,
        fun h ↦ h.elim (fun ⟨hle, hge⟩ ↦ ⟨by omega, hge⟩)
          (fun ⟨k, hk, heq⟩ ↦ by obtain ⟨rfl, rfl⟩ := Prod.ext_iff.mp heq; omega)⟩
    have hdisj : Disjoint (lvConservedExponents n) slice :=
      Finset.disjoint_left.mpr fun ab h₁ h₂ ↦ by
        rw [mem_lvConservedExponents] at h₁
        simp only [slice, Finset.mem_image, Finset.mem_range] at h₂
        rcases h₂ with ⟨b, _, rfl⟩; dsimp at h₁; omega
    rw [hsplit, Finset.card_union_of_disjoint hdisj, ih,
      Finset.card_image_of_injective _ (fun _ _ h ↦ (Prod.ext_iff.mp h).2), Finset.card_range,
      Finset.sum_Icc_succ_top (Nat.succ_pos n)]

/-- Subspace of zero-constant conserved polynomials of total degree `≤ n`. -/
@[expose] noncomputable def lvConservedPolySubspace (n : ℕ) :
    Submodule ℝ (MvPolynomial (Fin 3) ℝ) where
  carrier := {P | eval 0 P = 0 ∧ P.totalDegree ≤ n ∧ lvPolyDeriv P = 0}
  zero_mem' := by simp
  add_mem' {P Q} hP hQ := ⟨by rw [map_add, hP.1, hQ.1, add_zero],
    (MvPolynomial.totalDegree_add P Q).trans (max_le hP.2.1 hQ.2.1),
    by rw [map_add, hP.2.2, hQ.2.2, add_zero]⟩
  smul_mem' c {P} hP := ⟨by rw [MvPolynomial.smul_eq_C_mul, map_mul, hP.1, mul_zero],
    (MvPolynomial.totalDegree_smul_le c P).trans hP.2.1, by rw [map_smul, hP.2.2, smul_zero]⟩
/-- Membership characterization for `lvConservedPolySubspace`. -/
@[simp] theorem mem_lvConservedPolySubspace {n : ℕ} {P : MvPolynomial (Fin 3) ℝ} :
    P ∈ lvConservedPolySubspace n ↔ eval 0 P = 0 ∧ P.totalDegree ≤ n ∧ lvPolyDeriv P = 0 := Iff.rfl

/-- Explicit spanning basis for `lvConservedPolySubspace n`. -/
theorem lvConservedPolySubspace_eq_span (n : ℕ) :
    lvConservedPolySubspace n = Submodule.span ℝ
      (Set.range fun p : ↥(lvConservedExponents n) ↦ lvH1Poly ^ p.1.1 * lvH2Poly ^ p.1.2) := by
  refine le_antisymm (fun P hP ↦ ?_) (Submodule.span_le.mpr ?_)
  · rw [← MvPolynomial.sum_homogeneousComponent P]; refine Submodule.sum_mem _ fun d hd ↦ ?_
    by_cases hd0 : d = 0
    · subst hd0; rw [MvPolynomial.homogeneousComponent_zero, ← MvPolynomial.constantCoeff_eq,
        ← MvPolynomial.eval_zero, hP.1, map_zero]; exact Submodule.zero_mem _
    · refine Submodule.span_mono (by rintro _ ⟨a, b, hab, rfl⟩; exact ⟨⟨(a, b),
          mem_lvConservedExponents.mpr ⟨by have := (Nat.lt_succ_iff.mp
            (Finset.mem_range.mp hd)).trans hP.2.1; omega, by omega⟩⟩, rfl⟩)
        (lvPolyDeriv_eq_zero_of_isHomogeneous d
          (MvPolynomial.homogeneousComponent_isHomogeneous d P)
          ((lvPolyDeriv_eq_zero_iff_homogeneousComponent P).mp hP.2.2 d))
  · rintro _ ⟨p, rfl⟩; obtain ⟨hle, hge⟩ := mem_lvConservedExponents.mp p.2
    refine ⟨?_, ?_, lvPolyDeriv_lvH1_pow_mul_lvH2_pow p.1.1 p.1.2⟩
    · simp only [map_mul, map_pow, show eval (0 : Fin 3 → ℝ) lvH1Poly = 0 by simp [lvH1Poly_def],
        show eval (0 : Fin 3 → ℝ) lvH2Poly = 0 by simp [lvH2Poly_def]]
      by_cases ha : p.1.1 = 0 <;>
        simp [ha, zero_pow, show p.1.1 = 0 → p.1.2 ≠ 0 from fun _ ↦ by omega]
    · have hhom : (lvH1Poly ^ p.1.1 * lvH2Poly ^ p.1.2).IsHomogeneous (p.1.1 + 3 * p.1.2) := by
        simpa [one_mul, mul_comm 3 p.1.2] using
          (isHomogeneous_lvH1Poly.pow p.1.1).mul (isHomogeneous_lvH2Poly.pow p.1.2)
      exact hhom.totalDegree_le.trans hle

/-- Exact dimension `M(n) = ∑ d ∈ Finset.Icc 1 n, (d / 3 + 1)` of `lvConservedPolySubspace n`. -/
theorem lvConservedPolySubspace_finrank (n : ℕ) :
    Module.finrank ℝ (lvConservedPolySubspace n) = ∑ d ∈ Finset.Icc 1 n, (d / 3 + 1) := by
  have hli : LinearIndependent ℝ (fun p : ↥(lvConservedExponents n) ↦
      lvH1Poly ^ p.1.1 * lvH2Poly ^ p.1.2) :=
    lvH1_pow_mul_lvH2_pow_linearIndependent.comp Subtype.val Subtype.val_injective
  rw [lvConservedPolySubspace_eq_span, finrank_span_eq_card hli, Fintype.card_coe,
    lvConservedExponents_card]

/-- Conserved polynomial space dimensions `M(n)` for `n = 1, ..., 6` (`1, 2, 4, 6, 8, 11`). -/
theorem lvConservedPolySubspace_finrank_sweep_one_to_six :
    Module.finrank ℝ (lvConservedPolySubspace 1) = 1 ∧
    Module.finrank ℝ (lvConservedPolySubspace 2) = 2 ∧
    Module.finrank ℝ (lvConservedPolySubspace 3) = 4 ∧
    Module.finrank ℝ (lvConservedPolySubspace 4) = 6 ∧
    Module.finrank ℝ (lvConservedPolySubspace 5) = 8 ∧
    Module.finrank ℝ (lvConservedPolySubspace 6) = 11 := by
  simp only [lvConservedPolySubspace_finrank]; decide

private noncomputable def gradEvalLM (x : EuclideanSpace ℝ (Fin 3)) :
    MvPolynomial (Fin 3) ℝ →ₗ[ℝ] EuclideanSpace ℝ (Fin 3) where
  toFun P := gradient (fun y ↦ eval y.ofLp P) x
  map_add' P Q := by ext i; rw [PiLp.add_apply, gradient_mvPolynomial_eval,
    gradient_mvPolynomial_eval, gradient_mvPolynomial_eval]; simp
  map_smul' c P := by ext i; rw [RingHom.id_apply, PiLp.smul_apply, smul_eq_mul,
    gradient_mvPolynomial_eval, gradient_mvPolynomial_eval]; simp [MvPolynomial.smul_eq_C_mul]

private lemma pderiv_lvH1Poly (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    eval x.ofLp (pderiv i lvH1Poly) = gradient lvH1 x i := by
  rw [gradient_lvH1]; fin_cases i <;> simp [lvH1Poly_def]
private lemma pderiv_lvH2Poly (i : Fin 3) (x : EuclideanSpace ℝ (Fin 3)) :
    eval x.ofLp (pderiv i lvH2Poly) = gradient lvH2 x i := by
  rw [gradient_lvH2]; fin_cases i <;> simp [lvH2Poly_def] <;> ring

/-- Gradient of any conserved polynomial lies in `span {gradient lvH1 x, gradient lvH2 x}`. -/
theorem gradient_mvPolynomial_mem_span_lvH1_lvH2 {Q : MvPolynomial (Fin 3) ℝ}
    (hQ : lvPolyDeriv Q = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ α β : ℝ, gradient (fun y ↦ eval y.ofLp Q) x = α • gradient lvH1 x + β • gradient lvH2 x := by
  rw [lvPolyDeriv_eq_zero_iff_mem_span] at hQ
  refine Submodule.span_induction (p := fun U _ ↦ ∃ α β : ℝ,
      gradEvalLM x U = α • gradient lvH1 x + β • gradient lvH2 x) ?_ ⟨0, 0, by simp⟩
    (fun _ _ _ _ ⟨α₁, β₁, h₁⟩ ⟨α₂, β₂, h₂⟩ ↦
      ⟨α₁ + α₂, β₁ + β₂, by rw [map_add, h₁, h₂, add_smul, add_smul]; abel⟩)
    (fun c _ _ ⟨α, β, hU⟩ ↦ ⟨c * α, c * β, by rw [map_smul, hU, smul_add, mul_smul, mul_smul]⟩) hQ
  rintro _ ⟨⟨a, b⟩, rfl⟩
  refine ⟨(a : ℝ) * lvH1 x ^ (a - 1) * lvH2 x ^ b, (b : ℝ) * lvH1 x ^ a * lvH2 x ^ (b - 1), ?_⟩
  ext i; simp only [gradEvalLM, LinearMap.coe_mk, AddHom.coe_mk, gradient_mvPolynomial_eval,
    MvPolynomial.pderiv_mul, MvPolynomial.pderiv_pow, map_add, map_mul, map_natCast, map_pow,
    lvH1Poly_eval, lvH2Poly_eval, pderiv_lvH1Poly, pderiv_lvH2Poly, PiLp.add_apply, PiLp.smul_apply,
    smul_eq_mul]; ring

/-- Gradient of any degree-`≤ 2` conserved polynomial lies in `span {gradient lvH1 x}`. -/
theorem gradient_mvPolynomial_mem_span_lvH1_of_totalDegree_le_two {Q : MvPolynomial (Fin 3) ℝ}
    (hdeg : Q.totalDegree ≤ 2) (hQ : lvPolyDeriv Q = 0) (x : EuclideanSpace ℝ (Fin 3)) :
    ∃ α : ℝ, gradient (fun y ↦ eval y.ofLp Q) x = α • gradient lvH1 x := by
  let Q₀ := Q - C (eval 0 Q)
  have hQ₀ : Q₀ ∈ lvConservedPolySubspace 2 := ⟨by simp [Q₀],
    (MvPolynomial.totalDegree_sub _ _).trans (max_le hdeg (by simp)), by simp [Q₀, hQ]⟩
  rw [lvConservedPolySubspace_eq_span] at hQ₀; rw [show gradient (fun y ↦ eval y.ofLp Q) x =
    gradEvalLM x Q₀ by ext i; simp [gradEvalLM, gradient_mvPolynomial_eval, Q₀]]
  refine Submodule.span_induction (p := fun U _ ↦ ∃ α : ℝ, gradEvalLM x U = α • gradient lvH1 x)
    ?_ ⟨0, by simp⟩ (fun _ _ _ _ ⟨α₁, h₁⟩ ⟨α₂, h₂⟩ ↦ ⟨α₁ + α₂, by rw [map_add, h₁, h₂, add_smul]⟩)
    (fun c _ _ ⟨α, hU⟩ ↦ ⟨c * α, by rw [map_smul, hU, mul_smul]⟩) hQ₀
  rintro _ ⟨p, rfl⟩; refine ⟨(p.1.1 : ℝ) * lvH1 x ^ (p.1.1 - 1), ?_⟩
  ext i; simp only [gradEvalLM, LinearMap.coe_mk, AddHom.coe_mk, gradient_mvPolynomial_eval,
    show p.1.2 = 0 from by have := mem_lvConservedExponents.mp p.2; omega, pow_zero, mul_one,
    MvPolynomial.pderiv_pow, map_mul, map_natCast, map_pow, lvH1Poly_eval, pderiv_lvH1Poly,
    PiLp.smul_apply, smul_eq_mul]

private lemma range_gradMatrix_le {M K : ℕ}
    (F : Fin M → EuclideanSpace ℝ (Fin 3) → ℝ) (G : Fin K → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hF : ∀ j, ∃ c : Fin K → ℝ, gradient (F j) x = ∑ k, c k • gradient (G k) x) :
    LinearMap.range (gradMatrix F x).mulVecLin ≤ LinearMap.range (gradMatrix G x).mulVecLin := by
  rintro v ⟨w, rfl⟩; choose α hα using hF; refine ⟨fun k ↦ ∑ j, w j * α j k, ?_⟩; ext i
  have hcoord (j : Fin M) : gradient (F j) x i = ∑ k, α j k * gradient (G k) x i := by
    simpa [Finset.sum_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun u : EuclideanSpace ℝ (Fin 3) ↦ u.ofLp i) (hα j)
  simp_rw [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, gradMatrix_apply, hcoord,
    Finset.mul_sum, Finset.sum_mul]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma rank_gradMatrix_eq_of_span {M K : ℕ}
    (P : Fin M → MvPolynomial (Fin 3) ℝ) (G : Fin K → EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3))
    (hP : ∀ j, ∃ c : Fin K → ℝ,
      gradient (fun y ↦ eval y.ofLp (P j)) x = ∑ k, c k • gradient (G k) x)
    (hG : ∀ k, ∃ c : Fin M → ℝ, G k = fun y ↦ eval y.ofLp (∑ j, c j • P j)) :
    (gradMatrix (fun j y ↦ eval y.ofLp (P j)) x).rank = (gradMatrix G x).rank := by
  rw [Matrix.rank, Matrix.rank, le_antisymm (range_gradMatrix_le _ G x hP)
    (range_gradMatrix_le G _ x fun k ↦ by
      obtain ⟨c, hc⟩ := hG k; refine ⟨c, ?_⟩; ext i
      rw [hc, gradient_mvPolynomial_eval]; simp [MvPolynomial.smul_eq_C_mul,
        gradient_mvPolynomial_eval, Finset.sum_apply, smul_eq_mul])]

private lemma rank_gradMatrix_eq_two_of_span {M : ℕ}
    (P : Fin M → MvPolynomial (Fin 3) ℝ) (hcons : ∀ j, lvPolyDeriv (P j) = 0)
    (h1 : lvH1Poly ∈ Submodule.span ℝ (Set.range P))
    (h2 : lvH2Poly ∈ Submodule.span ℝ (Set.range P))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 * x 1 ≠ x 1 * x 2 ∨ x 1 * x 2 ≠ x 2 * x 0) :
    (gradMatrix (fun j y ↦ eval y.ofLp (P j)) x).rank = 2 := by
  obtain ⟨c₁, hc₁⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h1
  obtain ⟨c₂, hc₂⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp h2
  exact (rank_gradMatrix_eq_of_span P ![lvH1, lvH2] x (fun j ↦ by
      obtain ⟨α, β, h⟩ := gradient_mvPolynomial_mem_span_lvH1_lvH2 (hcons j) x
      exact ⟨![α, β], by simpa [Fin.sum_univ_two] using h⟩)
    (fun k ↦ by fin_cases k <;> [exact ⟨c₁, funext fun y ↦ by simp [hc₁]⟩;
      exact ⟨c₂, funext fun y ↦ by simp [hc₂]⟩])).trans (rank_gradMatrix_lv_eq_two hx)

/-- Any conserved polynomial family containing `lvH1Poly` and `lvH2Poly` has functional rank `2`
off the degenerate locus (`c = 2` for `n ≥ 3`). -/
theorem rank_gradMatrix_conserved_poly_eq_two {M : ℕ}
    (P : Fin M → MvPolynomial (Fin 3) ℝ) (hcons : ∀ j, lvPolyDeriv (P j) = 0)
    (h1 : ∃ j₁, P j₁ = lvH1Poly) (h2 : ∃ j₂, P j₂ = lvH2Poly)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 * x 1 ≠ x 1 * x 2 ∨ x 1 * x 2 ≠ x 2 * x 0) :
    (gradMatrix (fun j y ↦ eval y.ofLp (P j)) x).rank = 2 :=
  rank_gradMatrix_eq_two_of_span P hcons (Submodule.subset_span ⟨h1.choose, h1.choose_spec⟩)
    (Submodule.subset_span ⟨h2.choose, h2.choose_spec⟩) hx

/-- For any `n ≥ 3` and any finite family `P` spanning `lvConservedPolySubspace n`, the gradient
matrix has functional rank `2` off the degenerate locus. -/
theorem rank_gradMatrix_lvConservedPolySubspace_eq_two {n M : ℕ} (hn : 3 ≤ n)
    (P : Fin M → MvPolynomial (Fin 3) ℝ) (hmem : ∀ j, P j ∈ lvConservedPolySubspace n)
    (hspan : lvConservedPolySubspace n ≤ Submodule.span ℝ (Set.range P))
    {x : EuclideanSpace ℝ (Fin 3)} (hx : x 0 * x 1 ≠ x 1 * x 2 ∨ x 1 * x 2 ≠ x 2 * x 0) :
    (gradMatrix (fun j y ↦ eval y.ofLp (P j)) x).rank = 2 :=
  rank_gradMatrix_eq_two_of_span P (fun j ↦ (hmem j).2.2) (hspan ⟨by simp [lvH1Poly_def],
    isHomogeneous_lvH1Poly.totalDegree_le.trans (by omega), lvPolyDeriv_lvH1Poly⟩) (hspan
    ⟨by simp [lvH2Poly_def], isHomogeneous_lvH2Poly.totalDegree_le.trans hn, lvPolyDeriv_lvH2Poly⟩)
    hx

/-- For `1 ≤ n ≤ 2` and any finite family `P` spanning `lvConservedPolySubspace n`, the gradient
matrix has functional rank `1` everywhere (`c = 1` for `n = 1, 2`). -/
theorem rank_gradMatrix_lvConservedPolySubspace_eq_one {n M : ℕ} (hn1 : 1 ≤ n) (hn2 : n ≤ 2)
    (P : Fin M → MvPolynomial (Fin 3) ℝ) (hmem : ∀ j, P j ∈ lvConservedPolySubspace n)
    (hspan : lvConservedPolySubspace n ≤ Submodule.span ℝ (Set.range P))
    (x : EuclideanSpace ℝ (Fin 3)) :
    (gradMatrix (fun j y ↦ eval y.ofLp (P j)) x).rank = 1 := by
  obtain ⟨c₁, hc₁⟩ := (Submodule.mem_span_range_iff_exists_fun ℝ).mp (hspan
    ⟨by simp [lvH1Poly_def], isHomogeneous_lvH1Poly.totalDegree_le.trans hn1, lvPolyDeriv_lvH1Poly⟩)
  exact (rank_gradMatrix_eq_of_span P ![lvH1] x (fun j ↦ by
      obtain ⟨α, h⟩ := gradient_mvPolynomial_mem_span_lvH1_of_totalDegree_le_two
        ((hmem j).2.1.trans hn2) (hmem j).2.2 x
      exact ⟨![α], by simpa [Fin.sum_univ_one] using h⟩)
    (fun k ↦ ⟨c₁, funext fun y ↦ by fin_cases k; simp [hc₁]⟩)).trans
    (rank_gradMatrix_lv1_eq_one x)

end AppendixASweep
end Papers.arxiv_2305_19525
