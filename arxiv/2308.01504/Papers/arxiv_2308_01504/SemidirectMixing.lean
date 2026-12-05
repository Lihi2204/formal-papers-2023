module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thang Pham, Boqing Xue, "New-type
   Quasirandom Groups and Applications", arXiv:2308.01504, https://arxiv.org/abs/2308.01504,
   DOI: https://doi.org/10.1007/s00041-024-10118-7. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.RepresentationTheory.Character.GroupFourier
public import Mathlib.Algebra.Group.Pointwise.Finset.Basic
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Combinatorics.Additive.Energy
public import Mathlib.Data.Fintype.Pi
public import Mathlib.LinearAlgebra.Trace
public import Papers.arxiv_2308_01504.Quasirandom

import Mathlib.Analysis.Complex.Order
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Trace
import TauCeti.RepresentationTheory.CharacterTable.Completeness
import TauCeti.RepresentationTheory.CharacterTable.Table
import TauCeti.RepresentationTheory.InvariantForm.Hermitian

/-!
# Non-Abelian Fourier Analysis and Mixing in Semidirect Product Groups

Formalizes normalized non-abelian group Fourier analysis, the semidirect product mixing theorem,
$L^2$-norm and energy bounds, product growth in semidirect products, and Gowers specializations
for `arXiv:2308.01504` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2308_01504.{probExp,setIndicator,innerFunc,l1Norm,l2NormSq,normConv,orderedProd,
  finNormConv,normFourier,hsInner,hsNormSq,hsNorm}`: normalized Fourier and HS primitives.
* `Papers.arxiv_2308_01504.{semidirect_mixing,semidirect_conv_l2_bounds,rightMulEnergy,
  semidirect_energy_bounds,card_ge_card_mul_l1_sq_div_l2_sq,prodFinset,
  semidirect_product_growth}`: mixing, $L^2$, energy, support-size, and growth theorems.
* `Papers.arxiv_2308_01504.{gowers_mixing,gowers_product_free_card_le,
  gowers_product_free_card_le_rpow,gowers_product_growth}`: Gowers specializations.

## Source correspondence

* Section 1 (`main.tex`, lines 190–202): Gowers specializations.
* Section 1.1 (`main.tex`, lines 273–341) & Sections 2–3 (`main.tex`, lines 525–691):
  Fourier/HS primitives, semidirect mixing, $L^2$, energy, and product-growth theorems.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2308_01504

open scoped Finset InnerProductSpace Pointwise Papers.arxiv_2308_01504

/-! ### 1. Normalized Fourier and Hilbert–Schmidt Preliminaries -/

section NormsAndIndicators

/-- Normalized expectation $\mathbb{E}_{x \in G} f(x) = |G|^{-1} \sum_{x \in G} f(x)$. -/
noncomputable def probExp {G : Type*} [Fintype G] (f : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x

/-- Definitional formula for `probExp`. -/
theorem probExp_def {G : Type*} [Fintype G] (f : G → ℂ) :
    probExp f = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f x := by rfl

/-- Indicator function $1_X : G \to \mathbb{C}$ of a finset `X : Finset G`. -/
def setIndicator {G : Type*} [DecidableEq G] (X : Finset G) (x : G) : ℂ :=
  if x ∈ X then 1 else 0

/-- Definitional formula for `setIndicator`. -/
theorem setIndicator_def {G : Type*} [DecidableEq G] (X : Finset G) :
    setIndicator X = fun x ↦ if x ∈ X then 1 else 0 := by rfl

/-- Pointwise evaluation of `setIndicator`. -/
@[simp, grind =]
theorem setIndicator_apply {G : Type*} [DecidableEq G] (X : Finset G) (x : G) :
    setIndicator X x = if x ∈ X then 1 else 0 := by rfl

/-- Normalized $L^2$ inner product
$\langle f_1, f_2 \rangle = \mathbb{E}_x f_1(x)\,\overline{f_2(x)}$. -/
noncomputable def innerFunc {G : Type*} [Fintype G] (f₁ f₂ : G → ℂ) : ℂ :=
  (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f₁ x * star (f₂ x)

/-- Definitional formula for `innerFunc`. -/
theorem innerFunc_def {G : Type*} [Fintype G] (f₁ f₂ : G → ℂ) :
    innerFunc f₁ f₂ = (Fintype.card G : ℂ)⁻¹ * ∑ x : G, f₁ x * star (f₂ x) := by rfl

/-- Normalized $L^1$ norm $\|f\|_1 = \mathbb{E}_{x \in G} |f(x)|$ on a finite type `G`. -/
noncomputable def l1Norm {G : Type*} [Fintype G] (f : G → ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖

/-- Definitional formula for `l1Norm`. -/
theorem l1Norm_def {G : Type*} [Fintype G] (f : G → ℂ) :
    l1Norm f = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ := by rfl

/-- Squared normalized $L^2$ norm $\|f\|_2^2 = \mathbb{E}_{x \in G} |f(x)|^2$. -/
noncomputable def l2NormSq {G : Type*} [Fintype G] (f : G → ℂ) : ℝ :=
  (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2

/-- Definitional formula for `l2NormSq`. -/
theorem l2NormSq_def {G : Type*} [Fintype G] (f : G → ℂ) :
    l2NormSq f = (Fintype.card G : ℝ)⁻¹ * ∑ x : G, ‖f x‖ ^ 2 := by rfl

/-- Nonnegativity of `l1Norm`. -/
theorem l1Norm_nonneg {G : Type*} [Fintype G] (f : G → ℂ) : 0 ≤ l1Norm f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

/-- Nonnegativity of `l2NormSq`. -/
theorem l2NormSq_nonneg {G : Type*} [Fintype G] (f : G → ℂ) : 0 ≤ l2NormSq f :=
  mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)

/-- The self-inner product `innerFunc f f` equals `(l2NormSq f : ℂ)`. -/
theorem innerFunc_self {G : Type*} [Fintype G] (f : G → ℂ) :
    innerFunc f f = (l2NormSq f : ℂ) := by
  rw [innerFunc_def, l2NormSq_def]; push_cast; congr 1
  exact Finset.sum_congr rfl fun x _ ↦ by rw [RCLike.star_def, Complex.mul_conj']

/-- Normalized $L^1$ norm of an indicator function `setIndicator X`. -/
theorem l1Norm_setIndicator {G : Type*} [Fintype G] [DecidableEq G] (X : Finset G) :
    l1Norm (setIndicator X) = (#X : ℝ) / (Fintype.card G : ℝ) := by
  rw [l1Norm_def, div_eq_inv_mul]; congr 1
  rw [show (∑ x : G, ‖setIndicator X x‖) = ∑ x : G, if x ∈ X then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ X <;> simp [hx],
    ← Finset.sum_filter, show Finset.univ.filter (· ∈ X) = X by ext x; simp]; simp

/-- Squared normalized $L^2$ norm of an indicator function `setIndicator X`. -/
theorem l2NormSq_setIndicator {G : Type*} [Fintype G] [DecidableEq G] (X : Finset G) :
    l2NormSq (setIndicator X) = (#X : ℝ) / (Fintype.card G : ℝ) := by
  rw [l2NormSq_def, div_eq_inv_mul]; congr 1
  rw [show (∑ x : G, ‖setIndicator X x‖ ^ 2) = ∑ x : G, if x ∈ X then (1 : ℝ) else 0 from
      Finset.sum_congr rfl fun x _ ↦ by by_cases hx : x ∈ X <;> simp [hx],
    ← Finset.sum_filter, show Finset.univ.filter (· ∈ X) = X by ext x; simp]; simp

end NormsAndIndicators

section ConvolutionAndFourier

/-- Normalized group convolution $(f_1 \ast f_2)(x) = |G|^{-1} (f_1 \star f_2)(x)$. -/
noncomputable def normConv {G : Type*} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) : G → ℂ :=
  (Fintype.card G : ℂ)⁻¹ • TauCeti.groupConv f₁ f₂

/-- Definitional formula for `normConv`. -/
theorem normConv_def {G : Type*} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) :
    normConv f₁ f₂ = (Fintype.card G : ℂ)⁻¹ • TauCeti.groupConv f₁ f₂ := by rfl

/-- Pointwise evaluation of `normConv`. -/
@[simp, grind =]
theorem normConv_apply {G : Type*} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) (x : G) :
    normConv f₁ f₂ x = (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f₁ y * f₂ (y⁻¹ * x) := by
  rw [normConv_def, Pi.smul_apply, TauCeti.groupConv_apply, smul_eq_mul]

/-- Change-of-variables formula $(f_1 \ast f_2)(x) = \mathbb{E}_{y \in G} f_1(x y^{-1}) f_2(y)$. -/
theorem normConv_eq_sum_mul_inv {G : Type*} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) (x : G) :
    normConv f₁ f₂ x = (Fintype.card G : ℂ)⁻¹ * ∑ y : G, f₁ (x * y⁻¹) * f₂ y := by
  rw [normConv_def, Pi.smul_apply, TauCeti.groupConv_eq_sum_mul_inv, smul_eq_mul]

/-- Associativity of normalized group convolution. -/
theorem normConv_assoc {G : Type*} [Group G] [Fintype G] (f₁ f₂ f₃ : G → ℂ) :
    normConv (normConv f₁ f₂) f₃ = normConv f₁ (normConv f₂ f₃) := by
  rw [normConv_def, normConv_def, TauCeti.smul_groupConv, normConv_def, normConv_def,
    TauCeti.groupConv_smul, TauCeti.groupConv_assoc]

/-- Product $x_0 x_1 \cdots x_{k-1}$ of an ordered $k$-tuple `x : Fin k → G`. -/
def orderedProd {G : Type*} [Monoid G] {k : ℕ} (x : Fin k → G) : G := (List.ofFn x).prod

/-- Definitional formula for `orderedProd`. -/
theorem orderedProd_def {G : Type*} [Monoid G] {k : ℕ} (x : Fin k → G) :
    orderedProd x = (List.ofFn x).prod := by rfl

/-- `orderedProd` of an empty tuple is `1`. -/
@[simp, grind =]
theorem orderedProd_zero {G : Type*} [Monoid G] (x : Fin 0 → G) : orderedProd x = 1 := by rfl

/-- Recursive head-tail decomposition of `orderedProd`. -/
@[simp, grind =]
theorem orderedProd_succ {G : Type*} [Monoid G] {k : ℕ} (x : Fin (k + 1) → G) :
    orderedProd x = x 0 * orderedProd (Fin.tail x) := by
  rw [orderedProd_def, List.ofFn_succ, List.prod_cons, orderedProd_def]; rfl

/-- Evaluation of `orderedProd` on a pair `![a, b]`. -/
theorem orderedProd_pair {G : Type*} [Monoid G] (a b : G) : orderedProd ![a, b] = a * b := by simp

/-- Monoid homomorphisms commute with `orderedProd`. -/
theorem map_orderedProd {G H : Type*} [Monoid G] [Monoid H] (ψ : G →* H) {k : ℕ}
    (x : Fin k → G) : ψ (orderedProd x) = orderedProd (fun i ↦ ψ (x i)) := by
  induction k with
  | zero => simp
  | succ k ih => rw [orderedProd_succ, map_mul, ih, orderedProd_succ]; rfl

/-- Iterated normalized group convolution $f_0 \ast f_1 \ast \cdots \ast f_{k-1}$ on `G`. -/
noncomputable def finNormConv {G : Type*} [Group G] [Fintype G] :
    ∀ {k : ℕ}, (Fin k → G → ℂ) → G → ℂ
  | 0, _ => fun x ↦
    let _ := Classical.propDecidable (x = 1); if x = 1 then (Fintype.card G : ℂ) else 0
  | 1, f => f 0
  | _ + 2, f => normConv (f 0) (finNormConv (Fin.tail f))

/-- Definitional formula for `finNormConv` on a 1-tuple. -/
theorem finNormConv_one {G : Type*} [Group G] [Fintype G] (f : Fin 1 → G → ℂ) :
    finNormConv f = f 0 := by rfl

/-- Pointwise evaluation of `finNormConv` on a 1-tuple. -/
@[simp, grind =]
theorem finNormConv_one_apply {G : Type*} [Group G] [Fintype G] (f : Fin 1 → G → ℂ) (x : G) :
    finNormConv f x = f 0 x := by rfl

/-- Definitional formula for `finNormConv` on a `(k + 2)`-tuple. -/
theorem finNormConv_succ_succ {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (f : Fin (k + 2) → G → ℂ) :
    finNormConv f = normConv (f 0) (finNormConv (Fin.tail f)) := by rfl

/-- Pointwise evaluation of `finNormConv` on a `(k + 2)`-tuple. -/
@[simp, grind =]
theorem finNormConv_succ_succ_apply {G : Type*} [Group G] [Fintype G] {k : ℕ}
    (f : Fin (k + 2) → G → ℂ) (x : G) :
    finNormConv f x = normConv (f 0) (finNormConv (Fin.tail f)) x := by rfl

/-- Evaluation of `finNormConv` on a pair `![f₁, f₂]`. -/
theorem finNormConv_pair {G : Type*} [Group G] [Fintype G] (f₁ f₂ : G → ℂ) :
    finNormConv ![f₁, f₂] = normConv f₁ f₂ := by rfl

/-- Pointwise formula for the iterated normalized convolution of indicator functions. -/
theorem finNormConv_setIndicator {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (X : Fin (k + 1) → Finset G) (x : G) :
    finNormConv (fun i ↦ setIndicator (X i)) x =
      (Fintype.card G : ℂ)⁻¹ ^ k *
        (#((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) : ℂ) := by
  induction k generalizing x with
  | zero =>
    have hcard : #((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) =
        if x ∈ X 0 then 1 else 0 := by
      split_ifs with hx
      · rw [Finset.card_eq_one]; refine ⟨fun _ ↦ x, ?_⟩; ext y
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Finset.mem_singleton,
          orderedProd_succ, orderedProd_zero, mul_one]
        exact ⟨fun hy ↦ funext fun i ↦ (Fin.ext (by omega) : i = 0) ▸ hy.2,
          fun hy ↦ ⟨fun i ↦ by rw [hy, show i = 0 from Fin.ext (by omega)]; exact hx,
            congrFun hy 0⟩⟩
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro y hy heq
        rw [orderedProd_succ, orderedProd_zero, mul_one] at heq
        exact hx (heq ▸ Fintype.mem_piFinset.mp hy 0)
    rw [finNormConv_one_apply, setIndicator_apply, hcard]; split_ifs <;> simp
  | succ k ih =>
    rw [finNormConv_succ_succ_apply, normConv_apply]
    simp_rw [show (Fin.tail fun i : Fin (k + 2) ↦ setIndicator (X i)) =
      fun i : Fin (k + 1) ↦ setIndicator (X i.succ) from rfl, ih (fun i ↦ X i.succ)]
    let T := Fintype.piFinset fun i : Fin (k + 1) ↦ X i.succ
    have hsum : ∑ u : G, setIndicator (X 0) u * ((Fintype.card G : ℂ)⁻¹ ^ k *
          (#(T.filter fun y ↦ orderedProd y = u⁻¹ * x) : ℂ)) =
        (Fintype.card G : ℂ)⁻¹ ^ k *
          ∑ u ∈ X 0, (#(T.filter fun y ↦ u * orderedProd y = x) : ℂ) := by
      rw [show (∑ u : G, setIndicator (X 0) u * ((Fintype.card G : ℂ)⁻¹ ^ k *
            (#(T.filter fun y ↦ orderedProd y = u⁻¹ * x) : ℂ))) =
          ∑ u : G, if u ∈ X 0 then (Fintype.card G : ℂ)⁻¹ ^ k *
            (#(T.filter fun y ↦ u * orderedProd y = x) : ℂ) else 0 from
          Finset.sum_congr rfl fun u _ ↦ by
            rw [setIndicator_apply]; split_ifs with hu
            · rw [one_mul]; congr 3; ext y; simp [eq_inv_mul_iff_mul_eq]
            · rw [zero_mul],
        Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
    rw [hsum, ← mul_assoc, pow_succ']; congr 1; norm_cast
    let S := (Fintype.piFinset X).filter fun y ↦ orderedProd y = x
    rw [Finset.card_eq_sum_card_fiberwise (s := S) (t := X 0) (f := fun y ↦ y 0) fun y hy ↦ by
      rw [Finset.mem_coe, Finset.mem_filter, Fintype.mem_piFinset] at hy; exact hy.1 0]
    symm; refine Finset.sum_congr rfl fun u hu ↦ Finset.card_bij (fun y _ ↦ Fin.tail y)
      (fun y hy ↦ by
        simp only [S, T, Finset.mem_filter, Fintype.mem_piFinset] at hy ⊢
        exact ⟨fun i ↦ hy.1.1 i.succ,
          by rw [← hy.1.2, ← hy.2]; exact (orderedProd_succ y).symm⟩)
      (fun y₁ hy₁ y₂ hy₂ heq ↦ by
        simp only [Finset.mem_filter] at hy₁ hy₂
        exact funext (Fin.cases (hy₁.2.trans hy₂.2.symm) (congrFun heq)))
      (fun z hz ↦ by
        simp only [T, Finset.mem_filter, Fintype.mem_piFinset] at hz
        refine ⟨Fin.cons u z, ?_, by ext i; simp⟩
        simp only [S, Finset.mem_filter, Fintype.mem_piFinset, orderedProd_succ, Fin.tail_cons]
        exact ⟨⟨Fin.cases hu (fun i ↦ hz.1 i), by simpa using hz.2⟩, rfl⟩)

/-- Pointwise formula for the iterated convolution of `k ≥ 1` indicator functions. -/
theorem finNormConv_setIndicator_of_pos {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Finset G) (x : G) :
    finNormConv (fun i ↦ setIndicator (X i)) x =
      (Fintype.card G : ℂ)⁻¹ ^ (k - 1) *
        (#((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) : ℂ) := by
  cases k with | zero => omega | succ m => exact finNormConv_setIndicator X x

/-- Normalized $L^1$ norm of the iterated convolution of indicator functions. -/
theorem l1Norm_finNormConv_setIndicator {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (X : Fin (k + 1) → Finset G) :
    l1Norm (finNormConv (fun i ↦ setIndicator (X i))) =
      (∏ i : Fin (k + 1), (#(X i) : ℝ)) / (Fintype.card G : ℝ) ^ (k + 1) := by
  rw [l1Norm_def]
  have hnorm : ∑ x : G, ‖finNormConv (fun i ↦ setIndicator (X i)) x‖ =
      (Fintype.card G : ℝ)⁻¹ ^ k *
        ∑ x : G, (#((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) : ℝ) := by
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
    rw [finNormConv_setIndicator, norm_mul, norm_pow, norm_inv,
      Complex.norm_natCast, Complex.norm_natCast]
  have hfibR : ∑ x : G, (#((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) : ℝ) =
      ∏ i : Fin (k + 1), (#(X i) : ℝ) := by
    have hfib : ∑ x : G, #((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) =
        #(Fintype.piFinset X) := by
      simpa using (Finset.card_eq_sum_card_fiberwise (s := Fintype.piFinset X)
        (t := (Finset.univ : Finset G)) (f := orderedProd) fun _ _ ↦ Finset.mem_univ _).symm
    exact_mod_cast hfib.trans (by simp [Fintype.piFinset, Finset.card_pi])
  rw [hnorm, hfibR, div_eq_inv_mul, pow_succ', inv_pow]; ring

/-- Normalized $L^1$ norm of the iterated convolution of `k ≥ 1` indicator functions. -/
theorem l1Norm_finNormConv_setIndicator_of_pos {G : Type*} [Group G] [Fintype G] [DecidableEq G]
    {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Finset G) :
    l1Norm (finNormConv (fun i ↦ setIndicator (X i))) =
      (∏ i : Fin k, (#(X i) : ℝ)) / (Fintype.card G : ℝ) ^ k := by
  cases k with | zero => omega | succ m => exact l1Norm_finNormConv_setIndicator X

/-- Normalized Fourier transform $\widehat{f}(\rho) = |G|^{-1} \widehat{f}^{\mathrm{unnorm}}(\rho)$.
-/
noncomputable def normFourier {G : Type*} [Group G] [Fintype G] (f : G → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) : V →ₗ[ℂ] V :=
  (Fintype.card G : ℂ)⁻¹ • TauCeti.fourierTransform f ρ

/-- Definitional formula for `normFourier`. -/
theorem normFourier_def {G : Type*} [Group G] [Fintype G] (f : G → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    normFourier f ρ = (Fintype.card G : ℂ)⁻¹ • TauCeti.fourierTransform f ρ := by rfl

/-- Pointwise evaluation of `normFourier`. -/
@[simp, grind =]
theorem normFourier_apply {G : Type*} [Group G] [Fintype G] (f : G → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) (v : V) :
    normFourier f ρ v = (Fintype.card G : ℂ)⁻¹ • ∑ x : G, f x • ρ x v := by
  rw [normFourier_def, LinearMap.smul_apply, TauCeti.fourierTransform_apply]

/-- Normalized Fourier transform turns normalized convolution into operator composition. -/
theorem normFourier_normConv {G : Type*} [Group G] [Fintype G] (f₁ f₂ : G → ℂ)
    {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ G V) :
    normFourier (normConv f₁ f₂) ρ = normFourier f₁ ρ ∘ₗ normFourier f₂ ρ := by
  rw [normFourier_def, normConv_def, TauCeti.fourierTransform_smul,
    TauCeti.fourierTransform_groupConv, normFourier_def, normFourier_def, LinearMap.smul_comp,
    LinearMap.comp_smul, smul_smul]

/-- Normalized Fourier transform turns `finNormConv` into ordered operator composition. -/
theorem normFourier_finNormConv {G : Type*} [Group G] [Fintype G] {V : Type*} [AddCommGroup V]
    [Module ℂ V] (ρ : Representation ℂ G V) :
    ∀ {k : ℕ} (f : Fin k → G → ℂ),
      normFourier (finNormConv f) ρ =
        (orderedProd (G := Module.End ℂ V) fun i ↦ normFourier (f i) ρ)
  | 0, f => by
    classical
    have hG : (Fintype.card G : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    ext v; simp only [finNormConv, normFourier_apply, orderedProd_zero]
    rw [Finset.sum_eq_single 1 (fun x _ hx ↦ by simp [hx]) fun h1 ↦ absurd (Finset.mem_univ 1) h1]
    simp [hG, map_one]
  | 1, f => by rw [finNormConv_one, orderedProd_succ, orderedProd_zero, mul_one]
  | k + 2, f => by
    rw [finNormConv_succ_succ, normFourier_normConv, normFourier_finNormConv ρ (Fin.tail f)]
    conv_rhs => rw [orderedProd_succ]
    rfl

end ConvolutionAndFourier

section HilbertSchmidt

/-- Hilbert–Schmidt inner product $\langle A, B \rangle_{\mathrm{HS}} = \mathrm{Tr}(B^\ast A)$. -/
noncomputable def hsInner {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B : W →ₗ[ℂ] W) : ℂ :=
  LinearMap.trace ℂ W (B.adjoint ∘ₗ A)

/-- Definitional formula for `hsInner`. -/
theorem hsInner_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B : W →ₗ[ℂ] W) :
    hsInner A B = LinearMap.trace ℂ W (B.adjoint ∘ₗ A) := by rfl

/-- Squared Hilbert–Schmidt norm $\|A\|_{\mathrm{HS}}^2 = \mathrm{Re}\,\mathrm{Tr}(A^\ast A)$. -/
noncomputable def hsNormSq {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A : W →ₗ[ℂ] W) : ℝ := (hsInner A A).re

/-- Definitional formula for `hsNormSq`. -/
theorem hsNormSq_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A : W →ₗ[ℂ] W) : hsNormSq A = (hsInner A A).re := by rfl

/-- Hilbert–Schmidt norm $\|A\|_{\mathrm{HS}} = \sqrt{\|A\|_{\mathrm{HS}}^2}$. -/
noncomputable def hsNorm {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A : W →ₗ[ℂ] W) : ℝ := Real.sqrt (hsNormSq A)

/-- Definitional formula for `hsNorm`. -/
theorem hsNorm_def {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A : W →ₗ[ℂ] W) : hsNorm A = Real.sqrt (hsNormSq A) := by rfl

private lemma hsInner_eq_sum_inner {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B : W →ₗ[ℂ] W) :
    hsInner A B = ∑ i, ⟪B (stdOrthonormalBasis ℂ W i), A (stdOrthonormalBasis ℂ W i)⟫_ℂ := by
  rw [hsInner_def, LinearMap.trace_eq_sum_inner _ (stdOrthonormalBasis ℂ W)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [LinearMap.comp_apply, LinearMap.adjoint_inner_right]

private lemma hsNormSq_eq_sum_norm_sq {W : Type*} [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (A : W →ₗ[ℂ] W) :
    hsNormSq A = ∑ i, ‖A (stdOrthonormalBasis ℂ W i)‖ ^ 2 := by
  rw [hsNormSq_def, hsInner_eq_sum_inner, Complex.re_sum]
  exact Finset.sum_congr rfl fun i _ ↦ by
    rw [inner_self_eq_norm_sq_to_K]
    change ((‖A (stdOrthonormalBasis ℂ W i)‖ : ℂ) ^ 2).re = _
    rw [← Complex.ofReal_pow, Complex.ofReal_re]

/-- Nonnegativity of `hsNormSq`. -/
theorem hsNormSq_nonneg {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A : W →ₗ[ℂ] W) : 0 ≤ hsNormSq A := by
  rw [hsNormSq_eq_sum_norm_sq]; exact Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `hsInner A A` is real and equals `(hsNormSq A : ℂ)`. -/
theorem hsInner_self {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A : W →ₗ[ℂ] W) : hsInner A A = (hsNormSq A : ℂ) := by
  rw [hsNormSq_eq_sum_norm_sq, hsInner_eq_sum_inner]; push_cast
  exact Finset.sum_congr rfl fun i _ ↦ by rw [inner_self_eq_norm_sq_to_K]; rfl

/-- Left scalar linearity of `hsInner`. -/
theorem hsInner_smul_left {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (c : ℂ) (A B : W →ₗ[ℂ] W) :
    hsInner (c • A) B = c * hsInner A B := by
  rw [hsInner_def, hsInner_def, LinearMap.comp_smul, map_smul, smul_eq_mul]

/-- Right scalar conjugate-linearity of `hsInner`. -/
theorem hsInner_smul_right {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (c : ℂ) (A B : W →ₗ[ℂ] W) :
    hsInner A (c • B) = star c * hsInner A B := by
  rw [hsInner_def, hsInner_def, map_smulₛₗ, LinearMap.smul_comp, map_smul, smul_eq_mul,
    starRingEnd_apply]

/-- Cauchy–Schwarz inequality for the Hilbert–Schmidt inner product. -/
theorem norm_hsInner_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B : W →ₗ[ℂ] W) : ‖hsInner A B‖ ≤ hsNorm A * hsNorm B := by
  let b := stdOrthonormalBasis ℂ W
  have h1 : ‖hsInner A B‖ ≤ ∑ i, ‖B (b i)‖ * ‖A (b i)‖ := by
    rw [hsInner_eq_sum_inner]
    exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ norm_inner_le_norm _ _)
  rw [hsNorm_def, hsNorm_def, ← Real.sqrt_mul (hsNormSq_nonneg A)]
  exact Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans
    ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ ‖B (b i)‖)
      (fun i ↦ ‖A (b i)‖)).trans_eq (by
        rw [← hsNormSq_eq_sum_norm_sq A, ← hsNormSq_eq_sum_norm_sq B, mul_comm])))

/-- Submultiplicativity of squared Hilbert–Schmidt norm. -/
theorem hsNormSq_comp_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B : W →ₗ[ℂ] W) : hsNormSq (A ∘ₗ B) ≤ hsNormSq A * hsNormSq B := by
  let b := stdOrthonormalBasis ℂ W
  have hvec : ∀ v : W, ‖A v‖ ^ 2 ≤ hsNormSq A * ‖v‖ ^ 2 := fun v ↦ by
    have hAv : A v = ∑ j, ⟪b j, v⟫_ℂ • A (b j) := by
      conv_lhs => rw [← b.sum_repr' v]; simp [map_sum, map_smul]
    have hle : ‖A v‖ ≤ ∑ j, ‖⟪b j, v⟫_ℂ‖ * ‖A (b j)‖ := by
      rw [hAv]; exact (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ ↦ (norm_smul _ _).le)
    exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans
      ((Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ ‖⟪b j, v⟫_ℂ‖)
        (fun j ↦ ‖A (b j)‖)).trans_eq (by
          rw [b.sum_sq_norm_inner_right v, ← hsNormSq_eq_sum_norm_sq A, mul_comm]))
  calc hsNormSq (A ∘ₗ B) = ∑ i, ‖A (B (b i))‖ ^ 2 := hsNormSq_eq_sum_norm_sq (A ∘ₗ B)
    _ ≤ ∑ i, hsNormSq A * ‖B (b i)‖ ^ 2 := Finset.sum_le_sum fun i _ ↦ hvec (B (b i))
    _ = hsNormSq A * hsNormSq B := by rw [← Finset.mul_sum, ← hsNormSq_eq_sum_norm_sq B]

/-- Submultiplicativity of the Hilbert–Schmidt norm. -/
theorem hsNorm_comp_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] (A B : W →ₗ[ℂ] W) : hsNorm (A ∘ₗ B) ≤ hsNorm A * hsNorm B := by
  rw [hsNorm_def, hsNorm_def, hsNorm_def, ← Real.sqrt_mul (hsNormSq_nonneg A)]
  exact Real.sqrt_le_sqrt (hsNormSq_comp_le A B)

/-- Submultiplicativity of `hsNormSq` over nonempty ordered products in `Module.End ℂ W`. -/
theorem hsNormSq_orderedProd_le {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] :
    ∀ {k : ℕ} (T : Fin (k + 1) → Module.End ℂ W),
      hsNormSq (orderedProd T) ≤ ∏ i : Fin (k + 1), hsNormSq (T i)
  | 0, T => by rw [orderedProd_succ, orderedProd_zero, mul_one, Fin.prod_univ_one]
  | k + 1, T => by
    rw [orderedProd_succ, Module.End.mul_eq_comp, Fin.prod_univ_succ]
    exact (hsNormSq_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left (hsNormSq_orderedProd_le (Fin.tail T)) (hsNormSq_nonneg _))

/-- Submultiplicativity of `hsNormSq` over ordered products of length `k ≥ 1`. -/
theorem hsNormSq_orderedProd_le_of_pos {W : Type*} [NormedAddCommGroup W] [InnerProductSpace ℂ W]
    [FiniteDimensional ℂ W] {k : ℕ} (hk : 1 ≤ k) (T : Fin k → Module.End ℂ W) :
    hsNormSq (orderedProd T) ≤ ∏ i : Fin k, hsNormSq (T i) := by
  cases k with | zero => omega | succ m => exact hsNormSq_orderedProd_le T

end HilbertSchmidt

section UnitaryParseval

/-- Unitary Parseval identity for `innerFunc`. -/
theorem innerFunc_eq_sum_hsInner {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) (f₁ f₂ : G → ℂ) :
    innerFunc f₁ f₂ = ∑ i : ι, (Module.finrank ℂ (W i) : ℂ) *
      hsInner (normFourier f₁ (ρ i)) (normFourier f₂ (ρ i)) := by
  have hbil := TauCeti.plancherel_bilinear ρ hind hcard f₁ (fun s ↦ star (f₂ s⁻¹))
  simp_rw [inv_inv, TauCeti.fourierTransform_star_inv_eq_adjoint (ρ _) (hunit _)] at hbil
  rw [innerFunc_def, hbil, ← mul_assoc, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [normFourier_def, normFourier_def, hsInner_smul_left, hsInner_smul_right, star_inv₀,
    star_natCast, hsInner_def, ← Module.End.mul_eq_comp, LinearMap.trace_mul_comm]
  simp only [Module.End.mul_eq_comp]; ring

/-- Unitary Parseval identity for `l2NormSq`. -/
theorem l2NormSq_eq_sum_hsNormSq {G ι : Type*} [Group G] [Fintype G] [Fintype ι]
    {W : ι → Type*} [∀ i, NormedAddCommGroup (W i)] [∀ i, InnerProductSpace ℂ (W i)]
    [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ G (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses G))
    (hunit : ∀ i g u v, ⟪ρ i g u, ρ i g v⟫_ℂ = ⟪u, v⟫_ℂ) (f : G → ℂ) :
    l2NormSq f = ∑ i : ι, (Module.finrank ℂ (W i) : ℝ) * hsNormSq (normFourier f (ρ i)) := by
  have h1 := congrArg Complex.re (innerFunc_eq_sum_hsInner ρ hind hcard hunit f f)
  rw [innerFunc_self, Complex.ofReal_re, Complex.re_sum] at h1
  refine h1.trans (Finset.sum_congr rfl fun i _ ↦ ?_)
  rw [hsInner_self, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]

end UnitaryParseval

/-! ### 2. Complete Unitary Families and Semidirect Product Mixing -/

section CompleteUnitaryFamily

open scoped ComplexOrder

private lemma exists_euclideanSpace_linearEquiv_aux :
    ∀ (n : ℕ) (V : Type*) [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
      (H : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ),
      Module.finrank ℂ V = n → H.IsPosSemidef → (∀ x : V, x ≠ 0 → H x x ≠ 0) →
        ∃ e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin n), ∀ x y : V, H x y = ⟪e x, e y⟫_ℂ
  | 0, V, _, _, _, H, hdim, _, _ => by
    have _ : Subsingleton V := Module.finrank_zero_iff.mp hdim
    let e : V ≃ₗ[ℂ] EuclideanSpace ℂ (Fin 0) :=
      { toFun _ := 0, invFun _ := 0, left_inv _ := Subsingleton.elim _ _,
        right_inv _ := Subsingleton.elim _ _, map_add' _ _ := by simp, map_smul' _ _ := by simp }
    exact ⟨e, fun x y ↦ by rw [Subsingleton.elim x 0, Subsingleton.elim y 0]; simp⟩
  | n + 1, V, _, _, _, H, hdim, hpsd, hdef => by
    have _ : Nontrivial V := by
      by_contra hnot; rw [not_nontrivial_iff_subsingleton] at hnot
      have h0 : Module.finrank ℂ V = 0 := Module.finrank_zero_of_subsingleton; omega
    obtain ⟨v₀, hv₀⟩ := exists_ne (0 : V)
    obtain ⟨hre_nonneg, him_zero⟩ := Complex.nonneg_iff.mp (hpsd.isNonneg.nonneg v₀)
    have hv₀_eq : H v₀ v₀ = ((H v₀ v₀).re : ℂ) := Complex.ext rfl him_zero.symm
    have hv₀_re_pos : 0 < (H v₀ v₀).re := lt_of_le_of_ne hre_nonneg fun h0 ↦ hdef v₀ hv₀
      (by rw [hv₀_eq, ← h0, Complex.ofReal_zero])
    let r : ℝ := Real.sqrt (H v₀ v₀).re
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hv₀_re_pos
    let u₀ : V := ((r⁻¹ : ℝ) : ℂ) • v₀
    have hu₀ : H u₀ u₀ = 1 := by
      have h1 : H u₀ v₀ = ((r⁻¹ : ℝ) : ℂ) * H v₀ v₀ := by
        change H (((r⁻¹ : ℝ) : ℂ) • v₀) v₀ = _
        rw [H.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul, Complex.conj_ofReal]
      have hcalc : H u₀ u₀ = ((r⁻¹ * r⁻¹ * (H v₀ v₀).re : ℝ) : ℂ) := by
        change H u₀ (((r⁻¹ : ℝ) : ℂ) • v₀) = _
        rw [(H u₀).map_smul, smul_eq_mul, h1, hv₀_eq, Complex.ofReal_re]; push_cast; ring
      have hrsq : r * r = (H v₀ v₀).re := Real.mul_self_sqrt hv₀_re_pos.le
      rw [hcalc, show r⁻¹ * r⁻¹ * (H v₀ v₀).re = 1 by rw [← hrsq]; field_simp [hr_pos.ne'],
        Complex.ofReal_one]
    let W : Submodule ℂ V := LinearMap.ker (H u₀)
    let φ : V ≃ₗ[ℂ] ℂ × W :=
      { toFun v := (H u₀ v, ⟨v - (H u₀ v) • u₀, by
          change H u₀ (v - (H u₀ v) • u₀) = 0
          rw [LinearMap.map_sub, LinearMap.map_smul, hu₀, smul_eq_mul, mul_one, sub_self]⟩)
        invFun p := p.1 • u₀ + p.2.1, left_inv v := by simp
        right_inv p := by
          have hp2 : H u₀ p.2.1 = 0 := LinearMap.mem_ker.mp p.2.2
          exact Prod.ext (by simp [hp2, hu₀]) (Subtype.ext (by simp [hp2, hu₀]))
        map_add' x y := Prod.ext (map_add _ x y) (Subtype.ext (by simp [map_add]; module))
        map_smul' c x := Prod.ext (map_smul _ c x) (Subtype.ext (by simp [map_smul]; module)) }
    have hW_dim : Module.finrank ℂ W = n := by
      have h1 := φ.finrank_eq; rw [Module.finrank_prod, Module.finrank_self, hdim] at h1; omega
    obtain ⟨eW, heW⟩ := exists_euclideanSpace_linearEquiv_aux n W (H.domRestrict₁₂ W W) hW_dim
      ⟨hpsd.isSymm.domRestrict W, ⟨fun w ↦ hpsd.isNonneg.nonneg w.1⟩⟩
      fun w hw ↦ hdef w.1 fun h ↦ hw (Subtype.ext h)
    let ψ : (ℂ × EuclideanSpace ℂ (Fin n)) ≃ₗ[ℂ] EuclideanSpace ℂ (Fin (n + 1)) :=
      { toFun p := WithLp.toLp 2 (Fin.cons p.1 p.2), invFun y := (y 0, WithLp.toLp 2 (Fin.tail y)),
        left_inv p := Prod.ext (by simp) (by ext i; simp),
        right_inv y := by ext i; exact Fin.cases rfl (fun _ ↦ rfl) i,
        map_add' p q := by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp,
        map_smul' c p := by ext i; refine Fin.cases ?_ (fun _ ↦ ?_) i <;> simp }
    refine ⟨(φ.trans ((LinearEquiv.refl ℂ ℂ).prodCongr eW)).trans ψ, fun x y ↦ ?_⟩
    have hw₁ : H (φ x).2.1 u₀ = 0 := by
      have hsymm := (hpsd.isSymm.eq u₀ (φ x).2.1).symm
      rwa [LinearMap.mem_ker.mp (φ x).2.2, map_zero] at hsymm
    have hx_eq : x = (φ x).1 • u₀ + (φ x).2.1 := (φ.left_inv x).symm
    have hy_eq : y = (φ y).1 • u₀ + (φ y).2.1 := (φ.left_inv y).symm
    have hHxy : H x y = starRingEnd ℂ (H u₀ x) * (H u₀ y) +
        H.domRestrict₁₂ W W (φ x).2 (φ y).2 := by
      conv_lhs => rw [hx_eq, hy_eq]
      rw [H.map_add, LinearMap.add_apply, H.map_smulₛₗ, LinearMap.smul_apply, smul_eq_mul,
        (H u₀).map_add, (H (φ x).2.1).map_add, (H u₀).map_smul, smul_eq_mul, hu₀,
        LinearMap.mem_ker.mp (φ y).2.2, (H (φ x).2.1).map_smul, smul_eq_mul, hw₁]
      change _ = starRingEnd ℂ (H u₀ x) * (H u₀ y) + H (φ x).2.1 (φ y).2.1
      rw [show (φ x).1 = H u₀ x from rfl, show (φ y).1 = H u₀ y from rfl]; ring
    rw [hHxy, heW (φ x).2 (φ y).2]
    change _ + ⟪eW (φ x).2, eW (φ y).2⟫_ℂ = ⟪ψ (H u₀ x, eW (φ x).2), ψ (H u₀ y, eW (φ y).2)⟫_ℂ
    simp_rw [PiLp.inner_apply]; rw [Fin.sum_univ_succ]; simp [ψ, RCLike.inner_apply, mul_comm]

private lemma exists_complete_unitary_family (G : Type*) [Group G] [Finite G] :
    ∃ (d : ConjClasses G → ℕ)
      (ρ : ∀ C : ConjClasses G, Representation ℂ G (EuclideanSpace ℂ (Fin (d C)))),
      (∀ C, (ρ C).IsIrreducible) ∧ (Pairwise fun C D ↦ IsEmpty ((ρ C).Equiv (ρ D))) ∧
        (∀ C g u v, ⟪ρ C g u, ρ C g v⟫_ℂ = ⟪u, v⟫_ℂ) := by
  let _ : NeZero (Nat.card G : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  obtain ⟨d, ρ₀, hirr₀, hind₀, -⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ G
  choose H hinv hpsd hdef using fun C : ConjClasses G ↦
    Representation.exists_isInvariantSesqForm_isPosSemidef_apply_self_ne_zero (ρ₀ C)
  choose e he using fun C : ConjClasses G ↦
    exists_euclideanSpace_linearEquiv_aux (d C) (Fin (d C) → ℂ) (H C)
      (Module.finrank_fin_fun ℂ) (hpsd C) (hdef C)
  let ρ : ∀ C : ConjClasses G, Representation ℂ G (EuclideanSpace ℂ (Fin (d C))) := fun C ↦
    { toFun g := (e C).conj (ρ₀ C g), map_one' := by ext; simp, map_mul' _ _ := by ext; simp }
  have hequiv : ∀ C, (ρ₀ C).Equiv (ρ C) := fun C ↦
    Representation.Equiv.mk (e C) fun g ↦ by ext v; simp [ρ, LinearEquiv.conj_apply]
  refine ⟨d, ρ, fun C ↦ Representation.isIrreducible_of_linearEquiv (e C)
      (fun g v ↦ by simp [ρ, LinearEquiv.conj_apply]) (hirr₀ C),
    fun C D hne ↦ ⟨fun eqv ↦ (hind₀ hne).elim (((hequiv C).trans eqv).trans (hequiv D).symm)⟩,
    fun C g u v ↦ ?_⟩
  have hu : ρ C g u = e C (ρ₀ C g ((e C).symm u)) := by simp [ρ, LinearEquiv.conj_apply]
  have hv : ρ C g v = e C (ρ₀ C g ((e C).symm v)) := by simp [ρ, LinearEquiv.conj_apply]
  rw [hu, hv, ← he C, (hinv C).apply, he C, LinearEquiv.apply_symm_apply,
    LinearEquiv.apply_symm_apply]

end CompleteUnitaryFamily

section SemidirectFourierHelpers

private lemma adjoint_rep_eq_inv {G W : Type*} [Group G] [NormedAddCommGroup W]
    [InnerProductSpace ℂ W] [FiniteDimensional ℂ W] (ρ : Representation ℂ G W)
    (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ) (g : G) : (ρ g).adjoint = ρ g⁻¹ := by
  rw [eq_comm, LinearMap.eq_adjoint_iff]; intro u v
  have h := hunit g (ρ g⁻¹ u) v
  have h1 : ρ g (ρ g⁻¹ u) = u := by
    rw [← LinearMap.comp_apply, ← Module.End.mul_eq_comp, ← map_mul, mul_inv_cancel, map_one]; rfl
  rw [h1] at h; exact h.symm

private lemma hsInner_normFourier_eq {G W : Type*} [Group G] [Fintype G]
    [NormedAddCommGroup W] [InnerProductSpace ℂ W] [FiniteDimensional ℂ W]
    (ρ : Representation ℂ G W) (hunit : ∀ g u v, ⟪ρ g u, ρ g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (f₁ f₂ : G → ℂ) :
    hsInner (normFourier f₁ ρ) (normFourier f₂ ρ) = (Fintype.card G : ℂ)⁻¹ ^ 2 *
      ∑ x : G, ∑ y : G, f₁ x * star (f₂ y) * ρ.character (y⁻¹ * x) := by
  rw [normFourier_def, normFourier_def, hsInner_smul_left, hsInner_smul_right, star_inv₀,
    star_natCast, hsInner_def, TauCeti.fourierTransform_def, TauCeti.fourierTransform_def,
    map_sum]
  simp_rw [← Module.End.mul_eq_comp]; rw [Finset.sum_mul]; simp_rw [Module.End.mul_eq_comp]
  have hterm : ∀ y : G, LinearMap.trace ℂ W ((f₂ y • ρ y).adjoint ∘ₗ ∑ x : G, f₁ x • ρ x) =
      ∑ x : G, f₁ x * star (f₂ y) * ρ.character (y⁻¹ * x) := fun y ↦ by
    rw [map_smulₛₗ, starRingEnd_apply, adjoint_rep_eq_inv ρ hunit y, ← Module.End.mul_eq_comp,
      smul_mul_assoc, Finset.mul_sum, map_smul, map_sum, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun x _ ↦ by
      rw [mul_smul_comm, map_smul, smul_eq_mul, ← map_mul]
      change star (f₂ y) * (f₁ x * ρ.character (y⁻¹ * x)) = _; ring
  simp_rw [map_sum, hterm]; rw [Finset.sum_comm, pow_two, mul_assoc]

private lemma sum_finrank_mul_char_eq_card_ite {H ι : Type*} [Group H] [Fintype H]
    [DecidableEq H] [Fintype ι] {W : ι → Type*} [∀ i, AddCommGroup (W i)]
    [∀ i, Module ℂ (W i)] [∀ i, FiniteDimensional ℂ (W i)]
    (ρ : ∀ i, Representation ℂ H (W i)) [∀ i, (ρ i).IsIrreducible]
    (hind : Pairwise fun i j ↦ IsEmpty ((ρ i).Equiv (ρ j)))
    (hcard : Nat.card ι = Nat.card (ConjClasses H)) (x : H) :
    ∑ i : ι, (Module.finrank ℂ (W i) : ℂ) * (ρ i).character x =
      if x = 1 then (Fintype.card H : ℂ) else 0 := by
  let _ : Invertible (Nat.card H : ℂ) := invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have h1 := TauCeti.ClassFunction.card_conjClass_mul_sum_char_mul_char_inv ρ hind hcard 1 x⁻¹
  have hcard1 : (Nat.card (ConjClasses.mk (1 : H)).carrier : ℂ) = 1 := by
    rw [show (ConjClasses.mk (1 : H)).carrier = {1} by ext; simp]; simp
  rw [hcard1, one_mul, inv_inv] at h1
  simp_rw [Representation.char_one] at h1; rw [h1, Nat.card_eq_fintype_card]
  by_cases hx : x = 1 <;> simp [hx]

private lemma typeI_sum_hsInner {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    [DecidableEq H] {φ : H →* MulAut N} {d : ConjClasses (N ⋊[φ] H) → ℕ}
    (ρ : ∀ C, Representation ℂ (N ⋊[φ] H) (EuclideanSpace ℂ (Fin (d C))))
    (hirr : ∀ C, (ρ C).IsIrreducible)
    (hind : Pairwise fun C D ↦ IsEmpty ((ρ C).Equiv (ρ D)))
    (hunit : ∀ C g u v, ⟪ρ C g u, ρ C g v⟫_ℂ = ⟪u, v⟫_ℂ)
    [Fintype (ConjClasses (N ⋊[φ] H))] [DecidablePred fun C ↦ IsTypeI (ρ C)]
    (f₁ f₂ : (N ⋊[φ] H) → ℂ) :
    ∑ C ∈ Finset.univ.filter (fun C ↦ IsTypeI (ρ C)),
        (d C : ℂ) * hsInner (normFourier f₁ (ρ C)) (normFourier f₂ (ρ C)) =
      (Fintype.card H : ℂ) * (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ 2 *
        ∑ x : N ⋊[φ] H, ∑ y : N ⋊[φ] H, if x.right = y.right then f₁ x * star (f₂ y) else 0 := by
  classical
  let _ : Fintype (ConjClasses H) := Fintype.ofFinite (ConjClasses H)
  let _ : NeZero (Nat.card H : ℂ) := ⟨Nat.cast_ne_zero.mpr Nat.card_pos.ne'⟩
  let _ : Invertible (Nat.card H : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  let _ : Invertible (Nat.card (N ⋊[φ] H) : ℂ) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  obtain ⟨dH, ρH, hirrH, hindH, -⟩ := TauCeti.exists_irreducible_family_conjClasses ℂ H
  let σ : ∀ c : ConjClasses H, Representation ℂ (N ⋊[φ] H) (Fin (dH c) → ℂ) := fun c ↦
    (ρH c).comp (SemidirectProduct.rightHom : (N ⋊[φ] H) →* H)
  have hmatch : ∀ c : ConjClasses H,
      ∃ C : ConjClasses (N ⋊[φ] H), Nonempty ((σ c).Equiv (ρ C)) := fun c ↦
    let _ := (isIrreducible_comp_rightHom_iff (φ := φ) (ρH c)).mpr (hirrH c)
    TauCeti.ClassFunction.exists_nonempty_equiv ρ hind rfl (σ c)
  let I₁ := Finset.univ.filter fun C : ConjClasses (N ⋊[φ] H) ↦ IsTypeI (ρ C)
  let toI₁ : ConjClasses H → {C : ConjClasses (N ⋊[φ] H) // C ∈ I₁} := fun c ↦
    ⟨(hmatch c).choose, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
      (isTypeI_iff_of_equiv (hmatch c).choose_spec.some).mp (isTypeI_comp_rightHom _)⟩⟩
  have hinj : Function.Injective toI₁ := fun c₁ c₂ hEq ↦ by
    have hC : (hmatch c₁).choose = (hmatch c₂).choose := congrArg Subtype.val hEq
    have e₁₂ : (σ c₁).Equiv (σ c₂) := (hmatch c₁).choose_spec.some.trans
      (hC.symm ▸ (hmatch c₂).choose_spec.some.symm)
    by_contra hne
    exact (hindH hne).elim ((nonempty_equiv_comp_rightHom_iff (ρH c₁) (ρH c₂)).mp ⟨e₁₂⟩).some
  have hsurj : Function.Surjective toI₁ := fun ⟨C, hC⟩ ↦ by
    have hCI : IsTypeI (ρ C) := (Finset.mem_filter.mp hC).2
    have hdesc : Representation.IsIrreducible
        ((descendRep (ρ C)).comp (SemidirectProduct.rightHom : (N ⋊[φ] H) →* H)) := by
      rw [comp_rightHom_descendRep_of_isTypeI hCI]; exact hirr C
    let _ := (isIrreducible_comp_rightHom_iff (φ := φ) (descendRep (ρ C))).mp hdesc
    obtain ⟨c, ⟨eH⟩⟩ := TauCeti.ClassFunction.exists_nonempty_equiv ρH hindH rfl (descendRep (ρ C))
    have eLift : (ρ C).Equiv (σ c) := by
      rw [← comp_rightHom_descendRep_of_isTypeI hCI]
      exact (equivCompRightHomEquiv (descendRep (ρ C)) (ρH c)).symm eH
    refine ⟨c, Subtype.ext ?_⟩; by_contra hne
    exact (hind hne).elim (eLift.trans (hmatch c).choose_spec.some).symm
  let eBij := Equiv.ofBijective toI₁ ⟨hinj, hsurj⟩
  rw [← Finset.sum_coe_sort I₁, (Fintype.sum_equiv eBij _ _ fun _ ↦ rfl).symm]
  have hterm : ∀ c : ConjClasses H, (d (eBij c).1 : ℂ) *
        hsInner (normFourier f₁ (ρ (eBij c).1)) (normFourier f₂ (ρ (eBij c).1)) =
      (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ 2 * ∑ x : N ⋊[φ] H, ∑ y : N ⋊[φ] H,
        f₁ x * star (f₂ y) * ((dH c : ℂ) * (ρH c).character (y.right⁻¹ * x.right)) := fun c ↦ by
    have heqv := (hmatch c).choose_spec.some
    have hd : d (eBij c).1 = dH c := by
      have hfin := heqv.toLinearEquiv.finrank_eq
      rw [Module.finrank_fin_fun, finrank_euclideanSpace_fin] at hfin; exact hfin.symm
    have hchar : ∀ g : N ⋊[φ] H, (ρ (eBij c).1).character g = (ρH c).character g.right :=
      fun g ↦ congrFun (Representation.char_iso heqv).symm g
    rw [hsInner_normFourier_eq (ρ (eBij c).1) (hunit (eBij c).1),
      (congrArg Nat.cast hd : (d (eBij c).1 : ℂ) = (dH c : ℂ)),
      mul_left_comm (dH c : ℂ), Finset.mul_sum]
    refine congrArg _ (Finset.sum_congr rfl fun x _ ↦ ?_)
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    rw [hchar (y⁻¹ * x), SemidirectProduct.mul_right, SemidirectProduct.inv_right]; ring
  simp_rw [hterm, ← Finset.mul_sum]; rw [Finset.sum_comm]
  have hsum_in : ∀ x : N ⋊[φ] H, (∑ c : ConjClasses H, ∑ y : N ⋊[φ] H,
        f₁ x * star (f₂ y) * ((dH c : ℂ) * (ρH c).character (y.right⁻¹ * x.right))) =
      (Fintype.card H : ℂ) * ∑ y : N ⋊[φ] H,
        if x.right = y.right then f₁ x * star (f₂ y) else 0 := fun x ↦ by
    rw [Finset.sum_comm, Finset.mul_sum]; refine Finset.sum_congr rfl fun y _ ↦ ?_
    have hfin := sum_finrank_mul_char_eq_card_ite ρH hindH rfl (y.right⁻¹ * x.right)
    simp only [Module.finrank_fin_fun] at hfin
    rw [← Finset.mul_sum, hfin, if_congr (by rw [inv_mul_eq_one, eq_comm]) rfl rfl]
    split_ifs <;> ring
  simp_rw [hsum_in, ← Finset.mul_sum]; ring

private lemma sum_prod_le_prod_sum_nonneg {ι κ : Type*} [Fintype ι] [Nonempty ι]
    (s : Finset κ) (a : κ → ι → ℝ) (ha : ∀ c ∈ s, ∀ i : ι, 0 ≤ a c i) :
    ∑ c ∈ s, ∏ i : ι, a c i ≤ ∏ i : ι, ∑ c ∈ s, a c i := by
  classical
  rw [Finset.prod_univ_sum]
  let constMap : κ → (ι → κ) := fun c _ ↦ c
  have hsub : s.image constMap ⊆ Fintype.piFinset (fun _ : ι ↦ s) := fun f hf ↦ by
    rcases Finset.mem_image.mp hf with ⟨c, hc, rfl⟩; exact Fintype.mem_piFinset.mpr fun _ ↦ hc
  rw [← Finset.sum_image (f := fun f : ι → κ ↦ ∏ i : ι, a (f i) i)
    fun _ _ _ _ h ↦ congrFun h ‹Nonempty ι›.some]
  exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun f hf _ ↦
    Finset.prod_nonneg fun i _ ↦ ha (f i) (Fintype.mem_piFinset.mp hf i) i

private lemma typeII_sum_hsNormSq_finNormConv_le {N H : Type*} [Group N] [Group H] [Fintype N]
    [Fintype H] [DecidableEq N] [DecidableEq H] {φ : H →* MulAut N} {D : ℝ}
    (hG : IsQuasirandomOn φ D) {d : ConjClasses (N ⋊[φ] H) → ℕ}
    (ρ : ∀ C, Representation ℂ (N ⋊[φ] H) (EuclideanSpace ℂ (Fin (d C))))
    (hirr : ∀ C, (ρ C).IsIrreducible)
    (hind : Pairwise fun C D' ↦ IsEmpty ((ρ C).Equiv (ρ D')))
    (hunit : ∀ C g u v, ⟪ρ C g u, ρ C g v⟫_ℂ = ⟪u, v⟫_ℂ)
    (I₂ : Finset (ConjClasses (N ⋊[φ] H))) (hI₂ : ∀ C ∈ I₂, ¬ IsTypeI (ρ C))
    {k : ℕ} (hk : 1 ≤ k) (X : Fin k → Finset (N ⋊[φ] H)) :
    ∑ C ∈ I₂, (d C : ℝ) *
        hsNormSq (normFourier (finNormConv (fun i ↦ setIndicator (X i))) (ρ C)) ≤
      (∏ i : Fin k, (#(X i) : ℝ)) / (D ^ (k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) ^ k) := by
  classical
  let _ : Fintype (ConjClasses (N ⋊[φ] H)) := Fintype.ofFinite (ConjClasses (N ⋊[φ] H))
  let F := finNormConv (fun i ↦ setIndicator (X i))
  let f := fun i ↦ setIndicator (X i)
  have hDpos : 0 < D := hG.pos
  have hterm_le : ∀ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier F (ρ C)) ≤
      D⁻¹ ^ (k - 1) * ∏ i : Fin k, (d C : ℝ) * hsNormSq (normFourier (f i) (ρ C)) := by
    intro C hC
    have hD_le : D ≤ (d C : ℝ) := by
      simpa [finrank_euclideanSpace_fin] using
        hG.le_finrank (ρ C) (isTypeII_iff_not_isTypeI.mpr (hI₂ C hC))
    have hd_nonneg : 0 ≤ (d C : ℝ) := Nat.cast_nonneg _
    have hprod_hs : hsNormSq (normFourier F (ρ C)) ≤
        ∏ i : Fin k, hsNormSq (normFourier (f i) (ρ C)) := by
      rw [show F = finNormConv f from rfl, normFourier_finNormConv]
      exact hsNormSq_orderedProd_le_of_pos hk fun i ↦ normFourier (f i) (ρ C)
    have hpow_d : (d C : ℝ) ≤ D⁻¹ ^ (k - 1) * (d C : ℝ) ^ k := by
      have hmul := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hDpos.le hD_le (k - 1)) hd_nonneg
      rw [← pow_succ, Nat.sub_add_cancel hk] at hmul
      rw [inv_pow, ← div_eq_inv_mul, le_div_iff₀ (pow_pos hDpos _)]
      rwa [mul_comm (d C : ℝ) (D ^ (k - 1))]
    calc (d C : ℝ) * hsNormSq (normFourier F (ρ C))
        ≤ (d C : ℝ) * ∏ i : Fin k, hsNormSq (normFourier (f i) (ρ C)) :=
          mul_le_mul_of_nonneg_left hprod_hs hd_nonneg
      _ ≤ (D⁻¹ ^ (k - 1) * (d C : ℝ) ^ k) * ∏ i : Fin k, hsNormSq (normFourier (f i) (ρ C)) :=
          mul_le_mul_of_nonneg_right hpow_d (Finset.prod_nonneg fun _ _ ↦ hsNormSq_nonneg _)
      _ = D⁻¹ ^ (k - 1) * ∏ i : Fin k, (d C : ℝ) * hsNormSq (normFourier (f i) (ρ C)) := by
          rw [mul_assoc, show (d C : ℝ) ^ k = ∏ _ : Fin k, (d C : ℝ) by simp,
            ← Finset.prod_mul_distrib]
  have : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
  have hDinv : 0 ≤ D⁻¹ ^ (k - 1) := pow_nonneg (inv_nonneg.mpr hDpos.le) _
  have hfactor : ∀ i : Fin k, ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier (f i) (ρ C)) ≤
      (#(X i) : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) := fun i ↦ by
    have hp := l2NormSq_eq_sum_hsNormSq ρ hind rfl hunit (f i)
    simp_rw [finrank_euclideanSpace_fin] at hp; rw [l2NormSq_setIndicator] at hp; rw [hp]
    exact Finset.sum_le_univ_sum_of_nonneg
      fun _ ↦ mul_nonneg (Nat.cast_nonneg _) (hsNormSq_nonneg _)
  have hprod_le : ∏ i : Fin k, ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier (f i) (ρ C)) ≤
      ∏ i : Fin k, (#(X i) : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) :=
    Finset.prod_le_prod₀ (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (Nat.cast_nonneg _) (hsNormSq_nonneg _)) fun i _ ↦ hfactor i
  calc ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier F (ρ C))
      ≤ D⁻¹ ^ (k - 1) * ∑ C ∈ I₂, ∏ i : Fin k, (d C : ℝ) * hsNormSq (normFourier (f i) (ρ C)) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum hterm_le
    _ ≤ D⁻¹ ^ (k - 1) * ∏ i : Fin k, ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier (f i) (ρ C)) :=
        mul_le_mul_of_nonneg_left (sum_prod_le_prod_sum_nonneg I₂ _ fun C _ i ↦
          mul_nonneg (Nat.cast_nonneg _) (hsNormSq_nonneg _)) hDinv
    _ ≤ D⁻¹ ^ (k - 1) * ∏ i : Fin k, (#(X i) : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) :=
        mul_le_mul_of_nonneg_left hprod_le hDinv
    _ = (∏ i : Fin k, (#(X i) : ℝ)) / (D ^ (k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) ^ k) := by
        simp [div_eq_mul_inv, Finset.prod_mul_distrib, inv_pow]; ring

end SemidirectFourierHelpers

/-! ### 3. Main Semidirect Product Mixing, $L^2$, Energy, and Growth Theorems -/

section SemidirectMain

private lemma innerFunc_finNormConv_setIndicator {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {k : ℕ} (hk : 1 ≤ k) (X₀ : Finset G) (X : Fin k → Finset G) :
    innerFunc (finNormConv (fun i ↦ setIndicator (X i))) (setIndicator X₀) =
      (Fintype.card G : ℂ)⁻¹ ^ k *
        (#((X₀ ×ˢ Fintype.piFinset X).filter fun p ↦ orderedProd p.2 = p.1) : ℂ) := by
  rw [innerFunc_def]
  have hterm : ∑ x : G, finNormConv (fun i ↦ setIndicator (X i)) x * star (setIndicator X₀ x) =
      (Fintype.card G : ℂ)⁻¹ ^ (k - 1) *
        ∑ x ∈ X₀, (#((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) : ℂ) := by
    rw [show (∑ x : G, finNormConv (fun i ↦ setIndicator (X i)) x * star (setIndicator X₀ x)) =
        ∑ x : G, if x ∈ X₀ then (Fintype.card G : ℂ)⁻¹ ^ (k - 1) *
          (#((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) : ℂ) else 0 from
        Finset.sum_congr rfl fun x _ ↦ by
          rw [finNormConv_setIndicator_of_pos hk X x, setIndicator_apply]; split_ifs <;> simp,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  have hfib : ∑ x ∈ X₀, #((Fintype.piFinset X).filter fun y ↦ orderedProd y = x) =
      #((X₀ ×ˢ Fintype.piFinset X).filter fun p ↦ orderedProd p.2 = p.1) := by
    simp_rw [Finset.card_filter, Finset.sum_product]
  rw [hterm, ← mul_assoc, ← pow_succ', Nat.sub_add_cancel hk, ← Nat.cast_sum, hfib]

private lemma sum_right_eq_finNormConv_setIndicator {N H : Type*} [Group N] [Group H]
    [Fintype N] [Fintype H] [DecidableEq N] [DecidableEq H] {φ : H →* MulAut N}
    {k : ℕ} (hk : 1 ≤ k) (X₀ : Finset (N ⋊[φ] H)) (X : Fin k → Finset (N ⋊[φ] H)) :
    ∑ x : N ⋊[φ] H, ∑ y : N ⋊[φ] H, (if x.right = y.right then
        finNormConv (fun i ↦ setIndicator (X i)) x * star (setIndicator X₀ y) else 0) =
      (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k - 1) *
        (#((X₀ ×ˢ Fintype.piFinset X).filter fun p ↦
          orderedProd (fun i ↦ (p.2 i).right) = p.1.right) : ℂ) := by
  classical
  have hm : ∀ z : Fin k → N ⋊[φ] H,
      (orderedProd z).right = orderedProd (fun i ↦ (z i).right) :=
    map_orderedProd (SemidirectProduct.rightHom : (N ⋊[φ] H) →* H)
  have hterm : ∀ x : N ⋊[φ] H, ∑ y : N ⋊[φ] H, (if x.right = y.right then
        finNormConv (fun i ↦ setIndicator (X i)) x * star (setIndicator X₀ y) else 0) =
      (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k - 1) * ∑ y ∈ X₀, if x.right = y.right then
        (#((Fintype.piFinset X).filter fun z ↦ orderedProd z = x) : ℂ) else 0 := fun x ↦ by
    rw [show (∑ y : N ⋊[φ] H, if x.right = y.right then
          finNormConv (fun i ↦ setIndicator (X i)) x * star (setIndicator X₀ y) else 0) =
        ∑ y : N ⋊[φ] H, if y ∈ X₀ then (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k - 1) *
          (if x.right = y.right then
            (#((Fintype.piFinset X).filter fun z ↦ orderedProd z = x) : ℂ) else 0) else 0 from
        Finset.sum_congr rfl fun y _ ↦ by
          rw [finNormConv_setIndicator_of_pos hk X x, setIndicator_apply]; split_ifs <;> simp,
      Finset.sum_ite_mem, Finset.univ_inter, Finset.mul_sum]
  simp_rw [hterm, ← Finset.mul_sum]; congr 1; norm_cast; rw [Finset.sum_comm]
  have hinner : ∀ y ∈ X₀, (∑ x : N ⋊[φ] H, if x.right = y.right then
        #((Fintype.piFinset X).filter fun z ↦ orderedProd z = x) else 0) =
      #((Fintype.piFinset X).filter fun z ↦
        orderedProd (fun i ↦ (z i).right) = y.right) := fun y _ ↦ by
    simp_rw [Finset.card_filter]
    rw [Finset.sum_congr rfl fun x _ ↦ show (if x.right = y.right then
          ∑ z ∈ Fintype.piFinset X, (if orderedProd z = x then 1 else 0) else 0) =
        ∑ z ∈ Fintype.piFinset X, (if x.right = y.right then
          (if orderedProd z = x then 1 else 0) else 0) by split_ifs <;> simp,
      Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ ↦ ?_
    rw [Finset.sum_eq_single (orderedProd z)
      (fun x _ hx ↦ by simp [Ne.symm hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
    simp [hm z]
  rw [Finset.sum_congr rfl hinner, Finset.card_filter, Finset.sum_product]
  simp_rw [Finset.card_filter]

private lemma sum_right_eq_finNormConv_self {N H : Type*} [Group N] [Group H] [Fintype N]
    [Fintype H] [DecidableEq N] [DecidableEq H] {φ : H →* MulAut N} {k : ℕ} (hk : 1 ≤ k)
    (X : Fin k → Finset (N ⋊[φ] H)) :
    ∑ x : N ⋊[φ] H, ∑ y : N ⋊[φ] H, (if x.right = y.right then
        finNormConv (fun i ↦ setIndicator (X i)) x *
          star (finNormConv (fun i ↦ setIndicator (X i)) y) else 0) =
      (((Fintype.card (N ⋊[φ] H) : ℝ)⁻¹ ^ (2 * k - 2) *
        (#((Fintype.piFinset X ×ˢ Fintype.piFinset X).filter fun p ↦
          orderedProd (fun i ↦ (p.1 i).right) =
            orderedProd (fun i ↦ (p.2 i).right)) : ℝ) : ℝ) : ℂ) := by
  classical
  have hm : ∀ z : Fin k → N ⋊[φ] H,
      (orderedProd z).right = orderedProd (fun i ↦ (z i).right) :=
    map_orderedProd (SemidirectProduct.rightHom : (N ⋊[φ] H) →* H)
  have hite : ∀ x y : N ⋊[φ] H, (if x.right = y.right then
        finNormConv (fun i ↦ setIndicator (X i)) x *
          star (finNormConv (fun i ↦ setIndicator (X i)) y) else 0) =
      (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (2 * k - 2) *
        if x.right = y.right then
          (#((Fintype.piFinset X).filter fun z ↦ orderedProd z = x) : ℂ) *
            (#((Fintype.piFinset X).filter fun w ↦ orderedProd w = y) : ℂ) else 0 := fun x y ↦ by
    split_ifs
    · rw [finNormConv_setIndicator_of_pos hk X x, finNormConv_setIndicator_of_pos hk X y]
      simp only [star_mul', star_pow, star_inv₀, star_natCast]
      rw [show (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (2 * k - 2) =
        (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k - 1) *
          (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k - 1) by
            rw [← pow_add, show k - 1 + (k - 1) = 2 * k - 2 by omega]]; ring
    · rw [mul_zero]
  simp_rw [hite, ← Finset.mul_sum]; push_cast; congr 1; norm_cast
  simp_rw [Finset.card_filter, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_congr rfl fun x _ ↦ Finset.sum_congr rfl fun y _ ↦
    show (if x.right = y.right then ∑ z ∈ Fintype.piFinset X, ∑ w ∈ Fintype.piFinset X,
        (if orderedProd z = x then 1 else 0) * (if orderedProd w = y then 1 else 0) else 0) =
      ∑ z ∈ Fintype.piFinset X, ∑ w ∈ Fintype.piFinset X, if x.right = y.right then
        (if orderedProd z = x then 1 else 0) * (if orderedProd w = y then 1 else 0) else 0 by
      split_ifs <;> simp,
    Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm, Finset.sum_product]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  rw [Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ ↦ ?_
  simp_rw [show ∀ x : N ⋊[φ] H, (∑ y : N ⋊[φ] H, if x.right = y.right then
      (if orderedProd z = x then 1 else 0) * (if orderedProd w = y then 1 else 0) else 0) =
      if x.right = (orderedProd w).right then (if orderedProd z = x then 1 else 0) else 0 from
    fun x ↦ by rw [Finset.sum_eq_single (orderedProd w)
      (fun y _ hy ↦ by simp [Ne.symm hy]) (fun h ↦ absurd (Finset.mem_univ _) h)]; simp]
  rw [Finset.sum_eq_single (orderedProd z)
    (fun x _ hx ↦ by simp [Ne.symm hx]) (fun h ↦ absurd (Finset.mem_univ _) h)]
  simp [hm z, hm w]

/-- **Semidirect product mixing theorem**:
if $N \rtimes_\varphi H$ is $D$-quasirandom on $N$, $k \ge 2$, and
$X_0, X_1, \dots, X_k \subseteq N \rtimes_\varphi H$, then
$\lvert \mathcal{M}_k - |N|^{-1}\dot{\mathcal{M}}_k \rvert \le
\sqrt{|G|^{k-1}|X_0||X_1|\cdots|X_k| / D^{k-1}}$. -/
theorem semidirect_mixing {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    [DecidableEq N] [DecidableEq H] {φ : H →* MulAut N} {D : ℝ} (hG : IsQuasirandomOn φ D)
    {k : ℕ} (hk : 2 ≤ k) (X₀ : Finset (N ⋊[φ] H)) (X : Fin k → Finset (N ⋊[φ] H)) :
    |(#((X₀ ×ˢ Fintype.piFinset X).filter fun p ↦ orderedProd p.2 = p.1) : ℝ) -
        (#((X₀ ×ˢ Fintype.piFinset X).filter fun p ↦
          orderedProd (fun i ↦ (p.2 i).right) = p.1.right) : ℝ) /
          (Fintype.card N : ℝ)| ≤
      Real.sqrt ((Fintype.card (N ⋊[φ] H) : ℝ) ^ (k - 1) * (#X₀ : ℝ) *
        (∏ i : Fin k, (#(X i) : ℝ)) / D ^ (k - 1)) := by
  classical
  let _ : Fintype (ConjClasses (N ⋊[φ] H)) := Fintype.ofFinite (ConjClasses (N ⋊[φ] H))
  have hk1 : 1 ≤ k := by omega
  obtain ⟨d, ρ, hirr, hind, hunit⟩ := exists_complete_unitary_family (N ⋊[φ] H)
  let F := finNormConv (fun i ↦ setIndicator (X i))
  let f₀ := setIndicator X₀
  have hparseval := innerFunc_eq_sum_hsInner ρ hind rfl hunit F f₀
  simp_rw [finrank_euclideanSpace_fin] at hparseval
  let I₁ := Finset.univ.filter fun C : ConjClasses (N ⋊[φ] H) ↦ IsTypeI (ρ C)
  let I₂ := Finset.univ.filter fun C : ConjClasses (N ⋊[φ] H) ↦ ¬ IsTypeI (ρ C)
  have hsplit := hparseval.trans (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun C : ConjClasses (N ⋊[φ] H) ↦ IsTypeI (ρ C))
    (f := fun C ↦ (d C : ℂ) * hsInner (normFourier F (ρ C)) (normFourier f₀ (ρ C)))).symm
  let Mk := #((X₀ ×ˢ Fintype.piFinset X).filter fun p ↦ orderedProd p.2 = p.1)
  let Mdotk := #((X₀ ×ˢ Fintype.piFinset X).filter fun p ↦
    orderedProd (fun i ↦ (p.2 i).right) = p.1.right)
  have hI₁_eq : ∑ C ∈ I₁, (d C : ℂ) * hsInner (normFourier F (ρ C)) (normFourier f₀ (ρ C)) =
      (Fintype.card H : ℂ) * (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k + 1) * (Mdotk : ℂ) := by
    rw [typeI_sum_hsInner ρ hirr hind hunit, sum_right_eq_finNormConv_setIndicator hk1 X₀ X,
      show (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k + 1) = (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ 2 *
        (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k - 1) by
          rw [← pow_add, show 2 + (k - 1) = k + 1 by omega]]; ring
  let err := ∑ C ∈ I₂, (d C : ℂ) * hsInner (normFourier F (ρ C)) (normFourier f₀ (ρ C))
  have herr_norm : ‖err‖ ≤ Real.sqrt ((#X₀ : ℝ) * (∏ i : Fin k, (#(X i) : ℝ)) /
      (D ^ (k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) ^ (k + 1))) := by
    have h1 : ‖err‖ ≤ ∑ C ∈ I₂, (Real.sqrt (d C) * hsNorm (normFourier F (ρ C))) *
        (Real.sqrt (d C) * hsNorm (normFourier f₀ (ρ C))) :=
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun C _ ↦ by
        rw [norm_mul, Complex.norm_natCast]
        refine (mul_le_mul_of_nonneg_left (norm_hsInner_le _ _) (Nat.cast_nonneg _)).trans_eq ?_
        conv_lhs => rw [← Real.mul_self_sqrt (Nat.cast_nonneg (d C))]
        ring)
    have hsq_sum : ∀ g : (N ⋊[φ] H) → ℂ,
        ∑ C ∈ I₂, (Real.sqrt (d C) * hsNorm (normFourier g (ρ C))) ^ 2 =
          ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier g (ρ C)) := fun g ↦
      Finset.sum_congr rfl fun _ _ ↦ by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg _), hsNorm_def, Real.sq_sqrt (hsNormSq_nonneg _)]
    have hbound_conv : ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier F (ρ C)) ≤
        (∏ i : Fin k, (#(X i) : ℝ)) / (D ^ (k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) ^ k) :=
      typeII_sum_hsNormSq_finNormConv_le hG ρ hirr hind hunit I₂
        (fun C hC ↦ (Finset.mem_filter.mp hC).2) hk1 X
    have hbound_f₀ : ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier f₀ (ρ C)) ≤
        (#X₀ : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) := by
      have hp := l2NormSq_eq_sum_hsNormSq ρ hind rfl hunit f₀
      simp_rw [finrank_euclideanSpace_fin] at hp; rw [l2NormSq_setIndicator] at hp; rw [hp]
      exact Finset.sum_le_univ_sum_of_nonneg fun _ ↦
        mul_nonneg (Nat.cast_nonneg _) (hsNormSq_nonneg _)
    have hcs := Finset.sum_mul_sq_le_sq_mul_sq I₂
      (fun C ↦ Real.sqrt (d C) * hsNorm (normFourier F (ρ C)))
      (fun C ↦ Real.sqrt (d C) * hsNorm (normFourier f₀ (ρ C)))
    rw [hsq_sum F, hsq_sum f₀] at hcs
    refine Real.le_sqrt_of_sq_le ((pow_le_pow_left₀ (norm_nonneg _) h1 2).trans (hcs.trans ?_))
    refine (mul_le_mul hbound_conv hbound_f₀
      (Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hsNormSq_nonneg _))
      (div_nonneg (Finset.prod_nonneg fun _ _ ↦ Nat.cast_nonneg _)
        (mul_nonneg (pow_nonneg hG.pos.le _) (pow_nonneg (Nat.cast_nonneg _) _)))).trans_eq ?_
    rw [pow_succ]; ring
  have hdiff_C : (Mk : ℂ) - (Fintype.card H : ℂ) * (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ *
      (Mdotk : ℂ) = (Fintype.card (N ⋊[φ] H) : ℂ) ^ k * err := by
    have hGne : (Fintype.card (N ⋊[φ] H) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have hsp : (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ k * (Mk : ℂ) =
        (Fintype.card H : ℂ) * (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k + 1) * (Mdotk : ℂ) + err := by
      rw [← innerFunc_finNormConv_setIndicator hk1 X₀ X, ← hI₁_eq]; exact hsplit
    have hmul := congrArg ((Fintype.card (N ⋊[φ] H) : ℂ) ^ k * ·) hsp
    rw [mul_add, ← mul_assoc, ← mul_pow, mul_inv_cancel₀ hGne, one_pow, one_mul,
      show (Fintype.card (N ⋊[φ] H) : ℂ) ^ k * ((Fintype.card H : ℂ) *
        (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ ^ (k + 1) * (Mdotk : ℂ)) =
        (Fintype.card H : ℂ) * (Fintype.card (N ⋊[φ] H) : ℂ)⁻¹ * (Mdotk : ℂ) by
          rw [pow_succ', inv_pow]; field_simp [hGne]] at hmul
    exact sub_eq_iff_eq_add'.mpr hmul
  have hcardG_C : (Fintype.card (N ⋊[φ] H) : ℂ) = (Fintype.card N : ℂ) * (Fintype.card H : ℂ) :=
    by exact_mod_cast fintype_card_semidirectProduct φ
  have hGpos : (0 : ℝ) < Fintype.card (N ⋊[φ] H) := Nat.cast_pos.mpr Fintype.card_pos
  have hdiff_R : ‖((Mk : ℝ) - (Mdotk : ℝ) / (Fintype.card N : ℝ) : ℝ)‖ =
      (Fintype.card (N ⋊[φ] H) : ℝ) ^ k * ‖err‖ := by
    have hreal : (((Mk : ℝ) - (Mdotk : ℝ) / (Fintype.card N : ℝ) : ℝ) : ℂ) =
        (Fintype.card (N ⋊[φ] H) : ℂ) ^ k * err := by
      rw [← hdiff_C]; push_cast; rw [hcardG_C]
      field_simp [Nat.cast_ne_zero.mpr Fintype.card_pos.ne']
    rw [← Complex.norm_real, hreal, norm_mul, norm_pow, Complex.norm_natCast]
  rw [← Real.norm_eq_abs, hdiff_R]
  refine (mul_le_mul_of_nonneg_left herr_norm (pow_nonneg hGpos.le k)).trans_eq ?_
  rw [← Real.sqrt_sq (pow_nonneg hGpos.le k), ← Real.sqrt_mul (sq_nonneg _)]
  congr 1
  rw [show ((Fintype.card (N ⋊[φ] H) : ℝ) ^ k) ^ 2 = (Fintype.card (N ⋊[φ] H) : ℝ) ^ (k - 1) *
      (Fintype.card (N ⋊[φ] H) : ℝ) ^ (k + 1) by
        rw [← pow_mul, ← pow_add, show k * 2 = k - 1 + (k + 1) by omega],
    mul_div_assoc', mul_comm ((Fintype.card (N ⋊[φ] H) : ℝ) ^ (k - 1)), mul_assoc,
    mul_comm (D ^ (k - 1)), mul_div_mul_left _ _ (pow_ne_zero (k + 1) hGpos.ne')]; ring

/-- **Semidirect product $L^2$-norm bounds**:
for $k \ge 2$ and subsets $X_0, \dots, X_{k-1} \subseteq N \rtimes_\varphi H$,
$\frac{|H|\dot{\mathcal{N}}_k}{|G|^{2k}} \le \|1_{X_0} \ast \cdots \ast 1_{X_{k-1}}\|_2^2 \le
\frac{|H|\dot{\mathcal{N}}_k}{|G|^{2k}} + \frac{|X_0|\cdots|X_{k-1}|}{D^{k-1}|G|^k}$. -/
theorem semidirect_conv_l2_bounds {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    [DecidableEq N] [DecidableEq H] {φ : H →* MulAut N} {D : ℝ} (hG : IsQuasirandomOn φ D)
    {k : ℕ} (hk : 2 ≤ k) (X : Fin k → Finset (N ⋊[φ] H)) :
    (Fintype.card H : ℝ) * (#((Fintype.piFinset X ×ˢ Fintype.piFinset X).filter fun p ↦
        orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) : ℝ) /
        (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k) ≤
      l2NormSq (finNormConv (fun i ↦ setIndicator (X i))) ∧
    l2NormSq (finNormConv (fun i ↦ setIndicator (X i))) ≤
      (Fintype.card H : ℝ) * (#((Fintype.piFinset X ×ˢ Fintype.piFinset X).filter fun p ↦
          orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) : ℝ) /
          (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k) +
        (∏ i : Fin k, (#(X i) : ℝ)) / (D ^ (k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) ^ k) := by
  classical
  let _ : Fintype (ConjClasses (N ⋊[φ] H)) := Fintype.ofFinite (ConjClasses (N ⋊[φ] H))
  have hk1 : 1 ≤ k := by omega
  obtain ⟨d, ρ, hirr, hind, hunit⟩ := exists_complete_unitary_family (N ⋊[φ] H)
  let F := finNormConv (fun i ↦ setIndicator (X i))
  have hl2 := l2NormSq_eq_sum_hsNormSq ρ hind rfl hunit F
  simp_rw [finrank_euclideanSpace_fin] at hl2
  let I₁ := Finset.univ.filter fun C : ConjClasses (N ⋊[φ] H) ↦ IsTypeI (ρ C)
  let I₂ := Finset.univ.filter fun C : ConjClasses (N ⋊[φ] H) ↦ ¬ IsTypeI (ρ C)
  have hsplit := hl2.trans (Finset.sum_filter_add_sum_filter_not (s := Finset.univ)
    (p := fun C : ConjClasses (N ⋊[φ] H) ↦ IsTypeI (ρ C))
    (f := fun C ↦ (d C : ℝ) * hsNormSq (normFourier F (ρ C)))).symm
  let Ndotk := #((Fintype.piFinset X ×ˢ Fintype.piFinset X).filter fun p ↦
    orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right))
  have hI₁_eq : ∑ C ∈ I₁, (d C : ℝ) * hsNormSq (normFourier F (ρ C)) =
      (Fintype.card H : ℝ) * (Ndotk : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k) := by
    have hre := congrArg Complex.re (typeI_sum_hsInner ρ hirr hind hunit F F)
    rw [Complex.re_sum, Finset.sum_congr rfl (fun C _ ↦ by
        rw [hsInner_self, ← Complex.ofReal_natCast, ← Complex.ofReal_mul, Complex.ofReal_re]),
      sum_right_eq_finNormConv_self hk1 X] at hre
    simp only [← Complex.ofReal_natCast, ← Complex.ofReal_inv, ← Complex.ofReal_pow,
      ← Complex.ofReal_mul, Complex.ofReal_re] at hre
    rw [hre, mul_assoc, ← mul_assoc _ ((Fintype.card (N ⋊[φ] H) : ℝ)⁻¹ ^ (2 * k - 2)),
      ← pow_add, show 2 + (2 * k - 2) = 2 * k by omega, inv_pow, div_eq_mul_inv]; ring
  have hI₂_nonneg : 0 ≤ ∑ C ∈ I₂, (d C : ℝ) * hsNormSq (normFourier F (ρ C)) :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg (Nat.cast_nonneg _) (hsNormSq_nonneg _)
  have hI₂_le := typeII_sum_hsNormSq_finNormConv_le hG ρ hirr hind hunit I₂
    (fun C hC ↦ (Finset.mem_filter.mp hC).2) hk1 X
  refine ⟨?_, ?_⟩ <;> [rw [hsplit, hI₁_eq]; rw [hsplit, hI₁_eq]] <;> linarith

/-- Right-projection multiplicative energy $\dot{E}(X, Y) =
\#\{(x_1, x_2, y_1, y_2) \in X^2 \times Y^2 : \dot{x}_1 \dot{y}_1 = \dot{x}_2 \dot{y}_2\}$. -/
def rightMulEnergy {N H : Type*} [Group N] [Group H] [DecidableEq H] {φ : H →* MulAut N}
    (X Y : Finset (N ⋊[φ] H)) : ℕ :=
  #(((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter fun p ↦ p.1.1.right * p.2.1.right = p.1.2.right * p.2.2.right)

/-- Definitional formula for `rightMulEnergy`. -/
theorem rightMulEnergy_def {N H : Type*} [Group N] [Group H] [DecidableEq H]
    {φ : H →* MulAut N} (X Y : Finset (N ⋊[φ] H)) :
    rightMulEnergy X Y =
      #(((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter fun p ↦
        p.1.1.right * p.2.1.right = p.1.2.right * p.2.2.right) := by rfl

/-- **Semidirect product energy bounds**:
$\frac{|H|}{|G|}\dot{E}(X, Y) \le E(X, Y) \le \frac{|H|}{|G|}\dot{E}(X, Y) + \frac{|G|}{D}|X||Y|$.
-/
theorem semidirect_energy_bounds {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    [DecidableEq N] [DecidableEq H] {φ : H →* MulAut N} {D : ℝ} (hG : IsQuasirandomOn φ D)
    (X Y : Finset (N ⋊[φ] H)) :
    (Fintype.card H : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) * (rightMulEnergy X Y : ℝ) ≤
        (Finset.mulEnergy X Y : ℝ) ∧
      (Finset.mulEnergy X Y : ℝ) ≤
        (Fintype.card H : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) * (rightMulEnergy X Y : ℝ) +
          (Fintype.card (N ⋊[φ] H) : ℝ) / D * (#X : ℝ) * (#Y : ℝ) := by
  classical
  let XY : Fin 2 → Finset (N ⋊[φ] H) := ![X, Y]
  let P := Fintype.piFinset XY
  have h2 := semidirect_conv_l2_bounds hG (k := 2) (by omega) XY
  have hord2 : ∀ u : Fin 2 → N ⋊[φ] H, orderedProd u = u 0 * u 1 := fun u ↦ by
    rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]; rfl
  have hbij_Q : ∀ (Q : (N ⋊[φ] H) → (N ⋊[φ] H) → Prop) [DecidableRel Q],
      #((P ×ˢ P).filter fun p ↦ Q (orderedProd p.1) (orderedProd p.2)) =
        #(((X ×ˢ X) ×ˢ (Y ×ˢ Y)).filter fun p ↦ Q (p.1.1 * p.2.1) (p.1.2 * p.2.2)) := by
    intro Q _
    refine Finset.card_bij (fun p _ ↦ ((p.1 0, p.2 0), (p.1 1, p.2 1)))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, P, XY] at hp ⊢
      exact ⟨⟨⟨hp.1.1.1, hp.1.2.1⟩, ⟨hp.1.1.2, hp.1.2.2⟩⟩, hord2 p.1 ▸ hord2 p.2 ▸ hp.2⟩
    · exact Prod.ext
        (funext fun i ↦ by fin_cases i <;> [exact congrArg (·.1.1) h; exact congrArg (·.2.1) h])
        (funext fun i ↦ by fin_cases i <;> [exact congrArg (·.1.2) h; exact congrArg (·.2.2) h])
    · simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(![q.1.1, q.2.1], ![q.1.2, q.2.2]), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset,
        Fin.forall_fin_two, Matrix.cons_val_zero, Matrix.cons_val_one, P, XY]
      rw [hord2, hord2]; exact ⟨⟨⟨hq.1.1.1, hq.1.2.1⟩, ⟨hq.1.1.2, hq.1.2.2⟩⟩, hq.2⟩
  have hGpos : (0 : ℝ) < Fintype.card (N ⋊[φ] H) := Nat.cast_pos.mpr Fintype.card_pos
  have hl2_eq : l2NormSq (finNormConv (fun i ↦ setIndicator (XY i))) =
      (Finset.mulEnergy X Y : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) ^ 3 := by
    rw [l2NormSq_def]
    have hnorm : ∑ z : N ⋊[φ] H, ‖finNormConv (fun i ↦ setIndicator (XY i)) z‖ ^ 2 =
        (Fintype.card (N ⋊[φ] H) : ℝ)⁻¹ ^ 2 *
          ∑ z : N ⋊[φ] H, (#(P.filter fun y ↦ orderedProd y = z) : ℝ) ^ 2 := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun z _ ↦ ?_
      rw [finNormConv_setIndicator (k := 1) XY z, norm_mul, pow_one, norm_inv,
        Complex.norm_natCast, Complex.norm_natCast]; ring
    have hfib : ∑ z : N ⋊[φ] H, (#(P.filter fun y ↦ orderedProd y = z)) ^ 2 =
        Finset.mulEnergy X Y := by
      rw [Finset.mulEnergy_eq_sum_sq]
      refine Finset.sum_congr rfl fun z _ ↦ congrArg (· ^ 2) ?_
      refine Finset.card_bij (fun y _ ↦ (y 0, y 1)) (fun y hy ↦ ?_)
        (fun y₁ _ y₂ _ h ↦ ?_) (fun p hp ↦ ?_)
      · simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_product, P, XY] at hy ⊢
        exact ⟨hy.1, hord2 y ▸ hy.2⟩
      · exact funext fun i ↦ by
          fin_cases i <;> [exact congrArg Prod.fst h; exact congrArg Prod.snd h]
      · simp only [Finset.mem_filter, Finset.mem_product] at hp
        refine ⟨![p.1, p.2], ?_, rfl⟩
        simp only [Finset.mem_filter, Fintype.mem_piFinset, Fin.forall_fin_two,
          Matrix.cons_val_zero, Matrix.cons_val_one, P, XY]
        exact ⟨hp.1, (hord2 ![p.1, p.2]).trans hp.2⟩
    rw [hnorm, show ∑ z : N ⋊[φ] H, (#(P.filter fun y ↦ orderedProd y = z) : ℝ) ^ 2 =
      (Finset.mulEnergy X Y : ℝ) by exact_mod_cast hfib]
    field_simp [hGpos.ne']
  have hNdot_eq : #((P ×ˢ P).filter fun p ↦
        orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) =
      rightMulEnergy X Y := by
    have hm : ∀ z : Fin 2 → N ⋊[φ] H,
        (orderedProd z).right = orderedProd (fun i ↦ (z i).right) :=
      map_orderedProd (SemidirectProduct.rightHom : (N ⋊[φ] H) →* H)
    rw [rightMulEnergy_def]
    refine (congrArg Finset.card (by ext p; simp only [Finset.mem_filter, ← hm])).trans
      ((hbij_Q fun a b ↦ a.right = b.right).trans (congrArg Finset.card (by ext p; simp)))
  dsimp only [P] at hNdot_eq; rw [hl2_eq, hNdot_eq] at h2
  have hG3pos : (0 : ℝ) < (Fintype.card (N ⋊[φ] H) : ℝ) ^ 3 := pow_pos hGpos 3
  refine ⟨((mul_le_mul_of_nonneg_right h2.1 hG3pos.le).trans_eq' (by field_simp [hGpos.ne'])
      ).trans_eq (by field_simp [hGpos.ne']),
    ((mul_le_mul_of_nonneg_right h2.2 hG3pos.le).trans_eq ?_).trans_eq'
      (by field_simp [hGpos.ne'])⟩
  rw [show (∏ i : Fin 2, (#(XY i) : ℝ)) = (#X : ℝ) * (#Y : ℝ) by simp [Fin.prod_univ_two, XY],
    show (2 * 2 : ℕ) = 4 by rfl, show (2 - 1 : ℕ) = 1 by rfl, pow_one]
  field_simp [hGpos.ne', hG.pos.ne']

/-- **Support-size lower bound (division-free form)**:
if `f` vanishes outside `Z`, then $\|f\|_1^2 |G| \le |Z| \|f\|_2^2$. -/
theorem l1Norm_sq_mul_card_le_card_mul_l2NormSq {G : Type*} [Fintype G]
    (Z : Finset G) (f : G → ℂ) (hf : ∀ x, x ∉ Z → f x = 0) :
    (l1Norm f) ^ 2 * (Fintype.card G : ℝ) ≤ (#Z : ℝ) * l2NormSq f := by
  by_cases hG : Fintype.card G = 0
  · simp [l1Norm_def, l2NormSq_def, hG]
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hG)
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Z (fun _ ↦ (1 : ℝ)) (fun x ↦ ‖f x‖)
  simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at hcs
  rw [l1Norm_def, l2NormSq_def,
    (Finset.sum_subset (Finset.subset_univ Z) fun x _ hx ↦ by simp [hf x hx]).symm,
    (Finset.sum_subset (Finset.subset_univ Z) fun x _ hx ↦ by simp [hf x hx]).symm, mul_pow]
  calc ((Fintype.card G : ℝ)⁻¹ ^ 2 * (∑ x ∈ Z, ‖f x‖) ^ 2) * (Fintype.card G : ℝ)
      = (Fintype.card G : ℝ)⁻¹ * (∑ x ∈ Z, ‖f x‖) ^ 2 := by field_simp [hGpos.ne']
    _ ≤ (Fintype.card G : ℝ)⁻¹ * ((#Z : ℝ) * ∑ x ∈ Z, ‖f x‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hcs (inv_nonneg.mpr hGpos.le)
    _ = (#Z : ℝ) * ((Fintype.card G : ℝ)⁻¹ * ∑ x ∈ Z, ‖f x‖ ^ 2) := by ring

/-- **Support-size lower bound (quotient form)**:
if `f` vanishes outside `Z`, then $|Z| \ge |G| \|f\|_1^2 / \|f\|_2^2$. -/
theorem card_ge_card_mul_l1_sq_div_l2_sq {G : Type*} [Fintype G]
    (Z : Finset G) (f : G → ℂ) (hf : ∀ x, x ∉ Z → f x = 0) :
    (Fintype.card G : ℝ) * (l1Norm f) ^ 2 / l2NormSq f ≤ (#Z : ℝ) := by
  by_cases hl2 : l2NormSq f = 0
  · simp [hl2]
  rw [div_le_iff₀ (lt_of_le_of_ne (l2NormSq_nonneg f) (Ne.symm hl2)), mul_comm (Fintype.card G : ℝ)]
  exact l1Norm_sq_mul_card_le_card_mul_l2NormSq Z f hf

/-- Product finset $X_0 X_1 \cdots X_{k-1} \subseteq G$ of a tuple `X : Fin k → Finset G`. -/
def prodFinset {G : Type*} [Monoid G] [DecidableEq G] {k : ℕ} (X : Fin k → Finset G) :
    Finset G :=
  (Fintype.piFinset X).image orderedProd

/-- Definitional formula for `prodFinset`. -/
theorem prodFinset_def {G : Type*} [Monoid G] [DecidableEq G] {k : ℕ} (X : Fin k → Finset G) :
    prodFinset X = (Fintype.piFinset X).image orderedProd := by rfl

/-- Membership characterization for `prodFinset`. -/
@[simp, grind =]
theorem mem_prodFinset {G : Type*} [Monoid G] [DecidableEq G] {k : ℕ}
    (X : Fin k → Finset G) (x : G) :
    x ∈ prodFinset X ↔ ∃ y ∈ Fintype.piFinset X, orderedProd y = x := by
  rw [prodFinset_def, Finset.mem_image]

/-- For a pair `![X, Y]`, `prodFinset ![X, Y]` equals `X * Y`. -/
theorem prodFinset_pair {G : Type*} [Monoid G] [DecidableEq G] (X Y : Finset G) :
    prodFinset ![X, Y] = X * Y := by
  ext z; rw [mem_prodFinset, Finset.mem_mul]; constructor
  · rintro ⟨y, hy, rfl⟩; rw [Fintype.mem_piFinset] at hy
    exact ⟨y 0, hy 0, y 1, hy 1, by
      rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one]; rfl⟩
  · rintro ⟨a, ha, b, hb, rfl⟩
    exact ⟨![a, b], Fintype.mem_piFinset.mpr fun i ↦ by fin_cases i <;> assumption,
      orderedProd_pair a b⟩

/-- **Semidirect product growth theorem**:
for $k \ge 2$ and $X_0, \dots, X_{k-1} \subseteq N \rtimes_\varphi H$,
$|X_0 \cdots X_{k-1}| \ge \frac{1}{2} \min\Bigl(
\frac{|N|}{\dot{\mathcal{N}}_k} \prod_i |X_i|^2,\;
\frac{D^{k-1}}{|G|^{k-1}} \prod_i |X_i|\Bigr)$. -/
theorem semidirect_product_growth {N H : Type*} [Group N] [Group H] [Fintype N] [Fintype H]
    [DecidableEq N] [DecidableEq H] {φ : H →* MulAut N} {D : ℝ} (hG : IsQuasirandomOn φ D)
    {k : ℕ} (hk : 2 ≤ k) (X : Fin k → Finset (N ⋊[φ] H)) :
    (#(prodFinset X) : ℝ) ≥ (1 / 2 : ℝ) * min
      ((Fintype.card N : ℝ) /
        (#((Fintype.piFinset X ×ˢ Fintype.piFinset X).filter fun p ↦
          orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) : ℝ) *
        (∏ i : Fin k, (#(X i) : ℝ) ^ 2))
      (D ^ (k - 1) / (Fintype.card (N ⋊[φ] H) : ℝ) ^ (k - 1) *
        (∏ i : Fin k, (#(X i) : ℝ))) := by
  classical
  let Ndotk := #((Fintype.piFinset X ×ˢ Fintype.piFinset X).filter fun p ↦
    orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right))
  by_cases hne : ∀ i : Fin k, (X i).Nonempty
  · have hk1 : 1 ≤ k := by omega
    have hlem := l1Norm_sq_mul_card_le_card_mul_l2NormSq (prodFinset X)
      (finNormConv (fun i ↦ setIndicator (X i))) fun x hx ↦ by
        rw [finNormConv_setIndicator_of_pos hk1 X x,
          Finset.filter_eq_empty_iff.mpr fun y hy heq ↦ hx ((mem_prodFinset X x).mpr ⟨y, hy, heq⟩),
          Finset.card_empty, Nat.cast_zero, mul_zero]
    have hl2_bounds := semidirect_conv_l2_bounds hG hk X
    obtain ⟨y₀, hy₀⟩ := Fintype.piFinset_nonempty.mpr hne
    have hNdot_pos : 0 < Ndotk :=
      Finset.card_pos.mpr ⟨(y₀, y₀), by simp [Finset.mem_filter, Finset.mem_product, hy₀]⟩
    have hprod_pos : 0 < ∏ i : Fin k, (#(X i) : ℝ) :=
      Finset.prod_pos fun i _ ↦ Nat.cast_pos.mpr (Finset.Nonempty.card_pos (hne i))
    have hGpos : (0 : ℝ) < Fintype.card (N ⋊[φ] H) := Nat.cast_pos.mpr Fintype.card_pos
    have hHpos : (0 : ℝ) < Fintype.card H := Nat.cast_pos.mpr Fintype.card_pos
    have hNpos : (0 : ℝ) < Fintype.card N := Nat.cast_pos.mpr Fintype.card_pos
    let A : ℝ := (Fintype.card H : ℝ) * (Ndotk : ℝ) / (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k)
    let B : ℝ := (∏ i : Fin k, (#(X i) : ℝ)) / (D ^ (k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) ^ k)
    have hsq_prod : (∏ i : Fin k, (#(X i) : ℝ) ^ 2) = (∏ i : Fin k, (#(X i) : ℝ)) ^ 2 :=
      Finset.prod_pow _ _ _
    have h1 : (l1Norm (finNormConv (fun i ↦ setIndicator (X i)))) ^ 2 *
          (Fintype.card (N ⋊[φ] H) : ℝ) =
        (∏ i : Fin k, (#(X i) : ℝ) ^ 2) / (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k - 1) := by
      rw [l1Norm_finNormConv_setIndicator_of_pos hk1 X, hsq_prod, div_pow, ← pow_mul,
        show (Fintype.card (N ⋊[φ] H) : ℝ) ^ (k * 2) = (Fintype.card (N ⋊[φ] H) : ℝ) ^
          (2 * k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) by
            rw [← pow_succ, show 2 * k - 1 + 1 = k * 2 by omega]]
      field_simp [hGpos.ne']
    have hstep : ∀ C : ℝ, 0 < C → l2NormSq (finNormConv (fun i ↦ setIndicator (X i))) ≤ C →
        (∏ i : Fin k, (#(X i) : ℝ) ^ 2) / (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k - 1) / C ≤
          (#(prodFinset X) : ℝ) := fun C hCpos hle ↦ by
      rw [div_le_iff₀ hCpos, ← h1]
      exact hlem.trans (mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg _))
    rcases le_total A B with hAB | hBA
    · refine (mul_le_mul_of_nonneg_left (min_le_right _ _) (by norm_num)).trans
        ((hstep (2 * B) (mul_pos zero_lt_two (div_pos hprod_pos
          (mul_pos (pow_pos hG.pos _) (pow_pos hGpos _))))
          (by linarith [hl2_bounds.2])).trans_eq' ?_)
      dsimp only [B]; rw [hsq_prod, show (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k - 1) =
        (Fintype.card (N ⋊[φ] H) : ℝ) ^ (k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) ^ k by
          rw [← pow_add, show k - 1 + k = 2 * k - 1 by omega]]
      field_simp [hprod_pos.ne', hG.pos.ne', hGpos.ne']
    · refine (mul_le_mul_of_nonneg_left (min_le_left _ _) (by norm_num)).trans
        ((hstep (2 * A) (mul_pos zero_lt_two (div_pos (mul_pos hHpos
          (Nat.cast_pos.mpr hNdot_pos)) (pow_pos hGpos _)))
          (by linarith [hl2_bounds.2])).trans_eq' ?_)
      dsimp only [A, Ndotk]; rw [hsq_prod, show (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k) =
          (Fintype.card (N ⋊[φ] H) : ℝ) ^ (2 * k - 1) * (Fintype.card (N ⋊[φ] H) : ℝ) by
            rw [← pow_succ, show 2 * k - 1 + 1 = 2 * k by omega],
        show (Fintype.card (N ⋊[φ] H) : ℝ) = (Fintype.card N : ℝ) * (Fintype.card H : ℝ) by
          exact_mod_cast fintype_card_semidirectProduct φ]
      have hNdot_ne : (#((Fintype.piFinset X ×ˢ Fintype.piFinset X).filter fun p ↦
          orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) : ℝ) ≠ 0 :=
        by dsimp only [Ndotk] at hNdot_pos; exact_mod_cast hNdot_pos.ne'
      field_simp [hNdot_ne, hHpos.ne', hNpos.ne', hGpos.ne']
  · push Not at hne; obtain ⟨i₀, hi₀⟩ := hne
    rw [Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀]),
      Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp [hi₀])]; simp

end SemidirectMain

/-! ### 4. Gowers Specializations -/

section GowersSpecializations

/-- Reformulation of product membership count `#{(x, y) ∈ X × Y | x * y ∈ Z}` as
`#{(z, x, y) ∈ Z × (X × Y) | x * y = z}`. -/
theorem card_filter_mul_mem_eq {G : Type*} [Mul G] [DecidableEq G] (X Y Z : Finset G) :
    #((X ×ˢ Y).filter fun p ↦ p.1 * p.2 ∈ Z) =
      #((Z ×ˢ (X ×ˢ Y)).filter fun p ↦ p.2.1 * p.2.2 = p.1) := by
  refine Finset.card_bij (fun p _ ↦ (p.1 * p.2, p)) (fun p hp ↦ ?_)
    (fun _ _ _ _ h ↦ congrArg Prod.snd h) (fun q hq ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product] at hp ⊢; exact ⟨⟨hp.2, hp.1⟩, trivial⟩
  · simp only [Finset.mem_filter, Finset.mem_product] at hq
    exact ⟨q.2, Finset.mem_filter.mpr ⟨Finset.mem_product.mpr hq.1.2, hq.2.symm ▸ hq.1.1⟩,
      Prod.ext hq.2 rfl⟩

/-- **Gowers mixing theorem**: if $G$ is $D$-quasirandom and $X, Y, Z \subseteq G$, then
$\bigl|\#\{(x, y) \in X \times Y : x y \in Z\} - \frac{|X||Y||Z|}{|G|}\bigr| \le
\sqrt{\frac{|G||X||Y||Z|}{D}}$. -/
theorem gowers_mixing {G : Type*} [Group G] [Fintype G] [DecidableEq G] {D : ℝ}
    (hG : IsQuasirandom G D) (X Y Z : Finset G) :
    |(#((X ×ˢ Y).filter fun p ↦ p.1 * p.2 ∈ Z) : ℝ) -
        (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) / (Fintype.card G : ℝ)| ≤
      Real.sqrt ((Fintype.card G : ℝ) * (#X : ℝ) * (#Y : ℝ) * (#Z : ℝ) / D) := by
  classical
  let e : G ≃* G ⋊[(1 : PUnit.{1} →* MulAut G)] PUnit.{1} := (mulEquivPUnit G).symm
  let X₀ := Z.map e.toEquiv.toEmbedding
  let X₁ := X.map e.toEquiv.toEmbedding
  let X₂ := Y.map e.toEquiv.toEmbedding
  have hmix := semidirect_mixing ((isQuasirandomOn_punit_iff G D).mpr hG) (k := 2) (by omega)
    X₀ ![X₁, X₂]
  have hMk : #((X₀ ×ˢ Fintype.piFinset ![X₁, X₂]).filter fun p ↦ orderedProd p.2 = p.1) =
      #((X ×ˢ Y).filter fun p ↦ p.1 * p.2 ∈ Z) := by
    rw [card_filter_mul_mem_eq]
    refine Finset.card_bij
      (fun p _ ↦ (mulEquivPUnit G p.1, (mulEquivPUnit G (p.2 0), mulEquivPUnit G (p.2 1))))
      (fun p hp ↦ ?_) (fun p₁ _ p₂ _ h ↦ ?_) (fun q hq ↦ ?_)
    · simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_map, Equiv.coe_toEmbedding,
        X₀, X₁, X₂, e] at hp ⊢
      obtain ⟨⟨⟨z, hz, hz_eq⟩, ⟨⟨x, hx, hx_eq⟩, ⟨y, hy, hy_eq⟩⟩⟩, hord⟩ := hp
      have h1 := congrArg (mulEquivPUnit G) hord
      rw [orderedProd_succ, orderedProd_succ, orderedProd_zero, mul_one, map_mul] at h1
      exact ⟨⟨by simpa [← hz_eq] using hz,
        ⟨by simpa [← hx_eq] using hx, by simpa [← hy_eq] using hy⟩⟩, h1⟩
    · exact Prod.ext ((mulEquivPUnit G).injective (congrArg Prod.fst h)) (funext fun i ↦ by
        fin_cases i <;> first
          | exact (mulEquivPUnit G).injective (congrArg (fun u ↦ u.2.1) h)
          | exact (mulEquivPUnit G).injective (congrArg (fun u ↦ u.2.2) h))
    · simp only [Finset.mem_filter, Finset.mem_product] at hq
      refine ⟨(e q.1, ![e q.2.1, e q.2.2]), ?_, by simp [e]⟩
      simp only [Finset.mem_filter, Finset.mem_product, Fintype.mem_piFinset, Fin.forall_fin_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Finset.mem_map, Equiv.coe_toEmbedding,
        X₀, X₁, X₂, e]
      exact ⟨⟨⟨q.1, hq.1.1, rfl⟩, ⟨⟨q.2.1, hq.1.2.1, rfl⟩, ⟨q.2.2, hq.1.2.2, rfl⟩⟩⟩,
        by rw [orderedProd_pair, ← map_mul, hq.2]⟩
  have hMdot : #((X₀ ×ˢ Fintype.piFinset ![X₁, X₂]).filter fun p ↦
        orderedProd (fun i ↦ (p.2 i).right) = p.1.right) = #Z * (#X * #Y) := by
    rw [Finset.filter_eq_self.mpr fun _ _ ↦ Subsingleton.elim _ _, Finset.card_product]
    simp [Fintype.piFinset, Finset.card_pi, Fin.prod_univ_two, X₀, X₁, X₂]
  rw [hMk, hMdot, fintype_card_semidirectProduct, Fintype.card_punit, mul_one,
    show (∏ i : Fin 2, (#(![X₁, X₂] i) : ℝ)) = (#X : ℝ) * (#Y : ℝ) by
      simp [Fin.prod_univ_two, X₁, X₂],
    show (#X₀ : ℝ) = (#Z : ℝ) by simp [X₀]] at hmix
  simpa only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, Nat.cast_mul, mul_assoc,
    mul_left_comm (#Z : ℝ), mul_comm (#Z : ℝ)] using hmix

/-- **Product-free subset bound in Gowers quasirandom groups**:
if $G$ is $D$-quasirandom and $X \subseteq G$ is product-free, then $|X|^3 \le |G|^3 / D$. -/
theorem gowers_product_free_card_le {G : Type*} [Group G] [Fintype G] {D : ℝ}
    (hG : IsQuasirandom G D) {X : Finset G} (hpf : ∀ x ∈ X, ∀ y ∈ X, x * y ∉ X) :
    (#X : ℝ) ^ 3 ≤ (Fintype.card G : ℝ) ^ 3 / D := by
  classical
  by_cases hX : #X = 0
  · rw [hX, Nat.cast_zero, zero_pow (by positivity)]; exact div_nonneg (by positivity) hG.pos.le
  have hX_pos : (0 : ℝ) < (#X : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hX)
  have hG_pos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  have hmix := gowers_mixing hG X X X
  rw [Finset.filter_eq_empty_iff.mpr fun p hp ↦
      hpf p.1 (Finset.mem_product.mp hp).1 p.2 (Finset.mem_product.mp hp).2,
    Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg, abs_of_nonneg (by positivity)] at hmix
  have hdiv : (#X : ℝ) ^ 3 / (Fintype.card G : ℝ) ^ 2 ≤ (Fintype.card G : ℝ) / D := by
    refine le_of_mul_le_mul_left ?_ (pow_pos hX_pos 3)
    calc (#X : ℝ) ^ 3 * ((#X : ℝ) ^ 3 / (Fintype.card G : ℝ) ^ 2)
        = ((#X : ℝ) * (#X : ℝ) * (#X : ℝ) / (Fintype.card G : ℝ)) ^ 2 := by ring
      _ ≤ (Fintype.card G : ℝ) * (#X : ℝ) * (#X : ℝ) * (#X : ℝ) / D :=
          (pow_le_pow_left₀ (by positivity) hmix 2).trans_eq
            (Real.sq_sqrt (div_nonneg (by positivity) hG.pos.le))
      _ = (#X : ℝ) ^ 3 * ((Fintype.card G : ℝ) / D) := by ring
  rw [div_le_iff₀ (pow_pos hG_pos 2)] at hdiv; exact hdiv.trans_eq (by ring)

/-- **Product-free subset bound (`rpow` form)**:
$|X| \le |G|\,D^{-1/3}$ for product-free $X \subseteq G$. -/
theorem gowers_product_free_card_le_rpow {G : Type*} [Group G] [Fintype G] {D : ℝ}
    (hG : IsQuasirandom G D) {X : Finset G} (hpf : ∀ x ∈ X, ∀ y ∈ X, x * y ∉ X) :
    (#X : ℝ) ≤ (Fintype.card G : ℝ) * D ^ (-(1 / 3 : ℝ)) := by
  have hDpos : 0 < D := hG.pos
  have hGpos : (0 : ℝ) < Fintype.card G := Nat.cast_pos.mpr Fintype.card_pos
  calc (#X : ℝ) = ((#X : ℝ) ^ 3) ^ (1 / 3 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]; norm_num
    _ ≤ ((Fintype.card G : ℝ) ^ 3 / D) ^ (1 / 3 : ℝ) :=
        Real.rpow_le_rpow (by positivity) (gowers_product_free_card_le hG hpf) (by norm_num)
    _ = (Fintype.card G : ℝ) * D ^ (-(1 / 3 : ℝ)) := by
        rw [div_eq_mul_inv, Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_natCast,
          ← Real.rpow_mul hGpos.le, Real.inv_rpow hDpos.le, ← Real.rpow_neg hDpos.le]; norm_num

/-- **Gowers product growth theorem**: if $G$ is $D$-quasirandom and $X, Y \subseteq G$, then
$|XY| \ge \frac{1}{2} \min\bigl(|G|,\; \frac{D}{|G|}|X||Y|\bigr)$. -/
theorem gowers_product_growth {G : Type*} [Group G] [Fintype G] [DecidableEq G] {D : ℝ}
    (hG : IsQuasirandom G D) (X Y : Finset G) :
    (#(X * Y) : ℝ) ≥ (1 / 2 : ℝ) *
      min (Fintype.card G : ℝ) (D / (Fintype.card G : ℝ) * (#X : ℝ) * (#Y : ℝ)) := by
  classical
  by_cases hX : X.Nonempty
  · by_cases hY : Y.Nonempty
    · let e : G ≃* G ⋊[(1 : PUnit.{1} →* MulAut G)] PUnit.{1} := (mulEquivPUnit G).symm
      let X₁ := X.map e.toEquiv.toEmbedding
      let X₂ := Y.map e.toEquiv.toEmbedding
      have hgrowth := semidirect_product_growth ((isQuasirandomOn_punit_iff G D).mpr hG)
        (k := 2) (by omega) ![X₁, X₂]
      have hprod_card : #(prodFinset ![X₁, X₂]) = #(X * Y) := by
        rw [prodFinset_pair, show X₁ * X₂ = (X * Y).map e.toEquiv.toEmbedding by
          ext u; simp only [Finset.mem_mul, Finset.mem_map, Equiv.coe_toEmbedding, X₁, X₂]
          exact ⟨by rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
                    exact ⟨x * y, ⟨x, hx, y, hy, rfl⟩, map_mul e x y⟩,
            by rintro ⟨_, ⟨x, hx, y, hy, rfl⟩, rfl⟩
               exact ⟨e x, ⟨x, hx, rfl⟩, e y, ⟨y, hy, rfl⟩, (map_mul e x y).symm⟩⟩,
          Finset.card_map]
      have hNdot : #((Fintype.piFinset ![X₁, X₂] ×ˢ Fintype.piFinset ![X₁, X₂]).filter fun p ↦
            orderedProd (fun i ↦ (p.1 i).right) = orderedProd (fun i ↦ (p.2 i).right)) =
          (#X * #Y) ^ 2 := by
        rw [Finset.filter_eq_self.mpr fun _ _ ↦ Subsingleton.elim _ _, Finset.card_product]
        simp [Fintype.piFinset, Finset.card_pi, Fin.prod_univ_two, X₁, X₂, sq]
      have hXY_pos : ((#X : ℝ) * (#Y : ℝ)) ≠ 0 := mul_ne_zero
        (Nat.cast_ne_zero.mpr hX.card_pos.ne') (Nat.cast_ne_zero.mpr hY.card_pos.ne')
      rw [hprod_card, hNdot, fintype_card_semidirectProduct, Fintype.card_punit, mul_one,
        show (∏ i : Fin 2, (#(![X₁, X₂] i) : ℝ)) = (#X : ℝ) * (#Y : ℝ) by
          simp [Fin.prod_univ_two, X₁, X₂],
        show (∏ i : Fin 2, (#(![X₁, X₂] i) : ℝ) ^ 2) = ((#X : ℝ) * (#Y : ℝ)) ^ 2 by
          simp [Fin.prod_univ_two, X₁, X₂, mul_pow],
        show (Fintype.card G : ℝ) / ((((#X * #Y) ^ 2 : ℕ) : ℝ)) *
          ((#X : ℝ) * (#Y : ℝ)) ^ 2 = (Fintype.card G : ℝ) by
            push_cast; field_simp [hXY_pos]] at hgrowth
      simpa only [show (2 - 1 : ℕ) = 1 from rfl, pow_one, mul_assoc] using hgrowth
    · rw [Finset.not_nonempty_iff_eq_empty] at hY; rw [hY]; simp
  · rw [Finset.not_nonempty_iff_eq_empty] at hX; rw [hX]; simp

end GowersSpecializations

end Papers.arxiv_2308_01504
