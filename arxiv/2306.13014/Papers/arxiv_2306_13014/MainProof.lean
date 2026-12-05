module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vishesh Jain, Marcus Michelen, Fan Wei,
   "The Binomial Random Graph is a Bad Inducer", arXiv:2306.13014,
   https://arxiv.org/abs/2306.13014, DOI: https://doi.org/10.1002/rsa.70067. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_13014.GraphonBridge
public import Papers.arxiv_2306_13014.KernelExpansion
public import Papers.arxiv_2306_13014.KeyKernel

import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Tactic.FinCases
import TauCeti.MeasureTheory.Constructions.UnitInterval
import TauCeti.Probability.Kernel.Randomization

/-!
# Tensor Products, Balanced Kernels, and Main Theorems

This module formalizes Section 3 and the two main theorems of Section 1 in
*The Binomial Random Graph is a Bad Inducer* (`arXiv:2306.13014`) under standard Lean axioms:

1. **Kernel tensor product (`def:tensor-product`, `fact:tensor-product-hom`)**: builds
   `kernelTensorWith`, `kernelTensor`, and iterated powers `kernelTensorPow` directly on
   `SymmKernel.tensor`, `SymmKernel.comap`, `SymmKernel.const`, and the canonical measure-preserving
   pair coding `unitIntervalPairCoding`, deriving multiplicativity
   $t(F, U \otimes W) = t(F, U)\,t(F, W)$ from `DenseGraphLimits.kernelHomDensity_comap` and
   `DenseGraphLimits.kernelHomDensity_tensor`.
2. **Balanced clique-nonzero kernel (`lem:balanced-kernel`)**: constructs the rank-$1$ $0$-regular
   kernel $B(x, y) = f(x) f(y)$ with $f = 1$ on $[0, 1/3)$ and $f = -1/2$ on $[1/3, 1]$, proving
   $B \in [-1, 1]$, `balancedKernel.IsRegularOf 0`, and $t(K_z, B) > 0$ for all $z \ge 3$.
3. **Local non-maximality of $W_p$ (`thm:main-local`)**: for every finite graph $F$ on $m \ge 3$
   vertices, $p \in (0, 1)$, and $0 < \delta \le \min(p, 1 - p)$, constructs a perturbation
   $\Delta = \delta \cdot B \otimes (\lambda U_m)^{\otimes N} \otimes W$ taking values in
   $[-\delta, \delta]$ with `Δ.meanDegree = 0`, `(W_p + Δ).edgeDensity = p`, and
   $\rho_F(W_p + \Delta) > \rho_F(W_p) = \mathrm{rand}(F, p)$.
4. **Main theorem (`thm:main`)**: for every finite graph $F$ with $|V(F)| \ge 3$ and every
   $p \in (0, 1)$, $I(F, p) > \mathrm{rand}(F, p)$.

## Main declarations

- `Papers.arxiv_2306_13014.unitIntervalPairCoding`,
  `Papers.arxiv_2306_13014.measurePreserving_unitIntervalPairCoding`,
  `Papers.arxiv_2306_13014.kernelTensorWith`,
  `Papers.arxiv_2306_13014.kernelTensor`,
  `Papers.arxiv_2306_13014.kernelTensorPow`,
  `Papers.arxiv_2306_13014.kernelHomDensity_kernelTensorWith`,
  `Papers.arxiv_2306_13014.kernelHomDensity_kernelTensor`,
  `Papers.arxiv_2306_13014.kernelHomDensity_kernelTensorPow`
- `Papers.arxiv_2306_13014.balancedKernel`,
  `Papers.arxiv_2306_13014.balancedKernel_mem_Icc`,
  `Papers.arxiv_2306_13014.isRegularOf_zero_balancedKernel`,
  `Papers.arxiv_2306_13014.kernelHomDensity_top_balancedKernel`,
  `Papers.arxiv_2306_13014.exists_balanced_kernel_clique_ne_zero`
- `Papers.arxiv_2306_13014.exists_local_perturbation_gt_randInducedDensity`,
  `Papers.arxiv_2306_13014.not_exists_local_perturbation_at_delta_zero`,
  `Papers.arxiv_2306_13014.randInducedDensity_lt_maxInducedDensityAtEdgeDensity`

## Source correspondence

- Section 1 (`main.tex`, lines 163–165, 194–201):
  - `\label{thm:main}` -> `randInducedDensity_lt_maxInducedDensityAtEdgeDensity`
  - `\label{thm:main-local}` -> `exists_local_perturbation_gt_randInducedDensity`
- Section 3 (`main.tex`, lines 335–400):
  - `\label{def:tensor-product}` -> `kernelTensorWith`, `kernelTensor`
  - `\label{fact:tensor-product-hom}` -> `kernelHomDensity_kernelTensorWith`,
    `kernelHomDensity_kernelTensor`
  - `\label{lem:balanced-kernel}` -> `balancedKernel`, `exists_balanced_kernel_clique_ne_zero`

## Formalization notes

- In `\label{thm:main-local}` (`main.tex`, line 196,
  `arXiv:2306.13014`), the hypothesis $\delta \le \min\{p, 1 - p\}$ omits $0 < \delta$; at
  $\delta = 0$ every $[-\delta, \delta]$-valued kernel is identically zero and strict inequality
  fails (`not_exists_local_perturbation_at_delta_zero`).
  `exists_local_perturbation_gt_randInducedDensity` states $0 < \delta \le \min(p, 1 - p)$.
-/

public section

noncomputable section

open Finset Filter MeasureTheory Set SimpleGraph TauCeti.DenseGraphLimits

open scoped Topology unitInterval

namespace Papers.arxiv_2306_13014

/-! ### 1. Tensor product of symmetric kernels (`def:tensor-product`, `fact:tensor-product-hom`) -/

section KernelTensor

/-- Tensor product $U \otimes_{\varphi} W$ of two symmetric kernels on $([0, 1], \mathrm{volume})$
defined via `SymmKernel.tensor` and `SymmKernel.comap` along a measurable map
$\varphi : [0, 1] \to [0, 1]^2$. -/
def kernelTensorWith (φ : I → I × I) (hφ : Measurable φ)
    (U W : SymmKernel I (volume : Measure I)) : SymmKernel I (volume : Measure I) :=
  (U.tensor W).comap φ hφ (volume : Measure I)

/-- Evaluation formula for `kernelTensorWith`. -/
@[simp] theorem kernelTensorWith_apply (φ : I → I × I) (hφ : Measurable φ)
    (U W : SymmKernel I (volume : Measure I)) (x y : I) :
    kernelTensorWith φ hφ U W x y = U (φ x).1 (φ y).1 * W (φ x).2 (φ y).2 := by
  rw [kernelTensorWith, SymmKernel.comap_apply, SymmKernel.tensor_apply]

/-- Canonical measure-preserving pair coding $[0, 1] \to [0, 1]^2$ pushing the Lebesgue volume
measure forward to the product volume measure on $[0, 1]^2$. -/
def unitIntervalPairCoding : I → I × I :=
  TauCeti.Probability.unitIntervalCoding (I × I)
    ⟨(volume : Measure I).prod volume, inferInstance⟩

/-- `unitIntervalPairCoding` preserves volume from $[0, 1]$ to $[0, 1]^2$. -/
theorem measurePreserving_unitIntervalPairCoding :
    MeasurePreserving unitIntervalPairCoding (volume : Measure I)
      ((volume : Measure I).prod volume) :=
  ⟨TauCeti.Probability.measurable_unitIntervalCoding _,
   TauCeti.Probability.map_volume_unitIntervalCoding _⟩

/-- Tensor product $U \otimes W$ using the canonical measure-preserving pair coding
`unitIntervalPairCoding`. -/
def kernelTensor (U W : SymmKernel I (volume : Measure I)) :
    SymmKernel I (volume : Measure I) :=
  kernelTensorWith unitIntervalPairCoding
    measurePreserving_unitIntervalPairCoding.measurable U W

/-- Evaluation formula for `kernelTensor`. -/
@[simp] theorem kernelTensor_apply (U W : SymmKernel I (volume : Measure I)) (x y : I) :
    kernelTensor U W x y =
      U (unitIntervalPairCoding x).1 (unitIntervalPairCoding y).1 *
        W (unitIntervalPairCoding x).2 (unitIntervalPairCoding y).2 :=
  kernelTensorWith_apply _ _ U W x y

/-- If `U` and `W` take values in `[-1, 1]`, then so does `kernelTensor U W`. -/
theorem kernelTensor_mem_Icc {U W : SymmKernel I (volume : Measure I)}
    (hU : ∀ x y : I, U x y ∈ Set.Icc (-1 : ℝ) 1)
    (hW : ∀ x y : I, W x y ∈ Set.Icc (-1 : ℝ) 1) (x y : I) :
    kernelTensor U W x y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, kernelTensor_apply, abs_mul]
  have ha :
      |U (unitIntervalPairCoding x).1 (unitIntervalPairCoding y).1| ≤ 1 :=
    abs_le.mpr (hU _ _)
  have hb :
      |W (unitIntervalPairCoding x).2 (unitIntervalPairCoding y).2| ≤ 1 :=
    abs_le.mpr (hW _ _)
  exact (mul_le_mul ha hb (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Multiplicativity of homomorphism density under a measure-preserving tensor product: for every
finite graph `F`, every measure-preserving map $\varphi : [0, 1] \to [0, 1]^2$, and all symmetric
kernels `U`, `W`, $t(F, U \otimes_\varphi W) = t(F, U)\,t(F, W)$. -/
theorem kernelHomDensity_kernelTensorWith {V : Type*} [Fintype V] (F : SimpleGraph V)
    {φ : I → I × I}
    (hφ : MeasurePreserving φ (volume : Measure I) ((volume : Measure I).prod volume))
    (U W : SymmKernel I (volume : Measure I)) :
    kernelHomDensity F (kernelTensorWith φ hφ.measurable U W) =
      kernelHomDensity F U * kernelHomDensity F W := by
  rw [kernelTensorWith, DenseGraphLimits.kernelHomDensity_comap F (U.tensor W) hφ,
    DenseGraphLimits.kernelHomDensity_tensor]

/-- Multiplicativity of homomorphism density under `kernelTensor`:
`t(F, U ⊗ W) = t(F, U) * t(F, W)`. -/
theorem kernelHomDensity_kernelTensor {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U W : SymmKernel I (volume : Measure I)) :
    kernelHomDensity F (kernelTensor U W) = kernelHomDensity F U * kernelHomDensity F W :=
  kernelHomDensity_kernelTensorWith F measurePreserving_unitIntervalPairCoding U W

private theorem kernelHomDensity_const_one {V : Type*} [Fintype V] (F : SimpleGraph V) :
    kernelHomDensity F (SymmKernel.const (volume : Measure I) 1) = 1 := by
  classical
  have h1 : SymmKernel.const (volume : Measure I) 1 =
      (Graphon.const (volume : Measure I) (1 : I)).toSymmKernel := by
    simp
  rw [h1, kernelHomDensity_toSymmKernel, homDensity_const]
  simp

/-- Iterated tensor power $U^{\otimes n}$ of a symmetric kernel on $([0, 1], \mathrm{volume})$. -/
def kernelTensorPow (U : SymmKernel I (volume : Measure I)) :
    ℕ → SymmKernel I (volume : Measure I)
  | 0 => SymmKernel.const (volume : Measure I) 1
  | n + 1 => kernelTensor (kernelTensorPow U n) U

/-- `kernelTensorPow U n` takes values in `[-1, 1]` whenever `U` does. -/
theorem kernelTensorPow_mem_Icc {U : SymmKernel I (volume : Measure I)}
    (hU : ∀ x y : I, U x y ∈ Set.Icc (-1 : ℝ) 1) (n : ℕ) (x y : I) :
    kernelTensorPow U n x y ∈ Set.Icc (-1 : ℝ) 1 := by
  induction n generalizing x y with
  | zero => simp [kernelTensorPow, SymmKernel.const_apply]
  | succ n ih => exact kernelTensor_mem_Icc ih hU x y

/-- Homomorphism density of an iterated tensor power: $t(F, U^{\otimes n}) = t(F, U)^n$. -/
theorem kernelHomDensity_kernelTensorPow {V : Type*} [Fintype V] (F : SimpleGraph V)
    (U : SymmKernel I (volume : Measure I)) (n : ℕ) :
    kernelHomDensity F (kernelTensorPow U n) = kernelHomDensity F U ^ n := by
  induction n with
  | zero => rw [kernelTensorPow, kernelHomDensity_const_one, pow_zero]
  | succ n ih => rw [kernelTensorPow, kernelHomDensity_kernelTensor, ih, pow_succ]

/-- Multiplicativity of `UnlabeledSubgraph.homDensity` under `kernelTensor`. -/
theorem UnlabeledSubgraph.homDensity_kernelTensor {V : Type*} (H : UnlabeledSubgraph V)
    (U W : SymmKernel I (volume : Measure I)) :
    H.homDensity (kernelTensor U W) = H.homDensity U * H.homDensity W := by
  obtain ⟨E, hdiag, hne, rfl⟩ := UnlabeledSubgraph.exists_repr H
  rw [UnlabeledSubgraph.homDensity_mk, UnlabeledSubgraph.homDensity_mk,
    UnlabeledSubgraph.homDensity_mk, kernelHomDensity_kernelTensor]

/-- Power law for `UnlabeledSubgraph.homDensity` under `kernelTensorPow`. -/
theorem UnlabeledSubgraph.homDensity_kernelTensorPow {V : Type*} (H : UnlabeledSubgraph V)
    (U : SymmKernel I (volume : Measure I)) (n : ℕ) :
    H.homDensity (kernelTensorPow U n) = H.homDensity U ^ n := by
  obtain ⟨E, hdiag, hne, rfl⟩ := UnlabeledSubgraph.exists_repr H
  rw [UnlabeledSubgraph.homDensity_mk, UnlabeledSubgraph.homDensity_mk,
    kernelHomDensity_kernelTensorPow]

end KernelTensor

/-! ### 2. Balanced kernel with nonzero clique densities (`lem:balanced-kernel`) -/

section BalancedKernel

private def balancedFactorVec : Fin 3 → ℝ := ![1, -(1 / 2), -(1 / 2)]

/-- The rank-$1$ factor $f : [0, 1] \to [-1, 1]$ taking value $1$ on $[0, 1/3)$ and $-1/2$ on
$[1/3, 1]$. -/
def balancedFactor (x : I) : ℝ :=
  balancedFactorVec (TauCeti.unitInterval.cellFin 3 x)

private theorem abs_balancedFactor_le_one (x : I) : |balancedFactor x| ≤ 1 := by
  dsimp only [balancedFactor]
  generalize TauCeti.unitInterval.cellFin 3 x = i
  fin_cases i <;> norm_num [balancedFactorVec]

/-- Explicit rank-$1$ balanced symmetric kernel $B(x, y) = f(x) f(y)$ built from
`balancedFactor`. -/
def balancedKernel : SymmKernel I (volume : Measure I) where
  toFun x y := balancedFactor x * balancedFactor y
  symm' x y := mul_comm _ _
  meas' := by
    have hf : Measurable balancedFactor :=
      (measurable_of_countable balancedFactorVec).comp
        (TauCeti.unitInterval.measurable_cellFin (m := 3))
    exact (hf.comp measurable_fst).mul (hf.comp measurable_snd)
  bdd' := ⟨1, fun x y ↦ by
    rw [abs_mul]
    exact (mul_le_mul (abs_balancedFactor_le_one x) (abs_balancedFactor_le_one y)
      (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)⟩

/-- Evaluation formula for `balancedKernel`. -/
@[simp] theorem balancedKernel_apply (x y : I) :
    balancedKernel x y = balancedFactor x * balancedFactor y := by rfl

/-- `balancedKernel` takes values in `[-1, 1]`. -/
theorem balancedKernel_mem_Icc (x y : I) : balancedKernel x y ∈ Set.Icc (-1 : ℝ) 1 := by
  rw [Set.mem_Icc, ← abs_le, balancedKernel_apply, abs_mul]
  exact (mul_le_mul (abs_balancedFactor_le_one x) (abs_balancedFactor_le_one y)
    (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)

/-- Moment formula $\int_0^1 f(x)^k\,dx = (1 + 2 (-1/2)^k) / 3$ for `balancedFactor`. -/
theorem integral_balancedFactor_pow (k : ℕ) :
    (∫ x : I, balancedFactor x ^ k ∂volume) = (1 + 2 * (-(1 / 2 : ℝ)) ^ k) / 3 := by
  have hmp := TauCeti.unitInterval.measurePreserving_cellFin (m := 3)
  let g : Fin 3 → ℝ := fun i ↦ balancedFactorVec i ^ k
  have heq : (fun x : I ↦ balancedFactor x ^ k) =
      fun x : I ↦ g (TauCeti.unitInterval.cellFin 3 x) := rfl
  rw [heq, ← integral_map hmp.measurable.aemeasurable
      (measurable_of_countable g).aestronglyMeasurable,
    hmp.map_eq, integral_fintype Integrable.of_finite]
  simp only [g, Fin.sum_univ_three, ProbabilityTheory.uniformOn_univ, measureReal_def,
    balancedFactorVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Fin.isValue, smul_eq_mul]
  norm_num
  ring

/-- `balancedFactor` has zero integral on $[0, 1]$. -/
theorem integral_balancedFactor : (∫ x : I, balancedFactor x ∂volume) = 0 := by
  have h := integral_balancedFactor_pow 1
  simp only [pow_one] at h
  linarith

/-- For every $k \ge 2$, $\int_0^1 f(x)^k\,dx > 0$. -/
theorem integral_balancedFactor_pow_pos {k : ℕ} (hk : 2 ≤ k) :
    0 < ∫ x : I, balancedFactor x ^ k ∂volume := by
  rw [integral_balancedFactor_pow]
  have habs : |2 * (-(1 / 2 : ℝ)) ^ k| ≤ 1 / 2 := by
    rw [abs_mul, abs_pow, abs_neg, abs_of_pos (by norm_num : (0 : ℝ) < 2),
      abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)]
    have hpow : (1 / 2 : ℝ) ^ k ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
    linarith
  have hlo : -(1 / 2 : ℝ) ≤ 2 * (-(1 / 2 : ℝ)) ^ k := (abs_le.mp habs).1
  linarith

/-- Every horizontal slice of `balancedKernel` integrates to `0`. -/
theorem integral_balancedKernel_right (x : I) :
    (∫ y : I, balancedKernel x y ∂volume) = 0 := by
  simp only [balancedKernel_apply, integral_const_mul, integral_balancedFactor, mul_zero]

/-- `balancedKernel` is $0$-regular (`balancedKernel.IsRegularOf 0`). -/
theorem isRegularOf_zero_balancedKernel : balancedKernel.IsRegularOf (0 : ℝ) := by
  rw [SymmKernel.isRegularOf_iff]
  exact ae_of_all _ fun x ↦ by
    rw [SymmKernel.degree_def]
    exact integral_balancedKernel_right x

private theorem prod_rankOne_sym2 {V : Type*} [Fintype V] [DecidableEq V] (g : V → ℝ)
    (E : Finset (Sym2 V)) (hdiag : ∀ e ∈ E, ¬ e.IsDiag) :
    (∏ e ∈ E, Sym2.lift ⟨fun a b ↦ g a * g b, fun _ _ ↦ mul_comm _ _⟩ e) =
      ∏ v : V, g v ^ #(E.filter fun e ↦ v ∈ e) := by
  induction E using Finset.induction_on with
  | empty => simp
  | @insert e s he ih =>
    have hdiag_s : ∀ d ∈ s, ¬ d.IsDiag := fun d hd ↦ hdiag d (Finset.mem_insert_of_mem hd)
    have hdiag_e : ¬ e.IsDiag := hdiag e (Finset.mem_insert_self e s)
    rw [Finset.prod_insert he, ih hdiag_s]
    induction e using Sym2.ind with
    | _ a b =>
      have hab : a ≠ b := by simpa using hdiag_e
      simp only [Sym2.lift_mk]
      have hfactor : ∀ v : V,
          g v ^ #((insert s(a, b) s).filter fun d ↦ v ∈ d) =
            (if v = a ∨ v = b then g v else 1) * g v ^ #(s.filter fun d ↦ v ∈ d) := by
        intro v
        rw [Finset.filter_insert]
        by_cases hv : v ∈ s(a, b)
        · have hv' : v = a ∨ v = b := Sym2.mem_iff.mp hv
          have hnot : s(a, b) ∉ s.filter (fun d ↦ v ∈ d) :=
            fun hmem ↦ he (Finset.mem_filter.mp hmem).1
          simp only [hv, hv', ↓reduceIte, Finset.card_insert_of_notMem hnot, pow_succ']
        · have hv' : ¬ (v = a ∨ v = b) := fun h ↦ hv (Sym2.mem_iff.mpr h)
          simp only [hv, hv', ↓reduceIte, one_mul]
      simp_rw [hfactor, Finset.prod_mul_distrib]
      congr 1
      have hite : (∏ v : V, if v = a ∨ v = b then g v else 1) =
          ∏ v ∈ ({a, b} : Finset V), g v := by
        rw [← Finset.prod_filter]
        refine Finset.prod_congr ?_ fun _ _ ↦ rfl
        ext v; simp
      rw [hite, Finset.prod_pair hab]

/-- Exact clique homomorphism density of `balancedKernel`:
$$t(K_z, B) = \left(\int_0^1 f(x)^{z - 1}\,dx\right)^z.$$ -/
theorem kernelHomDensity_top_balancedKernel (z : ℕ) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) balancedKernel =
      (∫ x : I, balancedFactor x ^ (z - 1) ∂volume) ^ z := by
  classical
  rw [kernelHomDensity_def]
  have hpt (x : Fin z → I) :
      (∏ e ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset, balancedKernel.edgeFactor x e) =
        ∏ v : Fin z, balancedFactor (x v) ^ (z - 1) := by
    have hlhs : (∏ e ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset, balancedKernel.edgeFactor x e) =
        ∏ e ∈ (⊤ : SimpleGraph (Fin z)).edgeFinset,
          Sym2.lift ⟨fun a b ↦ balancedFactor (x a) * balancedFactor (x b),
            fun _ _ ↦ mul_comm _ _⟩ e := by
      refine Finset.prod_congr rfl fun e _ ↦ ?_
      induction e using Sym2.ind with
      | _ a b => simp [SymmKernel.edgeFactor_mk]
    rw [hlhs, prod_rankOne_sym2 (fun v ↦ balancedFactor (x v)) _
      (fun e he ↦ SimpleGraph.not_isDiag_of_mem_edgeFinset he)]
    refine Finset.prod_congr rfl fun v _ ↦ ?_
    congr 1
    have hbij : #((⊤ : SimpleGraph (Fin z)).edgeFinset.filter fun e ↦ v ∈ e) =
        #(Finset.univ.erase v) := by
      refine Finset.card_bij (fun e he ↦ Sym2.Mem.other (Finset.mem_filter.mp he).2)
        (fun e he ↦ ?_) (fun e₁ he₁ e₂ he₂ hEq ↦ ?_) (fun w hw ↦ ?_)
      · have hv_mem : v ∈ e := (Finset.mem_filter.mp he).2
        have hnd : ¬ e.IsDiag :=
          SimpleGraph.not_isDiag_of_mem_edgeFinset (Finset.mem_filter.mp he).1
        refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩
        intro heq
        have hs : s(v, Sym2.Mem.other hv_mem) = e := Sym2.other_spec hv_mem
        rw [heq] at hs
        exact hnd (by rw [← hs]; simp)
      · have h1 := Sym2.other_spec (Finset.mem_filter.mp he₁).2
        have h2 := Sym2.other_spec (Finset.mem_filter.mp he₂).2
        rw [← h1, ← h2, hEq]
      · have hwv : w ≠ v := Finset.ne_of_mem_erase hw
        refine ⟨s(v, w), Finset.mem_filter.mpr ⟨SimpleGraph.mem_edgeFinset.mpr hwv.symm, by simp⟩,
          ?_⟩
        have hspec := Sym2.other_spec (show v ∈ s(v, w) by simp)
        rcases Sym2.eq_iff.mp hspec with ⟨_, h⟩ | ⟨h1, _⟩
        · exact h
        · exact absurd h1.symm hwv
    rw [hbij, Finset.card_erase_of_mem (Finset.mem_univ v), Finset.card_univ, Fintype.card_fin]
  rw [integral_congr_ae (ae_of_all _ hpt)]
  have hvol : (Measure.pi fun _ : Fin z ↦ (volume : Measure I)) = volume :=
    (MeasureTheory.volume_pi).symm
  rw [hvol]
  simpa [Fintype.card_fin] using
    (MeasureTheory.integral_fintype_prod_volume_eq_pow (ι := Fin z)
      (fun t : I ↦ balancedFactor t ^ (z - 1)))

/-- For every $z \ge 3$, $t(K_z, B) > 0$ (and hence nonzero). -/
theorem kernelHomDensity_top_balancedKernel_pos {z : ℕ} (hz : 3 ≤ z) :
    0 < kernelHomDensity (⊤ : SimpleGraph (Fin z)) balancedKernel := by
  rw [kernelHomDensity_top_balancedKernel]
  exact pow_pos (integral_balancedFactor_pow_pos (by omega)) z

/-- There exists a $[-1, 1]$-valued $0$-regular symmetric kernel $B$ such that $t(K_z, B) \ne 0$
for all $z \ge 3$. -/
theorem exists_balanced_kernel_clique_ne_zero :
    ∃ B : SymmKernel I (volume : Measure I),
      (∀ x y : I, B x y ∈ Set.Icc (-1 : ℝ) 1) ∧
      B.IsRegularOf (0 : ℝ) ∧
      ∀ z : ℕ, 3 ≤ z → kernelHomDensity (⊤ : SimpleGraph (Fin z)) B ≠ 0 :=
  ⟨balancedKernel, balancedKernel_mem_Icc, isRegularOf_zero_balancedKernel,
    fun _ hz ↦ (kernelHomDensity_top_balancedKernel_pos hz).ne'⟩

end BalancedKernel

/-! ### 3. Proof of Theorem 1.3 (`thm:main-local`) and Theorem 1.1 (`thm:main`) -/

section MainTheorems

private theorem kernelHomDensity_top_eq_fin {V : Type*} [Fintype V]
    (K : SymmKernel I (volume : Measure I)) :
    kernelHomDensity (⊤ : SimpleGraph V) K =
      kernelHomDensity (⊤ : SimpleGraph (Fin (Fintype.card V))) K := by
  let e : V ≃ Fin (Fintype.card V) := Fintype.equivFin V
  let φ : (⊤ : SimpleGraph (Fin (Fintype.card V))) ≃g (⊤ : SimpleGraph V) :=
    { toEquiv := e.symm, map_rel_iff' := by simp [e.symm.injective.ne_iff] }
  exact kernelHomDensity_eq_of_iso φ K

private theorem abs_unlabeledSubgraph_homDensity_le_one {V : Type*} (H : UnlabeledSubgraph V)
    {K : SymmKernel I (volume : Measure I)} (hK : ∀ x y : I, K x y ∈ Set.Icc (-1 : ℝ) 1) :
    |H.homDensity K| ≤ 1 := by
  obtain ⟨E, hdiag, hne, rfl⟩ := UnlabeledSubgraph.exists_repr H
  rw [UnlabeledSubgraph.homDensity_mk]
  exact DenseGraphLimits.abs_kernelHomDensity_le_one (supportGraph E) fun x y ↦ abs_le.mpr (hK x y)

private theorem kernelHomDensity_top_keyKernel_neg {z : ℕ} (hz : 3 ≤ z) :
    kernelHomDensity (⊤ : SimpleGraph (Fin z)) (keyKernel z) < 0 := by
  have hdeg : ∀ v : Fin 4, 2 ≤ Nat.card ((SimpleGraph.cycleGraph 4).neighborSet v) := by
    intro v
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    fin_cases v <;> decide
  have hne : SimpleGraph.cycleGraph 4 ≠ ⊤ := by
    intro h
    have h02 : (SimpleGraph.cycleGraph 4).Adj 0 2 := by rw [h]; decide
    revert h02; decide
  have hlt := keyKernel_lt_zero hz (SimpleGraph.cycleGraph 4) hdeg hne
  linarith [abs_nonneg (kernelHomDensity (SimpleGraph.cycleGraph 4) (keyKernel z))]

private theorem abs_homDensity_keyKernel_lt_topClique {V : Type*} [Fintype V]
    (hm : 3 ≤ Fintype.card V) {H : UnlabeledSubgraph V} (hdeg : 2 ≤ H.minDegree)
    (hnc : ¬ H.IsClique) :
    |H.homDensity (keyKernel (Fintype.card V))| <
      |(UnlabeledSubgraph.topClique (by omega : 2 ≤ Fintype.card V)).homDensity
        (keyKernel (Fintype.card V))| := by
  classical
  obtain ⟨E, hdiag, hne, rfl⟩ := UnlabeledSubgraph.exists_repr H
  have hne_top : supportGraph E ≠ ⊤ := by
    rwa [UnlabeledSubgraph.isClique_mk] at hnc
  have hdeg_G : ∀ u : edgeSupport E, 2 ≤ Nat.card ((supportGraph E).neighborSet u) := by
    intro u
    have : Nonempty (edgeSupport E) := nonempty_edgeSupport hne
    rw [UnlabeledSubgraph.minDegree_mk] at hdeg
    rw [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree]
    exact hdeg.trans ((supportGraph E).minDegree_le_degree u)
  have hlt := keyKernel_lt_zero hm (supportGraph E) hdeg_G hne_top
  rw [UnlabeledSubgraph.homDensity_mk, UnlabeledSubgraph.homDensity_topClique,
    kernelHomDensity_top_eq_fin]
  have hneg : kernelHomDensity (⊤ : SimpleGraph (Fin (Fintype.card V)))
      (keyKernel (Fintype.card V)) < 0 := kernelHomDensity_top_keyKernel_neg hm
  rw [abs_of_neg hneg]
  linarith

/-- For every finite labeled graph `F` with `|V(F)| ≥ 3`, every `p ∈ (0, 1)`, and every
`0 < δ ≤ min p (1 - p)`, there exists a symmetric kernel `Δ : [0, 1]^2 → [-δ, δ]` with
`Δ.meanDegree = 0`, `(W_p + Δ).edgeDensity = p`, and `ρ_F(W_p + Δ) > ρ_F(W_p) = rand(F, p)`. -/
theorem exists_local_perturbation_gt_randInducedDensity {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hm : 3 ≤ Fintype.card V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1)
    {δ : ℝ} (hδ_pos : 0 < δ) (hδ_le : δ ≤ min p (1 - p)) :
    ∃ (Δ : SymmKernel I (volume : Measure I)) (hΔ : IsKernelBoundedBy Δ δ),
      Δ.meanDegree = 0 ∧
      (addKernel (Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩) Δ
          (mem_Icc_const_add_of_le_min hδ_le hΔ)).edgeDensity = p ∧
      randInducedDensity F p <
        indHomDensity F
          (addKernel (Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩) Δ
            (mem_Icc_const_add_of_le_min hδ_le hΔ)) := by
  classical
  let m : ℕ := Fintype.card V
  let pI : I := ⟨p, Set.Ioo_subset_Icc_self hp⟩
  let U : SymmKernel I (volume : Measure I) := keyKernel m
  let c : UnlabeledSubgraph V → ℝ := fun H ↦
    (expansionPoly F H).eval p * δ ^ H.edgeCount * H.homDensity balancedKernel
  let H₁ : Finset (UnlabeledSubgraph V) :=
    Finset.univ.filter fun H ↦ 2 ≤ H.minDegree ∧ c H ≠ 0
  let Km : UnlabeledSubgraph V := UnlabeledSubgraph.topClique (by omega : 2 ≤ m)
  have hKm_mem : Km ∈ H₁ := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_, ?_⟩
    · dsimp only [Km]
      rw [UnlabeledSubgraph.topClique_eq_cliqueSubgraph,
        UnlabeledSubgraph.minDegree_cliqueSubgraph]
      omega
    · dsimp only [c, Km]
      have hP : (expansionPoly F (UnlabeledSubgraph.topClique (by omega : 2 ≤ m))).eval p ≠ 0 := by
        rw [expansionPoly_eval_topClique]
        exact pow_ne_zero _ (by norm_num)
      have hδe : δ ^ (UnlabeledSubgraph.topClique (by omega : 2 ≤ m)).edgeCount ≠ 0 :=
        pow_ne_zero _ hδ_pos.ne'
      have hB : (UnlabeledSubgraph.topClique (by omega : 2 ≤ m)).homDensity balancedKernel ≠ 0 := by
        rw [UnlabeledSubgraph.homDensity_topClique, kernelHomDensity_top_eq_fin]
        exact (kernelHomDensity_top_balancedKernel_pos hm).ne'
      exact mul_ne_zero (mul_ne_zero hP hδe) hB
  -- Maximize |t(H, U)| over H₁, then break ties by minimal edgeCount.
  obtain ⟨Hmax, hHmax_mem, hHmax_ge⟩ :=
    Finset.exists_max_image H₁ (fun H ↦ |H.homDensity U|) ⟨Km, hKm_mem⟩
  let M : ℝ := |Hmax.homDensity U|
  have hKm_pos : 0 < |Km.homDensity U| := by
    dsimp only [Km, U]
    rw [UnlabeledSubgraph.homDensity_topClique, kernelHomDensity_top_eq_fin]
    exact abs_pos.mpr (kernelHomDensity_top_keyKernel_neg hm).ne
  have hM_pos : 0 < M := hKm_pos.trans_le (hHmax_ge Km hKm_mem)
  let Kstar : Finset (UnlabeledSubgraph V) := H₁.filter fun H ↦ |H.homDensity U| = M
  have hKstar_nonempty : Kstar.Nonempty :=
    ⟨Hmax, Finset.mem_filter.mpr ⟨hHmax_mem, rfl⟩⟩
  obtain ⟨Hstar, hHstar_Kstar, hHstar_min⟩ :=
    Finset.exists_min_image Kstar (fun H ↦ H.edgeCount) hKstar_nonempty
  have hHstar_H₁ : Hstar ∈ H₁ := (Finset.mem_filter.mp hHstar_Kstar).1
  have hHstar_M : |Hstar.homDensity U| = M := (Finset.mem_filter.mp hHstar_Kstar).2
  have hHstar_deg : 2 ≤ Hstar.minDegree := (Finset.mem_filter.mp hHstar_H₁).2.1
  have hHstar_c_ne : c Hstar ≠ 0 := (Finset.mem_filter.mp hHstar_H₁).2.2
  have hHstar_clique : Hstar.IsClique := by
    by_contra hnc
    have hlt := abs_homDensity_keyKernel_lt_topClique hm hHstar_deg hnc
    have hle := hHmax_ge Km hKm_mem
    linarith [hHstar_M]
  obtain ⟨z, hz2, hzm, hHstar_eq⟩ :=
    UnlabeledSubgraph.exists_cliqueSubgraph_eq_of_isClique hHstar_clique
  have hz3 : 3 ≤ z := by
    have hmin := hHstar_deg
    rw [hHstar_eq, UnlabeledSubgraph.minDegree_cliqueSubgraph] at hmin
    omega
  -- Choose λ ∈ (0, 1) sufficiently close to 1 so Hstar is the unique strict maximizer in H₁.
  have hstrict_lt_edge : ∀ H ∈ Kstar, H ≠ Hstar → Hstar.edgeCount < H.edgeCount := by
    intro H hH hne
    have hH_H₁ : H ∈ H₁ := (Finset.mem_filter.mp hH).1
    have hH_M : |H.homDensity U| = M := (Finset.mem_filter.mp hH).2
    have hH_clique : H.IsClique := by
      by_contra hnc
      have hlt := abs_homDensity_keyKernel_lt_topClique hm (Finset.mem_filter.mp hH_H₁).2.1 hnc
      have hle := hHmax_ge Km hKm_mem
      linarith [hH_M]
    obtain ⟨z', hz'2, hz'm, hH_eq⟩ :=
      UnlabeledSubgraph.exists_cliqueSubgraph_eq_of_isClique hH_clique
    have hle_e := hHstar_min H hH
    refine lt_of_le_of_ne hle_e ?_
    intro heq
    rw [hHstar_eq, hH_eq, UnlabeledSubgraph.edgeCount_cliqueSubgraph,
      UnlabeledSubgraph.edgeCount_cliqueSubgraph] at heq
    have hzz' : z = z' := by
      rcases lt_trichotomy z z' with hlt | rfl | hgt
      · have : z.choose 2 < z'.choose 2 := by
          have h1 : z * (z - 1) < z' * (z' - 1) :=
            Nat.mul_lt_mul'' hlt (by omega)
          rw [Nat.choose_two_right, Nat.choose_two_right]
          have he1 : 2 ∣ z * (z - 1) := Nat.even_mul_pred_self z |>.two_dvd
          have he2 : 2 ∣ z' * (z' - 1) := Nat.even_mul_pred_self z' |>.two_dvd
          omega
        omega
      · rfl
      · have : z'.choose 2 < z.choose 2 := by
          have h1 : z' * (z' - 1) < z * (z - 1) :=
            Nat.mul_lt_mul'' hgt (by omega)
          rw [Nat.choose_two_right, Nat.choose_two_right]
          have he1 : 2 ∣ z * (z - 1) := Nat.even_mul_pred_self z |>.two_dvd
          have he2 : 2 ∣ z' * (z' - 1) := Nat.even_mul_pred_self z' |>.two_dvd
          omega
        omega
    subst hzz'
    exact hne (hH_eq.trans hHstar_eq.symm)
  -- Continuous family lam ↦ |H.homDensity (lam • U)| at lam = 1.
  let NonMax : Finset (UnlabeledSubgraph V) := H₁.filter fun H ↦ |H.homDensity U| < M
  have hex_lam : ∃ lam : ℝ, lam ∈ Set.Ioo (0 : ℝ) 1 ∧
      ∀ H ∈ H₁.erase Hstar, |H.homDensity (lam • U)| < |Hstar.homDensity (lam • U)| := by
    have hratio : ∃ r : ℝ, 0 < r ∧ r < 1 ∧
        ∀ H ∈ NonMax, |H.homDensity U| ≤ r * M := by
      by_cases hne : NonMax.Nonempty
      · obtain ⟨H0, hH0, hmax0⟩ := Finset.exists_max_image NonMax (fun H ↦ |H.homDensity U|) hne
        have hlt0 : |H0.homDensity U| < M := (Finset.mem_filter.mp hH0).2
        let r : ℝ := max (1 / 2) (|H0.homDensity U| / M)
        refine ⟨r, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
          max_lt (by norm_num) ((div_lt_one hM_pos).mpr hlt0), fun H hH ↦ ?_⟩
        have h1 : |H.homDensity U| ≤ |H0.homDensity U| := hmax0 H hH
        have h2 : |H0.homDensity U| = (|H0.homDensity U| / M) * M := by
          field_simp [hM_pos.ne']
        have h3 : (|H0.homDensity U| / M) * M ≤ r * M :=
          mul_le_mul_of_nonneg_right (le_max_right _ _) hM_pos.le
        linarith
      · refine ⟨1 / 2, by norm_num, by norm_num, fun H hH ↦
          absurd ⟨H, hH⟩ hne⟩
    obtain ⟨r, hr0, hr1, hr⟩ := hratio
    -- Pick lam ∈ (0, 1) with r < lam ^ Hstar.edgeCount.
    have hlim : Tendsto (fun t : ℝ ↦ t ^ Hstar.edgeCount) (𝓝[<] (1 : ℝ))
        (𝓝 ((1 : ℝ) ^ Hstar.edgeCount)) :=
      (continuous_pow Hstar.edgeCount).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    rw [one_pow] at hlim
    have hev1 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), r < t ^ Hstar.edgeCount :=
      hlim.eventually (Ioi_mem_nhds hr1)
    have hev2 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), 0 < t :=
      (tendsto_id.mono_left nhdsWithin_le_nhds).eventually (Ioi_mem_nhds zero_lt_one)
    have hev3 : ∀ᶠ t : ℝ in 𝓝[<] (1 : ℝ), t < 1 := self_mem_nhdsWithin
    obtain ⟨lam, hlam_r, hlam_pos, hlam_lt1⟩ := (hev1.and (hev2.and hev3)).exists
    refine ⟨lam, ⟨hlam_pos, hlam_lt1⟩, fun H hH ↦ ?_⟩
    have hH_H₁ : H ∈ H₁ := Finset.mem_of_mem_erase hH
    have hH_ne : H ≠ Hstar := Finset.ne_of_mem_erase hH
    rw [UnlabeledSubgraph.homDensity_smul, UnlabeledSubgraph.homDensity_smul,
      abs_mul, abs_mul, abs_pow, abs_pow, abs_of_pos hlam_pos, hHstar_M]
    rcases lt_or_eq_of_le (hHmax_ge H hH_H₁) with hlt | heq
    · have hH_nm : H ∈ NonMax := Finset.mem_filter.mpr ⟨hH_H₁, hlt⟩
      have hlam_pow_le1 : lam ^ H.edgeCount ≤ 1 := pow_le_one₀ hlam_pos.le hlam_lt1.le
      calc lam ^ H.edgeCount * |H.homDensity U|
          ≤ 1 * (r * M) :=
            mul_le_mul hlam_pow_le1 (hr H hH_nm) (abs_nonneg _) zero_le_one
        _ = r * M := one_mul _
        _ < lam ^ Hstar.edgeCount * M := mul_lt_mul_of_pos_right hlam_r hM_pos
    · have hH_Kstar : H ∈ Kstar := Finset.mem_filter.mpr ⟨hH_H₁, heq⟩
      rw [heq]
      exact mul_lt_mul_of_pos_right
        (pow_lt_pow_right_of_lt_one₀ hlam_pos hlam_lt1 (hstrict_lt_edge H hH_Kstar hH_ne))
        hM_pos
  obtain ⟨lam, hlam, hdom⟩ := hex_lam
  let Ulam : SymmKernel I (volume : Measure I) := lam • U
  have hUlam_mem : ∀ x y : I, Ulam x y ∈ Set.Icc (-1 : ℝ) 1 := fun x y ↦ by
    rw [Set.mem_Icc, ← abs_le]
    simp only [Ulam, SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hlam.1]
    have hUxy : |U x y| ≤ 1 := abs_le.mpr (keyKernel_mem_Icc m x y)
    exact (mul_le_mul hlam.2.le hUxy (abs_nonneg _) zero_le_one).trans_eq (mul_one 1)
  have hHstar_lam_pos : 0 < |Hstar.homDensity Ulam| := by
    rw [UnlabeledSubgraph.homDensity_smul, abs_mul, abs_pow, abs_of_pos hlam.1, hHstar_M]
    exact mul_pos (pow_pos hlam.1 _) hM_pos
  -- Choose uniform gap γ ∈ (0, 1).
  have hex_gamma : ∃ γ : ℝ, 0 < γ ∧ γ < 1 ∧
      ∀ H ∈ H₁.erase Hstar, |H.homDensity Ulam| ≤ γ * |Hstar.homDensity Ulam| := by
    by_cases hne : (H₁.erase Hstar).Nonempty
    · obtain ⟨H0, hH0, hmax0⟩ :=
        Finset.exists_max_image (H₁.erase Hstar) (fun H ↦ |H.homDensity Ulam|) hne
      have hlt0 : |H0.homDensity Ulam| < |Hstar.homDensity Ulam| := hdom H0 hH0
      let γ : ℝ := max (1 / 2) (|H0.homDensity Ulam| / |Hstar.homDensity Ulam|)
      refine ⟨γ, lt_of_lt_of_le (by norm_num) (le_max_left _ _),
        max_lt (by norm_num) ((div_lt_one hHstar_lam_pos).mpr hlt0), fun H hH ↦ ?_⟩
      have h1 : |H.homDensity Ulam| ≤ |H0.homDensity Ulam| := hmax0 H hH
      have h2 : |H0.homDensity Ulam| =
          (|H0.homDensity Ulam| / |Hstar.homDensity Ulam|) * |Hstar.homDensity Ulam| := by
        field_simp [hHstar_lam_pos.ne']
      have h3 : (|H0.homDensity Ulam| / |Hstar.homDensity Ulam|) * |Hstar.homDensity Ulam| ≤
          γ * |Hstar.homDensity Ulam| :=
        mul_le_mul_of_nonneg_right (le_max_right _ _) hHstar_lam_pos.le
      linarith
    · exact ⟨1 / 2, by norm_num, by norm_num, fun H hH ↦ absurd ⟨H, hH⟩ hne⟩
  obtain ⟨γ, hγ0, hγ1, hγ⟩ := hex_gamma
  -- Choose sign-fixing kernel W ∈ {SymmKernel.const volume 1, keyKernel z}.
  let W : SymmKernel I (volume : Measure I) :=
    if 0 < c Hstar then SymmKernel.const (volume : Measure I) 1 else keyKernel z
  have hW_mem : ∀ x y : I, W x y ∈ Set.Icc (-1 : ℝ) 1 := fun x y ↦ by
    dsimp only [W]
    split_ifs
    · simp [SymmKernel.const_apply]
    · exact keyKernel_mem_Icc z x y
  have hmain_pos : 0 < c Hstar * Hstar.homDensity W := by
    dsimp only [W]
    split_ifs with hpos
    · have hW1 : Hstar.homDensity (SymmKernel.const (volume : Measure I) 1) = 1 := by
        rw [hHstar_eq, UnlabeledSubgraph.homDensity_cliqueSubgraph, kernelHomDensity_const_one]
      rw [hW1, mul_one]
      exact hpos
    · have hneg_c : c Hstar < 0 := lt_of_le_of_ne (le_of_not_gt hpos) hHstar_c_ne
      have hWneg : Hstar.homDensity (keyKernel z) < 0 := by
        rw [hHstar_eq, UnlabeledSubgraph.homDensity_cliqueSubgraph]
        exact kernelHomDensity_top_keyKernel_neg hz3
      exact mul_pos_of_neg_of_neg hneg_c hWneg
  -- Choose even tensor power N = 2 * k so the leading term dominates the tail.
  let S : ℝ := ∑ H ∈ H₁.erase Hstar, |c H|
  have hS_nonneg : 0 ≤ S := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have hlim_pow : Tendsto (fun k : ℕ ↦ γ ^ (2 * k) * S) atTop (𝓝 0) := by
    have hγ2_lt : γ ^ 2 < 1 := by nlinarith
    have hγ2_nonneg : 0 ≤ γ ^ 2 := sq_nonneg γ
    have hpow : Tendsto (fun k : ℕ ↦ (γ ^ 2) ^ k) atTop (𝓝 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hγ2_nonneg hγ2_lt
    simpa [pow_mul] using hpow.mul_const S
  obtain ⟨k, hk⟩ := (hlim_pow.eventually (Iio_mem_nhds hmain_pos)).exists
  let N : ℕ := 2 * k
  let core : SymmKernel I (volume : Measure I) :=
    kernelTensor (kernelTensor balancedKernel (kernelTensorPow Ulam N)) W
  let Δ : SymmKernel I (volume : Measure I) := δ • core
  have hcore_mem : ∀ x y : I, core x y ∈ Set.Icc (-1 : ℝ) 1 :=
    kernelTensor_mem_Icc
      (kernelTensor_mem_Icc balancedKernel_mem_Icc (kernelTensorPow_mem_Icc hUlam_mem N)) hW_mem
  have hΔ : IsKernelBoundedBy Δ δ := by
    rw [isKernelBoundedBy_iff]
    intro x y
    rw [Set.mem_Icc, ← abs_le]
    simp only [Δ, SymmKernel.coe_smul, Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hδ_pos]
    have hcxy : |core x y| ≤ 1 := abs_le.mpr (hcore_mem x y)
    exact (mul_le_mul_of_nonneg_left hcxy hδ_pos.le).trans_eq (mul_one δ)
  have hEdge : Δ.meanDegree = 0 := by
    rw [SymmKernel.meanDegree_smul, SymmKernel.meanDegree_eq_kernelHomDensity_top_fin_two,
      kernelHomDensity_kernelTensor, kernelHomDensity_kernelTensor,
      ← SymmKernel.meanDegree_eq_kernelHomDensity_top_fin_two,
      isRegularOf_zero_balancedKernel.meanDegree_eq, zero_mul, zero_mul, mul_zero]
  have hmem := mem_Icc_const_add_of_le_min (p := pI) hδ_le hΔ
  refine ⟨Δ, hΔ, hEdge, ?_, ?_⟩
  · rw [edgeDensity_addKernel, Graphon.edgeDensity_const, hEdge, add_zero]
  · rw [indHomDensity_addKernel_constGraphon F pI Δ hmem]
    have hterm_eq (H : UnlabeledSubgraph V) :
        (expansionPoly F H).eval p * H.homDensity Δ =
          c H * H.homDensity Ulam ^ N * H.homDensity W := by
      dsimp only [Δ, core, c]
      rw [UnlabeledSubgraph.homDensity_smul, UnlabeledSubgraph.homDensity_kernelTensor,
        UnlabeledSubgraph.homDensity_kernelTensor, UnlabeledSubgraph.homDensity_kernelTensorPow]
      ring
    have hsum_restrict :
        (∑ H : UnlabeledSubgraph V, (expansionPoly F H).eval p * H.homDensity Δ) =
          ∑ H ∈ H₁, c H * H.homDensity Ulam ^ N * H.homDensity W := by
      rw [← Finset.sum_subset (Finset.subset_univ H₁)]
      · exact Finset.sum_congr rfl fun H _ ↦ hterm_eq H
      · intro H _ hnot
        rw [hterm_eq H]
        simp only [H₁, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hnot
        by_cases hd : 2 ≤ H.minDegree
        · rw [hnot hd, zero_mul, zero_mul]
        · dsimp only [c]
          rw [UnlabeledSubgraph.homDensity_eq_zero_of_minDegree_lt_two (by omega)
            isRegularOf_zero_balancedKernel, mul_zero, zero_mul, zero_mul]
    change randInducedDensity F p <
      randInducedDensity F p +
        ∑ H : UnlabeledSubgraph V, (expansionPoly F H).eval p * H.homDensity Δ
    rw [hsum_restrict, ← Finset.add_sum_erase _ _ hHstar_H₁]
    have hpow_even : Hstar.homDensity Ulam ^ N = |Hstar.homDensity Ulam| ^ N := by
      exact (Even.pow_abs ⟨k, by omega⟩ (Hstar.homDensity Ulam)).symm
    have htail_le :
        |∑ H ∈ H₁.erase Hstar, c H * H.homDensity Ulam ^ N * H.homDensity W| ≤
          |Hstar.homDensity Ulam| ^ N * (γ ^ N * S) := by
      calc |∑ H ∈ H₁.erase Hstar, c H * H.homDensity Ulam ^ N * H.homDensity W|
          ≤ ∑ H ∈ H₁.erase Hstar, |c H * H.homDensity Ulam ^ N * H.homDensity W| :=
            Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ H ∈ H₁.erase Hstar, |c H| * (γ * |Hstar.homDensity Ulam|) ^ N := by
            refine Finset.sum_le_sum fun H hH ↦ ?_
            rw [abs_mul, abs_mul, abs_pow]
            have hW1 : |H.homDensity W| ≤ 1 := abs_unlabeledSubgraph_homDensity_le_one H hW_mem
            have hU1 : |H.homDensity Ulam| ^ N ≤ (γ * |Hstar.homDensity Ulam|) ^ N :=
              pow_le_pow_left₀ (abs_nonneg _) (hγ H hH) N
            calc |c H| * |H.homDensity Ulam| ^ N * |H.homDensity W|
                ≤ |c H| * |H.homDensity Ulam| ^ N * 1 :=
                  mul_le_mul_of_nonneg_left hW1 (by positivity)
              _ = |c H| * |H.homDensity Ulam| ^ N := mul_one _
              _ ≤ |c H| * (γ * |Hstar.homDensity Ulam|) ^ N :=
                  mul_le_mul_of_nonneg_left hU1 (abs_nonneg _)
        _ = |Hstar.homDensity Ulam| ^ N * (γ ^ N * S) := by
            dsimp only [S]
            simp_rw [mul_pow]
            rw [← Finset.sum_mul]
            ring
    have htail_lo : -(|Hstar.homDensity Ulam| ^ N * (γ ^ N * S)) ≤
        ∑ H ∈ H₁.erase Hstar, c H * H.homDensity Ulam ^ N * H.homDensity W :=
      (abs_le.mp htail_le).1
    have hlead_eq : c Hstar * Hstar.homDensity Ulam ^ N * Hstar.homDensity W =
        |Hstar.homDensity Ulam| ^ N * (c Hstar * Hstar.homDensity W) := by
      rw [hpow_even]; ring
    have hdiff_pos :
        0 < |Hstar.homDensity Ulam| ^ N * (c Hstar * Hstar.homDensity W - γ ^ N * S) :=
      mul_pos (pow_pos hHstar_lam_pos N) (sub_pos.mpr hk)
    linarith

/-- At $\delta = 0$, every $[0, 0]$-valued symmetric kernel is identically zero, so
$W_p + \Delta = W_p$ and strict inequality $\rho_F(W_p + \Delta) > \mathrm{rand}(F, p)$ fails. -/
theorem not_exists_local_perturbation_at_delta_zero {V : Type*} [Fintype V]
    (F : SimpleGraph V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    ¬ ∃ (Δ : SymmKernel I (volume : Measure I)) (hΔ : IsKernelBoundedBy Δ 0),
      randInducedDensity F p <
        indHomDensity F
          (addKernel (Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩) Δ
            (mem_Icc_const_add_of_le_min
              (le_min hp.1.le (sub_nonneg.mpr hp.2.le)) hΔ)) := by
  rintro ⟨Δ, hΔ, hlt⟩
  have hzero : ∀ x y : I, Δ x y = 0 := fun x y ↦ by
    have h := (isKernelBoundedBy_iff Δ 0).mp hΔ x y
    linarith [h.1, h.2]
  have hW : addKernel (Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩) Δ
      (mem_Icc_const_add_of_le_min (le_min hp.1.le (sub_nonneg.mpr hp.2.le)) hΔ) =
      Graphon.const (volume : Measure I) ⟨p, Set.Ioo_subset_Icc_self hp⟩ := by
    ext x y
    simp [hzero x y]
  rw [hW, indHomDensity_const_unitInterval] at hlt
  exact lt_irrefl _ hlt

/-- For every finite labeled graph `F` with `|V(F)| ≥ 3` and every edge density `p ∈ (0, 1)`, the
binomial random graph density `rand(F, p)` is strictly less than the maximum achievable induced
density `I(F, p)`. -/
theorem randInducedDensity_lt_maxInducedDensityAtEdgeDensity {V : Type*} [Fintype V]
    (F : SimpleGraph V) (hm : 3 ≤ Fintype.card V) {p : ℝ} (hp : p ∈ Set.Ioo (0 : ℝ) 1) :
    randInducedDensity F p < maxInducedDensityAtEdgeDensity F p := by
  have hδ_pos : 0 < min p (1 - p) := lt_min hp.1 (sub_pos.mpr hp.2)
  obtain ⟨Δ, hΔ, _, hedge, hlt⟩ :=
    exists_local_perturbation_gt_randInducedDensity F hm hp hδ_pos le_rfl
  exact randInducedDensity_lt_maxInducedDensity_of_exists_graphon F ⟨_, hedge, hlt⟩

end MainTheorems

end Papers.arxiv_2306_13014

end
