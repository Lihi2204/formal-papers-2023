module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, Victor Alberto
   Zavala-Perez, "Analysis of linearized Weyl gravity via the Hamilton-Jacobi method",
   arXiv:2302.07997 (v1), https://arxiv.org/abs/2302.07997. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2302_07997/README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Papers.arxiv_2302_07997.Spacetime

import TauCeti.Analysis.Distribution.SchwartzSpace.Deriv

/-!
# 4D Schwartz Differential Calculus and Metric Perturbations (`eq02`)

This module defines coordinate partial derivatives `partial4`, `partial4Up`, d'Alembertian
`waveBox`, and spacetime `L²` pairings `l2Inner4` on 4D Schwartz functions, together with the
symmetric metric perturbation space `MetricPerturbation` (`eq02`) and nondegeneracy of the
perturbed metric `g = η + h` under a pointwise row-sum bound.

## Main declarations

- `Papers.arxiv_2302_07997.minkowskiSign`: diagonal metric signs `(-1, 1, 1, 1)`.
- `Papers.arxiv_2302_07997.partial4`, `partial4Up`, `waveBox`: spacetime differential operators
  on `𝓢(Spacetime, ℝ)` with commutativity and integration-by-parts identities.
- `Papers.arxiv_2302_07997.schwartzMul`, `l2Inner4`: Schwartz pointwise product and `L²` inner
  product on `Spacetime`.
- `Papers.arxiv_2302_07997.MetricPerturbation`: symmetric `4 × 4` Schwartz perturbation `h_{μν}`
  with `trace`, `spatialTrace`, `entryUp`, and `entryMixed`.
- `Papers.arxiv_2302_07997.perturbedBilin4`, `perturbedBilin4_nondegenerate_of_bound`:
  perturbed spacetime metric `g = η + h` (`eq02`) and nondegeneracy for small `h`.

## Source correspondence

`main.tex` (`arXiv:2302.07997v1`), Sections 1–2:
- Section 1 (`(-,+,+,+)` index raising/lowering): `minkowskiSign`, `partial4Up`, `waveBox`.
- `\label{eq02}`: `MetricPerturbation`, `perturbedBilin4`, `perturbedBilin4_isSymm`,
  `perturbedBilin4_nondegenerate_of_bound`.

## Formalization Notes

None.
-/

noncomputable section

namespace Papers.arxiv_2302_07997

open MeasureTheory SchwartzMap
open scoped LineDeriv SchwartzMap

public section

/-! ### 1. Minkowski Sign, Derivatives, and Schwartz Integration Tools -/

/-- Diagonal sign `η_{μμ} = η^{μμ}` of the mostly-positive Minkowski metric: `-1` at `0`, `1` at
spatial indices `1, 2, 3`. -/
def minkowskiSign (μ : Fin 4) : ℝ :=
  if μ = 0 then -1 else 1

lemma minkowskiSign_def (μ : Fin 4) :
    minkowskiSign μ = if μ = 0 then -1 else 1 := by rfl

@[simp]
theorem minkowskiSign_zero : minkowskiSign 0 = -1 := by
  simp [minkowskiSign_def]

@[simp]
theorem minkowskiSign_one : minkowskiSign 1 = 1 := by
  simp [minkowskiSign_def]

@[simp]
theorem minkowskiSign_two : minkowskiSign 2 = 1 := by
  simp [minkowskiSign_def]

@[simp]
theorem minkowskiSign_three : minkowskiSign 3 = 1 := by
  simp [minkowskiSign_def]

@[simp]
theorem minkowskiSign_succ (i : Fin 3) : minkowskiSign i.succ = 1 := by
  simp [minkowskiSign_def, Fin.succ_ne_zero]

@[simp]
theorem minkowskiSign_mul_self (μ : Fin 4) : minkowskiSign μ * minkowskiSign μ = 1 := by
  fin_cases μ <;> simp

theorem minkowskiEta_eq_ite_sign (μ ν : Fin 4) :
    minkowskiEta μ ν = if μ = ν then minkowskiSign μ else 0 := by
  simp [minkowskiEta_def, minkowskiSign_def]

/-- Coordinate partial derivative `∂_μ` on 4D Schwartz functions. -/
def partial4 (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) : 𝓢(Spacetime, ℝ) :=
  LineDeriv.lineDerivOpCLM ℝ 𝓢(Spacetime, ℝ) (spacetimeBasis μ) f

lemma partial4_def (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ f = ∂_{spacetimeBasis μ} f := by rfl

@[simp]
theorem partial4_apply (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) (x : Spacetime) :
    partial4 μ f x = ∂_{spacetimeBasis μ} f x := by rfl

@[simp]
theorem partial4_add (μ : Fin 4) (f g : 𝓢(Spacetime, ℝ)) :
    partial4 μ (f + g) = partial4 μ f + partial4 μ g :=
  map_add _ f g

@[simp]
theorem partial4_smul (μ : Fin 4) (c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ (c • f) = c • partial4 μ f :=
  map_smul _ c f

@[simp]
theorem partial4_sub (μ : Fin 4) (f g : 𝓢(Spacetime, ℝ)) :
    partial4 μ (f - g) = partial4 μ f - partial4 μ g :=
  map_sub _ f g

@[simp]
theorem partial4_neg (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ (-f) = -partial4 μ f :=
  map_neg _ f

@[simp]
theorem partial4_zero (μ : Fin 4) : partial4 μ 0 = 0 :=
  map_zero _

theorem partial4_sum {ι : Type*} (s : Finset ι) (μ : Fin 4) (f : ι → 𝓢(Spacetime, ℝ)) :
    partial4 μ (∑ i ∈ s, f i) = ∑ i ∈ s, partial4 μ (f i) :=
  map_sum _ f s

theorem partial4_comm (μ ν : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ (partial4 ν f) = partial4 ν (partial4 μ f) := by
  simp only [partial4_def]
  exact SchwartzMap.lineDerivOp_comm f (spacetimeBasis μ) (spacetimeBasis ν)

/-- Raised-index partial derivative `∂^μ = η^{μν} ∂_ν = minkowskiSign μ • ∂_μ`. -/
def partial4Up (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) : 𝓢(Spacetime, ℝ) :=
  minkowskiSign μ • partial4 μ f

lemma partial4Up_def (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up μ f = minkowskiSign μ • partial4 μ f := by rfl

@[simp]
theorem partial4Up_apply (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) (x : Spacetime) :
    partial4Up μ f x = minkowskiSign μ * partial4 μ f x := by
  simp [partial4Up_def, smul_eq_mul]

@[simp]
theorem partial4Up_add (μ : Fin 4) (f g : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (f + g) = partial4Up μ f + partial4Up μ g := by
  simp [partial4Up_def, smul_add]

@[simp]
theorem partial4Up_smul (μ : Fin 4) (c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (c • f) = c • partial4Up μ f := by
  rw [partial4Up_def, partial4_smul, smul_comm]; rfl

@[simp]
theorem partial4Up_sub (μ : Fin 4) (f g : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (f - g) = partial4Up μ f - partial4Up μ g := by
  simp [partial4Up_def, smul_sub]

@[simp]
theorem partial4Up_neg (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (-f) = -partial4Up μ f := by
  simp [partial4Up_def]

@[simp]
theorem partial4Up_zero (μ : Fin 4) : partial4Up μ 0 = 0 := by
  simp [partial4Up_def]

theorem partial4Up_sum {ι : Type*} (s : Finset ι) (μ : Fin 4) (f : ι → 𝓢(Spacetime, ℝ)) :
    partial4Up μ (∑ i ∈ s, f i) = ∑ i ∈ s, partial4Up μ (f i) := by
  simp [partial4Up_def, partial4_sum, Finset.smul_sum]

theorem partial4Up_comm (μ ν : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (partial4Up ν f) = partial4Up ν (partial4Up μ f) := by
  simp only [partial4Up_def, partial4_smul, smul_comm (minkowskiSign μ), partial4_comm μ ν]

theorem partial4_partial4Up_comm (μ ν : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ (partial4Up ν f) = partial4Up ν (partial4 μ f) := by
  simp [partial4Up_def, partial4_comm μ ν]

/-- Minkowski d'Alembertian `□ f = ∂_μ ∂^μ f = -∂_0^2 f + ∂_1^2 f + ∂_2^2 f + ∂_3^2 f`. -/
def waveBox (f : 𝓢(Spacetime, ℝ)) : 𝓢(Spacetime, ℝ) :=
  ∑ μ : Fin 4, partial4 μ (partial4Up μ f)

lemma waveBox_def (f : 𝓢(Spacetime, ℝ)) :
    waveBox f = ∑ μ : Fin 4, partial4 μ (partial4Up μ f) := by rfl

@[simp]
theorem waveBox_apply (f : 𝓢(Spacetime, ℝ)) (x : Spacetime) :
    waveBox f x = ∑ μ : Fin 4, minkowskiSign μ * partial4 μ (partial4 μ f) x := by
  simp [waveBox_def, partial4Up_def]

@[simp]
theorem waveBox_add (f g : 𝓢(Spacetime, ℝ)) :
    waveBox (f + g) = waveBox f + waveBox g := by
  simp [waveBox_def, Finset.sum_add_distrib]

@[simp]
theorem waveBox_smul (c : ℝ) (f : 𝓢(Spacetime, ℝ)) :
    waveBox (c • f) = c • waveBox f := by
  simp [waveBox_def, Finset.smul_sum]

@[simp]
theorem waveBox_sub (f g : 𝓢(Spacetime, ℝ)) :
    waveBox (f - g) = waveBox f - waveBox g := by
  simp [waveBox_def, Finset.sum_sub_distrib]

@[simp]
theorem waveBox_neg (f : 𝓢(Spacetime, ℝ)) : waveBox (-f) = -waveBox f := by
  simp [waveBox_def, Finset.sum_neg_distrib]

@[simp]
theorem waveBox_zero : waveBox 0 = 0 := by
  simp [waveBox_def]

theorem waveBox_sum {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Spacetime, ℝ)) :
    waveBox (∑ i ∈ s, f i) = ∑ i ∈ s, waveBox (f i) := by
  simp only [waveBox_def, partial4Up_sum, partial4_sum]
  exact Finset.sum_comm

theorem partial4_waveBox (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4 μ (waveBox f) = waveBox (partial4 μ f) := by
  simp only [waveBox_def, partial4_sum, partial4_partial4Up_comm]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [partial4_comm μ ν]

theorem partial4Up_waveBox (μ : Fin 4) (f : 𝓢(Spacetime, ℝ)) :
    partial4Up μ (waveBox f) = waveBox (partial4Up μ f) := by
  simp only [partial4Up_def, waveBox_smul, partial4_waveBox]

/-- Pointwise product of two 4D Schwartz functions as a 4D Schwartz function. -/
def schwartzMul (f g : 𝓢(Spacetime, ℝ)) : 𝓢(Spacetime, ℝ) :=
  SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g

lemma schwartzMul_def (f g : 𝓢(Spacetime, ℝ)) :
    schwartzMul f g = SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g := by rfl

@[simp]
theorem schwartzMul_apply (f g : 𝓢(Spacetime, ℝ)) (x : Spacetime) :
    schwartzMul f g x = f x * g x := by rfl

/-- Spacetime `L²` pairing `∫ f(x) g(x) d⁴x` of 4D Schwartz functions. -/
def l2Inner4 (f g : 𝓢(Spacetime, ℝ)) : ℝ :=
  ∫ x : Spacetime, schwartzMul f g x

lemma l2Inner4_def (f g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f g = ∫ x : Spacetime, f x * g x := by rfl

theorem l2Inner4_comm (f g : 𝓢(Spacetime, ℝ)) : l2Inner4 f g = l2Inner4 g f := by
  simp only [l2Inner4_def, mul_comm]

@[simp]
theorem l2Inner4_zero_left (g : 𝓢(Spacetime, ℝ)) : l2Inner4 0 g = 0 := by
  simp [l2Inner4_def]

@[simp]
theorem l2Inner4_zero_right (f : 𝓢(Spacetime, ℝ)) : l2Inner4 f 0 = 0 := by
  simp [l2Inner4_def]

theorem l2Inner4_add_left (f₁ f₂ g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (f₁ + f₂) g = l2Inner4 f₁ g + l2Inner4 f₂ g := by
  simp only [l2Inner4_def, add_apply, add_mul]
  exact integral_add (schwartzMul f₁ g).integrable (schwartzMul f₂ g).integrable

theorem l2Inner4_add_right (f g₁ g₂ : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f (g₁ + g₂) = l2Inner4 f g₁ + l2Inner4 f g₂ := by
  rw [l2Inner4_comm, l2Inner4_add_left, l2Inner4_comm g₁ f, l2Inner4_comm g₂ f]

theorem l2Inner4_smul_left (c : ℝ) (f g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (c • f) g = c * l2Inner4 f g := by
  simp only [l2Inner4_def, smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem l2Inner4_smul_right (c : ℝ) (f g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f (c • g) = c * l2Inner4 f g := by
  rw [l2Inner4_comm, l2Inner4_smul_left, l2Inner4_comm]

theorem l2Inner4_neg_left (f g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (-f) g = -l2Inner4 f g := by
  rw [← neg_one_smul ℝ f, l2Inner4_smul_left]; ring

theorem l2Inner4_neg_right (f g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f (-g) = -l2Inner4 f g := by
  rw [← neg_one_smul ℝ g, l2Inner4_smul_right]; ring

theorem l2Inner4_sub_left (f₁ f₂ g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (f₁ - f₂) g = l2Inner4 f₁ g - l2Inner4 f₂ g := by
  simp only [sub_eq_add_neg, l2Inner4_add_left, l2Inner4_neg_left]

theorem l2Inner4_sub_right (f g₁ g₂ : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f (g₁ - g₂) = l2Inner4 f g₁ - l2Inner4 f g₂ := by
  simp only [sub_eq_add_neg, l2Inner4_add_right, l2Inner4_neg_right]

theorem l2Inner4_sum_left {ι : Type*} (s : Finset ι) (f : ι → 𝓢(Spacetime, ℝ))
    (g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 (∑ i ∈ s, f i) g = ∑ i ∈ s, l2Inner4 (f i) g := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => simp [Finset.sum_cons, l2Inner4_add_left, ih]

theorem l2Inner4_sum_right {ι : Type*} (s : Finset ι) (f : 𝓢(Spacetime, ℝ))
    (g : ι → 𝓢(Spacetime, ℝ)) :
    l2Inner4 f (∑ i ∈ s, g i) = ∑ i ∈ s, l2Inner4 f (g i) := by
  rw [l2Inner4_comm, l2Inner4_sum_left]
  refine Finset.sum_congr rfl fun i _ ↦ l2Inner4_comm _ _

theorem l2Inner4_partial4_right (f g : 𝓢(Spacetime, ℝ)) (μ : Fin 4) :
    l2Inner4 f (partial4 μ g) = -l2Inner4 (partial4 μ f) g := by
  simp only [l2Inner4_def, partial4_def]
  exact SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g (spacetimeBasis μ)

theorem l2Inner4_partial4_left (f g : 𝓢(Spacetime, ℝ)) (μ : Fin 4) :
    l2Inner4 (partial4 μ f) g = -l2Inner4 f (partial4 μ g) := by
  rw [l2Inner4_partial4_right, neg_neg]

theorem l2Inner4_partial4_partial4_left (f g : 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) :
    l2Inner4 (partial4 μ (partial4 ν f)) g = l2Inner4 f (partial4 μ (partial4 ν g)) := by
  rw [l2Inner4_partial4_left, l2Inner4_partial4_left, neg_neg, partial4_comm]

theorem l2Inner4_partial4Up_right (f g : 𝓢(Spacetime, ℝ)) (μ : Fin 4) :
    l2Inner4 f (partial4Up μ g) = -l2Inner4 (partial4Up μ f) g := by
  simp only [partial4Up_def, l2Inner4_smul_right, l2Inner4_smul_left, l2Inner4_partial4_right]
  ring

theorem l2Inner4_partial4Up_left (f g : 𝓢(Spacetime, ℝ)) (μ : Fin 4) :
    l2Inner4 (partial4Up μ f) g = -l2Inner4 f (partial4Up μ g) := by
  rw [l2Inner4_partial4Up_right, neg_neg]

theorem l2Inner4_partial4Up_partial4Up_left (f g : 𝓢(Spacetime, ℝ)) (μ ν : Fin 4) :
    l2Inner4 (partial4Up μ (partial4Up ν f)) g = l2Inner4 f (partial4Up μ (partial4Up ν g)) := by
  rw [l2Inner4_partial4Up_left, l2Inner4_partial4Up_left, neg_neg, partial4Up_comm]

theorem l2Inner4_waveBox_right (f g : 𝓢(Spacetime, ℝ)) :
    l2Inner4 f (waveBox g) = l2Inner4 (waveBox f) g := by
  simp only [waveBox_def, l2Inner4_sum_right, l2Inner4_sum_left]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [l2Inner4_partial4_right, l2Inner4_partial4Up_right, neg_neg, partial4_partial4Up_comm]

theorem sum_sign_l2Inner4_partial4_sq (f g : 𝓢(Spacetime, ℝ)) :
    (∑ μ : Fin 4, minkowskiSign μ * l2Inner4 (partial4 μ f) (partial4 μ g)) =
      -l2Inner4 f (waveBox g) := by
  rw [waveBox_def, l2Inner4_sum_right, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [l2Inner4_partial4_left, partial4Up_def, partial4_smul, l2Inner4_smul_right]
  ring

/-! ### 2. Symmetric Metric Perturbations and Nondegeneracy (`eq02`) -/

/-- Symmetric `(0, 2)` metric perturbation `h_{μν} = h_{νμ}` of Schwartz class on 4D Minkowski
spacetime (`eq02`). -/
@[ext]
public structure MetricPerturbation where
  /-- Component Schwartz functions `h_{μν}` on 4D spacetime. -/
  entry : Fin 4 → Fin 4 → 𝓢(Spacetime, ℝ)
  /-- Metric symmetry `h_{μν} = h_{νμ}`. -/
  symm : ∀ μ ν : Fin 4, entry μ ν = entry ν μ

instance : Zero MetricPerturbation where
  zero := ⟨fun _ _ ↦ 0, fun _ _ ↦ rfl⟩

instance : Add MetricPerturbation where
  add h k := ⟨fun μ ν ↦ h.entry μ ν + k.entry μ ν, fun μ ν ↦ by rw [h.symm, k.symm]⟩

instance : Neg MetricPerturbation where
  neg h := ⟨fun μ ν ↦ -h.entry μ ν, fun μ ν ↦ by rw [h.symm]⟩

instance : Sub MetricPerturbation where
  sub h k := ⟨fun μ ν ↦ h.entry μ ν - k.entry μ ν, fun μ ν ↦ by rw [h.symm, k.symm]⟩

instance : SMul ℝ MetricPerturbation where
  smul c h := ⟨fun μ ν ↦ c • h.entry μ ν, fun μ ν ↦ by rw [h.symm]⟩

@[simp]
theorem zero_entry (μ ν : Fin 4) : (0 : MetricPerturbation).entry μ ν = 0 := rfl

@[simp]
theorem add_entry (h k : MetricPerturbation) (μ ν : Fin 4) :
    (h + k).entry μ ν = h.entry μ ν + k.entry μ ν := rfl

@[simp]
theorem neg_entry (h : MetricPerturbation) (μ ν : Fin 4) :
    (-h).entry μ ν = -h.entry μ ν := rfl

@[simp]
theorem sub_entry (h k : MetricPerturbation) (μ ν : Fin 4) :
    (h - k).entry μ ν = h.entry μ ν - k.entry μ ν := rfl

@[simp]
theorem smul_entry (c : ℝ) (h : MetricPerturbation) (μ ν : Fin 4) :
    (c • h).entry μ ν = c • h.entry μ ν := rfl

instance : AddCommGroup MetricPerturbation where
  add_assoc a b c := by ext μ ν x; simp [add_assoc]
  zero_add a := by ext μ ν x; simp
  add_zero a := by ext μ ν x; simp
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel a := by ext μ ν x; simp
  add_comm a b := by ext μ ν x; simp [add_comm]
  sub_eq_add_neg a b := by ext μ ν x; simp [sub_eq_add_neg]

instance : Module ℝ MetricPerturbation where
  one_smul a := by ext μ ν x; simp
  mul_smul c d a := by ext μ ν x; simp [mul_smul]
  smul_zero c := by ext μ ν x; simp
  smul_add c a b := by ext μ ν x; simp [smul_add]
  add_smul c d a := by ext μ ν x; simp [add_smul]
  zero_smul a := by ext μ ν x; simp

/-- Trace `h = η^{μν} h_{μν} = -h_{00} + h_{11} + h_{22} + h_{33}` of a perturbation. -/
def MetricPerturbation.trace (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ μ : Fin 4, minkowskiSign μ • h.entry μ μ

/-- Spatial trace `h̃ = h_{11} + h_{22} + h_{33}`. -/
def MetricPerturbation.spatialTrace (h : MetricPerturbation) : 𝓢(Spacetime, ℝ) :=
  ∑ i : Fin 3, h.entry i.succ i.succ

/-- Contravariant components `h^{μν} = η^{μα} η^{νβ} h_{αβ}`. -/
def MetricPerturbation.entryUp (h : MetricPerturbation) (μ ν : Fin 4) : 𝓢(Spacetime, ℝ) :=
  (minkowskiSign μ * minkowskiSign ν) • h.entry μ ν

/-- Mixed components `h_μ{}^ν = η^{να} h_{μα}`. -/
def MetricPerturbation.entryMixed (h : MetricPerturbation) (μ ν : Fin 4) : 𝓢(Spacetime, ℝ) :=
  minkowskiSign ν • h.entry μ ν

lemma MetricPerturbation.trace_def (h : MetricPerturbation) :
    h.trace = ∑ μ : Fin 4, minkowskiSign μ • h.entry μ μ := by rfl

lemma MetricPerturbation.spatialTrace_def (h : MetricPerturbation) :
    h.spatialTrace = ∑ i : Fin 3, h.entry i.succ i.succ := by rfl

lemma MetricPerturbation.entryUp_def (h : MetricPerturbation) (μ ν : Fin 4) :
    h.entryUp μ ν = (minkowskiSign μ * minkowskiSign ν) • h.entry μ ν := by rfl

lemma MetricPerturbation.entryMixed_def (h : MetricPerturbation) (μ ν : Fin 4) :
    h.entryMixed μ ν = minkowskiSign ν • h.entry μ ν := by rfl

@[simp]
theorem MetricPerturbation.trace_add (h k : MetricPerturbation) :
    (h + k).trace = h.trace + k.trace := by
  simp [trace_def, smul_add, Finset.sum_add_distrib]

@[simp]
theorem MetricPerturbation.trace_smul (c : ℝ) (h : MetricPerturbation) :
    (c • h).trace = c • h.trace := by
  simp [trace_def, Finset.smul_sum, smul_comm c]

@[simp]
theorem MetricPerturbation.entryUp_add (h k : MetricPerturbation) (μ ν : Fin 4) :
    (h + k).entryUp μ ν = h.entryUp μ ν + k.entryUp μ ν := by
  simp [entryUp_def, smul_add]

@[simp]
theorem MetricPerturbation.entryUp_smul (c : ℝ) (h : MetricPerturbation) (μ ν : Fin 4) :
    (c • h).entryUp μ ν = c • h.entryUp μ ν := by
  rw [entryUp_def, smul_entry, smul_comm]; rfl

@[simp]
theorem MetricPerturbation.entryMixed_add (h k : MetricPerturbation) (μ ν : Fin 4) :
    (h + k).entryMixed μ ν = h.entryMixed μ ν + k.entryMixed μ ν := by
  simp [entryMixed_def, smul_add]

@[simp]
theorem MetricPerturbation.entryMixed_smul (c : ℝ) (h : MetricPerturbation) (μ ν : Fin 4) :
    (c • h).entryMixed μ ν = c • h.entryMixed μ ν := by
  rw [entryMixed_def, smul_entry, smul_comm]; rfl

theorem MetricPerturbation.trace_eq_neg_zero_add_spatialTrace (h : MetricPerturbation) :
    h.trace = -h.entry 0 0 + h.spatialTrace := by
  simp only [trace_def, spatialTrace_def, Fin.sum_univ_four, Fin.sum_univ_three,
    minkowskiSign_zero, minkowskiSign_one, minkowskiSign_two, minkowskiSign_three,
    neg_one_smul, one_smul]
  ext x
  simp only [add_apply, neg_apply]
  change -(h.entry 0 0 x) + h.entry 1 1 x + h.entry 2 2 x + h.entry 3 3 x =
    -(h.entry 0 0 x) + (h.entry 1 1 x + h.entry 2 2 x + h.entry 3 3 x)
  ring

private def projSp (μ : Fin 4) : Spacetime →L[ℝ] ℝ :=
  EuclideanSpace.proj μ

/-- Continuous perturbed spacetime bilinear form `g_{μν}(x) = η_{μν} + h_{μν}(x)` (`eq02`). -/
def perturbedBilin4CLM (h : MetricPerturbation) (x : Spacetime) :
    Spacetime →L[ℝ] Spacetime →L[ℝ] ℝ :=
  minkowskiBilin4CLM +
    ∑ μ : Fin 4, ∑ ν : Fin 4, h.entry μ ν x • ((projSp μ).smulRight (projSp ν))

/-- Algebraic perturbed spacetime bilinear form `g(x) = η + h(x)` (`eq02`). -/
def perturbedBilin4 (h : MetricPerturbation) (x : Spacetime) :
    LinearMap.BilinForm ℝ Spacetime :=
  (perturbedBilin4CLM h x).toBilinForm

lemma perturbedBilin4_def (h : MetricPerturbation) (x : Spacetime) :
    perturbedBilin4 h x = (perturbedBilin4CLM h x).toBilinForm := by rfl

@[simp]
theorem perturbedBilin4_apply (h : MetricPerturbation) (x u v : Spacetime) :
    perturbedBilin4 h x u v =
      minkowskiBilin4 u v + ∑ μ : Fin 4, ∑ ν : Fin 4, h.entry μ ν x * u μ * v ν := by
  simp only [perturbedBilin4_def, ContinuousLinearMap.toBilinForm_apply, perturbedBilin4CLM,
    add_apply, sum_apply, smul_apply, ContinuousLinearMap.smulRight_apply, smul_eq_mul,
    projSp, EuclideanSpace.proj, minkowskiBilin4_def, mul_assoc]
  rfl

theorem perturbedBilin4_basis (h : MetricPerturbation) (x : Spacetime) (μ ν : Fin 4) :
    perturbedBilin4 h x (spacetimeBasis μ) (spacetimeBasis ν) =
      minkowskiEta μ ν + h.entry μ ν x := by
  rw [perturbedBilin4_apply]
  have hm : minkowskiBilin4 (spacetimeBasis μ) (spacetimeBasis ν) = minkowskiEta μ ν := by
    rw [minkowskiBilin4_def, ContinuousLinearMap.toBilinForm_apply, minkowskiBilin4CLM_eq_sum]
    simp only [Fin.sum_univ_four, spacetimeBasis_apply, minkowskiEta_def]
    fin_cases μ <;> fin_cases ν <;> simp
  have hp : (∑ α : Fin 4, ∑ β : Fin 4,
      h.entry α β x * spacetimeBasis μ α * spacetimeBasis ν β) = h.entry μ ν x := by
    simp [spacetimeBasis_apply, Finset.sum_ite_eq', Finset.mem_univ]
  rw [hm, hp]

theorem perturbedBilin4_isSymm (h : MetricPerturbation) (x : Spacetime) :
    (perturbedBilin4 h x).IsSymm := by
  refine ⟨fun u v ↦ ?_⟩
  simp only [perturbedBilin4_apply, minkowskiBilin4_isSymm.eq u v]
  congr 1
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [h.symm μ ν]; ring

private def minkowskiFlip (u : Spacetime) : Spacetime :=
  WithLp.toLp 2 (fun μ : Fin 4 ↦ minkowskiSign μ * u μ)

private lemma minkowskiFlip_apply (u : Spacetime) (μ : Fin 4) :
    minkowskiFlip u μ = minkowskiSign μ * u μ := rfl

/-- If every row-sum `∑ ν |h_{μν}(x)| < 1`, then `g(x) = η + h(x)` (`eq02`) is nondegenerate. -/
theorem perturbedBilin4_nondegenerate_of_bound (h : MetricPerturbation) (x : Spacetime)
    (hbd : ∀ μ : Fin 4, (∑ ν : Fin 4, |h.entry μ ν x|) < 1) :
    (perturbedBilin4 h x).Nondegenerate := by
  have hsep : ∀ u : Spacetime, (∀ v, perturbedBilin4 h x u v = 0) → u = 0 := by
    intro u hu
    by_contra hu0
    have hex : ∃ μ : Fin 4, u μ ≠ 0 := by
      by_contra hnone
      push Not at hnone
      exact hu0 (by ext μ; exact hnone μ)
    have hnorm : 0 < ∑ μ : Fin 4, u μ ^ 2 := by
      refine Finset.sum_pos' (fun μ _ ↦ sq_nonneg _) ?_
      rcases hex with ⟨μ, hμ⟩
      exact ⟨μ, Finset.mem_univ μ, sq_pos_of_ne_zero hμ⟩
    let v := minkowskiFlip u
    have hv0 := hu v
    have hmink : minkowskiBilin4 u v = ∑ μ : Fin 4, u μ ^ 2 := by
      simp only [minkowskiBilin4_apply, Fin.sum_univ_four, v, minkowskiFlip_apply,
        minkowskiSign_zero, minkowskiSign_one, minkowskiSign_two, minkowskiSign_three]
      ring
    have hpert_le :
        |∑ μ : Fin 4, ∑ ν : Fin 4, h.entry μ ν x * u μ * v ν| ≤
          ∑ μ : Fin 4, (∑ ν : Fin 4, |h.entry μ ν x|) * u μ ^ 2 := by
      calc |∑ μ : Fin 4, ∑ ν : Fin 4, h.entry μ ν x * u μ * v ν|
          ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |h.entry μ ν x| * |u μ| * |v ν| := by
            refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun μ _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans ?_
            refine Finset.sum_le_sum fun ν _ ↦ ?_
            simp only [abs_mul, le_rfl]
        _ = ∑ μ : Fin 4, ∑ ν : Fin 4, |h.entry μ ν x| * (|u μ| * |u ν|) := by
            refine Finset.sum_congr rfl fun μ _ ↦ Finset.sum_congr rfl fun ν _ ↦ ?_
            have huv : |v ν| = |u ν| := by
              fin_cases ν <;> simp [v, minkowskiFlip_apply]
            rw [huv, mul_assoc]
        _ ≤ ∑ μ : Fin 4, ∑ ν : Fin 4, |h.entry μ ν x| * ((u μ ^ 2 + u ν ^ 2) / 2) := by
            refine Finset.sum_le_sum fun μ _ ↦ Finset.sum_le_sum fun ν _ ↦ ?_
            gcongr
            nlinarith [sq_nonneg (|u μ| - |u ν|), sq_abs (u μ), sq_abs (u ν)]
        _ = (∑ μ : Fin 4, (∑ ν : Fin 4, |h.entry μ ν x|) * u μ ^ 2) / 2 +
              (∑ ν : Fin 4, (∑ μ : Fin 4, |h.entry μ ν x|) * u ν ^ 2) / 2 := by
            have h1 : ∀ μ ν : Fin 4, |h.entry μ ν x| * ((u μ ^ 2 + u ν ^ 2) / 2) =
                (|h.entry μ ν x| * u μ ^ 2) / 2 + (|h.entry μ ν x| * u ν ^ 2) / 2 :=
              fun _ _ ↦ by ring
            simp_rw [h1, Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.sum_mul]
            congr 1; congr 1
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun ν _ ↦ by rw [Finset.sum_mul]
        _ = ∑ μ : Fin 4, (∑ ν : Fin 4, |h.entry μ ν x|) * u μ ^ 2 := by
            have hsym : (∑ ν : Fin 4, (∑ μ : Fin 4, |h.entry μ ν x|) * u ν ^ 2) =
                ∑ μ : Fin 4, (∑ ν : Fin 4, |h.entry μ ν x|) * u μ ^ 2 := by
              refine Finset.sum_congr rfl fun μ _ ↦ ?_
              congr 1
              refine Finset.sum_congr rfl fun ν _ ↦ by rw [h.symm ν μ]
            rw [hsym]; ring
    have hlt : ∑ μ : Fin 4, (∑ ν : Fin 4, |h.entry μ ν x|) * u μ ^ 2 <
        ∑ μ : Fin 4, u μ ^ 2 := by
      refine Finset.sum_lt_sum (fun μ _ ↦ ?_) ?_
      · exact mul_le_of_le_one_left (sq_nonneg _) (hbd μ).le
      · rcases hex with ⟨μ, hμ⟩
        exact ⟨μ, Finset.mem_univ μ, mul_lt_of_lt_one_left (sq_pos_of_ne_zero hμ) (hbd μ)⟩
    rw [perturbedBilin4_apply, hmink] at hv0
    have hneg : |∑ μ : Fin 4, ∑ ν : Fin 4, h.entry μ ν x * u μ * v ν| =
        ∑ μ : Fin 4, u μ ^ 2 := by
      have heq : ∑ μ : Fin 4, ∑ ν : Fin 4, h.entry μ ν x * u μ * v ν =
          -(∑ μ : Fin 4, u μ ^ 2) := by linarith
      rw [heq, abs_neg, abs_of_pos hnorm]
    linarith
  exact ⟨hsep, fun v hv ↦ hsep v fun u ↦ by rw [(perturbedBilin4_isSymm h x).eq]; exact hv u⟩

end

end Papers.arxiv_2302_07997

end
