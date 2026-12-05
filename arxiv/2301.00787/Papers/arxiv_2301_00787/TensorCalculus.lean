module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alberto Escalante, J. Aldair
   Pantoja-Gonzalez, "The Hamilton-Jacobi analysis for higher-order modified gravity",
   arXiv:2301.00787 (v1), https://arxiv.org/abs/2301.00787. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2301_00787/README.md.
-/

public import PaperLib.Analysis.PDE.Biharmonic
public import PaperLib.Geometry.PseudoRiemannian.MinkowskiSpace
public import PaperLib.Geometry.PseudoRiemannian.Soliton
public import Mathlib.Analysis.Distribution.SchwartzSpace.Basic
public import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.LinearAlgebra.CrossProduct

import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic

/-!
# Spacetime Tensor Calculus, Levi-Civita Contractions, and Schwartz Variational Operators

Foundational tensor, coordinate-derivative, Levi-Civita, and Schwartz-space integration-by-parts
machinery on 4D Minkowski spacetime `EuclideanSpace ℝ (Fin 4)` and 3D Cauchy slices
`EuclideanSpace ℝ (Fin 3)`, built directly on `TauCeti.Manifold.minkowskiBilin4`,
`PseudoEuclidean.minkowski13Sign`, `TauCeti.PDE.partialDeriv`, `InnerProductSpace.laplacian`,
`Mathlib.LinearAlgebra.CrossProduct`, and `SchwartzMap`.

## Main declarations

- `Space3`, `Spacetime4`, `etaSign`, `minkowskiBilin4_eq_sum`: canonical 3D/4D domains and
  Minkowski signature `(-, +, +, +)`.
- `eps3`, `sum_eps3_mul_eps3_trd`, `sum_eps3_mul_eps3_fst`, `eps04`: 3D Levi-Civita symbol via
  `CrossProduct` and exact `ε-δ` contraction identities.
- `d3`, `d4`, `box4`, `sd3`, `sd4`, `slap3`, `sbox4`: Schwartz-valued and pointwise coordinate
  derivatives, 3D Laplacian, and 4D d'Alembertian with exact integration-by-parts lemmas.
- `ricci3`, `ricciScalar3`, `trace_ricci3_eq_ricciScalar3`, `div_ricci3_eq_half_grad_ricciScalar3`:
  spatial linearized Ricci tensor, scalar curvature, and 3D contracted Bianchi identity.

## Source correspondence

- `arXiv:2301.00787v1`, Section II, eqs. (1)-(9): index conventions, Minkowski metric `η_{μν}`,
  3+1 split, Levi-Civita tensor `ε^{ijk} ≡ ε_0{}^{ijk}`, and spatial curvature quantities
  `R_{ij}{}^{ij}`, `R_{ij}`.

## Formalization Notes

None in this module (see `SourceErrata.lean` and `README.md#formalization-notes` for paper errata).
-/

public section

namespace Papers.arxiv_2301_00787

noncomputable section

open scoped BigOperators ContDiff Laplacian LineDeriv Matrix RealInnerProductSpace SchwartzMap

/-- Canonical 3D spatial Cauchy slice `ℝ³`. -/
abbrev Space3 : Type := EuclideanSpace ℝ (Fin 3)

/-- Canonical 4D Minkowski spacetime `ℝ⁴`. -/
abbrev Spacetime4 : Type := EuclideanSpace ℝ (Fin 4)

/-- Minkowski diagonal metric signature `(-1, 1, 1, 1)` from `PseudoEuclidean.minkowski13Sign`. -/
@[expose] def etaSign (μ : Fin 4) : ℝ := PseudoEuclidean.minkowski13Sign μ

theorem etaSign_def : etaSign = PseudoEuclidean.minkowski13Sign := rfl

@[simp] theorem etaSign_zero : etaSign 0 = -1 := by
  simp [etaSign, PseudoEuclidean.minkowski13Sign_zero]

@[simp] theorem etaSign_one : etaSign 1 = 1 := by
  simp [etaSign, PseudoEuclidean.minkowski13Sign_one]

@[simp] theorem etaSign_two : etaSign 2 = 1 := by
  simp [etaSign, PseudoEuclidean.minkowski13Sign_two]

@[simp] theorem etaSign_three : etaSign 3 = 1 := by
  simp [etaSign, PseudoEuclidean.minkowski13Sign_three]

@[simp] theorem etaSign_succ (i : Fin 3) : etaSign i.succ = 1 := by
  fin_cases i <;> simp

@[simp] theorem etaSign_mul_self (μ : Fin 4) : etaSign μ * etaSign μ = 1 := by
  fin_cases μ <;> simp

/-- `TauCeti.Manifold.minkowskiBilin4` agrees with the `etaSign`-weighted diagonal sum. -/
theorem minkowskiBilin4_eq_sum (u v : Spacetime4) :
    TauCeti.Manifold.minkowskiBilin4 u v = ∑ μ : Fin 4, etaSign μ * u μ * v μ := by
  rw [TauCeti.Manifold.minkowskiBilin4_apply, Fin.sum_univ_four]
  simp only [etaSign_zero, etaSign_one, etaSign_two, etaSign_three]
  ring

/-- Minkowski metric `η_{μν}` as a `4 × 4` real matrix. -/
@[expose] def etaMat : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal etaSign

@[simp] theorem etaMat_apply (μ ν : Fin 4) :
    etaMat μ ν = if μ = ν then etaSign μ else 0 := by
  simp [etaMat, Matrix.diagonal_apply]

/-- Trace of a `4 × 4` tensor with respect to `η^{μν}`: `T^μ{}_μ = ∑ μ, η^{μμ} T_{μμ}`. -/
@[expose] def trace4 (T : Matrix (Fin 4) (Fin 4) ℝ) : ℝ := ∑ μ : Fin 4, etaSign μ * T μ μ

theorem trace4_def (T : Matrix (Fin 4) (Fin 4) ℝ) :
    trace4 T = ∑ μ : Fin 4, etaSign μ * T μ μ := rfl

@[simp] theorem trace4_apply (T : Matrix (Fin 4) (Fin 4) ℝ) :
    trace4 T = -T 0 0 + T 1 1 + T 2 2 + T 3 3 := by
  rw [trace4_def, Fin.sum_univ_four]
  simp

/-- Minkowski index contraction of two `4 × 4` tensors: `A^{μν} B_{μν}`. -/
@[expose] def contract4 (A B : Matrix (Fin 4) (Fin 4) ℝ) : ℝ :=
  ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * A μ ν * B μ ν

theorem contract4_def (A B : Matrix (Fin 4) (Fin 4) ℝ) :
    contract4 A B = ∑ μ : Fin 4, ∑ ν : Fin 4, etaSign μ * etaSign ν * A μ ν * B μ ν := rfl

section LeviCivita

/-- Integer-valued 3D Levi-Civita symbol used for fast kernel-decidable tensor contractions. -/
private def eps3Z (i j k : Fin 3) : ℤ := (Pi.single i (1 : ℤ) ⨯₃ Pi.single j (1 : ℤ)) k

/-- Three-dimensional Levi-Civita symbol `ε_{ijk}` built from `Mathlib.LinearAlgebra.CrossProduct`.
Equals `+1` on even permutations of `(0, 1, 2)`, `-1` on odd permutations, and `0` otherwise. -/
@[expose] def eps3 (i j k : Fin 3) : ℝ := (Pi.single i (1 : ℝ) ⨯₃ Pi.single j (1 : ℝ)) k

theorem eps3_def (i j k : Fin 3) :
    eps3 i j k = (Pi.single i (1 : ℝ) ⨯₃ Pi.single j (1 : ℝ)) k := rfl

private theorem eps3_eq_intCast (i j k : Fin 3) : eps3 i j k = (eps3Z i j k : ℝ) := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3, eps3Z, crossProduct]

private theorem eps3Z_mul_eps3Z_eq_sum :
    ∀ i k l j a b : Fin 3,
      eps3Z i k l * eps3Z j a b =
        (if i = j then (1 : ℤ) else 0) *
          ((if k = a then 1 else 0) * (if l = b then 1 else 0) -
            (if k = b then 1 else 0) * (if l = a then 1 else 0)) -
        (if i = a then (1 : ℤ) else 0) *
          ((if k = j then 1 else 0) * (if l = b then 1 else 0) -
            (if k = b then 1 else 0) * (if l = j then 1 else 0)) +
        (if i = b then (1 : ℤ) else 0) *
          ((if k = j then 1 else 0) * (if l = a then 1 else 0) -
            (if k = a then 1 else 0) * (if l = j then 1 else 0)) := by
  decide

@[simp] theorem eps3_012 : eps3 0 1 2 = 1 := by simp [eps3, crossProduct]
@[simp] theorem eps3_120 : eps3 1 2 0 = 1 := by simp [eps3, crossProduct]
@[simp] theorem eps3_201 : eps3 2 0 1 = 1 := by simp [eps3, crossProduct]
@[simp] theorem eps3_102 : eps3 1 0 2 = -1 := by simp [eps3, crossProduct]
@[simp] theorem eps3_021 : eps3 0 2 1 = -1 := by simp [eps3, crossProduct]
@[simp] theorem eps3_210 : eps3 2 1 0 = -1 := by simp [eps3, crossProduct]

@[simp] theorem eps3_self_fst_snd (i k : Fin 3) : eps3 i i k = 0 := by
  fin_cases i <;> fin_cases k <;> simp [eps3, crossProduct]

@[simp] theorem eps3_self_fst_trd (i j : Fin 3) : eps3 i j i = 0 := by
  fin_cases i <;> fin_cases j <;> simp [eps3, crossProduct]

@[simp] theorem eps3_self_snd_trd (i j : Fin 3) : eps3 i j j = 0 := by
  fin_cases i <;> fin_cases j <;> simp [eps3, crossProduct]

theorem eps3_swap_fst_snd (i j k : Fin 3) : eps3 i j k = -eps3 j i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3, crossProduct]

theorem eps3_swap_snd_trd (i j k : Fin 3) : eps3 i j k = -eps3 i k j := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3, crossProduct]

theorem eps3_swap_fst_trd (i j k : Fin 3) : eps3 i j k = -eps3 k j i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3, crossProduct]

theorem eps3_cyclic (i j k : Fin 3) : eps3 i j k = eps3 j k i := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> simp [eps3, crossProduct]

/-- Standard `ε-δ` contraction on the third index:
`∑ k, ε_{ijk} ε_{abk} = δ_{ia} δ_{jb} - δ_{ib} δ_{ja}`. -/
theorem sum_eps3_mul_eps3_trd (i j a b : Fin 3) :
    ∑ k : Fin 3, eps3 i j k * eps3 a b k =
      (if i = a then (1 : ℝ) else 0) * (if j = b then 1 else 0) -
        (if i = b then 1 else 0) * (if j = a then 1 else 0) := by
  fin_cases i <;> fin_cases j <;> fin_cases a <;> fin_cases b <;>
    simp [Fin.sum_univ_three, eps3, crossProduct]

/-- Standard `ε-δ` contraction on the first index:
`∑ i, ε_{ikl} ε_{iab} = δ_{ka} δ_{lb} - δ_{kb} δ_{la}`. -/
theorem sum_eps3_mul_eps3_fst (k l a b : Fin 3) :
    ∑ i : Fin 3, eps3 i k l * eps3 i a b =
      (if k = a then (1 : ℝ) else 0) * (if l = b then 1 else 0) -
        (if k = b then 1 else 0) * (if l = a then 1 else 0) := by
  simp_rw [eps3_cyclic _ k l, eps3_cyclic _ a b]
  exact sum_eps3_mul_eps3_trd k l a b

/-- Standard `ε-δ` contraction on the middle index:
`∑ j, ε_{ijk} ε_{ajb} = δ_{ia} δ_{kb} - δ_{ib} δ_{ka}`. -/
theorem sum_eps3_mul_eps3_snd (i k a b : Fin 3) :
    ∑ j : Fin 3, eps3 i j k * eps3 a j b =
      (if i = a then (1 : ℝ) else 0) * (if k = b then 1 else 0) -
        (if i = b then 1 else 0) * (if k = a then 1 else 0) := by
  simp_rw [← eps3_cyclic k i _, ← eps3_cyclic b a _]
  rw [sum_eps3_mul_eps3_trd k i b a]
  simp only [eq_comm]; ring

/-- 3D determinant expansion of `ε_{ikl} ε_{jab}` into `3` Kronecker pairs. -/
theorem eps3_mul_eps3_eq_sum (i k l j a b : Fin 3) :
    eps3 i k l * eps3 j a b =
      (if i = j then (1 : ℝ) else 0) *
        ((if k = a then 1 else 0) * (if l = b then 1 else 0) -
          (if k = b then 1 else 0) * (if l = a then 1 else 0)) -
      (if i = a then (1 : ℝ) else 0) *
        ((if k = j then 1 else 0) * (if l = b then 1 else 0) -
          (if k = b then 1 else 0) * (if l = j then 1 else 0)) +
      (if i = b then (1 : ℝ) else 0) *
        ((if k = j then 1 else 0) * (if l = a then 1 else 0) -
          (if k = a then 1 else 0) * (if l = j then 1 else 0)) := by
  rw [eps3_eq_intCast, eps3_eq_intCast]
  have h := congrArg (Int.cast (R := ℝ)) (eps3Z_mul_eps3Z_eq_sum i k l j a b)
  push_cast at h
  simpa only [apply_ite (Int.cast (R := ℝ)), Int.cast_one, Int.cast_zero] using h

/-- Four-dimensional Levi-Civita symbol anchored at `0`, matching `ε^{ijk} ≡ ε_0{}^{ijk}`
and `ε^{0ijk}` in `arXiv:2301.00787v1` (zero whenever `0` fails to appear or indices repeat). -/
@[expose] def eps04 (μ ν ρ : Fin 4) : ℝ :=
  Fin.cases 0 (fun i ↦ Fin.cases 0 (fun j ↦ Fin.cases 0 (fun k ↦ eps3 i j k) ρ) ν) μ

@[simp] theorem eps04_zero_left (ν ρ : Fin 4) : eps04 0 ν ρ = 0 := rfl
@[simp] theorem eps04_zero_mid (μ ρ : Fin 4) : eps04 μ 0 ρ = 0 := by
  fin_cases μ <;> rfl
@[simp] theorem eps04_zero_right (μ ν : Fin 4) : eps04 μ ν 0 = 0 := by
  fin_cases μ <;> fin_cases ν <;> rfl
@[simp] theorem eps04_succ (i j k : Fin 3) : eps04 i.succ j.succ k.succ = eps3 i j k := rfl

end LeviCivita

section DerivativesAndSchwartz

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- Pointwise coordinate partial derivative `∂_i f` on `Space3`. -/
abbrev d3 (i : Fin 3) (f : Space3 → F) : Space3 → F := PaperLib.Analysis.PDE.partialDeriv i f

/-- Pointwise coordinate partial derivative `∂_μ f` on `Spacetime4`. -/
abbrev d4 (μ : Fin 4) (f : Spacetime4 → F) : Spacetime4 → F :=
  PaperLib.Analysis.PDE.partialDeriv μ f

/-- Spatial 3D Laplacian `∇² f = Δ f` on `Space3`. -/
abbrev lap3 (f : Space3 → F) : Space3 → F := Δ f

/-- 4D Minkowski d'Alembertian `□ f = η^{μν} ∂_μ ∂_ν f = -∂_0^2 f + ∑ i, ∂_i^2 f`. -/
@[expose] def box4 (f : Spacetime4 → F) (x : Spacetime4) : F :=
  -d4 0 (d4 0 f) x + ∑ i : Fin 3, d4 i.succ (d4 i.succ f) x

theorem box4_def (f : Spacetime4 → F) (x : Spacetime4) :
    box4 f x = -d4 0 (d4 0 f) x + ∑ i : Fin 3, d4 i.succ (d4 i.succ f) x := rfl

theorem box4_eq_sum (f : Spacetime4 → F) (x : Spacetime4) :
    box4 f x = ∑ μ : Fin 4, etaSign μ • d4 μ (d4 μ f) x := by
  rw [box4_def, Fin.sum_univ_four]
  simp only [etaSign_zero, neg_one_smul, etaSign_one, etaSign_two, etaSign_three, one_smul,
    Fin.sum_univ_three, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    show (Fin.succ 2 : Fin 4) = 3 from rfl]
  abel

/-- Continuous linear spatial derivative `∂_i` on Schwartz maps `𝓢(Space3, F)`. -/
def sd3 (i : Fin 3) : 𝓢(Space3, F) →L[ℝ] 𝓢(Space3, F) :=
  LineDeriv.lineDerivOpCLM ℝ 𝓢(Space3, F) (EuclideanSpace.single i (1 : ℝ))

@[simp] theorem coe_sd3_apply (i : Fin 3) (f : 𝓢(Space3, F)) (x : Space3) :
    (sd3 i f) x = d3 i (f : Space3 → F) x := by
  change (∂_{EuclideanSpace.single i (1 : ℝ)} f) x = PaperLib.Analysis.PDE.partialDeriv i f x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, PaperLib.Analysis.PDE.partialDeriv_apply]

/-- Continuous linear spacetime derivative `∂_μ` on Schwartz maps `𝓢(Spacetime4, F)`. -/
def sd4 (μ : Fin 4) : 𝓢(Spacetime4, F) →L[ℝ] 𝓢(Spacetime4, F) :=
  LineDeriv.lineDerivOpCLM ℝ 𝓢(Spacetime4, F) (EuclideanSpace.single μ (1 : ℝ))

@[simp] theorem coe_sd4_apply (μ : Fin 4) (f : 𝓢(Spacetime4, F)) (x : Spacetime4) :
    (sd4 μ f) x = d4 μ (f : Spacetime4 → F) x := by
  change (∂_{EuclideanSpace.single μ (1 : ℝ)} f) x = PaperLib.Analysis.PDE.partialDeriv μ f x
  rw [SchwartzMap.lineDerivOp_apply_eq_fderiv, PaperLib.Analysis.PDE.partialDeriv_apply]

/-- Continuous linear 3D Laplacian `Δ` on Schwartz maps `𝓢(Space3, F)`. -/
def slap3 : 𝓢(Space3, F) →L[ℝ] 𝓢(Space3, F) :=
  LineDeriv.laplacianCLM ℝ Space3 𝓢(Space3, F)

@[simp] theorem coe_slap3_apply (f : 𝓢(Space3, F)) (x : Space3) :
    (slap3 f) x = Δ (f : Space3 → F) x := by
  change (LineDeriv.laplacianCLM ℝ Space3 𝓢(Space3, F) f) x = Δ (f : Space3 → F) x
  rw [SchwartzMap.laplacianCLM_eq', SchwartzMap.laplacian_apply]

/-- Continuous linear 4D d'Alembertian `□` on Schwartz maps `𝓢(Spacetime4, F)`. -/
def sbox4 : 𝓢(Spacetime4, F) →L[ℝ] 𝓢(Spacetime4, F) :=
  -(sd4 0 ∘L sd4 0) + ∑ i : Fin 3, sd4 i.succ ∘L sd4 i.succ

@[simp] theorem coe_sbox4_apply (f : 𝓢(Spacetime4, F)) (x : Spacetime4) :
    (sbox4 f) x = box4 (f : Spacetime4 → F) x := by
  rw [sbox4]
  simp only [add_apply, neg_apply, ContinuousLinearMap.comp_apply, sum_apply, coe_sd4_apply,
    box4_def]
  have hfun : ∀ i : Fin 3, (fun y ↦ d4 i.succ (f : Spacetime4 → F) y) = ⇑(sd4 i.succ f) :=
    fun i ↦ funext fun y ↦ (coe_sd4_apply i.succ f y).symm
  have hfun0 : (fun y ↦ d4 0 (f : Spacetime4 → F) y) = ⇑(sd4 0 f) :=
    funext fun y ↦ (coe_sd4_apply 0 f y).symm
  simp only [hfun, hfun0]

/-- Schwartz map `f : 𝓢(Space3, F)` is smooth (`C^∞`). -/
theorem schwartz_contDiff3 (f : 𝓢(Space3, F)) {n : ℕ∞} : ContDiff ℝ n (f : Space3 → F) :=
  f.smooth n

/-- Schwartz map `f : 𝓢(Spacetime4, F)` is smooth (`C^∞`). -/
theorem schwartz_contDiff4 (f : 𝓢(Spacetime4, F)) {n : ℕ∞} :
    ContDiff ℝ n (f : Spacetime4 → F) := f.smooth n

theorem sd3_comm (i j : Fin 3) (f : 𝓢(Space3, F)) : sd3 i (sd3 j f) = sd3 j (sd3 i f) := by
  ext x; simp only [coe_sd3_apply]
  exact PaperLib.Analysis.PDE.partialDeriv_comm ((schwartz_contDiff3 f (n := 2)).contDiffAt) i j

theorem sd4_comm (μ ν : Fin 4) (f : 𝓢(Spacetime4, F)) :
    sd4 μ (sd4 ν f) = sd4 ν (sd4 μ f) := by
  ext x; simp only [coe_sd4_apply]
  exact PaperLib.Analysis.PDE.partialDeriv_comm ((schwartz_contDiff4 f (n := 2)).contDiffAt) μ ν

theorem slap3_eq_sum_sd3 (f : 𝓢(Space3, F)) :
    slap3 f = ∑ i : Fin 3, sd3 i (sd3 i f) := by
  ext x; simp only [coe_slap3_apply, sum_apply, coe_sd3_apply]
  exact PaperLib.Analysis.PDE.laplacian_eq_sum_partialDeriv_of_contDiffAt
    (schwartz_contDiff3 f (n := 2)).contDiffAt

theorem sd3_slap3 (i : Fin 3) (f : 𝓢(Space3, F)) : sd3 i (slap3 f) = slap3 (sd3 i f) := by
  ext x
  have h1 : ⇑(slap3 f) = Δ (f : Space3 → F) := funext fun y ↦ coe_slap3_apply f y
  have h2 : ⇑(sd3 i f) = d3 i (f : Space3 → F) := funext fun y ↦ coe_sd3_apply i f y
  rw [coe_sd3_apply, coe_slap3_apply, h1, h2]
  exact PaperLib.Analysis.PDE.partialDeriv_laplacian_eq_laplacian_partialDeriv
    (schwartz_contDiff3 f (n := 3)).contDiffAt i

theorem sd4_sbox4 (μ : Fin 4) (f : 𝓢(Spacetime4, F)) :
    sd4 μ (sbox4 f) = sbox4 (sd4 μ f) := by
  have hc0 : sd4 μ (sd4 0 (sd4 0 f)) = sd4 0 (sd4 0 (sd4 μ f)) := by
    rw [sd4_comm μ 0, ← sd4_comm 0 μ]
  have hci : ∀ i : Fin 3,
      sd4 μ (sd4 i.succ (sd4 i.succ f)) = sd4 i.succ (sd4 i.succ (sd4 μ f)) := fun i ↦ by
    rw [sd4_comm μ i.succ, ← sd4_comm i.succ μ]
  ext x
  simp only [sbox4, map_add, map_neg, map_sum, add_apply, neg_apply,
    ContinuousLinearMap.comp_apply, sum_apply, hc0, hci]

/-- Integration by parts for `sd3` on `Space3`. -/
theorem integral_mul_sd3_eq_neg (f g : 𝓢(Space3, ℝ)) (i : Fin 3) :
    ∫ x : Space3, f x * sd3 i g x = -∫ x : Space3, sd3 i f x * g x := by
  simpa [sd3] using
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g (EuclideanSpace.single i (1 : ℝ))

/-- Integration by parts for `sd4` on `Spacetime4`. -/
theorem integral_mul_sd4_eq_neg (f g : 𝓢(Spacetime4, ℝ)) (μ : Fin 4) :
    ∫ x : Spacetime4, f x * sd4 μ g x = -∫ x : Spacetime4, sd4 μ f x * g x := by
  simpa [sd4] using
    SchwartzMap.integral_mul_lineDerivOp_right_eq_neg_left f g (EuclideanSpace.single μ (1 : ℝ))

/-- Self-adjointness of `slap3` on `Space3`. -/
theorem integral_mul_slap3_eq_left (f g : 𝓢(Space3, ℝ)) :
    ∫ x : Space3, f x * slap3 g x = ∫ x : Space3, slap3 f x * g x := by
  simpa [slap3, coe_slap3_apply] using SchwartzMap.integral_mul_laplacian_right_eq_left f g

/-- Integrability of product of two real Schwartz maps on `Space3`. -/
theorem integrable_schwartz3_mul (f g : 𝓢(Space3, ℝ)) :
    MeasureTheory.Integrable (fun x : Space3 ↦ f x * g x) :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable

/-- Integrability of product of two real Schwartz maps on `Spacetime4`. -/
theorem integrable_schwartz4_mul (f g : 𝓢(Spacetime4, ℝ)) :
    MeasureTheory.Integrable (fun x : Spacetime4 ↦ f x * g x) :=
  (SchwartzMap.pairing (ContinuousLinearMap.mul ℝ ℝ) f g).integrable

/-- Self-adjointness of `sbox4` on `Spacetime4`. -/
theorem integral_mul_sbox4_eq_left (f g : 𝓢(Spacetime4, ℝ)) :
    ∫ x : Spacetime4, f x * sbox4 g x = ∫ x : Spacetime4, sbox4 f x * g x := by
  have hi0 : ∫ x : Spacetime4, f x * (sd4 0 (sd4 0 g)) x =
      ∫ x : Spacetime4, (sd4 0 (sd4 0 f)) x * g x := by
    rw [integral_mul_sd4_eq_neg f (sd4 0 g) 0, integral_mul_sd4_eq_neg (sd4 0 f) g 0, neg_neg]
  have hii : ∀ i : Fin 3, ∫ x : Spacetime4, f x * (sd4 i.succ (sd4 i.succ g)) x =
      ∫ x : Spacetime4, (sd4 i.succ (sd4 i.succ f)) x * g x := fun i ↦ by
    rw [integral_mul_sd4_eq_neg f (sd4 i.succ g) i.succ,
      integral_mul_sd4_eq_neg (sd4 i.succ f) g i.succ, neg_neg]
  have hlhs : (fun x : Spacetime4 ↦ f x * sbox4 g x) =
      fun x ↦ -(f x * sd4 0 (sd4 0 g) x) +
        ∑ i : Fin 3, f x * sd4 i.succ (sd4 i.succ g) x := by
    ext x
    simp only [sbox4, add_apply, neg_apply, ContinuousLinearMap.comp_apply, sum_apply]
    rw [mul_add, Finset.mul_sum]; ring
  have hrhs : (fun x : Spacetime4 ↦ sbox4 f x * g x) =
      fun x ↦ -(sd4 0 (sd4 0 f) x * g x) +
        ∑ i : Fin 3, sd4 i.succ (sd4 i.succ f) x * g x := by
    ext x
    simp only [sbox4, add_apply, neg_apply, ContinuousLinearMap.comp_apply, sum_apply]
    rw [add_mul, Finset.sum_mul]; ring
  have hint1 : MeasureTheory.Integrable (fun x : Spacetime4 ↦ -(f x * sd4 0 (sd4 0 g) x)) :=
    (integrable_schwartz4_mul f (sd4 0 (sd4 0 g))).neg
  have hint2 : MeasureTheory.Integrable
      (fun x : Spacetime4 ↦ ∑ i : Fin 3, f x * sd4 i.succ (sd4 i.succ g) x) :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦
      integrable_schwartz4_mul f (sd4 i.succ (sd4 i.succ g))
  have hint3 : MeasureTheory.Integrable (fun x : Spacetime4 ↦ -(sd4 0 (sd4 0 f) x * g x)) :=
    (integrable_schwartz4_mul (sd4 0 (sd4 0 f)) g).neg
  have hint4 : MeasureTheory.Integrable
      (fun x : Spacetime4 ↦ ∑ i : Fin 3, sd4 i.succ (sd4 i.succ f) x * g x) :=
    MeasureTheory.integrable_finsetSum _ fun i _ ↦
      integrable_schwartz4_mul (sd4 i.succ (sd4 i.succ f)) g
  rw [hlhs, hrhs, MeasureTheory.integral_add hint1 hint2, MeasureTheory.integral_add hint3 hint4,
    MeasureTheory.integral_neg, MeasureTheory.integral_neg, hi0,
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrable_schwartz4_mul f (sd4 i.succ (sd4 i.succ g)),
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrable_schwartz4_mul (sd4 i.succ (sd4 i.succ f)) g]
  simp_rw [hii]

/-- Spatial 3D Laplacian `∇² = ∑ i, ∂_{i+1}^2` acting on 4D Schwartz maps `𝓢(Spacetime4, F)`. -/
def slap4Spatial : 𝓢(Spacetime4, F) →L[ℝ] 𝓢(Spacetime4, F) :=
  ∑ i : Fin 3, sd4 i.succ ∘L sd4 i.succ

@[simp] theorem coe_slap4Spatial_apply (f : 𝓢(Spacetime4, F)) (x : Spacetime4) :
    (slap4Spatial f) x = ∑ i : Fin 3, sd4 i.succ (sd4 i.succ f) x := by
  rw [slap4Spatial]; simp

theorem sbox4_eq_neg_sd4_add_slap4Spatial (f : 𝓢(Spacetime4, F)) :
    sbox4 f = -(sd4 0 (sd4 0 f)) + slap4Spatial f := by
  rw [sbox4, slap4Spatial]; simp

theorem sd4_slap4Spatial (μ : Fin 4) (f : 𝓢(Spacetime4, F)) :
    sd4 μ (slap4Spatial f) = slap4Spatial (sd4 μ f) := by
  have hc : ∀ i : Fin 3,
      sd4 μ (sd4 i.succ (sd4 i.succ f)) = sd4 i.succ (sd4 i.succ (sd4 μ f)) := fun i ↦ by
    rw [sd4_comm μ i.succ, ← sd4_comm i.succ μ]
  ext x
  simp only [slap4Spatial, map_sum, ContinuousLinearMap.comp_apply, sum_apply, hc]

/-- Self-adjointness of `slap4Spatial` on `Spacetime4`. -/
theorem integral_mul_slap4Spatial_eq_left (f g : 𝓢(Spacetime4, ℝ)) :
    ∫ x : Spacetime4, f x * slap4Spatial g x = ∫ x : Spacetime4, slap4Spatial f x * g x := by
  have hii : ∀ i : Fin 3, ∫ x : Spacetime4, f x * (sd4 i.succ (sd4 i.succ g)) x =
      ∫ x : Spacetime4, (sd4 i.succ (sd4 i.succ f)) x * g x := fun i ↦ by
    rw [integral_mul_sd4_eq_neg f (sd4 i.succ g) i.succ,
      integral_mul_sd4_eq_neg (sd4 i.succ f) g i.succ, neg_neg]
  have hlhs : (fun x : Spacetime4 ↦ f x * slap4Spatial g x) =
      fun x ↦ ∑ i : Fin 3, f x * sd4 i.succ (sd4 i.succ g) x := by
    ext x; simp only [coe_slap4Spatial_apply, Finset.mul_sum]
  have hrhs : (fun x : Spacetime4 ↦ slap4Spatial f x * g x) =
      fun x ↦ ∑ i : Fin 3, sd4 i.succ (sd4 i.succ f) x * g x := by
    ext x; simp only [coe_slap4Spatial_apply, Finset.sum_mul]
  rw [hlhs, hrhs,
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrable_schwartz4_mul f (sd4 i.succ (sd4 i.succ g)),
    MeasureTheory.integral_finsetSum _ fun i _ ↦
      integrable_schwartz4_mul (sd4 i.succ (sd4 i.succ f)) g]
  simp_rw [hii]

end DerivativesAndSchwartz

section LinearizedRicci3

/-- Pointwise 3D linearized Ricci scalar `R_{ij}{}^{ij} = ∂^i ∂^j h_{ij} - ∇² h^i{}_i`
(`arXiv:2301.00787v1`, eq. (8)). -/
def ricciScalar3 (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) : 𝓢(Space3, ℝ) :=
  (∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (h i j))) - ∑ i : Fin 3, slap3 (h i i)

theorem ricciScalar3_def (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    ricciScalar3 h =
      (∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (h i j))) - ∑ i : Fin 3, slap3 (h i i) := by
  rw [ricciScalar3]

@[simp] theorem ricciScalar3_apply (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (x : Space3) :
    ricciScalar3 h x =
      (∑ i : Fin 3, ∑ j : Fin 3, sd3 i (sd3 j (h i j)) x) - ∑ i : Fin 3, slap3 (h i i) x := by
  rw [ricciScalar3_def]; simp

/-- Pointwise 3D linearized Ricci tensor
`R_{ij} = (1/2)(∂_i ∂^k h_{jk} + ∂_j ∂^k h_{ik} - ∂_i ∂_j h^k{}_k - ∇² h_{ij})`
(`arXiv:2301.00787v1`, eq. (9)). -/
def ricci3 (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) : 𝓢(Space3, ℝ) :=
  (1 / 2 : ℝ) •
    ((∑ k : Fin 3, sd3 i (sd3 k (h j k))) + (∑ k : Fin 3, sd3 j (sd3 k (h i k))) -
      (∑ k : Fin 3, sd3 i (sd3 j (h k k))) - slap3 (h i j))

theorem ricci3_def (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) :
    ricci3 h i j = (1 / 2 : ℝ) •
      ((∑ k : Fin 3, sd3 i (sd3 k (h j k))) + (∑ k : Fin 3, sd3 j (sd3 k (h i k))) -
        (∑ k : Fin 3, sd3 i (sd3 j (h k k))) - slap3 (h i j)) := by
  rw [ricci3]

@[simp] theorem ricci3_apply (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i j : Fin 3) (x : Space3) :
    ricci3 h i j x = (1 / 2 : ℝ) *
      ((∑ k : Fin 3, sd3 i (sd3 k (h j k)) x) + (∑ k : Fin 3, sd3 j (sd3 k (h i k)) x) -
        (∑ k : Fin 3, sd3 i (sd3 j (h k k)) x) - slap3 (h i j) x) := by
  rw [ricci3_def]; simp

theorem ricci3_symm {h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)} (hsymm : ∀ i j, h i j = h j i)
    (i j : Fin 3) : ricci3 h i j = ricci3 h j i := by
  simp only [ricci3_def]
  congr 1
  rw [hsymm i j]
  have htr : ∑ k : Fin 3, sd3 i (sd3 j (h k k)) = ∑ k : Fin 3, sd3 j (sd3 i (h k k)) :=
    Finset.sum_congr rfl fun k _ ↦ sd3_comm i j (h k k)
  rw [htr]
  abel

/-- The trace of the 3D linearized Ricci tensor equals `ricciScalar3`. -/
theorem trace_ricci3_eq_ricciScalar3 (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) :
    ∑ i : Fin 3, ricci3 h i i = ricciScalar3 h := by
  simp only [ricci3_def, ricciScalar3_def, ← Finset.smul_sum, Finset.sum_sub_distrib,
    Finset.sum_add_distrib]
  have h2 : ∑ i : Fin 3, ∑ k : Fin 3, sd3 i (sd3 i (h k k)) =
      ∑ k : Fin 3, slap3 (h k k) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [slap3_eq_sum_sd3]
  rw [h2]
  ext x
  simp only [smul_apply, smul_eq_mul, sub_apply, add_apply]
  ring

/-- Contracted 3D linearized Bianchi identity: `∑ j, ∂_j (2 R_{ij} - δ_{ij} R_{kl}{}^{kl}) = 0`. -/
theorem div_ricci3_eq_half_grad_ricciScalar3 (h : Fin 3 → Fin 3 → 𝓢(Space3, ℝ)) (i : Fin 3) :
    ∑ j : Fin 3, sd3 j ((2 : ℝ) • ricci3 h i j) - sd3 i (ricciScalar3 h) = 0 := by
  have h2R : ∀ j, (2 : ℝ) • ricci3 h i j =
      (∑ k : Fin 3, sd3 i (sd3 k (h j k))) + (∑ k : Fin 3, sd3 j (sd3 k (h i k))) -
        (∑ k : Fin 3, sd3 i (sd3 j (h k k))) - slap3 (h i j) := fun j ↦ by
    rw [ricci3_def, smul_smul]; norm_num
  simp_rw [h2R, map_sub, map_add, map_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hA : ∑ j : Fin 3, ∑ k : Fin 3, sd3 j (sd3 i (sd3 k (h j k))) =
      sd3 i (∑ j : Fin 3, ∑ k : Fin 3, sd3 j (sd3 k (h j k))) := by
    simp only [map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ sd3_comm j i _
  have hB : ∑ j : Fin 3, ∑ k : Fin 3, sd3 j (sd3 j (sd3 k (h i k))) =
      ∑ k : Fin 3, sd3 k (slap3 (h i k)) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep : ∀ j, sd3 j (sd3 j (sd3 k (h i k))) = sd3 k (sd3 j (sd3 j (h i k))) := by
      intro j; rw [sd3_comm j k (h i k), sd3_comm j k _]
    simp_rw [hstep]
    rw [← map_sum, ← slap3_eq_sum_sd3]
  have hC : ∑ j : Fin 3, ∑ k : Fin 3, sd3 j (sd3 i (sd3 j (h k k))) =
      sd3 i (∑ k : Fin 3, slap3 (h k k)) := by
    rw [Finset.sum_comm, map_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hstep : ∀ j, sd3 j (sd3 i (sd3 j (h k k))) = sd3 i (sd3 j (sd3 j (h k k))) := by
      intro j; rw [sd3_comm j i _]
    simp_rw [hstep, ← map_sum, ← slap3_eq_sum_sd3]
  have hD : ∑ j : Fin 3, sd3 j (slap3 (h i j)) = ∑ k : Fin 3, sd3 k (slap3 (h i k)) := rfl
  have hR : sd3 i (ricciScalar3 h) =
      sd3 i (∑ j : Fin 3, ∑ k : Fin 3, sd3 j (sd3 k (h j k))) -
        sd3 i (∑ k : Fin 3, slap3 (h k k)) := by
    rw [ricciScalar3_def, map_sub]
  rw [hA, hB, hC, hD, hR]
  abel

end LinearizedRicci3

end

end Papers.arxiv_2301_00787

end
