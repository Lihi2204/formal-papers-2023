module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nemanja Kosovalic, Brian Pigott, "Hopf-Like
   Bifurcation in a Wave Equation at a Removable Singularity", arXiv:2302.12092,
   https://arxiv.org/abs/2302.12092v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Sobolev.PeriodicBox.Regularity

/-!
# Function Spaces, Canonical Modes, and Projections for Damped Wave Bifurcation

This module constructs the periodic Sobolev spaces `WaveX s` ($X^s$) and `WaveV s` ($V^s$),
canonical Fourier-trigonometric basis modes, and Lyapunov--Schmidt and spatial cutoff projections
on $(0, 2\pi)^2$ for Kosovali\'c--Pigott, *Hopf-like bifurcation in a wave equation at a removable
singularity* (`revision_2023.tex`).

## Main declarations

* **Box parameters on `(0, 2π)^2`**: `Papers.arxiv_2302_12092.box2PiZero`,
  `Papers.arxiv_2302_12092.box2PiLen`, `Papers.arxiv_2302_12092.toSubBox`,
  `Papers.arxiv_2302_12092.freq_box2PiLen`, `Papers.arxiv_2302_12092.freqSq_box2PiLen`,
  `Papers.arxiv_2302_12092.boxVol_box2PiLen`, `Papers.arxiv_2302_12092.boxChar_box2Pi`,
  `Papers.arxiv_2302_12092.boxDomain_box2Pi`.
* **Subspaces `WaveX s` and `WaveV s`**: `Papers.arxiv_2302_12092.isOddInX`,
  `Papers.arxiv_2302_12092.isEvenInX`, `Papers.arxiv_2302_12092.isOddInX_coeff_zero`,
  `Papers.arxiv_2302_12092.waveXSubmodule`, `Papers.arxiv_2302_12092.isClosed_waveXSubmodule`,
  `Papers.arxiv_2302_12092.WaveX`, `Papers.arxiv_2302_12092.waveX_ext`,
  `Papers.arxiv_2302_12092.waveXInclusion`, `Papers.arxiv_2302_12092.conj_inclusion`,
  `Papers.arxiv_2302_12092.isKernelMode`, `Papers.arxiv_2302_12092.waveVSubmodule`,
  `Papers.arxiv_2302_12092.waveVSubmodule_le_waveXSubmodule`,
  `Papers.arxiv_2302_12092.isClosed_waveVSubmodule`, `Papers.arxiv_2302_12092.WaveV`,
  `Papers.arxiv_2302_12092.waveV_ext`, `Papers.arxiv_2302_12092.waveVToX`,
  `Papers.arxiv_2302_12092.norm_waveVToX`, `Papers.arxiv_2302_12092.waveVInclusion`.
* **Canonical modes & projections**: `Papers.arxiv_2302_12092.cosSinMode`,
  `Papers.arxiv_2302_12092.sinSinMode`, `Papers.arxiv_2302_12092.projV`,
  `Papers.arxiv_2302_12092.norm_projV_le`, `Papers.arxiv_2302_12092.projV_apply_coeff`,
  `Papers.arxiv_2302_12092.projV_waveVToX`,
  `Papers.arxiv_2302_12092.projV_cosSinMode_one_one`,
  `Papers.arxiv_2302_12092.projV_sinSinMode_one_one`,
  `Papers.arxiv_2302_12092.projV_comm_inclusion`, `Papers.arxiv_2302_12092.waveX_decomp`,
  `Papers.arxiv_2302_12092.waveX_decomp_unique`, `Papers.arxiv_2302_12092.projSpatial`,
  `Papers.arxiv_2302_12092.projSpatialLe`, `Papers.arxiv_2302_12092.projSpatialGt`,
  `Papers.arxiv_2302_12092.projSpatialLe_add_projSpatialGt`,
  `Papers.arxiv_2302_12092.projSpatialGt_comm_inclusion`.
* **Nontriviality witnesses**: `Papers.arxiv_2302_12092.isKernelMode_one_one`,
  `Papers.arxiv_2302_12092.not_isKernelMode_two_one`,
  `Papers.arxiv_2302_12092.cosSinMode_one_one_ne_zero`,
  `Papers.arxiv_2302_12092.sinSinMode_two_one_mem_waveVSubmodule`,
  `Papers.arxiv_2302_12092.cosSinMode_one_one_not_mem_waveVSubmodule`,
  `Papers.arxiv_2302_12092.sinSinMode_one_one_not_mem_waveVSubmodule`.

## Source correspondence

* Section 2.1: `Papers.arxiv_2302_12092.WaveX`,
  `Papers.arxiv_2302_12092.isOddInX`, `Papers.arxiv_2302_12092.isOddInX_coeff_zero`,
  `Papers.arxiv_2302_12092.one_add_sq_le_sq_add_two_mul_sq`.
* Section 3: `Papers.arxiv_2302_12092.isKernelMode`,
  `Papers.arxiv_2302_12092.WaveV`, `Papers.arxiv_2302_12092.projSpatialLe`,
  `Papers.arxiv_2302_12092.projSpatialGt`.
* Section 4: `Papers.arxiv_2302_12092.projV`,
  `Papers.arxiv_2302_12092.cosSinMode`, `Papers.arxiv_2302_12092.sinSinMode`,
  `Papers.arxiv_2302_12092.waveX_decomp`, `Papers.arxiv_2302_12092.waveX_decomp_unique`.

## Formalization notes

None in the subspace definitions or projections; see `Papers/arxiv_2302_12092/README.md`
(`## Formalization Notes`) for algebraic and normalization repairs in downstream equations.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Topology
open scoped InnerProductSpace

namespace Papers.arxiv_2302_12092

/-! ### 1. Two-Dimensional `(0, 2π)^2` Periodic Box Parameters -/

section BoxParameters

/-- Left endpoint vector `(0, 0)` of the periodic torus box `(0, 2π)^2`. -/
def box2PiZero : Fin 2 → ℝ := fun _ ↦ 0

theorem box2PiZero_def : box2PiZero = fun _ : Fin 2 ↦ (0 : ℝ) := rfl

@[simp] theorem box2PiZero_apply (j : Fin 2) : box2PiZero j = 0 := rfl

/-- Side length vector `(2π, 2π)` of the periodic torus box `(0, 2π)^2`. -/
def box2PiLen : Fin 2 → ℝ := fun _ ↦ 2 * Real.pi

theorem box2PiLen_def : box2PiLen = fun _ : Fin 2 ↦ 2 * Real.pi := rfl

@[simp] theorem box2PiLen_apply (j : Fin 2) : box2PiLen j = 2 * Real.pi := rfl

/-- Strict positivity of the side lengths on `(0, 2π)^2`. -/
theorem box2PiZero_lt_box2PiLen (j : Fin 2) : box2PiZero j < box2PiLen j := by
  simp [Real.pi_pos]

/-- Equality between `(fun j ↦ box2PiLen j - box2PiZero j)` and `box2PiLen`. -/
theorem box2PiLen_sub_box2PiZero : (fun j ↦ box2PiLen j - box2PiZero j) = box2PiLen := by
  ext j; simp

/-- Cast from `PeriodicBoxSobolev box2PiLen s` to `PeriodicBoxSobolev (box2PiLen - box2PiZero) s`
preserving Fourier coefficients definitionally. -/
def toSubBox {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    PeriodicBox.PeriodicBoxSobolev (fun j ↦ box2PiLen j - box2PiZero j) s where
  coeff := u.coeff
  memℓp := by
    convert u.memℓp using 1
    rw [box2PiLen_sub_box2PiZero]

theorem toSubBox_def {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    (toSubBox u).coeff = u.coeff := rfl

@[simp] theorem toSubBox_coeff {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s)
    (k : Fin 2 → ℤ) : (toSubBox u).coeff k = u.coeff k := rfl

@[simp] theorem toSubBox_zero (s : ℝ) :
    toSubBox (0 : PeriodicBox.PeriodicBoxSobolev box2PiLen s) = 0 := by
  ext k; rw [toSubBox_coeff, PeriodicBox.zero_coeff, PeriodicBox.zero_coeff]

@[simp] theorem toSubBox_add {s : ℝ} (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    toSubBox (u + v) = toSubBox u + toSubBox v := by
  ext k
  rw [toSubBox_coeff, PeriodicBox.add_coeff, PeriodicBox.add_coeff, toSubBox_coeff, toSubBox_coeff]

@[simp] theorem toSubBox_sub {s : ℝ} (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    toSubBox (u - v) = toSubBox u - toSubBox v := by
  ext k
  rw [toSubBox_coeff, PeriodicBox.sub_coeff, PeriodicBox.sub_coeff, toSubBox_coeff, toSubBox_coeff]

@[simp] theorem toSubBox_neg {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    toSubBox (-u) = -toSubBox u := by
  ext k; rw [toSubBox_coeff, PeriodicBox.neg_coeff, PeriodicBox.neg_coeff, toSubBox_coeff]

@[simp] theorem toSubBox_real_smul {s : ℝ} (c : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    toSubBox (c • u) = c • toSubBox u := by
  ext k; rw [toSubBox_coeff, PeriodicBox.real_smul_coeff, PeriodicBox.real_smul_coeff,
    toSubBox_coeff]

@[simp] theorem toSubBox_smul {s : ℝ} (c : ℂ) (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    toSubBox (c • u) = c • toSubBox u := by
  ext k; rw [toSubBox_coeff, PeriodicBox.smul_coeff, PeriodicBox.smul_coeff, toSubBox_coeff]

@[simp] theorem norm_toSubBox {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    ‖toSubBox u‖ = ‖u‖ := by
  rw [← PeriodicBox.norm_toℓ2, ← PeriodicBox.norm_toℓ2]
  congr 1
  ext k
  rw [PeriodicBox.toℓ2_apply, PeriodicBox.toℓ2_apply, toSubBox_coeff, box2PiLen_sub_box2PiZero]

/-- Angular frequency on `(0, 2π)^2` equals the integer wavenumber `(m j : ℝ)`. -/
@[simp] theorem freq_box2PiLen (m : Fin 2 → ℤ) (j : Fin 2) :
    PeriodicBox.freq box2PiLen m j = (m j : ℝ) := by
  rw [PeriodicBox.freq_of_pos (by simp [Real.pi_pos]), box2PiLen_apply]
  field_simp [Real.pi_pos.ne']

/-- Squared angular frequency on `(0, 2π)^2` equals `(m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2`. -/
@[simp] theorem freqSq_box2PiLen (m : Fin 2 → ℤ) :
    PeriodicBox.freqSq box2PiLen m = (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2 := by
  rw [PeriodicBox.freqSq_def, Fin.sum_univ_two]
  simp

/-- Volume of `(0, 2π)^2` equals `(2 * Real.pi) ^ 2`. -/
@[simp] theorem boxVol_box2PiLen : PeriodicBox.boxVol box2PiLen = (2 * Real.pi) ^ 2 := by
  rw [PeriodicBox.boxVol_eq_prod fun _ ↦ by simp [Real.pi_pos], Fin.prod_univ_two]
  simp [sq]

/-- Sobolev Fourier weight on `(0, 2π)^2`. -/
@[simp] theorem sobolevWeight_box2PiLen (s : ℝ) (m : Fin 2 → ℤ) :
    PeriodicBox.sobolevWeight box2PiLen s m =
      (1 + (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) ^ (s / 2) := by
  rw [PeriodicBox.sobolevWeight_def, freqSq_box2PiLen, add_assoc]

/-- Norm weight on `(0, 2π)^2`. -/
@[simp] theorem normWeight_box2PiLen (s : ℝ) (m : Fin 2 → ℤ) :
    PeriodicBox.normWeight box2PiLen s m =
      2 * Real.pi * (1 + (m 0 : ℝ) ^ 2 + (m 1 : ℝ) ^ 2) ^ (s / 2) := by
  rw [PeriodicBox.normWeight_def, boxVol_box2PiLen, sobolevWeight_box2PiLen,
    Real.sqrt_sq (by positivity)]

/-- Evaluation of the box Fourier character on `(0, 2π)^2` at `p : Fin 2 → ℝ`. -/
theorem boxChar_box2Pi_apply (m : Fin 2 → ℤ) (p : Fin 2 → ℝ) :
    PeriodicBox.boxChar box2PiZero box2PiLen m p =
      Complex.exp (Complex.I * (((m 0 : ℝ) * p 0 + (m 1 : ℝ) * p 1 : ℝ) : ℂ)) := by
  rw [PeriodicBox.boxChar_def, Fin.sum_univ_two, box2PiLen_sub_box2PiZero]
  simp

/-- Evaluation of the box Fourier character on `(0, 2π)^2` at `![t, x]`. -/
theorem boxChar_box2Pi (m : Fin 2 → ℤ) (t x : ℝ) :
    PeriodicBox.boxChar box2PiZero box2PiLen m ![t, x] =
      Complex.exp (Complex.I * (((m 0 : ℝ) * t + (m 1 : ℝ) * x : ℝ) : ℂ)) := by
  simpa using boxChar_box2Pi_apply m ![t, x]

/-- Open box domain `(0, 2π)^2` in `Fin 2 → ℝ`. -/
theorem boxDomain_box2Pi :
    PeriodicBox.boxDomain box2PiZero box2PiLen =
      Set.univ.pi fun _ : Fin 2 ↦ Set.Ioo (0 : ℝ) (2 * Real.pi) := by
  rw [PeriodicBox.boxDomain_def]
  rfl

end BoxParameters

/-! ### 2. The Real Odd-in-`x` Subspace `WaveX s` and Range Subspace `WaveV s` -/

section Subspaces

/-- Fourier oddness in the spatial coordinate `x`: `c_{n, -k} = -c_{n, k}` for all `n, k : ℤ`. -/
def isOddInX {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) : Prop :=
  ∀ n k : ℤ, u.coeff ![n, -k] = -u.coeff ![n, k]

theorem isOddInX_def {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    isOddInX u ↔ ∀ n k : ℤ, u.coeff ![n, -k] = -u.coeff ![n, k] := Iff.rfl

/-- Fourier evenness in the spatial coordinate `x`: `c_{n, -k} = c_{n, k}` for all `n, k : ℤ`. -/
def isEvenInX {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) : Prop :=
  ∀ n k : ℤ, u.coeff ![n, -k] = u.coeff ![n, k]

theorem isEvenInX_def {s : ℝ} (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    isEvenInX u ↔ ∀ n k : ℤ, u.coeff ![n, -k] = u.coeff ![n, k] := Iff.rfl

/-- An odd-in-`x` Fourier series has vanishing zero spatial mode: `c_{n, 0} = 0`. -/
theorem isOddInX_coeff_zero {s : ℝ} {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isOddInX u) (n : ℤ) : u.coeff ![n, 0] = 0 := by
  have h := hu n 0; simp only [neg_zero] at h
  exact (mul_eq_zero.1 (by linear_combination h : (2 : ℂ) * u.coeff ![n, 0] = 0)).resolve_left
    two_ne_zero

/-- Weight equivalence inequality on active odd-in-`x` modes `|k| ≥ 1`:
`1 + n^2 + k^2 ≤ n^2 + 2 k^2`. -/
theorem one_add_sq_le_sq_add_two_mul_sq (n : ℤ) {k : ℤ} (hk : 1 ≤ |k|) :
    1 + (n : ℝ) ^ 2 + (k : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 + 2 * (k : ℝ) ^ 2 := by
  have hk1 : (1 : ℝ) ≤ |(k : ℝ)| := by exact_mod_cast hk
  nlinarith [sq_abs (k : ℝ)]

@[simp] theorem isOddInX_zero (s : ℝ) :
    isOddInX (0 : PeriodicBox.PeriodicBoxSobolev box2PiLen s) := fun _ _ ↦ by simp

/-- Closure of spatial oddness `isOddInX` under addition. -/
theorem isOddInX_add {s : ℝ} {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isOddInX u) (hv : isOddInX v) : isOddInX (u + v) := fun n k ↦ by
  simp only [PeriodicBox.add_coeff, hu n k, hv n k]; ring

/-- Closure of spatial oddness `isOddInX` under subtraction. -/
theorem isOddInX_sub {s : ℝ} {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isOddInX u) (hv : isOddInX v) : isOddInX (u - v) := fun n k ↦ by
  simp only [PeriodicBox.sub_coeff, hu n k, hv n k]; ring

/-- Closure of spatial oddness `isOddInX` under negation. -/
theorem isOddInX_neg {s : ℝ} {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isOddInX u) : isOddInX (-u) := fun n k ↦ by simp only [PeriodicBox.neg_coeff, hu n k]

/-- Closure of spatial oddness `isOddInX` under real scalar multiplication. -/
theorem isOddInX_real_smul {s : ℝ} (c : ℝ) {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isOddInX u) : isOddInX (c • u) := fun n k ↦ by
  simp only [PeriodicBox.real_smul_coeff, hu n k]; ring

@[simp] theorem isEvenInX_zero (s : ℝ) :
    isEvenInX (0 : PeriodicBox.PeriodicBoxSobolev box2PiLen s) := fun _ _ ↦ by simp

/-- Closure of spatial evenness `isEvenInX` under addition. -/
theorem isEvenInX_add {s : ℝ} {u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s}
    (hu : isEvenInX u) (hv : isEvenInX v) : isEvenInX (u + v) := fun n k ↦ by
  simp only [PeriodicBox.add_coeff, hu n k, hv n k]

private theorem conj_real_smul {s : ℝ} (c : ℝ)
    (u : PeriodicBox.PeriodicBoxSobolev box2PiLen s) :
    PeriodicBox.conj (c • u) = c • PeriodicBox.conj u := by ext m; simp

private theorem conj_single {s : ℝ} (k : Fin 2 → ℤ) (c : ℂ) :
    PeriodicBox.conj (PeriodicBox.single box2PiLen s k c) =
      PeriodicBox.single box2PiLen s (-k) (starRingEnd ℂ c) := by
  ext m; simp only [PeriodicBox.conj_coeff, PeriodicBox.single_coeff, neg_eq_iff_eq_neg]
  split_ifs <;> simp

/-- Preservation of Fourier reality `PeriodicBox.conj u = u` under Sobolev inclusions. -/
theorem conj_inclusion {r s : ℝ} (h : r ≤ s)
    {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s} (hc : PeriodicBox.conj u = u) :
    PeriodicBox.conj (PeriodicBox.inclusion h u) = PeriodicBox.inclusion h u := by
  ext m
  have hcm := congrArg (fun w : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ w.coeff m) hc
  rw [PeriodicBox.conj_coeff] at hcm; simpa [PeriodicBox.conj_coeff] using hcm

/-- The closed real subspace `X^s` (`waveXSubmodule s`) of real-valued, `x`-odd functions in
`PeriodicBoxSobolev box2PiLen s`. -/
def waveXSubmodule (s : ℝ) : Submodule ℝ (PeriodicBox.PeriodicBoxSobolev box2PiLen s) where
  carrier := { u | PeriodicBox.conj u = u ∧ isOddInX u }
  zero_mem' := ⟨by ext m; simp, isOddInX_zero s⟩
  add_mem' := fun {u v} hu hv ↦ ⟨by rw [PeriodicBox.conj_add, hu.1, hv.1], isOddInX_add hu.2 hv.2⟩
  smul_mem' := fun c {u} hu ↦ ⟨by rw [conj_real_smul, hu.1], isOddInX_real_smul c hu.2⟩

@[simp] theorem mem_waveXSubmodule_iff {s : ℝ}
    {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s} :
    u ∈ waveXSubmodule s ↔ PeriodicBox.conj u = u ∧ isOddInX u := Iff.rfl

/-- `waveXSubmodule s` is a closed subspace of `PeriodicBoxSobolev box2PiLen s`. -/
theorem isClosed_waveXSubmodule (s : ℝ) :
    IsClosed (waveXSubmodule s : Set (PeriodicBox.PeriodicBoxSobolev box2PiLen s)) := by
  have hset : (waveXSubmodule s : Set (PeriodicBox.PeriodicBoxSobolev box2PiLen s)) =
      (⋂ m : Fin 2 → ℤ, { u | starRingEnd ℂ (PeriodicBox.coeffCLM box2PiLen s (-m) u) =
        PeriodicBox.coeffCLM box2PiLen s m u }) ∩
      (⋂ n : ℤ, ⋂ k : ℤ, { u | PeriodicBox.coeffCLM box2PiLen s ![n, -k] u =
        -PeriodicBox.coeffCLM box2PiLen s ![n, k] u }) := by
    ext u
    simp only [SetLike.mem_coe, mem_waveXSubmodule_iff, Set.mem_inter_iff, Set.mem_iInter,
      Set.mem_ofPred_eq, PeriodicBox.coeffCLM_apply]
    refine ⟨fun ⟨h1, h2⟩ ↦ ⟨fun m ↦ by
      simpa [PeriodicBox.conj_coeff] using
        congrArg (fun w : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ w.coeff m) h1, h2⟩,
      fun ⟨h1, h2⟩ ↦ ⟨PeriodicBox.PeriodicBoxSobolev.ext (funext fun m ↦ by
        simpa [PeriodicBox.conj_coeff] using h1 m), h2⟩⟩
  rw [hset]
  exact (isClosed_iInter fun m ↦ isClosed_eq
      (Complex.continuous_conj.comp (PeriodicBox.coeffCLM box2PiLen s (-m)).continuous)
      (PeriodicBox.coeffCLM box2PiLen s m).continuous).inter
    (isClosed_iInter fun n ↦ isClosed_iInter fun k ↦ isClosed_eq
      (PeriodicBox.coeffCLM box2PiLen s ![n, -k]).continuous
      (PeriodicBox.coeffCLM box2PiLen s ![n, k]).continuous.neg)

/-- The real Hilbert space `X^s` of `2π`-periodic functions odd in `x`. -/
abbrev WaveX (s : ℝ) := ↥(waveXSubmodule s)

/-- Completeness of `WaveX s`, inherited from the closed subspace `waveXSubmodule s`. -/
instance (s : ℝ) : CompleteSpace (WaveX s) := (isClosed_waveXSubmodule s).completeSpace_coe

@[ext] theorem waveX_ext {s : ℝ} {u v : WaveX s} (h : ∀ m, u.1.coeff m = v.1.coeff m) : u = v :=
  Subtype.ext (PeriodicBox.PeriodicBoxSobolev.ext (funext h))

/-- Continuous Sobolev inclusion `WaveX s →L[ℝ] WaveX r` for `r ≤ s`. -/
def waveXInclusion {r s : ℝ} (h : r ≤ s) : WaveX s →L[ℝ] WaveX r :=
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨PeriodicBox.inclusion h u.1,
        ⟨conj_inclusion h u.2.1, fun n k ↦ by simpa using u.2.2 n k⟩⟩
      map_add' := fun _ _ ↦ waveX_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ waveX_ext fun _ ↦ by simp }
    1 fun u ↦ by simpa [one_mul] using PeriodicBox.norm_inclusion_le h u.1

theorem waveXInclusion_def {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    (waveXInclusion h u).1 = PeriodicBox.inclusion h u.1 := rfl

@[simp] theorem waveXInclusion_coe {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    (waveXInclusion h u).1 = PeriodicBox.inclusion h u.1 := rfl

theorem waveXInclusion_coeff {r s : ℝ} (h : r ≤ s) (u : WaveX s) (m : Fin 2 → ℤ) :
    (waveXInclusion h u).1.coeff m = u.1.coeff m := PeriodicBox.inclusion_coeff h u.1 m

/-- Norm contractivity `‖waveXInclusion h u‖ ≤ ‖u‖` of the Sobolev inclusion on `WaveX`. -/
theorem norm_waveXInclusion_le {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    ‖waveXInclusion h u‖ ≤ ‖u‖ := PeriodicBox.norm_inclusion_le h u.1

/-- Injectivity of the Sobolev inclusion `waveXInclusion h`. -/
theorem waveXInclusion_injective {r s : ℝ} (h : r ≤ s) : Function.Injective (waveXInclusion h) :=
  fun _ _ huv ↦ waveX_ext fun m ↦ by simpa using congrArg (fun w : WaveX r ↦ w.1.coeff m) huv

@[simp] theorem waveXInclusion_comp {q r s : ℝ} (h₁ : q ≤ r) (h₂ : r ≤ s) (u : WaveX s) :
    waveXInclusion h₁ (waveXInclusion h₂ u) = waveXInclusion (h₁.trans h₂) u :=
  waveX_ext fun _ ↦ by simp

@[simp] theorem waveXInclusion_refl {s : ℝ} (u : WaveX s) :
    waveXInclusion le_rfl u = u := waveX_ext fun _ ↦ by simp

/-- Kernel mode predicate characterizing `ker L_{ω₁, 0}`: `(n, k) ∈ {(±1, ±1)}`. -/
def isKernelMode (m : Fin 2 → ℤ) : Prop :=
  (m 0 = 1 ∨ m 0 = -1) ∧ (m 1 = 1 ∨ m 1 = -1)

/-- Decidability of `isKernelMode`. -/
instance : DecidablePred isKernelMode := fun m ↦
  inferInstanceAs (Decidable ((m 0 = 1 ∨ m 0 = -1) ∧ (m 1 = 1 ∨ m 1 = -1)))

theorem isKernelMode_def (m : Fin 2 → ℤ) :
    isKernelMode m ↔ (m 0 = 1 ∨ m 0 = -1) ∧ (m 1 = 1 ∨ m 1 = -1) := Iff.rfl

@[simp] theorem isKernelMode_neg (m : Fin 2 → ℤ) : isKernelMode (-m) ↔ isKernelMode m := by
  simp only [isKernelMode_def, Pi.neg_apply]; omega

@[simp] theorem isKernelMode_neg_snd (n k : ℤ) :
    isKernelMode ![n, -k] ↔ isKernelMode ![n, k] := by
  simp only [isKernelMode_def, Matrix.cons_val_zero, Matrix.cons_val_one]; omega

/-- The closed range subspace `V^s` (`waveVSubmodule s`) of functions in `X^s` orthogonal to
`ker L_{ω₁, 0}`, i.e. having vanishing Fourier coefficients on `isKernelMode`. -/
def waveVSubmodule (s : ℝ) : Submodule ℝ (PeriodicBox.PeriodicBoxSobolev box2PiLen s) where
  carrier := { u | PeriodicBox.conj u = u ∧ isOddInX u ∧ ∀ m, isKernelMode m → u.coeff m = 0 }
  zero_mem' := ⟨by ext m; simp, isOddInX_zero s, fun _ _ ↦ rfl⟩
  add_mem' := fun {u v} hu hv ↦ ⟨by rw [PeriodicBox.conj_add, hu.1, hv.1],
    isOddInX_add hu.2.1 hv.2.1, fun m hm ↦ by simp [hu.2.2 m hm, hv.2.2 m hm]⟩
  smul_mem' := fun c {u} hu ↦ ⟨by rw [conj_real_smul, hu.1], isOddInX_real_smul c hu.2.1,
    fun m hm ↦ by simp [hu.2.2 m hm]⟩

@[simp] theorem mem_waveVSubmodule_iff {s : ℝ}
    {u : PeriodicBox.PeriodicBoxSobolev box2PiLen s} :
    u ∈ waveVSubmodule s ↔
      PeriodicBox.conj u = u ∧ isOddInX u ∧ ∀ m, isKernelMode m → u.coeff m = 0 := Iff.rfl

/-- Inclusion `V^s ≤ X^s` of submodules of `PeriodicBoxSobolev box2PiLen s`. -/
theorem waveVSubmodule_le_waveXSubmodule (s : ℝ) : waveVSubmodule s ≤ waveXSubmodule s :=
  fun _ hu ↦ ⟨hu.1, hu.2.1⟩

/-- `waveVSubmodule s` is a closed subspace of `PeriodicBoxSobolev box2PiLen s`. -/
theorem isClosed_waveVSubmodule (s : ℝ) :
    IsClosed (waveVSubmodule s : Set (PeriodicBox.PeriodicBoxSobolev box2PiLen s)) := by
  have hset : (waveVSubmodule s : Set (PeriodicBox.PeriodicBoxSobolev box2PiLen s)) =
      (waveXSubmodule s : Set (PeriodicBox.PeriodicBoxSobolev box2PiLen s)) ∩
      (⋂ m : Fin 2 → ℤ, ⋂ (_ : isKernelMode m),
        { u | PeriodicBox.coeffCLM box2PiLen s m u = 0 }) := by
    ext u
    simp only [SetLike.mem_coe, mem_waveVSubmodule_iff, mem_waveXSubmodule_iff, Set.mem_inter_iff,
      Set.mem_iInter, Set.mem_ofPred_eq, PeriodicBox.coeffCLM_apply]; tauto
  rw [hset]
  exact (isClosed_waveXSubmodule s).inter <| isClosed_iInter fun m ↦ isClosed_iInter fun _ ↦
    isClosed_eq (PeriodicBox.coeffCLM box2PiLen s m).continuous continuous_const

/-- The real Hilbert space `V^s` orthogonal to `ker L_{ω₁, 0}`. -/
abbrev WaveV (s : ℝ) := ↥(waveVSubmodule s)

/-- Completeness of `WaveV s`, inherited from the closed subspace `waveVSubmodule s`. -/
instance (s : ℝ) : CompleteSpace (WaveV s) := (isClosed_waveVSubmodule s).completeSpace_coe

@[ext] theorem waveV_ext {s : ℝ} {u v : WaveV s} (h : ∀ m, u.1.coeff m = v.1.coeff m) : u = v :=
  Subtype.ext (PeriodicBox.PeriodicBoxSobolev.ext (funext h))

/-- Canonical isometric embedding `WaveV s →L[ℝ] WaveX s`. -/
def waveVToX (s : ℝ) : WaveV s →L[ℝ] WaveX s :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨v.1, waveVSubmodule_le_waveXSubmodule s v.2⟩
      map_add' := fun _ _ ↦ rfl
      map_smul' := fun _ _ ↦ rfl }
    1 fun v ↦ by simp [one_mul]

theorem waveVToX_def (s : ℝ) (v : WaveV s) : (waveVToX s v).1 = v.1 := rfl

@[simp] theorem waveVToX_coe (s : ℝ) (v : WaveV s) : (waveVToX s v).1 = v.1 := rfl

@[simp] theorem waveVToX_coeff (s : ℝ) (v : WaveV s) (m : Fin 2 → ℤ) :
    (waveVToX s v).1.coeff m = v.1.coeff m := rfl

@[simp] theorem norm_waveVToX (s : ℝ) (v : WaveV s) : ‖waveVToX s v‖ = ‖v‖ := rfl

/-- Injectivity of the canonical embedding `waveVToX s : WaveV s →L[ℝ] WaveX s`. -/
theorem waveVToX_injective (s : ℝ) : Function.Injective (waveVToX s) := fun _ _ h ↦
  waveV_ext fun m ↦ congrArg (fun w : WaveX s ↦ w.1.coeff m) h

/-- Continuous Sobolev inclusion `WaveV s →L[ℝ] WaveV r` for `r ≤ s`. -/
def waveVInclusion {r s : ℝ} (h : r ≤ s) : WaveV s →L[ℝ] WaveV r :=
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨PeriodicBox.inclusion h v.1,
        ⟨conj_inclusion h v.2.1, fun n k ↦ by simpa using v.2.2.1 n k,
          fun m hm ↦ by simpa using v.2.2.2 m hm⟩⟩
      map_add' := fun _ _ ↦ waveV_ext fun _ ↦ by simp
      map_smul' := fun _ _ ↦ waveV_ext fun _ ↦ by simp }
    1 fun v ↦ by simpa [one_mul] using PeriodicBox.norm_inclusion_le h v.1

theorem waveVInclusion_def {r s : ℝ} (h : r ≤ s) (v : WaveV s) :
    (waveVInclusion h v).1 = PeriodicBox.inclusion h v.1 := rfl

@[simp] theorem waveVInclusion_coe {r s : ℝ} (h : r ≤ s) (v : WaveV s) :
    (waveVInclusion h v).1 = PeriodicBox.inclusion h v.1 := rfl

theorem waveVInclusion_coeff {r s : ℝ} (h : r ≤ s) (v : WaveV s) (m : Fin 2 → ℤ) :
    (waveVInclusion h v).1.coeff m = v.1.coeff m := PeriodicBox.inclusion_coeff h v.1 m

/-- Norm contractivity `‖waveVInclusion h v‖ ≤ ‖v‖` of the Sobolev inclusion on `WaveV`. -/
theorem norm_waveVInclusion_le {r s : ℝ} (h : r ≤ s) (v : WaveV s) :
    ‖waveVInclusion h v‖ ≤ ‖v‖ := PeriodicBox.norm_inclusion_le h v.1

/-- Injectivity of the Sobolev inclusion `waveVInclusion h`. -/
theorem waveVInclusion_injective {r s : ℝ} (h : r ≤ s) : Function.Injective (waveVInclusion h) :=
  fun _ _ huv ↦ waveV_ext fun m ↦ by simpa using congrArg (fun w : WaveV r ↦ w.1.coeff m) huv

@[simp] theorem waveVInclusion_comp {q r s : ℝ} (h₁ : q ≤ r) (h₂ : r ≤ s) (v : WaveV s) :
    waveVInclusion h₁ (waveVInclusion h₂ v) = waveVInclusion (h₁.trans h₂) v :=
  waveV_ext fun _ ↦ by simp

@[simp] theorem waveVInclusion_refl {s : ℝ} (v : WaveV s) :
    waveVInclusion le_rfl v = v := waveV_ext fun _ ↦ by simp

@[simp] theorem waveVToX_comp_waveVInclusion {r s : ℝ} (h : r ≤ s) (v : WaveV s) :
    waveXInclusion h (waveVToX s v) = waveVToX r (waveVInclusion h v) :=
  waveX_ext fun _ ↦ by simp

end Subspaces

/-! ### 3. Canonical Basis Modes and Lyapunov--Schmidt / Spatial Projections -/

section ModesAndProjections

private theorem flipX_vec_iff (a b n k : ℤ) :
    (![a, -b] = ![n, k]) ↔ (![a, b] = ![n, -k]) := by
  simp [funext_iff, Fin.forall_fin_two]; omega

private theorem neg_vec2 (n k : ℤ) : -(![n, k]) = ![-n, -k] := by
  ext i; fin_cases i <;> rfl

/-- The canonical `cos(n t) sin(k x)` Fourier linear combination lies in `waveXSubmodule s`. -/
theorem cosSinMode_mem (s : ℝ) (n k : ℤ) :
    PeriodicBox.single box2PiLen s ![n, k] (-Complex.I / 4) +
      PeriodicBox.single box2PiLen s ![n, -k] (Complex.I / 4) +
      PeriodicBox.single box2PiLen s ![-n, k] (-Complex.I / 4) +
      PeriodicBox.single box2PiLen s ![-n, -k] (Complex.I / 4) ∈ waveXSubmodule s := by
  refine ⟨?_, fun a b ↦ ?_⟩
  · simp only [PeriodicBox.conj_add, conj_single, map_div₀, map_neg, Complex.conj_I,
      map_ofNat, neg_neg, neg_vec2, neg_neg]
    abel
  · simp only [PeriodicBox.add_coeff, PeriodicBox.single_coeff, flipX_vec_iff, neg_neg]
    split_ifs <;> ring

/-- The canonical `sin(n t) sin(k x)` Fourier linear combination lies in `waveXSubmodule s`. -/
theorem sinSinMode_mem (s : ℝ) (n k : ℤ) :
    PeriodicBox.single box2PiLen s ![n, k] (-1 / 4 : ℂ) +
      PeriodicBox.single box2PiLen s ![n, -k] (1 / 4 : ℂ) +
      PeriodicBox.single box2PiLen s ![-n, k] (1 / 4 : ℂ) +
      PeriodicBox.single box2PiLen s ![-n, -k] (-1 / 4 : ℂ) ∈ waveXSubmodule s := by
  refine ⟨?_, fun a b ↦ ?_⟩
  · simp only [PeriodicBox.conj_add, conj_single, map_div₀, map_neg, map_one, map_ofNat,
      neg_vec2, neg_neg]
    abel
  · simp only [PeriodicBox.add_coeff, PeriodicBox.single_coeff, flipX_vec_iff, neg_neg]
    split_ifs <;> ring

/-- Canonical basis mode `(t, x) ↦ cos(n t) sin(k x)` in `WaveX s`. -/
def cosSinMode (s : ℝ) (n k : ℤ) : WaveX s :=
  ⟨PeriodicBox.single box2PiLen s ![n, k] (-Complex.I / 4) +
      PeriodicBox.single box2PiLen s ![n, -k] (Complex.I / 4) +
      PeriodicBox.single box2PiLen s ![-n, k] (-Complex.I / 4) +
      PeriodicBox.single box2PiLen s ![-n, -k] (Complex.I / 4), cosSinMode_mem s n k⟩

theorem cosSinMode_def (s : ℝ) (n k : ℤ) :
    (cosSinMode s n k).1 =
      PeriodicBox.single box2PiLen s ![n, k] (-Complex.I / 4) +
        PeriodicBox.single box2PiLen s ![n, -k] (Complex.I / 4) +
        PeriodicBox.single box2PiLen s ![-n, k] (-Complex.I / 4) +
        PeriodicBox.single box2PiLen s ![-n, -k] (Complex.I / 4) := rfl

@[simp] theorem cosSinMode_coeff (s : ℝ) (n k : ℤ) (m : Fin 2 → ℤ) :
    (cosSinMode s n k).1.coeff m =
      (if m = ![n, k] then -Complex.I / 4 else 0) +
        (if m = ![n, -k] then Complex.I / 4 else 0) +
        (if m = ![-n, k] then -Complex.I / 4 else 0) +
        (if m = ![-n, -k] then Complex.I / 4 else 0) := by
  simp [cosSinMode_def, PeriodicBox.single_coeff]

/-- Canonical basis mode `(t, x) ↦ sin(n t) sin(k x)` in `WaveX s`. -/
def sinSinMode (s : ℝ) (n k : ℤ) : WaveX s :=
  ⟨PeriodicBox.single box2PiLen s ![n, k] (-1 / 4 : ℂ) +
      PeriodicBox.single box2PiLen s ![n, -k] (1 / 4 : ℂ) +
      PeriodicBox.single box2PiLen s ![-n, k] (1 / 4 : ℂ) +
      PeriodicBox.single box2PiLen s ![-n, -k] (-1 / 4 : ℂ), sinSinMode_mem s n k⟩

theorem sinSinMode_def (s : ℝ) (n k : ℤ) :
    (sinSinMode s n k).1 =
      PeriodicBox.single box2PiLen s ![n, k] (-1 / 4 : ℂ) +
        PeriodicBox.single box2PiLen s ![n, -k] (1 / 4 : ℂ) +
        PeriodicBox.single box2PiLen s ![-n, k] (1 / 4 : ℂ) +
        PeriodicBox.single box2PiLen s ![-n, -k] (-1 / 4 : ℂ) := rfl

@[simp] theorem sinSinMode_coeff (s : ℝ) (n k : ℤ) (m : Fin 2 → ℤ) :
    (sinSinMode s n k).1.coeff m =
      (if m = ![n, k] then (-1 / 4 : ℂ) else 0) +
        (if m = ![n, -k] then (1 / 4 : ℂ) else 0) +
        (if m = ![-n, k] then (1 / 4 : ℂ) else 0) +
        (if m = ![-n, -k] then (-1 / 4 : ℂ) else 0) := by
  simp [sinSinMode_def, PeriodicBox.single_coeff]

@[simp] theorem waveXInclusion_cosSinMode {r s : ℝ} (h : r ≤ s) (n k : ℤ) :
    waveXInclusion h (cosSinMode s n k) = cosSinMode r n k := waveX_ext fun m ↦ by simp

@[simp] theorem waveXInclusion_sinSinMode {r s : ℝ} (h : r ≤ s) (n k : ℤ) :
    waveXInclusion h (sinSinMode s n k) = sinSinMode r n k := waveX_ext fun m ↦ by simp

private theorem ne_pm_of_not_kernel {n k : ℤ}
    (h : ¬ ((n = 1 ∨ n = -1) ∧ (k = 1 ∨ k = -1))) {m : Fin 2 → ℤ} (hm : isKernelMode m) :
    m ≠ ![n, k] ∧ m ≠ ![n, -k] ∧ m ≠ ![-n, k] ∧ m ≠ ![-n, -k] := by
  simp only [isKernelMode_def] at hm
  refine ⟨fun heq ↦ h ?_, fun heq ↦ h ?_, fun heq ↦ h ?_, fun heq ↦ h ?_⟩ <;>
    · subst heq; simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hm; omega

/-- A non-kernel `cos(n t) sin(k x)` mode belongs to the range subspace `waveVSubmodule s`. -/
theorem cosSinMode_mem_waveVSubmodule {s : ℝ} {n k : ℤ}
    (h : ¬ ((n = 1 ∨ n = -1) ∧ (k = 1 ∨ k = -1))) :
    (cosSinMode s n k).1 ∈ waveVSubmodule s := by
  refine ⟨(cosSinMode s n k).2.1, (cosSinMode s n k).2.2, fun m hm ↦ ?_⟩
  rcases ne_pm_of_not_kernel h hm with ⟨h1, h2, h3, h4⟩
  simp [cosSinMode_coeff, h1, h2, h3, h4]

/-- A non-kernel `sin(n t) sin(k x)` mode belongs to the range subspace `waveVSubmodule s`. -/
theorem sinSinMode_mem_waveVSubmodule {s : ℝ} {n k : ℤ}
    (h : ¬ ((n = 1 ∨ n = -1) ∧ (k = 1 ∨ k = -1))) :
    (sinSinMode s n k).1 ∈ waveVSubmodule s := by
  refine ⟨(sinSinMode s n k).2.1, (sinSinMode s n k).2.2, fun m hm ↦ ?_⟩
  rcases ne_pm_of_not_kernel h hm with ⟨h1, h2, h3, h4⟩
  simp [sinSinMode_coeff, h1, h2, h3, h4]

private theorem norm_coeff_le_norm {s : ℝ}
    (u v : PeriodicBox.PeriodicBoxSobolev box2PiLen s) (h : ∀ m, ‖u.coeff m‖ ≤ ‖v.coeff m‖) :
    ‖u‖ ≤ ‖v‖ := by
  have hsq : ‖u‖ ^ 2 ≤ ‖v‖ ^ 2 := by
    refine hasSum_le (fun m ↦ ?_) (PeriodicBox.hasSum_norm_sq u) (PeriodicBox.hasSum_norm_sq v)
    have hsq_m : ‖u.coeff m‖ ^ 2 ≤ ‖v.coeff m‖ ^ 2 :=
      sq_le_sq' (by linarith [norm_nonneg (u.coeff m), norm_nonneg (v.coeff m), h m]) (h m)
    refine mul_le_mul_of_nonneg_left hsq_m ?_
    exact mul_nonneg (PeriodicBox.boxVol_pos box2PiLen).le
      (Real.rpow_nonneg (by linarith [PeriodicBox.freqSq_nonneg box2PiLen m]) _)
  exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1 hsq

/-- Orthogonal Lyapunov--Schmidt projection `Π_{V^s} : WaveX s →L[ℝ] WaveV s`, zeroing out
the kernel modes `isKernelMode`. -/
def projV (s : ℝ) : WaveX s →L[ℝ] WaveV s :=
  have hmem (u : WaveX s) : Memℓp (fun m ↦ PeriodicBox.normWeight box2PiLen s m •
      if isKernelMode m then 0 else u.1.coeff m) 2 :=
    u.1.memℓp.mono' fun m ↦ by
      split_ifs
      · simp only [smul_zero, norm_zero]; positivity
      · exact le_rfl
  LinearMap.mkContinuous
    { toFun := fun u ↦ ⟨⟨fun m ↦ if isKernelMode m then 0 else u.1.coeff m, hmem u⟩,
        by
          refine ⟨PeriodicBox.PeriodicBoxSobolev.ext (funext fun m ↦ ?_), fun n k ↦ ?_,
            fun m hm ↦ by simp [hm]⟩
          · have hc := congrArg (fun w : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ w.coeff m)
              u.2.1
            rw [PeriodicBox.conj_coeff] at hc
            simp only [PeriodicBox.conj_coeff, isKernelMode_neg]
            split_ifs
            · simp
            · exact hc
          · simp only [isKernelMode_neg_snd]
            split_ifs
            · simp
            · exact u.2.2 n k⟩
      map_add' := fun u v ↦ waveV_ext fun m ↦ by
        dsimp; simp only [PeriodicBox.add_coeff]; split_ifs <;> ring
      map_smul' := fun c u ↦ waveV_ext fun m ↦ by
        dsimp; simp only [PeriodicBox.real_smul_coeff]; split_ifs <;> ring }
    1 fun u ↦ by rw [one_mul]; exact norm_coeff_le_norm _ u.1 fun m ↦ by dsimp; split_ifs <;> simp

theorem projV_def (s : ℝ) (u : WaveX s) (m : Fin 2 → ℤ) :
    (projV s u).1.coeff m = if isKernelMode m then 0 else u.1.coeff m := rfl

@[simp] theorem projV_apply_coeff (s : ℝ) (u : WaveX s) (m : Fin 2 → ℤ) :
    (projV s u).1.coeff m = if isKernelMode m then 0 else u.1.coeff m := rfl

/-- Norm contractivity `‖projV s u‖ ≤ ‖u‖` of the Lyapunov--Schmidt range projection. -/
theorem norm_projV_le (s : ℝ) (u : WaveX s) : ‖projV s u‖ ≤ ‖u‖ :=
  norm_coeff_le_norm (projV s u).1 u.1 fun m ↦ by simp only [projV_apply_coeff]; split_ifs <;> simp

@[simp] theorem projV_waveVToX (s : ℝ) (v : WaveV s) : projV s (waveVToX s v) = v := by
  ext m; simp only [projV_apply_coeff, waveVToX_coeff]; split_ifs with hm
  · exact (v.2.2.2 m hm).symm
  · rfl

private theorem ne_one_pm_of_not_kernel {m : Fin 2 → ℤ} (hm : ¬ isKernelMode m) :
    m ≠ ![1, 1] ∧ m ≠ ![1, -1] ∧ m ≠ ![-1, 1] ∧ m ≠ ![-1, -1] :=
  ⟨fun h ↦ hm (by subst h; simp [isKernelMode_def]),
   fun h ↦ hm (by subst h; simp [isKernelMode_def]),
   fun h ↦ hm (by subst h; simp [isKernelMode_def]),
   fun h ↦ hm (by subst h; simp [isKernelMode_def])⟩

@[simp] theorem projV_cosSinMode_one_one (s : ℝ) : projV s (cosSinMode s 1 1) = 0 := by
  ext m; simp only [projV_apply_coeff]; split_ifs with hm
  · rfl
  · rcases ne_one_pm_of_not_kernel hm with ⟨h1, h2, h3, h4⟩; simp [cosSinMode_coeff, h1, h2, h3, h4]

@[simp] theorem projV_sinSinMode_one_one (s : ℝ) : projV s (sinSinMode s 1 1) = 0 := by
  ext m; simp only [projV_apply_coeff]; split_ifs with hm
  · rfl
  · rcases ne_one_pm_of_not_kernel hm with ⟨h1, h2, h3, h4⟩; simp [sinSinMode_coeff, h1, h2, h3, h4]

/-- Compatibility of `projV` with Sobolev inclusions. -/
theorem projV_comm_inclusion {r s : ℝ} (h : r ≤ s) (u : WaveX s) :
    waveVInclusion h (projV s u) = projV r (waveXInclusion h u) := by ext m; simp

private theorem waveX_kernel_coeff_relations {s : ℝ} (u : WaveX s) :
    u.1.coeff ![1, -1] = -u.1.coeff ![1, 1] ∧
      u.1.coeff ![-1, -1] = starRingEnd ℂ (u.1.coeff ![1, 1]) ∧
      u.1.coeff ![-1, 1] = -starRingEnd ℂ (u.1.coeff ![1, 1]) := by
  have hodd1 := u.2.2 1 1
  have hconj := congrArg (fun w : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ w.coeff ![-1, -1])
    u.2.1
  have hneg : -(![(-1 : ℤ), -1]) = ![1, 1] := by ext i; fin_cases i <;> rfl
  rw [PeriodicBox.conj_coeff, hneg] at hconj
  have hodd2 := u.2.2 (-1) 1
  refine ⟨hodd1, hconj.symm, ?_⟩
  rw [← hconj] at hodd2
  exact neg_eq_iff_eq_neg.1 hodd2.symm

/-- Exact Lyapunov--Schmidt direct-sum decomposition of `u ∈ WaveX s` into `ker L_{ω₁, 0}` and
`WaveV s`. -/
theorem waveX_decomp {s : ℝ} (u : WaveX s) :
    u = (-4 * (u.1.coeff ![1, 1]).im) • cosSinMode s 1 1 +
      (-4 * (u.1.coeff ![1, 1]).re) • sinSinMode s 1 1 + waveVToX s (projV s u) := by
  rcases waveX_kernel_coeff_relations u with ⟨h1n1, hn1n1, hn11⟩
  ext m
  simp only [Submodule.coe_add, SetLike.val_smul, PeriodicBox.add_coeff,
    PeriodicBox.real_smul_coeff, cosSinMode_coeff, sinSinMode_coeff, waveVToX_coeff,
    projV_apply_coeff]
  by_cases hm : isKernelMode m
  · simp only [hm, ↓reduceIte, add_zero]
    rw [show m = ![m 0, m 1] from by ext i; fin_cases i <;> rfl]
    rcases hm with ⟨h0 | h0, h1 | h1⟩ <;> rw [h0, h1]
    · refine Complex.ext ?_ ?_ <;> simp [funext_iff, Fin.forall_fin_two] <;> ring
    · rw [h1n1]; refine Complex.ext ?_ ?_ <;> simp [funext_iff, Fin.forall_fin_two] <;> ring
    · rw [hn11]; refine Complex.ext ?_ ?_ <;> simp [funext_iff, Fin.forall_fin_two] <;> ring
    · rw [hn1n1]; refine Complex.ext ?_ ?_ <;> simp [funext_iff, Fin.forall_fin_two] <;> ring
  · rcases ne_one_pm_of_not_kernel hm with ⟨h1, h2, h3, h4⟩
    simp [hm, h1, h2, h3, h4]

/-- Uniqueness of the Lyapunov--Schmidt decomposition `a • cos(t)sin(x) + b • sin(t)sin(x) + v`. -/
theorem waveX_decomp_unique {s : ℝ} {a a' b b' : ℝ} {v v' : WaveV s}
    (h : a • cosSinMode s 1 1 + b • sinSinMode s 1 1 + waveVToX s v =
      a' • cosSinMode s 1 1 + b' • sinSinMode s 1 1 + waveVToX s v') :
    a = a' ∧ b = b' ∧ v = v' := by
  have hc := congrArg (fun w : WaveX s ↦ w.1.coeff ![1, 1]) h
  have hv : v.1.coeff ![1, 1] = 0 := v.2.2.2 ![1, 1] (by simp [isKernelMode_def])
  have hv' : v'.1.coeff ![1, 1] = 0 := v'.2.2.2 ![1, 1] (by simp [isKernelMode_def])
  simp only [Submodule.coe_add, SetLike.val_smul, PeriodicBox.add_coeff,
    PeriodicBox.real_smul_coeff, cosSinMode_coeff, sinSinMode_coeff, waveVToX_coeff,
    hv, hv', add_zero, funext_iff, Fin.forall_fin_two] at hc
  norm_num at hc
  have him := congrArg Complex.im hc
  have hre := congrArg Complex.re hc
  simp only [Complex.add_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.div_ofNat_im, Complex.neg_im, Complex.I_im, Complex.div_ofNat_re, Complex.neg_re,
    Complex.I_re, Complex.one_im, Complex.one_re, zero_mul, add_zero, sub_zero,
    Complex.add_re, Complex.mul_re] at him hre
  have ha : a = a' := by linarith
  have hb : b = b' := by linarith
  refine ⟨ha, hb, ?_⟩
  subst ha hb; exact waveVToX_injective s (add_left_cancel h)

/-- Spatial cutoff projection helper on `WaveV s` preserving `conj`, `isOddInX`, and kernel
vanishing. -/
def projSpatial (P : (Fin 2 → ℤ) → Prop) [DecidablePred P]
    (hneg : ∀ m, P (-m) ↔ P m) (hodd : ∀ n k : ℤ, P ![n, -k] ↔ P ![n, k]) (s : ℝ) :
    WaveV s →L[ℝ] WaveV s :=
  have hmem (v : WaveV s) : Memℓp (fun m ↦ PeriodicBox.normWeight box2PiLen s m •
      if P m then v.1.coeff m else 0) 2 :=
    v.1.memℓp.mono' fun m ↦ by
      split_ifs
      · exact le_rfl
      · simp only [smul_zero, norm_zero]; positivity
  LinearMap.mkContinuous
    { toFun := fun v ↦ ⟨⟨fun m ↦ if P m then v.1.coeff m else 0, hmem v⟩,
        by
          refine ⟨PeriodicBox.PeriodicBoxSobolev.ext (funext fun m ↦ ?_), fun n k ↦ ?_,
            fun m hm ↦ ?_⟩
          · have hc := congrArg (fun w : PeriodicBox.PeriodicBoxSobolev box2PiLen s ↦ w.coeff m)
              v.2.1
            rw [PeriodicBox.conj_coeff] at hc
            simp only [PeriodicBox.conj_coeff, hneg]
            split_ifs
            · exact hc
            · simp
          · simp only [hodd]
            split_ifs
            · exact v.2.2.1 n k
            · simp
          · change (if P m then v.1.coeff m else 0) = 0
            split_ifs
            · exact v.2.2.2 m hm
            · rfl⟩
      map_add' := fun u v ↦ waveV_ext fun m ↦ by
        dsimp; simp only [PeriodicBox.add_coeff]; split_ifs <;> ring
      map_smul' := fun c v ↦ waveV_ext fun m ↦ by
        dsimp; simp only [PeriodicBox.real_smul_coeff]; split_ifs <;> ring }
    1 fun v ↦ by rw [one_mul]; exact norm_coeff_le_norm _ v.1 fun m ↦ by dsimp; split_ifs <;> simp

theorem projSpatial_def (P : (Fin 2 → ℤ) → Prop) [DecidablePred P]
    (hneg : ∀ m, P (-m) ↔ P m) (hodd : ∀ n k : ℤ, P ![n, -k] ↔ P ![n, k])
    (s : ℝ) (v : WaveV s) (m : Fin 2 → ℤ) :
    (projSpatial P hneg hodd s v).1.coeff m = if P m then v.1.coeff m else 0 := rfl

@[simp] theorem projSpatial_coeff (P : (Fin 2 → ℤ) → Prop) [DecidablePred P]
    (hneg : ∀ m, P (-m) ↔ P m) (hodd : ∀ n k : ℤ, P ![n, -k] ↔ P ![n, k])
    (s : ℝ) (v : WaveV s) (m : Fin 2 → ℤ) :
    (projSpatial P hneg hodd s v).1.coeff m = if P m then v.1.coeff m else 0 := rfl

/-- Spatial low-frequency cutoff projection `Π_{k ≤ K}` on `WaveV s`, keeping `|m 1| ≤ K`. -/
def projSpatialLe (K : ℕ) (s : ℝ) : WaveV s →L[ℝ] WaveV s :=
  projSpatial (fun m ↦ |m 1| ≤ (K : ℤ)) (fun m ↦ by simp) (fun n k ↦ by simp) s

theorem projSpatialLe_def (K : ℕ) (s : ℝ) (v : WaveV s) (m : Fin 2 → ℤ) :
    (projSpatialLe K s v).1.coeff m = if |m 1| ≤ (K : ℤ) then v.1.coeff m else 0 := rfl

@[simp] theorem projSpatialLe_coeff (K : ℕ) (s : ℝ) (v : WaveV s) (m : Fin 2 → ℤ) :
    (projSpatialLe K s v).1.coeff m = if |m 1| ≤ (K : ℤ) then v.1.coeff m else 0 := rfl

/-- Boundedness of the low-frequency spatial projection `projSpatialLe`. -/
theorem norm_projSpatialLe_le (K : ℕ) (s : ℝ) (v : WaveV s) : ‖projSpatialLe K s v‖ ≤ ‖v‖ :=
  norm_coeff_le_norm (projSpatialLe K s v).1 v.1 fun m ↦ by simp; split_ifs <;> simp

@[simp] theorem projSpatialLe_idem (K : ℕ) (s : ℝ) (v : WaveV s) :
    projSpatialLe K s (projSpatialLe K s v) = projSpatialLe K s v := by
  ext m; simp only [projSpatialLe_coeff]; split_ifs <;> rfl

/-- Compatibility of `projSpatialLe` with Sobolev inclusions. -/
theorem projSpatialLe_comm_inclusion (K : ℕ) {r s : ℝ} (h : r ≤ s) (v : WaveV s) :
    waveVInclusion h (projSpatialLe K s v) = projSpatialLe K r (waveVInclusion h v) := by
  ext m; simp

/-- Spatial high-frequency tail cutoff projection `Π_{k > K}` on `WaveV s`, keeping `K < |m 1|`. -/
def projSpatialGt (K : ℕ) (s : ℝ) : WaveV s →L[ℝ] WaveV s :=
  projSpatial (fun m ↦ (K : ℤ) < |m 1|) (fun m ↦ by simp) (fun n k ↦ by simp) s

theorem projSpatialGt_def (K : ℕ) (s : ℝ) (v : WaveV s) (m : Fin 2 → ℤ) :
    (projSpatialGt K s v).1.coeff m = if (K : ℤ) < |m 1| then v.1.coeff m else 0 := rfl

@[simp] theorem projSpatialGt_coeff (K : ℕ) (s : ℝ) (v : WaveV s) (m : Fin 2 → ℤ) :
    (projSpatialGt K s v).1.coeff m = if (K : ℤ) < |m 1| then v.1.coeff m else 0 := rfl

/-- Boundedness of the high-frequency tail spatial projection `projSpatialGt`. -/
theorem norm_projSpatialGt_le (K : ℕ) (s : ℝ) (v : WaveV s) : ‖projSpatialGt K s v‖ ≤ ‖v‖ :=
  norm_coeff_le_norm (projSpatialGt K s v).1 v.1 fun m ↦ by simp; split_ifs <;> simp

@[simp] theorem projSpatialGt_idem (K : ℕ) (s : ℝ) (v : WaveV s) :
    projSpatialGt K s (projSpatialGt K s v) = projSpatialGt K s v := by
  ext m; simp only [projSpatialGt_coeff]; split_ifs <;> rfl

/-- Compatibility of `projSpatialGt` with Sobolev inclusions. -/
theorem projSpatialGt_comm_inclusion (K : ℕ) {r s : ℝ} (h : r ≤ s) (v : WaveV s) :
    waveVInclusion h (projSpatialGt K s v) = projSpatialGt K r (waveVInclusion h v) := by
  ext m; simp

/-- Exact spatial frequency splitting `projSpatialLe K s v + projSpatialGt K s v = v`. -/
theorem projSpatialLe_add_projSpatialGt (K : ℕ) (s : ℝ) (v : WaveV s) :
    projSpatialLe K s v + projSpatialGt K s v = v := by
  ext m; simp only [Submodule.coe_add, PeriodicBox.add_coeff, projSpatialLe_coeff,
    projSpatialGt_coeff]; split_ifs with h1 h2 h2 <;> simp <;> omega

@[simp] theorem projSpatialLe_projSpatialGt (K : ℕ) (s : ℝ) (v : WaveV s) :
    projSpatialLe K s (projSpatialGt K s v) = 0 := by
  ext m; simp only [projSpatialLe_coeff, projSpatialGt_coeff, Submodule.coe_zero,
    PeriodicBox.zero_coeff]; split_ifs with h1 h2 <;> first | omega | rfl

@[simp] theorem projSpatialGt_projSpatialLe (K : ℕ) (s : ℝ) (v : WaveV s) :
    projSpatialGt K s (projSpatialLe K s v) = 0 := by
  ext m; simp only [projSpatialGt_coeff, projSpatialLe_coeff, Submodule.coe_zero,
    PeriodicBox.zero_coeff]; split_ifs with h1 h2 <;> first | omega | rfl

/-- Orthogonal decomposition of the squared `WaveV s` norm into `k ≤ K` and `k > K` modes. -/
theorem norm_sq_projSpatialLe_add_projSpatialGt (K : ℕ) (s : ℝ) (v : WaveV s) :
    ‖projSpatialLe K s v‖ ^ 2 + ‖projSpatialGt K s v‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [show ‖v‖ = ‖v.1‖ from rfl]
  refine ((PeriodicBox.hasSum_norm_sq (projSpatialLe K s v).1).add
    (PeriodicBox.hasSum_norm_sq (projSpatialGt K s v).1)).unique ?_
  convert PeriodicBox.hasSum_norm_sq v.1 using 2 with m
  simp only [projSpatialLe_coeff, projSpatialGt_coeff]
  split_ifs with h1 h2 h2 <;> simp <;> omega

end ModesAndProjections

/-! ### 4. Nontriviality Witnesses -/

section Witnesses

/-- Positive kernel-mode witness: `(1, 1)` satisfies `isKernelMode`. -/
theorem isKernelMode_one_one : isKernelMode ![1, 1] := by
  simp [isKernelMode_def]

/-- Negative kernel-mode witness: `(2, 1)` does not satisfy `isKernelMode`. -/
theorem not_isKernelMode_two_one : ¬ isKernelMode ![2, 1] := by
  simp [isKernelMode_def]

/-- Nonzero witness in `WaveX s`: the canonical kernel mode `cos(t) sin(x)` is nonzero. -/
theorem cosSinMode_one_one_ne_zero (s : ℝ) : cosSinMode s 1 1 ≠ 0 := by
  intro h
  have hc := congrArg (fun w : WaveX s ↦ w.1.coeff ![1, 1]) h
  simp [funext_iff, Fin.forall_fin_two] at hc

/-- Concrete nontriviality of `WaveX s`. -/
instance (s : ℝ) : Nontrivial (WaveX s) :=
  ⟨⟨cosSinMode s 1 1, 0, cosSinMode_one_one_ne_zero s⟩⟩

/-- Positive `WaveV` membership witness: `sin(2t) sin(x)` lies in `waveVSubmodule s`. -/
theorem sinSinMode_two_one_mem_waveVSubmodule (s : ℝ) :
    (sinSinMode s 2 1).1 ∈ waveVSubmodule s :=
  sinSinMode_mem_waveVSubmodule (n := 2) (k := 1) (by omega)

/-- Concrete nontriviality of `WaveV s`, witnessed by `sin(2t) sin(x)`. -/
instance (s : ℝ) : Nontrivial (WaveV s) :=
  ⟨⟨⟨(sinSinMode s 2 1).1, sinSinMode_two_one_mem_waveVSubmodule s⟩, 0, fun h ↦ by
    have hc := congrArg (fun w : WaveV s ↦ w.1.coeff ![2, 1]) h
    simp [funext_iff, Fin.forall_fin_two] at hc⟩⟩

/-- Negative `WaveV` membership witness: `cos(t) sin(x)` does not lie in `waveVSubmodule s`. -/
theorem cosSinMode_one_one_not_mem_waveVSubmodule (s : ℝ) :
    (cosSinMode s 1 1).1 ∉ waveVSubmodule s := by
  intro h
  have hc := h.2.2 ![1, 1] isKernelMode_one_one
  simp [funext_iff, Fin.forall_fin_two] at hc

/-- Negative `WaveV` membership witness: `sin(t) sin(x)` does not lie in `waveVSubmodule s`. -/
theorem sinSinMode_one_one_not_mem_waveVSubmodule (s : ℝ) :
    (sinSinMode s 1 1).1 ∉ waveVSubmodule s := by
  intro h
  have hc := h.2.2 ![1, 1] isKernelMode_one_one
  simp [funext_iff, Fin.forall_fin_two] at hc

end Witnesses

end Papers.arxiv_2302_12092

end
