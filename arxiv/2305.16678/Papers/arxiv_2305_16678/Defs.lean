module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Prit Pritam Paikaray, Sanghamitra Beuria,
   Nigam Chandra Parida, "Numerical Approximation of Stochastic Volterra-Fredholm Integral
   Equation using Walsh Function", arXiv:2305.16678, https://arxiv.org/abs/2305.16678. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.StochasticCalculus.ItoIntegral.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Nat.Bitwise
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Definitions for Walsh-Function Approximation of Stochastic Volterra–Fredholm Integral Equations

This module introduces the foundational definitions from Paikaray, Beuria, and Parida,
*Numerical Approximation of Stochastic Volterra-Fredholm Integral Equation using Walsh Function*
(`arXiv:2305.16678`), strictly inside `namespace Papers.arxiv_2305_16678`:

* Section 2: `signReal`, `rademacher` (Definition 2.1), `walsh` (Definition 2.2), `walshVec`,
  `walshCoeff`, `walshApprox`, `walshCoeff2D`, `walshApprox2D`.
* Section 3: `blockPulse` (Definition 3.1), `bpfVec`, `dyadicMidpoint`, `walshMatrixAt`,
  `walshMatrix`, `bpfSubintVec`, `bpfSubintMatrix`, `bpfIntMatrixPaper`, `bpfIntMatrix`,
  `walshIntMatrixPaper`, `walshIntMatrix`, `bpfStochIntMatrix`, `walshStochIntMatrix`.
* Sections 4–5: `IsSVFIESolution` (Equation (6)) on a canonical filtered
  Brownian motion `TauCeti.Probability.IsFilteredPreBrownianReal` via `hB.itoIntegral`, and the
  `L²(P)` norm `l2Norm` (`‖X‖₂ = (E[|X|²])^(1/2)`).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Finset Matrix TauCeti.Probability
open scoped NNReal

namespace Papers.arxiv_2305_16678

/-! ### Section 2: Rademacher and Walsh Functions -/

/-- The real sign function `sgn(x)` of Definition 2.1 (`main.tex:72-78`): `1` for `x > 0`,
`0` for `x = 0`, and `-1` for `x < 0`. -/
def signReal (x : ℝ) : ℝ :=
  if 0 < x then 1 else if x < 0 then -1 else 0

lemma signReal_def (x : ℝ) :
    signReal x = if 0 < x then 1 else if x < 0 then -1 else 0 := by rfl

@[simp] lemma signReal_of_pos {x : ℝ} (hx : 0 < x) : signReal x = 1 := by
  simp [signReal_def, hx]

@[simp] lemma signReal_of_neg {x : ℝ} (hx : x < 0) : signReal x = -1 := by
  simp [signReal_def, hx, not_lt.mpr hx.le]

@[simp] lemma signReal_zero : signReal 0 = 0 := by
  simp [signReal_def]

lemma signReal_neg (x : ℝ) : signReal (-x) = -signReal x := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [signReal_of_neg h, signReal_of_pos (neg_pos.mpr h)]
  · simp
  · simp [signReal_of_pos h, signReal_of_neg (neg_lt_zero.mpr h)]

lemma abs_signReal_le_one (x : ℝ) : |signReal x| ≤ 1 := by
  rcases lt_trichotomy x 0 with h | rfl | h
  · simp [h]
  · simp
  · simp [h]

/-- The `i`-th Rademacher function `r_i(t)` of Definition 2.1 (`main.tex:62-79`):
`r_0(t) = 1` and `r_i(t) = sgn(sin(2^i π t))` for `i ≥ 1`. -/
def rademacher (i : ℕ) (t : ℝ) : ℝ :=
  if i = 0 then 1 else signReal (Real.sin ((2 : ℝ) ^ i * Real.pi * t))

lemma rademacher_def (i : ℕ) (t : ℝ) :
    rademacher i t = if i = 0 then 1 else signReal (Real.sin ((2 : ℝ) ^ i * Real.pi * t)) := by
  rfl

@[simp] lemma rademacher_zero (t : ℝ) : rademacher 0 t = 1 := by
  simp [rademacher_def]

lemma rademacher_succ (i : ℕ) (t : ℝ) :
    rademacher (i + 1) t = signReal (Real.sin ((2 : ℝ) ^ (i + 1) * Real.pi * t)) := by
  simp [rademacher_def]

lemma abs_rademacher_le_one (i : ℕ) (t : ℝ) : |rademacher i t| ≤ 1 := by
  rw [rademacher_def]
  split_ifs
  · simp
  · exact abs_signReal_le_one _

/-- The `n`-th Paley-ordered Walsh function `w_n(t)` of Definition 2.2 (`main.tex:80-83`):
for `n = ∑_{p=0}^{q-1} b_{p+1} 2^p`, `w_n(t) = ∏_{p=1}^q (r_p(t))^{b_p}` (and `w_0(t) = 1`). -/
def walsh (n : ℕ) (t : ℝ) : ℝ :=
  ∏ p ∈ Finset.range (Nat.log2 n + 1), if n.testBit p then rademacher (p + 1) t else 1

lemma walsh_def (n : ℕ) (t : ℝ) :
    walsh n t =
      ∏ p ∈ Finset.range (Nat.log2 n + 1), if n.testBit p then rademacher (p + 1) t else 1 := by
  rfl

@[simp] lemma walsh_zero (t : ℝ) : walsh 0 t = 1 := by
  simp [walsh_def]

lemma walsh_one (t : ℝ) : walsh 1 t = rademacher 1 t := by
  have hlog : Nat.log2 1 = 0 := by decide
  rw [walsh_def, hlog]
  simp

lemma abs_walsh_le_one (n : ℕ) (t : ℝ) : |walsh n t| ≤ 1 := by
  rw [walsh_def, Finset.abs_prod]
  refine Finset.induction_on (Finset.range (Nat.log2 n + 1)) (by simp) fun a s ha ih ↦ ?_
  rw [Finset.prod_insert ha]
  have ha1 : |if n.testBit a then rademacher (a + 1) t else 1| ≤ 1 := by
    split_ifs
    · exact abs_rademacher_le_one (a + 1) t
    · simp
  calc |if n.testBit a then rademacher (a + 1) t else 1| *
        ∏ x ∈ s, |if n.testBit x then rademacher (x + 1) t else 1|
      ≤ 1 * 1 := mul_le_mul ha1 ih (Finset.prod_nonneg fun _ _ ↦ abs_nonneg _) zero_le_one
    _ = 1 := one_mul 1

/-- The `m`-vector of Walsh functions `W(t) = [w_0(t), ..., w_{m-1}(t)]ᵀ` (`main.tex:85-88`). -/
def walshVec (m : ℕ) (t : ℝ) : Fin m → ℝ :=
  fun i ↦ walsh i.1 t

@[simp] lemma walshVec_apply (m : ℕ) (t : ℝ) (i : Fin m) :
    walshVec m t i = walsh i.1 t := by rfl

/-- The `i`-th Walsh Fourier coefficient `c_i = ∫₀¹ f(t) w_i(t) dt` (`main.tex:101, 105`). -/
def walshCoeff (f : ℝ → ℝ) (i : ℕ) : ℝ :=
  ∫ t in (0 : ℝ)..1, f t * walsh i t

lemma walshCoeff_def (f : ℝ → ℝ) (i : ℕ) :
    walshCoeff f i = ∫ t in (0 : ℝ)..1, f t * walsh i t := by rfl

/-- The `m`-term Walsh approximation `f_m(t) = ∑_{i=0}^{m-1} c_i w_i(t)` (`main.tex:104`). -/
def walshApprox (m : ℕ) (f : ℝ → ℝ) (t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, walshCoeff f i * walsh i t

lemma walshApprox_def (m : ℕ) (f : ℝ → ℝ) (t : ℝ) :
    walshApprox m f t = ∑ i ∈ Finset.range m, walshCoeff f i * walsh i t := by rfl

/-- The `(i, j)`-th 2D Walsh coefficient `c_{ij} = ∫₀¹ ∫₀¹ k(s, t) w_i(s) w_j(t) dt ds`
(`main.tex:120`). -/
def walshCoeff2D (k : ℝ → ℝ → ℝ) (i j : ℕ) : ℝ :=
  ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, k s t * walsh i s * walsh j t

lemma walshCoeff2D_def (k : ℝ → ℝ → ℝ) (i j : ℕ) :
    walshCoeff2D k i j =
      ∫ s in (0 : ℝ)..1, ∫ t in (0 : ℝ)..1, k s t * walsh i s * walsh j t := by rfl

/-- The `(m, m)`-term 2D Walsh approximation `k_m(s, t) = ∑_{i,j=0}^{m-1} c_{ij} w_i(s) w_j(t)`
(`main.tex:119`). -/
def walshApprox2D (m : ℕ) (k : ℝ → ℝ → ℝ) (s t : ℝ) : ℝ :=
  ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m, walshCoeff2D k i j * walsh i s * walsh j t

lemma walshApprox2D_def (m : ℕ) (k : ℝ → ℝ → ℝ) (s t : ℝ) :
    walshApprox2D m k s t =
      ∑ i ∈ Finset.range m, ∑ j ∈ Finset.range m,
        walshCoeff2D k i j * walsh i s * walsh j t := by rfl

/-! ### Section 3: Block Pulse Functions and Operational Matrices -/

/-- The `i`-th Block Pulse Function `φ_i(t)` of an `m`-set on `[0, 1)` (Definition 3.1,
`main.tex:127-136`): `1` on `[i/m, (i+1)/m)` and `0` elsewhere. -/
def blockPulse (m i : ℕ) (t : ℝ) : ℝ :=
  if (i : ℝ) / (m : ℝ) ≤ t ∧ t < ((i + 1 : ℕ) : ℝ) / (m : ℝ) then 1 else 0

lemma blockPulse_def (m i : ℕ) (t : ℝ) :
    blockPulse m i t =
      if (i : ℝ) / (m : ℝ) ≤ t ∧ t < ((i + 1 : ℕ) : ℝ) / (m : ℝ) then 1 else 0 := by rfl

@[simp] lemma blockPulse_zero_m (i : ℕ) (t : ℝ) : blockPulse 0 i t = 0 := by
  simp [blockPulse_def]

/-- The `m`-vector of Block Pulse Functions `Φ(t) = [φ_0(t), ..., φ_{m-1}(t)]ᵀ`
(`main.tex:138-140`). -/
def bpfVec (m : ℕ) (t : ℝ) : Fin m → ℝ :=
  fun i ↦ blockPulse m i.1 t

@[simp] lemma bpfVec_apply (m : ℕ) (t : ℝ) (i : Fin m) :
    bpfVec m t i = blockPulse m i.1 t := by rfl

/-- The `j`-th subinterval midpoint `η_j = (2j + 1) / (2m) ∈ (j/m, (j+1)/m)`
(`main.tex:175, 220`). -/
def dyadicMidpoint (m j : ℕ) : ℝ :=
  ((2 * j + 1 : ℕ) : ℝ) / (2 * (m : ℝ))

lemma dyadicMidpoint_def (m j : ℕ) :
    dyadicMidpoint m j = ((2 * j + 1 : ℕ) : ℝ) / (2 * (m : ℝ)) := by rfl

lemma dyadicMidpoint_nonneg (m j : ℕ) : 0 ≤ dyadicMidpoint m j := by
  rw [dyadicMidpoint_def]
  positivity

/-- The `j`-th subinterval midpoint as a nonnegative real `ℝ≥0`. -/
def dyadicMidpointNN (m j : ℕ) : ℝ≥0 :=
  ⟨dyadicMidpoint m j, dyadicMidpoint_nonneg m j⟩

@[simp] lemma coe_dyadicMidpointNN (m j : ℕ) :
    (dyadicMidpointNN m j : ℝ) = dyadicMidpoint m j := by rfl

/-- The `m × m` Walsh transformation matrix `T_W = [w_i(η_j)]` evaluated at sample points `η`
(`main.tex:115, 175`). -/
def walshMatrixAt (m : ℕ) (η : Fin m → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ walsh i.1 (η j)

@[simp] lemma walshMatrixAt_apply (m : ℕ) (η : Fin m → ℝ) (i j : Fin m) :
    walshMatrixAt m η i j = walsh i.1 (η j) := by rfl

/-- The canonical `2^k × 2^k` Walsh operational matrix `T_W` evaluated at subinterval midpoints
`η_j = (2j + 1) / (2 · 2^k)` (`main.tex:175, 220`). -/
def walshMatrix (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  walshMatrixAt (2 ^ k) (fun j ↦ dyadicMidpoint (2 ^ k) j.1)

@[simp] lemma walshMatrix_apply (k : ℕ) (i j : Fin (2 ^ k)) :
    walshMatrix k i j = walsh i.1 (dyadicMidpoint (2 ^ k) j.1) := by rfl

/-- The vector `F = [f_0, ..., f_{m-1}]ᵀ` of subinterval integrals `f_j = ∫_{jh}^{(j+1)h} f(s) ds`
(`main.tex:110-114`). -/
def bpfSubintVec (m : ℕ) (f : ℝ → ℝ) : Fin m → ℝ :=
  fun j ↦ ∫ s in ((j.1 : ℝ) / (m : ℝ))..(((j.1 + 1 : ℕ) : ℝ) / (m : ℝ)), f s

@[simp] lemma bpfSubintVec_apply (m : ℕ) (f : ℝ → ℝ) (j : Fin m) :
    bpfSubintVec m f j =
      ∫ s in ((j.1 : ℝ) / (m : ℝ))..(((j.1 + 1 : ℕ) : ℝ) / (m : ℝ)), f s := by rfl

/-- The `m × m` matrix `K = [k_{ij}]` of subinterval double integrals
`k_{ij} = ∫_{ih}^{(i+1)h} ∫_{jh}^{(j+1)h} k(s, t) dt ds` (`main.tex:125`). -/
def bpfSubintMatrix (m : ℕ) (k : ℝ → ℝ → ℝ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    ∫ s in ((i.1 : ℝ) / (m : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (m : ℝ)),
      ∫ t in ((j.1 : ℝ) / (m : ℝ))..(((j.1 + 1 : ℕ) : ℝ) / (m : ℝ)), k s t

@[simp] lemma bpfSubintMatrix_apply (m : ℕ) (k : ℝ → ℝ → ℝ) (i j : Fin m) :
    bpfSubintMatrix m k i j =
      ∫ s in ((i.1 : ℝ) / (m : ℝ))..(((i.1 + 1 : ℕ) : ℝ) / (m : ℝ)),
        ∫ t in ((j.1 : ℝ) / (m : ℝ))..(((j.1 + 1 : ℕ) : ℝ) / (m : ℝ)), k s t := by rfl

/-- The literal BPF integration matrix `P = (1/h) M` printed in Lemma 3.3 (`main.tex:204-206`),
where `h = 1/m` and `M_{ij} = 1` for `i = j`, `2` for `i < j`, and `0` for `i > j`.
Included verbatim to formalize the counterexample in `README.md#formalization-notes`. -/
def bpfIntMatrixPaper (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (m : ℝ) * if i.1 = j.1 then 1 else if i.1 < j.1 then 2 else 0

@[simp] lemma bpfIntMatrixPaper_apply (m : ℕ) (i j : Fin m) :
    bpfIntMatrixPaper m i j =
      (m : ℝ) * if i.1 = j.1 then 1 else if i.1 < j.1 then 2 else 0 := by rfl

/-- The classical repaired BPF operational matrix of integration `P = (h/2) M` (`h = 1/m`),
with `P_{ii} = 1/(2m)`, `P_{ij} = 1/m` for `i < j`, and `P_{ij} = 0` for `i > j`. -/
def bpfIntMatrix (m : ℕ) : Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦ (1 / (2 * (m : ℝ))) * if i.1 = j.1 then 1 else if i.1 < j.1 then 2 else 0

@[simp] lemma bpfIntMatrix_apply (m : ℕ) (i j : Fin m) :
    bpfIntMatrix m i j =
      (1 / (2 * (m : ℝ))) * if i.1 = j.1 then 1 else if i.1 < j.1 then 2 else 0 := by rfl

/-- The literal printed Walsh operational matrix of integration `Λ = (1/m) T_W P_paper T_W`
from Lemma 3.3 (`main.tex:204-206`). -/
def walshIntMatrixPaper (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  ((2 ^ k : ℝ)⁻¹) • (walshMatrix k * bpfIntMatrixPaper (2 ^ k) * walshMatrix k)

lemma walshIntMatrixPaper_def (k : ℕ) :
    walshIntMatrixPaper k =
      ((2 ^ k : ℝ)⁻¹) • (walshMatrix k * bpfIntMatrixPaper (2 ^ k) * walshMatrix k) := by rfl

/-- The repaired Walsh operational matrix of integration `Λ = (1/m) T_W P T_W` (`m = 2^k`)
using the classical BPF integration matrix `P = (h/2) M`. -/
def walshIntMatrix (k : ℕ) : Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  ((2 ^ k : ℝ)⁻¹) • (walshMatrix k * bpfIntMatrix (2 ^ k) * walshMatrix k)

lemma walshIntMatrix_def (k : ℕ) :
    walshIntMatrix k =
      ((2 ^ k : ℝ)⁻¹) • (walshMatrix k * bpfIntMatrix (2 ^ k) * walshMatrix k) := by rfl

/-- The `j`-th dyadic grid point `j / m` as a nonnegative real `ℝ≥0`. -/
def dyadicGridNN (m j : ℕ) : ℝ≥0 :=
  ⟨(j : ℝ) / (m : ℝ), by positivity⟩

@[simp] lemma coe_dyadicGridNN (m j : ℕ) :
    (dyadicGridNN m j : ℝ) = (j : ℝ) / (m : ℝ) := by rfl

/-- The stochastic operational matrix of integration `P_S` for Block Pulse Functions
(Lemma 3.4, `main.tex:218-221`), driven by a process `B : ℝ≥0 → Ω → ℝ`:
`(P_S)_{ij} = 0` for `j < i`, `B((2i+1)h/2) - B(ih)` for `j = i`, and
`B((i+1)h) - B(ih)` for `j > i`. -/
def bpfStochIntMatrix {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω) :
    Matrix (Fin m) (Fin m) ℝ :=
  Matrix.of fun i j ↦
    if j.1 < i.1 then 0
    else if i.1 = j.1 then
      B (dyadicMidpointNN m i.1) ω - B (dyadicGridNN m i.1) ω
    else
      B (dyadicGridNN m (i.1 + 1)) ω - B (dyadicGridNN m i.1) ω

@[simp] lemma bpfStochIntMatrix_apply {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (m : ℕ) (ω : Ω)
    (i j : Fin m) :
    bpfStochIntMatrix B m ω i j =
      if j.1 < i.1 then 0
      else if i.1 = j.1 then
        B (dyadicMidpointNN m i.1) ω - B (dyadicGridNN m i.1) ω
      else
        B (dyadicGridNN m (i.1 + 1)) ω - B (dyadicGridNN m i.1) ω := by rfl

/-- The Walsh stochastic operational matrix of integration `Λ_S = (1/m) T_W P_S T_W`
(Lemma 3.4, `main.tex:218`). -/
def walshStochIntMatrix {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    Matrix (Fin (2 ^ k)) (Fin (2 ^ k)) ℝ :=
  ((2 ^ k : ℝ)⁻¹) • (walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * walshMatrix k)

lemma walshStochIntMatrix_def {Ω : Type*} (B : ℝ≥0 → Ω → ℝ) (k : ℕ) (ω : Ω) :
    walshStochIntMatrix B k ω =
      ((2 ^ k : ℝ)⁻¹) • (walshMatrix k * bpfStochIntMatrix B (2 ^ k) ω * walshMatrix k) := by rfl

/-! ### Sections 4–5: Linear SVFIE and `L²(P)` Norm -/

/-- The mean-square norm `‖X‖₂ = (E[|X|²])^(1/2)` defined at the beginning of Section 5
(`main.tex:286`). -/
def l2Norm {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) : ℝ :=
  Real.sqrt (∫ ω, (X ω) ^ 2 ∂P)

lemma l2Norm_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    l2Norm P X = Real.sqrt (∫ ω, (X ω) ^ 2 ∂P) := by rfl

lemma l2Norm_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    0 ≤ l2Norm P X :=
  Real.sqrt_nonneg _

lemma l2Norm_sq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (X : Ω → ℝ) :
    (l2Norm P X) ^ 2 = ∫ ω, (X ω) ^ 2 ∂P :=
  Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)

/-- A stochastic process `x : ℝ → Ω → ℝ` solves the linear stochastic Volterra–Fredholm
integral equation (LSVFIE) (Equation (6), `main.tex:232-234`) driven by a
filtered Brownian motion `B` on `[0, 1)` when, for every `t ∈ [0, 1)`, `P`-almost surely:
`x(t) = f(t) + ∫₀¹ k(s, t) x(s) ds + ∫₀ᵗ k₁(s, t) x(s) ds + ∫₀ᵗ k₂(s, t) x(s) dB(s)`,
where the stochastic integral is the canonical Brownian Itô integral `hB.itoIntegral`. -/
def IsSVFIESolution {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (f : ℝ → Ω → ℝ) (k k₁ k₂ : ℝ → ℝ → Ω → ℝ) (x : ℝ → Ω → ℝ) : Prop :=
  ∀ t : ℝ, (ht : t ∈ Set.Ico (0 : ℝ) 1) →
    ∀ᵐ ω ∂P,
      x t ω = f t ω
        + (∫ s in (0 : ℝ)..1, k s t ω * x s ω)
        + (∫ s in (0 : ℝ)..t, k₁ s t ω * x s ω)
        + hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω') ⟨t, ht.1⟩ ω

lemma isSVFIESolution_def {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P)
    (f : ℝ → Ω → ℝ) (k k₁ k₂ : ℝ → ℝ → Ω → ℝ) (x : ℝ → Ω → ℝ) :
    IsSVFIESolution hB f k k₁ k₂ x ↔
      ∀ t : ℝ, (ht : t ∈ Set.Ico (0 : ℝ) 1) →
        ∀ᵐ ω ∂P,
          x t ω = f t ω
            + (∫ s in (0 : ℝ)..1, k s t ω * x s ω)
            + (∫ s in (0 : ℝ)..t, k₁ s t ω * x s ω)
            + hB.itoIntegral (fun (s : ℝ≥0) ω' ↦ k₂ (s : ℝ) t ω' * x (s : ℝ) ω')
              ⟨t, ht.1⟩ ω := by exact Iff.rfl

/-- Pathwise `m`-term Walsh approximation of a stochastic process `f : ℝ → Ω → ℝ`. -/
def walshApproxProc {Ω : Type*} (m : ℕ) (f : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) : ℝ :=
  walshApprox m (fun s ↦ f s ω) t

@[simp] lemma walshApproxProc_apply {Ω : Type*} (m : ℕ) (f : ℝ → Ω → ℝ) (t : ℝ) (ω : Ω) :
    walshApproxProc m f t ω = walshApprox m (fun s ↦ f s ω) t := by rfl

/-- Pathwise `(m, m)`-term 2D Walsh approximation of a stochastic kernel `k : ℝ → ℝ → Ω → ℝ`. -/
def walshApprox2DProc {Ω : Type*} (m : ℕ) (k : ℝ → ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) : ℝ :=
  walshApprox2D m (fun u v ↦ k u v ω) s t

@[simp] lemma walshApprox2DProc_apply {Ω : Type*} (m : ℕ) (k : ℝ → ℝ → Ω → ℝ) (s t : ℝ) (ω : Ω) :
    walshApprox2DProc m k s t ω = walshApprox2D m (fun u v ↦ k u v ω) s t := by rfl

end Papers.arxiv_2305_16678

end
