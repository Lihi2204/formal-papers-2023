module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Etienne Granet, "Wavelet representation of
   hardcore bosons", arXiv:2303.17494 (v1), https://arxiv.org/abs/2303.17494, DOI:
   https://doi.org/10.1088/1742-5468/ad082c. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Real.Sign
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Normed.Operator.ContinuousLinearMap

/-!
# Definitions and Canonical Carriers for Wavelet Representation of Hardcore Bosons

Core mathematical objects and shared definitions for Etienne Granet, *"Wavelet representation of
hardcore bosons"*, `arXiv:2303.17494v1` (J. Stat. Mech. 2023, 123102):

1. **Quantized ring and box momentum lattices** (§2.1–§2.2): antiperiodic even-`N` ring momenta
   `ringMomentum L m = 2π (m + 1/2) / L` (`K`), periodic odd-`N` ring momenta
   `ringMomentumOdd L m = 2π m / L`, box momenta `boxMomentum L n m = 2π n m / L` (`K_box`), and
   disjointness `ringMomentum_ne_boxMomentum` (`K ∩ K_box = ∅`).
2. **Wavelet mode index space** (§2.2): `WaveletMode n` (`K_⊗`), equipped with its canonical
   box-first lexicographic `LinearOrder` (`box : Fin n`, then `freq : ℤ`), 1-based `boxIndex`,
   mode momentum `modeMomentum`, open/closed box intervals `boxIoo` / `boxIcc`, and the Hilbert
   spaces `WaveletSpace n = ℓ²(WaveletMode n, ℂ)` and `RingSpace = ℓ²(ℤ, ℂ)`.
3. **Many-body hardcore-boson wavefunctions and Fock inner product** (§2.1–§2.2): Girardeau sign
   factor `girardeauSign`, ring eigenstate wavefunctions `eigenstateWave`, eigenstate energy
   `eigenstateEnergy`, wavelet basis wavefunctions `waveletStateWave`, and the symmetric bosonic
   `N`-particle Fock inner product `bosonInner`.
4. **Overlap, Green's, interaction, and hydrodynamic kernels** (§3 & §5): single-particle overlap
   `overlapKernel` (`φ(λ, ᾱ)`), free Green's kernel `freeGreen` (`G_t(ᾱ, β̄)`), box potential
   operator `boxPotentialOp`, interaction kernel `interactionKernel` (`U_t(ᾱ, β̄)`), signed
   modulo-`n` delta `tildeDelta` (`δ̃_j`), discrete derivative `discreteDeriv` (`∂_{i,j}`), and
   hydrodynamic Green's approximation `hydroGreen` (`G_t^{hydro}`).

## Main declarations

* `Papers.arxiv_2303_17494.ringMomentum`, `Papers.arxiv_2303_17494.ringMomentumOdd`,
  `Papers.arxiv_2303_17494.boxMomentum`, `Papers.arxiv_2303_17494.ringMomentum_ne_boxMomentum`.
* `Papers.arxiv_2303_17494.WaveletMode`, `Papers.arxiv_2303_17494.boxIndex`,
  `Papers.arxiv_2303_17494.modeMomentum`, `Papers.arxiv_2303_17494.shiftWaveletMode`,
  `Papers.arxiv_2303_17494.boxIoo`, `Papers.arxiv_2303_17494.boxIcc`,
  `Papers.arxiv_2303_17494.WaveletSpace`, `Papers.arxiv_2303_17494.RingSpace`.
* `Papers.arxiv_2303_17494.girardeauSign`, `Papers.arxiv_2303_17494.eigenstateWave`,
  `Papers.arxiv_2303_17494.eigenstateEnergy`, `Papers.arxiv_2303_17494.waveletStateWave`,
  `Papers.arxiv_2303_17494.bosonInner`.
* `Papers.arxiv_2303_17494.overlapKernel`, `Papers.arxiv_2303_17494.freeGreen`,
  `Papers.arxiv_2303_17494.boxPotentialOp`, `Papers.arxiv_2303_17494.interactionKernel`.
* `Papers.arxiv_2303_17494.tildeDelta`, `Papers.arxiv_2303_17494.discreteDeriv`,
  `Papers.arxiv_2303_17494.hydroGreen`, `Papers.arxiv_2303_17494.boxSpacing`.

## Source correspondence

In `main.tex` (`arXiv:2303.17494v1`):
* `\label{kbar}` (L222) and L226: `ringMomentum`, `ringMomentumSet`, `ringMomentumOdd`.
* `\label{chi}` (L234) and L238: `girardeauSign`, `eigenstateWave`, `eigenstateEnergy`.
* `\label{k}` (L249) and L259: `boxMomentum`, `boxMomentumSet`, `WaveletMode`.
* `\label{chiwavelet}` (L263): `waveletStateWave`, `bosonInner`.
* `\label{overlap}` (L410), `\label{eith}` (L479), `\label{utalphabeta}` (L487):
  `overlapKernel`, `freeGreen`, `interactionKernel`.
* `\label{hydro}` (L742), `\label{hydrodynamicG}` (L795–L808),
  `\label{derivdetal}`: `boxSpacing`, `tildeDelta`, `discreteDeriv`, `hydroGreen`.

## Formalization Notes

None in definitions; statement discrepancies in downstream theorems are documented in
`README.md#formalization-notes`
and their respective section modules.
-/

public section

noncomputable section

open Complex MeasureTheory Set
open scoped Real Topology

namespace Papers.arxiv_2303_17494

/-! ### 1. Ring and Box Momentum Lattices (§2.1–§2.2) -/

/-- Quantized momentum `2π (m + 1/2) / L` in the antiperiodic sector (`N` even) on `[0, L]`. -/
def ringMomentum (L : ℝ) (m : ℤ) : ℝ :=
  2 * Real.pi * ((m : ℝ) + 1 / 2) / L

theorem ringMomentum_def (L : ℝ) (m : ℤ) :
    ringMomentum L m = 2 * Real.pi * ((m : ℝ) + 1 / 2) / L := by rfl

@[simp, grind =]
theorem ringMomentum_apply (L : ℝ) (m : ℤ) :
    ringMomentum L m = 2 * Real.pi * ((m : ℝ) + 1 / 2) / L := by rfl

/-- The set `K = {2π (m + 1/2) / L | m ∈ ℤ}` of quantized ring momenta for even `N`. -/
def ringMomentumSet (L : ℝ) : Set ℝ :=
  Set.range (ringMomentum L)

@[simp, grind =]
theorem mem_ringMomentumSet_iff {L : ℝ} {lam : ℝ} :
    lam ∈ ringMomentumSet L ↔ ∃ m : ℤ, ringMomentum L m = lam := by rfl

/-- Quantized momentum `2π m / L` in the periodic sector (`N` odd) on `[0, L]`. -/
def ringMomentumOdd (L : ℝ) (m : ℤ) : ℝ :=
  2 * Real.pi * (m : ℝ) / L

theorem ringMomentumOdd_def (L : ℝ) (m : ℤ) :
    ringMomentumOdd L m = 2 * Real.pi * (m : ℝ) / L := by rfl

@[simp, grind =]
theorem ringMomentumOdd_apply (L : ℝ) (m : ℤ) :
    ringMomentumOdd L m = 2 * Real.pi * (m : ℝ) / L := by rfl

/-- Quantized momentum `2π n m / L` inside each box of length `L / n`. -/
def boxMomentum (L : ℝ) (n : ℕ) (m : ℤ) : ℝ :=
  2 * Real.pi * (n : ℝ) * (m : ℝ) / L

theorem boxMomentum_def (L : ℝ) (n : ℕ) (m : ℤ) :
    boxMomentum L n m = 2 * Real.pi * (n : ℝ) * (m : ℝ) / L := by rfl

@[simp, grind =]
theorem boxMomentum_apply (L : ℝ) (n : ℕ) (m : ℤ) :
    boxMomentum L n m = 2 * Real.pi * (n : ℝ) * (m : ℝ) / L := by rfl

/-- The set `K_box = {2π n m / L | m ∈ ℤ}` of quantized box momenta. -/
def boxMomentumSet (L : ℝ) (n : ℕ) : Set ℝ :=
  Set.range (boxMomentum L n)

@[simp, grind =]
theorem mem_boxMomentumSet_iff {L : ℝ} {n : ℕ} {α : ℝ} :
    α ∈ boxMomentumSet L n ↔ ∃ m : ℤ, boxMomentum L n m = α := by rfl

/-- Inverse box length `κ = n / L` (so the box momentum spacing is `2π κ`). -/
def boxSpacing (L : ℝ) (n : ℕ) : ℝ :=
  (n : ℝ) / L

theorem boxSpacing_def (L : ℝ) (n : ℕ) :
    boxSpacing L n = (n : ℝ) / L := by rfl

@[simp, grind =]
theorem boxSpacing_apply (L : ℝ) (n : ℕ) :
    boxSpacing L n = (n : ℝ) / L := by rfl

/-- Every ring momentum in `K` (`2π (m + 1/2) / L`) is strictly distinct from every box momentum in
`K_box` (`2π n m' / L`) whenever `L ≠ 0`, preventing zero denominators in the overlap kernel. -/
theorem ringMomentum_ne_boxMomentum {L : ℝ} (hL : L ≠ 0) (n : ℕ) (m m' : ℤ) :
    ringMomentum L m ≠ boxMomentum L n m' := by
  intro heq
  rw [ringMomentum_apply, boxMomentum_apply] at heq
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hL, hpi] at heq
  have h2 : ((2 * m + 1 : ℤ) : ℝ) = ((2 * ((n : ℤ) * m') : ℤ) : ℝ) := by
    push_cast
    linarith
  have hz : 2 * m + 1 = 2 * ((n : ℤ) * m') := Int.cast_injective h2
  omega

/-- Injectivity of `ringMomentum L` for `L ≠ 0`. -/
theorem ringMomentum_injective {L : ℝ} (hL : L ≠ 0) :
    Function.Injective (ringMomentum L) := by
  intro m₁ m₂ h
  rw [ringMomentum_apply, ringMomentum_apply] at h
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  field_simp [hL, hpi] at h
  have hr : (m₁ : ℝ) = (m₂ : ℝ) := by linarith
  exact Int.cast_injective hr

/-- Injectivity of `boxMomentum L n` when `L ≠ 0` and `n ≠ 0`. -/
theorem boxMomentum_injective {L : ℝ} (hL : L ≠ 0) {n : ℕ} (hn : n ≠ 0) :
    Function.Injective (boxMomentum L n) := by
  intro m₁ m₂ h
  rw [boxMomentum_apply, boxMomentum_apply] at h
  have hpi : (Real.pi : ℝ) ≠ 0 := Real.pi_ne_zero
  have hnR : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  field_simp [hL, hpi, hnR] at h
  exact Int.cast_injective h

/-! ### 2. Wavelet Mode Space `K_⊗` and Box Geometry (§2.2) -/

/-- A wavelet mode `(α, b) ∈ K_⊗` in an `n`-box decomposition of `[0, L]`, storing the box index
`box : Fin n` (corresponding to 1-based box `b = box.val + 1 ∈ {1, ..., n}`) and integer momentum
quantum number `freq : ℤ` (corresponding to momentum `α = 2π n freq / L ∈ K_box`). -/
@[ext]
structure WaveletMode (n : ℕ) where
  /-- Zero-based box index in `Fin n` (1-based box index is `box.val + 1`). -/
  box : Fin n
  /-- Integer momentum index `m ∈ ℤ` giving box momentum `2π n m / L`. -/
  freq : ℤ
  deriving DecidableEq

/-- Canonical equivalence between `WaveletMode n` and `Fin n ×ₗ ℤ` (ordered lexicographically
first by box index `0 ≤ ... ≤ n - 1`, then by momentum index `freq ∈ ℤ`). -/
def waveletModeEquivLex (n : ℕ) : WaveletMode n ≃ (Fin n ×ₗ ℤ) where
  toFun w := toLex (w.box, w.freq)
  invFun p := ⟨(ofLex p).1, (ofLex p).2⟩
  left_inv w := by cases w; rfl
  right_inv p := by rfl

instance instCountableWaveletMode (n : ℕ) : Countable (WaveletMode n) :=
  Function.Injective.countable (f := fun w : WaveletMode n ↦ (w.box, w.freq))
    fun u w h ↦ by cases u; cases w; cases h; rfl

@[instance_reducible]
def waveletModeLinearOrder (n : ℕ) : LinearOrder (WaveletMode n) :=
  LinearOrder.lift' (waveletModeEquivLex n) (waveletModeEquivLex n).injective

attribute [instance] waveletModeLinearOrder

@[simp]
theorem WaveletMode.lt_iff {n : ℕ} (u w : WaveletMode n) :
    u < w ↔ u.box < w.box ∨ (u.box = w.box ∧ u.freq < w.freq) :=
  Prod.Lex.lt_iff

@[simp]
theorem WaveletMode.le_iff {n : ℕ} (u w : WaveletMode n) :
    u ≤ w ↔ u.box < w.box ∨ (u.box = w.box ∧ u.freq ≤ w.freq) :=
  Prod.Lex.le_iff

/-- The 1-based box index `b(ᾱ) ∈ {1, ..., n}` of a wavelet mode `ᾱ ∈ K_⊗`. -/
def boxIndex {n : ℕ} (w : WaveletMode n) : ℕ :=
  w.box.val + 1

theorem boxIndex_def {n : ℕ} (w : WaveletMode n) :
    boxIndex w = w.box.val + 1 := by rfl

@[simp, grind =]
theorem boxIndex_apply {n : ℕ} (w : WaveletMode n) :
    boxIndex w = w.box.val + 1 := by rfl

theorem boxIndex_pos {n : ℕ} (w : WaveletMode n) : 1 ≤ boxIndex w :=
  Nat.succ_le_succ (Nat.zero_le _)

theorem boxIndex_le {n : ℕ} (w : WaveletMode n) : boxIndex w ≤ n :=
  Nat.succ_le_of_lt w.box.isLt

/-- Physical box momentum `α = 2π n m / L ∈ K_box` of a wavelet mode `w ∈ K_⊗`. -/
def modeMomentum (L : ℝ) {n : ℕ} (w : WaveletMode n) : ℝ :=
  boxMomentum L n w.freq

theorem modeMomentum_def (L : ℝ) {n : ℕ} (w : WaveletMode n) :
    modeMomentum L w = boxMomentum L n w.freq := by rfl

@[simp, grind =]
theorem modeMomentum_apply (L : ℝ) {n : ℕ} (w : WaveletMode n) :
    modeMomentum L w = boxMomentum L n w.freq := by rfl

/-- Shifting a wavelet mode `β̄ ∈ K_⊗` in momentum by `2π κ δ` (`δ ∈ ℤ`) within the same box,
written `β̄ + 2π κ δ` in §5.4.2–§5.4.3. -/
def shiftWaveletMode {n : ℕ} (w : WaveletMode n) (δ : ℤ) : WaveletMode n :=
  ⟨w.box, w.freq + δ⟩

theorem shiftWaveletMode_def {n : ℕ} (w : WaveletMode n) (δ : ℤ) :
    shiftWaveletMode w δ = ⟨w.box, w.freq + δ⟩ := by rfl

@[simp, grind =]
theorem shiftWaveletMode_box {n : ℕ} (w : WaveletMode n) (δ : ℤ) :
    (shiftWaveletMode w δ).box = w.box := by rfl

@[simp, grind =]
theorem shiftWaveletMode_freq {n : ℕ} (w : WaveletMode n) (δ : ℤ) :
    (shiftWaveletMode w δ).freq = w.freq + δ := by rfl

/-- Shifting a wavelet mode by `δ ∈ ℤ` adds `2π κ δ` to its physical momentum. -/
theorem modeMomentum_shiftWaveletMode (L : ℝ) {n : ℕ} (w : WaveletMode n) (δ : ℤ) :
    modeMomentum L (shiftWaveletMode w δ) =
      modeMomentum L w + 2 * Real.pi * boxSpacing L n * (δ : ℝ) := by
  simp only [modeMomentum_apply, shiftWaveletMode_freq, boxMomentum_apply, boxSpacing_apply]
  push_cast
  ring

/-- Open spatial interval `((b - 1) L / n, b L / n)` of box `b : Fin n`. -/
def boxIoo (L : ℝ) {n : ℕ} (b : Fin n) : Set ℝ :=
  Set.Ioo ((b.val : ℝ) * L / (n : ℝ)) (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ))

theorem boxIoo_def (L : ℝ) {n : ℕ} (b : Fin n) :
    boxIoo L b = Set.Ioo ((b.val : ℝ) * L / (n : ℝ)) (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_boxIoo_iff {L : ℝ} {n : ℕ} {b : Fin n} {x : ℝ} :
    x ∈ boxIoo L b ↔
      (b.val : ℝ) * L / (n : ℝ) < x ∧ x < ((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ) := by rfl

/-- Closed spatial interval `[(b - 1) L / n, b L / n]` of box `b : Fin n`. -/
def boxIcc (L : ℝ) {n : ℕ} (b : Fin n) : Set ℝ :=
  Set.Icc ((b.val : ℝ) * L / (n : ℝ)) (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ))

theorem boxIcc_def (L : ℝ) {n : ℕ} (b : Fin n) :
    boxIcc L b = Set.Icc ((b.val : ℝ) * L / (n : ℝ)) (((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ)) := by
  rfl

@[simp, grind =]
theorem mem_boxIcc_iff {L : ℝ} {n : ℕ} {b : Fin n} {x : ℝ} :
    x ∈ boxIcc L b ↔
      (b.val : ℝ) * L / (n : ℝ) ≤ x ∧ x ≤ ((b.val + 1 : ℕ) : ℝ) * L / (n : ℝ) := by rfl

/-- Single-particle wavelet Hilbert space `ℓ²(K_⊗, ℂ)`. -/
abbrev WaveletSpace (n : ℕ) : Type :=
  lp (fun _ : WaveletMode n ↦ ℂ) 2

/-- Single-particle ring-momentum Hilbert space `ℓ²(ℤ, ℂ)`. -/
abbrev RingSpace : Type :=
  lp (fun _ : ℤ ↦ ℂ) 2

/-! ### 3. Hardcore-Boson Eigenstate and Wavelet Wavefunctions (§2.1–§2.2) -/

/-- Girardeau sign factor `∏_{i < j} sgn(x_i - x_j)` mapping antisymmetric free-fermion Slater
determinants to symmetric hardcore-boson wavefunctions. -/
def girardeauSign {N : ℕ} (x : Fin N → ℝ) : ℝ :=
  ∏ p : {p : Fin N × Fin N // p.1 < p.2}, Real.sign (x p.1.1 - x p.1.2)

theorem girardeauSign_def {N : ℕ} (x : Fin N → ℝ) :
    girardeauSign x =
      ∏ p : {p : Fin N × Fin N // p.1 < p.2}, Real.sign (x p.1.1 - x p.1.2) := by rfl

/-- Normalized `N`-particle hardcore-boson ring eigenstate wavefunction `χ(x_1, ..., x_N)`
(`Eq. 234`), parameterized by `lam : Fin N → ℝ` (`λ_1 < ... < λ_N`). -/
def eigenstateWave (L : ℝ) {N : ℕ} (lam : Fin N → ℝ) (x : Fin N → ℝ) : ℂ :=
  ((1 / ((N.factorial : ℝ) * L ^ ((N : ℝ) / 2)) : ℝ) : ℂ) *
    (∑ σ : Equiv.Perm (Fin N),
      ((Equiv.Perm.sign σ : ℤ) : ℂ) *
        Complex.exp (Complex.I * ∑ j : Fin N, ((x j * lam (σ j) : ℝ) : ℂ))) *
    ((girardeauSign x : ℝ) : ℂ)

theorem eigenstateWave_def (L : ℝ) {N : ℕ} (lam : Fin N → ℝ) (x : Fin N → ℝ) :
    eigenstateWave L lam x =
      ((1 / ((N.factorial : ℝ) * L ^ ((N : ℝ) / 2)) : ℝ) : ℂ) *
        (∑ σ : Equiv.Perm (Fin N),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp (Complex.I * ∑ j : Fin N, ((x j * lam (σ j) : ℝ) : ℂ))) *
        ((girardeauSign x : ℝ) : ℂ) := by rfl

/-- Energy `E(λ) = ∑_{j=1}^N λ_j^2` of the `N`-particle hardcore-boson eigenstate `|λ⟩`. -/
def eigenstateEnergy {N : ℕ} (lam : Fin N → ℝ) : ℝ :=
  ∑ j : Fin N, (lam j) ^ 2

@[simp, grind =]
theorem eigenstateEnergy_apply {N : ℕ} (lam : Fin N → ℝ) :
    eigenstateEnergy lam = ∑ j : Fin N, (lam j) ^ 2 := by rfl

/-- Number of particles `N_b` in box `b : Fin n` for a wavelet tuple
`ᾱ : Fin N → WaveletMode n`. -/
def boxParticleCount {n N : ℕ} (α : Fin N → WaveletMode n) (b : Fin n) : ℕ :=
  (Finset.univ.filter fun j : Fin N ↦ (α j).box = b).card

theorem boxParticleCount_def {n N : ℕ} (α : Fin N → WaveletMode n) (b : Fin n) :
    boxParticleCount α b = (Finset.univ.filter fun j : Fin N ↦ (α j).box = b).card := by rfl

@[simp, grind =]
theorem sum_boxParticleCount {n N : ℕ} (α : Fin N → WaveletMode n) :
    ∑ b : Fin n, boxParticleCount α b = N := by
  simpa [boxParticleCount] using
    (Finset.card_eq_sum_card_fiberwise
      (s := (Finset.univ : Finset (Fin N))) (t := (Finset.univ : Finset (Fin n)))
      (f := fun j ↦ (α j).box) (fun _ _ ↦ Finset.mem_univ _)).symm

/-- Subgroup predicate for permutations `σ : Equiv.Perm (Fin N)` preserving the box assignment of
every particle index (`σ ∈ S_{N_1} × ... × S_{N_n}`). -/
def IsBoxPreservingPerm {n N : ℕ} (α : Fin N → WaveletMode n) (σ : Equiv.Perm (Fin N)) : Prop :=
  ∀ j : Fin N, (α (σ j)).box = (α j).box

@[simp, grind =]
theorem isBoxPreservingPerm_iff {n N : ℕ} {α : Fin N → WaveletMode n} {σ : Equiv.Perm (Fin N)} :
    IsBoxPreservingPerm α σ ↔ ∀ j : Fin N, (α (σ j)).box = (α j).box :=
  Iff.rfl

instance instDecidablePredIsBoxPreservingPerm {n N : ℕ} (α : Fin N → WaveletMode n) :
    DecidablePred (IsBoxPreservingPerm α) := fun σ ↦
  decidable_of_iff (∀ j : Fin N, (α (σ j)).box = (α j).box) isBoxPreservingPerm_iff.symm

/-- Within-box Girardeau sign product `∏_{b=1}^n ∏_{i < j in box b} sgn(x_i - x_j)` appearing in
the explicit wavelet wavefunction (`Eq. 263`). -/
def boxGirardeauSign {n N : ℕ} (α : Fin N → WaveletMode n) (x : Fin N → ℝ) : ℝ :=
  ∏ p : {q : Fin N × Fin N // q.1 < q.2 ∧ (α q.1).box = (α q.2).box},
    Real.sign (x p.val.1 - x p.val.2)

theorem boxGirardeauSign_def {n N : ℕ} (α : Fin N → WaveletMode n) (x : Fin N → ℝ) :
    boxGirardeauSign α x =
      ∏ p : {q : Fin N × Fin N // q.1 < q.2 ∧ (α q.1).box = (α q.2).box},
        Real.sign (x p.val.1 - x p.val.2) := by rfl

/-- Wavelet state wavefunction `χ(x_1, ..., x_N)` (`Eq. 263`) for an ordered
wavelet configuration `ᾱ : Fin N → WaveletMode n`: localized on `x_j ∈ ((b_j - 1)L/n, b_j L/n)`,
antisymmetrized times `sgn(x_i - x_j)` over `S_{N_1} × ... × S_{N_n}`, with prefactor
`n^{N/2} / (L^{N/2} ∏_{b=1}^n N_b!)`. -/
def waveletStateWave (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n) (x : Fin N → ℝ) : ℂ := by
  classical
  exact if ∀ j : Fin N, x j ∈ boxIoo L (α j).box then
    ((((n : ℝ) ^ ((N : ℝ) / 2) /
        (L ^ ((N : ℝ) / 2) * ∏ b : Fin n, ((boxParticleCount α b).factorial : ℝ)) : ℝ) : ℂ)) *
      (∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α),
        ((Equiv.Perm.sign σ : ℤ) : ℂ) *
          Complex.exp
            (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ))) *
      ((boxGirardeauSign α x : ℝ) : ℂ)
  else 0

theorem waveletStateWave_of_not_mem (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n)
    {x : Fin N → ℝ} (hx : ¬ ∀ j : Fin N, x j ∈ boxIoo L (α j).box) :
    waveletStateWave L α x = 0 := by
  unfold waveletStateWave
  split_ifs
  rfl

theorem waveletStateWave_of_mem (L : ℝ) {n N : ℕ} (α : Fin N → WaveletMode n)
    {x : Fin N → ℝ} (hx : ∀ j : Fin N, x j ∈ boxIoo L (α j).box) :
    waveletStateWave L α x =
      ((((n : ℝ) ^ ((N : ℝ) / 2) /
          (L ^ ((N : ℝ) / 2) * ∏ b : Fin n, ((boxParticleCount α b).factorial : ℝ)) : ℝ) : ℂ)) *
        (∑ σ ∈ Finset.univ.filter (IsBoxPreservingPerm α),
          ((Equiv.Perm.sign σ : ℤ) : ℂ) *
            Complex.exp
              (Complex.I * ∑ j : Fin N, ((x j * modeMomentum L (α (σ j)) : ℝ) : ℂ))) *
        ((boxGirardeauSign α x : ℝ) : ℂ) := by
  unfold waveletStateWave
  split_ifs
  rfl

/-- Canonical `N`-boson Fock inner product on `[0, L]^N` induced by the CCR contraction
`⟨0| φ(x_1)...φ(x_N) φ†(x'_1)...φ†(x'_N) |0⟩ = ∑_{κ ∈ S_N} ∏_{j=1}^N δ(x'_j - x_{κ j})`
(`main.tex` L423–L426). -/
def bosonInner (L : ℝ) {N : ℕ} (f g : (Fin N → ℝ) → ℂ) : ℂ :=
  ∑ κ : Equiv.Perm (Fin N),
    ∫ x in Set.pi Set.univ (fun _ : Fin N ↦ Set.Ioc 0 L),
      starRingEnd ℂ (f (fun j ↦ x (κ j))) * g x

theorem bosonInner_def (L : ℝ) {N : ℕ} (f g : (Fin N → ℝ) → ℂ) :
    bosonInner L f g =
      ∑ κ : Equiv.Perm (Fin N),
        ∫ x in Set.pi Set.univ (fun _ : Fin N ↦ Set.Ioc 0 L),
          starRingEnd ℂ (f (fun j ↦ x (κ j))) * g x := by rfl

/-! ### 4. Overlap, Green's, and Interaction Kernels (§3) -/

/-- Single-particle overlap `φ(λ, ᾱ)` (`Eq. 410`, Lemma 1 `\label{overlap}`):
`φ(λ, ᾱ) = (i √n / L) * ((1 - exp(i L λ / n)) / (λ - α)) * exp(-i L (b(ᾱ) / n) λ)`. -/
def overlapKernel (L : ℝ) {n : ℕ} (lam : ℝ) (w : WaveletMode n) : ℂ :=
  (Complex.I * Real.sqrt n / L) *
    ((1 - Complex.exp (Complex.I * L * lam / n)) / (lam - modeMomentum L w)) *
    Complex.exp (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam)

theorem overlapKernel_def (L : ℝ) {n : ℕ} (lam : ℝ) (w : WaveletMode n) :
    overlapKernel L lam w =
      (Complex.I * Real.sqrt n / L) *
        ((1 - Complex.exp (Complex.I * L * lam / n)) / (lam - modeMomentum L w)) *
        Complex.exp (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam) := by rfl

@[simp, grind =]
theorem overlapKernel_apply (L : ℝ) {n : ℕ} (lam : ℝ) (w : WaveletMode n) :
    overlapKernel L lam w =
      (Complex.I * Real.sqrt n / L) *
        ((1 - Complex.exp (Complex.I * L * lam / n)) / (lam - modeMomentum L w)) *
        Complex.exp (-Complex.I * L * ((boxIndex w : ℝ) / n) * lam) := by rfl

/-- Free wavelet Green's function `G_t(ᾱ, β̄) = ∑_{λ ∈ K} φ(λ, ᾱ)^* φ(λ, β̄) e^{-i t λ^2}`
(`Eq. 479` and `Eq. 535`). -/
def freeGreen (L : ℝ) {n : ℕ} (t : ℝ) (u w : WaveletMode n) : ℂ :=
  ∑' m : ℤ,
    starRingEnd ℂ (overlapKernel L (ringMomentum L m) u) *
      overlapKernel L (ringMomentum L m) w *
      Complex.exp (-Complex.I * t * ((ringMomentum L m : ℂ) ^ 2))

theorem freeGreen_def (L : ℝ) {n : ℕ} (t : ℝ) (u w : WaveletMode n) :
    freeGreen L t u w =
      ∑' m : ℤ,
        starRingEnd ℂ (overlapKernel L (ringMomentum L m) u) *
          overlapKernel L (ringMomentum L m) w *
          Complex.exp (-Complex.I * t * ((ringMomentum L m : ℂ) ^ 2)) := by rfl

/-- Orthogonal projection operator onto wavelet modes localized in box `b : Fin n`. -/
def boxProjOp {n : ℕ} (b : Fin n) : WaveletSpace n →L[ℂ] WaveletSpace n :=
  LinearMap.mkContinuous
    { toFun := fun ψ ↦
        ⟨fun w ↦ if w.box = b then ψ w else 0,
          ψ.2.mono' fun w ↦ by split_ifs <;> simp [norm_nonneg]⟩
      map_add' := fun φ ψ ↦ by
        ext w
        change (if w.box = b then φ w + ψ w else 0) =
          (if w.box = b then φ w else 0) + (if w.box = b then ψ w else 0)
        split_ifs <;> simp
      map_smul' := fun c ψ ↦ by
        ext w
        change (if w.box = b then c • ψ w else 0) = c • (if w.box = b then ψ w else 0)
        split_ifs <;> simp }
    1 (fun ψ ↦ by
      rw [one_mul]
      exact lp.norm_mono (by norm_num) fun w ↦ by
        change ‖if w.box = b then ψ w else 0‖ ≤ ‖ψ w‖
        split_ifs <;> simp [norm_nonneg])

@[simp, grind =]
theorem boxProjOp_apply_apply {n : ℕ} (b : Fin n) (ψ : WaveletSpace n) (w : WaveletMode n) :
    boxProjOp b ψ w = if w.box = b then ψ w else 0 := by rfl

/-- Bounded diagonal multiplication operator `V(t)` on `ℓ²(K_⊗, ℂ)` assigning real potential
`v_b(t)` to every wavelet mode localized in box `b`. -/
def boxPotentialOp {n : ℕ} (v : ℝ → Fin n → ℝ) (t : ℝ) :
    WaveletSpace n →L[ℂ] WaveletSpace n :=
  ∑ b : Fin n, (v t b : ℂ) • boxProjOp b

theorem boxPotentialOp_def {n : ℕ} (v : ℝ → Fin n → ℝ) (t : ℝ) :
    boxPotentialOp v t = ∑ b : Fin n, (v t b : ℂ) • boxProjOp b := by rfl

@[simp, grind =]
theorem boxPotentialOp_apply_apply {n : ℕ} (v : ℝ → Fin n → ℝ) (t : ℝ)
    (ψ : WaveletSpace n) (w : WaveletMode n) :
    boxPotentialOp v t ψ w = (v t w.box : ℂ) * ψ w := by
  have hsum :
      ((∑ b : Fin n, (v t b : ℂ) • boxProjOp b) ψ) w =
        ∑ b : Fin n, (((v t b : ℂ) • boxProjOp b) ψ) w := by
    rw [sum_apply]
    have hcoe :=
      congrFun
        (map_sum (lp.coeFnAddMonoidHom (E := fun _ : WaveletMode n ↦ ℂ) (p := 2))
          (fun b : Fin n ↦ ((v t b : ℂ) • boxProjOp b) ψ) Finset.univ)
        w
    exact hcoe.trans (Finset.sum_apply w Finset.univ _)
  change ((∑ b : Fin n, (v t b : ℂ) • boxProjOp b) ψ) w = _
  rw [hsum]
  have hterm : ∀ b : Fin n,
      (((v t b : ℂ) • boxProjOp b) ψ) w =
        if w.box = b then (v t b : ℂ) * ψ w else 0 := by
    intro b
    change (v t b : ℂ) * boxProjOp b ψ w = _
    rw [boxProjOp_apply_apply]
    split_ifs <;> ring
  simp_rw [hterm]
  simp

/-! ### 5. Signed Modulo-`n` Delta and Hydrodynamic Green's Kernel (§5.3) -/

/-- Signed Kronecker delta modulo `n` (`Eq. 808`):
`δ̃_j = (-1)^{j / n}` if `n ∣ j` (for `n > 0`), and `0` otherwise. -/
def tildeDelta (n : ℕ) (j : ℤ) : ℂ :=
  if (n : ℤ) ∣ j then
    if n = 0 then (1 : ℂ) else (-1 : ℂ) ^ (j / (n : ℤ))
  else 0

theorem tildeDelta_def (n : ℕ) (j : ℤ) :
    tildeDelta n j =
      if (n : ℤ) ∣ j then
        if n = 0 then (1 : ℂ) else (-1 : ℂ) ^ (j / (n : ℤ))
      else 0 := by rfl

theorem tildeDelta_of_dvd {n : ℕ} (hn : n ≠ 0) (k : ℤ) :
    tildeDelta n ((n : ℤ) * k) = (-1 : ℂ) ^ k := by
  have hdvd : (n : ℤ) ∣ (n : ℤ) * k := dvd_mul_right _ _
  have hnZ : (n : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hn
  simp [tildeDelta, hdvd, hn, Int.mul_ediv_cancel_left k hnZ]

theorem tildeDelta_of_not_dvd {n : ℕ} {j : ℤ} (h : ¬ ((n : ℤ) ∣ j)) :
    tildeDelta n j = 0 := by
  simp [tildeDelta, h]

@[simp, grind =]
theorem tildeDelta_zero (n : ℕ) : tildeDelta n 0 = 1 := by
  by_cases hn : n = 0 <;> simp [tildeDelta, hn]

/-- Discrete derivative `∂_{i,j} = δ̃_{i - j} - δ̃_{i - j - 1}`
(`Eq. 804`). -/
def discreteDeriv (n : ℕ) (i j : ℤ) : ℂ :=
  tildeDelta n (i - j) - tildeDelta n (i - j - 1)

theorem discreteDeriv_def (n : ℕ) (i j : ℤ) :
    discreteDeriv n i j = tildeDelta n (i - j) - tildeDelta n (i - j - 1) := by rfl

@[simp, grind =]
theorem discreteDeriv_apply (n : ℕ) (i j : ℤ) :
    discreteDeriv n i j = tildeDelta n (i - j) - tildeDelta n (i - j - 1) := by rfl

/-- Hydrodynamic approximation `G_t^{hydro}(ᾱ, β̄)` to the free Green's function
(`Lemma 3`, `Eqs. 795, 800`). -/
def hydroGreen (L : ℝ) {n : ℕ} (t : ℝ) (u w : WaveletMode n) : ℂ :=
  let α := modeMomentum L u
  let β := modeMomentum L w
  let κ := boxSpacing L n
  let d : ℤ := (boxIndex u : ℤ) - (boxIndex w : ℤ)
  if u.freq = w.freq then
    Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
      (tildeDelta n (d - ⌊2 * t * κ * α + 1 / 2⌋) -
        (((2 * t * κ * α - (⌊2 * t * κ * α + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) *
          discreteDeriv n d ⌊2 * t * κ * α⌋)
  else
    ((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
      (Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * discreteDeriv n d ⌊2 * t * κ * α⌋ -
        Complex.exp (-Complex.I * t * (β : ℂ) ^ 2) * discreteDeriv n d ⌊2 * t * κ * β⌋)

theorem hydroGreen_def (L : ℝ) {n : ℕ} (t : ℝ) (u w : WaveletMode n) :
    hydroGreen L t u w =
      let α := modeMomentum L u
      let β := modeMomentum L w
      let κ := boxSpacing L n
      let d : ℤ := (boxIndex u : ℤ) - (boxIndex w : ℤ)
      if u.freq = w.freq then
        Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) *
          (tildeDelta n (d - ⌊2 * t * κ * α + 1 / 2⌋) -
            (((2 * t * κ * α - (⌊2 * t * κ * α + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) *
              discreteDeriv n d ⌊2 * t * κ * α⌋)
      else
        ((κ : ℂ) / (Complex.I * ((α - β : ℝ) : ℂ))) *
          (Complex.exp (-Complex.I * t * (α : ℂ) ^ 2) * discreteDeriv n d ⌊2 * t * κ * α⌋ -
            Complex.exp (-Complex.I * t * (β : ℂ) ^ 2) * discreteDeriv n d ⌊2 * t * κ * β⌋) := by
  rfl

/-- Diagonal branch (`u.freq = w.freq`, `α = β`) of `hydroGreen` (`Eq. 800`). -/
theorem hydroGreen_of_freq_eq (L : ℝ) {n : ℕ} (t : ℝ) {u w : WaveletMode n}
    (h : u.freq = w.freq) :
    hydroGreen L t u w =
      Complex.exp (-Complex.I * t * (modeMomentum L u : ℂ) ^ 2) *
        (tildeDelta n
            (((boxIndex u : ℤ) - (boxIndex w : ℤ)) -
              ⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋) -
          (((2 * t * boxSpacing L n * modeMomentum L u -
              (⌊2 * t * boxSpacing L n * modeMomentum L u + 1 / 2⌋ : ℝ) : ℝ) : ℂ)) *
            discreteDeriv n ((boxIndex u : ℤ) - (boxIndex w : ℤ))
              ⌊2 * t * boxSpacing L n * modeMomentum L u⌋) := by
  simp [hydroGreen, h]

/-- Off-diagonal branch (`u.freq ≠ w.freq`, `α ≠ β`) of `hydroGreen` (`Eq. 795`). -/
theorem hydroGreen_of_freq_ne (L : ℝ) {n : ℕ} (t : ℝ) {u w : WaveletMode n}
    (h : u.freq ≠ w.freq) :
    hydroGreen L t u w =
      ((boxSpacing L n : ℂ) /
          (Complex.I * ((modeMomentum L u - modeMomentum L w : ℝ) : ℂ))) *
        (Complex.exp (-Complex.I * t * (modeMomentum L u : ℂ) ^ 2) *
            discreteDeriv n ((boxIndex u : ℤ) - (boxIndex w : ℤ))
              ⌊2 * t * boxSpacing L n * modeMomentum L u⌋ -
          Complex.exp (-Complex.I * t * (modeMomentum L w : ℂ) ^ 2) *
            discreteDeriv n ((boxIndex u : ℤ) - (boxIndex w : ℤ))
              ⌊2 * t * boxSpacing L n * modeMomentum L w⌋) := by
  simp [hydroGreen, h]

/-- Interaction-picture kernel `U_t(ᾱ, β̄) = ∑_{γ̄ ∈ K_⊗} G_{-t}(ᾱ, γ̄) v_{b(γ̄)}(t) G_t(γ̄, β̄)`
(`Eq. 487`). -/
def interactionKernel (L : ℝ) {n : ℕ} (v : ℝ → Fin n → ℝ) (t : ℝ) (u w : WaveletMode n) : ℂ :=
  ∑' γ : WaveletMode n,
    freeGreen L (-t) u γ * (v t γ.box : ℂ) * freeGreen L t γ w

theorem interactionKernel_def (L : ℝ) {n : ℕ} (v : ℝ → Fin n → ℝ) (t : ℝ)
    (u w : WaveletMode n) :
    interactionKernel L v t u w =
      ∑' γ : WaveletMode n,
        freeGreen L (-t) u γ * (v t γ.box : ℂ) * freeGreen L t γ w := by rfl

end Papers.arxiv_2303_17494

end
