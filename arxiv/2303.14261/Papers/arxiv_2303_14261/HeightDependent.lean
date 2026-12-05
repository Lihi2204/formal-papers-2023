module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alexander Dukhovny, "Maximum Relative
   Divergence Principle for Grading Functions on Direct Products of Chains", arXiv:2303.14261,
   https://arxiv.org/abs/2303.14261. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_14261.ChainBundle

/-!
# Height-Dependent Grading Functions and Unconstrained Bundle MRDP

Formalizes Section 4 of Alexander Dukhovny,
*Maximum Relative Divergence Principle for Grading Functions on Direct Products of Chains*
(`arXiv:2303.14261`).

## Main declarations

- `Papers.arxiv_2303_14261.linearHeightGF`, `bundleRelDiv_linearHeightGF`, and
  `bundleRelDiv_le_linearHeightGF`: unconstrained MRDP on a chain bundle `W`, showing that
  the linear height function `F(\vec{i}) = m + N(\vec{i}) (M - m) / L` attains the maximum
  relative divergence `(M - m) \ln L - (M - m) \ln(M - m)` among all grading functions with
  endpoints `m < M`.
- `Papers.arxiv_2303_14261.IsHeightDependent`, `relDivAlong_heightDependent`, and
  `bundleRelDiv_heightDependent`: height-dependent grading functions `F(\vec{i}) = \phi(N(\vec{i}))`
  and reduction of `\mathcal{D}(F \Vert N)\vert_W` to the single-chain sum
  `-\sum_{k=1}^L f(k) \ln f(k)`.
- `Papers.arxiv_2303_14261.heightDependent_unconstrained_mrdp` and
  `heightDependent_linearConstrained_mrdp`: unconstrained and linearly constrained MRDP for
  height-dependent grading functions.

## Source correspondence

- `\label{Height-dependent GFs}` (Section 4, unconstrained MRDP): `linearHeightGF`,
  `relDivAlong_linearHeightGF`, `bundleRelDiv_linearHeightGF`, `bundleRelDiv_le_linearHeightGF`.
- `\label{RD of F(N)}`: `IsHeightDependent`, `relDivAlong_heightDependent`,
  `bundleRelDiv_heightDependent`.
- Section 4 constrained height-dependent MRDP (`main.tex` lines 314–318):
  `heightDependent_unconstrained_mrdp`, `heightDependent_linearConstrained_mrdp`.

## Formalization Notes

- In Section 4 (`main.tex` lines 294, 298, 307, 316), the text uses `K` for the step length
  `L = \sum_{r=1}^R n_r` (having written `K = 1 + n_1 + \dots + n_R` for the vertex count in
  line 201); the formal statements below use `totalSteps n` (`L = \sum_{r=1}^R n_r`) so that
  `linearHeightGF m M ⊤ = M`.
-/

@[expose] public section

namespace Papers.arxiv_2303_14261

open scoped BigOperators

/-! ### Unconstrained MRDP on Chain Bundles (`main.tex` lines 292–299) -/

/-- The linear height grading function `F(\vec{i}) = m + N(\vec{i}) \frac{M - m}{L}` on
`ChainBundle n`, where `L = totalSteps n`. -/
noncomputable def linearHeightGF {R : ℕ} {n : Fin R → ℕ} (m M : ℝ) (x : ChainBundle n) : ℝ :=
  m + naturalGF x * ((M - m) / (totalSteps n : ℝ))

theorem linearHeightGF_apply {R : ℕ} {n : Fin R → ℕ} (m M : ℝ) (x : ChainBundle n) :
    linearHeightGF m M x = m + naturalGF x * ((M - m) / (totalSteps n : ℝ)) :=
  rfl

@[simp]
theorem linearHeightGF_bot {R : ℕ} (n : Fin R → ℕ) (m M : ℝ) :
    linearHeightGF m M (⊥ : ChainBundle n) = m := by
  simp [linearHeightGF_apply]

@[simp]
theorem linearHeightGF_top {R : ℕ} {n : Fin R → ℕ} (hL : 0 < totalSteps n) (m M : ℝ) :
    linearHeightGF m M (⊤ : ChainBundle n) = M := by
  have hL_ne : (totalSteps n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (ne_of_gt hL)
  rw [linearHeightGF_apply, naturalGF_top, mul_div_cancel₀ _ hL_ne]
  ring

theorem strictMono_linearHeightGF {R : ℕ} {n : Fin R → ℕ} (hL : 0 < totalSteps n)
    {m M : ℝ} (hmM : m < M) :
    StrictMono (linearHeightGF (n := n) m M) := by
  intro x y hxy
  have hslope : 0 < (M - m) / (totalSteps n : ℝ) :=
    div_pos (sub_pos.mpr hmM) (Nat.cast_pos.mpr hL)
  rw [linearHeightGF_apply, linearHeightGF_apply]
  linarith [mul_lt_mul_of_pos_right (strictMono_naturalGF n hxy) hslope]

/-- Along any maximal chain `mc`, the relative divergence of `linearHeightGF m M` from `N`
equals `(M - m) \ln L - (M - m) \ln(M - m)` (`main.tex` line 298). -/
theorem relDivAlong_linearHeightGF {R : ℕ} {n : Fin R → ℕ} (hL : 0 < totalSteps n)
    {m M : ℝ} (hmM : m < M) (mc : MaximalChain n) :
    relDivAlong mc (linearHeightGF m M) naturalGF =
      (M - m) * Real.log (totalSteps n) - (M - m) * Real.log (M - m) := by
  have hord : (fun j : Fin (totalSteps n + 1) ↦ naturalGF (mc.step j)) =
      ordinalGF (totalSteps n) := by
    ext j
    rw [naturalGF_apply, mc.height_step j, ordinalGF_apply]
  have hlin : (fun j : Fin (totalSteps n + 1) ↦ linearHeightGF m M (mc.step j)) =
      fun j : Fin (totalSteps n + 1) ↦
        m + (M - m) * ((j : ℝ) / (totalSteps n : ℝ)) := by
    ext j
    rw [linearHeightGF_apply, naturalGF_apply, mc.height_step j]
    ring
  rw [relDivAlong_def, hord, hlin]
  have hshift := chainRelDiv_add_const m 0
    (fun j : Fin (totalSteps n + 1) ↦ (M - m) * ((j : ℝ) / (totalSteps n : ℝ)))
    (ordinalGF (totalSteps n))
  simp only [zero_add] at hshift
  rw [hshift, chainRelDiv_linearGF hL (sub_pos.mpr hmM)]

/-- Bundle relative divergence of `linearHeightGF m M` from `N`:
`\mathcal{D}(F^* \Vert N)\vert_W = (M - m) \ln L - (M - m) \ln(M - m)`. -/
theorem bundleRelDiv_linearHeightGF {R : ℕ} {n : Fin R → ℕ} (hL : 0 < totalSteps n)
    {m M : ℝ} (hmM : m < M) :
    bundleRelDiv (linearHeightGF (n := n) m M) naturalGF =
      (M - m) * Real.log (totalSteps n) - (M - m) * Real.log (M - m) := by
  obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq (linearHeightGF (n := n) m M) naturalGF
  rw [hmc, relDivAlong_linearHeightGF hL hmM mc]

/-- **Unconstrained MRDP on chain bundles (`main.tex` lines 292–299)**: Among all grading
functions `F` on `W` with `F(\vec{0}) = m` and `F(\vec{n}) = M` (`m < M`), the linear height
function `linearHeightGF m M` maximizes `\mathcal{D}(F \Vert N)\vert_W`. -/
theorem bundleRelDiv_le_linearHeightGF {R : ℕ} {n : Fin R → ℕ} (hL : 0 < totalSteps n)
    {m M : ℝ} (hmM : m < M) (F : ChainBundle n → ℝ) (hF : StrictMono F)
    (hF0 : F ⊥ = m) (hFTop : F ⊤ = M) :
    bundleRelDiv F naturalGF ≤ bundleRelDiv (linearHeightGF (n := n) m M) naturalGF := by
  rw [bundleRelDiv_linearHeightGF hL hmM]
  let mc := canonicalMaximalChain n
  calc
    bundleRelDiv F naturalGF ≤ relDivAlong mc F naturalGF :=
      bundleRelDiv_le_relDivAlong mc F naturalGF
    _ ≤ (M - m) * Real.log (totalSteps n) - (M - m) * Real.log (M - m) := by
      have hord : (fun j : Fin (totalSteps n + 1) ↦ naturalGF (mc.step j)) =
          ordinalGF (totalSteps n) := by
        ext j
        rw [naturalGF_apply, mc.height_step j, ordinalGF_apply]
      rw [relDivAlong_def, hord]
      let knots : Fin 2 → ℕ := ![0, totalSteps n]
      let vals : Fin 2 → ℝ := ![m, M]
      have hk0 : knots 0 = 0 := rfl
      have hkLast : knots (Fin.last 1) = totalSteps n := rfl
      have hmono : StrictMono knots := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i
        exact hL
      have hvals : StrictMono vals := Fin.strictMono_iff_lt_succ.mpr fun i ↦ by
        fin_cases i
        exact hmM
      have hFmc : StrictMono (fun j : Fin (totalSteps n + 1) ↦ F (mc.step j)) :=
        hF.comp mc.strictMono_step
      have hknots : ∀ k : Fin 2,
          F (mc.step ⟨knots k,
            Nat.lt_succ_of_le (hkLast ▸ hmono.monotone (Fin.le_last k))⟩) = vals k := by
        intro k
        fin_cases k
        · change F (mc.step 0) = m
          rw [mc.step_zero, hF0]
        · change F (mc.step (Fin.last (totalSteps n))) = M
          rw [mc.step_last, hFTop]
      have hle := chainRelDiv_le_piecewiseLinearGF knots vals hk0 hkLast hmono hvals
        (fun j ↦ F (mc.step j)) hFmc hknots
      rw [chainRelDiv_piecewiseLinearGF knots vals hk0 hkLast hmono hvals] at hle
      simpa [knots, vals] using hle

/-! ### Height-Dependent Grading Functions -/

/-- The grading function induced by a single-variable height profile `\phi : Fin (L + 1) → ℝ`
via `F(\vec{i}) = \phi(N(\vec{i}))`. -/
def heightProfileGF {R : ℕ} {n : Fin R → ℕ} (φ : Fin (totalSteps n + 1) → ℝ)
    (x : ChainBundle n) : ℝ :=
  φ ⟨height x, Nat.lt_succ_of_le (height_le_totalSteps x)⟩

theorem heightProfileGF_apply {R : ℕ} {n : Fin R → ℕ} (φ : Fin (totalSteps n + 1) → ℝ)
    (x : ChainBundle n) :
    heightProfileGF φ x = φ ⟨height x, Nat.lt_succ_of_le (height_le_totalSteps x)⟩ :=
  rfl

/-- A function `F : ChainBundle n → ℝ` is height-dependent if `F(\vec{i}) = \phi(N(\vec{i}))`
for some function `\phi` on `{0, 1, ..., L}`. -/
def IsHeightDependent {R : ℕ} {n : Fin R → ℕ} (F : ChainBundle n → ℝ) : Prop :=
  ∃ φ : Fin (totalSteps n + 1) → ℝ, F = heightProfileGF φ

theorem strictMono_heightProfileGF {R : ℕ} {n : Fin R → ℕ}
    {φ : Fin (totalSteps n + 1) → ℝ} (hφ : StrictMono φ) :
    StrictMono (heightProfileGF (n := n) φ) := by
  intro x y hxy
  rw [heightProfileGF_apply, heightProfileGF_apply]
  exact hφ (Fin.lt_def.mpr (height_strictMono hxy))

theorem isHeightDependent_linearHeightGF {R : ℕ} (n : Fin R → ℕ) (m M : ℝ) :
    IsHeightDependent (linearHeightGF (n := n) m M) := by
  refine ⟨fun k : Fin (totalSteps n + 1) ↦ m + (k : ℝ) * ((M - m) / (totalSteps n : ℝ)), ?_⟩
  ext x
  simp [linearHeightGF_apply, heightProfileGF_apply, naturalGF_apply]

/-- Along every maximal chain `mc`, `heightProfileGF φ` restricts to `φ`. -/
theorem relDivAlong_heightProfileGF {R : ℕ} {n : Fin R → ℕ}
    (φ : Fin (totalSteps n + 1) → ℝ) (mc : MaximalChain n) :
    relDivAlong mc (heightProfileGF φ) naturalGF =
      ∑ k : Fin (totalSteps n), Real.negMulLog (chainIncrement φ k) := by
  have hcomp : (fun j : Fin (totalSteps n + 1) ↦ heightProfileGF φ (mc.step j)) = φ := by
    ext j
    rw [heightProfileGF_apply]
    congr 1
    ext
    exact mc.height_step j
  have hord : (fun j : Fin (totalSteps n + 1) ↦ naturalGF (mc.step j)) =
      ordinalGF (totalSteps n) := by
    ext j
    rw [naturalGF_apply, mc.height_step j, ordinalGF_apply]
  rw [relDivAlong_def, hcomp, hord, chainRelDiv_ordinal]

/-- **Equation (`\label{RD of F(N)}`, line 307)**: For a height-dependent grading function
`F(\vec{i}) = \phi(N(\vec{i}))`, the bundle relative divergence collapses to the single-chain
sum `-\sum_{k=1}^L f(k) \ln f(k)` where `f(k) = \phi(k) - \phi(k - 1)`. -/
theorem bundleRelDiv_heightProfileGF {R : ℕ} {n : Fin R → ℕ}
    (φ : Fin (totalSteps n + 1) → ℝ) :
    bundleRelDiv (heightProfileGF (n := n) φ) naturalGF =
      ∑ k : Fin (totalSteps n), Real.negMulLog (chainIncrement φ k) := by
  obtain ⟨mc, hmc⟩ := exists_maximalChain_bundleRelDiv_eq (heightProfileGF (n := n) φ) naturalGF
  rw [hmc, relDivAlong_heightProfileGF φ mc]

/-- **Unconstrained MRDP for height-dependent grading functions (`main.tex` line 316)**:
Within the class of height-dependent grading functions with `F(\vec{0}) = m` and
`F(\vec{n}) = M` (`m < M`), `linearHeightGF m M` is height-dependent and maximizes
`\mathcal{D}(F \Vert N)\vert_W`. -/
theorem heightDependent_unconstrained_mrdp {R : ℕ} {n : Fin R → ℕ} (hL : 0 < totalSteps n)
    {m M : ℝ} (hmM : m < M) (F : ChainBundle n → ℝ) (hF : StrictMono F)
    (hF0 : F ⊥ = m) (hFTop : F ⊤ = M) :
    IsHeightDependent (linearHeightGF (n := n) m M) ∧
      bundleRelDiv F naturalGF ≤ bundleRelDiv (linearHeightGF (n := n) m M) naturalGF :=
  ⟨isHeightDependent_linearHeightGF n m M, bundleRelDiv_le_linearHeightGF hL hmM F hF hF0 hFTop⟩

/-- **Linearly constrained height-dependent MRDP (`main.tex` line 318)**: When the increments
`f(k) = \phi(k) - \phi(k - 1)` of `F(\vec{i}) = \phi(N(\vec{i}))` satisfy
`\sum_{k=1}^L f(k) = M` and `\sum_{k=1}^L c_k f(k) = \mu`, the exponential-family
profile `f^*_k = a b^{c_k}` (`a > 0, b > 0`) maximizes `\mathcal{D}(F \Vert N)\vert_W`. -/
theorem heightDependent_linearConstrained_mrdp {R : ℕ} {n : Fin R → ℕ}
    {a b M μ : ℝ} (ha : 0 < a) (hb : 0 < b) (c : Fin (totalSteps n) → ℝ)
    (hstarM : ∑ k : Fin (totalSteps n), a * b ^ (c k) = M)
    (hstarμ : ∑ k : Fin (totalSteps n), c k * (a * b ^ (c k)) = μ)
    (φ : Fin (totalSteps n + 1) → ℝ) (hφ : Monotone φ)
    (hφ0 : φ 0 = 0) (hφLast : φ (Fin.last (totalSteps n)) = M)
    (hφμ : ∑ k : Fin (totalSteps n), c k * chainIncrement φ k = μ) :
    bundleRelDiv (heightProfileGF (n := n) φ) naturalGF ≤
      ∑ k : Fin (totalSteps n), Real.negMulLog (a * b ^ (c k)) := by
  rw [bundleRelDiv_heightProfileGF]
  have hfM : ∑ k : Fin (totalSteps n), chainIncrement φ k = M := by
    rw [sum_chainIncrement, hφLast, hφ0, sub_zero]
  exact singleChainExpFamily_isMax ha hb c (chainIncrement φ) hstarM hstarμ
    (fun k ↦ chainIncrement_nonneg hφ k) hfM hφμ

end Papers.arxiv_2303_14261
