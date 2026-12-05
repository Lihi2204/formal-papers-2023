module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andrei K. Svinin, "Somos-4 equation and
   related equations", arXiv:2307.05866, https://arxiv.org/abs/2307.05866. Original paper
   copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Papers.arxiv_2307_05866.LucasVajda

import Mathlib.Analysis.Calculus.Deriv.Inv

/-!
# Volterra Lattice, Hirota Bilinear Form, and Riccati–Lucas Solutions

Formalization of Section 7 (`\label{77777}`) of Andrei K. Svinin, *Somos-4 equation and related
equations* (`arXiv:2307.05866`, `main.tex` lines 193–198 and
770–863), covering:

1. Local and global solution predicates for the bi-infinite Volterra lattice equation
   $Y_n' = Y_n (Y_{n+1} - Y_{n-1})$ (`IsVolterraSolOn`, `IsVolterraSol`) and the Hirota bilinear
   differential-difference equation $\tau_n \tau_{n+1}' - \tau_{n+1} \tau_n' = \tau_{n-1}
   \tau_{n+2}$ (`IsHirotaBilinearOn`, `IsHirotaBilinear`) over any nontrivially normed field `𝕜`.
2. The bilinear-to-Volterra transformation (`isVolterraSolOn_of_isHirotaBilinearOn` and
   `isVolterraSol_of_isHirotaBilinear`) mapping any nowhere-vanishing Hirota bilinear family
   $(\tau_n)$ to a Volterra lattice solution $Y_n = \tau_n \tau_{n+3} / (\tau_{n+1} \tau_{n+2})$.
3. Explicit $\tau$-functions built from any second-order linear recurrence `linearSeqT` and any
   solution `B` of the Riccati equation $B' = (P / Q) B (B - P) + P$ (`volterraTau`,
   `volterraTauDeriv`, `isHirotaBilinearOn_volterraTau`, `isHirotaBilinear_volterraTau`, together
   with complex variants `volterraTauComplex`, `isHirotaBilinearOn_volterraTauComplex`), proved via
   Vajda's identity `linearSeqT_vajda_field`.
4. Exact Cauchy-problem solutions of the Volterra lattice (`volterraTauY`,
   `isVolterraSolOn_volterraTauY`, `volterraTauY_cauchy`), together with fixed-time Somos-4 and
   first-integral consistency (`volterraTau_isSomosFour`, `somosFourInvariant_volterraTau`).
5. A concrete physically positive witness on `Set.Ici (0 : ℝ)` at $(P, Q, t_0, t_1) = (3, 2, 3, 4)$
   with $T_n = 2 + 2^n$ (`volterraWitness_physical_pos`), a global
   `IsHirotaBilinear`/`IsVolterraSol` witness (`volterraGlobalWitness_constOne`), and negative
   non-tautology checks.

## Main declarations

* `Papers.arxiv_2307_05866.IsVolterraSolOn`, `Papers.arxiv_2307_05866.isVolterraSolOn_def`,
  `Papers.arxiv_2307_05866.isVolterraSolOn_iff`, `Papers.arxiv_2307_05866.IsVolterraSol`,
  `Papers.arxiv_2307_05866.isVolterraSol_def`, `Papers.arxiv_2307_05866.isVolterraSol_iff`,
  `Papers.arxiv_2307_05866.isVolterraSolOn_univ`,
  `Papers.arxiv_2307_05866.isVolterraSolOn_empty`,
  `Papers.arxiv_2307_05866.IsVolterraSol.isVolterraSolOn`,
  `Papers.arxiv_2307_05866.IsVolterraSolOn.mono`,
  `Papers.arxiv_2307_05866.IsVolterraSolOn.congr`,
  `Papers.arxiv_2307_05866.IsVolterraSolOn.continuousOn`,
  `Papers.arxiv_2307_05866.IsVolterraSol.continuous`,
  `Papers.arxiv_2307_05866.isVolterraSolOn_add_const`,
  `Papers.arxiv_2307_05866.isVolterraSol_add_const`: Volterra lattice predicates and basic API.
* `Papers.arxiv_2307_05866.IsHirotaBilinearOn`, `Papers.arxiv_2307_05866.isHirotaBilinearOn_def`,
  `Papers.arxiv_2307_05866.isHirotaBilinearOn_iff`, `Papers.arxiv_2307_05866.IsHirotaBilinear`,
  `Papers.arxiv_2307_05866.isHirotaBilinear_def`, `Papers.arxiv_2307_05866.isHirotaBilinear_iff`,
  `Papers.arxiv_2307_05866.isHirotaBilinearOn_univ`,
  `Papers.arxiv_2307_05866.isHirotaBilinearOn_empty`,
  `Papers.arxiv_2307_05866.IsHirotaBilinear.isHirotaBilinearOn`,
  `Papers.arxiv_2307_05866.IsHirotaBilinearOn.mono`,
  `Papers.arxiv_2307_05866.IsHirotaBilinearOn.congr`,
  `Papers.arxiv_2307_05866.IsHirotaBilinearOn.continuousOn`,
  `Papers.arxiv_2307_05866.IsHirotaBilinear.continuous`: Hirota bilinear predicates and basic API.
* `Papers.arxiv_2307_05866.isVolterraSolOn_of_isHirotaBilinearOn`,
  `Papers.arxiv_2307_05866.isVolterraSol_of_isHirotaBilinear`: bilinear-to-Volterra
  transformation.
* `Papers.arxiv_2307_05866.volterraTau`, `Papers.arxiv_2307_05866.volterraTau_def`,
  `Papers.arxiv_2307_05866.volterraTauDeriv`, `Papers.arxiv_2307_05866.volterraTauDeriv_def`,
  `Papers.arxiv_2307_05866.volterraTau_eval_zero`,
  `Papers.arxiv_2307_05866.hasDerivWithinAt_volterraTau`,
  `Papers.arxiv_2307_05866.isHirotaBilinearOn_volterraTau`,
  `Papers.arxiv_2307_05866.isHirotaBilinear_volterraTau`,
  `Papers.arxiv_2307_05866.volterraTauComplex`,
  `Papers.arxiv_2307_05866.volterraTauComplex_def`,
  `Papers.arxiv_2307_05866.volterraTauComplexDeriv`,
  `Papers.arxiv_2307_05866.volterraTauComplexDeriv_def`,
  `Papers.arxiv_2307_05866.volterraTauComplex_eval_zero`,
  `Papers.arxiv_2307_05866.isHirotaBilinearOn_volterraTauComplex`,
  `Papers.arxiv_2307_05866.isHirotaBilinear_volterraTauComplex`: Riccati–Lucas $\tau$-functions
  over `ℝ` and `ℂ`.
* `Papers.arxiv_2307_05866.volterraTauY`, `Papers.arxiv_2307_05866.volterraTauY_def`,
  `Papers.arxiv_2307_05866.volterraTauY_eval_zero`,
  `Papers.arxiv_2307_05866.volterraTauY_eq_div_tau`,
  `Papers.arxiv_2307_05866.volterraTauY_eq_div_tauComplex`,
  `Papers.arxiv_2307_05866.isVolterraSolOn_volterraTauY`,
  `Papers.arxiv_2307_05866.isVolterraSol_volterraTauY`,
  `Papers.arxiv_2307_05866.isVolterraSolOn_volterraTauY_complex`,
  `Papers.arxiv_2307_05866.isVolterraSol_volterraTauY_complex`,
  `Papers.arxiv_2307_05866.volterraTauY_cauchy`,
  `Papers.arxiv_2307_05866.linearSeqT_shift_sub_eq`,
  `Papers.arxiv_2307_05866.volterraTau_isSomosFour`,
  `Papers.arxiv_2307_05866.somosFourInvariant_volterraTau`: Riccati–Lucas Volterra solutions and
  Somos-4 consistency.
* `Papers.arxiv_2307_05866.volterraWitnessB`, `Papers.arxiv_2307_05866.volterraWitnessB_def`,
  `Papers.arxiv_2307_05866.volterraWitnessB_zero`,
  `Papers.arxiv_2307_05866.volterraWitnessB_bounds`,
  `Papers.arxiv_2307_05866.isRiccatiSolOn_volterraWitnessB`,
  `Papers.arxiv_2307_05866.isRiccatiSolOn_volterraWitnessB_Ici`,
  `Papers.arxiv_2307_05866.linearSeqT_three_two_three_four`,
  `Papers.arxiv_2307_05866.volterraWitness_tau_pos`,
  `Papers.arxiv_2307_05866.volterraWitness_physical_pos`,
  `Papers.arxiv_2307_05866.volterraGlobalWitness_constOne`,
  `Papers.arxiv_2307_05866.not_isVolterraSol_const_id`,
  `Papers.arxiv_2307_05866.not_isHirotaBilinear_const_one`: physical positivity witness, global
  witness, and negative checks.

## Source correspondence

* `main.tex` (`arXiv:2307.05866`):
  * Section 1 (`\label{60}`, lines 194–197): `IsVolterraSolOn`, `IsVolterraSol`.
  * Section 7 (`\label{77777}`, lines 770–863):
    * Lemma (`\label{67532}`, `\label{60002}`, lines 790–802): `IsHirotaBilinearOn`,
      `IsHirotaBilinear`, `isVolterraSolOn_of_isHirotaBilinearOn`,
      `isVolterraSol_of_isHirotaBilinear`.
    * Theorem `\label{1}` (`\label{54}`, `\label{609849}`, lines 811–824): `volterraTau`,
      `volterraTauDeriv`, `volterraTau_eval_zero`, `isHirotaBilinearOn_volterraTau`,
      `isHirotaBilinear_volterraTau`.
    * Corollary `\label{2}` (`\label{9988}`, lines 855–861): `volterraTauY`,
      `volterraTauY_eq_div_tau`, `isVolterraSolOn_volterraTauY`, `volterraTauY_cauchy`.
    * Lines 780–784 and 862: `volterraTau_isSomosFour`, `somosFourInvariant_volterraTau`, and
      `volterraWitness_physical_pos`.
-/

public section

namespace Papers.arxiv_2307_05866

/-! ### 1. Volterra lattice and Hirota bilinear predicates -/

section Predicates

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- A function `y : 𝕜 → 𝕜` solves the scalar Riccati ODE `y' = a + b * y + c * y ^ 2` on `S ⊆ 𝕜`
if at every `x ∈ S`, `y` has derivative `a x + b x * y x + c x * y x ^ 2` within `S` at `x`. -/
def IsRiccatiSolOn (a b c y : 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ∀ x ∈ S, HasDerivWithinAt y (a x + b x * y x + c x * y x ^ 2) S x

/-- Characterization of `Papers.arxiv_2307_05866.IsRiccatiSolOn` via pointwise
`HasDerivWithinAt` on `S`. -/
@[simp, grind =]
theorem isRiccatiSolOn_iff {a b c y : 𝕜 → 𝕜} {S : Set 𝕜} :
    IsRiccatiSolOn a b c y S ↔
      ∀ x ∈ S, HasDerivWithinAt y (a x + b x * y x + c x * y x ^ 2) S x :=
  Iff.rfl

/-- A function `y : 𝕜 → 𝕜` solves the scalar Riccati ODE `y' = a + b * y + c * y ^ 2` globally on
`𝕜`. -/
def IsRiccatiSol (a b c y : 𝕜 → 𝕜) : Prop :=
  ∀ x : 𝕜, HasDerivAt y (a x + b x * y x + c x * y x ^ 2) x

/-- Characterization of `Papers.arxiv_2307_05866.IsRiccatiSol` via pointwise `HasDerivAt` on
`𝕜`. -/
@[simp, grind =]
theorem isRiccatiSol_iff {a b c y : 𝕜 → 𝕜} :
    IsRiccatiSol a b c y ↔
      ∀ x : 𝕜, HasDerivAt y (a x + b x * y x + c x * y x ^ 2) x :=
  Iff.rfl

/-- Every global Riccati solution restricts to a solution on any subset `S`. -/
theorem IsRiccatiSol.isRiccatiSolOn {a b c y : 𝕜 → 𝕜} (hy : IsRiccatiSol a b c y) (S : Set 𝕜) :
    IsRiccatiSolOn a b c y S :=
  fun x _ ↦ (hy x).hasDerivWithinAt

/-- Subset monotonicity for `Papers.arxiv_2307_05866.IsRiccatiSolOn`. -/
theorem IsRiccatiSolOn.mono {a b c y : 𝕜 → 𝕜} {S T : Set 𝕜}
    (hy : IsRiccatiSolOn a b c y T) (hST : S ⊆ T) :
    IsRiccatiSolOn a b c y S :=
  fun x hx ↦ (hy x (hST hx)).mono hST

/-- A bi-infinite family `Y : ℤ → 𝕜 → 𝕜` solves the Volterra lattice equation
`Y n' = Y n * (Y (n + 1) - Y (n - 1))` on a subset `S ⊆ 𝕜` if at every `n : ℤ` and `x ∈ S`,
`Y n` has derivative `Y n x * (Y (n + 1) x - Y (n - 1) x)` within `S` at `x`. -/
def IsVolterraSolOn (Y : ℤ → 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ∀ n : ℤ, ∀ x ∈ S, HasDerivWithinAt (Y n) (Y n x * (Y (n + 1) x - Y (n - 1) x)) S x

/-- Explicit defining formula for `Somos.IsVolterraSolOn`. -/
theorem isVolterraSolOn_def (Y : ℤ → 𝕜 → 𝕜) (S : Set 𝕜) :
    IsVolterraSolOn Y S =
      (∀ n : ℤ, ∀ x ∈ S, HasDerivWithinAt (Y n) (Y n x * (Y (n + 1) x - Y (n - 1) x)) S x) := by
  rfl

/-- Characterization of `Somos.IsVolterraSolOn` via pointwise `HasDerivWithinAt` on `S`. -/
@[simp, grind =]
theorem isVolterraSolOn_iff {Y : ℤ → 𝕜 → 𝕜} {S : Set 𝕜} :
    IsVolterraSolOn Y S ↔
      ∀ n : ℤ, ∀ x ∈ S, HasDerivWithinAt (Y n) (Y n x * (Y (n + 1) x - Y (n - 1) x)) S x :=
  Iff.rfl

/-- A bi-infinite family `Y : ℤ → 𝕜 → 𝕜` solves the Volterra lattice equation globally on `𝕜` if
at every `n : ℤ` and `x : 𝕜`, `Y n` has derivative `Y n x * (Y (n + 1) x - Y (n - 1) x)` at `x`. -/
def IsVolterraSol (Y : ℤ → 𝕜 → 𝕜) : Prop :=
  ∀ n : ℤ, ∀ x : 𝕜, HasDerivAt (Y n) (Y n x * (Y (n + 1) x - Y (n - 1) x)) x

/-- Explicit defining formula for `Somos.IsVolterraSol`. -/
theorem isVolterraSol_def (Y : ℤ → 𝕜 → 𝕜) :
    IsVolterraSol Y =
      (∀ n : ℤ, ∀ x : 𝕜, HasDerivAt (Y n) (Y n x * (Y (n + 1) x - Y (n - 1) x)) x) := by
  rfl

/-- Characterization of `Somos.IsVolterraSol` via pointwise `HasDerivAt` on `𝕜`. -/
@[simp, grind =]
theorem isVolterraSol_iff {Y : ℤ → 𝕜 → 𝕜} :
    IsVolterraSol Y ↔
      ∀ n : ℤ, ∀ x : 𝕜, HasDerivAt (Y n) (Y n x * (Y (n + 1) x - Y (n - 1) x)) x :=
  Iff.rfl

/-- Solving the Volterra lattice within `Set.univ` is equivalent to solving it globally. -/
theorem isVolterraSolOn_univ {Y : ℤ → 𝕜 → 𝕜} :
    IsVolterraSolOn Y Set.univ ↔ IsVolterraSol Y := by
  simp [isVolterraSolOn_iff, isVolterraSol_iff, hasDerivWithinAt_univ]

/-- Every bi-infinite family vacuously solves the Volterra lattice on the empty set. -/
theorem isVolterraSolOn_empty (Y : ℤ → 𝕜 → 𝕜) : IsVolterraSolOn Y ∅ := by
  simp [isVolterraSolOn_iff]

/-- Every global Volterra lattice solution restricts to a solution on any subset `S`. -/
theorem IsVolterraSol.isVolterraSolOn {Y : ℤ → 𝕜 → 𝕜} (hY : IsVolterraSol Y) (S : Set 𝕜) :
    IsVolterraSolOn Y S :=
  fun n x _ ↦ (hY n x).hasDerivWithinAt

/-- Subset monotonicity for `Somos.IsVolterraSolOn`. -/
theorem IsVolterraSolOn.mono {Y : ℤ → 𝕜 → 𝕜} {S T : Set 𝕜}
    (hY : IsVolterraSolOn Y T) (hST : S ⊆ T) : IsVolterraSolOn Y S :=
  fun n x hx ↦ (hY n x (hST hx)).mono hST

/-- Congruence of `Somos.IsVolterraSolOn` under pointwise equality on `S`. -/
theorem IsVolterraSolOn.congr {Y Z : ℤ → 𝕜 → 𝕜} {S : Set 𝕜}
    (hY : IsVolterraSolOn Y S) (hYZ : ∀ n : ℤ, Set.EqOn (Y n) (Z n) S) :
    IsVolterraSolOn Z S := by
  intro n x hx
  refine ((hY n x hx).congr (hYZ n).symm (hYZ n hx).symm).congr_deriv ?_
  rw [hYZ n hx, hYZ (n + 1) hx, hYZ (n - 1) hx]

/-- Every Volterra lattice solution on `S` is continuous on `S` componentwise. -/
theorem IsVolterraSolOn.continuousOn {Y : ℤ → 𝕜 → 𝕜} {S : Set 𝕜}
    (hY : IsVolterraSolOn Y S) (n : ℤ) : ContinuousOn (Y n) S :=
  fun x hx ↦ (hY n x hx).continuousWithinAt

/-- Every global Volterra lattice solution is continuous on `𝕜` componentwise. -/
theorem IsVolterraSol.continuous {Y : ℤ → 𝕜 → 𝕜} (hY : IsVolterraSol Y) (n : ℤ) :
    Continuous (Y n) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hY n x).continuousAt

/-- Lattice-shift invariance of `Somos.IsVolterraSolOn` under `n ↦ n + k`. -/
theorem isVolterraSolOn_add_const (Y : ℤ → 𝕜 → 𝕜) (S : Set 𝕜) (k : ℤ) :
    IsVolterraSolOn (fun n ↦ Y (n + k)) S ↔ IsVolterraSolOn Y S := by
  simp only [isVolterraSolOn_iff]
  constructor
  · intro h n x hx
    have hn := h (n - k) x hx
    have h0 : n - k + k = n := by ring
    have h1 : n - k + 1 + k = n + 1 := by ring
    have h2 : n - k - 1 + k = n - 1 := by ring
    simpa only [h0, h1, h2] using hn
  · intro h n x hx
    have hn := h (n + k) x hx
    have h1 : n + 1 + k = n + k + 1 := by ring
    have h2 : n - 1 + k = n + k - 1 := by ring
    simpa only [h1, h2] using hn

/-- Global lattice-shift invariance of `Somos.IsVolterraSol` under `n ↦ n + k`. -/
theorem isVolterraSol_add_const (Y : ℤ → 𝕜 → 𝕜) (k : ℤ) :
    IsVolterraSol (fun n ↦ Y (n + k)) ↔ IsVolterraSol Y := by
  rw [← isVolterraSolOn_univ, ← isVolterraSolOn_univ]
  exact isVolterraSolOn_add_const Y Set.univ k

/-- A pair `(τ, τ')` of bi-infinite families satisfies the Hirota bilinear differential-difference
equation `τ n * τ' (n + 1) - τ (n + 1) * τ' n = τ (n - 1) * τ (n + 2)` on `S ⊆ 𝕜` if at every
`n : ℤ` and `x ∈ S`, `τ n` has derivative `τ' n x` within `S` at `x` and the bilinear relation
holds at `x`. -/
def IsHirotaBilinearOn (τ τ' : ℤ → 𝕜 → 𝕜) (S : Set 𝕜) : Prop :=
  ∀ n : ℤ, ∀ x ∈ S,
    HasDerivWithinAt (τ n) (τ' n x) S x ∧
      τ n x * τ' (n + 1) x - τ (n + 1) x * τ' n x = τ (n - 1) x * τ (n + 2) x

/-- Explicit defining formula for `Somos.IsHirotaBilinearOn`. -/
theorem isHirotaBilinearOn_def (τ τ' : ℤ → 𝕜 → 𝕜) (S : Set 𝕜) :
    IsHirotaBilinearOn τ τ' S =
      (∀ n : ℤ, ∀ x ∈ S,
        HasDerivWithinAt (τ n) (τ' n x) S x ∧
          τ n x * τ' (n + 1) x - τ (n + 1) x * τ' n x = τ (n - 1) x * τ (n + 2) x) := by
  rfl

/-- Characterization of `Somos.IsHirotaBilinearOn` via pointwise `HasDerivWithinAt` and the
bilinear identity on `S`. -/
@[simp, grind =]
theorem isHirotaBilinearOn_iff {τ τ' : ℤ → 𝕜 → 𝕜} {S : Set 𝕜} :
    IsHirotaBilinearOn τ τ' S ↔
      ∀ n : ℤ, ∀ x ∈ S,
        HasDerivWithinAt (τ n) (τ' n x) S x ∧
          τ n x * τ' (n + 1) x - τ (n + 1) x * τ' n x = τ (n - 1) x * τ (n + 2) x :=
  Iff.rfl

/-- Global Hirota bilinear differential-difference predicate on `𝕜`. -/
def IsHirotaBilinear (τ τ' : ℤ → 𝕜 → 𝕜) : Prop :=
  ∀ n : ℤ, ∀ x : 𝕜,
    HasDerivAt (τ n) (τ' n x) x ∧
      τ n x * τ' (n + 1) x - τ (n + 1) x * τ' n x = τ (n - 1) x * τ (n + 2) x

/-- Explicit defining formula for `Somos.IsHirotaBilinear`. -/
theorem isHirotaBilinear_def (τ τ' : ℤ → 𝕜 → 𝕜) :
    IsHirotaBilinear τ τ' =
      (∀ n : ℤ, ∀ x : 𝕜,
        HasDerivAt (τ n) (τ' n x) x ∧
          τ n x * τ' (n + 1) x - τ (n + 1) x * τ' n x = τ (n - 1) x * τ (n + 2) x) := by
  rfl

/-- Characterization of `Somos.IsHirotaBilinear` via pointwise `HasDerivAt` and the bilinear
identity on `𝕜`. -/
@[simp, grind =]
theorem isHirotaBilinear_iff {τ τ' : ℤ → 𝕜 → 𝕜} :
    IsHirotaBilinear τ τ' ↔
      ∀ n : ℤ, ∀ x : 𝕜,
        HasDerivAt (τ n) (τ' n x) x ∧
          τ n x * τ' (n + 1) x - τ (n + 1) x * τ' n x = τ (n - 1) x * τ (n + 2) x :=
  Iff.rfl

/-- Satisfying the Hirota bilinear equation within `Set.univ` is equivalent to the global
property. -/
theorem isHirotaBilinearOn_univ {τ τ' : ℤ → 𝕜 → 𝕜} :
    IsHirotaBilinearOn τ τ' Set.univ ↔ IsHirotaBilinear τ τ' := by
  simp [isHirotaBilinearOn_iff, isHirotaBilinear_iff, hasDerivWithinAt_univ]

/-- Every pair `(τ, τ')` vacuously satisfies the Hirota bilinear equation on the empty set. -/
theorem isHirotaBilinearOn_empty (τ τ' : ℤ → 𝕜 → 𝕜) : IsHirotaBilinearOn τ τ' ∅ := by
  simp [isHirotaBilinearOn_iff]

/-- Every global Hirota bilinear pair restricts to a solution on any subset `S`. -/
theorem IsHirotaBilinear.isHirotaBilinearOn {τ τ' : ℤ → 𝕜 → 𝕜}
    (hτ : IsHirotaBilinear τ τ') (S : Set 𝕜) : IsHirotaBilinearOn τ τ' S :=
  fun n x _ ↦ ⟨(hτ n x).1.hasDerivWithinAt, (hτ n x).2⟩

/-- Subset monotonicity for `Somos.IsHirotaBilinearOn`. -/
theorem IsHirotaBilinearOn.mono {τ τ' : ℤ → 𝕜 → 𝕜} {S T : Set 𝕜}
    (hτ : IsHirotaBilinearOn τ τ' T) (hST : S ⊆ T) : IsHirotaBilinearOn τ τ' S :=
  fun n x hx ↦ ⟨(hτ n x (hST hx)).1.mono hST, (hτ n x (hST hx)).2⟩

/-- Congruence of `Somos.IsHirotaBilinearOn` under pointwise equality on `S`. -/
theorem IsHirotaBilinearOn.congr {τ τ' σ σ' : ℤ → 𝕜 → 𝕜} {S : Set 𝕜}
    (hτ : IsHirotaBilinearOn τ τ' S)
    (h1 : ∀ n : ℤ, Set.EqOn (τ n) (σ n) S) (h2 : ∀ n : ℤ, Set.EqOn (τ' n) (σ' n) S) :
    IsHirotaBilinearOn σ σ' S := by
  intro n x hx
  refine ⟨((hτ n x hx).1.congr (h1 n).symm (h1 n hx).symm).congr_deriv (h2 n hx), ?_⟩
  rw [← h1 n hx, ← h1 (n + 1) hx, ← h1 (n - 1) hx, ← h1 (n + 2) hx,
    ← h2 (n + 1) hx, ← h2 n hx]
  exact (hτ n x hx).2

/-- Every Hirota bilinear family `τ` on `S` is continuous on `S` componentwise. -/
theorem IsHirotaBilinearOn.continuousOn {τ τ' : ℤ → 𝕜 → 𝕜} {S : Set 𝕜}
    (hτ : IsHirotaBilinearOn τ τ' S) (n : ℤ) : ContinuousOn (τ n) S :=
  fun x hx ↦ (hτ n x hx).1.continuousWithinAt

/-- Every global Hirota bilinear family `τ` is continuous on `𝕜` componentwise. -/
theorem IsHirotaBilinear.continuous {τ τ' : ℤ → 𝕜 → 𝕜} (hτ : IsHirotaBilinear τ τ') (n : ℤ) :
    Continuous (τ n) :=
  continuous_iff_continuousAt.mpr fun x ↦ (hτ n x).1.continuousAt

end Predicates

/-! ### 2. From Hirota bilinear form to the Volterra lattice -/

section BilinearToVolterra

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]

/-- **Bilinear-to-Volterra transformation**: if `(τ, τ')` satisfies the Hirota bilinear equation
`τ n * τ' (n + 1) - τ (n + 1) * τ' n = τ (n - 1) * τ (n + 2)` on `S` and `τ k` is nowhere zero
on `S` for all `k : ℤ`, then `Y n x := τ n x * τ (n + 3) x / (τ (n + 1) x * τ (n + 2) x)` solves
the Volterra lattice equation on `S`. -/
theorem isVolterraSolOn_of_isHirotaBilinearOn {τ τ' : ℤ → 𝕜 → 𝕜} {S : Set 𝕜}
    (hτ : IsHirotaBilinearOn τ τ' S) (hτ_ne : ∀ k : ℤ, ∀ x ∈ S, τ k x ≠ 0) :
    IsVolterraSolOn (fun n x ↦ τ n x * τ (n + 3) x / (τ (n + 1) x * τ (n + 2) x)) S := by
  intro n x hx
  have hd0 := (hτ n x hx).1
  have hd1 := (hτ (n + 1) x hx).1
  have hd2 := (hτ (n + 2) x hx).1
  have hd3 := (hτ (n + 3) x hx).1
  have hb0 := (hτ n x hx).2
  have hb2 := (hτ (n + 2) x hx).2
  rw [show n + 2 + 1 = n + 3 by ring, show n + 2 - 1 = n + 1 by ring,
    show n + 2 + 2 = n + 4 by ring] at hb2
  have h0 : τ n x ≠ 0 := hτ_ne n x hx
  have h1 : τ (n + 1) x ≠ 0 := hτ_ne (n + 1) x hx
  have h2 : τ (n + 2) x ≠ 0 := hτ_ne (n + 2) x hx
  have h3 : τ (n + 3) x ≠ 0 := hτ_ne (n + 3) x hx
  have hden : τ (n + 1) x * τ (n + 2) x ≠ 0 := mul_ne_zero h1 h2
  refine ((hd0.fun_mul hd3).div (hd1.fun_mul hd2) hden).congr_deriv ?_
  dsimp only
  rw [show n + 1 + 1 = n + 2 by ring, show n + 1 + 2 = n + 3 by ring,
    show n + 1 + 3 = n + 4 by ring, show n - 1 + 1 = n by ring,
    show n - 1 + 2 = n + 1 by ring, show n - 1 + 3 = n + 2 by ring]
  field_simp [h0, h1, h2, h3]
  linear_combination -τ (n + 2) x * τ (n + 3) x * hb0 + τ n x * τ (n + 1) x * hb2

/-- Global bilinear-to-Volterra transformation on `𝕜`. -/
theorem isVolterraSol_of_isHirotaBilinear {τ τ' : ℤ → 𝕜 → 𝕜}
    (hτ : IsHirotaBilinear τ τ') (hτ_ne : ∀ k : ℤ, ∀ x : 𝕜, τ k x ≠ 0) :
    IsVolterraSol (fun n x ↦ τ n x * τ (n + 3) x / (τ (n + 1) x * τ (n + 2) x)) := by
  rw [← isVolterraSolOn_univ]
  exact isVolterraSolOn_of_isHirotaBilinearOn (isHirotaBilinearOn_univ.mpr hτ)
    (fun k x _ ↦ hτ_ne k x)

end BilinearToVolterra

/-! ### 3. Riccati–Lucas tau-functions and Hirota bilinear identity -/

section RiccatiTau

private lemma linearSeqT_hirota_alg {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0)
    (B : K) (n : ℤ) :
    let T := linearSeqT P Q t₀ t₁ hQ.isUnit
    let B' := (P / Q) * B * (B - P) + P
    (T n - T (n - 1) * B) * (((n + 1 : ℤ) : K) * (T (n + 1) - T n * B) - T n * B') -
        (T (n + 1) - T n * B) * ((n : K) * (T n - T (n - 1) * B) - T (n - 1) * B') =
      (T (n - 1) - T (n - 2) * B) * (T (n + 2) - T (n + 1) * B) := by
  intro T B'
  set c : K := Q * t₀ ^ 2 - P * t₀ * t₁ + t₁ ^ 2
  have hv11 := linearSeqT_vajda_field P Q t₀ t₁ hQ 1 1 (n - 1)
  have hv12_prev := linearSeqT_vajda_field P Q t₀ t₁ hQ 1 2 (n - 2)
  have hv22 := linearSeqT_vajda_field P Q t₀ t₁ hQ 2 2 (n - 2)
  have hv12 := linearSeqT_vajda_field P Q t₀ t₁ hQ 1 2 (n - 1)
  rw [show n - 1 + 1 = n by ring, show n + 1 = n + 1 by rfl] at hv11
  rw [show n - 2 + 1 = n - 1 by ring, show n - 2 + 2 = n by ring,
    show n - 1 + 2 = n + 1 by ring] at hv12_prev
  rw [show n - 2 + 2 = n by ring, show n + 2 = n + 2 by rfl] at hv22
  rw [show n - 1 + 1 = n by ring, show n - 1 + 2 = n + 1 by ring,
    show n + 2 = n + 2 by rfl] at hv12
  simp only [lucasD_one, lucasD_two, mul_one] at hv11 hv12_prev hv22 hv12
  have hq : Q ^ (n - 1) = Q * Q ^ (n - 2) := by
    rw [show n - 1 = 1 + (n - 2) by ring, zpow_add₀ hQ, zpow_one]
  rw [hq] at hv11 hv12
  change (T n - T (n - 1) * B) * (((n + 1 : ℤ) : K) * (T (n + 1) - T n * B) - T n * B') -
      (T (n + 1) - T n * B) * ((n : K) * (T n - T (n - 1) * B) - T (n - 1) * B') =
    (T (n - 1) - T (n - 2) * B) * (T (n + 2) - T (n + 1) * B)
  push_cast
  dsimp only [B']
  apply mul_left_cancel₀ hQ
  field_simp [hQ]
  linear_combination -(P * B * (B - P) + P * Q) * hv11 + Q * B ^ 2 * hv12_prev -
    Q * B * hv22 + Q * hv12

private lemma hirota_tau_mul_exp {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0)
    (B : K) (n : ℤ) (e : ℤ → K)
    (he : e n * e (n + 1) = e (n - 1) * e (n + 2)) :
    let T := linearSeqT P Q t₀ t₁ hQ.isUnit
    let B' := (P / Q) * B * (B - P) + P
    (T n - T (n - 1) * B) * e n *
          ((((n + 1 : ℤ) : K) * (T (n + 1) - T (n + 1 - 1) * B) -
            T (n + 1 - 1) * B') * e (n + 1)) -
        (T (n + 1) - T (n + 1 - 1) * B) * e (n + 1) *
          (((n : K) * (T n - T (n - 1) * B) - T (n - 1) * B') * e n) =
      (T (n - 1) - T (n - 1 - 1) * B) * e (n - 1) *
        ((T (n + 2) - T (n + 2 - 1) * B) * e (n + 2)) := by
  intro T B'
  have halg := linearSeqT_hirota_alg P Q t₀ t₁ hQ B n
  have h1 : n + 1 - 1 = n := by ring
  have h2 : n - 1 - 1 = n - 2 := by ring
  have h3 : n + 2 - 1 = n + 1 := by ring
  rw [h1, h2, h3]
  calc
    (T n - T (n - 1) * B) * e n *
          ((((n + 1 : ℤ) : K) * (T (n + 1) - T n * B) - T n * B') * e (n + 1)) -
        (T (n + 1) - T n * B) * e (n + 1) *
          (((n : K) * (T n - T (n - 1) * B) - T (n - 1) * B') * e n)
        = ((T n - T (n - 1) * B) * (((n + 1 : ℤ) : K) * (T (n + 1) - T n * B) - T n * B') -
            (T (n + 1) - T n * B) * ((n : K) * (T n - T (n - 1) * B) - T (n - 1) * B')) *
          (e n * e (n + 1)) := by ring
    _ = ((T (n - 1) - T (n - 2) * B) * (T (n + 2) - T (n + 1) * B)) *
          (e (n - 1) * e (n + 2)) := by rw [halg, he]
    _ = (T (n - 1) - T (n - 2) * B) * e (n - 1) * ((T (n + 2) - T (n + 1) * B) * e (n + 2)) := by
          ring

/-- The Riccati–Lucas tau-function over `ℝ`:
`τ_n(x) = (T_n - T_{n - 1} * B(x)) * Real.exp (n * x)` where `T = linearSeqT P Q t₀ t₁`. -/
noncomputable def volterraTau (P Q t₀ t₁ : ℝ) (hQ : Q ≠ 0) (B : ℝ → ℝ) (n : ℤ)
    (x : ℝ) : ℝ :=
  (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B x) *
    Real.exp ((n : ℝ) * x)

/-- Explicit defining formula for `Somos.volterraTau`. -/
theorem volterraTau_def (P Q t₀ t₁ : ℝ) (hQ : Q ≠ 0) (B : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    volterraTau P Q t₀ t₁ hQ B n x =
      (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B x) *
        Real.exp ((n : ℝ) * x) := by
  rfl

/-- Time-derivative profile attached to `Somos.volterraTau` when `B` solves
`B' = (P / Q) * B * (B - P) + P`. -/
noncomputable def volterraTauDeriv (P Q t₀ t₁ : ℝ) (hQ : Q ≠ 0) (B : ℝ → ℝ) (n : ℤ)
    (x : ℝ) : ℝ :=
  ((n : ℝ) *
      (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B x) -
    linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * ((P / Q) * B x * (B x - P) + P)) *
    Real.exp ((n : ℝ) * x)

/-- Explicit defining formula for `Somos.volterraTauDeriv`. -/
theorem volterraTauDeriv_def (P Q t₀ t₁ : ℝ) (hQ : Q ≠ 0) (B : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    volterraTauDeriv P Q t₀ t₁ hQ B n x =
      ((n : ℝ) *
          (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B x) -
        linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * ((P / Q) * B x * (B x - P) + P)) *
        Real.exp ((n : ℝ) * x) := by
  rfl

/-- Initial-condition evaluation `volterraTau P Q t₀ t₁ hQ B n 0 = T_n` when `B 0 = 0`. -/
theorem volterraTau_eval_zero {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ} (hB0 : B 0 = 0)
    (n : ℤ) :
    volterraTau P Q t₀ t₁ hQ B n 0 = linearSeqT P Q t₀ t₁ hQ.isUnit n := by
  rw [volterraTau_def, hB0]
  simp

/-- Derivative formula for `Somos.volterraTau` along `S` whenever `B` solves the Riccati equation
`B' = (P / Q) * B * (B - P) + P` on `S`. -/
theorem hasDerivWithinAt_volterraTau {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ} {S : Set ℝ}
    (hB : IsRiccatiSolOn (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B S)
    (n : ℤ) {x : ℝ} (hx : x ∈ S) :
    HasDerivWithinAt (volterraTau P Q t₀ t₁ hQ B n)
      (volterraTauDeriv P Q t₀ t₁ hQ B n x) S x := by
  have hB' : HasDerivWithinAt B ((P / Q) * B x * (B x - P) + P) S x :=
    ((isRiccatiSolOn_iff.mp hB) x hx).congr_deriv (by ring)
  have hlin :
      HasDerivWithinAt
        (fun y ↦ linearSeqT P Q t₀ t₁ hQ.isUnit n -
          linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B y)
        (-linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * ((P / Q) * B x * (B x - P) + P)) S x :=
    ((hasDerivWithinAt_const x S _).sub (hB'.const_mul _)).congr_deriv (by ring)
  have hexp :
      HasDerivWithinAt (fun y : ℝ ↦ Real.exp ((n : ℝ) * y))
        (Real.exp ((n : ℝ) * x) * (n : ℝ)) S x := by
    simpa [mul_one] using ((hasDerivWithinAt_id x S).const_mul (n : ℝ)).exp
  have hfn :
      volterraTau P Q t₀ t₁ hQ B n =
        fun y ↦ (linearSeqT P Q t₀ t₁ hQ.isUnit n -
          linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B y) * Real.exp ((n : ℝ) * y) :=
    funext fun y ↦ volterraTau_def P Q t₀ t₁ hQ B n y
  rw [hfn, volterraTauDeriv_def]
  exact (hlin.fun_mul hexp).congr_deriv (by ring)

/-- The Riccati–Lucas family `Somos.volterraTau` solves the Hirota bilinear differential-difference
equation on `S` whenever `B` solves `B' = (P / Q) * B * (B - P) + P` on `S`. -/
theorem isHirotaBilinearOn_volterraTau {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ} {S : Set ℝ}
    (hB : IsRiccatiSolOn (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B S) :
    IsHirotaBilinearOn (volterraTau P Q t₀ t₁ hQ B) (volterraTauDeriv P Q t₀ t₁ hQ B) S := by
  intro n x hx
  refine ⟨hasDerivWithinAt_volterraTau hQ hB n hx, ?_⟩
  simp only [volterraTau_def, volterraTauDeriv_def]
  refine hirota_tau_mul_exp P Q t₀ t₁ hQ (B x) n (fun k ↦ Real.exp ((k : ℝ) * x)) ?_
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Global version of `Somos.isHirotaBilinearOn_volterraTau` on `ℝ`. -/
theorem isHirotaBilinear_volterraTau {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ}
    (hB : IsRiccatiSol (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B) :
    IsHirotaBilinear (volterraTau P Q t₀ t₁ hQ B) (volterraTauDeriv P Q t₀ t₁ hQ B) := by
  rw [← isHirotaBilinearOn_univ]
  exact isHirotaBilinearOn_volterraTau hQ (hB.isRiccatiSolOn Set.univ)

/-- The Riccati–Lucas tau-function over `ℂ`:
`τ_n(z) = (T_n - T_{n - 1} * B(z)) * Complex.exp (n * z)`. -/
noncomputable def volterraTauComplex (P Q t₀ t₁ : ℂ) (hQ : Q ≠ 0) (B : ℂ → ℂ) (n : ℤ)
    (z : ℂ) : ℂ :=
  (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B z) *
    Complex.exp ((n : ℂ) * z)

/-- Explicit defining formula for `Somos.volterraTauComplex`. -/
theorem volterraTauComplex_def (P Q t₀ t₁ : ℂ) (hQ : Q ≠ 0) (B : ℂ → ℂ) (n : ℤ) (z : ℂ) :
    volterraTauComplex P Q t₀ t₁ hQ B n z =
      (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B z) *
        Complex.exp ((n : ℂ) * z) := by
  rfl

/-- Complex time-derivative profile attached to `Somos.volterraTauComplex`. -/
noncomputable def volterraTauComplexDeriv (P Q t₀ t₁ : ℂ) (hQ : Q ≠ 0) (B : ℂ → ℂ) (n : ℤ)
    (z : ℂ) : ℂ :=
  ((n : ℂ) *
      (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B z) -
    linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * ((P / Q) * B z * (B z - P) + P)) *
    Complex.exp ((n : ℂ) * z)

/-- Explicit defining formula for `Somos.volterraTauComplexDeriv`. -/
theorem volterraTauComplexDeriv_def (P Q t₀ t₁ : ℂ) (hQ : Q ≠ 0) (B : ℂ → ℂ) (n : ℤ)
    (z : ℂ) :
    volterraTauComplexDeriv P Q t₀ t₁ hQ B n z =
      ((n : ℂ) *
          (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B z) -
        linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * ((P / Q) * B z * (B z - P) + P)) *
        Complex.exp ((n : ℂ) * z) := by
  rfl

/-- Initial-condition evaluation `volterraTauComplex P Q t₀ t₁ hQ B n 0 = T_n` when `B 0 = 0`. -/
theorem volterraTauComplex_eval_zero {P Q t₀ t₁ : ℂ} (hQ : Q ≠ 0) {B : ℂ → ℂ} (hB0 : B 0 = 0)
    (n : ℤ) :
    volterraTauComplex P Q t₀ t₁ hQ B n 0 = linearSeqT P Q t₀ t₁ hQ.isUnit n := by
  rw [volterraTauComplex_def, hB0]
  simp

/-- Complex Hirota bilinear theorem on `S ⊆ ℂ` for `Somos.volterraTauComplex`. -/
theorem isHirotaBilinearOn_volterraTauComplex {P Q t₀ t₁ : ℂ} (hQ : Q ≠ 0) {B : ℂ → ℂ}
    {S : Set ℂ}
    (hB : IsRiccatiSolOn (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B S) :
    IsHirotaBilinearOn (volterraTauComplex P Q t₀ t₁ hQ B)
      (volterraTauComplexDeriv P Q t₀ t₁ hQ B) S := by
  intro n z hz
  refine ⟨?_, ?_⟩
  · have hB' : HasDerivWithinAt B ((P / Q) * B z * (B z - P) + P) S z :=
      ((isRiccatiSolOn_iff.mp hB) z hz).congr_deriv (by ring)
    have hlin :
        HasDerivWithinAt
          (fun w ↦ linearSeqT P Q t₀ t₁ hQ.isUnit n -
            linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B w)
          (-linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * ((P / Q) * B z * (B z - P) + P)) S z :=
      ((hasDerivWithinAt_const z S _).sub (hB'.const_mul _)).congr_deriv (by ring)
    have hexp :
        HasDerivWithinAt (fun w : ℂ ↦ Complex.exp ((n : ℂ) * w))
          (Complex.exp ((n : ℂ) * z) * (n : ℂ)) S z := by
      simpa [mul_one] using ((hasDerivWithinAt_id z S).const_mul (n : ℂ)).cexp
    have hfn :
        volterraTauComplex P Q t₀ t₁ hQ B n =
          fun w ↦ (linearSeqT P Q t₀ t₁ hQ.isUnit n -
            linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B w) * Complex.exp ((n : ℂ) * w) :=
      funext fun w ↦ volterraTauComplex_def P Q t₀ t₁ hQ B n w
    rw [hfn, volterraTauComplexDeriv_def]
    exact (hlin.fun_mul hexp).congr_deriv (by ring)
  · simp only [volterraTauComplex_def, volterraTauComplexDeriv_def]
    refine hirota_tau_mul_exp P Q t₀ t₁ hQ (B z) n (fun k ↦ Complex.exp ((k : ℂ) * z)) ?_
    rw [← Complex.exp_add, ← Complex.exp_add]
    congr 1
    push_cast
    ring

/-- Global version of `Somos.isHirotaBilinearOn_volterraTauComplex` on `ℂ`. -/
theorem isHirotaBilinear_volterraTauComplex {P Q t₀ t₁ : ℂ} (hQ : Q ≠ 0) {B : ℂ → ℂ}
    (hB : IsRiccatiSol (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B) :
    IsHirotaBilinear (volterraTauComplex P Q t₀ t₁ hQ B)
      (volterraTauComplexDeriv P Q t₀ t₁ hQ B) := by
  rw [← isHirotaBilinearOn_univ]
  exact isHirotaBilinearOn_volterraTauComplex hQ (hB.isRiccatiSolOn Set.univ)

end RiccatiTau

/-! ### 4. Riccati–Lucas Volterra solutions and Somos-4 consistency -/

section VolterraTauY

/-- The Volterra lattice solution family `Y_n(x) = (T_n - T_{n-1} B(x)) * (T_{n+3} - T_{n+2} B(x))
/ ((T_{n+1} - T_n B(x)) * (T_{n+2} - T_{n+1} B(x)))` over any field `K`. -/
noncomputable def volterraTauY {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0) (B : K → K)
    (n : ℤ) (x : K) : K :=
  let T := linearSeqT P Q t₀ t₁ hQ.isUnit
  (T n - T (n - 1) * B x) * (T (n + 3) - T (n + 2) * B x) /
    ((T (n + 1) - T n * B x) * (T (n + 2) - T (n + 1) * B x))

/-- Explicit defining formula for `Somos.volterraTauY`. -/
theorem volterraTauY_def {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0) (B : K → K)
    (n : ℤ) (x : K) :
    volterraTauY P Q t₀ t₁ hQ B n x =
      (linearSeqT P Q t₀ t₁ hQ.isUnit n - linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B x) *
          (linearSeqT P Q t₀ t₁ hQ.isUnit (n + 3) -
            linearSeqT P Q t₀ t₁ hQ.isUnit (n + 2) * B x) /
        ((linearSeqT P Q t₀ t₁ hQ.isUnit (n + 1) - linearSeqT P Q t₀ t₁ hQ.isUnit n * B x) *
          (linearSeqT P Q t₀ t₁ hQ.isUnit (n + 2) -
            linearSeqT P Q t₀ t₁ hQ.isUnit (n + 1) * B x)) := by
  rfl

/-- Evaluation of `Somos.volterraTauY` at `x = 0` when `B 0 = 0`, recovering the initial data
`T n * T (n + 3) / (T (n + 1) * T (n + 2))`. -/
theorem volterraTauY_eval_zero {K : Type*} [Field K] {P Q t₀ t₁ : K} (hQ : Q ≠ 0) {B : K → K}
    (hB0 : B 0 = 0) (n : ℤ) :
    let T := linearSeqT P Q t₀ t₁ hQ.isUnit
    volterraTauY P Q t₀ t₁ hQ B n 0 = T n * T (n + 3) / (T (n + 1) * T (n + 2)) := by
  rw [volterraTauY_def, hB0]
  simp

private lemma volterraTauY_div_cancel {K : Type*} [Field K] (a b c d e0 e1 e2 e3 : K)
    (he : e0 * e3 = e1 * e2) (he1 : e1 ≠ 0) (he2 : e2 ≠ 0) :
    a * b / (c * d) = (a * e0) * (b * e3) / ((c * e1) * (d * e2)) := by
  have hnum : (a * e0) * (b * e3) = (a * b) * (e0 * e3) := by ring
  have hden : (c * e1) * (d * e2) = (c * d) * (e1 * e2) := by ring
  rw [hnum, hden, he, mul_div_mul_right _ _ (mul_ne_zero he1 he2)]

/-- Exponential cancellation identifying `Somos.volterraTauY` with the Hirota ratio
`τ n x * τ (n + 3) x / (τ (n + 1) x * τ (n + 2) x)` over `ℝ`. -/
theorem volterraTauY_eq_div_tau (P Q t₀ t₁ : ℝ) (hQ : Q ≠ 0) (B : ℝ → ℝ) (n : ℤ) (x : ℝ) :
    volterraTauY P Q t₀ t₁ hQ B n x =
      volterraTau P Q t₀ t₁ hQ B n x * volterraTau P Q t₀ t₁ hQ B (n + 3) x /
        (volterraTau P Q t₀ t₁ hQ B (n + 1) x * volterraTau P Q t₀ t₁ hQ B (n + 2) x) := by
  simp only [volterraTauY_def, volterraTau_def, show n + 3 - 1 = n + 2 by ring,
    show n + 1 - 1 = n by ring, show n + 2 - 1 = n + 1 by ring]
  refine volterraTauY_div_cancel _ _ _ _ _ _ _ _ ?_ (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  push_cast
  ring

/-- Complex exponential cancellation identifying `Somos.volterraTauY` with the Hirota ratio of
`Somos.volterraTauComplex`. -/
theorem volterraTauY_eq_div_tauComplex (P Q t₀ t₁ : ℂ) (hQ : Q ≠ 0) (B : ℂ → ℂ) (n : ℤ)
    (z : ℂ) :
    volterraTauY P Q t₀ t₁ hQ B n z =
      volterraTauComplex P Q t₀ t₁ hQ B n z * volterraTauComplex P Q t₀ t₁ hQ B (n + 3) z /
        (volterraTauComplex P Q t₀ t₁ hQ B (n + 1) z *
          volterraTauComplex P Q t₀ t₁ hQ B (n + 2) z) := by
  simp only [volterraTauY_def, volterraTauComplex_def, show n + 3 - 1 = n + 2 by ring,
    show n + 1 - 1 = n by ring, show n + 2 - 1 = n + 1 by ring]
  refine volterraTauY_div_cancel _ _ _ _ _ _ _ _ ?_ (Complex.exp_ne_zero _) (Complex.exp_ne_zero _)
  rw [← Complex.exp_add, ← Complex.exp_add]
  congr 1
  push_cast
  ring

/-- Whenever `B` solves `B' = (P / Q) * B * (B - P) + P` on `S ⊆ ℝ` and `T k - T (k - 1) * B x`
is nonvanishing on `S` for all `k : ℤ`, `Somos.volterraTauY` solves the Volterra lattice on `S`. -/
theorem isVolterraSolOn_volterraTauY {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ} {S : Set ℝ}
    (hB : IsRiccatiSolOn (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B S)
    (hne : ∀ k : ℤ, ∀ x ∈ S,
      linearSeqT P Q t₀ t₁ hQ.isUnit k - linearSeqT P Q t₀ t₁ hQ.isUnit (k - 1) * B x ≠ 0) :
    IsVolterraSolOn (volterraTauY P Q t₀ t₁ hQ B) S := by
  have hτ : IsHirotaBilinearOn (volterraTau P Q t₀ t₁ hQ B)
      (volterraTauDeriv P Q t₀ t₁ hQ B) S :=
    isHirotaBilinearOn_volterraTau hQ hB
  have hτ_ne : ∀ k : ℤ, ∀ x ∈ S, volterraTau P Q t₀ t₁ hQ B k x ≠ 0 := fun k x hx ↦ by
    rw [volterraTau_def]
    exact mul_ne_zero (hne k x hx) (Real.exp_ne_zero _)
  have hdiv := isVolterraSolOn_of_isHirotaBilinearOn hτ hτ_ne
  exact hdiv.congr fun n x _ ↦ (volterraTauY_eq_div_tau P Q t₀ t₁ hQ B n x).symm

/-- Global version of `Somos.isVolterraSolOn_volterraTauY` on `ℝ`. -/
theorem isVolterraSol_volterraTauY {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ}
    (hB : IsRiccatiSol (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B)
    (hne : ∀ k : ℤ, ∀ x : ℝ,
      linearSeqT P Q t₀ t₁ hQ.isUnit k - linearSeqT P Q t₀ t₁ hQ.isUnit (k - 1) * B x ≠ 0) :
    IsVolterraSol (volterraTauY P Q t₀ t₁ hQ B) := by
  rw [← isVolterraSolOn_univ]
  exact isVolterraSolOn_volterraTauY hQ (hB.isRiccatiSolOn Set.univ) (fun k x _ ↦ hne k x)

/-- Complex version of `Somos.isVolterraSolOn_volterraTauY` on `S ⊆ ℂ`. -/
theorem isVolterraSolOn_volterraTauY_complex {P Q t₀ t₁ : ℂ} (hQ : Q ≠ 0) {B : ℂ → ℂ} {S : Set ℂ}
    (hB : IsRiccatiSolOn (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B S)
    (hne : ∀ k : ℤ, ∀ z ∈ S,
      linearSeqT P Q t₀ t₁ hQ.isUnit k - linearSeqT P Q t₀ t₁ hQ.isUnit (k - 1) * B z ≠ 0) :
    IsVolterraSolOn (volterraTauY P Q t₀ t₁ hQ B) S := by
  have hτ : IsHirotaBilinearOn (volterraTauComplex P Q t₀ t₁ hQ B)
      (volterraTauComplexDeriv P Q t₀ t₁ hQ B) S :=
    isHirotaBilinearOn_volterraTauComplex hQ hB
  have hτ_ne : ∀ k : ℤ, ∀ z ∈ S, volterraTauComplex P Q t₀ t₁ hQ B k z ≠ 0 := fun k z hz ↦ by
    rw [volterraTauComplex_def]
    exact mul_ne_zero (hne k z hz) (Complex.exp_ne_zero _)
  have hdiv := isVolterraSolOn_of_isHirotaBilinearOn hτ hτ_ne
  exact hdiv.congr fun n z _ ↦ (volterraTauY_eq_div_tauComplex P Q t₀ t₁ hQ B n z).symm

/-- Global complex version of `Somos.isVolterraSolOn_volterraTauY_complex` on `ℂ`. -/
theorem isVolterraSol_volterraTauY_complex {P Q t₀ t₁ : ℂ} (hQ : Q ≠ 0) {B : ℂ → ℂ}
    (hB : IsRiccatiSol (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B)
    (hne : ∀ k : ℤ, ∀ z : ℂ,
      linearSeqT P Q t₀ t₁ hQ.isUnit k - linearSeqT P Q t₀ t₁ hQ.isUnit (k - 1) * B z ≠ 0) :
    IsVolterraSol (volterraTauY P Q t₀ t₁ hQ B) := by
  rw [← isVolterraSolOn_univ]
  exact isVolterraSolOn_volterraTauY_complex hQ (hB.isRiccatiSolOn Set.univ)
    (fun k z _ ↦ hne k z)

/-- Cauchy-problem packaging for `Somos.volterraTauY` on a subset `S ⊆ ℝ` containing `0`: under
the Riccati equation for `B`, nonvanishing of `T k - T (k - 1) * B x` on `S`, and `B 0 = 0`,
`volterraTauY` solves the Volterra lattice on `S`, matches
`T n * T (n + 3) / (T (n + 1) * T (n + 2))` at `x = 0`, and guarantees every `T k` is nonzero. -/
theorem volterraTauY_cauchy {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ} {S : Set ℝ}
    (hB : IsRiccatiSolOn (fun _ ↦ P) (fun _ ↦ -(P ^ 2 / Q)) (fun _ ↦ P / Q) B S)
    (hne : ∀ k : ℤ, ∀ x ∈ S,
      linearSeqT P Q t₀ t₁ hQ.isUnit k - linearSeqT P Q t₀ t₁ hQ.isUnit (k - 1) * B x ≠ 0)
    (h0 : (0 : ℝ) ∈ S) (hB0 : B 0 = 0) :
    let T := linearSeqT P Q t₀ t₁ hQ.isUnit
    let Y := volterraTauY P Q t₀ t₁ hQ B
    IsVolterraSolOn Y S ∧
      (∀ n : ℤ, Y n 0 = T n * T (n + 3) / (T (n + 1) * T (n + 2))) ∧
      (∀ k : ℤ, T k ≠ 0) := by
  refine ⟨isVolterraSolOn_volterraTauY hQ hB hne,
    fun n ↦ volterraTauY_eval_zero hQ hB0 n, fun k ↦ ?_⟩
  have hk := hne k 0 h0
  simpa [hB0] using hk

private lemma eq_of_rec_two {K : Type*} [Field K] {P Q : K} (hQ : Q ≠ 0) (X Y : ℤ → K)
    (hX : ∀ n : ℤ, X (n + 2) = P * X (n + 1) - Q * X n)
    (hY : ∀ n : ℤ, Y (n + 2) = P * Y (n + 1) - Q * Y n)
    (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) (n : ℤ) : X n = Y n := by
  have hpair : ∀ k : ℤ, X k = Y k ∧ X (k + 1) = Y (k + 1) := by
    intro k
    refine Int.induction_on k ⟨h0, h1⟩ ?_ ?_
    · intro m ihm
      refine ⟨ihm.2, ?_⟩
      rw [show ((m : ℤ) + 1) + 1 = (m : ℤ) + 2 by ring, hX, hY, ihm.1, ihm.2]
    · intro m ihm
      refine ⟨?_, ?_⟩
      · have hXm := hX (-(m : ℤ) - 1)
        have hYm := hY (-(m : ℤ) - 1)
        rw [show -(m : ℤ) - 1 + 2 = -(m : ℤ) + 1 by ring,
          show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring] at hXm hYm
        apply mul_left_cancel₀ hQ
        linear_combination hXm - hYm + P * ihm.1 - ihm.2
      · rw [show -(m : ℤ) - 1 + 1 = -(m : ℤ) by ring]
        exact ihm.1
  exact (hpair n).1

/-- For any fixed scalar `B : K`, the shifted sequence `n ↦ T n - T (n - 1) * B` is itself a
second-order linear sequence with the same parameters `(P, Q)` and initial data
`(T 0 - T (-1) * B, T 1 - T 0 * B)`. -/
theorem linearSeqT_shift_sub_eq {K : Type*} [Field K] (P Q t₀ t₁ : K) (hQ : Q ≠ 0) (B : K)
    (n : ℤ) :
    let T := linearSeqT P Q t₀ t₁ hQ.isUnit
    T n - T (n - 1) * B = linearSeqT P Q (T 0 - T (-1) * B) (T 1 - T 0 * B) hQ.isUnit n := by
  intro T
  refine eq_of_rec_two hQ (fun k ↦ T k - T (k - 1) * B)
    (linearSeqT P Q (T 0 - T (-1) * B) (T 1 - T 0 * B) hQ.isUnit) (fun k ↦ ?_)
    (fun k ↦ linearSeqT_add_two P Q (T 0 - T (-1) * B) (T 1 - T 0 * B) hQ.isUnit k)
    (by simp [T]) (by simp [T]) n
  have h1 := linearSeqT_add_two P Q t₀ t₁ hQ.isUnit k
  have h0 := linearSeqT_add_two P Q t₀ t₁ hQ.isUnit (k - 1)
  rw [show k - 1 + 2 = k + 1 by ring, show k - 1 + 1 = k by ring] at h0
  rw [show k + 2 - 1 = k + 1 by ring, show k + 1 - 1 = k by ring]
  change T (k + 2) - T (k + 1) * B = P * (T (k + 1) - T k * B) - Q * (T k - T (k - 1) * B)
  linear_combination h1 - B * h0

/-- At every fixed `x : ℝ`, the sequence `n ↦ volterraTau P Q t₀ t₁ hQ B n x` satisfies the same
degenerate Somos-4 recurrence `IsSomosFour (P ^ 2 / Q) (-(P ^ 2 - Q) / Q)` as `T`. -/
theorem volterraTau_isSomosFour (P Q t₀ t₁ : ℝ) (hQ : Q ≠ 0) (B : ℝ → ℝ) (x : ℝ) :
    IsSomosFour (P ^ 2 / Q) (-(P ^ 2 - Q) / Q) (fun n ↦ volterraTau P Q t₀ t₁ hQ B n x) := by
  let T := linearSeqT P Q t₀ t₁ hQ.isUnit
  let U := linearSeqT P Q (T 0 - T (-1) * B x) (T 1 - T 0 * B x) hQ.isUnit
  have hU : IsSomosFour (P ^ 2 / Q) (-(P ^ 2 - Q) / Q) U :=
    linearSeqT_isSomosFour_field P Q (T 0 - T (-1) * B x) (T 1 - T 0 * B x) hQ
  rw [isSomosFour_iff] at hU ⊢
  intro n
  have hUn := hU n
  have hshift (k : ℤ) :
      volterraTau P Q t₀ t₁ hQ B k x = U k * Real.exp ((k : ℝ) * x) := by
    rw [volterraTau_def, linearSeqT_shift_sub_eq P Q t₀ t₁ hQ (B x) k]
  rw [hshift n, hshift (n + 4), hshift (n + 1), hshift (n + 3), hshift (n + 2)]
  have he (a b c d : ℤ) (hab : a + b = c + d) :
      Real.exp ((a : ℝ) * x) * Real.exp ((b : ℝ) * x) =
        Real.exp ((c : ℝ) * x) * Real.exp ((d : ℝ) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hcast : ((a : ℝ) + (b : ℝ)) = ((c : ℝ) + (d : ℝ)) := by exact_mod_cast hab
    linear_combination x * hcast
  have he1 := he n (n + 4) (n + 1) (n + 3) (by ring)
  have he2 := he n (n + 4) (n + 2) (n + 2) (by ring)
  calc
    U n * Real.exp ((n : ℝ) * x) * (U (n + 4) * Real.exp (((n + 4 : ℤ) : ℝ) * x))
        = (U n * U (n + 4)) * (Real.exp ((n : ℝ) * x) * Real.exp (((n + 4 : ℤ) : ℝ) * x)) := by
            ring
    _ = (P ^ 2 / Q * U (n + 1) * U (n + 3)) *
            (Real.exp (((n + 1 : ℤ) : ℝ) * x) * Real.exp (((n + 3 : ℤ) : ℝ) * x)) +
          (-(P ^ 2 - Q) / Q * U (n + 2) ^ 2) *
            (Real.exp (((n + 2 : ℤ) : ℝ) * x) * Real.exp (((n + 2 : ℤ) : ℝ) * x)) := by
          rw [hUn, add_mul]
          rw [he1]
          nth_rw 2 [← he1]
          rw [he2]
    _ = (P ^ 2 / Q) * (U (n + 1) * Real.exp (((n + 1 : ℤ) : ℝ) * x)) *
          (U (n + 3) * Real.exp (((n + 3 : ℤ) : ℝ) * x)) +
        (-(P ^ 2 - Q) / Q) * (U (n + 2) * Real.exp (((n + 2 : ℤ) : ℝ) * x)) ^ 2 := by
          ring

/-- At every fixed `x : ℝ` and index `n : ℤ` where four consecutive factors
`T (n + j) - T (n + j - 1) * B x` (`j = 0, 1, 2, 3`) are nonzero, the Somos-4 first integral
`Somos.somosFourInvariant` of `fun k ↦ volterraTau P Q t₀ t₁ hQ B k x` equals the time-independent
value `(P ^ 2 + 2 * Q) / Q`. -/
theorem somosFourInvariant_volterraTau {P Q t₀ t₁ : ℝ} (hQ : Q ≠ 0) {B : ℝ → ℝ} {x : ℝ} {n : ℤ}
    (hn0 : linearSeqT P Q t₀ t₁ hQ.isUnit n -
      linearSeqT P Q t₀ t₁ hQ.isUnit (n - 1) * B x ≠ 0)
    (hn1 : linearSeqT P Q t₀ t₁ hQ.isUnit (n + 1) -
      linearSeqT P Q t₀ t₁ hQ.isUnit n * B x ≠ 0)
    (hn2 : linearSeqT P Q t₀ t₁ hQ.isUnit (n + 2) -
      linearSeqT P Q t₀ t₁ hQ.isUnit (n + 1) * B x ≠ 0)
    (hn3 : linearSeqT P Q t₀ t₁ hQ.isUnit (n + 3) -
      linearSeqT P Q t₀ t₁ hQ.isUnit (n + 2) * B x ≠ 0) :
    somosFourInvariant (P ^ 2 / Q) (-(P ^ 2 - Q) / Q)
      (fun k ↦ volterraTau P Q t₀ t₁ hQ B k x) n = (P ^ 2 + 2 * Q) / Q := by
  let T := linearSeqT P Q t₀ t₁ hQ.isUnit
  let U := linearSeqT P Q (T 0 - T (-1) * B x) (T 1 - T 0 * B x) hQ.isUnit
  have hshift (k : ℤ) :
      volterraTau P Q t₀ t₁ hQ B k x = U k * Real.exp ((k : ℝ) * x) := by
    rw [volterraTau_def, linearSeqT_shift_sub_eq P Q t₀ t₁ hQ (B x) k]
  have hu0 : U n ≠ 0 := by dsimp only [U]; rwa [← linearSeqT_shift_sub_eq P Q t₀ t₁ hQ (B x) n]
  have hu1 : U (n + 1) ≠ 0 := by
    dsimp only [U]
    rw [← linearSeqT_shift_sub_eq P Q t₀ t₁ hQ (B x) (n + 1), show n + 1 - 1 = n by ring]; exact hn1
  have hu2 : U (n + 2) ≠ 0 := by
    dsimp only [U]
    rw [← linearSeqT_shift_sub_eq P Q t₀ t₁ hQ (B x) (n + 2), show n + 2 - 1 = n + 1 by ring]
    exact hn2
  have hu3 : U (n + 3) ≠ 0 := by
    dsimp only [U]
    rw [← linearSeqT_shift_sub_eq P Q t₀ t₁ hQ (B x) (n + 3), show n + 3 - 1 = n + 2 by ring]
    exact hn3
  have hinv := somosFourInvariant_linearSeqT (P := P) (Q := Q)
    (t₀ := T 0 - T (-1) * B x) (t₁ := T 1 - T 0 * B x) hQ hu0 hu1 hu2 hu3
  rw [← hinv, somosFourInvariant_def, somosFourInvariant_def]
  simp only [hshift]
  have hexp (a b c d : ℤ) (hab : a + b = c + d) :
      Real.exp ((a : ℝ) * x) * Real.exp ((b : ℝ) * x) =
        Real.exp ((c : ℝ) * x) * Real.exp ((d : ℝ) * x) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    have hcast : ((a : ℝ) + (b : ℝ)) = ((c : ℝ) + (d : ℝ)) := by exact_mod_cast hab
    linear_combination x * hcast
  have hcancel {a b c d p q r s : ℝ} (hpq : p * q = r * s) (hr : r ≠ 0) (hs : s ≠ 0) :
      (a * p) * (b * q) / ((c * r) * (d * s)) = a * b / (c * d) :=
    (volterraTauY_div_cancel a b c d p r s q hpq hr hs).symm
  have hcancel_sq {a u v w p r s : ℝ} (hp : p ^ 2 = r * s) (hr : r ≠ 0) (hs : s ≠ 0) :
      a * (u * p) ^ 2 / ((v * r) * (w * s)) = a * u ^ 2 / (v * w) := by
    rw [show a * (u * p) ^ 2 = (a * u ^ 2) * (p ^ 2) by ring,
      show (v * r) * (w * s) = (v * w) * (r * s) by ring, hp,
      mul_div_mul_right _ _ (mul_ne_zero hr hs)]
  have hcancel4 {a u₁ u₂ v w p q r s : ℝ} (hpq : p * q = r * s) (hr : r ≠ 0) (hs : s ≠ 0) :
      a * (u₁ * p) * (u₂ * q) / ((v * r) * (w * s)) = a * u₁ * u₂ / (v * w) := by
    rw [show a * (u₁ * p) * (u₂ * q) = (a * u₁ * u₂) * (p * q) by ring,
      show (v * r) * (w * s) = (v * w) * (r * s) by ring, hpq,
      mul_div_mul_right _ _ (mul_ne_zero hr hs)]
  have ht1 :
      (U n * Real.exp ((n : ℝ) * x)) * (U (n + 3) * Real.exp (((n + 3 : ℤ) : ℝ) * x)) /
          ((U (n + 1) * Real.exp (((n + 1 : ℤ) : ℝ) * x)) *
            (U (n + 2) * Real.exp (((n + 2 : ℤ) : ℝ) * x))) =
        U n * U (n + 3) / (U (n + 1) * U (n + 2)) :=
    hcancel (hexp n (n + 3) (n + 1) (n + 2) (by ring)) (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have ht2 :
      (P ^ 2 / Q) * (U (n + 1) * Real.exp (((n + 1 : ℤ) : ℝ) * x)) ^ 2 /
          ((U n * Real.exp ((n : ℝ) * x)) * (U (n + 2) * Real.exp (((n + 2 : ℤ) : ℝ) * x))) =
        (P ^ 2 / Q) * U (n + 1) ^ 2 / (U n * U (n + 2)) :=
    hcancel_sq (by rw [sq]; exact hexp (n + 1) (n + 1) n (n + 2) (by ring))
      (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have ht3 :
      (P ^ 2 / Q) * (U (n + 2) * Real.exp (((n + 2 : ℤ) : ℝ) * x)) ^ 2 /
          ((U (n + 1) * Real.exp (((n + 1 : ℤ) : ℝ) * x)) *
            (U (n + 3) * Real.exp (((n + 3 : ℤ) : ℝ) * x))) =
        (P ^ 2 / Q) * U (n + 2) ^ 2 / (U (n + 1) * U (n + 3)) :=
    hcancel_sq (by rw [sq]; exact hexp (n + 2) (n + 2) (n + 1) (n + 3) (by ring))
      (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  have ht4 :
      (-(P ^ 2 - Q) / Q) * (U (n + 1) * Real.exp (((n + 1 : ℤ) : ℝ) * x)) *
          (U (n + 2) * Real.exp (((n + 2 : ℤ) : ℝ) * x)) /
          ((U n * Real.exp ((n : ℝ) * x)) * (U (n + 3) * Real.exp (((n + 3 : ℤ) : ℝ) * x))) =
        (-(P ^ 2 - Q) / Q) * U (n + 1) * U (n + 2) / (U n * U (n + 3)) :=
    hcancel4 (hexp (n + 1) (n + 2) n (n + 3) (by ring)) (Real.exp_ne_zero _) (Real.exp_ne_zero _)
  rw [ht1, ht2, ht3, ht4]

end VolterraTauY

/-! ### 5. Non-vacuity, physical positivity witness, and negative checks -/

section Witness

/-- Explicit Riccati solution `B(x) = (2 e^{3x/2} - 2) / (2 e^{3x/2} - 1)` for `(P, Q) = (3, 2)`
satisfying `B(0) = 0` and remaining bounded in `[0, 1)` on `[0, ∞)`. -/
noncomputable def volterraWitnessB (x : ℝ) : ℝ :=
  (2 * Real.exp (3 / 2 * x) - 2) / (2 * Real.exp (3 / 2 * x) - 1)

/-- Explicit defining formula for `Somos.volterraWitnessB`. -/
theorem volterraWitnessB_def (x : ℝ) :
    volterraWitnessB x =
      (2 * Real.exp (3 / 2 * x) - 2) / (2 * Real.exp (3 / 2 * x) - 1) := by
  rfl

/-- Initial value `volterraWitnessB 0 = 0`. -/
@[simp]
theorem volterraWitnessB_zero : volterraWitnessB 0 = 0 := by
  rw [volterraWitnessB_def]
  norm_num

/-- For every `x ≥ 0`, `Somos.volterraWitnessB x` lies in `[0, 1)`. -/
theorem volterraWitnessB_bounds {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ volterraWitnessB x ∧ volterraWitnessB x < 1 := by
  have hexp : 1 ≤ Real.exp (3 / 2 * x) := Real.one_le_exp (by positivity)
  have hden : 0 < 2 * Real.exp (3 / 2 * x) - 1 := by linarith
  rw [volterraWitnessB_def]
  refine ⟨div_nonneg (by linarith) hden.le, (div_lt_one hden).mpr (by linarith)⟩

/-- `Somos.volterraWitnessB` solves the Riccati equation `B' = (3 / 2) * B * (B - 3) + 3` on its
regular domain `{x : ℝ | 2 * Real.exp (3 / 2 * x) - 1 ≠ 0}`. -/
theorem isRiccatiSolOn_volterraWitnessB :
    IsRiccatiSolOn (fun _ ↦ (3 : ℝ)) (fun _ ↦ -((3 : ℝ) ^ 2 / 2)) (fun _ ↦ (3 : ℝ) / 2)
      volterraWitnessB {x : ℝ | 2 * Real.exp (3 / 2 * x) - 1 ≠ 0} := by
  rw [isRiccatiSolOn_iff]
  intro x hx
  have hden : 2 * Real.exp (3 / 2 * x) - 1 ≠ 0 := hx
  have hexp : HasDerivAt (fun y : ℝ ↦ Real.exp (3 / 2 * y))
      (Real.exp (3 / 2 * x) * (3 / 2)) x := by
    have hm : HasDerivAt (fun y : ℝ ↦ 3 / 2 * y) (3 / 2 * 1) x :=
      (hasDerivAt_id x).const_mul (3 / 2 : ℝ)
    simpa [mul_one] using hm.exp
  have hnum : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp (3 / 2 * y) - 2)
      (2 * (Real.exp (3 / 2 * x) * (3 / 2))) x :=
    (hexp.const_mul 2).sub_const 2
  have hden_deriv : HasDerivAt (fun y : ℝ ↦ 2 * Real.exp (3 / 2 * y) - 1)
      (2 * (Real.exp (3 / 2 * x) * (3 / 2))) x :=
    (hexp.const_mul 2).sub_const 1
  have hfun : volterraWitnessB =
      fun y ↦ (2 * Real.exp (3 / 2 * y) - 2) / (2 * Real.exp (3 / 2 * y) - 1) :=
    funext fun y ↦ volterraWitnessB_def y
  rw [hfun]
  refine (hnum.div hden_deriv hden).hasDerivWithinAt.congr_deriv ?_
  dsimp only
  have halg (E : ℝ) (hE : 2 * E - 1 ≠ 0) :
      (2 * (E * (3 / 2)) * (2 * E - 1) - (2 * E - 2) * (2 * (E * (3 / 2)))) / (2 * E - 1) ^ 2 =
        3 + -(3 ^ 2 / 2) * ((2 * E - 2) / (2 * E - 1)) +
          3 / 2 * ((2 * E - 2) / (2 * E - 1)) ^ 2 := by
    field_simp [hE]
    ring
  exact halg (Real.exp (3 / 2 * x)) hden

/-- `Somos.volterraWitnessB` solves the Riccati equation `B' = (3 / 2) * B * (B - 3) + 3` on
`Set.Ici (0 : ℝ)`. -/
theorem isRiccatiSolOn_volterraWitnessB_Ici :
    IsRiccatiSolOn (fun _ ↦ (3 : ℝ)) (fun _ ↦ -((3 : ℝ) ^ 2 / 2)) (fun _ ↦ (3 : ℝ) / 2)
      volterraWitnessB (Set.Ici (0 : ℝ)) :=
  isRiccatiSolOn_volterraWitnessB.mono fun x hx ↦ by
    have hexp : 1 ≤ Real.exp (3 / 2 * x) := Real.one_le_exp (by linarith [Set.mem_Ici.mp hx])
    change 2 * Real.exp (3 / 2 * x) - 1 ≠ 0
    linarith

/-- Closed form `T n = 2 + 2 ^ n` for `(P, Q, t₀, t₁) = (3, 2, 3, 4)` over `ℝ`. -/
theorem linearSeqT_three_two_three_four (n : ℤ) :
    linearSeqT (3 : ℝ) 2 3 4 (by norm_num) n = 2 + (2 : ℝ) ^ n := by
  refine eq_of_rec_two (P := (3 : ℝ)) (Q := 2) (by norm_num)
    (linearSeqT (3 : ℝ) 2 3 4 (by norm_num)) (fun k ↦ 2 + (2 : ℝ) ^ k)
    (fun k ↦ linearSeqT_add_two (3 : ℝ) 2 3 4 (by norm_num) k)
    (fun k ↦ ?_) (by simp; norm_num) (by simp; norm_num) n
  have h1 : (2 : ℝ) ^ (k + 1) = 2 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num), zpow_one]; ring
  have h2 : (2 : ℝ) ^ (k + 2) = 4 * (2 : ℝ) ^ k := by
    rw [zpow_add₀ (by norm_num), show ((2 : ℤ) : ℤ) = 2 by rfl]; norm_num; ring
  rw [h2, h1]
  ring

/-- Global positivity of `T n - T (n - 1) * volterraWitnessB x` on `Set.Ici (0 : ℝ)` for
`(P, Q, t₀, t₁) = (3, 2, 3, 4)`. -/
theorem volterraWitness_tau_pos {n : ℤ} {x : ℝ} (hx : x ∈ Set.Ici (0 : ℝ)) :
    0 < linearSeqT (3 : ℝ) 2 3 4 (by norm_num) n -
      linearSeqT (3 : ℝ) 2 3 4 (by norm_num) (n - 1) * volterraWitnessB x := by
  rw [linearSeqT_three_two_three_four n, linearSeqT_three_two_three_four (n - 1)]
  have hp : (0 : ℝ) < (2 : ℝ) ^ (n - 1) := zpow_pos (by norm_num) (n - 1)
  have hpow : (2 : ℝ) ^ n = 2 * (2 : ℝ) ^ (n - 1) := by
    nth_rw 1 [show n = (n - 1) + 1 by ring]
    rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
  have hTprev_pos : 0 < 2 + (2 : ℝ) ^ (n - 1) := by linarith
  have hT_lt : 2 + (2 : ℝ) ^ (n - 1) < 2 + (2 : ℝ) ^ n := by rw [hpow]; linarith
  have hB_lt : volterraWitnessB x < 1 := (volterraWitnessB_bounds hx).2
  have hmul : (2 + (2 : ℝ) ^ (n - 1)) * volterraWitnessB x < 2 + (2 : ℝ) ^ (n - 1) := by
    nlinarith
  linarith

/-- **Physical positivity and non-triviality witness**: at `(P, Q, t₀, t₁) = (3, 2, 3, 4)` and
`B = Somos.volterraWitnessB` on `Set.Ici (0 : ℝ)`, `Y = Somos.volterraTauY` satisfies the Volterra
lattice on `[0, ∞)`, is strictly positive everywhere (`0 < Y n x`), attains initial values
`Y 0 0 = 5 / 4`, `Y 1 0 = 6 / 5`, `Y (-1) 0 = 5 / 4`, has nonvanishing initial derivative
`Y 0' 0 = -1 / 16 ≠ 0`, and has `τ n 0 = 2 + 2 ^ n`. -/
theorem volterraWitness_physical_pos :
    let Y := volterraTauY (3 : ℝ) 2 3 4 (by norm_num) volterraWitnessB
    let τ := volterraTau (3 : ℝ) 2 3 4 (by norm_num) volterraWitnessB
    IsVolterraSolOn Y (Set.Ici 0) ∧
      (∀ n : ℤ, ∀ x ∈ Set.Ici (0 : ℝ), 0 < Y n x) ∧
      (Y 0 0 = 5 / 4 ∧ Y 1 0 = 6 / 5 ∧ Y (-1) 0 = 5 / 4) ∧
      (HasDerivWithinAt (Y 0) (-1 / 16) (Set.Ici 0) 0 ∧
        derivWithin (Y 0) (Set.Ici 0) 0 = -1 / 16 ∧
        derivWithin (Y 0) (Set.Ici 0) 0 ≠ 0) ∧
      (∀ n : ℤ, τ n 0 = 2 + (2 : ℝ) ^ n) := by
  intro Y τ
  have hne : ∀ k : ℤ, ∀ x ∈ Set.Ici (0 : ℝ),
      linearSeqT (3 : ℝ) 2 3 4 (by norm_num) k -
        linearSeqT (3 : ℝ) 2 3 4 (by norm_num) (k - 1) * volterraWitnessB x ≠ 0 :=
    fun _ _ hx ↦ (volterraWitness_tau_pos hx).ne'
  have hsol : IsVolterraSolOn Y (Set.Ici 0) :=
    isVolterraSolOn_volterraTauY (by norm_num) isRiccatiSolOn_volterraWitnessB_Ici hne
  have hpos : ∀ n : ℤ, ∀ x ∈ Set.Ici (0 : ℝ), 0 < Y n x := by
    intro n x hx
    dsimp only [Y]
    rw [volterraTauY_def]
    have h0 := volterraWitness_tau_pos (n := n) hx
    have h1 := volterraWitness_tau_pos (n := n + 1) hx
    have h2 := volterraWitness_tau_pos (n := n + 2) hx
    have h3 := volterraWitness_tau_pos (n := n + 3) hx
    rw [show n + 1 - 1 = n by ring] at h1
    rw [show n + 2 - 1 = n + 1 by ring] at h2
    rw [show n + 3 - 1 = n + 2 by ring] at h3
    positivity
  have hY0 : Y 0 0 = 5 / 4 := by
    dsimp only [Y]
    rw [volterraTauY_eval_zero (by norm_num) volterraWitnessB_zero 0]
    simp only [linearSeqT_three_two_three_four, zero_add]
    norm_num
  have hY1 : Y 1 0 = 6 / 5 := by
    dsimp only [Y]
    rw [volterraTauY_eval_zero (by norm_num) volterraWitnessB_zero 1]
    simp only [linearSeqT_three_two_three_four, show (1 : ℤ) + 3 = 4 by rfl,
      show (1 : ℤ) + 1 = 2 by rfl, show (1 : ℤ) + 2 = 3 by rfl]
    norm_num
  have hYm1 : Y (-1) 0 = 5 / 4 := by
    dsimp only [Y]
    rw [volterraTauY_eval_zero (by norm_num) volterraWitnessB_zero (-1)]
    simp only [linearSeqT_three_two_three_four, show (-1 : ℤ) + 3 = 2 by rfl,
      show (-1 : ℤ) + 1 = 0 by rfl, show (-1 : ℤ) + 2 = 1 by rfl]
    norm_num
  have hderiv : HasDerivWithinAt (Y 0) (-1 / 16) (Set.Ici 0) 0 := by
    have hd := (isVolterraSolOn_iff.mp hsol) 0 0 Set.self_mem_Ici
    rw [show (0 : ℤ) + 1 = 1 by rfl, show (0 : ℤ) - 1 = -1 by rfl, hY0, hY1, hYm1] at hd
    exact hd.congr_deriv (by norm_num)
  have hdw : derivWithin (Y 0) (Set.Ici 0) 0 = -1 / 16 :=
    hderiv.derivWithin (uniqueDiffWithinAt_Ici 0)
  have htau : ∀ n : ℤ, τ n 0 = 2 + (2 : ℝ) ^ n := fun n ↦ by
    dsimp only [τ]
    rw [volterraTau_eval_zero (by norm_num) volterraWitnessB_zero n,
      linearSeqT_three_two_three_four n]
  exact ⟨hsol, hpos, ⟨hY0, hY1, hYm1⟩, ⟨hderiv, hdw, by rw [hdw]; norm_num⟩, htau⟩

/-- Global non-vacuity witness for `Somos.IsHirotaBilinear` and `Somos.IsVolterraSol` using the
equilibrium Riccati solution `B ≡ 1` at `(P, Q, t₀, t₁) = (3, 2, 3, 4)`. -/
theorem volterraGlobalWitness_constOne :
    IsHirotaBilinear (volterraTau (3 : ℝ) 2 3 4 (by norm_num) (fun _ ↦ 1))
      (volterraTauDeriv (3 : ℝ) 2 3 4 (by norm_num) (fun _ ↦ 1)) ∧
      IsVolterraSol (volterraTauY (3 : ℝ) 2 3 4 (by norm_num) (fun _ ↦ 1)) := by
  have hB : IsRiccatiSol (fun _ ↦ (3 : ℝ)) (fun _ ↦ -((3 : ℝ) ^ 2 / 2))
      (fun _ ↦ (3 : ℝ) / 2) (fun _ ↦ 1) := by
    rw [isRiccatiSol_iff]
    intro x
    exact (hasDerivAt_const x (1 : ℝ)).congr_deriv (by norm_num)
  have hne : ∀ k : ℤ, ∀ x : ℝ,
      linearSeqT (3 : ℝ) 2 3 4 (by norm_num) k -
        linearSeqT (3 : ℝ) 2 3 4 (by norm_num) (k - 1) * (1 : ℝ) ≠ 0 := by
    intro k _
    rw [linearSeqT_three_two_three_four k, linearSeqT_three_two_three_four (k - 1), mul_one]
    have hp : (0 : ℝ) < (2 : ℝ) ^ (k - 1) := zpow_pos (by norm_num) (k - 1)
    have hpow : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      nth_rw 1 [show k = (k - 1) + 1 by ring]
      rw [zpow_add₀ (by norm_num), zpow_one, mul_comm]
    linarith
  exact ⟨isHirotaBilinear_volterraTau (by norm_num) hB,
    isVolterraSol_volterraTauY (by norm_num) hB hne⟩

/-- Negative benchmark check: the constant-in-index linear profile `fun _ x ↦ x` does not solve
the Volterra lattice. -/
theorem not_isVolterraSol_const_id : ¬ IsVolterraSol (𝕜 := ℝ) (fun _ x ↦ x) := by
  rw [isVolterraSol_iff]
  intro h
  have h0 := h 0 0
  have hd : HasDerivAt (fun x : ℝ ↦ x) 1 0 := hasDerivAt_id 0
  have heq := hd.unique h0
  norm_num at heq

/-- Negative benchmark check: the constant family `(τ, τ') = (1, 0)` does not satisfy the Hirota
bilinear equation. -/
theorem not_isHirotaBilinear_const_one :
    ¬ IsHirotaBilinear (𝕜 := ℝ) (fun _ _ ↦ 1) (fun _ _ ↦ 0) := by
  rw [isHirotaBilinear_iff]
  intro h
  have h0 := (h 0 0).2
  norm_num at h0

end Witness

end Papers.arxiv_2307_05866

end
