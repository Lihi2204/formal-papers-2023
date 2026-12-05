module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arman Adibi, Aritra Mitra, Hamed Hassani,
   "Min-Max Optimization under Delays", arXiv:2307.06886 (v3), https://arxiv.org/abs/2307.06886.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_06886.Setup
public import PaperLib.Optimization.FirstOrder.ConvexProjection
public import PaperLib.Optimization.Minimax.StrongSaddle
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Delayed Extra-Gradient (`DEG`) for Smooth Convex-Concave Min-Max Optimization

Formalizes Section III (*Analysis of Delayed Extra-gradient for Convex-Concave functions*,
`MainV2.tex` lines 224–408) of Adibi, Mitra, and Hassani, *Min-Max Optimization under Delays*
(`arXiv:2307.06886v3`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`):

1. **Delayed Extra-Gradient (`DEG`) iterates (`Algorithm 1`, `Eq. (7)–(8)`)**:
   Strong-recursion state `degState` and `ℤ`-indexed iterate and midpoint sequences `degX`,
   `degY`, `degMidX`, `degMidY` with Euclidean metric projections onto `X_set` and `Y_set`
   and time-varying delays `τ_k` and `τ̂_k` bounded by `τ_max`.
2. **Proximal projection inequalities and delay-error bounds (`Lemma 1`, `Lemma 2`, `Lemma 3`)**:
   - `deg_lemma1` (`Lemma 1`): four three-point projection inequalities.
   - `deg_lemma2` (`Lemma 2`): one-step midpoint gap bound under `L`-smooth partial gradients
     and domain diameter `D` for `0 < α ≤ 1 / (2 * L)`.
   - `deg_lemma3` (`Lemma 3`): uniform `6 * α * G * L * τ_max` bound on the four delay-induced
     gradient error vectors `degErrX`, `degErrY`, `degMidErrX`, `degMidErrY`.
3. **Ergodic duality gap convergence (`Theorem 1`, `Eq. (12)`)**:
   - `deg_theorem1_universal`: universal duality-gap bound
     `√24 * (D^2 + D) * √(G * L * τ_max / T) ≤ 10 * max D (D^2) * √(G * L * τ_max / T)`
     for all `D ≥ 0` and `T ≥ L`.
   - `deg_theorem1`: `10 * D^2 * √(G * L * τ_max / T)` duality-gap bound when `D ≥ 1`.

## Main declarations

- **Algorithm 1 iterates**: `degState`, `degX`, `degY`, `degMidX`, `degMidY`,
  `degX_of_le_one`, `degY_of_le_one`, `degMidX_of_le_zero`, `degMidY_of_le_zero`,
  `degMid_succ`, `degIter_succ`, `degX_mem`, `degY_mem`, `degMidX_mem`, `degMidY_mem`.
- **Stepwise & delay-error lemmas**: `deg_lemma1`, `degErrX`, `degErrY`, `degMidErrX`,
  `degMidErrY`, `deg_lemma2`, `deg_lemma3`.
- **Ergodic convergence theorems**: `degAvgX`, `degAvgY`, `deg_theorem1_universal`,
  `deg_theorem1`.
Counterexamples and intended-domain witnesses live in
`Papers.arxiv_2307_06886.DelayedExtraGradientExamples`.

## Source correspondence

Anchored to Section III (`MainV2.tex` lines 224–408) of `arXiv:2307.06886v3`:

- `Algorithm 1` (`Eq. (7)–(8)`): `degState`, `degX`, `degY`, `degMidX`,
  `degMidY`, `degMid_succ`, `degIter_succ`.
- `Lemma 1`: `deg_lemma1`.
- Delay-induced error vectors (`MainV2.tex` lines 300–308): `degErrX`, `degErrY`, `degMidErrX`,
  `degMidErrY`.
- `Lemma 2`: `deg_lemma2`.
- `Lemma 3`: `deg_lemma3`.
- `Theorem 1` (`Eq. (12)`): `degAvgX`, `degAvgY`, `deg_theorem1_universal`, `deg_theorem1`.
-/

@[expose] public section

noncomputable section

open Filter Topology PaperLib
open scoped InnerProductSpace

namespace Papers.arxiv_2307_06886

/-! ### 1. Delayed Extra-Gradient (`DEG`) Algorithm State and Sequences -/

/-- Recursive state `((x_{k+1}, y_{k+1}), (x̂_k, ŷ_k))` (`k ↦ k + 1` step, with `0 ↦ ((x₁, y₁),
(x₁, y₁))`) of Delayed Extra-Gradient with projections onto `X_set` and `Y_set` and time-varying
delays `τ` and `τHat`. -/
def degState {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) :
    ℕ → (Euclid m × Euclid n) × (Euclid m × Euclid n)
  | 0 => ((x₁, y₁), (x₁, y₁))
  | r + 1 =>
    let projX := Optimization.convexProj X_set
    let projY := Optimization.convexProj Y_set
    let prev := degState X_set Y_set gx gy α τ τHat x₁ y₁ r
    let xk := prev.1.1
    let yk := prev.1.2
    let del := degState X_set Y_set gx gy α τ τHat x₁ y₁
      ((r + 1 - τ (r + 1)) - 1)
    let x_del := del.1.1
    let y_del := del.1.2
    let xhk := projX (xk - α • gx x_del y_del)
    let yhk := projY (yk + α • gy x_del y_del)
    let mid_del :=
      if τHat (r + 1) = 0 then (xhk, yhk)
      else (degState X_set Y_set gx gy α τ τHat x₁ y₁
        (r + 1 - τHat (r + 1))).2
    ((projX (xk - α • gx mid_del.1 mid_del.2),
      projY (yk + α • gy mid_del.1 mid_del.2)), (xhk, yhk))
termination_by k => k
decreasing_by all_goals omega

/-- Integer-indexed primal iterate sequence `x_t` of Delayed Extra-Gradient (`t ≤ 1 ↦ x₁`). -/
def degX {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (t : ℤ) : Euclid m :=
  (degState X_set Y_set gx gy α τ τHat x₁ y₁ (t - 1).toNat).1.1

/-- Integer-indexed dual iterate sequence `y_t` of Delayed Extra-Gradient (`t ≤ 1 ↦ y₁`). -/
def degY {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (t : ℤ) : Euclid n :=
  (degState X_set Y_set gx gy α τ τHat x₁ y₁ (t - 1).toNat).1.2

/-- Integer-indexed primal midpoint sequence `x̂_t` of Delayed Extra-Gradient (`t ≤ 0 ↦ x₁`). -/
def degMidX {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (t : ℤ) : Euclid m :=
  (degState X_set Y_set gx gy α τ τHat x₁ y₁ t.toNat).2.1

/-- Integer-indexed dual midpoint sequence `ŷ_t` of Delayed Extra-Gradient (`t ≤ 0 ↦ y₁`). -/
def degMidY {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (t : ℤ) : Euclid n :=
  (degState X_set Y_set gx gy α τ τHat x₁ y₁ t.toNat).2.2

/-- Pre-initial invariance of `degX`: `degX ... t = x₁` for all `t ≤ 1`. -/
theorem degX_of_le_one {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {t : ℤ} (ht : t ≤ 1) :
    degX X_set Y_set gx gy α τ τHat x₁ y₁ t = x₁ := by
  simp [degX, Int.toNat_of_nonpos (by omega : t - 1 ≤ 0), degState]

/-- Pre-initial invariance of `degY`: `degY ... t = y₁` for all `t ≤ 1`. -/
theorem degY_of_le_one {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {t : ℤ} (ht : t ≤ 1) :
    degY X_set Y_set gx gy α τ τHat x₁ y₁ t = y₁ := by
  simp [degY, Int.toNat_of_nonpos (by omega : t - 1 ≤ 0), degState]

/-- Pre-initial invariance of `degMidX`: `degMidX ... t = x₁` for all `t ≤ 0`. -/
theorem degMidX_of_le_zero {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {t : ℤ} (ht : t ≤ 0) :
    degMidX X_set Y_set gx gy α τ τHat x₁ y₁ t = x₁ := by
  simp [degMidX, Int.toNat_of_nonpos ht, degState]

/-- Pre-initial invariance of `degMidY`: `degMidY ... t = y₁` for all `t ≤ 0`. -/
theorem degMidY_of_le_zero {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {t : ℤ} (ht : t ≤ 0) :
    degMidY X_set Y_set gx gy α τ τHat x₁ y₁ t = y₁ := by
  simp [degMidY, Int.toNat_of_nonpos ht, degState]

private lemma toNat_natCast_sub_sub_one (r d : ℕ) :
    (((r + 1 : ℕ) : ℤ) - (d : ℤ) - 1).toNat = (r + 1 - d) - 1 := by
  rcases le_or_gt d r with hle | hgt
  · have heq : (((r + 1 : ℕ) : ℤ) - (d : ℤ) - 1) = ((r - d : ℕ) : ℤ) := by omega
    rw [heq, Int.toNat_natCast]; omega
  · have hnp : (((r + 1 : ℕ) : ℤ) - (d : ℤ) - 1) ≤ 0 := by omega
    rw [Int.toNat_of_nonpos hnp]; omega

private lemma toNat_natCast_sub (r d : ℕ) :
    (((r + 1 : ℕ) : ℤ) - (d : ℤ)).toNat = r + 1 - d := by
  rcases le_or_gt d (r + 1) with hle | hgt
  · have heq : (((r + 1 : ℕ) : ℤ) - (d : ℤ)) = ((r + 1 - d : ℕ) : ℤ) := by omega
    rw [heq, Int.toNat_natCast]
  · have hnp : (((r + 1 : ℕ) : ℤ) - (d : ℤ)) ≤ 0 := by omega
    rw [Int.toNat_of_nonpos hnp]; omega

/-- Midpoint projection update identity for `k ≥ 1`:
`x̂_k = Π_X(x_k - α ∇_x f(x_{k - τ_k}, y_{k - τ_k}))` and
`ŷ_k = Π_Y(y_k + α ∇_y f(x_{k - τ_k}, y_{k - τ_k}))`. -/
theorem degMid_succ {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n)
    {k : ℕ} (hk : 1 ≤ k) :
    degMidX X_set Y_set gx gy α τ τHat x₁ y₁ k =
      Optimization.convexProj X_set
        (degX X_set Y_set gx gy α τ τHat x₁ y₁ k -
          α • gx
            (degX X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τ k : ℤ)))
            (degY X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τ k : ℤ)))) ∧
    degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k =
      Optimization.convexProj Y_set
        (degY X_set Y_set gx gy α τ τHat x₁ y₁ k +
          α • gy
            (degX X_set Y_set gx gy α τ τHat x₁ y₁
              ((k : ℤ) - (τ k : ℤ)))
            (degY X_set Y_set gx gy α τ τHat x₁ y₁
              ((k : ℤ) - (τ k : ℤ)))) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  have h1 : (((r + 1 : ℕ) : ℤ) - 1).toNat = r := by
    have heq : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by push_cast; ring
    rw [heq, Int.toNat_natCast]
  have h2 := toNat_natCast_sub_sub_one r (τ (r + 1))
  simp only [degMidX, degMidY, degX, degY, Int.toNat_natCast, h1, h2]
  rw [degState]; exact ⟨rfl, rfl⟩

/-- Outer iterate projection update identity for `k ≥ 1`:
`x_{k+1} = Π_X(x_k - α ∇_x f(x̂_{k - τ̂_k}, ŷ_{k - τ̂_k}))` and
`y_{k+1} = Π_Y(y_k + α ∇_y f(x̂_{k - τ̂_k}, ŷ_{k - τ̂_k}))`. -/
theorem degIter_succ {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n)
    {k : ℕ} (hk : 1 ≤ k) :
    degX X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) + 1) =
      Optimization.convexProj X_set
        (degX X_set Y_set gx gy α τ τHat x₁ y₁ k -
          α • gx
            (degMidX X_set Y_set gx gy α τ τHat x₁ y₁
              ((k : ℤ) - (τHat k : ℤ)))
            (degMidY X_set Y_set gx gy α τ τHat x₁ y₁
              ((k : ℤ) - (τHat k : ℤ)))) ∧
    degY X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) + 1) =
      Optimization.convexProj Y_set
        (degY X_set Y_set gx gy α τ τHat x₁ y₁ k +
          α • gy
            (degMidX X_set Y_set gx gy α τ τHat x₁ y₁
              ((k : ℤ) - (τHat k : ℤ)))
            (degMidY X_set Y_set gx gy α τ τHat x₁ y₁
              ((k : ℤ) - (τHat k : ℤ)))) := by
  obtain ⟨r, rfl⟩ : ∃ r : ℕ, k = r + 1 := ⟨k - 1, by omega⟩
  have h1 : (((r + 1 : ℕ) : ℤ) + 1 - 1).toNat = r + 1 := by
    have heq : (((r + 1 : ℕ) : ℤ) + 1 - 1) = ((r + 1 : ℕ) : ℤ) := by push_cast; ring
    rw [heq, Int.toNat_natCast]
  have h2 : (((r + 1 : ℕ) : ℤ) - 1).toNat = r := by
    have heq : (((r + 1 : ℕ) : ℤ) - 1) = (r : ℤ) := by push_cast; ring
    rw [heq, Int.toNat_natCast]
  have h4 := toNat_natCast_sub r (τHat (r + 1))
  simp only [degX, degY, degMidX, degMidY, h1, h2, h4]
  rw [degState]
  split_ifs with h0
  · simp only [h0, Nat.sub_zero]; rw [degState]; exact ⟨rfl, rfl⟩
  · exact ⟨rfl, rfl⟩

private theorem degState_mem {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) {x₁ : Euclid m} {y₁ : Euclid n}
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (k : ℕ) :
    let s := degState X_set Y_set gx gy α τ τHat x₁ y₁ k
    s.1.1 ∈ X_set ∧ s.1.2 ∈ Y_set ∧ s.2.1 ∈ X_set ∧ s.2.2 ∈ Y_set := by
  induction k with
  | zero => rw [degState]; exact ⟨hx₁, hy₁, hx₁, hy₁⟩
  | succ r _ =>
    rw [degState]
    exact ⟨Optimization.convexProj_mem hXne hXcl hXconv _,
      Optimization.convexProj_mem hYne hYcl hYconv _,
      Optimization.convexProj_mem hXne hXcl hXconv _,
      Optimization.convexProj_mem hYne hYcl hYconv _⟩

/-- Feasibility of primal iterates `degX ... t ∈ X_set` for all `t : ℤ`. -/
theorem degX_mem {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) {x₁ : Euclid m} {y₁ : Euclid n}
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (t : ℤ) :
    degX X_set Y_set gx gy α τ τHat x₁ y₁ t ∈ X_set :=
  (degState_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ (t - 1).toNat).1

/-- Feasibility of dual iterates `degY ... t ∈ Y_set` for all `t : ℤ`. -/
theorem degY_mem {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) {x₁ : Euclid m} {y₁ : Euclid n}
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (t : ℤ) :
    degY X_set Y_set gx gy α τ τHat x₁ y₁ t ∈ Y_set :=
  (degState_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ (t - 1).toNat).2.1

/-- Feasibility of primal midpoints `degMidX ... t ∈ X_set` for all `t : ℤ`. -/
theorem degMidX_mem {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) {x₁ : Euclid m} {y₁ : Euclid n}
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (t : ℤ) :
    degMidX X_set Y_set gx gy α τ τHat x₁ y₁ t ∈ X_set :=
  (degState_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ t.toNat).2.2.1

/-- Feasibility of dual midpoints `degMidY ... t ∈ Y_set` for all `t : ℤ`. -/
theorem degMidY_mem {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) {x₁ : Euclid m} {y₁ : Euclid n}
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (t : ℤ) :
    degMidY X_set Y_set gx gy α τ τHat x₁ y₁ t ∈ Y_set :=
  (degState_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ t.toNat).2.2.2

/-! ### 2. Proximal Projection Inequalities -/

private lemma two_mul_inner_le_norm_sq_sub_of_convexProj {E : Type*}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {S : Set E} (hSne : S.Nonempty) (hScl : IsClosed S) (hSconv : Convex ℝ S)
    (x g : E) {y : E} (hy : y ∈ S) :
    2 * ⟪g, Optimization.convexProj S (x - g) - y⟫_ℝ ≤
      ‖y - x‖ ^ 2 - ‖y - Optimization.convexProj S (x - g)‖ ^ 2 -
        ‖Optimization.convexProj S (x - g) - x‖ ^ 2 := by
  let p := Optimization.convexProj S (x - g)
  have hinner : ⟪(x - g) - p, y - p⟫_ℝ ≤ 0 :=
    Optimization.inner_sub_convexProj_le_zero hSne hScl hSconv (x - g) hy
  have hid : 2 * ⟪x - p, y - p⟫_ℝ = ‖y - p‖ ^ 2 + ‖p - x‖ ^ 2 - ‖y - x‖ ^ 2 := by
    have hpy : y - p = (y - x) - (p - x) := by abel
    have hxp : x - p = -(p - x) := by abel
    rw [hpy, hxp, norm_sub_sq_real (y - x) (p - x), inner_neg_left, inner_sub_right,
      real_inner_self_eq_norm_sq, real_inner_comm (p - x) (y - x)]
    ring
  have hgp : ⟪(x - g) - p, y - p⟫_ℝ = ⟪x - p, y - p⟫_ℝ - ⟪g, y - p⟫_ℝ := by
    rw [show (x - g) - p = (x - p) - g by abel, inner_sub_left]
  have hneg : ⟪g, p - y⟫_ℝ = -⟪g, y - p⟫_ℝ := by
    rw [show p - y = -(y - p) by abel, inner_neg_right]
  change 2 * ⟪g, p - y⟫_ℝ ≤ ‖y - x‖ ^ 2 - ‖y - p‖ ^ 2 - ‖p - x‖ ^ 2
  linarith

/-- Four three-point proximal descent inequalities for Delayed Extra-Gradient at step `k ≥ 1`. -/
theorem deg_lemma1 {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n)
    {k : ℕ} (hk : 1 ≤ k) {x : Euclid m} {y : Euclid n} (hx : x ∈ X_set) (hy : y ∈ Y_set) :
    let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
    let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
    let xhSeq := degMidX X_set Y_set gx gy α τ τHat x₁ y₁
    let yhSeq := degMidY X_set Y_set gx gy α τ τHat x₁ y₁
    (2 * α * ⟪gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ))),
        xhSeq k - x⟫_ℝ ≤
      ‖x - xSeq k‖ ^ 2 - ‖x - xhSeq k‖ ^ 2 - ‖xhSeq k - xSeq k‖ ^ 2) ∧
    (-2 * α * ⟪gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ))),
        yhSeq k - y⟫_ℝ ≤
      ‖y - ySeq k‖ ^ 2 - ‖y - yhSeq k‖ ^ 2 - ‖yhSeq k - ySeq k‖ ^ 2) ∧
    (2 * α * ⟪gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ))),
        xSeq ((k : ℤ) + 1) - x⟫_ℝ ≤
      ‖x - xSeq k‖ ^ 2 - ‖x - xSeq ((k : ℤ) + 1)‖ ^ 2 - ‖xSeq ((k : ℤ) + 1) - xSeq k‖ ^ 2) ∧
    (-2 * α * ⟪gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ))),
        ySeq ((k : ℤ) + 1) - y⟫_ℝ ≤
      ‖y - ySeq k‖ ^ 2 - ‖y - ySeq ((k : ℤ) + 1)‖ ^ 2 - ‖ySeq ((k : ℤ) + 1) - ySeq k‖ ^ 2) := by
  dsimp only
  let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
  let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
  let xhSeq := degMidX X_set Y_set gx gy α τ τHat x₁ y₁
  let yhSeq := degMidY X_set Y_set gx gy α τ τHat x₁ y₁
  obtain ⟨hmidX, hmidY⟩ :=
    degMid_succ X_set Y_set gx gy α τ τHat x₁ y₁ hk
  obtain ⟨hiterX, hiterY⟩ :=
    degIter_succ X_set Y_set gx gy α τ τHat x₁ y₁ hk
  change xhSeq k = _ at hmidX
  change yhSeq k = _ at hmidY
  change xSeq ((k : ℤ) + 1) = _ at hiterX
  change ySeq ((k : ℤ) + 1) = _ at hiterY
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 := two_mul_inner_le_norm_sq_sub_of_convexProj hXne hXcl hXconv
      (xSeq k) (α • gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) hx
    rw [← hmidX, inner_smul_left, RCLike.conj_to_real] at h1
    linarith
  · have hmidY' : yhSeq k = Optimization.convexProj Y_set
        (ySeq k - (-α) • gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) := by
      rw [hmidY, neg_smul, sub_neg_eq_add]
    have h2 := two_mul_inner_le_norm_sq_sub_of_convexProj hYne hYcl hYconv
      (ySeq k) ((-α) • gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) hy
    rw [← hmidY', inner_smul_left, RCLike.conj_to_real] at h2
    linarith
  · have h3 := two_mul_inner_le_norm_sq_sub_of_convexProj hXne hXcl hXconv
      (xSeq k) (α • gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) hx
    rw [← hiterX, inner_smul_left, RCLike.conj_to_real] at h3
    linarith
  · have hiterY' : ySeq ((k : ℤ) + 1) = Optimization.convexProj Y_set
        (ySeq k - (-α) • gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) := by
      rw [hiterY, neg_smul, sub_neg_eq_add]
    have h4 := two_mul_inner_le_norm_sq_sub_of_convexProj hYne hYcl hYconv
      (ySeq k) ((-α) • gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) hy
    rw [← hiterY', inner_smul_left, RCLike.conj_to_real] at h4
    linarith

/-! ### 3. Delay-Induced Error Vectors and One-Step / Error Bounds -/

/-- Primal iterate delay error
`e_x(x_k, y_k) = ∇_x f(x_{k - τ_k}, y_{k - τ_k}) - ∇_x f(x_k, y_k)`. -/
def degErrX {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (k : ℕ) : Euclid m :=
  gx (degX X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τ k : ℤ)))
      (degY X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τ k : ℤ))) -
    gx (degX X_set Y_set gx gy α τ τHat x₁ y₁ k)
      (degY X_set Y_set gx gy α τ τHat x₁ y₁ k)

/-- Dual iterate delay error `e_y(x_k, y_k) = ∇_y f(x_{k - τ_k}, y_{k - τ_k}) - ∇_y f(x_k, y_k)`. -/
def degErrY {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (k : ℕ) : Euclid n :=
  gy (degX X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τ k : ℤ)))
      (degY X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τ k : ℤ))) -
    gy (degX X_set Y_set gx gy α τ τHat x₁ y₁ k)
      (degY X_set Y_set gx gy α τ τHat x₁ y₁ k)

/-- Primal midpoint delay error
`e_x(x̂_k, ŷ_k) = ∇_x f(x̂_{k - τ̂_k}, ŷ_{k - τ̂_k}) - ∇_x f(x̂_k, ŷ_k)`. -/
def degMidErrX {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (k : ℕ) : Euclid m :=
  gx (degMidX X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τHat k : ℤ)))
      (degMidY X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τHat k : ℤ))) -
    gx (degMidX X_set Y_set gx gy α τ τHat x₁ y₁ k)
      (degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k)

/-- Dual midpoint delay error
`e_y(x̂_k, ŷ_k) = ∇_y f(x̂_{k - τ̂_k}, ŷ_{k - τ̂_k}) - ∇_y f(x̂_k, ŷ_k)`. -/
def degMidErrY {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (k : ℕ) : Euclid n :=
  gy (degMidX X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τHat k : ℤ)))
      (degMidY X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (τHat k : ℤ))) -
    gy (degMidX X_set Y_set gx gy α τ τHat x₁ y₁ k)
      (degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k)

/-- One-step midpoint gap bound under `L`-smooth partial gradients (`SatisfiesAssumption2On`)
and domain diameter `D` (`HasDiamBoundOn`) when `0 < α ≤ 1 / (2 * L)`. -/
theorem deg_lemma2 {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {L D : ℝ}
    (hL : SatisfiesAssumption2On gx gy X_set Y_set L) (hD : HasDiamBoundOn X_set Y_set D)
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (hα : 0 < α) (hαL : α ≤ 1 / (2 * L))
    {k : ℕ} (hk : 1 ≤ k) {x : Euclid m} {y : Euclid n} (hx : x ∈ X_set) (hy : y ∈ Y_set) :
    let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
    let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
    let xhSeq := degMidX X_set Y_set gx gy α τ τHat x₁ y₁
    let yhSeq := degMidY X_set Y_set gx gy α τ τHat x₁ y₁
    α * ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ -
      α * ⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ ≤
      (1 / 2) *
        (‖x - xSeq k‖ ^ 2 - ‖x - xSeq ((k : ℤ) + 1)‖ ^ 2 +
          ‖y - ySeq k‖ ^ 2 - ‖y - ySeq ((k : ℤ) + 1)‖ ^ 2) +
      α * D *
        (‖degErrX X_set Y_set gx gy α τ τHat x₁ y₁ k‖ +
          ‖degMidErrX X_set Y_set gx gy α τ τHat x₁ y₁ k‖ +
          ‖degErrY X_set Y_set gx gy α τ τHat x₁ y₁ k‖ +
          ‖degMidErrY X_set Y_set gx gy α τ τHat x₁ y₁ k‖) := by
  dsimp only
  let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
  let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
  let xhSeq := degMidX X_set Y_set gx gy α τ τHat x₁ y₁
  let yhSeq := degMidY X_set Y_set gx gy α τ τHat x₁ y₁
  let exk := degErrX X_set Y_set gx gy α τ τHat x₁ y₁ k
  let eyk := degErrY X_set Y_set gx gy α τ τHat x₁ y₁ k
  let exhk := degMidErrX X_set Y_set gx gy α τ τHat x₁ y₁ k
  let eyhk := degMidErrY X_set Y_set gx gy α τ τHat x₁ y₁ k
  have hxk_mem : xSeq k ∈ X_set :=
    degX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
  have hx1_mem : xSeq ((k : ℤ) + 1) ∈ X_set :=
    degX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ ((k : ℤ) + 1)
  have hxh_mem : xhSeq k ∈ X_set :=
    degMidX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
  have hyk_mem : ySeq k ∈ Y_set :=
    degY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
  have hy1_mem : ySeq ((k : ℤ) + 1) ∈ Y_set :=
    degY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ ((k : ℤ) + 1)
  have hyh_mem : yhSeq k ∈ Y_set :=
    degMidY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
  have h1a := (deg_lemma1 hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁ hk
    hx1_mem hy).1
  have h1b := (deg_lemma1 hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁ hk
    hx hy1_mem).2.1
  have h1c := (deg_lemma1 hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁ hk
    hx hy).2.2.1
  have h1d := (deg_lemma1 hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁ hk
    hx hy).2.2.2
  let gx_del := gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))
  let gy_del := gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))
  let gxh_del := gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))
  let gyh_del := gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))
  have hidX :
      ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ =
        ⟪gx_del, xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ +
          ⟪gx (xhSeq k) (yhSeq k) - gx (xSeq k) (ySeq k),
            xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ +
          ⟪exk, xSeq ((k : ℤ) + 1) - xhSeq k⟫_ℝ +
          ⟪gxh_del, xSeq ((k : ℤ) + 1) - x⟫_ℝ +
          ⟪exhk, x - xSeq ((k : ℤ) + 1)⟫_ℝ := by
    have hgs1 : gx (xhSeq k) (yhSeq k) =
        gx_del + (gx (xhSeq k) (yhSeq k) - gx (xSeq k) (ySeq k)) - exk := by
      dsimp only [exk, degErrX, gx_del, xSeq, ySeq, xhSeq, yhSeq]; abel
    have hgs2 : gx (xhSeq k) (yhSeq k) = gxh_del - exhk := by
      dsimp only [exhk, degMidErrX, gxh_del, xhSeq, yhSeq]; abel
    have hxv : xhSeq k - x = (xhSeq k - xSeq ((k : ℤ) + 1)) + (xSeq ((k : ℤ) + 1) - x) := by abel
    have hp1 : ⟪gx (xhSeq k) (yhSeq k), xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ =
        ⟪gx_del, xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ +
          ⟪gx (xhSeq k) (yhSeq k) - gx (xSeq k) (ySeq k), xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ -
          ⟪exk, xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ := by
      rw [← inner_add_left, ← inner_sub_left]; congr 1
    have hp2 : ⟪gx (xhSeq k) (yhSeq k), xSeq ((k : ℤ) + 1) - x⟫_ℝ =
        ⟪gxh_del, xSeq ((k : ℤ) + 1) - x⟫_ℝ - ⟪exhk, xSeq ((k : ℤ) + 1) - x⟫_ℝ := by
      rw [hgs2, inner_sub_left]
    have he1 : -⟪exk, xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ = ⟪exk, xSeq ((k : ℤ) + 1) - xhSeq k⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    have he2 : -⟪exhk, xSeq ((k : ℤ) + 1) - x⟫_ℝ = ⟪exhk, x - xSeq ((k : ℤ) + 1)⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    rw [hxv, inner_add_right, hp1, hp2]; linarith
  have hidY :
      -⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ =
        -⟪gy_del, yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ +
          ⟪gy (xhSeq k) (yhSeq k) - gy (xSeq k) (ySeq k),
            ySeq ((k : ℤ) + 1) - yhSeq k⟫_ℝ +
          ⟪eyk, yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ +
          (-⟪gyh_del, ySeq ((k : ℤ) + 1) - y⟫_ℝ) +
          ⟪eyhk, ySeq ((k : ℤ) + 1) - y⟫_ℝ := by
    have hgs1 : gy (xhSeq k) (yhSeq k) =
        gy_del + (gy (xhSeq k) (yhSeq k) - gy (xSeq k) (ySeq k)) - eyk := by
      dsimp only [eyk, degErrY, gy_del, xSeq, ySeq, xhSeq, yhSeq]; abel
    have hgs2 : gy (xhSeq k) (yhSeq k) = gyh_del - eyhk := by
      dsimp only [eyhk, degMidErrY, gyh_del, xhSeq, yhSeq]; abel
    have hyv : yhSeq k - y = (yhSeq k - ySeq ((k : ℤ) + 1)) + (ySeq ((k : ℤ) + 1) - y) := by abel
    have hp1 : ⟪gy (xhSeq k) (yhSeq k), yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ =
        ⟪gy_del, yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ +
          ⟪gy (xhSeq k) (yhSeq k) - gy (xSeq k) (ySeq k), yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ -
          ⟪eyk, yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ := by
      rw [← inner_add_left, ← inner_sub_left]; congr 1
    have hp2 : ⟪gy (xhSeq k) (yhSeq k), ySeq ((k : ℤ) + 1) - y⟫_ℝ =
        ⟪gyh_del, ySeq ((k : ℤ) + 1) - y⟫_ℝ - ⟪eyhk, ySeq ((k : ℤ) + 1) - y⟫_ℝ := by
      rw [hgs2, inner_sub_left]
    have hneg_lip :
        -⟪gy (xhSeq k) (yhSeq k) - gy (xSeq k) (ySeq k), yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ =
          ⟪gy (xhSeq k) (yhSeq k) - gy (xSeq k) (ySeq k), ySeq ((k : ℤ) + 1) - yhSeq k⟫_ℝ := by
      rw [← inner_neg_right]; congr 1; abel
    rw [hyv, inner_add_right, hp1, hp2]; linarith [hneg_lip]
  have hexk_bnd : ⟪exk, xSeq ((k : ℤ) + 1) - xhSeq k⟫_ℝ ≤ ‖exk‖ * D :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hD.1 _ hx1_mem _ hxh_mem) (norm_nonneg _))
  have hexhk_bnd : ⟪exhk, x - xSeq ((k : ℤ) + 1)⟫_ℝ ≤ ‖exhk‖ * D :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hD.1 _ hx _ hx1_mem) (norm_nonneg _))
  have heyk_bnd : ⟪eyk, yhSeq k - ySeq ((k : ℤ) + 1)⟫_ℝ ≤ ‖eyk‖ * D :=
    (real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_left (hD.2 _ hyh_mem _ hy1_mem) (norm_nonneg _))
  have heyhk_bnd : ⟪eyhk, ySeq ((k : ℤ) + 1) - y⟫_ℝ ≤ ‖eyhk‖ * D :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_left (hD.2 _ hy1_mem _ hy) (norm_nonneg _))
  have hlip := hL.2 (xhSeq k) hxh_mem (xSeq k) hxk_mem (yhSeq k) hyh_mem (ySeq k) hyk_mem
  have hgx_lip_bnd :
      ⟪gx (xhSeq k) (yhSeq k) - gx (xSeq k) (ySeq k), xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ ≤
        L * (‖xhSeq k - xSeq k‖ + ‖yhSeq k - ySeq k‖) * ‖xSeq ((k : ℤ) + 1) - xhSeq k‖ := by
    refine (real_inner_le_norm _ _).trans ?_
    rw [norm_sub_rev (xhSeq k) (xSeq ((k : ℤ) + 1))]
    exact mul_le_mul_of_nonneg_right hlip.1 (norm_nonneg _)
  have hgy_lip_bnd :
      ⟪gy (xhSeq k) (yhSeq k) - gy (xSeq k) (ySeq k), ySeq ((k : ℤ) + 1) - yhSeq k⟫_ℝ ≤
        L * (‖xhSeq k - xSeq k‖ + ‖yhSeq k - ySeq k‖) * ‖ySeq ((k : ℤ) + 1) - yhSeq k‖ :=
    (real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right hlip.2 (norm_nonneg _))
  have hL_pos : 0 < L := by linarith [hL.1]
  have h2αL : 2 * α * L ≤ 1 := by rw [le_div_iff₀ (by positivity)] at hαL; linarith
  let a := ‖xhSeq k - xSeq k‖
  let b := ‖yhSeq k - ySeq k‖
  let c := ‖xSeq ((k : ℤ) + 1) - xhSeq k‖
  let d := ‖ySeq ((k : ℤ) + 1) - yhSeq k‖
  have hprod_nonneg : 0 ≤ (a + b) * (c + d) := by dsimp only [a, b, c, d]; positivity
  have hfour_sq : 2 * α * L * ((a + b) * (c + d)) ≤ a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
    have h1 : 2 * α * L * ((a + b) * (c + d)) ≤ 1 * ((a + b) * (c + d)) :=
      mul_le_mul_of_nonneg_right h2αL hprod_nonneg
    nlinarith [sq_nonneg (a - c), sq_nonneg (a - d), sq_nonneg (b - c), sq_nonneg (b - d)]
  have h2α : 0 < 2 * α := by positivity
  have hcomb :
      2 * (α * ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ -
        α * ⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ) ≤
        (‖x - xSeq k‖ ^ 2 - ‖x - xSeq ((k : ℤ) + 1)‖ ^ 2 +
          ‖y - ySeq k‖ ^ 2 - ‖y - ySeq ((k : ℤ) + 1)‖ ^ 2) +
        2 * α * D * (‖exk‖ + ‖exhk‖ + ‖eyk‖ + ‖eyhk‖) := by
    have hlin_lhs :
        2 * (α * ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ -
          α * ⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ) =
          2 * α * ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ +
            2 * α * (-⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ) := by ring
    rw [hlin_lhs, hidX, hidY]
    have hexk2 := mul_le_mul_of_nonneg_left hexk_bnd h2α.le
    have hexhk2 := mul_le_mul_of_nonneg_left hexhk_bnd h2α.le
    have heyk2 := mul_le_mul_of_nonneg_left heyk_bnd h2α.le
    have heyhk2 := mul_le_mul_of_nonneg_left heyhk_bnd h2α.le
    have hlip_sum :
        2 * α * ⟪gx (xhSeq k) (yhSeq k) - gx (xSeq k) (ySeq k), xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ +
          2 * α * ⟪gy (xhSeq k) (yhSeq k) - gy (xSeq k) (ySeq k), ySeq ((k : ℤ) + 1) - yhSeq k⟫_ℝ ≤
          a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 := by
      have hx2 := mul_le_mul_of_nonneg_left hgx_lip_bnd h2α.le
      have hy2 := mul_le_mul_of_nonneg_left hgy_lip_bnd h2α.le
      have hfactor : 2 * α * (L * (a + b) * c) + 2 * α * (L * (a + b) * d) =
          2 * α * L * ((a + b) * (c + d)) := by ring
      dsimp only [a, b, c, d] at hfactor hfour_sq ⊢; linarith
    dsimp only [a, b, c, d] at hlip_sum
    have h1a' : 2 * α * ⟪gx_del, xhSeq k - xSeq ((k : ℤ) + 1)⟫_ℝ ≤
        ‖xSeq ((k : ℤ) + 1) - xSeq k‖ ^ 2 - ‖xSeq ((k : ℤ) + 1) - xhSeq k‖ ^ 2 -
          ‖xhSeq k - xSeq k‖ ^ 2 := h1a
    linarith
  linarith

private lemma norm_degIter_step_le {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {G : ℝ}
    (hG : SatisfiesAssumption1On gx gy X_set Y_set G)
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (hα : 0 ≤ α) (j : ℤ) :
    ‖degX X_set Y_set gx gy α τ τHat x₁ y₁ (j + 1) -
      degX X_set Y_set gx gy α τ τHat x₁ y₁ j‖ ≤ α * G ∧
    ‖degY X_set Y_set gx gy α τ τHat x₁ y₁ (j + 1) -
      degY X_set Y_set gx gy α τ τHat x₁ y₁ j‖ ≤ α * G := by
  let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
  let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
  let xhSeq := degMidX X_set Y_set gx gy α τ τHat x₁ y₁
  let yhSeq := degMidY X_set Y_set gx gy α τ τHat x₁ y₁
  have hG_nn : 0 ≤ G := by linarith [hG.1]
  by_cases hj : j ≤ 0
  · refine ⟨?_, ?_⟩
    · rw [degX_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ (by omega),
        degX_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ (by omega),
        sub_self, norm_zero]
      exact mul_nonneg hα hG_nn
    · rw [degY_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ (by omega),
        degY_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ (by omega),
        sub_self, norm_zero]
      exact mul_nonneg hα hG_nn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, j = (k : ℤ) := ⟨j.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨hiterX, hiterY⟩ :=
      degIter_succ X_set Y_set gx gy α τ τHat x₁ y₁ hk
    have hgrad_bnd := hG.2 _
      (degMidX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁
        ((k : ℤ) - (τHat k : ℤ)))
      _ (degMidY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁
        ((k : ℤ) - (τHat k : ℤ)))
    refine ⟨?_, ?_⟩
    · rw [hiterX]
      have hmem : xSeq k ∈ X_set :=
        degX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
      have hle : ‖Optimization.convexProj X_set
          (xSeq k - α • gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) -
          xSeq k‖ ≤
          ‖(xSeq k - α • gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) -
            xSeq k‖ := by
        have hlip := (Optimization.lipschitzWith_one_convexProj hXne hXcl hXconv).dist_le_mul
          (xSeq k - α • gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ))))
          (xSeq k)
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          Optimization.convexProj_eq_self_of_mem hXconv hmem] at hlip
        exact hlip
      refine hle.trans ?_
      have hsub : (xSeq k - α • gx (xhSeq ((k : ℤ) - (τHat k : ℤ)))
          (yhSeq ((k : ℤ) - (τHat k : ℤ)))) - xSeq k =
          -(α • gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hgrad_bnd.1 hα
    · rw [hiterY]
      have hmem : ySeq k ∈ Y_set :=
        degY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
      have hle : ‖Optimization.convexProj Y_set
          (ySeq k + α • gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) -
          ySeq k‖ ≤
          ‖(ySeq k + α • gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ)))) -
            ySeq k‖ := by
        have hlip := (Optimization.lipschitzWith_one_convexProj hYne hYcl hYconv).dist_le_mul
          (ySeq k + α • gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ))))
          (ySeq k)
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          Optimization.convexProj_eq_self_of_mem hYconv hmem] at hlip
        exact hlip
      refine hle.trans ?_
      have hsub : (ySeq k + α • gy (xhSeq ((k : ℤ) - (τHat k : ℤ)))
          (yhSeq ((k : ℤ) - (τHat k : ℤ)))) - ySeq k =
          α • gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ))) := by abel
      rw [hsub, norm_smul, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hgrad_bnd.2 hα

private lemma norm_degIter_sub_delay_le {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {G : ℝ} {τ_max : ℕ}
    (hG : SatisfiesAssumption1On gx gy X_set Y_set G)
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (hα : 0 ≤ α) (k d : ℕ) (hd : d ≤ τ_max) :
    ‖degX X_set Y_set gx gy α τ τHat x₁ y₁ k -
      degX X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (d : ℤ))‖ ≤
      α * G * (τ_max : ℝ) ∧
    ‖degY X_set Y_set gx gy α τ τHat x₁ y₁ k -
      degY X_set Y_set gx gy α τ τHat x₁ y₁ ((k : ℤ) - (d : ℤ))‖ ≤
      α * G * (τ_max : ℝ) := by
  have hG_nn : 0 ≤ G := by linarith [hG.1]
  have hab : (k : ℤ) - (d : ℤ) ≤ (k : ℤ) := by omega
  have hcard : (Finset.Ico ((k : ℤ) - (d : ℤ)) (k : ℤ)).card = d := by
    rw [Int.card_Ico]
    have hdiff : (k : ℤ) - ((k : ℤ) - (d : ℤ)) = (d : ℤ) := by ring
    rw [hdiff, Int.toNat_natCast]
  have hstep := norm_degIter_step_le hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁
    hG hx₁ hy₁ hα
  have hcomm : (τ_max : ℝ) * (α * G) = α * G * (τ_max : ℝ) := by ring
  refine ⟨?_, ?_⟩
  · refine (norm_sub_le_sum_Ico_step
      (degX X_set Y_set gx gy α τ τHat x₁ y₁) hab).trans ?_
    have hsum := Finset.sum_le_card_nsmul (Finset.Ico ((k : ℤ) - (d : ℤ)) (k : ℤ))
      (fun j ↦ ‖degX X_set Y_set gx gy α τ τHat x₁ y₁ (j + 1) -
        degX X_set Y_set gx gy α τ τHat x₁ y₁ j‖)
      (α * G) (fun j _ ↦ (hstep j).1)
    rw [hcard, nsmul_eq_mul] at hsum
    exact hsum.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hd)
      (mul_nonneg hα hG_nn)).trans_eq hcomm)
  · refine (norm_sub_le_sum_Ico_step
      (degY X_set Y_set gx gy α τ τHat x₁ y₁) hab).trans ?_
    have hsum := Finset.sum_le_card_nsmul (Finset.Ico ((k : ℤ) - (d : ℤ)) (k : ℤ))
      (fun j ↦ ‖degY X_set Y_set gx gy α τ τHat x₁ y₁ (j + 1) -
        degY X_set Y_set gx gy α τ τHat x₁ y₁ j‖)
      (α * G) (fun j _ ↦ (hstep j).2)
    rw [hcard, nsmul_eq_mul] at hsum
    exact hsum.trans ((mul_le_mul_of_nonneg_right (Nat.cast_le.2 hd)
      (mul_nonneg hα hG_nn)).trans_eq hcomm)

private lemma norm_degMid_sub_degIter_le {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) {G : ℝ}
    (hG : SatisfiesAssumption1On gx gy X_set Y_set G)
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (hα : 0 ≤ α) (t : ℤ) :
    ‖degMidX X_set Y_set gx gy α τ τHat x₁ y₁ t -
      degX X_set Y_set gx gy α τ τHat x₁ y₁ t‖ ≤ α * G ∧
    ‖degMidY X_set Y_set gx gy α τ τHat x₁ y₁ t -
      degY X_set Y_set gx gy α τ τHat x₁ y₁ t‖ ≤ α * G := by
  let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
  let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
  have hG_nn : 0 ≤ G := by linarith [hG.1]
  by_cases ht : t ≤ 0
  · refine ⟨?_, ?_⟩
    · rw [degMidX_of_le_zero X_set Y_set gx gy α τ τHat x₁ y₁ ht,
        degX_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ (by omega),
        sub_self, norm_zero]
      exact mul_nonneg hα hG_nn
    · rw [degMidY_of_le_zero X_set Y_set gx gy α τ τHat x₁ y₁ ht,
        degY_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ (by omega),
        sub_self, norm_zero]
      exact mul_nonneg hα hG_nn
  · obtain ⟨k, rfl⟩ : ∃ k : ℕ, t = (k : ℤ) := ⟨t.toNat, (Int.toNat_of_nonneg (by omega)).symm⟩
    have hk : 1 ≤ k := by omega
    obtain ⟨hmidX, hmidY⟩ :=
      degMid_succ X_set Y_set gx gy α τ τHat x₁ y₁ hk
    have hgrad_bnd := hG.2 _
      (degX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ ((k : ℤ) - (τ k : ℤ)))
      _ (degY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ ((k : ℤ) - (τ k : ℤ)))
    refine ⟨?_, ?_⟩
    · rw [hmidX]
      have hmem : xSeq k ∈ X_set :=
        degX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
      have hle : ‖Optimization.convexProj X_set
          (xSeq k - α • gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) -
          xSeq k‖ ≤
          ‖(xSeq k - α • gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) -
            xSeq k‖ := by
        have hlip := (Optimization.lipschitzWith_one_convexProj hXne hXcl hXconv).dist_le_mul
          (xSeq k - α • gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ))))
          (xSeq k)
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          Optimization.convexProj_eq_self_of_mem hXconv hmem] at hlip
        exact hlip
      refine hle.trans ?_
      have hsub : (xSeq k - α • gx (xSeq ((k : ℤ) - (τ k : ℤ)))
          (ySeq ((k : ℤ) - (τ k : ℤ)))) - xSeq k =
          -(α • gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) := by abel
      rw [hsub, norm_neg, norm_smul, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hgrad_bnd.1 hα
    · rw [hmidY]
      have hmem : ySeq k ∈ Y_set :=
        degY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k
      have hle : ‖Optimization.convexProj Y_set
          (ySeq k + α • gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) -
          ySeq k‖ ≤
          ‖(ySeq k + α • gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ)))) -
            ySeq k‖ := by
        have hlip := (Optimization.lipschitzWith_one_convexProj hYne hYcl hYconv).dist_le_mul
          (ySeq k + α • gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ))))
          (ySeq k)
        rw [dist_eq_norm, dist_eq_norm, NNReal.coe_one, one_mul,
          Optimization.convexProj_eq_self_of_mem hYconv hmem] at hlip
        exact hlip
      refine hle.trans ?_
      have hsub : (ySeq k + α • gy (xSeq ((k : ℤ) - (τ k : ℤ)))
          (ySeq ((k : ℤ) - (τ k : ℤ)))) - ySeq k =
          α • gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ))) := by abel
      dsimp only [xSeq, ySeq] at hsub
      rw [hsub, norm_smul, Real.norm_of_nonneg hα]
      exact mul_le_mul_of_nonneg_left hgrad_bnd.2 hα

/-- Uniform `6 * α * G * L * τ_max` bound on the four delay-induced gradient error vectors at
every step `k ≥ 1`. -/
theorem deg_lemma3 {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n)
    {G L : ℝ} {τ_max k : ℕ}
    (hG : SatisfiesAssumption1On gx gy X_set Y_set G)
    (hL : SatisfiesAssumption2On gx gy X_set Y_set L)
    (hτ : IsBoundedDelaySeq τ τ_max)
    (hτHat : IsBoundedDelaySeq τHat τ_max)
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set) (hα : 0 ≤ α) (hk : 1 ≤ k) :
    max ‖degErrX X_set Y_set gx gy α τ τHat x₁ y₁ k‖
      (max ‖degMidErrX X_set Y_set gx gy α τ τHat x₁ y₁ k‖
        (max ‖degErrY X_set Y_set gx gy α τ τHat x₁ y₁ k‖
          ‖degMidErrY X_set Y_set gx gy α τ τHat x₁ y₁ k‖)) ≤
      6 * α * G * L * (τ_max : ℝ) := by
  let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
  let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
  let xhSeq := degMidX X_set Y_set gx gy α τ τHat x₁ y₁
  let yhSeq := degMidY X_set Y_set gx gy α τ τHat x₁ y₁
  have hG_nn : 0 ≤ G := by linarith [hG.1]
  have hL_nn : 0 ≤ L := by linarith [hL.1]
  have hτmax_ge1 : (1 : ℝ) ≤ (τ_max : ℝ) := Nat.one_le_cast.2 hτ.1
  obtain ⟨hdx, hdy⟩ := norm_degIter_sub_delay_le
    hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁ hG hx₁ hy₁ hα k (τ k) (hτ.2 k hk)
  obtain ⟨hdx_hat, hdy_hat⟩ := norm_degIter_sub_delay_le
    hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁ hG hx₁ hy₁ hα k (τHat k) (hτHat.2 k hk)
  have hmid_sub := norm_degMid_sub_degIter_le
    hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁ hG hx₁ hy₁ hα
  let t := (k : ℤ) - (τHat k : ℤ)
  have hdhx : ‖xhSeq t - xhSeq k‖ ≤ α * G * (τ_max : ℝ) + 2 * (α * G) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (xhSeq t) (xSeq t) (xhSeq k)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (xSeq t) (xSeq k) (xhSeq k)
    rw [norm_sub_rev (xSeq t) (xSeq k), norm_sub_rev (xSeq k) (xhSeq k)] at h2
    linarith [(hmid_sub t).1, hdx_hat, (hmid_sub k).1]
  have hdhy : ‖yhSeq t - yhSeq k‖ ≤ α * G * (τ_max : ℝ) + 2 * (α * G) := by
    have h1 := norm_sub_le_norm_sub_add_norm_sub (yhSeq t) (ySeq t) (yhSeq k)
    have h2 := norm_sub_le_norm_sub_add_norm_sub (ySeq t) (ySeq k) (yhSeq k)
    rw [norm_sub_rev (ySeq t) (ySeq k), norm_sub_rev (ySeq k) (yhSeq k)] at h2
    linarith [(hmid_sub t).2, hdy_hat, (hmid_sub k).2]
  have hαGL_nn : 0 ≤ α * G * L := by positivity
  have h4_le : 4 * (α * G * L) ≤ 4 * (α * G * L) * (τ_max : ℝ) := by nlinarith
  have hx_mem := degX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁
  have hy_mem := degY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁
  have hxh_mem := degMidX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁
  have hyh_mem := degMidY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁
  have hsm_iter := hL.2 (xSeq ((k : ℤ) - (τ k : ℤ))) (hx_mem _) (xSeq k) (hx_mem k)
    (ySeq ((k : ℤ) - (τ k : ℤ))) (hy_mem _) (ySeq k) (hy_mem k)
  have hsm_mid := hL.2 (xhSeq ((k : ℤ) - (τHat k : ℤ))) (hxh_mem _) (xhSeq k) (hxh_mem k)
    (yhSeq ((k : ℤ) - (τHat k : ℤ))) (hyh_mem _) (yhSeq k) (hyh_mem k)
  rw [norm_sub_rev] at hdx hdy
  have hex : ‖degErrX X_set Y_set gx gy α τ τHat x₁ y₁ k‖ ≤
      6 * α * G * L * (τ_max : ℝ) := by
    change ‖gx (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ))) - gx (xSeq k) (ySeq k)‖ ≤ _
    nlinarith [hsm_iter.1.trans (mul_le_mul_of_nonneg_left (add_le_add hdx hdy) hL_nn)]
  have hey : ‖degErrY X_set Y_set gx gy α τ τHat x₁ y₁ k‖ ≤
      6 * α * G * L * (τ_max : ℝ) := by
    change ‖gy (xSeq ((k : ℤ) - (τ k : ℤ))) (ySeq ((k : ℤ) - (τ k : ℤ))) - gy (xSeq k) (ySeq k)‖ ≤ _
    nlinarith [hsm_iter.2.trans (mul_le_mul_of_nonneg_left (add_le_add hdx hdy) hL_nn)]
  have hexh : ‖degMidErrX X_set Y_set gx gy α τ τHat x₁ y₁ k‖ ≤
      6 * α * G * L * (τ_max : ℝ) := by
    change ‖gx (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ))) -
      gx (xhSeq k) (yhSeq k)‖ ≤ _
    nlinarith [hsm_mid.1.trans (mul_le_mul_of_nonneg_left (add_le_add hdhx hdhy) hL_nn)]
  have heyh : ‖degMidErrY X_set Y_set gx gy α τ τHat x₁ y₁ k‖ ≤
      6 * α * G * L * (τ_max : ℝ) := by
    change ‖gy (xhSeq ((k : ℤ) - (τHat k : ℤ))) (yhSeq ((k : ℤ) - (τHat k : ℤ))) -
      gy (xhSeq k) (yhSeq k)‖ ≤ _
    nlinarith [hsm_mid.2.trans (mul_le_mul_of_nonneg_left (add_le_add hdhx hdhy) hL_nn)]
  exact max_le hex (max_le hexh (max_le hey heyh))

/-! ### 4. Ergodic Duality Gap Convergence -/

/-- Time-averaged primal midpoint `x̄_T = (1 / T) ∑_{k=1}^T x̂_k`. -/
def degAvgX {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (T : ℕ) : Euclid m :=
  (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T,
    degMidX X_set Y_set gx gy α τ τHat x₁ y₁ k

/-- Time-averaged dual midpoint `ȳ_T = (1 / T) ∑_{k=1}^T ŷ_k`. -/
def degAvgY {m n : ℕ} (X_set : Set (Euclid m)) (Y_set : Set (Euclid n))
    (gx : Euclid m → Euclid n → Euclid m) (gy : Euclid m → Euclid n → Euclid n)
    (α : ℝ) (τ τHat : ℕ → ℕ) (x₁ : Euclid m) (y₁ : Euclid n) (T : ℕ) : Euclid n :=
  (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T,
    degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k

private lemma sum_Icc_sub_succ (φ : ℕ → ℝ) {T : ℕ} (hT : 1 ≤ T) :
    ∑ k ∈ Finset.Icc 1 T, (φ k - φ (k + 1)) = φ 1 - φ (T + 1) := by
  obtain ⟨m, rfl⟩ : ∃ m : ℕ, T = m + 1 := ⟨T - 1, by omega⟩
  induction m with
  | zero => simp
  | succ r ih =>
    have hsplit : Finset.Icc 1 (r + 1 + 1) = insert (r + 1 + 1) (Finset.Icc 1 (r + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : r + 1 + 1 ∉ Finset.Icc 1 (r + 1) := by simp only [Finset.mem_Icc]; omega
    rw [hsplit, Finset.sum_insert hnotmem, ih (by omega)]; ring

private lemma ergodic_Icc_saddle_gap_le {m n : ℕ} {X_set : Set (Euclid m)}
    {Y_set : Set (Euclid n)} {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {xSeq : ℕ → Euclid m} {ySeq : ℕ → Euclid n} {T : ℕ} (hT : 1 ≤ T)
    (hconv : ∀ y ∈ Y_set, ConvexOn ℝ X_set (fun x ↦ f x y))
    (hconc : ∀ x ∈ X_set, ConcaveOn ℝ Y_set (fun y ↦ f x y))
    (hdx : ∀ x ∈ X_set, ∀ y ∈ Y_set,
      HasFDerivAt (fun x' ↦ f x' y) (innerSL ℝ (gx x y)) x)
    (hdy : ∀ x ∈ X_set, ∀ y ∈ Y_set,
      HasFDerivAt (fun y' ↦ f x y') (innerSL ℝ (gy x y)) y)
    (hx_mem : ∀ k ∈ Finset.Icc 1 T, xSeq k ∈ X_set)
    (hy_mem : ∀ k ∈ Finset.Icc 1 T, ySeq k ∈ Y_set)
    {x : Euclid m} {y : Euclid n} (hx : x ∈ X_set) (hy : y ∈ Y_set) :
    let xBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, xSeq k
    let yBar := (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, ySeq k
    (T : ℝ) * (f xBar y - f x yBar) ≤
      ∑ k ∈ Finset.Icc 1 T,
        ⟪Optimization.saddleGradOp gx gy (WithLp.toLp 2 (xSeq k, ySeq k)),
          WithLp.toLp 2 (xSeq k, ySeq k) - WithLp.toLp 2 (x, y)⟫_ℝ := by
  dsimp only
  let seq : ℕ → WithLp 2 (Euclid m × Euclid n) := fun j ↦
    WithLp.toLp 2 (xSeq (j + 1), ySeq (j + 1))
  let w : WithLp 2 (Euclid m × Euclid n) := WithLp.toLp 2 (x, y)
  have hmem : ∀ j < T, seq j ∈ Optimization.prodSetLp X_set Y_set := fun j hj ↦
    ⟨hx_mem (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩),
     hy_mem (j + 1) (Finset.mem_Icc.mpr ⟨by omega, by omega⟩)⟩
  have hgap := Optimization.saddle_gap_ergodicAvg_le hconv hconc hdx hdy
    (seq := seq) hT hmem (w := w) ⟨hx, hy⟩
  have hshift_x : (∑ k ∈ Finset.Icc 1 T, xSeq k) = ∑ j ∈ Finset.range T, xSeq (j + 1) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have hshift_y : (∑ k ∈ Finset.Icc 1 T, ySeq k) = ∑ j ∈ Finset.range T, ySeq (j + 1) := by
    symm
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun _ _ ↦ rfl)
  have havg_x : (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, xSeq k =
      (Optimization.ergodicAvg seq T).fst := by
    rw [hshift_x, Optimization.ergodicAvg_prod_fst, Optimization.ergodicAvg_def, one_div]
    rfl
  have havg_y : (1 / (T : ℝ)) • ∑ k ∈ Finset.Icc 1 T, ySeq k =
      (Optimization.ergodicAvg seq T).snd := by
    rw [hshift_y, Optimization.ergodicAvg_prod_snd, Optimization.ergodicAvg_def, one_div]
    rfl
  have hsum_eq :
      (∑ j ∈ Finset.range T, ⟪seq j - w, Optimization.saddleGradOp gx gy (seq j)⟫_ℝ) =
        ∑ k ∈ Finset.Icc 1 T,
          ⟪Optimization.saddleGradOp gx gy (WithLp.toLp 2 (xSeq k, ySeq k)),
            WithLp.toLp 2 (xSeq k, ySeq k) - WithLp.toLp 2 (x, y)⟫_ℝ := by
    refine Finset.sum_bij (fun j _ ↦ j + 1)
      (fun j hj ↦ Finset.mem_Icc.mpr ⟨by omega, by have := Finset.mem_range.mp hj; omega⟩)
      (fun _ _ _ _ h ↦ by omega)
      (fun k hk ↦ ⟨k - 1, Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hk; omega),
        by have := Finset.mem_Icc.mp hk; omega⟩)
      (fun j _ ↦ real_inner_comm _ _)
  rw [havg_x, havg_y]
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  have hmul := mul_le_mul_of_nonneg_left hgap hT_pos.le
  rw [← mul_assoc, mul_inv_cancel₀ hT_pos.ne', one_mul] at hmul
  exact hmul.trans_eq hsum_eq

/-- Universal ergodic duality-gap convergence bound for Delayed Extra-Gradient valid for all
nonnegative domain diameters `D ≥ 0` and iteration counts `T ≥ L`. -/
theorem deg_theorem1_universal {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {G L D α : ℝ} {τ τHat : ℕ → ℕ} {τ_max T : ℕ} {x₁ : Euclid m} {y₁ : Euclid n}
    (hgrad : HasPartialGradsOn f X_set Y_set gx gy)
    (hcc : IsConvexConcaveOn f X_set Y_set)
    (hG : SatisfiesAssumption1On gx gy X_set Y_set G)
    (hL : SatisfiesAssumption2On gx gy X_set Y_set L)
    (hD : HasDiamBoundOn X_set Y_set D)
    (hτ : IsBoundedDelaySeq τ τ_max)
    (hτHat : IsBoundedDelaySeq τHat τ_max)
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set)
    (hT : 1 ≤ T) (hLT : L ≤ (T : ℝ))
    (hα : α = Real.sqrt (1 / (24 * G * L * (τ_max : ℝ) * (T : ℝ)))) :
    let xBar := degAvgX X_set Y_set gx gy α τ τHat x₁ y₁ T
    let yBar := degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T
    dualityGapOn f X_set Y_set xBar yBar ≤
      Real.sqrt 24 * (D ^ 2 + D) * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) ∧
    dualityGapOn f X_set Y_set xBar yBar ≤
      10 * max D (D ^ 2) * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) := by
  dsimp only
  have hD0 : 0 ≤ D := by
    have h0 := hD.1 x₁ hx₁ x₁ hx₁
    simpa only [sub_self, norm_zero] using h0
  have hG_pos : 0 < G := by linarith [hG.1]
  have hL_pos : 0 < L := by linarith [hL.1]
  have hτmax_ge1 : (1 : ℝ) ≤ (τ_max : ℝ) := Nat.one_le_cast.2 hτ.1
  have hτmax_pos : (0 : ℝ) < (τ_max : ℝ) := by positivity
  have hT_pos : (0 : ℝ) < (T : ℝ) := Nat.cast_pos.2 (by omega)
  let P : ℝ := G * L * (τ_max : ℝ); have hP_pos : 0 < P := by dsimp only [P]; positivity
  let S : ℝ := 24 * P * (T : ℝ); have hS_pos : 0 < S := by dsimp only [S]; positivity
  have hα_eq : α = Real.sqrt (1 / S) := by rw [hα]; dsimp only [S, P]; congr 2; ring
  have hα_pos : 0 < α := by rw [hα_eq]; exact Real.sqrt_pos.2 (one_div_pos.2 hS_pos)
  have hαL : α ≤ 1 / (2 * L) := by
    have hL2 : L ^ 2 ≤ L * (T : ℝ) := by nlinarith
    have hGτ : 1 ≤ G * (τ_max : ℝ) := by nlinarith [hG.1]
    have h4L2 : (2 * L) ^ 2 ≤ S := by
      have h1 : L ^ 2 ≤ P * (T : ℝ) := by
        dsimp only [P]
        calc L ^ 2 ≤ L * (T : ℝ) := hL2
          _ = 1 * (L * (T : ℝ)) := (one_mul _).symm
          _ ≤ (G * (τ_max : ℝ)) * (L * (T : ℝ)) := mul_le_mul_of_nonneg_right hGτ (by positivity)
          _ = G * L * (τ_max : ℝ) * (T : ℝ) := by ring
      dsimp only [S]; linarith
    have hinv : 1 / S ≤ (1 / (2 * L)) ^ 2 := by
      rw [one_div_pow]; exact one_div_le_one_div_of_le (by positivity) h4L2
    calc α = Real.sqrt (1 / S) := hα_eq
      _ ≤ Real.sqrt ((1 / (2 * L)) ^ 2) := Real.sqrt_le_sqrt hinv
      _ = 1 / (2 * L) := Real.sqrt_sq (by positivity)
  have hbound :
      dualityGapOn f X_set Y_set
        (degAvgX X_set Y_set gx gy α τ τHat x₁ y₁ T)
        (degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T) ≤
        Real.sqrt 24 * (D ^ 2 + D) * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) := by
    refine Optimization.dualityGapOn_le_of_forall_sub_le hXne hYne fun x hx y hy ↦ ?_
    have herg := ergodic_Icc_saddle_gap_le hT hcc.1 hcc.2 hgrad.1 hgrad.2
      (fun k _ ↦ degMidX_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k)
      (fun k _ ↦ degMidY_mem hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat hx₁ hy₁ k)
      hx hy
    dsimp only at herg
    have herg_α := mul_le_mul_of_nonneg_left herg hα_pos.le
    rw [Finset.mul_sum] at herg_α
    let φ : ℕ → ℝ := fun k ↦
      ‖x - degX X_set Y_set gx gy α τ τHat x₁ y₁ k‖ ^ 2 +
        ‖y - degY X_set Y_set gx gy α τ τHat x₁ y₁ k‖ ^ 2
    have hstep_sum :
        ∑ k ∈ Finset.Icc 1 T,
          α * ⟪Optimization.saddleGradOp gx gy
              (WithLp.toLp 2
                (degMidX X_set Y_set gx gy α τ τHat x₁ y₁ k,
                 degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k)),
            WithLp.toLp 2
              (degMidX X_set Y_set gx gy α τ τHat x₁ y₁ k,
               degMidY X_set Y_set gx gy α τ τHat x₁ y₁ k) -
              WithLp.toLp 2 (x, y)⟫_ℝ ≤
          ∑ k ∈ Finset.Icc 1 T,
            ((1 / 2) * (φ k - φ (k + 1)) + 24 * α ^ 2 * D * P) := by
      let xSeq := degX X_set Y_set gx gy α τ τHat x₁ y₁
      let ySeq := degY X_set Y_set gx gy α τ τHat x₁ y₁
      let xhSeq := degMidX X_set Y_set gx gy α τ τHat x₁ y₁
      let yhSeq := degMidY X_set Y_set gx gy α τ τHat x₁ y₁
      refine Finset.sum_le_sum fun k hk_mem ↦ ?_
      have hk : 1 ≤ k := (Finset.mem_Icc.1 hk_mem).1
      have hpair :
          ⟪Optimization.saddleGradOp gx gy (WithLp.toLp 2 (xhSeq k, yhSeq k)),
            WithLp.toLp 2 (xhSeq k, yhSeq k) - WithLp.toLp 2 (x, y)⟫_ℝ =
            ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ - ⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ := by
        have hsub_lp : WithLp.toLp 2 (xhSeq k, yhSeq k) - WithLp.toLp 2 (x, y) =
            WithLp.toLp 2 (xhSeq k - x, yhSeq k - y) := by
          rw [WithLp.ext_iff]; ext <;> simp [sub_eq_add_neg]
        rw [hsub_lp, Optimization.inner_saddleGradOp_apply]
      rw [hpair, mul_sub]
      have hl2 := deg_lemma2 hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁
        hL hD hx₁ hy₁ hα_pos hαL hk hx hy
      dsimp only at hl2
      have hl3 := (deg_lemma3 hXne hXcl hXconv hYne hYcl hYconv gx gy α τ τHat x₁ y₁
        hG hL hτ hτHat hx₁ hy₁ hα_pos.le hk).trans_eq
        (show 6 * α * G * L * (τ_max : ℝ) = 6 * α * P by dsimp only [P]; ring)
      let exk := degErrX X_set Y_set gx gy α τ τHat x₁ y₁ k
      let eyk := degErrY X_set Y_set gx gy α τ τHat x₁ y₁ k
      let exhk := degMidErrX X_set Y_set gx gy α τ τHat x₁ y₁ k
      let eyhk := degMidErrY X_set Y_set gx gy α τ τHat x₁ y₁ k
      have he1 : ‖exk‖ ≤ 6 * α * P := (le_max_left _ _).trans hl3
      have he2 : ‖exhk‖ ≤ 6 * α * P := ((le_max_left _ _).trans (le_max_right _ _)).trans hl3
      have he3 : ‖eyk‖ ≤ 6 * α * P :=
        ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hl3
      have he4 : ‖eyhk‖ ≤ 6 * α * P :=
        ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hl3
      have herr_sum : α * D * (‖exk‖ + ‖exhk‖ + ‖eyk‖ + ‖eyhk‖) ≤ 24 * α ^ 2 * D * P := by
        have hsum4 : ‖exk‖ + ‖exhk‖ + ‖eyk‖ + ‖eyhk‖ ≤ 4 * (6 * α * P) := by linarith
        linarith [mul_le_mul_of_nonneg_left hsum4 (mul_nonneg hα_pos.le hD0)]
      have hcast : ((k + 1 : ℕ) : ℤ) = (k : ℤ) + 1 := by push_cast; ring
      have hφ :
          (1 / 2) * (‖x - xSeq k‖ ^ 2 - ‖x - xSeq ((k : ℤ) + 1)‖ ^ 2 +
            ‖y - ySeq k‖ ^ 2 - ‖y - ySeq ((k : ℤ) + 1)‖ ^ 2) = (1 / 2) * (φ k - φ (k + 1)) := by
        dsimp only [φ, xSeq, ySeq]; rw [hcast]; ring
      change α * ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ -
        α * ⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ ≤ _ at hl2
      change α * ⟪gx (xhSeq k) (yhSeq k), xhSeq k - x⟫_ℝ -
        α * ⟪gy (xhSeq k) (yhSeq k), yhSeq k - y⟫_ℝ ≤ _
      linarith
    have htele :
        ∑ k ∈ Finset.Icc 1 T, ((1 / 2) * (φ k - φ (k + 1)) + 24 * α ^ 2 * D * P) ≤
          D ^ 2 + (T : ℝ) * (24 * α ^ 2 * D * P) := by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, sum_Icc_sub_succ φ hT,
        Finset.sum_const, Nat.card_Icc]
      have hsubT : T + 1 - 1 = T := by omega
      rw [hsubT, nsmul_eq_mul]
      have hφ_nn : 0 ≤ φ (T + 1) := by dsimp only [φ]; positivity
      have hx1_eq : degX X_set Y_set gx gy α τ τHat x₁ y₁ (1 : ℕ) = x₁ :=
        degX_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ le_rfl
      have hy1_eq : degY X_set Y_set gx gy α τ τHat x₁ y₁ (1 : ℕ) = y₁ :=
        degY_of_le_one X_set Y_set gx gy α τ τHat x₁ y₁ le_rfl
      have hφ1 : φ 1 ≤ 2 * D ^ 2 := by
        dsimp only [φ]; rw [hx1_eq, hy1_eq]
        linarith [pow_le_pow_left₀ (norm_nonneg _) (hD.1 x hx x₁ hx₁) 2,
          pow_le_pow_left₀ (norm_nonneg _) (hD.2 y hy y₁ hy₁) 2]
      linarith
    have hαT_pos : 0 < α * (T : ℝ) := mul_pos hα_pos hT_pos
    have hgap_raw :
        f (degAvgX X_set Y_set gx gy α τ τHat x₁ y₁ T) y -
          f x (degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T) ≤
          D ^ 2 / (α * (T : ℝ)) + 24 * α * D * P := by
      let xBar := degAvgX X_set Y_set gx gy α τ τHat x₁ y₁ T
      let yBar := degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T
      have htot :
          (α * (T : ℝ)) * (f xBar y - f x yBar) ≤ D ^ 2 + (T : ℝ) * (24 * α ^ 2 * D * P) := by
        have hmul_assoc :
            (α * (T : ℝ)) * (f xBar y - f x yBar) = α * ((T : ℝ) * (f xBar y - f x yBar)) := by ring
        rw [hmul_assoc]; exact herg_α.trans (hstep_sum.trans htele)
      have hrhs : (D ^ 2 + (T : ℝ) * (24 * α ^ 2 * D * P)) / (α * (T : ℝ)) =
          D ^ 2 / (α * (T : ℝ)) + 24 * α * D * P := by field_simp [hα_pos.ne', hT_pos.ne']
      exact ((le_div_iff₀' hαT_pos).2 htot).trans_eq hrhs
    let Q : ℝ := Real.sqrt (P / (T : ℝ))
    have hQ_nn : 0 ≤ Q := Real.sqrt_nonneg _
    have hR24_nn : 0 ≤ Real.sqrt 24 := Real.sqrt_nonneg _
    have hα_sq : α ^ 2 = 1 / S := by rw [hα_eq, Real.sq_sqrt (by positivity)]
    have hterm1 : 1 / (α * (T : ℝ)) = Real.sqrt 24 * Q := by
      refine (sq_eq_sq₀ (by positivity) (mul_nonneg hR24_nn hQ_nn)).1 ?_
      rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
        div_pow, one_pow, mul_pow, hα_sq]
      dsimp only [S]; field_simp [hP_pos.ne', hT_pos.ne']
    have hterm2 : 24 * α * P = Real.sqrt 24 * Q := by
      refine (sq_eq_sq₀ (by positivity) (mul_nonneg hR24_nn hQ_nn)).1 ?_
      have hsq : (24 * α * P) ^ 2 = 24 ^ 2 * α ^ 2 * P ^ 2 := by ring
      rw [mul_pow (Real.sqrt 24) Q, Real.sq_sqrt (by norm_num), Real.sq_sqrt (by positivity),
        hsq, hα_sq]
      dsimp only [S]; field_simp [hP_pos.ne', hT_pos.ne']
    have hrhs_eq :
        D ^ 2 / (α * (T : ℝ)) + 24 * α * D * P =
          Real.sqrt 24 * (D ^ 2 + D) * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) := by
      have h1 : D ^ 2 / (α * (T : ℝ)) = D ^ 2 * (1 / (α * (T : ℝ))) := by ring
      have h2 : 24 * α * D * P = D * (24 * α * P) := by ring
      rw [h1, h2, hterm1, hterm2]; dsimp only [Q, P]; ring
    exact hgap_raw.trans_eq hrhs_eq
  refine ⟨hbound, hbound.trans ?_⟩
  have hR24_le : Real.sqrt 24 ≤ 5 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
  have hD_le : D ^ 2 + D ≤ 2 * max D (D ^ 2) := by
    linarith [le_max_left D (D ^ 2), le_max_right D (D ^ 2)]
  have hprod_le : Real.sqrt 24 * (D ^ 2 + D) ≤ 10 * max D (D ^ 2) := by
    calc Real.sqrt 24 * (D ^ 2 + D)
        ≤ 5 * (2 * max D (D ^ 2)) := mul_le_mul hR24_le hD_le (by positivity) (by norm_num)
      _ = 10 * max D (D ^ 2) := by ring
  exact mul_le_mul_of_nonneg_right hprod_le (Real.sqrt_nonneg _)

/-- Ergodic duality-gap convergence bound `10 * D^2 * √(G * L * τ_max / T)` for Delayed
Extra-Gradient when `D ≥ 1` and `T ≥ L`. -/
theorem deg_theorem1 {m n : ℕ} {X_set : Set (Euclid m)} {Y_set : Set (Euclid n)}
    (hXne : X_set.Nonempty) (hXcl : IsClosed X_set) (hXconv : Convex ℝ X_set)
    (hYne : Y_set.Nonempty) (hYcl : IsClosed Y_set) (hYconv : Convex ℝ Y_set)
    {f : Euclid m → Euclid n → ℝ}
    {gx : Euclid m → Euclid n → Euclid m} {gy : Euclid m → Euclid n → Euclid n}
    {G L D α : ℝ} {τ τHat : ℕ → ℕ} {τ_max T : ℕ} {x₁ : Euclid m} {y₁ : Euclid n}
    (hgrad : HasPartialGradsOn f X_set Y_set gx gy)
    (hcc : IsConvexConcaveOn f X_set Y_set)
    (hG : SatisfiesAssumption1On gx gy X_set Y_set G)
    (hL : SatisfiesAssumption2On gx gy X_set Y_set L)
    (hD : HasDiamBoundOn X_set Y_set D)
    (hτ : IsBoundedDelaySeq τ τ_max)
    (hτHat : IsBoundedDelaySeq τHat τ_max)
    (hx₁ : x₁ ∈ X_set) (hy₁ : y₁ ∈ Y_set)
    (hT : 1 ≤ T) (hLT : L ≤ (T : ℝ)) (hD1 : 1 ≤ D)
    (hα : α = Real.sqrt (1 / (24 * G * L * (τ_max : ℝ) * (T : ℝ)))) :
    let xBar := degAvgX X_set Y_set gx gy α τ τHat x₁ y₁ T
    let yBar := degAvgY X_set Y_set gx gy α τ τHat x₁ y₁ T
    dualityGapOn f X_set Y_set xBar yBar ≤
      10 * D ^ 2 * Real.sqrt (G * L * (τ_max : ℝ) / (T : ℝ)) := by
  have huniv := (deg_theorem1_universal hXne hXcl hXconv hYne hYcl hYconv
    hgrad hcc hG hL hD hτ hτHat hx₁ hy₁ hT hLT hα).2
  have hmax : max D (D ^ 2) = D ^ 2 := max_eq_right (by nlinarith)
  simpa only [hmax] using huniv


end Papers.arxiv_2307_06886
