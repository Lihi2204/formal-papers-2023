module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Siddharth Gupta, Marc van Kreveld, Othon
   Michail, Andreas Padalkin, "Collision Detection for Modular Robots -- it is easy to cause
   collisions and hard to avoid them", arXiv:2305.01015, https://arxiv.org/abs/2305.01015.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01015.Model
import Mathlib.Data.Nat.GCD.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Canonical Half-Circle Primitive Integer Directions

This module defines the canonical half-circle primitive direction type `LineDir` (`[0, π)`) with
an exact integer `LinearOrder` via 2D cross products, together with the canonical decomposition
`dirOfVec` of any nonzero vector in `ℤ²` into `(sign, dir, mult)` and the fundamental dot-product
/ order correspondence `dot_pos_iff_lineDir`.

## Main definitions

- `Papers.arxiv_2305_01015.LineDir`: primitive integer directions in `[0, π)`.
- `Papers.arxiv_2305_01015.dirOfVec`: canonical `(sign, dir, mult)` decomposition.

## Main results

- `Papers.arxiv_2305_01015.LineDir.instLinearOrder`: exact integer `LinearOrder` on `LineDir`.
- `Papers.arxiv_2305_01015.dirOfVec_reconstruct`: reconstruction identity.
- `Papers.arxiv_2305_01015.dot_pos_iff_lineDir`: half-space dot product reduces to a single
  pivot comparison in `LineDir`.
-/

public section

namespace Papers.arxiv_2305_01015

/-- A primitive integer direction `(dx, dy)` in the half-circle `[0, π)`:
either `dy > 0`, or `dy = 0` and `dx > 0`, with `gcd(|dx|, |dy|) = 1`. -/
@[ext]
structure LineDir where
  /-- Horizontal component. -/
  dx : ℤ
  /-- Vertical component. -/
  dy : ℤ
  /-- Half-circle normalization (`[0, π)`). -/
  inHalf : 0 < dy ∨ (dy = 0 ∧ 0 < dx)
  /-- Primitivity (`gcd(|dx|, |dy|) = 1`). -/
  coprime : Nat.gcd dx.natAbs dy.natAbs = 1
  deriving DecidableEq

namespace LineDir

/-- The underlying `GridPos` vector `(dx, dy)`. -/
@[expose] def toVec (d : LineDir) : GridPos := (d.dx, d.dy)

/-- First coordinate of `LineDir.toVec`. -/
@[simp] theorem toVec_fst (d : LineDir) : d.toVec.1 = d.dx := rfl
/-- Second coordinate of `LineDir.toVec`. -/
@[simp] theorem toVec_snd (d : LineDir) : d.toVec.2 = d.dy := rfl

/-- Horizontal canonical direction `(1, 0)`. -/
@[expose] def horiz : LineDir :=
  ⟨1, 0, Or.inr ⟨rfl, by omega⟩, by decide⟩

/-- `dx` component of `LineDir.horiz`. -/
@[simp] theorem horiz_dx : horiz.dx = 1 := rfl
/-- `dy` component of `LineDir.horiz`. -/
@[simp] theorem horiz_dy : horiz.dy = 0 := rfl

/-- Vertical canonical direction `(0, 1)`. -/
@[expose] def vert : LineDir :=
  ⟨0, 1, Or.inl (by omega), by decide⟩

/-- `dx` component of `LineDir.vert`. -/
@[simp] theorem vert_dx : vert.dx = 0 := rfl
/-- `dy` component of `LineDir.vert`. -/
@[simp] theorem vert_dy : vert.dy = 1 := rfl

/-- Every `LineDir` has `0 ≤ dy`. -/
theorem dy_nonneg (d : LineDir) : 0 ≤ d.dy := by
  rcases d.inHalf with h | ⟨h, _⟩ <;> omega

/-- Every `LineDir` is nonzero. -/
theorem toVec_ne_zero (d : LineDir) : d.toVec ≠ (0, 0) := by
  intro h
  have hx : d.dx = 0 := congrArg Prod.fst h
  have hy : d.dy = 0 := congrArg Prod.snd h
  rcases d.inHalf with h1 | ⟨_, h2⟩ <;> omega

/-- Strict angular order on `[0, π)`: `a < b` iff `a.dx * b.dy - a.dy * b.dx > 0`. -/
@[expose] def ltRel (a b : LineDir) : Prop :=
  0 < a.dx * b.dy - a.dy * b.dx

/-- Non-strict angular order on `[0, π)`. -/
@[expose] def leRel (a b : LineDir) : Prop :=
  0 ≤ a.dx * b.dy - a.dy * b.dx

private theorem eq_of_cross_eq_zero {a b : LineDir}
    (h : a.dx * b.dy - a.dy * b.dx = 0) : a = b := by
  have heq : a.dx * b.dy = a.dy * b.dx := by linarith
  rcases a.inHalf with hay | ⟨hay, hax⟩
  · rcases b.inHalf with hby | ⟨hby, hbx⟩
    · have hnat : a.dx.natAbs * b.dy.natAbs = a.dy.natAbs * b.dx.natAbs := by
        have := congrArg Int.natAbs heq
        simpa only [Int.natAbs_mul] using this
      have ha_cop : Nat.Coprime a.dx.natAbs a.dy.natAbs := a.coprime
      have hb_cop : Nat.Coprime b.dx.natAbs b.dy.natAbs := b.coprime
      have hdvd1 : a.dy.natAbs ∣ b.dy.natAbs := by
        have h1 : a.dy.natAbs ∣ a.dx.natAbs * b.dy.natAbs := ⟨b.dx.natAbs, hnat⟩
        exact ha_cop.symm.dvd_of_dvd_mul_left h1
      have hdvd2 : b.dy.natAbs ∣ a.dy.natAbs := by
        have h1 : b.dy.natAbs ∣ b.dx.natAbs * a.dy.natAbs := by
          refine ⟨a.dx.natAbs, ?_⟩
          linarith
        exact hb_cop.symm.dvd_of_dvd_mul_left h1
      have hy_abs : a.dy.natAbs = b.dy.natAbs := Nat.dvd_antisymm hdvd1 hdvd2
      have hy : a.dy = b.dy := by omega
      have hx : a.dx = b.dx := by
        rw [hy] at heq
        exact mul_right_cancel₀ (by omega : b.dy ≠ 0) (heq.trans (mul_comm _ _))
      exact LineDir.ext hx hy
    · rw [hby] at heq
      have : 0 < a.dy * b.dx := mul_pos hay hbx
      linarith
  · rw [hay] at heq
    have hby : b.dy = 0 := by
      rcases mul_eq_zero.mp (show a.dx * b.dy = 0 by linarith) with h1 | h2
      · omega
      · exact h2
    have hbx : 0 < b.dx := by
      rcases b.inHalf with h1 | ⟨_, h2⟩
      · omega
      · exact h2
    have ha1 : a.dx.natAbs = 1 := by
      have := a.coprime
      rw [hay] at this
      simpa using this
    have hb1 : b.dx.natAbs = 1 := by
      have := b.coprime
      rw [hby] at this
      simpa using this
    exact LineDir.ext (by omega) (by omega)

private theorem ltRel_trans {a b c : LineDir} (hab : ltRel a b) (hbc : ltRel b c) :
    ltRel a c := by
  unfold ltRel at hab hbc ⊢
  have hay := a.dy_nonneg
  have hby := b.dy_nonneg
  have hcy := c.dy_nonneg
  rcases b.inHalf with hby_pos | ⟨hby0, hbx_pos⟩
  · have hid : b.dy * (a.dx * c.dy - a.dy * c.dx) =
        c.dy * (a.dx * b.dy - a.dy * b.dx) + a.dy * (b.dx * c.dy - b.dy * c.dx) := by ring
    by_cases hcy_pos : 0 < c.dy
    · have h1 : 0 < c.dy * (a.dx * b.dy - a.dy * b.dx) := mul_pos hcy_pos hab
      have h2 : 0 ≤ a.dy * (b.dx * c.dy - b.dy * c.dx) := mul_nonneg hay (by linarith)
      nlinarith
    · have hcy0 : c.dy = 0 := by omega
      have hcx_pos : 0 < c.dx := by
        rcases c.inHalf with h | ⟨_, h⟩ <;> omega
      rw [hcy0] at hbc
      have : 0 < b.dy * c.dx := mul_pos hby_pos hcx_pos
      linarith
  · rw [hby0] at hab
    have : 0 ≤ a.dy * b.dx := mul_nonneg hay (by omega)
    linarith

instance instLinearOrder : LinearOrder LineDir where
  le := leRel
  lt := ltRel
  le_refl a := by unfold leRel; linarith
  le_trans a b c hab hbc := by
    unfold leRel at hab hbc ⊢
    by_cases h1 : a.dx * b.dy - a.dy * b.dx = 0
    · rw [eq_of_cross_eq_zero h1]; exact hbc
    · by_cases h2 : b.dx * c.dy - b.dy * c.dx = 0
      · rw [← eq_of_cross_eq_zero h2]; exact hab
      · have h1' : ltRel a b := by unfold ltRel; linarith [lt_of_le_of_ne hab (Ne.symm h1)]
        have h2' : ltRel b c := by unfold ltRel; linarith [lt_of_le_of_ne hbc (Ne.symm h2)]
        exact le_of_lt (ltRel_trans h1' h2')
  lt_iff_le_not_ge a b := by
    unfold ltRel leRel
    constructor
    · intro h
      refine ⟨le_of_lt h, fun hba => ?_⟩
      have : b.dx * a.dy - b.dy * a.dx = -(a.dx * b.dy - a.dy * b.dx) := by ring
      linarith
    · rintro ⟨h1, h2⟩
      have : b.dx * a.dy - b.dy * a.dx = -(a.dx * b.dy - a.dy * b.dx) := by ring
      by_contra hle
      push Not at hle
      exact h2 (by linarith)
  le_antisymm a b hab hba := by
    unfold leRel at hab hba
    have : b.dx * a.dy - b.dy * a.dx = -(a.dx * b.dy - a.dy * b.dx) := by ring
    exact eq_of_cross_eq_zero (by linarith)
  le_total a b := by
    unfold leRel
    have : b.dx * a.dy - b.dy * a.dx = -(a.dx * b.dy - a.dy * b.dx) := by ring
    rcases le_or_gt (0 : ℤ) (a.dx * b.dy - a.dy * b.dx) with h | h
    · exact Or.inl h
    · exact Or.inr (by linarith)
  toDecidableLE a b := inferInstanceAs (Decidable (0 ≤ a.dx * b.dy - a.dy * b.dx))
  toDecidableEq := inferInstance
  toDecidableLT a b := inferInstanceAs (Decidable (0 < a.dx * b.dy - a.dy * b.dx))

/-- `a < b` iff `a.dx * b.dy - a.dy * b.dx > 0`. -/
theorem lt_iff_cross_pos (a b : LineDir) : a < b ↔ 0 < a.dx * b.dy - a.dy * b.dx := Iff.rfl

/-- `a ≤ b` iff `a.dx * b.dy - a.dy * b.dx ≥ 0`. -/
theorem le_iff_cross_nonneg (a b : LineDir) : a ≤ b ↔ 0 ≤ a.dx * b.dy - a.dy * b.dx := Iff.rfl

end LineDir

/-- Canonical decomposition of a nonzero integer vector `v = (vx, vy)` into:
- `sign : Bool` (`true` if `v` points in `[0, π)`, `false` if in `[π, 2π)`),
- `dir : LineDir`,
- `mult : ℕ` (`mult > 0`),
satisfying `v = (if sign then mult else -mult) • dir.toVec`. -/
@[expose] def dirOfVec (v : GridPos) (hv : v ≠ (0, 0)) : Bool × LineDir × ℕ :=
  let g : ℕ := Nat.gcd v.1.natAbs v.2.natAbs
  have hg_pos : 0 < g := Nat.pos_of_ne_zero fun h => by
    have h1 := Nat.gcd_eq_zero_iff.mp h
    exact hv (Prod.ext (Int.natAbs_eq_zero.mp h1.1) (Int.natAbs_eq_zero.mp h1.2))
  let s : Bool := decide (0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1))
  let vx : ℤ := if s then v.1 else -v.1
  let vy : ℤ := if s then v.2 else -v.2
  have hvx_abs : vx.natAbs = v.1.natAbs := by
    dsimp only [vx]; split_ifs <;> simp [Int.natAbs_neg]
  have hvy_abs : vy.natAbs = v.2.natAbs := by
    dsimp only [vy]; split_ifs <;> simp [Int.natAbs_neg]
  have hgx : (g : ℤ) ∣ vx := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hvx_abs]
    exact Nat.gcd_dvd_left _ _
  have hgy : (g : ℤ) ∣ vy := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast, hvy_abs]
    exact Nat.gcd_dvd_right _ _
  let dx : ℤ := vx / (g : ℤ)
  let dy : ℤ := vy / (g : ℤ)
  have hmulx : (g : ℤ) * dx = vx := Int.mul_ediv_cancel' hgx
  have hmuly : (g : ℤ) * dy = vy := Int.mul_ediv_cancel' hgy
  have hinHalf : 0 < dy ∨ (dy = 0 ∧ 0 < dx) := by
    have hvy_half : 0 < vy ∨ (vy = 0 ∧ 0 < vx) := by
      dsimp only [vx, vy, s]
      by_cases h : 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)
      · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]; exact h
      · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
        have hne : v.1 ≠ 0 ∨ v.2 ≠ 0 := by
          by_contra h0; push Not at h0; exact hv (Prod.ext h0.1 h0.2)
        omega
    rcases hvy_half with h1 | ⟨h1, h2⟩
    · left; nlinarith
    · right
      have hdy0 : dy = 0 := by nlinarith
      exact ⟨hdy0, by nlinarith⟩
  have hcop : Nat.gcd dx.natAbs dy.natAbs = 1 := by
    have hgcd_mul : Nat.gcd (g * dx.natAbs) (g * dy.natAbs) = g := by
      have hx_eq : g * dx.natAbs = v.1.natAbs := by
        have := congrArg Int.natAbs hmulx
        simpa only [Int.natAbs_mul, Int.natAbs_natCast, hvx_abs] using this
      have hy_eq : g * dy.natAbs = v.2.natAbs := by
        have := congrArg Int.natAbs hmuly
        simpa only [Int.natAbs_mul, Int.natAbs_natCast, hvy_abs] using this
      rw [hx_eq, hy_eq]
    rw [Nat.gcd_mul_left] at hgcd_mul
    exact Nat.eq_of_mul_eq_mul_left hg_pos (by simpa using hgcd_mul)
  (s, ⟨dx, dy, hinHalf, hcop⟩, g)

/-- Multiplicity returned by `dirOfVec` is positive. -/
theorem dirOfVec_mult_pos (v : GridPos) (hv : v ≠ (0, 0)) : 0 < (dirOfVec v hv).2.2 := by
  unfold dirOfVec
  dsimp only
  exact Nat.pos_of_ne_zero fun h => by
    have h1 := Nat.gcd_eq_zero_iff.mp h
    exact hv (Prod.ext (Int.natAbs_eq_zero.mp h1.1) (Int.natAbs_eq_zero.mp h1.2))

/-- Reconstruction identity for `dirOfVec`. -/
theorem dirOfVec_reconstruct (v : GridPos) (hv : v ≠ (0, 0)) :
    let r := dirOfVec v hv
    let s : ℤ := if r.1 then (r.2.2 : ℤ) else -(r.2.2 : ℤ)
    vecSMul s r.2.1.toVec = v := by
  unfold dirOfVec LineDir.toVec
  dsimp only
  rw [vecSMul_pair]
  set g : ℕ := Nat.gcd v.1.natAbs v.2.natAbs
  have hgx : (g : ℤ) ∣ v.1 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact Nat.gcd_dvd_left _ _
  have hgy : (g : ℤ) ∣ v.2 := by
    rw [← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]; exact Nat.gcd_dvd_right _ _
  by_cases h : 0 < v.2 ∨ (v.2 = 0 ∧ 0 < v.1)
  · simp only [decide_eq_true_eq.mpr h, ↓reduceIte]
    exact Prod.ext (Int.mul_ediv_cancel' hgx) (Int.mul_ediv_cancel' hgy)
  · simp only [decide_eq_false_iff_not.mpr h, Bool.false_eq_true, ↓reduceIte]
    have hgx' : (g : ℤ) ∣ -v.1 := dvd_neg.mpr hgx
    have hgy' : (g : ℤ) ∣ -v.2 := dvd_neg.mpr hgy
    have hx := Int.mul_ediv_cancel' hgx'
    have hy := Int.mul_ediv_cancel' hgy'
    exact Prod.ext (by linarith) (by linarith)

/-- Fundamental dot-product / order correspondence: for any nonzero query direction `ρ` and
any canonical direction `d : LineDir`, letting `(s_ρ, d_ρ, g_ρ) := dirOfVec (ρ.2, -ρ.1) _`,
the sign of `vecDot d.toVec ρ` is determined strictly by comparing `d` against `d_ρ`. -/
theorem dot_pos_iff_lineDir (ρ : GridPos) (hρ : ρ ≠ (0, 0)) (d : LineDir) :
    let ρp : GridPos := (ρ.2, -ρ.1)
    have hρp : ρp ≠ (0, 0) := fun h => by
      have h1 : ρ.2 = 0 := congrArg Prod.fst h
      have h2 : -ρ.1 = 0 := congrArg Prod.snd h
      exact hρ (Prod.ext (by omega) h1)
    let r := dirOfVec ρp hρp
    (0 < vecDot d.toVec ρ ↔ if r.1 then r.2.1 < d else d < r.2.1) ∧
    (0 < vecDot (vecNeg d.toVec) ρ ↔ if r.1 then d < r.2.1 else r.2.1 < d) ∧
    (vecDot d.toVec ρ = 0 ↔ d = r.2.1) := by
  intro ρp hρp r
  have hrec := dirOfVec_reconstruct ρp hρp
  have hg_pos : (0 : ℤ) < (r.2.2 : ℤ) := Int.natCast_pos.mpr (dirOfVec_mult_pos ρp hρp)
  have hcross_eq : vecDot d.toVec ρ = vecCross ρp d.toVec := by
    rw [vecDot_eq, vecCross_eq]; dsimp only [LineDir.toVec, ρp]; ring
  have hneg_dot : vecDot (vecNeg d.toVec) ρ = -vecDot d.toVec ρ := by
    rw [vecDot_eq, vecDot_eq, vecNeg_fst, vecNeg_snd]; ring
  cases hs : r.1 with
  | true =>
    have hrec' : vecSMul (r.2.2 : ℤ) r.2.1.toVec = ρp := by
      simpa only [r, hs, ↓reduceIte] using hrec
    simp only [Prod.ext_iff, vecSMul_fst, vecSMul_snd, LineDir.toVec_fst,
      LineDir.toVec_snd] at hrec'
    simp only [↓reduceIte]
    have h1 : (r.2.2 : ℤ) * r.2.1.dx = ρ.2 := hrec'.1
    have h2 : (r.2.2 : ℤ) * r.2.1.dy = -ρ.1 := hrec'.2
    have hdot : vecDot d.toVec ρ =
        (r.2.2 : ℤ) * (r.2.1.dx * d.dy - r.2.1.dy * d.dx) := by
      rw [hcross_eq, vecCross_eq]; dsimp only [LineDir.toVec, ρp]; rw [← h1, ← h2]; ring
    rw [hneg_dot, hdot, LineDir.lt_iff_cross_pos, LineDir.lt_iff_cross_pos]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun h => by nlinarith, fun h => mul_pos hg_pos h⟩
    · constructor
      · intro h
        have hcross : d.dx * r.2.1.dy - d.dy * r.2.1.dx =
            -(r.2.1.dx * d.dy - r.2.1.dy * d.dx) := by ring
        nlinarith
      · intro h
        have hcross : d.dx * r.2.1.dy - d.dy * r.2.1.dx =
            -(r.2.1.dx * d.dy - r.2.1.dy * d.dx) := by ring
        nlinarith
    · constructor
      · intro h
        have hc : r.2.1.dx * d.dy - r.2.1.dy * d.dx = 0 := by nlinarith
        have hle1 : r.2.1 ≤ d := by rw [LineDir.le_iff_cross_nonneg]; linarith
        have hle2 : d ≤ r.2.1 := by
          rw [LineDir.le_iff_cross_nonneg]
          have : d.dx * r.2.1.dy - d.dy * r.2.1.dx =
              -(r.2.1.dx * d.dy - r.2.1.dy * d.dx) := by ring
          linarith
        exact (le_antisymm hle1 hle2).symm
      · intro h; rw [h]; ring
  | false =>
    have hrec' : vecSMul (-(r.2.2 : ℤ)) r.2.1.toVec = ρp := by
      simpa only [r, hs, Bool.false_eq_true, ↓reduceIte] using hrec
    simp only [Prod.ext_iff, vecSMul_fst, vecSMul_snd, LineDir.toVec_fst,
      LineDir.toVec_snd] at hrec'
    simp only [Bool.false_eq_true, ↓reduceIte]
    have h1 : -(r.2.2 : ℤ) * r.2.1.dx = ρ.2 := hrec'.1
    have h2 : -(r.2.2 : ℤ) * r.2.1.dy = -ρ.1 := hrec'.2
    have hdot : vecDot d.toVec ρ =
        (r.2.2 : ℤ) * (d.dx * r.2.1.dy - d.dy * r.2.1.dx) := by
      rw [hcross_eq, vecCross_eq]; dsimp only [LineDir.toVec, ρp]; rw [← h1, ← h2]; ring
    rw [hneg_dot, hdot, LineDir.lt_iff_cross_pos, LineDir.lt_iff_cross_pos]
    refine ⟨?_, ?_, ?_⟩
    · exact ⟨fun h => by nlinarith, fun h => mul_pos hg_pos h⟩
    · constructor
      · intro h
        have hcross : r.2.1.dx * d.dy - r.2.1.dy * d.dx =
            -(d.dx * r.2.1.dy - d.dy * r.2.1.dx) := by ring
        nlinarith
      · intro h
        have hcross : r.2.1.dx * d.dy - r.2.1.dy * d.dx =
            -(d.dx * r.2.1.dy - d.dy * r.2.1.dx) := by ring
        nlinarith
    · constructor
      · intro h
        have hc : d.dx * r.2.1.dy - d.dy * r.2.1.dx = 0 := by nlinarith
        have hle1 : d ≤ r.2.1 := by rw [LineDir.le_iff_cross_nonneg]; linarith
        have hle2 : r.2.1 ≤ d := by
          rw [LineDir.le_iff_cross_nonneg]
          have : r.2.1.dx * d.dy - r.2.1.dy * d.dx =
              -(d.dx * r.2.1.dy - d.dy * r.2.1.dx) := by ring
          linarith
        exact le_antisymm hle1 hle2
      · intro h; rw [h]; ring

end Papers.arxiv_2305_01015
