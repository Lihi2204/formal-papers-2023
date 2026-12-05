module

public import Mathlib.Basic.Real.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Polyhedral Hyperbolic Area Outer Approximation

Local formalization of the Sherali–Fraticelli–Meller polyhedral tangent outer approximation for
the hyperbolic area constraint `4 * lx * ly ≥ a` and its quantitative geometric-grid and
uniform-grid approximation guarantees.
-/

@[expose] public section

namespace Papers.arxiv_2309_02453.Optimization.HyperbolicArea

/-- Exact hyperbolic area requirement `0 ≤ lx`, `0 ≤ ly`, and `a ≤ 4 * lx * ly`. -/
def IsHyperbolicArea (a lx ly : ℝ) : Prop :=
  0 ≤ lx ∧ 0 ≤ ly ∧ a ≤ 4 * lx * ly

/-- Definitional characterization of `IsHyperbolicArea`. -/
theorem isHyperbolicArea_iff (a lx ly : ℝ) :
    IsHyperbolicArea a lx ly ↔ 0 ≤ lx ∧ 0 ≤ ly ∧ a ≤ 4 * lx * ly :=
  Iff.rfl

/-- Single Sherali–Fraticelli–Meller tangent cut at support half-length `s`. -/
def areaTangentCut (a s lx ly : ℝ) : Prop :=
  a * lx + 4 * s ^ 2 * ly ≥ 2 * a * s

/-- Definitional characterization of `areaTangentCut`. -/
theorem areaTangentCut_iff (a s lx ly : ℝ) :
    areaTangentCut a s lx ly ↔ a * lx + 4 * s ^ 2 * ly ≥ 2 * a * s :=
  Iff.rfl

/-- Polyhedral tangent outer approximation over a finite family of support points `supp`. -/
def IsAreaOuterApprox {Δ : ℕ} (a : ℝ) (supp : Fin Δ → ℝ) (lx ly : ℝ) : Prop :=
  0 ≤ lx ∧ 0 ≤ ly ∧ ∀ p : Fin Δ, areaTangentCut a (supp p) lx ly

/-- Definitional characterization of `IsAreaOuterApprox`. -/
theorem isAreaOuterApprox_iff {Δ : ℕ} (a : ℝ) (supp : Fin Δ → ℝ) (lx ly : ℝ) :
    IsAreaOuterApprox a supp lx ly ↔
      0 ≤ lx ∧ 0 ≤ ly ∧ ∀ p : Fin Δ, areaTangentCut a (supp p) lx ly :=
  Iff.rfl

/-- Any exact hyperbolic-area feasible point satisfies every tangent outer approximation when
`0 ≤ a`. -/
theorem IsHyperbolicArea.isAreaOuterApprox {Δ : ℕ} {a lx ly : ℝ} {supp : Fin Δ → ℝ}
    (h : IsHyperbolicArea a lx ly) (ha : 0 ≤ a) :
    IsAreaOuterApprox a supp lx ly := by
  refine ⟨h.1, h.2.1, fun p ↦ ?_⟩
  rcases h.1.eq_or_lt with rfl | hlx
  · have ha0 : a = 0 := le_antisymm (by linarith [h.2.2]) ha
    subst ha0
    dsimp [areaTangentCut]
    have hsq : 0 ≤ supp p ^ 2 := sq_nonneg _
    nlinarith [h.2.1]
  · dsimp [areaTangentCut]
    have hkey : 0 ≤ lx * (a * lx + 4 * supp p ^ 2 * ly - 2 * a * supp p) := by
      have h1 : 0 ≤ a * (lx - supp p) ^ 2 := mul_nonneg ha (sq_nonneg _)
      have h2 : 0 ≤ supp p ^ 2 * (4 * lx * ly - a) :=
        mul_nonneg (sq_nonneg _) (sub_nonneg.mpr h.2.2)
      nlinarith
    nlinarith

/-- Geometric progression of `k + 1` support points `lMin * r ^ p` (`p = 0, ..., k`). -/
def geomSupportGrid (lMin r : ℝ) (k : ℕ) : Fin (k + 1) → ℝ :=
  fun p ↦ lMin * r ^ (p : ℕ)

/-- Uniform progression of `k + 1` support points `lMin + p * (lMax - lMin) / k`. -/
noncomputable def unifSupportGrid (lMin lMax : ℝ) (k : ℕ) : Fin (k + 1) → ℝ :=
  fun p ↦ lMin + (p : ℝ) * ((lMax - lMin) / (k : ℝ))

private lemma area_bound_of_bracket {a s₁ s₂ lx ly : ℝ} (ha : 0 ≤ a) (hs₁ : 0 < s₁)
    (hs₁₂ : s₁ ≤ s₂) (h1 : s₁ ≤ lx) (h2 : lx ≤ s₂)
    (hc₁ : areaTangentCut a s₁ lx ly) (hc₂ : areaTangentCut a s₂ lx ly) :
    (4 * s₁ * s₂ / (s₁ + s₂) ^ 2) * a ≤ 4 * lx * ly := by
  have hs₂ : 0 < s₂ := lt_of_lt_of_le hs₁ hs₁₂
  have hlx : 0 < lx := lt_of_lt_of_le hs₁ h1
  have hsum_pos : 0 < (s₁ + s₂) ^ 2 := sq_pos_of_pos (add_pos hs₁ hs₂)
  rw [div_mul_eq_mul_div, div_le_iff₀ hsum_pos]
  by_cases hmid : lx * (s₁ + s₂) ≤ 2 * s₁ * s₂
  · have hcut : a * (2 * s₁ - lx) ≤ 4 * s₁ ^ 2 * ly := by
      dsimp [areaTangentCut] at hc₁; linarith
    have hpoly : 4 * s₁ ^ 3 * s₂ ≤ (s₁ + s₂) ^ 2 * lx * (2 * s₁ - lx) := by
      have hf1 : 0 ≤ 2 * s₁ * s₂ - lx * (s₁ + s₂) := sub_nonneg.mpr hmid
      have hf2 : 0 ≤ lx * (s₁ + s₂) - 2 * s₁ ^ 2 := by nlinarith
      nlinarith [mul_nonneg hf1 hf2]
    have hmul : 4 * s₁ ^ 3 * s₂ * a ≤ (s₁ + s₂) ^ 2 * lx * (4 * s₁ ^ 2 * ly) := by
      calc 4 * s₁ ^ 3 * s₂ * a
          ≤ (s₁ + s₂) ^ 2 * lx * (2 * s₁ - lx) * a := mul_le_mul_of_nonneg_right hpoly ha
        _ = (s₁ + s₂) ^ 2 * lx * (a * (2 * s₁ - lx)) := by ring
        _ ≤ (s₁ + s₂) ^ 2 * lx * (4 * s₁ ^ 2 * ly) :=
            mul_le_mul_of_nonneg_left hcut (mul_nonneg hsum_pos.le hlx.le)
    have hs1sq : 0 < s₁ ^ 2 := sq_pos_of_pos hs₁
    nlinarith
  · have hmid' : 2 * s₁ * s₂ ≤ lx * (s₁ + s₂) := le_of_not_ge hmid
    have hcut : a * (2 * s₂ - lx) ≤ 4 * s₂ ^ 2 * ly := by
      dsimp [areaTangentCut] at hc₂; linarith
    have hpoly : 4 * s₁ * s₂ ^ 3 ≤ (s₁ + s₂) ^ 2 * lx * (2 * s₂ - lx) := by
      have hf1 : 0 ≤ lx * (s₁ + s₂) - 2 * s₁ * s₂ := sub_nonneg.mpr hmid'
      have hf2 : 0 ≤ 2 * s₂ ^ 2 - lx * (s₁ + s₂) := by nlinarith
      nlinarith [mul_nonneg hf1 hf2]
    have hmul : 4 * s₁ * s₂ ^ 3 * a ≤ (s₁ + s₂) ^ 2 * lx * (4 * s₂ ^ 2 * ly) := by
      calc 4 * s₁ * s₂ ^ 3 * a
          ≤ (s₁ + s₂) ^ 2 * lx * (2 * s₂ - lx) * a := mul_le_mul_of_nonneg_right hpoly ha
        _ = (s₁ + s₂) ^ 2 * lx * (a * (2 * s₂ - lx)) := by ring
        _ ≤ (s₁ + s₂) ^ 2 * lx * (4 * s₂ ^ 2 * ly) :=
            mul_le_mul_of_nonneg_left hcut (mul_nonneg hsum_pos.le hlx.le)
    have hs2sq : 0 < s₂ ^ 2 := sq_pos_of_pos hs₂
    nlinarith

private lemma exists_bracket_of_monotone {k : ℕ} (hk : 0 < k) {f : Fin (k + 1) → ℝ}
    (hf : Monotone f) {x : ℝ} (h0 : f 0 ≤ x) (hkx : x ≤ f ⟨k, Nat.lt_succ_self k⟩) :
    ∃ j : Fin k, f j.castSucc ≤ x ∧ x ≤ f j.succ := by
  induction k with
  | zero => exact absurd hk (lt_irrefl 0)
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm
      exact ⟨0, h0, hkx⟩
    · have hm_pos : 0 < m := Nat.pos_of_ne_zero hm
      let prev : Fin (m + 2) := ⟨m, by omega⟩
      by_cases hx : x ≤ f prev
      · let f' : Fin (m + 1) → ℝ := fun p ↦ f p.castSucc
        have hf' : Monotone f' := fun a b hab ↦ hf (Fin.castSucc_le_castSucc_iff.mpr hab)
        obtain ⟨j, hj1, hj2⟩ := ih hm_pos hf' h0 hx
        exact ⟨j.castSucc, hj1, hj2⟩
      · exact ⟨⟨m, Nat.lt_succ_self m⟩, le_of_not_ge hx, hkx⟩

/-- Quantitative worst-case area guarantee for the geometric support grid `geomSupportGrid`. -/
theorem isAreaOuterApprox_geomSupportGrid_area_bound {k : ℕ} {a lMin r lx ly : ℝ}
    (ha : 0 ≤ a) (hlMin : 0 < lMin) (hr : 1 ≤ r) (hxMin : lMin ≤ lx)
    (hxMax : lx ≤ lMin * r ^ k)
    (happrox : IsAreaOuterApprox a (geomSupportGrid lMin r k) lx ly) :
    (4 * r / (1 + r) ^ 2) * a ≤ 4 * lx * ly := by
  have hr_pos : 0 < r := lt_of_lt_of_le zero_lt_one hr
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hlx_eq : lx = lMin := le_antisymm (by simpa using hxMax) hxMin
    have hc := happrox.2.2 0
    dsimp [areaTangentCut, geomSupportGrid] at hc
    rw [pow_zero, mul_one, hlx_eq] at hc
    have h4 : a ≤ 4 * lMin * ly := by
      have h1 : a * lMin ≤ 4 * lMin ^ 2 * ly := by linarith
      nlinarith
    have hfac : 4 * r / (1 + r) ^ 2 ≤ 1 := by
      rw [div_le_one (sq_pos_of_pos (by linarith))]
      nlinarith [sq_nonneg (1 - r)]
    calc (4 * r / (1 + r) ^ 2) * a ≤ 1 * a := mul_le_mul_of_nonneg_right hfac ha
      _ = a := one_mul a
      _ ≤ 4 * lMin * ly := h4
      _ = 4 * lx * ly := by rw [hlx_eq]
  · have hmono : Monotone (geomSupportGrid lMin r k) := by
      intro p q hpq
      dsimp [geomSupportGrid]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr hpq) hlMin.le
    have h0 : geomSupportGrid lMin r k 0 ≤ lx := by
      simpa [geomSupportGrid] using hxMin
    have hkx : lx ≤ geomSupportGrid lMin r k ⟨k, Nat.lt_succ_self k⟩ := by
      simpa [geomSupportGrid] using hxMax
    obtain ⟨j, hj1, hj2⟩ := exists_bracket_of_monotone hk hmono h0 hkx
    set s₁ := geomSupportGrid lMin r k j.castSucc
    set s₂ := geomSupportGrid lMin r k j.succ
    have hs₁ : 0 < s₁ := mul_pos hlMin (pow_pos hr_pos _)
    have hs₂_eq : s₂ = r * s₁ := by
      dsimp [s₁, s₂, geomSupportGrid]
      rw [pow_succ']
      ring
    have hs₁₂ : s₁ ≤ s₂ := by rw [hs₂_eq]; nlinarith
    have hbr := area_bound_of_bracket ha hs₁ hs₁₂ hj1 hj2
      (happrox.2.2 j.castSucc) (happrox.2.2 j.succ)
    have hratio : 4 * s₁ * s₂ / (s₁ + s₂) ^ 2 = 4 * r / (1 + r) ^ 2 := by
      rw [hs₂_eq]
      have hs1_ne : s₁ ≠ 0 := hs₁.ne'
      have h1r_ne : (1 + r) ≠ 0 := by linarith
      field_simp
    rwa [hratio] at hbr

/-- Quantitative worst-case area guarantee for the uniform support grid `unifSupportGrid`. -/
theorem isAreaOuterApprox_unifSupportGrid_area_bound {k : ℕ} {a lMin lMax lx ly : ℝ}
    (ha : 0 ≤ a) (hlMin : 0 < lMin) (hl : lMin ≤ lMax) (hk : 0 < k)
    (hxMin : lMin ≤ lx) (hxMax : lx ≤ lMax)
    (happrox : IsAreaOuterApprox a (unifSupportGrid lMin lMax k) lx ly) :
    (4 * lMin * (lMin + (lMax - lMin) / (k : ℝ)) /
        (2 * lMin + (lMax - lMin) / (k : ℝ)) ^ 2) * a ≤ 4 * lx * ly := by
  set d : ℝ := (lMax - lMin) / (k : ℝ)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  have hd : 0 ≤ d := div_nonneg (sub_nonneg.mpr hl) hk_pos.le
  have hmono : Monotone (unifSupportGrid lMin lMax k) := by
    intro p q hpq
    dsimp [unifSupportGrid]
    have hpq' : ((p : ℕ) : ℝ) ≤ ((q : ℕ) : ℝ) := Nat.cast_le.mpr hpq
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hpq' hd)
  have h0 : unifSupportGrid lMin lMax k 0 ≤ lx := by
    simpa [unifSupportGrid] using hxMin
  have hkx : lx ≤ unifSupportGrid lMin lMax k ⟨k, Nat.lt_succ_self k⟩ := by
    dsimp [unifSupportGrid]
    have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
    have heq : lMin + (k : ℝ) * ((lMax - lMin) / (k : ℝ)) = lMax := by
      field_simp; ring
    linarith
  obtain ⟨j, hj1, hj2⟩ := exists_bracket_of_monotone hk hmono h0 hkx
  set s₁ := unifSupportGrid lMin lMax k j.castSucc
  set s₂ := unifSupportGrid lMin lMax k j.succ
  have hlMin_le_s₁ : lMin ≤ s₁ := by
    dsimp [s₁, unifSupportGrid]
    have hnn : 0 ≤ ((j.1 : ℕ) : ℝ) * d := mul_nonneg (Nat.cast_nonneg _) hd
    linarith
  have hs₁ : 0 < s₁ := lt_of_lt_of_le hlMin hlMin_le_s₁
  have hs₂_eq : s₂ = s₁ + d := by
    dsimp [s₁, s₂, unifSupportGrid]
    push_cast
    ring
  have hs₁₂ : s₁ ≤ s₂ := by rw [hs₂_eq]; linarith
  have hbr := area_bound_of_bracket ha hs₁ hs₁₂ hj1 hj2
    (happrox.2.2 j.castSucc) (happrox.2.2 j.succ)
  have hratio_le :
      4 * lMin * (lMin + d) / (2 * lMin + d) ^ 2 ≤ 4 * s₁ * s₂ / (s₁ + s₂) ^ 2 := by
    rw [hs₂_eq]
    have hden1 : 0 < (2 * lMin + d) ^ 2 := sq_pos_of_pos (by linarith)
    have hden2 : 0 < (s₁ + (s₁ + d)) ^ 2 := sq_pos_of_pos (by linarith)
    rw [div_le_div_iff₀ hden1 hden2]
    have hdiff :
        4 * s₁ * (s₁ + d) * (2 * lMin + d) ^ 2 -
            4 * lMin * (lMin + d) * (s₁ + (s₁ + d)) ^ 2 =
          4 * d ^ 2 * (s₁ - lMin) * (s₁ + lMin + d) := by ring
    have hnn : 0 ≤ 4 * d ^ 2 * (s₁ - lMin) * (s₁ + lMin + d) := by
      have h1 : 0 ≤ 4 * d ^ 2 := by positivity
      have h2 : 0 ≤ s₁ - lMin := sub_nonneg.mpr hlMin_le_s₁
      have h3 : 0 ≤ s₁ + lMin + d := by linarith
      exact mul_nonneg (mul_nonneg h1 h2) h3
    linarith
  exact le_trans (mul_le_mul_of_nonneg_right hratio_le ha) hbr

end Papers.arxiv_2309_02453.Optimization.HyperbolicArea
