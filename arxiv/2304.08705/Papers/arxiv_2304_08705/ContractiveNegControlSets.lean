module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, "The chain control set of discrete-time linear system on the affine two-dimensional
   Lie group", arXiv:2304.08705 (v1), https://arxiv.org/abs/2304.08705. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_08705.AffineGroupSystem
import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Oscillating Contractive Control Sets for Fiber-Preserving Affine Systems

This module formalizes the classification of control sets for the fiber-preserving discrete-time
linear control system $f_u(x, y) = (x, a(x - 1) + d y + g(u) x)$ on $\mathrm{Aff}(2, \mathbb{R})_+$
in the oscillating contractive regime $-1 < d < 0$, over a compact connected control space $U$
with continuous $g : U \to \mathbb{R}$ (Section 3 of Cavalheiro, Santana, and Cossich,
`arXiv:2304.08705v4`). All results are proved under standard Lean axioms.

## Main declarations

- `affFiberSum_neg_even_bounds`, `affFiberSum_neg_odd_bounds`: inductive parity bounds on the
  weighted drift sum $S_k^u(x, 0)$ for $-1 < d < 0$ (Remark 9).
- `contractiveNegControlSet`, `contractiveNegControlSet_def`, `mem_contractiveNegControlSet_iff`:
  vertical interval sets
  $D_x = \{x\} \times \left[\frac{d M(x) + m(x)}{1 - d^2}, \frac{M(x) + d m(x)}{1 - d^2}\right]$
  for $-1 < d < 0$.
- `contractiveNegControlSet_nonempty`, `contractiveNegControlSet_invariant`,
  `contractiveNegControlSet_approxCtrl`: nonemptiness, forward invariance, and approximate
  controllability via 2-periodic alternating controls on $D_x$.
- `isControlSet_contractiveNegControlSet`, `eq_contractiveNegControlSet_of_isControlSet`:
  verification that each $D_x$ is a control set and that every control set for $-1 < d < 0$ has
  the form $D_x$ for a unique $x \in \mathbb{R}_+$ (Proposition 10).
- `contractiveNegControlSet_example`: non-vacuity witness for $U = [-1, 1]$, $g(u) = u$, $a = 0$,
  and $d = -1/2$, where $D_x = \{x\} \times [-2x, 2x]$.
-/

public section

namespace Papers.arxiv_2304_08705

/-! ### Parity drift-sum bounds for $-1 < d < 0$ (Remark 9) -/

/-- Joint inductive parity bounds on `affFiberSum a d g x u k` for $-1 < d < 0$:
- for even $k = 2r$: $(d M(x) + m(x)) \frac{1 - d^k}{1 - d^2} \le S_k^u(x, 0) \le
  (M(x) + d m(x)) \frac{1 - d^k}{1 - d^2}$,
- for odd $k = 2r + 1$: $d M(x) \frac{1 - d^{k-1}}{1 - d^2} + m(x) \frac{1 - d^{k+1}}{1 - d^2}
  \le S_k^u(x, 0) \le M(x) \frac{1 - d^{k+1}}{1 - d^2} + d m(x) \frac{1 - d^{k-1}}{1 - d^2}$. -/
private lemma affFiberSum_neg_parity_bounds {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) (x : ℝ) (u : ℤ → U) (r : ℕ) :
    (((d * maxDrift a g x + minDrift a g x) * (1 - d ^ (2 * r))) / (1 - d ^ 2) ≤
        affFiberSum a d g x u (2 * r) ∧
      affFiberSum a d g x u (2 * r) ≤
        ((maxDrift a g x + d * minDrift a g x) * (1 - d ^ (2 * r))) / (1 - d ^ 2)) ∧
    (d * maxDrift a g x * ((1 - d ^ (2 * r)) / (1 - d ^ 2)) +
        minDrift a g x * ((1 - d ^ (2 * r + 2)) / (1 - d ^ 2)) ≤
        affFiberSum a d g x u (2 * r + 1) ∧
      affFiberSum a d g x u (2 * r + 1) ≤
        maxDrift a g x * ((1 - d ^ (2 * r + 2)) / (1 - d ^ 2)) +
          d * minDrift a g x * ((1 - d ^ (2 * r)) / (1 - d ^ 2))) := by
  have hd2_pos : 0 < 1 - d ^ 2 := by nlinarith
  have hd2_ne : 1 - d ^ 2 ≠ 0 := ne_of_gt hd2_pos
  set m : ℝ := minDrift a g x
  set M : ℝ := maxDrift a g x
  induction r with
  | zero =>
    refine ⟨⟨by simp, by simp⟩, ?_⟩
    have h1 : affFiberSum a d g x u 1 = drift a g (u (0 : ℕ)) x := by
      rw [affFiberSum_succ, affFiberSum_zero, mul_zero, zero_add]
    have hlo : d * M * ((1 - d ^ 0) / (1 - d ^ 2)) + m * ((1 - d ^ 2) / (1 - d ^ 2)) = m := by
      simp [div_self hd2_ne]
    have hhi : M * ((1 - d ^ 2) / (1 - d ^ 2)) + d * m * ((1 - d ^ 0) / (1 - d ^ 2)) = M := by
      simp [div_self hd2_ne]
    rw [Nat.mul_zero, zero_add, h1, hlo, hhi]
    exact ⟨minDrift_le_drift hUcomp a hg x _, drift_le_maxDrift hUcomp a hg x _⟩
  | succ r ih =>
    obtain ⟨_, hodd_lo, hodd_hi⟩ := ih
    have heven_step : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    have hodd_step : 2 * (r + 1) + 1 = (2 * (r + 1)) + 1 := by omega
    have hdrift_lo1 : m ≤ drift a g (u ((2 * r + 1 : ℕ) : ℤ)) x :=
      minDrift_le_drift hUcomp a hg x _
    have hdrift_hi1 : drift a g (u ((2 * r + 1 : ℕ) : ℤ)) x ≤ M :=
      drift_le_maxDrift hUcomp a hg x _
    have heven_lo :
        ((d * M + m) * (1 - d ^ (2 * (r + 1)))) / (1 - d ^ 2) ≤
          affFiberSum a d g x u (2 * (r + 1)) := by
      rw [heven_step, affFiberSum_succ]
      have hmul :
          d * (M * ((1 - d ^ (2 * r + 2)) / (1 - d ^ 2)) +
              d * m * ((1 - d ^ (2 * r)) / (1 - d ^ 2))) ≤
            d * affFiberSum a d g x u (2 * r + 1) :=
        mul_le_mul_of_nonpos_left hodd_hi hd0.le
      have hid :
          ((d * M + m) * (1 - d ^ (2 * r + 1 + 1))) / (1 - d ^ 2) =
            d * (M * ((1 - d ^ (2 * r + 2)) / (1 - d ^ 2)) +
              d * m * ((1 - d ^ (2 * r)) / (1 - d ^ 2))) + m := by
        have hexp : 2 * r + 1 + 1 = 2 * r + 2 := by omega
        rw [hexp]
        field_simp
        ring
      linarith
    have heven_hi :
        affFiberSum a d g x u (2 * (r + 1)) ≤
          ((M + d * m) * (1 - d ^ (2 * (r + 1)))) / (1 - d ^ 2) := by
      rw [heven_step, affFiberSum_succ]
      have hmul :
          d * affFiberSum a d g x u (2 * r + 1) ≤
            d * (d * M * ((1 - d ^ (2 * r)) / (1 - d ^ 2)) +
              m * ((1 - d ^ (2 * r + 2)) / (1 - d ^ 2))) :=
        mul_le_mul_of_nonpos_left hodd_lo hd0.le
      have hid :
          ((M + d * m) * (1 - d ^ (2 * r + 1 + 1))) / (1 - d ^ 2) =
            d * (d * M * ((1 - d ^ (2 * r)) / (1 - d ^ 2)) +
              m * ((1 - d ^ (2 * r + 2)) / (1 - d ^ 2))) + M := by
        have hexp : 2 * r + 1 + 1 = 2 * r + 2 := by omega
        rw [hexp]
        field_simp
        ring
      linarith
    have hdrift_lo2 : m ≤ drift a g (u ((2 * (r + 1) : ℕ) : ℤ)) x :=
      minDrift_le_drift hUcomp a hg x _
    have hdrift_hi2 : drift a g (u ((2 * (r + 1) : ℕ) : ℤ)) x ≤ M :=
      drift_le_maxDrift hUcomp a hg x _
    have hodd_lo' :
        d * M * ((1 - d ^ (2 * (r + 1))) / (1 - d ^ 2)) +
            m * ((1 - d ^ (2 * (r + 1) + 2)) / (1 - d ^ 2)) ≤
          affFiberSum a d g x u (2 * (r + 1) + 1) := by
      rw [hodd_step, affFiberSum_succ]
      have hmul :
          d * (((M + d * m) * (1 - d ^ (2 * (r + 1)))) / (1 - d ^ 2)) ≤
            d * affFiberSum a d g x u (2 * (r + 1)) :=
        mul_le_mul_of_nonpos_left heven_hi hd0.le
      have hid :
          d * M * ((1 - d ^ (2 * (r + 1))) / (1 - d ^ 2)) +
              m * ((1 - d ^ (2 * (r + 1) + 2)) / (1 - d ^ 2)) =
            d * (((M + d * m) * (1 - d ^ (2 * (r + 1)))) / (1 - d ^ 2)) + m := by
        have hexp : 2 * (r + 1) + 2 = 2 * (r + 1) + 1 + 1 := by omega
        rw [hexp, pow_succ']
        field_simp
        ring
      linarith
    have hodd_hi' :
        affFiberSum a d g x u (2 * (r + 1) + 1) ≤
          M * ((1 - d ^ (2 * (r + 1) + 2)) / (1 - d ^ 2)) +
            d * m * ((1 - d ^ (2 * (r + 1))) / (1 - d ^ 2)) := by
      rw [hodd_step, affFiberSum_succ]
      have hmul :
          d * affFiberSum a d g x u (2 * (r + 1)) ≤
            d * (((d * M + m) * (1 - d ^ (2 * (r + 1)))) / (1 - d ^ 2)) :=
        mul_le_mul_of_nonpos_left heven_lo hd0.le
      have hid :
          M * ((1 - d ^ (2 * (r + 1) + 2)) / (1 - d ^ 2)) +
              d * m * ((1 - d ^ (2 * (r + 1))) / (1 - d ^ 2)) =
            d * (((d * M + m) * (1 - d ^ (2 * (r + 1)))) / (1 - d ^ 2)) + M := by
        have hexp : 2 * (r + 1) + 2 = 2 * (r + 1) + 1 + 1 := by omega
        rw [hexp, pow_succ']
        field_simp
        ring
      linarith
    exact ⟨⟨heven_lo, heven_hi⟩, ⟨hodd_lo', hodd_hi'⟩⟩

/-- Even-time bounds on `affFiberSum` in the oscillating contractive regime $-1 < d < 0$
(Remark 9). -/
theorem affFiberSum_neg_even_bounds {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) (x : ℝ) (u : ℤ → U) {k : ℕ} (hk : Even k) :
    ((d * maxDrift a g x + minDrift a g x) * (1 - d ^ k) / (1 - d ^ 2)) ≤
        affFiberSum a d g x u k ∧
      affFiberSum a d g x u k ≤
        ((maxDrift a g x + d * minDrift a g x) * (1 - d ^ k) / (1 - d ^ 2)) := by
  obtain ⟨r, rfl⟩ := hk
  have hk2 : r + r = 2 * r := by omega
  rw [hk2]
  exact (affFiberSum_neg_parity_bounds hUcomp a d hdm1 hd0 hg x u r).1

/-- Odd-time bounds on `affFiberSum` in the oscillating contractive regime $-1 < d < 0$
(Remark 9). -/
theorem affFiberSum_neg_odd_bounds {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) (x : ℝ) (u : ℤ → U) {k : ℕ} (hk : Odd k) :
    d * maxDrift a g x * ((1 - d ^ (k - 1)) / (1 - d ^ 2)) +
        minDrift a g x * ((1 - d ^ (k + 1)) / (1 - d ^ 2)) ≤
        affFiberSum a d g x u k ∧
      affFiberSum a d g x u k ≤
        maxDrift a g x * ((1 - d ^ (k + 1)) / (1 - d ^ 2)) +
          d * minDrift a g x * ((1 - d ^ (k - 1)) / (1 - d ^ 2)) := by
  obtain ⟨r, rfl⟩ := hk
  have hsub : 2 * r + 1 - 1 = 2 * r := by omega
  have hadd : 2 * r + 1 + 1 = 2 * r + 2 := by omega
  rw [hsub, hadd]
  exact (affFiberSum_neg_parity_bounds hUcomp a d hdm1 hd0 hg x u r).2

/-! ### Control sets for $-1 < d < 0$ (Proposition 10) -/

/-- Vertical interval control set
$D_x = \{x\} \times \left[\frac{d M(x) + m(x)}{1 - d^2}, \frac{M(x) + d m(x)}{1 - d^2}\right]$
for the fiber-preserving affine system in the oscillating contractive regime $-1 < d < 0$. -/
def contractiveNegControlSet {U : Type*} (a d : ℝ) (g : U → ℝ) (x : PosReal) : Set AffTwoPos :=
  {p | p.1 = x ∧ p.2 ∈ Set.Icc
    ((d * maxDrift a g x.1 + minDrift a g x.1) / (1 - d ^ 2))
    ((maxDrift a g x.1 + d * minDrift a g x.1) / (1 - d ^ 2))}

/-- Definitional unfolding of `contractiveNegControlSet`. -/
theorem contractiveNegControlSet_def {U : Type*} (a d : ℝ) (g : U → ℝ) (x : PosReal) :
    contractiveNegControlSet a d g x =
      {p | p.1 = x ∧ p.2 ∈ Set.Icc
        ((d * maxDrift a g x.1 + minDrift a g x.1) / (1 - d ^ 2))
        ((maxDrift a g x.1 + d * minDrift a g x.1) / (1 - d ^ 2))} := by
  rfl

/-- Membership characterization for `contractiveNegControlSet`. -/
@[simp, grind =]
lemma mem_contractiveNegControlSet_iff {U : Type*} (a d : ℝ) (g : U → ℝ) (x : PosReal)
    (p : AffTwoPos) :
    p ∈ contractiveNegControlSet a d g x ↔
      p.1 = x ∧
      (d * maxDrift a g x.1 + minDrift a g x.1) / (1 - d ^ 2) ≤ p.2 ∧
      p.2 ≤ (maxDrift a g x.1 + d * minDrift a g x.1) / (1 - d ^ 2) :=
  Iff.rfl

private theorem dynamics_biTrajectory_affFiberStep_natCast {U : Type*} (a d : ℝ) (hd : d ≠ 0)
    (g : U → ℝ) (x : PosReal) (y : ℝ) (u : ℤ → U) (k : ℕ) :
    Dynamics.biTrajectory (affFiberStep a d hd g) ⟨x, y⟩ u k =
      ⟨x, affFiberSum a d g x.1 u k + d ^ k * y⟩ :=
  biTrajectory_affFiberStep_natCast a d hd g x y u k

/-- Nonemptiness of `contractiveNegControlSet a d g x` for $-1 < d < 0$. -/
theorem contractiveNegControlSet_nonempty {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) (x : PosReal) :
    (contractiveNegControlSet a d g x).Nonempty := by
  have hd2_pos : 0 < 1 - d ^ 2 := by nlinarith
  refine ⟨⟨x, (d * maxDrift a g x.1 + minDrift a g x.1) / (1 - d ^ 2)⟩, rfl, le_rfl, ?_⟩
  refine div_le_div_of_nonneg_right ?_ hd2_pos.le
  have hle := minDrift_le_maxDrift hUcomp a hg x.1
  nlinarith

/-- Forward invariance of `contractiveNegControlSet a d g x` under all controls for $-1 < d < 0$.
-/
theorem contractiveNegControlSet_invariant {U : Type*} [TopologicalSpace U]
    (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) (x : PosReal) {p : AffTwoPos}
    (hp : p ∈ contractiveNegControlSet a d g x) (u : ℤ → U) (k : ℕ) :
    Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) p u k ∈
      contractiveNegControlSet a d g x := by
  rcases p with ⟨x', y⟩
  rw [mem_contractiveNegControlSet_iff] at hp
  obtain ⟨hx', hy_lo, hy_hi⟩ := hp
  subst hx'
  rw [dynamics_biTrajectory_affFiberStep_natCast, mem_contractiveNegControlSet_iff]
  have hd2_pos : 0 < 1 - d ^ 2 := by nlinarith
  have hd2_ne : 1 - d ^ 2 ≠ 0 := ne_of_gt hd2_pos
  set m : ℝ := minDrift a g x'.1
  set M : ℝ := maxDrift a g x'.1
  rcases Nat.even_or_odd k with hk | hk
  · obtain ⟨hsum_lo, hsum_hi⟩ := affFiberSum_neg_even_bounds hUcomp a d hdm1 hd0 hg x'.1 u hk
    have hdk_nonneg : 0 ≤ d ^ k := hk.pow_nonneg d
    refine ⟨rfl, ?_, ?_⟩
    · have hmul : d ^ k * ((d * M + m) / (1 - d ^ 2)) ≤ d ^ k * y :=
        mul_le_mul_of_nonneg_left hy_lo hdk_nonneg
      have hid : ((d * M + m) * (1 - d ^ k)) / (1 - d ^ 2) +
          d ^ k * ((d * M + m) / (1 - d ^ 2)) = (d * M + m) / (1 - d ^ 2) := by
        field_simp
        ring
      linarith
    · have hmul : d ^ k * y ≤ d ^ k * ((M + d * m) / (1 - d ^ 2)) :=
        mul_le_mul_of_nonneg_left hy_hi hdk_nonneg
      have hid : ((M + d * m) * (1 - d ^ k)) / (1 - d ^ 2) +
          d ^ k * ((M + d * m) / (1 - d ^ 2)) = (M + d * m) / (1 - d ^ 2) := by
        field_simp
        ring
      linarith
  · obtain ⟨hsum_lo, hsum_hi⟩ := affFiberSum_neg_odd_bounds hUcomp a d hdm1 hd0 hg x'.1 u hk
    have hdk_nonpos : d ^ k ≤ 0 := hk.pow_nonpos hd0.le
    have hk_ge1 : 1 ≤ k := hk.pos
    have hpow_succ : d ^ (k + 1) = d ^ k * d := pow_succ d k
    have hpow_pred : d * d ^ (k - 1) = d ^ k := by
      conv_rhs => rw [← Nat.sub_add_cancel hk_ge1, pow_succ']
    refine ⟨rfl, ?_, ?_⟩
    · have hmul : d ^ k * ((M + d * m) / (1 - d ^ 2)) ≤ d ^ k * y :=
        mul_le_mul_of_nonpos_left hy_hi hdk_nonpos
      have hid : d * M * ((1 - d ^ (k - 1)) / (1 - d ^ 2)) +
          m * ((1 - d ^ (k + 1)) / (1 - d ^ 2)) +
          d ^ k * ((M + d * m) / (1 - d ^ 2)) = (d * M + m) / (1 - d ^ 2) := by
        rw [hpow_succ, ← hpow_pred]
        field_simp
        ring
      linarith
    · have hmul : d ^ k * y ≤ d ^ k * ((d * M + m) / (1 - d ^ 2)) :=
        mul_le_mul_of_nonpos_left hy_lo hdk_nonpos
      have hid : M * ((1 - d ^ (k + 1)) / (1 - d ^ 2)) +
          d * m * ((1 - d ^ (k - 1)) / (1 - d ^ 2)) +
          d ^ k * ((d * M + m) / (1 - d ^ 2)) = (M + d * m) / (1 - d ^ 2) := by
        rw [hpow_succ, ← hpow_pred]
        field_simp
        ring
      linarith

/-- Closed-form evaluation of `affFiberSum` at even time $2r$ along an alternating control
$w_{2j} = u$, $w_{2j+1} = v$. -/
private lemma affFiberSum_alt_even {U : Type*} (a d : ℝ) (hd2_ne : 1 - d ^ 2 ≠ 0)
    (g : U → ℝ) (x : ℝ) (u v : U) (r : ℕ) :
    affFiberSum a d g x (fun j : ℤ ↦ if Even j then u else v) (2 * r) =
      ((1 - d ^ (2 * r)) / (1 - d ^ 2)) * (d * drift a g u x + drift a g v x) := by
  induction r with
  | zero => simp
  | succ r ih =>
    have hstep : 2 * (r + 1) = (2 * r + 1) + 1 := by omega
    have hev : Even ((2 * r : ℕ) : ℤ) := ⟨(r : ℤ), by push_cast; ring⟩
    have hodd : ¬ Even ((2 * r + 1 : ℕ) : ℤ) := by
      rintro ⟨s, hs⟩
      omega
    rw [hstep, affFiberSum_succ, affFiberSum_succ, ite_eq_left_iff.mpr fun h ↦ (h hev).elim,
      ite_eq_right_iff.mpr fun h ↦ (hodd h).elim, ih]
    have hexp : 2 * r + 1 + 1 = 2 * r + 2 := by omega
    rw [hexp]
    field_simp
    ring

/-- Approximate controllability within `contractiveNegControlSet a d g x` for $-1 < d < 0$ via
2-periodic alternating controls. -/
theorem contractiveNegControlSet_approxCtrl {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0) {g : U → ℝ} (hg : Continuous g) (x : PosReal)
    {p q : AffTwoPos} (hp : p ∈ contractiveNegControlSet a d g x)
    (hq : q ∈ contractiveNegControlSet a d g x) :
    q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_lt hd0) g) p) := by
  rcases p with ⟨x₁, y⟩
  rcases q with ⟨x₂, z⟩
  rw [mem_contractiveNegControlSet_iff] at hp hq
  dsimp only at hp hq
  obtain ⟨hx₁, _⟩ := hp
  obtain ⟨hx₂, hz_lo, hz_hi⟩ := hq
  subst hx₂ hx₁
  have hd2_pos : 0 < 1 - d ^ 2 := by nlinarith
  have hd2_ne : 1 - d ^ 2 ≠ 0 := ne_of_gt hd2_pos
  set m : ℝ := minDrift a g x₁.1
  set M : ℝ := maxDrift a g x₁.1
  let φ : U × U → ℝ := fun uv ↦ d * drift a g uv.1 x₁.1 + drift a g uv.2 x₁.1
  have hφ_cont : Continuous φ :=
    (continuous_const.mul ((continuous_drift a hg x₁.1).comp continuous_fst)).add
      ((continuous_drift a hg x₁.1).comp continuous_snd)
  have hconn_prod : IsConnected (Set.range φ) := by
    rw [← Set.image_univ, ← Set.univ_prod_univ]
    exact (hUconn.prod hUconn).image φ hφ_cont.continuousOn
  obtain ⟨u_m, hum⟩ := exists_minDrift hUcomp a hg x₁.1
  obtain ⟨u_M, huM⟩ := exists_maxDrift hUcomp a hg x₁.1
  have hmem_lo : d * M + m ∈ Set.range φ := ⟨(u_M, u_m), by simp [φ, huM, hum, M, m]⟩
  have hmem_hi : d * m + M ∈ Set.range φ := ⟨(u_m, u_M), by simp [φ, huM, hum, M, m]⟩
  have hz_mem : (1 - d ^ 2) * z ∈ Set.range φ := by
    refine hconn_prod.isPreconnected.ordConnected.out hmem_lo hmem_hi ⟨?_, ?_⟩
    · calc
        d * M + m = (1 - d ^ 2) * ((d * M + m) / (1 - d ^ 2)) := by field_simp
        _ ≤ (1 - d ^ 2) * z := mul_le_mul_of_nonneg_left hz_lo hd2_pos.le
    · calc
        (1 - d ^ 2) * z ≤ (1 - d ^ 2) * ((M + d * m) / (1 - d ^ 2)) :=
          mul_le_mul_of_nonneg_left hz_hi hd2_pos.le
        _ = d * m + M := by field_simp; ring
  obtain ⟨⟨u, v⟩, huv⟩ := hz_mem
  dsimp [φ] at huv
  let w : ℤ → U := fun j ↦ if Even j then u else v
  rw [Metric.mem_closure_iff]
  intro ε hε
  have habs_lt : |d| < 1 := abs_lt.mpr ⟨hdm1, by linarith⟩
  have htend : Filter.Tendsto (fun k : ℕ ↦ |d| ^ k * |y - z|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (abs_nonneg d) habs_lt).mul_const |y - z|
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (htend.eventually (gt_mem_nhds hε))
  let r : ℕ := N + 1
  let k : ℕ := 2 * r
  refine ⟨Dynamics.biTrajectory (affFiberStep a d (ne_of_lt hd0) g) ⟨x₁, y⟩ w k, ?_, ?_⟩
  · rw [Dynamics.mem_reachableSet_iff]
    exact ⟨k, by omega, w, rfl⟩
  · rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber]
    dsimp only [k]
    rw [affFiberSum_alt_even a d hd2_ne g x₁.1 u v r, huv]
    have hcalc : z - (((1 - d ^ (2 * r)) / (1 - d ^ 2)) * ((1 - d ^ 2) * z) + d ^ (2 * r) * y) =
        -(d ^ (2 * r) * (y - z)) := by
      field_simp
      ring
    rw [hcalc, abs_neg, abs_mul, abs_pow]
    exact hN (2 * r) (by omega)

/-- Any state `(x, z)` lying in the closure of its own positive-time reachable set under
`affFiberStep` with $-1 < d < 0$ must belong to `contractiveNegControlSet a d g x`. -/
private lemma mem_contractiveNegControlSet_of_mem_closure_self {U : Type*} [TopologicalSpace U]
    [Nonempty U] (hUcomp : IsCompact (Set.univ : Set U)) (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0)
    {g : U → ℝ} (hg : Continuous g) {q : AffTwoPos}
    (hq : q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_lt hd0) g) q)) :
    q ∈ contractiveNegControlSet a d g q.1 := by
  rcases q with ⟨x, z⟩
  rw [mem_contractiveNegControlSet_iff]
  have hd2_pos : 0 < 1 - d ^ 2 := by nlinarith
  have hd2_ne : 1 - d ^ 2 ≠ 0 := ne_of_gt hd2_pos
  have hd2_lt1 : 1 - d ^ 2 < 1 := by nlinarith [sq_pos_of_neg hd0]
  set m : ℝ := minDrift a g x.1
  set M : ℝ := maxDrift a g x.1
  set L : ℝ := (d * M + m) / (1 - d ^ 2)
  set R : ℝ := (M + d * m) / (1 - d ^ 2)
  have hLR : L ≤ R := by
    refine div_le_div_of_nonneg_right ?_ hd2_pos.le
    have hle : m ≤ M := minDrift_le_maxDrift hUcomp a hg x.1
    nlinarith
  refine ⟨rfl, ?_, ?_⟩
  · by_contra hlt
    push Not at hlt
    have hε : 0 < (1 - d ^ 2) * (L - z) := mul_pos hd2_pos (sub_pos.mpr hlt)
    rw [Metric.mem_closure_iff] at hq
    obtain ⟨w, hw_reach, hw_dist⟩ := hq ((1 - d ^ 2) * (L - z)) hε
    rw [Dynamics.mem_reachableSet_iff] at hw_reach
    obtain ⟨k, hk1, u, rfl⟩ := hw_reach
    rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber] at hw_dist
    have hlow : z + (1 - d ^ 2) * (L - z) ≤ affFiberSum a d g x.1 u k + d ^ k * z := by
      rcases Nat.even_or_odd k with hk | hk
      · obtain ⟨hsum_lo, _⟩ := affFiberSum_neg_even_bounds hUcomp a d hdm1 hd0 hg x.1 u hk
        obtain ⟨r, rfl⟩ := hk
        have hr1 : 1 ≤ r := by omega
        have hd2_nonneg : 0 ≤ d ^ 2 := sq_nonneg d
        have hd2_le1 : d ^ 2 ≤ 1 := by nlinarith
        have hpow_le : d ^ (r + r) ≤ d ^ 2 := by
          have hrr : r + r = 2 * r := by omega
          rw [hrr, pow_mul]
          simpa using pow_le_pow_of_le_one hd2_nonneg hd2_le1 hr1
        have hmul : d ^ 2 * (z - L) ≤ d ^ (r + r) * (z - L) :=
          mul_le_mul_of_nonpos_right hpow_le (by linarith)
        have hid : ((d * M + m) * (1 - d ^ (r + r))) / (1 - d ^ 2) + d ^ (r + r) * z =
            L + d ^ (r + r) * (z - L) := by
          dsimp [L]
          field_simp
          ring
        linarith
      · obtain ⟨hsum_lo, _⟩ := affFiberSum_neg_odd_bounds hUcomp a d hdm1 hd0 hg x.1 u hk
        have hdk_neg : d ^ k < 0 := hk.pow_neg hd0
        have hpow_succ : d ^ (k + 1) = d ^ k * d := pow_succ d k
        have hpow_pred : d * d ^ (k - 1) = d ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
        have hid : d * M * ((1 - d ^ (k - 1)) / (1 - d ^ 2)) +
            m * ((1 - d ^ (k + 1)) / (1 - d ^ 2)) + d ^ k * z =
            L + d ^ k * (z - R) := by
          dsimp [L, R]
          rw [hpow_succ, ← hpow_pred]
          field_simp
          ring
        have hdk_pos : 0 ≤ d ^ k * (z - R) :=
          mul_nonneg_of_nonpos_of_nonpos hdk_neg.le (by linarith)
        nlinarith
    have habs : (1 - d ^ 2) * (L - z) ≤ |z - (affFiberSum a d g x.1 u k + d ^ k * z)| := by
      have hneg : (1 - d ^ 2) * (L - z) ≤ -(z - (affFiberSum a d g x.1 u k + d ^ k * z)) := by
        linarith
      exact hneg.trans (neg_le_abs _)
    linarith
  · by_contra hgt
    push Not at hgt
    have hε : 0 < (1 - d ^ 2) * (z - R) := mul_pos hd2_pos (sub_pos.mpr hgt)
    rw [Metric.mem_closure_iff] at hq
    obtain ⟨w, hw_reach, hw_dist⟩ := hq ((1 - d ^ 2) * (z - R)) hε
    rw [Dynamics.mem_reachableSet_iff] at hw_reach
    obtain ⟨k, hk1, u, rfl⟩ := hw_reach
    rw [dynamics_biTrajectory_affFiberStep_natCast, dist_fiber] at hw_dist
    have hhigh : affFiberSum a d g x.1 u k + d ^ k * z ≤ z - (1 - d ^ 2) * (z - R) := by
      rcases Nat.even_or_odd k with hk | hk
      · obtain ⟨_, hsum_hi⟩ := affFiberSum_neg_even_bounds hUcomp a d hdm1 hd0 hg x.1 u hk
        obtain ⟨r, rfl⟩ := hk
        have hr1 : 1 ≤ r := by omega
        have hd2_nonneg : 0 ≤ d ^ 2 := sq_nonneg d
        have hd2_le1 : d ^ 2 ≤ 1 := by nlinarith
        have hpow_le : d ^ (r + r) ≤ d ^ 2 := by
          have hrr : r + r = 2 * r := by omega
          rw [hrr, pow_mul]
          simpa using pow_le_pow_of_le_one hd2_nonneg hd2_le1 hr1
        have hmul : d ^ (r + r) * (z - R) ≤ d ^ 2 * (z - R) :=
          mul_le_mul_of_nonneg_right hpow_le (by linarith)
        have hid : ((M + d * m) * (1 - d ^ (r + r))) / (1 - d ^ 2) + d ^ (r + r) * z =
            R + d ^ (r + r) * (z - R) := by
          dsimp [R]
          field_simp
          ring
        linarith
      · obtain ⟨_, hsum_hi⟩ := affFiberSum_neg_odd_bounds hUcomp a d hdm1 hd0 hg x.1 u hk
        have hdk_neg : d ^ k < 0 := hk.pow_neg hd0
        have hpow_succ : d ^ (k + 1) = d ^ k * d := pow_succ d k
        have hpow_pred : d * d ^ (k - 1) = d ^ k := by
          conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
        have hid : M * ((1 - d ^ (k + 1)) / (1 - d ^ 2)) +
            d * m * ((1 - d ^ (k - 1)) / (1 - d ^ 2)) + d ^ k * z =
            R + d ^ k * (z - L) := by
          dsimp [L, R]
          rw [hpow_succ, ← hpow_pred]
          field_simp
          ring
        have hdk_nonpos : d ^ k * (z - L) ≤ 0 :=
          mul_nonpos_of_nonpos_of_nonneg hdk_neg.le (by linarith)
        nlinarith
    have habs : (1 - d ^ 2) * (z - R) ≤ |z - (affFiberSum a d g x.1 u k + d ^ k * z)| := by
      have hpos : (1 - d ^ 2) * (z - R) ≤ z - (affFiberSum a d g x.1 u k + d ^ k * z) := by
        linarith
      exact hpos.trans (le_abs_self _)
    linarith

/-- Every vertical interval
$D_x = \{x\} \times \left[\frac{d M(x) + m(x)}{1 - d^2}, \frac{M(x) + d m(x)}{1 - d^2}\right]$
is a control set for `affFiberStep a d (ne_of_lt hd0) g` when $-1 < d < 0$ (Proposition 10). -/
theorem isControlSet_contractiveNegControlSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0) {g : U → ℝ} (hg : Continuous g) (x : PosReal) :
    Dynamics.IsControlSet (affFiberStep a d (ne_of_lt hd0) g)
      (contractiveNegControlSet a d g x) := by
  refine ⟨contractiveNegControlSet_nonempty hUcomp a d hdm1 hd0 hg x,
    fun p hp ↦ ⟨fun _ ↦ Classical.arbitrary U,
      fun k _ ↦ contractiveNegControlSet_invariant hUcomp a d hdm1 hd0 hg x hp _ k⟩,
    fun p hp q hq ↦ contractiveNegControlSet_approxCtrl hUcomp hUconn a d hdm1 hd0 hg x hp hq,
    fun D' hsub _ hctrl ↦ ?_⟩
  apply Set.Subset.antisymm _ hsub
  intro q hq
  obtain ⟨p₀, hp₀⟩ := contractiveNegControlSet_nonempty hUcomp a d hdm1 hd0 hg x
  have hq_cl0 : q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_lt hd0) g) p₀) :=
    hctrl p₀ (hsub hp₀) hq
  have hfiber_closed : IsClosed {r : AffTwoPos | r.1 = x} :=
    isClosed_singleton.preimage continuous_affTwoPos_fst
  have hreach_sub : Dynamics.reachableSet (affFiberStep a d (ne_of_lt hd0) g) p₀ ⊆
      {r : AffTwoPos | r.1 = x} := by
    rcases p₀ with ⟨x₀, y₀⟩
    rw [mem_contractiveNegControlSet_iff] at hp₀
    obtain ⟨hx₀, _⟩ := hp₀
    subst hx₀
    exact reachableSet_affFiberStep_subset_fiber a d (ne_of_lt hd0) g x₀ y₀
  have hqx : q.1 = x := hfiber_closed.closure_subset_iff.mpr hreach_sub hq_cl0
  have hq_self : q ∈ contractiveNegControlSet a d g q.1 :=
    mem_contractiveNegControlSet_of_mem_closure_self hUcomp a d hdm1 hd0 hg (hctrl q hq hq)
  rwa [hqx] at hq_self

/-- Complete classification of control sets for $-1 < d < 0$: every control set $D$ of
`affFiberStep a d (ne_of_lt hd0) g` equals `contractiveNegControlSet a d g x` for a unique
$x \in \mathbb{R}_+$. -/
theorem eq_contractiveNegControlSet_of_isControlSet {U : Type*} [TopologicalSpace U] [Nonempty U]
    (hUcomp : IsCompact (Set.univ : Set U)) (hUconn : IsConnected (Set.univ : Set U))
    (a d : ℝ) (hdm1 : -1 < d) (hd0 : d < 0) {g : U → ℝ} (hg : Continuous g)
    {D : Set AffTwoPos} (hD : Dynamics.IsControlSet (affFiberStep a d (ne_of_lt hd0) g) D) :
    ∃! x : PosReal, D = contractiveNegControlSet a d g x := by
  obtain ⟨p₀, hp₀⟩ := hD.1
  let x : PosReal := p₀.1
  have hsub : D ⊆ contractiveNegControlSet a d g x := by
    intro q hq
    have hq_cl0 : q ∈ closure (Dynamics.reachableSet (affFiberStep a d (ne_of_lt hd0) g) p₀) :=
      hD.2.2.1 p₀ hp₀ hq
    have hfiber_closed : IsClosed {r : AffTwoPos | r.1 = x} :=
      isClosed_singleton.preimage continuous_affTwoPos_fst
    have hreach_sub : Dynamics.reachableSet (affFiberStep a d (ne_of_lt hd0) g) p₀ ⊆
        {r : AffTwoPos | r.1 = x} := by
      rcases p₀ with ⟨x₀, y₀⟩
      exact reachableSet_affFiberStep_subset_fiber a d (ne_of_lt hd0) g x₀ y₀
    have hqx : q.1 = x := hfiber_closed.closure_subset_iff.mpr hreach_sub hq_cl0
    have hq_self : q ∈ contractiveNegControlSet a d g q.1 :=
      mem_contractiveNegControlSet_of_mem_closure_self hUcomp a d hdm1 hd0 hg (hD.2.2.1 q hq hq)
    rwa [hqx] at hq_self
  have hDx := isControlSet_contractiveNegControlSet hUcomp hUconn a d hdm1 hd0 hg x
  have heq : D = contractiveNegControlSet a d g x := hD.eq_of_subset hDx hsub
  refine ⟨x, heq, ?_⟩
  intro x' hx'
  obtain ⟨q, hq⟩ := contractiveNegControlSet_nonempty hUcomp a d hdm1 hd0 hg x'
  have hqx' : q.1 = x' := ((mem_contractiveNegControlSet_iff a d g x' q).mp hq).1
  rw [← hx', heq, mem_contractiveNegControlSet_iff] at hq
  exact hqx'.symm.trans hq.1

/-! ### Non-vacuity witness for $-1 < d < 0$ -/

/-- Non-vacuity witness for $-1 < d < 0$: taking $U = [-1, 1]$, $g(u) = u$ (with $g(0) = 0$),
$a = 0$, and $d = -1/2$, for every $x \in \mathbb{R}_+$ the control set
`contractiveNegControlSet 0 (-1/2) (fun u ↦ (u : ℝ)) x` equals $\{x\} \times [-2x, 2x]$ and is
a control set. -/
theorem contractiveNegControlSet_example (x : PosReal) :
    contractiveNegControlSet (0 : ℝ) (-1 / 2) (fun u : Set.Icc (-1 : ℝ) 1 ↦ (u : ℝ)) x =
      {p : AffTwoPos | p.1 = x ∧ p.2 ∈ Set.Icc (-2 * x.1) (2 * x.1)} ∧
    Dynamics.IsControlSet
      (affFiberStep (0 : ℝ) (-1 / 2) (by norm_num) (fun u : Set.Icc (-1 : ℝ) 1 ↦ (u : ℝ)))
      {p : AffTwoPos | p.1 = x ∧ p.2 ∈ Set.Icc (-2 * x.1) (2 * x.1)} := by
  let U := Set.Icc (-1 : ℝ) 1
  let g : U → ℝ := fun u ↦ (u : ℝ)
  have : Nonempty U := ⟨⟨0, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩⟩
  have hUcomp : IsCompact (Set.univ : Set U) := isCompact_iff_isCompact_univ.mp isCompact_Icc
  have hUconn : IsConnected (Set.univ : Set U) :=
    @isConnected_univ U _
      (isConnected_iff_connectedSpace.mp (isConnected_Icc (by norm_num : (-1 : ℝ) ≤ 1)))
  have hg : Continuous g := continuous_subtype_val
  have hcomp_g : IsCompact (Set.range g) := by
    rw [← Set.image_univ]
    exact hUcomp.image hg
  let u_m : U := ⟨-1, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  let u_M : U := ⟨1, Set.mem_Icc.mpr ⟨by norm_num, by norm_num⟩⟩
  have hum : g u_m = sInf (Set.range g) := by
    apply le_antisymm
    · refine le_csInf (Set.range_nonempty g) ?_
      rintro _ ⟨u, rfl⟩
      exact u.2.1
    · exact csInf_le hcomp_g.bddBelow (Set.mem_range_self u_m)
  have huM : g u_M = sSup (Set.range g) := by
    apply le_antisymm
    · exact le_csSup hcomp_g.bddAbove (Set.mem_range_self u_M)
    · refine csSup_le (Set.range_nonempty g) ?_
      rintro _ ⟨u, rfl⟩
      exact u.2.2
  have hmin : minDrift 0 g x.1 = -x.1 := by
    rw [minDrift_eq_of_pos hUcomp 0 hg x.2 hum]
    dsimp [g, u_m]
    ring
  have hmax : maxDrift 0 g x.1 = x.1 := by
    rw [maxDrift_eq_of_pos hUcomp 0 hg x.2 huM]
    dsimp [g, u_M]
    ring
  have hlo :
      ((-1 / 2 : ℝ) * maxDrift 0 g x.1 + minDrift 0 g x.1) / (1 - (-1 / 2 : ℝ) ^ 2) =
        -2 * x.1 := by
    rw [hmin, hmax]
    ring
  have hhi :
      (maxDrift 0 g x.1 + (-1 / 2 : ℝ) * minDrift 0 g x.1) / (1 - (-1 / 2 : ℝ) ^ 2) =
        2 * x.1 := by
    rw [hmin, hmax]
    ring
  have heq : contractiveNegControlSet (0 : ℝ) (-1 / 2) g x =
      {p : AffTwoPos | p.1 = x ∧ p.2 ∈ Set.Icc (-2 * x.1) (2 * x.1)} := by
    rw [contractiveNegControlSet_def, hlo, hhi]
  refine ⟨heq, ?_⟩
  rw [← heq]
  exact isControlSet_contractiveNegControlSet hUcomp hUconn 0 (-1 / 2)
    (by norm_num) (by norm_num) hg x

end Papers.arxiv_2304_08705
