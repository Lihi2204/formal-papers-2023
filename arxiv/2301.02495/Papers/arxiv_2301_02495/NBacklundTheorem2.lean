module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lihua Wu, Nianhua Li, "Backlund
   transformation of the Geng-Xue system", arXiv:2301.02495 (v1),
   https://arxiv.org/abs/2301.02495. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02495.NBacklundInduction

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Full Inductive Proof of Theorem 2 (`\eqref{expA}`–`\eqref{656}`)

This module completes Section 3 of Wu and Li (`arXiv:2301.02495v1`) under standard Lean axioms
(`propext`, `Classical.choice`, `Quot.sound`) by proving the full inductive `N`-fold Bäcklund
transformation (`\eqref{expA}`–`\eqref{656}`, Theorem 2) from Proposition 2 and Theorem 1:

1. **Iterated spatial Bäcklund transformation (`\eqref{expA}`, `\eqref{254}`)**:
   `gxIterBtX`, the telescoping Cayley-product identity `gx_nbacklund_product_cayley`, the
   logarithmic product formula `gxIterBtX_eq_log_prod`, and the determinant identity
   `gxIterBtX_eq_gxNBacklundX`.
2. **Closed determinant formula for `a_{\widehat{N}}` (`\eqref{an4}`)**:
   `gx_nbacklund_a_seq_base` (`N = 1`) and `gx_nbacklund_a_seq_formula` (all `N ≥ 2`).
3. **Analytic `HasDerivAt` chain-rule bridge & full Theorem 2 (`\eqref{656}`)**:
   `gxNBacklundX_hasDerivAt`, `gxIterBtX_hasDerivAt`, `gx_backlund_chain_rule`,
   `theorem2_gx_n_backlund_full` (connecting `N` steps of Proposition 2 to `gxNBacklundX`,
   `gxNBacklundU`, and `gxNBacklundV`), and the explicit `N = 3` non-vacuity witness
   `theorem2_gx_n_backlund_full_nonvacuity`.

## Main declarations

* `gxIterBtX`, `gx_nbacklund_product_cayley`, `gxIterBtX_eq_log_prod`,
  `gxIterBtX_eq_gxNBacklundX`: iterated `x_{[\widehat{N}]}` and closed determinant form.
* `gx_nbacklund_a_seq_base`, `gx_nbacklund_a_seq_formula`: closed determinant form for
  `a_{\widehat{N}}` (`\eqref{an4}`).
* `gxNBacklundX_hasDerivAt`, `gxIterBtX_hasDerivAt`, `gx_backlund_chain_rule`,
  `theorem2_gx_n_backlund_full`: full inductive Theorem 2 (`\eqref{656}`).
* `theorem2_gx_n_backlund_full_nonvacuity`: explicit `N = 3` non-vacuity witness.

## Source correspondence

* Section 3, Eqs. `\eqref{expA}`–`\eqref{254}`: `gxIterBtX`, `gx_nbacklund_product_cayley`,
  `gxIterBtX_eq_log_prod`, `gxIterBtX_eq_gxNBacklundX`.
* Section 3, Theorem 2, Eqs. `\eqref{an4}`, `\eqref{656}`: `gx_nbacklund_a_seq_formula`,
  `gx_backlund_chain_rule`, `theorem2_gx_n_backlund_full`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2301_02495

/-! ### 1. Iterated spatial Bäcklund transformation and Cayley product (`\eqref{expA}`) -/

noncomputable section IteratedSpatialBT

private theorem hasDerivAt_log_abs' {f : ℝ → ℝ} {x f' : ℝ}
    (hf : HasDerivAt f f' x) (hx : f x ≠ 0) :
    HasDerivAt (fun s ↦ Real.log |f s|) (f' / f x) x := by
  rcases lt_or_gt_of_ne hx with hneg | hpos
  · have hev : (fun s ↦ Real.log |f s|) =ᶠ[nhds x] (fun s ↦ Real.log (-f s)) := by
      filter_upwards [hf.continuousAt.eventually (Iio_mem_nhds hneg)] with s hs
      rw [abs_of_neg hs]
    convert (hf.neg.log (neg_ne_zero.mpr hx)).congr_of_eventuallyEq hev using 1
    simp only [Pi.neg_apply]
    field_simp
  · have hev : (fun s ↦ Real.log |f s|) =ᶠ[nhds x] (fun s ↦ Real.log (f s)) := by
      filter_upwards [hf.continuousAt.eventually (Ioi_mem_nhds hpos)] with s hs
      rw [abs_of_pos hs]
    exact (hf.log hx).congr_of_eventuallyEq hev

/-- Iterated spatial Bäcklund coordinate `x_{[\widehat{n}]}` obtained by applying `gxBtX` `n`
times along the Bianchi sequence `(a_1, a_{12}, ..., a_{\widehat{n}})`:
`x_{[\widehat{0}]} = x` and `x_{[\widehat{n+1}]} = gxBtX x_{[\widehat{n}]} a_{\widehat{n+1}}`. -/
noncomputable def gxIterBtX : ℕ → ℝ → (ℕ → ℝ) → (ℕ → ℝ) → (ℕ → ℝ) → ℝ
  | 0, x, _, _, _ => x
  | n + 1, x, lam, a, b =>
    gxBtX (gxIterBtX n x lam a b) (gxASeq n lam a b n)

theorem gxIterBtX_zero (x : ℝ) (lam a b : ℕ → ℝ) :
    gxIterBtX 0 x lam a b = x := by rfl

theorem gxIterBtX_succ (n : ℕ) (x : ℝ) (lam a b : ℕ → ℝ) :
    gxIterBtX (n + 1) x lam a b =
      gxBtX (gxIterBtX n x lam a b) (gxASeq n lam a b n) := by rfl

theorem gxIterBtX_def (n : ℕ) (x : ℝ) (lam a b : ℕ → ℝ) :
    gxIterBtX n x lam a b =
      match n with
      | 0 => x
      | k + 1 => gxBtX (gxIterBtX k x lam a b) (gxASeq k lam a b k) := by
  cases n <;> rfl

private lemma sq_sub_one_factors {u : ℝ} (hu : u ^ 2 - 1 ≠ 0) :
    u + 1 ≠ 0 ∧ u - 1 ≠ 0 := by
  refine ⟨fun h ↦ hu ?_, fun h ↦ hu ?_⟩
  · linear_combination (u - 1) * h
  · linear_combination (u + 1) * h

/-- **Equation `\eqref{254}` (Telescoping Cayley product)**:
for every `N = n + 1 ≥ 1` under `IsGXNBacklundNondeg n lam a b`,
`\prod_{k=0}^n (a_{\widehat{k+1}} + 1) / (a_{\widehat{k+1}} - 1) = (w_{\widehat{N}} + 1) /
(w_{\widehat{N}} - 1)`, and the product is nonzero. -/
theorem gx_nbacklund_product_cayley (n : ℕ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    (∏ k ∈ Finset.range (n + 1),
        (gxASeq k lam a b k + 1) / (gxASeq k lam a b k - 1)) =
      (gxWSeq n lam a b n + 1) / (gxWSeq n lam a b n - 1) ∧
      (∏ k ∈ Finset.range (n + 1),
        (gxASeq k lam a b k + 1) / (gxASeq k lam a b k - 1)) ≠ 0 := by
  induction n with
  | zero =>
    have ha0 := theorem1_gx_a_sq_sub_one_ne_zero 0 lam a b hnd
    rw [gxASeq_zero] at ha0
    obtain ⟨hp, hm⟩ := sq_sub_one_factors ha0
    rw [Nat.zero_add, Finset.prod_range_one, gxASeq_zero, gxWSeq_zero]
    exact ⟨rfl, div_ne_zero hp hm⟩
  | succ n ih =>
    have hnd_n := isGXNBacklundNondeg_mono (Nat.le_succ n) hnd
    obtain ⟨ih_eq, _⟩ := ih hnd_n
    have hw_n_sq := theorem1_gx_w_sq_sub_one_ne_zero n lam a b hnd_n
    have hw_n1_sq := theorem1_gx_w_sq_sub_one_ne_zero (n + 1) lam a b hnd
    have hadd := theorem1_gx_a_add_w_ne_zero (n + 1) (by omega) lam a b hnd
    have hw_diff := gxWSeq_succ_sub_ne_zero n lam a b (n + 1) hw_n_sq hadd
    have ha_eq := gxASeq_eq_wRatio n lam a b (n + 1) hw_n_sq hadd
    obtain ⟨hwn_p, hwn_m⟩ := sq_sub_one_factors hw_n_sq
    obtain ⟨hwn1_p, hwn1_m⟩ := sq_sub_one_factors hw_n1_sq
    have hw_ne_m1 : gxWSeq n lam a b n ≠ -1 := by
      intro h; apply hwn_p; linear_combination h
    have htel := gx_nbacklund_telescope_step (gxWSeq n lam a b n)
      (gxWSeq (n + 1) lam a b (n + 1)) (sub_ne_zero.mp hwn_m) hw_ne_m1
      (sub_ne_zero.mp hwn1_m) hw_diff
    have hprod_eq : (∏ k ∈ Finset.range (n + 2),
        (gxASeq k lam a b k + 1) / (gxASeq k lam a b k - 1)) =
        (gxWSeq (n + 1) lam a b (n + 1) + 1) / (gxWSeq (n + 1) lam a b (n + 1) - 1) := by
      rw [Finset.prod_range_succ, ih_eq, ha_eq]
      exact htel
    exact ⟨hprod_eq, hprod_eq ▸ div_ne_zero hwn1_p hwn1_m⟩

/-- **Equation `\eqref{expA}`**: iterating `gxBtX` `N = n + 1` times yields
`x_{[\widehat{N}]} = x - (1 / 2) \ln |\prod_{k=0}^n (a_{\widehat{k+1}} + 1) /
(a_{\widehat{k+1}} - 1)|`. -/
theorem gxIterBtX_eq_log_prod (n : ℕ) (x : ℝ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    gxIterBtX (n + 1) x lam a b =
      x - (1 / 2 : ℝ) * Real.log
        |∏ k ∈ Finset.range (n + 1),
          (gxASeq k lam a b k + 1) / (gxASeq k lam a b k - 1)| := by
  induction n with
  | zero =>
    rw [gxIterBtX_succ, gxIterBtX_zero, gxBtX_def, Finset.prod_range_one]
  | succ n ih =>
    have hnd_n := isGXNBacklundNondeg_mono (Nat.le_succ n) hnd
    have hprod_ne := (gx_nbacklund_product_cayley n lam a b hnd_n).2
    have ha_sq := theorem1_gx_a_sq_sub_one_ne_zero (n + 1) lam a b hnd
    obtain ⟨hap, ham⟩ := sq_sub_one_factors ha_sq
    have hstep_ne : (gxASeq (n + 1) lam a b (n + 1) + 1) /
        (gxASeq (n + 1) lam a b (n + 1) - 1) ≠ 0 := div_ne_zero hap ham
    rw [gxIterBtX_succ, ih hnd_n, gxBtX_def]
    conv_rhs =>
      rw [Finset.prod_range_succ, abs_mul,
        Real.log_mul (abs_ne_zero.mpr hprod_ne) (abs_ne_zero.mpr hstep_ne)]
    ring

/-- **Theorem 2 (`\eqref{656}`, spatial coordinate)**:
for every `N = n + 1 ≥ 1` under `IsGXNBacklundNondeg n lam a b`, the `N`-fold iterated Bäcklund
coordinate equals the closed determinant formula
`x - (1 / 2) \ln |(A_N + B_N) / (A_N - B_N)|`. -/
theorem gxIterBtX_eq_gxNBacklundX (n : ℕ) (x : ℝ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg n lam a b) :
    gxIterBtX (n + 1) x lam a b =
      gxNBacklundX x (gxMinorA (n + 1) lam a b) (gxMinorB (n + 1) (by omega) lam a b) := by
  have hnd' := (isGXNBacklundNondeg_def n lam a b).mp hnd
  obtain ⟨_, _, hB, hBsq, _, _, _⟩ := hnd' n id (le_refl n)
    (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
  simp only [Function.comp_id] at hB hBsq
  have hAB_diff : gxMinorA (n + 1) lam a b - gxMinorB (n + 1) (by omega) lam a b ≠ 0 := by
    intro h
    apply hBsq
    have hA_eq : gxMinorA (n + 1) lam a b = gxMinorB (n + 1) (by omega) lam a b :=
      sub_eq_zero.mp h
    rw [hA_eq, sub_self]
  have hratio : (gxMinorA (n + 1) lam a b / gxMinorB (n + 1) (by omega) lam a b + 1) /
      (gxMinorA (n + 1) lam a b / gxMinorB (n + 1) (by omega) lam a b - 1) =
      (gxMinorA (n + 1) lam a b + gxMinorB (n + 1) (by omega) lam a b) /
        (gxMinorA (n + 1) lam a b - gxMinorB (n + 1) (by omega) lam a b) := by
    rw [div_add_one hB, div_sub_one hB, div_div_div_cancel_right₀ hB]
  rw [gxIterBtX_eq_log_prod n x lam a b hnd, (gx_nbacklund_product_cayley n lam a b hnd).1,
    theorem1_gx_w_closed_form n lam a b hnd, hratio, gxNBacklundX_def]

end IteratedSpatialBT

/-! ### 2. Closed determinant formula for `a_{\widehat{N}}` and full Theorem 2 (`\eqref{656}`) -/

noncomputable section FullTheorem2

/-- Base case `N = 1` for `a_{\widehat{1}}`: `gxASeq 0 lam a b 0 = A_1 / B_1`. -/
theorem gx_nbacklund_a_seq_base (lam a b : ℕ → ℝ) :
    gxASeq 0 lam a b 0 = gxMinorA 1 lam a b / gxMinorB 1 (by omega) lam a b := by
  rw [gxASeq_zero, gxMinorA_one_eq, gxMinorB_one_eq, div_one]

/-- **Equation `\eqref{an4}`**: for every `N = m + 2 ≥ 2` under
`IsGXNBacklundNondeg (m + 1) lam a b`,
`a_{\widehat{N}} = (A_{N-1} A_N - B_{N-1} B_N) / (A_{N-1} B_N - B_{N-1} A_N)`. -/
theorem gx_nbacklund_a_seq_formula (m : ℕ) (lam a b : ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg (m + 1) lam a b) :
    gxASeq (m + 1) lam a b (m + 1) =
      (gxMinorA (m + 1) lam a b * gxMinorA (m + 2) lam a b -
        gxMinorB (m + 1) (by omega) lam a b * gxMinorB (m + 2) (by omega) lam a b) /
      (gxMinorA (m + 1) lam a b * gxMinorB (m + 2) (by omega) lam a b -
        gxMinorB (m + 1) (by omega) lam a b * gxMinorA (m + 2) lam a b) := by
  have hnd_m := isGXNBacklundNondeg_mono (Nat.le_succ m) hnd
  have hw_m_sq := theorem1_gx_w_sq_sub_one_ne_zero m lam a b hnd_m
  have hadd := theorem1_gx_a_add_w_ne_zero (m + 1) (by omega) lam a b hnd
  have hnd' := (isGXNBacklundNondeg_def (m + 1) lam a b).mp hnd
  obtain ⟨_, _, hBm, _, _, _, _⟩ := hnd' m id (by omega)
    (fun _ _ h _ ↦ h) (fun _ hi ↦ Nat.le_trans hi (by omega))
  obtain ⟨_, _, hBm1, _, _, _, hAB⟩ := hnd' (m + 1) id (le_refl _)
    (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
  simp only [Function.comp_id] at hBm hBm1 hAB
  rw [gxASeq_eq_wRatio m lam a b (m + 1) hw_m_sq hadd,
    theorem1_gx_w_closed_form m lam a b hnd_m,
    theorem1_gx_w_closed_form (m + 1) lam a b hnd]
  exact gx_nbacklund_a_formula (gxMinorA (m + 1) lam a b)
    (gxMinorB (m + 1) (by omega) lam a b) (gxMinorA (m + 2) lam a b)
    (gxMinorB (m + 2) (by omega) lam a b) hBm hBm1 (hAB (by omega))

/-- Spatial `HasDerivAt` formula for `s ↦ gxNBacklundX s (A s) (B s)`:
`d/dx [x - (1/2) ln |(A + B)/(A - B)|] = 1 + (A B' - A' B) / (B^2 - A^2)`. -/
theorem gxNBacklundX_hasDerivAt {A B : ℝ → ℝ} {x A' B' : ℝ}
    (hAB_sq : B x ^ 2 - A x ^ 2 ≠ 0)
    (hA : HasDerivAt A A' x) (hB : HasDerivAt B B' x) :
    HasDerivAt (fun s ↦ gxNBacklundX s (A s) (B s))
      (1 + (A x * B' - A' * B x) / (B x ^ 2 - A x ^ 2)) x := by
  have hplus : A x + B x ≠ 0 := by
    intro h; apply hAB_sq; linear_combination (B x - A x) * h
  have hminus : A x - B x ≠ 0 := by
    intro h; apply hAB_sq; linear_combination -(A x + B x) * h
  have hq_ne : (A x + B x) / (A x - B x) ≠ 0 := div_ne_zero hplus hminus
  have hquot : HasDerivAt (fun s ↦ (A s + B s) / (A s - B s))
      (((A' + B') * (A x - B x) - (A x + B x) * (A' - B')) / (A x - B x) ^ 2) x :=
    (hA.add hB).div (hA.sub hB) hminus
  have hlog : HasDerivAt (fun s ↦ Real.log |(A s + B s) / (A s - B s)|)
      ((((A' + B') * (A x - B x) - (A x + B x) * (A' - B')) / (A x - B x) ^ 2) /
        ((A x + B x) / (A x - B x))) x :=
    hasDerivAt_log_abs' hquot hq_ne
  have hfull : HasDerivAt (fun s ↦ s - (1 / 2 : ℝ) * Real.log |(A s + B s) / (A s - B s)|)
      (1 - (1 / 2 : ℝ) *
        ((((A' + B') * (A x - B x) - (A x + B x) * (A' - B')) / (A x - B x) ^ 2) /
          ((A x + B x) / (A x - B x)))) x :=
    (hasDerivAt_id x).sub (hlog.const_mul (1 / 2))
  change HasDerivAt (fun s ↦ s - (1 / 2 : ℝ) * Real.log |(A s + B s) / (A s - B s)|) _ x
  convert hfull using 1
  have hA2B2 : A x ^ 2 - B x ^ 2 ≠ 0 := fun h ↦ hAB_sq (by linear_combination -h)
  field_simp [hplus, hminus, hAB_sq, hA2B2]
  ring

/-- Spatial `HasDerivAt` formula for `s ↦ gxIterBtX (n + 1) s lam (a s) (b s)` whenever the
order-`(n + 1)` minors `A_{n+1}, B_{n+1}` are differentiable at `x` and nondegeneracy holds near
`x`. -/
theorem gxIterBtX_hasDerivAt (n : ℕ) (lam : ℕ → ℝ) (a b : ℝ → ℕ → ℝ) {x A' B' : ℝ}
    (hnd_ev : ∀ᶠ s in nhds x, IsGXNBacklundNondeg n lam (a s) (b s))
    (hA : HasDerivAt (fun s ↦ gxMinorA (n + 1) lam (a s) (b s)) A' x)
    (hB : HasDerivAt (fun s ↦ gxMinorB (n + 1) (by omega) lam (a s) (b s)) B' x) :
    let A := fun s ↦ gxMinorA (n + 1) lam (a s) (b s)
    let B := fun s ↦ gxMinorB (n + 1) (by omega) lam (a s) (b s)
    HasDerivAt (fun s ↦ gxIterBtX (n + 1) s lam (a s) (b s))
      (1 + (A x * B' - A' * B x) / (B x ^ 2 - A x ^ 2)) x := by
  have hnd := (isGXNBacklundNondeg_def n lam (a x) (b x)).mp hnd_ev.self_of_nhds
  obtain ⟨_, _, _, hBsq, _, _, _⟩ := hnd n id (le_refl n)
    (fun _ _ h _ ↦ h) (fun _ hi ↦ hi)
  simp only [Function.comp_id] at hBsq
  have hev : (fun s ↦ gxIterBtX (n + 1) s lam (a s) (b s)) =ᶠ[nhds x]
      (fun s ↦ gxNBacklundX s (gxMinorA (n + 1) lam (a s) (b s))
        (gxMinorB (n + 1) (by omega) lam (a s) (b s))) := by
    filter_upwards [hnd_ev] with s hs
    exact gxIterBtX_eq_gxNBacklundX n s lam (a s) (b s) hs
  exact (gxNBacklundX_hasDerivAt hBsq hA hB).congr_of_eventuallyEq hev

/-- **Analytic chain-rule lemma (`HasDerivAt`) for Bäcklund coordinate change**:
if `X` has nonzero spatial derivative `X_x x ≠ 0` at `x` and `u, v, a_N` factor locally through
`X` (`u =ᶠ U_X ∘ X`, `v =ᶠ V_X ∘ X`, `a_N =ᶠ A_X ∘ X`, `(u_x / X_x) =ᶠ U_XX ∘ X`), then the
`X`-coordinate derivatives `(u_X, v_X, a_X, m_X = u - u_XX)` coincide with the `x`-coordinate
quotients `u_x / X_x`, `v_x / X_x`, `a_{N,x} / X_x`, and
`u - (1 / X_x) * (u_{xx} X_x - u_x X_{xx}) / X_x^2`. -/
theorem gx_backlund_chain_rule {X X_x u u_x v v_x a_N U_X V_X U_XX A_X : ℝ → ℝ}
    {x X_xx u_xx v_x0 a_N_x u_X v_X u_XX a_X : ℝ}
    (hXx : X_x x ≠ 0)
    (hX : HasDerivAt X (X_x x) x)
    (hX_x : HasDerivAt X_x X_xx x)
    (hu : HasDerivAt u (u_x x) x)
    (hu_x : HasDerivAt u_x u_xx x)
    (hv : HasDerivAt v v_x0 x) (hv_val : v_x x = v_x0)
    (ha : HasDerivAt a_N a_N_x x)
    (hu_fac : u =ᶠ[nhds x] fun s ↦ U_X (X s))
    (hv_fac : v =ᶠ[nhds x] fun s ↦ V_X (X s))
    (ha_fac : a_N =ᶠ[nhds x] fun s ↦ A_X (X s))
    (hux_fac : (fun s ↦ u_x s / X_x s) =ᶠ[nhds x] fun s ↦ U_XX (X s))
    (hU_X : HasDerivAt U_X u_X (X x))
    (hV_X : HasDerivAt V_X v_X (X x))
    (hA_X : HasDerivAt A_X a_X (X x))
    (hU_XX : HasDerivAt U_XX u_XX (X x)) :
    HasDerivAt (fun s ↦ u_x s / X_x s)
        ((u_xx * X_x x - u_x x * X_xx) / X_x x ^ 2) x ∧
      u_X = u_x x / X_x x ∧
      v_X = v_x x / X_x x ∧
      a_X = a_N_x / X_x x ∧
      u x - u_XX =
        u x - (1 / X_x x) * ((u_xx * X_x x - u_x x * X_xx) / X_x x ^ 2) := by
  have hquot : HasDerivAt (fun s ↦ u_x s / X_x s)
      ((u_xx * X_x x - u_x x * X_xx) / X_x x ^ 2) x :=
    hu_x.div hX_x hXx
  have hu_eq : u_X * X_x x = u_x x :=
    ((hU_X.comp x hX).congr_of_eventuallyEq hu_fac).unique hu
  have hv_eq : v_X * X_x x = v_x0 :=
    ((hV_X.comp x hX).congr_of_eventuallyEq hv_fac).unique hv
  have ha_eq : a_X * X_x x = a_N_x :=
    ((hA_X.comp x hX).congr_of_eventuallyEq ha_fac).unique ha
  have huXX_eq : u_XX * X_x x = (u_xx * X_x x - u_x x * X_xx) / X_x x ^ 2 :=
    ((hU_XX.comp x hX).congr_of_eventuallyEq hux_fac).unique hquot
  refine ⟨hquot, ?_, ?_, ?_, ?_⟩
  · exact (eq_div_iff hXx).mpr hu_eq
  · rw [hv_val]; exact (eq_div_iff hXx).mpr hv_eq
  · exact (eq_div_iff hXx).mpr ha_eq
  · have hm : u_XX = (1 / X_x x) * ((u_xx * X_x x - u_x x * X_xx) / X_x x ^ 2) := by
      rw [← huXX_eq]; field_simp [hXx]
    rw [hm]

/-- **Theorem 2 (`\eqref{656}`, full inductive `N`-fold Bäcklund transformation)**:
for every `N = m + 2 ≥ 2`, combining Proposition 2's 1-Bäcklund transformation in the
`(N - 1)`-step coordinate `X_{m+1} = gxIterBtX (m + 1) x lam (a x) (b x)` with Theorem 1
(`w_{\widehat{N}} = A_N / B_N`) and the `HasDerivAt` chain rule yields:
1. `gxBtX X_{m+1} a_{\widehat{N}} = X_{m+2} = gxNBacklundX x A_N B_N`
   (together with `X_{m+1} = gxNBacklundX x A_{N-1} B_{N-1}`);
2. invariance of time `t_{[\widehat{N}]} = t`;
3. Eq. `\eqref{an4}` for `a_{\widehat{N}}` together with `a_{\widehat{N}}^2 - 1 ≠ 0` and
   `c_{\widehat{N}} = gxDarbouxC a_{\widehat{N}} ≠ 0`;
4. Eq. `\eqref{656}` for `u_{[\widehat{N}]}` matching `gxBtU` and `gxNBacklundU`;
5. Eq. `\eqref{656}` for `v_{[\widehat{N}]}` matching `gxBtV` and `gxNBacklundV`. -/
theorem theorem2_gx_n_backlund_full (m : ℕ) (x t : ℝ) (lam : ℕ → ℝ) (a b : ℝ → ℕ → ℝ)
    (hnd : IsGXNBacklundNondeg (m + 1) lam (a x) (b x))
    {X_prev X_prev_x u_prev u_prev_x v_prev v_prev_x U_X V_X U_XX A_X : ℝ → ℝ}
    {X_prev_xx u_prev_xx v_prev_x0 a_N_x u_X v_X u_XX a_X : ℝ}
    (hX_eq : X_prev = fun s ↦ gxIterBtX (m + 1) s lam (a s) (b s))
    (hXx : X_prev_x x ≠ 0)
    (hX : HasDerivAt X_prev (X_prev_x x) x)
    (hX_x : HasDerivAt X_prev_x X_prev_xx x)
    (hu : HasDerivAt u_prev (u_prev_x x) x)
    (hu_x : HasDerivAt u_prev_x u_prev_xx x)
    (hv : HasDerivAt v_prev v_prev_x0 x) (hv_val : v_prev_x x = v_prev_x0)
    (ha : HasDerivAt (fun s ↦ gxASeq (m + 1) lam (a s) (b s) (m + 1)) a_N_x x)
    (hu_fac : u_prev =ᶠ[nhds x] fun s ↦ U_X (X_prev s))
    (hv_fac : v_prev =ᶠ[nhds x] fun s ↦ V_X (X_prev s))
    (ha_fac : (fun s ↦ gxASeq (m + 1) lam (a s) (b s) (m + 1)) =ᶠ[nhds x]
      fun s ↦ A_X (X_prev s))
    (hux_fac : (fun s ↦ u_prev_x s / X_prev_x s) =ᶠ[nhds x] fun s ↦ U_XX (X_prev s))
    (hU_X : HasDerivAt U_X u_X (X_prev x))
    (hV_X : HasDerivAt V_X v_X (X_prev x))
    (hA_X : HasDerivAt A_X a_X (X_prev x))
    (hU_XX : HasDerivAt U_XX u_XX (X_prev x)) :
    let A_prev := gxMinorA (m + 1) lam (a x) (b x)
    let B_prev := gxMinorB (m + 1) (by omega) lam (a x) (b x)
    let A_N := gxMinorA (m + 2) lam (a x) (b x)
    let B_N := gxMinorB (m + 2) (by omega) lam (a x) (b x)
    let a_N := gxASeq (m + 1) lam (a x) (b x) (m + 1)
    let c_N := gxDarbouxC a_N
    let m_prev :=
      u_prev x - (1 / X_prev_x x) * ((u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) /
        X_prev_x x ^ 2)
    (X_prev x = gxNBacklundX x A_prev B_prev ∧
        gxBtX (X_prev x) a_N = gxIterBtX (m + 2) x lam (a x) (b x) ∧
        gxIterBtX (m + 2) x lam (a x) (b x) = gxNBacklundX x A_N B_N) ∧
      t = t ∧
      (a_N = (A_prev * A_N - B_prev * B_N) / (A_prev * B_N - B_prev * A_N) ∧
        a_N ^ 2 - 1 ≠ 0 ∧ c_N ≠ 0) ∧
      gxBtU (u_prev x) u_X a_N c_N =
        gxNBacklundU (u_prev x) (u_prev_x x) (X_prev_x x) a_N ∧
      gxBtV (v_prev x) v_X (u_prev x - u_XX) (lam (m + 1)) a_N a_X c_N =
        gxNBacklundV (v_prev x) (v_prev_x x) (X_prev_x x) m_prev a_N a_N_x (lam (m + 1)) := by
  have hnd_m := isGXNBacklundNondeg_mono (Nat.le_succ m) hnd
  obtain ⟨_, hu_X_eq, hv_X_eq, ha_X_eq, hm_eq⟩ := gx_backlund_chain_rule
    hXx hX hX_x hu hu_x hv hv_val ha hu_fac hv_fac ha_fac hux_fac hU_X hV_X hA_X hU_XX
  have ha_sq := theorem1_gx_a_sq_sub_one_ne_zero (m + 1) lam (a x) (b x) hnd
  have hc_ne := gxDarbouxC_ne_zero ha_sq
  refine ⟨⟨?_, ?_, ?_⟩, rfl, ⟨?_, ha_sq, hc_ne⟩, ?_, ?_⟩
  · rw [hX_eq]; exact gxIterBtX_eq_gxNBacklundX m x lam (a x) (b x) hnd_m
  · rw [hX_eq, ← gxIterBtX_succ]
  · exact gxIterBtX_eq_gxNBacklundX (m + 1) x lam (a x) (b x) hnd
  · exact gx_nbacklund_a_seq_formula m lam (a x) (b x) hnd
  · rw [gxBtU_def, gxNBacklundU_def, hu_X_eq, gxDarbouxC_def]
  · rw [gxBtV_def, gxNBacklundV_def, hv_X_eq, ha_X_eq, hm_eq, gxDarbouxC_def]
    congr 2
    field_simp [hXx]

/-- **Theorem 2 (`\eqref{656}`, base case `N = 1`)**:
at `N = 1`, `X_0(x) = x` gives `x_{[1]} = gxNBacklundX x A_1 B_1`, `t_{[1]} = t`,
`a_{\widehat{1}} = A_1 / B_1`, and `gxBtU`/`gxBtV` agree with `gxNBacklundU`/`gxNBacklundV`
for `m_0 = u - u_{xx}` and `x_{0,x} = 1`. -/
theorem theorem2_gx_n_backlund_base_one (x t u ux uxx v vx a0x : ℝ)
    (lam a b : ℕ → ℝ) (hnd : IsGXNBacklundNondeg 0 lam a b) :
    let A1 := gxMinorA 1 lam a b
    let B1 := gxMinorB 1 (by omega) lam a b
    let a1 := gxASeq 0 lam a b 0
    let c1 := gxDarbouxC a1
    gxIterBtX 1 x lam a b = gxNBacklundX x A1 B1 ∧
      t = t ∧
      (a1 = A1 / B1 ∧ a1 ^ 2 - 1 ≠ 0 ∧ c1 ≠ 0) ∧
      gxBtU u ux a1 c1 = gxNBacklundU u ux 1 a1 ∧
      gxBtV v vx (u - uxx) (lam 0) a1 a0x c1 =
        gxNBacklundV v vx 1 (u - uxx) a1 a0x (lam 0) := by
  have ha_sq := theorem1_gx_a_sq_sub_one_ne_zero 0 lam a b hnd
  have hc_ne := gxDarbouxC_ne_zero ha_sq
  refine ⟨gxIterBtX_eq_gxNBacklundX 0 x lam a b hnd, rfl,
    ⟨gx_nbacklund_a_seq_base lam a b, ha_sq, hc_ne⟩, ?_, ?_⟩
  · rw [gxBtU_def, gxNBacklundU_def, gxDarbouxC_def, div_one]
  · rw [gxBtV_def, gxNBacklundV_def, gxDarbouxC_def, div_one, div_one]; ring

/-- **Non-vacuity witness for `theorem2_gx_n_backlund_full`** at `N = 3` (`m = 1`):
all nondegeneracy, `HasDerivAt`, local-factorization, and `X_{prev,x} ≠ 0` hypotheses of
`theorem2_gx_n_backlund_full` hold jointly on the `N = 3` witness of
`isGXNBacklundNondeg_three_witness` with `X_{prev,x} = 1` and `m_{prev} > 1`. -/
theorem theorem2_gx_n_backlund_full_nonvacuity :
    ∃ (m : ℕ) (x : ℝ) (lam : ℕ → ℝ) (a b : ℝ → ℕ → ℝ)
      (X_prev X_prev_x u_prev u_prev_x v_prev v_prev_x U_X V_X U_XX A_X : ℝ → ℝ)
      (X_prev_xx u_prev_xx v_prev_x0 a_N_x u_X v_X u_XX a_X : ℝ),
      IsGXNBacklundNondeg (m + 1) lam (a x) (b x) ∧
        (X_prev = fun s ↦ gxIterBtX (m + 1) s lam (a s) (b s)) ∧
        X_prev_x x ≠ 0 ∧
        HasDerivAt X_prev (X_prev_x x) x ∧
        HasDerivAt X_prev_x X_prev_xx x ∧
        HasDerivAt u_prev (u_prev_x x) x ∧
        HasDerivAt u_prev_x u_prev_xx x ∧
        HasDerivAt v_prev v_prev_x0 x ∧ v_prev_x x = v_prev_x0 ∧
        HasDerivAt (fun s ↦ gxASeq (m + 1) lam (a s) (b s) (m + 1)) a_N_x x ∧
        (u_prev =ᶠ[nhds x] fun s ↦ U_X (X_prev s)) ∧
        (v_prev =ᶠ[nhds x] fun s ↦ V_X (X_prev s)) ∧
        ((fun s ↦ gxASeq (m + 1) lam (a s) (b s) (m + 1)) =ᶠ[nhds x]
          fun s ↦ A_X (X_prev s)) ∧
        ((fun s ↦ u_prev_x s / X_prev_x s) =ᶠ[nhds x] fun s ↦ U_XX (X_prev s)) ∧
        HasDerivAt U_X u_X (X_prev x) ∧
        HasDerivAt V_X v_X (X_prev x) ∧
        HasDerivAt A_X a_X (X_prev x) ∧
        HasDerivAt U_XX u_XX (X_prev x) ∧
        (u_prev x - (1 / X_prev_x x) * ((u_prev_xx * X_prev_x x - u_prev_x x * X_prev_xx) /
          X_prev_x x ^ 2) ≠ 0) := by
  let lam : ℕ → ℝ := fun i ↦ ((i + 1 : ℕ) : ℝ)
  let a0 : ℕ → ℝ := fun i ↦ if i = 0 then (0 : ℝ) else ((i + 1 : ℕ) : ℝ)
  let b0 : ℕ → ℝ := fun i ↦ ((i ^ 2 + i + 1 : ℕ) : ℝ)
  let a : ℝ → ℕ → ℝ := fun _ ↦ a0
  let b : ℝ → ℕ → ℝ := fun _ ↦ b0
  let c0 : ℝ := gxIterBtX 2 0 lam a0 b0
  let X_prev : ℝ → ℝ := fun s ↦ gxIterBtX 2 s lam (a s) (b s)
  let a_N_val : ℝ := gxASeq 2 lam a0 b0 2
  have hX_lin : ∀ s, X_prev s = s + c0 := by
    intro s
    have hs : gxIterBtX 2 s lam a0 b0 = s + c0 := by
      simp only [c0, gxIterBtX_succ, gxIterBtX_zero, gxBtX_def]
      ring
    exact hs
  have hc0_eq : c0 = -(1 / 2 : ℝ) * Real.log (3 / 7 : ℝ) := by
    have hnd1 := isGXNBacklundNondeg_mono (show 1 ≤ 3 by omega) isGXNBacklundNondeg_three_witness
    have heq := gxIterBtX_eq_gxNBacklundX 1 0 lam a0 b0 hnd1
    change c0 = gxNBacklundX 0 (gxMinorA 2 lam a0 b0) (gxMinorB 2 (by omega) lam a0 b0) at heq
    have hA2 : gxMinorA 2 lam a0 b0 = -2 := by
      rw [gxMinorA_two_eq]; simp [lam, a0, b0]; norm_num
    have hB2 : gxMinorB 2 (by omega) lam a0 b0 = 5 := by
      rw [gxMinorB_two_eq]; simp [lam, b0]; norm_num
    rw [heq, gxNBacklundX_def, hA2, hB2]
    norm_num [show |(-2 + 5 : ℝ) / (-2 - 5)| = 3 / 7 by norm_num]
  have hc0_pos : 0 < c0 := by
    rw [hc0_eq]
    have hlog_neg : Real.log (3 / 7 : ℝ) < 0 :=
      Real.log_neg (by norm_num) (by norm_num)
    linarith
  have hX_deriv : HasDerivAt X_prev 1 1 := by
    convert (hasDerivAt_id (1 : ℝ)).add_const c0 using 1
    ext s; exact hX_lin s
  refine ⟨1, 1, lam, a, b, X_prev, (fun _ ↦ 1), X_prev, (fun _ ↦ 1), X_prev, (fun _ ↦ 1),
    id, id, (fun _ ↦ 1), (fun _ ↦ a_N_val), 0, 0, 1, 0, 1, 1, 0, 0, ?_, rfl, one_ne_zero,
    hX_deriv, hasDerivAt_const 1 1, hX_deriv, hasDerivAt_const 1 1, hX_deriv, rfl,
    hasDerivAt_const 1 a_N_val, Filter.Eventually.of_forall (fun _ ↦ rfl),
    Filter.Eventually.of_forall (fun _ ↦ rfl), Filter.Eventually.of_forall (fun _ ↦ rfl),
    Filter.Eventually.of_forall (fun _ ↦ by simp), hasDerivAt_id (X_prev 1),
    hasDerivAt_id (X_prev 1), hasDerivAt_const (X_prev 1) a_N_val,
    hasDerivAt_const (X_prev 1) 1, ?_⟩
  · exact isGXNBacklundNondeg_mono (by omega) isGXNBacklundNondeg_three_witness
  · rw [hX_lin 1]
    have hneq : (1 + c0) - (1 / 1) * ((0 * 1 - 1 * 0) / 1 ^ 2) = 1 + c0 := by ring
    rw [hneq]
    linarith

end FullTheorem2

end Papers.arxiv_2301_02495
