module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matias D. Cattaneo, Jason M. Klusowski,
   Boris Shigida, "On the Implicit Bias of Adam", arXiv:2309.00079 (v4),
   https://arxiv.org/abs/2309.00079. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_00079.UnifiedEngine

/-!
# Step Calculus Bounds for Modified ODE Trajectories of RMSProp and Adam

This module derives the Appendix F first-, second-, and third-order `HasDerivWithinAt`
existence and uniform bounds $C_7$–$C_{24}$, $D_1$, $D_2$, and $D_3$ along the piecewise
modified ODE trajectories for RMSProp and Adam (with $\varepsilon$ outside and inside the square
root) in *On the Implicit Bias of Adam* (`arXiv:2309.00079v4`) by Matias D. Cattaneo,
Jason M. Klusowski, and Boris Shigida.

## Main declarations

* `Papers.«arxiv-2309.00079».rmspropOutside_stepCalculusSummary`: Appendix F calculus summary
  along $\tilde{\theta}$ for RMSProp with $\varepsilon$ outside.
* `Papers.«arxiv-2309.00079».rmspropInside_stepCalculusSummary`: Appendix F calculus summary
  along $\tilde{\theta}$ for RMSProp with $\varepsilon$ inside.
* `Papers.«arxiv-2309.00079».adamOutside_stepCalculusSummary`: Appendix F calculus summary along
  $\tilde{\theta}$ for Adam with $\varepsilon$ outside.
* `Papers.«arxiv-2309.00079».adamInside_stepCalculusSummary`: Appendix F calculus summary along
  $\tilde{\theta}$ for Adam with $\varepsilon$ inside.

## Source correspondence

* `main.tex`, Appendix F, Lemmas F.3–F.4 (`lem:first-derivatives`, `eq:e-first-der-bound` –
  `eq:der-huge-func-second-term-bound`, `eq:der-r-bound`, `eq:der-r-inverse-bound`, $C_7$–$C_{18}$)
* `main.tex`, Appendix F, Lemmas F.5–F.6 (`lem:second-derivatives`, `eq:e-second-der-bound` –
  `eq:der-der-second-first-grad-over-r-partial-sum-bound`, $C_{19}$–$C_{24}$, $D_2$, $D_3$)
-/

public section

namespace Papers.arxiv_2309_00079

open Set
open scoped BigOperators

/-! ### 1. Private $C^1$ and $C^2$ Bounded-Derivative Combinators -/

private structure C1Bound (s : Set ℝ) (f : ℝ → ℝ) where
  f1 : ℝ → ℝ
  hd1 : ∀ t ∈ s, HasDerivWithinAt f (f1 t) s t
  b0 : ℝ
  b1 : ℝ
  hb0 : ∀ t ∈ s, |f t| ≤ b0
  hb1 : ∀ t ∈ s, |f1 t| ≤ b1

private lemma abs_mul_le {a b x y : ℝ} (hx : |a| ≤ x) (hy : |b| ≤ y) : |a * b| ≤ x * y := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)
private def C1Bound.congr {s : Set ℝ} {f g : ℝ → ℝ} (h : ∀ t ∈ s, g t = f t)
    (A : C1Bound s f) : C1Bound s g :=
  ⟨A.f1, fun t ht ↦ (A.hd1 t ht).congr h (h t ht), A.b0, A.b1,
    fun t ht ↦ (h t ht).symm ▸ A.hb0 t ht, A.hb1⟩
private def C1Bound.weaken {s : Set ℝ} {f : ℝ → ℝ} (A : C1Bound s f) {b0' b1' : ℝ}
    (h0 : A.b0 ≤ b0') (h1 : A.b1 ≤ b1') : C1Bound s f :=
  ⟨A.f1, A.hd1, b0', b1', fun t ht ↦ (A.hb0 t ht).trans h0, fun t ht ↦ (A.hb1 t ht).trans h1⟩
private def C1Bound.const (s : Set ℝ) (c : ℝ) : C1Bound s (fun _ ↦ c) :=
  ⟨fun _ ↦ 0, fun t _ ↦ hasDerivWithinAt_const t s c, |c|, 0, fun _ _ ↦ le_rfl, fun _ _ ↦ by simp⟩
private def C1Bound.add {s : Set ℝ} {f g : ℝ → ℝ} (A : C1Bound s f) (B : C1Bound s g) :
    C1Bound s (fun t ↦ f t + g t) :=
  ⟨fun t ↦ A.f1 t + B.f1 t, fun t ht ↦ (A.hd1 t ht).add (B.hd1 t ht), A.b0 + B.b0, A.b1 + B.b1,
    fun t ht ↦ (abs_add_le _ _).trans (add_le_add (A.hb0 t ht) (B.hb0 t ht)),
    fun t ht ↦ (abs_add_le _ _).trans (add_le_add (A.hb1 t ht) (B.hb1 t ht))⟩
private def C1Bound.sub {s : Set ℝ} {f g : ℝ → ℝ} (A : C1Bound s f) (B : C1Bound s g) :
    C1Bound s (fun t ↦ f t - g t) :=
  ⟨fun t ↦ A.f1 t - B.f1 t, fun t ht ↦ (A.hd1 t ht).sub (B.hd1 t ht), A.b0 + B.b0, A.b1 + B.b1,
    fun t ht ↦ (abs_sub _ _).trans (add_le_add (A.hb0 t ht) (B.hb0 t ht)),
    fun t ht ↦ (abs_sub _ _).trans (add_le_add (A.hb1 t ht) (B.hb1 t ht))⟩
private def C1Bound.neg {s : Set ℝ} {f : ℝ → ℝ} (A : C1Bound s f) : C1Bound s (fun t ↦ -f t) :=
  ⟨fun t ↦ -A.f1 t, fun t ht ↦ (A.hd1 t ht).neg, A.b0, A.b1,
    fun t ht ↦ by rw [abs_neg]; exact A.hb0 t ht, fun t ht ↦ by rw [abs_neg]; exact A.hb1 t ht⟩
private def C1Bound.smul {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ} (A : C1Bound s f) :
    C1Bound s (fun t ↦ c * f t) :=
  ⟨fun t ↦ c * A.f1 t, fun t ht ↦ (A.hd1 t ht).const_mul c, |c| * A.b0, |c| * A.b1,
    fun t ht ↦ abs_mul_le le_rfl (A.hb0 t ht), fun t ht ↦ abs_mul_le le_rfl (A.hb1 t ht)⟩
private def C1Bound.sum {s : Set ℝ} {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℝ)
    (A : ∀ i ∈ I, C1Bound s (F i)) : C1Bound s (fun t ↦ ∑ i ∈ I, F i t) :=
  ⟨fun t ↦ ∑ i ∈ I.attach, (A i.1 i.2).f1 t, fun t ht ↦
    (HasDerivWithinAt.fun_sum fun i _ ↦ (A i.1 i.2).hd1 t ht).congr
      (fun τ _ ↦ (Finset.sum_attach I (fun i ↦ F i τ)).symm)
      (Finset.sum_attach I (fun i ↦ F i t)).symm,
    ∑ i ∈ I.attach, (A i.1 i.2).b0, ∑ i ∈ I.attach, (A i.1 i.2).b1,
    fun t ht ↦ by
      rw [← Finset.sum_attach I (fun i ↦ F i t)]
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        (Finset.sum_le_sum fun i _ ↦ (A i.1 i.2).hb0 t ht),
    fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (A i.1 i.2).hb1 t ht)⟩
private def C1Bound.mul {s : Set ℝ} {f g : ℝ → ℝ} (A : C1Bound s f) (B : C1Bound s g) :
    C1Bound s (fun t ↦ f t * g t) :=
  ⟨fun t ↦ A.f1 t * g t + f t * B.f1 t, fun t ht ↦ (A.hd1 t ht).mul (B.hd1 t ht),
    A.b0 * B.b0, A.b1 * B.b0 + A.b0 * B.b1, fun t ht ↦ abs_mul_le (A.hb0 t ht) (B.hb0 t ht),
    fun t ht ↦ (abs_add_le _ _).trans
      (add_le_add (abs_mul_le (A.hb1 t ht) (B.hb0 t ht)) (abs_mul_le (A.hb0 t ht) (B.hb1 t ht)))⟩
private noncomputable def C1Bound.inv {s : Set ℝ} {f : ℝ → ℝ} (A : C1Bound s f) {r : ℝ}
    (hr : 0 < r) (hlow : ∀ t ∈ s, r ≤ f t) : C1Bound s (fun t ↦ (f t)⁻¹) :=
  ⟨fun t ↦ -(A.f1 t * ((f t)⁻¹ * (f t)⁻¹)),
    fun t ht ↦ by convert (A.hd1 t ht).inv (hr.trans_le (hlow t ht)).ne' using 1; ring,
    r⁻¹, A.b1 / r ^ 2,
    fun t ht ↦ (abs_of_pos (inv_pos.mpr (hr.trans_le (hlow t ht)))).symm ▸ inv_anti₀ hr (hlow t ht),
    fun t ht ↦ by
      have hi : |(f t)⁻¹| ≤ r⁻¹ :=
        (abs_of_pos (inv_pos.mpr (hr.trans_le (hlow t ht)))).symm ▸ inv_anti₀ hr (hlow t ht)
      rw [abs_neg]
      exact (abs_mul_le (A.hb1 t ht) (abs_mul_le hi hi)).trans (le_of_eq (by ring))⟩
private noncomputable def C1Bound.avgConst {s : Set ℝ} (norm : Bool) {γ : ℝ}
    (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) (F : ℕ → ℝ → ℝ) (A : ∀ k : ℕ, C1Bound s (F k))
    {b0 b1 : ℝ} (hb0n : 0 ≤ b0) (hb1n : 0 ≤ b1)
    (h0 : ∀ k ≤ n, (A k).b0 ≤ b0) (h1 : ∀ k ≤ n, (A k).b1 ≤ b1) :
    C1Bound s (fun t ↦ genAvg norm γ n (fun k ↦ F k t)) :=
  ⟨fun t ↦ genAvg norm γ n (fun k ↦ (A k).f1 t), fun t ht ↦ by
    simp_rw [genAvg_eq_sum]
    exact HasDerivWithinAt.fun_sum fun k _ ↦ (A k).hd1 t ht |>.const_mul (avgWeight norm γ n k),
    b0, b1,
    fun t ht ↦ abs_genAvg_le norm hγ n hb0n fun k hk ↦ ((A k).hb0 t ht).trans (h0 k hk),
    fun t ht ↦ abs_genAvg_le norm hγ n hb1n fun k hk ↦ ((A k).hb1 t ht).trans (h1 k hk)⟩
private noncomputable def C1Bound.avgLag {s : Set ℝ} (norm : Bool) {γ : ℝ}
    (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) (F : ℕ → ℝ → ℝ) (A : ∀ k : ℕ, C1Bound s (F k))
    {b0 b1 : ℝ} (hb0n : 0 ≤ b0) (hb1n : 0 ≤ b1)
    (h0 : ∀ k ≤ n, (A k).b0 ≤ ((n - k : ℕ) : ℝ) * b0)
    (h1 : ∀ k ≤ n, (A k).b1 ≤ ((n - k : ℕ) : ℝ) * b1) :
    C1Bound s (fun t ↦ genAvg norm γ n (fun k ↦ F k t)) :=
  ⟨fun t ↦ genAvg norm γ n (fun k ↦ (A k).f1 t), fun t ht ↦ by
    simp_rw [genAvg_eq_sum]
    exact HasDerivWithinAt.fun_sum fun k _ ↦ (A k).hd1 t ht |>.const_mul (avgWeight norm γ n k),
    b0 * (γ / (1 - γ)), b1 * (γ / (1 - γ)),
    fun t ht ↦ abs_genAvg_lag_le norm hγ n hb0n fun k hk ↦ ((A k).hb0 t ht).trans (h0 k hk),
    fun t ht ↦ abs_genAvg_lag_le norm hγ n hb1n fun k hk ↦ ((A k).hb1 t ht).trans (h1 k hk)⟩

private structure C2Bound (s : Set ℝ) (f : ℝ → ℝ) where
  d1 : C1Bound s f
  f2 : ℝ → ℝ
  hd2 : ∀ t ∈ s, HasDerivWithinAt d1.f1 (f2 t) s t
  b2 : ℝ
  hb2 : ∀ t ∈ s, |f2 t| ≤ b2

private def C2Bound.d2 {s : Set ℝ} {f : ℝ → ℝ} (A : C2Bound s f) : C1Bound s A.d1.f1 :=
  ⟨A.f2, A.hd2, A.d1.b1, A.b2, A.d1.hb1, A.hb2⟩
private def C2Bound.congr {s : Set ℝ} {f g : ℝ → ℝ} (h : ∀ t ∈ s, g t = f t)
    (A : C2Bound s f) : C2Bound s g := ⟨A.d1.congr h, A.f2, A.hd2, A.b2, A.hb2⟩
private def C2Bound.weaken {s : Set ℝ} {f : ℝ → ℝ} (A : C2Bound s f) {b0' b1' b2' : ℝ}
    (h0 : A.d1.b0 ≤ b0') (h1 : A.d1.b1 ≤ b1') (h2 : A.b2 ≤ b2') : C2Bound s f :=
  ⟨A.d1.weaken h0 h1, A.f2, A.hd2, b2', fun t ht ↦ (A.hb2 t ht).trans h2⟩
private def C2Bound.const (s : Set ℝ) (c : ℝ) : C2Bound s (fun _ ↦ c) :=
  ⟨C1Bound.const s c, fun _ ↦ 0, fun t _ ↦ hasDerivWithinAt_const t s 0, 0, fun _ _ ↦ by simp⟩
private def C2Bound.add {s : Set ℝ} {f g : ℝ → ℝ} (A : C2Bound s f) (B : C2Bound s g) :
    C2Bound s (fun t ↦ f t + g t) :=
  ⟨A.d1.add B.d1, fun t ↦ A.f2 t + B.f2 t, fun t ht ↦ (A.hd2 t ht).add (B.hd2 t ht),
    A.b2 + B.b2, fun t ht ↦ (abs_add_le _ _).trans (add_le_add (A.hb2 t ht) (B.hb2 t ht))⟩
private def C2Bound.sub {s : Set ℝ} {f g : ℝ → ℝ} (A : C2Bound s f) (B : C2Bound s g) :
    C2Bound s (fun t ↦ f t - g t) :=
  ⟨A.d1.sub B.d1, fun t ↦ A.f2 t - B.f2 t, fun t ht ↦ (A.hd2 t ht).sub (B.hd2 t ht),
    A.b2 + B.b2, fun t ht ↦ (abs_sub _ _).trans (add_le_add (A.hb2 t ht) (B.hb2 t ht))⟩
private def C2Bound.neg {s : Set ℝ} {f : ℝ → ℝ} (A : C2Bound s f) : C2Bound s (fun t ↦ -f t) :=
  ⟨A.d1.neg, fun t ↦ -A.f2 t, fun t ht ↦ (A.hd2 t ht).neg, A.b2,
    fun t ht ↦ by rw [abs_neg]; exact A.hb2 t ht⟩
private def C2Bound.smul {s : Set ℝ} (c : ℝ) {f : ℝ → ℝ} (A : C2Bound s f) :
    C2Bound s (fun t ↦ c * f t) :=
  ⟨A.d1.smul c, fun t ↦ c * A.f2 t, fun t ht ↦ (A.hd2 t ht).const_mul c, |c| * A.b2,
    fun t ht ↦ abs_mul_le le_rfl (A.hb2 t ht)⟩
private def C2Bound.sum {s : Set ℝ} {ι : Type*} (I : Finset ι) (F : ι → ℝ → ℝ)
    (A : ∀ i ∈ I, C2Bound s (F i)) : C2Bound s (fun t ↦ ∑ i ∈ I, F i t) :=
  ⟨C1Bound.sum I F (fun i hi ↦ (A i hi).d1), fun t ↦ ∑ i ∈ I.attach, (A i.1 i.2).f2 t,
    fun t ht ↦ HasDerivWithinAt.fun_sum fun i _ ↦ (A i.1 i.2).hd2 t ht,
    ∑ i ∈ I.attach, (A i.1 i.2).b2,
    fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans
      (Finset.sum_le_sum fun i _ ↦ (A i.1 i.2).hb2 t ht)⟩

private def C2Bound.mul {s : Set ℝ} {f g : ℝ → ℝ} (A : C2Bound s f) (B : C2Bound s g) :
    C2Bound s (fun t ↦ f t * g t) :=
  let d := ((A.d2.mul B.d1).add (A.d1.mul B.d2)).congr (fun _ _ ↦ rfl)
  ⟨A.d1.mul B.d1, d.f1, d.hd1, A.b2 * B.d1.b0 + 2 * (A.d1.b1 * B.d1.b1) + A.d1.b0 * B.b2,
    fun t ht ↦ (d.hb1 t ht).trans (le_of_eq (by
      dsimp [d, C1Bound.congr, C1Bound.add, C1Bound.mul, C2Bound.d2]; ring))⟩

private noncomputable def C2Bound.inv {s : Set ℝ} {f : ℝ → ℝ} (A : C2Bound s f) {r : ℝ}
    (hr : 0 < r) (hlow : ∀ t ∈ s, r ≤ f t) : C2Bound s (fun t ↦ (f t)⁻¹) :=
  let inv1 := A.d1.inv hr hlow
  let d := (A.d2.mul (inv1.mul inv1)).neg.congr (fun _ _ ↦ rfl)
  ⟨inv1, d.f1, d.hd1, 2 * A.d1.b1 ^ 2 / r ^ 3 + A.b2 / r ^ 2, fun t ht ↦ (d.hb1 t ht).trans
    (le_of_eq (by dsimp [d, inv1, C1Bound.congr, C1Bound.neg, C1Bound.mul, C1Bound.inv,
      C2Bound.d2]; field_simp [hr.ne']; ring))⟩

private noncomputable def C2Bound.avgConst {s : Set ℝ} (norm : Bool) {γ : ℝ}
    (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) (F : ℕ → ℝ → ℝ) (A : ∀ k : ℕ, C2Bound s (F k))
    {b0 b1 b2 : ℝ} (hb0n : 0 ≤ b0) (hb1n : 0 ≤ b1) (hb2n : 0 ≤ b2)
    (h0 : ∀ k ≤ n, (A k).d1.b0 ≤ b0) (h1 : ∀ k ≤ n, (A k).d1.b1 ≤ b1)
    (h2 : ∀ k ≤ n, (A k).b2 ≤ b2) : C2Bound s (fun t ↦ genAvg norm γ n (fun k ↦ F k t)) :=
  let d2 := C1Bound.avgConst norm hγ n (fun k t ↦ (A k).d1.f1 t) (fun k ↦ (A k).d2) hb1n hb2n h1 h2
  ⟨C1Bound.avgConst norm hγ n F (fun k ↦ (A k).d1) hb0n hb1n h0 h1, d2.f1, d2.hd1, d2.b1, d2.hb1⟩

private noncomputable def C2Bound.avgLag {s : Set ℝ} (norm : Bool) {γ : ℝ}
    (hγ : γ ∈ Ico (0 : ℝ) 1) (n : ℕ) (F : ℕ → ℝ → ℝ) (A : ∀ k : ℕ, C2Bound s (F k))
    {b0 b1 b2 : ℝ} (hb0n : 0 ≤ b0) (hb1n : 0 ≤ b1) (hb2n : 0 ≤ b2)
    (h0 : ∀ k ≤ n, (A k).d1.b0 ≤ ((n - k : ℕ) : ℝ) * b0)
    (h1 : ∀ k ≤ n, (A k).d1.b1 ≤ ((n - k : ℕ) : ℝ) * b1)
    (h2 : ∀ k ≤ n, (A k).b2 ≤ ((n - k : ℕ) : ℝ) * b2) :
    C2Bound s (fun t ↦ genAvg norm γ n (fun k ↦ F k t)) :=
  let d2 := C1Bound.avgLag norm hγ n (fun k t ↦ (A k).d1.f1 t) (fun k ↦ (A k).d2) hb1n hb2n h1 h2
  ⟨C1Bound.avgLag norm hγ n F (fun k ↦ (A k).d1) hb0n hb1n h0 h1, d2.f1, d2.hd1, d2.b1, d2.hb1⟩

private lemma hasC1On_of {s : Set ℝ} {f : ℝ → ℝ} (A : C1Bound s f) : HasC1On s f A.b1 :=
  (hasC1On_iff s f A.b1).mpr ⟨A.f1, A.hd1, A.hb1⟩
private lemma hasC2On_of {s : Set ℝ} {f : ℝ → ℝ} (A : C2Bound s f) : HasC2On s f A.b2 :=
  (hasC2On_iff s f A.b2).mpr ⟨A.d1.f1, A.f2, A.d1.hd1, A.hd2, A.hb2⟩
private lemma hasDerivWithinAt_paramSpace_of_coords {p : ℕ} {f v : ℝ → ParamSpace p}
    {s : Set ℝ} {t : ℝ}
    (h : ∀ j : Fin p, HasDerivWithinAt (fun τ ↦ (f τ).ofLp j) ((v t).ofLp j) s t) :
    HasDerivWithinAt f (v t) s t := by
  have hsum := HasDerivWithinAt.fun_sum (u := Finset.univ) fun j _ ↦ (h j).smul_const (basisVec j)
  have hfn : (fun τ ↦ ∑ j : Fin p, (f τ).ofLp j • basisVec j) = f :=
    funext fun τ ↦ (paramSpace_eq_sum_basisVec (f τ)).symm
  rw [hfn, ← paramSpace_eq_sum_basisVec] at hsum; exact hsum

/-! ### 2. Private Unified Context and Component $C^1$/$C^2$ Builders -/

private lemma coordDeriv_partial1_eq {p : ℕ} (f : ParamSpace p → ℝ) (i j : Fin p) :
    coordDeriv (partial1 f j) i = partial2 f i j := funext fun θ ↦ (partial2_def f i j θ).symm
private lemma coordDeriv_partial2_eq {p : ℕ} (f : ParamSpace p → ℝ) (i j s : Fin p) :
    coordDeriv (partial2 f i j) s = partial3 f i j s :=
  funext fun θ ↦ (partial3_def f i j s θ).symm
private structure GenCtx {p : ℕ} (E : ℕ → ParamSpace p → ℝ) (normR : Bool)
    (β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R : ℝ) (N : ℕ) (θ_tilde : ℝ → ParamSpace p) : Prop where
  hβ : β ∈ Ico (0 : ℝ) 1
  hρ : ρ ∈ Ioo (0 : ℝ) 1
  hε_in : 0 ≤ ε_in
  hε_out : 0 ≤ ε_out
  hT : 0 < T
  hh : h ∈ Ioc (0 : ℝ) T
  hR : 0 < R
  smooth : HasBoundedFourDerivatives E M₁ M₂ M₃ M₄
  r_lower : ∀ l ≤ N, ∀ (j : Fin p) (t : ℝ), t ∈ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h) →
    R ≤ genR E normR ρ ε_in l j (θ_tilde t)

private lemma stepIcc_subset_horizon {h : ℝ} (hh : 0 < h) {m N : ℕ} (hm : m ≤ N) :
    Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h) :=
  fun _ ht ↦ ⟨(mul_nonneg (Nat.cast_nonneg m) hh.le).trans ht.1,
    ht.2.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (Nat.add_le_add_right hm 1)) hh.le)⟩

private noncomputable def c1Comp {p : ℕ} {s : Set ℝ} {θ_tilde v1 : ℝ → ParamSpace p}
    (hθ : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t) {D₁ : ℝ}
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁) {g : ParamSpace p → ℝ}
    (hg : Differentiable ℝ g) {B₀ B₁ : ℝ} (hB₁ : 0 ≤ B₁) (hb0 : ∀ θ, |g θ| ≤ B₀)
    (hb1 : ∀ i θ, |coordDeriv g i θ| ≤ B₁) : C1Bound s (fun t ↦ g (θ_tilde t)) :=
  ⟨fun t ↦ ∑ i : Fin p, coordDeriv g i (θ_tilde t) * (v1 t).ofLp i,
    fun t ht ↦ hasDerivWithinAt_comp_paramSpace (hg (θ_tilde t)) (hθ t ht), B₀, (p : ℝ) * B₁ * D₁,
    fun t _ ↦ hb0 (θ_tilde t), fun t ht ↦ (Finset.abs_sum_le_sum_abs _ _).trans <|
      (Finset.sum_le_sum (g := fun _ ↦ B₁ * D₁) fun i _ ↦ by
        rw [abs_mul]; exact mul_le_mul (hb1 i (θ_tilde t)) (hv1 t ht i) (abs_nonneg _) hB₁).trans_eq
        (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)⟩
private noncomputable def c2Comp {p : ℕ} {s : Set ℝ} {θ_tilde v1 v2 : ℝ → ParamSpace p}
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ}
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂)
    {g : ParamSpace p → ℝ} (hg : ContDiff ℝ (2 : ℕ) g) {B₀ B₁ B₂ : ℝ} (hB₁ : 0 ≤ B₁)
    (hB₂ : 0 ≤ B₂) (hb0 : ∀ θ, |g θ| ≤ B₀) (hb1 : ∀ i θ, |coordDeriv g i θ| ≤ B₁)
    (hb2 : ∀ i r θ, |coordDeriv (coordDeriv g i) r θ| ≤ B₂) :
    C2Bound s (fun t ↦ g (θ_tilde t)) :=
  let d := C1Bound.sum Finset.univ (fun i t ↦ coordDeriv g i (θ_tilde t) * (v1 t).ofLp i)
    (fun i _ ↦ (c1Comp hθ1 hv1 ((contDiff_coordDeriv (n := 1) hg i).differentiable (by decide))
      hB₂ (hb1 i) (hb2 i)).mul
      ⟨fun t ↦ (v2 t).ofLp i, fun t ht ↦ hasDerivWithinAt_coord (hθ2 t ht) i,
        D₁, D₂, fun t ht ↦ hv1 t ht i, fun t ht ↦ hv2 t ht i⟩)
  ⟨c1Comp hθ1 hv1 (hg.differentiable (by decide)) hB₁ hb0 hb1, d.f1, d.hd1,
    (p : ℝ) ^ 2 * B₂ * D₁ ^ 2 + (p : ℝ) * B₁ * D₂, fun t ht ↦ (d.hb1 t ht).trans (le_of_eq (by
      dsimp [d, C1Bound.sum, c1Comp, C1Bound.mul]; simp; ring))⟩
section UnifiedBuilders
variable {p : ℕ} {E : ℕ → ParamSpace p → ℝ} {normR : Bool}
  {β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R : ℝ} {N : ℕ} {s : Set ℝ} {θ_tilde v1 v2 : ℝ → ParamSpace p}
private noncomputable def c1GenM (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hθ : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t) {D₁ : ℝ} (hD₁ : 0 ≤ D₁)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁) (n : ℕ) (j : Fin p) :
    C1Bound s (fun t ↦ genM E β n j (θ_tilde t)) :=
  (C1Bound.avgConst true ⟨hc.hβ.1, hc.hβ.2⟩ n (fun k t ↦ partial1 (E k) j (θ_tilde t))
    (fun k ↦ c1Comp hθ hv1 (differentiable_partial1 (hc.smooth.contDiff k) j)
      hc.smooth.m2_pos.le (hc.smooth.bound_partial1 k j)
      (fun i θ ↦ by rw [← partial2_def]; exact hc.smooth.bound_partial2 k i j θ))
    hc.smooth.m1_pos.le (mul_nonneg (mul_nonneg (Nat.cast_nonneg p) hc.smooth.m2_pos.le) hD₁)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).congr (fun _ _ ↦ by rw [genM_def, genAvg_true])
private noncomputable def c1GenR (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t) {D₁ : ℝ} (hD₁ : 0 ≤ D₁)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁) (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    C1Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)) :=
  let c1p1 := fun k : ℕ ↦ c1Comp hθ hv1 (differentiable_partial1 (hc.smooth.contDiff k) j)
    hc.smooth.m2_pos.le (hc.smooth.bound_partial1 k j)
    (fun i θ ↦ by rw [← partial2_def]; exact hc.smooth.bound_partial2 k i j θ)
  let hM₁ := hc.smooth.m1_pos.le; let hM₂ := hc.smooth.m2_pos.le
  let c1rad := (C1Bound.avgConst normR ⟨hc.hρ.1.le, hc.hρ.2⟩ n
    (fun k t ↦ (partial1 (E k) j (θ_tilde t)) ^ 2)
    (fun k ↦ ((c1p1 k).mul (c1p1 k)).congr (fun _ _ ↦ by rw [sq]))
    (b0 := M₁ ^ 2) (b1 := 2 * (M₁ * ((p : ℝ) * M₂ * D₁))) (sq_nonneg M₁) (by positivity)
    (fun k _ ↦ by dsimp [C1Bound.congr, c1p1, c1Comp, C1Bound.mul]; rw [sq])
    (fun k _ ↦ le_of_eq (by dsimp [C1Bound.congr, c1p1, c1Comp, C1Bound.mul]; ring))).add
    (C1Bound.const s ε_in)
  ⟨fun t ↦ genRDeriv E normR ρ ε_in n j (θ_tilde t) (v1 t), fun t ht ↦ by
    have hrpos := hc.hR.trans_le (hc.r_lower n hn j t (hs ht))
    have hrad_pos : 0 < genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde t)) ^ 2) + ε_in := by
      rw [genR_def] at hrpos; exact Real.sqrt_pos.mp hrpos
    refine (((c1rad.hd1 t ht).sqrt hrad_pos.ne').congr (fun _ _ ↦ by rw [genR_def])
      (by rw [genR_def])).congr_deriv ?_
    dsimp [c1rad, C1Bound.add, C1Bound.const, C1Bound.avgConst, C1Bound.congr, c1p1, c1Comp,
      C1Bound.mul]
    rw [add_zero, genRDeriv_def, genR_def, genAvg_eq_sum]
    have hsum : (∑ x ∈ Finset.range (n + 1), avgWeight normR ρ n x *
        ((∑ i : Fin p, coordDeriv (partial1 (E x) j) i (θ_tilde t) * (v1 t).ofLp i) *
            partial1 (E x) j (θ_tilde t) + partial1 (E x) j (θ_tilde t) *
            ∑ i : Fin p, coordDeriv (partial1 (E x) j) i (θ_tilde t) * (v1 t).ofLp i)) =
        2 * genAvg normR ρ n (fun k ↦ partial1 (E k) j (θ_tilde t) *
          ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) * (v1 t).ofLp i) := by
      rw [genAvg_eq_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun x _ ↦ ?_
      simp_rw [coordDeriv_partial1_eq]; ring
    rw [hsum]; rw [genR_def] at hrpos; field_simp [hrpos.ne'],
    Real.sqrt (M₁ ^ 2 + ε_in), constC11 p M₁ M₂ R D₁, fun t _ ↦ by
      have havg_le : genAvg normR ρ n (fun k ↦ (partial1 (E k) j (θ_tilde t)) ^ 2) ≤ M₁ ^ 2 :=
        (le_abs_self _).trans (abs_genAvg_le normR ⟨hc.hρ.1.le, hc.hρ.2⟩ n (sq_nonneg M₁)
          fun k _ ↦ by rw [abs_sq]; exact sq_le_sq.mpr (by
            simpa [abs_of_nonneg hM₁] using hc.smooth.bound_partial1 k j _))
      rw [genR_def, abs_of_nonneg (Real.sqrt_nonneg _)]; exact Real.sqrt_le_sqrt (by linarith),
    fun t ht ↦ by
      have hr := hc.r_lower n hn j t (hs ht); have hrpos := hc.hR.trans_le hr
      have havg_le : |genAvg normR ρ n (fun k ↦ partial1 (E k) j (θ_tilde t) *
          ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) * (v1 t).ofLp i)| ≤
          M₁ * ((p : ℝ) * M₂ * D₁) := by
        refine abs_genAvg_le normR ⟨hc.hρ.1.le, hc.hρ.2⟩ n (by positivity) fun k _ ↦ ?_
        rw [abs_mul]; refine mul_le_mul (hc.smooth.bound_partial1 k j _) ?_ (abs_nonneg _) hM₁
        exact (Finset.abs_sum_le_sum_abs _ _).trans <|
          (Finset.sum_le_sum (g := fun _ ↦ M₂ * D₁) fun i _ ↦ by
            rw [abs_mul]; exact mul_le_mul (hc.smooth.bound_partial2 k i j _) (hv1 t ht i)
              (abs_nonneg _) hM₂).trans_eq
            (by simp only [Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; ring)
      rw [genRDeriv_def, abs_mul, abs_of_pos (inv_pos.mpr hrpos), constC11_def]
      exact (mul_le_mul (inv_anti₀ hc.hR hr) havg_le (abs_nonneg _) (inv_pos.mpr hc.hR).le).trans
        (le_of_eq (by ring))⟩
private noncomputable def c2GenR (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂) (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)) :=
  let c1rInv := (c1GenR hc hs hθ1 hD₁ hv1 n hn j).inv hc.hR
    (fun t ht ↦ hc.r_lower n hn j t (hs ht))
  let c2p1 := fun k : ℕ ↦ c2Comp hθ1 hθ2 hv1 hv2
    ((contDiff_partial1 (hc.smooth.contDiff k) j).of_le (by norm_cast))
    hc.smooth.m2_pos.le hc.smooth.m3_pos.le (hc.smooth.bound_partial1 k j)
    (fun i θ ↦ by rw [← partial2_def]; exact hc.smooth.bound_partial2 k i j θ)
    (fun i r θ ↦ by
      rw [coordDeriv_partial1_eq, ← partial3_def]; exact hc.smooth.bound_partial3 k i j r θ)
  let hM₁ := hc.smooth.m1_pos.le; let hM₂ := hc.smooth.m2_pos.le
  let hM₃ := hc.smooth.m3_pos.le; let hR := hc.hR
  let b0_a : ℝ := M₁ * ((p : ℝ) * M₂ * D₁)
  let b1_a : ℝ := (p : ℝ) * M₂ * D₁ * ((p : ℝ) * M₂ * D₁) +
    M₁ * ((p : ℝ) ^ 2 * M₃ * D₁ ^ 2 + (p : ℝ) * M₂ * D₂)
  let c1a := C1Bound.avgConst normR ⟨hc.hρ.1.le, hc.hρ.2⟩ n
    (fun k t ↦ partial1 (E k) j (θ_tilde t) * (c2p1 k).d1.f1 t)
    (fun k ↦ (c2p1 k).d1.mul (c2p1 k).d2) (b0 := b0_a) (b1 := b1_a) (by positivity) (by positivity)
    (fun k _ ↦ le_of_eq (by dsimp [c2p1, c2Comp, c1Comp, C1Bound.mul, b0_a]; rfl))
    (fun k _ ↦ le_of_eq (by dsimp [c2p1, c2Comp, c1Comp, C1Bound.mul, C2Bound.d2, b1_a]))
  let d_raw := (c1rInv.mul c1a).congr (g := (c1GenR hc hs hθ1 hD₁ hv1 n hn j).f1) (fun t _ ↦ by
    dsimp [c1GenR]; rw [genRDeriv_def]; congr 1
    refine congrArg (genAvg normR ρ n) (funext fun k ↦ ?_)
    dsimp [c2p1, c2Comp, c1Comp]; simp_rw [coordDeriv_partial1_eq])
  let d := d_raw.weaken (b0' := d_raw.b0) (b1' := constC20 p M₁ M₂ M₃ R D₁ D₂) le_rfl (by
    rw [constC20_def]; dsimp [d_raw, C1Bound.congr, C1Bound.mul, c1rInv, c1a, C1Bound.inv, c1GenR,
      C1Bound.avgConst, b0_a, b1_a]; exact le_of_eq (by ring))
  ⟨c1GenR hc hs hθ1 hD₁ hv1 n hn j, d.f1, d.hd1, d.b1, d.hb1⟩

/-! ### 3. Unified First-Order ODE Derivative and Full $C^2$ Step Calculus Summary -/

private noncomputable def c1RεInvOf (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t) {D₁ : ℝ} (hD₁ : 0 ≤ D₁)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁) (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    C1Bound s (fun t ↦ (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹) :=
  ((c1GenR hc hs hθ hD₁ hv1 n hn j).add (C1Bound.const s ε_out)).inv (r := R + ε_out)
    (by linarith [hc.hR, hc.hε_out]) (fun t ht ↦ by linarith [hc.r_lower n hn j t (hs ht)])
private noncomputable def c1InnerOf (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t) {D₁ : ℝ} (hD₁ : 0 ≤ D₁)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁) (k l : ℕ) (hl : l ≤ N) (j : Fin p) :
    C1Bound s (fun t ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹)) :=
  (C1Bound.sum Finset.univ
    (fun i t ↦ partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹))
    (fun i _ ↦ (c1Comp hθ hv1 (differentiable_partial2 (hc.smooth.contDiff k) i j)
        hc.smooth.m3_pos.le (hc.smooth.bound_partial2 k i j)
        (fun u θ ↦ by rw [← partial3_def]; exact hc.smooth.bound_partial3 k i j u θ)).mul
      ((c1GenM hc hθ hD₁ hv1 l i).mul (c1RεInvOf hc hs hθ hD₁ hv1 l hl i)))).weaken
    (b0' := constC9 p M₁ M₂ R ε_out) (b1' := constC13 p M₁ M₂ M₃ R ε_out D₁)
    (le_of_eq (by
      rw [constC9_def]; dsimp [c1Comp, c1GenM, c1RεInvOf, C1Bound.sum, C1Bound.mul, C1Bound.inv,
        C1Bound.congr, C1Bound.avgConst]
      simp only [Finset.sum_const, Finset.card_attach, Finset.card_fin, nsmul_eq_mul]; ring))
    (le_of_eq (by
      rw [constC13_def, constC12_def]; dsimp [c1Comp, c1GenM, c1GenR, c1RεInvOf, C1Bound.sum,
        C1Bound.mul, C1Bound.inv, C1Bound.add, C1Bound.const, C1Bound.congr, C1Bound.avgConst]
      simp only [Finset.sum_const, Finset.card_attach, Finset.card_fin, nsmul_eq_mul]; ring))
private noncomputable def c1PSumOf (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t) {D₁ : ℝ} (hD₁ : 0 ≤ D₁)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁) (k n : ℕ) (hn : n ≤ N) (j : Fin p) :
    C1Bound s (fun t ↦ ∑ l ∈ Finset.Ico k n, ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹)) :=
  (C1Bound.sum (Finset.Ico k n) (fun l t ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹))
    (fun l hl ↦ c1InnerOf hc hs hθ hD₁ hv1 k l ((Finset.mem_Ico.mp hl).2.le.trans hn) j)).weaken
    (b0' := ((n - k : ℕ) : ℝ) * constC9 p M₁ M₂ R ε_out)
    (b1' := ((n - k : ℕ) : ℝ) * constC13 p M₁ M₂ M₃ R ε_out D₁)
    (le_of_eq (by dsimp [C1Bound.sum, c1InnerOf, C1Bound.weaken]; simp))
    (le_of_eq (by dsimp [C1Bound.sum, c1InnerOf, C1Bound.weaken]; simp))
private noncomputable def genC1ODE (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hODE : ∀ m ≤ N, ∀ (t : ℝ), t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) →
      HasDerivWithinAt θ_tilde (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t))
        (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t) (m : ℕ) (hm : m ≤ N) (j : Fin p) :
    C1Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun τ ↦ (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde τ)).ofLp j) :=
  have hM₁ := hc.smooth.m1_pos.le; have hM₂ := hc.smooth.m2_pos.le
  have hM₃ := hc.smooth.m3_pos.le; have hR := hc.hR
  have hRε : 0 < R + ε_out := by linarith [hc.hε_out]
  have h1β : 0 < 1 - β := sub_pos.mpr hc.hβ.2; have h1ρ : 0 < 1 - ρ := sub_pos.mpr hc.hρ.2
  have hρIco : ρ ∈ Ico (0 : ℝ) 1 := ⟨hc.hρ.1.le, hc.hρ.2⟩
  let D₁ := adamConstD1 p M₁ M₂ R ε_out β ρ T
  have hD₁ := adamConstD1_pos p hc.smooth.m1_pos hM₂ hR hc.hε_out hc.hβ hc.hρ hc.hT.le
  have hsub := stepIcc_subset_horizon hc.hh.1 hm
  let hv1 := fun t ht i ↦ gen_abs_odeVec_le hc.smooth hc.hβ hc.hρ hc.hε_out hc.hh hR m i (θ_tilde t)
    (fun l hl i' ↦ hc.r_lower l (hl.trans hm) i' t (hsub ht))
  let c1P1 := fun k j ↦ c1Comp (hODE m hm) hv1 (differentiable_partial1 (hc.smooth.contDiff k) j)
    hM₂ (hc.smooth.bound_partial1 k j)
    (fun i θ ↦ by rw [← partial2_def]; exact hc.smooth.bound_partial2 k i j θ)
  let c1M := fun n j ↦ c1GenM hc (hODE m hm) hD₁.le hv1 n j
  let c1RInv := fun n hn j ↦ (c1GenR hc hsub (hODE m hm) hD₁.le hv1 n hn j).inv hR
    (fun t ht ↦ hc.r_lower n hn j t (hsub ht))
  let c1RεInv := fun n hn j ↦ c1RεInvOf hc hsub (hODE m hm) hD₁.le hv1 n hn j
  let c1RεSqR := fun n hn j ↦ (((c1RεInv n hn j).mul (c1RεInv n hn j)).mul (c1RInv n hn j)).weaken
    (b0' := (R + ε_out)⁻¹ ^ 2 * R⁻¹) (b1' := constC16 p M₁ M₂ R ε_out D₁)
    (le_of_eq (by dsimp [c1RεInv, c1RεInvOf, c1RInv, C1Bound.mul, C1Bound.inv]; ring))
    (le_of_eq (by rw [constC16_def]; dsimp [c1RεInv, c1RεInvOf, c1RInv, C1Bound.mul, C1Bound.inv,
      C1Bound.add, C1Bound.const, c1GenR]; field_simp [hR.ne', hRε.ne']; ring))
  have hC9 : 0 ≤ constC9 p M₁ M₂ R ε_out := by rw [constC9_def]; positivity
  have hC13 : 0 ≤ constC13 p M₁ M₂ M₃ R ε_out D₁ := by
    rw [constC13_def, constC12_def, constC11_def]; positivity
  have hC7 : 0 ≤ constC7 p M₂ D₁ := by rw [constC7_def]; positivity
  let b0p := M₁ * constC9 p M₁ M₂ R ε_out
  let b1p := constC7 p M₂ D₁ * constC9 p M₁ M₂ R ε_out + M₁ * constC13 p M₁ M₂ M₃ R ε_out D₁
  let c1P (n : ℕ) (hn : n ≤ N) (j : Fin p) : C1Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun t ↦ genP E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
    ((C1Bound.avgLag normR hρIco n _
      (fun k ↦ (c1P1 k j).mul (c1PSumOf hc hsub (hODE m hm) hD₁.le hv1 k n hn j))
      (b0 := b0p) (b1 := b1p) (mul_nonneg hM₁ hC9)
      (add_nonneg (mul_nonneg hC7 hC9) (mul_nonneg hM₁ hC13))
      (fun k _ ↦ le_of_eq (by
        dsimp [c1P1, c1PSumOf, C1Bound.mul, c1Comp, C1Bound.weaken, b0p]; ring))
      (fun k _ ↦ le_of_eq (by
        dsimp [c1P1, c1PSumOf, C1Bound.mul, c1Comp, C1Bound.weaken, b1p]
        rw [constC7_def]; ring))).congr
      (fun t _ ↦ by
        rw [genP_def]; congr 1; funext k; congr 1
        simp_rw [Finset.mul_sum, div_eq_mul_inv]; exact Finset.sum_comm)).weaken
      (b0' := constC5 p M₁ M₂ R ε_out ρ)
      (b1' := constC10 p M₁ M₂ R ε_out ρ D₁ + constC14 p M₁ M₂ M₃ R ε_out ρ D₁)
      (le_of_eq (by
        dsimp [C1Bound.congr, C1Bound.avgLag, b0p]; rw [constC5_def, constC9_def]; ring))
      (le_of_eq (by
        dsimp [C1Bound.congr, C1Bound.avgLag, b1p]
        rw [constC10_def, constC14_def, constC7_def, constC9_def]; ring))
  let c1PBar n hn j : C1Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun t ↦ genPBar E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
    ((C1Bound.avgConst normR hρIco n _
      (fun k ↦ (c1P1 k j).mul (c1InnerOf hc hsub (hODE m hm) hD₁.le hv1 k n hn j))
      (b0 := b0p) (b1 := b1p) (mul_nonneg hM₁ hC9)
      (add_nonneg (mul_nonneg hC7 hC9) (mul_nonneg hM₁ hC13))
      (fun _ _ ↦ le_of_eq (by dsimp [c1P1, c1InnerOf, C1Bound.mul, c1Comp, C1Bound.weaken, b0p]))
      (fun _ _ ↦ le_of_eq (by
        dsimp [c1P1, c1InnerOf, C1Bound.mul, c1Comp, C1Bound.weaken, b1p]; rw [constC7_def]))).congr
      (fun t _ ↦ by rw [genPBar_def]; simp_rw [div_eq_mul_inv])).weaken
      (b0' := constC6 p M₁ M₂ R ε_out) (b1' := constC15 p M₁ M₂ M₃ R ε_out D₁)
      (le_of_eq (by
        dsimp [C1Bound.congr, C1Bound.avgConst, b0p]; rw [constC6_def, constC9_def]; ring))
      (le_of_eq (by
        dsimp [C1Bound.congr, C1Bound.avgConst, b1p]
        rw [constC15_def, constC13_def, constC12_def, constC9_def, constC7_def]; ring))
  let c1L n hn j : C1Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun t ↦ genL E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
    ((C1Bound.avgLag true hc.hβ n _ (fun k ↦ c1PSumOf hc hsub (hODE m hm) hD₁.le hv1 k n hn j)
      hC9 hC13 (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).congr (fun t _ ↦ by
        rw [genL_def, genAvg_true]; congr 1; funext k
        simp_rw [Finset.mul_sum, div_eq_mul_inv]; exact Finset.sum_comm)).weaken
      (b0' := adamConstL p M₁ M₂ R ε_out β) (b1' := adamConstDerL p M₁ M₂ M₃ R ε_out β D₁)
      (le_of_eq (by rw [adamConstL_def]; rfl)) (le_of_eq (by rw [adamConstDerL_def]; rfl))
  let c1LBar n hn j : C1Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
      (fun t ↦ genLBar E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
    (C1Bound.avgConst true hc.hβ n _ (fun k ↦ c1InnerOf hc hsub (hODE m hm) hD₁.le hv1 k n hn j)
      hC9 hC13 (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).congr
      (fun t _ ↦ by rw [genLBar_def, genAvg_true]; simp_rw [div_eq_mul_inv])
  let c1Huge1 := (((c1M m j).mul (((c1P m hm j).smul 2).add (c1PBar m hm j))).mul
    ((c1RεSqR m hm j).smul (1 / 2))).weaken
    (b0' := M₁ * (2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out) *
      ((1 / 2) * ((R + ε_out)⁻¹ ^ 2 * R⁻¹))) (b1' := constC17 p M₁ M₂ M₃ R ε_out ρ D₁)
    (le_of_eq (by
      dsimp [C1Bound.mul, C1Bound.smul, C1Bound.add, C1Bound.weaken, c1M, c1P, c1PBar, c1RεSqR,
        c1GenM, C1Bound.congr, C1Bound.avgConst]; rw [abs_of_pos two_pos, abs_of_pos one_half_pos]))
    (le_of_eq (by
      dsimp [C1Bound.mul, C1Bound.smul, C1Bound.add, C1Bound.weaken, c1M, c1P, c1PBar, c1RεSqR,
        c1GenM, C1Bound.congr, C1Bound.avgConst]
      rw [constC17_def, abs_of_pos two_pos, abs_of_pos one_half_pos]
      field_simp [hR.ne', hRε.ne']; ring))
  let c1Huge2 := ((((c1L m hm j).smul 2).add (c1LBar m hm j)).mul
    ((c1RεInv m hm j).smul (1 / 2))).weaken
    (b0' := (2 * adamConstL p M₁ M₂ R ε_out β + constC9 p M₁ M₂ R ε_out) *
      ((1 / 2) * (R + ε_out)⁻¹)) (b1' := adamConstC18 p M₁ M₂ M₃ R ε_out β D₁)
    (le_of_eq (by
      dsimp [C1Bound.mul, C1Bound.smul, C1Bound.add, C1Bound.weaken, c1L, c1LBar, c1RεInv,
        c1RεInvOf, C1Bound.inv, C1Bound.congr, C1Bound.avgConst]
      rw [abs_of_pos two_pos, abs_of_pos one_half_pos]))
    (le_of_eq (by
      dsimp [C1Bound.mul, C1Bound.smul, C1Bound.add, C1Bound.weaken, c1L, c1LBar, c1RεInv,
        c1RεInvOf, C1Bound.inv, C1Bound.add, C1Bound.const, c1GenR, C1Bound.congr, C1Bound.avgConst]
      rw [adamConstC18_def, constC18_def, adamConstL_def, adamConstDerL_def, constC9_def,
        constC13_def, constC12_def, abs_of_pos two_pos, abs_of_pos one_half_pos]
      field_simp [hRε.ne', h1β.ne']; ring))
  let raw := ((c1M m j).mul (c1RεInv m hm j)).neg.add ((c1Huge1.sub c1Huge2).smul h)
  have hb_le : raw.b1 ≤ adamConstD2 p M₁ M₂ M₃ R ε_out β ρ T := by
    have h1pβ : 0 < 1 + β := by linarith [hc.hβ.1]
    have hρ0 : 0 ≤ ρ := hc.hρ.1.le
    have hC5 : 0 ≤ constC5 p M₁ M₂ R ε_out ρ := constC5_nonneg p hM₂ hR hc.hε_out hρIco
    have hC6 : 0 ≤ constC6 p M₁ M₂ R ε_out := by rw [constC6_def]; positivity
    have hC10 : 0 ≤ constC10 p M₁ M₂ R ε_out ρ D₁ := by rw [constC10_def]; positivity
    have hC14 : 0 ≤ constC14 p M₁ M₂ M₃ R ε_out ρ D₁ := by
      rw [constC14_def, constC13_def, constC12_def, constC11_def]; positivity
    have hC15 : 0 ≤ constC15 p M₁ M₂ M₃ R ε_out D₁ := by rw [constC15_def, constC11_def]; positivity
    have hC16 : 0 ≤ constC16 p M₁ M₂ R ε_out D₁ := by rw [constC16_def, constC11_def]; positivity
    have hC170 : 0 ≤ constC17 p M₁ M₂ M₃ R ε_out ρ D₁ := by rw [constC17_def]; positivity
    have hC180 : 0 ≤ adamConstC18 p M₁ M₂ M₃ R ε_out β D₁ := by
      rw [adamConstC18_def, constC18_def, constC11_def]; positivity
    dsimp [raw, C1Bound.add, C1Bound.neg, C1Bound.smul, C1Bound.sub, C1Bound.mul, c1M, c1GenM,
      C1Bound.congr, C1Bound.avgConst, c1RεInv, c1RεInvOf, C1Bound.inv, C1Bound.add, C1Bound.const,
      c1GenR, c1Huge1, c1Huge2, C1Bound.weaken]
    rw [add_zero, abs_of_pos hc.hh.1]
    have hle0 : (p : ℝ) * M₂ * D₁ * (R + ε_out)⁻¹ + M₁ * (constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2) =
        constC7 p M₂ D₁ / (R + ε_out) + M₁ * constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2 := by
      rw [constC7_def]; ring
    rw [hle0, adamConstD2_def]; dsimp only; gcongr; exact hc.hh.2
  (raw.congr (fun t _ ↦ by
    rw [genODEVec_ofLp_apply]; simp only [div_eq_mul_inv, pow_two, mul_inv]; ring)).weaken
    le_rfl hb_le

private noncomputable def c2P1Of (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ}
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂) (k : ℕ) (j : Fin p) :
    C2Bound s (fun t ↦ partial1 (E k) j (θ_tilde t)) :=
  (c2Comp hθ1 hθ2 hv1 hv2 ((contDiff_partial1 (hc.smooth.contDiff k) j).of_le (by norm_cast))
      hc.smooth.m2_pos.le hc.smooth.m3_pos.le (hc.smooth.bound_partial1 k j)
      (fun i θ ↦ by rw [← partial2_def]; exact hc.smooth.bound_partial2 k i j θ)
      (fun i r θ ↦ by
        rw [coordDeriv_partial1_eq, ← partial3_def]
        exact hc.smooth.bound_partial3 k i j r θ)).weaken
    (b0' := M₁) (b1' := constC7 p M₂ D₁) (b2' := constC19 p M₂ M₃ D₁ D₂)
    le_rfl (le_of_eq (by rw [constC7_def]; rfl)) (le_of_eq (by rw [constC19_def]; rfl))
private noncomputable def c2RInvOf (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    {D₁ D₂ : ℝ} (n : ℕ) (hn : n ≤ N) (j : Fin p)
    (cR : C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)))
    (hcR1 : cR.d1.b1 = constC11 p M₁ M₂ R D₁) (hcR2 : cR.b2 = constC20 p M₁ M₂ M₃ R D₁ D₂) :
    C2Bound s (fun t ↦ (genR E normR ρ ε_in n j (θ_tilde t))⁻¹) :=
  (cR.inv hc.hR (fun t ht ↦ hc.r_lower n hn j t (hs ht))).weaken
    (b0' := R⁻¹) (b1' := constC11 p M₁ M₂ R D₁ / R ^ 2) (b2' := constC22 p M₁ M₂ M₃ R D₁ D₂)
    le_rfl (le_of_eq (by dsimp [C2Bound.inv, C1Bound.inv]; rw [hcR1]))
    (le_of_eq (by rw [constC22_def]; dsimp [C2Bound.inv, C1Bound.inv]; rw [hcR1, hcR2]))
private noncomputable def c2RεInvOf
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    {D₁ D₂ : ℝ} (n : ℕ) (hn : n ≤ N) (j : Fin p)
    (cR : C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)))
    (hcR1 : cR.d1.b1 = constC11 p M₁ M₂ R D₁) (hcR2 : cR.b2 = constC20 p M₁ M₂ M₃ R D₁ D₂) :
    C2Bound s (fun t ↦ (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹) :=
  ((cR.add (C2Bound.const _ ε_out)).inv (by linarith [hc.hR, hc.hε_out])
    (fun t ht ↦ by linarith [hc.r_lower n hn j t (hs ht)])).weaken
    (b0' := (R + ε_out)⁻¹) (b1' := constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2)
    (b2' := 2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε_out) ^ 3 +
      constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε_out) ^ 2) le_rfl
    (le_of_eq (by dsimp [C2Bound.inv, C2Bound.add, C2Bound.const, C1Bound.inv, C1Bound.add,
      C1Bound.const]; rw [hcR1, add_zero]))
    (le_of_eq (by dsimp [C2Bound.inv, C2Bound.add, C2Bound.const, C1Bound.inv, C1Bound.add,
      C1Bound.const]; simp only [hcR1, hcR2, add_zero]))
private noncomputable def c2RεSqInvOf
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    {n : ℕ} {j : Fin p} {D₁ D₂ : ℝ}
    (a : C2Bound s (fun t ↦ (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹))
    (ha0 : a.d1.b0 = (R + ε_out)⁻¹) (ha1 : a.d1.b1 = constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2)
    (ha2 : a.b2 = 2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε_out) ^ 3 +
      constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε_out) ^ 2) :
    C2Bound s (fun t ↦ (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹ *
      (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹) :=
  have hRε : 0 < R + ε_out := by linarith [hc.hR, hc.hε_out]
  (a.mul a).weaken (b0' := (R + ε_out)⁻¹ ^ 2) (b1' := 2 * constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 3)
    (b2' := constC21 p M₁ M₂ M₃ R ε_out D₁ D₂)
    (le_of_eq (by dsimp [C2Bound.mul, C1Bound.mul]; rw [ha0]; ring))
    (le_of_eq (by dsimp [C2Bound.mul, C1Bound.mul]; rw [ha0, ha1]; field_simp [hRε.ne']; ring))
    (le_of_eq (by
      dsimp [C2Bound.mul, C1Bound.mul]
      rw [ha0, ha1, ha2, constC21_def]; field_simp [hRε.ne']; ring))
private noncomputable def c2RεSqInvRInvOf
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    {D₁ D₂ : ℝ} (n : ℕ) (hn : n ≤ N) (j : Fin p)
    (cR : C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)))
    (hcR1 : cR.d1.b1 = constC11 p M₁ M₂ R D₁) (hcR2 : cR.b2 = constC20 p M₁ M₂ M₃ R D₁ D₂) :
    C2Bound s (fun t ↦ ((genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹ *
      (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹) * (genR E normR ρ ε_in n j (θ_tilde t))⁻¹) :=
  have hRε : 0 < R + ε_out := by linarith [hc.hR, hc.hε_out]
  let sq := c2RεSqInvOf hc (c2RεInvOf hc hs n hn j cR hcR1 hcR2) rfl rfl rfl
  (sq.mul (c2RInvOf hc hs n hn j cR hcR1 hcR2)).weaken (b0' := (R + ε_out)⁻¹ ^ 2 * R⁻¹)
    (b1' := constC16 p M₁ M₂ R ε_out D₁) (b2' := constC23 p M₁ M₂ M₃ R ε_out D₁ D₂) le_rfl
    (le_of_eq (by dsimp [sq, c2RεSqInvOf, c2RInvOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken,
      C1Bound.weaken]; rw [constC16_def]; field_simp [hc.hR.ne', hRε.ne']))
    (le_of_eq (by dsimp [sq, c2RεSqInvOf, c2RInvOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken,
      C1Bound.weaken]; rw [constC23_def]; field_simp [hc.hR.ne', hRε.ne']; ring))
private noncomputable def c2GenM (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂) (n : ℕ) (j : Fin p) :
    C2Bound s (fun t ↦ genM E β n j (θ_tilde t)) :=
  have hM₁ := hc.smooth.m1_pos.le; have hM₂ := hc.smooth.m2_pos.le; have hM₃ := hc.smooth.m3_pos.le
  (C2Bound.avgConst true hc.hβ n (fun k t ↦ partial1 (E k) j (θ_tilde t))
    (fun k ↦ c2P1Of hc hθ1 hθ2 hv1 hv2 k j) hM₁ (by rw [constC7_def]; positivity)
    (by rw [constC19_def]; positivity)
    (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).congr
    (fun _ _ ↦ by rw [genM_def, genAvg_true])
private noncomputable def c2InnerOf
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂)
    (cR : ∀ n ≤ N, ∀ j, C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)))
    (hcR1 : ∀ n (hn : n ≤ N) j, (cR n hn j).d1.b1 = constC11 p M₁ M₂ R D₁)
    (hcR2 : ∀ n (hn : n ≤ N) j, (cR n hn j).b2 = constC20 p M₁ M₂ M₃ R D₁ D₂)
    (k l : ℕ) (hl : l ≤ N) (j : Fin p) :
    C2Bound s (fun t ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹)) :=
  (C2Bound.sum Finset.univ
    (fun i t ↦ partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹))
    (fun i _ ↦ (c2Comp hθ1 hθ2 hv1 hv2 (contDiff_partial2 (hc.smooth.contDiff k) i j)
        hc.smooth.m3_pos.le hc.smooth.m4_pos.le (hc.smooth.bound_partial2 k i j)
        (fun u θ ↦ by rw [← partial3_def]; exact hc.smooth.bound_partial3 k i j u θ)
        (fun u r θ ↦ by
          rw [coordDeriv_partial2_eq, ← partial4_def]
          exact hc.smooth.bound_partial4 k i j u r θ)).mul
      ((c2GenM hc hθ1 hθ2 hD₁ hD₂ hv1 hv2 l i).mul
        (c2RεInvOf hc hs l hl i (cR l hl i) (hcR1 l hl i) (hcR2 l hl i))))).weaken
    (b0' := constC9 p M₁ M₂ R ε_out) (b1' := constC13 p M₁ M₂ M₃ R ε_out D₁)
    (b2' := constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂)
    (le_of_eq (by
      rw [constC9_def]; dsimp [c2Comp, c2GenM, c2RεInvOf, C2Bound.sum, C2Bound.mul, C1Bound.sum,
        C1Bound.mul, C2Bound.weaken, C1Bound.weaken, C2Bound.congr, C1Bound.congr,
        C2Bound.avgConst, C1Bound.avgConst, c1Comp, C2Bound.inv, C2Bound.add, C2Bound.const,
        C1Bound.inv, C1Bound.add, C1Bound.const]
      simp only [Finset.sum_const, Finset.card_attach, Finset.card_fin, nsmul_eq_mul]; ring))
    (le_of_eq (by
      dsimp [c2Comp, c2GenM, c2RεInvOf, C2Bound.sum, C2Bound.mul, C1Bound.sum, C1Bound.mul,
        C2Bound.weaken, C1Bound.weaken, C2Bound.congr, C1Bound.congr, C2Bound.avgConst,
        C1Bound.avgConst, c1Comp, C2Bound.inv, C2Bound.add, C2Bound.const, C1Bound.inv,
        C1Bound.add, C1Bound.const]
      rw [constC13_def, constC12_def, constC7_def]
      simp only [Finset.sum_const, Finset.card_attach, Finset.card_fin, nsmul_eq_mul]; ring))
    (le_of_eq (by
      dsimp [c2Comp, c2GenM, c2RεInvOf, C2Bound.sum, C2Bound.mul, C1Bound.sum, C1Bound.mul,
        C2Bound.weaken, C1Bound.weaken, C2Bound.congr, C1Bound.congr, C2Bound.avgConst,
        C1Bound.avgConst, c1Comp, C2Bound.inv, C2Bound.add, C2Bound.const, C1Bound.inv,
        C1Bound.add, C1Bound.const, C2Bound.d2]
      rw [constC24_def, constC19_def, constC7_def]
      simp only [Finset.sum_const, Finset.card_attach, Finset.card_fin, nsmul_eq_mul]; ring))
private noncomputable def c2PSumOf
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂)
    (cR : ∀ n ≤ N, ∀ j, C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)))
    (hcR1 : ∀ n (hn : n ≤ N) j, (cR n hn j).d1.b1 = constC11 p M₁ M₂ R D₁)
    (hcR2 : ∀ n (hn : n ≤ N) j, (cR n hn j).b2 = constC20 p M₁ M₂ M₃ R D₁ D₂)
    (k n : ℕ) (hn : n ≤ N) (j : Fin p) :
    C2Bound s (fun t ↦ ∑ l ∈ Finset.Ico k n, ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹)) :=
  (C2Bound.sum (Finset.Ico k n) (fun l t ↦ ∑ i : Fin p, partial2 (E k) i j (θ_tilde t) *
      (genM E β l i (θ_tilde t) * (genR E normR ρ ε_in l i (θ_tilde t) + ε_out)⁻¹))
    (fun l hl ↦ c2InnerOf hc hs hθ1 hθ2 hD₁ hD₂ hv1 hv2 cR hcR1 hcR2 k l
      ((Finset.mem_Ico.mp hl).2.le.trans hn) j)).weaken
    (b0' := ((n - k : ℕ) : ℝ) * constC9 p M₁ M₂ R ε_out)
    (b1' := ((n - k : ℕ) : ℝ) * constC13 p M₁ M₂ M₃ R ε_out D₁)
    (b2' := ((n - k : ℕ) : ℝ) * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂)
    (le_of_eq (by
      dsimp [C2Bound.sum, C1Bound.sum, c2InnerOf, C2Bound.weaken, C1Bound.weaken]; simp))
    (le_of_eq (by
      dsimp [C2Bound.sum, C1Bound.sum, c2InnerOf, C2Bound.weaken, C1Bound.weaken]; simp))
    (le_of_eq (by
      dsimp [C2Bound.sum, C1Bound.sum, c2InnerOf, C2Bound.weaken, C1Bound.weaken]; simp))
private noncomputable def c2POf (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂)
    (cR : ∀ n ≤ N, ∀ j, C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)))
    (hcR1 : ∀ n (hn : n ≤ N) j, (cR n hn j).d1.b1 = constC11 p M₁ M₂ R D₁)
    (hcR2 : ∀ n (hn : n ≤ N) j, (cR n hn j).b2 = constC20 p M₁ M₂ M₃ R D₁ D₂)
    (hC7 : 0 ≤ constC7 p M₂ D₁) (hC9 : 0 ≤ constC9 p M₁ M₂ R ε_out)
    (hC13 : 0 ≤ constC13 p M₁ M₂ M₃ R ε_out D₁) (hC19 : 0 ≤ constC19 p M₂ M₃ D₁ D₂)
    (hC24 : 0 ≤ constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂) (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    C2Bound s (fun t ↦ genP E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
  have hM₁ := hc.smooth.m1_pos.le
  let b0p := M₁ * constC9 p M₁ M₂ R ε_out
  let b1p := constC7 p M₂ D₁ * constC9 p M₁ M₂ R ε_out + M₁ * constC13 p M₁ M₂ M₃ R ε_out D₁
  let b2p := constC19 p M₂ M₃ D₁ D₂ * constC9 p M₁ M₂ R ε_out +
    2 * (constC7 p M₂ D₁ * constC13 p M₁ M₂ M₃ R ε_out D₁) +
    M₁ * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂
  ((C2Bound.avgLag normR ⟨hc.hρ.1.le, hc.hρ.2⟩ n _
    (fun k ↦ (c2P1Of hc hθ1 hθ2 hv1 hv2 k j).mul
      (c2PSumOf hc hs hθ1 hθ2 hD₁ hD₂ hv1 hv2 cR hcR1 hcR2 k n hn j))
    (b0 := b0p) (b1 := b1p) (b2 := b2p) (by positivity) (by positivity) (by positivity)
    (fun _ _ ↦ le_of_eq (by dsimp [c2P1Of, c2PSumOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken,
      C1Bound.weaken, b0p]; ring))
    (fun _ _ ↦ le_of_eq (by dsimp [c2P1Of, c2PSumOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken,
      C1Bound.weaken, b1p]; ring))
    (fun _ _ ↦ le_of_eq (by dsimp [c2P1Of, c2PSumOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken,
      C1Bound.weaken, b2p]; ring))).congr
    (fun t _ ↦ by
      rw [genP_def]; congr 1; funext k; congr 1
      simp_rw [Finset.mul_sum, div_eq_mul_inv]; exact Finset.sum_comm)).weaken
    (b0' := constC5 p M₁ M₂ R ε_out ρ)
    (b1' := constC10 p M₁ M₂ R ε_out ρ D₁ + constC14 p M₁ M₂ M₃ R ε_out ρ D₁)
    (b2' := b2p * (ρ / (1 - ρ)))
    (le_of_eq (by dsimp [C2Bound.congr, C2Bound.avgLag, C1Bound.congr, C1Bound.avgLag, b0p]
                  rw [constC5_def, constC9_def]; ring))
    (le_of_eq (by dsimp [C2Bound.congr, C2Bound.avgLag, C1Bound.congr, C1Bound.avgLag, b1p]
                  rw [constC10_def, constC14_def, constC7_def, constC9_def]; ring)) le_rfl
private noncomputable def c2PBarOf
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hs : s ⊆ Icc (0 : ℝ) (((N + 1 : ℕ) : ℝ) * h))
    (hθ1 : ∀ t ∈ s, HasDerivWithinAt θ_tilde (v1 t) s t)
    (hθ2 : ∀ t ∈ s, HasDerivWithinAt v1 (v2 t) s t) {D₁ D₂ : ℝ} (hD₁ : 0 ≤ D₁) (hD₂ : 0 ≤ D₂)
    (hv1 : ∀ t ∈ s, ∀ i : Fin p, |(v1 t).ofLp i| ≤ D₁)
    (hv2 : ∀ t ∈ s, ∀ i : Fin p, |(v2 t).ofLp i| ≤ D₂)
    (cR : ∀ n ≤ N, ∀ j, C2Bound s (fun t ↦ genR E normR ρ ε_in n j (θ_tilde t)))
    (hcR1 : ∀ n (hn : n ≤ N) j, (cR n hn j).d1.b1 = constC11 p M₁ M₂ R D₁)
    (hcR2 : ∀ n (hn : n ≤ N) j, (cR n hn j).b2 = constC20 p M₁ M₂ M₃ R D₁ D₂)
    (hC7 : 0 ≤ constC7 p M₂ D₁) (hC9 : 0 ≤ constC9 p M₁ M₂ R ε_out)
    (hC13 : 0 ≤ constC13 p M₁ M₂ M₃ R ε_out D₁) (hC19 : 0 ≤ constC19 p M₂ M₃ D₁ D₂)
    (hC24 : 0 ≤ constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂) (n : ℕ) (hn : n ≤ N) (j : Fin p) :
    C2Bound s (fun t ↦ genPBar E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
  have hM₁ := hc.smooth.m1_pos.le
  let b0p := M₁ * constC9 p M₁ M₂ R ε_out
  let b1p := constC7 p M₂ D₁ * constC9 p M₁ M₂ R ε_out + M₁ * constC13 p M₁ M₂ M₃ R ε_out D₁
  let b2p := constC19 p M₂ M₃ D₁ D₂ * constC9 p M₁ M₂ R ε_out +
    2 * (constC7 p M₂ D₁ * constC13 p M₁ M₂ M₃ R ε_out D₁) +
    M₁ * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂
  ((C2Bound.avgConst normR ⟨hc.hρ.1.le, hc.hρ.2⟩ n _
    (fun k ↦ (c2P1Of hc hθ1 hθ2 hv1 hv2 k j).mul
      (c2InnerOf hc hs hθ1 hθ2 hD₁ hD₂ hv1 hv2 cR hcR1 hcR2 k n hn j))
    (b0 := b0p) (b1 := b1p) (b2 := b2p) (by positivity) (by positivity) (by positivity)
    (fun _ _ ↦ le_of_eq (by
      dsimp [c2P1Of, c2InnerOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken, C1Bound.weaken, b0p]))
    (fun _ _ ↦ le_of_eq (by
      dsimp [c2P1Of, c2InnerOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken, C1Bound.weaken, b1p]))
    (fun _ _ ↦ le_of_eq (by dsimp [c2P1Of, c2InnerOf, C2Bound.mul, C1Bound.mul, C2Bound.weaken,
      C1Bound.weaken, b2p]))).congr
    (fun t _ ↦ by rw [genPBar_def]; simp_rw [div_eq_mul_inv])).weaken
    (b0' := constC6 p M₁ M₂ R ε_out) (b1' := constC15 p M₁ M₂ M₃ R ε_out D₁) (b2' := b2p)
    (le_of_eq (by dsimp [C2Bound.congr, C2Bound.avgConst, C1Bound.congr, C1Bound.avgConst, b0p]
                  rw [constC6_def, constC9_def]; ring))
    (le_of_eq (by dsimp [C2Bound.congr, C2Bound.avgConst, C1Bound.congr, C1Bound.avgConst, b1p]
                  rw [constC15_def, constC13_def, constC12_def, constC9_def, constC7_def]; ring))
    le_rfl
private noncomputable def c2Huge1Of
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    {n : ℕ} {j : Fin p} {D₁ D₂ : ℝ}
    (cM : C2Bound s (fun t ↦ genM E β n j (θ_tilde t)))
    (cP : C2Bound s (fun t ↦ genP E normR β ρ ε_in ε_out n j (θ_tilde t)))
    (cPB : C2Bound s (fun t ↦ genPBar E normR β ρ ε_in ε_out n j (θ_tilde t)))
    (cR3 : C2Bound s (fun t ↦ ((genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹ *
      (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹) * (genR E normR ρ ε_in n j (θ_tilde t))⁻¹))
    (hM0 : cM.d1.b0 = M₁) (hM1 : cM.d1.b1 = constC7 p M₂ D₁) (hM2 : cM.b2 = constC19 p M₂ M₃ D₁ D₂)
    (hP0 : cP.d1.b0 = constC5 p M₁ M₂ R ε_out ρ)
    (hP1 : cP.d1.b1 = constC10 p M₁ M₂ R ε_out ρ D₁ + constC14 p M₁ M₂ M₃ R ε_out ρ D₁)
    (hP2 : cP.b2 = (constC19 p M₂ M₃ D₁ D₂ * constC9 p M₁ M₂ R ε_out +
      2 * (constC7 p M₂ D₁ * constC13 p M₁ M₂ M₃ R ε_out D₁) +
      M₁ * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂) * (ρ / (1 - ρ)))
    (hPB0 : cPB.d1.b0 = constC6 p M₁ M₂ R ε_out) (hPB1 : cPB.d1.b1 = constC15 p M₁ M₂ M₃ R ε_out D₁)
    (hPB2 : cPB.b2 = constC19 p M₂ M₃ D₁ D₂ * constC9 p M₁ M₂ R ε_out +
      2 * (constC7 p M₂ D₁ * constC13 p M₁ M₂ M₃ R ε_out D₁) +
      M₁ * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂)
    (hR0 : cR3.d1.b0 = (R + ε_out)⁻¹ ^ 2 * R⁻¹) (hR1 : cR3.d1.b1 = constC16 p M₁ M₂ R ε_out D₁)
    (hR2 : cR3.b2 = constC23 p M₁ M₂ M₃ R ε_out D₁ D₂) :=
  have hRε : 0 < R + ε_out := by linarith [hc.hR, hc.hε_out]
  let C₇ := constC7 p M₂ D₁; let C₉ := constC9 p M₁ M₂ R ε_out
  let C₁₃ := constC13 p M₁ M₂ M₃ R ε_out D₁; let C₁₆ := constC16 p M₁ M₂ R ε_out D₁
  let C₁₉ := constC19 p M₂ M₃ D₁ D₂; let C₂₃ := constC23 p M₁ M₂ M₃ R ε_out D₁ D₂
  let C₂₄ := constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂
  let pB0 := 2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out
  let pB1 := 2 * (constC10 p M₁ M₂ R ε_out ρ D₁ + constC14 p M₁ M₂ M₃ R ε_out ρ D₁) +
    constC15 p M₁ M₂ M₃ R ε_out D₁
  let pBar2 := C₁₉ * C₉ + 2 * C₇ * C₁₃ + M₁ * C₂₄; let pB2 := 2 * (pBar2 * (ρ / (1 - ρ))) + pBar2
  ((cM.mul ((cP.smul 2).add cPB)).mul (cR3.smul (1 / 2))).weaken
    (b0' := M₁ * pB0 * ((1 / 2) * ((R + ε_out)⁻¹ ^ 2 * R⁻¹)))
    (b1' := constC17 p M₁ M₂ M₃ R ε_out ρ D₁)
    (b2' := (1 / 2) * ((C₁₉ * pB0 + 2 * C₇ * pB1 + M₁ * pB2) * (1 / ((R + ε_out) ^ 2 * R)) +
      2 * (C₇ * pB0 + M₁ * pB1) * C₁₆ + (M₁ * pB0) * C₂₃))
    (le_of_eq (by dsimp [C2Bound.mul, C2Bound.smul, C2Bound.add, C1Bound.mul, C1Bound.smul,
      C1Bound.add]; rw [hM0, hP0, hPB0, hR0, abs_of_pos two_pos, abs_of_pos one_half_pos]))
    (le_of_eq (by
      dsimp [C2Bound.mul, C2Bound.smul, C2Bound.add, C1Bound.mul, C1Bound.smul, C1Bound.add]
      rw [hM0, hM1, hP0, hP1, hPB0, hPB1, hR0, hR1, constC17_def, constC7_def,
        abs_of_pos two_pos, abs_of_pos one_half_pos]; field_simp [hc.hR.ne', hRε.ne']))
    (le_of_eq (by
      dsimp [C2Bound.mul, C2Bound.smul, C2Bound.add, C1Bound.mul, C1Bound.smul, C1Bound.add]
      rw [hM0, hM1, hM2, hP0, hP1, hP2, hPB0, hPB1, hPB2, hR0, hR1, hR2,
        abs_of_pos two_pos, abs_of_pos one_half_pos]; field_simp [hc.hR.ne', hRε.ne']; ring))
private noncomputable def c2Huge2Of
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    {n : ℕ} {j : Fin p} {D₁ D₂ : ℝ}
    (cL : C2Bound s (fun t ↦ genL E normR β ρ ε_in ε_out n j (θ_tilde t)))
    (cLB : C2Bound s (fun t ↦ genLBar E normR β ρ ε_in ε_out n j (θ_tilde t)))
    (cRε : C2Bound s (fun t ↦ (genR E normR ρ ε_in n j (θ_tilde t) + ε_out)⁻¹))
    (hcL0 : cL.d1.b0 = adamConstL p M₁ M₂ R ε_out β)
    (hcL1 : cL.d1.b1 = adamConstDerL p M₁ M₂ M₃ R ε_out β D₁)
    (hcL2 : cL.b2 = constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂ * (β / (1 - β)))
    (hcLB0 : cLB.d1.b0 = constC9 p M₁ M₂ R ε_out)
    (hcLB1 : cLB.d1.b1 = constC13 p M₁ M₂ M₃ R ε_out D₁)
    (hcLB2 : cLB.b2 = constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂)
    (hcR0 : cRε.d1.b0 = (R + ε_out)⁻¹) (hcR1 : cRε.d1.b1 = constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2)
    (hcR2 : cRε.b2 = 2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε_out) ^ 3 +
      constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε_out) ^ 2) :=
  have hRε : 0 < R + ε_out := by linarith [hc.hR, hc.hε_out]
  have h1β : 0 < 1 - β := sub_pos.mpr hc.hβ.2; let βf := (1 + β) / (1 - β)
  (((cL.smul 2).add cLB).mul (cRε.smul (1 / 2))).weaken
    (b0' := (2 * adamConstL p M₁ M₂ R ε_out β + constC9 p M₁ M₂ R ε_out) *
      ((1 / 2) * (R + ε_out)⁻¹))
    (b1' := adamConstC18 p M₁ M₂ M₃ R ε_out β D₁)
    (b2' := (1 / 2) * ((βf * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂) / (R + ε_out) +
      2 * (βf * constC13 p M₁ M₂ M₃ R ε_out D₁) * (constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2) +
      (βf * constC9 p M₁ M₂ R ε_out) * (2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε_out) ^ 3 +
        constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε_out) ^ 2)))
    (le_of_eq (by
      dsimp [C2Bound.mul, C2Bound.smul, C2Bound.add, C1Bound.mul, C1Bound.smul, C1Bound.add]
      rw [hcL0, hcLB0, hcR0, abs_of_pos two_pos, abs_of_pos one_half_pos]))
    (le_of_eq (by
      dsimp [C2Bound.mul, C2Bound.smul, C2Bound.add, C1Bound.mul, C1Bound.smul, C1Bound.add]
      rw [hcL0, hcL1, hcLB0, hcLB1, hcR0, hcR1, adamConstC18_def, constC18_def, adamConstL_def,
        adamConstDerL_def, constC9_def, constC13_def, constC12_def, abs_of_pos two_pos,
        abs_of_pos one_half_pos]; field_simp [hRε.ne', h1β.ne']; ring))
    (le_of_eq (by
      dsimp [C2Bound.mul, C2Bound.smul, C2Bound.add, C1Bound.mul, C1Bound.smul, C1Bound.add]
      rw [hcL0, hcL1, hcL2, hcLB0, hcLB1, hcLB2, hcR0, hcR1, hcR2, adamConstL_def,
        adamConstDerL_def, abs_of_pos two_pos, abs_of_pos one_half_pos]
      dsimp only [βf]; field_simp [hRε.ne', h1β.ne']; ring))
private lemma gen_stepCalculusSummary
    (hc : GenCtx E normR β ρ ε_in ε_out T h M₁ M₂ M₃ M₄ R N θ_tilde)
    (hODE : ∀ m ≤ N, ∀ (t : ℝ), t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h) →
      HasDerivWithinAt θ_tilde (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t))
        (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t) :
    StepCalculusSummary E (genR E normR ρ ε_in) (genM E β)
      (genP E normR β ρ ε_in ε_out) (genPBar E normR β ρ ε_in ε_out)
      (genL E normR β ρ ε_in ε_out) (genLBar E normR β ρ ε_in ε_out)
      (genMDeriv E β) (genRDeriv E normR ρ ε_in) (genMainQuotDeriv E normR β ρ ε_in ε_out)
      (genODEVec E normR β ρ ε_in ε_out h) M₁ M₂ M₃ M₄ R ε_out β ρ T h
      (adamConstD1 p M₁ M₂ R ε_out β ρ T) (adamConstD2 p M₁ M₂ M₃ R ε_out β ρ T)
      (adamConstD3 p M₁ M₂ M₃ M₄ R ε_out β ρ T) N θ_tilde := by
  have hM₁ := hc.smooth.m1_pos.le; have hM₂ := hc.smooth.m2_pos.le
  have hM₃ := hc.smooth.m3_pos.le; have hM₄ := hc.smooth.m4_pos.le
  have hR := hc.hR; have hRε : 0 < R + ε_out := by linarith [hc.hε_out]
  have h1ρ : 0 < 1 - ρ := sub_pos.mpr hc.hρ.2; have h1β : 0 < 1 - β := sub_pos.mpr hc.hβ.2
  have h1pβ : 0 < 1 + β := by linarith [hc.hβ.1]
  have hρ0 : 0 ≤ ρ := hc.hρ.1.le
  let D₁ := adamConstD1 p M₁ M₂ R ε_out β ρ T; let D₂ := adamConstD2 p M₁ M₂ M₃ R ε_out β ρ T
  have hD₁ := adamConstD1_pos p hc.smooth.m1_pos hM₂ hR hc.hε_out hc.hβ hc.hρ hc.hT.le
  have hD₂ := adamConstD2_nonneg p hc.smooth.m1_pos hM₂ hM₃ hR hc.hε_out hc.hβ hc.hρ hc.hT.le
  let hv1 (m : ℕ) (hm : m ≤ N) : ∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      ∀ i : Fin p, |(genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t)).ofLp i| ≤ D₁ :=
    fun t ht i ↦ gen_abs_odeVec_le hc.smooth hc.hβ hc.hρ hc.hε_out hc.hh hR m i (θ_tilde t)
      (fun l hl i' ↦ hc.r_lower l (hl.trans hm) i' t (stepIcc_subset_horizon hc.hh.1 hm ht))
  let v2 (m : ℕ) (hm : m ≤ N) (t : ℝ) : ParamSpace p :=
    WithLp.toLp 2 fun j ↦ (genC1ODE hc hODE m hm j).f1 t
  have hv2_deriv : ∀ (m : ℕ) (hm : m ≤ N), ∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      HasDerivWithinAt (fun τ ↦ genODEVec E normR β ρ ε_in ε_out h m (θ_tilde τ))
        (v2 m hm t) (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h)) t := fun m hm t ht ↦
    hasDerivWithinAt_paramSpace_of_coords fun j ↦ by
      simpa [v2] using (genC1ODE hc hODE m hm j).hd1 t ht
  have hv2_bound : ∀ (m : ℕ) (hm : m ≤ N), ∀ t ∈ Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h),
      ∀ j : Fin p, |(v2 m hm t).ofLp j| ≤ D₂ := fun m hm t ht j ↦ by
    have hb := (genC1ODE hc hODE m hm j).hb1 t ht
    have hbe : (genC1ODE hc hODE m hm j).b1 = D₂ := by dsimp only [genC1ODE, C1Bound.weaken]
    simpa [v2, hbe] using hb
  have hC7 : 0 ≤ constC7 p M₂ D₁ := by rw [constC7_def]; positivity
  have hC9 : 0 ≤ constC9 p M₁ M₂ R ε_out := by rw [constC9_def]; positivity
  have hC11 : 0 ≤ constC11 p M₁ M₂ R D₁ := by rw [constC11_def]; positivity
  have hC13 : 0 ≤ constC13 p M₁ M₂ M₃ R ε_out D₁ := by rw [constC13_def, constC12_def]; positivity
  have hC19 : 0 ≤ constC19 p M₂ M₃ D₁ D₂ := by rw [constC19_def]; positivity
  have hC20 : 0 ≤ constC20 p M₁ M₂ M₃ R D₁ D₂ := by rw [constC20_def]; positivity
  have hC24 : 0 ≤ constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂ := by rw [constC24_def]; positivity
  let c2P1 (m : ℕ) (hm : m ≤ N) (k : ℕ) (j : Fin p) :=
    c2P1Of hc (hODE m hm) (hv2_deriv m hm) (hv1 m hm) (hv2_bound m hm) k j
  let c2M (m : ℕ) (hm : m ≤ N) (n : ℕ) (j : Fin p) :=
    c2GenM hc (hODE m hm) (hv2_deriv m hm) hD₁.le hD₂ (hv1 m hm) (hv2_bound m hm) n j
  let c2R (m : ℕ) (hm : m ≤ N) (n : ℕ) (hn : n ≤ N) (j : Fin p) :=
    c2GenR hc (stepIcc_subset_horizon hc.hh.1 hm) (hODE m hm) (hv2_deriv m hm) hD₁.le hD₂
      (hv1 m hm) (hv2_bound m hm) n hn j
  have hcR1 : ∀ m (hm : m ≤ N) n (hn : n ≤ N) j,
      (c2R m hm n hn j).d1.b1 = constC11 p M₁ M₂ R D₁ := fun _ _ _ _ _ ↦ rfl
  have hcR2 : ∀ m (hm : m ≤ N) n (hn : n ≤ N) j,
      (c2R m hm n hn j).b2 = constC20 p M₁ M₂ M₃ R D₁ D₂ := fun _ _ _ _ _ ↦ rfl
  let c2RInv m hm n hn j := c2RInvOf hc (stepIcc_subset_horizon hc.hh.1 hm) n hn j
    (c2R m hm n hn j) (hcR1 m hm n hn j) (hcR2 m hm n hn j)
  let c2RεInv m hm n hn j := c2RεInvOf hc (stepIcc_subset_horizon hc.hh.1 hm) n hn j
    (c2R m hm n hn j) (hcR1 m hm n hn j) (hcR2 m hm n hn j)
  let c2RεSqInv m hm n hn j :=
    c2RεSqInvOf hc (D₁ := D₁) (D₂ := D₂) (c2RεInv m hm n hn j) rfl rfl rfl
  let c2RεSqInvRInv m hm n hn j := c2RεSqInvRInvOf hc (stepIcc_subset_horizon hc.hh.1 hm) n hn j
    (c2R m hm n hn j) (hcR1 m hm n hn j) (hcR2 m hm n hn j)
  let c2Inner m hm k l hl j := c2InnerOf hc (stepIcc_subset_horizon hc.hh.1 hm) (hODE m hm)
    (hv2_deriv m hm) hD₁.le hD₂ (hv1 m hm) (hv2_bound m hm) (c2R m hm) (hcR1 m hm) (hcR2 m hm)
    k l hl j
  let c2PSum m hm k n hn j := c2PSumOf hc (stepIcc_subset_horizon hc.hh.1 hm) (hODE m hm)
    (hv2_deriv m hm) hD₁.le hD₂ (hv1 m hm) (hv2_bound m hm) (c2R m hm) (hcR1 m hm) (hcR2 m hm)
    k n hn j
  let c2P m hm n hn j := c2POf hc (stepIcc_subset_horizon hc.hh.1 hm) (hODE m hm) (hv2_deriv m hm)
    hD₁.le hD₂ (hv1 m hm) (hv2_bound m hm) (c2R m hm) (hcR1 m hm) (hcR2 m hm)
    hC7 hC9 hC13 hC19 hC24 n hn j
  let c2PBar m hm n hn j := c2PBarOf hc (stepIcc_subset_horizon hc.hh.1 hm) (hODE m hm)
    (hv2_deriv m hm) hD₁.le hD₂ (hv1 m hm) (hv2_bound m hm) (c2R m hm) (hcR1 m hm) (hcR2 m hm)
    hC7 hC9 hC13 hC19 hC24 n hn j
  let c2L (m : ℕ) (hm : m ≤ N) (n : ℕ) (hn : n ≤ N) (j : Fin p) :
      C2Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
        (fun t ↦ genL E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
    ((C2Bound.avgLag true hc.hβ n _ (fun k ↦ c2PSum m hm k n hn j)
      hC9 hC13 hC24 (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).congr (fun t _ ↦ by
        rw [genL_def, genAvg_true]; congr 1; funext k
        simp_rw [Finset.mul_sum, div_eq_mul_inv]; exact Finset.sum_comm)).weaken
      (b0' := adamConstL p M₁ M₂ R ε_out β) (b1' := adamConstDerL p M₁ M₂ M₃ R ε_out β D₁)
      (b2' := constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂ * (β / (1 - β)))
      (le_of_eq (by rw [adamConstL_def]; rfl)) (le_of_eq (by rw [adamConstDerL_def]; rfl)) le_rfl
  let c2LBar (m : ℕ) (hm : m ≤ N) (n : ℕ) (hn : n ≤ N) (j : Fin p) :
      C2Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
        (fun t ↦ genLBar E normR β ρ ε_in ε_out n j (θ_tilde t)) :=
    (C2Bound.avgConst true hc.hβ n _ (fun k ↦ c2Inner m hm k n hn j)
      hC9 hC13 hC24 (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl) (fun _ _ ↦ le_rfl)).congr
      (fun t _ ↦ by rw [genLBar_def, genAvg_true]; simp_rw [div_eq_mul_inv])
  let c2Huge1 m hm n hn j := c2Huge1Of hc (D₁ := D₁) (D₂ := D₂) (c2M m hm n j)
    (c2P m hm n hn j) (c2PBar m hm n hn j) (c2RεSqInvRInv m hm n hn j)
    rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let c2Huge2 m hm n hn j := c2Huge2Of hc (D₁ := D₁) (D₂ := D₂) (c2L m hm n hn j)
    (c2LBar m hm n hn j) (c2RεInv m hm n hn j) rfl rfl rfl rfl rfl rfl rfl rfl rfl
  let c2MainQ m hm n hn j := (c2M m hm n j).mul (c2RεInv m hm n hn j)
  let c2ODE (m : ℕ) (hm : m ≤ N) (j : Fin p) :
      C2Bound (Icc ((m : ℝ) * h) (((m + 1 : ℕ) : ℝ) * h))
        (fun t ↦ (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t)).ofLp j) :=
    ((c2MainQ m hm m hm j).neg.add
      (((c2Huge1 m hm m hm j).sub (c2Huge2 m hm m hm j)).smul h)).congr (fun t _ ↦ by
      rw [genODEVec_ofLp_apply]; simp only [div_eq_mul_inv, pow_two, mul_inv]; ring)
  have hP1f : ∀ m (hm : m ≤ N) k j t, (c2P1 m hm k j).d1.f1 t = ∑ i : Fin p,
      partial2 (E k) i j (θ_tilde t) *
        (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t)).ofLp i := fun m hm k j t ↦ by
    dsimp [c2P1, c2P1Of, C2Bound.weaken, c2Comp, C1Bound.weaken, c1Comp]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [coordDeriv_partial1_eq]
  have hMf : ∀ m (hm : m ≤ N) n j t, (c2M m hm n j).d1.f1 t = genMDeriv E β n j (θ_tilde t)
      (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t)) := fun m hm n j t ↦ by
    rw [genMDeriv_def]
    dsimp [c2M, c2GenM, C2Bound.congr, C2Bound.avgConst, C1Bound.congr, C1Bound.avgConst]
    rw [genAvg_true]; exact congrArg (expAvg β n) (funext fun k ↦ hP1f m hm k j t)
  refine
    { ode_bound := fun m hm j t ht ↦ hv1 m hm t ht j
      ode_residual := fun m hm j t ht ↦ gen_odeVec_residual_le hc.smooth hc.hβ hc.hρ hc.hε_out
        hc.hh.1 hR m j (θ_tilde t)
        (fun l hl i ↦ hc.r_lower l (hl.trans hm) i t (stepIcc_subset_horizon hc.hh.1 hm ht))
      sol_der_first_order := fun k m _ hm j t ht ↦ gen_sol_der_first_order hc.smooth hc.hβ hc.hρ
        hc.hε_out hc.hh.1 hR k m j (θ_tilde t)
        (fun l hl i ↦ hc.r_lower l (hl.trans hm) i t (stepIcc_subset_horizon hc.hh.1 hm ht))
      partial_sum_bound := fun k n _ hn j t ht ↦ gen_abs_partial_sum_le hc.smooth hc.hβ hR
        hc.hε_out k n j (θ_tilde t) (fun l hl i ↦ hc.r_lower l (hl.trans hn) i t ht)
      partial1_deriv := fun m hm k _ j t ht ↦
        ⟨((c2P1 m hm k j).d1.hd1 t ht).congr_deriv (hP1f m hm k j t),
          by rw [← hP1f m hm]; exact (c2P1 m hm k j).d1.hb1 t ht⟩
      M_deriv := fun m hm n _ j t ht ↦
        ⟨((c2M m hm n j).d1.hd1 t ht).congr_deriv (hMf m hm n j t),
          by rw [← hMf m hm]; exact (c2M m hm n j).d1.hb1 t ht⟩
      R_deriv := fun m hm n hn j t ht ↦
        ⟨(c2R m hm n hn j).d1.hd1 t ht, (c2R m hm n hn j).d1.hb1 t ht⟩
      R_inv_deriv := fun m hm n hn j ↦ hasC1On_of (c2RInv m hm n hn j).d1
      R_eps_inv_deriv := fun m hm n hn j ↦ hasC1On_of (c2RεInv m hm n hn j).d1
      R_eps_sq_inv_deriv := fun m hm n hn j ↦
        hasC1On_of ((c2RεSqInv m hm n hn j).d1.congr (fun τ _ ↦ by simp only [pow_two, mul_inv]))
      R_eps_sq_mul_R_inv_deriv := fun m hm n hn j ↦ hasC1On_of
        ((c2RεSqInvRInv m hm n hn j).d1.congr (fun τ _ ↦ by simp only [pow_two, mul_inv]))
      inner_deriv := fun m hm k _ l hl j ↦
        hasC1On_of ((c2Inner m hm k l hl j).d1.congr (fun τ _ ↦ by simp only [div_eq_mul_inv]))
      P_deriv := fun m hm n hn j ↦ hasC1On_of (c2P m hm n hn j).d1
      PBar_deriv := fun m hm n hn j ↦ hasC1On_of (c2PBar m hm n hn j).d1
      L_deriv := fun m hm n hn j ↦ hasC1On_of (c2L m hm n hn j).d1
      LBar_deriv := fun m hm n hn j ↦ hasC1On_of (c2LBar m hm n hn j).d1
      huge1_deriv := fun m hm n hn j ↦ hasC1On_of ((c2Huge1 m hm n hn j).d1.congr
        (fun τ _ ↦ by simp only [div_eq_mul_inv, pow_two, mul_inv]; ring))
      huge2_deriv := fun m hm n hn j ↦ hasC1On_of ((c2Huge2 m hm n hn j).d1.congr
        (fun τ _ ↦ by simp only [div_eq_mul_inv, mul_inv]; ring))
      partial1_d2 := fun m hm k _ j ↦
        hasC1On_of ((c2P1 m hm k j).d2.congr (fun τ _ ↦ (hP1f m hm k j τ).symm))
      M_d2 := fun m hm n _ j ↦
        hasC1On_of ((c2M m hm n j).d2.congr (fun τ _ ↦ (hMf m hm n j τ).symm))
      R_d2 := fun m hm n hn j ↦ hasC1On_of (c2R m hm n hn j).d2
      R_eps_sq_inv_d2 := fun m hm n hn j ↦
        hasC2On_of ((c2RεSqInv m hm n hn j).congr (fun τ _ ↦ by simp only [pow_two, mul_inv]))
      R_inv_d2 := fun m hm n hn j ↦ hasC2On_of (c2RInv m hm n hn j)
      R_eps_sq_mul_R_inv_d2 := fun m hm n hn j ↦
        hasC2On_of ((c2RεSqInvRInv m hm n hn j).congr (fun τ _ ↦ by simp only [pow_two, mul_inv]))
      partial_sum_d2 := fun m hm k _ n hn j ↦ hasC2On_of ((c2PSum m hm k n hn j).congr (fun τ _ ↦ by
        simp only [div_eq_mul_inv, Finset.mul_sum]; exact Finset.sum_comm))
      ode_d2_d3 := fun m hm j ↦ by
        have hm0 : (c2M m hm m j).d1.b0 = M₁ := rfl
        have hm1 : (c2M m hm m j).d1.b1 = constC7 p M₂ D₁ := rfl
        have hm2 : (c2M m hm m j).b2 = constC19 p M₂ M₃ D₁ D₂ := rfl
        have hRε₀ : (c2RεInv m hm m hm j).d1.b0 = (R + ε_out)⁻¹ := rfl
        have hRε₁ : (c2RεInv m hm m hm j).d1.b1 = constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2 := rfl
        have hRε₂ : (c2RεInv m hm m hm j).b2 = 2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε_out) ^ 3 +
            constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε_out) ^ 2 := rfl
        have hH1₁ : (c2Huge1 m hm m hm j).d1.b1 = constC17 p M₁ M₂ M₃ R ε_out ρ D₁ := rfl
        have hH2₁ : (c2Huge2 m hm m hm j).d1.b1 = adamConstC18 p M₁ M₂ M₃ R ε_out β D₁ := rfl
        let pB0 := 2 * constC5 p M₁ M₂ R ε_out ρ + constC6 p M₁ M₂ R ε_out
        let pB1 := 2 * (constC10 p M₁ M₂ R ε_out ρ D₁ + constC14 p M₁ M₂ M₃ R ε_out ρ D₁) +
          constC15 p M₁ M₂ M₃ R ε_out D₁
        let pBar2 := constC19 p M₂ M₃ D₁ D₂ * constC9 p M₁ M₂ R ε_out +
          2 * constC7 p M₂ D₁ * constC13 p M₁ M₂ M₃ R ε_out D₁ +
          M₁ * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂
        let pB2 := 2 * (pBar2 * (ρ / (1 - ρ))) + pBar2
        have hH1₂ : (c2Huge1 m hm m hm j).b2 = (1 / 2) *
            ((constC19 p M₂ M₃ D₁ D₂ * pB0 + 2 * constC7 p M₂ D₁ * pB1 + M₁ * pB2) *
              (1 / ((R + ε_out) ^ 2 * R)) +
            2 * (constC7 p M₂ D₁ * pB0 + M₁ * pB1) * constC16 p M₁ M₂ R ε_out D₁ +
            (M₁ * pB0) * constC23 p M₁ M₂ M₃ R ε_out D₁ D₂) := rfl
        have hH2₂ : (c2Huge2 m hm m hm j).b2 = (1 / 2) *
            ((((1 + β) / (1 - β)) * constC24 p M₁ M₂ M₃ M₄ R ε_out D₁ D₂) / (R + ε_out) +
            2 * (((1 + β) / (1 - β)) * constC13 p M₁ M₂ M₃ R ε_out D₁) *
              (constC11 p M₁ M₂ R D₁ / (R + ε_out) ^ 2) +
            (((1 + β) / (1 - β)) * constC9 p M₁ M₂ R ε_out) *
              (2 * constC11 p M₁ M₂ R D₁ ^ 2 / (R + ε_out) ^ 3 +
                constC20 p M₁ M₂ M₃ R D₁ D₂ / (R + ε_out) ^ 2)) := rfl
        have hC5 := constC5_nonneg p (M₁ := M₁) hM₂ hR hc.hε_out ⟨hc.hρ.1.le, hc.hρ.2⟩
        have hC6 : 0 ≤ constC6 p M₁ M₂ R ε_out := by rw [constC6_def]; positivity
        have hC10 : 0 ≤ constC10 p M₁ M₂ R ε_out ρ D₁ := by rw [constC10_def]; positivity
        have hC14 : 0 ≤ constC14 p M₁ M₂ M₃ R ε_out ρ D₁ := by
          rw [constC14_def, constC13_def, constC12_def]; positivity
        have hC15 : 0 ≤ constC15 p M₁ M₂ M₃ R ε_out D₁ := by rw [constC15_def]; positivity
        have hC16 : 0 ≤ constC16 p M₁ M₂ R ε_out D₁ := by rw [constC16_def]; positivity
        have hb_nn : 0 ≤ (c2Huge1 m hm m hm j).b2 + (c2Huge2 m hm m hm j).b2 := by
          have hC21 : 0 ≤ constC21 p M₁ M₂ M₃ R ε_out D₁ D₂ := by rw [constC21_def]; positivity
          have hC22 : 0 ≤ constC22 p M₁ M₂ M₃ R D₁ D₂ := by rw [constC22_def]; positivity
          have hC23 : 0 ≤ constC23 p M₁ M₂ M₃ R ε_out D₁ D₂ := by rw [constC23_def]; positivity
          rw [hH1₂, hH2₂]; positivity
        refine ⟨(c2ODE m hm j).d1.f1, (c2ODE m hm j).f2, (c2ODE m hm j).d1.hd1,
          (c2ODE m hm j).hd2, fun t ht ↦ ((c2ODE m hm j).d1.hb1 t ht).trans (by
            have hC170 : 0 ≤ constC17 p M₁ M₂ M₃ R ε_out ρ D₁ := by rw [constC17_def]; positivity
            have hC180 : 0 ≤ adamConstC18 p M₁ M₂ M₃ R ε_out β D₁ := by
              rw [adamConstC18_def, constC18_def]; positivity
            dsimp [c2ODE, C2Bound.congr, C2Bound.add, C2Bound.neg, C2Bound.smul, C2Bound.sub,
              c2MainQ, C2Bound.mul, C1Bound.congr, C1Bound.add, C1Bound.neg, C1Bound.smul,
              C1Bound.sub, C1Bound.mul]
            rw [hm0, hm1, hRε₀, hRε₁, hH1₁, hH2₁, abs_of_pos hc.hh.1, adamConstD2_def]
            dsimp only [D₁]; simp only [← div_eq_mul_inv, ← mul_div_assoc]; gcongr; exact hc.hh.2),
          fun t ht ↦ ((c2ODE m hm j).hb2 t ht).trans (by
            dsimp [c2ODE, C2Bound.congr, C2Bound.add, C2Bound.neg, C2Bound.smul, C2Bound.sub]
            rw [abs_of_pos hc.hh.1]
            refine (add_le_add_right (mul_le_mul_of_nonneg_right hc.hh.2 hb_nn) _).trans
              (le_of_eq ?_)
            dsimp [c2MainQ, C2Bound.mul, C1Bound.mul]
            rw [hm0, hm1, hm2, hRε₀, hRε₁, hRε₂, hH1₂, hH2₂, adamConstD3_def]
            dsimp only [pB0, pB1, pB2, pBar2]; ring), ?_⟩
        · intro t ht
          have hRf : (c2R m hm m hm j).d1.f1 t = genRDeriv E normR ρ ε_in m j (θ_tilde t)
              (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t)) := rfl
          have hMainQ : (c2MainQ m hm m hm j).d1.f1 t = genMainQuotDeriv E normR β ρ ε_in ε_out m j
              (θ_tilde t) (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t)) := by
            dsimp [c2MainQ, C2Bound.mul, C1Bound.mul, c2RεInv, c2RεInvOf, C2Bound.weaken,
              C1Bound.weaken, C2Bound.inv, C2Bound.add, C2Bound.const, C1Bound.inv, C1Bound.add,
              C1Bound.const]
            rw [hMf m hm, hRf, genMainQuotDeriv_def]
            simp only [div_eq_mul_inv, ← inv_pow, ← pow_two]; ring
          have heq : (c2ODE m hm j).d1.f1 t + genMainQuotDeriv E normR β ρ ε_in ε_out m j
              (θ_tilde t) (genODEVec E normR β ρ ε_in ε_out h m (θ_tilde t)) =
              h * ((c2Huge1 m hm m hm j).d1.f1 t - (c2Huge2 m hm m hm j).d1.f1 t) := by
            dsimp [c2ODE, C2Bound.congr, C2Bound.add, C2Bound.neg, C2Bound.smul, C2Bound.sub,
              C1Bound.congr, C1Bound.add, C1Bound.neg, C1Bound.smul, C1Bound.sub]; rw [hMainQ]; ring
          rw [heq, abs_mul, abs_of_pos hc.hh.1]
          exact mul_le_mul_of_nonneg_left ((abs_sub _ _).trans
            (add_le_add ((c2Huge1 m hm m hm j).d1.hb1 t ht)
              ((c2Huge2 m hm m hm j).d1.hb1 t ht))) hc.hh.1.le }

end UnifiedBuilders

/-! ### 4. Public Appendix F Calculus Summaries for RMSProp and Adam -/

/-- Full Appendix F calculus summary along the modified ODE trajectory for RMSProp with
$\varepsilon$ outside over the finite horizon $N = \lfloor T / h \rfloor$. -/
lemma rmspropOutside_stepCalculusSummary {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : RMSPropOutsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsRMSPropOutsideODESolutionOn E ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde) :
    StepCalculusSummary E (rmspropOutsideR E ρ) (fun n j θ ↦ partial1 (E n) j θ)
      (rmspropOutsideP E ρ ε) (rmspropOutsidePBar E ρ ε) (fun _ _ _ ↦ 0)
      (fun n j θ ↦ ∑ i : Fin p, partial2 (E n) i j θ *
        (partial1 (E n) i θ / (rmspropOutsideR E ρ n i θ + ε)))
      (fun n j θ v ↦ ∑ i : Fin p, partial2 (E n) i j θ * v.ofLp i)
      (genRDeriv E false ρ 0) (genMainQuotDeriv E false 0 ρ 0 ε)
      (rmspropOutsideODEVec E ρ ε h) M₁ M₂ M₃ M₄ R ε 0 ρ T h
      (constD1 p M₁ M₂ R ε ρ T) (constD2 p M₁ M₂ M₃ R ε ρ T)
      (constD3 p M₁ M₂ M₃ M₄ R ε ρ T) (Nat.floor (T / h)) θ_tilde := by
  have hS := gen_stepCalculusSummary (normR := false) (N := Nat.floor (T / h)) (θ_tilde := θ_tilde)
    ⟨⟨le_rfl, zero_lt_one⟩, hAss.hρ, le_rfl, hAss.hε.le, hAss.hT, hAss.hh, hAss.hR, hAss.smooth,
      fun l hl j t ht ↦ by simpa [genR_ro] using hAss.r_lower l hl j t ht⟩
    fun m hm t ht ↦ by simpa [genODEVec_ro] using hODE.step_ode m hm t ht
  have hr : genR E false ρ 0 = rmspropOutsideR E ρ := funext fun _ ↦ funext fun _ ↦
    funext (genR_ro _ _ _ _)
  rw [hr, show genM E 0 = fun n j θ ↦ partial1 (E n) j θ from funext fun _ ↦ funext fun _ ↦
      funext (genM_zero _ _ _),
    show genP E false 0 ρ 0 ε = rmspropOutsideP E ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genP_ro _ _ _ _ _),
    show genPBar E false 0 ρ 0 ε = rmspropOutsidePBar E ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genPBar_ro _ _ _ _ _),
    show genL E false 0 ρ 0 ε = fun _ _ _ ↦ 0 from funext fun _ ↦ funext fun _ ↦
      funext (genL_zero _ _ _ _ _ _ _),
    show genLBar E false 0 ρ 0 ε = fun n j θ ↦ ∑ i : Fin p, partial2 (E n) i j θ *
      (partial1 (E n) i θ / (rmspropOutsideR E ρ n i θ + ε)) from by
      funext n j θ; rw [genLBar_zero, hr],
    show genMDeriv E 0 = fun n j θ v ↦ ∑ i : Fin p, partial2 (E n) i j θ * v.ofLp i from by
      funext n j θ v; rw [genMDeriv_def, expAvg_zero],
    show genODEVec E false 0 ρ 0 ε h = rmspropOutsideODEVec E ρ ε h from funext fun _ ↦
      funext (genODEVec_ro _ _ _ _ _), adamConstD1_zero, ← constD2_def, ← constD3_def] at hS
  exact hS

/-- Full Appendix F calculus summary along the modified ODE trajectory for RMSProp with
$\varepsilon$ inside over any finite horizon $N$. -/
lemma rmspropInside_stepCalculusSummary {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {ρ ε T h M₁ M₂ M₃ M₄ : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (N : ℕ) (hAss : RMSPropInsideAssumptions E ρ ε T h M₁ M₂ M₃ M₄)
    (hODE : IsRMSPropInsideODESolution E ρ ε h θ₀ θ_tilde) :
    StepCalculusSummary E (rmspropInsideR E ρ ε) (fun n j θ ↦ partial1 (E n) j θ)
      (rmspropInsideP E ρ ε) (rmspropInsidePBar E ρ ε) (fun _ _ _ ↦ 0)
      (fun n j θ ↦ ∑ i : Fin p, partial2 (E n) i j θ *
        (partial1 (E n) i θ / rmspropInsideR E ρ ε n i θ))
      (fun n j θ v ↦ ∑ i : Fin p, partial2 (E n) i j θ * v.ofLp i)
      (genRDeriv E false ρ ε) (genMainQuotDeriv E false 0 ρ ε 0)
      (rmspropInsideODEVec E ρ ε h) M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 0 ρ T h
      (constD1 p M₁ M₂ (Real.sqrt ε) 0 ρ T) (constD2 p M₁ M₂ M₃ (Real.sqrt ε) 0 ρ T)
      (constD3 p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 ρ T) N θ_tilde := by
  have hS := gen_stepCalculusSummary (normR := false) (N := N) (θ_tilde := θ_tilde)
    ⟨⟨le_rfl, zero_lt_one⟩, hAss.hρ, hAss.hε.le, le_rfl, hAss.hT, hAss.hh,
      Real.sqrt_pos.mpr hAss.hε, hAss.smooth,
      fun l _ j t _ ↦ by simpa [genR_ri] using hAss.r_lower l j (θ_tilde t)⟩
    fun m _ t ht ↦ by simpa [genODEVec_ri] using hODE.step_ode m t ht
  have hr : genR E false ρ ε = rmspropInsideR E ρ ε := funext fun _ ↦ funext fun _ ↦
    funext (genR_ri _ _ _ _ _)
  rw [hr, show genM E 0 = fun n j θ ↦ partial1 (E n) j θ from funext fun _ ↦ funext fun _ ↦
      funext (genM_zero _ _ _),
    show genP E false 0 ρ ε 0 = rmspropInsideP E ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genP_ri _ _ _ _ _),
    show genPBar E false 0 ρ ε 0 = rmspropInsidePBar E ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genPBar_ri _ _ _ _ _),
    show genL E false 0 ρ ε 0 = fun _ _ _ ↦ 0 from funext fun _ ↦ funext fun _ ↦
      funext (genL_zero _ _ _ _ _ _ _),
    show genLBar E false 0 ρ ε 0 = fun n j θ ↦ ∑ i : Fin p, partial2 (E n) i j θ *
      (partial1 (E n) i θ / rmspropInsideR E ρ ε n i θ) from by
      funext n j θ; rw [genLBar_zero, hr]; simp only [add_zero],
    show genMDeriv E 0 = fun n j θ v ↦ ∑ i : Fin p, partial2 (E n) i j θ * v.ofLp i from by
      funext n j θ v; rw [genMDeriv_def, expAvg_zero],
    show genODEVec E false 0 ρ ε 0 h = rmspropInsideODEVec E ρ ε h from funext fun _ ↦
      funext (genODEVec_ri _ _ _ _ _), adamConstD1_zero, ← constD2_def, ← constD3_def] at hS
  exact hS

/-- Full Appendix F calculus summary along the modified ODE trajectory for Adam with
$\varepsilon$ outside over the finite horizon $N = \lfloor T / h \rfloor$. -/
lemma adamOutside_stepCalculusSummary {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ R : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (hAss : AdamOutsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄ R θ_tilde)
    (hODE : IsAdamOutsideODESolutionOn E β ρ ε h (Nat.floor (T / h)) θ₀ θ_tilde) :
    StepCalculusSummary E (adamOutsideR E ρ) (adamM E β)
      (adamOutsideP E β ρ ε) (adamOutsidePBar E β ρ ε)
      (adamOutsideL E β ρ ε) (adamOutsideLBar E β ρ ε)
      (genMDeriv E β) (genRDeriv E true ρ 0) (genMainQuotDeriv E true β ρ 0 ε)
      (adamOutsideODEVec E β ρ ε h) M₁ M₂ M₃ M₄ R ε β ρ T h
      (adamConstD1 p M₁ M₂ R ε β ρ T) (adamConstD2 p M₁ M₂ M₃ R ε β ρ T)
      (adamConstD3 p M₁ M₂ M₃ M₄ R ε β ρ T) (Nat.floor (T / h)) θ_tilde := by
  have hS := gen_stepCalculusSummary (normR := true) (N := Nat.floor (T / h)) (θ_tilde := θ_tilde)
    ⟨⟨hAss.hβ.1.le, hAss.hβ.2⟩, hAss.hρ, le_rfl, hAss.hε.le, hAss.hT, hAss.hh, hAss.hR, hAss.smooth,
      fun l hl j t ht ↦ by simpa [genR_ao] using hAss.r_lower l hl j t ht⟩
    fun m hm t ht ↦ by simpa [genODEVec_ao] using hODE.step_ode m hm t ht
  rw [show genR E true ρ 0 = adamOutsideR E ρ from funext fun _ ↦ funext fun _ ↦
      funext (genR_ao _ _ _ _),
    show genM E β = adamM E β from funext fun _ ↦ funext fun _ ↦ funext (genM_adam _ _ _ _),
    show genP E true β ρ 0 ε = adamOutsideP E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genP_ao _ _ _ _ _ _),
    show genPBar E true β ρ 0 ε = adamOutsidePBar E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genPBar_ao _ _ _ _ _ _),
    show genL E true β ρ 0 ε = adamOutsideL E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genL_ao _ _ _ _ _ _),
    show genLBar E true β ρ 0 ε = adamOutsideLBar E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genLBar_ao _ _ _ _ _ _),
    show genODEVec E true β ρ 0 ε h = adamOutsideODEVec E β ρ ε h from funext fun _ ↦
      funext (genODEVec_ao _ _ _ _ _ _)] at hS; exact hS

/-- Full Appendix F calculus summary along the modified ODE trajectory for Adam with
$\varepsilon$ inside over any finite horizon $N$. -/
lemma adamInside_stepCalculusSummary {p : ℕ} {E : ℕ → ParamSpace p → ℝ}
    {β ρ ε T h M₁ M₂ M₃ M₄ : ℝ} {θ₀ : ParamSpace p} {θ_tilde : ℝ → ParamSpace p}
    (N : ℕ) (hAss : AdamInsideAssumptions E β ρ ε T h M₁ M₂ M₃ M₄)
    (hODE : IsAdamInsideODESolution E β ρ ε h θ₀ θ_tilde) :
    StepCalculusSummary E (adamInsideR E ρ ε) (adamM E β)
      (adamInsideP E β ρ ε) (adamInsidePBar E β ρ ε)
      (adamInsideL E β ρ ε) (adamInsideLBar E β ρ ε)
      (genMDeriv E β) (genRDeriv E true ρ ε) (genMainQuotDeriv E true β ρ ε 0)
      (adamInsideODEVec E β ρ ε h) M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 β ρ T h
      (adamConstD1 p M₁ M₂ (Real.sqrt ε) 0 β ρ T)
      (adamConstD2 p M₁ M₂ M₃ (Real.sqrt ε) 0 β ρ T)
      (adamConstD3 p M₁ M₂ M₃ M₄ (Real.sqrt ε) 0 β ρ T) N θ_tilde := by
  have hS := gen_stepCalculusSummary (normR := true) (N := N) (θ_tilde := θ_tilde)
    ⟨⟨hAss.hβ.1.le, hAss.hβ.2⟩, hAss.hρ, hAss.hε.le, le_rfl, hAss.hT, hAss.hh,
      Real.sqrt_pos.mpr hAss.hε, hAss.smooth,
      fun l _ j t _ ↦ by simpa [genR_ai] using hAss.r_lower l j (θ_tilde t)⟩
    fun m _ t ht ↦ by simpa [genODEVec_ai] using hODE.step_ode m t ht
  rw [show genR E true ρ ε = adamInsideR E ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genR_ai _ _ _ _ _),
    show genM E β = adamM E β from funext fun _ ↦ funext fun _ ↦ funext (genM_adam _ _ _ _),
    show genP E true β ρ ε 0 = adamInsideP E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genP_ai _ _ _ _ _ _),
    show genPBar E true β ρ ε 0 = adamInsidePBar E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genPBar_ai _ _ _ _ _ _),
    show genL E true β ρ ε 0 = adamInsideL E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genL_ai _ _ _ _ _ _),
    show genLBar E true β ρ ε 0 = adamInsideLBar E β ρ ε from funext fun _ ↦ funext fun _ ↦
      funext (genLBar_ai _ _ _ _ _ _),
    show genODEVec E true β ρ ε 0 h = adamInsideODEVec E β ρ ε h from funext fun _ ↦
      funext (genODEVec_ai _ _ _ _ _ _)] at hS; exact hS

end Papers.arxiv_2309_00079
