module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bosco García-Archilla, Volker John, Julia
   Novo, "Second order error bounds for POD-ROM methods based on first order divided
   differences", arXiv:2306.03550, https://arxiv.org/abs/2306.03550v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_03550.DifferenceOperators
public import Papers.arxiv_2306_03550.PodSobolev

/-!
# Semi-Discrete FOM, POD-ROM BDF2 Scheme, and Stability Lemma

Formalization of the semi-discrete finite element Galerkin full-order model (FOM), its spatial
error estimate, the $\mathrm{BDF}2$ POD-ROM time-stepping scheme, the
Dahlquist $G$-stability energy identity for $D^2$, and the discrete stability estimate from
García-Archilla, John, and Novo
(`arXiv:2306.03550`).

## Main declarations

- `Papers.arxiv_2306_03550.IsGalerkinFOM`:
  semi-discrete finite element Galerkin formulation $(\partial_t u_h, v_h)_0 +
  \nu(\nabla u_h, \nabla v_h)_0 = (f, v_h)_0$.
- `Papers.arxiv_2306_03550.HasGalerkinErrorBound`:
  spatial convergence assumption for the semi-discrete FOM.
- `Papers.arxiv_2306_03550.IsPodRomBdf2`:
  $\mathrm{BDF}2$ POD-ROM scheme $(D u_r^n, v)_0 + \nu(\nabla u_r^n, \nabla v)_0 = (f^n, v)_0$.
- `Papers.arxiv_2306_03550.bdf1_inner_self_ge`, `Papers.arxiv_2306_03550.bdf2_inner_self_ge`:
  energy lower bounds for the $\mathrm{BDF}1$ and $\mathrm{BDF}2$ backward difference operators.
- `Papers.arxiv_2306_03550.pod_bdf2_stability_estimate`:
  general stability estimate for $\Delta t \le T / 4$.

## Source correspondence

- `temporal_POD_arxiv.tex` (`arXiv:2306.03550v1`):
  - Section 2: `IsGalerkinFOM`, `HasGalerkinErrorBound`.
  - Section 3 (unnumbered POD-ROM display): `IsPodRomBdf2`.
  - Section 3: `bdf1_inner_self_ge`,
    `bdf2_inner_self_ge`, `pod_bdf2_stability_estimate`.

## Formalization Notes

- In `temporal_POD_arxiv.tex` lines 419–420, the paper prints
  $\sum_{j=2}^N \|\tau_1^n\|_0^2$ and $\sum_{j=2}^N \|\nabla \tau_2^n\|_0^2$ with index $n$
  instead of $j$ and without the step factor $\Delta t$, whereas lines 469 and 471 in the proof
  explicitly write $2T \sum_{j=2}^n \Delta t \|\tau_1^j\|_0^2$ and
  $2\nu \sum_{j=1}^n \Delta t \|\nabla \tau_2^j\|_0^2$. `pod_bdf2_stability_estimate` states the
  exact bound proved in lines 468–473.
-/

public section

open scoped InnerProductSpace

namespace Papers.arxiv_2306_03550

section ModelAndStability

variable {V H₀ H₁ : Type*} [AddCommGroup V] [Module ℝ V]
  [NormedAddCommGroup H₀] [InnerProductSpace ℝ H₀]
  [NormedAddCommGroup H₁] [InnerProductSpace ℝ H₁]

/-- Semi-discrete finite element Galerkin full-order model (FOM): $u_h(t) \in X_h^l$ satisfies
$(\partial_t u_h(t), v_h)_0 + \nu (\nabla u_h(t), \nabla v_h)_0 = (f(t), v_h)_0$ for all
$v_h \in X_h^l$ and $t \in [0, T]$. -/
@[expose] def IsGalerkinFOM (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (X_h : Submodule ℝ V) (ν T : ℝ) (u_h u_h_t f : ℝ → V) : Prop :=
  (∀ t ∈ Set.Icc 0 T, u_h t ∈ X_h) ∧
    ∀ t ∈ Set.Icc 0 T, ∀ v_h ∈ X_h,
      l2Inner valMap (u_h_t t) v_h + ν * h10Inner gradMap (u_h t) v_h =
        l2Inner valMap (f t) v_h

/-- Unfolding equivalence for `IsGalerkinFOM`. -/
@[simp] lemma isGalerkinFOM_iff (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (X_h : Submodule ℝ V) (ν T : ℝ) (u_h u_h_t f : ℝ → V) :
    IsGalerkinFOM valMap gradMap X_h ν T u_h u_h_t f ↔
      (∀ t ∈ Set.Icc 0 T, u_h t ∈ X_h) ∧
        ∀ t ∈ Set.Icc 0 T, ∀ v_h ∈ X_h,
          l2Inner valMap (u_h_t t) v_h + ν * h10Inner gradMap (u_h t) v_h =
            l2Inner valMap (f t) v_h := Iff.rfl

/-- Spatial convergence hypothesis for the semi-discrete Galerkin FOM:
$\max_{0 \le s \le T} (\|(u - u_h)(s)\|_0 + h \|(u - u_h)(s)\|_1) \le C(u) h^{l+1}$. -/
@[expose] def HasGalerkinErrorBound (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (T : ℝ) (u u_h : ℝ → V) (C_u h : ℝ) (l : ℕ) : Prop :=
  ∀ s ∈ Set.Icc 0 T,
    l2Norm valMap (u s - u_h s) +
        h * (l2Norm valMap (u s - u_h s) + gradNorm gradMap (u s - u_h s)) ≤
      C_u * h ^ (l + 1)

/-- Unfolding equivalence for `HasGalerkinErrorBound`. -/
@[simp] lemma hasGalerkinErrorBound_iff (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (T : ℝ) (u u_h : ℝ → V) (C_u h : ℝ) (l : ℕ) :
    HasGalerkinErrorBound valMap gradMap T u u_h C_u h l ↔
      ∀ s ∈ Set.Icc 0 T,
        l2Norm valMap (u s - u_h s) +
            h * (l2Norm valMap (u s - u_h s) + gradNorm gradMap (u s - u_h s)) ≤
          C_u * h ^ (l + 1) := Iff.rfl

/-- Extraction of the $L^2(\Omega)$ FOM error bound $\|u(s) - u_h(s)\|_0 \le C(u) h^{l+1}$
from `HasGalerkinErrorBound` when $0 \le h$. -/
lemma HasGalerkinErrorBound.l2Norm_le {valMap : V →ₗ[ℝ] H₀} {gradMap : V →ₗ[ℝ] H₁}
    {T : ℝ} {u u_h : ℝ → V} {C_u h : ℝ} {l : ℕ}
    (hgal : HasGalerkinErrorBound valMap gradMap T u u_h C_u h l)
    (hh : 0 ≤ h) {s : ℝ} (hs : s ∈ Set.Icc 0 T) :
    l2Norm valMap (u s - u_h s) ≤ C_u * h ^ (l + 1) := by
  have h0 := hgal s hs
  have h1 : 0 ≤ h * (l2Norm valMap (u s - u_h s) + gradNorm gradMap (u s - u_h s)) :=
    mul_nonneg hh (add_nonneg (l2Norm_nonneg valMap _) (gradNorm_nonneg gradMap _))
  linarith

/-- $\mathrm{BDF}2$ POD-ROM time-stepping scheme: $u_r^n \in \mathbf{U}^r$ satisfies
$(D u_r^n, v)_0 + \nu (\nabla u_r^n, \nabla v)_0 = (f(t^n), v)_0$ for all $v \in \mathbf{U}^r$
and $1 \le n \le M$, where $D = D^1$ for $n = 1$ and $D = D^2$ for $n \ge 2$. -/
@[expose] def IsPodRomBdf2 (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (U_r : Submodule ℝ V) (ν T : ℝ) (M : ℕ) (f : ℝ → V) (u_r : ℕ → V) : Prop :=
  (∀ n ≤ M, u_r n ∈ U_r) ∧
    ∀ n ∈ Finset.Icc 1 M, ∀ v ∈ U_r,
      l2Inner valMap (bdfStepDiff (T / (M : ℝ)) u_r n) v +
          ν * h10Inner gradMap (u_r n) v =
        l2Inner valMap (f ((n : ℝ) * (T / (M : ℝ)))) v

/-- Unfolding equivalence for `IsPodRomBdf2`. -/
@[simp] lemma isPodRomBdf2_iff (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (U_r : Submodule ℝ V) (ν T : ℝ) (M : ℕ) (f : ℝ → V) (u_r : ℕ → V) :
    IsPodRomBdf2 valMap gradMap U_r ν T M f u_r ↔
      (∀ n ≤ M, u_r n ∈ U_r) ∧
        ∀ n ∈ Finset.Icc 1 M, ∀ v ∈ U_r,
          l2Inner valMap (bdfStepDiff (T / (M : ℝ)) u_r n) v +
              ν * h10Inner gradMap (u_r n) v =
            l2Inner valMap (f ((n : ℝ) * (T / (M : ℝ)))) v := Iff.rfl

/-- Energy lower bound for the first-order backward difference $D^1$:
$\frac{1}{2}\|z^1\|_0^2 - \frac{1}{2}\|z^0\|_0^2 \le \Delta t (D^1 z^1, z^1)_0$. -/
lemma bdf1_inner_self_ge (valMap : V →ₗ[ℝ] H₀) {Δt : ℝ} (hΔt : 0 < Δt) (z : ℕ → V) :
    (1 / 2 : ℝ) * l2Norm valMap (z 1) ^ 2 - (1 / 2 : ℝ) * l2Norm valMap (z 0) ^ 2 ≤
      Δt * l2Inner valMap (backwardDiff1 Δt z 1) (z 1) := by
  have hdt : Δt * l2Inner valMap (backwardDiff1 Δt z 1) (z 1) =
      l2Inner valMap (z 1 - z 0) (z 1) := by
    rw [backwardDiff1_one, l2Inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hΔt.ne', one_mul]
  rw [hdt]
  have hid : l2Inner valMap (z 1 - z 0) (z 1) =
      (1 / 2 : ℝ) * l2Norm valMap (z 1) ^ 2 - (1 / 2 : ℝ) * l2Norm valMap (z 0) ^ 2 +
        (1 / 2 : ℝ) * l2Norm valMap (z 1 - z 0) ^ 2 := by
    rw [← l2Inner_self_eq_sq, ← l2Inner_self_eq_sq, ← l2Inner_self_eq_sq,
      l2Inner_sub_left, l2Inner_sub_left, l2Inner_sub_right, l2Inner_sub_right,
      l2Inner_comm valMap (z 0) (z 1)]
    ring
  have hnn : 0 ≤ (1 / 2 : ℝ) * l2Norm valMap (z 1 - z 0) ^ 2 := by positivity
  linarith

/-- Dahlquist $G$-stability energy lower bound for the second-order backward difference $D^2$
($2 \le n$): with $\hat{z}^n = 2 z^n - z^{n-1}$,
$\frac{1}{4}(\|z^n\|_0^2 + \|\hat{z}^n\|_0^2 - \|z^{n-1}\|_0^2 - \|\hat{z}^{n-1}\|_0^2) \le
\Delta t (D^2 z^n, z^n)_0$. -/
lemma bdf2_inner_self_ge (valMap : V →ₗ[ℝ] H₀) {Δt : ℝ} (hΔt : 0 < Δt) (z : ℕ → V)
    {n : ℕ} (_hn : 2 ≤ n) :
    (1 / 4 : ℝ) * l2Norm valMap (z n) ^ 2 +
        (1 / 4 : ℝ) * l2Norm valMap ((2 : ℝ) • z n - z (n - 1)) ^ 2 -
        (1 / 4 : ℝ) * l2Norm valMap (z (n - 1)) ^ 2 -
        (1 / 4 : ℝ) * l2Norm valMap ((2 : ℝ) • z (n - 1) - z (n - 2)) ^ 2 ≤
      Δt * l2Inner valMap (backwardDiff2 Δt z n) (z n) := by
  have hdt : Δt * l2Inner valMap (backwardDiff2 Δt z n) (z n) =
      l2Inner valMap
        ((3 / 2 : ℝ) • z n - (2 : ℝ) • z (n - 1) + (1 / 2 : ℝ) • z (n - 2)) (z n) := by
    rw [backwardDiff2_def, l2Inner_smul_left, ← mul_assoc, mul_inv_cancel₀ hΔt.ne', one_mul]
  rw [hdt]
  let a := valMap (z n)
  let b := valMap (z (n - 1))
  let c := valMap (z (n - 2))
  have hid :
      ⟪(3 / 2 : ℝ) • a - (2 : ℝ) • b + (1 / 2 : ℝ) • c, a⟫_ℝ =
        (1 / 4 : ℝ) * ‖a‖ ^ 2 + (1 / 4 : ℝ) * ‖(2 : ℝ) • a - b‖ ^ 2 -
          (1 / 4 : ℝ) * ‖b‖ ^ 2 - (1 / 4 : ℝ) * ‖(2 : ℝ) • b - c‖ ^ 2 +
          (1 / 4 : ℝ) * ‖a - (2 : ℝ) • b + c‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq a, ← real_inner_self_eq_norm_sq ((2 : ℝ) • a - b),
      ← real_inner_self_eq_norm_sq b, ← real_inner_self_eq_norm_sq ((2 : ℝ) • b - c),
      ← real_inner_self_eq_norm_sq (a - (2 : ℝ) • b + c)]
    simp only [inner_add_left, inner_add_right, inner_sub_left, inner_sub_right,
      real_inner_smul_left, real_inner_smul_right]
    rw [real_inner_comm b a, real_inner_comm c a, real_inner_comm c b]
    ring
  have hgoal :
      l2Inner valMap
          ((3 / 2 : ℝ) • z n - (2 : ℝ) • z (n - 1) + (1 / 2 : ℝ) • z (n - 2)) (z n) =
        (1 / 4 : ℝ) * l2Norm valMap (z n) ^ 2 +
          (1 / 4 : ℝ) * l2Norm valMap ((2 : ℝ) • z n - z (n - 1)) ^ 2 -
          (1 / 4 : ℝ) * l2Norm valMap (z (n - 1)) ^ 2 -
          (1 / 4 : ℝ) * l2Norm valMap ((2 : ℝ) • z (n - 1) - z (n - 2)) ^ 2 +
          (1 / 4 : ℝ) * l2Norm valMap (z n - (2 : ℝ) • z (n - 1) + z (n - 2)) ^ 2 := by
    simpa only [l2Inner_def, l2Norm_def, map_add, map_sub, map_smul, a, b, c] using hid
  rw [hgoal]
  have hnn : 0 ≤ (1 / 4 : ℝ) * l2Norm valMap (z n - (2 : ℝ) • z (n - 1) + z (n - 2)) ^ 2 := by
    positivity
  linarith

/-- General discrete stability estimate for the
$\mathrm{BDF}2$ POD-ROM error equation when $\Delta t \le T / 4$. -/
theorem pod_bdf2_stability_estimate (valMap : V →ₗ[ℝ] H₀) (gradMap : V →ₗ[ℝ] H₁)
    (U_r : Submodule ℝ V) {ν T : ℝ} (hν : 0 ≤ ν) (hT : 0 < T) {M n : ℕ}
    (hM : 0 < M) (hΔt_le : T / (M : ℝ) ≤ T / 4) (hn1 : 1 ≤ n) (hnM : n ≤ M)
    {z τ₁ τ₂ : ℕ → V} (hz_mem : ∀ m ≤ M, z m ∈ U_r)
    (heq : ∀ m ∈ Finset.Icc 1 M, ∀ v ∈ U_r,
      l2Inner valMap (bdfStepDiff (T / (M : ℝ)) z m) v + ν * h10Inner gradMap (z m) v =
        l2Inner valMap (τ₁ m) v + ν * h10Inner gradMap (τ₂ m) v) :
    let Δt := T / (M : ℝ)
    l2Norm valMap (z n) ^ 2 + 2 * ν * ∑ j ∈ Finset.Icc 1 n, Δt * gradNorm gradMap (z j) ^ 2 ≤
      Real.exp 4 *
        (17 * l2Norm valMap (z 0) ^ 2 +
          28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
          2 * T * ∑ j ∈ Finset.Icc 2 n, Δt * l2Norm valMap (τ₁ j) ^ 2 +
          14 * ν * Δt * gradNorm gradMap (τ₂ 1) ^ 2 +
          2 * ν * ∑ j ∈ Finset.Icc 2 n, Δt * gradNorm gradMap (τ₂ j) ^ 2) := by
  intro Δt
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hΔt_pos : 0 < Δt := div_pos hT hM_pos
  have hstep1 : l2Norm valMap (z 1) ^ 2 + 2 * ν * Δt * gradNorm gradMap (z 1) ^ 2 ≤
      2 * l2Norm valMap (z 0) ^ 2 + 4 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
        2 * ν * Δt * gradNorm gradMap (τ₂ 1) ^ 2 := by
    have htest := heq 1 (Finset.mem_Icc.mpr ⟨le_rfl, hM⟩) (Δt • z 1)
      (U_r.smul_mem Δt (hz_mem 1 hM))
    simp only [bdfStepDiff_one, l2Inner_smul_right, h10Inner_smul_right] at htest
    have hmul_eq : Δt * l2Inner valMap (backwardDiff1 Δt z 1) (z 1) +
        ν * Δt * h10Inner gradMap (z 1) (z 1) =
        Δt * l2Inner valMap (τ₁ 1) (z 1) + ν * Δt * h10Inner gradMap (τ₂ 1) (z 1) := by
      linarith
    have h1 := bdf1_inner_self_ge valMap hΔt_pos z
    have hcs1 : Δt * l2Inner valMap (τ₁ 1) (z 1) ≤
        (1 / 4 : ℝ) * l2Norm valMap (z 1) ^ 2 + Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 := by
      have habs : Δt * l2Inner valMap (τ₁ 1) (z 1) ≤
          Δt * l2Norm valMap (τ₁ 1) * l2Norm valMap (z 1) := by
        calc
          Δt * l2Inner valMap (τ₁ 1) (z 1)
            ≤ Δt * |l2Inner valMap (τ₁ 1) (z 1)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hΔt_pos.le
          _ ≤ Δt * (l2Norm valMap (τ₁ 1) * l2Norm valMap (z 1)) :=
              mul_le_mul_of_nonneg_left (abs_l2Inner_le valMap _ _) hΔt_pos.le
          _ = Δt * l2Norm valMap (τ₁ 1) * l2Norm valMap (z 1) := by ring
      have hsq : 0 ≤ (Δt * l2Norm valMap (τ₁ 1) - (1 / 2 : ℝ) * l2Norm valMap (z 1)) ^ 2 :=
        sq_nonneg _
      nlinarith
    have hcs2 : ν * Δt * h10Inner gradMap (τ₂ 1) (z 1) ≤
        ν * Δt * ((1 / 2 : ℝ) * gradNorm gradMap (z 1) ^ 2 +
          (1 / 2 : ℝ) * gradNorm gradMap (τ₂ 1) ^ 2) := by
      have habs : h10Inner gradMap (τ₂ 1) (z 1) ≤
          (1 / 2 : ℝ) * gradNorm gradMap (z 1) ^ 2 +
            (1 / 2 : ℝ) * gradNorm gradMap (τ₂ 1) ^ 2 := by
        have hle := (le_abs_self _).trans (abs_h10Inner_le gradMap (τ₂ 1) (z 1))
        have hsq : 0 ≤ (gradNorm gradMap (τ₂ 1) - gradNorm gradMap (z 1)) ^ 2 := sq_nonneg _
        nlinarith
      exact mul_le_mul_of_nonneg_left habs (mul_nonneg hν hΔt_pos.le)
    rw [h10Inner_self_eq_sq] at hmul_eq
    linarith
  have hstep_j : ∀ j ∈ Finset.Icc 2 M,
      l2Norm valMap (z j) ^ 2 + l2Norm valMap ((2 : ℝ) • z j - z (j - 1)) ^ 2 -
          l2Norm valMap (z (j - 1)) ^ 2 - l2Norm valMap ((2 : ℝ) • z (j - 1) - z (j - 2)) ^ 2 +
          2 * ν * Δt * gradNorm gradMap (z j) ^ 2 ≤
        (2 * Δt / T) * l2Norm valMap (z j) ^ 2 +
          2 * T * (Δt * l2Norm valMap (τ₁ j) ^ 2) +
          2 * ν * (Δt * gradNorm gradMap (τ₂ j) ^ 2) := by
    intro j hj
    obtain ⟨hj2, hjM⟩ := Finset.mem_Icc.mp hj
    have htest := heq j (Finset.Icc_subset_Icc_left (by decide) hj) (Δt • z j)
      (U_r.smul_mem Δt (hz_mem j hjM))
    rw [bdfStepDiff_of_two_le (T / (M : ℝ)) z hj2] at htest
    simp only [l2Inner_smul_right, h10Inner_smul_right, h10Inner_self_eq_sq] at htest
    have hmul_eq : Δt * l2Inner valMap (backwardDiff2 Δt z j) (z j) +
        ν * Δt * gradNorm gradMap (z j) ^ 2 =
        Δt * l2Inner valMap (τ₁ j) (z j) + ν * Δt * h10Inner gradMap (τ₂ j) (z j) := by
      dsimp [Δt] at htest ⊢
      linarith
    have h2 := bdf2_inner_self_ge valMap hΔt_pos z hj2
    have hcs1 : Δt * l2Inner valMap (τ₁ j) (z j) ≤
        (Δt / (2 * T)) * l2Norm valMap (z j) ^ 2 +
          (T * Δt / 2) * l2Norm valMap (τ₁ j) ^ 2 := by
      have habs : Δt * l2Inner valMap (τ₁ j) (z j) ≤
          Δt * l2Norm valMap (τ₁ j) * l2Norm valMap (z j) := by
        calc
          Δt * l2Inner valMap (τ₁ j) (z j)
            ≤ Δt * |l2Inner valMap (τ₁ j) (z j)| :=
              mul_le_mul_of_nonneg_left (le_abs_self _) hΔt_pos.le
          _ ≤ Δt * (l2Norm valMap (τ₁ j) * l2Norm valMap (z j)) :=
              mul_le_mul_of_nonneg_left (abs_l2Inner_le valMap _ _) hΔt_pos.le
          _ = Δt * l2Norm valMap (τ₁ j) * l2Norm valMap (z j) := by ring
      have hsq : 0 ≤ (Real.sqrt (T * Δt / 2) * l2Norm valMap (τ₁ j) -
          Real.sqrt (Δt / (2 * T)) * l2Norm valMap (z j)) ^ 2 := sq_nonneg _
      have hsq_exp : 0 ≤ (T * Δt / 2) * l2Norm valMap (τ₁ j) ^ 2 +
          (Δt / (2 * T)) * l2Norm valMap (z j) ^ 2 -
          2 * (Real.sqrt (T * Δt / 2) * Real.sqrt (Δt / (2 * T))) *
            l2Norm valMap (τ₁ j) * l2Norm valMap (z j) := by
        calc
          0 ≤ (Real.sqrt (T * Δt / 2) * l2Norm valMap (τ₁ j) -
                Real.sqrt (Δt / (2 * T)) * l2Norm valMap (z j)) ^ 2 := hsq
          _ = (Real.sqrt (T * Δt / 2)) ^ 2 * l2Norm valMap (τ₁ j) ^ 2 +
                (Real.sqrt (Δt / (2 * T))) ^ 2 * l2Norm valMap (z j) ^ 2 -
                2 * (Real.sqrt (T * Δt / 2) * Real.sqrt (Δt / (2 * T))) *
                  l2Norm valMap (τ₁ j) * l2Norm valMap (z j) := by ring
          _ = (T * Δt / 2) * l2Norm valMap (τ₁ j) ^ 2 +
                (Δt / (2 * T)) * l2Norm valMap (z j) ^ 2 -
                2 * (Real.sqrt (T * Δt / 2) * Real.sqrt (Δt / (2 * T))) *
                  l2Norm valMap (τ₁ j) * l2Norm valMap (z j) := by
              rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have hprod : 2 * (Real.sqrt (T * Δt / 2) * Real.sqrt (Δt / (2 * T))) = Δt := by
        rw [← Real.sqrt_mul (by positivity),
          show (T * Δt / 2) * (Δt / (2 * T)) = (Δt / 2) ^ 2 by field_simp [hT.ne'],
          Real.sqrt_sq (by positivity)]
        ring
      rw [hprod] at hsq_exp
      linarith
    have hcs2 : ν * Δt * h10Inner gradMap (τ₂ j) (z j) ≤
        ν * Δt * ((1 / 2 : ℝ) * gradNorm gradMap (z j) ^ 2 +
          (1 / 2 : ℝ) * gradNorm gradMap (τ₂ j) ^ 2) := by
      have habs : h10Inner gradMap (τ₂ j) (z j) ≤
          (1 / 2 : ℝ) * gradNorm gradMap (z j) ^ 2 +
            (1 / 2 : ℝ) * gradNorm gradMap (τ₂ j) ^ 2 := by
        have hle := (le_abs_self _).trans (abs_h10Inner_le gradMap (τ₂ j) (z j))
        have hsq : 0 ≤ (gradNorm gradMap (τ₂ j) - gradNorm gradMap (z j)) ^ 2 := sq_nonneg _
        nlinarith
      exact mul_le_mul_of_nonneg_left habs (mul_nonneg hν hΔt_pos.le)
    have hcs1' : 4 * (Δt * l2Inner valMap (τ₁ j) (z j)) ≤
        (2 * Δt / T) * l2Norm valMap (z j) ^ 2 +
          2 * T * (Δt * l2Norm valMap (τ₁ j) ^ 2) := by
      have h4 : 4 * (Δt / (2 * T)) = 2 * Δt / T := by field_simp [hT.ne']; ring
      have hTdt : 4 * ((T * Δt / 2) * l2Norm valMap (τ₁ j) ^ 2) =
          2 * T * (Δt * l2Norm valMap (τ₁ j) ^ 2) := by ring
      have hmul4 : 4 * (Δt * l2Inner valMap (τ₁ j) (z j)) ≤
          4 * (Δt / (2 * T)) * l2Norm valMap (z j) ^ 2 +
            4 * ((T * Δt / 2) * l2Norm valMap (τ₁ j) ^ 2) := by linarith
      rw [h4, hTdt] at hmul4
      exact hmul4
    have hcs2' : 4 * (ν * Δt * h10Inner gradMap (τ₂ j) (z j)) ≤
        2 * ν * Δt * gradNorm gradMap (z j) ^ 2 +
          2 * ν * (Δt * gradNorm gradMap (τ₂ j) ^ 2) := by
      have hring : 4 * (ν * Δt * ((1 / 2 : ℝ) * gradNorm gradMap (z j) ^ 2 +
          (1 / 2 : ℝ) * gradNorm gradMap (τ₂ j) ^ 2)) =
          2 * ν * Δt * gradNorm gradMap (z j) ^ 2 +
            2 * ν * (Δt * gradNorm gradMap (τ₂ j) ^ 2) := by ring
      linarith
    have h2' : l2Norm valMap (z j) ^ 2 +
        l2Norm valMap ((2 : ℝ) • z j - z (j - 1)) ^ 2 -
        l2Norm valMap (z (j - 1)) ^ 2 -
        l2Norm valMap ((2 : ℝ) • z (j - 1) - z (j - 2)) ^ 2 ≤
        4 * (Δt * l2Inner valMap (backwardDiff2 Δt z j) (z j)) := by linarith
    have heq4 : 4 * (Δt * l2Inner valMap (backwardDiff2 Δt z j) (z j)) +
        2 * ν * Δt * gradNorm gradMap (z j) ^ 2 +
        2 * ν * Δt * gradNorm gradMap (z j) ^ 2 =
        4 * (Δt * l2Inner valMap (τ₁ j) (z j)) +
        4 * (ν * Δt * h10Inner gradMap (τ₂ j) (z j)) := by
      linarith [show 4 * (Δt * l2Inner valMap (backwardDiff2 Δt z j) (z j) +
          ν * Δt * gradNorm gradMap (z j) ^ 2) =
          4 * (Δt * l2Inner valMap (τ₁ j) (z j) +
          ν * Δt * h10Inner gradMap (τ₂ j) (z j)) by rw [hmul_eq]]
    linarith
  have hhat1 : l2Norm valMap ((2 : ℝ) • z 1 - z 0) ^ 2 ≤
      6 * l2Norm valMap (z 1) ^ 2 + 3 * l2Norm valMap (z 0) ^ 2 := by
    rw [← l2Inner_self_eq_sq, ← l2Inner_self_eq_sq, ← l2Inner_self_eq_sq,
      l2Inner_sub_left, l2Inner_sub_right, l2Inner_sub_right,
      l2Inner_smul_left, l2Inner_smul_right, l2Inner_smul_left, l2Inner_smul_right,
      l2Inner_comm valMap (z 0) (z 1)]
    have hsq : 0 ≤ l2Norm valMap (z 1 + z 0) ^ 2 := sq_nonneg _
    rw [← l2Inner_self_eq_sq, l2Inner_add_left, l2Inner_add_right, l2Inner_add_right,
      l2Inner_comm valMap (z 0) (z 1)] at hsq
    linarith
  let A : ℕ → ℝ := fun m ↦
    l2Norm valMap (z m) ^ 2 + 2 * ν * ∑ j ∈ Finset.Icc 1 m, Δt * gradNorm gradMap (z j) ^ 2
  let B : ℕ → ℝ := fun m ↦
    17 * l2Norm valMap (z 0) ^ 2 +
      28 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
      2 * T * ∑ j ∈ Finset.Icc 2 m, Δt * l2Norm valMap (τ₁ j) ^ 2 +
      14 * ν * Δt * gradNorm gradMap (τ₂ 1) ^ 2 +
      2 * ν * ∑ j ∈ Finset.Icc 2 m, Δt * gradNorm gradMap (τ₂ j) ^ 2
  have hA_nn : ∀ m, 0 ≤ A m := fun m ↦ by
    dsimp [A]
    have hsum_nn : 0 ≤ ∑ j ∈ Finset.Icc 1 m, Δt * gradNorm gradMap (z j) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ mul_nonneg hΔt_pos.le (sq_nonneg _)
    positivity
  have hB_mono : Monotone B := fun a b hab ↦ by
    dsimp [B]
    have hsub : Finset.Icc 2 a ⊆ Finset.Icc 2 b := Finset.Icc_subset_Icc_right hab
    have hs1 : ∑ j ∈ Finset.Icc 2 a, Δt * l2Norm valMap (τ₁ j) ^ 2 ≤
        ∑ j ∈ Finset.Icc 2 b, Δt * l2Norm valMap (τ₁ j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg hΔt_pos.le (sq_nonneg _)
    have hs2 : ∑ j ∈ Finset.Icc 2 a, Δt * gradNorm gradMap (τ₂ j) ^ 2 ≤
        ∑ j ∈ Finset.Icc 2 b, Δt * gradNorm gradMap (τ₂ j) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ mul_nonneg hΔt_pos.le (sq_nonneg _)
    gcongr
  have hB1_nn : 0 ≤ B 1 := by
    dsimp [B]
    simp only [show Finset.Icc 2 1 = ∅ by decide, Finset.sum_empty, mul_zero, add_zero]
    positivity
  have hA1 : A 1 ≤ B 1 := by
    dsimp [A, B]
    simp only [Finset.Icc_self, Finset.sum_singleton, show Finset.Icc 2 1 = ∅ by decide,
      Finset.sum_empty, mul_zero, add_zero]
    have hnn0 : 0 ≤ l2Norm valMap (z 0) ^ 2 := sq_nonneg _
    have hnn1 : 0 ≤ Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 := by positivity
    have hnn2 : 0 ≤ ν * Δt * gradNorm gradMap (τ₂ 1) ^ 2 := by positivity
    linarith
  have hrec : ∀ m ∈ Set.Icc 2 n, A m ≤ B m + (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, A j := by
    intro m hm
    obtain ⟨hm2, hmn⟩ := hm
    have hmM : m ≤ M := hmn.trans hnM
    have htele : ∀ k : ℕ, 2 ≤ k → k ≤ M →
        l2Norm valMap (z k) ^ 2 + l2Norm valMap ((2 : ℝ) • z k - z (k - 1)) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 k, Δt * gradNorm gradMap (z j) ^ 2 ≤
          l2Norm valMap (z 1) ^ 2 + l2Norm valMap ((2 : ℝ) • z 1 - z 0) ^ 2 +
            (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 k, l2Norm valMap (z j) ^ 2 +
            2 * T * ∑ j ∈ Finset.Icc 2 k, Δt * l2Norm valMap (τ₁ j) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 k, Δt * gradNorm gradMap (τ₂ j) ^ 2 := by
      intro k hk2 hkM
      induction k with
      | zero => omega
      | succ k ih =>
        by_cases hk1 : k = 1
        · subst hk1
          have h2 := hstep_j 2 (Finset.mem_Icc.mpr ⟨le_rfl, hkM⟩)
          simp only [Finset.Icc_self, Finset.sum_singleton, Nat.reduceSubDiff,
            Nat.sub_self] at h2 ⊢
          linarith
        · have hk2' : 2 ≤ k := by omega
          have ih' := ih hk2' (Nat.le_of_succ_le hkM)
          have hstep := hstep_j (k + 1) (Finset.mem_Icc.mpr ⟨by omega, hkM⟩)
          have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
          have hsub2 : k + 1 - 2 = k - 1 := by omega
          rw [hsub, hsub2] at hstep
          rw [hsub]
          have hIcc : Finset.Icc 2 (k + 1) = insert (k + 1) (Finset.Icc 2 k) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnotmem : k + 1 ∉ Finset.Icc 2 k := by simp
          rw [hIcc, Finset.sum_insert hnotmem, Finset.sum_insert hnotmem,
            Finset.sum_insert hnotmem, Finset.sum_insert hnotmem]
          linarith
    have htele_m := htele m hm2 hmM
    have hhat_nn : 0 ≤ l2Norm valMap ((2 : ℝ) • z m - z (m - 1)) ^ 2 := sq_nonneg _
    have hIcc1 : Finset.Icc 1 m = insert 1 (Finset.Icc 2 m) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem1 : (1 : ℕ) ∉ Finset.Icc 2 m := by simp
    have hsum_A : ∑ j ∈ Finset.Icc 2 m, l2Norm valMap (z j) ^ 2 ≤ ∑ j ∈ Finset.Icc 2 m, A j := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      dsimp [A]
      have hnn : 0 ≤ 2 * ν * ∑ i ∈ Finset.Icc 1 j, Δt * gradNorm gradMap (z i) ^ 2 :=
        mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ ↦ mul_nonneg hΔt_pos.le (sq_nonneg _))
      linarith
    have hdtT_nn : 0 ≤ 2 * Δt / T := by positivity
    have hgron_term : (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, l2Norm valMap (z j) ^ 2 ≤
        (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, A j :=
      mul_le_mul_of_nonneg_left hsum_A hdtT_nn
    have hsplit_sum : 2 * ν * ∑ j ∈ Finset.Icc 1 m, Δt * gradNorm gradMap (z j) ^ 2 =
        2 * ν * Δt * gradNorm gradMap (z 1) ^ 2 +
          2 * ν * ∑ j ∈ Finset.Icc 2 m, Δt * gradNorm gradMap (z j) ^ 2 := by
      rw [hIcc1, Finset.sum_insert hnotmem1, mul_add, ← mul_assoc]
    calc
      A m = l2Norm valMap (z m) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 1 m, Δt * gradNorm gradMap (z j) ^ 2 := rfl
      _ ≤ (l2Norm valMap (z m) ^ 2 + l2Norm valMap ((2 : ℝ) • z m - z (m - 1)) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 m, Δt * gradNorm gradMap (z j) ^ 2) +
          2 * ν * Δt * gradNorm gradMap (z 1) ^ 2 := by
          rw [hsplit_sum]
          linarith
      _ ≤ (l2Norm valMap (z 1) ^ 2 + l2Norm valMap ((2 : ℝ) • z 1 - z 0) ^ 2 +
            (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, l2Norm valMap (z j) ^ 2 +
            2 * T * ∑ j ∈ Finset.Icc 2 m, Δt * l2Norm valMap (τ₁ j) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 m, Δt * gradNorm gradMap (τ₂ j) ^ 2) +
          2 * ν * Δt * gradNorm gradMap (z 1) ^ 2 := by gcongr
      _ ≤ 7 * (l2Norm valMap (z 1) ^ 2 + 2 * ν * Δt * gradNorm gradMap (z 1) ^ 2) +
            3 * l2Norm valMap (z 0) ^ 2 +
            (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, A j +
            2 * T * ∑ j ∈ Finset.Icc 2 m, Δt * l2Norm valMap (τ₁ j) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 m, Δt * gradNorm gradMap (τ₂ j) ^ 2 := by
          have hv1_nn : 0 ≤ 2 * ν * Δt * gradNorm gradMap (z 1) ^ 2 := by positivity
          linarith
      _ ≤ 7 * (2 * l2Norm valMap (z 0) ^ 2 + 4 * Δt ^ 2 * l2Norm valMap (τ₁ 1) ^ 2 +
              2 * ν * Δt * gradNorm gradMap (τ₂ 1) ^ 2) +
            3 * l2Norm valMap (z 0) ^ 2 +
            (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, A j +
            2 * T * ∑ j ∈ Finset.Icc 2 m, Δt * l2Norm valMap (τ₁ j) ^ 2 +
            2 * ν * ∑ j ∈ Finset.Icc 2 m, Δt * gradNorm gradMap (τ₂ j) ^ 2 := by
          gcongr
      _ = B m + (2 * Δt / T) * ∑ j ∈ Finset.Icc 2 m, A j := by
          dsimp [B]
          ring
  have hnT : (n : ℝ) * Δt ≤ T := by
    have hnM' : (n : ℝ) ≤ (M : ℝ) := Nat.cast_le.mpr hnM
    calc
      (n : ℝ) * (T / (M : ℝ)) ≤ (M : ℝ) * (T / (M : ℝ)) := by gcongr
      _ = T := by field_simp [hM_pos.ne']
  exact discrete_gronwall_le_exp hT hΔt_pos hΔt_le hn1 hnT hA_nn hB_mono hB1_nn hA1 hrec

end ModelAndStability

end Papers.arxiv_2306_03550
