module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mi Zhou, "Finite-sample analysis of
   rotation operator under $l_2$ norm and $l_\infty$ norm", arXiv:2309.04867 (v1),
   https://arxiv.org/abs/2309.04867. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2309_04867/README.md.
-/

public import Papers.arxiv_2309_04867.LinfBasic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Global Convergence and Obtuse-Angle Contraction Under the $\ell_\infty$ Norm

This module establishes global geometric convergence of the normalized $\ell_\infty$
Krasnoselskii–Mann iteration for arbitrary angles $\theta \in (0, \pi)$ (and $\theta \in (0, 2\pi)$)
and step sizes $\alpha \in (0, 1)$, together with the sharp one-step contraction bound for obtuse
angles $\theta \in (\pi / 2, \pi)$ at step size $\alpha = 1 / 2$:

- Quarter-turn symmetry reduction to the right lateral face `lateralLinf2` of the unit
  $\ell_\infty$ square (`exists_rotQuarterLinf_mem_lateralLinf2`,
  `iterate_kmLinfStep_rotQuarterLinf`, `forall_norm_iterate_kmLinfStep_le_of_lateral`).
- Face-escaping lemma (`exists_iterate_kmLinfStep_norm_lt_one`) and uniform finite-horizon
  $\ell_\infty$-contraction (`exists_norm_iterate_kmLinfStep_le`) via compactness of the unit
  $\ell_\infty$ sphere, yielding global convergence `tendsto_kmLinfSeq_zero` (for
  $\theta \in (0, \pi)$), `tendsto_kmLinfSeq_zero_of_mem_Ioo` (for $\theta \in (0, 2\pi)$), and
  `tendsto_kmLinfSeq_fixedPt`.
- The obtuse-angle contraction factor `linfObtuseFactor θ = (1 + tan (3π / 4 - θ)) / 2`, strict
  positivity and sub-unit bounds (`linfObtuseFactor_pos`, `linfObtuseFactor_lt_one`), the sharp
  one-step $\ell_\infty$ contraction inequality `norm_kmLinfStep_obtuse_le`, iterate bound
  `norm_kmLinfSeq_succ_obtuse_le`, and exact sharpness witness `norm_kmLinfStep_obtuse_sharp`.

## Main declarations

- `lateralLinf2`, `lateralLinf2_def`, `mem_lateralLinf2_iff`, `norm_eq_one_of_mem_lateralLinf2`
- `exists_rotQuarterLinf_mem_lateralLinf2`, `iterate_kmLinfStep_rotQuarterLinf`,
  `forall_norm_iterate_kmLinfStep_le_of_lateral`
- `exists_iterate_kmLinfStep_norm_lt_one`, `exists_norm_iterate_kmLinfStep_le`,
  `tendsto_kmLinfSeq_zero_of_mem_Ioo`, `tendsto_kmLinfSeq_zero`, `tendsto_kmLinfSeq_fixedPt`
- `linfObtuseFactor`, `linfObtuseFactor_def`, `linfObtuseFactor_pos`, `linfObtuseFactor_lt_one`,
  `norm_kmLinfStep_obtuse_le`, `norm_kmLinfSeq_succ_obtuse_le`, `norm_kmLinfStep_obtuse_sharp`

## Source correspondence

Anchored to Section 2.3 of Mi Zhou, *"Finite-sample analysis of rotation
operator under $l_2$ norm and $l_\infty$ norm"* (`arXiv:2309.04867v1`):
- Global convergence of the $\ell_\infty$ KM iteration `\eqref{eqn:inf_KM}` for all
  $\theta \in (0, \pi)$: `exists_iterate_kmLinfStep_norm_lt_one`,
  `exists_norm_iterate_kmLinfStep_le`, `tendsto_kmLinfSeq_zero`, `tendsto_kmLinfSeq_fixedPt`.
- One-step contraction bound for $\theta \in (\pi / 2, \pi)$ at $\alpha = 1/2$:
  `linfObtuseFactor`, `linfObtuseFactor_pos`, `linfObtuseFactor_lt_one`,
  `norm_kmLinfStep_obtuse_le`, `norm_kmLinfSeq_succ_obtuse_le`, `norm_kmLinfStep_obtuse_sharp`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2309_04867

noncomputable section

/-! ### Unit-Square Lateral Face and Quarter-Turn Symmetry Reduction -/

section LateralSymmetry

/-- Right lateral face $\{x \in \mathbb{R}^2 \mid x_0 = 1,\ |x_1| \le 1\}$ of the unit
$\ell_\infty$ square. -/
@[expose] def lateralLinf2 : Set Linf2 :=
  {x : Linf2 | x 0 = 1 ∧ |x 1| ≤ 1}

/-- Definitional equality for `lateralLinf2`. -/
theorem lateralLinf2_def : lateralLinf2 = {x : Linf2 | x 0 = 1 ∧ |x 1| ≤ 1} :=
  rfl

/-- Membership characterization for `lateralLinf2`. -/
@[simp, grind =]
theorem mem_lateralLinf2_iff {x : Linf2} : x ∈ lateralLinf2 ↔ x 0 = 1 ∧ |x 1| ≤ 1 :=
  Iff.rfl

/-- Every vector on `lateralLinf2` has $\ell_\infty$ norm equal to $1$. -/
theorem norm_eq_one_of_mem_lateralLinf2 {x : Linf2} (hx : x ∈ lateralLinf2) : ‖x‖ = 1 := by
  rw [norm_linf2_eq, hx.1, abs_one]
  exact max_eq_left hx.2

/-- Every vector $x$ on the unit $\ell_\infty$ sphere can be rotated into `lateralLinf2` by at
most three quarter-turns. -/
theorem exists_rotQuarterLinf_mem_lateralLinf2 {x : Linf2} (hx : ‖x‖ = 1) :
    ∃ k : Fin 4, (rotQuarterLinf : Linf2 → Linf2)^[k.1] x ∈ lateralLinf2 := by
  rw [norm_linf2_eq] at hx
  have hx0 : |x 0| ≤ 1 := hx ▸ le_max_left _ _
  have hx1 : |x 1| ≤ 1 := hx ▸ le_max_right _ _
  rcases max_eq_iff.mp hx with ⟨h0, _⟩ | ⟨h1, _⟩
  · rcases eq_or_eq_neg_of_abs_eq h0 with h0p | h0n
    · exact ⟨0, by simp [mem_lateralLinf2_iff, h0p, hx1]⟩
    · refine ⟨2, ?_⟩
      change (rotQuarterLinf : Linf2 → Linf2) (rotQuarterLinf x) ∈ lateralLinf2
      rw [rotQuarterLinf_rotQuarterLinf, mem_lateralLinf2_iff]
      simp [h0n, hx1]
  · rcases eq_or_eq_neg_of_abs_eq h1 with h1p | h1n
    · refine ⟨3, ?_⟩
      change (rotQuarterLinf : Linf2 → Linf2)
        (rotQuarterLinf (rotQuarterLinf x)) ∈ lateralLinf2
      rw [rotQuarterLinf_rotQuarterLinf, mem_lateralLinf2_iff, rotQuarterLinf_apply]
      simp [h1p, hx0]
    · refine ⟨1, ?_⟩
      change rotQuarterLinf x ∈ lateralLinf2
      rw [mem_lateralLinf2_iff, rotQuarterLinf_apply]
      simp [h1n, hx0]

/-- Iterates of `kmLinfStep θ α` commute with iterates of `rotQuarterLinf`. -/
theorem iterate_kmLinfStep_rotQuarterLinf (θ α : ℝ) (n k : ℕ) (x : Linf2) :
    (kmLinfStep θ α)^[n] ((rotQuarterLinf : Linf2 → Linf2)^[k] x) =
      (rotQuarterLinf : Linf2 → Linf2)^[k] ((kmLinfStep θ α)^[n] x) := by
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply',
      Function.Commute.iterate_left (fun y ↦ kmLinfStep_rotQuarterLinf θ α y) n, ih]

/-- Iterates of `rotQuarterLinf` preserve the $\ell_\infty$ norm. -/
private lemma norm_iterate_rotQuarterLinf (k : ℕ) (x : Linf2) :
    ‖(rotQuarterLinf : Linf2 → Linf2)^[k] x‖ = ‖x‖ := by
  induction k with
  | zero => simp
  | succ k ih => rw [Function.iterate_succ_apply', norm_rotQuarterLinf, ih]

/-- Nonnegative scalar homogeneity for `n`-fold iterates of `kmLinfStep θ α`. -/
private lemma iterate_kmLinfStep_smul_nonneg (θ α : ℝ) {c : ℝ} (hc : 0 ≤ c) (n : ℕ) (x : Linf2) :
    (kmLinfStep θ α)^[n] (c • x) = c • (kmLinfStep θ α)^[n] x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih,
      kmLinfStep_smul_nonneg θ α hc]

/-- To prove $\|(P_\alpha)^n x\|_\infty \le C \|x\|_\infty$ for all $x \in \mathbb{R}^2$, it
suffices to prove $\|(P_\alpha)^n y\|_\infty \le C$ for all $y$ on the right lateral face
`lateralLinf2`. -/
theorem forall_norm_iterate_kmLinfStep_le_of_lateral {θ α C : ℝ} {n : ℕ}
    (hlat : ∀ y ∈ lateralLinf2, ‖(kmLinfStep θ α)^[n] y‖ ≤ C) (x : Linf2) :
    ‖(kmLinfStep θ α)^[n] x‖ ≤ C * ‖x‖ := by
  rcases eq_or_ne x 0 with rfl | hx
  · have hzero : (kmLinfStep θ α)^[n] 0 = 0 :=
      Function.IsFixedPt.iterate (kmLinfStep_zero θ α) n
    simp [hzero]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : Linf2 := (‖x‖⁻¹) • x
    have hu : ‖u‖ = 1 := by
      rw [norm_smul_of_nonneg (inv_nonneg.mpr hxpos.le), inv_mul_cancel₀ hxpos.ne']
    obtain ⟨k, hk⟩ := exists_rotQuarterLinf_mem_lateralLinf2 hu
    have hlat_u : ‖(kmLinfStep θ α)^[n] u‖ ≤ C := by
      calc ‖(kmLinfStep θ α)^[n] u‖
          = ‖(rotQuarterLinf : Linf2 → Linf2)^[k.1] ((kmLinfStep θ α)^[n] u)‖ :=
            (norm_iterate_rotQuarterLinf k.1 _).symm
        _ = ‖(kmLinfStep θ α)^[n] ((rotQuarterLinf : Linf2 → Linf2)^[k.1] u)‖ := by
            rw [iterate_kmLinfStep_rotQuarterLinf]
        _ ≤ C := hlat _ hk
    have hmul : x = ‖x‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
    calc ‖(kmLinfStep θ α)^[n] x‖
        = ‖(kmLinfStep θ α)^[n] (‖x‖ • u)‖ := by rw [← hmul]
      _ = ‖‖x‖ • (kmLinfStep θ α)^[n] u‖ := by
          rw [iterate_kmLinfStep_smul_nonneg θ α hxpos.le]
      _ = ‖x‖ * ‖(kmLinfStep θ α)^[n] u‖ := norm_smul_of_nonneg hxpos.le _
      _ ≤ ‖x‖ * C := mul_le_mul_of_nonneg_left hlat_u hxpos.le
      _ = C * ‖x‖ := mul_comm _ _

end LateralSymmetry

/-! ### Global Geometric Convergence of the $\ell_\infty$ KM Iteration -/

section GlobalConvergence

private def onSquareFace (z : Linf2) (f : Fin 2 × Bool) : Prop :=
  (if f.2 then z f.1 else -z f.1) = 1

private lemma exists_onSquareFace_of_norm_eq_one {z : Linf2} (hz : ‖z‖ = 1) :
    ∃ f : Fin 2 × Bool, onSquareFace z f := by
  rw [norm_linf2_eq] at hz
  rcases max_eq_iff.mp hz with ⟨h0, _⟩ | ⟨h1, _⟩
  · rcases eq_or_eq_neg_of_abs_eq h0 with h0p | h0n
    · exact ⟨(0, true), by simp [onSquareFace, h0p]⟩
    · exact ⟨(0, false), by simp [onSquareFace, h0n]⟩
  · rcases eq_or_eq_neg_of_abs_eq h1 with h1p | h1n
    · exact ⟨(1, true), by simp [onSquareFace, h1p]⟩
    · exact ⟨(1, false), by simp [onSquareFace, h1n]⟩

private lemma coord_signed_le_one_of_norm_le_one {z : Linf2} (hz : ‖z‖ ≤ 1) (f : Fin 2 × Bool) :
    (if f.2 then z f.1 else -z f.1) ≤ 1 := by
  rcases f with ⟨i, b⟩
  have hcoord : |z i| ≤ 1 := by
    rw [norm_linf2_eq] at hz
    fin_cases i
    · exact (le_max_left _ _).trans hz
    · exact (le_max_right _ _).trans hz
  cases b
  · exact (neg_le_abs _).trans hcoord
  · exact (le_abs_self _).trans hcoord

private lemma onSquareFace_kmLinfStep_imp {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1) {z : Linf2}
    (hz : ‖z‖ ≤ 1) {f : Fin 2 × Bool} (hstep : onSquareFace (kmLinfStep θ α z) f) :
    onSquareFace z f ∧ onSquareFace (rotLinfNormed θ z) f := by
  have hrot_norm : ‖rotLinfNormed θ z‖ ≤ 1 := by
    rwa [norm_rotLinfNormed]
  have hz_le := coord_signed_le_one_of_norm_le_one hz f
  have hr_le := coord_signed_le_one_of_norm_le_one hrot_norm f
  have hconv : (1 - α) * (if f.2 then z f.1 else -z f.1) +
      α * (if f.2 then rotLinfNormed θ z f.1 else -rotLinfNormed θ z f.1) = 1 := by
    rcases f with ⟨i, b⟩
    simp only [onSquareFace, kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      at hstep ⊢
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] at hstep ⊢ <;> linarith
  have h1a : 0 < 1 - α := sub_pos.mpr hα.2
  have ha : 0 < α := hα.1
  have hz_eq : (if f.2 then z f.1 else -z f.1) = 1 := by nlinarith
  have hr_eq : (if f.2 then rotLinfNormed θ z f.1 else -rotLinfNormed θ z f.1) = 1 := by nlinarith
  exact ⟨hz_eq, hr_eq⟩

private lemma coord_eq_of_onSquareFace {z w : Linf2} {f : Fin 2 × Bool}
    (hz : onSquareFace z f) (hw : onSquareFace w f) : w f.1 = z f.1 := by
  cases hb : f.2 <;> simp only [onSquareFace, hb, Bool.false_eq_true, ↓reduceIte] at hz hw <;>
    linarith

private lemma eq_of_onSquareFace_both {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {z : Linf2} (hz : ‖z‖ = 1) {f₁ f₂ : Fin 2 × Bool}
    (hf1 : onSquareFace (kmLinfStep θ α z) f₁) (hf2 : onSquareFace (kmLinfStep θ α z) f₂) :
    f₁ = f₂ := by
  obtain ⟨hz1, hr1⟩ := onSquareFace_kmLinfStep_imp hα hz.le hf1
  obtain ⟨hz2, hr2⟩ := onSquareFace_kmLinfStep_imp hα hz.le hf2
  by_contra hne
  have hcoord_eq : ∀ i : Fin 2, f₁.1 = f₂.1 → False := by
    intro _ hfst
    have hb : f₁.2 ≠ f₂.2 := fun heq ↦ hne (Prod.ext hfst heq)
    rcases f1b : f₁.2 with _ | _ <;> rcases f2b : f₂.2 with _ | _
    · exact hb (f1b.trans f2b.symm)
    · simp only [onSquareFace, f1b, f2b, hfst, Bool.false_eq_true, ↓reduceIte] at hz1 hz2
      linarith
    · simp only [onSquareFace, f1b, f2b, hfst, Bool.false_eq_true, ↓reduceIte] at hz1 hz2
      linarith
    · exact hb (f1b.trans f2b.symm)
  have hrot_eq : rotLinfNormed θ z = z := by
    by_cases hfst : f₁.1 = f₂.1
    · exact False.elim (hcoord_eq f₁.1 hfst)
    · have h1 := coord_eq_of_onSquareFace hz1 hr1
      have h2 := coord_eq_of_onSquareFace hz2 hr2
      rcases f₁ with ⟨i₁, b₁⟩
      rcases f₂ with ⟨i₂, b₂⟩
      dsimp at hfst h1 h2
      fin_cases i₁ <;> fin_cases i₂
      · exact False.elim (hfst rfl)
      · exact linf2_ext h1 h2
      · exact linf2_ext h2 h1
      · exact False.elim (hfst rfl)
  have hz0 : z = 0 := (rotLinfNormed_eq_self_iff hθ z).mp hrot_eq
  rw [hz0, norm_zero] at hz
  norm_num at hz

private lemma rotQuarterLinf_face_step {θ α : ℝ} (hα : α ∈ Set.Ioo 0 1) (u : Linf2)
    (hu_lat : u ∈ lateralLinf2) (hrot0 : (rotLinfNormed θ u) 0 = 1) :
    kmLinfStep θ α u ∈ lateralLinf2 ∧
      α * (Real.sqrt 2 / 2) * |Real.sin θ| ≤ |kmLinfStep θ α u 1 - u 1| := by
  have hu_norm : ‖u‖ = 1 := norm_eq_one_of_mem_lateralLinf2 hu_lat
  have hu_ne : u ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hu_norm
    norm_num at hu_norm
  have hrot_norm : ‖rotLinfNormed θ u‖ = 1 := by
    rw [norm_rotLinfNormed, hu_norm]
  have hr1 : |rotLinfNormed θ u 1| ≤ 1 := by
    rw [norm_linf2_eq] at hrot_norm
    exact hrot_norm ▸ le_max_right _ _
  have hstep0 : kmLinfStep θ α u 0 = 1 := by
    simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hu_lat.1, hrot0]
    ring
  have hstep1 : |kmLinfStep θ α u 1| ≤ 1 := by
    have h1a : 0 ≤ 1 - α := (sub_pos.mpr hα.2).le
    have ha : 0 ≤ α := hα.1.le
    calc |kmLinfStep θ α u 1|
        = |(1 - α) * u 1 + α * rotLinfNormed θ u 1| := by simp [kmLinfStep_apply]
      _ ≤ |(1 - α) * u 1| + |α * rotLinfNormed θ u 1| := abs_add_le _ _
      _ = (1 - α) * |u 1| + α * |rotLinfNormed θ u 1| := by
          rw [abs_mul, abs_mul, abs_of_nonneg h1a, abs_of_nonneg ha]
      _ ≤ (1 - α) * 1 + α * 1 := by gcongr; exact hu_lat.2
      _ = 1 := by ring
  have hdet : rotLinfNormed θ u 1 - u 1 =
      gammaLinf θ u * Real.sin θ * (u 0 ^ 2 + u 1 ^ 2) := by
    have hlhs : rotLinfNormed θ u 1 - u 1 =
        u 0 * rotLinfNormed θ u 1 - u 1 * rotLinfNormed θ u 0 := by
      rw [hu_lat.1, hrot0]
      ring
    rw [hlhs, rotLinfNormed_apply]
    simp only [PiLp.smul_apply, smul_eq_mul, rotLinf_zero, rotLinf_one]
    ring
  have hγ : Real.sqrt 2 / 2 ≤ gammaLinf θ u := (gammaLinf_bounds hu_ne).1
  have hγ_nn : 0 ≤ gammaLinf θ u := by
    rw [gammaLinf_def]
    exact div_nonneg (norm_nonneg _) (norm_nonneg _)
  have hu_sq : 1 ≤ u 0 ^ 2 + u 1 ^ 2 := by
    rw [hu_lat.1]
    nlinarith [sq_nonneg (u 1)]
  have hdiff : kmLinfStep θ α u 1 - u 1 = α * (rotLinfNormed θ u 1 - u 1) := by
    simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  refine ⟨⟨hstep0, hstep1⟩, ?_⟩
  rw [hdiff, abs_mul, abs_of_nonneg hα.1.le, hdet, abs_mul, abs_mul,
    abs_of_nonneg (by positivity : 0 ≤ u 0 ^ 2 + u 1 ^ 2), abs_of_nonneg hγ_nn]
  have hsin_nn : 0 ≤ |Real.sin θ| := abs_nonneg _
  have h1 : Real.sqrt 2 / 2 * |Real.sin θ| ≤ gammaLinf θ u * |Real.sin θ| :=
    mul_le_mul_of_nonneg_right hγ hsin_nn
  have h2 : Real.sqrt 2 / 2 * |Real.sin θ| * 1 ≤
      gammaLinf θ u * |Real.sin θ| * (u 0 ^ 2 + u 1 ^ 2) :=
    mul_le_mul h1 hu_sq zero_le_one (mul_nonneg hγ_nn hsin_nn)
  calc α * (Real.sqrt 2 / 2) * |Real.sin θ|
      = α * (Real.sqrt 2 / 2 * |Real.sin θ| * 1) := by ring
    _ ≤ α * (gammaLinf θ u * |Real.sin θ| * (u 0 ^ 2 + u 1 ^ 2)) :=
      mul_le_mul_of_nonneg_left h2 hα.1.le

private lemma exists_rotQuarterLinf_right_face (f : Fin 2 × Bool) :
    ∃ k : Fin 4, ∀ z : Linf2,
      ((rotQuarterLinf : Linf2 → Linf2)^[k.1] z ∈ lateralLinf2 ↔
        ‖z‖ ≤ 1 ∧ onSquareFace z f) := by
  rcases f with ⟨i, b⟩
  fin_cases i <;> cases b
  · refine ⟨2, fun z ↦ ?_⟩
    have hit : (rotQuarterLinf : Linf2 → Linf2)^[(2 : Fin 4).1] z = -z := by
      rw [show (2 : Fin 4).1 = 2 from rfl, Function.iterate_succ_apply', Function.iterate_one,
        rotQuarterLinf_rotQuarterLinf]
    rw [hit, mem_lateralLinf2_iff, norm_linf2_eq, max_le_iff, onSquareFace]
    change -z 0 = 1 ∧ |-z 1| ≤ 1 ↔ (|z 0| ≤ 1 ∧ |z 1| ≤ 1) ∧ -z 0 = 1
    rw [abs_neg]
    constructor
    · intro ⟨h0, h1⟩
      exact ⟨⟨by rw [← abs_neg, h0, abs_one], h1⟩, h0⟩
    · intro ⟨⟨_, h1⟩, h0⟩
      exact ⟨h0, h1⟩
  · refine ⟨0, fun z ↦ ?_⟩
    change z ∈ lateralLinf2 ↔ _
    rw [mem_lateralLinf2_iff, norm_linf2_eq, max_le_iff, onSquareFace]
    change z 0 = 1 ∧ |z 1| ≤ 1 ↔ (|z 0| ≤ 1 ∧ |z 1| ≤ 1) ∧ z 0 = 1
    constructor
    · intro ⟨h0, h1⟩
      exact ⟨⟨by rw [h0, abs_one], h1⟩, h0⟩
    · intro ⟨⟨_, h1⟩, h0⟩
      exact ⟨h0, h1⟩
  · refine ⟨1, fun z ↦ ?_⟩
    have hit : (rotQuarterLinf : Linf2 → Linf2)^[(1 : Fin 4).1] z = mkLinf2 (-z 1) (z 0) := rfl
    rw [hit, mem_lateralLinf2_iff, norm_linf2_eq, max_le_iff, onSquareFace]
    change -z 1 = 1 ∧ |z 0| ≤ 1 ↔ (|z 0| ≤ 1 ∧ |z 1| ≤ 1) ∧ -z 1 = 1
    constructor
    · intro ⟨h1, h0⟩
      exact ⟨⟨h0, by rw [← abs_neg, h1, abs_one]⟩, h1⟩
    · intro ⟨⟨h0, _⟩, h1⟩
      exact ⟨h1, h0⟩
  · refine ⟨3, fun z ↦ ?_⟩
    have hit : (rotQuarterLinf : Linf2 → Linf2)^[(3 : Fin 4).1] z = mkLinf2 (z 1) (-z 0) := by
      rw [show (3 : Fin 4).1 = 3 from rfl, Function.iterate_succ_apply',
        show (rotQuarterLinf : Linf2 → Linf2)^[2] z = -z from by
          rw [Function.iterate_succ_apply', Function.iterate_one, rotQuarterLinf_rotQuarterLinf],
        rotQuarterLinf_apply]
      simp
    rw [hit, mem_lateralLinf2_iff, norm_linf2_eq, max_le_iff, onSquareFace]
    change z 1 = 1 ∧ |-z 0| ≤ 1 ↔ (|z 0| ≤ 1 ∧ |z 1| ≤ 1) ∧ z 1 = 1
    rw [abs_neg]
    constructor
    · intro ⟨h1, h0⟩
      exact ⟨⟨h0, by rw [h1, abs_one]⟩, h1⟩
    · intro ⟨⟨h0, _⟩, h1⟩
      exact ⟨h1, h0⟩

/-- For every angle $\theta \in (0, 2\pi)$, step size $\alpha \in (0, 1)$, and unit vector
$x \in \mathbb{R}^2$ ($\|x\|_\infty = 1$), some finite iterate $(P_\alpha)^n(x)$ strictly enters
the interior of the unit $\ell_\infty$ ball: $\|(P_\alpha)^n(x)\|_\infty < 1$. -/
theorem exists_iterate_kmLinfStep_norm_lt_one {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) {x : Linf2} (hx : ‖x‖ = 1) :
    ∃ n : ℕ, ‖(kmLinfStep θ α)^[n] x‖ < 1 := by
  by_cases hpi : θ = Real.pi
  · subst hpi
    refine ⟨1, ?_⟩
    have hrx : rotLinf Real.pi x = -x := linf2_ext
      (by rw [rotLinf_zero, Real.cos_pi, Real.sin_pi]; simp)
      (by rw [rotLinf_one, Real.cos_pi, Real.sin_pi]; simp)
    have hrot_pi : rotLinfNormed Real.pi x = -x := by
      rw [rotLinfNormed_apply, gammaLinf_def, hrx, norm_neg, hx, div_self one_ne_zero, one_smul]
    rw [Function.iterate_one, kmLinfStep_apply, hrot_pi]
    have hsmul : (1 - α) • x + α • (-x) = (1 - 2 * α) • x := by module
    rw [hsmul, norm_smul, Real.norm_eq_abs, hx, mul_one, abs_lt]
    constructor <;> linarith [hα.1, hα.2]
  · have hsin : Real.sin θ ≠ 0 := by
      intro h0
      rcases lt_or_gt_of_ne hpi with hlt | hgt
      · exact (Real.sin_pos_of_pos_of_lt_pi hθ.1 hlt).ne' h0
      · have hneg : Real.sin θ < 0 := by
          have := Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hgt) (by linarith [hθ.2])
          simpa [Real.sin_sub] using this
        exact hneg.ne h0
    by_contra! hge
    have hnorm_all : ∀ n : ℕ, ‖(kmLinfStep θ α)^[n] x‖ = 1 := by
      intro n
      refine le_antisymm ?_ (hge n)
      induction n with
      | zero => simpa using hx.le
      | succ m ih =>
        rw [Function.iterate_succ_apply']
        exact (norm_kmLinfStep_le θ ⟨hα.1.le, hα.2.le⟩ _).trans ih
    set x₁ : Linf2 := kmLinfStep θ α x
    have hx1 : ‖x₁‖ = 1 := by simpa [x₁] using hnorm_all 1
    obtain ⟨f, hf1⟩ := exists_onSquareFace_of_norm_eq_one hx1
    have hface_all : ∀ n : ℕ, onSquareFace ((kmLinfStep θ α)^[n + 1] x) f := by
      intro n
      induction n with
      | zero => exact hf1
      | succ m ih =>
        have hsucc : (kmLinfStep θ α)^[m + 2] x = kmLinfStep θ α ((kmLinfStep θ α)^[m + 1] x) :=
          Function.iterate_succ_apply' _ _ _
        obtain ⟨g, hg⟩ := exists_onSquareFace_of_norm_eq_one (hnorm_all (m + 2))
        have hg_prev : onSquareFace ((kmLinfStep θ α)^[m + 1] x) g :=
          (onSquareFace_kmLinfStep_imp hα (hnorm_all (m + 1)).le (hsucc ▸ hg)).1
        have huniq : g = f := by
          rcases m with _ | m'
          · exact eq_of_onSquareFace_both hθ hα hx hg_prev ih
          · have hg' : onSquareFace (kmLinfStep θ α ((kmLinfStep θ α)^[m' + 1] x)) g := by
              rw [← Function.iterate_succ_apply' (kmLinfStep θ α) (m' + 1) x]
              exact hg_prev
            have ih' : onSquareFace (kmLinfStep θ α ((kmLinfStep θ α)^[m' + 1] x)) f := by
              rw [← Function.iterate_succ_apply' (kmLinfStep θ α) (m' + 1) x]
              exact ih
            exact eq_of_onSquareFace_both hθ hα (hnorm_all (m' + 1)) hg' ih'
        exact huniq ▸ hg
    obtain ⟨k, hk⟩ := exists_rotQuarterLinf_right_face f
    set u : ℕ → Linf2 := fun n ↦ (rotQuarterLinf : Linf2 → Linf2)^[k.1] ((kmLinfStep θ α)^[n + 1] x)
    have hu_lat : ∀ n : ℕ, u n ∈ lateralLinf2 := fun n ↦
      (hk ((kmLinfStep θ α)^[n + 1] x)).mpr ⟨(hnorm_all (n + 1)).le, hface_all n⟩
    have hu_succ : ∀ n : ℕ, u (n + 1) = kmLinfStep θ α (u n) := by
      intro n
      simp only [u]
      have hcomm : (rotQuarterLinf : Linf2 → Linf2)^[k.1] ((kmLinfStep θ α)^[n + 2] x) =
          (kmLinfStep θ α)^[n + 2] ((rotQuarterLinf : Linf2 → Linf2)^[k.1] x) :=
        (iterate_kmLinfStep_rotQuarterLinf θ α (n + 2) k.1 x).symm
      rw [hcomm, Function.iterate_succ_apply', iterate_kmLinfStep_rotQuarterLinf]
    have hu_rot0 : ∀ n : ℕ, (rotLinfNormed θ (u n)) 0 = 1 := by
      intro n
      have hface_succ : onSquareFace ((kmLinfStep θ α)^[n + 2] x) f := hface_all (n + 1)
      have hsucc_eq : (kmLinfStep θ α)^[n + 2] x = kmLinfStep θ α ((kmLinfStep θ α)^[n + 1] x) :=
        Function.iterate_succ_apply' _ _ _
      have hr_face : onSquareFace (rotLinfNormed θ ((kmLinfStep θ α)^[n + 1] x)) f :=
        (onSquareFace_kmLinfStep_imp hα (hnorm_all (n + 1)).le (hsucc_eq ▸ hface_succ)).2
      have hr_norm : ‖rotLinfNormed θ ((kmLinfStep θ α)^[n + 1] x)‖ ≤ 1 := by
        rw [norm_rotLinfNormed, hnorm_all (n + 1)]
      have hmem :
          (rotQuarterLinf : Linf2 → Linf2)^[k.1] (rotLinfNormed θ ((kmLinfStep θ α)^[n + 1] x)) ∈
            lateralLinf2 :=
        (hk _).mpr ⟨hr_norm, hr_face⟩
      have hcomm_rot :
          (rotQuarterLinf : Linf2 → Linf2)^[k.1] (rotLinfNormed θ ((kmLinfStep θ α)^[n + 1] x)) =
            rotLinfNormed θ (u n) :=
        Function.Commute.iterate_left (fun y ↦ (rotLinfNormed_rotQuarterLinf θ y).symm) k.1
          ((kmLinfStep θ α)^[n + 1] x)
      exact (hcomm_rot ▸ hmem).1
    set δ : ℝ := α * (Real.sqrt 2 / 2) * |Real.sin θ|
    have hδ_pos : 0 < δ := by
      have hsin_abs : 0 < |Real.sin θ| := abs_pos.mpr hsin
      positivity [hα.1]
    have hstep_y : ∀ n : ℕ, δ ≤ |u (n + 1) 1 - u n 1| := fun n ↦ by
      rw [hu_succ n]
      exact (rotQuarterLinf_face_step hα (u n) (hu_lat n) (hu_rot0 n)).2
    have hrot_pos : ∀ n : ℕ, 0 < Real.sin θ → δ ≤ u (n + 1) 1 - u n 1 := by
      intro n hsin_pos
      have hdet : rotLinfNormed θ (u n) 1 - u n 1 =
          gammaLinf θ (u n) * Real.sin θ * (u n 0 ^ 2 + u n 1 ^ 2) := by
        have hlhs : rotLinfNormed θ (u n) 1 - u n 1 =
            u n 0 * rotLinfNormed θ (u n) 1 - u n 1 * rotLinfNormed θ (u n) 0 := by
          rw [(hu_lat n).1, hu_rot0 n]
          ring
        rw [hlhs, rotLinfNormed_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, rotLinf_zero, rotLinf_one]
        ring
      have hγ_nonneg : 0 ≤ gammaLinf θ (u n) := by
        rw [gammaLinf_def]
        exact div_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnonneg : 0 ≤ u (n + 1) 1 - u n 1 := by
        rw [hu_succ n]
        have hdiff : kmLinfStep θ α (u n) 1 - u n 1 = α * (rotLinfNormed θ (u n) 1 - u n 1) := by
          simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hdiff, hdet]
        have h1 : 0 ≤ u n 0 ^ 2 + u n 1 ^ 2 := by positivity
        exact mul_nonneg hα.1.le (mul_nonneg (mul_nonneg hγ_nonneg hsin_pos.le) h1)
      simpa [abs_of_nonneg hnonneg] using hstep_y n
    have hrot_neg : ∀ n : ℕ, Real.sin θ < 0 → δ ≤ u n 1 - u (n + 1) 1 := by
      intro n hsin_neg
      have hdet : rotLinfNormed θ (u n) 1 - u n 1 =
          gammaLinf θ (u n) * Real.sin θ * (u n 0 ^ 2 + u n 1 ^ 2) := by
        have hlhs : rotLinfNormed θ (u n) 1 - u n 1 =
            u n 0 * rotLinfNormed θ (u n) 1 - u n 1 * rotLinfNormed θ (u n) 0 := by
          rw [(hu_lat n).1, hu_rot0 n]
          ring
        rw [hlhs, rotLinfNormed_apply]
        simp only [PiLp.smul_apply, smul_eq_mul, rotLinf_zero, rotLinf_one]
        ring
      have hγ_nonneg : 0 ≤ gammaLinf θ (u n) := by
        rw [gammaLinf_def]
        exact div_nonneg (norm_nonneg _) (norm_nonneg _)
      have hnonpos : u (n + 1) 1 - u n 1 ≤ 0 := by
        rw [hu_succ n]
        have hdiff : kmLinfStep θ α (u n) 1 - u n 1 = α * (rotLinfNormed θ (u n) 1 - u n 1) := by
          simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
          ring
        rw [hdiff, hdet]
        have h1 : 0 ≤ u n 0 ^ 2 + u n 1 ^ 2 := by positivity
        exact mul_nonpos_of_nonneg_of_nonpos hα.1.le
          (mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hγ_nonneg hsin_neg.le) h1)
      have hneg_abs : |u (n + 1) 1 - u n 1| = u n 1 - u (n + 1) 1 := by
        rw [abs_of_nonpos hnonpos]
        ring
      simpa [hneg_abs] using hstep_y n
    obtain ⟨N, hN⟩ := exists_nat_gt (2 / δ)
    have hN_mul : 2 < (N : ℝ) * δ := (div_lt_iff₀ hδ_pos).mp hN
    rcases lt_or_gt_of_ne hsin with hsin_neg | hsin_pos
    · have hdrift : ∀ m : ℕ, (m : ℝ) * δ ≤ u 0 1 - u m 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hm : δ ≤ u m 1 - u (m + 1) 1 := hrot_neg m hsin_neg
          push_cast
          linarith
      have hdriftN := hdrift N
      have h0 : u 0 1 ≤ 1 := (abs_le.mp (hu_lat 0).2).2
      have hN1 : -1 ≤ u N 1 := (abs_le.mp (hu_lat N).2).1
      linarith
    · have hdrift : ∀ m : ℕ, (m : ℝ) * δ ≤ u m 1 - u 0 1 := by
        intro m
        induction m with
        | zero => simp
        | succ m ih =>
          have hm : δ ≤ u (m + 1) 1 - u m 1 := hrot_pos m hsin_pos
          push_cast
          linarith
      have hdriftN := hdrift N
      have h0 : -1 ≤ u 0 1 := (abs_le.mp (hu_lat 0).2).1
      have hN1 : u N 1 ≤ 1 := (abs_le.mp (hu_lat N).2).2
      linarith

private lemma antitone_norm_iterate_kmLinfStep {θ : ℝ} {α : ℝ} (hα : α ∈ Set.Icc 0 1)
    (x : Linf2) {m n : ℕ} (hmn : m ≤ n) :
    ‖(kmLinfStep θ α)^[n] x‖ ≤ ‖(kmLinfStep θ α)^[m] x‖ := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hmn
  induction d with
  | zero => simp
  | succ j ih =>
    rw [← Nat.add_assoc, Function.iterate_succ_apply']
    exact (norm_kmLinfStep_le θ hα _).trans (ih (Nat.le_add_right m j))

/-- Uniform finite-horizon contraction for `kmLinfStep θ α`: for every $\theta \in (0, 2\pi)$ and
$\alpha \in (0, 1)$, there exist a horizon $N \ge 1$ and contraction factor $\rho \in [0, 1)$
such that $\|(P_\alpha)^N(x)\|_\infty \le \rho \|x\|_\infty$ for all $x \in \mathbb{R}^2$. -/
theorem exists_norm_iterate_kmLinfStep_le {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) :
    ∃ (N : ℕ) (ρ : ℝ), 0 < N ∧ 0 ≤ ρ ∧ ρ < 1 ∧
      ∀ x : Linf2, ‖(kmLinfStep θ α)^[N] x‖ ≤ ρ * ‖x‖ := by
  classical
  have hS_compact : IsCompact (Metric.sphere (0 : Linf2) 1) :=
    isCompact_sphere (0 : Linf2) 1
  have hS_nonempty : (Metric.sphere (0 : Linf2) 1).Nonempty := by
    refine ⟨mkLinf2 1 0, ?_⟩
    rw [Metric.mem_sphere, dist_zero_right, norm_linf2_eq]
    simp
  let U : ℕ → Set Linf2 := fun n ↦ {x : Linf2 | ‖(kmLinfStep θ α)^[n] x‖ < 1}
  have hU_open : ∀ n : ℕ, IsOpen (U n) := fun n ↦
    isOpen_lt ((continuous_kmLinfStep θ α).iterate n).norm continuous_const
  have hcover : Metric.sphere (0 : Linf2) 1 ⊆ ⋃ n : ℕ, U n := by
    intro x hx
    rw [Metric.mem_sphere, dist_zero_right] at hx
    obtain ⟨n, hn⟩ := exists_iterate_kmLinfStep_norm_lt_one hθ hα hx
    exact Set.mem_iUnion.mpr ⟨n, hn⟩
  obtain ⟨t, ht⟩ := hS_compact.elim_finite_subcover U hU_open hcover
  set N : ℕ := t.sup id + 1
  have hN_pos : 0 < N := Nat.succ_pos _
  have hlt_one : ∀ x ∈ Metric.sphere (0 : Linf2) 1, ‖(kmLinfStep θ α)^[N] x‖ < 1 := by
    intro x hx
    obtain ⟨n, hnt, hnx⟩ := Set.mem_iUnion₂.mp (ht hx)
    have hnN : n ≤ N := (Finset.le_sup (f := id) hnt).trans (Nat.le_succ _)
    exact (antitone_norm_iterate_kmLinfStep ⟨hα.1.le, hα.2.le⟩ x hnN).trans_lt hnx
  have hcont : ContinuousOn (fun x : Linf2 ↦ ‖(kmLinfStep θ α)^[N] x‖)
      (Metric.sphere (0 : Linf2) 1) :=
    ((continuous_kmLinfStep θ α).iterate N).norm.continuousOn
  obtain ⟨xMax, hxMax_mem, hxMax⟩ := hS_compact.exists_isMaxOn hS_nonempty hcont
  set ρ : ℝ := ‖(kmLinfStep θ α)^[N] xMax‖
  refine ⟨N, ρ, hN_pos, norm_nonneg _, hlt_one xMax hxMax_mem, fun x ↦ ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · have hzero : (kmLinfStep θ α)^[N] 0 = 0 :=
      Function.IsFixedPt.iterate (kmLinfStep_zero θ α) N
    simp [hzero]
  · have hxpos : 0 < ‖x‖ := norm_pos_iff.mpr hx
    set u : Linf2 := (‖x‖⁻¹) • x
    have hu_mem : u ∈ Metric.sphere (0 : Linf2) 1 := by
      rw [Metric.mem_sphere, dist_zero_right, norm_smul_of_nonneg (inv_nonneg.mpr hxpos.le),
        inv_mul_cancel₀ hxpos.ne']
    have hu_le : ‖(kmLinfStep θ α)^[N] u‖ ≤ ρ := hxMax hu_mem
    have hmul : x = ‖x‖ • u := by
      simp [u, smul_smul, mul_inv_cancel₀ hxpos.ne']
    calc ‖(kmLinfStep θ α)^[N] x‖
        = ‖(kmLinfStep θ α)^[N] (‖x‖ • u)‖ := by rw [← hmul]
      _ = ‖‖x‖ • (kmLinfStep θ α)^[N] u‖ := by
          rw [iterate_kmLinfStep_smul_nonneg θ α hxpos.le]
      _ = ‖x‖ * ‖(kmLinfStep θ α)^[N] u‖ := norm_smul_of_nonneg hxpos.le _
      _ ≤ ‖x‖ * ρ := mul_le_mul_of_nonneg_left hu_le hxpos.le
      _ = ρ * ‖x‖ := mul_comm _ _

/-- Global convergence of the $\ell_\infty$ Krasnoselskii–Mann sequence `kmLinfSeq θ α x₁` to
$0$ for every $\theta \in (0, 2\pi)$, $\alpha \in (0, 1)$, and $x_1 \in \mathbb{R}^2$. -/
theorem tendsto_kmLinfSeq_zero_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Linf2) :
    Filter.Tendsto (kmLinfSeq θ α x₁) Filter.atTop (nhds 0) := by
  obtain ⟨N, ρ, hN_pos, hρ0, hρ1, hN_bound⟩ := exists_norm_iterate_kmLinfStep_le hθ hα
  have hpow_block : ∀ q : ℕ, ‖(kmLinfStep θ α)^[N * q] x₁‖ ≤ ρ ^ q * ‖x₁‖ := by
    intro q
    induction q with
    | zero => simp
    | succ m ih =>
      rw [show N * (m + 1) = N + N * m by ring, Function.iterate_add_apply]
      calc ‖(kmLinfStep θ α)^[N] ((kmLinfStep θ α)^[N * m] x₁)‖
          ≤ ρ * ‖(kmLinfStep θ α)^[N * m] x₁‖ := hN_bound _
        _ ≤ ρ * (ρ ^ m * ‖x₁‖) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (m + 1) * ‖x₁‖ := by rw [pow_succ']; ring
  have hnorm_bound : ∀ k : ℕ, ‖kmLinfSeq θ α x₁ k‖ ≤ ρ ^ ((k - 1) / N) * ‖x₁‖ := by
    intro k
    rw [kmLinfSeq_const_eq_iterate]
    have hle : N * ((k - 1) / N) ≤ k - 1 := Nat.mul_div_le (k - 1) N
    have hant := antitone_norm_iterate_kmLinfStep (θ := θ) ⟨hα.1.le, hα.2.le⟩ x₁ hle
    exact hant.trans (hpow_block ((k - 1) / N))
  have hq_tendsto : Filter.Tendsto (fun k : ℕ ↦ (k - 1) / N) Filter.atTop Filter.atTop := by
    rw [Filter.tendsto_atTop_atTop]
    intro b
    refine ⟨N * b + 1, fun k hk ↦ ?_⟩
    exact (Nat.le_div_iff_mul_le hN_pos).mpr (by rw [mul_comm]; omega)
  have hrhs_tendsto : Filter.Tendsto (fun k : ℕ ↦ ρ ^ ((k - 1) / N) * ‖x₁‖)
      Filter.atTop (nhds 0) := by
    have hpow : Filter.Tendsto (fun m : ℕ ↦ ρ ^ m) Filter.atTop (nhds 0) :=
      tendsto_pow_atTop_nhds_zero_of_lt_one hρ0 hρ1
    simpa using (hpow.comp hq_tendsto).mul_const ‖x₁‖
  rw [tendsto_zero_iff_norm_tendsto_zero]
  exact squeeze_zero (fun _ ↦ norm_nonneg _) hnorm_bound hrhs_tendsto

/-- Global convergence of the $\ell_\infty$ Krasnoselskii–Mann sequence `kmLinfSeq θ α x₁` to
the unique fixed point $0$ for every $\theta \in (0, \pi)$, $\alpha \in (0, 1)$, and
$x_1 \in \mathbb{R}^2$. -/
theorem tendsto_kmLinfSeq_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Linf2) :
    Filter.Tendsto (kmLinfSeq θ α x₁) Filter.atTop (nhds 0) :=
  tendsto_kmLinfSeq_zero_of_mem_Ioo ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩ hα x₁

/-- Convergence of the $\ell_\infty$ Krasnoselskii–Mann sequence `kmLinfSeq θ α x₁` to the
unique fixed point $x^* \in \mathrm{Fix}(R(\theta))$ for $\theta \in (0, \pi)$ and
$\alpha \in (0, 1)$. -/
theorem tendsto_kmLinfSeq_fixedPt {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 Real.pi)
    {α : ℝ} (hα : α ∈ Set.Ioo 0 1) (x₁ : Linf2) {xStar : Linf2}
    (hxStar : xStar ∈ Function.fixedPoints (rotLinf θ)) :
    Filter.Tendsto (kmLinfSeq θ α x₁) Filter.atTop (nhds xStar) := by
  have hθ' : θ ∈ Set.Ioo 0 (2 * Real.pi) := ⟨hθ.1, by linarith [hθ.2, Real.pi_pos]⟩
  rw [fixedPoints_rotLinf_eq_zero hθ', Set.mem_singleton_iff] at hxStar
  subst hxStar
  exact tendsto_kmLinfSeq_zero hθ hα x₁

end GlobalConvergence

/-! ### Sharp One-Step Contraction for Obtuse Angles $\theta \in (\pi / 2, \pi)$ -/

section ObtuseContraction

/-- One-step $\ell_\infty$ contraction factor
$\frac{1 + \tan(3\pi / 4 - \theta)}{2}$ for $\theta \in (\pi / 2, \pi)$ at step size
$\alpha = 1 / 2$. -/
@[expose] def linfObtuseFactor (θ : ℝ) : ℝ :=
  (1 + Real.tan (3 * Real.pi / 4 - θ)) / 2

/-- Definitional equality for `linfObtuseFactor`. -/
theorem linfObtuseFactor_def (θ : ℝ) :
    linfObtuseFactor θ = (1 + Real.tan (3 * Real.pi / 4 - θ)) / 2 :=
  rfl

private lemma tan_obtuse_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    Real.tan (3 * Real.pi / 4 - θ) ∈ Set.Ioo (-1 : ℝ) 1 := by
  have harg : 3 * Real.pi / 4 - θ ∈ Set.Ioo (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨by linarith [hθ.2], by linarith [hθ.1]⟩
  have hlo : -(Real.pi / 2) < -(Real.pi / 4) := by linarith [Real.pi_pos]
  have hhi : Real.pi / 4 < Real.pi / 2 := by linarith [Real.pi_pos]
  have hlt := Real.strictMonoOn_tan ⟨hlo, by linarith [Real.pi_pos]⟩
    ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩ harg.1
  have hgt := Real.strictMonoOn_tan
    ⟨by linarith [harg.1, Real.pi_pos], by linarith [harg.2, Real.pi_pos]⟩
    ⟨by linarith [Real.pi_pos], hhi⟩ harg.2
  rw [Real.tan_neg, Real.tan_pi_div_four] at hlt
  rw [Real.tan_pi_div_four] at hgt
  exact ⟨hlt, hgt⟩

/-- Positivity of `linfObtuseFactor θ` for every $\theta \in (\pi / 2, \pi)$. -/
theorem linfObtuseFactor_pos {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    0 < linfObtuseFactor θ := by
  have htan := (tan_obtuse_mem_Ioo hθ).1
  rw [linfObtuseFactor_def]
  linarith

/-- Strict contraction bound `linfObtuseFactor θ < 1` for every $\theta \in (\pi / 2, \pi)$. -/
theorem linfObtuseFactor_lt_one {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    linfObtuseFactor θ < 1 := by
  have htan := (tan_obtuse_mem_Ioo hθ).2
  rw [linfObtuseFactor_def]
  linarith

private lemma tan_add_tan_le_one_add_tan {a b c : ℝ}
    (hc_lo : -(Real.pi / 4) < c) (hc_hi : c < Real.pi / 4)
    (ha_lo : c ≤ a) (ha_hi : a ≤ Real.pi / 4)
    (hb_lo : c ≤ b) (hb_hi : b ≤ Real.pi / 4)
    (hsum : a + b = c + Real.pi / 4) :
    0 < Real.tan a + Real.tan b ∧ Real.tan a + Real.tan b ≤ 1 + Real.tan c := by
  have ha_open : a ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hb_open : b ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hc_open : c ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hpi4_open : Real.pi / 4 ∈ Set.Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hcos_a : 0 < Real.cos a := Real.cos_pos_of_mem_Ioo ha_open
  have hcos_b : 0 < Real.cos b := Real.cos_pos_of_mem_Ioo hb_open
  have hcos_c : 0 < Real.cos c := Real.cos_pos_of_mem_Ioo hc_open
  have hcos_pi4 : 0 < Real.cos (Real.pi / 4) := Real.cos_pos_of_mem_Ioo hpi4_open
  have hsum_pos : 0 < a + b := by linarith
  have hsum_lt : a + b < Real.pi / 2 := by linarith
  have hsin_sum : 0 < Real.sin (a + b) :=
    Real.sin_pos_of_pos_of_lt_pi hsum_pos (by linarith [Real.pi_pos])
  have hid_ab : Real.tan a + Real.tan b =
      2 * Real.sin (a + b) / (Real.cos (a + b) + Real.cos (a - b)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_add_div _ _ hcos_a.ne' hcos_b.ne',
      ← Real.sin_add]
    have hcos_prod : 2 * (Real.cos a * Real.cos b) = Real.cos (a + b) + Real.cos (a - b) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    rw [← hcos_prod]
    field_simp [hcos_a.ne', hcos_b.ne']
  have hid_cpi4 : Real.tan c + Real.tan (Real.pi / 4) =
      2 * Real.sin (c + Real.pi / 4) /
        (Real.cos (c + Real.pi / 4) + Real.cos (c - Real.pi / 4)) := by
    rw [Real.tan_eq_sin_div_cos, Real.tan_eq_sin_div_cos, div_add_div _ _ hcos_c.ne' hcos_pi4.ne',
      ← Real.sin_add]
    have hcos_prod : 2 * (Real.cos c * Real.cos (Real.pi / 4)) =
        Real.cos (c + Real.pi / 4) + Real.cos (c - Real.pi / 4) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    rw [← hcos_prod]
    field_simp [hcos_c.ne', hcos_pi4.ne']
  have hden_ab : 0 < Real.cos (a + b) + Real.cos (a - b) := by
    have hcos_prod : 2 * (Real.cos a * Real.cos b) = Real.cos (a + b) + Real.cos (a - b) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    linarith [mul_pos hcos_a hcos_b]
  have hden_cpi4 : 0 < Real.cos (c + Real.pi / 4) + Real.cos (c - Real.pi / 4) := by
    have hcos_prod : 2 * (Real.cos c * Real.cos (Real.pi / 4)) =
        Real.cos (c + Real.pi / 4) + Real.cos (c - Real.pi / 4) := by
      rw [Real.cos_add, Real.cos_sub]
      ring
    linarith [mul_pos hcos_c hcos_pi4]
  have habs_le : |a - b| ≤ Real.pi / 4 - c := by
    rw [abs_le]
    constructor <;> linarith
  have hcos_diff : Real.cos (c - Real.pi / 4) ≤ Real.cos (a - b) := by
    rw [← Real.cos_abs (a - b), ← Real.cos_neg (c - Real.pi / 4), neg_sub]
    exact Real.strictAntiOn_cos.antitoneOn
      ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
      ⟨by linarith, by linarith [Real.pi_pos]⟩ habs_le
  refine ⟨?_, ?_⟩
  · rw [hid_ab]
    exact div_pos (mul_pos two_pos hsin_sum) hden_ab
  · calc Real.tan a + Real.tan b
        = 2 * Real.sin (a + b) / (Real.cos (a + b) + Real.cos (a - b)) := hid_ab
      _ ≤ 2 * Real.sin (c + Real.pi / 4) /
            (Real.cos (c + Real.pi / 4) + Real.cos (c - Real.pi / 4)) := by
          rw [hsum]
          exact div_le_div_of_nonneg_left (mul_pos two_pos (hsum ▸ hsin_sum)).le
            (hsum ▸ hden_cpi4) (by linarith [hcos_diff])
      _ = Real.tan c + Real.tan (Real.pi / 4) := hid_cpi4.symm
      _ = 1 + Real.tan c := by rw [Real.tan_pi_div_four]; ring

/-- For every $t \in [-\pi / 4, \pi / 4]$, $|\sin t| \le \cos t$. -/
lemma abs_sin_le_cos_of_mem_Icc {t : ℝ} (ht_lo : -(Real.pi / 4) ≤ t)
    (ht_hi : t ≤ Real.pi / 4) : |Real.sin t| ≤ Real.cos t := by
  have hcos_abs : Real.cos t = Real.cos |t| := (Real.cos_abs t).symm
  have hsin_abs : |Real.sin t| = Real.sin |t| := by
    rcases le_or_gt 0 t with hnn | hneg
    · rw [abs_of_nonneg hnn, abs_of_nonneg]
      exact Real.sin_nonneg_of_nonneg_of_le_pi hnn (by linarith [Real.pi_pos])
    · have hsin_neg : Real.sin t < 0 := by
        have hpos : 0 < Real.sin (-t) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [Real.pi_pos])
        rw [Real.sin_neg] at hpos
        linarith
      rw [abs_of_neg hsin_neg, ← Real.sin_neg, abs_of_neg hneg]
  have habs_le : |t| ≤ Real.pi / 4 := abs_le.mpr ⟨ht_lo, ht_hi⟩
  rw [hsin_abs, hcos_abs, ← Real.cos_pi_div_two_sub]
  exact Real.strictAntiOn_cos.antitoneOn
    ⟨abs_nonneg _, habs_le.trans (by linarith [Real.pi_pos])⟩
    ⟨by linarith [Real.pi_pos], by linarith [abs_nonneg t, Real.pi_pos]⟩
    (by linarith)

private lemma norm_kmLinfStep_obtuse_lateral {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    {y : Linf2} (hy : y ∈ lateralLinf2) :
    ‖kmLinfStep θ (1 / 2) y‖ ≤ linfObtuseFactor θ := by
  set φ : ℝ := Real.arctan (y 1)
  have hφ_lo : -(Real.pi / 4) ≤ φ := by
    rw [← Real.arctan_one, ← Real.arctan_neg]
    exact Real.arctan_mono (abs_le.mp hy.2).1
  have hφ_hi : φ ≤ Real.pi / 4 := by
    rw [← Real.arctan_one]
    exact Real.arctan_mono (abs_le.mp hy.2).2
  have hy1_tan : y 1 = Real.tan φ := (Real.tan_arctan (y 1)).symm
  have hcos_φ : 0 < Real.cos φ :=
    Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have hrx0 : rotLinf θ y 0 =
      (Real.cos (φ + θ)) / Real.cos φ := by
    rw [rotLinf_zero, hy.1, hy1_tan, Real.tan_eq_sin_div_cos, Real.cos_add]
    field_simp [hcos_φ.ne']
  have hrx1 : rotLinf θ y 1 =
      (Real.sin (φ + θ)) / Real.cos φ := by
    rw [rotLinf_one, hy.1, hy1_tan, Real.tan_eq_sin_div_cos, Real.sin_add]
    field_simp [hcos_φ.ne']
    ring
  have harg_lo : Real.pi / 4 < φ + θ := by linarith [hθ.1]
  have harg_hi : φ + θ < 5 * Real.pi / 4 := by linarith [hθ.2]
  have hlinf_pos : 0 < linfObtuseFactor θ := linfObtuseFactor_pos hθ
  by_cases hquad : φ + θ ≤ 3 * Real.pi / 4
  · have hshift_lo : -(Real.pi / 4) < φ + θ - Real.pi / 2 := by linarith
    have hshift_hi : φ + θ - Real.pi / 2 ≤ Real.pi / 4 := by linarith
    have hsin_eq : Real.sin (φ + θ) = Real.cos (φ + θ - Real.pi / 2) := by
      rw [Real.cos_sub_pi_div_two]
    have hcos_eq : Real.cos (φ + θ) = -Real.sin (φ + θ - Real.pi / 2) := by
      rw [Real.sin_sub_pi_div_two]
      ring
    have hsin_pos : 0 < Real.sin (φ + θ) := by
      rw [hsin_eq]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_le_sin : |Real.cos (φ + θ)| ≤ Real.sin (φ + θ) := by
      rw [hcos_eq, abs_neg, hsin_eq]
      exact abs_sin_le_cos_of_mem_Icc hshift_lo.le hshift_hi
    have hrot_norm : ‖rotLinf θ y‖ = Real.sin (φ + θ) / Real.cos φ := by
      rw [norm_linf2_eq, hrx0, hrx1, abs_div, abs_div, abs_of_pos hcos_φ, abs_of_pos hsin_pos,
        max_eq_right (div_le_div_of_nonneg_right hcos_le_sin hcos_φ.le)]
    have hγ : gammaLinf θ y = Real.cos φ / Real.sin (φ + θ) := by
      rw [gammaLinf_def, norm_eq_one_of_mem_lateralLinf2 hy, hrot_norm, one_div, inv_div]
    have hstep0 : kmLinfStep θ (1 / 2) y 0 =
        (1 + Real.tan (Real.pi / 2 - (φ + θ))) / 2 := by
      have htan_eq : Real.cos (φ + θ) / Real.sin (φ + θ) =
          Real.tan (Real.pi / 2 - (φ + θ)) := by
        rw [Real.tan_pi_div_two_sub, Real.tan_eq_sin_div_cos, inv_div]
      simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply, hy.1, hγ, hrx0]
      rw [← htan_eq]
      field_simp [hcos_φ.ne', hsin_pos.ne']
      ring
    have hstep1 : kmLinfStep θ (1 / 2) y 1 = (1 + Real.tan φ) / 2 := by
      simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply, hy1_tan, hγ, hrx1]
      field_simp [hcos_φ.ne', hsin_pos.ne']
      ring
    have hpsi_lo : -(Real.pi / 4) ≤ Real.pi / 2 - (φ + θ) := by linarith
    have hpsi_hi : Real.pi / 2 - (φ + θ) ≤ 3 * Real.pi / 4 - θ := by linarith
    have htan_psi_lo : -1 ≤ Real.tan (Real.pi / 2 - (φ + θ)) := by
      rw [← Real.tan_pi_div_four, ← Real.tan_neg]
      exact Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [Real.pi_pos], by linarith [hθ.1]⟩ hpsi_lo
    have htan_psi_hi : Real.tan (Real.pi / 2 - (φ + θ)) ≤ Real.tan (3 * Real.pi / 4 - θ) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [hθ.1]⟩
        ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩ hpsi_hi
    have htan_phi_lo : -1 ≤ Real.tan φ := by
      rw [← hy1_tan]
      exact (abs_le.mp hy.2).1
    have htan_phi_hi : Real.tan φ ≤ Real.tan (3 * Real.pi / 4 - θ) :=
      Real.strictMonoOn_tan.monotoneOn
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        ⟨by linarith [hθ.2, Real.pi_pos], by linarith [hθ.1, Real.pi_pos]⟩ (by linarith)
    have hb0 : |kmLinfStep θ (1 / 2) y 0| ≤ linfObtuseFactor θ := by
      rw [hstep0, linfObtuseFactor_def, abs_le]
      constructor <;> linarith
    have hb1 : |kmLinfStep θ (1 / 2) y 1| ≤ linfObtuseFactor θ := by
      rw [hstep1, linfObtuseFactor_def, abs_le]
      constructor <;> linarith
    rw [norm_linf2_eq]
    exact max_le hb0 hb1
  · have hquad_gt : 3 * Real.pi / 4 < φ + θ := lt_of_not_ge hquad
    have hshift_lo : -(Real.pi / 4) < φ + θ - Real.pi := by linarith
    have hshift_hi : φ + θ - Real.pi < Real.pi / 4 := by linarith
    have hcos_eq : -Real.cos (φ + θ) = Real.cos (φ + θ - Real.pi) := by
      rw [Real.cos_sub_pi]
    have hsin_eq : Real.sin (φ + θ) = -Real.sin (φ + θ - Real.pi) := by
      rw [Real.sin_sub_pi]
      ring
    have hneg_cos_pos : 0 < -Real.cos (φ + θ) := by
      rw [hcos_eq]
      exact Real.cos_pos_of_mem_Ioo ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
    have hcos_ne : Real.cos (φ + θ) ≠ 0 := by linarith
    have hsin_le_neg_cos : |Real.sin (φ + θ)| ≤ -Real.cos (φ + θ) := by
      rw [hsin_eq, abs_neg, hcos_eq]
      exact abs_sin_le_cos_of_mem_Icc hshift_lo.le hshift_hi.le
    have hrot_norm : ‖rotLinf θ y‖ = -Real.cos (φ + θ) / Real.cos φ := by
      rw [norm_linf2_eq, hrx0, hrx1, abs_div, abs_div, abs_of_pos hcos_φ,
        abs_of_neg (by linarith : Real.cos (φ + θ) < 0),
        max_eq_left (div_le_div_of_nonneg_right hsin_le_neg_cos hcos_φ.le)]
    have hγ : gammaLinf θ y = Real.cos φ / (-Real.cos (φ + θ)) := by
      rw [gammaLinf_def, norm_eq_one_of_mem_lateralLinf2 hy, hrot_norm, one_div, inv_div]
    have hstep0 : kmLinfStep θ (1 / 2) y 0 = 0 := by
      simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply, hy.1, hγ, hrx0]
      field_simp [hcos_φ.ne', hcos_ne]
      ring
    have hstep1 : kmLinfStep θ (1 / 2) y 1 =
        (Real.tan φ + Real.tan (Real.pi - (φ + θ))) / 2 := by
      have htan_eq : Real.sin (φ + θ) / (-Real.cos (φ + θ)) =
          Real.tan (Real.pi - (φ + θ)) := by
        rw [Real.tan_pi_sub, Real.tan_eq_sin_div_cos]
        field_simp [hcos_ne]
      simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        rotLinfNormed_apply, hy1_tan, hγ, hrx1]
      rw [← htan_eq]
      field_simp [hcos_φ.ne', hcos_ne]
      ring
    obtain ⟨htan_pos, htan_le⟩ := tan_add_tan_le_one_add_tan
      (c := 3 * Real.pi / 4 - θ) (a := φ) (b := Real.pi - (φ + θ))
      (by linarith [hθ.2]) (by linarith [hθ.1])
      (by linarith) hφ_hi (by linarith) (by linarith) (by ring)
    have hb0 : |kmLinfStep θ (1 / 2) y 0| ≤ linfObtuseFactor θ := by
      rw [hstep0, abs_zero]
      exact hlinf_pos.le
    have hb1 : |kmLinfStep θ (1 / 2) y 1| ≤ linfObtuseFactor θ := by
      rw [hstep1, linfObtuseFactor_def, abs_of_pos (div_pos htan_pos two_pos)]
      exact div_le_div_of_nonneg_right htan_le zero_le_two
    rw [norm_linf2_eq]
    exact max_le hb0 hb1

/-- Sharp one-step $\ell_\infty$ contraction inequality for obtuse angles
$\theta \in (\pi / 2, \pi)$ and step size $\alpha = 1 / 2$:
$\|P_{1/2}(x)\|_\infty \le \frac{1 + \tan(3\pi / 4 - \theta)}{2} \|x\|_\infty$ for every
$x \in \mathbb{R}^2$. -/
theorem norm_kmLinfStep_obtuse_le {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) (x : Linf2) :
    ‖kmLinfStep θ (1 / 2) x‖ ≤ linfObtuseFactor θ * ‖x‖ := by
  simpa using forall_norm_iterate_kmLinfStep_le_of_lateral (n := 1)
    (fun _ hy ↦ norm_kmLinfStep_obtuse_lateral hθ hy) x

/-- One-step contraction along the $\ell_\infty$ KM sequence for $\theta \in (\pi / 2, \pi)$ and
$\alpha = 1 / 2$:
$\|x_{i+1}\|_\infty \le \frac{1 + \tan(3\pi / 4 - \theta)}{2} \|x_i\|_\infty$ for all $i \ge 1$. -/
theorem norm_kmLinfSeq_succ_obtuse_le {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi)
    (x₁ : Linf2) {i : ℕ} (hi : 1 ≤ i) :
    ‖kmLinfSeq θ (1 / 2) x₁ (i + 1)‖ ≤ linfObtuseFactor θ * ‖kmLinfSeq θ (1 / 2) x₁ i‖ := by
  rw [kmLinfSeq_succ_of_pos θ (1 / 2) x₁ hi]
  exact norm_kmLinfStep_obtuse_le hθ _

/-- Sharpness witness for `norm_kmLinfStep_obtuse_le`: at $x = (1, -1)^\top$, equality holds for
every $\theta \in (\pi / 2, \pi)$. -/
theorem norm_kmLinfStep_obtuse_sharp {θ : ℝ} (hθ : θ ∈ Set.Ioo (Real.pi / 2) Real.pi) :
    ‖kmLinfStep θ (1 / 2) (mkLinf2 1 (-1))‖ = linfObtuseFactor θ * ‖mkLinf2 1 (-1)‖ := by
  have hsin_pos : 0 < Real.sin θ :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1, Real.pi_pos]) hθ.2
  have hcos_neg : Real.cos θ < 0 := by
    rw [← Real.cos_neg, ← Real.sin_pi_div_two_sub]
    have hpos : 0 < Real.sin (θ - Real.pi / 2) :=
      Real.sin_pos_of_pos_of_lt_pi (sub_pos.mpr hθ.1) (by linarith [hθ.2, Real.pi_pos])
    rw [show Real.pi / 2 - -θ = (θ - Real.pi / 2) + Real.pi by ring, Real.sin_add_pi]
    linarith
  have hden_pos : 0 < Real.sin θ - Real.cos θ := by linarith
  have hrot_norm : ‖rotLinf θ (mkLinf2 1 (-1))‖ = Real.sin θ - Real.cos θ := by
    rw [norm_linf2_eq, rotLinf_zero, rotLinf_one]
    simp only [mkLinf2_apply, Matrix.cons_val_zero, Matrix.cons_val_one, mul_one, mul_neg,
      sub_neg_eq_add]
    have h0_le : |Real.cos θ + Real.sin θ| ≤ Real.sin θ - Real.cos θ := by
      rw [abs_le]
      constructor <;> linarith
    have h1_abs : |Real.sin θ + -Real.cos θ| = Real.sin θ - Real.cos θ := by
      rw [← sub_eq_add_neg, abs_of_pos hden_pos]
    rw [h1_abs]
    exact max_eq_right h0_le
  have hnorm_x : ‖mkLinf2 1 (-1)‖ = 1 := by
    rw [norm_linf2_eq]
    simp
  have hγ : gammaLinf θ (mkLinf2 1 (-1)) = 1 / (Real.sin θ - Real.cos θ) := by
    rw [gammaLinf_def, hnorm_x, hrot_norm]
  have htan_eq : (Real.cos θ + Real.sin θ) / (Real.sin θ - Real.cos θ) =
      Real.tan (3 * Real.pi / 4 - θ) := by
    have hsqrt_ne : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr two_pos).ne'
    have hhalf : Real.sqrt 2 / 2 = 1 / Real.sqrt 2 := by
      rw [div_eq_div_iff two_ne_zero hsqrt_ne, one_mul, mul_comm, Real.mul_self_sqrt two_pos.le]
    have hc34 : Real.cos (3 * Real.pi / 4) = -(1 / Real.sqrt 2) := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub,
        Real.cos_pi_div_four, hhalf]
    have hs34 : Real.sin (3 * Real.pi / 4) = 1 / Real.sqrt 2 := by
      rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.sin_pi_sub,
        Real.sin_pi_div_four, hhalf]
    have hcs : Real.cos (3 * Real.pi / 4 - θ) = (Real.sin θ - Real.cos θ) / Real.sqrt 2 := by
      rw [Real.cos_sub, hc34, hs34]
      field_simp [hsqrt_ne]
      ring
    have hsn : Real.sin (3 * Real.pi / 4 - θ) = (Real.cos θ + Real.sin θ) / Real.sqrt 2 := by
      rw [Real.sin_sub, hs34, hc34]
      field_simp [hsqrt_ne]
      ring
    rw [Real.tan_eq_sin_div_cos, hsn, hcs]
    field_simp [hsqrt_ne]
  have h0 : kmLinfStep θ (1 / 2) (mkLinf2 1 (-1)) 0 = linfObtuseFactor θ := by
    simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotLinfNormed_apply, mkLinf2_apply, Matrix.cons_val_zero, rotLinf_zero,
      Matrix.cons_val_one, mul_one, mul_neg, sub_neg_eq_add, hγ, linfObtuseFactor_def]
    rw [← htan_eq]
    field_simp [hden_pos.ne']
    ring
  have h1 : kmLinfStep θ (1 / 2) (mkLinf2 1 (-1)) 1 = 0 := by
    simp only [kmLinfStep_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
      rotLinfNormed_apply, mkLinf2_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      rotLinf_one, mul_one, mul_neg, ← sub_eq_add_neg, hγ]
    field_simp [hden_pos.ne']
    ring
  rw [norm_linf2_eq, h0, h1, abs_zero, abs_of_pos (linfObtuseFactor_pos hθ), hnorm_x, mul_one]
  exact max_eq_left (linfObtuseFactor_pos hθ).le

end ObtuseContraction

end

end Papers.arxiv_2309_04867
