module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Len Bos, Alvise Sommariva, Marco Vianello,
   "A note on polynomial-free unisolvence of polyharmonic splines at random points",
   arXiv:2312.13710, https://arxiv.org/abs/2312.13710. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Approximation.RadialBasis.Analyticity
public import Papers.arxiv_2312_13710.Kernel

import Mathlib.Analysis.Analytic.Constructions
import Mathlib.Analysis.Analytic.Linear
import Mathlib.LinearAlgebra.Matrix.Determinant.Misc
import Mathlib.LinearAlgebra.Matrix.SchurComplement
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# Analyticity, Schur Complement Expansion, and Non-Vanishing of Bordered Determinants

This module develops the analytic and algebraic determinant lemmas needed for the inductive step
of polynomial-free polyharmonic spline unisolvence:

* `analyticAt_polyharmonicSpline_norm_sub`, `analyticOnNhd_polyharmonicSpline_norm_sub`, and
  `not_analyticAt_polyharmonicSpline_norm_sub`: off-center real analyticity and center singularity
  for `PolyharmonicSpline` translates.
* `linearIndependent_polyharmonicSpline_on_open`,
  `linearIndependent_polyharmonicSpline_on_open_iff`, and `injective_of_isUnit_interpolationMatrix`:
  linear independence of translates on open sets if and only if the centers are distinct, and
  necessity of distinct centers for unisolvence.
* `continuous_borderedDet` and `analyticOnNhd_borderedDet`: global continuity of the one-point
  bordered determinant $f_n(z) = \det(U_{n+1}(z))$ and real analyticity on
  $\Omega \setminus \{x_0, \dots, x_{n-1}\}$.
* `det_interpolationMatrix_two`, `det_interpolationMatrix_three`, and `borderedDet_eq_quadratic`:
  explicit $2 \times 2$ and $3 \times 3$ determinant formulas together with the Schur complement
  expansion
  $$f_n(z) = -\det(V_{n-1})\,\phi_{n-1}(z)^2 + A_n(z)\,\phi_{n-1}(z) + B_n(z),$$
  where $A_n \in \mathrm{span}(\phi_0, \dots, \phi_{n-2})$ and
  $B_n \in \mathrm{span}(\phi_i \phi_j)$ are real analytic at $x_{n-1}$.
* `borderedDet_exists_ne_zero`: when $\det(V_{n-1}) \neq 0$ and the centers are distinct in an
  open set $\Omega \subseteq \mathbb{R}^d$ ($d \ge 1$), $f_n$ cannot vanish identically on
  $\Omega \setminus \{x_0, \dots, x_{n-1}\}$.
-/

@[expose] public section

open PaperLib
open scoped Topology

namespace Papers.arxiv_2312_13710

/-! ### Off-Center Analyticity and Center Singularity -/

/-- For every polyharmonic spline `φ`, the radial translate $x \mapsto \phi(\|x - c\|_2)$ is real
analytic at every point `y ≠ c`. -/
theorem analyticAt_polyharmonicSpline_norm_sub (φ : PolyharmonicSpline) {d : ℕ}
    {c y : EuclideanSpace ℝ (Fin d)} (hyc : y ≠ c) :
    AnalyticAt ℝ (fun x ↦ φ.eval ‖x - c‖) y := by
  rcases φ with ⟨k, _⟩ | ⟨ν, _, _⟩
  · simpa [PolyharmonicSpline.eval_tps] using RadialBasis.analyticAt_tpsKernel_norm_sub k hyc
  · simpa [PolyharmonicSpline.eval_radialPower] using
      RadialBasis.analyticAt_radialPowerKernel_norm_sub ν hyc

/-- For every polyharmonic spline `φ`, the radial translate $x \mapsto \phi(\|x - c\|_2)$ is real
analytic on `{c}ᶜ`. -/
theorem analyticOnNhd_polyharmonicSpline_norm_sub (φ : PolyharmonicSpline) {d : ℕ}
    (c : EuclideanSpace ℝ (Fin d)) :
    AnalyticOnNhd ℝ (fun x ↦ φ.eval ‖x - c‖) ({c}ᶜ) :=
  fun _ hy ↦ analyticAt_polyharmonicSpline_norm_sub φ hy

/-- For every polyharmonic spline `φ` and dimension `d ≥ 1`, the radial translate
$x \mapsto \phi(\|x - c\|_2)$ is not real analytic at its center `c`. -/
theorem not_analyticAt_polyharmonicSpline_norm_sub (φ : PolyharmonicSpline) {d : ℕ}
    (hd : 1 ≤ d) (c : EuclideanSpace ℝ (Fin d)) :
    ¬ AnalyticAt ℝ (fun x ↦ φ.eval ‖x - c‖) c := by
  rcases φ with ⟨k, hk⟩ | ⟨ν, hν_pos, hν_not_int⟩
  · simpa [PolyharmonicSpline.eval_tps] using RadialBasis.not_analyticAt_tpsKernel_norm_sub hk hd c
  · have hnot_even : ¬ ∃ m : ℕ, ν = 2 * (m : ℝ) := by
      rintro ⟨m, hm⟩
      exact hν_not_int (2 * (m : ℤ)) (by push_cast; exact hm)
    simpa [PolyharmonicSpline.eval_radialPower] using
      RadialBasis.not_analyticAt_radialPowerKernel_norm_sub hν_pos hnot_even hd c

/-! ### Linear Independence on Open Sets and Distinctness of Centers -/

/-- Polyharmonic spline translates at pairwise distinct centers in an open subset
`U ⊆ EuclideanSpace ℝ (Fin d)` (`d ≥ 1`) are linearly independent on `U`. -/
theorem linearIndependent_polyharmonicSpline_on_open (φ : PolyharmonicSpline) {d : ℕ}
    (hd : 1 ≤ d) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ i, x i ∈ U)
    (hx_inj : Function.Injective x) {a : Fin n → ℝ}
    (ha : ∀ y ∈ U, ∑ i, a i * φ.eval ‖y - x i‖ = 0) : ∀ i, a i = 0 := by
  rcases φ with ⟨k, hk⟩ | ⟨ν, hν_pos, hν_not_int⟩
  · exact RadialBasis.linearIndependent_tpsKernel_on_open hk hd hU hx_mem hx_inj ha
  · have hnot_even : ¬ ∃ m : ℕ, ν = 2 * (m : ℝ) := by
      rintro ⟨m, hm⟩
      exact hν_not_int (2 * (m : ℤ)) (by push_cast; exact hm)
    exact RadialBasis.linearIndependent_radialPowerKernel_on_open hν_pos hnot_even hd hU
      hx_mem hx_inj ha

/-- Polyharmonic spline translates at centers `x : Fin n → EuclideanSpace ℝ (Fin d)` inside an open
set `U` (`d ≥ 1`) are linearly independent on `U` if and only if the centers are pairwise
distinct. -/
theorem linearIndependent_polyharmonicSpline_on_open_iff (φ : PolyharmonicSpline) {d : ℕ}
    (hd : 1 ≤ d) {U : Set (EuclideanSpace ℝ (Fin d))} (hU : IsOpen U) {n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (hx_mem : ∀ i, x i ∈ U) :
    (∀ a : Fin n → ℝ, (∀ y ∈ U, ∑ i, a i * φ.eval ‖y - x i‖ = 0) → ∀ i, a i = 0) ↔
      Function.Injective x := by
  refine ⟨fun hli ↦ ?_, fun hx_inj a ha ↦
    linearIndependent_polyharmonicSpline_on_open φ hd hU hx_mem hx_inj ha⟩
  by_contra hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnot_inj
  let a : Fin n → ℝ := fun k ↦ if k = i then 1 else if k = j then -1 else 0
  have ha_zero : ∀ y ∈ U, ∑ k, a k * φ.eval ‖y - x k‖ = 0 := by
    intro y _
    have hsplit := Finset.add_sum_erase Finset.univ
      (fun k ↦ a k * φ.eval ‖y - x k‖) (Finset.mem_univ i)
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ j⟩
    have hsplit2 := Finset.add_sum_erase (Finset.univ.erase i)
      (fun k ↦ a k * φ.eval ‖y - x k‖) hj_mem
    have hrest : ∑ k ∈ (Finset.univ.erase i).erase j, a k * φ.eval ‖y - x k‖ = 0 := by
      refine Finset.sum_eq_zero fun k hk ↦ ?_
      have hkj : k ≠ j := (Finset.mem_erase.mp hk).1
      have hki : k ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [a, hki, hkj]
    have hai : a i = 1 := by simp [a]
    have haj : a j = -1 := by simp [a, hij_ne.symm]
    rw [← hsplit, ← hsplit2, hrest, hai, haj, hij_eq]
    ring
  have hai0 := hli a ha_zero i
  simp [a] at hai0

/-- Nonsingularity of `interpolationMatrix φ x` requires pairwise distinct centers. -/
theorem injective_of_isUnit_interpolationMatrix (φ : PolyharmonicSpline) {d n : ℕ}
    {x : Fin n → EuclideanSpace ℝ (Fin d)} (hx : IsUnit (interpolationMatrix φ x)) :
    Function.Injective x := by
  by_contra hnot_inj
  obtain ⟨i, j, hij_eq, hij_ne⟩ := Function.not_injective_iff.mp hnot_inj
  have hrow : interpolationMatrix φ x i = interpolationMatrix φ x j := by
    ext k
    simp [interpolationMatrix_apply, hij_eq]
  have hdet : (interpolationMatrix φ x).det = 0 := Matrix.det_zero_of_row_eq hij_ne hrow
  exact (isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det _).mp hx)) hdet

/-! ### Continuity and Analyticity of `borderedDet` -/

/-- Continuity of `x ↦ φ.eval ‖f x - g x‖` for any two continuous maps `f, g` into
`EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_polyharmonicSpline_norm_sub_comp {α : Type*} [TopologicalSpace α]
    (φ : PolyharmonicSpline) {d : ℕ} {f g : α → EuclideanSpace ℝ (Fin d)}
    (hf : Continuous f) (hg : Continuous g) :
    Continuous (fun x ↦ φ.eval ‖f x - g x‖) := by
  have hnorm : Continuous (fun x ↦ ‖f x - g x‖) := continuous_norm.comp (hf.sub hg)
  rcases φ with ⟨k, hk⟩ | ⟨ν, hν_pos, hν_not_int⟩
  · exact (RadialBasis.continuous_tpsKernel hk).comp hnorm
  · have heq :
        (fun x ↦ (PolyharmonicSpline.radialPower ν hν_pos hν_not_int).eval ‖f x - g x‖) =
          (fun r : ℝ ↦ RadialBasis.radialPowerKernel ν |r|) ∘ (fun x ↦ ‖f x - g x‖) := by
      ext x
      simp [abs_of_nonneg (norm_nonneg _)]
    rw [heq]
    exact (RadialBasis.continuous_radialPowerKernel_abs hν_pos).comp hnorm

/-- Joint continuity of `(u, v) ↦ φ.eval ‖u - v‖` on `EuclideanSpace ℝ (Fin d) ×
EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_polyharmonicSpline_norm_pair (φ : PolyharmonicSpline) {d : ℕ} :
    Continuous (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      φ.eval ‖p.1 - p.2‖) :=
  continuous_polyharmonicSpline_norm_sub_comp φ continuous_fst continuous_snd

private lemma continuous_matrix_det_of_continuous {α ι : Type*} [TopologicalSpace α]
    [Fintype ι] [DecidableEq ι] (M : α → Matrix ι ι ℝ)
    (hM : ∀ i j, Continuous (fun x ↦ M x i j)) :
    Continuous (fun x ↦ (M x).det) := by
  classical
  simp_rw [Matrix.det_apply']
  have hsum : ∀ s : Finset (Equiv.Perm ι),
      Continuous (fun x ↦ ∑ σ ∈ s, (Equiv.Perm.sign σ : ℝ) * ∏ i : ι, M x (σ i) i) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simpa using continuous_const
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      refine (continuous_const.mul ?_).add ih
      have hprod : ∀ t : Finset ι, Continuous (fun x ↦ ∏ i ∈ t, M x (a i) i) := by
        intro t
        induction t using Finset.induction_on with
        | empty => simpa using continuous_const
        | insert b t hb ih' =>
          simp_rw [Finset.prod_insert hb]
          exact (hM (a b) b).mul ih'
      exact hprod Finset.univ
  exact hsum Finset.univ

/-- Global continuity of `x ↦ (interpolationMatrix φ x).det` on
`Fin n → EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_det_interpolationMatrix (φ : PolyharmonicSpline) (d n : ℕ) :
    Continuous (fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ (interpolationMatrix φ x).det) := by
  refine continuous_matrix_det_of_continuous
    (M := fun x : Fin n → EuclideanSpace ℝ (Fin d) ↦ interpolationMatrix φ x) fun i j ↦ ?_
  simp only [interpolationMatrix_apply]
  exact continuous_polyharmonicSpline_norm_sub_comp φ (continuous_apply i) (continuous_apply j)

/-- Global continuity of `borderedDet φ x` on `EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_borderedDet (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) : Continuous (borderedDet φ x) := by
  refine continuous_matrix_det_of_continuous
    (M := fun z : EuclideanSpace ℝ (Fin d) ↦ borderedMatrix φ x z) fun i j ↦ ?_
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simpa only [borderedMatrix_last_last] using continuous_const
  · simp only [borderedMatrix_last_castSucc]
    exact continuous_polyharmonicSpline_norm_sub_comp φ continuous_id continuous_const
  · simp only [borderedMatrix_castSucc_last]
    exact continuous_polyharmonicSpline_norm_sub_comp φ continuous_const continuous_id
  · simpa only [borderedMatrix_castSucc_castSucc] using continuous_const

private lemma continuous_borderedMatrix_entry_uncurry (φ : PolyharmonicSpline) (d n : ℕ)
    (i j : Fin (n + 1)) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      borderedMatrix φ p.1 p.2 i j) := by
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp only [borderedMatrix_last_last]
    exact continuous_const
  · simp only [borderedMatrix_last_castSucc]
    exact continuous_polyharmonicSpline_norm_sub_comp φ continuous_snd
      ((continuous_apply j₀).comp continuous_fst)
  · simp only [borderedMatrix_castSucc_last]
    exact continuous_polyharmonicSpline_norm_sub_comp φ
      ((continuous_apply i₀).comp continuous_fst) continuous_snd
  · simp only [borderedMatrix_castSucc_castSucc, interpolationMatrix_apply]
    exact continuous_polyharmonicSpline_norm_sub_comp φ
      ((continuous_apply i₀).comp continuous_fst) ((continuous_apply j₀).comp continuous_fst)

/-- Joint continuity of `(x, z) ↦ borderedDet φ x z` on
`(Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d)`. -/
theorem continuous_borderedDet_uncurry (φ : PolyharmonicSpline) (d n : ℕ) :
    Continuous (fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      borderedDet φ p.1 p.2) :=
  continuous_matrix_det_of_continuous
    (M := fun p : (Fin n → EuclideanSpace ℝ (Fin d)) × EuclideanSpace ℝ (Fin d) ↦
      borderedMatrix φ p.1 p.2)
    (continuous_borderedMatrix_entry_uncurry φ d n)

private lemma analyticAt_borderedMatrix_entry (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) {z₀ : EuclideanSpace ℝ (Fin d)}
    (hz₀ : z₀ ∉ Set.range x) (i j : Fin (n + 1)) :
    AnalyticAt ℝ (fun z ↦ borderedMatrix φ x z i j) z₀ := by
  refine Fin.lastCases ?_ (fun i₀ ↦ ?_) i <;> refine Fin.lastCases ?_ (fun j₀ ↦ ?_) j
  · simp only [borderedMatrix_last_last]
    exact analyticAt_const
  · simp only [borderedMatrix_last_castSucc]
    exact analyticAt_polyharmonicSpline_norm_sub φ fun h ↦ hz₀ ⟨j₀, h.symm⟩
  · have hfun : (fun z ↦ borderedMatrix φ x z (Fin.castSucc i₀) (Fin.last n)) =
        fun z ↦ φ.eval ‖z - x i₀‖ := by
      ext z
      rw [borderedMatrix_castSucc_last, norm_sub_rev]
    rw [hfun]
    exact analyticAt_polyharmonicSpline_norm_sub φ fun h ↦ hz₀ ⟨i₀, h.symm⟩
  · simp only [borderedMatrix_castSucc_castSucc]
    exact analyticAt_const

/-- Real analyticity of `borderedDet φ x` on `Ω \ Set.range x`. -/
theorem analyticOnNhd_borderedDet (φ : PolyharmonicSpline) {d n : ℕ}
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (Ω : Set (EuclideanSpace ℝ (Fin d))) :
    AnalyticOnNhd ℝ (borderedDet φ x) (Ω \ Set.range x) := by
  intro z₀ hz₀
  have hfun : borderedDet φ x =
      fun z ↦ ∑ σ : Equiv.Perm (Fin (n + 1)),
        (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin (n + 1), borderedMatrix φ x z (σ i) i := by
    ext z
    rw [borderedDet_def, Matrix.det_apply']
  rw [hfun]
  refine Finset.analyticAt_fun_sum Finset.univ fun σ _ ↦ analyticAt_const.mul ?_
  exact Finset.analyticAt_fun_prod Finset.univ fun i _ ↦
    analyticAt_borderedMatrix_entry φ x hz₀.2 (σ i) i

/-! ### Explicit $2 \times 2$, $3 \times 3$, and Schur Complement Determinant Formulas -/

/-- Determinant of a $2 \times 2$ polyharmonic spline interpolation matrix. -/
theorem det_interpolationMatrix_two (φ : PolyharmonicSpline) {d : ℕ}
    (x : Fin 2 → EuclideanSpace ℝ (Fin d)) :
    (interpolationMatrix φ x).det = -(φ.eval ‖x 0 - x 1‖) ^ 2 := by
  rw [Matrix.det_fin_two, interpolationMatrix_diag, interpolationMatrix_diag,
    interpolationMatrix_apply, interpolationMatrix_apply, norm_sub_rev (x 1) (x 0)]
  ring

/-- Determinant of a $3 \times 3$ polyharmonic spline interpolation matrix. -/
theorem det_interpolationMatrix_three (φ : PolyharmonicSpline) {d : ℕ}
    (x : Fin 3 → EuclideanSpace ℝ (Fin d)) :
    (interpolationMatrix φ x).det =
      2 * φ.eval ‖x 0 - x 1‖ * φ.eval ‖x 1 - x 2‖ * φ.eval ‖x 2 - x 0‖ := by
  rw [Matrix.det_fin_three, interpolationMatrix_diag, interpolationMatrix_diag,
    interpolationMatrix_diag]
  simp only [interpolationMatrix_apply, norm_sub_rev (x 1) (x 0), norm_sub_rev (x 2) (x 1),
    norm_sub_rev (x 0) (x 2)]
  ring

private def blockEquiv (m : ℕ) : Fin m ⊕ Fin 2 ≃ Fin ((m + 1) + 1) :=
  finSumFinEquiv.trans (finCongr (by omega))

private lemma snoc_blockEquiv_inl {E : Type*} {m : ℕ}
    (x : Fin (m + 1) → E) (z : E) (i : Fin m) :
    Fin.snoc (α := fun _ ↦ E) x z (blockEquiv m (Sum.inl i)) = Fin.init x i := by
  have h : blockEquiv m (Sum.inl i) = Fin.castSucc (Fin.castSucc i) := Fin.ext rfl
  rw [h, Fin.snoc_castSucc]
  rfl

private lemma snoc_blockEquiv_inr_zero {E : Type*} {m : ℕ}
    (x : Fin (m + 1) → E) (z : E) :
    Fin.snoc (α := fun _ ↦ E) x z (blockEquiv m (Sum.inr (0 : Fin 2))) = x (Fin.last m) := by
  have h : blockEquiv m (Sum.inr (0 : Fin 2)) = Fin.castSucc (Fin.last m) := Fin.ext rfl
  rw [h, Fin.snoc_castSucc]

private lemma snoc_blockEquiv_inr_one {E : Type*} {m : ℕ}
    (x : Fin (m + 1) → E) (z : E) :
    Fin.snoc (α := fun _ ↦ E) x z (blockEquiv m (Sum.inr (1 : Fin 2))) = z := by
  have h : blockEquiv m (Sum.inr (1 : Fin 2)) = Fin.last (m + 1) := Fin.ext rfl
  rw [h, Fin.snoc_last]

/-- Block Schur complement quadratic expansion of `borderedDet φ x z` around the last center
`x (Fin.last m)` when `interpolationMatrix φ (Fin.init x)` is invertible. -/
theorem borderedDet_eq_quadratic (φ : PolyharmonicSpline) {d m : ℕ}
    (x : Fin (m + 1) → EuclideanSpace ℝ (Fin d))
    (hx_inj : Function.Injective x)
    (hV : IsUnit (interpolationMatrix φ (Fin.init x))) :
    ∃ A B : EuclideanSpace ℝ (Fin d) → ℝ,
      (∃ cA : Fin m → ℝ, A = fun z ↦ ∑ i : Fin m, cA i * φ.eval ‖z - Fin.init x i‖) ∧
      (∃ cB : Fin m → Fin m → ℝ,
        B = fun z ↦
          ∑ i : Fin m, ∑ j : Fin m,
            cB i j * (φ.eval ‖z - Fin.init x i‖ * φ.eval ‖z - Fin.init x j‖)) ∧
      AnalyticAt ℝ A (x (Fin.last m)) ∧
      AnalyticAt ℝ B (x (Fin.last m)) ∧
      ∀ z : EuclideanSpace ℝ (Fin d),
        borderedDet φ x z =
          -(interpolationMatrix φ (Fin.init x)).det * (φ.eval ‖z - x (Fin.last m)‖) ^ 2 +
          A z * φ.eval ‖z - x (Fin.last m)‖ +
          B z := by
  let V : Matrix (Fin m) (Fin m) ℝ := interpolationMatrix φ (Fin.init x)
  let xLast : EuclideanSpace ℝ (Fin d) := x (Fin.last m)
  let xInit : Fin m → EuclideanSpace ℝ (Fin d) := Fin.init x
  let w : Fin m → ℝ := fun i ↦ φ.eval ‖xLast - xInit i‖
  let C₀ : ℝ := ∑ i : Fin m, ∑ j : Fin m, w i * V⁻¹ i j * w j
  let α₁ : Fin m → ℝ := fun j ↦ ∑ i : Fin m, w i * V⁻¹ i j
  let α₂ : Fin m → ℝ := fun i ↦ ∑ j : Fin m, V⁻¹ i j * w j
  let cA : Fin m → ℝ := fun i ↦ V.det * (α₁ i + α₂ i)
  let cB : Fin m → Fin m → ℝ := fun i j ↦ V.det * (C₀ * V⁻¹ i j - α₁ i * α₂ j)
  let A : EuclideanSpace ℝ (Fin d) → ℝ := fun z ↦ ∑ i : Fin m, cA i * φ.eval ‖z - xInit i‖
  let B : EuclideanSpace ℝ (Fin d) → ℝ :=
    fun z ↦ ∑ i : Fin m, ∑ j : Fin m, cB i j * (φ.eval ‖z - xInit i‖ * φ.eval ‖z - xInit j‖)
  have hx_ne : ∀ i : Fin m, xLast ≠ xInit i := fun i ↦
    hx_inj.ne (Fin.castSucc_ne_last i).symm
  have hA_an : AnalyticAt ℝ A xLast := by
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
    exact analyticAt_const.mul (analyticAt_polyharmonicSpline_norm_sub φ (hx_ne i))
  have hB_an : AnalyticAt ℝ B xLast := by
    refine Finset.analyticAt_fun_sum Finset.univ fun i _ ↦ ?_
    refine Finset.analyticAt_fun_sum Finset.univ fun j _ ↦ ?_
    exact analyticAt_const.mul
      ((analyticAt_polyharmonicSpline_norm_sub φ (hx_ne i)).mul
        (analyticAt_polyharmonicSpline_norm_sub φ (hx_ne j)))
  refine ⟨A, B, ⟨cA, rfl⟩, ⟨cB, rfl⟩, hA_an, hB_an, fun z ↦ ?_⟩
  let e : Fin m ⊕ Fin 2 ≃ Fin ((m + 1) + 1) := blockEquiv m
  obtain ⟨M, hM_eq⟩ :
      ∃ M : Matrix (Fin m ⊕ Fin 2) (Fin m ⊕ Fin 2) ℝ,
        M = (borderedMatrix φ x z).submatrix e e := ⟨_, rfl⟩
  have hdet_M : borderedDet φ x z = M.det := by
    rw [borderedDet_def, hM_eq, ← Matrix.det_submatrix_equiv_self e (borderedMatrix φ x z)]
  have h11 : M.toBlocks₁₁ = V := by
    ext i j
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₁₁, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inl, snoc_blockEquiv_inl]
    exact (interpolationMatrix_apply φ (Fin.init x) i j).symm
  have h11_unit : IsUnit M.toBlocks₁₁ := h11 ▸ hV
  let I₁₁ : Invertible M.toBlocks₁₁ := h11_unit.invertible
  have h_inv : @Invertible.invOf _ _ _ M.toBlocks₁₁ I₁₁ = V⁻¹ := by
    rw [@Matrix.invOf_eq_nonsing_inv _ _ _ _ _ M.toBlocks₁₁ I₁₁, h11]
  have hschur : M.det = V.det * (M.toBlocks₂₂ - M.toBlocks₂₁ * V⁻¹ * M.toBlocks₁₂).det := by
    have hfrom := @Matrix.det_fromBlocks₁₁ _ _ _ _ _ _ _ _
      M.toBlocks₁₁ M.toBlocks₁₂ M.toBlocks₂₁ M.toBlocks₂₂ I₁₁
    rw [Matrix.fromBlocks_toBlocks M] at hfrom
    rw [hfrom, h_inv, h11]
  let S : Matrix (Fin 2) (Fin 2) ℝ := M.toBlocks₂₂ - M.toBlocks₂₁ * V⁻¹ * M.toBlocks₁₂
  let u : ℝ := φ.eval ‖z - xLast‖
  let L₁ : ℝ := ∑ j : Fin m, α₁ j * φ.eval ‖z - xInit j‖
  let L₂ : ℝ := ∑ i : Fin m, α₂ i * φ.eval ‖z - xInit i‖
  let Q : ℝ :=
    ∑ i : Fin m, ∑ j : Fin m, V⁻¹ i j * (φ.eval ‖z - xInit i‖ * φ.eval ‖z - xInit j‖)
  have h21_0 : ∀ i : Fin m, M.toBlocks₂₁ 0 i = w i := fun i ↦ by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inr_zero, snoc_blockEquiv_inl]
  have h21_1 : ∀ i : Fin m, M.toBlocks₂₁ 1 i = φ.eval ‖z - xInit i‖ := fun i ↦ by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₂₁, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inr_one, snoc_blockEquiv_inl]
  have h12_0 : ∀ j : Fin m, M.toBlocks₁₂ j 0 = w j := fun j ↦ by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inl, snoc_blockEquiv_inr_zero, norm_sub_rev]
  have h12_1 : ∀ j : Fin m, M.toBlocks₁₂ j 1 = φ.eval ‖z - xInit j‖ := fun j ↦ by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₁₂, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inl, snoc_blockEquiv_inr_one, norm_sub_rev]
  have h22_00 : M.toBlocks₂₂ 0 0 = 0 := by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inr_zero, sub_self, norm_zero,
      PolyharmonicSpline.eval_zero]
  have h22_01 : M.toBlocks₂₂ 0 1 = u := by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inr_zero, snoc_blockEquiv_inr_one,
      norm_sub_rev xLast z]
  have h22_10 : M.toBlocks₂₂ 1 0 = u := by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inr_one, snoc_blockEquiv_inr_zero]
  have h22_11 : M.toBlocks₂₂ 1 1 = 0 := by
    rw [hM_eq]
    dsimp only [Matrix.toBlocks₂₂, Matrix.submatrix_apply, Matrix.of_apply, e]
    rw [borderedMatrix_apply, snoc_blockEquiv_inr_one, sub_self, norm_zero,
      PolyharmonicSpline.eval_zero]
  have hS00 : S 0 0 = -C₀ := by
    dsimp only [S]
    rw [Matrix.sub_apply, h22_00]
    simp_rw [Matrix.mul_apply]
    simp only [h21_0, h12_0, zero_sub, C₀]
    congr 1
    simp_rw [Finset.sum_mul]
    exact Finset.sum_comm
  have hS01 : S 0 1 = u - L₁ := by
    dsimp only [S]
    rw [Matrix.sub_apply, h22_01]
    simp_rw [Matrix.mul_apply]
    simp only [h21_0, h12_1, L₁, α₁]
  have hS10 : S 1 0 = u - L₂ := by
    dsimp only [S, L₂, α₂]
    rw [Matrix.sub_apply, h22_10]
    simp_rw [Matrix.mul_apply, h21_1, h12_0, Finset.sum_mul]
    rw [Finset.sum_comm]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hS11 : S 1 1 = -Q := by
    dsimp only [S, Q]
    rw [Matrix.sub_apply, h22_11]
    simp_rw [Matrix.mul_apply, h21_1, h12_1, Finset.sum_mul]
    rw [Finset.sum_comm]
    simp only [zero_sub]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  have hS_det : S.det = -u ^ 2 + (L₁ + L₂) * u + (C₀ * Q - L₁ * L₂) := by
    rw [Matrix.det_fin_two, hS00, hS01, hS10, hS11]
    ring
  have hA_eq : A z = V.det * (L₁ + L₂) := by
    simp only [A, cA, L₁, L₂, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  have hB_eq : B z = V.det * (C₀ * Q - L₁ * L₂) := by
    simp only [B, cB, Q, L₁, L₂]
    have hprod :
        L₁ * L₂ =
          ∑ i : Fin m, ∑ j : Fin m,
            (α₁ i * α₂ j) * (φ.eval ‖z - xInit i‖ * φ.eval ‖z - xInit j‖) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      ring
    rw [hprod, Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hdet_M, hschur]
  change V.det * S.det = -V.det * u ^ 2 + A z * u + B z
  rw [hS_det, hA_eq, hB_eq]
  ring

/-! ### Non-Vanishing of `borderedDet` on Punctured Open Sets -/

/-- If `d ≥ 1`, `Ω` is open, `x : Fin (m + 1) → Ω` has pairwise distinct centers, and the leading
`m × m` principal minor `interpolationMatrix φ (Fin.init x)` is invertible, then `borderedDet φ x`
cannot vanish identically on `Ω \ Set.range x`. -/
theorem borderedDet_exists_ne_zero (φ : PolyharmonicSpline) {d m : ℕ} (hd : 1 ≤ d)
    {Ω : Set (EuclideanSpace ℝ (Fin d))} (hΩ : IsOpen Ω)
    {x : Fin (m + 1) → EuclideanSpace ℝ (Fin d)} (hx_mem : ∀ i, x i ∈ Ω)
    (hx_inj : Function.Injective x)
    (hV : IsUnit (interpolationMatrix φ (Fin.init x))) :
    ∃ z ∈ Ω \ Set.range x, borderedDet φ x z ≠ 0 := by
  by_contra hnot
  push Not at hnot
  obtain ⟨A, B, _, _, hA_an, hB_an, hquad⟩ := borderedDet_eq_quadratic φ x hx_inj hV
  set V := interpolationMatrix φ (Fin.init x)
  set xLast := x (Fin.last m)
  have hdet_ne : V.det ≠ 0 := isUnit_iff_ne_zero.mp ((Matrix.isUnit_iff_isUnit_det V).mp hV)
  let e : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have he_norm : ‖e‖ = 1 := by simp [e, PiLp.norm_single]
  let γ : ℝ → EuclideanSpace ℝ (Fin d) := fun t ↦ xLast + t • e
  have hγ_an : AnalyticAt ℝ γ 0 :=
    analyticAt_const.add (((ContinuousLinearMap.id ℝ ℝ).smulRight e).analyticAt 0)
  have hγ_open : IsOpen (γ ⁻¹' Ω) :=
    hΩ.preimage (continuous_const.add (continuous_id.smul continuous_const))
  have h0_mem : (0 : ℝ) ∈ γ ⁻¹' Ω := by
    simpa [γ, xLast] using hx_mem (Fin.last m)
  obtain ⟨r₁, hr₁_pos, hr₁⟩ := Metric.isOpen_iff.mp hγ_open 0 h0_mem
  have h_avoid : ∀ i : Fin m, ∃ δ > 0, ∀ t : ℝ, |t| < δ → γ t ≠ x (Fin.castSucc i) := by
    intro i
    have hne : x (Fin.castSucc i) ≠ xLast := hx_inj.ne (Fin.castSucc_ne_last i)
    have hpos : 0 < ‖x (Fin.castSucc i) - xLast‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    refine ⟨‖x (Fin.castSucc i) - xLast‖, hpos, fun t ht heq ↦ ?_⟩
    have hnorm : ‖γ t - xLast‖ = |t| := by
      simp [γ, norm_smul, Real.norm_eq_abs, he_norm]
    rw [← heq, hnorm] at ht
    exact lt_irrefl _ ht
  choose δ hδ_pos hδ using h_avoid
  let S : Finset ℝ := Finset.univ.image δ
  let r : ℝ := min r₁ (if hS : S.Nonempty then S.min' hS else 1)
  have hr_pos : 0 < r := by
    refine lt_min hr₁_pos ?_
    split_ifs with hS
    · obtain ⟨i, _, hi⟩ := Finset.mem_image.mp (Finset.min'_mem S hS)
      rw [← hi]
      exact hδ_pos i
    · exact zero_lt_one
  have h_zero_ne : ∀ t : ℝ, |t| < r → t ≠ 0 → borderedDet φ x (γ t) = 0 := by
    intro t ht ht0
    have ht_r₁ : dist t 0 < r₁ := by
      simpa [Real.dist_eq] using lt_of_lt_of_le ht (min_le_left _ _)
    have hmemΩ : γ t ∈ Ω := hr₁ ht_r₁
    have hnot_range : γ t ∉ Set.range x := by
      rintro ⟨k, hk⟩
      refine Fin.lastCases (fun hk_last ↦ ?_) (fun i hk_cast ↦ ?_) k hk
      · have hzero : t • e = 0 := by
          have : xLast + t • e = xLast := hk_last.symm
          exact add_eq_left.mp this
        rcases smul_eq_zero.mp hzero with rfl | he0
        · exact ht0 rfl
        · have hnorm0 : ‖e‖ = 0 := by rw [he0, norm_zero]
          linarith
      · have hS : S.Nonempty := ⟨δ i, Finset.mem_image_of_mem δ (Finset.mem_univ i)⟩
        have hr_le : r ≤ δ i :=
          (min_le_right _ _).trans (by
            split_ifs
            exact Finset.min'_le S (δ i) (Finset.mem_image_of_mem δ (Finset.mem_univ i)))
        exact hδ i t (lt_of_lt_of_le ht hr_le) hk_cast.symm
    exact hnot (γ t) ⟨hmemΩ, hnot_range⟩
  have hB0 : B xLast = 0 := by
    have hcont : ContinuousAt (fun t : ℝ ↦ borderedDet φ x (γ t)) 0 :=
      (continuous_borderedDet φ x).continuousAt.comp
        (continuous_const.add (continuous_id.smul continuous_const)).continuousAt
    have htend : Filter.Tendsto (fun t : ℝ ↦ borderedDet φ x (γ t)) (𝓝[≠] 0) (𝓝 0) := by
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin,
        nhdsWithin_le_nhds (Metric.ball_mem_nhds (0 : ℝ) hr_pos)] with t ht0 htr
      have habs : |t| < r := by simpa [Real.dist_eq] using htr
      exact (h_zero_ne t habs ht0).symm
    have hval0 : borderedDet φ x (γ 0) = 0 := tendsto_nhds_unique hcont.continuousWithinAt htend
    have h0_eq : γ 0 = xLast := by simp [γ]
    have hq0 := hquad xLast
    simp only [sub_self, norm_zero, PolyharmonicSpline.eval_zero, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, mul_zero, zero_add] at hq0
    linarith [h0_eq ▸ hval0]
  have hev_quad : ∀ᶠ t in 𝓝 (0 : ℝ),
      (φ.eval |t - 0|) ^ 2 = (A (γ t) / V.det) * φ.eval |t - 0| + (B (γ t) / V.det) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr_pos] with t htr
    have habs : |t| < r := by simpa [Real.dist_eq] using htr
    have hnorm : ‖γ t - xLast‖ = |t - 0| := by
      simp [γ, norm_smul, Real.norm_eq_abs, he_norm]
    have hdet0 : borderedDet φ x (γ t) = 0 := by
      by_cases ht0 : t = 0
      · subst ht0
        have h0_eq : γ 0 = xLast := by simp [γ]
        rw [h0_eq, hquad xLast]
        simp [hB0]
      · exact h_zero_ne t habs ht0
    have hq := hquad (γ t)
    rw [hdet0, hnorm] at hq
    have hmul : V.det * (φ.eval |t - 0|) ^ 2 = A (γ t) * φ.eval |t - 0| + B (γ t) := by
      linarith
    calc
      (φ.eval |t - 0|) ^ 2 = (V.det * (φ.eval |t - 0|) ^ 2) / V.det := by
        field_simp [hdet_ne]
      _ = (A (γ t) * φ.eval |t - 0| + B (γ t)) / V.det := by rw [hmul]
      _ = (A (γ t) / V.det) * φ.eval |t - 0| + (B (γ t) / V.det) := by ring
  have hα_an : AnalyticAt ℝ (fun t ↦ A (γ t) / V.det) 0 :=
    (hA_an.comp_of_eq hγ_an (by simp [γ])).div analyticAt_const hdet_ne
  have hβ_an : AnalyticAt ℝ (fun t ↦ B (γ t) / V.det) 0 :=
    (hB_an.comp_of_eq hγ_an (by simp [γ])).div analyticAt_const hdet_ne
  rcases φ with ⟨k, hk⟩ | ⟨ν, hν_pos, hν_not_int⟩
  · exact RadialBasis.not_eventuallyEq_tpsKernel_quadratic hk 0 ⟨_, _, hα_an, hβ_an, hev_quad⟩
  · exact RadialBasis.not_eventuallyEq_radialPowerKernel_quadratic hν_pos hν_not_int 0
      ⟨_, _, hα_an, hβ_an, hev_quad⟩

end Papers.arxiv_2312_13710
