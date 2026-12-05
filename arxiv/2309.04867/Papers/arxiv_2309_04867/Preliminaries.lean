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

public import PaperLib.Analysis.FixedPoint.AsymptoticallyNonexpansive
public import PaperLib.Analysis.FixedPoint.KrasnoselskiiAveraging
public import PaperLib.Analysis.FormalizedPaper.FirmlyNonexpansive
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Preliminaries: Norms, Non-Expansive Operators, and 2D Rotations

This module formalizes the mathematical preliminaries for finite-sample convergence analysis of
the two-dimensional rotation operator under the $\ell_2$ and $\ell_\infty$ norms:

- Standard $\ell_2$ and $\ell_\infty$ vector spaces on $\mathbb{R}^2$ (`Euclid2`, `Linf2`) and
  $\mathbb{R}^n$, coordinate constructors (`mkEuclid2`, `mkLinf2`), exact norm formulas,
  equivalence inequalities via `toLinf2 : Euclid2 ≃ₗ[ℝ] Linf2`, and the induced $\ell_\infty$
  matrix operator norm bound.
- Subset non-expansive (`IsNonexpansiveOn`), quasi-nonexpansive (`IsQuasiNonexpansiveOn`),
  asymptotically non-expansive (`IsAsymptoticallyNonexpansiveOn`), and asymptotically
  quasi-nonexpansive (`IsAsymptoticallyQuasiNonexpansive`) operator classes, hierarchy implications
  connecting them, and constant-step Krasnoselskii–Mann iteration
  (`krasnoselskiiMann_const_eq_iterate`).
- The two-dimensional counter-clockwise rotation matrix `rotMatrix`, its orthogonality, trace,
  determinant, angle-addition, and special-angle identities, continuous linear realizations `rotL2`
  and `rotLinf`, and uniqueness of the origin as a fixed point for angles $\theta \in (0, 2\pi)$
  (`fixedPoints_rotL2_eq_zero`, `fixedPoints_rotLinf_eq_zero`).

## Main declarations

- `Euclid2`, `Linf2`, `mkEuclid2`, `mkEuclid2_def`, `mkEuclid2_apply`, `euclid2_ext`, `mkLinf2`,
  `mkLinf2_def`, `mkLinf2_apply`, `linf2_ext`
- `norm_euclideanSpace_sq`, `norm_euclideanSpace_eq`, `norm_piLp_top_eq_iSup`, `norm_euclid2_sq`,
  `norm_euclid2_eq`, `norm_linf2_eq`
- `toLinf2`, `toLinf2_def`, `toLinf2_apply`, `toLinf2_symm_apply`, `norm_toLinf2_le`,
  `norm_le_sqrt_two_mul_norm_toLinf2`, `norm_toLinf2_symm_le`, `norm_le_norm_toLinf2_symm`
- `linf_mulVec_norm_le`, `linf2_mulVec_norm_le`, `matrix_linftyOpNorm_fin2`
- `IsAsymptoticallyQuasiNonexpansive`, `isAsymptoticallyQuasiNonexpansive_def`,
  `isAsymptoticallyQuasiNonexpansive_iff`,
  `IsAsymptoticallyNonexpansiveOn.isAsymptoticallyQuasiNonexpansive`,
  `IsQuasiNonexpansiveOn.isAsymptoticallyQuasiNonexpansive`, `krasnoselskiiMann_const_eq_iterate`
- `rotMatrix`, `rotMatrix_def`, `rotMatrix_apply_zero_zero`, `rotMatrix_apply_zero_one`,
  `rotMatrix_apply_one_zero`, `rotMatrix_apply_one_one`, `rotMatrix_transpose_mul_self`,
  `rotMatrix_mul_transpose_self`, `rotMatrix_add_transpose`, `rotMatrix_det`,
  `det_one_sub_rotMatrix`, `rotMatrix_add`, `rotMatrix_pi`, `rotMatrix_pi_div_two`, `rotL2`,
  `rotL2_def`, `rotL2_apply`, `rotL2_zero`, `rotL2_one`, `norm_rotL2`, `isNonexpansive_rotL2`,
  `rotLinf`, `rotLinf_def`, `rotLinf_apply`, `rotLinf_zero`, `rotLinf_one`, `toLinf2_rotL2`,
  `rotL2_eq_self_iff`, `rotLinf_eq_self_iff`, `fixedPoints_rotL2_eq_zero`,
  `fixedPoints_rotLinf_eq_zero`

## Source correspondence

Anchored to Section 2.1 of Mi Zhou, *"Finite-sample analysis of rotation
operator under $l_2$ norm and $l_\infty$ norm"* (`arXiv:2309.04867v1`):
- Vector $p$-norms ($p = 2, \infty$): `Euclid2`, `Linf2`, `mkEuclid2`, `mkLinf2`,
  `norm_euclideanSpace_sq`, `norm_euclideanSpace_eq`, `norm_piLp_top_eq_iSup`, `norm_euclid2_sq`,
  `norm_euclid2_eq`, `norm_linf2_eq`, `toLinf2`, `norm_toLinf2_le`,
  `norm_le_sqrt_two_mul_norm_toLinf2`, `norm_toLinf2_symm_le`, `norm_le_norm_toLinf2_symm`.
- Matrix $\ell_\infty$ operator norm and submultiplicativity (`\eqref{eqn:matrixnorm}`):
  `linf_mulVec_norm_le`, `linf2_mulVec_norm_le`, `matrix_linftyOpNorm_fin2`.
- Non-expansive, quasi-nonexpansive, and asymptotically nonexpansive mappings:
  `IsNonexpansive`, `IsQuasiNonexpansive`, `IsAsymptoticallyNonexpansive`,
  `IsAsymptoticallyQuasiNonexpansive`, and their equivalence bridges and hierarchy implications.
- Krasnoselskii–Mann iteration and fixed-point invariance of averaged maps: `kmSeq`,
  `kmSeq_const_eq_iterate`, `fixedPoints_averaged_eq`, `fixedPoints_averaged_eq_of_isNonexpansive`.
- Two-dimensional rotation operator and uniqueness of the zero fixed point for
  $\theta \in (0, 2\pi)$: `rotMatrix`, `rotL2`, `rotLinf`, `toLinf2_rotL2`,
  `rotL2_eq_self_iff`, `rotLinf_eq_self_iff`, `fixedPoints_rotL2_eq_zero`,
  `fixedPoints_rotLinf_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2309_04867

open scoped Matrix Matrix.Norms.Operator

noncomputable section

/-! ### Standard $\ell_2$ and $\ell_\infty$ Norms on $\mathbb{R}^n$ and $\mathbb{R}^2$ -/

section Norms

/-- Standard two-dimensional real Euclidean space $(\mathbb{R}^2, \|\cdot\|_2)$. -/
abbrev Euclid2 : Type := EuclideanSpace ℝ (Fin 2)

/-- Standard two-dimensional real space $(\mathbb{R}^2, \|\cdot\|_\infty)$ equipped with the
supremum norm. -/
abbrev Linf2 : Type := PiLp ⊤ (fun _ : Fin 2 ↦ ℝ)

/-- Construct a vector in `Euclid2` from its two real coordinates. -/
def mkEuclid2 (x y : ℝ) : Euclid2 :=
  WithLp.toLp 2 ![x, y]

/-- Definitional equality for `mkEuclid2`. -/
theorem mkEuclid2_def (x y : ℝ) : mkEuclid2 x y = WithLp.toLp 2 ![x, y] :=
  rfl

/-- Coordinate evaluation of `mkEuclid2`. -/
@[simp, grind =]
theorem mkEuclid2_apply (x y : ℝ) (i : Fin 2) : mkEuclid2 x y i = ![x, y] i :=
  rfl

/-- Extensionality for vectors in `Euclid2` via their two coordinates. -/
@[scoped ext]
theorem euclid2_ext {x y : Euclid2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Construct a vector in `Linf2` from its two real coordinates. -/
def mkLinf2 (x y : ℝ) : Linf2 :=
  WithLp.toLp ⊤ ![x, y]

/-- Definitional equality for `mkLinf2`. -/
theorem mkLinf2_def (x y : ℝ) : mkLinf2 x y = WithLp.toLp ⊤ ![x, y] :=
  rfl

/-- Coordinate evaluation of `mkLinf2`. -/
@[simp, grind =]
theorem mkLinf2_apply (x y : ℝ) (i : Fin 2) : mkLinf2 x y i = ![x, y] i :=
  rfl

/-- Extensionality for vectors in `Linf2` via their two coordinates. -/
@[scoped ext]
theorem linf2_ext {x y : Linf2} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

/-- Squared $\ell_2$ norm of a vector in $\mathbb{R}^n$. -/
theorem norm_euclideanSpace_sq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ ^ 2 = ∑ i : Fin n, x i ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]

/-- Explicit square-root formula for the $\ell_2$ norm on $\mathbb{R}^n$. -/
theorem norm_euclideanSpace_eq {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    ‖x‖ = Real.sqrt (∑ i : Fin n, x i ^ 2) := by
  rw [← Real.sqrt_sq (norm_nonneg x), norm_euclideanSpace_sq]

/-- Explicit supremum formula for the $\ell_\infty$ norm on $\mathbb{R}^n$. -/
theorem norm_piLp_top_eq_iSup {n : ℕ} (x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    ‖x‖ = ⨆ i : Fin n, |x i| := by
  rw [PiLp.norm_eq_ciSup]
  simp_rw [Real.norm_eq_abs]

/-- Squared $\ell_2$ norm on $\mathbb{R}^2$: $\|x\|_2^2 = x_0^2 + x_1^2$. -/
theorem norm_euclid2_sq (x : Euclid2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [norm_euclideanSpace_sq, Fin.sum_univ_two]

/-- Explicit $\ell_2$ norm formula on $\mathbb{R}^2$: $\|x\|_2 = \sqrt{x_0^2 + x_1^2}$. -/
theorem norm_euclid2_eq (x : Euclid2) : ‖x‖ = Real.sqrt (x 0 ^ 2 + x 1 ^ 2) := by
  rw [norm_euclideanSpace_eq, Fin.sum_univ_two]

/-- Explicit $\ell_\infty$ norm formula on $\mathbb{R}^2$: $\|x\|_\infty = \max(|x_0|, |x_1|)$. -/
theorem norm_linf2_eq (x : Linf2) : ‖x‖ = max |x 0| |x 1| := by
  rw [PiLp.norm_eq_ciSup]
  simp_rw [Real.norm_eq_abs]
  refine le_antisymm (ciSup_le fun i ↦ ?_) (max_le ?_ ?_)
  · fin_cases i
    · exact le_max_left _ _
    · exact le_max_right _ _
  · exact le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |x i|)) (0 : Fin 2)
  · exact le_ciSup (Finite.bddAbove_range (fun i : Fin 2 ↦ |x i|)) (1 : Fin 2)

/-- Canonical linear equivalence identifying `Euclid2` and `Linf2` via coordinates. -/
def toLinf2 : Euclid2 ≃ₗ[ℝ] Linf2 :=
  WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) ≪≫ₗ (WithLp.linearEquiv ⊤ ℝ (Fin 2 → ℝ)).symm

/-- Definitional equality for `toLinf2`. -/
theorem toLinf2_def :
    toLinf2 =
      WithLp.linearEquiv 2 ℝ (Fin 2 → ℝ) ≪≫ₗ (WithLp.linearEquiv ⊤ ℝ (Fin 2 → ℝ)).symm :=
  rfl

/-- Coordinate evaluation of `toLinf2`. -/
@[simp, grind =]
theorem toLinf2_apply (x : Euclid2) (i : Fin 2) : toLinf2 x i = x i :=
  rfl

/-- Coordinate evaluation of `toLinf2.symm`. -/
@[simp, grind =]
theorem toLinf2_symm_apply (x : Linf2) (i : Fin 2) : toLinf2.symm x i = x i :=
  rfl

/-- On $\mathbb{R}^2$, the $\ell_\infty$ norm is bounded above by the $\ell_2$ norm. -/
theorem norm_toLinf2_le (x : Euclid2) : ‖toLinf2 x‖ ≤ ‖x‖ := by
  rw [norm_linf2_eq, max_le_iff]
  refine ⟨?_, ?_⟩
  · simpa using PiLp.norm_apply_le x 0
  · simpa using PiLp.norm_apply_le x 1

/-- On $\mathbb{R}^2$, the $\ell_2$ norm is bounded above by $\sqrt{2}$ times the $\ell_\infty$
norm. -/
theorem norm_le_sqrt_two_mul_norm_toLinf2 (x : Euclid2) : ‖x‖ ≤ Real.sqrt 2 * ‖toLinf2 x‖ := by
  rw [norm_euclid2_eq, norm_linf2_eq]
  set m : ℝ := max |x 0| |x 1|
  have hm_nonneg : 0 ≤ m := (abs_nonneg (x 0)).trans (le_max_left _ _)
  have hx0 : x 0 ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (x 0), le_max_left |x 0| |x 1|]) (le_max_left _ _)
  have hx1 : x 1 ^ 2 ≤ m ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq' (by linarith [abs_nonneg (x 1), le_max_right |x 0| |x 1|]) (le_max_right _ _)
  calc
    Real.sqrt (x 0 ^ 2 + x 1 ^ 2) ≤ Real.sqrt (2 * m ^ 2) :=
      Real.sqrt_le_sqrt (by linarith)
    _ = Real.sqrt 2 * Real.sqrt (m ^ 2) := Real.sqrt_mul (by norm_num) _
    _ = Real.sqrt 2 * m := by rw [Real.sqrt_sq hm_nonneg]

/-- On $\mathbb{R}^2$, the Euclidean norm of `toLinf2.symm x` is at most $\sqrt{2} \|x\|_\infty$. -/
theorem norm_toLinf2_symm_le (x : Linf2) : ‖toLinf2.symm x‖ ≤ Real.sqrt 2 * ‖x‖ := by
  simpa using norm_le_sqrt_two_mul_norm_toLinf2 (toLinf2.symm x)

/-- On $\mathbb{R}^2$, the $\ell_\infty$ norm of `x` is at most the Euclidean norm of
`toLinf2.symm x`. -/
theorem norm_le_norm_toLinf2_symm (x : Linf2) : ‖x‖ ≤ ‖toLinf2.symm x‖ := by
  simpa using norm_toLinf2_le (toLinf2.symm x)

/-- Induced $\ell_\infty$ matrix-vector norm inequality
$\|A x\|_\infty \le \|A\|_\infty \|x\|_\infty$ on $\mathbb{R}^n$. -/
theorem linf_mulVec_norm_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (x : PiLp ⊤ (fun _ : Fin n ↦ ℝ)) :
    ‖(WithLp.equiv ⊤ (Fin m → ℝ)).symm (A *ᵥ (WithLp.equiv ⊤ (Fin n → ℝ) x))‖ ≤
      ‖A‖ * ‖x‖ := by
  rw [WithLp.equiv_symm_apply, PiLp.norm_toLp]
  simpa [WithLp.equiv_apply, PiLp.norm_ofLp] using Matrix.linfty_opNorm_mulVec A (WithLp.ofLp x)

/-- Induced $\ell_\infty$ matrix-vector norm inequality
$\|A x\|_\infty \le \|A\|_\infty \|x\|_\infty$ on $\mathbb{R}^2$. -/
theorem linf2_mulVec_norm_le (A : Matrix (Fin 2) (Fin 2) ℝ) (x : Linf2) :
    ‖(WithLp.equiv ⊤ (Fin 2 → ℝ)).symm (A *ᵥ (WithLp.equiv ⊤ (Fin 2 → ℝ) x))‖ ≤
      ‖A‖ * ‖x‖ :=
  linf_mulVec_norm_le A x

/-- Explicit row-sum formula for the $\ell_\infty$ operator norm of a $2 \times 2$ real matrix. -/
theorem matrix_linftyOpNorm_fin2 (A : Matrix (Fin 2) (Fin 2) ℝ) :
    ‖A‖ = max (|A 0 0| + |A 0 1|) (|A 1 0| + |A 1 1|) := by
  rw [Matrix.linfty_opNorm_def]
  simp only [Fin.sum_univ_two]
  have hsup :
      ((Finset.univ : Finset (Fin 2)).sup fun i : Fin 2 ↦ ‖A i 0‖₊ + ‖A i 1‖₊) =
        max (‖A 0 0‖₊ + ‖A 0 1‖₊) (‖A 1 0‖₊ + ‖A 1 1‖₊) := by
    refine le_antisymm (Finset.sup_le fun i _ ↦ ?_) (max_le ?_ ?_)
    · fin_cases i
      · exact le_max_left _ _
      · exact le_max_right _ _
    · exact Finset.le_sup (f := fun i : Fin 2 ↦ ‖A i 0‖₊ + ‖A i 1‖₊) (Finset.mem_univ 0)
    · exact Finset.le_sup (f := fun i : Fin 2 ↦ ‖A i 0‖₊ + ‖A i 1‖₊) (Finset.mem_univ 1)
  rw [hsup, NNReal.coe_max, NNReal.coe_add, NNReal.coe_add, coe_nnNorm, coe_nnNorm,
    coe_nnNorm, coe_nnNorm, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    Real.norm_eq_abs]

end Norms

/-! ### Non-Expansive Operator Hierarchy, KM Iteration, and Averaged Fixed Points -/

section OperatorHierarchy

section NormedDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- A map $T : E \to E$ is *asymptotically quasi-nonexpansive* on $C \subseteq E$ if there
exists a nonnegative sequence $(u_n)$ with $u_n \to 0$ such that
$\|T^n(x) - p\| \le (1 + u_n) \|x - p\|$ for all $n \ge 1$, $x \in C$, and
$p \in C \cap \mathrm{Fix}(T)$. -/
def IsAsymptoticallyQuasiNonexpansive (C : Set E) (T : E → E) : Prop :=
  ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧ Filter.Tendsto u Filter.atTop (nhds 0) ∧
    ∀ n ≥ 1, ∀ x ∈ C, ∀ p ∈ fixedPointsOn C T, ‖T^[n] x - p‖ ≤ (1 + u n) * ‖x - p‖

/-- Definitional equality for `IsAsymptoticallyQuasiNonexpansive`. -/
theorem isAsymptoticallyQuasiNonexpansive_def (C : Set E) (T : E → E) :
    IsAsymptoticallyQuasiNonexpansive C T =
      (∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧ Filter.Tendsto u Filter.atTop (nhds 0) ∧
        ∀ n ≥ 1, ∀ x ∈ C, ∀ p ∈ fixedPointsOn C T,
          ‖T^[n] x - p‖ ≤ (1 + u n) * ‖x - p‖) :=
  rfl

/-- Unfolding characterization of `IsAsymptoticallyQuasiNonexpansive`. -/
@[simp, grind =]
theorem isAsymptoticallyQuasiNonexpansive_iff {C : Set E} {T : E → E} :
    IsAsymptoticallyQuasiNonexpansive C T ↔
      ∃ u : ℕ → ℝ, (∀ n, 0 ≤ u n) ∧ Filter.Tendsto u Filter.atTop (nhds 0) ∧
        ∀ n ≥ 1, ∀ x ∈ C, ∀ p ∈ fixedPointsOn C T,
          ‖T^[n] x - p‖ ≤ (1 + u n) * ‖x - p‖ :=
  Iff.rfl

/-- Every asymptotically non-expansive mapping on $C$ is asymptotically quasi-nonexpansive
on $C$. -/
theorem IsAsymptoticallyNonexpansiveOn.isAsymptoticallyQuasiNonexpansive {C : Set E} {T : E → E}
    (hT : IsAsymptoticallyNonexpansiveOn C T) :
    IsAsymptoticallyQuasiNonexpansive C T := by
  obtain ⟨k, _, hk_lim, hk⟩ := hT.exists_nonneg_modulus
  refine ⟨fun n ↦ max (k n - 1) 0, fun n ↦ le_max_right _ _, ?_, fun n _ x hx p hp ↦ ?_⟩
  · have hsub : Filter.Tendsto (fun n ↦ k n - 1) Filter.atTop (nhds (1 - 1)) :=
      hk_lim.sub tendsto_const_nhds
    have hmax := hsub.max (tendsto_const_nhds (x := (0 : ℝ)))
    simpa using hmax
  · obtain ⟨hpC, hpFix⟩ := mem_fixedPointsOn_iff.mp hp
    nth_rw 1 [← (hpFix.iterate n).eq]
    exact (hk n hx hpC).trans
      (mul_le_mul_of_nonneg_right (by linarith [le_max_left (k n - 1) 0]) (norm_nonneg _))

/-- Every quasi-nonexpansive self-map of $C$ is asymptotically quasi-nonexpansive on $C$. -/
theorem IsQuasiNonexpansiveOn.isAsymptoticallyQuasiNonexpansive {C : Set E} {T : E → E}
    (hT : IsQuasiNonexpansiveOn C T) (hMaps : Set.MapsTo T C C) :
    IsAsymptoticallyQuasiNonexpansive C T := by
  refine ⟨fun _ ↦ 0, fun _ ↦ le_rfl, tendsto_const_nhds, fun n hn x hx p hp ↦ ?_⟩
  clear hn
  rw [add_zero, one_mul]
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Function.iterate_succ_apply']
    exact (hT.2 (hMaps.iterate m hx) hp).trans ih

end NormedDefs

section KMIteration

/-- Constant-step-size Krasnoselskii–Mann iteration `krasnoselskiiMann` equals Picard iteration of
the averaged map `krasnoselskiiAvg α T`. -/
theorem krasnoselskiiMann_const_eq_iterate {E : Type*} [AddCommGroup E] [Module ℝ E]
    (T : E → E) (α : ℝ) (x₀ : E) (n : ℕ) :
    krasnoselskiiMann T (fun _ ↦ α) x₀ n = (krasnoselskiiAvg α T)^[n] x₀ := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [krasnoselskiiMann_succ, ih, Function.iterate_succ_apply', krasnoselskiiAvg_apply]

end KMIteration

end OperatorHierarchy

/-! ### Two-Dimensional Rotation Operator and Fixed-Point Uniqueness -/

section RotationOperator

/-- Two-dimensional counter-clockwise rotation matrix $R(\theta)$ by angle
$\theta \in \mathbb{R}$. -/
def rotMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]

/-- Definitional equality for `rotMatrix`. -/
theorem rotMatrix_def (θ : ℝ) :
    rotMatrix θ = Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] :=
  rfl

/-- Top-left entry of `rotMatrix θ` is $\cos \theta$. -/
@[simp, grind =]
theorem rotMatrix_apply_zero_zero (θ : ℝ) : rotMatrix θ 0 0 = Real.cos θ :=
  rfl

/-- Top-right entry of `rotMatrix θ` is $-\sin \theta$. -/
@[simp, grind =]
theorem rotMatrix_apply_zero_one (θ : ℝ) : rotMatrix θ 0 1 = -Real.sin θ :=
  rfl

/-- Bottom-left entry of `rotMatrix θ` is $\sin \theta$. -/
@[simp, grind =]
theorem rotMatrix_apply_one_zero (θ : ℝ) : rotMatrix θ 1 0 = Real.sin θ :=
  rfl

/-- Bottom-right entry of `rotMatrix θ` is $\cos \theta$. -/
@[simp, grind =]
theorem rotMatrix_apply_one_one (θ : ℝ) : rotMatrix θ 1 1 = Real.cos θ :=
  rfl

/-- Orthogonality relation $R(\theta)^\top R(\theta) = I$. -/
theorem rotMatrix_transpose_mul_self (θ : ℝ) : (rotMatrix θ)ᵀ * rotMatrix θ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simpa only [← sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa only [← sq] using Real.sin_sq_add_cos_sq θ

/-- Orthogonality relation $R(\theta) R(\theta)^\top = I$. -/
theorem rotMatrix_mul_transpose_self (θ : ℝ) : rotMatrix θ * (rotMatrix θ)ᵀ = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · simpa only [← sq] using Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · simpa only [← sq] using Real.sin_sq_add_cos_sq θ

/-- Symmetric part identity $R(\theta) + R(\theta)^\top = 2 \cos(\theta) I$. -/
theorem rotMatrix_add_transpose (θ : ℝ) :
    rotMatrix θ + (rotMatrix θ)ᵀ = (2 * Real.cos θ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Determinant identity $\det R(\theta) = 1$. -/
theorem rotMatrix_det (θ : ℝ) : (rotMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotMatrix_apply_zero_zero, rotMatrix_apply_one_one, rotMatrix_apply_zero_one,
    rotMatrix_apply_one_zero, neg_mul, sub_neg_eq_add]
  simpa only [← sq] using Real.cos_sq_add_sin_sq θ

/-- Determinant of $I - R(\theta)$ equals $2 (1 - \cos \theta)$. -/
theorem det_one_sub_rotMatrix (θ : ℝ) : (1 - rotMatrix θ).det = 2 * (1 - Real.cos θ) := by
  rw [Matrix.det_fin_two]
  simp only [Matrix.sub_apply, Matrix.one_apply_eq, rotMatrix_apply_zero_zero,
    rotMatrix_apply_one_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.one_apply_ne,
    rotMatrix_apply_zero_one, zero_sub, neg_neg, one_ne_zero, rotMatrix_apply_one_zero]
  linear_combination Real.cos_sq_add_sin_sq θ

/-- Angle-addition homomorphism $R(\theta_1 + \theta_2) = R(\theta_1) R(\theta_2)$. -/
theorem rotMatrix_add (θ₁ θ₂ : ℝ) :
    rotMatrix (θ₁ + θ₂) = rotMatrix θ₁ * rotMatrix θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Real.cos_add, Real.sin_add] <;> ring

/-- Half-turn rotation matrix at $\theta = \pi$: $R(\pi) = -I$. -/
theorem rotMatrix_pi : rotMatrix Real.pi = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_pi, Real.sin_pi]

/-- Quarter-turn rotation matrix at $\theta = \pi / 2$. -/
theorem rotMatrix_pi_div_two :
    rotMatrix (Real.pi / 2) = Matrix.of ![![0, -1], ![1, 0]] := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Real.cos_pi_div_two, Real.sin_pi_div_two]

/-- Two-dimensional counter-clockwise rotation operator on `Euclid2`. -/
def rotL2 (θ : ℝ) : Euclid2 →L[ℝ] Euclid2 :=
  (Matrix.toLpLin 2 2 (rotMatrix θ)).toContinuousLinearMap

/-- Definitional equality for `rotL2`. -/
theorem rotL2_def (θ : ℝ) :
    rotL2 θ = (Matrix.toLpLin 2 2 (rotMatrix θ)).toContinuousLinearMap :=
  rfl

/-- Evaluation formula for `rotL2`. -/
@[simp, grind =]
theorem rotL2_apply (θ : ℝ) (x : Euclid2) :
    rotL2 θ x = WithLp.toLp 2 (rotMatrix θ *ᵥ WithLp.ofLp x) :=
  rfl

/-- First coordinate of `rotL2 θ x`: $\cos(\theta) x_0 - \sin(\theta) x_1$. -/
theorem rotL2_zero (θ : ℝ) (x : Euclid2) :
    rotL2 θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Second coordinate of `rotL2 θ x`: $\sin(\theta) x_0 + \cos(\theta) x_1$. -/
theorem rotL2_one (θ : ℝ) (x : Euclid2) :
    rotL2 θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Two-dimensional rotation preserves the Euclidean norm: $\|R(\theta) x\|_2 = \|x\|_2$. -/
theorem norm_rotL2 (θ : ℝ) (x : Euclid2) : ‖rotL2 θ x‖ = ‖x‖ := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_euclid2_sq, norm_euclid2_sq,
    rotL2_zero, rotL2_one]
  linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

/-- Two-dimensional counter-clockwise rotation operator on `Linf2`. -/
def rotLinf (θ : ℝ) : Linf2 →L[ℝ] Linf2 :=
  (Matrix.toLpLin ⊤ ⊤ (rotMatrix θ)).toContinuousLinearMap

/-- Definitional equality for `rotLinf`. -/
theorem rotLinf_def (θ : ℝ) :
    rotLinf θ = (Matrix.toLpLin ⊤ ⊤ (rotMatrix θ)).toContinuousLinearMap :=
  rfl

/-- Evaluation formula for `rotLinf`. -/
@[simp, grind =]
theorem rotLinf_apply (θ : ℝ) (x : Linf2) :
    rotLinf θ x = WithLp.toLp ⊤ (rotMatrix θ *ᵥ WithLp.ofLp x) :=
  rfl

/-- First coordinate of `rotLinf θ x`: $\cos(\theta) x_0 - \sin(\theta) x_1$. -/
theorem rotLinf_zero (θ : ℝ) (x : Linf2) :
    rotLinf θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg]

/-- Second coordinate of `rotLinf θ x`: $\sin(\theta) x_0 + \cos(\theta) x_1$. -/
theorem rotLinf_one (θ : ℝ) (x : Linf2) :
    rotLinf θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Intertwining between `rotL2` and `rotLinf` via the coordinate equivalence `toLinf2`. -/
theorem toLinf2_rotL2 (θ : ℝ) (x : Euclid2) :
    toLinf2 (rotL2 θ x) = rotLinf θ (toLinf2 x) :=
  rfl

private lemma cos_lt_one_of_mem_Ioo {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Real.cos θ < 1 := by
  refine lt_of_le_of_ne (Real.cos_le_one θ) fun hcos ↦ ?_
  have h0 : θ = 0 :=
    (Real.cos_eq_one_iff_of_lt_of_lt (by linarith [hθ.1, Real.pi_pos]) hθ.2).mp hcos
  exact hθ.1.ne' h0

private lemma rotMatrix_mulVec_eq_self_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi))
    (v : Fin 2 → ℝ) : rotMatrix θ *ᵥ v = v ↔ v = 0 := by
  refine ⟨fun hv ↦ ?_, fun hv ↦ by subst hv; simp⟩
  have h0 : (1 - Real.cos θ) * v 0 + Real.sin θ * v 1 = 0 := by
    have hmul0 : Real.cos θ * v 0 - Real.sin θ * v 1 = v 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two, sub_eq_add_neg] using
        congr_fun hv 0
    linarith
  have h1 : -Real.sin θ * v 0 + (1 - Real.cos θ) * v 1 = 0 := by
    have hmul1 : Real.sin θ * v 0 + Real.cos θ * v 1 = v 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using
        congr_fun hv 1
    linarith
  have hcos : 1 - Real.cos θ ≠ 0 := sub_ne_zero.mpr (cos_lt_one_of_mem_Ioo hθ).ne'
  have htrig : (1 - Real.cos θ) ^ 2 + Real.sin θ ^ 2 = 2 * (1 - Real.cos θ) := by
    linear_combination Real.cos_sq_add_sin_sq θ
  have hv0 : 2 * (1 - Real.cos θ) * v 0 = 0 := by
    rw [← htrig]
    linear_combination (1 - Real.cos θ) * h0 - Real.sin θ * h1
  have hv1 : 2 * (1 - Real.cos θ) * v 1 = 0 := by
    rw [← htrig]
    linear_combination Real.sin θ * h0 + (1 - Real.cos θ) * h1
  have hv0' : v 0 = 0 := (mul_eq_zero.mp hv0).resolve_left (mul_ne_zero two_ne_zero hcos)
  have hv1' : v 1 = 0 := (mul_eq_zero.mp hv1).resolve_left (mul_ne_zero two_ne_zero hcos)
  ext i
  fin_cases i
  · exact hv0'
  · exact hv1'

/-- For any rotation angle $\theta \in (0, 2\pi)$, $x \in \mathbb{R}^2$ is fixed by `rotL2 θ`
if and only if $x = 0$. -/
theorem rotL2_eq_self_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (x : Euclid2) :
    rotL2 θ x = x ↔ x = 0 := by
  rw [rotL2_apply, ← (WithLp.ofLp_injective 2).eq_iff]
  simpa using rotMatrix_mulVec_eq_self_iff hθ (WithLp.ofLp x)

/-- For any rotation angle $\theta \in (0, 2\pi)$, $x \in \mathbb{R}^2$ is fixed by `rotLinf θ`
if and only if $x = 0$. -/
theorem rotLinf_eq_self_iff {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) (x : Linf2) :
    rotLinf θ x = x ↔ x = 0 := by
  rw [rotLinf_apply, ← (WithLp.ofLp_injective ⊤).eq_iff]
  simpa using rotMatrix_mulVec_eq_self_iff hθ (WithLp.ofLp x)

/-- For any rotation angle $\theta \in (0, 2\pi)$, the fixed-point set of `rotL2 θ` is
$\{0\}$. -/
theorem fixedPoints_rotL2_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Function.fixedPoints (rotL2 θ) = {0} := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, rotL2_eq_self_iff hθ,
    Set.mem_singleton_iff]

/-- For any rotation angle $\theta \in (0, 2\pi)$, the fixed-point set of `rotLinf θ` is
$\{0\}$. -/
theorem fixedPoints_rotLinf_eq_zero {θ : ℝ} (hθ : θ ∈ Set.Ioo 0 (2 * Real.pi)) :
    Function.fixedPoints (rotLinf θ) = {0} := by
  ext x
  simp only [Function.mem_fixedPoints, Function.IsFixedPt, rotLinf_eq_self_iff hθ,
    Set.mem_singleton_iff]

end RotationOperator

end

end Papers.arxiv_2309_04867
