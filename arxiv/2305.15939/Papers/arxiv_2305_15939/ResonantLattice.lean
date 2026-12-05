module
/- Source paper attribution (adapted work):
   Adapted in Lean 4 from Ambre Chabert, https://arxiv.org/abs/2305.15939 (v2, (c) 2024 authors,
   CC BY 4.0 https://creativecommons.org/licenses/by/4.0/), without warranties; no author
   endorsement implied (see README.md). -/
public import Mathlib.Analysis.Complex.Basic

/-!
# Resonant Lattice Interactions and Orthogonal Mode Families

Formalization of integer-lattice resonance geometry, orthogonal frequency families, support
invariance, finite-support $\ell^2$ conservation, chain reduction, and
Section 4.2 active-mode localization from Sections 2 and 4.2 of
`main.tex`.

## Main declarations

* **Lattice geometry**: `dotZ`, `normSqZ`, `normZ`, `rot90`, `dotZ_rot90_eq_zero_iff`,
  `abs_cast_le_normZ`, `normZ_smul_nat`, `normSqZ_add_of_dotZ_zero`.
* **Resonant frequencies & sets**: `omegaPlus`, `omegaMinus`, `gammaResPlus`,
  `gammaResMinus`, `mem_gammaResPlus_iff`, `mem_gammaResMinus_iff`,
  `mem_gammaResPlus_iff_mem_gammaResMinus`, `two_le_natAbs_omega*_of_notMem`,
  `one_le_abs_omega*_of_notMem`, witnesses.
* **Orthogonal families**: `IsResonantFamily`, `IsResonantPrefix`,
  `resonantPrefix`, `seqMOf`, `seqLOf`, `isResonantFamily_seqOf`, `exists_resonantFreqFamilies`,
  `exists_not_isResonantFamily`, `baseMode`, `resM`, `resL`, `instIsResonantFamilyRes`,
  `normZ_res*_ge_factorial`, `normZ_res*_le_factorial`.
* **Support invariance, chain reduction & $\ell^2$**: `lambdaSet`, `lambdaPrimeSet`, `sigmaSet`,
  `disjoint_lambdaPrimeSet_sigmaSet`, `rfsStepZeroOutside`, `rfsSum_m_eq`, `rfsSum_m_sub_l_eq`,
  `re_sum_conj_mul_rfs_eq_zero`.
* **Section 4.2 localization**: `finsetE`, `mem_finsetE_iff`, `card_finsetE_le`, `card_finsetE_eq`,
  `sub_mem_pair_neg_finset_iff`, `rfsTerm_eq_zero_of_notMem_finsetE`.

## Source correspondence

* `main.tex`, Section 2 (`\label{lem:ortho}`, ll. 151–306) and Section 4.2 (ll. 828–843).

## Formalization Notes

* **Lemma 2.3 Case (i) typo (l. 264)**: the source prints $n - m_k = l_k$ instead of
  $n - m_k = l_{k'}$ before invoking $(P_8)$; `rfsStepZeroOutside` uses $l_{k'}$.
* **Active-mode index & horizon typos (ll. 830, 839)**: in the Duhamel sum over $(m, n - m)$
  (l. 813), the index in $E_k$ is $m$, and $T_n$ on l. 839 stands for $T_N$ (see
  `README.md#formalization-notes` §3).
-/

public section

namespace Papers.arxiv_2305_15939

open scoped Nat

/-! ### 1. Two-Dimensional Integer Lattice Geometry -/

/-- Standard Euclidean inner product on $\mathbb{Z}^2$ (`Fin 2 → ℤ`). -/
def dotZ (u v : Fin 2 → ℤ) : ℤ := u 0 * v 0 + u 1 * v 1

/-- Defining equality for `dotZ`. -/
theorem dotZ_def (u v : Fin 2 → ℤ) : dotZ u v = u 0 * v 0 + u 1 * v 1 := by rfl

/-- Squared Euclidean norm `dotZ u u` on `Fin 2 → ℤ`. -/
def normSqZ (u : Fin 2 → ℤ) : ℤ := dotZ u u

/-- Defining equality for `normSqZ`. -/
theorem normSqZ_def (u : Fin 2 → ℤ) : normSqZ u = dotZ u u := by rfl

/-- Counterclockwise quarter-turn rotation `(-u 1, u 0)` on `Fin 2 → ℤ`. -/
def rot90 (u : Fin 2 → ℤ) : Fin 2 → ℤ := ![-u 1, u 0]

/-- Defining equality for `rot90`. -/
theorem rot90_def (u : Fin 2 → ℤ) : rot90 u = ![-u 1, u 0] := by rfl

/-- Euclidean norm `|u|` on `Fin 2 → ℤ` as a real number. -/
noncomputable def normZ (u : Fin 2 → ℤ) : ℝ := Real.sqrt (normSqZ u : ℝ)

/-- Defining equality for `normZ`. -/
theorem normZ_def (u : Fin 2 → ℤ) : normZ u = Real.sqrt (normSqZ u : ℝ) := by rfl

private lemma fin2_ext {u v : Fin 2 → ℤ} (h0 : u 0 = v 0) (h1 : u 1 = v 1) : u = v := by
  ext i; fin_cases i <;> assumption

/-- Symmetry of `dotZ`. -/
theorem dotZ_comm (u v : Fin 2 → ℤ) : dotZ u v = dotZ v u := by rw [dotZ_def, dotZ_def]; ring

/-- Left zero cancellation for `dotZ`. -/
@[simp, grind =] theorem dotZ_zero_left (v : Fin 2 → ℤ) : dotZ 0 v = 0 := by rw [dotZ_def]; simp

/-- Right zero cancellation for `dotZ`. -/
@[simp, grind =] theorem dotZ_zero_right (u : Fin 2 → ℤ) : dotZ u 0 = 0 := by rw [dotZ_comm]; simp

/-- Left negation for `dotZ`. -/
@[simp, grind =] theorem dotZ_neg_left (u v : Fin 2 → ℤ) :
    dotZ (-u) v = -dotZ u v := by rw [dotZ_def, dotZ_def]; simp; ring

/-- Right negation for `dotZ`. -/
@[simp, grind =] theorem dotZ_neg_right (u v : Fin 2 → ℤ) :
    dotZ u (-v) = -dotZ u v := by rw [dotZ_comm, dotZ_neg_left, dotZ_comm]

/-- Left additivity for `dotZ`. -/
@[simp, grind =] theorem dotZ_add_left (u₁ u₂ v : Fin 2 → ℤ) :
    dotZ (u₁ + u₂) v = dotZ u₁ v + dotZ u₂ v := by rw [dotZ_def, dotZ_def, dotZ_def]; simp; ring

/-- Right additivity for `dotZ`. -/
@[simp, grind =] theorem dotZ_add_right (u v₁ v₂ : Fin 2 → ℤ) :
    dotZ u (v₁ + v₂) = dotZ u v₁ + dotZ u v₂ := by
  rw [dotZ_comm, dotZ_add_left, dotZ_comm u, dotZ_comm u]

/-- Left subtraction for `dotZ`. -/
@[simp, grind =] theorem dotZ_sub_left (u₁ u₂ v : Fin 2 → ℤ) :
    dotZ (u₁ - u₂) v = dotZ u₁ v - dotZ u₂ v := by
  rw [sub_eq_add_neg, dotZ_add_left, dotZ_neg_left]; rfl

/-- Right subtraction for `dotZ`. -/
@[simp, grind =] theorem dotZ_sub_right (u v₁ v₂ : Fin 2 → ℤ) :
    dotZ u (v₁ - v₂) = dotZ u v₁ - dotZ u v₂ := by
  rw [sub_eq_add_neg, dotZ_add_right, dotZ_neg_right]; rfl

/-- Left integer scalar multiplication for `dotZ`. -/
@[grind =] theorem dotZ_smul_left (c : ℤ) (u v : Fin 2 → ℤ) :
    dotZ (c • u) v = c * dotZ u v := by rw [dotZ_def, dotZ_def]; simp; ring

/-- Right integer scalar multiplication for `dotZ`. -/
@[grind =] theorem dotZ_smul_right (c : ℤ) (u v : Fin 2 → ℤ) :
    dotZ u (c • v) = c * dotZ u v := by rw [dotZ_comm, dotZ_smul_left, dotZ_comm]

/-- Left natural scalar multiplication for `dotZ`. -/
@[grind =] theorem dotZ_nsmul_left (n : ℕ) (u v : Fin 2 → ℤ) :
    dotZ (n • u) v = (n : ℤ) * dotZ u v := by rw [← natCast_zsmul, dotZ_smul_left]

/-- Right natural scalar multiplication for `dotZ`. -/
@[grind =] theorem dotZ_nsmul_right (n : ℕ) (u v : Fin 2 → ℤ) :
    dotZ u (n • v) = (n : ℤ) * dotZ u v := by rw [← natCast_zsmul, dotZ_smul_right]

/-- Coordinate expansion of `normSqZ`. -/
theorem normSqZ_eq_sq_add_sq (u : Fin 2 → ℤ) :
    normSqZ u = u 0 ^ 2 + u 1 ^ 2 := by rw [normSqZ_def, dotZ_def]; ring

/-- Nonnegativity of `normSqZ`. -/
theorem normSqZ_nonneg (u : Fin 2 → ℤ) : 0 ≤ normSqZ u := by rw [normSqZ_eq_sq_add_sq]; positivity

/-- Vanishing of `normSqZ` at `0`. -/
@[simp, grind =] theorem normSqZ_zero : normSqZ 0 = 0 := by rw [normSqZ_def, dotZ_zero_left]

/-- Invariance of `normSqZ` under negation. -/
@[simp, grind =] theorem normSqZ_neg (u : Fin 2 → ℤ) : normSqZ (-u) = normSqZ u := by
  rw [normSqZ_def, dotZ_neg_left, dotZ_neg_right, neg_neg, ← normSqZ_def]

/-- Characterization of `normSqZ u = 0`. -/
@[simp, grind =] theorem normSqZ_eq_zero_iff {u : Fin 2 → ℤ} : normSqZ u = 0 ↔ u = 0 := by
  rw [normSqZ_eq_sq_add_sq]; refine ⟨fun h ↦ fin2_ext ?_ ?_, fun h ↦ by subst h; simp⟩ <;>
    · simp only [Pi.zero_apply]; nlinarith [sq_nonneg (u 0), sq_nonneg (u 1)]

/-- Positivity characterization of `normSqZ`. -/
theorem normSqZ_pos_iff {u : Fin 2 → ℤ} : 0 < normSqZ u ↔ u ≠ 0 :=
  ⟨fun h hu ↦ by subst hu; simp at h,
    fun h ↦ lt_of_le_of_ne (normSqZ_nonneg u) (Ne.symm (mt normSqZ_eq_zero_iff.mp h))⟩

/-- Pythagorean identity for `normSqZ` of orthogonal vectors. -/
theorem normSqZ_add_of_dotZ_zero {u v : Fin 2 → ℤ} (h : dotZ u v = 0) :
    normSqZ (u + v) = normSqZ u + normSqZ v := by
  rw [normSqZ_def, dotZ_add_left, dotZ_add_right, dotZ_add_right, dotZ_comm v u, h]
  simp [normSqZ_def]

/-- Scaling of `normSqZ` by an integer scalar. -/
@[grind =] theorem normSqZ_smul (c : ℤ) (u : Fin 2 → ℤ) : normSqZ (c • u) = c ^ 2 * normSqZ u := by
  rw [normSqZ_def, dotZ_smul_left, dotZ_smul_right, ← normSqZ_def]; ring

/-- Nonnegativity of `normZ`. -/
theorem normZ_nonneg (u : Fin 2 → ℤ) : 0 ≤ normZ u := by rw [normZ_def]; exact Real.sqrt_nonneg _

/-- Squaring `normZ u` recovers `(normSqZ u : ℝ)`. -/
theorem normZ_sq (u : Fin 2 → ℤ) : normZ u ^ 2 = (normSqZ u : ℝ) := by
  rw [normZ_def]; exact Real.sq_sqrt (by exact_mod_cast normSqZ_nonneg u)

/-- Vanishing of `normZ` at `0`. -/
@[simp, grind =] theorem normZ_zero : normZ 0 = 0 := by rw [normZ_def, normSqZ_zero]; simp

/-- Invariance of `normZ` under negation. -/
@[simp, grind =] theorem normZ_neg (u : Fin 2 → ℤ) :
    normZ (-u) = normZ u := by rw [normZ_def, normSqZ_neg, ← normZ_def]

/-- Characterization of `normZ u = 0`. -/
@[simp, grind =] theorem normZ_eq_zero_iff {u : Fin 2 → ℤ} : normZ u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ normSqZ_eq_zero_iff.mp ?_, fun h ↦ by subst h; simp⟩
  exact_mod_cast (by rw [← normZ_sq u, h]; norm_num : (normSqZ u : ℝ) = 0)

/-- Positivity characterization of `normZ`. -/
theorem normZ_pos_iff {u : Fin 2 → ℤ} : 0 < normZ u ↔ u ≠ 0 :=
  ⟨fun h hu ↦ by subst hu; simp at h,
    fun h ↦ lt_of_le_of_ne (normZ_nonneg u) (Ne.symm (mt normZ_eq_zero_iff.mp h))⟩

/-- Every nonzero vector `u : Fin 2 → ℤ` has norm at least `1`. -/
theorem one_le_normZ_of_ne_zero {u : Fin 2 → ℤ} (hu : u ≠ 0) : 1 ≤ normZ u := by
  rw [normZ_def]; exact Real.one_le_sqrt.mpr (mod_cast (normSqZ_pos_iff.mpr hu : 1 ≤ normSqZ u))

/-- Each coordinate of `u : Fin 2 → ℤ` has absolute value at most `normZ u`. -/
theorem abs_cast_le_normZ (u : Fin 2 → ℤ) (i : Fin 2) : |(u i : ℝ)| ≤ normZ u := by
  rw [← sq_le_sq₀ (abs_nonneg _) (normZ_nonneg u), sq_abs, normZ_sq, normSqZ_eq_sq_add_sq]
  fin_cases i <;> (push_cast; nlinarith)

/-- Scaling `normZ` by a natural scalar cast to `ℤ`. -/
theorem normZ_smul_nat (n : ℕ) (u : Fin 2 → ℤ) : normZ ((n : ℤ) • u) = (n : ℝ) * normZ u := by
  rw [normZ_def, normSqZ_smul, Int.cast_mul, Int.cast_pow, Int.cast_natCast,
    Real.sqrt_mul (sq_nonneg (n : ℝ)), Real.sqrt_sq (Nat.cast_nonneg n), ← normZ_def]

/-- Zeroth coordinate of `rot90 u`. -/
@[simp, grind =] theorem rot90_apply_zero (u : Fin 2 → ℤ) : rot90 u 0 = -u 1 := by rfl

/-- First coordinate of `rot90 u`. -/
@[simp, grind =] theorem rot90_apply_one (u : Fin 2 → ℤ) : rot90 u 1 = u 0 := by rfl

/-- `rot90 0 = 0`. -/
@[simp, grind =] theorem rot90_zero : rot90 0 = 0 := by apply fin2_ext <;> simp

/-- `rot90 (-u) = -rot90 u`. -/
@[simp, grind =] theorem rot90_neg (u : Fin 2 → ℤ) :
    rot90 (-u) = -rot90 u := by apply fin2_ext <;> simp

/-- Additivity of `rot90`. -/
@[simp, grind =] theorem rot90_add (u v : Fin 2 → ℤ) :
    rot90 (u + v) = rot90 u + rot90 v := by apply fin2_ext <;> simp [add_comm]

/-- Subtraction law for `rot90`. -/
@[simp, grind =] theorem rot90_sub (u v : Fin 2 → ℤ) :
    rot90 (u - v) = rot90 u - rot90 v := by apply fin2_ext <;> simp; ring

/-- Equivariance of `rot90` under `ℤ`-scalar multiplication. -/
@[grind =] theorem rot90_smul (c : ℤ) (u : Fin 2 → ℤ) :
    rot90 (c • u) = c • rot90 u := by apply fin2_ext <;> simp

/-- Twice applying `rot90` negates the vector. -/
@[simp, grind =] theorem rot90_rot90 (u : Fin 2 → ℤ) :
    rot90 (rot90 u) = -u := by apply fin2_ext <;> simp

/-- `rot90 u = 0 ↔ u = 0`. -/
@[simp, grind =] theorem rot90_eq_zero_iff {u : Fin 2 → ℤ} : rot90 u = 0 ↔ u = 0 := by
  refine ⟨fun h ↦ fin2_ext ?_ ?_, fun h ↦ by subst h; simp⟩
  · have h1 := congrArg (· 1) h; rwa [rot90_apply_one, Pi.zero_apply] at h1
  · have h0 := congrArg (· 0) h; rwa [rot90_apply_zero, Pi.zero_apply, neg_eq_zero] at h0

/-- `u` is orthogonal to `rot90 u`. -/
@[simp, grind =] theorem dotZ_self_rot90 (u : Fin 2 → ℤ) :
    dotZ u (rot90 u) = 0 := by rw [dotZ_def]; simp; ring

/-- `rot90 u` is orthogonal to `u`. -/
@[simp, grind =] theorem dotZ_rot90_self (u : Fin 2 → ℤ) :
    dotZ (rot90 u) u = 0 := by rw [dotZ_comm, dotZ_self_rot90]

/-- Skew-symmetry `dotZ (rot90 u) v = -dotZ u (rot90 v)`. -/
theorem dotZ_rot90_comm (u v : Fin 2 → ℤ) :
    dotZ (rot90 u) v = -dotZ u (rot90 v) := by rw [dotZ_def, dotZ_def]; simp

/-- `rot90` preserves `dotZ`. -/
@[simp, grind =] theorem dotZ_rot90_rot90 (u v : Fin 2 → ℤ) :
    dotZ (rot90 u) (rot90 v) = dotZ u v := by rw [dotZ_def, dotZ_def]; simp; ring

/-- `rot90` preserves `normSqZ`. -/
@[simp, grind =] theorem normSqZ_rot90 (u : Fin 2 → ℤ) :
    normSqZ (rot90 u) = normSqZ u := by rw [normSqZ_def, dotZ_rot90_rot90, ← normSqZ_def]

/-- `rot90` preserves `normZ`. -/
@[simp, grind =] theorem normZ_rot90 (u : Fin 2 → ℤ) :
    normZ (rot90 u) = normZ u := by rw [normZ_def, normSqZ_rot90, ← normZ_def]

/-- Two-dimensional Lagrange identity. -/
theorem dotZ_sq_add_dotZ_rot90_sq (u v : Fin 2 → ℤ) :
    dotZ u v ^ 2 + dotZ (rot90 u) v ^ 2 = normSqZ u * normSqZ v := by
  rw [dotZ_def, dotZ_def, normSqZ_eq_sq_add_sq, normSqZ_eq_sq_add_sq]; simp; ring

/-- Two-dimensional orthogonal basis identity. -/
theorem dotZ_mul_dotZ_add_rot90 (u v w : Fin 2 → ℤ) :
    dotZ u v * dotZ u w + dotZ (rot90 u) v * dotZ (rot90 u) w = normSqZ u * dotZ v w := by
  rw [dotZ_def, dotZ_def, dotZ_def, dotZ_def, normSqZ_eq_sq_add_sq, dotZ_def]; simp; ring

/-- Two-dimensional perpendicular transfer: if `u ≠ 0`, `v ≠ 0`, and `dotZ u v = 0`, then
`v` and `rot90 u` have the exact same orthogonal complement in `Fin 2 → ℤ`. -/
theorem dotZ_rot90_eq_zero_iff {u v : Fin 2 → ℤ} (hu : u ≠ 0) (hv : v ≠ 0)
    (huv : dotZ u v = 0) (w : Fin 2 → ℤ) : dotZ (rot90 u) w = 0 ↔ dotZ v w = 0 := by
  have hlag := dotZ_sq_add_dotZ_rot90_sq u v; rw [huv, sq, zero_mul, zero_add] at hlag
  have hprod : 0 < normSqZ u * normSqZ v :=
    mul_pos (normSqZ_pos_iff.mpr hu) (normSqZ_pos_iff.mpr hv)
  have hru : dotZ (rot90 u) v ≠ 0 := fun h0 ↦ by rw [h0] at hlag; omega
  have hnu : normSqZ u ≠ 0 := ne_of_gt (normSqZ_pos_iff.mpr hu)
  have hbas := dotZ_mul_dotZ_add_rot90 u v w; rw [huv, zero_mul, zero_add] at hbas
  refine ⟨fun hw ↦ ?_, fun hw ↦ ?_⟩ <;> rw [hw, mul_zero] at hbas
  · exact (mul_eq_zero.mp hbas.symm).resolve_left hnu
  · exact (mul_eq_zero.mp hbas).resolve_left hru

/-! ### 2. Resonant Frequencies and Sets (Lemma 2.1) -/

/-- Resonant phase frequency $\omega_{m,n}^+ := |m|^2 + |m - n|^2 - |n|^2$. -/
def omegaPlus (m n : Fin 2 → ℤ) : ℤ := normSqZ m + normSqZ (m - n) - normSqZ n

/-- Defining equality for `omegaPlus`. -/
theorem omegaPlus_def (m n : Fin 2 → ℤ) :
    omegaPlus m n = normSqZ m + normSqZ (m - n) - normSqZ n := by rfl

/-- Resonant phase frequency $\omega_{m,n}^- := |m|^2 - |m - n|^2 - |n|^2$. -/
def omegaMinus (m n : Fin 2 → ℤ) : ℤ := normSqZ m - normSqZ (m - n) - normSqZ n

/-- Defining equality for `omegaMinus`. -/
theorem omegaMinus_def (m n : Fin 2 → ℤ) :
    omegaMinus m n = normSqZ m - normSqZ (m - n) - normSqZ n := by rfl

/-- Plus resonant set $\Gamma_{res}^+(n) := \{ m \in \mathbb{Z}^2 \mid \omega_{m,n}^+ = 0 \}$. -/
def gammaResPlus (n : Fin 2 → ℤ) : Set (Fin 2 → ℤ) := {m | omegaPlus m n = 0}

/-- Defining equality for `gammaResPlus`. -/
theorem gammaResPlus_def (n : Fin 2 → ℤ) : gammaResPlus n = {m | omegaPlus m n = 0} := by rfl

/-- Minus resonant set $\Gamma_{res}^-(n) := \{ m \in \mathbb{Z}^2 \mid \omega_{m,n}^- = 0 \}$. -/
def gammaResMinus (n : Fin 2 → ℤ) : Set (Fin 2 → ℤ) := {m | omegaMinus m n = 0}

/-- Defining equality for `gammaResMinus`. -/
theorem gammaResMinus_def (n : Fin 2 → ℤ) : gammaResMinus n = {m | omegaMinus m n = 0} := by rfl

/-- Algebraic formula $\omega_{m,n}^+ = 2 \, m \cdot (m - n)$. -/
theorem omegaPlus_eq_two_mul_dotZ (m n : Fin 2 → ℤ) : omegaPlus m n = 2 * dotZ m (m - n) := by
  rw [omegaPlus_def, normSqZ_eq_sq_add_sq, normSqZ_eq_sq_add_sq, normSqZ_eq_sq_add_sq, dotZ_def]
  simp; ring

/-- Algebraic formula $\omega_{m,n}^- = -2 \, n \cdot (n - m)$. -/
theorem omegaMinus_eq_neg_two_mul_dotZ (m n : Fin 2 → ℤ) :
    omegaMinus m n = -2 * dotZ n (n - m) := by
  rw [omegaMinus_def, normSqZ_eq_sq_add_sq, normSqZ_eq_sq_add_sq, normSqZ_eq_sq_add_sq, dotZ_def]
  simp; ring

/-- Orthogonality characterization for `\Gamma_{res}^+(n)`: $m \in \Gamma_{res}^+(n)$ iff
$m \cdot (n - m) = 0$. -/
@[simp, grind =] theorem mem_gammaResPlus_iff {m n : Fin 2 → ℤ} :
    m ∈ gammaResPlus n ↔ dotZ m (n - m) = 0 := by
  rw [gammaResPlus_def, Set.mem_ofPred_eq, omegaPlus_eq_two_mul_dotZ,
    show m - n = -(n - m) by ring, dotZ_neg_right]; omega

/-- Orthogonality characterization for `\Gamma_{res}^-(n)`: $m \in \Gamma_{res}^-(n)$ iff
$n \cdot (n - m) = 0$. -/
@[simp, grind =] theorem mem_gammaResMinus_iff {m n : Fin 2 → ℤ} :
    m ∈ gammaResMinus n ↔ dotZ n (n - m) = 0 := by
  rw [gammaResMinus_def, Set.mem_ofPred_eq, omegaMinus_eq_neg_two_mul_dotZ]; omega

/-- Reciprocity of resonant sets: $m \in \Gamma_{res}^+(n) \iff n \in \Gamma_{res}^-(m)$. -/
theorem mem_gammaResPlus_iff_mem_gammaResMinus {m n : Fin 2 → ℤ} :
    m ∈ gammaResPlus n ↔ n ∈ gammaResMinus m := by
  rw [mem_gammaResPlus_iff, mem_gammaResMinus_iff, show m - n = -(n - m) by ring,
    dotZ_neg_right]; omega

/-- Decidable membership predicate for the plus resonant set `gammaResPlus n`. -/
instance instDecidablePredMemGammaResPlus (n : Fin 2 → ℤ) : DecidablePred (· ∈ gammaResPlus n) :=
  fun m ↦ decidable_of_iff (dotZ m (n - m) = 0) mem_gammaResPlus_iff.symm

/-- Decidable membership predicate for the minus resonant set `gammaResMinus n`. -/
instance instDecidablePredMemGammaResMinus (n : Fin 2 → ℤ) : DecidablePred (· ∈ gammaResMinus n) :=
  fun m ↦ decidable_of_iff (dotZ n (n - m) = 0) mem_gammaResMinus_iff.symm

/-- Non-membership in $\Gamma_{res}^+(n)$ forces $|\omega_{m,n}^+| \ge 2$ (`natAbs`). -/
theorem two_le_natAbs_omegaPlus_of_notMem {m n : Fin 2 → ℤ} (hm : m ∉ gammaResPlus n) :
    2 ≤ (omegaPlus m n).natAbs := by
  have hd : dotZ m (n - m) ≠ 0 := mt mem_gammaResPlus_iff.mpr hm
  rw [omegaPlus_eq_two_mul_dotZ, show m - n = -(n - m) by ring, dotZ_neg_right]; omega

/-- Non-membership in $\Gamma_{res}^-(n)$ forces $|\omega_{m,n}^-| \ge 2$ (`natAbs`). -/
theorem two_le_natAbs_omegaMinus_of_notMem {m n : Fin 2 → ℤ} (hm : m ∉ gammaResMinus n) :
    2 ≤ (omegaMinus m n).natAbs := by
  have hd : dotZ n (n - m) ≠ 0 := mt mem_gammaResMinus_iff.mpr hm
  rw [omegaMinus_eq_neg_two_mul_dotZ]; omega

/-- Real lower bound $1 \le |\omega_{m,n}^+|$ when $m \notin \Gamma_{res}^+(n)$. -/
theorem one_le_abs_omegaPlus_of_notMem {m n : Fin 2 → ℤ} (hm : m ∉ gammaResPlus n) :
    (1 : ℝ) ≤ |(omegaPlus m n : ℝ)| := by
  have h2 : (2 : ℤ) ≤ (omegaPlus m n).natAbs := mod_cast two_le_natAbs_omegaPlus_of_notMem hm
  rw [Int.natCast_natAbs] at h2; exact_mod_cast (by omega : (1 : ℤ) ≤ |omegaPlus m n|)

/-- Real lower bound $1 \le |\omega_{m,n}^-|$ when $m \notin \Gamma_{res}^-(n)$. -/
theorem one_le_abs_omegaMinus_of_notMem {m n : Fin 2 → ℤ} (hm : m ∉ gammaResMinus n) :
    (1 : ℝ) ≤ |(omegaMinus m n : ℝ)| := by
  have h2 : (2 : ℤ) ≤ (omegaMinus m n).natAbs := mod_cast two_le_natAbs_omegaMinus_of_notMem hm
  rw [Int.natCast_natAbs] at h2; exact_mod_cast (by omega : (1 : ℤ) ≤ |omegaMinus m n|)

/-- Non-vacuity witness for `gammaResPlus`: `![1, 0] ∈ gammaResPlus ![1, 1]`. -/
theorem exists_mem_gammaResPlus : ∃ m n : Fin 2 → ℤ, m ≠ 0 ∧ m ≠ n ∧ m ∈ gammaResPlus n :=
  ⟨![1, 0], ![1, 1], fun h ↦ absurd (congrArg (· 0) h) (by simp),
    fun h ↦ absurd (congrArg (· 1) h) (by simp), by rw [mem_gammaResPlus_iff, dotZ_def]; simp⟩

/-- Negative witness for `gammaResPlus`: `![1, 0] ∉ gammaResPlus ![2, 0]`. -/
theorem exists_notMem_gammaResPlus : ∃ m n : Fin 2 → ℤ, m ∉ gammaResPlus n :=
  ⟨![1, 0], ![2, 0], by rw [mem_gammaResPlus_iff, dotZ_def]; simp⟩

/-- Non-vacuity witness for `gammaResMinus`: `![1, 1] ∈ gammaResMinus ![1, 0]`. -/
theorem exists_mem_gammaResMinus : ∃ m n : Fin 2 → ℤ, m ≠ 0 ∧ m ≠ n ∧ m ∈ gammaResMinus n :=
  ⟨![1, 1], ![1, 0], fun h ↦ absurd (congrArg (· 0) h) (by simp),
    fun h ↦ absurd (congrArg (· 1) h) (by simp), by rw [mem_gammaResMinus_iff, dotZ_def]; simp⟩

/-- Negative witness for `gammaResMinus`: `![2, 0] ∉ gammaResMinus ![1, 0]`. -/
theorem exists_notMem_gammaResMinus : ∃ m n : Fin 2 → ℤ, m ∉ gammaResMinus n :=
  ⟨![2, 0], ![1, 0], by rw [mem_gammaResMinus_iff, dotZ_def]; simp⟩

/-! ### 3. Orthogonal Mode Families (Lemma 2.2) -/

/-- Orthogonal resonant frequency family satisfying conditions `(P₁)–(P₁₀)`. -/
class IsResonantFamily (m l : ℕ → Fin 2 → ℤ) : Prop where
  /-- `(P₁)`: Every mode $m_k$ and $l_k$ is nonzero. -/
  p1 : ∀ k, m k ≠ 0 ∧ l k ≠ 0
  /-- `(P₂)`: Orthogonality characterization $m_k \cdot l_{k'} = 0 \iff k = k'$. -/
  p2 : ∀ k k', dotZ (m k) (l k') = 0 ↔ k = k'
  /-- `(P₃)`: Recursive transition relation $m_{k+1} = m_k + l_k$. -/
  p3 : ∀ k, m (k + 1) = m k + l k
  /-- `(P₄)`: $m_k$ is non-orthogonal to both $m_{k'}$ and $m_{k'} - l_{k'}$. -/
  p4 : ∀ k k', dotZ (m k) (m k') ≠ 0 ∧ dotZ (m k) (m k' - l k') ≠ 0
  /-- `(P₅)`: $m_k - l_k$ is non-orthogonal to $l_{k'}$. -/
  p5 : ∀ k k', dotZ (m k - l k) (l k') ≠ 0
  /-- `(P₆)`: $m_{k'} - l_k$ is non-orthogonal to $l_k$ whenever $k' \neq k + 1$. -/
  p6 : ∀ k k', k' ≠ k + 1 → dotZ (m k' - l k) (l k) ≠ 0
  /-- `(P₇)`: $m_{k'} - l_{k'} - l_k$ is non-orthogonal to $l_k$. -/
  p7 : ∀ k k', dotZ (m k' - l k' - l k) (l k) ≠ 0
  /-- `(P₈)`: $l_k + m_{k'}$ is non-orthogonal to $l_k$. -/
  p8 : ∀ k k', dotZ (l k + m k') (l k) ≠ 0
  /-- `(P₉)`: $l_k + m_{k'} - l_{k'}$ is non-orthogonal to $l_k$ whenever $k \neq k'$. -/
  p9 : ∀ k k', k ≠ k' → dotZ (l k + m k' - l k') (l k) ≠ 0
  /-- `(P₁₀)`: Strict growth $|l_{k+1}| > |l_k| + 1$. -/
  p10 : ∀ k, normZ (l k) + 1 < normZ (l (k + 1))

namespace IsResonantFamily

/-- Every mode `m k` in a resonant family `(m, l)` is nonzero. -/
theorem m_ne_zero (m l : ℕ → Fin 2 → ℤ) [hF : IsResonantFamily m l] (k : ℕ) : m k ≠ 0 := (hF.1 k).1

/-- Every frequency difference `l k` in a resonant family `(m, l)` is nonzero. -/
theorem l_ne_zero (m l : ℕ → Fin 2 → ℤ) [hF : IsResonantFamily m l] (k : ℕ) : l k ≠ 0 := (hF.1 k).2

/-- `m k` and `l k` are orthogonal. -/
theorem dotZ_m_l_self {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l] (k : ℕ) :
    dotZ (m k) (l k) = 0 := (hF.2 k k).mpr rfl

/-- Strict norm growth `|m k| < |m (k + 1)|`. -/
theorem normZ_m_succ_gt {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l] (k : ℕ) :
    normZ (m k) < normZ (m (k + 1)) := by
  have hsq : normSqZ (m k) < normSqZ (m (k + 1)) := by
    rw [hF.3 k, normSqZ_add_of_dotZ_zero (dotZ_m_l_self k)]
    have := normSqZ_pos_iff.mpr (l_ne_zero m l k); omega
  rw [← sq_lt_sq₀ (normZ_nonneg _) (normZ_nonneg _), normZ_sq, normZ_sq]; exact_mod_cast hsq

/-- `k ↦ normZ (m k)` is strictly increasing. -/
theorem normZ_m_strictMono (m l : ℕ → Fin 2 → ℤ) [IsResonantFamily m l] :
    StrictMono (fun k ↦ normZ (m k)) :=
  strictMono_nat_of_lt_succ (normZ_m_succ_gt (m := m) (l := l))

/-- `m` is injective. -/
theorem m_injective (m l : ℕ → Fin 2 → ℤ) [IsResonantFamily m l] : Function.Injective m :=
  fun _ _ hk ↦ (normZ_m_strictMono m l).injective (congrArg normZ hk)

/-- `k ↦ normZ (l k)` is strictly increasing. -/
theorem normZ_l_strictMono (m l : ℕ → Fin 2 → ℤ) [hF : IsResonantFamily m l] :
    StrictMono (fun k ↦ normZ (l k)) := strictMono_nat_of_lt_succ fun k ↦ by linarith [hF.10 k]

/-- `l` is injective. -/
theorem l_injective (m l : ℕ → Fin 2 → ℤ) [IsResonantFamily m l] : Function.Injective l :=
  fun _ _ hk ↦ (normZ_l_strictMono m l).injective (congrArg normZ hk)

/-- `l k ≠ -l k'` for all `k, k'`. -/
theorem l_ne_neg (m l : ℕ → Fin 2 → ℤ) [IsResonantFamily m l] (k k' : ℕ) : l k ≠ -l k' := by
  intro hk; by_cases hkk : k = k'
  · subst hkk
    have h2 : (2 : ℤ) • l k = 0 := by rw [two_zsmul]; nth_rw 2 [hk]; exact add_neg_cancel _
    exact l_ne_zero m l k ((smul_eq_zero.mp h2).resolve_left (by norm_num))
  · exact (normZ_l_strictMono m l).injective.ne hkk ((congrArg normZ hk).trans (normZ_neg _))

/-- `m k ≠ m k' - l k'` for all `k, k'`. -/
theorem m_ne_m_sub_l {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l] (k k' : ℕ) :
    m k ≠ m k' - l k' := fun hk ↦ hF.5 k' k (by rw [← hk]; exact dotZ_m_l_self k)

/-- `k ↦ m k - l k` is injective. -/
theorem m_sub_l_injective {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l] :
    Function.Injective (fun k ↦ m k - l k) := by
  intro k₁ k₂ hk; by_contra hne
  have heq : l k₂ + m k₁ - l k₁ = m k₂ := by
    rw [show l k₂ + m k₁ - l k₁ = l k₂ + (m k₁ - l k₁) by ring,
      show m k₁ - l k₁ = m k₂ - l k₂ from hk]; ring
  exact hF.9 k₂ k₁ (Ne.symm hne) (by rw [heq]; exact dotZ_m_l_self k₂)

end IsResonantFamily

/-- Prefix invariant at stage `n` for an orthogonal resonant sequence `(m, l)` starting at `m₀`. -/
def IsResonantPrefix (n : ℕ) (m₀ : Fin 2 → ℤ) (m l : ℕ → Fin 2 → ℤ) : Prop :=
  m 0 = m₀ ∧ (∀ k ≤ n, m k ≠ 0) ∧ (∀ k < n, l k ≠ 0) ∧
  (∀ k ≤ n, ∀ k' < n, dotZ (m k) (l k') = 0 ↔ k = k') ∧
  (∀ k < n, m (k + 1) = m k + l k) ∧ (∀ k ≤ n, ∀ k' ≤ n, dotZ (m k) (m k') ≠ 0) ∧
  (∀ k ≤ n, ∀ k' < n, dotZ (m k) (m k' - l k') ≠ 0) ∧
  (∀ k < n, ∀ k' < n, dotZ (m k - l k) (l k') ≠ 0) ∧
  (∀ k < n, ∀ k' ≤ n, k' ≠ k + 1 → dotZ (m k' - l k) (l k) ≠ 0) ∧
  (∀ k < n, ∀ k' < n, dotZ (m k' - l k' - l k) (l k) ≠ 0) ∧
  (∀ k < n, ∀ k' ≤ n, dotZ (l k + m k') (l k) ≠ 0) ∧
  (∀ k < n, ∀ k' < n, k ≠ k' → dotZ (l k + m k' - l k') (l k) ≠ 0) ∧
  (∀ k, k + 1 < n → normZ (l k) + 1 < normZ (l (k + 1))) ∧
  (∀ k < n, dotZ (m k - l k) (rot90 (m n)) ≠ 0) ∧
  (∀ k < n, ∃ a ∈ Finset.Icc (k + 2) (15 * k + 2), l k = (a : ℤ) • rot90 (m k))

/-- Defining equality for `IsResonantPrefix`. -/
theorem isResonantPrefix_def (n : ℕ) (m₀ : Fin 2 → ℤ) (m l : ℕ → Fin 2 → ℤ) :
    IsResonantPrefix n m₀ m l = (m 0 = m₀ ∧ (∀ k ≤ n, m k ≠ 0) ∧ (∀ k < n, l k ≠ 0) ∧
      (∀ k ≤ n, ∀ k' < n, dotZ (m k) (l k') = 0 ↔ k = k') ∧ (∀ k < n, m (k + 1) = m k + l k) ∧
      (∀ k ≤ n, ∀ k' ≤ n, dotZ (m k) (m k') ≠ 0) ∧
      (∀ k ≤ n, ∀ k' < n, dotZ (m k) (m k' - l k') ≠ 0) ∧
      (∀ k < n, ∀ k' < n, dotZ (m k - l k) (l k') ≠ 0) ∧
      (∀ k < n, ∀ k' ≤ n, k' ≠ k + 1 → dotZ (m k' - l k) (l k) ≠ 0) ∧
      (∀ k < n, ∀ k' < n, dotZ (m k' - l k' - l k) (l k) ≠ 0) ∧
      (∀ k < n, ∀ k' ≤ n, dotZ (l k + m k') (l k) ≠ 0) ∧
      (∀ k < n, ∀ k' < n, k ≠ k' → dotZ (l k + m k' - l k') (l k) ≠ 0) ∧
      (∀ k, k + 1 < n → normZ (l k) + 1 < normZ (l (k + 1))) ∧
      (∀ k < n, dotZ (m k - l k) (rot90 (m n)) ≠ 0) ∧
      (∀ k < n, ∃ a ∈ Finset.Icc (k + 2) (15 * k + 2), l k = (a : ℤ) • rot90 (m k))) := by rfl

private def linearBad (S : Finset ℕ) (c d : ℤ) : Finset ℕ := S.filter fun a ↦ c + (a : ℤ) * d = 0

private lemma card_linearBad_le_one (S : Finset ℕ) (c d : ℤ) (hd : d ≠ 0) :
    (linearBad S c d).card ≤ 1 := by
  rw [Finset.card_le_one]; intro a₁ ha₁ a₂ ha₂; simp only [linearBad, Finset.mem_filter] at ha₁ ha₂
  exact Int.ofNat.inj (sub_eq_zero.mp ((mul_eq_zero.mp (by linarith :
    ((a₁ : ℤ) - (a₂ : ℤ)) * d = 0)).resolve_right hd))

private def badFromPairs (S : Finset ℕ) (ps : List (ℤ × ℤ)) : Finset ℕ :=
  ps.foldr (fun cd acc ↦ linearBad S cd.1 cd.2 ∪ acc) ∅

private lemma badFromPairs_subset (S : Finset ℕ) (ps : List (ℤ × ℤ)) : badFromPairs S ps ⊆ S := by
  induction ps with
  | nil => simp [badFromPairs]
  | cons cd ps ih => exact Finset.union_subset (Finset.filter_subset _ _) ih

private lemma mem_badFromPairs_iff (S : Finset ℕ) (ps : List (ℤ × ℤ)) (a : ℕ) :
    a ∈ badFromPairs S ps ↔ a ∈ S ∧ ∃ cd ∈ ps, cd.1 + (a : ℤ) * cd.2 = 0 := by
  induction ps with
  | nil => simp [badFromPairs]
  | cons cd ps ih =>
    change a ∈ linearBad S cd.1 cd.2 ∪ badFromPairs S ps ↔ _
    simp only [Finset.mem_union, linearBad, Finset.mem_filter, List.mem_cons, exists_eq_or_imp, ih]
    tauto

private lemma card_badFromPairs_le (S : Finset ℕ) (ps : List (ℤ × ℤ)) (hd : ∀ cd ∈ ps, cd.2 ≠ 0) :
    (badFromPairs S ps).card ≤ ps.length := by
  induction ps with
  | nil => simp [badFromPairs]
  | cons cd ps ih =>
    change (linearBad S cd.1 cd.2 ∪ badFromPairs S ps).card ≤ ps.length + 1
    have h1 := card_linearBad_le_one S cd.1 cd.2 (hd cd List.mem_cons_self)
    have h2 := ih fun cd' hmem ↦ hd cd' (List.mem_cons_of_mem _ hmem)
    exact (Finset.card_union_le _ _).trans (by omega)

private def stepBadPairs (m l : ℕ → Fin 2 → ℤ) (n k : ℕ) : List (ℤ × ℤ) :=
  let u := m n; let r := rot90 u
  [ (dotZ u (l k), dotZ r (l k)), (dotZ u (m k), dotZ r (m k)),
    (dotZ (m k) u, -dotZ (m k) r), (dotZ u (m k - l k), dotZ r (m k - l k)),
    (dotZ u (l k), -dotZ r (l k)), (dotZ (m k) r, -normSqZ u),
    (dotZ (u - l k) (l k), dotZ r (l k)), (dotZ (u - l k) (l k), -dotZ r (l k)),
    (dotZ (m k - l k) r, -normSqZ u), (dotZ (m k) r, normSqZ u),
    (dotZ (l k + u) (l k), dotZ r (l k)), (dotZ (m k - l k) r, normSqZ u),
    (dotZ (l k + u) (l k), -dotZ r (l k)), (dotZ (m k - l k) r, -dotZ (m k - l k) u) ]

private lemma prefix_dotZ_m_rot90_ne_zero {n k : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) (hk : k < n) : dotZ (m k) (rot90 (m n)) ≠ 0 := by
  rcases hp with ⟨_, hmne, hlne, hp2, _⟩; rw [dotZ_comm, dotZ_rot90_comm, neg_ne_zero]; intro h0
  have h1 := (dotZ_rot90_eq_zero_iff (hmne k (le_of_lt hk)) (hlne k hk)
    ((hp2 k (le_of_lt hk) k hk).mpr rfl) (m n)).mp (by rw [dotZ_comm]; exact h0)
  rw [dotZ_comm] at h1; have hne : n = k := (hp2 n le_rfl k hk).mp h1; omega

private lemma stepBadPairs_slopes_ne_zero {n k : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) (hk : k < n) : ∀ cd ∈ stepBadPairs m l n k, cd.2 ≠ 0 := by
  have h_mr := prefix_dotZ_m_rot90_ne_zero hp hk
  rcases hp with ⟨_, hmne, hlne, hp2, _, hp4m, hp4l, _, _, _, _, _, _, hnp, _⟩
  have hnu : normSqZ (m n) ≠ 0 := ne_of_gt (normSqZ_pos_iff.mpr (hmne n le_rfl))
  have h_rl : dotZ (rot90 (m n)) (l k) ≠ 0 := fun h0 ↦ by
    rw [dotZ_comm] at h0
    have h1 := (dotZ_rot90_eq_zero_iff (hmne k (le_of_lt hk)) (hlne k hk)
      ((hp2 k (le_of_lt hk) k hk).mpr rfl) (rot90 (m n))).mpr h0
    rw [dotZ_rot90_rot90] at h1; exact hp4m k (le_of_lt hk) n le_rfl h1
  have h_rm : dotZ (rot90 (m n)) (m k) ≠ 0 := by rw [dotZ_comm]; exact h_mr
  have h_rml : dotZ (rot90 (m n)) (m k - l k) ≠ 0 := by rw [dotZ_comm]; exact hnp k hk
  have h_mlm : dotZ (m k - l k) (m n) ≠ 0 := by rw [dotZ_comm]; exact hp4l n le_rfl k hk
  intro cd hcd; simp only [stepBadPairs, List.mem_cons, List.not_mem_nil, or_false] at hcd
  rcases hcd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl <;> first | exact h_rl | exact h_rm | exact neg_ne_zero.mpr h_mr | exact h_rml |
    exact neg_ne_zero.mpr h_rl | exact neg_ne_zero.mpr hnu | exact hnu | exact neg_ne_zero.mpr h_mlm

private def stepBadFinset (m l : ℕ → Fin 2 → ℤ) (n : ℕ) : Finset ℕ :=
  (Finset.range n).biUnion fun k ↦ badFromPairs (Finset.Icc (n + 2) (15 * n + 2))
    (stepBadPairs m l n k)

private lemma sdiff_stepBadFinset_nonempty {n : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) :
    (Finset.Icc (n + 2) (15 * n + 2) \ stepBadFinset m l n).Nonempty := by
  have hsub : stepBadFinset m l n ⊆ Finset.Icc (n + 2) (15 * n + 2) :=
    Finset.biUnion_subset.mpr fun _ _ ↦ badFromPairs_subset _ _
  have hcard : (stepBadFinset m l n).card ≤ 14 * n :=
    Finset.card_biUnion_le.trans ((Finset.sum_le_sum fun k hk ↦ card_badFromPairs_le _ _
      (stepBadPairs_slopes_ne_zero hp (Finset.mem_range.mp hk))).trans
        (by simp [stepBadPairs, Nat.mul_comm]))
  rw [← Finset.card_pos, Finset.card_sdiff_of_subset hsub, Nat.card_Icc]; omega

private def chooseStepCoeff {n : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) : ℕ :=
  (Finset.Icc (n + 2) (15 * n + 2) \ stepBadFinset m l n).min' (sdiff_stepBadFinset_nonempty hp)

private lemma chooseStepCoeff_mem {n : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) : chooseStepCoeff hp ∈ Finset.Icc (n + 2) (15 * n + 2) :=
  (Finset.mem_sdiff.mp (Finset.min'_mem _ (sdiff_stepBadFinset_nonempty hp))).1

private lemma chooseStepCoeff_avoids {n : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) (k : ℕ) (hk : k < n) (cd : ℤ × ℤ)
    (hcd : cd ∈ stepBadPairs m l n k) : cd.1 + (chooseStepCoeff hp : ℤ) * cd.2 ≠ 0 := by
  intro h0; apply (Finset.mem_sdiff.mp (Finset.min'_mem _ (sdiff_stepBadFinset_nonempty hp))).2
  exact Finset.mem_biUnion.mpr ⟨k, Finset.mem_range.mpr hk,
    (mem_badFromPairs_iff _ _ _).mpr ⟨chooseStepCoeff_mem hp, cd, hcd, h0⟩⟩

private lemma step_dotZ_add_left (u v w : Fin 2 → ℤ) (a : ℤ) :
    dotZ (u + a • w) v = dotZ u v + a * dotZ w v := by rw [dotZ_add_left, dotZ_smul_left]

private lemma step_dotZ_sub_left (u v w : Fin 2 → ℤ) (a : ℤ) :
    dotZ (u - a • w) v = dotZ u v + a * (-dotZ w v) := by rw [dotZ_sub_left, dotZ_smul_left]; ring

private lemma step_dotZ_ar_right (u v : Fin 2 → ℤ) (a : ℤ) :
    dotZ (v + a • rot90 u) (a • rot90 u) = a * (dotZ v (rot90 u) + a * normSqZ u) := by
  rw [dotZ_add_left, dotZ_smul_left, dotZ_smul_right, dotZ_smul_right, ← normSqZ_def,
    normSqZ_rot90]; ring

private lemma step_dotZ_sub_ar_right (u v : Fin 2 → ℤ) (a : ℤ) :
    dotZ (v - a • rot90 u) (a • rot90 u) = a * (dotZ v (rot90 u) + a * (-normSqZ u)) := by
  rw [dotZ_sub_left, dotZ_smul_left, dotZ_smul_right, dotZ_smul_right, ← normSqZ_def,
    normSqZ_rot90]; ring

private lemma prefixStep_p10 {n : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) {a : ℕ} (ha : n + 2 ≤ a) (k : ℕ) (hk : k + 1 = n) :
    normZ (l k) + 1 < normZ ((a : ℤ) • rot90 (m n)) := by
  rcases hp with ⟨_, hmne, _, hp2, hp3, _, _, _, _, _, _, _, _, _, hcoeff⟩
  have hkn : k < n := by omega
  rcases hcoeff k hkn with ⟨b, hbIcc, hlb⟩
  have hb2 : 2 ≤ b := by rw [Finset.mem_Icc] at hbIcc; omega
  have hm_ne : m k ≠ 0 := hmne k (le_of_lt hkn)
  have hm_ge1 : 1 ≤ normZ (m k) := one_le_normZ_of_ne_zero hm_ne
  have hlk_ge2 : 2 ≤ normZ (l k) := by
    rw [hlb, normZ_smul_nat, normZ_rot90]; have hbR : (2 : ℝ) ≤ (b : ℝ) := Nat.cast_le.mpr hb2
    nlinarith
  have hmn_gt : normZ (l k) < normZ (m n) := by
    have hsq : normSqZ (l k) < normSqZ (m n) := by
      rw [← hk, hp3 k hkn, normSqZ_add_of_dotZ_zero ((hp2 k (le_of_lt hkn) k hkn).mpr rfl)]
      have := normSqZ_pos_iff.mpr hm_ne; omega
    rw [← sq_lt_sq₀ (normZ_nonneg _) (normZ_nonneg _), normZ_sq, normZ_sq]; exact_mod_cast hsq
  have ha3 : (3 : ℝ) ≤ (a : ℝ) := mod_cast (by omega : 3 ≤ a)
  rw [normZ_smul_nat, normZ_rot90]; nlinarith

private lemma stepAvoid_add {n k : ℕ} {m₀ : Fin 2 → ℤ} {m l : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) (hk : k < n) {v z : Fin 2 → ℤ}
    (hm : (dotZ v z, dotZ (rot90 (m n)) z) ∈ stepBadPairs m l n k) :
    dotZ (v + (chooseStepCoeff hp : ℤ) • rot90 (m n)) z ≠ 0 := by
  rw [step_dotZ_add_left]; exact chooseStepCoeff_avoids hp k hk _ hm

private lemma resonantStep_tail {n : ℕ} {m₀ : Fin 2 → ℤ} {m l m' l' : ℕ → Fin 2 → ℤ}
    (hp : IsResonantPrefix n m₀ m l) (hm'_lt : ∀ j ≤ n, m' j = m j)
    (hm'_succ : m' (n + 1) = m n + (chooseStepCoeff hp : ℤ) • rot90 (m n))
    (hl'_lt : ∀ j < n, l' j = l j) (hl'_n : l' n = (chooseStepCoeff hp : ℤ) • rot90 (m n)) :
    (∀ k < n + 1, ∀ k' < n + 1, dotZ (m' k - l' k) (l' k') ≠ 0) ∧
    (∀ k < n + 1, ∀ k' ≤ n + 1, k' ≠ k + 1 → dotZ (m' k' - l' k) (l' k) ≠ 0) ∧
    (∀ k < n + 1, ∀ k' < n + 1, dotZ (m' k' - l' k' - l' k) (l' k) ≠ 0) ∧
    (∀ k < n + 1, ∀ k' ≤ n + 1, dotZ (l' k + m' k') (l' k) ≠ 0) ∧
    (∀ k < n + 1, ∀ k' < n + 1, k ≠ k' → dotZ (l' k + m' k' - l' k') (l' k) ≠ 0) ∧
    (∀ k, k + 1 < n + 1 → normZ (l' k) + 1 < normZ (l' (k + 1))) ∧
    (∀ k < n + 1, dotZ (m' k - l' k) (rot90 (m' (n + 1))) ≠ 0) ∧
    (∀ k < n + 1, ∃ a ∈ Finset.Icc (k + 2) (15 * k + 2), l' k = (a : ℤ) • rot90 (m' k)) := by
  have hp0 := hp
  rcases hp with ⟨_, hmne, _, _, _, _, _, hp5, hp6, hp7, hp8, hp9, hp10, hnp, hcoeff⟩
  let a := chooseStepCoeff hp0; let u := m n; let r := rot90 u
  have haIcc := chooseStepCoeff_mem hp0; have ha_ge : n + 2 ≤ a := (Finset.mem_Icc.mp haIcc).1
  have ha_pos : 0 < (a : ℤ) := by omega
  have hnu_pos : 0 < normSqZ u := normSqZ_pos_iff.mpr (hmne n le_rfl)
  have avoidSub {k} (hk : k < n) {v z} (hm : (dotZ v z, -dotZ r z) ∈ stepBadPairs m l n k) :
      dotZ (v - (a : ℤ) • r) z ≠ 0 := by
    rw [step_dotZ_sub_left]; exact chooseStepCoeff_avoids hp0 k hk _ hm
  have avoidSubAr {k} (hk : k < n) {v} (hm : (dotZ v r, -normSqZ u) ∈ stepBadPairs m l n k) :
      dotZ (v - (a : ℤ) • r) ((a : ℤ) • r) ≠ 0 := fun h0 ↦ by
    rw [step_dotZ_sub_ar_right] at h0
    exact chooseStepCoeff_avoids hp0 k hk _ hm ((mul_eq_zero.mp h0).resolve_left ha_pos.ne')
  have avoidAr {k} (hk : k < n) {v} (hm : (dotZ v r, normSqZ u) ∈ stepBadPairs m l n k) :
      dotZ (v + (a : ℤ) • r) ((a : ℤ) • r) ≠ 0 := fun h0 ↦ by
    rw [step_dotZ_ar_right] at h0
    exact chooseStepCoeff_avoids hp0 k hk _ hm ((mul_eq_zero.mp h0).resolve_left ha_pos.ne')
  have h_sub_ar_ne : dotZ (u - (a : ℤ) • r) ((a : ℤ) • r) ≠ 0 := by
    rw [step_dotZ_sub_ar_right, dotZ_self_rot90, zero_add]
    intro h0; nlinarith [mul_pos ha_pos (mul_pos ha_pos hnu_pos)]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k hk k' hk'; rw [hm'_lt k (by omega)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt <;>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk') with hk'eq | hk'lt
    · rw [hk'eq, hl'_n]; exact h_sub_ar_ne
    · rw [hl'_n, hl'_lt k' hk'lt]; exact avoidSub hk'lt (by simp [stepBadPairs, u, r])
    · rw [hl'_lt k hklt, hk'eq, hl'_n]; change dotZ (m k - l k) ((a : ℤ) • r) ≠ 0
      rw [dotZ_smul_right]; exact mul_ne_zero (ne_of_gt ha_pos) (hnp k hklt)
    · rw [hl'_lt k hklt, hl'_lt k' hk'lt]; exact hp5 k hklt k' hk'lt
  · intro k hk k' hk' hkne
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt <;>
        rcases eq_or_lt_of_le hk' with rfl | hk'lt
    · omega
    · rw [hl'_n, hm'_lt k' (by omega)]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk'lt) with rfl | hk'n <;>
        [exact h_sub_ar_ne; exact avoidSubAr hk'n (by simp [stepBadPairs, u, r])]
    · rw [hl'_lt k hklt, hm'_succ, show u + (a : ℤ) • r - l k = (u - l k) + (a : ℤ) • r by ring]
      exact stepAvoid_add hp0 hklt (by simp [stepBadPairs, u])
    · rw [hl'_lt k hklt, hm'_lt k' (by omega)]; exact hp6 k hklt k' (by omega) hkne
  · intro k hk k' hk'; rw [hm'_lt k' (by omega)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt <;>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk') with hk'eq | hk'lt
    · rw [hk'eq, hl'_n]; change dotZ (u - (a : ℤ) • r - (a : ℤ) • r) ((a : ℤ) • r) ≠ 0
      dsimp only [r]; rw [step_dotZ_sub_ar_right, dotZ_sub_left, dotZ_self_rot90, dotZ_smul_left,
        dotZ_rot90_rot90, ← normSqZ_def]
      intro h0; nlinarith [mul_pos ha_pos (mul_pos ha_pos hnu_pos)]
    · rw [hl'_n, hl'_lt k' hk'lt]; exact avoidSubAr hk'lt (by simp [stepBadPairs, u, r])
    · rw [hl'_lt k hklt, hk'eq, hl'_n, show u - (a : ℤ) • r - l k = (u - l k) - (a : ℤ) • r by ring]
      exact avoidSub hklt (by simp [stepBadPairs, u, r])
    · rw [hl'_lt k hklt, hl'_lt k' hk'lt]; exact hp7 k hklt k' hk'lt
  · intro k hk k' hk'
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt <;>
        rcases eq_or_lt_of_le hk' with rfl | hk'lt
    · rw [hl'_n, hm'_succ]
      change dotZ ((a : ℤ) • r + (u + (a : ℤ) • r)) ((a : ℤ) • r) ≠ 0; dsimp only [r]
      rw [show (a : ℤ) • rot90 u + (u + (a : ℤ) • rot90 u) =
          (u + (a : ℤ) • rot90 u) + (a : ℤ) • rot90 u by ring, step_dotZ_ar_right,
        step_dotZ_add_left, dotZ_self_rot90, dotZ_rot90_rot90, ← normSqZ_def]
      exact ne_of_gt (by positivity)
    · rw [hl'_n, hm'_lt k' (by omega)]
      rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk'lt) with rfl | hk'n
      · change dotZ ((a : ℤ) • r + u) ((a : ℤ) • r) ≠ 0
        rw [add_comm, step_dotZ_ar_right, dotZ_self_rot90, zero_add]; exact ne_of_gt (by positivity)
      · rw [add_comm]; exact avoidAr hk'n (by simp [stepBadPairs, u, r])
    · rw [hl'_lt k hklt, hm'_succ, show l k + (u + (a : ℤ) • r) = (l k + u) + (a : ℤ) • r by ring]
      exact stepAvoid_add hp0 hklt (by simp [stepBadPairs, u])
    · rw [hl'_lt k hklt, hm'_lt k' (by omega)]; exact hp8 k hklt k' (by omega)
  · intro k hk k' hk' hkne; rw [hm'_lt k' (by omega)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt <;>
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk') with hk'eq | hk'lt
    · omega
    · rw [hl'_n, hl'_lt k' hk'lt,
        show (a : ℤ) • r + m k' - l k' = (m k' - l k') + (a : ℤ) • r by ring]
      exact avoidAr hk'lt (by simp [stepBadPairs, u, r])
    · rw [hl'_lt k hklt, hk'eq, hl'_n]; exact avoidSub hklt (by simp [stepBadPairs, u, r])
    · rw [hl'_lt k hklt, hl'_lt k' hk'lt]; exact hp9 k hklt k' hk'lt hkne
  · intro k hk; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with hkeq | hklt
    · rw [hl'_lt k (by omega), show k + 1 = n from hkeq, hl'_n]
      exact prefixStep_p10 hp0 ha_ge k hkeq
    · rw [hl'_lt k (by omega), hl'_lt (k + 1) hklt]; exact hp10 k hklt
  · intro k hk; rw [hm'_lt k (by omega), hm'_succ]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
    · rw [hl'_n]; change dotZ (u - (a : ℤ) • r) (rot90 (u + (a : ℤ) • r)) ≠ 0
      simp only [r, rot90_add, rot90_smul, rot90_rot90, dotZ_sub_left, dotZ_add_right,
        dotZ_smul_left, dotZ_smul_right, dotZ_neg_right, dotZ_self_rot90, dotZ_rot90_self,
        normSqZ_rot90, ← normSqZ_def]; exact ne_of_lt (by nlinarith)
    · rw [hl'_lt k hklt]; intro h0
      apply chooseStepCoeff_avoids hp0 k hklt (dotZ (m k - l k) r, -dotZ (m k - l k) u)
        (by simp [stepBadPairs, u, r])
      change dotZ (m k - l k) (rot90 (u + (a : ℤ) • r)) = 0 at h0
      rw [rot90_add, rot90_smul, show rot90 r = -u from rot90_rot90 u,
        dotZ_add_right, dotZ_smul_right, dotZ_neg_right] at h0; linarith
  · intro k hk; rw [hm'_lt k (by omega)]
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
    · rw [hl'_n]; exact ⟨a, haIcc, rfl⟩
    · rw [hl'_lt k hklt]; exact hcoeff k hklt

private def resonantStep (n : ℕ) (m₀ : Fin 2 → ℤ)
    (p : { p : (ℕ → Fin 2 → ℤ) × (ℕ → Fin 2 → ℤ) // IsResonantPrefix n m₀ p.1 p.2 }) :
    { p : (ℕ → Fin 2 → ℤ) × (ℕ → Fin 2 → ℤ) // IsResonantPrefix (n + 1) m₀ p.1 p.2 } :=
  let m := p.1.1; let l := p.1.2; let hp := p.2; let a := chooseStepCoeff hp
  let u := m n; let r := rot90 u; let ln := (a : ℤ) • r
  let m' : ℕ → Fin 2 → ℤ := fun k ↦ if k = n + 1 then u + ln else m k
  let l' : ℕ → Fin 2 → ℤ := fun k ↦ if k = n then ln else l k
  have hres : IsResonantPrefix (n + 1) m₀ m' l' := by
    have hp0 : IsResonantPrefix n m₀ m l := p.2
    rcases hp with ⟨hm0, hmne, hlne, hp2, hp3, hp4m, hp4l, _⟩
    have ha_ge : n + 2 ≤ a := (Finset.mem_Icc.mp (chooseStepCoeff_mem hp0)).1
    have ha_pos : 0 < (a : ℤ) := by omega
    have hu : u ≠ 0 := hmne n le_rfl; have hnu_pos : 0 < normSqZ u := normSqZ_pos_iff.mpr hu
    have hln_ne : ln ≠ 0 := smul_ne_zero (ne_of_gt ha_pos) (mt rot90_eq_zero_iff.mp hu)
    have hm_succ_ne : u + ln ≠ 0 := fun h0 ↦ by
      have hsq : normSqZ (u + ln) = 0 := by rw [h0, normSqZ_zero]
      have hdot : dotZ u ln = 0 := by simp only [ln, r, dotZ_smul_right, dotZ_self_rot90, mul_zero]
      rw [normSqZ_add_of_dotZ_zero hdot] at hsq; have := normSqZ_nonneg ln; omega
    have hm'_lt : ∀ j ≤ n, m' j = m j := fun j hj ↦ by dsimp [m']; split_ifs <;> first | rfl | omega
    have hm'_succ : m' (n + 1) = u + ln := by dsimp [m']; simp
    have hl'_lt : ∀ j < n, l' j = l j := fun j hj ↦ by dsimp [l']; split_ifs <;> first | rfl | omega
    have hl'_n : l' n = ln := by dsimp [l']; simp
    have h_u_add_u : dotZ (u + (a : ℤ) • r) u ≠ 0 := by
      rw [step_dotZ_add_left, dotZ_rot90_self, mul_zero, add_zero, ← normSqZ_def]; omega
    rcases resonantStep_tail hp0 hm'_lt hm'_succ hl'_lt hl'_n with
      ⟨hp5', hp6', hp7', hp8', hp9', hp10', hnp', hcoeff'⟩
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, hp5', hp6', hp7', hp8', hp9', hp10', hnp', hcoeff'⟩
    · rw [hm'_lt 0 (Nat.zero_le n)]; exact hm0
    · intro k hk; rcases eq_or_lt_of_le hk with rfl | hklt <;>
        [rwa [hm'_succ]; (rw [hm'_lt k (by omega)]; exact hmne k (by omega))]
    · intro k hk; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt <;>
        [rwa [hl'_n]; (rw [hl'_lt k hklt]; exact hlne k hklt)]
    · intro k hk k' hk'
      rcases eq_or_lt_of_le hk with rfl | hklt <;>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk') with hk'eq | hk'lt
      · rw [hk'eq, hm'_succ, hl'_n]; refine ⟨fun h0 ↦ ?_, fun h ↦ by omega⟩
        change dotZ (u + (a : ℤ) • r) ((a : ℤ) • r) = 0 at h0
        rw [step_dotZ_ar_right, dotZ_self_rot90, zero_add] at h0
        exact (ne_of_gt (by positivity : 0 < (a : ℤ) * ((a : ℤ) * normSqZ u)) h0).elim
      · rw [hm'_succ, hl'_lt k' hk'lt]; refine ⟨fun h0 ↦ ?_, fun h ↦ by omega⟩
        exact (stepAvoid_add hp0 hk'lt (by simp [stepBadPairs, u]) h0).elim
      · rw [hm'_lt k (by omega), hk'eq, hl'_n]; by_cases hkn0 : k = n
        · refine ⟨fun _ ↦ hkn0, fun _ ↦ ?_⟩; subst hkn0; change dotZ u ((a : ℤ) • r) = 0
          rw [dotZ_smul_right, dotZ_self_rot90, mul_zero]
        · refine ⟨fun h0 ↦ ?_, fun h ↦ (hkn0 h).elim⟩
          change dotZ (m k) ((a : ℤ) • r) = 0 at h0; rw [dotZ_smul_right] at h0
          exact ((prefix_dotZ_m_rot90_ne_zero hp0 (by omega))
            ((mul_eq_zero.mp h0).resolve_left (ne_of_gt ha_pos))).elim
      · rw [hm'_lt k (by omega), hl'_lt k' hk'lt]; exact hp2 k (by omega) k' hk'lt
    · intro k hk; rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk) with rfl | hklt
      · rw [hm'_succ, hm'_lt k le_rfl, hl'_n]
      · rw [hm'_lt (k + 1) (by omega), hm'_lt k (by omega), hl'_lt k hklt]; exact hp3 k hklt
    · intro k hk k' hk'
      rcases eq_or_lt_of_le hk with rfl | hklt <;> rcases eq_or_lt_of_le hk' with rfl | hk'lt
      · rw [hm'_succ]; exact ne_of_gt (normSqZ_pos_iff.mpr hm_succ_ne)
      · rw [hm'_succ, hm'_lt k' (by omega)]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk'lt) with rfl | hk'n <;>
          [exact h_u_add_u; exact stepAvoid_add hp0 hk'n (by simp [stepBadPairs, u])]
      · rw [hm'_lt k (by omega), hm'_succ, dotZ_comm]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hklt) with rfl | hkn <;>
          [exact h_u_add_u; exact stepAvoid_add hp0 hkn (by simp [stepBadPairs, u])]
      · rw [hm'_lt k (by omega), hm'_lt k' (by omega)]; exact hp4m k (by omega) k' (by omega)
    · intro k hk k' hk'
      rcases eq_or_lt_of_le hk with rfl | hklt <;>
          rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hk') with hk'eq | hk'lt
      · rw [hk'eq, hm'_succ, hm'_lt n le_rfl, hl'_n]
        change dotZ (u + (a : ℤ) • r) (u - (a : ℤ) • r) ≠ 0; dsimp only [r]
        simp only [step_dotZ_add_left, dotZ_sub_right, dotZ_smul_right, dotZ_self_rot90,
          dotZ_rot90_self, normSqZ_rot90, ← normSqZ_def]
        intro h0; nlinarith [show 4 ≤ (a : ℤ) ^ 2 by nlinarith]
      · rw [hm'_succ, hm'_lt k' (by omega), hl'_lt k' hk'lt]
        exact stepAvoid_add hp0 hk'lt (by simp [stepBadPairs, u])
      · rw [hm'_lt k (by omega), hk'eq, hm'_lt n le_rfl, hl'_n]
        rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hklt) with rfl | hkn
        · change dotZ u (u - (a : ℤ) • r) ≠ 0
          rw [dotZ_sub_right, dotZ_smul_right, dotZ_self_rot90, mul_zero, sub_zero, ← normSqZ_def]
          exact ne_of_gt hnu_pos
        · intro h0; apply chooseStepCoeff_avoids hp0 k hkn (dotZ (m k) u, -dotZ (m k) r)
            (by simp [stepBadPairs, u, r])
          change dotZ (m k) (u - (a : ℤ) • r) = 0 at h0
          rw [dotZ_sub_right, dotZ_smul_right] at h0; linarith
      · rw [hm'_lt k (by omega), hm'_lt k' (by omega), hl'_lt k' hk'lt]
        exact hp4l k (by omega) k' hk'lt
  ⟨(m', l'), hres⟩

/-- Constructive prefix family at stage `n` starting from any nonzero `m₀ : Fin 2 → ℤ`. -/
def resonantPrefix (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) :
    (n : ℕ) → { p : (ℕ → Fin 2 → ℤ) × (ℕ → Fin 2 → ℤ) // IsResonantPrefix n m₀ p.1 p.2 }
  | 0 => ⟨(fun _ ↦ m₀, fun _ ↦ 0), ⟨rfl, fun _ _ ↦ hm₀, fun _ h ↦ by omega, fun _ _ _ h ↦ by omega,
      fun _ h ↦ by omega, fun _ _ _ _ ↦ ne_of_gt (normSqZ_pos_iff.mpr hm₀), fun _ _ _ h ↦ by omega,
      fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega,
      fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega, fun _ h ↦ by omega⟩⟩
  | n + 1 => resonantStep n m₀ (resonantPrefix m₀ hm₀ n)

/-- Base case of `resonantPrefix` (`n = 0`). -/
theorem resonantPrefix_zero (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) :
    (resonantPrefix m₀ hm₀ 0).1 = (fun _ ↦ m₀, fun _ ↦ 0) := by rfl

private lemma resonantPrefix_agree_m (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) {k n : ℕ} (hkn : k ≤ n) :
    (resonantPrefix m₀ hm₀ n).1.1 k = (resonantPrefix m₀ hm₀ k).1.1 k := by
  induction n with
  | zero => rw [show k = 0 by omega]
  | succ n ih =>
    rcases eq_or_lt_of_le hkn with rfl | hklt
    · rfl
    · have h1 : (resonantStep n m₀ (resonantPrefix m₀ hm₀ n)).1.1 k =
          (resonantPrefix m₀ hm₀ n).1.1 k := by
        dsimp [resonantStep]; split_ifs <;> first | rfl | omega
      exact h1.trans (ih (by omega))

private lemma resonantPrefix_agree_l (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) {k n : ℕ} (hkn : k < n) :
    (resonantPrefix m₀ hm₀ n).1.2 k = (resonantPrefix m₀ hm₀ (k + 1)).1.2 k := by
  induction n with
  | zero => omega
  | succ n ih =>
    rcases eq_or_lt_of_le (Nat.lt_succ_iff.mp hkn) with rfl | hklt
    · rfl
    · have h1 : (resonantStep n m₀ (resonantPrefix m₀ hm₀ n)).1.2 k =
          (resonantPrefix m₀ hm₀ n).1.2 k := by
        dsimp [resonantStep]; split_ifs <;> first | rfl | omega
      exact h1.trans (ih hklt)

/-- Constructive sequence `m` of resonant lattice modes starting from `m₀ ≠ 0`. -/
def seqMOf (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (k : ℕ) : Fin 2 → ℤ := (resonantPrefix m₀ hm₀ k).1.1 k

/-- Defining equality for `seqMOf`. -/
theorem seqMOf_def (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (k : ℕ) :
    seqMOf m₀ hm₀ k = (resonantPrefix m₀ hm₀ k).1.1 k := by rfl

/-- Constructive sequence `l` of resonant step differences starting from `m₀ ≠ 0`. -/
def seqLOf (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (k : ℕ) : Fin 2 → ℤ :=
  (resonantPrefix m₀ hm₀ (k + 1)).1.2 k

/-- Defining equality for `seqLOf`. -/
theorem seqLOf_def (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (k : ℕ) :
    seqLOf m₀ hm₀ k = (resonantPrefix m₀ hm₀ (k + 1)).1.2 k := by rfl

/-- Initial mode `seqMOf m₀ hm₀ 0 = m₀`. -/
@[simp, grind =] theorem seqMOf_zero (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) :
    seqMOf m₀ hm₀ 0 = m₀ := by rw [seqMOf_def, resonantPrefix_zero]

/-- Recursive step `seqMOf m₀ hm₀ (n + 1) = seqMOf m₀ hm₀ n + seqLOf m₀ hm₀ n`. -/
theorem seqMOf_succ (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (n : ℕ) :
    seqMOf m₀ hm₀ (n + 1) = seqMOf m₀ hm₀ n + seqLOf m₀ hm₀ n := by
  change (resonantStep n m₀ (resonantPrefix m₀ hm₀ n)).1.1 (n + 1) =
    (resonantPrefix m₀ hm₀ n).1.1 n + (resonantStep n m₀ (resonantPrefix m₀ hm₀ n)).1.2 n
  dsimp [resonantStep]; simp

/-- Step-factor specification for `seqLOf`. -/
theorem seqLOf_coeff_mem (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (n : ℕ) :
    ∃ a ∈ Finset.Icc (n + 2) (15 * n + 2), seqLOf m₀ hm₀ n = (a : ℤ) • rot90 (seqMOf m₀ hm₀ n) := by
  rcases (resonantPrefix m₀ hm₀ (n + 1)).2 with ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, hcoeff⟩
  rcases hcoeff n (Nat.lt_succ_self n) with ⟨a, ha, hln⟩
  exact ⟨a, ha, by rw [seqLOf_def, hln, seqMOf_def, resonantPrefix_agree_m m₀ hm₀ (Nat.le_succ n)]⟩

/-- The constructive pair `(seqMOf m₀ hm₀, seqLOf m₀ hm₀)` satisfies `IsResonantFamily`. -/
theorem isResonantFamily_seqOf (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) :
    IsResonantFamily (seqMOf m₀ hm₀) (seqLOf m₀ hm₀) := by
  have hm_eq : ∀ k N, k ≤ N → (resonantPrefix m₀ hm₀ N).1.1 k = seqMOf m₀ hm₀ k :=
    fun k N hkN ↦ by rw [seqMOf_def, resonantPrefix_agree_m m₀ hm₀ hkN]
  have hl_eq : ∀ k N, k < N → (resonantPrefix m₀ hm₀ N).1.2 k = seqLOf m₀ hm₀ k :=
    fun k N hkN ↦ by rw [seqLOf_def, resonantPrefix_agree_l m₀ hm₀ hkN]
  have hP (k k' : ℕ) := (resonantPrefix m₀ hm₀ (max k k' + 1)).2
  refine ⟨?_, ?_, seqMOf_succ m₀ hm₀, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k; obtain ⟨_, hmne, hlne, _⟩ := (resonantPrefix m₀ hm₀ (k + 1)).2
    exact ⟨by rw [← hm_eq k (k + 1) (by omega)]; exact hmne k (by omega),
      by rw [← hl_eq k (k + 1) (by omega)]; exact hlne k (by omega)⟩
  · intro k k'; obtain ⟨_, _, _, hp2, _⟩ := hP k k'
    have h := hp2 k (by omega) k' (by omega); rwa [hm_eq k _ (by omega), hl_eq k' _ (by omega)] at h
  · intro k k'; obtain ⟨_, _, _, _, _, hp4m, hp4l, _⟩ := hP k k'
    have h1 := hp4m k (by omega) k' (by omega); have h2 := hp4l k (by omega) k' (by omega)
    exact ⟨by rwa [hm_eq k _ (by omega), hm_eq k' _ (by omega)] at h1,
      by rwa [hm_eq k _ (by omega), hm_eq k' _ (by omega), hl_eq k' _ (by omega)] at h2⟩
  · intro k k'; obtain ⟨_, _, _, _, _, _, _, hp5, _⟩ := hP k k'
    have h := hp5 k (by omega) k' (by omega)
    rwa [hm_eq k _ (by omega), hl_eq k _ (by omega), hl_eq k' _ (by omega)] at h
  · intro k k' hkne; obtain ⟨_, _, _, _, _, _, _, _, hp6, _⟩ := hP k k'
    have h := hp6 k (by omega) k' (by omega) hkne
    rwa [hm_eq k' _ (by omega), hl_eq k _ (by omega)] at h
  · intro k k'; obtain ⟨_, _, _, _, _, _, _, _, _, hp7, _⟩ := hP k k'
    have h := hp7 k (by omega) k' (by omega)
    rwa [hm_eq k' _ (by omega), hl_eq k' _ (by omega), hl_eq k _ (by omega)] at h
  · intro k k'; obtain ⟨_, _, _, _, _, _, _, _, _, _, hp8, _⟩ := hP k k'
    have h := hp8 k (by omega) k' (by omega); rwa [hl_eq k _ (by omega), hm_eq k' _ (by omega)] at h
  · intro k k' hkne; obtain ⟨_, _, _, _, _, _, _, _, _, _, _, hp9, _⟩ := hP k k'
    have h := hp9 k (by omega) k' (by omega) hkne
    rwa [hl_eq k _ (by omega), hm_eq k' _ (by omega), hl_eq k' _ (by omega)] at h
  · intro k
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hp10, _⟩ := (resonantPrefix m₀ hm₀ (k + 2)).2
    have h := hp10 k (Nat.lt_succ_self (k + 1))
    rwa [hl_eq k (k + 2) (by omega), hl_eq (k + 1) (k + 2) (Nat.lt_succ_self (k + 1))] at h

private lemma normZ_seqMOf_succ_bounds (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (k : ℕ) :
    ((k + 2 : ℕ) : ℝ) * normZ (seqMOf m₀ hm₀ k) ≤ normZ (seqMOf m₀ hm₀ (k + 1)) ∧
      normZ (seqMOf m₀ hm₀ (k + 1)) ≤ ((15 * k + 3 : ℕ) : ℝ) * normZ (seqMOf m₀ hm₀ k) := by
  rcases seqLOf_coeff_mem m₀ hm₀ k with ⟨a, ha, hlk⟩; rw [Finset.mem_Icc] at ha
  have hsq : normSqZ (seqMOf m₀ hm₀ (k + 1)) = (1 + (a : ℤ) ^ 2) * normSqZ (seqMOf m₀ hm₀ k) := by
    rw [seqMOf_succ, normSqZ_add_of_dotZ_zero
        (@IsResonantFamily.dotZ_m_l_self _ _ (isResonantFamily_seqOf m₀ hm₀) k),
      hlk, normSqZ_smul, normSqZ_rot90]; ring
  have hnm : normZ (seqMOf m₀ hm₀ (k + 1)) ^ 2 =
      (1 + (a : ℝ) ^ 2) * normZ (seqMOf m₀ hm₀ k) ^ 2 := by
    rw [normZ_sq, normZ_sq, hsq]; push_cast; ring
  have hk2 : ((k + 2 : ℕ) : ℝ) ≤ (a : ℝ) := mod_cast ha.1
  have ha_le : (a : ℝ) ≤ (15 * k + 2 : ℝ) := mod_cast ha.2
  have hm_sq : 0 ≤ normZ (seqMOf m₀ hm₀ k) ^ 2 := sq_nonneg _
  refine ⟨?_, ?_⟩ <;> [rw [← sq_le_sq₀ (mul_nonneg (Nat.cast_nonneg _) (normZ_nonneg _))
      (normZ_nonneg _), mul_pow, hnm];
    rw [← sq_le_sq₀ (normZ_nonneg _) (mul_nonneg (Nat.cast_nonneg _) (normZ_nonneg _)),
      mul_pow, hnm]]
  · have : 0 ≤ ((k + 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith [show ((k + 2 : ℕ) : ℝ) ^ 2 ≤ 1 + (a : ℝ) ^ 2 by nlinarith]
  · nlinarith [show 1 + (a : ℝ) ^ 2 ≤ ((15 * k + 3 : ℕ) : ℝ) ^ 2 by push_cast; nlinarith]

/-- Lower factorial bound for `seqMOf`: `(n ! : ℝ) * normZ m₀ ≤ normZ (seqMOf m₀ hm₀ n)`. -/
theorem normZ_seqMOf_ge_factorial (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (n : ℕ) :
    (n ! : ℝ) * normZ m₀ ≤ normZ (seqMOf m₀ hm₀ n) := by
  induction n with
  | zero => rw [Nat.factorial_zero, Nat.cast_one, one_mul, seqMOf_zero]
  | succ k ih =>
    have hk_le : ((k + 1 : ℕ) : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := mod_cast (by omega : k + 1 ≤ k + 2)
    rw [Nat.factorial_succ, Nat.cast_mul, mul_assoc]
    exact (mul_le_mul hk_le ih (mul_nonneg (Nat.cast_nonneg _) (normZ_nonneg _))
      (Nat.cast_nonneg _)).trans (normZ_seqMOf_succ_bounds m₀ hm₀ k).1

/-- Upper factorial bound for `seqMOf` (`n ≥ 1`). -/
theorem normZ_seqMOf_le_factorial (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) :
    ∀ n ≥ 1, normZ (seqMOf m₀ hm₀ n) ≤ (18 : ℝ) ^ n * normZ m₀ * ((n - 1)! : ℝ) := by
  intro n hn; induction n, hn using Nat.le_induction with
  | base =>
    have hup := (normZ_seqMOf_succ_bounds m₀ hm₀ 0).2; rw [seqMOf_zero] at hup
    norm_num at hup ⊢; linarith [normZ_nonneg m₀]
  | succ k hk ih =>
    have hk18 : ((15 * k + 3 : ℕ) : ℝ) ≤ (18 * k : ℕ) := mod_cast (by omega : 15 * k + 3 ≤ 18 * k)
    have hfact : (k ! : ℝ) = (k : ℝ) * ((k - 1)! : ℝ) :=
      mod_cast (Nat.mul_factorial_pred (by omega : k ≠ 0)).symm
    calc normZ (seqMOf m₀ hm₀ (k + 1)) ≤ ((15 * k + 3 : ℕ) : ℝ) * normZ (seqMOf m₀ hm₀ k) :=
          (normZ_seqMOf_succ_bounds m₀ hm₀ k).2
      _ ≤ ((18 * k : ℕ) : ℝ) * ((18 : ℝ) ^ k * normZ m₀ * ((k - 1)! : ℝ)) :=
          mul_le_mul hk18 ih (normZ_nonneg _) (Nat.cast_nonneg _)
      _ = (18 : ℝ) ^ (k + 1) * normZ m₀ * (((k + 1) - 1)! : ℝ) := by
          rw [show (k + 1) - 1 = k by omega]; push_cast; rw [hfact, pow_succ]; ring

/-- Lower factorial bound for `seqLOf`: `(n ! : ℝ) * normZ m₀ ≤ normZ (seqLOf m₀ hm₀ n)`. -/
theorem normZ_seqLOf_ge_factorial (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) (n : ℕ) :
    (n ! : ℝ) * normZ m₀ ≤ normZ (seqLOf m₀ hm₀ n) := by
  rcases seqLOf_coeff_mem m₀ hm₀ n with ⟨a, ha, hln⟩; rw [Finset.mem_Icc] at ha
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := mod_cast (by omega : 1 ≤ a); rw [hln, normZ_smul_nat, normZ_rot90]
  exact ((one_mul _).symm.trans_le (by
    simpa [one_mul] using normZ_seqMOf_ge_factorial m₀ hm₀ n)).trans
    (mul_le_mul_of_nonneg_right ha1 (normZ_nonneg _))

/-- Upper factorial bound for `seqLOf` (`n ≥ 1`). -/
theorem normZ_seqLOf_le_factorial (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) :
    ∀ n ≥ 1, normZ (seqLOf m₀ hm₀ n) ≤ (18 : ℝ) ^ (n + 1) * normZ m₀ * (n ! : ℝ) := by
  intro n hn; rcases seqLOf_coeff_mem m₀ hm₀ n with ⟨a, ha, hln⟩; rw [Finset.mem_Icc] at ha
  have ha_le : (a : ℝ) ≤ ((18 * n : ℕ) : ℝ) := mod_cast (by omega : a ≤ 18 * n)
  have hfact : (n ! : ℝ) = (n : ℝ) * ((n - 1)! : ℝ) :=
    mod_cast (Nat.mul_factorial_pred (by omega : n ≠ 0)).symm
  rw [hln, normZ_smul_nat, normZ_rot90]
  calc (a : ℝ) * normZ (seqMOf m₀ hm₀ n)
      ≤ ((18 * n : ℕ) : ℝ) * ((18 : ℝ) ^ n * normZ m₀ * ((n - 1)! : ℝ)) :=
        mul_le_mul ha_le (normZ_seqMOf_le_factorial m₀ hm₀ n hn)
          (normZ_nonneg _) (Nat.cast_nonneg _)
    _ = (18 : ℝ) ^ (n + 1) * normZ m₀ * (n ! : ℝ) := by push_cast; rw [hfact, pow_succ]; ring

/-- Existence of an orthogonal resonant mode family starting from any `m₀ ≠ 0` with factorial
growth bounds for all `n ≥ 1`. -/
theorem exists_resonantFreqFamilies (m₀ : Fin 2 → ℤ) (hm₀ : m₀ ≠ 0) : ∃ m l : ℕ → Fin 2 → ℤ,
      m 0 = m₀ ∧ IsResonantFamily m l ∧
      ∃ c C : ℝ, 0 < c ∧ c < 1 ∧ 1 < C ∧
        ∀ n ≥ 1,
          c * ((n - 1)! : ℝ) ≤ normZ (m n) ∧ normZ (m n) ≤ C ^ n * ((n - 1)! : ℝ) ∧
          c * (n ! : ℝ) ≤ normZ (l n) ∧ normZ (l n) ≤ C ^ n * (n ! : ℝ) := by
  have hm1 := one_le_normZ_of_ne_zero hm₀
  refine ⟨seqMOf m₀ hm₀, seqLOf m₀ hm₀, seqMOf_zero m₀ hm₀, isResonantFamily_seqOf m₀ hm₀,
    1 / 2, 18 ^ 2 * normZ m₀, by norm_num, by norm_num, by nlinarith, fun n hn ↦ ?_⟩
  have h1 : normZ m₀ ≤ (normZ m₀) ^ n := le_self_pow₀ hm1 (by omega)
  have hpow1 : (18 : ℝ) ^ n * normZ m₀ ≤ (18 ^ 2 * normZ m₀) ^ n := by
    rw [mul_pow, ← pow_mul]; gcongr <;> [norm_num; omega]
  have hpow2 : (18 : ℝ) ^ (n + 1) * normZ m₀ ≤ (18 ^ 2 * normZ m₀) ^ n := by
    rw [mul_pow, ← pow_mul]; gcongr <;> [norm_num; omega]
  have hfact_mono : ((n - 1)! : ℝ) ≤ (n ! : ℝ) := mod_cast Nat.factorial_le (by omega)
  have hm_ge := normZ_seqMOf_ge_factorial m₀ hm₀ n; have hl_ge := normZ_seqLOf_ge_factorial m₀ hm₀ n
  refine ⟨?_, (normZ_seqMOf_le_factorial m₀ hm₀ n hn).trans (by gcongr), ?_,
    (normZ_seqLOf_le_factorial m₀ hm₀ n hn).trans (by gcongr)⟩ <;>
    [have : 0 ≤ ((n - 1)! : ℝ) := Nat.cast_nonneg _; have : 0 ≤ (n ! : ℝ) := Nat.cast_nonneg _] <;>
    nlinarith

/-- Negative witness for `IsResonantFamily`: constant zero sequences fail `(P₁)`. -/
theorem exists_not_isResonantFamily : ∃ m l : ℕ → Fin 2 → ℤ, ¬ IsResonantFamily m l :=
  ⟨fun _ ↦ 0, fun _ ↦ 0, fun h ↦ (h.1 0).1 rfl⟩

/-- Canonical initial lattice mode `(10, 0)` ensuring `20 ≤ normZ (resL k)` for all `k`. -/
def baseMode : Fin 2 → ℤ := ![10, 0]

/-- Defining equality for `baseMode`. -/
theorem baseMode_def : baseMode = ![10, 0] := by rfl

/-- `baseMode` is nonzero. -/
theorem baseMode_ne_zero : baseMode ≠ 0 := fun h ↦ by
  have h0 := congrArg (· 0) h; rw [baseMode_def] at h0; simp at h0

/-- Euclidean norm `normZ baseMode = 10`. -/
theorem normZ_baseMode : normZ baseMode = 10 := by
  rw [normZ_def, normSqZ_eq_sq_add_sq, baseMode_def]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [show ((10 : ℤ) ^ 2 + (0 : ℤ) ^ 2 : ℤ) = 100 by norm_num,
    show ((100 : ℤ) : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]

/-- Canonical orthogonal resonant mode sequence `resM` starting at `baseMode = ![10, 0]`. -/
def resM : ℕ → Fin 2 → ℤ := seqMOf baseMode baseMode_ne_zero

/-- Defining equality for `resM`. -/
theorem resM_def : resM = seqMOf baseMode baseMode_ne_zero := by rfl

/-- Canonical orthogonal resonant difference sequence `resL` starting from `baseMode = ![10, 0]`. -/
def resL : ℕ → Fin 2 → ℤ := seqLOf baseMode baseMode_ne_zero

/-- Defining equality for `resL`. -/
theorem resL_def : resL = seqLOf baseMode baseMode_ne_zero := by rfl

/-- Canonical `IsResonantFamily resM resL` instance. -/
instance instIsResonantFamilyRes : IsResonantFamily resM resL := by
  rw [resM_def, resL_def]; exact isResonantFamily_seqOf baseMode baseMode_ne_zero

/-- Initial mode `resM 0 = ![10, 0]`. -/
@[simp, grind =] theorem resM_zero :
    resM 0 = ![10, 0] := by rw [resM_def, seqMOf_zero, baseMode_def]

/-- Initial norm `normZ (resM 0) = 10`. -/
theorem normZ_resM_zero : normZ (resM 0) = 10 := by rw [resM_def, seqMOf_zero, normZ_baseMode]

/-- Uniform lower bound `20 ≤ normZ (resL k)` for all `k : ℕ`. -/
theorem normZ_resL_ge_twenty (k : ℕ) : 20 ≤ normZ (resL k) := by
  have h0 : 20 ≤ normZ (resL 0) := by
    rw [resL_def]; rcases seqLOf_coeff_mem baseMode baseMode_ne_zero 0 with ⟨a, ha, hl0⟩
    have ha2 : (2 : ℝ) ≤ (a : ℝ) := mod_cast (Finset.mem_Icc.mp ha).1
    rw [hl0, normZ_smul_nat, normZ_rot90, seqMOf_zero, normZ_baseMode]; linarith
  linarith [(IsResonantFamily.normZ_l_strictMono resM resL).monotone (Nat.zero_le k)]

/-- `resM k ≠ 0` for all `k`. -/
theorem resM_ne_zero (k : ℕ) : resM k ≠ 0 := IsResonantFamily.m_ne_zero resM resL k

/-- `resL k ≠ 0` for all `k`. -/
theorem resL_ne_zero (k : ℕ) : resL k ≠ 0 := IsResonantFamily.l_ne_zero resM resL k

/-- Orthogonality `dotZ (resM k) (resL k') = 0 ↔ k = k'`. -/
theorem dotZ_resM_resL_eq_zero_iff (k k' : ℕ) : dotZ (resM k) (resL k') = 0 ↔ k = k' :=
  IsResonantFamily.p2 k k'

/-- Transition `resM (k + 1) = resM k + resL k`. -/
theorem resM_succ (k : ℕ) : resM (k + 1) = resM k + resL k := IsResonantFamily.p3 k

/-- Strict monotonicity of `k ↦ normZ (resM k)`. -/
theorem normZ_resM_strictMono : StrictMono (fun k ↦ normZ (resM k)) :=
  IsResonantFamily.normZ_m_strictMono resM resL

/-- Strict monotonicity of `k ↦ normZ (resL k)`. -/
theorem normZ_resL_strictMono : StrictMono (fun k ↦ normZ (resL k)) :=
  IsResonantFamily.normZ_l_strictMono resM resL

/-- Injectivity of `resM`. -/
theorem resM_injective : Function.Injective resM := IsResonantFamily.m_injective resM resL

/-- Injectivity of `resL`. -/
theorem resL_injective : Function.Injective resL := IsResonantFamily.l_injective resM resL

/-- Injectivity of `k ↦ resM k - resL k`. -/
theorem resM_sub_resL_injective : Function.Injective (fun k ↦ resM k - resL k) :=
  IsResonantFamily.m_sub_l_injective (m := resM) (l := resL)

/-- `resL k ≠ -resL k'` for all `k, k'`. -/
theorem resL_neg_ne (k k' : ℕ) : resL k ≠ -resL k' := IsResonantFamily.l_ne_neg resM resL k k'

/-- `resM k ≠ resM k' - resL k'` for all `k, k'`. -/
theorem resM_ne_resM_sub_resL (k k' : ℕ) : resM k ≠ resM k' - resL k' :=
  IsResonantFamily.m_ne_m_sub_l (m := resM) (l := resL) k k'

/-- Lower factorial bound for `resM`: `((n - 1)! : ℝ) ≤ normZ (resM n)` for all `n`. -/
theorem normZ_resM_ge_factorial (n : ℕ) : ((n - 1)! : ℝ) ≤ normZ (resM n) := by
  rw [resM_def]; have h1 := normZ_seqMOf_ge_factorial baseMode baseMode_ne_zero n
  rw [normZ_baseMode] at h1
  have : ((n - 1)! : ℝ) ≤ (n ! : ℝ) := mod_cast Nat.factorial_le (Nat.sub_le n 1)
  have : 0 ≤ ((n - 1)! : ℝ) := Nat.cast_nonneg _; nlinarith

/-- Upper factorial bound for `resM` (`n ≥ 1`):
`normZ (resM n) ≤ (3240 : ℝ) ^ n * ((n - 1)! : ℝ)`. -/
theorem normZ_resM_le_factorial (n : ℕ) (hn : 1 ≤ n) :
    normZ (resM n) ≤ (3240 : ℝ) ^ n * ((n - 1)! : ℝ) := by
  rw [resM_def]; have h1 := normZ_seqMOf_le_factorial baseMode baseMode_ne_zero n hn
  rw [normZ_baseMode] at h1
  have hpow : (18 : ℝ) ^ n * 10 ≤ (3240 : ℝ) ^ n := by
    rw [show (3240 : ℝ) = 18 * 180 by norm_num, mul_pow]
    gcongr; exact (by norm_num : (10 : ℝ) ≤ 180).trans (le_self_pow₀ (by norm_num) (by omega))
  have : 0 ≤ ((n - 1)! : ℝ) := Nat.cast_nonneg _; exact h1.trans (by gcongr)

/-- Lower factorial bound for `resL`: `(n ! : ℝ) ≤ normZ (resL n)` for all `n`. -/
theorem normZ_resL_ge_factorial (n : ℕ) : (n ! : ℝ) ≤ normZ (resL n) := by
  rw [resL_def]; have h1 := normZ_seqLOf_ge_factorial baseMode baseMode_ne_zero n
  rw [normZ_baseMode] at h1; have : 0 ≤ (n ! : ℝ) := Nat.cast_nonneg _; nlinarith

/-- Upper factorial bound for `resL` (`n ≥ 1`):
`normZ (resL n) ≤ (3240 : ℝ) ^ n * (n ! : ℝ)`. -/
theorem normZ_resL_le_factorial (n : ℕ) (hn : 1 ≤ n) :
    normZ (resL n) ≤ (3240 : ℝ) ^ n * (n ! : ℝ) := by
  rw [resL_def]; have h1 := normZ_seqLOf_le_factorial baseMode baseMode_ne_zero n hn
  rw [normZ_baseMode] at h1
  have hpow : (18 : ℝ) ^ (n + 1) * 10 ≤ (3240 : ℝ) ^ n := by
    rw [show (3240 : ℝ) = 18 ^ 2 * 10 by norm_num, mul_pow, ← pow_mul]
    gcongr <;> [norm_num; omega; exact le_self_pow₀ (by norm_num) (by omega)]
  have : 0 ≤ (n ! : ℝ) := Nat.cast_nonneg _; exact h1.trans (by gcongr)

/-! ### 4. Support Invariance, Chain Reduction `\label{eqchill}`, and $\ell^2$ Identity -/

/-- Potential frequency support set $\Lambda := \{ \pm l_k \mid k \in \mathbb{N} \}$. -/
def lambdaSet (l : ℕ → Fin 2 → ℤ) : Set (Fin 2 → ℤ) := {x | ∃ k, x = l k ∨ x = -l k}

/-- Defining equality for `lambdaSet`. -/
theorem lambdaSet_def (l : ℕ → Fin 2 → ℤ) : lambdaSet l = {x | ∃ k, x = l k ∨ x = -l k} := by rfl

/-- Membership characterization for `lambdaSet`. -/
@[simp, grind =] theorem mem_lambdaSet_iff {l : ℕ → Fin 2 → ℤ} {x : Fin 2 → ℤ} :
    x ∈ lambdaSet l ↔ ∃ k, x = l k ∨ x = -l k := by rw [lambdaSet_def, Set.mem_ofPred_eq]

/-- `lambdaSet l` is closed under negation. -/
@[grind =] theorem neg_mem_lambdaSet_iff {l : ℕ → Fin 2 → ℤ} {x : Fin 2 → ℤ} :
    -x ∈ lambdaSet l ↔ x ∈ lambdaSet l := by
  simp only [mem_lambdaSet_iff]
  refine ⟨fun ⟨k, h⟩ ↦ ⟨k, ?_⟩, fun ⟨k, h⟩ ↦ ⟨k, ?_⟩⟩ <;> rcases h with h | h <;>
    [exact Or.inr (by rw [← neg_neg x, h]); exact Or.inl (by rw [← neg_neg x, h, neg_neg]);
     exact Or.inr (by rw [h]); exact Or.inl (by rw [h, neg_neg])]

/-- Primary mode support set $\Lambda' := \{ m_k \mid k \in \mathbb{N} \}$. -/
def lambdaPrimeSet (m : ℕ → Fin 2 → ℤ) : Set (Fin 2 → ℤ) := {x | ∃ k, x = m k}

/-- Defining equality for `lambdaPrimeSet`. -/
theorem lambdaPrimeSet_def (m : ℕ → Fin 2 → ℤ) : lambdaPrimeSet m = {x | ∃ k, x = m k} := by rfl

/-- Membership characterization for `lambdaPrimeSet`. -/
@[simp, grind =] theorem mem_lambdaPrimeSet_iff {m : ℕ → Fin 2 → ℤ} {x : Fin 2 → ℤ} :
    x ∈ lambdaPrimeSet m ↔ ∃ k, x = m k := by rw [lambdaPrimeSet_def, Set.mem_ofPred_eq]

/-- Secondary mode support set $\Sigma := \{ m_k - l_k \mid k \in \mathbb{N} \}$. -/
def sigmaSet (m l : ℕ → Fin 2 → ℤ) : Set (Fin 2 → ℤ) := {x | ∃ k, x = m k - l k}

/-- Defining equality for `sigmaSet`. -/
theorem sigmaSet_def (m l : ℕ → Fin 2 → ℤ) : sigmaSet m l = {x | ∃ k, x = m k - l k} := by rfl

/-- Membership characterization for `sigmaSet`. -/
@[simp, grind =] theorem mem_sigmaSet_iff {m l : ℕ → Fin 2 → ℤ} {x : Fin 2 → ℤ} :
    x ∈ sigmaSet m l ↔ ∃ k, x = m k - l k := by rw [sigmaSet_def, Set.mem_ofPred_eq]

/-- Disjointness of $\Lambda'$ and $\Sigma$ for any `IsResonantFamily`. -/
theorem disjoint_lambdaPrimeSet_sigmaSet {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l] :
    Disjoint (lambdaPrimeSet m) (sigmaSet m l) := by
  rw [Set.disjoint_left]; rintro x ⟨k, rfl⟩ ⟨k', hk'⟩
  exact IsResonantFamily.m_ne_m_sub_l (m := m) (l := l) k k' hk'

/-- Support invariance: if `a` vanishes outside `Λ' ∪ Σ`, `v` vanishes outside `Λ`, and
`n ∉ Λ' ∪ Σ`, then `a x * v (n - x) = 0` on `Γ_res^+(n) ∪ Γ_res^-(n)`. -/
theorem rfsStepZeroOutside {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l]
    {R : Type*} [MulZeroClass R] {a v : (Fin 2 → ℤ) → R}
    (ha : ∀ x, x ∉ lambdaPrimeSet m ∪ sigmaSet m l → a x = 0)
    (hv : ∀ x, x ∉ lambdaSet l → v x = 0)
    {n : Fin 2 → ℤ} (hn : n ∉ lambdaPrimeSet m ∪ sigmaSet m l)
    (x : Fin 2 → ℤ) (hx : x ∈ gammaResPlus n ∨ x ∈ gammaResMinus n) : a x * v (n - x) = 0 := by
  by_cases hxa : x ∈ lambdaPrimeSet m ∪ sigmaSet m l
  · by_cases hnx : n - x ∈ lambdaSet l
    · exfalso; rcases hnx with ⟨k', hk' | hk'⟩
      · have hnl : n = x + l k' := by rw [← hk']; ring
        rcases hxa with ⟨k, rfl⟩ | ⟨k, rfl⟩ <;> by_cases hkk : k = k'
        · exact hn (Or.inl ⟨k + 1, by rw [hnl, hkk, hF.3 k']⟩)
        · rcases hx with hp | hm <;>
            [exact hkk ((hF.2 k k').mp (by rwa [mem_gammaResPlus_iff, hk'] at hp));
             exact hF.8 k' k (by rwa [mem_gammaResMinus_iff, hk', hnl, add_comm] at hm)]
        · exact hn (Or.inl ⟨k, by rw [hnl, hkk]; ring⟩)
        · rcases hx with hp | hm <;>
            [exact hF.5 k k' (by rwa [mem_gammaResPlus_iff, hk'] at hp);
             exact hF.9 k' k (Ne.symm hkk) (by rwa [mem_gammaResMinus_iff, hk', hnl,
               show m k - l k + l k' = l k' + m k - l k by ring] at hm)]
      · have hnl : n = x - l k' := by rw [← neg_neg (l k'), ← hk']; ring
        rcases hxa with ⟨k, rfl⟩ | ⟨k, rfl⟩
        · by_cases hkk : k = k'
          · exact hn (Or.inr ⟨k, by rw [hnl, hkk]⟩)
          · by_cases hks : k = k' + 1
            · exact hn (Or.inl ⟨k', by rw [hnl, hks, hF.3 k']; ring⟩)
            · rcases hx with hp | hm
              · rw [mem_gammaResPlus_iff, hk', dotZ_neg_right, neg_eq_zero] at hp
                exact hkk ((hF.2 k k').mp hp)
              · rw [mem_gammaResMinus_iff, hk', hnl, dotZ_neg_right, neg_eq_zero] at hm
                exact hF.6 k' k hks hm
        · rcases hx with hp | hm <;>
            [rw [mem_gammaResPlus_iff, hk', dotZ_neg_right, neg_eq_zero] at hp;
             rw [mem_gammaResMinus_iff, hk', hnl, dotZ_neg_right, neg_eq_zero] at hm]
          · exact hF.5 k k' hp
          · exact hF.7 k' k hm
    · rw [hv (n - x) hnx, mul_zero]
  · rw [ha x hxa, zero_mul]

/-- Plus-sum support classification at `n = m k`: only `x = m (k - 1)` (`1 ≤ k`)
can contribute. -/
theorem rfsTerm_gammaResPlus_m_eq_zero_of_ne {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l]
    {R : Type*} [MulZeroClass R] {a v : (Fin 2 → ℤ) → R}
    (ha : ∀ x, x ∉ lambdaPrimeSet m ∪ sigmaSet m l → a x = 0)
    (hv : ∀ x, x ∉ lambdaSet l → v x = 0)
    (k : ℕ) {x : Fin 2 → ℤ} (hx : x ∈ gammaResPlus (m k)) (hne : k = 0 ∨ x ≠ m (k - 1)) :
    a x * v (m k - x) = 0 := by
  by_cases hxa : x ∈ lambdaPrimeSet m ∪ sigmaSet m l
  · by_cases hnx : m k - x ∈ lambdaSet l
    · exfalso; rcases hnx with ⟨k', hk' | hk'⟩
      · have hmk : m k = x + l k' := by rw [← hk']; ring
        rcases hxa with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · obtain rfl : i = k' := (hF.2 i k').mp (by rwa [mem_gammaResPlus_iff, hk'] at hx)
          have hki : k = i + 1 := IsResonantFamily.m_injective m l (by rw [hmk, hF.3 i])
          rcases hne with rfl | hne' <;> [omega; exact hne' (by rw [hki]; rfl)]
        · exact hF.5 i k' (by rwa [mem_gammaResPlus_iff, hk'] at hx)
      · have hmk : m k = x - l k' := by rw [← neg_neg (l k'), ← hk']; ring
        rw [mem_gammaResPlus_iff, hk', dotZ_neg_right, neg_eq_zero] at hx
        rcases hxa with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · obtain rfl : i = k' := (hF.2 i k').mp hx
          exact IsResonantFamily.m_ne_m_sub_l (m := m) (l := l) k i hmk
        · exact hF.5 i k' hx
    · rw [hv (m k - x) hnx, mul_zero]
  · rw [ha x hxa, zero_mul]

/-- Minus-sum support classification at `n = m k`: only `x = m (k + 1)` and `x = m k - l k`
can contribute. -/
theorem rfsTerm_gammaResMinus_m_eq_zero_of_ne {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l]
    {R : Type*} [MulZeroClass R] {a v : (Fin 2 → ℤ) → R}
    (ha : ∀ x, x ∉ lambdaPrimeSet m ∪ sigmaSet m l → a x = 0)
    (hv : ∀ x, x ∉ lambdaSet l → v x = 0) (k : ℕ) {x : Fin 2 → ℤ} (hx : x ∈ gammaResMinus (m k))
    (hne1 : x ≠ m (k + 1)) (hne2 : x ≠ m k - l k) : a x * v (m k - x) = 0 := by
  by_cases hxa : x ∈ lambdaPrimeSet m ∪ sigmaSet m l
  · by_cases hnx : m k - x ∈ lambdaSet l
    · exfalso; rcases hnx with ⟨k', hk' | hk'⟩
      · obtain rfl : k = k' := (hF.2 k k').mp (by rwa [mem_gammaResMinus_iff, hk'] at hx)
        exact hne2 (by rw [← hk']; ring)
      · rw [mem_gammaResMinus_iff, hk', dotZ_neg_right, neg_eq_zero] at hx
        obtain rfl : k = k' := (hF.2 k k').mp hx
        exact hne1 (by rw [hF.3 k, ← neg_neg (l k), ← hk']; ring)
    · rw [hv (m k - x) hnx, mul_zero]
  · rw [ha x hxa, zero_mul]

/-- Plus-sum support classification at `n = m k - l k`: only `x = m k` can contribute. -/
theorem rfsTerm_gammaResPlus_m_sub_l_eq_zero_of_ne {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l]
    {R : Type*} [MulZeroClass R] {a v : (Fin 2 → ℤ) → R}
    (ha : ∀ x, x ∉ lambdaPrimeSet m ∪ sigmaSet m l → a x = 0)
    (hv : ∀ x, x ∉ lambdaSet l → v x = 0)
    (k : ℕ) {x : Fin 2 → ℤ} (hx : x ∈ gammaResPlus (m k - l k)) (hne : x ≠ m k) :
    a x * v (m k - l k - x) = 0 := by
  by_cases hxa : x ∈ lambdaPrimeSet m ∪ sigmaSet m l
  · by_cases hnx : m k - l k - x ∈ lambdaSet l
    · exfalso; rcases hnx with ⟨k', hk' | hk'⟩
      · rw [mem_gammaResPlus_iff, hk'] at hx
        rcases hxa with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · obtain rfl : i = k' := (hF.2 i k').mp hx
          exact hF.7 i k (by
            rw [show m k - l k - l i = m i by rw [← hk']; ring]; exact hF.dotZ_m_l_self i)
        · exact hF.5 i k' hx
      · rw [mem_gammaResPlus_iff, hk', dotZ_neg_right, neg_eq_zero] at hx
        rcases hxa with ⟨i, rfl⟩ | ⟨i, rfl⟩
        · obtain rfl : i = k' := (hF.2 i k').mp hx
          exact hne (by rw [IsResonantFamily.m_sub_l_injective (m := m) (l := l)
            (by rw [← neg_neg (l i), ← hk']; ring : m k - l k = m i - l i)])
        · exact hF.5 i k' hx
    · rw [hv (m k - l k - x) hnx, mul_zero]
  · rw [ha x hxa, zero_mul]

/-- Minus-sum support vanishing at `n = m k - l k`: every term on `Γ_res^-(m k - l k)` is `0`. -/
theorem rfsTerm_gammaResMinus_m_sub_l_eq_zero {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l]
    {R : Type*} [MulZeroClass R] {a v : (Fin 2 → ℤ) → R}
    (hv : ∀ x, x ∉ lambdaSet l → v x = 0)
    (k : ℕ) (x : Fin 2 → ℤ) (hx : x ∈ gammaResMinus (m k - l k)) : a x * v (m k - l k - x) = 0 := by
  by_cases hnx : m k - l k - x ∈ lambdaSet l
  · exfalso; rcases hnx with ⟨k', hk' | hk'⟩ <;>
      [rw [mem_gammaResMinus_iff, hk'] at hx;
       rw [mem_gammaResMinus_iff, hk', dotZ_neg_right, neg_eq_zero] at hx] <;> exact hF.5 k k' hx
  · rw [hv (m k - l k - x) hnx, mul_zero]

/-- Exact reduction of `(\mathcal{RFS})` at $n = m_k$ to the reduced chain ODE
$\partial_t p_k = p_{k-1} r_{k-1} - p_{k+1} r_k - s_k r_k$. -/
theorem rfsSum_m_eq {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l]
    {R : Type*} [Ring R] {a v : (Fin 2 → ℤ) → R}
    (ha : ∀ x, x ∉ lambdaPrimeSet m ∪ sigmaSet m l → a x = 0)
    (hv : ∀ x, x ∉ lambdaSet l → v x = 0) (hvsym : ∀ x, v (-x) = v x)
    (F : Finset (Fin 2 → ℤ)) (k : ℕ)
    (hprev : 1 ≤ k → m (k - 1) ∈ F) (hsucc : m (k + 1) ∈ F) (hsub : m k - l k ∈ F) :
    (∑ x ∈ F with x ∈ gammaResPlus (m k), a x * v (m k - x)) -
        (∑ x ∈ F with x ∈ gammaResMinus (m k), a x * v (m k - x)) =
      (if k = 0 then 0 else a (m (k - 1)) * v (l (k - 1))) -
        a (m (k + 1)) * v (l k) - a (m k - l k) * v (l k) := by
  have hplus : (∑ x ∈ F with x ∈ gammaResPlus (m k), a x * v (m k - x)) =
      if k = 0 then 0 else a (m (k - 1)) * v (l (k - 1)) := by
    split_ifs with hk0
    · subst hk0; exact Finset.sum_eq_zero fun x hx ↦
        rfsTerm_gammaResPlus_m_eq_zero_of_ne ha hv 0 (Finset.mem_filter.mp hx).2 (Or.inl rfl)
    · have hdiff : m k - m (k - 1) = l (k - 1) := by
        nth_rw 1 [show k = (k - 1) + 1 by omega, hF.3 (k - 1)]; ring
      have hmem : m (k - 1) ∈ F.filter (· ∈ gammaResPlus (m k)) := Finset.mem_filter.mpr
        ⟨hprev (Nat.one_le_iff_ne_zero.mpr hk0),
          by rw [mem_gammaResPlus_iff, hdiff]; exact hF.dotZ_m_l_self (k - 1)⟩
      rw [Finset.sum_eq_single (m (k - 1))
        (fun x hx hne ↦ rfsTerm_gammaResPlus_m_eq_zero_of_ne ha hv k
          (Finset.mem_filter.mp hx).2 (Or.inr hne)) (fun hnot ↦ (hnot hmem).elim), hdiff]
  have hminus : (∑ x ∈ F with x ∈ gammaResMinus (m k), a x * v (m k - x)) =
      a (m (k + 1)) * v (l k) + a (m k - l k) * v (l k) := by
    have hsub_eq : ∑ x ∈ F.filter (· ∈ gammaResMinus (m k)), a x * v (m k - x) =
        ∑ x ∈ ({m (k + 1), m k - l k} : Finset (Fin 2 → ℤ)), a x * v (m k - x) := by
      refine (Finset.sum_subset ?_ fun x hx hnot ↦ ?_).symm
      · intro x hx; rcases Finset.mem_insert.mp hx with rfl | hx
        · exact Finset.mem_filter.mpr ⟨hsucc, by rw [mem_gammaResMinus_iff, hF.3 k,
            show m k - (m k + l k) = -l k by ring, dotZ_neg_right, hF.dotZ_m_l_self, neg_zero]⟩
        · rw [Finset.mem_singleton.mp hx]; exact Finset.mem_filter.mpr ⟨hsub, by
            rw [mem_gammaResMinus_iff, show m k - (m k - l k) = l k by ring]
            exact hF.dotZ_m_l_self k⟩
      · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
        exact rfsTerm_gammaResMinus_m_eq_zero_of_ne ha hv k
          (Finset.mem_filter.mp hx).2 hnot.1 hnot.2
    rw [hsub_eq, Finset.sum_pair (IsResonantFamily.m_ne_m_sub_l (m := m) (l := l) (k + 1) k),
      hF.3 k, show m k - (m k + l k) = -l k by ring, hvsym (l k),
      show m k - (m k - l k) = l k by ring]
  rw [hplus, hminus]; abel

/-- Exact reduction of `(\mathcal{RFS})` at $n = m_k - l_k$ to $\partial_t s_k = p_k r_k$. -/
theorem rfsSum_m_sub_l_eq {m l : ℕ → Fin 2 → ℤ} [hF : IsResonantFamily m l]
    {R : Type*} [Ring R] {a v : (Fin 2 → ℤ) → R}
    (ha : ∀ x, x ∉ lambdaPrimeSet m ∪ sigmaSet m l → a x = 0)
    (hv : ∀ x, x ∉ lambdaSet l → v x = 0) (hvsym : ∀ x, v (-x) = v x)
    (F : Finset (Fin 2 → ℤ)) (k : ℕ) (hm_mem : m k ∈ F) :
    (∑ x ∈ F with x ∈ gammaResPlus (m k - l k), a x * v (m k - l k - x)) -
        (∑ x ∈ F with x ∈ gammaResMinus (m k - l k), a x * v (m k - l k - x)) =
      a (m k) * v (l k) := by
  have hmem : m k ∈ F.filter (· ∈ gammaResPlus (m k - l k)) := Finset.mem_filter.mpr ⟨hm_mem,
    by rw [mem_gammaResPlus_iff, show m k - l k - m k = -l k by ring,
      dotZ_neg_right, hF.dotZ_m_l_self, neg_zero]⟩
  rw [Finset.sum_eq_single (m k) (fun x hx hne ↦ rfsTerm_gammaResPlus_m_sub_l_eq_zero_of_ne ha hv k
      (Finset.mem_filter.mp hx).2 hne) (fun hnot ↦ (hnot hmem).elim),
    Finset.sum_eq_zero (fun x hx ↦ rfsTerm_gammaResMinus_m_sub_l_eq_zero hv k x
      (Finset.mem_filter.mp hx).2), show m k - l k - m k = -l k by ring, hvsym (l k), sub_zero]

/-- Finite-support $\ell^2$ conservation identity for the resonant interaction sum. -/
theorem re_sum_conj_mul_rfs_eq_zero (F : Finset (Fin 2 → ℤ))
    (a : (Fin 2 → ℤ) → ℂ) (v : (Fin 2 → ℤ) → ℝ) (hv : ∀ z, v (-z) = v z) :
    (∑ n ∈ F, starRingEnd ℂ (a n) *
      ((∑ x ∈ F with x ∈ gammaResPlus n, a x * (v (n - x) : ℂ)) -
       (∑ x ∈ F with x ∈ gammaResMinus n, a x * (v (n - x) : ℂ)))).re = 0 := by
  let T : (Fin 2 → ℤ) → (Fin 2 → ℤ) → ℂ := fun n x ↦ starRingEnd ℂ (a n) * a x * (v (n - x) : ℂ)
  have hsum (P : (Fin 2 → ℤ) → (Fin 2 → ℤ) → Prop) [∀ n x, Decidable (P n x)] :
      (∑ n ∈ F, starRingEnd ℂ (a n) * ∑ x ∈ F with P n x, a x * (v (n - x) : ℂ)) =
        ∑ n ∈ F, ∑ x ∈ F, if P n x then T n x else 0 := Finset.sum_congr rfl fun n _ ↦ by
      rw [Finset.mul_sum, Finset.sum_filter]
      exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp [T, mul_assoc]
  have hswap : (∑ n ∈ F, ∑ x ∈ F, if x ∈ gammaResMinus n then T n x else 0) =
      ∑ n ∈ F, ∑ x ∈ F, if x ∈ gammaResPlus n then T x n else 0 := by
    rw [Finset.sum_comm]; exact Finset.sum_congr rfl fun x _ ↦
      Finset.sum_congr rfl fun n _ ↦ by simp only [mem_gammaResPlus_iff_mem_gammaResMinus]
  have hsplit : (∑ n ∈ F, starRingEnd ℂ (a n) *
        ((∑ x ∈ F with x ∈ gammaResPlus n, a x * (v (n - x) : ℂ)) -
         (∑ x ∈ F with x ∈ gammaResMinus n, a x * (v (n - x) : ℂ)))) =
      ∑ n ∈ F, ∑ x ∈ F, if x ∈ gammaResPlus n then T n x - T x n else 0 := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    rw [hsum (fun n x ↦ x ∈ gammaResPlus n), hsum (fun n x ↦ x ∈ gammaResMinus n),
      hswap, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ ↦ by
      rw [← Finset.sum_sub_distrib]; exact Finset.sum_congr rfl fun x _ ↦ by split_ifs <;> simp
  rw [hsplit, Complex.re_sum]
  refine Finset.sum_eq_zero fun n _ ↦ by
    rw [Complex.re_sum]; refine Finset.sum_eq_zero fun x _ ↦ ?_; split_ifs
    · have hconj : starRingEnd ℂ (T x n) = T n x := by
        simp only [T, map_mul, RingHomCompTriple.comp_apply, RingHom.id_apply, Complex.conj_ofReal]
        rw [show x - n = -(n - x) by ring, hv (n - x)]; ring
      rw [Complex.sub_re, ← hconj, Complex.conj_re, sub_self]
    · simp

/-! ### 5. Section 4.2 Active-Mode Localization (`finsetE`) -/

/-- Finite active-mode set
$E_k := \{m_k, m_k - l_k, m_{k+1}, m_{k+1} - l_{k+1}, m_{k+2}\}$. -/
def finsetE (m l : ℕ → Fin 2 → ℤ) (k : ℕ) : Finset (Fin 2 → ℤ) :=
  {m k, m k - l k, m (k + 1), m (k + 1) - l (k + 1), m (k + 2)}

/-- Defining equality for `finsetE`. -/
theorem finsetE_def (m l : ℕ → Fin 2 → ℤ) (k : ℕ) :
    finsetE m l k = {m k, m k - l k, m (k + 1), m (k + 1) - l (k + 1), m (k + 2)} := by rfl

/-- Membership characterization for `finsetE`. -/
@[simp, grind =] theorem mem_finsetE_iff {m l : ℕ → Fin 2 → ℤ} {k : ℕ} {x : Fin 2 → ℤ} :
    x ∈ finsetE m l k ↔
      x = m k ∨ x = m k - l k ∨ x = m (k + 1) ∨ x = m (k + 1) - l (k + 1) ∨ x = m (k + 2) := by
  rw [finsetE_def]; simp only [Finset.mem_insert, Finset.mem_singleton]

/-- Upper cardinality bound `(finsetE m l k).card ≤ 5`. -/
theorem card_finsetE_le (m l : ℕ → Fin 2 → ℤ) (k : ℕ) : (finsetE m l k).card ≤ 5 := by
  rw [finsetE_def]; iterate 4 refine (Finset.card_insert_le _ _).trans (Nat.succ_le_succ ?_)
  simp

/-- Exact cardinality `(finsetE m l k).card = 5` for any `IsResonantFamily`. -/
theorem card_finsetE_eq {m l : ℕ → Fin 2 → ℤ} [IsResonantFamily m l] (k : ℕ) :
    (finsetE m l k).card = 5 := by
  rw [finsetE_def]; have hm := IsResonantFamily.m_injective m l
  have hs := IsResonantFamily.m_sub_l_injective (m := m) (l := l)
  have hne := IsResonantFamily.m_ne_m_sub_l (m := m) (l := l)
  rw [Finset.card_insert_of_notMem (by simp [hne k k, hm.ne (by omega : k ≠ k + 1),
      hne k (k + 1), hm.ne (by omega : k ≠ k + 2)]),
    Finset.card_insert_of_notMem (by simp [(hne (k + 1) k).symm, hs.ne (by omega : k ≠ k + 1),
      (hne (k + 2) k).symm]),
    Finset.card_insert_of_notMem (by simp [hne (k + 1) (k + 1), hm.ne (by omega : k + 1 ≠ k + 2)]),
    Finset.card_insert_of_notMem (Finset.notMem_singleton.mpr (hne (k + 2) (k + 1)).symm),
    Finset.card_singleton]

/-- Exact equivalence converting `n - x = y ∨ n - x = -y` into `n = x + y ∨ n = x - y`. -/
theorem sub_mem_pair_neg_iff (n x y : Fin 2 → ℤ) :
    n - x = y ∨ n - x = -y ↔ n = x + y ∨ n = x - y := by
  constructor <;> rintro (h | h) <;> [exact Or.inl (by rw [← h]; ring);
    exact Or.inr (by rw [← neg_neg y, ← h]; ring);
    exact Or.inl (by rw [h]; ring); exact Or.inr (by rw [h]; ring)]

/-- Finset version of `sub_mem_pair_neg_iff`. -/
@[grind =] theorem sub_mem_pair_neg_finset_iff (n x y : Fin 2 → ℤ) :
    n - x ∈ ({y, -y} : Finset (Fin 2 → ℤ)) ↔ n ∈ ({x + y, x - y} : Finset (Fin 2 → ℤ)) := by
  simp only [Finset.mem_insert, Finset.mem_singleton]; exact sub_mem_pair_neg_iff n x y

/-- Active-mode support vanishing: when `a` vanishes outside `finsetE m l k` and `v` vanishes
outside `{l k, -l k}`, the product `a x * v (n - x)` vanishes unless `x ∈ finsetE m l k` and
`n ∈ ({x + l k, x - l k} : Finset (Fin 2 → ℤ))`. -/
theorem rfsTerm_eq_zero_of_notMem_finsetE {m l : ℕ → Fin 2 → ℤ}
    {R : Type*} [MulZeroClass R] {a v : (Fin 2 → ℤ) → R} {k : ℕ}
    (ha : ∀ x, x ∉ finsetE m l k → a x = 0)
    (hv : ∀ z, z ∉ ({l k, -l k} : Finset (Fin 2 → ℤ)) → v z = 0) {n x : Fin 2 → ℤ}
    (h : x ∉ finsetE m l k ∨ n ∉ ({x + l k, x - l k} : Finset (Fin 2 → ℤ))) :
    a x * v (n - x) = 0 := by
  rcases h with hx | hn <;> [rw [ha x hx, zero_mul];
    (rw [← sub_mem_pair_neg_finset_iff n x (l k)] at hn; rw [hv (n - x) hn, mul_zero])]

end Papers.arxiv_2305_15939
