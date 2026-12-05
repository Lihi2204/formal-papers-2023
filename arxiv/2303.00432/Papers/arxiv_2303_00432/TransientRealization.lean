module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Naqi Fan, Lijun Zhang, "Realization of the
   transient dynamics of dimension-varying control systems", arXiv:2303.00432,
   https://arxiv.org/abs/2303.00432. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_00432.ControllabilityAndTransform

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Pi
import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Matrix.ToLin

/-!
# Realization of Transient Dynamics of Dimension-Varying Control Systems on $\Omega$

Formalizes Section 4 (Definitions 11–12, Theorem 1, and Corollary 1) of Naqi Fan and Lijun Zhang,
*Realization of the transient dynamics of dimension-varying control systems* (`arXiv:2303.00432`).

## Main declarations

* Projected subspaces & dimension invariance (`Manuscript.tex:412-414`):
  `Papers.«arxiv-2303.00432».projectedSubspace`,
  `Papers.«arxiv-2303.00432».finrank_projectedSubspace`,
  `Papers.«arxiv-2303.00432».projectedControllabilitySubspace_eq_projectedSubspace`.
* **Definition 11** (`Manuscript.tex:415-419`):
  `Papers.«arxiv-2303.00432».liftVecToLcmLeft`,
  `Papers.«arxiv-2303.00432».liftVecToLcmRight`,
  `Papers.«arxiv-2303.00432».crossDimSubspaceSum`,
  `Papers.«arxiv-2303.00432».projectedSubspace_crossDimSubspaceSum`.
* Embedded mapping $\varphi_n$ & **Definition 12** (`Manuscript.tex:420-426`):
  `Papers.«arxiv-2303.00432».zeroPadMap`,
  `Papers.«arxiv-2303.00432».truncateMap`,
  `Papers.«arxiv-2303.00432».embeddedSubspace`,
  `Papers.«arxiv-2303.00432».projectedEmbeddedSubspace`,
  `Papers.«arxiv-2303.00432».IsEmbeddedDirectSum`,
  `Papers.«arxiv-2303.00432».IsProjectedEmbeddedDirectSum`,
  `Papers.«arxiv-2303.00432».isProjectedEmbeddedDirectSum_iff`.
* Zero-padded system $\Sigma_3$ (`\eqref{pie}`–`\eqref{qsystem1}`, `Manuscript.tex:441-462`) and
  Kalman block coordinate transformation (`\eqref{xsys}`, `\eqref{12}`, `Manuscript.tex:468-525`):
  `Papers.«arxiv-2303.00432».paddedA`,
  `Papers.«arxiv-2303.00432».paddedB`,
  `Papers.«arxiv-2303.00432».controllabilitySubspace_padded`,
  `Papers.«arxiv-2303.00432».sysTrajectory_padded_zeroPad`,
  `Papers.«arxiv-2303.00432».truncateMap_sysTrajectory_padded`,
  `Papers.«arxiv-2303.00432».exists_kalman_block_transform`.
* **Theorem 1** (`\label{T1}`, `Manuscript.tex:432-531`):
  `Papers.«arxiv-2303.00432».theorem1_transient_realization`,
  `Papers.«arxiv-2303.00432».theorem1_transient_realization_from_zeroPad`.
* **Corollary 1** (`\label{C1}`, `Manuscript.tex:533-539`):
  `Papers.«arxiv-2303.00432».IsTransientRealizableEuclidean`,
  `Papers.«arxiv-2303.00432».corollary1_euclidean_realization`,
  `Papers.«arxiv-2303.00432».corollary1_euclidean_realization_from_zeroPad`.
-/

public section

namespace Papers.arxiv_2303_00432

open Matrix CrossDimensional MeasureTheory
open scoped Matrix.Norms.L2Operator

/-! ### 1. Projected subspaces and dimension invariance -/

/-- Projected subspace $\bar{\mathcal{W}} = \{\bar{\omega} \mid \omega \in \mathcal{W}\} \le \Omega$
of a subspace $\mathcal{W} \le \mathbb{R}^n$ (`Manuscript.tex:412-414`). -/
noncomputable def projectedSubspace {n : ℕ+} (W : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ CrossDimQuotient :=
  Submodule.map (embedLinearMap n) W

/-- Membership in `projectedSubspace W`. -/
theorem mem_projectedSubspace_iff {n : ℕ+} (W : Submodule ℝ (Fin n → ℝ)) (z : CrossDimQuotient) :
    z ∈ projectedSubspace W ↔ ∃ x ∈ W, embed n x = z := Iff.rfl

/-- An embedded vector $\bar{x}$ lies in $\bar{\mathcal{W}}$ iff $x \in \mathcal{W}$. -/
theorem embed_mem_projectedSubspace_iff {n : ℕ+} (W : Submodule ℝ (Fin n → ℝ)) (x : Fin n → ℝ) :
    embed n x ∈ projectedSubspace W ↔ x ∈ W := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    rwa [← embed_injective n hyx]
  · intro hx
    exact ⟨x, hx, rfl⟩

/-- `projectedSubspace` is strictly order-preserving on submodules of $\mathbb{R}^n$. -/
theorem projectedSubspace_le_iff {n : ℕ+} (V W : Submodule ℝ (Fin n → ℝ)) :
    projectedSubspace V ≤ projectedSubspace W ↔ V ≤ W := by
  constructor
  · intro h x hx
    exact (embed_mem_projectedSubspace_iff W x).mp (h ⟨x, hx, rfl⟩)
  · intro h
    exact Submodule.map_mono h

/-- `projectedSubspace ⊤` equals `omegaSubmodule n` ($\bar{\mathbb{R}}^n$). -/
@[simp]
theorem projectedSubspace_top (n : ℕ+) :
    projectedSubspace (⊤ : Submodule ℝ (Fin n → ℝ)) = omegaSubmodule n := by
  ext z
  simp [mem_projectedSubspace_iff, mem_omegaSubmodule_iff]

/-- `projectedSubspace` preserves submodule suprema. -/
@[simp]
theorem projectedSubspace_sup {n : ℕ+} (V W : Submodule ℝ (Fin n → ℝ)) :
    projectedSubspace (V ⊔ W) = projectedSubspace V ⊔ projectedSubspace W :=
  Submodule.map_sup V W (embedLinearMap n)

/-- `projectedSubspace` preserves disjointness of submodules of $\mathbb{R}^n$. -/
theorem disjoint_projectedSubspace_iff {n : ℕ+} (V W : Submodule ℝ (Fin n → ℝ)) :
    Disjoint (projectedSubspace V) (projectedSubspace W) ↔ Disjoint V W := by
  rw [Submodule.disjoint_def, Submodule.disjoint_def]
  constructor
  · intro h x hxV hxW
    have hz : embed n x = 0 := h (embed n x) ⟨x, hxV, rfl⟩ ⟨x, hxW, rfl⟩
    have h0 : embed n (0 : Fin n → ℝ) = 0 := (embedLinearMap n).map_zero
    exact embed_injective n (hz.trans h0.symm)
  · intro h z hzV hzW
    rcases hzV with ⟨x, hxV, rfl⟩
    rcases hzW with ⟨y, hyW, hyx⟩
    have hxy : y = x := embed_injective n hyx
    rw [hxy] at hyW
    rw [h x hxV hyW]
    exact (embedLinearMap n).map_zero

/-- Dimension invariance (`Manuscript.tex:414`):
$\dim(\bar{\mathcal{W}}) = \dim(\mathcal{W})$ for every subspace $\mathcal{W} \le \mathbb{R}^n$. -/
theorem finrank_projectedSubspace {n : ℕ+} (W : Submodule ℝ (Fin n → ℝ)) :
    Module.finrank ℝ (projectedSubspace W) = Module.finrank ℝ W :=
  (Submodule.equivMapOfInjective (embedLinearMap n) (embedLinearMap_injective n) W).symm.finrank_eq

/-- `projectedControllabilitySubspace A B` coincides with
`projectedSubspace (controllabilitySubspace A B)`. -/
theorem projectedControllabilitySubspace_eq_projectedSubspace {r m : ℕ+}
    (A : Matrix (Fin r) (Fin r) ℝ) (B : Matrix (Fin r) (Fin m) ℝ) :
    projectedControllabilitySubspace A B = projectedSubspace (controllabilitySubspace A B) := by
  ext z
  rw [mem_projectedControllabilitySubspace_iff, mem_projectedSubspace_iff]

/-! ### 2. Definition 11: Cross-dimensional subspace sum $\mathcal{V}_m |\vec{+} \mathcal{V}_n$ -/

private lemma pnatLcm_eq_mul_left (m n : ℕ+) :
    (pnatLcm m n : ℕ) = (m : ℕ) * (pnatLcmDivLeft m n : ℕ) :=
  (Nat.mul_div_cancel' (Nat.dvd_lcm_left (m : ℕ) (n : ℕ))).symm

private lemma pnatLcm_eq_mul_right (m n : ℕ+) :
    (pnatLcm m n : ℕ) = (n : ℕ) * (pnatLcmDivRight m n : ℕ) :=
  (Nat.mul_div_cancel' (Nat.dvd_lcm_right (m : ℕ) (n : ℕ))).symm

/-- Linear lifting $x \mapsto x \otimes \mathbf{1}_{\mathrm{lcm}(m,n)/m}$ from $\mathbb{R}^m$ into
$\mathbb{R}^{\mathrm{lcm}(m, n)}$. -/
noncomputable def liftVecToLcmLeft (m n : ℕ+) :
    (Fin m → ℝ) →ₗ[ℝ] (Fin (pnatLcm m n) → ℝ) where
  toFun x i :=
    vecKronecker x (onesVec (pnatLcmDivLeft m n)) (Fin.cast (pnatLcm_eq_mul_left m n) i)
  map_add' x y := by
    ext i
    exact congrFun (vecKronecker_add_left x y (onesVec (pnatLcmDivLeft m n))) _
  map_smul' c x := by
    ext i
    exact congrFun (vecKronecker_smul_left c x (onesVec (pnatLcmDivLeft m n))) _

/-- Linear lifting $y \mapsto y \otimes \mathbf{1}_{\mathrm{lcm}(m,n)/n}$ from $\mathbb{R}^n$ into
$\mathbb{R}^{\mathrm{lcm}(m, n)}$. -/
noncomputable def liftVecToLcmRight (m n : ℕ+) :
    (Fin n → ℝ) →ₗ[ℝ] (Fin (pnatLcm m n) → ℝ) where
  toFun y i :=
    vecKronecker y (onesVec (pnatLcmDivRight m n)) (Fin.cast (pnatLcm_eq_mul_right m n) i)
  map_add' y₁ y₂ := by
    ext i
    exact congrFun (vecKronecker_add_left y₁ y₂ (onesVec (pnatLcmDivRight m n))) _
  map_smul' c y := by
    ext i
    exact congrFun (vecKronecker_smul_left c y (onesVec (pnatLcmDivRight m n))) _

/-- Entrywise formula for `liftVecToLcmLeft`. -/
@[simp, grind =]
theorem liftVecToLcmLeft_apply (m n : ℕ+) (x : Fin m → ℝ) (i : Fin (pnatLcm m n)) :
    liftVecToLcmLeft m n x i =
      vecKronecker x (onesVec (pnatLcmDivLeft m n))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_left (m : ℕ) (n : ℕ))).symm i) := by rfl

/-- Entrywise formula for `liftVecToLcmRight`. -/
@[simp, grind =]
theorem liftVecToLcmRight_apply (m n : ℕ+) (y : Fin n → ℝ) (i : Fin (pnatLcm m n)) :
    liftVecToLcmRight m n y i =
      vecKronecker y (onesVec (pnatLcmDivRight m n))
        (Fin.cast (Nat.mul_div_cancel' (Nat.dvd_lcm_right (m : ℕ) (n : ℕ))).symm i) := by rfl

/-- Embedding `liftVecToLcmLeft m n x` into $\Omega$ equals `embed m x`. -/
@[simp]
theorem embed_liftVecToLcmLeft (m n : ℕ+) (x : Fin m → ℝ) :
    embed (pnatLcm m n) (liftVecToLcmLeft m n x) = embed m x := by
  have hd : pnatLcm m n = m * pnatLcmDivLeft m n := PNat.eq (pnatLcm_eq_mul_left m n)
  have h1 := embed_def (pnatLcm m n) (liftVecToLcmLeft m n x)
  have h2 := embed_def (m * pnatLcmDivLeft m n) (vecKronecker x (onesVec (pnatLcmDivLeft m n)))
  rw [← embed_vecKronecker_onesVec m (pnatLcmDivLeft m n) x, h1, h2]
  congr 1
  exact crossDimVec_eq hd fun i ↦ rfl

/-- Embedding `liftVecToLcmRight m n y` into $\Omega$ equals `embed n y`. -/
@[simp]
theorem embed_liftVecToLcmRight (m n : ℕ+) (y : Fin n → ℝ) :
    embed (pnatLcm m n) (liftVecToLcmRight m n y) = embed n y := by
  have hd : pnatLcm m n = n * pnatLcmDivRight m n := PNat.eq (pnatLcm_eq_mul_right m n)
  have h1 := embed_def (pnatLcm m n) (liftVecToLcmRight m n y)
  have h2 := embed_def (n * pnatLcmDivRight m n) (vecKronecker y (onesVec (pnatLcmDivRight m n)))
  rw [← embed_vecKronecker_onesVec n (pnatLcmDivRight m n) y, h1, h2]
  congr 1
  exact crossDimVec_eq hd fun i ↦ rfl

/-- **Definition 11** (`Manuscript.tex:415-419`): Cross-dimensional sum
$\mathcal{V}_m |\vec{+} \mathcal{V}_n = \{x |\vec{+} y \mid x \in \mathcal{V}_m,
y \in \mathcal{V}_n\} \le \mathbb{R}^{\mathrm{lcm}(m, n)}$. -/
noncomputable def crossDimSubspaceSum {m n : ℕ+}
    (V : Submodule ℝ (Fin m → ℝ)) (W : Submodule ℝ (Fin n → ℝ)) :
    Submodule ℝ (Fin (pnatLcm m n) → ℝ) :=
  Submodule.map (liftVecToLcmLeft m n) V ⊔ Submodule.map (liftVecToLcmRight m n) W

/-- Membership characterization of `crossDimSubspaceSum V W`. -/
theorem mem_crossDimSubspaceSum_iff {m n : ℕ+}
    (V : Submodule ℝ (Fin m → ℝ)) (W : Submodule ℝ (Fin n → ℝ))
    (z : Fin (pnatLcm m n) → ℝ) :
    z ∈ crossDimSubspaceSum V W ↔
      ∃ x ∈ V, ∃ y ∈ W, liftVecToLcmLeft m n x + liftVecToLcmRight m n y = z := by
  simp only [crossDimSubspaceSum, Submodule.mem_sup, Submodule.mem_map]
  constructor
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨x, hx, y, hy, rfl⟩
  · rintro ⟨x, hx, y, hy, rfl⟩
    exact ⟨liftVecToLcmLeft m n x, ⟨x, hx, rfl⟩, liftVecToLcmRight m n y, ⟨y, hy, rfl⟩, rfl⟩

/-- **Definition 11 on $\Omega$** (`Manuscript.tex:418`):
The projection $\overline{\mathcal{V}_m |\vec{+} \mathcal{V}_n}$ into $\Omega$ coincides with the
submodule sum $\bar{\mathcal{V}}_m + \bar{\mathcal{V}}_n$ in $\Omega$. -/
theorem projectedSubspace_crossDimSubspaceSum {m n : ℕ+}
    (V : Submodule ℝ (Fin m → ℝ)) (W : Submodule ℝ (Fin n → ℝ)) :
    projectedSubspace (crossDimSubspaceSum V W) =
      projectedSubspace V ⊔ projectedSubspace W := by
  ext z
  rw [mem_projectedSubspace_iff, Submodule.mem_sup]
  constructor
  · rintro ⟨w, hw, rfl⟩
    rw [mem_crossDimSubspaceSum_iff] at hw
    rcases hw with ⟨x, hx, y, hy, rfl⟩
    refine ⟨embed m x, ⟨x, hx, rfl⟩, embed n y, ⟨y, hy, rfl⟩, ?_⟩
    rw [← embed_liftVecToLcmLeft m n x, ← embed_liftVecToLcmRight m n y]
    exact ((embedLinearMap (pnatLcm m n)).map_add _ _).symm
  · rintro ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
    refine ⟨liftVecToLcmLeft m n x + liftVecToLcmRight m n y, ?_, ?_⟩
    · exact (mem_crossDimSubspaceSum_iff V W _).mpr ⟨x, hx, y, hy, rfl⟩
    · change embedLinearMap (pnatLcm m n) (liftVecToLcmLeft m n x + liftVecToLcmRight m n y) = _
      rw [(embedLinearMap (pnatLcm m n)).map_add]
      change embed (pnatLcm m n) (liftVecToLcmLeft m n x) +
          embed (pnatLcm m n) (liftVecToLcmRight m n y) =
        embed m x + embed n y
      rw [embed_liftVecToLcmLeft, embed_liftVecToLcmRight]

/-! ### 3. Embedded mapping $\varphi_n$ and Definition 12 ($\vec{\oplus}$) -/

/-- Embedded mapping $\varphi_n : \mathbb{R}^m \to \mathbb{R}^n$ ($m \le n$) padding the last
$n - m$ entries with zeros (`Manuscript.tex:420-421`). -/
def zeroPadMap {m n : ℕ} (_h : m ≤ n) : (Fin m → ℝ) →ₗ[ℝ] (Fin n → ℝ) where
  toFun x i := if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0
  map_add' x y := by
    ext i
    dsimp
    split_ifs <;> simp
  map_smul' c x := by
    ext i
    dsimp
    split_ifs <;> simp

/-- Componentwise evaluation of `zeroPadMap`. -/
@[simp, grind =]
theorem zeroPadMap_apply {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) (i : Fin n) :
    zeroPadMap h x i = if hi : (i : ℕ) < m then x ⟨i, hi⟩ else 0 := by rfl

/-- Projection $\mathbb{R}^n \to \mathbb{R}^m$ ($m \le n$) retaining the leading $m$ entries. -/
def truncateMap {m n : ℕ} (h : m ≤ n) : (Fin n → ℝ) →ₗ[ℝ] (Fin m → ℝ) where
  toFun y i := y ⟨i, lt_of_lt_of_le i.isLt h⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Componentwise evaluation of `truncateMap`. -/
@[simp, grind =]
theorem truncateMap_apply {m n : ℕ} (h : m ≤ n) (y : Fin n → ℝ) (i : Fin m) :
    truncateMap h y i = y ⟨i, lt_of_lt_of_le i.isLt h⟩ := by rfl

/-- Truncating a zero-padded vector recovers the original vector. -/
@[simp, grind =]
theorem truncateMap_zeroPadMap {m n : ℕ} (h : m ≤ n) (x : Fin m → ℝ) :
    truncateMap h (zeroPadMap h x) = x := by
  ext i
  simp [i.isLt]

/-- The zero-padding map $\varphi_n : \mathbb{R}^m \to \mathbb{R}^n$ is injective. -/
theorem zeroPadMap_injective {m n : ℕ} (h : m ≤ n) :
    Function.Injective (zeroPadMap h) :=
  Function.LeftInverse.injective (truncateMap_zeroPadMap h)

/-- Embedded subspace $\mathcal{V}_n^m = \varphi_n(\mathcal{V}_m) \le \mathbb{R}^n$
(`Manuscript.tex:420`). -/
def embeddedSubspace {m n : ℕ} (h : m ≤ n) (V : Submodule ℝ (Fin m → ℝ)) :
    Submodule ℝ (Fin n → ℝ) :=
  Submodule.map (zeroPadMap h) V

/-- Membership characterization of `embeddedSubspace`. -/
@[simp]
theorem mem_embeddedSubspace_iff {m n : ℕ} (h : m ≤ n) (V : Submodule ℝ (Fin m → ℝ))
    (y : Fin n → ℝ) :
    y ∈ embeddedSubspace h V ↔ ∃ x ∈ V, zeroPadMap h x = y := by
  rfl

/-- Projected embedded subspace $\bar{\mathcal{V}}_n^m = \overline{\varphi_n(\mathcal{V}_m)}
\le \bar{\mathbb{R}}^n \le \Omega$ (`Manuscript.tex:425`). -/
noncomputable def projectedEmbeddedSubspace {m n : ℕ+} (h : (m : ℕ) ≤ n)
    (V : Submodule ℝ (Fin m → ℝ)) : Submodule ℝ CrossDimQuotient :=
  projectedSubspace (embeddedSubspace h V)

/-- Dimension of $\mathcal{V}_n^m$ equals $\dim(\mathcal{V}_m)$. -/
theorem finrank_embeddedSubspace {m n : ℕ} (h : m ≤ n) (V : Submodule ℝ (Fin m → ℝ)) :
    Module.finrank ℝ (embeddedSubspace h V) = Module.finrank ℝ V :=
  (Submodule.equivMapOfInjective (zeroPadMap h) (zeroPadMap_injective h) V).symm.finrank_eq

/-- **Definition 12 (Euclidean)** (`Manuscript.tex:422-424`):
$\mathcal{V}_m \vec{\oplus} \mathcal{W} = \mathbb{R}^n$ holds when the zero-padded subspace
$\mathcal{V}_n^m = \varphi_n(\mathcal{V}_m)$ and $\mathcal{W} \le \mathbb{R}^n$ form an internal
direct sum spanning $\mathbb{R}^n$, i.e. $\mathcal{V}_n^m \cap \mathcal{W} = \{0\}$ and
$\mathcal{V}_n^m + \mathcal{W} = \mathbb{R}^n$. -/
def IsEmbeddedDirectSum {m n : ℕ} (h : m ≤ n)
    (V : Submodule ℝ (Fin m → ℝ)) (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  IsCompl (embeddedSubspace h V) W

/-- Equivalence unfolding `IsEmbeddedDirectSum`. -/
theorem isEmbeddedDirectSum_iff {m n : ℕ} (h : m ≤ n)
    (V : Submodule ℝ (Fin m → ℝ)) (W : Submodule ℝ (Fin n → ℝ)) :
    IsEmbeddedDirectSum h V W ↔ IsCompl (embeddedSubspace h V) W :=
  Iff.rfl

/-- **Definition 12 (quotient space $\Omega$)** (`Manuscript.tex:425`, `\label{T1}`):
$\bar{\mathcal{V}}_m \vec{\oplus} \bar{\mathcal{W}} = \bar{\mathbb{R}}^n$ holds when
$\bar{\mathcal{V}}_n^m \cap \bar{\mathcal{W}} = \{0\}$ and
$\bar{\mathcal{V}}_n^m + \bar{\mathcal{W}} = \bar{\mathbb{R}}^n$ inside $\Omega$. -/
def IsProjectedEmbeddedDirectSum {m n : ℕ+} (h : (m : ℕ) ≤ n)
    (V : Submodule ℝ (Fin m → ℝ)) (W : Submodule ℝ (Fin n → ℝ)) : Prop :=
  Disjoint (projectedEmbeddedSubspace h V) (projectedSubspace W) ∧
    projectedEmbeddedSubspace h V ⊔ projectedSubspace W = omegaSubmodule n

/-- Exact equivalence between the quotient-space embedded direct sum
$\bar{\mathcal{V}}_m \vec{\oplus} \bar{\mathcal{W}} = \bar{\mathbb{R}}^n$ and the Euclidean
embedded direct sum $\mathcal{V}_m \vec{\oplus} \mathcal{W} = \mathbb{R}^n$. -/
theorem isProjectedEmbeddedDirectSum_iff {m n : ℕ+} (h : (m : ℕ) ≤ n)
    (V : Submodule ℝ (Fin m → ℝ)) (W : Submodule ℝ (Fin n → ℝ)) :
    IsProjectedEmbeddedDirectSum h V W ↔ IsEmbeddedDirectSum h V W := by
  unfold IsProjectedEmbeddedDirectSum IsEmbeddedDirectSum projectedEmbeddedSubspace
  rw [disjoint_projectedSubspace_iff, ← projectedSubspace_sup, ← projectedSubspace_top n]
  rw [isCompl_iff, codisjoint_iff]
  constructor
  · rintro ⟨hdisj, hsup⟩
    refine ⟨hdisj, le_antisymm le_top ?_⟩
    exact (projectedSubspace_le_iff ⊤ (embeddedSubspace h V ⊔ W)).mp hsup.ge
  · rintro ⟨hdisj, hsup⟩
    exact ⟨hdisj, by rw [hsup]⟩

/-! ### 4. Zero-padded system $\Sigma_3$ (`\eqref{pie}`) and Kalman block transformation -/

/-- State matrix $A_3 = \mathrm{diag}(A_1, 0_{q-p}) \in \mathbb{R}^{q \times q}$ of the
zero-padded system $\Sigma_3$ (`\eqref{pie}`, `Manuscript.tex:441-450`). -/
def paddedA {p q : ℕ} (_h : p ≤ q) (A₁ : Matrix (Fin p) (Fin p) ℝ) : Matrix (Fin q) (Fin q) ℝ :=
  Matrix.of fun i j ↦
    if hi : (i : ℕ) < p then
      if hj : (j : ℕ) < p then A₁ ⟨i, hi⟩ ⟨j, hj⟩ else 0
    else 0

/-- Input matrix $B_3 = \begin{bmatrix} B_1 \\ 0 \end{bmatrix} \in \mathbb{R}^{q \times r}$ of the
zero-padded system $\Sigma_3$ (`\eqref{pie}`, `Manuscript.tex:441-450`). -/
def paddedB {p q r : ℕ} (_h : p ≤ q) (B₁ : Matrix (Fin p) (Fin r) ℝ) : Matrix (Fin q) (Fin r) ℝ :=
  Matrix.of fun i j ↦ if hi : (i : ℕ) < p then B₁ ⟨i, hi⟩ j else 0

/-- Action of `paddedA h A₁` on any vector $w \in \mathbb{R}^q$ yields
$\varphi_q(A_1 \cdot \mathrm{trunc}(w))$. -/
theorem paddedA_mulVec {p q : ℕ} (h : p ≤ q) (A₁ : Matrix (Fin p) (Fin p) ℝ) (w : Fin q → ℝ) :
    paddedA h A₁ *ᵥ w = zeroPadMap h (A₁ *ᵥ truncateMap h w) := by
  ext i
  rw [Matrix.mulVec, dotProduct, zeroPadMap_apply]
  by_cases hi : (i : ℕ) < p
  · simp only [hi, ↓reduceDIte, Matrix.mulVec, dotProduct]
    have hsum :
        ∑ j : Fin q, paddedA h A₁ i j * w j =
          ∑ j : Fin q, if hj : (j : ℕ) < p then A₁ ⟨i, hi⟩ ⟨j, hj⟩ * w j else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      change (if hi' : (i : ℕ) < p then
        if hj : (j : ℕ) < p then A₁ ⟨i, hi'⟩ ⟨j, hj⟩ else 0 else 0) * w j = _
      simp only [hi, ↓reduceDIte]
      split_ifs <;> simp
    have hsum_f :
        (∑ j : Fin q, if hj : (j : ℕ) < p then A₁ ⟨i, hi⟩ ⟨j, hj⟩ * w j else 0) =
          ∑ j ∈ Finset.univ.filter (fun j : Fin q ↦ (j : ℕ) < p),
            if hj : (j : ℕ) < p then A₁ ⟨i, hi⟩ ⟨j, hj⟩ * w j else 0 :=
      (Finset.sum_filter_of_ne fun j _ hne ↦ by
        by_contra hlt
        exact hne (by simp [hlt])).symm
    rw [hsum, hsum_f]
    symm
    refine Finset.sum_bij
      (fun (j : Fin p) _ ↦ (⟨j, lt_of_lt_of_le j.isLt h⟩ : Fin q))
      (fun j _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, j.isLt⟩)
      (fun j₁ _ j₂ _ hEq ↦ Fin.ext (congrArg (Fin.val : Fin q → ℕ) hEq))
      (fun j hj ↦ ⟨⟨j, (Finset.mem_filter.mp hj).2⟩, Finset.mem_univ _, rfl⟩)
      (fun j _ ↦ by simp [truncateMap_apply, j.isLt])
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (if hi' : (i : ℕ) < p then
      if hj : (j : ℕ) < p then A₁ ⟨i, hi'⟩ ⟨j, hj⟩ else 0 else 0) * w j = 0
    simp only [hi, ↓reduceDIte, zero_mul]

/-- Simpler proof helper: `paddedA` preserves `zeroPadMap`. -/
theorem paddedA_mulVec_zeroPad {p q : ℕ} (h : p ≤ q) (A₁ : Matrix (Fin p) (Fin p) ℝ)
    (x : Fin p → ℝ) :
    paddedA h A₁ *ᵥ zeroPadMap h x = zeroPadMap h (A₁ *ᵥ x) := by
  rw [paddedA_mulVec, truncateMap_zeroPadMap]

/-- Action of `paddedB h B₁` on any input $u \in \mathbb{R}^r$ yields $\varphi_q(B_1 u)$. -/
theorem paddedB_mulVec {p q r : ℕ} (h : p ≤ q) (B₁ : Matrix (Fin p) (Fin r) ℝ) (u : Fin r → ℝ) :
    paddedB h B₁ *ᵥ u = zeroPadMap h (B₁ *ᵥ u) := by
  ext i
  rw [Matrix.mulVec, dotProduct, zeroPadMap_apply]
  by_cases hi : (i : ℕ) < p
  · simp only [hi, ↓reduceDIte, Matrix.mulVec, dotProduct]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    change (if hi' : (i : ℕ) < p then B₁ ⟨i, hi'⟩ j else 0) * u j = _
    simp only [hi, ↓reduceDIte]
  · simp only [hi, ↓reduceDIte]
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    change (if hi' : (i : ℕ) < p then B₁ ⟨i, hi'⟩ j else 0) * u j = 0
    simp only [hi, ↓reduceDIte, zero_mul]

/-- Matrix power identity $A_3^k B_3 = \mathrm{paddedB}(A_1^k B_1)$ for all $k \in \mathbb{N}$. -/
theorem paddedA_pow_mul_paddedB {p q r : ℕ} (h : p ≤ q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ) (k : ℕ) :
    (paddedA h A₁) ^ k * paddedB h B₁ = paddedB h (A₁ ^ k * B₁) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ', Matrix.mul_assoc, ih, pow_succ', Matrix.mul_assoc]
    ext i j
    have h1 : paddedA h A₁ *ᵥ (paddedB h (A₁ ^ k * B₁) *ᵥ Pi.single j 1) =
        zeroPadMap h (A₁ *ᵥ ((A₁ ^ k * B₁) *ᵥ Pi.single j 1)) := by
      rw [paddedB_mulVec, paddedA_mulVec_zeroPad]
    have h2 : paddedB h (A₁ * (A₁ ^ k * B₁)) *ᵥ Pi.single j 1 =
        zeroPadMap h ((A₁ * (A₁ ^ k * B₁)) *ᵥ Pi.single j 1) := paddedB_mulVec h _ _
    have h3 : (paddedA h A₁ * paddedB h (A₁ ^ k * B₁)) *ᵥ Pi.single j 1 =
        paddedB h (A₁ * (A₁ ^ k * B₁)) *ᵥ Pi.single j 1 := by
      rw [← mulVec_mulVec, h1, h2, mulVec_mulVec]
    simpa [Matrix.mulVec_single, mul_one] using congrFun h3 i

/-- **Controllable subspace of $\Sigma_3$** (`Manuscript.tex:449-462`):
The controllable subspace $\mathcal{C}_3$ of the zero-padded system `\eqref{pie}` is the exact
embedded subspace $\varphi_q(\mathcal{C}_1) \le \mathbb{R}^q$. -/
theorem controllabilitySubspace_padded {p q r : ℕ} (h : p ≤ q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ) :
    controllabilitySubspace (paddedA h A₁) (paddedB h B₁) =
      embeddedSubspace h (controllabilitySubspace A₁ B₁) := by
  rw [controllabilitySubspace_eq_reachableSubmodule, controllabilitySubspace_eq_reachableSubmodule,
    reachableSubmodule_def, reachableSubmodule_def, embeddedSubspace]
  apply le_antisymm
  · refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    change ((paddedA h A₁) ^ k * paddedB h B₁) *ᵥ u ∈ _
    rw [paddedA_pow_mul_paddedB, paddedB_mulVec]
    exact ⟨(A₁ ^ k * B₁) *ᵥ u,
      le_iSup (fun j : ℕ ↦ LinearMap.range ((A₁ ^ j * B₁).mulVecLin)) k ⟨u, rfl⟩, rfl⟩
  · rw [Submodule.map_le_iff_le_comap]
    refine iSup_le fun k ↦ ?_
    rintro _ ⟨u, rfl⟩
    rw [Submodule.mem_comap]
    change zeroPadMap h ((A₁ ^ k * B₁) *ᵥ u) ∈
      ⨆ j : ℕ, LinearMap.range (((paddedA h A₁) ^ j * paddedB h B₁).mulVecLin)
    rw [← paddedB_mulVec, ← paddedA_pow_mul_paddedB]
    exact le_iSup (fun j : ℕ ↦ LinearMap.range (((paddedA h A₁) ^ j * paddedB h B₁).mulVecLin)) k
      ⟨u, rfl⟩

/-- When $p < q$, the controllable subspace of $\Sigma_3$ has dimension strictly less than $q$
(`Manuscript.tex:462`). -/
theorem finrank_controllabilitySubspace_padded_lt {p q r : ℕ} (hpq : p < q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ) :
    Module.finrank ℝ (controllabilitySubspace (paddedA hpq.le A₁) (paddedB hpq.le B₁)) < q := by
  rw [controllabilitySubspace_padded, finrank_embeddedSubspace]
  have hle : Module.finrank ℝ (controllabilitySubspace A₁ B₁) ≤ p := by
    have h1 := Submodule.finrank_le (controllabilitySubspace A₁ B₁)
    simpa [Module.finrank_fin_fun] using h1
  exact lt_of_le_of_lt hle hpq

private lemma exp_smul_mul_exp_neg_smul {q : ℕ} (A : Matrix (Fin q) (Fin q) ℝ) (s : ℝ) :
    NormedSpace.exp (s • A) * NormedSpace.exp ((-s) • A) = 1 := by
  have hcomm : Commute (s • A) ((-s) • A) :=
    ((Commute.refl A).smul_left s).smul_right (-s)
  rw [← Matrix.exp_add_of_commute (s • A) ((-s) • A) hcomm, ← add_smul, add_neg_cancel,
    zero_smul, NormedSpace.exp_zero]

/-- Block-diagonal exponential action of `paddedA h A₁` on any $w \in \mathbb{R}^q$:
the leading $p$ coordinates evolve by $e^{s A_1}$ while the trailing $q - p$ coordinates remain
invariant. -/
theorem exp_smul_paddedA_mulVec {p q : ℕ} (h : p ≤ q) (A₁ : Matrix (Fin p) (Fin p) ℝ)
    (w : Fin q → ℝ) (s : ℝ) :
    NormedSpace.exp (s • paddedA h A₁) *ᵥ w =
      fun i : Fin q ↦
        if hi : (i : ℕ) < p then
          (NormedSpace.exp (s • A₁) *ᵥ truncateMap h w) ⟨i, hi⟩
        else w i := by
  let f : ℝ → Fin q → ℝ := fun t i ↦
    if hi : (i : ℕ) < p then (NormedSpace.exp (t • A₁) *ᵥ truncateMap h w) ⟨i, hi⟩ else w i
  have hf0 : f 0 = w := by
    ext i
    dsimp [f]
    split_ifs with hi
    · simp [truncateMap_apply]
    · rfl
  have hfderiv : ∀ t : ℝ, HasDerivAt f (paddedA h A₁ *ᵥ f t) t := by
    intro t
    have hpi : ContinuousLinearMap.toSpanSingleton ℝ (paddedA h A₁ *ᵥ f t) =
        ContinuousLinearMap.pi fun i ↦
          ContinuousLinearMap.toSpanSingleton ℝ ((paddedA h A₁ *ᵥ f t) i) := by
      ext c
      simp
    rw [hasDerivAt_iff_hasFDerivAt, hpi, hasFDerivAt_pi]
    intro i
    rw [← hasDerivAt_iff_hasFDerivAt, paddedA_mulVec, zeroPadMap_apply]
    by_cases hi : (i : ℕ) < p
    · have htr : truncateMap h (f t) = NormedSpace.exp (t • A₁) *ᵥ truncateMap h w := by
        ext j
        simp [f, truncateMap_apply, j.isLt]
      simp only [hi, ↓reduceDIte]
      rw [htr]
      have hcomp := (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin p ↦ ℝ)
        ⟨i, hi⟩).hasFDerivAt.comp_hasDerivAt t
        (hasDerivAt_exp_smul_mulVec A₁ (truncateMap h w) t)
      rw [← mulVec_mulVec] at hcomp
      simpa [f, hi, Function.comp_def] using hcomp
    · simp only [hi, ↓reduceDIte]
      simpa [f, hi] using hasDerivAt_const t (w i)
  have hfcont : Continuous f :=
    continuous_iff_continuousAt.mpr fun t ↦ (hfderiv t).continuousAt
  rcases le_total 0 s with hs | hs
  · have heq := eq_exp_smul_mulVec_of_hasDerivAt_zero hs hfcont.continuousOn
      (fun t _ ↦ hfderiv t) s ⟨hs, le_rfl⟩
    rw [sub_zero, hf0] at heq
    exact heq.symm
  · have heq := eq_exp_smul_mulVec_of_hasDerivAt_zero hs hfcont.continuousOn
      (fun t _ ↦ hfderiv t) 0 ⟨hs, le_rfl⟩
    rw [zero_sub, hf0] at heq
    have hmul := congrArg (NormedSpace.exp (s • paddedA h A₁) *ᵥ ·) heq
    rwa [mulVec_mulVec, exp_smul_mul_exp_neg_smul, one_mulVec] at hmul

/-- Leading $p$ coordinates of the padded trajectory $\Sigma_3$ coincide with the trajectory of
$\Sigma_1$ (`\eqref{pie}`, `Manuscript.tex:441-449`). -/
theorem truncateMap_sysTrajectory_padded {p q r : ℕ+} (h : (p : ℕ) ≤ q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (t₀ : ℝ) (w₀ : Fin q → ℝ) {u : ℝ → Fin r → ℝ} (hu : Continuous u) (t : ℝ) :
    truncateMap h (sysTrajectory (paddedA h A₁) (paddedB h B₁) t₀ w₀ u t) =
      sysTrajectory A₁ B₁ t₀ (truncateMap h w₀) u t := by
  have hExp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • paddedA h A₁)) :=
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_const (paddedA h A₁) s).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hBu : Continuous (fun s : ℝ ↦ paddedB h B₁ *ᵥ u s) :=
    ((paddedB h B₁).mulVecLin.continuous_of_finiteDimensional).comp hu
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • paddedA h A₁) *ᵥ (paddedB h B₁ *ᵥ u s))
      volume t₀ t := by
    refine Continuous.intervalIntegrable ?_ t₀ t
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦
      ∑ j : Fin q, NormedSpace.exp ((t - s) • paddedA h A₁) i j * (paddedB h B₁ *ᵥ u s) j
    fun_prop
  rw [sysTrajectory_def, sysTrajectory_def, (truncateMap h).map_add]
  congr 1
  · ext i
    rw [truncateMap_apply, exp_smul_paddedA_mulVec]
    simp [i.isLt]
  · change (truncateMap h).toContinuousLinearMap
      (∫ s in t₀..t, NormedSpace.exp ((t - s) • paddedA h A₁) *ᵥ (paddedB h B₁ *ᵥ u s)) = _
    rw [← (truncateMap h).toContinuousLinearMap.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i
    change (truncateMap h
      (NormedSpace.exp ((t - s) • paddedA h A₁) *ᵥ (paddedB h B₁ *ᵥ u s))) i = _
    rw [paddedB_mulVec, truncateMap_apply, exp_smul_paddedA_mulVec, truncateMap_zeroPadMap]
    simp [i.isLt]

/-- Starting from a zero-padded state $\varphi_q(x_0)$, the entire trajectory of $\Sigma_3$
remains in $\varphi_q(\mathbb{R}^p)$ and equals $\varphi_q(x(t))$. -/
theorem sysTrajectory_padded_zeroPad {p q r : ℕ+} (h : (p : ℕ) ≤ q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (t₀ : ℝ) (x₀ : Fin p → ℝ) {u : ℝ → Fin r → ℝ} (hu : Continuous u) (t : ℝ) :
    sysTrajectory (paddedA h A₁) (paddedB h B₁) t₀ (zeroPadMap h x₀) u t =
      zeroPadMap h (sysTrajectory A₁ B₁ t₀ x₀ u t) := by
  have hExp : Continuous (fun s : ℝ ↦ NormedSpace.exp ((t - s) • A₁)) :=
    (continuous_iff_continuousAt.mpr fun s ↦
      (hasDerivAt_exp_smul_const A₁ s).continuousAt).comp
      (continuous_const.sub continuous_id)
  have hBu : Continuous (fun s : ℝ ↦ B₁ *ᵥ u s) :=
    (B₁.mulVecLin.continuous_of_finiteDimensional).comp hu
  have hint : IntervalIntegrable
      (fun s ↦ NormedSpace.exp ((t - s) • A₁) *ᵥ (B₁ *ᵥ u s)) volume t₀ t := by
    refine Continuous.intervalIntegrable ?_ t₀ t
    refine continuous_pi fun i ↦ ?_
    change Continuous fun s ↦
      ∑ j : Fin p, NormedSpace.exp ((t - s) • A₁) i j * (B₁ *ᵥ u s) j
    fun_prop
  rw [sysTrajectory_def, sysTrajectory_def, (zeroPadMap h).map_add]
  congr 1
  · ext i
    rw [exp_smul_paddedA_mulVec, truncateMap_zeroPadMap, zeroPadMap_apply]
    by_cases hi : (i : ℕ) < p <;> simp [hi]
  · change _ = (zeroPadMap h).toContinuousLinearMap
      (∫ s in t₀..t, NormedSpace.exp ((t - s) • A₁) *ᵥ (B₁ *ᵥ u s))
    rw [← (zeroPadMap h).toContinuousLinearMap.intervalIntegral_comp_comm hint]
    refine intervalIntegral.integral_congr fun s _ ↦ ?_
    ext i
    rw [paddedB_mulVec, exp_smul_paddedA_mulVec, truncateMap_zeroPadMap]
    change (if hi : (i : ℕ) < p then _ else zeroPadMap h (B₁ *ᵥ u s) i) =
      zeroPadMap h (NormedSpace.exp ((t - s) • A₁) *ᵥ (B₁ *ᵥ u s)) i
    rw [zeroPadMap_apply, zeroPadMap_apply]
    by_cases hi : (i : ℕ) < p <;> simp [hi]

/-- **Kalman controllability block coordinate transformation** (`\eqref{xsys}`, `\eqref{12}`,
`Manuscript.tex:468-525`):
Given any direct-sum decomposition $\mathbb{R}^q = \mathcal{C}_3 \oplus \mathcal{C}_{2^*}$ with
$d = \dim(\mathcal{C}_3)$, there exists an invertible transformation $T \in GL_q(\mathbb{R})$
such that:
1. $T$ maps $\mathcal{C}_3$ into the leading $d$ coordinates and $\mathcal{C}_{2^*}$ into the
   trailing $q - d$ coordinates;
2. The transformed state matrix $T A_3 T^{-1}$ is block upper-triangular (vanishing in the
   bottom-left $(q - d) \times d$ block);
3. The transformed input matrix $T B_3$ vanishes in the bottom $q - d$ rows. -/
theorem exists_kalman_block_transform {q r : ℕ+}
    (A₃ : Matrix (Fin q) (Fin q) ℝ) (B₃ : Matrix (Fin q) (Fin r) ℝ)
    (C₂star : Submodule ℝ (Fin q → ℝ))
    (hcompl : IsCompl (controllabilitySubspace A₃ B₃) C₂star) :
    let d := Module.finrank ℝ (controllabilitySubspace A₃ B₃)
    ∃ T : Matrix (Fin q) (Fin q) ℝ, IsUnit T ∧
      (∀ v ∈ controllabilitySubspace A₃ B₃, ∀ i : Fin q, d ≤ (i : ℕ) → (T *ᵥ v) i = 0) ∧
      (∀ v ∈ C₂star, ∀ i : Fin q, (i : ℕ) < d → (T *ᵥ v) i = 0) ∧
      (∀ i j : Fin q, d ≤ (i : ℕ) → (j : ℕ) < d → (T * A₃ * T⁻¹) i j = 0) ∧
      (∀ i : Fin q, d ≤ (i : ℕ) → ∀ k : Fin r, (T * B₃) i k = 0) := by
  intro d
  set C₃ := controllabilitySubspace A₃ B₃
  have hsum : d + Module.finrank ℝ C₂star = (q : ℕ) := by
    have h := Submodule.finrank_add_eq_of_isCompl hcompl
    simpa [d, Module.finrank_fin_fun] using h
  let b₁ : Module.Basis (Fin d) ℝ C₃ := Module.finBasis ℝ C₃
  let b₂ : Module.Basis (Fin (Module.finrank ℝ C₂star)) ℝ C₂star := Module.finBasis ℝ C₂star
  let eProd : (C₃ × C₂star) ≃ₗ[ℝ] (Fin q → ℝ) := Submodule.prodEquivOfIsCompl C₃ C₂star hcompl
  let eCoords : (C₃ × C₂star) ≃ₗ[ℝ] (Fin d ⊕ Fin (Module.finrank ℝ C₂star) → ℝ) :=
    (b₁.equivFun.prodCongr b₂.equivFun).trans (LinearEquiv.sumArrowLequivProdArrow _ _ ℝ ℝ).symm
  let eFin : (Fin d ⊕ Fin (Module.finrank ℝ C₂star) → ℝ) ≃ₗ[ℝ] (Fin q → ℝ) :=
    LinearEquiv.funCongrLeft ℝ ℝ (finSumFinEquiv.trans (finCongr hsum)).symm
  let e : (Fin q → ℝ) ≃ₗ[ℝ] (Fin q → ℝ) := eProd.symm.trans (eCoords.trans eFin)
  let T : Matrix (Fin q) (Fin q) ℝ := LinearMap.toMatrix' e.toLinearMap
  have hT_mulVec : ∀ x : Fin q → ℝ, T *ᵥ x = e x := fun x ↦ by
    change Matrix.toLin' (LinearMap.toMatrix' e.toLinearMap) x = e x
    rw [Matrix.toLin'_toMatrix']
    rfl
  have hT_unit : IsUnit T := by
    let S : Matrix (Fin q) (Fin q) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
    refine isUnit_iff_exists.mpr ⟨S, ?_, ?_⟩
    · rw [← LinearMap.toMatrix'_comp]
      have hc : e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hc, LinearMap.toMatrix'_id]
    · rw [← LinearMap.toMatrix'_comp]
      have hc : e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id := by
        ext x; simp
      rw [hc, LinearMap.toMatrix'_id]
  have hC3_zero : ∀ v ∈ C₃, ∀ i : Fin q, d ≤ (i : ℕ) → (T *ᵥ v) i = 0 := by
    intro v hv i hi
    rw [hT_mulVec]
    have hpre : eProd.symm v = (⟨v, hv⟩, 0) := by
      apply eProd.injective
      rw [eProd.apply_symm_apply]
      change v = v + 0
      rw [add_zero]
    change eCoords (eProd.symm v) ((finSumFinEquiv.trans (finCongr hsum)).symm i) = 0
    rw [hpre]
    have hidx : (finSumFinEquiv.trans (finCongr hsum)).symm i =
        Sum.inr ⟨(i : ℕ) - d, by omega⟩ := by
      apply (finSumFinEquiv.trans (finCongr hsum)).injective
      ext
      simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_right,
        finCongr_apply, Fin.val_cast, Fin.val_natAdd]
      omega
    rw [hidx]
    simp [eCoords]
  have hC2_zero : ∀ v ∈ C₂star, ∀ i : Fin q, (i : ℕ) < d → (T *ᵥ v) i = 0 := by
    intro v hv i hi
    rw [hT_mulVec]
    have hpre : eProd.symm v = (0, ⟨v, hv⟩) := by
      apply eProd.injective
      rw [eProd.apply_symm_apply]
      change v = 0 + v
      rw [zero_add]
    change eCoords (eProd.symm v) ((finSumFinEquiv.trans (finCongr hsum)).symm i) = 0
    rw [hpre]
    have hidx : (finSumFinEquiv.trans (finCongr hsum)).symm i = Sum.inl ⟨(i : ℕ), hi⟩ := by
      apply (finSumFinEquiv.trans (finCongr hsum)).injective
      ext
      simp only [Equiv.apply_symm_apply, Equiv.trans_apply, finSumFinEquiv_apply_left,
        finCongr_apply, Fin.val_cast, Fin.val_castAdd]
    rw [hidx]
    simp [eCoords]
  have hTinv_mem : ∀ j : Fin q, (j : ℕ) < d → T⁻¹ *ᵥ Pi.single j 1 ∈ C₃ := by
    intro j hj
    have hTinv_eq : T⁻¹ *ᵥ Pi.single j 1 = e.symm (Pi.single j 1) := by
      apply e.injective
      rw [← hT_mulVec, e.apply_symm_apply, mulVec_mulVec,
        Matrix.mul_nonsing_inv T (Matrix.isUnit_iff_isUnit_det _ |>.mp hT_unit), one_mulVec]
    rw [hTinv_eq]
    have h2zero : (eCoords.symm (eFin.symm (Pi.single j 1))).2 = 0 := by
      apply b₂.equivFun.injective
      ext k
      simp only [map_zero, Pi.zero_apply]
      have hcoord : b₂.equivFun (eCoords.symm (eFin.symm (Pi.single j 1))).2 k =
          eCoords (eCoords.symm (eFin.symm (Pi.single j 1))) (Sum.inr k) := rfl
      rw [hcoord, eCoords.apply_symm_apply]
      change Pi.single (M := fun _ : Fin q ↦ ℝ) j (1 : ℝ)
        ((finSumFinEquiv.trans (finCongr hsum)) (Sum.inr k)) = 0
      rw [Pi.single_eq_of_ne]
      intro hEq
      have hval := congrArg Fin.val hEq
      simp only [Equiv.trans_apply, finSumFinEquiv_apply_right, finCongr_apply,
        Fin.val_cast, Fin.val_natAdd] at hval
      omega
    change eProd (eCoords.symm (eFin.symm (Pi.single j 1))) ∈ C₃
    have hval : eProd (eCoords.symm (eFin.symm (Pi.single j 1))) =
        ((eCoords.symm (eFin.symm (Pi.single j 1))).1 : Fin q → ℝ) +
          ((eCoords.symm (eFin.symm (Pi.single j 1))).2 : Fin q → ℝ) := rfl
    rw [hval, h2zero, ZeroMemClass.coe_zero, add_zero]
    exact (eCoords.symm (eFin.symm (Pi.single j 1))).1.2
  refine ⟨T, hT_unit, hC3_zero, hC2_zero, ?_, ?_⟩
  · intro i j hi hj
    have hv : A₃ *ᵥ (T⁻¹ *ᵥ Pi.single j 1) ∈ C₃ :=
      mulVec_mem_controllabilitySubspace A₃ B₃ (hTinv_mem j hj)
    have h0 := hC3_zero _ hv i hi
    rw [mulVec_mulVec, mulVec_mulVec] at h0
    simpa [Matrix.mulVec_single, mul_one, Matrix.mul_assoc] using h0
  · intro i hi k
    have hv : B₃ *ᵥ Pi.single k 1 ∈ C₃ :=
      mulVec_B_mem_controllabilitySubspace A₃ B₃ (Pi.single k 1)
    have h0 := hC3_zero _ hv i hi
    rw [mulVec_mulVec] at h0
    simpa [Matrix.mulVec_single, mul_one] using h0

/-! ### 5. Theorem 1 and Corollary 1: Realization of transient dynamics -/

/-- **Theorem 1** (`\label{T1}`, `Manuscript.tex:432-531`):
Consider the dimension-varying control system $\bar{\Sigma}_1 = (A_1, B_1)$ on $\bar{\mathbb{R}}^p$
and $\bar{\Sigma}_2 = (A_2, B_2)$ on $\bar{\mathbb{R}}^q$ with $p < q$, represented in the common
ambient space $\bar{\mathbb{R}}^q$ by the padded system $\bar{\Sigma}_3 = (\mathrm{paddedA}\ A_1,
\mathrm{paddedB}\ B_1)$ and $\bar{\Sigma}_2$ (`\eqref{pie}`–`\eqref{qsystem1}`).
If there exists a subspace $\mathcal{C}_{2^*} \le \mathcal{C}_2$ such that
$\bar{\mathcal{C}}_1 \vec{\oplus} \bar{\mathcal{C}}_{2^*} = \bar{\mathbb{R}}^q$, then for every
transient interval $[t_0, t_e]$ ($t_0 < t_e$), every starting state
$\bar{w}_0 \in \bar{\mathbb{R}}^q$, and every destination state $\bar{y}_e \in \bar{\mathbb{R}}^q$,
the transient dynamics from $\bar{w}_0$ to $\bar{y}_e$ is properly realized on $\Omega$. -/
theorem theorem1_transient_realization {p q r s : ℕ+} (hpq : (p : ℕ) < q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (hdirect : ∃ C₂star : Submodule ℝ (Fin q → ℝ),
      C₂star ≤ controllabilitySubspace A₂ B₂ ∧
      IsProjectedEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star)
    {t₀ tₑ : ℝ} (ht : t₀ < tₑ) (w₀ yₑ : Fin q → ℝ) :
    IsTransientRealizableOnQuotient
      (paddedA hpq.le A₁) (paddedB hpq.le B₁) A₂ B₂ t₀ tₑ w₀ yₑ := by
  rcases hdirect with ⟨C₂star, hC2le, hProj⟩
  have hCompl : IsEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star :=
    (isProjectedEmbeddedDirectSum_iff hpq.le _ _).mp hProj
  have hsup_top :
      controllabilitySubspace (paddedA hpq.le A₁) (paddedB hpq.le B₁) ⊔
        controllabilitySubspace A₂ B₂ = ⊤ := by
    rw [controllabilitySubspace_padded]
    exact le_antisymm le_top (hCompl.codisjoint.eq_top ▸ sup_le_sup_left hC2le _)
  let tₛ : ℝ := (t₀ + tₑ) / 2
  have ht₁ : t₀ < tₛ := by dsimp [tₛ]; linarith
  have ht₂ : tₛ < tₑ := by dsimp [tₛ]; linarith
  let d : Fin q → ℝ :=
    NormedSpace.exp ((-(tₑ - tₛ)) • A₂) *ᵥ yₑ -
      NormedSpace.exp ((tₛ - t₀) • paddedA hpq.le A₁) *ᵥ w₀
  have hd_mem : d ∈ controllabilitySubspace (paddedA hpq.le A₁) (paddedB hpq.le B₁) ⊔
      controllabilitySubspace A₂ B₂ := by
    rw [hsup_top]
    trivial
  rw [Submodule.mem_sup] at hd_mem
  rcases hd_mem with ⟨c₃, hc₃, c₂, hc₂, hsum⟩
  let wStar : Fin q → ℝ := NormedSpace.exp ((tₛ - t₀) • paddedA hpq.le A₁) *ᵥ w₀ + c₃
  rw [isTransientRealizableOnQuotient_iff_exists]
  refine ⟨tₛ, wStar, ht₁, ht₂, ?_, ?_⟩
  · rw [isQuotientSteerable_iff _ _ ht₁]
    have hdiff : wStar - NormedSpace.exp ((tₛ - t₀) • paddedA hpq.le A₁) *ᵥ w₀ = c₃ := by
      simp [wStar]
    rwa [hdiff]
  · rw [isQuotientSteerable_iff _ _ ht₂]
    have hwStar_eq : wStar = NormedSpace.exp ((-(tₑ - tₛ)) • A₂) *ᵥ yₑ - c₂ := by
      have h1 : c₃ = d - c₂ := eq_sub_of_add_eq hsum
      simp only [wStar, h1, d]
      abel
    have hdiff : yₑ - NormedSpace.exp ((tₑ - tₛ) • A₂) *ᵥ wStar =
        NormedSpace.exp ((tₑ - tₛ) • A₂) *ᵥ c₂ := by
      rw [hwStar_eq, mulVec_sub, mulVec_mulVec, exp_smul_mul_exp_neg_smul A₂ (tₑ - tₛ),
        one_mulVec, sub_sub_cancel]
    rw [hdiff]
    exact exp_smul_mulVec_mem_controllabilitySubspace A₂ B₂ (tₑ - tₛ) hc₂

/-- Specialization of **Theorem 1** (`\label{T1}`) to an initial state $x_0 \in \mathbb{R}^p$
of $\Sigma_1$ embedded via $\varphi_q(x_0) \in \mathbb{R}^q$. -/
theorem theorem1_transient_realization_from_zeroPad {p q r s : ℕ+} (hpq : (p : ℕ) < q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (hdirect : ∃ C₂star : Submodule ℝ (Fin q → ℝ),
      C₂star ≤ controllabilitySubspace A₂ B₂ ∧
      IsProjectedEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star)
    {t₀ tₑ : ℝ} (ht : t₀ < tₑ) (x₀ : Fin p → ℝ) (yₑ : Fin q → ℝ) :
    IsTransientRealizableOnQuotient
      (paddedA hpq.le A₁) (paddedB hpq.le B₁) A₂ B₂ t₀ tₑ (zeroPadMap hpq.le x₀) yₑ :=
  theorem1_transient_realization hpq A₁ B₁ A₂ B₂ hdirect ht (zeroPadMap hpq.le x₀) yₑ

/-- Euclidean-space transient realizability for the padded system `(A₃, B₃)` and target system
`(A₂, B₂)` on $[t_0, t_e]$ (`\label{C1}`, `Manuscript.tex:533-539`). -/
@[expose]
def IsTransientRealizableEuclidean {q r s : ℕ+}
    (A₃ : Matrix (Fin q) (Fin q) ℝ) (B₃ : Matrix (Fin q) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (t₀ tₑ : ℝ) (w₀ yₑ : Fin q → ℝ) : Prop :=
  ∃ (tₛ : ℝ) (wStar : Fin q → ℝ) (u₁ : ℝ → Fin r → ℝ) (u₂ : ℝ → Fin s → ℝ),
    t₀ < tₛ ∧ tₛ < tₑ ∧ Continuous u₁ ∧ Continuous u₂ ∧
    sysTrajectory A₃ B₃ t₀ w₀ u₁ tₛ = wStar ∧
    sysTrajectory A₂ B₂ tₛ wStar u₂ tₑ = yₑ

/-- **Corollary 1** (`\label{C1}`, `Manuscript.tex:533-539`):
Euclidean-space version of Theorem 1. If there exists $\mathcal{C}_{2^*} \le \mathcal{C}_2$ such
that $\mathcal{C}_1 \vec{\oplus} \mathcal{C}_{2^*} = \mathbb{R}^q$, then for every $t_0 < t_e$
and every $w_0, y_e \in \mathbb{R}^q$, the dimension transience between $\Sigma_1$ (via its
zero-padded representation $\Sigma_3$) and $\Sigma_2$ is properly realized in Euclidean space. -/
theorem corollary1_euclidean_realization {p q r s : ℕ+} (hpq : (p : ℕ) < q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (hdirect : ∃ C₂star : Submodule ℝ (Fin q → ℝ),
      C₂star ≤ controllabilitySubspace A₂ B₂ ∧
      IsEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star)
    {t₀ tₑ : ℝ} (ht : t₀ < tₑ) (w₀ yₑ : Fin q → ℝ) :
    IsTransientRealizableEuclidean
      (paddedA hpq.le A₁) (paddedB hpq.le B₁) A₂ B₂ t₀ tₑ w₀ yₑ := by
  have hProj : ∃ C₂star : Submodule ℝ (Fin q → ℝ),
      C₂star ≤ controllabilitySubspace A₂ B₂ ∧
      IsProjectedEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star := by
    rcases hdirect with ⟨C₂star, hle, hd⟩
    exact ⟨C₂star, hle, (isProjectedEmbeddedDirectSum_iff hpq.le _ _).mpr hd⟩
  have htr := theorem1_transient_realization hpq A₁ B₁ A₂ B₂ hProj ht w₀ yₑ
  rw [isTransientRealizableOnQuotient_iff_exists] at htr
  rcases htr with ⟨tₛ, wStar, ht₁, ht₂, hs₁, hs₂⟩
  rw [isQuotientSteerable_iff_exists] at hs₁ hs₂
  rcases hs₁ with ⟨u₁, hu₁, heq₁⟩
  rcases hs₂ with ⟨u₂, hu₂, heq₂⟩
  rw [projectingTrajectory_def] at heq₁ heq₂
  exact ⟨tₛ, wStar, u₁, u₂, ht₁, ht₂, hu₁, hu₂, embed_injective q heq₁, embed_injective q heq₂⟩

/-- Specialization of **Corollary 1** (`\label{C1}`) starting from $w_0 = \varphi_q(x_0)$, where
the leading $p$ coordinates on $[t_0, t_s]$ follow the $\Sigma_1$ trajectory from $x_0$ and the
entire padded state hands off continuously to $\Sigma_2$ at $t_s$ to reach $y_e$ at $t_e$. -/
theorem corollary1_euclidean_realization_from_zeroPad {p q r s : ℕ+} (hpq : (p : ℕ) < q)
    (A₁ : Matrix (Fin p) (Fin p) ℝ) (B₁ : Matrix (Fin p) (Fin r) ℝ)
    (A₂ : Matrix (Fin q) (Fin q) ℝ) (B₂ : Matrix (Fin q) (Fin s) ℝ)
    (hdirect : ∃ C₂star : Submodule ℝ (Fin q → ℝ),
      C₂star ≤ controllabilitySubspace A₂ B₂ ∧
      IsEmbeddedDirectSum hpq.le (controllabilitySubspace A₁ B₁) C₂star)
    {t₀ tₑ : ℝ} (ht : t₀ < tₑ) (x₀ : Fin p → ℝ) (yₑ : Fin q → ℝ) :
    ∃ (tₛ : ℝ) (u₁ : ℝ → Fin r → ℝ) (u₂ : ℝ → Fin s → ℝ),
      t₀ < tₛ ∧ tₛ < tₑ ∧ Continuous u₁ ∧ Continuous u₂ ∧
      sysTrajectory A₂ B₂ tₛ (zeroPadMap hpq.le (sysTrajectory A₁ B₁ t₀ x₀ u₁ tₛ)) u₂ tₑ =
        yₑ := by
  rcases corollary1_euclidean_realization hpq A₁ B₁ A₂ B₂ hdirect ht (zeroPadMap hpq.le x₀) yₑ with
    ⟨tₛ, wStar, u₁, u₂, ht₁, ht₂, hu₁, hu₂, h1, h2⟩
  rw [sysTrajectory_padded_zeroPad hpq.le A₁ B₁ t₀ x₀ hu₁ tₛ] at h1
  exact ⟨tₛ, u₁, u₂, ht₁, ht₂, hu₁, hu₂, h1 ▸ h2⟩

end Papers.arxiv_2303_00432
