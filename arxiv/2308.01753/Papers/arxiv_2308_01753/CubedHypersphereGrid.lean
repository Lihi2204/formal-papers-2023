module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Åsmund Hausken Sande, Johan S. Wind,
   "Minimal Convex Environmental Contours", arXiv:2308.01753, https://arxiv.org/abs/2308.01753.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_01753.Quadrature

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Cubed Hypersphere Grid and Hypercube Face Geometry

Formalization of the cubed hypersphere grid construction, face parameterization, subcube partition,
and dispersion bound $\sqrt{N - 1} / s$ from Section 8 of Sande and
Wind, *"Minimal Convex Environmental Contours"* (`arXiv:2308.01753`):

- **Cubed hypersphere grid**: `cubedGridCoord`, `cubedPoint`, `cubedSpherePt`,
  `cubedSphereWeight` (exact spherical-probability weight), and `cubedSphereWeightLiteral` (the
  literal formula written in the paper).
- **Dispersion bound**: `norm_inv_smul_sub_inv_smul_le` and `dispersion_cubedSphere_le`.
- **Hypercube faces and subcubes**: `cubeFaceMap`, `cubeFaceEmbedCLM`, `cubeFaceBox`,
  `cubeSubBox`, `volume_cubeSubBox`, disjointness, and null-complement decomposition.

## Main declarations

- `cubedGridCoord`, `cubedPoint`, `cubedSpherePt`, `cubedSphereWeight`,
  `cubedSphereWeightLiteral`, `norm_inv_smul_sub_inv_smul_le`, `dispersion_cubedSphere_le`.
- `cubeFaceMap`, `cubeFaceEmbedCLM`, `cubeFaceBox`, `cubeSubBox`, `volume_cubeSubBox`,
  `cubeFaceBox_sdiff_iUnion_cubeSubBox_null`
  (all in `Papers.arxiv_2308_01753`).

## Source correspondence

Compiled source `main.tex` (`arXiv:2308.01753`, Section 8):

- Grid points $U$, $v_i$, $V$, and quadrature $\{(V_i/\|V_i\|_2, w_i)\}$: `cubedGridCoord`,
  `cubedPoint`, `cubedSpherePt`, `cubedSphereWeight`, `cubedSphereWeightLiteral`.
- Dispersion bound in Proposition 8.1: `dispersion_cubedSphere_le`.
- Hypercube faces $F_i$ and subcubes $F_{ij}$: `cubeFaceMap`, `cubeFaceBox`, `cubeSubBox`,
  `volume_cubeSubBox`.

## Formalization notes

See `Papers/arxiv_2308_01753/CubedHypersphere.lean` (`exists_cubedHypersphere_literal_erratum`)
for the missing $|S^{N-1}|^{-1}$ normalization factor and wrong exponent on $\|V_i\|_2^{-1}$ in
`cubedSphereWeightLiteral`.
-/

public section

noncomputable section

open MeasureTheory Metric Set
open scoped InnerProductSpace ENNReal

namespace Papers.arxiv_2308_01753

/-! ### 1. Cubed Hypersphere Grid and Projection Dispersion -/

section Grid

/-- One-dimensional uniform grid point $(2j + 1 - s) / s \in [-1, 1]$ for $j \in \mathrm{Fin}\,s$
(corresponding to $(2i - s - 1)/s$ for $i = j + 1 \in \{1, \dots, s\}$). -/
def cubedGridCoord (s : ℕ) (j : Fin s) : ℝ :=
  (2 * (j : ℝ) + 1 - s) / s

/-- Definitional unfolding of `cubedGridCoord`. -/
theorem cubedGridCoord_def (s : ℕ) (j : Fin s) :
    cubedGridCoord s j = (2 * (j : ℝ) + 1 - s) / s := by
  rw [cubedGridCoord]

/-- Every cubed grid coordinate lies in $[-1, 1]$. -/
theorem abs_cubedGridCoord_le_one {s : ℕ} [NeZero s] (j : Fin s) :
    |cubedGridCoord s j| ≤ 1 := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hj0 : (0 : ℝ) ≤ j := Nat.cast_nonneg j.1
  have hj1 : (j : ℝ) + 1 ≤ s := by exact_mod_cast j.isLt
  rw [cubedGridCoord_def, abs_le]
  exact ⟨(le_div_iff₀ hs).mpr (by linarith), (div_le_one hs).mpr (by linarith)⟩

/-- The hypercube face midpoint in $\mathbb{R}^N$ indexed by face coordinate
$i \in \mathrm{Fin}\,N$, sign $b \in \mathrm{Bool}$ ($\pm 1$), and subcube tuple
$g : \mathrm{Fin}\,(N - 1) \to \mathrm{Fin}\,s$. -/
def cubedPoint {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool) (g : Fin (N - 1) → Fin s) :
    EuclideanSpace ℝ (Fin N) :=
  let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
  let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
  let coords : Fin ((N - 1) + 1) → ℝ :=
    Fin.insertNth (α := fun _ ↦ ℝ) i' (if b then (1 : ℝ) else -1) (fun j ↦ cubedGridCoord s (g j))
  WithLp.toLp 2 (fun k ↦ coords (Fin.cast hN.symm k))

/-- Definitional unfolding of `cubedPoint`. -/
theorem cubedPoint_def {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool) (g : Fin (N - 1) → Fin s) :
    cubedPoint i b g =
      WithLp.toLp 2 (fun k ↦
        Fin.insertNth (α := fun _ ↦ ℝ)
          (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i)
          (if b then (1 : ℝ) else -1) (fun j ↦ cubedGridCoord s (g j))
          (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm k)) := by
  rw [cubedPoint]

/-- The fixed face coordinate of `cubedPoint i b g` is $\pm 1$. -/
@[simp, grind =]
theorem cubedPoint_apply_self {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) :
    cubedPoint i b g i = if b then 1 else -1 := by
  rw [cubedPoint_def]
  change Fin.insertNth (α := fun _ ↦ ℝ)
      (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i)
      (if b then (1 : ℝ) else -1) (fun j ↦ cubedGridCoord s (g j))
      (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i) = if b then 1 else -1
  exact Fin.insertNth_apply_same _ _ _

/-- The remaining coordinates of `cubedPoint i b g` are the 1D grid points `cubedGridCoord`. -/
@[simp, grind =]
theorem cubedPoint_apply_succAbove {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) (j : Fin (N - 1)) :
    cubedPoint i b g (Fin.cast (Nat.sub_add_cancel (NeZero.pos N))
      ((Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j)) =
      cubedGridCoord s (g j) := by
  rw [cubedPoint_def]
  change Fin.insertNth (α := fun _ ↦ ℝ)
      (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i)
      (if b then (1 : ℝ) else -1) (fun l ↦ cubedGridCoord s (g l))
      (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm
        (Fin.cast (Nat.sub_add_cancel (NeZero.pos N))
          ((Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j))) =
    cubedGridCoord s (g j)
  have hcast :
      Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm
        (Fin.cast (Nat.sub_add_cancel (NeZero.pos N))
          ((Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j)) =
        (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j := by
    ext; rfl
  rw [hcast, Fin.insertNth_apply_succAbove]

/-- Every hypercube face midpoint has Euclidean norm at least $1$. -/
theorem cubedPoint_norm_ge_one {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) : 1 ≤ ‖cubedPoint i b g‖ := by
  have h1 : (1 : ℝ) ≤ |cubedPoint i b g i| := by
    rw [cubedPoint_apply_self]; split_ifs <;> norm_num
  exact h1.trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le (cubedPoint i b g) i)

/-- Every hypercube face midpoint is nonzero. -/
theorem cubedPoint_ne_zero {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) : cubedPoint i b g ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [cubedPoint_norm_ge_one (s := s) i b g])

/-- Radial projection of `cubedPoint i b g` onto the unit sphere $S^{N-1}$. -/
def cubedSpherePt {N s : ℕ} [NeZero N] (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) :
    sphere (0 : EuclideanSpace ℝ (Fin N)) 1 :=
  ⟨‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ • cubedPoint idx.1 idx.2.1 idx.2.2, by
    have hpos : 0 < ‖cubedPoint idx.1 idx.2.1 idx.2.2‖ := by
      linarith [cubedPoint_norm_ge_one (s := s) idx.1 idx.2.1 idx.2.2]
    rw [mem_sphere_zero_iff_norm, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hpos.le),
      inv_mul_cancel₀ hpos.ne']⟩

/-- Definitional unfolding of `cubedSpherePt`. -/
theorem cubedSpherePt_def {N s : ℕ} [NeZero N]
    (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) :
    (cubedSpherePt idx : EuclideanSpace ℝ (Fin N)) =
      ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ • cubedPoint idx.1 idx.2.1 idx.2.2 := by
  rw [cubedSpherePt]

/-- Coercion of `cubedSpherePt` to Euclidean space. -/
@[simp, grind =]
theorem cubedSpherePt_coe {N s : ℕ} [NeZero N]
    (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) :
    (cubedSpherePt idx : EuclideanSpace ℝ (Fin N)) =
      ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ • cubedPoint idx.1 idx.2.1 idx.2.2 := by
  rw [cubedSpherePt_def]

/-- Exact spherical-probability weight $|S^{N-1}|^{-1} \|V_i\|_2^{-N} (2/s)^{N-1}$ of the cubed
hypersphere quadrature. -/
def cubedSphereWeight {N s : ℕ} [NeZero N]
    (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) : ℝ :=
  (TauCeti.roundSphereVolume (N - 1))⁻¹ *
    ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ ^ N * ((2 : ℝ) / s) ^ (N - 1)

/-- Definitional unfolding of `cubedSphereWeight`. -/
theorem cubedSphereWeight_def {N s : ℕ} [NeZero N]
    (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) :
    cubedSphereWeight idx =
      (TauCeti.roundSphereVolume (N - 1))⁻¹ *
        ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ ^ N * ((2 : ℝ) / s) ^ (N - 1) := by
  rw [cubedSphereWeight]

/-- Every exact cubed hypersphere weight is nonnegative. -/
theorem cubedSphereWeight_nonneg {N s : ℕ} [NeZero N]
    (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) :
    0 ≤ cubedSphereWeight idx := by
  rw [cubedSphereWeight_def]
  have hvol : 0 ≤ (TauCeti.roundSphereVolume (N - 1))⁻¹ :=
    inv_nonneg.mpr (TauCeti.roundSphereVolume_pos (N - 1)).le
  positivity

/-- Literal weights from the paper ($w_i = \|V_i\|_2^{-1} (2/s)^{N-1}$, missing $|S^{N-1}|^{-1}$
and exponent $N$). -/
def cubedSphereWeightLiteral {N s : ℕ} [NeZero N]
    (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) : ℝ :=
  ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ * ((2 : ℝ) / s) ^ (N - 1)

/-- Definitional unfolding of `cubedSphereWeightLiteral`. -/
theorem cubedSphereWeightLiteral_def {N s : ℕ} [NeZero N]
    (idx : Fin N × Bool × (Fin (N - 1) → Fin s)) :
    cubedSphereWeightLiteral idx =
      ‖cubedPoint idx.1 idx.2.1 idx.2.2‖⁻¹ * ((2 : ℝ) / s) ^ (N - 1) := by
  rw [cubedSphereWeightLiteral]

/-- Radial projection onto the unit sphere is $1$-Lipschitz outside the open unit ball. -/
theorem norm_inv_smul_sub_inv_smul_le {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] {x y : E} (hx : 1 ≤ ‖x‖) (hy : 1 ≤ ‖y‖) :
    ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ≤ ‖x - y‖ := by
  have hx0 : 0 < ‖x‖ := by linarith
  have hy0 : 0 < ‖y‖ := by linarith
  have hnorm_sq : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 =
      2 - 2 * (‖x‖ * ‖y‖)⁻¹ * ⟪x, y⟫_ℝ := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hx0.le),
      Real.norm_of_nonneg (inv_nonneg.mpr hy0.le), inv_mul_cancel₀ hx0.ne',
      inv_mul_cancel₀ hy0.ne', real_inner_smul_left, real_inner_smul_right]
    ring_nf
  have hxy_sq : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 + ‖y‖ ^ 2 - 2 * ⟪x, y⟫_ℝ := by
    rw [norm_sub_sq_real]; ring
  have hdiff : ‖x - y‖ ^ 2 - (‖x‖ * ‖y‖) * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 =
      (‖x‖ - ‖y‖) ^ 2 := by
    rw [hnorm_sq, hxy_sq]
    field_simp
    ring
  have hge1 : 1 ≤ ‖x‖ * ‖y‖ := by nlinarith
  have hsq_le : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
    have h1 : (‖x‖ * ‖y‖) * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 ≤ ‖x - y‖ ^ 2 := by
      linarith [sq_nonneg (‖x‖ - ‖y‖)]
    have h2 : ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 ≤ (‖x‖ * ‖y‖) * ‖‖x‖⁻¹ • x - ‖y‖⁻¹ • y‖ ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) hge1
    exact h2.trans h1
  have habs := sq_le_sq.mp hsq_le
  rwa [abs_of_nonneg (norm_nonneg _), abs_of_nonneg (norm_nonneg _)] at habs

private lemma hypercube_face_projection_approx {N s : ℕ} [NeZero N] [NeZero s]
    (u : sphere (0 : EuclideanSpace ℝ (Fin N)) 1) :
    ∃ i : Fin N, ∃ b : Bool, ∃ g : Fin (N - 1) → Fin s, ∃ v : EuclideanSpace ℝ (Fin N),
      1 ≤ ‖v‖ ∧
      u.1 = ‖v‖⁻¹ • v ∧
      ‖v - cubedPoint i b g‖ ≤ Real.sqrt (N - 1) / s := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  let absFin : Fin N → ℝ := fun k ↦ |u.1 k|
  obtain ⟨i, _, hi_max⟩ :=
    Finset.exists_max_image (Finset.univ : Finset (Fin N)) absFin
      ⟨0, Finset.mem_univ (0 : Fin N)⟩
  have hui_pos : 0 < |u.1 i| := by
    by_contra hle
    have h0 : |u.1 i| = 0 := le_antisymm (not_lt.mp hle) (abs_nonneg _)
    have hall : ∀ k : Fin N, u.1 k = 0 := fun k ↦ abs_eq_zero.mp (le_antisymm
      ((hi_max k (Finset.mem_univ k)).trans_eq h0) (abs_nonneg _))
    exact ne_zero_of_mem_sphere one_ne_zero u (PiLp.ext hall)
  let c : ℝ := |u.1 i|
  let v : EuclideanSpace ℝ (Fin N) := c⁻¹ • u.1
  let b : Bool := decide (0 ≤ u.1 i)
  have hvi : v i = if b then 1 else -1 := by
    change (c⁻¹ • u.1) i = if b then 1 else -1
    rw [PiLp.smul_apply, smul_eq_mul]
    dsimp only [b, c]
    by_cases hsign : 0 ≤ u.1 i
    · rw [ite_eq_left_iff.mpr (fun h ↦ absurd (decide_eq_true hsign) h),
        abs_of_nonneg hsign, inv_mul_cancel₀ (by linarith [abs_of_nonneg hsign])]
    · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h (by simp [hsign])),
        abs_of_neg (lt_of_not_ge hsign), inv_neg, neg_mul,
        inv_mul_cancel₀ (lt_of_not_ge hsign).ne]
  have hv_le : ∀ k : Fin N, |v k| ≤ 1 := fun k ↦ by
    change |(c⁻¹ • u.1) k| ≤ 1
    rw [PiLp.smul_apply, smul_eq_mul, abs_mul]
    dsimp only [c]
    rw [abs_of_pos (inv_pos.mpr hui_pos)]
    calc |u.1 i|⁻¹ * |u.1 k|
        ≤ |u.1 i|⁻¹ * |u.1 i| :=
          mul_le_mul_of_nonneg_left (hi_max k (Finset.mem_univ k)) (inv_nonneg.mpr hui_pos.le)
      _ = 1 := inv_mul_cancel₀ hui_pos.ne'
  have hv_norm : 1 ≤ ‖v‖ := by
    have h1 : (1 : ℝ) ≤ |v i| := by rw [hvi]; split_ifs <;> norm_num
    exact h1.trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le v i)
  have huv : u.1 = ‖v‖⁻¹ • v := by
    have hnorm_v : ‖v‖ = c⁻¹ * ‖u.1‖ := by
      dsimp [v]; rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hui_pos.le)]
    rw [hnorm_v, norm_eq_of_mem_sphere u, mul_one,
      inv_inv, show v = c⁻¹ • u.1 from rfl, smul_smul, mul_inv_cancel₀ hui_pos.ne', one_smul]
  let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
  let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
  have hsub : ∀ t ∈ Icc (-1 : ℝ) 1, ∃ j : Fin s, |t - cubedGridCoord s j| ≤ 1 / s := by
    intro t ht
    let mNat : ℕ := min (s - 1) (Nat.floor ((s : ℝ) * (t + 1) / 2))
    have hm_lt : mNat < s :=
      Nat.lt_of_le_of_lt (min_le_left _ _) (Nat.sub_lt (NeZero.pos s) one_pos)
    refine ⟨⟨mNat, hm_lt⟩, ?_⟩
    rw [cubedGridCoord_def]
    have hq0 : 0 ≤ (s : ℝ) * (t + 1) / 2 := mul_nonneg (mul_nonneg (Nat.cast_nonneg s)
      (by linarith [ht.1])) (by norm_num)
    have hqs : (s : ℝ) * (t + 1) / 2 ≤ s := by
      have : (t + 1) / 2 ≤ 1 := by linarith [ht.2]
      calc (s : ℝ) * (t + 1) / 2 = s * ((t + 1) / 2) := by ring
        _ ≤ s * 1 := mul_le_mul_of_nonneg_left this (Nat.cast_nonneg s)
        _ = s := mul_one _
    have hdiff : t - (2 * (mNat : ℝ) + 1 - s) / s =
        (2 / s) * (((s : ℝ) * (t + 1) / 2 - mNat) - 1 / 2) := by
      field_simp; ring
    have hbox : (mNat : ℝ) ≤ (s : ℝ) * (t + 1) / 2 ∧
        (s : ℝ) * (t + 1) / 2 ≤ (mNat : ℝ) + 1 := by
      dsimp [mNat]
      by_cases hcap : Nat.floor ((s : ℝ) * (t + 1) / 2) ≤ s - 1
      · rw [min_eq_right hcap]
        exact ⟨Nat.floor_le hq0, (Nat.lt_floor_add_one _).le⟩
      · have hs1 : (s - 1 : ℕ) ≤ Nat.floor ((s : ℝ) * (t + 1) / 2) := le_of_not_ge hcap
        rw [min_eq_left hs1]
        have hs1_real : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub (NeZero.pos s), Nat.cast_one]
        rw [hs1_real]
        have hfl_ge : (s : ℝ) - 1 ≤ (s : ℝ) * (t + 1) / 2 := by
          have : ((s - 1 : ℕ) : ℝ) ≤ Nat.floor ((s : ℝ) * (t + 1) / 2) := by exact_mod_cast hs1
          rw [hs1_real] at this
          exact this.trans (Nat.floor_le hq0)
        exact ⟨hfl_ge, by linarith⟩
    change |t - (2 * (mNat : ℝ) + 1 - s) / s| ≤ 1 / s
    rw [hdiff, abs_mul, abs_of_pos (by positivity)]
    have habs : |(s : ℝ) * (t + 1) / 2 - mNat - 1 / 2| ≤ 1 / 2 := by
      rw [abs_le]; constructor <;> linarith [hbox.1, hbox.2]
    calc (2 / (s : ℝ)) * |(s : ℝ) * (t + 1) / 2 - mNat - 1 / 2|
        ≤ (2 / (s : ℝ)) * (1 / 2) := mul_le_mul_of_nonneg_left habs (by positivity)
      _ = 1 / s := by ring
  let g : Fin (N - 1) → Fin s := fun j ↦
    Classical.choose (hsub (v (Fin.cast hN (i'.succAbove j))) (by
      have := hv_le (Fin.cast hN (i'.succAbove j))
      exact abs_le.mp this))
  refine ⟨i, b, g, v, hv_norm, huv, ?_⟩
  have hg : ∀ j : Fin (N - 1),
      |v (Fin.cast hN (i'.succAbove j)) - cubedGridCoord s (g j)| ≤ 1 / s := fun j ↦
    Classical.choose_spec (hsub (v (Fin.cast hN (i'.succAbove j))) (abs_le.mp (hv_le _)))
  rw [EuclideanSpace.norm_eq]
  have hsq : ∑ k : Fin N, ‖(v - cubedPoint i b g) k‖ ^ 2 ≤ ((N - 1 : ℕ) : ℝ) * (1 / s) ^ 2 := by
    have hsplit : ∑ k : Fin N, ‖(v - cubedPoint i b g) k‖ ^ 2 =
        ∑ k : Fin ((N - 1) + 1), ‖(v - cubedPoint i b g) (Fin.cast hN k)‖ ^ 2 :=
      Fintype.sum_equiv (finCongr hN.symm) _ _ fun _ ↦ rfl
    rw [hsplit, Fin.sum_univ_succAbove _ i']
    have hself : ‖(v - cubedPoint i b g) (Fin.cast hN i')‖ ^ 2 = 0 := by
      have hk : Fin.cast hN i' = i := Fin.ext rfl
      rw [hk, PiLp.sub_apply, cubedPoint_apply_self, hvi, sub_self, norm_zero, zero_pow two_ne_zero]
    rw [hself, zero_add]
    calc ∑ j : Fin (N - 1), ‖(v - cubedPoint i b g) (Fin.cast hN (i'.succAbove j))‖ ^ 2
        ≤ ∑ _ : Fin (N - 1), (1 / (s : ℝ)) ^ 2 := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [PiLp.sub_apply, Real.norm_eq_abs, cubedPoint_apply_succAbove]
          exact pow_le_pow_left₀ (abs_nonneg _) (hg j) 2
      _ = ((N - 1 : ℕ) : ℝ) * (1 / s) ^ 2 := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hN_cast : ((N - 1 : ℕ) : ℝ) = (N : ℝ) - 1 := by
    rw [Nat.cast_sub (NeZero.pos N), Nat.cast_one]
  calc Real.sqrt (∑ k : Fin N, ‖(v - cubedPoint i b g) k‖ ^ 2)
      ≤ Real.sqrt (((N - 1 : ℕ) : ℝ) * (1 / s) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = Real.sqrt ((N - 1 : ℕ) : ℝ) * (1 / s) := by
        rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_sq (by positivity)]
    _ = Real.sqrt (N - 1) / s := by rw [hN_cast]; ring

/-- Dispersion of the cubed hypersphere grid with $s \ge 1$ subdivisions is at most
$\sqrt{N - 1} / s$. -/
theorem dispersion_cubedSphere_le (N s : ℕ) [NeZero N] [NeZero s] :
    dispersion (Set.range (cubedSpherePt (N := N) (s := s))) ≤ Real.sqrt (N - 1) / s := by
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  refine dispersion_le_of_forall_exists_norm_sub_le (by positivity) fun u ↦ ?_
  obtain ⟨i, b, g, v, hv_norm, huv, hv_dist⟩ := hypercube_face_projection_approx (N := N) (s := s) u
  refine ⟨cubedSpherePt (i, b, g), ⟨(i, b, g), rfl⟩, ?_⟩
  rw [cubedSpherePt_def, huv]
  exact (norm_inv_smul_sub_inv_smul_le hv_norm (cubedPoint_norm_ge_one i b g)).trans hv_dist

end Grid

/-! ### 2. Hypercube Face Embeddings and Subcube Partition -/

section FacesAndSubcubes

/-- Affine embedding of a coordinate hyperplane $(-1, 1)^{N - 1}$ onto the $(i, b)$ hypercube
face $\{x \in \mathbb{R}^N : x_i = \pm 1\}$. -/
def cubeFaceMap (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) : EuclideanSpace ℝ (Fin N) :=
  let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
  let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
  let coords : Fin ((N - 1) + 1) → ℝ :=
    Fin.insertNth (α := fun _ ↦ ℝ) i' (if b then (1 : ℝ) else -1) (fun j ↦ y j)
  WithLp.toLp 2 (fun k ↦ coords (Fin.cast hN.symm k))

/-- Definitional unfolding of `cubeFaceMap`. -/
theorem cubeFaceMap_def (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    cubeFaceMap N i b y =
      WithLp.toLp 2 (fun k ↦
        Fin.insertNth (α := fun _ ↦ ℝ)
          (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i)
          (if b then (1 : ℝ) else -1) (fun j ↦ y j)
          (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm k)) := by
  rw [cubeFaceMap]

/-- `cubedPoint` is the evaluation of `cubeFaceMap` at the subcube midpoint. -/
theorem cubedPoint_eq_cubeFaceMap {N s : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (g : Fin (N - 1) → Fin s) :
    cubedPoint i b g =
      cubeFaceMap N i b (WithLp.toLp 2 (fun j ↦ cubedGridCoord s (g j))) := by
  ext k
  rw [cubedPoint_def, cubeFaceMap_def]

/-- Linear isometric embedding of $\mathbb{R}^{N-1}$ as the $i$-th coordinate hyperplane
$\{x \in \mathbb{R}^N : x_i = 0\}$. -/
def cubeFaceEmbedCLM (N : ℕ) [NeZero N] (i : Fin N) :
    EuclideanSpace ℝ (Fin (N - 1)) →ₗᵢ[ℝ] EuclideanSpace ℝ (Fin N) where
  toFun y :=
    let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
    let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
    let coords : Fin ((N - 1) + 1) → ℝ :=
      Fin.insertNth (α := fun _ ↦ ℝ) i' (0 : ℝ) (fun j ↦ y j)
    WithLp.toLp 2 (fun k ↦ coords (Fin.cast hN.symm k))
  map_add' y₁ y₂ := by
    ext k
    simp only [PiLp.add_apply]
    let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
    let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
    rcases eq_or_ne (Fin.cast hN.symm k) i' with h | h
    · change Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y₁ j + y₂ j) (Fin.cast hN.symm k) =
        Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y₁ j) (Fin.cast hN.symm k) +
        Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y₂ j) (Fin.cast hN.symm k)
      rw [h, Fin.insertNth_apply_same, Fin.insertNth_apply_same, Fin.insertNth_apply_same, add_zero]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
      change Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y₁ j + y₂ j) (Fin.cast hN.symm k) =
        Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y₁ j) (Fin.cast hN.symm k) +
        Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y₂ j) (Fin.cast hN.symm k)
      rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
        Fin.insertNth_apply_succAbove]
  map_smul' r y := by
    ext k
    simp only [PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
    let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
    rcases eq_or_ne (Fin.cast hN.symm k) i' with h | h
    · change Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ r * y j) (Fin.cast hN.symm k) =
        r * Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y j) (Fin.cast hN.symm k)
      rw [h, Fin.insertNth_apply_same, Fin.insertNth_apply_same, mul_zero]
    · obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq h
      change Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ r * y j) (Fin.cast hN.symm k) =
        r * Fin.insertNth (α := fun _ ↦ ℝ) i' 0 (fun j ↦ y j) (Fin.cast hN.symm k)
      rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove]
  norm_map' y := by
    rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
    congr 1
    let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
    let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
    have heq : ∑ k : Fin N,
          ‖Fin.insertNth (α := fun _ ↦ ℝ) i' (0 : ℝ) (fun j ↦ y j) (Fin.cast hN.symm k)‖ ^ 2 =
        ∑ k : Fin ((N - 1) + 1),
          ‖Fin.insertNth (α := fun _ ↦ ℝ) i' (0 : ℝ) (fun j ↦ y j) k‖ ^ 2 :=
      Fintype.sum_equiv (finCongr hN.symm) _ _ fun _ ↦ rfl
    change ∑ k : Fin N,
          ‖Fin.insertNth (α := fun _ ↦ ℝ) i' (0 : ℝ) (fun j ↦ y j) (Fin.cast hN.symm k)‖ ^ 2 =
        ∑ j : Fin (N - 1), ‖y j‖ ^ 2
    rw [heq, Fin.sum_univ_succAbove _ i', Fin.insertNth_apply_same, norm_zero,
      zero_pow two_ne_zero, zero_add]
    simp_rw [Fin.insertNth_apply_succAbove]

/-- Decomposition of `cubeFaceMap N i b y` as a normal vector plus the isometric embedding
`cubeFaceEmbedCLM N i y`. -/
theorem cubeFaceMap_eq (N : ℕ) [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    cubeFaceMap N i b y = (if b then (1 : ℝ) else -1) • EuclideanSpace.single i 1 +
      cubeFaceEmbedCLM N i y := by
  ext k
  let hN : (N - 1) + 1 = N := Nat.sub_add_cancel (NeZero.pos N)
  let i' : Fin ((N - 1) + 1) := Fin.cast hN.symm i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  dsimp [cubeFaceMap, cubeFaceEmbedCLM]
  rcases eq_or_ne k i with rfl | hki
  · have hk : Fin.cast hN.symm k = i' := rfl
    rw [hk, Fin.insertNth_apply_same, Fin.insertNth_apply_same,
      ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), mul_one, add_zero]
  · have hk : Fin.cast hN.symm k ≠ i' :=
      fun h ↦ hki (Fin.ext (by simpa [i'] using congrArg Fin.val h))
    obtain ⟨j, hj⟩ := Fin.exists_succAbove_eq hk
    rw [← hj, Fin.insertNth_apply_succAbove, Fin.insertNth_apply_succAbove,
      ite_eq_right_iff.mpr (fun h ↦ absurd h hki)]
    ring

/-- The fixed face coordinate of `cubeFaceMap N i b y` is $\pm 1$. -/
@[simp, grind =]
theorem cubeFaceMap_apply_self {N : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    cubeFaceMap N i b y i = if b then 1 else -1 := by
  rw [cubeFaceMap_eq, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.single_apply]
  simp only [↓reduceIte, mul_one]
  have h0 : cubeFaceEmbedCLM N i y i = 0 := by
    dsimp [cubeFaceEmbedCLM]; exact Fin.insertNth_apply_same _ _ _
  rw [h0, add_zero]

/-- The remaining coordinates of `cubeFaceMap N i b y` recover `y`. -/
@[simp, grind =]
theorem cubeFaceMap_apply_succAbove {N : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) (j : Fin (N - 1)) :
    cubeFaceMap N i b y (Fin.cast (Nat.sub_add_cancel (NeZero.pos N))
      ((Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j)) = y j := by
  rw [cubeFaceMap_def]
  change Fin.insertNth (α := fun _ ↦ ℝ)
      (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i)
      (if b then (1 : ℝ) else -1) (fun l ↦ y l)
      (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm
        (Fin.cast (Nat.sub_add_cancel (NeZero.pos N))
          ((Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j))) = y j
  have hcast :
      Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm
        (Fin.cast (Nat.sub_add_cancel (NeZero.pos N))
          ((Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j)) =
        (Fin.cast (Nat.sub_add_cancel (NeZero.pos N)).symm i).succAbove j := by
    ext; rfl
  rw [hcast, Fin.insertNth_apply_succAbove]

/-- Every point on a hypercube face has norm at least $1$. -/
theorem cubeFaceMap_norm_ge_one {N : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) : 1 ≤ ‖cubeFaceMap N i b y‖ := by
  have h1 : (1 : ℝ) ≤ |cubeFaceMap N i b y i| := by
    rw [cubeFaceMap_apply_self]; split_ifs <;> norm_num
  exact h1.trans (Real.norm_eq_abs _ ▸ PiLp.norm_apply_le _ i)

/-- Every point on a hypercube face is nonzero. -/
theorem cubeFaceMap_ne_zero {N : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) : cubeFaceMap N i b y ≠ 0 :=
  norm_ne_zero_iff.mp (by linarith [cubeFaceMap_norm_ge_one i b y])

private lemma cubeFaceEmbedCLM_inner_self {N : ℕ} [NeZero N] (i : Fin N)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    ⟪cubeFaceEmbedCLM N i y, EuclideanSpace.single i (1 : ℝ)⟫_ℝ = 0 := by
  rw [EuclideanSpace.inner_single_right, conj_trivial, one_mul]
  dsimp [cubeFaceEmbedCLM]; exact Fin.insertNth_apply_same _ _ _

/-- Pythagorean identity $\|F_{i,b}(y)\|^2 = 1 + \|y\|^2$. -/
theorem cubeFaceMap_norm_sq {N : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (y : EuclideanSpace ℝ (Fin (N - 1))) :
    ‖cubeFaceMap N i b y‖ ^ 2 = 1 + ‖y‖ ^ 2 := by
  rw [cubeFaceMap_eq, norm_add_sq_real]
  have h1 : ‖(if b then (1 : ℝ) else -1) • EuclideanSpace.single i (1 : ℝ)‖ ^ 2 = 1 := by
    rw [norm_smul, PiLp.norm_single, Real.norm_eq_abs, Real.norm_of_nonneg zero_le_one, mul_one]
    split_ifs <;> norm_num
  have h2 : ⟪(if b then (1 : ℝ) else -1) • EuclideanSpace.single i (1 : ℝ),
      cubeFaceEmbedCLM N i y⟫_ℝ = 0 := by
    rw [real_inner_smul_left, real_inner_comm, cubeFaceEmbedCLM_inner_self, mul_zero]
  rw [h1, (cubeFaceEmbedCLM N i).norm_map, h2]
  ring

/-- Inner product of `cubeFaceMap N i b y` with `cubeFaceEmbedCLM N i z` equals `⟪y, z⟫`. -/
theorem cubeFaceMap_inner_cubeFaceEmbedCLM {N : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (y z : EuclideanSpace ℝ (Fin (N - 1))) :
    ⟪cubeFaceMap N i b y, cubeFaceEmbedCLM N i z⟫_ℝ = ⟪y, z⟫_ℝ := by
  have h0 : ⟪EuclideanSpace.single i (1 : ℝ), cubeFaceEmbedCLM N i z⟫_ℝ = 0 := by
    rw [real_inner_comm]; exact cubeFaceEmbedCLM_inner_self i z
  rw [cubeFaceMap_eq, inner_add_left, real_inner_smul_left, h0, mul_zero,
    zero_add, (cubeFaceEmbedCLM N i).inner_map_map]

/-- Difference of two points on the same hypercube face is isometric to `y₁ - y₂`. -/
theorem cubeFaceMap_sub_eq {N : ℕ} [NeZero N] (i : Fin N) (b : Bool)
    (y₁ y₂ : EuclideanSpace ℝ (Fin (N - 1))) :
    cubeFaceMap N i b y₁ - cubeFaceMap N i b y₂ = cubeFaceEmbedCLM N i (y₁ - y₂) := by
  rw [cubeFaceMap_eq, cubeFaceMap_eq, add_sub_add_left_eq_sub, map_sub]

/-- Open parameter box $(-1, 1)^{N - 1}$ for a hypercube face. -/
def cubeFaceBox (N : ℕ) : Set (EuclideanSpace ℝ (Fin (N - 1))) :=
  {y | ∀ j, y j ∈ Ioo (-1 : ℝ) 1}

/-- Definitional unfolding of `cubeFaceBox`. -/
theorem cubeFaceBox_def (N : ℕ) :
    cubeFaceBox N = {y : EuclideanSpace ℝ (Fin (N - 1)) | ∀ j, y j ∈ Ioo (-1 : ℝ) 1} := by
  rw [cubeFaceBox]

/-- Membership criterion for `cubeFaceBox`. -/
@[simp, grind =]
theorem mem_cubeFaceBox {N : ℕ} {y : EuclideanSpace ℝ (Fin (N - 1))} :
    y ∈ cubeFaceBox N ↔ ∀ j, y j ∈ Ioo (-1 : ℝ) 1 := Iff.rfl

/-- `cubeFaceBox N` is measurable. -/
theorem measurableSet_cubeFaceBox (N : ℕ) : MeasurableSet (cubeFaceBox N) := by
  have heq : cubeFaceBox N = ⋂ j : Fin (N - 1),
      (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ y j) ⁻¹' Ioo (-1 : ℝ) 1 := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ j).measurable

/-- Open subcube centered at the grid tuple `g` with side length $2 / s$. -/
def cubeSubBox {N s : ℕ} (g : Fin (N - 1) → Fin s) :
    Set (EuclideanSpace ℝ (Fin (N - 1))) :=
  {y | ∀ j, y j ∈ Ioo (cubedGridCoord s (g j) - 1 / s) (cubedGridCoord s (g j) + 1 / s)}

/-- Definitional unfolding of `cubeSubBox`. -/
theorem cubeSubBox_def {N s : ℕ} (g : Fin (N - 1) → Fin s) :
    cubeSubBox (N := N) g =
      {y : EuclideanSpace ℝ (Fin (N - 1)) |
        ∀ j, y j ∈ Ioo (cubedGridCoord s (g j) - 1 / s) (cubedGridCoord s (g j) + 1 / s)} := by
  rw [cubeSubBox]

/-- Membership criterion for `cubeSubBox`. -/
@[simp, grind =]
theorem mem_cubeSubBox {N s : ℕ} {g : Fin (N - 1) → Fin s}
    {y : EuclideanSpace ℝ (Fin (N - 1))} :
    y ∈ cubeSubBox (N := N) g ↔
      ∀ j, y j ∈ Ioo (cubedGridCoord s (g j) - 1 / s) (cubedGridCoord s (g j) + 1 / s) := Iff.rfl

/-- Each open subcube `cubeSubBox g` is measurable. -/
theorem measurableSet_cubeSubBox {N s : ℕ} (g : Fin (N - 1) → Fin s) :
    MeasurableSet (cubeSubBox (N := N) g) := by
  have heq : cubeSubBox (N := N) g =
      ⋂ j : Fin (N - 1), (fun y : EuclideanSpace ℝ (Fin (N - 1)) ↦ y j) ⁻¹'
        Ioo (cubedGridCoord s (g j) - 1 / s) (cubedGridCoord s (g j) + 1 / s) := by
    ext y; simp
  rw [heq]
  exact MeasurableSet.iInter fun j ↦
    measurableSet_Ioo.preimage (PiLp.continuous_apply 2 _ j).measurable

/-- Lebesgue volume of each open subcube `cubeSubBox g` is $(2 / s)^{N - 1}$. -/
theorem volume_cubeSubBox {N s : ℕ} (g : Fin (N - 1) → Fin s) :
    (volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))) (cubeSubBox (N := N) g) =
      ENNReal.ofReal (((2 : ℝ) / s) ^ (N - 1)) := by
  let e : EuclideanSpace ℝ (Fin (N - 1)) → Fin (N - 1) → ℝ := WithLp.ofLp
  have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin (N - 1))
  let a : Fin (N - 1) → ℝ := fun j ↦ cubedGridCoord s (g j) - 1 / s
  let b : Fin (N - 1) → ℝ := fun j ↦ cubedGridCoord s (g j) + 1 / s
  let S : Set (Fin (N - 1) → ℝ) := Set.univ.pi fun j ↦ Ioo (a j) (b j)
  have hpre : cubeSubBox (N := N) g = e ⁻¹' S := by
    ext y; simp [e, S, a, b]
  have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
  rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, show S = Set.univ.pi fun j ↦
    Ioo (a j) (b j) from rfl, Real.volume_pi_Ioo]
  have hdiff : ∀ j : Fin (N - 1), ENNReal.ofReal (b j - a j) = ENNReal.ofReal (2 / s) :=
    fun j ↦ by dsimp [a, b]; congr 1; ring
  simp_rw [hdiff, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 / s)]

/-- Every subcube is contained in `cubeFaceBox N`. -/
theorem cubeSubBox_subset_cubeFaceBox {N s : ℕ} [NeZero s] (g : Fin (N - 1) → Fin s) :
    cubeSubBox (N := N) g ⊆ cubeFaceBox N := by
  intro y hy j
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have hj0 : (0 : ℝ) ≤ (g j).1 := Nat.cast_nonneg _
  have hj1 : ((g j).1 : ℝ) + 1 ≤ s := by exact_mod_cast (g j).isLt
  have hyj := mem_cubeSubBox.mp hy j
  rw [cubedGridCoord_def] at hyj
  have hlo : -1 ≤ (2 * ((g j).1 : ℝ) + 1 - s) / s - 1 / s := by
    have h1 : (2 * ((g j).1 : ℝ) + 1 - s) / s - 1 / s = 2 * ((g j).1 : ℝ) / s - 1 := by
      field_simp; ring
    rw [h1]
    have : 0 ≤ 2 * ((g j).1 : ℝ) / s := by positivity
    linarith
  have hhi : (2 * ((g j).1 : ℝ) + 1 - s) / s + 1 / s ≤ 1 := by
    have : (2 * ((g j).1 : ℝ) + 1 - s) / s + 1 / s = 2 * ((g j).1 + 1) / s - 1 := by
      field_simp; ring
    rw [this]
    have : 2 * (((g j).1 : ℝ) + 1) / s ≤ 2 := by
      rw [div_le_iff₀ hs]; linarith
    linarith
  exact ⟨lt_of_le_of_lt hlo hyj.1, lt_of_lt_of_le hyj.2 hhi⟩

/-- Distinct subcubes `cubeSubBox g₁` and `cubeSubBox g₂` are pairwise disjoint. -/
theorem pairwiseDisjoint_cubeSubBox {N s : ℕ} [NeZero s] :
    Pairwise (fun g₁ g₂ : Fin (N - 1) → Fin s ↦
      Disjoint (cubeSubBox (N := N) g₁) (cubeSubBox (N := N) g₂)) := by
  intro g₁ g₂ hne
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  have hdiff : ∃ j, g₁ j ≠ g₂ j := by
    by_contra h; push Not at h; exact hne (funext h)
  obtain ⟨j, hj⟩ := hdiff
  have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
  have h1 := mem_cubeSubBox.mp hy₁ j
  have h2 := mem_cubeSubBox.mp hy₂ j
  rw [cubedGridCoord_def] at h1 h2
  rcases Nat.lt_or_gt_of_ne (Fin.val_ne_of_ne hj) with hlt | hgt
  · have hstep : ((g₁ j).1 : ℝ) + 1 ≤ (g₂ j).1 := by exact_mod_cast hlt
    have hhi : (2 * ((g₁ j).1 : ℝ) + 1 - s) / s + 1 / s ≤
        (2 * ((g₂ j).1 : ℝ) + 1 - s) / s - 1 / s := by
      rw [← add_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    linarith [h1.2, h2.1]
  · have hstep : ((g₂ j).1 : ℝ) + 1 ≤ (g₁ j).1 := by exact_mod_cast hgt
    have hhi : (2 * ((g₂ j).1 : ℝ) + 1 - s) / s + 1 / s ≤
        (2 * ((g₁ j).1 : ℝ) + 1 - s) / s - 1 / s := by
      rw [← add_div, ← sub_div]
      exact div_le_div_of_nonneg_right (by linarith) hs.le
    linarith [h2.2, h1.1]

/-- The union of the open subcubes covers `cubeFaceBox N` up to a Lebesgue-null boundary set. -/
theorem cubeFaceBox_sdiff_iUnion_cubeSubBox_null {N s : ℕ} [NeZero s] :
    (volume : Measure (EuclideanSpace ℝ (Fin (N - 1))))
      (cubeFaceBox N \ ⋃ g : Fin (N - 1) → Fin s, cubeSubBox (N := N) g) = 0 := by
  have hsum_vol : ∑ g : Fin (N - 1) → Fin s,
      (volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))) (cubeSubBox (N := N) g) =
      ENNReal.ofReal (2 ^ (N - 1)) := by
    simp_rw [volume_cubeSubBox]
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
      nsmul_eq_mul]
    have hs : (0 : ℝ) < s := Nat.cast_pos.mpr (NeZero.pos s)
    rw [← ENNReal.ofReal_natCast, Nat.cast_pow,
      ← ENNReal.ofReal_mul (pow_nonneg (Nat.cast_nonneg s) _), div_pow,
      mul_div_cancel₀ _ (pow_ne_zero _ hs.ne')]
  have hbox_vol : (volume : Measure (EuclideanSpace ℝ (Fin (N - 1)))) (cubeFaceBox N) =
      ENNReal.ofReal (2 ^ (N - 1)) := by
    let e : EuclideanSpace ℝ (Fin (N - 1)) → Fin (N - 1) → ℝ := WithLp.ofLp
    have hmp : MeasurePreserving e volume volume := PiLp.volume_preserving_ofLp (Fin (N - 1))
    let S : Set (Fin (N - 1) → ℝ) := Set.univ.pi fun _ ↦ Ioo (-1 : ℝ) 1
    have hpre : cubeFaceBox N = e ⁻¹' S := by ext y; simp [e, S]
    have hS_meas : MeasurableSet S := MeasurableSet.univ_pi fun _ ↦ measurableSet_Ioo
    rw [hpre, hmp.measure_preimage hS_meas.nullMeasurableSet, show S = Set.univ.pi fun _ ↦
      Ioo (-1 : ℝ) 1 from rfl, Real.volume_pi_Ioo]
    simp [sub_neg_eq_add, one_add_one_eq_two]
  have hunion_meas : MeasurableSet (⋃ g : Fin (N - 1) → Fin s, cubeSubBox (N := N) g) :=
    MeasurableSet.iUnion measurableSet_cubeSubBox
  have hunion_vol : (volume : Measure (EuclideanSpace ℝ (Fin (N - 1))))
      (⋃ g : Fin (N - 1) → Fin s, cubeSubBox (N := N) g) = ENNReal.ofReal (2 ^ (N - 1)) := by
    rw [measure_iUnion pairwiseDisjoint_cubeSubBox measurableSet_cubeSubBox, tsum_fintype, hsum_vol]
  have hsub : (⋃ g : Fin (N - 1) → Fin s, cubeSubBox (N := N) g) ⊆ cubeFaceBox N :=
    iUnion_subset cubeSubBox_subset_cubeFaceBox
  rw [measure_sdiff hsub hunion_meas.nullMeasurableSet
    (by rw [hunion_vol]; exact ENNReal.ofReal_ne_top), hbox_vol, hunion_vol, tsub_self]

end FacesAndSubcubes

end Papers.arxiv_2308_01753

end
