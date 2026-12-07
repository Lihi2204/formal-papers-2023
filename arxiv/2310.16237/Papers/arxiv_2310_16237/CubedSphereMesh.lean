module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kieran Ricardo, Kenneth Duru, David Lee,
   "An Entropy Stable Discontinuous Galerkin Method for the Spherical Thermal Shallow Water
   Equations", arXiv:2310.16237, https://arxiv.org/abs/2310.16237, DOI:
   https://doi.org/10.1137/24m1638938. Original paper copyright (c) 2024 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2310_16237.CubedSphereAtlas
public import Papers.arxiv_2310_16237.DiscreteOperators
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.ContDiff.WithLp
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Conforming Equi-Angular $6 \times K \times K$ Cubed-Sphere DG-SEM Meshes

Conforming $6 \times K \times K$ equi-angular cubed-sphere `CurvilinearDGMesh p` meshes on
`sphereSurface a` ($a > 0$, $K \ge 1$, $p \ge 1$) for `arXiv:2310.16237v3`, proved under standard
Lean axioms.

## Source correspondence

- Section 3.1–3.3 of `arXiv:2310.16237v3` (curvilinear mesh $\Omega = \bigcup \Omega^m$, seam
  pairings without node reversal, outward normals, and Lemma 3.1 SBP): `CubedSphereElem`,
  `equiangularSubAngle`, `equiangularSubRef`, `gnomonicSubCoord`, `clampedTan`,
  `contDiff_clampedTan`, `cubedSphereMeshSeam`, `equiangularElemInvRefMap`,
  `rawEquiangularElemMap_eq_gnomonicChart`, `equiangularElemInvRefMap_geometry_eq_on_refSquare`,
  `equiangularCubedSphereMesh`, `iUnion_elemDomain_equiangularCubedSphereMesh`,
  `nodalSurfNormal_equiangularCubedSphereMesh`, `equiangularCubedSphereMesh_element_sbp`.
- Section 5 of `arXiv:2310.16237v3` ($p = 3$ meshes at $6 \times 5 \times 5$,
  $6 \times 16 \times 16$, and $6 \times 64 \times 64$): `equiangularCubedSphereMesh5x5`,
  `equiangularCubedSphereMesh16x16`, `equiangularCubedSphereMesh64x64`,
  `card_elem_equiangularCubedSphereMesh5x5`, `card_elem_equiangularCubedSphereMesh16x16`,
  `card_elem_equiangularCubedSphereMesh64x64`.
-/

public section

namespace Papers.arxiv_2310_16237

open Function Matrix ParametricSurface Set TangentialCalculus WithLp
open NumericalAnalysis.SummationByParts
open scoped Matrix Topology

local notation "ℝ²" => EuclideanSpace ℝ (Fin 2)
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-! ### 1. Element Index Type, Subcell Affine Coordinates, and $C^1$ Clamped Tangent -/

/-- Element index type `Fin 6 × Fin K × Fin K` of a $6 \times K \times K$ cubed-sphere mesh. -/
abbrev CubedSphereElem (K : ℕ) : Type := Fin 6 × Fin K × Fin K
/-- A $6 \times K \times K$ cubed-sphere mesh has `6 * K * K` elements. -/
theorem card_cubedSphereElem (K : ℕ) : Fintype.card (CubedSphereElem K) = 6 * K * K := by
  simp [CubedSphereElem, mul_assoc]
private theorem real_K_pos (K : ℕ) [NeZero K] : 0 < (K : ℝ) :=
  Nat.cast_pos.mpr (Nat.pos_of_ne_zero (NeZero.ne K))
private theorem delta_angle_pos (K : ℕ) [NeZero K] : 0 < Real.pi / (2 * (K : ℝ)) :=
  div_pos Real.pi_pos (mul_pos two_pos (real_K_pos K))
/-- Gnomonic subcell affine map sending $s \in [-1, 1]$ onto $[-1 + 2k/K, -1 + 2(k + 1)/K]$. -/
noncomputable def gnomonicSubCoord (K : ℕ) (k : Fin K) (s : ℝ) : ℝ :=
  -1 + (2 / (K : ℝ)) * ((k.1 : ℝ) + (s + 1) / 2)
/-- Definitional expansion of `gnomonicSubCoord`. -/
theorem gnomonicSubCoord_def (K : ℕ) (k : Fin K) (s : ℝ) :
    gnomonicSubCoord K k s = -1 + (2 / (K : ℝ)) * ((k.1 : ℝ) + (s + 1) / 2)  := by rfl
/-- Equi-angular subcell affine map sending $s \in [-1, 1]$ onto
$[-\pi/4 + k\Delta\alpha, -\pi/4 + (k + 1)\Delta\alpha] \subseteq [-\pi/4, \pi/4]$. -/
noncomputable def equiangularSubAngle (K : ℕ) (k : Fin K) (s : ℝ) : ℝ :=
  -(Real.pi / 4) + (Real.pi / (2 * (K : ℝ))) * ((k.1 : ℝ) + (s + 1) / 2)
/-- Definitional expansion of `equiangularSubAngle`. -/
theorem equiangularSubAngle_def (K : ℕ) (k : Fin K) (s : ℝ) : equiangularSubAngle K k s =
    -(Real.pi / 4) + (Real.pi / (2 * (K : ℝ))) * ((k.1 : ℝ) + (s + 1) / 2)  := by rfl
/-- Affine inverse of `equiangularSubAngle` mapping $\alpha$ on subcell $k$ back to $[-1, 1]$. -/
noncomputable def equiangularSubRef (K : ℕ) (k : Fin K) (α : ℝ) : ℝ :=
  2 * (((α + Real.pi / 4) / (Real.pi / (2 * (K : ℝ)))) - (k.1 : ℝ)) - 1
/-- Definitional expansion of `equiangularSubRef`. -/
theorem equiangularSubRef_def (K : ℕ) (k : Fin K) (α : ℝ) : equiangularSubRef K k α =
    2 * (((α + Real.pi / 4) / (Real.pi / (2 * (K : ℝ)))) - (k.1 : ℝ)) - 1  := by rfl
/-- Proportional relation between `equiangularSubAngle` and `gnomonicSubCoord`. -/
theorem equiangularSubAngle_eq_mul_gnomonicSubCoord (K : ℕ) [NeZero K] (k : Fin K) (s : ℝ) :
    equiangularSubAngle K k s = (Real.pi / 4) * gnomonicSubCoord K k s := by
  have hK := (real_K_pos K).ne'
  rw [equiangularSubAngle_def, gnomonicSubCoord_def]; field_simp [hK]; ring
/-- Left-inverse identity `equiangularSubRef K k (equiangularSubAngle K k s) = s` for $K \ge 1$. -/
@[simp, grind =] theorem equiangularSubRef_equiangularSubAngle (K : ℕ) [NeZero K] (k : Fin K)
    (s : ℝ) : equiangularSubRef K k (equiangularSubAngle K k s) = s := by
  have hK := (real_K_pos K).ne'; have hpi := Real.pi_ne_zero
  rw [equiangularSubRef_def, equiangularSubAngle_def]; field_simp [hK, hpi]; ring
/-- Right-inverse identity `equiangularSubAngle K k (equiangularSubRef K k α) = α` for $K \ge 1$. -/
@[simp, grind =] theorem equiangularSubAngle_equiangularSubRef (K : ℕ) [NeZero K] (k : Fin K)
    (α : ℝ) : equiangularSubAngle K k (equiangularSubRef K k α) = α := by
  have hK := (real_K_pos K).ne'; have hpi := Real.pi_ne_zero
  rw [equiangularSubAngle_def, equiangularSubRef_def]; field_simp [hK, hpi]; ring
/-- For $s \in [-1, 1]$, `equiangularSubAngle K k s` lies in $[-\pi/4, \pi/4]$. -/
theorem equiangularSubAngle_mem_Icc (K : ℕ) [NeZero K] (k : Fin K) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) : equiangularSubAngle K k s ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) := by
  have hK := real_K_pos K; have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
  have hk1 : (k.1 : ℝ) + 1 ≤ K := by exact_mod_cast k.2
  have hΔ := delta_angle_pos K; have hΔK : Real.pi / (2 * (K : ℝ)) * K = Real.pi / 2 := by
    field_simp [hK.ne']
  have hlo := mul_nonneg hΔ.le (show 0 ≤ (k.1 : ℝ) + (s + 1) / 2 by linarith [hs.1])
  have hhi := mul_le_mul_of_nonneg_left (show (k.1 : ℝ) + (s + 1) / 2 ≤ K by linarith [hs.2]) hΔ.le
  rw [equiangularSubAngle_def, mem_Icc]; exact ⟨by linarith, by linarith⟩
/-- For $s \in (-1, 1)$, `equiangularSubAngle K k s` lies in $(-\pi/4, \pi/4)$. -/
theorem equiangularSubAngle_mem_Ioo (K : ℕ) [NeZero K] (k : Fin K) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : equiangularSubAngle K k s ∈ Ioo (-(Real.pi / 4)) (Real.pi / 4) := by
  have hK := real_K_pos K; have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
  have hk1 : (k.1 : ℝ) + 1 ≤ K := by exact_mod_cast k.2
  have hΔ := delta_angle_pos K; have hΔK : Real.pi / (2 * (K : ℝ)) * K = Real.pi / 2 := by
    field_simp [hK.ne']
  have hlo := mul_pos hΔ (show 0 < (k.1 : ℝ) + (s + 1) / 2 by linarith [hs.1])
  have hhi := mul_lt_mul_of_pos_left (show (k.1 : ℝ) + (s + 1) / 2 < K by linarith [hs.2]) hΔ
  rw [equiangularSubAngle_def, mem_Ioo]; exact ⟨by linarith, by linarith⟩
/-- On $(-6/5, 6/5) \supset [-1, 1]$, `equiangularSubAngle K k s` lies in $(-\pi/3, \pi/3)$. -/
theorem equiangularSubAngle_mem_Ioo_pi_div_three (K : ℕ) [NeZero K] (k : Fin K) {s : ℝ}
    (hs : s ∈ Ioo (-6 / 5 : ℝ) (6 / 5)) :
    equiangularSubAngle K k s ∈ Ioo (-(Real.pi / 3)) (Real.pi / 3) := by
  have hK1 : (1 : ℝ) ≤ K := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne K)
  have hk0 : (0 : ℝ) ≤ k.1 := Nat.cast_nonneg k.1
  have hk1 : (k.1 : ℝ) + 1 ≤ K := by exact_mod_cast k.2
  have hΔ := delta_angle_pos K; have hΔ_le : Real.pi / (2 * (K : ℝ)) ≤ Real.pi / 2 :=
    div_le_div_of_nonneg_left Real.pi_pos.le two_pos (by linarith)
  have hΔK : Real.pi / (2 * (K : ℝ)) * K = Real.pi / 2 := by field_simp [(real_K_pos K).ne']
  have hm1 := mul_lt_mul_of_pos_left (show -1 / 10 < (k.1 : ℝ) + (s + 1) / 2 by linarith [hs.1]) hΔ
  have hm2 := mul_lt_mul_of_pos_left
    (show (k.1 : ℝ) + (s + 1) / 2 < (K : ℝ) + 1 / 10 by linarith [hs.2]) hΔ
  rw [equiangularSubAngle_def]; exact ⟨by nlinarith [Real.pi_pos], by nlinarith [Real.pi_pos]⟩
/-- Globally $C^1$ linear-clamped extension of `Real.tan` from $[-\pi/3, \pi/3]$ to $\mathbb{R}$. -/
noncomputable def clampedTan (α : ℝ) : ℝ :=
  if α < -(Real.pi / 3) then
    Real.tan (-(Real.pi / 3)) + (1 / Real.cos (-(Real.pi / 3)) ^ 2) * (α + Real.pi / 3)
  else if Real.pi / 3 < α then
    Real.tan (Real.pi / 3) + (1 / Real.cos (Real.pi / 3) ^ 2) * (α - Real.pi / 3)
  else Real.tan α
/-- Definitional expansion of `clampedTan`. -/
theorem clampedTan_def (α : ℝ) : clampedTan α = if α < -(Real.pi / 3) then
    Real.tan (-(Real.pi / 3)) + (1 / Real.cos (-(Real.pi / 3)) ^ 2) * (α + Real.pi / 3)
  else if Real.pi / 3 < α then
    Real.tan (Real.pi / 3) + (1 / Real.cos (Real.pi / 3) ^ 2) * (α - Real.pi / 3)
  else Real.tan α  := by rfl
/-- On $[-\pi/3, \pi/3]$, `clampedTan` coincides with `Real.tan`. -/
theorem clampedTan_eq_tan {α : ℝ} (hα : α ∈ Icc (-(Real.pi / 3)) (Real.pi / 3)) :
    clampedTan α = Real.tan α := by
  rw [clampedTan_def]; split_ifs with h1 h2 <;> [linarith [hα.1]; linarith [hα.2]; rfl]
/-- Derivative $\sec^2(\mathrm{clamp}_{[-\pi/3, \pi/3]}(\alpha))$ of `clampedTan`. -/
noncomputable def clampedTanDeriv (α : ℝ) : ℝ :=
  1 / Real.cos (max (-(Real.pi / 3)) (min (Real.pi / 3) α)) ^ 2
private theorem clamp_mem_Ioo_pi_div_two (α : ℝ) :
    max (-(Real.pi / 3)) (min (Real.pi / 3) α) ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) := by
  have hlo : -(Real.pi / 3) ≤ max (-(Real.pi / 3)) (min (Real.pi / 3) α) := le_max_left _ _
  have hhi : max (-(Real.pi / 3)) (min (Real.pi / 3) α) ≤ Real.pi / 3 :=
    max_le (by linarith [Real.pi_pos]) (min_le_left _ _)
  exact ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
private theorem clampedTanDeriv_pos (α : ℝ) : 0 < clampedTanDeriv α := by
  have hc := Real.cos_pos_of_mem_Ioo (clamp_mem_Ioo_pi_div_two α); rw [clampedTanDeriv]; positivity
private theorem continuous_clampedTanDeriv : Continuous clampedTanDeriv :=
  continuous_const.div
    ((Real.continuous_cos.comp (continuous_const.max (continuous_const.min continuous_id))).pow 2)
    fun α ↦ pow_ne_zero 2 (Real.cos_pos_of_mem_Ioo (clamp_mem_Ioo_pi_div_two α)).ne'
private theorem clampedTan_eq_lower {x : ℝ} (hx : x ≤ -(Real.pi / 3)) : clampedTan x =
    Real.tan (-(Real.pi / 3)) + (1 / Real.cos (-(Real.pi / 3)) ^ 2) * (x - -(Real.pi / 3)) := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [clampedTan_def, hlt, sub_neg_eq_add]
  · rw [clampedTan_eq_tan ⟨le_rfl, by linarith [Real.pi_pos]⟩]; ring
private theorem clampedTan_eq_upper {x : ℝ} (hx : Real.pi / 3 ≤ x) : clampedTan x =
    Real.tan (Real.pi / 3) + (1 / Real.cos (Real.pi / 3) ^ 2) * (x - Real.pi / 3) := by
  rcases lt_or_eq_of_le hx with hlt | rfl
  · simp [clampedTan_def, show ¬(x < -(Real.pi / 3)) by linarith [Real.pi_pos], hlt]
  · rw [clampedTan_eq_tan ⟨by linarith [Real.pi_pos], le_rfl⟩]; ring
private theorem hasDerivWithinAt_clamped_affine {s : Set ℝ} {x : ℝ} (c m x₀ : ℝ)
    (heq : ∀ y ∈ s, clampedTan y = c + m * (y - x₀)) (hx : x ∈ s) :
    HasDerivWithinAt clampedTan m s x :=
  (((((hasDerivAt_id x).sub_const x₀).const_mul m).const_add c).congr_deriv
    (by ring)).hasDerivWithinAt.congr heq (heq x hx)
/-- Everywhere on $\mathbb{R}$, `clampedTan` has derivative `clampedTanDeriv`. -/
theorem hasDerivAt_clampedTan (α : ℝ) : HasDerivAt clampedTan (clampedTanDeriv α) α := by
  have hlow : ∀ x ∈ Iic (-(Real.pi / 3)), HasDerivWithinAt clampedTan
      (1 / Real.cos (-(Real.pi / 3)) ^ 2) (Iic (-(Real.pi / 3))) x :=
    fun _ hx ↦ hasDerivWithinAt_clamped_affine _ _ _ (fun _ hy ↦ clampedTan_eq_lower hy) hx
  have hmid : ∀ x ∈ Icc (-(Real.pi / 3)) (Real.pi / 3), HasDerivWithinAt clampedTan
      (1 / Real.cos x ^ 2) (Icc (-(Real.pi / 3)) (Real.pi / 3)) x := fun x hx ↦
    (Real.hasDerivAt_tan_of_mem_Ioo ⟨by linarith [hx.1, Real.pi_pos],
      by linarith [hx.2, Real.pi_pos]⟩).hasDerivWithinAt.congr
      (fun _ hy ↦ clampedTan_eq_tan hy) (clampedTan_eq_tan hx)
  have hup : ∀ x ∈ Ici (Real.pi / 3), HasDerivWithinAt clampedTan
      (1 / Real.cos (Real.pi / 3) ^ 2) (Ici (Real.pi / 3)) x :=
    fun _ hx ↦ hasDerivWithinAt_clamped_affine _ _ _ (fun _ hy ↦ clampedTan_eq_upper hy) hx
  rcases lt_trichotomy α (-(Real.pi / 3)) with hlt | rfl | hgt
  · rw [clampedTanDeriv, min_eq_right (by linarith [Real.pi_pos]), max_eq_left hlt.le]
    exact (hlow α hlt.le).hasDerivAt (Iic_mem_nhds hlt)
  · rw [clampedTanDeriv, min_eq_right (by linarith [Real.pi_pos]), max_self,
      ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := -(Real.pi / 3))]
    exact (hlow _ le_rfl).union ((hmid _ ⟨le_rfl, by linarith [Real.pi_pos]⟩)
      |>.mono_of_mem_nhdsWithin (Icc_mem_nhdsGE (by linarith [Real.pi_pos])))
  · rcases lt_trichotomy α (Real.pi / 3) with hlt2 | rfl | hgt2
    · rw [clampedTanDeriv, min_eq_right hlt2.le, max_eq_right hgt.le]
      exact (hmid α ⟨hgt.le, hlt2.le⟩).hasDerivAt (Icc_mem_nhds hgt hlt2)
    · rw [clampedTanDeriv, min_self, max_eq_right (by linarith [Real.pi_pos]),
        ← hasDerivWithinAt_univ, ← Iic_union_Ici (a := Real.pi / 3)]
      exact ((hmid _ ⟨by linarith [Real.pi_pos], le_rfl⟩).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE (by linarith [Real.pi_pos]))).union (hup _ le_rfl)
    · rw [clampedTanDeriv, min_eq_left hgt2.le, max_eq_right (by linarith [Real.pi_pos])]
      exact (hup α hgt2.le).hasDerivAt (Ici_mem_nhds hgt2)
/-- Strict positivity of `deriv clampedTan` everywhere on $\mathbb{R}$. -/
theorem deriv_clampedTan_pos (α : ℝ) : 0 < deriv clampedTan α := by
  rw [(hasDerivAt_clampedTan α).deriv]; exact clampedTanDeriv_pos α
/-- `clampedTan` is globally $C^1$ (`ContDiff ℝ 1`) on all of $\mathbb{R}$. -/
theorem contDiff_clampedTan : ContDiff ℝ 1 clampedTan := by
  rw [contDiff_one_iff_deriv]; refine ⟨fun α ↦ (hasDerivAt_clampedTan α).differentiableAt, ?_⟩
  rw [show deriv clampedTan = clampedTanDeriv from funext fun α ↦ (hasDerivAt_clampedTan α).deriv]
  exact continuous_clampedTanDeriv

/-! ### 2. Conforming $6 \times K \times K$ Seam Pairing and Orientation Tags -/

/-- Boundary subcell of panel `face` along panel side `s` at tangential subcell index `k`. -/
@[expose] def panelBdryElem (K : ℕ) [NeZero K] (face : Fin 6) (s : Fin 4) (k : Fin K) :
    CubedSphereElem K :=
  let lastK : Fin K := ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) zero_lt_one⟩
  match s with
  | 0 => (face, lastK, k) | 1 => (face, 0, k) | 2 => (face, k, lastK) | 3 => (face, k, 0)
/-- Conforming $6 \times K \times K$ cubed-sphere edge pairing without GLL node reversal. -/
@[expose] def cubedSphereMeshSeam (K : ℕ) [NeZero K] (e : CubedSphereElem K × Fin 4) :
    CubedSphereElem K × Fin 4 :=
  let face := e.1.1; let k₀ := e.1.2.1; let k₁ := e.1.2.2
  match e.2 with
  | 0 => if h : k₀.1 + 1 < K then ((face, ⟨k₀.1 + 1, h⟩, k₁), 1)
         else let q := cubedSphereSeam (face, 0); (panelBdryElem K q.1 q.2 k₁, q.2)
  | 1 => if h : 0 < k₀.1 then ((face, ⟨k₀.1 - 1, by omega⟩, k₁), 0)
         else let q := cubedSphereSeam (face, 1); (panelBdryElem K q.1 q.2 k₁, q.2)
  | 2 => if h : k₁.1 + 1 < K then ((face, k₀, ⟨k₁.1 + 1, h⟩), 3)
         else let q := cubedSphereSeam (face, 2); (panelBdryElem K q.1 q.2 k₀, q.2)
  | 3 => if h : 0 < k₁.1 then ((face, k₀, ⟨k₁.1 - 1, by omega⟩), 2)
         else let q := cubedSphereSeam (face, 3); (panelBdryElem K q.1 q.2 k₀, q.2)
private theorem cubedSphereMeshSeam_zero (K : ℕ) [NeZero K] (face : Fin 6) (k₀ k₁ : Fin K) :
    cubedSphereMeshSeam K ((face, k₀, k₁), 0) =
      if h : k₀.1 + 1 < K then ((face, ⟨k₀.1 + 1, h⟩, k₁), 1)
      else let q := cubedSphereSeam (face, 0); (panelBdryElem K q.1 q.2 k₁, q.2) := rfl
private theorem cubedSphereMeshSeam_one (K : ℕ) [NeZero K] (face : Fin 6) (k₀ k₁ : Fin K) :
    cubedSphereMeshSeam K ((face, k₀, k₁), 1) =
      if h : 0 < k₀.1 then ((face, ⟨k₀.1 - 1, by omega⟩, k₁), 0)
      else let q := cubedSphereSeam (face, 1); (panelBdryElem K q.1 q.2 k₁, q.2) := rfl
private theorem cubedSphereMeshSeam_two (K : ℕ) [NeZero K] (face : Fin 6) (k₀ k₁ : Fin K) :
    cubedSphereMeshSeam K ((face, k₀, k₁), 2) =
      if h : k₁.1 + 1 < K then ((face, k₀, ⟨k₁.1 + 1, h⟩), 3)
      else let q := cubedSphereSeam (face, 2); (panelBdryElem K q.1 q.2 k₀, q.2) := rfl
private theorem cubedSphereMeshSeam_three (K : ℕ) [NeZero K] (face : Fin 6) (k₀ k₁ : Fin K) :
    cubedSphereMeshSeam K ((face, k₀, k₁), 3) =
      if h : 0 < k₁.1 then ((face, k₀, ⟨k₁.1 - 1, by omega⟩), 2)
      else let q := cubedSphereSeam (face, 3); (panelBdryElem K q.1 q.2 k₀, q.2) := rfl
private theorem cubedSphereMeshSeam_panelBdryElem (K : ℕ) [NeZero K] (face : Fin 6) (s : Fin 4)
    (k : Fin K) : cubedSphereMeshSeam K (panelBdryElem K face s k, s) =
      let q := cubedSphereSeam (face, s); (panelBdryElem K q.1 q.2 k, q.2) := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K); have hnot : ¬(K - 1 + 1 < K) := by omega
  fin_cases s <;> simp [panelBdryElem, cubedSphereMeshSeam, hnot]
private theorem panelBdryElem_fst (K : ℕ) [NeZero K] (face : Fin 6) (s : Fin 4) (k : Fin K) :
    (panelBdryElem K face s k).1 = face := by fin_cases s <;> rfl
private theorem fin_eq_last_of_not_lt {K : ℕ} [NeZero K] {k : Fin K} (h : ¬(k.1 + 1 < K)) :
    k = ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) zero_lt_one⟩ := by
  apply Fin.ext; dsimp only; have := k.2; omega
private theorem fin_eq_zero_of_not_pos {K : ℕ} [NeZero K] {k : Fin K} (h : ¬(0 < k.1)) :
    k = 0 := by apply Fin.ext; simp only [Fin.val_zero]; omega
private theorem fin_sub_add_one {K : ℕ} {k : Fin K} (h : 0 < k.1) :
    (⟨k.1 - 1 + 1, by have := k.2; omega⟩ : Fin K) = k := by apply Fin.ext; dsimp only; omega
/-- `cubedSphereMeshSeam K` is involutive on `CubedSphereElem K × Fin 4`. -/
@[simp] theorem cubedSphereMeshSeam_involutive (K : ℕ) [NeZero K] (e : CubedSphereElem K × Fin 4) :
    cubedSphereMeshSeam K (cubedSphereMeshSeam K e) = e := by
  rcases e with ⟨⟨face, k₀, k₁⟩, s⟩
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [cubedSphereMeshSeam_zero]; split_ifs with h
    · rw [cubedSphereMeshSeam_one]; simp [Nat.succ_pos _]
    · rw [cubedSphereMeshSeam_panelBdryElem]; simp [panelBdryElem, fin_eq_last_of_not_lt h]
  · rw [cubedSphereMeshSeam_one]; split_ifs with h
    · simp [cubedSphereMeshSeam_zero, show k₀.1 - 1 + 1 < K by have := k₀.2; omega,
        fin_sub_add_one h]
    · rw [cubedSphereMeshSeam_panelBdryElem]; simp [panelBdryElem, fin_eq_zero_of_not_pos h]
  · rw [cubedSphereMeshSeam_two]; split_ifs with h
    · rw [cubedSphereMeshSeam_three]; simp [Nat.succ_pos _]
    · rw [cubedSphereMeshSeam_panelBdryElem]; simp [panelBdryElem, fin_eq_last_of_not_lt h]
  · rw [cubedSphereMeshSeam_three]; split_ifs with h
    · simp [cubedSphereMeshSeam_two, show k₁.1 - 1 + 1 < K by have := k₁.2; omega,
        fin_sub_add_one h]
    · rw [cubedSphereMeshSeam_panelBdryElem]; simp [panelBdryElem, fin_eq_zero_of_not_pos h]
/-- `cubedSphereMeshSeam K` has no self-paired boundary edges. -/
theorem cubedSphereMeshSeam_ne_self (K : ℕ) [NeZero K] (e : CubedSphereElem K × Fin 4) :
    cubedSphereMeshSeam K e ≠ e := by
  rcases e with ⟨⟨face, k₀, k₁⟩, s⟩
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals (first | rw [cubedSphereMeshSeam_zero] | rw [cubedSphereMeshSeam_one] |
    rw [cubedSphereMeshSeam_two] | rw [cubedSphereMeshSeam_three])
  all_goals split_ifs <;> intro heq <;>
    [(have h2 := congrArg Prod.snd heq; dsimp at h2; exact absurd h2 (by decide));
     (have hf := congrArg (fun x ↦ x.1.1) heq; rw [panelBdryElem_fst] at hf
      exact cubedSphereSeam_fst_ne _ hf)]
/-- Orientation selector assigning exactly one `+`-side representative to every paired edge. -/
@[expose] def cubedSphereIsPlusSide (K : ℕ) [NeZero K] (e : CubedSphereElem K × Fin 4) : Bool :=
  let e' := cubedSphereMeshSeam K e
  if e'.1.1 = e.1.1 then match e.2 with | 0 => true | 1 => false | 2 => true | 3 => false
  else decide (e.1.1 < e'.1.1)
private theorem interior_side_pair_flip (K : ℕ) [NeZero K] (e : CubedSphereElem K × Fin 4)
    (hface : (cubedSphereMeshSeam K e).1.1 = e.1.1) :
    (match (cubedSphereMeshSeam K e).2 with | 0 => true | 1 => false | 2 => true | 3 => false) =
      !(match e.2 with | 0 => true | 1 => false | 2 => true | 3 => false) := by
  rcases e with ⟨⟨face, k₀, k₁⟩, s⟩
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk] at hface ⊢
  all_goals (first | rw [cubedSphereMeshSeam_zero] at hface ⊢ |
    rw [cubedSphereMeshSeam_one] at hface ⊢ | rw [cubedSphereMeshSeam_two] at hface ⊢ |
    rw [cubedSphereMeshSeam_three] at hface ⊢)
  all_goals split_ifs at hface ⊢ <;> [rfl;
    (rw [panelBdryElem_fst] at hface; exact absurd hface (cubedSphereSeam_fst_ne _))]
/-- Paired cubed-sphere edges carry opposite `+`/`-` interface orientation tags. -/
theorem cubedSphereIsPlusSide_seam (K : ℕ) [NeZero K] (e : CubedSphereElem K × Fin 4) :
    cubedSphereIsPlusSide K (cubedSphereMeshSeam K e) = !cubedSphereIsPlusSide K e := by
  let e' := cubedSphereMeshSeam K e; have hinv := cubedSphereMeshSeam_involutive K e
  by_cases hf : e'.1.1 = e.1.1
  · have hf' : (cubedSphereMeshSeam K e').1.1 = e'.1.1 := by rw [hinv]; exact hf.symm
    simp only [cubedSphereIsPlusSide, e', hf, hf', ↓reduceIte]; exact interior_side_pair_flip K e hf
  · have hsymm : e.1.1 ≠ e'.1.1 := Ne.symm hf
    change (if (cubedSphereMeshSeam K e').1.1 = e'.1.1 then _ else
        decide (e'.1.1 < (cubedSphereMeshSeam K e').1.1)) =
      !(if e'.1.1 = e.1.1 then _ else decide (e.1.1 < e'.1.1))
    rw [hinv]; simp only [hf, hsymm, ↓reduceIte]
    rcases lt_trichotomy e.1.1 e'.1.1 with hlt | heq | hgt
    · rw [decide_eq_true hlt, decide_eq_false (asymm hlt)]; rfl
    · exact absurd heq.symm hf
    · rw [decide_eq_true hgt, decide_eq_false (asymm hgt)]; rfl

/-! ### 3. Element Parameterizations, Differential Geometry, and Seam Conformity -/

/-- Smooth global reference-to-physical parameterization for the equi-angular cubed-sphere mesh. -/
noncomputable def equiangularElemInvRefMap (a : ℝ) (K : ℕ) (m : CubedSphereElem K)
    (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (gnomonicChart a m.1 (toLp 2 ![clampedTan (equiangularSubAngle K m.2.1 (ξ 0)),
    clampedTan (equiangularSubAngle K m.2.2 (ξ 1))])).ofLp
/-- Physical-to-reference inverse map for the $6 \times K \times K$ equi-angular mesh. -/
noncomputable def equiangularElemRefMap (K : ℕ) (m : CubedSphereElem K) (x : Fin 3 → ℝ) :
    Fin 2 → ℝ :=
  ![equiangularSubRef K m.2.1 (equiangularInv m.1 x 0),
    equiangularSubRef K m.2.2 (equiangularInv m.1 x 1)]
/-- Reference-to-physical parameterization for the $6 \times K \times K$ gnomonic mesh. -/
noncomputable def gnomonicElemInvRefMap (a : ℝ) (K : ℕ) (m : CubedSphereElem K)
    (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (gnomonicChart a m.1
    (toLp 2 ![gnomonicSubCoord K m.2.1 (ξ 0), gnomonicSubCoord K m.2.2 (ξ 1)])).ofLp
/-- Every point in the image of `gnomonicElemInvRefMap` lies on `sphereSurface a`. -/
theorem gnomonicElemInvRefMap_mem_sphereSurface (a : ℝ) (K : ℕ) (m : CubedSphereElem K)
    (ξ : Fin 2 → ℝ) : gnomonicElemInvRefMap a K m ξ ∈ sphereSurface a :=
  gnomonicChart_mem_sphereSurface a m.1 _
/-- Unclamped element-wise `equiangularChart` subcell map on $(-6/5, 6/5)^2$. -/
noncomputable def rawEquiangularElemMap (a : ℝ) (K : ℕ) (m : CubedSphereElem K)
    (ξ : Fin 2 → ℝ) : Fin 3 → ℝ :=
  (equiangularChart a m.1
    (toLp 2 ![equiangularSubAngle K m.2.1 (ξ 0), equiangularSubAngle K m.2.2 (ξ 1)])).ofLp
/-- Relation expressing `rawEquiangularElemMap` via `gnomonicChart` and `gnomonicSubCoord`. -/
theorem rawEquiangularElemMap_eq_gnomonicChart (a : ℝ) (K : ℕ) [NeZero K] (m : CubedSphereElem K)
    (ξ : Fin 2 → ℝ) : rawEquiangularElemMap a K m ξ = (gnomonicChart a m.1 (toLp 2
      ![Real.tan ((Real.pi / 4) * gnomonicSubCoord K m.2.1 (ξ 0)),
        Real.tan ((Real.pi / 4) * gnomonicSubCoord K m.2.2 (ξ 1))])).ofLp := by
  rw [rawEquiangularElemMap, equiangularChart_def, equiangularSubAngle_eq_mul_gnomonicSubCoord,
    equiangularSubAngle_eq_mul_gnomonicSubCoord]; simp
/-- Open neighborhood $(-6/5, 6/5)^2$ of `refSquare` where `clampedTan` agrees with `Real.tan`. -/
def equiangularOpenRefNbhd : Set (Fin 2 → ℝ) :=
  {ξ : Fin 2 → ℝ | ξ 0 ∈ Ioo (-6 / 5 : ℝ) (6 / 5) ∧ ξ 1 ∈ Ioo (-6 / 5 : ℝ) (6 / 5)}
/-- `equiangularOpenRefNbhd` is open in `Fin 2 → ℝ`. -/
theorem isOpen_equiangularOpenRefNbhd : IsOpen equiangularOpenRefNbhd :=
  (isOpen_Ioo.preimage (continuous_apply 0)).inter (isOpen_Ioo.preimage (continuous_apply 1))
/-- `refSquare = [-1, 1]^2` is contained in `equiangularOpenRefNbhd = (-6/5, 6/5)^2`. -/
theorem refSquare_subset_equiangularOpenRefNbhd : refSquare ⊆ equiangularOpenRefNbhd := fun _ hξ ↦
  ⟨⟨by linarith [hξ.1.1], by linarith [hξ.1.2]⟩, ⟨by linarith [hξ.2.1], by linarith [hξ.2.2]⟩⟩
/-- On `equiangularOpenRefNbhd`, `equiangularElemInvRefMap` equals `rawEquiangularElemMap`. -/
theorem equiangularElemInvRefMap_eq_equiangularChart_of_mem_nbhd (a : ℝ) (K : ℕ) [NeZero K]
    (m : CubedSphereElem K) {ξ : Fin 2 → ℝ} (hξ : ξ ∈ equiangularOpenRefNbhd) :
    equiangularElemInvRefMap a K m ξ = rawEquiangularElemMap a K m ξ := by
  have h0 := Ioo_subset_Icc_self (equiangularSubAngle_mem_Ioo_pi_div_three K m.2.1 hξ.1)
  have h1 := Ioo_subset_Icc_self (equiangularSubAngle_mem_Ioo_pi_div_three K m.2.2 hξ.2)
  rw [equiangularElemInvRefMap, rawEquiangularElemMap, equiangularChart_def,
    clampedTan_eq_tan h0, clampedTan_eq_tan h1]; simp
/-- On `refSquare`, `equiangularElemInvRefMap` coincides with `rawEquiangularElemMap`. -/
theorem equiangularElemInvRefMap_eq_equiangularChart (a : ℝ) (K : ℕ) [NeZero K]
    (m : CubedSphereElem K) {ξ : Fin 2 → ℝ} (hξ : ξ ∈ refSquare) :
    equiangularElemInvRefMap a K m ξ = rawEquiangularElemMap a K m ξ :=
  equiangularElemInvRefMap_eq_equiangularChart_of_mem_nbhd a K m
    (refSquare_subset_equiangularOpenRefNbhd hξ)
/-- On `refSquare`, `fderiv`, `covVec1`, `covVec2`, `elemJacobian`, `elemUnitNormal`,
`edgeMetricFactor`, and `outwardConormal` of `equiangularElemInvRefMap` agree identically with
`rawEquiangularElemMap`. -/
theorem equiangularElemInvRefMap_geometry_eq_on_refSquare (a : ℝ) (K : ℕ) [NeZero K]
    (m : CubedSphereElem K) {ξ : Fin 2 → ℝ} (hξ : ξ ∈ refSquare) :
    fderiv ℝ (equiangularElemInvRefMap a K m) ξ = fderiv ℝ (rawEquiangularElemMap a K m) ξ ∧
      covVec1 (equiangularElemInvRefMap a K m) ξ = covVec1 (rawEquiangularElemMap a K m) ξ ∧
      covVec2 (equiangularElemInvRefMap a K m) ξ = covVec2 (rawEquiangularElemMap a K m) ξ ∧
      elemJacobian (equiangularElemInvRefMap a K m) ξ =
        elemJacobian (rawEquiangularElemMap a K m) ξ ∧
      elemUnitNormal (equiangularElemInvRefMap a K m) ξ =
        elemUnitNormal (rawEquiangularElemMap a K m) ξ ∧
      (∀ s : Fin 4, edgeMetricFactor (equiangularElemInvRefMap a K m) s ξ =
        edgeMetricFactor (rawEquiangularElemMap a K m) s ξ) ∧
      (∀ s : Fin 4, outwardConormal (equiangularElemInvRefMap a K m) s ξ =
        outwardConormal (rawEquiangularElemMap a K m) s ξ) := by
  have hmem := isOpen_equiangularOpenRefNbhd.mem_nhds (refSquare_subset_equiangularOpenRefNbhd hξ)
  have hev : equiangularElemInvRefMap a K m =ᶠ[𝓝 ξ] rawEquiangularElemMap a K m :=
    Filter.eventuallyEq_of_mem hmem fun _ hy ↦
      equiangularElemInvRefMap_eq_equiangularChart_of_mem_nbhd a K m hy
  have hcoord : ∀ k : Fin 3, (fun s ↦ equiangularElemInvRefMap a K m s k) =ᶠ[𝓝 ξ]
      (fun s ↦ rawEquiangularElemMap a K m s k) := fun k ↦ hev.fun_comp (fun v : Fin 3 → ℝ ↦ v k)
  have hc1 : covVec1 (equiangularElemInvRefMap a K m) ξ = covVec1 (rawEquiangularElemMap a K m) ξ :=
    by ext k; rw [covVec1_apply, covVec1_apply, (hcoord k).fderiv_eq]
  have hc2 : covVec2 (equiangularElemInvRefMap a K m) ξ = covVec2 (rawEquiangularElemMap a K m) ξ :=
    by ext k; rw [covVec2_apply, covVec2_apply, (hcoord k).fderiv_eq]
  have hj : elemJacobian (equiangularElemInvRefMap a K m) ξ =
      elemJacobian (rawEquiangularElemMap a K m) ξ := by rw [elemJacobian_def, hc1, hc2]; rfl
  have hn : elemUnitNormal (equiangularElemInvRefMap a K m) ξ =
      elemUnitNormal (rawEquiangularElemMap a K m) ξ := by
    rw [elemUnitNormal_def, hj, hc1, hc2]; rfl
  exact ⟨hev.fderiv_eq, hc1, hc2, hj, hn, fun s ↦ by fin_cases s <;> simp [hc1, hc2],
    fun s ↦ by fin_cases s <;> simp [hc1, hc2, hn]⟩
private noncomputable def equiangularSubTan (K : ℕ) (k : Fin K) (s : ℝ) : ℝ :=
  clampedTan (equiangularSubAngle K k s)
private theorem contDiff_equiangularSubTan (K : ℕ) (k : Fin K) :
    ContDiff ℝ 1 (equiangularSubTan K k) :=
  contDiff_clampedTan.comp (contDiff_const.add (contDiff_const.mul
    (contDiff_const.add ((contDiff_id.add contDiff_const).div_const 2))))
private theorem deriv_equiangularSubTan_pos (K : ℕ) [NeZero K] (k : Fin K) (s : ℝ) :
    0 < deriv (equiangularSubTan K k) s := by
  let α := equiangularSubAngle K k s
  have haff : HasDerivAt (equiangularSubAngle K k) (Real.pi / (4 * (K : ℝ))) s :=
    ((((hasDerivAt_id s).add_const (1 : ℝ)).div_const 2).const_add (k.1 : ℝ)
      |>.const_mul (Real.pi / (2 * (K : ℝ))) |>.const_add (-(Real.pi / 4))).congr_deriv (by ring)
  have hcomp := (hasDerivAt_clampedTan α).comp s haff
  change 0 < deriv (clampedTan ∘ equiangularSubAngle K k) s; rw [hcomp.deriv]
  exact mul_pos (clampedTanDeriv_pos α)
    (div_pos Real.pi_pos (mul_pos (by norm_num) (real_K_pos K)))
private theorem clampedTan_subAngle_adj (K : ℕ) (k : Fin K) (h : k.1 + 1 < K) :
    clampedTan (equiangularSubAngle K k 1) =
      clampedTan (equiangularSubAngle K ⟨k.1 + 1, h⟩ (-1)) := by
  congr 1; rw [equiangularSubAngle_def, equiangularSubAngle_def, Nat.cast_add, Nat.cast_one]; ring
private theorem clampedTan_subAngle_left (K : ℕ) [NeZero K] :
    clampedTan (equiangularSubAngle K 0 (-1)) = -1 := by
  rw [show equiangularSubAngle K 0 (-1) = -(Real.pi / 4) by simp [equiangularSubAngle_def],
    clampedTan_eq_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    Real.tan_neg, Real.tan_pi_div_four]
private theorem clampedTan_subAngle_right (K : ℕ) [NeZero K] :
    clampedTan (equiangularSubAngle K
      ⟨K - 1, Nat.sub_lt (Nat.pos_of_ne_zero (NeZero.ne K)) zero_lt_one⟩ 1) = 1 := by
  have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K); have hKr := real_K_pos K
  have h1 : equiangularSubAngle K ⟨K - 1, Nat.sub_lt hK zero_lt_one⟩ 1 = Real.pi / 4 := by
    rw [equiangularSubAngle_def]; dsimp only
    rw [Nat.cast_sub (show 1 ≤ K from hK), Nat.cast_one]; field_simp [hKr.ne']; ring
  rw [h1, clampedTan_eq_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩,
    Real.tan_pi_div_four]
private theorem equiangularSubRef_arctan_clampedTan (K : ℕ) [NeZero K] (k : Fin K) {s : ℝ}
    (hs : s ∈ Icc (-1 : ℝ) 1) :
    equiangularSubRef K k (Real.arctan (clampedTan (equiangularSubAngle K k s))) = s := by
  have hα := equiangularSubAngle_mem_Icc K k hs
  rw [clampedTan_eq_tan ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩,
    Real.arctan_tan (by linarith [hα.1, Real.pi_pos]) (by linarith [hα.2, Real.pi_pos]),
    equiangularSubRef_equiangularSubAngle]
/-- Global $C^1$ smoothness of `equiangularElemInvRefMap a K m`. -/
theorem contDiff_equiangularElemInvRefMap (a : ℝ) (K : ℕ) (m : CubedSphereElem K) :
    ContDiff ℝ 1 (equiangularElemInvRefMap a K m) := by
  have hpair : ContDiff ℝ 1 (fun ξ : Fin 2 → ℝ ↦
      (toLp 2 ![equiangularSubTan K m.2.1 (ξ 0), equiangularSubTan K m.2.2 (ξ 1)] : ℝ²)) := by
    rw [contDiff_piLp]; intro c; fin_cases c
    · exact (contDiff_equiangularSubTan K m.2.1).comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 0)
    · exact (contDiff_equiangularSubTan K m.2.2).comp (contDiff_apply ℝ (fun _ : Fin 2 ↦ ℝ) 1)
  exact (EuclideanSpace.equiv (Fin 3) ℝ).contDiff.comp ((contDiff_gnomonicChart a m.1 1).comp hpair)
/-- Left-inverse property of `equiangularElemRefMap` on `refSquare`. -/
theorem left_inv_equiangularElemRefMap {a : ℝ} (ha : 0 < a) (K : ℕ) [NeZero K]
    (m : CubedSphereElem K) {ξ : Fin 2 → ℝ} (hξ : ξ ∈ refSquare) :
    equiangularElemRefMap K m (equiangularElemInvRefMap a K m ξ) = ξ := by
  ext c; fin_cases c <;> simp [equiangularElemRefMap, equiangularElemInvRefMap,
    equiangularInv_def, gnomonicInv_gnomonicChart ha,
    equiangularSubRef_arctan_clampedTan K m.2.1 hξ.1,
    equiangularSubRef_arctan_clampedTan K m.2.2 hξ.2]
private theorem hasFDerivAt_subTan_proj (K : ℕ) (k : Fin K) (i : Fin 2) (ξ : Fin 2 → ℝ) :
    HasFDerivAt (fun s : Fin 2 → ℝ ↦ equiangularSubTan K k (s i))
      (deriv (equiangularSubTan K k) (ξ i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i) ξ := by
  let pr := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 2 ↦ ℝ) i
  change HasFDerivAt (equiangularSubTan K k ∘ pr) _ ξ
  exact (((contDiff_equiangularSubTan K k).differentiable one_ne_zero
    (ξ i)).hasDerivAt.comp_hasFDerivAt ξ pr.hasFDerivAt).congr_fderiv (by ext v; simp [pr])
private theorem equiangular_covVec (a : ℝ) (K : ℕ) (m : CubedSphereElem K) (ξ : Fin 2 → ℝ) :
    let η : ℝ² := toLp 2 ![equiangularSubTan K m.2.1 (ξ 0), equiangularSubTan K m.2.2 (ξ 1)]
    covVec1 (equiangularElemInvRefMap a K m) ξ =
        deriv (equiangularSubTan K m.2.1) (ξ 0) •
          (paramTangent (gnomonicChart a m.1) η 0).ofLp ∧
      covVec2 (equiangularElemInvRefMap a K m) ξ =
        deriv (equiangularSubTan K m.2.2) (ξ 1) •
          (paramTangent (gnomonicChart a m.1) η 1).ofLp := by
  intro η
  have hd_pair := (((hasFDerivAt_subTan_proj K m.2.1 0 ξ).smul_const
      (EuclideanSpace.single 0 (1 : ℝ))).fun_add
      ((hasFDerivAt_subTan_proj K m.2.2 1 ξ).smul_const
        (EuclideanSpace.single 1 (1 : ℝ)))).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun s ↦
        (by ext c; fin_cases c <;> simp [EuclideanSpace.single] :
          (toLp 2 ![equiangularSubTan K m.2.1 (s 0), equiangularSubTan K m.2.2 (s 1)] : ℝ²) = _))
  have hcomp1 := ((contDiff_gnomonicChart a m.1 1).differentiable one_ne_zero η).hasFDerivAt.comp
    ξ hd_pair
  have hk_fderiv (k : Fin 3) : HasFDerivAt (fun s ↦ equiangularElemInvRefMap a K m s k) _ ξ :=
    ((PiLp.proj 2 (fun _ : Fin 3 ↦ ℝ) k).hasFDerivAt.comp ξ hcomp1).congr_of_eventuallyEq
      (Filter.Eventually.of_forall fun _ ↦ rfl)
  exact ⟨by ext k; rw [covVec1_apply, (hk_fderiv k).fderiv]; simp [paramTangent_def],
    by ext k; rw [covVec2_apply, (hk_fderiv k).fderiv]; simp [paramTangent_def]⟩
private theorem norm_toLp_sq_eq_dotProduct (v : Fin 3 → ℝ) : v ⬝ᵥ v = ‖(toLp 2 v : ℝ³)‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
private theorem equiangular_cross_and_normal {a : ℝ} (ha : 0 < a) (K : ℕ) [NeZero K]
    (m : CubedSphereElem K) (ξ : Fin 2 → ℝ) :
    let rInv := equiangularElemInvRefMap a K m
    crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) ≠ 0 ∧
      elemUnitNormal rInv ξ = sphereUnitNormal (rInv ξ) := by
  intro rInv
  let η : ℝ² := toLp 2 ![equiangularSubTan K m.2.1 (ξ 0), equiangularSubTan K m.2.2 (ξ 1)]
  obtain ⟨hc1, hc2⟩ := equiangular_covVec a K m ξ
  set c := deriv (equiangularSubTan K m.2.1) (ξ 0) * deriv (equiangularSubTan K m.2.2) (ξ 1)
  have hc_pos : 0 < c := mul_pos (deriv_equiangularSubTan_pos K m.2.1 (ξ 0))
    (deriv_equiangularSubTan_pos K m.2.2 (ξ 1))
  let w := (normalCross (gnomonicChart a m.1) η).ofLp
  have hcross_eq : crossProduct (covVec1 rInv ξ) (covVec2 rInv ξ) = c • w := by
    change crossProduct (covVec1 (equiangularElemInvRefMap a K m) ξ)
      (covVec2 (equiangularElemInvRefMap a K m) ξ) = c • w
    rw [hc1, hc2, LinearMap.map_smul₂, map_smul, smul_smul]; rfl
  have hw_norm_pos := norm_normalCross_gnomonicChart_pos ha m.1 η
  have hw_ne : w ≠ 0 := fun h0 ↦
    normalCross_gnomonicChart_ne_zero ha m.1 η (WithLp.ofLp_injective 2 h0)
  refine ⟨by rw [hcross_eq]; exact smul_ne_zero hc_pos.ne' hw_ne, ?_⟩
  have hjac : elemJacobian rInv ξ = c * ‖normalCross (gnomonicChart a m.1) η‖ := by
    rw [elemJacobian_def, hcross_eq, smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul,
      norm_toLp_sq_eq_dotProduct w]
    have hsq : c * (c * ‖(toLp 2 w : ℝ³)‖ ^ 2) =
        (c * ‖normalCross (gnomonicChart a m.1) η‖) ^ 2 := by
      change c * (c * ‖normalCross (gnomonicChart a m.1) η‖ ^ 2) = _; ring
    rw [hsq, Real.sqrt_sq (mul_pos hc_pos hw_norm_pos).le]
  rw [elemUnitNormal_def, hjac, hcross_eq, mul_inv, smul_smul,
    show c⁻¹ * ‖normalCross (gnomonicChart a m.1) η‖⁻¹ * c =
      ‖normalCross (gnomonicChart a m.1) η‖⁻¹ by field_simp [hc_pos.ne']]
  exact (sphereUnitNormal_gnomonicChart ha m.1 η).symm
/-- Nonvanishing covariant normal cross product of `equiangularElemInvRefMap` on `refSquare`. -/
theorem cross_ne_zero_equiangularElemInvRefMap {a : ℝ} (ha : 0 < a) (K : ℕ) [NeZero K]
    (m : CubedSphereElem K) {ξ : Fin 2 → ℝ} (_ : ξ ∈ refSquare) :
    crossProduct (covVec1 (equiangularElemInvRefMap a K m) ξ)
      (covVec2 (equiangularElemInvRefMap a K m) ξ) ≠ 0 :=
  (equiangular_cross_and_normal ha K m ξ).1
private noncomputable def refSideCurve (s : Fin 4) (τ : ℝ) : Fin 2 → ℝ :=
  match s with | 0 => ![1, τ] | 1 => ![-1, τ] | 2 => ![τ, 1] | 3 => ![τ, -1]
private theorem bdryRefPoint_eq_refSideCurve {p : ℕ} [NeZero p] (s : Fin 4) (j : Fin (p + 1)) :
    bdryRefPoint p s j = refSideCurve s (gllRefNodes p j) := by
  have hp : 1 ≤ p := Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)
  fin_cases s <;> ext c <;> fin_cases c <;>
    simp [bdryRefPoint_def, refSideCurve, gllRefNodes_zero, gllRefNodes_last hp]
private noncomputable def sideCurveDeriv (rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)) (s : Fin 4)
    (τ : ℝ) : Fin 3 → ℝ := fun k ↦ deriv (fun t ↦ rInv (refSideCurve s t) k) τ
private theorem hasDerivAt_affine2 (c v : Fin 2 → ℝ) (τ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c + t • v) v τ := by
  simpa using ((hasDerivAt_id τ).smul_const v).const_add c
private theorem hasDerivAt_refSideCurve (s : Fin 4) (τ : ℝ) :
    HasDerivAt (refSideCurve s)
      (match s with | 0 | 1 => Pi.single 1 1 | 2 | 3 => Pi.single 0 1) τ := by
  refine (hasDerivAt_affine2 (refSideCurve s 0) _ τ).congr_of_eventuallyEq
    (Filter.Eventually.of_forall fun t ↦ ?_)
  fin_cases s <;> ext c <;> fin_cases c <;> simp [refSideCurve]
private theorem sideCurveDeriv_eq_covVec {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hr : ContDiff ℝ 1 rInv) (s : Fin 4) (τ : ℝ) :
    sideCurveDeriv rInv s τ =
      match s with
      | 0 | 1 => covVec2 rInv (refSideCurve s τ)
      | 2 | 3 => covVec1 rInv (refSideCurve s τ) := by
  ext k
  have hdk : DifferentiableAt ℝ (fun x ↦ rInv x k) (refSideCurve s τ) :=
    ((contDiff_apply ℝ (fun _ : Fin 3 ↦ ℝ) k).comp hr).differentiable one_ne_zero _
  have hc := hdk.hasFDerivAt.comp_hasDerivAt τ (hasDerivAt_refSideCurve s τ)
  change deriv ((fun x ↦ rInv x k) ∘ refSideCurve s) τ = _; rw [hc.deriv]; fin_cases s <;> rfl
private theorem crossProduct_anticomm_fin3 (u v : Fin 3 → ℝ) :
    crossProduct u v = -crossProduct v u := by ext k; fin_cases k <;> simp [cross_apply] <;> ring
private def meshSideSign (s : Fin 4) : ℝ := match s with | 0 => 1 | 1 => -1 | 2 => -1 | 3 => 1
private theorem meshSideSign_cubedSphereSeam (q : Fin 6 × Fin 4) :
    meshSideSign (cubedSphereSeam q).2 = -meshSideSign q.2 := by
  rw [cubedSphereSeam_def]; rcases q with ⟨face, s⟩
  fin_cases face <;> fin_cases s <;> norm_num [meshSideSign]
private theorem meshSideSign_cubedSphereMeshSeam (K : ℕ) [NeZero K]
    (e : CubedSphereElem K × Fin 4) :
    meshSideSign (cubedSphereMeshSeam K e).2 = -meshSideSign e.2 := by
  rcases e with ⟨⟨face, k₀, k₁⟩, s⟩
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  all_goals (first | rw [cubedSphereMeshSeam_zero] | rw [cubedSphereMeshSeam_one] |
    rw [cubedSphereMeshSeam_two] | rw [cubedSphereMeshSeam_three])
  all_goals split_ifs <;> [norm_num [meshSideSign]; exact meshSideSign_cubedSphereSeam _]
private theorem edgeMetricFactor_eq_sideCurveDeriv {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hr : ContDiff ℝ 1 rInv) (s : Fin 4) (τ : ℝ) :
    edgeMetricFactor rInv s (refSideCurve s τ) =
      Real.sqrt (sideCurveDeriv rInv s τ ⬝ᵥ sideCurveDeriv rInv s τ) := by
  rw [sideCurveDeriv_eq_covVec hr s τ]; fin_cases s <;> rfl
private theorem outwardConormal_eq_sideCurveDeriv {rInv : (Fin 2 → ℝ) → (Fin 3 → ℝ)}
    (hr : ContDiff ℝ 1 rInv) (s : Fin 4) (τ : ℝ) :
    outwardConormal rInv s (refSideCurve s τ) = meshSideSign s •
      ((Real.sqrt (sideCurveDeriv rInv s τ ⬝ᵥ sideCurveDeriv rInv s τ))⁻¹ •
        crossProduct (sideCurveDeriv rInv s τ) (elemUnitNormal rInv (refSideCurve s τ))) := by
  rw [sideCurveDeriv_eq_covVec hr s τ]
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, outwardConormal_zero,
    outwardConormal_one, outwardConormal_two, outwardConormal_three, meshSideSign, one_smul,
    neg_one_smul]
  · rw [crossProduct_anticomm_fin3, smul_neg]
  · rw [crossProduct_anticomm_fin3, smul_neg, neg_neg]
private theorem equiangular_panelBdry_sideCurve (a : ℝ) (K : ℕ) [NeZero K] (face : Fin 6)
    (s : Fin 4) (k : Fin K) (τ : ℝ) :
    equiangularElemInvRefMap a K (panelBdryElem K face s k) (refSideCurve s τ) =
      (gnomonicChart a face
        (boxSideParam ![-1, -1] ![1, 1] s (clampedTan (equiangularSubAngle K k τ)))).ofLp := by
  fin_cases s <;> dsimp only [panelBdryElem, refSideCurve, equiangularElemInvRefMap] <;>
    congr 2 <;> ext c <;> fin_cases c <;>
    simp [clampedTan_subAngle_right K, clampedTan_subAngle_left K]
private theorem clampedTan_subAngle_pred_adj (K : ℕ) {k : Fin K} (h : 0 < k.1) :
    clampedTan (equiangularSubAngle K k (-1)) =
      clampedTan (equiangularSubAngle K ⟨k.1 - 1, by omega⟩ 1) := by
  have hadj := clampedTan_subAngle_adj K ⟨k.1 - 1, by omega⟩ (by dsimp only; have := k.2; omega)
  exact (fin_sub_add_one h ▸ hadj).symm
private theorem equiangular_seam_sideCurve_eq (a : ℝ) (K : ℕ) [NeZero K]
    (e : CubedSphereElem K × Fin 4) (τ : ℝ) :
    equiangularElemInvRefMap a K e.1 (refSideCurve e.2 τ) =
      equiangularElemInvRefMap a K (cubedSphereMeshSeam K e).1
        (refSideCurve (cubedSphereMeshSeam K e).2 τ) := by
  rcases e with ⟨⟨face, k₀, k₁⟩, s⟩
  have hint {a₀ b₀ a₁ b₁ : Fin K} {s₁ s₂ : Fin 4}
      (h0 : clampedTan (equiangularSubAngle K a₀ (refSideCurve s₁ τ 0)) =
        clampedTan (equiangularSubAngle K b₀ (refSideCurve s₂ τ 0)))
      (h1 : clampedTan (equiangularSubAngle K a₁ (refSideCurve s₁ τ 1)) =
        clampedTan (equiangularSubAngle K b₁ (refSideCurve s₂ τ 1))) :
      equiangularElemInvRefMap a K (face, a₀, a₁) (refSideCurve s₁ τ) =
        equiangularElemInvRefMap a K (face, b₀, b₁) (refSideCurve s₂ τ) := by
    dsimp only [equiangularElemInvRefMap]; rw [h0, h1]
  fin_cases s <;> simp only [Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk]
  · rw [cubedSphereMeshSeam_zero]; split_ifs with h
    · exact hint (clampedTan_subAngle_adj K k₀ h) rfl
    · rw [show (face, k₀, k₁) = panelBdryElem K face 0 k₁ by
        simp [panelBdryElem, fin_eq_last_of_not_lt h], equiangular_panelBdry_sideCurve,
        equiangular_panelBdry_sideCurve, gnomonicChart_boxSideParam_seam a (face, 0) _]
  · rw [cubedSphereMeshSeam_one]; split_ifs with h
    · exact hint (clampedTan_subAngle_pred_adj K h) rfl
    · rw [show (face, k₀, k₁) = panelBdryElem K face 1 k₁ by
        simp [panelBdryElem, fin_eq_zero_of_not_pos h], equiangular_panelBdry_sideCurve,
        equiangular_panelBdry_sideCurve, gnomonicChart_boxSideParam_seam a (face, 1) _]
  · rw [cubedSphereMeshSeam_two]; split_ifs with h
    · exact hint rfl (clampedTan_subAngle_adj K k₁ h)
    · rw [show (face, k₀, k₁) = panelBdryElem K face 2 k₀ by
        simp [panelBdryElem, fin_eq_last_of_not_lt h], equiangular_panelBdry_sideCurve,
        equiangular_panelBdry_sideCurve, gnomonicChart_boxSideParam_seam a (face, 2) _]
  · rw [cubedSphereMeshSeam_three]; split_ifs with h
    · exact hint rfl (clampedTan_subAngle_pred_adj K h)
    · rw [show (face, k₀, k₁) = panelBdryElem K face 3 k₀ by
        simp [panelBdryElem, fin_eq_zero_of_not_pos h], equiangular_panelBdry_sideCurve,
        equiangular_panelBdry_sideCurve, gnomonicChart_boxSideParam_seam a (face, 3) _]
/-- Conforming seam node, unit-normal, metric-factor, and outward-conormal properties of
`equiangularElemInvRefMap` across `cubedSphereMeshSeam`. -/
theorem seam_equiangularElemInvRefMap_props {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K] [NeZero p]
    (e : CubedSphereElem K × Fin 4) (j : Fin (p + 1)) :
    let e' := cubedSphereMeshSeam K e
    equiangularElemInvRefMap a K e.1 (bdryRefPoint p e.2 j) + 0 =
        equiangularElemInvRefMap a K e'.1 (bdryRefPoint p e'.2 j) ∧
      elemUnitNormal (equiangularElemInvRefMap a K e.1) (bdryRefPoint p e.2 j) =
        elemUnitNormal (equiangularElemInvRefMap a K e'.1) (bdryRefPoint p e'.2 j) ∧
      edgeMetricFactor (equiangularElemInvRefMap a K e.1) e.2 (bdryRefPoint p e.2 j) =
        edgeMetricFactor (equiangularElemInvRefMap a K e'.1) e'.2 (bdryRefPoint p e'.2 j) ∧
      outwardConormal (equiangularElemInvRefMap a K e'.1) e'.2 (bdryRefPoint p e'.2 j) =
        -outwardConormal (equiangularElemInvRefMap a K e.1) e.2 (bdryRefPoint p e.2 j) := by
  intro e'; let τ := gllRefNodes p j
  have hpt := equiangular_seam_sideCurve_eq a K e τ
  have hder : sideCurveDeriv (equiangularElemInvRefMap a K e.1) e.2 τ =
      sideCurveDeriv (equiangularElemInvRefMap a K e'.1) e'.2 τ := by
    ext k; exact congr_fun (congrArg deriv (funext fun t ↦
      congr_fun (equiangular_seam_sideCurve_eq a K e t) k)) τ
  have hn_eq : elemUnitNormal (equiangularElemInvRefMap a K e.1) (bdryRefPoint p e.2 j) =
      elemUnitNormal (equiangularElemInvRefMap a K e'.1) (bdryRefPoint p e'.2 j) := by
    rw [(equiangular_cross_and_normal ha K e.1 _).2, (equiangular_cross_and_normal ha K e'.1 _).2,
      bdryRefPoint_eq_refSideCurve, bdryRefPoint_eq_refSideCurve, hpt]
  have hn_curve : elemUnitNormal (equiangularElemInvRefMap a K e'.1) (refSideCurve e'.2 τ) =
      elemUnitNormal (equiangularElemInvRefMap a K e.1) (refSideCurve e.2 τ) := by
    rw [← bdryRefPoint_eq_refSideCurve (p := p), ← bdryRefPoint_eq_refSideCurve (p := p), hn_eq]
  refine ⟨by rw [add_zero, bdryRefPoint_eq_refSideCurve, bdryRefPoint_eq_refSideCurve, hpt], hn_eq,
    by rw [bdryRefPoint_eq_refSideCurve, bdryRefPoint_eq_refSideCurve,
         edgeMetricFactor_eq_sideCurveDeriv (contDiff_equiangularElemInvRefMap a K e.1),
         edgeMetricFactor_eq_sideCurveDeriv (contDiff_equiangularElemInvRefMap a K e'.1), hder],
    by rw [bdryRefPoint_eq_refSideCurve, bdryRefPoint_eq_refSideCurve,
         outwardConormal_eq_sideCurveDeriv (contDiff_equiangularElemInvRefMap a K e'.1),
         outwardConormal_eq_sideCurveDeriv (contDiff_equiangularElemInvRefMap a K e.1),
         hder.symm, hn_curve, meshSideSign_cubedSphereMeshSeam K e, neg_smul]⟩
/-- **Conforming $6 \times K \times K$ equi-angular cubed-sphere `CurvilinearDGMesh p`** on
`sphereSurface a` ($a > 0$, $K \ge 1$, $p \ge 1$). -/
@[expose] noncomputable def equiangularCubedSphereMesh {a : ℝ} (ha : 0 < a) (K : ℕ) [NeZero K]
    (p : ℕ) [NeZero p] : CurvilinearDGMesh p where
  Elem := CubedSphereElem K; instFintype := inferInstance; instDecidableEq := inferInstance
  nonempty_elem := inferInstance; invRefMap := equiangularElemInvRefMap a K
  refMap := equiangularElemRefMap K; contDiff_invRefMap := contDiff_equiangularElemInvRefMap a K
  left_inv_refMap := left_inv_equiangularElemRefMap ha K
  cross_ne_zero := cross_ne_zero_equiangularElemInvRefMap ha K
  seam := cubedSphereMeshSeam K; nodeMap _ j := j; seamOffset _ := 0
  isPlusSide := cubedSphereIsPlusSide K; seam_involutive := cubedSphereMeshSeam_involutive K
  seam_ne_self := cubedSphereMeshSeam_ne_self K; isPlusSide_seam := cubedSphereIsPlusSide_seam K
  nodeMap_involutive _ _ := rfl; weight_nodeMap _ _ := rfl; seamOffset_seam _ := neg_zero.symm
  seam_invRefMap_eq e j := (seam_equiangularElemInvRefMap_props ha K p e j).1
  seam_elemUnitNormal_eq e j := (seam_equiangularElemInvRefMap_props ha K p e j).2.1
  seam_edgeMetricFactor_eq e j := (seam_equiangularElemInvRefMap_props ha K p e j).2.2.1
  seam_outwardConormal_neg e j := (seam_equiangularElemInvRefMap_props ha K p e j).2.2.2
/-- Data-field characterization of `equiangularCubedSphereMesh`. -/
theorem equiangularCubedSphereMesh_def {a : ℝ} (ha : 0 < a) (K p : ℕ) [NeZero K] [NeZero p] :
    let M := equiangularCubedSphereMesh ha K p
    M.Elem = CubedSphereElem K ∧ M.invRefMap = equiangularElemInvRefMap a K ∧
      M.refMap = equiangularElemRefMap K ∧ M.seam = cubedSphereMeshSeam K ∧
      (∀ e j, M.nodeMap e j = j) ∧ (∀ e, M.seamOffset e = 0) ∧
      M.isPlusSide = cubedSphereIsPlusSide K :=
  ⟨rfl, rfl, rfl, rfl, fun _ _ ↦ rfl, fun _ ↦ rfl, rfl⟩

/-! ### 4. Spherical Covering, Outward Normals, SBP, and Concrete Resolutions -/

/-- Open reference square $(-1, 1)^2 \subset \mathbb{R}^2$. -/
def openRefSquare : Set (Fin 2 → ℝ) := {ξ | ξ 0 ∈ Ioo (-1 : ℝ) 1 ∧ ξ 1 ∈ Ioo (-1 : ℝ) 1}
private theorem equiangularSubTan_cover (K : ℕ) [NeZero K] {t : ℝ} (ht : t ∈ Icc (-1 : ℝ) 1) :
    ∃ k : Fin K, ∃ s ∈ Icc (-1 : ℝ) 1, equiangularSubTan K k s = t := by
  let α := Real.arctan t
  have hα_open : α ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨Real.neg_pi_div_two_lt_arctan t, Real.arctan_lt_pi_div_two t⟩
  have hα_Icc : α ∈ Icc (-(Real.pi / 4)) (Real.pi / 4) :=
    ⟨(Real.strictMonoOn_tan.le_iff_le ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
        hα_open).mp (by rw [Real.tan_neg, Real.tan_pi_div_four, Real.tan_arctan]; exact ht.1),
     (Real.strictMonoOn_tan.le_iff_le hα_open
        ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩).mp
        (by rw [Real.tan_pi_div_four, Real.tan_arctan]; exact ht.2)⟩
  have hΔ := delta_angle_pos K; have hK : 0 < K := Nat.pos_of_ne_zero (NeZero.ne K)
  have hKr := real_K_pos K; let u := (α + Real.pi / 4) / (Real.pi / (2 * (K : ℝ)))
  have hu0 : 0 ≤ u := div_nonneg (by linarith [hα_Icc.1]) hΔ.le
  have huK : u ≤ K := (div_le_iff₀ hΔ).mpr (by
    have : (K : ℝ) * (Real.pi / (2 * (K : ℝ))) = Real.pi / 2 := by field_simp [hKr.ne']
    linarith [hα_Icc.2])
  let n := min ⌊u⌋₊ (K - 1)
  have hk_bounds : 0 ≤ u - (n : ℝ) ∧ u - (n : ℝ) ≤ 1 := by
    dsimp only [n]; rcases le_or_gt ⌊u⌋₊ (K - 1) with hle | hgt
    · rw [min_eq_left hle]
      exact ⟨by linarith [Nat.floor_le hu0], by linarith [Nat.lt_floor_add_one u]⟩
    · rw [min_eq_right hgt.le]
      have hu_eq : u = K := le_antisymm huK
        (le_trans (by exact_mod_cast (show K ≤ ⌊u⌋₊ by omega)) (Nat.floor_le hu0))
      rw [hu_eq, Nat.cast_sub (show 1 ≤ K from hK), Nat.cast_one]; exact ⟨by linarith, by linarith⟩
  let k : Fin K := ⟨n, lt_of_le_of_lt (min_le_right _ _) (Nat.sub_lt hK zero_lt_one)⟩
  have hs_mem : equiangularSubRef K k α ∈ Icc (-1 : ℝ) 1 := by
    dsimp only [equiangularSubRef, k]; change -1 ≤ 2 * (u - (n : ℝ)) - 1 ∧ 2 * (u - (n : ℝ)) - 1 ≤ 1
    exact ⟨by linarith [hk_bounds.1], by linarith [hk_bounds.2]⟩
  refine ⟨k, equiangularSubRef K k α, hs_mem, ?_⟩; dsimp only [equiangularSubTan]
  rw [equiangularSubAngle_equiangularSubRef, clampedTan_eq_tan
    ⟨by linarith [hα_Icc.1, Real.pi_pos], by linarith [hα_Icc.2, Real.pi_pos]⟩, Real.tan_arctan]
private theorem equiangularSubTan_mem_Ioo (K : ℕ) [NeZero K] (k : Fin K) {s : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) : equiangularSubTan K k s ∈ Ioo (-1 : ℝ) 1 := by
  have hα := equiangularSubAngle_mem_Ioo K k hs
  have hα2 : equiangularSubAngle K k s ∈ Ioo (-(Real.pi / 2)) (Real.pi / 2) :=
    ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
  dsimp only [equiangularSubTan]
  rw [clampedTan_eq_tan ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩, mem_Ioo,
    show (-1 : ℝ) = Real.tan (-(Real.pi / 4)) by rw [Real.tan_neg, Real.tan_pi_div_four],
    ← Real.tan_pi_div_four]
  exact ⟨Real.strictMonoOn_tan ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα2 hα.1,
    Real.strictMonoOn_tan hα2 ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩ hα.2⟩
private theorem equiangularSubTan_disjoint_Ioo (K : ℕ) [NeZero K] {k k' : Fin K} {s s' : ℝ}
    (hs : s ∈ Ioo (-1 : ℝ) 1) (hs' : s' ∈ Ioo (-1 : ℝ) 1)
    (heq : equiangularSubTan K k s = equiangularSubTan K k' s') : k = k' := by
  have hα := equiangularSubAngle_mem_Ioo K k hs; have hα' := equiangularSubAngle_mem_Ioo K k' hs'
  dsimp only [equiangularSubTan] at heq
  rw [clampedTan_eq_tan ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩,
    clampedTan_eq_tan ⟨by linarith [hα'.1, Real.pi_pos], by linarith [hα'.2, Real.pi_pos]⟩] at heq
  have hang_eq := Real.strictMonoOn_tan.injOn
    ⟨by linarith [hα.1, Real.pi_pos], by linarith [hα.2, Real.pi_pos]⟩
    ⟨by linarith [hα'.1, Real.pi_pos], by linarith [hα'.2, Real.pi_pos]⟩ heq
  rw [equiangularSubAngle_def, equiangularSubAngle_def] at hang_eq
  have haff : (k.1 : ℝ) + (s + 1) / 2 = (k'.1 : ℝ) + (s' + 1) / 2 :=
    mul_left_cancel₀ (delta_angle_pos K).ne' (by linarith)
  apply Fin.ext; rcases lt_trichotomy k.1 k'.1 with hlt | he | hgt
  · linarith [show (k.1 : ℝ) + 1 ≤ k'.1 by exact_mod_cast hlt, hs.2, hs'.1]
  · exact he
  · linarith [show (k'.1 : ℝ) + 1 ≤ k.1 by exact_mod_cast hgt, hs'.2, hs.1]
/-- Every point in `ElemDomain` of `equiangularCubedSphereMesh` lies on `sphereSurface a`. -/
theorem equiangularCubedSphereMesh_elemDomain_subset {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] (m : (equiangularCubedSphereMesh ha K p).Elem) :
    ElemDomain (equiangularCubedSphereMesh ha K p) m ⊆ sphereSurface a := by
  rintro _ ⟨_, -, rfl⟩; exact gnomonicChart_mem_sphereSurface a m.1 _
/-- Every GLL collocation node of `equiangularCubedSphereMesh` lies on `sphereSurface a`. -/
theorem gllPhysNode_mem_sphereSurface_equiangular {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] (m : (equiangularCubedSphereMesh ha K p).Elem) (i j : Fin (p + 1)) :
    (gllPhysNode (equiangularCubedSphereMesh ha K p) m i j : Fin 3 → ℝ) ∈ sphereSurface a :=
  equiangularCubedSphereMesh_elemDomain_subset ha K p m
    (gllPhysNode (equiangularCubedSphereMesh ha K p) m i j).2
/-- The $6 \times K \times K$ elements of `equiangularCubedSphereMesh` cover `sphereSurface a`. -/
theorem iUnion_elemDomain_equiangularCubedSphereMesh {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] :
    (⋃ m : (equiangularCubedSphereMesh ha K p).Elem,
      ElemDomain (equiangularCubedSphereMesh ha K p) m) = sphereSurface a := by
  ext x; constructor
  · rw [mem_iUnion]; rintro ⟨m, hm⟩; exact equiangularCubedSphereMesh_elemDomain_subset ha K p m hm
  · intro hx; rw [sphereSurface_eq_iUnion_gnomonicChart ha, mem_iUnion] at hx
    rcases hx with ⟨face, _, ⟨η, hη, rfl⟩, rfl⟩
    obtain ⟨k₀, s₀, hs₀, hφ₀⟩ := equiangularSubTan_cover K hη.1
    obtain ⟨k₁, s₁, hs₁, hφ₁⟩ := equiangularSubTan_cover K hη.2
    rw [mem_iUnion]; refine ⟨(face, k₀, k₁), ![s₀, s₁], ⟨hs₀, hs₁⟩, ?_⟩
    change (gnomonicChart a face (toLp 2
      ![equiangularSubTan K k₀ s₀, equiangularSubTan K k₁ s₁])).ofLp = (gnomonicChart a face η).ofLp
    congr 2; ext c; fin_cases c <;> simp [hφ₀, hφ₁]
/-- Distinct elements of `equiangularCubedSphereMesh` have pairwise disjoint open interiors. -/
theorem pairwise_disjoint_openElem_equiangularCubedSphereMesh {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] :
    Pairwise fun m m' : (equiangularCubedSphereMesh ha K p).Elem ↦
      Disjoint ((equiangularCubedSphereMesh ha K p).invRefMap m '' openRefSquare)
        ((equiangularCubedSphereMesh ha K p).invRefMap m' '' openRefSquare) := by
  rintro ⟨face, k₀, k₁⟩ ⟨face', k₀', k₁'⟩ hne
  rw [Set.disjoint_left]; rintro x ⟨ξ, hξ, rfl⟩ ⟨ξ', hξ', heq⟩; apply hne
  let η : ℝ² := toLp 2 ![equiangularSubTan K k₀ (ξ 0), equiangularSubTan K k₁ (ξ 1)]
  let η' : ℝ² := toLp 2 ![equiangularSubTan K k₀' (ξ' 0), equiangularSubTan K k₁' (ξ' 1)]
  have hη : η ∈ openParamBox ![-1, -1] ![1, 1] :=
    ⟨equiangularSubTan_mem_Ioo K k₀ hξ.1, equiangularSubTan_mem_Ioo K k₁ hξ.2⟩
  have hη' : η' ∈ openParamBox ![-1, -1] ![1, 1] :=
    ⟨equiangularSubTan_mem_Ioo K k₀' hξ'.1, equiangularSubTan_mem_Ioo K k₁' hξ'.2⟩
  have hchart : gnomonicChart a face η = gnomonicChart a face' η' :=
    WithLp.ofLp_injective 2 heq.symm
  have hface : face = face' := by
    by_contra hf; exact Set.disjoint_left.mp (pairwise_disjoint_openImage_gnomonicChart ha hf)
      ⟨η, hη, rfl⟩ ⟨η', hη', hchart.symm⟩
  subst hface; have hη_eq : η = η' := injective_gnomonicChart ha face hchart
  rw [equiangularSubTan_disjoint_Ioo K hξ.1 hξ'.1 (congr_fun (congrArg WithLp.ofLp hη_eq) 0),
    equiangularSubTan_disjoint_Ioo K hξ.2 hξ'.2 (congr_fun (congrArg WithLp.ofLp hη_eq) 1)]
/-- At every GLL node of `equiangularCubedSphereMesh`, `nodalSurfNormal` is `sphereUnitNormal`. -/
theorem nodalSurfNormal_equiangularCubedSphereMesh {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] (m : (equiangularCubedSphereMesh ha K p).Elem) (i j : Fin (p + 1)) :
    nodalSurfNormal (equiangularCubedSphereMesh ha K p) m i j =
      sphereUnitNormal (gllPhysNode (equiangularCubedSphereMesh ha K p) m i j : Fin 3 → ℝ) :=
  (equiangular_cross_and_normal ha K m _).2
/-- On every element of `equiangularCubedSphereMesh`, `surfNormalField` is `sphereUnitNormal`. -/
theorem surfNormalField_equiangularCubedSphereMesh {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] (m : (equiangularCubedSphereMesh ha K p).Elem)
    (x : ElemDomain (equiangularCubedSphereMesh ha K p) m) :
    surfNormalField (equiangularCubedSphereMesh ha K p) m x = sphereUnitNormal x.1 := by
  obtain ⟨_, hinv⟩ := refMap_mem_refSquare_and_inv (equiangularCubedSphereMesh ha K p) m x
  exact (equiangular_cross_and_normal ha K m _).2.trans (congrArg sphereUnitNormal hinv)
/-- Element-wise discrete summation-by-parts identity on `equiangularCubedSphereMesh`. -/
theorem equiangularCubedSphereMesh_element_sbp {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] (m : (equiangularCubedSphereMesh ha K p).Elem)
    (ϕ : dgScalarSpace (equiangularCubedSphereMesh ha K p))
    (w : dgVectorSpace (equiangularCubedSphereMesh ha K p)) :
    let M := equiangularCubedSphereMesh ha K p
    elemScalarInner M m (nodalScalar M ϕ m) (discreteDiv M (nodalVec M w) m) +
      elemVecInner M m (discreteGrad M (nodalScalar M ϕ) m) (nodalVec M w m) =
      elemBdryInner M m (fun i j ↦ nodalScalar M ϕ m i j • nodalVec M w m i j) :=
  element_sbp (Nat.one_le_iff_ne_zero.mpr (NeZero.ne p)) (equiangularCubedSphereMesh ha K p) m ϕ w
/-- Cardinality `6 * K * K` of `equiangularCubedSphereMesh ha K p`. -/
@[simp] theorem card_elem_equiangularCubedSphereMesh {a : ℝ} (ha : 0 < a) (K p : ℕ)
    [NeZero K] [NeZero p] :
    Fintype.card (equiangularCubedSphereMesh ha K p).Elem = 6 * K * K := card_cubedSphereElem K
/-- Coarse $6 \times 5 \times 5$ third-order ($p = 3$) equi-angular cubed-sphere mesh (`150`). -/
noncomputable abbrev equiangularCubedSphereMesh5x5 {a : ℝ} (ha : 0 < a) : CurvilinearDGMesh 3 :=
  equiangularCubedSphereMesh ha 5 3
/-- Medium $6 \times 16 \times 16$ third-order ($p = 3$) equi-angular cubed-sphere mesh (`1536`). -/
noncomputable abbrev equiangularCubedSphereMesh16x16 {a : ℝ} (ha : 0 < a) : CurvilinearDGMesh 3 :=
  equiangularCubedSphereMesh ha 16 3
/-- Fine $6 \times 64 \times 64$ third-order ($p = 3$) equi-angular cubed-sphere mesh (`24576`). -/
noncomputable abbrev equiangularCubedSphereMesh64x64 {a : ℝ} (ha : 0 < a) : CurvilinearDGMesh 3 :=
  equiangularCubedSphereMesh ha 64 3
/-- The $6 \times 5 \times 5$ cubed-sphere mesh has `150` elements. -/
theorem card_elem_equiangularCubedSphereMesh5x5 {a : ℝ} (ha : 0 < a) :
    Fintype.card (equiangularCubedSphereMesh5x5 ha).Elem = 150 := card_cubedSphereElem 5
/-- The $6 \times 16 \times 16$ cubed-sphere mesh has `1536` elements. -/
theorem card_elem_equiangularCubedSphereMesh16x16 {a : ℝ} (ha : 0 < a) :
    Fintype.card (equiangularCubedSphereMesh16x16 ha).Elem = 1536 := card_cubedSphereElem 16
/-- The $6 \times 64 \times 64$ cubed-sphere mesh has `24576` elements. -/
theorem card_elem_equiangularCubedSphereMesh64x64 {a : ℝ} (ha : 0 < a) :
    Fintype.card (equiangularCubedSphereMesh64x64 ha).Elem = 24576 := card_cubedSphereElem 64

end Papers.arxiv_2310_16237
