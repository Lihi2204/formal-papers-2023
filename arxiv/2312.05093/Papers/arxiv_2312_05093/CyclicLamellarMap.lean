module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Homero G. Díaz-Marín, Elifalet
   López-González, Osvaldo Osuna, "Potentials for solenoidal fields using the three-dimensional
   ${\varphi}$-harmonic cyclic algebra", arXiv:2312.05093, https://arxiv.org/abs/2312.05093.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Authors: Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Title: "Potentials for solenoidal fields using the three-dimensional φ-harmonic cyclic algebra",
arXiv:2312.05093 (v1), https://arxiv.org/abs/2312.05093.
Copyright © 2023 Homero G. Díaz-Marín, Elifalet López-González, Osvaldo Osuna.
Licensed under Creative Commons Attribution 4.0 International (CC BY 4.0):
https://creativecommons.org/licenses/by/4.0/
Legal code: https://creativecommons.org/licenses/by/4.0/legalcode
Provided without warranties of any kind (see Section 5, Disclaimer of Warranties, of CC BY 4.0).
Adaptation notice: This Lean 4 formalization is an AI-generated mathematical adaptation of the
source preprint; changes were made to express definitions, statements, and proofs in Lean 4.
Non-endorsement notice: Nothing in this adaptation constitutes or implies endorsement by the
original authors or licensors.
-/

public import Papers.arxiv_2312_05093.CyclicAlgebra

/-!
# The Lamellar Map, Orthogonal Basis, and Nodal Complex Isomorphism

Formalization of Lemma 1.1, Remark 1.1, the orthogonal basis $\{v_1, v_2, v_3\}$
(`\eqref{eq:vi}`, `\eqref{algebra:3Dv}`), Proposition 1.2 ($\Pi \simeq \mathbb{C}$), Remark 1.2,
and Lemma 1.2 from Section 1.1 of `arXiv:2312.05093v1`.

## Main declarations

- `Papers.arxiv_2312_05093.lamellarMap`, `Papers.arxiv_2312_05093.normalComp`,
  `Papers.arxiv_2312_05093.tangentialComp`,
  `Papers.arxiv_2312_05093.lamellarMap_tangentialComp`,
  `Papers.arxiv_2312_05093.ker_lamellarMap`,
  `Papers.arxiv_2312_05093.lamellarMap_eq_of_mem_nodalPlane`.
- `Papers.arxiv_2312_05093.cyclicBasisV1`, `Papers.arxiv_2312_05093.cyclicBasisV2`,
  `Papers.arxiv_2312_05093.cyclicBasisV3`, `Papers.arxiv_2312_05093.cyclicBasisV`,
  `Papers.arxiv_2312_05093.norm_cyclicBasisV1`, `Papers.arxiv_2312_05093.norm_cyclicBasisV2`,
  `Papers.arxiv_2312_05093.norm_cyclicBasisV3`.
- `Papers.arxiv_2312_05093.nodalSubalgebra`, `Papers.arxiv_2312_05093.nodalPlaneEquivComplex`,
  `Papers.arxiv_2312_05093.nodalPlaneRingEquivComplex`,
  `Papers.arxiv_2312_05093.nodalPlaneCLEComplex`.
- `Papers.arxiv_2312_05093.inner_lamellarMap_cyclicBasisV2_V3`,
  `Papers.arxiv_2312_05093.norm_lamellarMap_cyclicBasisV2`,
  `Papers.arxiv_2312_05093.norm_lamellarMap_cyclicBasisV3`,
  `Papers.arxiv_2312_05093.lamellarNodalEquiv`,
  `Papers.arxiv_2312_05093.map_nodalPlane_lamellarMap_eq_orthogonal`,
  `Papers.arxiv_2312_05093.map_nodalPlane_lamellarMap_inf_nodalPlane`.

## Formalization Notes

- **Lemma 1.2 (`\label{lma:3}`, `main.tex`, lines 774–775 and 783)**: line 783 omits the minus
  sign in $V(v_2) = -(e_2 + e_3) = -(2 v_1 - v_2)$ (`lamellarMap_cyclicBasisV2`), causing line 775
  to write $\langle V(v_2 + \sqrt{3} v_3) \rangle$ for $V(\Pi) \cap \Pi$. In fact
  $V(v_2 + \sqrt{3} v_3) = -2(e_1 + e_2) \notin \Pi$
  (`lamellarMap_v2_add_sqrt3_v3_not_mem_nodalPlane`, `span_lamellarMap_v2_add_sqrt3_v3_ne_inter`);
  the intersection is $\langle V(v_2 - \sqrt{3} v_3) \rangle = \langle e_1 - e_3 \rangle$
  (`map_nodalPlane_lamellarMap_inf_nodalPlane_eq_span_sub`,
  `map_nodalPlane_lamellarMap_inf_nodalPlane`).
-/

@[expose] public section

noncomputable section

open Matrix Module Submodule
open scoped RealInnerProductSpace

namespace Papers.arxiv_2312_05093

/-! ### 4. The Lamellar Map $V$, Basis $\{v_1, v_2, v_3\}$, and Lemma 1.2 -/

/-- The lamellar linear operator $V : \mathbb{A} \to_{\mathbb{R}} \mathbb{A}$ defined in
`\eqref{eq:V(F)}`:
$V(u^1 e_1 + u^2 e_2 + u^3 e_3) = (u^3 - u^2) e_1 + (u^3 - u^1) e_2 + (u^2 - u^1) e_3$. -/
def lamellarMap : CyclicAlg3D →ₗ[ℝ] CyclicAlg3D where
  toFun u := (coord 2 u - coord 1 u) • e1 + (coord 2 u - coord 0 u) • e2 +
    (coord 1 u - coord 0 u) • e3
  map_add' u v := by
    refine ext_coord fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp <;> ring
  map_smul' c u := by
    refine ext_coord fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp <;> ring

theorem lamellarMap_def (u : CyclicAlg3D) :
    lamellarMap u = (coord 2 u - coord 1 u) • e1 + (coord 2 u - coord 0 u) • e2 +
      (coord 1 u - coord 0 u) • e3 := rfl

@[simp, grind =]
theorem coord_zero_lamellarMap (u : CyclicAlg3D) :
    coord 0 (lamellarMap u) = coord 2 u - coord 1 u := by
  simp [lamellarMap]

@[simp, grind =]
theorem coord_one_lamellarMap (u : CyclicAlg3D) :
    coord 1 (lamellarMap u) = coord 2 u - coord 0 u := by
  simp [lamellarMap]

@[simp, grind =]
theorem coord_two_lamellarMap (u : CyclicAlg3D) :
    coord 2 (lamellarMap u) = coord 1 u - coord 0 u := by
  simp [lamellarMap]

/-- Normal component $\mathbf{F}^\bot = \langle \mathbf{F}, \mathbf{n} \rangle \mathbf{n}$ of
$u \in \mathbb{A}$ (Remark 1.1, lines 633–638). -/
def normalComp : CyclicAlg3D →ₗ[ℝ] CyclicAlg3D where
  toFun u := (inner ℝ u unitNormal) • unitNormal
  map_add' u v := by rw [inner_add_left, add_smul]
  map_smul' c u := by rw [real_inner_smul_left, mul_smul]; rfl

theorem normalComp_def (u : CyclicAlg3D) :
    normalComp u = (inner ℝ u unitNormal) • unitNormal := rfl

@[simp, grind =]
theorem coord_normalComp (u : CyclicAlg3D) (i : Fin 3) :
    coord i (normalComp u) = (coord 0 u + coord 1 u + coord 2 u) / 3 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  simp only [normalComp, LinearMap.coe_mk, AddHom.coe_mk, coord_smul, inner_eq_sum_coord,
    coord_unitNormal]
  field_simp [hne]
  rw [hsq]
  ring

/-- Tangential projection $\mathbf{F}^\top = \mathbf{F} - \mathbf{F}^\bot$ onto the nodal plane
$\Pi$ (Remark 1.1, lines 633–638). -/
def tangentialComp : CyclicAlg3D →ₗ[ℝ] CyclicAlg3D := LinearMap.id - normalComp

theorem tangentialComp_def (u : CyclicAlg3D) :
    tangentialComp u = u - normalComp u := rfl

@[simp, grind =]
theorem coord_tangentialComp (u : CyclicAlg3D) (i : Fin 3) :
    coord i (tangentialComp u) = coord i u - (coord 0 u + coord 1 u + coord 2 u) / 3 := by
  simp [tangentialComp]

theorem tangentialComp_mem_nodalPlane (u : CyclicAlg3D) : tangentialComp u ∈ nodalPlane := by
  rw [mem_nodalPlane_iff]
  simp only [coord_tangentialComp]
  ring

theorem normalComp_mem_trisectorLine (u : CyclicAlg3D) : normalComp u ∈ trisectorLine := by
  rw [mem_trisectorLine_iff]
  simp [coord_normalComp]

theorem tangentialComp_eq_self_iff (u : CyclicAlg3D) : tangentialComp u = u ↔ u ∈ nodalPlane := by
  rw [mem_nodalPlane_iff]
  constructor
  · intro h
    have h0 : coord 0 (tangentialComp u) = coord 0 u := by rw [h]
    rw [coord_tangentialComp] at h0
    linarith
  · intro h
    refine ext_coord fun i ↦ ?_
    rw [coord_tangentialComp, h]
    ring

theorem normalComp_eq_zero_iff (u : CyclicAlg3D) : normalComp u = 0 ↔ u ∈ nodalPlane := by
  rw [← sub_eq_self, ← tangentialComp_def, tangentialComp_eq_self_iff]

/-- Lemma 1.1(1): `lamellarMap` depends only on the tangential component
$\mathbf{F}^\top$, i.e. $V(\mathbf{F}) = V(\mathbf{F}^\top)$. -/
theorem lamellarMap_tangentialComp (u : CyclicAlg3D) :
    lamellarMap (tangentialComp u) = lamellarMap u := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change coord 0 (lamellarMap (tangentialComp u)) = coord 0 (lamellarMap u)
    simp only [coord_zero_lamellarMap, coord_tangentialComp]
    ring
  · change coord 1 (lamellarMap (tangentialComp u)) = coord 1 (lamellarMap u)
    simp only [coord_one_lamellarMap, coord_tangentialComp]
    ring
  · change coord 2 (lamellarMap (tangentialComp u)) = coord 2 (lamellarMap u)
    simp only [coord_two_lamellarMap, coord_tangentialComp]
    ring

/-- Lemma 1.1(2): $\ker V = \mathsf{t} = \langle \mathbf{n} \rangle$. -/
theorem ker_lamellarMap : LinearMap.ker lamellarMap = trisectorLine := by
  ext u
  rw [LinearMap.mem_ker, mem_trisectorLine_iff]
  constructor
  · intro h
    have h0 : coord 0 (lamellarMap u) = 0 := by rw [h, coord_zero]
    have h1 : coord 1 (lamellarMap u) = 0 := by rw [h, coord_zero]
    rw [coord_zero_lamellarMap] at h0
    rw [coord_one_lamellarMap] at h1
    exact ⟨by linarith, by linarith⟩
  · rintro ⟨h01, h12⟩
    refine ext_coord fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    interval_cases i
    · change coord 0 (lamellarMap u) = coord 0 0
      rw [coord_zero, coord_zero_lamellarMap]
      linarith
    · change coord 1 (lamellarMap u) = coord 1 0
      rw [coord_zero, coord_one_lamellarMap]
      linarith
    · change coord 2 (lamellarMap u) = coord 2 0
      rw [coord_zero, coord_two_lamellarMap]
      linarith

/-- For $u \in \Pi$ ($u^1 + u^2 + u^3 = 0$), substituting $u^3 = -u^1 - u^2$ into the lamellar
map yields $V(u) = (-2 u^2 - u^1) e_1 - (2 u^1 + u^2) e_2 + (u^2 - u^1) e_3$. -/
theorem lamellarMap_eq_of_mem_nodalPlane {u : CyclicAlg3D} (hu : u ∈ nodalPlane) :
    lamellarMap u =
      (-2 * coord 1 u - coord 0 u) • e1 - (2 * coord 0 u + coord 1 u) • e2 +
        (coord 1 u - coord 0 u) • e3 := by
  rw [mem_nodalPlane_iff] at hu
  have h2 : coord 2 u = -coord 0 u - coord 1 u := by linarith
  rw [lamellarMap_def, h2]
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp <;> ring

/-- Orthogonal basis vector $v_1 = \frac{1}{3}(e_1 + e_2 + e_3) \in \mathsf{t}$
(`\eqref{eq:vi}`). -/
def cyclicBasisV1 : CyclicAlg3D := (1 / 3 : ℝ) • (e1 + e2 + e3)

/-- Orthogonal basis vector $v_2 = \frac{1}{3}(2 e_1 - e_2 - e_3) \in \Pi$ (`\eqref{eq:vi}`). -/
def cyclicBasisV2 : CyclicAlg3D := (1 / 3 : ℝ) • ((2 : ℝ) • e1 - e2 - e3)

/-- Orthogonal basis vector $v_3 = \frac{1}{\sqrt{3}}(e_2 - e_3) \in \Pi$ (`\eqref{eq:vi}`). -/
def cyclicBasisV3 : CyclicAlg3D := (1 / Real.sqrt 3) • (e2 - e3)

theorem cyclicBasisV1_def : cyclicBasisV1 = (1 / 3 : ℝ) • (e1 + e2 + e3) := rfl
theorem cyclicBasisV2_def : cyclicBasisV2 = (1 / 3 : ℝ) • ((2 : ℝ) • e1 - e2 - e3) := rfl
theorem cyclicBasisV3_def : cyclicBasisV3 = (1 / Real.sqrt 3) • (e2 - e3) := rfl

@[simp, grind =]
theorem coord_cyclicBasisV1 (i : Fin 3) : coord i cyclicBasisV1 = 1 / 3 := by
  fin_cases i <;> simp [cyclicBasisV1]

@[simp, grind =]
theorem coord_cyclicBasisV2 (i : Fin 3) :
    coord i cyclicBasisV2 = if i = 0 then 2 / 3 else -1 / 3 := by
  fin_cases i <;> simp [cyclicBasisV2] <;> ring

@[simp, grind =]
theorem coord_cyclicBasisV3 (i : Fin 3) :
    coord i cyclicBasisV3 =
      match i with | 0 => 0 | 1 => 1 / Real.sqrt 3 | 2 => -1 / Real.sqrt 3 := by
  fin_cases i <;> simp [cyclicBasisV3]; ring

theorem cyclicBasisV1_mem_trisectorLine : cyclicBasisV1 ∈ trisectorLine := by
  rw [mem_trisectorLine_iff]
  simp

theorem cyclicBasisV2_mem_nodalPlane : cyclicBasisV2 ∈ nodalPlane := by
  rw [mem_nodalPlane_iff]
  simp [coord_cyclicBasisV2]
  ring

theorem cyclicBasisV3_mem_nodalPlane : cyclicBasisV3 ∈ nodalPlane := by
  rw [mem_nodalPlane_iff]
  simp [coord_cyclicBasisV3]
  ring

theorem inner_cyclicBasisV_pairwise_zero :
    inner ℝ cyclicBasisV1 cyclicBasisV2 = 0 ∧
    inner ℝ cyclicBasisV1 cyclicBasisV3 = 0 ∧
    inner ℝ cyclicBasisV2 cyclicBasisV3 = 0 := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [inner_eq_sum_coord] <;>
    simp [coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3] <;> ring

/-- Euclidean norm $\|v_1\| = \frac{1}{\sqrt{3}}$ of $v_1 = \frac{1}{3}(e_1 + e_2 + e_3)$. -/
theorem norm_cyclicBasisV1 : ‖cyclicBasisV1‖ = 1 / Real.sqrt 3 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (by positivity), norm_sq_eq_sum_coord]
  simp only [coord_cyclicBasisV1]
  field_simp [hne]
  linarith [hs]

/-- Euclidean norm $\|v_2\| = \sqrt{2 / 3}$ of $v_2 = \frac{1}{3}(2 e_1 - e_2 - e_3)$. -/
theorem norm_cyclicBasisV2 : ‖cyclicBasisV2‖ = Real.sqrt (2 / 3) := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    norm_sq_eq_sum_coord]
  simp only [coord_cyclicBasisV2, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
  norm_num

/-- Euclidean norm $\|v_3\| = \sqrt{2 / 3}$ of $v_3 = \frac{1}{\sqrt{3}}(e_2 - e_3)$. -/
theorem norm_cyclicBasisV3 : ‖cyclicBasisV3‖ = Real.sqrt (2 / 3) := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    norm_sq_eq_sum_coord]
  simp only [coord_cyclicBasisV3]
  field_simp [hne]
  linarith [hs]

/-- Multiplication rules `\eqref{algebra:3Dv}` for the orthogonal basis $\{v_1, v_2, v_3\}$:
$v_1^2 = v_1$, $v_1 v_2 = 0$, $v_1 v_3 = 0$, $v_2^2 = v_2$, $v_2 v_3 = v_3$, $v_3^2 = -v_2$. -/
@[simp]
theorem cyclicBasisV1_mul_self : cyclicBasisV1 * cyclicBasisV1 = cyclicBasisV1 := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp [coord_cyclicBasisV1] <;> ring

@[simp]
theorem cyclicBasisV1_mul_V2 : cyclicBasisV1 * cyclicBasisV2 = 0 :=
  mul_comm cyclicBasisV2 cyclicBasisV1 ▸
    mul_eq_zero_of_mem_nodalPlane_of_mem_trisectorLine
      cyclicBasisV2_mem_nodalPlane cyclicBasisV1_mem_trisectorLine

@[simp]
theorem cyclicBasisV1_mul_V3 : cyclicBasisV1 * cyclicBasisV3 = 0 :=
  mul_comm cyclicBasisV3 cyclicBasisV1 ▸
    mul_eq_zero_of_mem_nodalPlane_of_mem_trisectorLine
      cyclicBasisV3_mem_nodalPlane cyclicBasisV1_mem_trisectorLine

@[simp]
theorem cyclicBasisV2_mul_self : cyclicBasisV2 * cyclicBasisV2 = cyclicBasisV2 := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [coord_cyclicBasisV2] <;> ring

@[simp]
theorem cyclicBasisV2_mul_V3 : cyclicBasisV2 * cyclicBasisV3 = cyclicBasisV3 := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [coord_cyclicBasisV2, coord_cyclicBasisV3] <;> ring

@[simp]
theorem cyclicBasisV3_mul_V2 : cyclicBasisV3 * cyclicBasisV2 = cyclicBasisV3 := by
  rw [mul_comm, cyclicBasisV2_mul_V3]

@[simp]
theorem cyclicBasisV3_mul_self : cyclicBasisV3 * cyclicBasisV3 = -cyclicBasisV2 := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [coord_cyclicBasisV2, coord_cyclicBasisV3] <;>
    field_simp [hne] <;> linarith [hs]

/-- Bundled basis $\{v_1, v_2, v_3\}$ of `CyclicAlg3D` (`\eqref{eq:vi}`). -/
def cyclicBasisV : Module.Basis (Fin 3) ℝ CyclicAlg3D :=
  Module.Basis.mk
    (v := ![cyclicBasisV1, cyclicBasisV2, cyclicBasisV3])
    (by
      rw [Fintype.linearIndependent_iff]
      intro c hc i
      have h0 : coord 0 (∑ j : Fin 3, c j • ![cyclicBasisV1, cyclicBasisV2, cyclicBasisV3] j) =
          0 := by rw [hc, coord_zero]
      have h1 : coord 1 (∑ j : Fin 3, c j • ![cyclicBasisV1, cyclicBasisV2, cyclicBasisV3] j) =
          0 := by rw [hc, coord_zero]
      have h2 : coord 2 (∑ j : Fin 3, c j • ![cyclicBasisV1, cyclicBasisV2, cyclicBasisV3] j) =
          0 := by rw [hc, coord_zero]
      rw [Fin.sum_univ_three] at h0 h1 h2
      change coord 0 (c 0 • cyclicBasisV1 + c 1 • cyclicBasisV2 + c 2 • cyclicBasisV3) = 0 at h0
      change coord 1 (c 0 • cyclicBasisV1 + c 1 • cyclicBasisV2 + c 2 • cyclicBasisV3) = 0 at h1
      change coord 2 (c 0 • cyclicBasisV1 + c 1 • cyclicBasisV2 + c 2 • cyclicBasisV3) = 0 at h2
      simp only [coord_add, coord_smul, coord_cyclicBasisV1, coord_cyclicBasisV2,
        coord_cyclicBasisV3, Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at h0 h1 h2
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      have hc0 : c 0 = 0 := by
        have hsum0 : c 0 = (c 0 * (1 / 3) + c 1 * (2 / 3) + c 2 * 0) +
            (c 0 * (1 / 3) + c 1 * (-1 / 3) + c 2 * (1 / Real.sqrt 3)) +
            (c 0 * (1 / 3) + c 1 * (-1 / 3) + c 2 * (-1 / Real.sqrt 3)) := by ring
        rw [h0, h1, h2] at hsum0
        linarith
      have hc1 : c 1 = 0 := by linarith
      have hc2 : c 2 = 0 := by
        have hdiff : c 2 * (2 / Real.sqrt 3) = 0 := by
          calc c 2 * (2 / Real.sqrt 3)
              = (c 0 * (1 / 3) + c 1 * (-1 / 3) + c 2 * (1 / Real.sqrt 3)) -
                (c 0 * (1 / 3) + c 1 * (-1 / 3) + c 2 * (-1 / Real.sqrt 3)) := by ring
            _ = 0 := by rw [h1, h2, sub_self]
        exact (mul_eq_zero.mp hdiff).resolve_right (div_ne_zero (by norm_num) hne)
      fin_cases i <;> assumption)
    (by
      intro u _
      rw [Submodule.mem_span_range_iff_exists_fun]
      refine ⟨![coord 0 u + coord 1 u + coord 2 u,
          coord 0 u - (coord 1 u + coord 2 u) / 2,
          Real.sqrt 3 / 2 * (coord 1 u - coord 2 u)], ?_⟩
      rw [Fin.sum_univ_three]
      refine ext_coord fun i ↦ ?_
      have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
      have hne : Real.sqrt 3 ≠ 0 := by positivity
      rcases i with ⟨i, hi⟩
      interval_cases i <;>
        simp [coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3] <;>
        field_simp [hne] <;> nlinarith [hs])

@[simp, grind =]
theorem cyclicBasisV_apply (i : Fin 3) :
    cyclicBasisV i = ![cyclicBasisV1, cyclicBasisV2, cyclicBasisV3] i := by
  simp [cyclicBasisV]

theorem cyclicBasisV_repr (u : CyclicAlg3D) :
    cyclicBasisV.repr u 0 = coord 0 u + coord 1 u + coord 2 u ∧
    cyclicBasisV.repr u 1 = coord 0 u - (coord 1 u + coord 2 u) / 2 ∧
    cyclicBasisV.repr u 2 = Real.sqrt 3 / 2 * (coord 1 u - coord 2 u) := by
  have hsum := (cyclicBasisV.sum_repr u).symm
  rw [Fin.sum_univ_three] at hsum
  have h0 : coord 0 u = coord 0 (cyclicBasisV.repr u 0 • cyclicBasisV1 +
      cyclicBasisV.repr u 1 • cyclicBasisV2 + cyclicBasisV.repr u 2 • cyclicBasisV3) := by
    have hs' : u = cyclicBasisV.repr u 0 • cyclicBasisV1 +
        cyclicBasisV.repr u 1 • cyclicBasisV2 + cyclicBasisV.repr u 2 • cyclicBasisV3 := by
      simpa [cyclicBasisV_apply] using hsum
    rw [← hs']
  have h1 : coord 1 u = coord 1 (cyclicBasisV.repr u 0 • cyclicBasisV1 +
      cyclicBasisV.repr u 1 • cyclicBasisV2 + cyclicBasisV.repr u 2 • cyclicBasisV3) := by
    have hs' : u = cyclicBasisV.repr u 0 • cyclicBasisV1 +
        cyclicBasisV.repr u 1 • cyclicBasisV2 + cyclicBasisV.repr u 2 • cyclicBasisV3 := by
      simpa [cyclicBasisV_apply] using hsum
    rw [← hs']
  have h2 : coord 2 u = coord 2 (cyclicBasisV.repr u 0 • cyclicBasisV1 +
      cyclicBasisV.repr u 1 • cyclicBasisV2 + cyclicBasisV.repr u 2 • cyclicBasisV3) := by
    have hs' : u = cyclicBasisV.repr u 0 • cyclicBasisV1 +
        cyclicBasisV.repr u 1 • cyclicBasisV2 + cyclicBasisV.repr u 2 • cyclicBasisV3 := by
      simpa [cyclicBasisV_apply] using hsum
    rw [← hs']
  simp only [coord_add, coord_smul, coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq] at h0 h1 h2
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  have hsum0 : cyclicBasisV.repr u 0 =
      (cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (2 / 3) +
        cyclicBasisV.repr u 2 * 0) +
      (cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (-1 / 3) +
        cyclicBasisV.repr u 2 * (1 / Real.sqrt 3)) +
      (cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (-1 / 3) +
        cyclicBasisV.repr u 2 * (-1 / Real.sqrt 3)) := by ring
  rw [← h0, ← h1, ← h2] at hsum0
  have hre1 : cyclicBasisV.repr u 1 =
      (cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (2 / 3) +
        cyclicBasisV.repr u 2 * 0) -
      ((cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (-1 / 3) +
          cyclicBasisV.repr u 2 * (1 / Real.sqrt 3)) +
        (cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (-1 / 3) +
          cyclicBasisV.repr u 2 * (-1 / Real.sqrt 3))) / 2 := by ring
  rw [← h0, ← h1, ← h2] at hre1
  refine ⟨hsum0, hre1, ?_⟩
  have hdiff : coord 1 u - coord 2 u = cyclicBasisV.repr u 2 * (2 / Real.sqrt 3) := by
    calc coord 1 u - coord 2 u
        = (cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (-1 / 3) +
            cyclicBasisV.repr u 2 * (1 / Real.sqrt 3)) -
          (cyclicBasisV.repr u 0 * (1 / 3) + cyclicBasisV.repr u 1 * (-1 / 3) +
            cyclicBasisV.repr u 2 * (-1 / Real.sqrt 3)) := by rw [← h1, ← h2]
      _ = cyclicBasisV.repr u 2 * (2 / Real.sqrt 3) := by ring
  rw [hdiff]
  field_simp [hne]

/-- The nodal plane $\Pi$ is spanned by $\{v_2, v_3\}$. -/
theorem nodalPlane_eq_span_v2_v3 :
    nodalPlane = Submodule.span ℝ {cyclicBasisV2, cyclicBasisV3} := by
  apply le_antisymm
  · intro u hu
    rw [mem_nodalPlane_iff] at hu
    have hsum := (cyclicBasisV.sum_repr u).symm
    rw [Fin.sum_univ_three] at hsum
    have hrepr := cyclicBasisV_repr u
    have hc0 : cyclicBasisV.repr u 0 = 0 := by rw [hrepr.1, hu]
    rw [hc0, zero_smul, zero_add] at hsum
    simp only [cyclicBasisV_apply, Matrix.cons_val_one, Matrix.cons_val_two] at hsum
    rw [hsum]
    exact Submodule.add_mem _
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert _ _)))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ rfl)))
  · rw [Submodule.span_le]
    intro u hu
    rcases Set.mem_insert_iff.mp hu with rfl | hu'
    · exact cyclicBasisV2_mem_nodalPlane
    · rw [Set.mem_singleton_iff.mp hu']
      exact cyclicBasisV3_mem_nodalPlane

/-- The nodal plane $\Pi$ as a `NonUnitalSubalgebra ℝ CyclicAlg3D`. -/
def nodalSubalgebra : NonUnitalSubalgebra ℝ CyclicAlg3D where
  __ := nodalPlane
  mul_mem' {a b} ha _ := by
    rw [mul_comm]
    exact nodalPlane_mul_mem_right ha b

@[simp, grind =]
theorem mem_nodalSubalgebra_iff (u : CyclicAlg3D) :
    u ∈ nodalSubalgebra ↔ u ∈ nodalPlane := Iff.rfl

/-- Proposition 1.2 (lines 741–753): the bijective non-unital $\mathbb{R}$-algebra homomorphism
$\Pi \to_{\mathrm{nu}} \mathbb{C}$ mapping $v_2 \mapsto 1$ and $v_3 \mapsto i$. -/
def nodalPlaneEquivComplex : nodalSubalgebra →ₙₐ[ℝ] ℂ where
  toFun u := ⟨coord 0 u.1 - (coord 1 u.1 + coord 2 u.1) / 2,
    Real.sqrt 3 / 2 * (coord 1 u.1 - coord 2 u.1)⟩
  map_zero' := by apply Complex.ext <;> simp
  map_add' u v := by apply Complex.ext <;> simp <;> ring
  map_smul' c u := by apply Complex.ext <;> simp <;> ring
  map_mul' u v := by
    have hu := (mem_nodalPlane_iff u.1).mp u.2
    have hv := (mem_nodalPlane_iff v.1).mp v.2
    have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hu0 : coord 0 u.1 = -(coord 1 u.1 + coord 2 u.1) := by linarith
    have hv0 : coord 0 v.1 = -(coord 1 v.1 + coord 2 v.1) := by linarith
    have h0m : coord 0 ((u * v).1) =
        coord 0 u.1 * coord 0 v.1 + coord 1 u.1 * coord 2 v.1 + coord 2 u.1 * coord 1 v.1 :=
      coord_zero_mul_cyclic u.1 v.1
    have h1m : coord 1 ((u * v).1) =
        coord 0 u.1 * coord 1 v.1 + coord 1 u.1 * coord 0 v.1 + coord 2 u.1 * coord 2 v.1 :=
      coord_one_mul_cyclic u.1 v.1
    have h2m : coord 2 ((u * v).1) =
        coord 0 u.1 * coord 2 v.1 + coord 1 u.1 * coord 1 v.1 + coord 2 u.1 * coord 0 v.1 :=
      coord_two_mul_cyclic u.1 v.1
    apply Complex.ext
    · simp only [NonUnitalSubalgebra.coe_mul, Complex.mul_re]
      change coord 0 (u.1 * v.1) - (coord 1 (u.1 * v.1) + coord 2 (u.1 * v.1)) / 2 =
          (coord 0 u.1 - (coord 1 u.1 + coord 2 u.1) / 2) *
            (coord 0 v.1 - (coord 1 v.1 + coord 2 v.1) / 2) -
          (Real.sqrt 3 / 2 * (coord 1 u.1 - coord 2 u.1)) *
            (Real.sqrt 3 / 2 * (coord 1 v.1 - coord 2 v.1))
      have h0m' : coord 0 (u.1 * v.1) =
          coord 0 u.1 * coord 0 v.1 + coord 1 u.1 * coord 2 v.1 + coord 2 u.1 * coord 1 v.1 := h0m
      have h1m' : coord 1 (u.1 * v.1) =
          coord 0 u.1 * coord 1 v.1 + coord 1 u.1 * coord 0 v.1 + coord 2 u.1 * coord 2 v.1 := h1m
      have h2m' : coord 2 (u.1 * v.1) =
          coord 0 u.1 * coord 2 v.1 + coord 1 u.1 * coord 1 v.1 + coord 2 u.1 * coord 0 v.1 := h2m
      rw [h0m', h1m', h2m', hu0, hv0]
      calc -(coord 1 u.1 + coord 2 u.1) * -(coord 1 v.1 + coord 2 v.1) +
            coord 1 u.1 * coord 2 v.1 + coord 2 u.1 * coord 1 v.1 -
            (-(coord 1 u.1 + coord 2 u.1) * coord 1 v.1 +
              coord 1 u.1 * -(coord 1 v.1 + coord 2 v.1) + coord 2 u.1 * coord 2 v.1 +
              (-(coord 1 u.1 + coord 2 u.1) * coord 2 v.1 + coord 1 u.1 * coord 1 v.1 +
                coord 2 u.1 * -(coord 1 v.1 + coord 2 v.1))) / 2
          = (-(coord 1 u.1 + coord 2 u.1) - (coord 1 u.1 + coord 2 u.1) / 2) *
              (-(coord 1 v.1 + coord 2 v.1) - (coord 1 v.1 + coord 2 v.1) / 2) -
            (Real.sqrt 3 ^ 2) / 4 * (coord 1 u.1 - coord 2 u.1) * (coord 1 v.1 - coord 2 v.1) := by
              rw [hsq]; ring
      _ = _ := by ring
    · simp only [NonUnitalSubalgebra.coe_mul, Complex.mul_im]
      change Real.sqrt 3 / 2 * (coord 1 (u.1 * v.1) - coord 2 (u.1 * v.1)) =
          (coord 0 u.1 - (coord 1 u.1 + coord 2 u.1) / 2) *
            (Real.sqrt 3 / 2 * (coord 1 v.1 - coord 2 v.1)) +
          Real.sqrt 3 / 2 * (coord 1 u.1 - coord 2 u.1) *
            (coord 0 v.1 - (coord 1 v.1 + coord 2 v.1) / 2)
      have h1m' : coord 1 (u.1 * v.1) =
          coord 0 u.1 * coord 1 v.1 + coord 1 u.1 * coord 0 v.1 + coord 2 u.1 * coord 2 v.1 := h1m
      have h2m' : coord 2 (u.1 * v.1) =
          coord 0 u.1 * coord 2 v.1 + coord 1 u.1 * coord 1 v.1 + coord 2 u.1 * coord 0 v.1 := h2m
      rw [h1m', h2m', hu0, hv0]
      ring

/-- Inverse $\mathbb{R}$-linear ring isomorphism $\mathbb{C} \to \Pi$ of Proposition 1.2. -/
def nodalPlaneComplexInv (z : ℂ) : nodalSubalgebra :=
  ⟨z.re • cyclicBasisV2 + z.im • cyclicBasisV3,
    nodalPlane.add_mem (nodalPlane.smul_mem _ cyclicBasisV2_mem_nodalPlane)
      (nodalPlane.smul_mem _ cyclicBasisV3_mem_nodalPlane)⟩

@[simp]
theorem nodalPlaneEquivComplex_complexInv (z : ℂ) :
    nodalPlaneEquivComplex (nodalPlaneComplexInv z) = z := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  apply Complex.ext <;> simp [nodalPlaneEquivComplex, nodalPlaneComplexInv, coord_cyclicBasisV2,
    coord_cyclicBasisV3] <;> field_simp [hne] <;> nlinarith [hs]

@[simp]
theorem nodalPlaneComplexInv_equivComplex (u : nodalSubalgebra) :
    nodalPlaneComplexInv (nodalPlaneEquivComplex u) = u := by
  ext1
  have hu := (mem_nodalPlane_iff u.1).mp u.2
  have hsum := (cyclicBasisV.sum_repr u.1).symm
  rw [Fin.sum_univ_three] at hsum
  have hrepr := cyclicBasisV_repr u.1
  have hc0 : cyclicBasisV.repr u.1 0 = 0 := by rw [hrepr.1, hu]
  rw [hc0, zero_smul, zero_add] at hsum
  have hs' : u.1 = cyclicBasisV.repr u.1 1 • cyclicBasisV2 +
      cyclicBasisV.repr u.1 2 • cyclicBasisV3 := by
    simpa [cyclicBasisV_apply] using hsum
  change (nodalPlaneEquivComplex u).re • cyclicBasisV2 +
      (nodalPlaneEquivComplex u).im • cyclicBasisV3 = u.1
  have hre : (nodalPlaneEquivComplex u).re = cyclicBasisV.repr u.1 1 := hrepr.2.1.symm
  have him : (nodalPlaneEquivComplex u).im = cyclicBasisV.repr u.1 2 := hrepr.2.2.symm
  rw [hre, him, ← hs']

theorem nodalPlaneEquivComplex_bijective : Function.Bijective nodalPlaneEquivComplex :=
  ⟨fun _ _ h ↦ by
    have := congrArg nodalPlaneComplexInv h
    simpa only [nodalPlaneComplexInv_equivComplex] using this,
   fun z ↦ ⟨nodalPlaneComplexInv z, nodalPlaneEquivComplex_complexInv z⟩⟩

@[simp]
theorem nodalPlaneEquivComplex_v2 :
    nodalPlaneEquivComplex ⟨cyclicBasisV2, cyclicBasisV2_mem_nodalPlane⟩ = (1 : ℂ) := by
  apply Complex.ext <;> simp [nodalPlaneEquivComplex, coord_cyclicBasisV2]; norm_num

@[simp]
theorem nodalPlaneEquivComplex_v3 :
    nodalPlaneEquivComplex ⟨cyclicBasisV3, cyclicBasisV3_mem_nodalPlane⟩ = Complex.I := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  apply Complex.ext
  · simp only [nodalPlaneEquivComplex, NonUnitalAlgHom.coe_mk, coord_cyclicBasisV3, Complex.I_re]
    field_simp [hne]
    ring
  · simp only [nodalPlaneEquivComplex, NonUnitalAlgHom.coe_mk, coord_cyclicBasisV3, Complex.I_im]
    field_simp [hne]
    ring

/-- Bundled ring isomorphism $\Pi \simeq+* \mathbb{C}$ (viewing $\Pi$ as a non-unital subalgebra
and using `nodalPlaneEquivComplex` as a `NonUnitalRingHom` equivalence). -/
def nodalPlaneRingEquivComplex : nodalSubalgebra ≃+* ℂ where
  toFun := nodalPlaneEquivComplex
  invFun := nodalPlaneComplexInv
  left_inv := nodalPlaneComplexInv_equivComplex
  right_inv := nodalPlaneEquivComplex_complexInv
  map_mul' := nodalPlaneEquivComplex.map_mul
  map_add' := nodalPlaneEquivComplex.map_add

/-- Continuous $\mathbb{R}$-linear equivalence $\Pi \simeqL[\mathbb{R}] \mathbb{C}$ underlying
Proposition 1.2 (`nodalPlaneEquivComplex`). -/
def nodalPlaneCLEComplex : nodalPlane ≃L[ℝ] ℂ where
  toLinearEquiv :=
    { toFun := fun u ↦ nodalPlaneEquivComplex ⟨u.1, u.2⟩
      invFun := fun z ↦
        ⟨(nodalPlaneComplexInv z).1, (nodalPlaneComplexInv z).2⟩
      map_add' := fun u v ↦ nodalPlaneEquivComplex.map_add ⟨u.1, u.2⟩ ⟨v.1, v.2⟩
      map_smul' := fun c u ↦ nodalPlaneEquivComplex.map_smul c ⟨u.1, u.2⟩
      left_inv := fun u ↦ Subtype.ext <|
        congrArg Subtype.val (nodalPlaneComplexInv_equivComplex ⟨u.1, u.2⟩)
      right_inv := fun z ↦ nodalPlaneEquivComplex_complexInv z }
  continuous_toFun := by
    have hc : ∀ i : Fin 3, Continuous fun u : nodalPlane ↦ coord i u.1 := fun i ↦
      (PiLp.continuous_apply 2 _ i).comp
        ((equivEuclid (perm := 1) (p := cyclicParams)).continuous.comp continuous_subtype_val)
    have hre : Continuous fun u : nodalPlane ↦
        ((coord 0 u.1 - (coord 1 u.1 + coord 2 u.1) / 2 : ℝ) : ℂ) :=
      Complex.continuous_ofReal.comp ((hc 0).sub (((hc 1).add (hc 2)).div_const 2))
    have him : Continuous fun u : nodalPlane ↦
        ((Real.sqrt 3 / 2 * (coord 1 u.1 - coord 2 u.1) : ℝ) : ℂ) * Complex.I :=
      (Complex.continuous_ofReal.comp
        (continuous_const.mul ((hc 1).sub (hc 2)))).mul continuous_const
    have heq : (fun u : nodalPlane ↦
        (nodalPlaneEquivComplex ⟨u.1, u.2⟩ : ℂ)) =
        fun u : nodalPlane ↦
          ((coord 0 u.1 - (coord 1 u.1 + coord 2 u.1) / 2 : ℝ) : ℂ) +
          ((Real.sqrt 3 / 2 * (coord 1 u.1 - coord 2 u.1) : ℝ) : ℂ) * Complex.I := by
      funext u
      apply Complex.ext <;> simp [nodalPlaneEquivComplex]
    rw [heq]
    exact hre.add him
  continuous_invFun := by
    have hv : Continuous fun z : ℂ ↦ z.re • cyclicBasisV2 + z.im • cyclicBasisV3 :=
      (Complex.continuous_re.smul continuous_const).add
        (Complex.continuous_im.smul continuous_const)
    exact Continuous.subtype_mk hv _

/-- Remark 1.2 (lines 756–758): $v_2 \in \Pi$ acts as the multiplicative identity on $\Pi$,
distinct from $e_1 = 1 \in \mathbb{A}$, and $v_2$ is an idempotent. -/
theorem cyclicBasisV2_ne_e1 : cyclicBasisV2 ≠ e1 := by
  intro h
  have h0 : coord 0 cyclicBasisV2 = coord 0 e1 := by rw [h]
  simp [coord_cyclicBasisV2] at h0
  norm_num at h0

theorem cyclicBasisV2_mul_of_mem_nodalPlane {u : CyclicAlg3D} (hu : u ∈ nodalPlane) :
    cyclicBasisV2 * u = u := by
  rw [nodalPlane_eq_span_v2_v3] at hu
  rcases Submodule.mem_span_pair.mp hu with ⟨x, y, rfl⟩
  simp [mul_add]

/-- Explicit values of `lamellarMap` on the basis $\{v_1, v_2, v_3\}$ (Lemma 1.2, lines 780–784):
$V(v_1) = 0$, $V(v_2) = -(e_2 + e_3) = -(2 v_1 - v_2)$, and
$V(v_3) = -\frac{1}{\sqrt{3}}(2 e_1 + e_2 - e_3) = -\frac{2}{\sqrt{3}} v_1 - \frac{2}{\sqrt{3}} v_2
- v_3$. Note that line 783 omits the leading minus sign in $V(v_2)$. -/
@[simp]
theorem lamellarMap_cyclicBasisV1 : lamellarMap cyclicBasisV1 = 0 := by
  rw [← LinearMap.mem_ker, ker_lamellarMap]
  exact cyclicBasisV1_mem_trisectorLine

@[simp]
theorem lamellarMap_cyclicBasisV2 : lamellarMap cyclicBasisV2 = -(e2 + e3) := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [coord_cyclicBasisV2] <;> norm_num

theorem lamellarMap_cyclicBasisV2_eq_v1_sub_v2 :
    lamellarMap cyclicBasisV2 = -((2 : ℝ) • cyclicBasisV1 - cyclicBasisV2) := by
  rw [lamellarMap_cyclicBasisV2]
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;> simp [coord_cyclicBasisV1, coord_cyclicBasisV2] <;> norm_num

@[simp]
theorem lamellarMap_cyclicBasisV3 :
    lamellarMap cyclicBasisV3 = (-2 / Real.sqrt 3) • cyclicBasisV1 +
      (-2 / Real.sqrt 3) • cyclicBasisV2 - cyclicBasisV3 := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [coord_cyclicBasisV1, coord_cyclicBasisV2, coord_cyclicBasisV3] <;> ring

theorem lamellarMap_cyclicBasisV3_eq_basis :
    lamellarMap cyclicBasisV3 = (-1 / Real.sqrt 3) • ((2 : ℝ) • e1 + e2 - e3) := by
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [coord_cyclicBasisV3] <;> ring

/-- Orthogonality $\langle V(v_2), V(v_3) \rangle = 0$ of the image basis $\{V(v_2), V(v_3)\}$
of $V(\Pi)$. -/
theorem inner_lamellarMap_cyclicBasisV2_V3 :
    inner ℝ (lamellarMap cyclicBasisV2) (lamellarMap cyclicBasisV3) = 0 := by
  rw [lamellarMap_cyclicBasisV2, lamellarMap_cyclicBasisV3_eq_basis, inner_eq_sum_coord]
  simp only [coord_neg, coord_add, coord_sub, coord_smul, coord_basisElem,
    Fin.isValue, ↓reduceIte, one_ne_zero, Fin.reduceEq]
  ring

/-- Euclidean norm $\|V(v_2)\| = \sqrt{2}$ of the image basis vector $V(v_2)$. -/
theorem norm_lamellarMap_cyclicBasisV2 : ‖lamellarMap cyclicBasisV2‖ = Real.sqrt 2 := by
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    lamellarMap_cyclicBasisV2, norm_sq_eq_sum_coord]
  simp only [coord_neg, coord_add, coord_basisElem, Fin.isValue, ↓reduceIte, Fin.reduceEq]
  norm_num

/-- Euclidean norm $\|V(v_3)\| = \sqrt{2}$ of the image basis vector $V(v_3)$. -/
theorem norm_lamellarMap_cyclicBasisV3 : ‖lamellarMap cyclicBasisV3‖ = Real.sqrt 2 := by
  have hs : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  rw [← sq_eq_sq₀ (norm_nonneg _) (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num),
    lamellarMap_cyclicBasisV3_eq_basis, norm_sq_eq_sum_coord]
  simp only [coord_smul, coord_sub, coord_add, coord_basisElem, Fin.isValue, ↓reduceIte,
    one_ne_zero, Fin.reduceEq]
  field_simp [hne]
  linarith [hs]

/-- Lemma 1.2(1): $V$ restricts to a linear isomorphism
$\Pi \xrightarrow{\sim} V(\Pi)$ (`nodalPlane.map lamellarMap`). -/
def lamellarNodalEquiv : nodalPlane ≃ₗ[ℝ] nodalPlane.map lamellarMap where
  toFun u := ⟨lamellarMap u.1, Submodule.mem_map_of_mem u.2⟩
  invFun w :=
    ⟨((-(coord 1 w.1 + coord 2 w.1)) / 3) • e1 +
      ((2 * coord 2 w.1 - coord 1 w.1) / 3) • e2 +
      ((2 * coord 1 w.1 - coord 2 w.1) / 3) • e3, by
      rw [mem_nodalPlane_iff]
      simp
      ring⟩
  map_add' u v := by ext1; simp
  map_smul' c u := by ext1; simp
  left_inv u := by
    ext1
    have hu := (mem_nodalPlane_iff u.1).mp u.2
    refine ext_coord fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp <;> linarith
  right_inv w := by
    ext1
    rcases w with ⟨w, u, hu, rfl⟩
    refine ext_coord fun i ↦ ?_
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp <;> ring

/-- Lemma 1.2(2): $V(\Pi) = V(\mathbb{A}) = \langle w_2, w_3 \rangle$. -/
theorem map_nodalPlane_lamellarMap_eq_range :
    nodalPlane.map lamellarMap = LinearMap.range lamellarMap := by
  apply le_antisymm
  · intro w hw
    rcases Submodule.mem_map.mp hw with ⟨u, _, rfl⟩
    exact LinearMap.mem_range_self lamellarMap u
  · rintro w ⟨u, rfl⟩
    exact ⟨tangentialComp u, tangentialComp_mem_nodalPlane u, lamellarMap_tangentialComp u⟩

theorem map_nodalPlane_lamellarMap_eq_span :
    nodalPlane.map lamellarMap =
      Submodule.span ℝ {lamellarMap cyclicBasisV2, lamellarMap cyclicBasisV3} := by
  rw [nodalPlane_eq_span_v2_v3, Submodule.map_span, Set.image_pair]

/-- Lemma 1.2(3): $V(\Pi)$ is the orthogonal complement of
$\langle e_1 - e_2 + e_3 \rangle$. -/
theorem map_nodalPlane_lamellarMap_eq_orthogonal :
    nodalPlane.map lamellarMap = (Submodule.span ℝ {e1 - e2 + e3})ᗮ := by
  ext w
  rw [Submodule.mem_orthogonal_singleton_iff_inner_left, inner_eq_sum_coord]
  simp only [coord_add, coord_sub, coord_basisElem, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, one_ne_zero]
  constructor
  · rintro ⟨u, _, rfl⟩
    simp only [coord_zero_lamellarMap, coord_one_lamellarMap, coord_two_lamellarMap]
    ring
  · intro hw
    have hw' : coord 0 w - coord 1 w + coord 2 w = 0 := by linarith
    refine ⟨((-(coord 1 w + coord 2 w)) / 3) • e1 +
        ((2 * coord 2 w - coord 1 w) / 3) • e2 +
        ((2 * coord 1 w - coord 2 w) / 3) • e3, ?_, ?_⟩
    · change coord 0 _ + coord 1 _ + coord 2 _ = 0
      simp
      ring
    · refine ext_coord fun i ↦ ?_
      rcases i with ⟨i, hi⟩
      interval_cases i <;> simp <;> linarith

/-- Lemma 1.2(4) (`\label{lma:3}`, repaired): the intersection $V(\Pi) \cap \Pi$ is the
1-dimensional line $\langle V(v_2 - \sqrt{3} v_3) \rangle = \langle e_1 - e_3 \rangle$, since
$V(v_2 - \sqrt{3} v_3) = 2(e_1 - e_3)$. -/
theorem lamellarMap_v2_sub_sqrt3_v3 :
    lamellarMap (cyclicBasisV2 - Real.sqrt 3 • cyclicBasisV3) = (2 : ℝ) • (e1 - e3) := by
  have hs : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i <;>
    simp [coord_cyclicBasisV2, coord_cyclicBasisV3] <;>
    field_simp [hne] <;> nlinarith [hs]

theorem map_nodalPlane_lamellarMap_inf_nodalPlane_eq_span_sub :
    nodalPlane.map lamellarMap ⊓ nodalPlane =
      Submodule.span ℝ {lamellarMap (cyclicBasisV2 - Real.sqrt 3 • cyclicBasisV3)} := by
  rw [lamellarMap_v2_sub_sqrt3_v3,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) (by norm_num))]
  ext w
  rw [Submodule.mem_inf, map_nodalPlane_lamellarMap_eq_orthogonal,
    Submodule.mem_orthogonal_singleton_iff_inner_left, mem_nodalPlane_iff,
    Submodule.mem_span_singleton, inner_eq_sum_coord]
  simp only [coord_add, coord_sub, coord_basisElem, Fin.isValue, ↓reduceIte,
    Fin.reduceEq, one_ne_zero]
  constructor
  · rintro ⟨hw1, hw2⟩
    refine ⟨coord 0 w, ext_coord fun i ↦ ?_⟩
    rcases i with ⟨i, hi⟩
    interval_cases i <;> simp <;> linarith
  · rintro ⟨t, rfl⟩
    refine ⟨?_, ?_⟩
    · simp only [coord_smul, coord_sub, coord_basisElem]
      norm_num
    · simp only [coord_smul, coord_sub, coord_basisElem]
      norm_num

theorem map_nodalPlane_lamellarMap_inf_nodalPlane :
    nodalPlane.map lamellarMap ⊓ nodalPlane = Submodule.span ℝ {e1 - e3} := by
  rw [map_nodalPlane_lamellarMap_inf_nodalPlane_eq_span_sub, lamellarMap_v2_sub_sqrt3_v3,
    Submodule.span_singleton_smul_eq (IsUnit.mk0 (2 : ℝ) (by norm_num))]

theorem map_nodalPlane_lamellarMap_ne_nodalPlane :
    nodalPlane.map lamellarMap ≠ nodalPlane := by
  intro heq
  have hmem : e1 - e2 ∈ nodalPlane := by rw [mem_nodalPlane_iff]; simp
  rw [← heq, map_nodalPlane_lamellarMap_eq_orthogonal,
    Submodule.mem_orthogonal_singleton_iff_inner_left, inner_eq_sum_coord] at hmem
  simp at hmem

/-- **Erratum 2 counterexample (`\label{lma:3}`, lines 774–775 & 783)**: using the paper's
sign $V(v_2 + \sqrt{3} v_3)$ yields $-2(e_1 + e_2) \notin \Pi$, so
$\langle V(v_2 + \sqrt{3} v_3) \rangle \neq V(\Pi) \cap \Pi$. -/
theorem lamellarMap_v2_add_sqrt3_v3_eq :
    lamellarMap (cyclicBasisV2 + Real.sqrt 3 • cyclicBasisV3) = (-2 : ℝ) • (e1 + e2) := by
  have hne : Real.sqrt 3 ≠ 0 := by positivity
  refine ext_coord fun i ↦ ?_
  rcases i with ⟨i, hi⟩
  interval_cases i
  · change coord 0 (lamellarMap (cyclicBasisV2 + Real.sqrt 3 • cyclicBasisV3)) =
        coord 0 ((-2 : ℝ) • (e1 + e2))
    simp only [coord_zero_lamellarMap, coord_add, coord_smul, coord_cyclicBasisV2,
      coord_cyclicBasisV3, coord_basisElem, Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [hne]
    norm_num
  · change coord 1 (lamellarMap (cyclicBasisV2 + Real.sqrt 3 • cyclicBasisV3)) =
        coord 1 ((-2 : ℝ) • (e1 + e2))
    simp only [coord_one_lamellarMap, coord_add, coord_smul, coord_cyclicBasisV2,
      coord_cyclicBasisV3, coord_basisElem, Fin.isValue, ↓reduceIte, one_ne_zero]
    field_simp [hne]
    norm_num
  · change coord 2 (lamellarMap (cyclicBasisV2 + Real.sqrt 3 • cyclicBasisV3)) =
        coord 2 ((-2 : ℝ) • (e1 + e2))
    simp only [coord_two_lamellarMap, coord_add, coord_smul, coord_cyclicBasisV2,
      coord_cyclicBasisV3, coord_basisElem, Fin.isValue, ↓reduceIte, Fin.reduceEq]
    field_simp [hne]
    ring

theorem lamellarMap_v2_add_sqrt3_v3_not_mem_nodalPlane :
    lamellarMap (cyclicBasisV2 + Real.sqrt 3 • cyclicBasisV3) ∉ nodalPlane := by
  rw [lamellarMap_v2_add_sqrt3_v3_eq, mem_nodalPlane_iff]
  simp

theorem span_lamellarMap_v2_add_sqrt3_v3_ne_inter :
    Submodule.span ℝ {lamellarMap (cyclicBasisV2 + Real.sqrt 3 • cyclicBasisV3)} ≠
      nodalPlane.map lamellarMap ⊓ nodalPlane := by
  intro h
  have hmem : lamellarMap (cyclicBasisV2 + Real.sqrt 3 • cyclicBasisV3) ∈
      nodalPlane.map lamellarMap ⊓ nodalPlane := by
    rw [← h]
    exact Submodule.subset_span rfl
  exact lamellarMap_v2_add_sqrt3_v3_not_mem_nodalPlane hmem.2

/-! ### 5. Concrete Benchmarks and Separation Witnesses -/

/-- Explicit regular witness in `CyclicAlg3D`: $u = 2 e_1 + e_2$ has tricomplex norm
$\nu(u) = 9 \neq 0$ and is therefore a unit. -/
theorem isRegularElem_two_e1_add_e2 :
    tricomplexNorm ((2 : ℝ) • e1 + e2) = 9 ∧ IsRegularElem ((2 : ℝ) • e1 + e2) := by
  have hnorm : tricomplexNorm ((2 : ℝ) • e1 + e2) = 9 := by
    simp [tricomplexNorm_def]
    norm_num
  refine ⟨hnorm, ?_⟩
  rw [isRegularElem_iff_isUnit, isUnit_iff_tricomplexNorm_ne_zero, hnorm]
  norm_num

/-- Explicit singular zero-divisor witness in `CyclicAlg3D`: nonzero elements $e_1 - e_2 \in \Pi$
and $e_1 + e_2 + e_3 \in \mathsf{t}$ satisfy $(e_1 - e_2)(e_1 + e_2 + e_3) = 0$. -/
theorem singular_zero_divisor_witness :
    (e1 - e2 : CyclicAlg3D) ≠ 0 ∧ (e1 + e2 + e3 : CyclicAlg3D) ≠ 0 ∧
      (e1 - e2) * (e1 + e2 + e3) = 0 ∧
      IsSingularElem (e1 - e2) ∧ IsSingularElem (e1 + e2 + e3) := by
  have h12 : (e1 - e2 : CyclicAlg3D) ≠ 0 := fun h ↦ by
    have h0 : coord 0 (e1 - e2 : CyclicAlg3D) = 0 := by rw [h, coord_zero]
    simp at h0
  have h123 : (e1 + e2 + e3 : CyclicAlg3D) ≠ 0 := fun h ↦ by
    have h0 : coord 0 (e1 + e2 + e3 : CyclicAlg3D) = 0 := by rw [h, coord_zero]
    simp at h0
  have hmul : (e1 - e2) * (e1 + e2 + e3) = 0 :=
    mul_eq_zero_of_mem_nodalPlane_of_mem_trisectorLine
      (by rw [mem_nodalPlane_iff]; simp)
      (by rw [mem_trisectorLine_iff]; simp)
  have hs12 : IsSingularElem (e1 - e2) := by
    rw [isSingularElem_iff_not_isUnit, isUnit_iff_not_mem_nodalPlane_and_not_mem_trisectorLine]
    intro ⟨hnot, _⟩
    exact hnot (by rw [mem_nodalPlane_iff]; simp)
  have hs123 : IsSingularElem (e1 + e2 + e3) := by
    rw [isSingularElem_iff_not_isUnit, isUnit_iff_not_mem_nodalPlane_and_not_mem_trisectorLine]
    intro ⟨_, hnot⟩
    exact hnot (by rw [mem_trisectorLine_iff]; simp)
  exact ⟨h12, h123, hmul, hs12, hs123⟩

end Papers.arxiv_2312_05093
