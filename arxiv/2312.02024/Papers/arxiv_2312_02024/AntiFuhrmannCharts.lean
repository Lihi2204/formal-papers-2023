module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudharshan K, Shantanu Nene, "Concyclic
   Centroids and the Anti-Fuhrmann Triangle", arXiv:2312.02024 (v1),
   https://arxiv.org/abs/2312.02024v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02024.ConicCharts

/-!
# Rational Incircle Chart Infrastructure for the Anti-Fuhrmann Triangle

Auxiliary rational stereographic incircle chart `(r, t₂, t₃)` over `EuclideanSpace ℝ (Fin 2)`
used in the formalization of Section 5 of `arXiv:2312.02024v1` (*Concyclic Centroids and the
Anti-Fuhrmann Triangle* by Sudharshan K and Shantanu Nene).

## Main declarations
* `Papers.arxiv_2312_02024.antiFuhrmann_chart_setup`: produces a planar isometric chart
  `e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)` sending the incenter $I$ to $(0, 0)$ and representing
  all vertices, sub-orthocenters, classical centers, Anti-Fuhrmann vertices $O_A, O_B, O_C$, and
  Anti-Fuhrmann center $O_r$ as explicit rational functions of `(r, t₂, t₃)`.
* `Papers.arxiv_2312_02024.chart_fuhrmann_circumcenters`: rational coordinate formulas for the
  Fuhrmann triangle vertices $O_a, O_b, O_c$ in the same chart.
* `Papers.arxiv_2312_02024.affineIndependent_chart_iff`,
  `Papers.arxiv_2312_02024.mem_circumsphere_chart_iff`,
  `Papers.arxiv_2312_02024.mem_line_of_chart_mem`,
  `Papers.arxiv_2312_02024.pointReflection_chart_eq`,
  `Papers.arxiv_2312_02024.circumcenter_eucl_eq'`: chart transfer lemmas.

## Source correspondence
* `main.tex` (`arXiv:2312.02024v1`):
  - Section 2 (`Remark 2.1`, lines 140–142) and Section 5 (lines 303–364): rational incircle
    coordinate model supporting `Papers.arxiv_2312_02024.AntiFuhrmannTriangle`.

## Formalization Notes
None.
-/

public section

open Affine EuclideanGeometry
open scoped RealInnerProductSpace Matrix

namespace Papers.arxiv_2312_02024

section RationalIncircleAntiFuhrmann

private noncomputable def quarterTurnIso' :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[v 1, -v 0]
  invFun v := !₂[-v 1, v 0]
  map_add' u v := by ext i; fin_cases i <;> [rfl; exact neg_add _ _]
  map_smul' c v := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv v := by ext i; fin_cases i <;> [exact neg_neg _; rfl]
  right_inv v := by ext i; fin_cases i <;> [rfl; exact neg_neg _]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change v 1 ^ 2 + (-v 0) ^ 2 = v 0 ^ 2 + v 1 ^ 2; ring

private noncomputable def reflXIso' :
    EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun v := !₂[-v 0, v 1]
  invFun v := !₂[-v 0, v 1]
  map_add' u v := by ext i; fin_cases i <;> [exact neg_add _ _; rfl]
  map_smul' c v := by ext i; fin_cases i <;> simp [PiLp.smul_apply]
  left_inv v := by ext i; fin_cases i <;> [exact neg_neg _; rfl]
  right_inv v := by ext i; fin_cases i <;> [exact neg_neg _; rfl]
  norm_map' v := by
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), EuclideanSpace.norm_sq_eq,
      EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (-v 0) ^ 2 + v 1 ^ 2 = v 0 ^ 2 + v 1 ^ 2; ring

/-- Rational incircle chart coordinates of vertex $A$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def cA (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (1 + t₂ * t₃), r * (1 - t₂ * t₃) / (1 + t₂ * t₃)]

/-- Rational incircle chart coordinates of vertex $B$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def cB (r t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r / t₃, -r]

/-- Rational incircle chart coordinates of vertex $C$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def cC (r t₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[r / t₂, -r]

/-- Rational incircle chart coordinates of $H_A$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def cHA (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[0, -r * (1 + t₂ * t₃) / (t₂ * t₃)]

/-- Rational incircle chart coordinates of $H_B$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def cHB (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * r * t₃ / (1 + t₂ * t₃), r * t₃ * (1 - t₂ ^ 2) / (t₂ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of $H_C$ in `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def cHC (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[2 * r * t₂ / (1 + t₂ * t₃), r * t₂ * (1 - t₃ ^ 2) / (t₃ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the Nagel point $N_a$. -/
@[expose] noncomputable def cNa (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) * (1 + 2 * t₂ * t₃) / (t₂ * t₃ * (1 + t₂ * t₃)),
    -r * (1 + 3 * t₂ * t₃) / (1 + t₂ * t₃)]

/-- Rational incircle chart coordinates of the orthocenter $H$. -/
@[expose] noncomputable def cH (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (1 + t₂ * t₃),
    r * ((t₃ ^ 2 - 1) * (1 - t₂ ^ 2) - 2 * t₂ * t₃ * (1 + t₂ * t₃)) /
      (2 * t₂ * t₃ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the circumcenter $O$. -/
@[expose] noncomputable def cO (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (2 * t₂ * t₃),
    r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2) /
      (4 * t₂ * t₃ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the Fuhrmann vertex $O_a$. -/
@[expose] noncomputable def cOa (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) / (2 * t₂ * t₃), -r * (1 + 3 * t₂ * t₃) / (2 * t₂ * t₃)]

/-- Rational incircle chart coordinates of the Fuhrmann vertex $O_b$. -/
@[expose] noncomputable def cOb (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (1 + t₂ ^ 2 + 4 * t₂ * t₃) / (2 * t₂ * (1 + t₂ * t₃)),
    r * t₃ * (1 - 3 * t₂ ^ 2) / (2 * t₂ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the Fuhrmann vertex $O_c$. -/
@[expose] noncomputable def cOc (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (1 + t₃ ^ 2 + 4 * t₂ * t₃) / (2 * t₃ * (1 + t₂ * t₃)),
    r * t₂ * (1 - 3 * t₃ ^ 2) / (2 * t₃ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the Anti-Fuhrmann vertex $O_A$. -/
@[expose] noncomputable def cOA (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ + t₃) * (t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃)),
    r * (t₂ + t₃) ^ 2 / (2 * t₂ * t₃ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the Anti-Fuhrmann vertex $O_B$. -/
@[expose] noncomputable def cOB (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * (1 + t₂ * t₃)),
    r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the Anti-Fuhrmann vertex $O_C$. -/
@[expose] noncomputable def cOC (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₃ * (1 + t₂ * t₃)),
    r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃))]

/-- Rational incircle chart coordinates of the Anti-Fuhrmann circle center $O_r$. -/
@[expose] noncomputable def cOr (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  !₂[-r * (t₂ + t₃) / (2 * t₂ * t₃),
    -r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2) /
      (4 * t₂ * t₃ * (1 + t₂ * t₃))]

/-- Denominator polynomial for the common point $X \ne N_a$ in the rational incircle chart. -/
@[expose] noncomputable def denomX (t₂ t₃ : ℝ) : ℝ :=
  1 + t₂ ^ 2 + t₃ ^ 2 + 8 * t₂ * t₃ + 9 * t₂ ^ 2 * t₃ ^ 2

/-- Rational incircle chart coordinates of the common circumcircle point $X \ne N_a$. -/
@[expose] noncomputable def cX (r t₂ t₃ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  let s := -((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃
  (1 - s) • cOr r t₂ t₃ + s • cH r t₂ t₃

/-- Definitional unfolding of `cA`. -/
theorem cA_def (r t₂ t₃ : ℝ) :
    cA r t₂ t₃ = !₂[r * (t₂ + t₃) / (1 + t₂ * t₃), r * (1 - t₂ * t₃) / (1 + t₂ * t₃)] := rfl

/-- Zeroth coordinate of `cA r t₂ t₃`. -/
@[simp, grind =] theorem cA_zero (r t₂ t₃ : ℝ) :
    cA r t₂ t₃ 0 = r * (t₂ + t₃) / (1 + t₂ * t₃) := rfl

/-- First coordinate of `cA r t₂ t₃`. -/
@[simp, grind =] theorem cA_one (r t₂ t₃ : ℝ) :
    cA r t₂ t₃ 1 = r * (1 - t₂ * t₃) / (1 + t₂ * t₃) := rfl

/-- Definitional unfolding of `cB`. -/
theorem cB_def (r t₃ : ℝ) : cB r t₃ = !₂[r / t₃, -r] := rfl
/-- Zeroth coordinate of `cB r t₃`. -/
@[simp, grind =] theorem cB_zero (r t₃ : ℝ) : cB r t₃ 0 = r / t₃ := rfl
/-- First coordinate of `cB r t₃`. -/
@[simp, grind =] theorem cB_one (r t₃ : ℝ) : cB r t₃ 1 = -r := rfl

/-- Definitional unfolding of `cC`. -/
theorem cC_def (r t₂ : ℝ) : cC r t₂ = !₂[r / t₂, -r] := rfl
/-- Zeroth coordinate of `cC r t₂`. -/
@[simp, grind =] theorem cC_zero (r t₂ : ℝ) : cC r t₂ 0 = r / t₂ := rfl
/-- First coordinate of `cC r t₂`. -/
@[simp, grind =] theorem cC_one (r t₂ : ℝ) : cC r t₂ 1 = -r := rfl

/-- Definitional unfolding of `cHA`. -/
theorem cHA_def (r t₂ t₃ : ℝ) : cHA r t₂ t₃ = !₂[0, -r * (1 + t₂ * t₃) / (t₂ * t₃)] := rfl
/-- Zeroth coordinate of `cHA r t₂ t₃`. -/
@[simp, grind =] theorem cHA_zero (r t₂ t₃ : ℝ) : cHA r t₂ t₃ 0 = 0 := rfl
/-- First coordinate of `cHA r t₂ t₃`. -/
@[simp, grind =] theorem cHA_one (r t₂ t₃ : ℝ) :
    cHA r t₂ t₃ 1 = -r * (1 + t₂ * t₃) / (t₂ * t₃) := rfl

/-- Definitional unfolding of `cHB`. -/
theorem cHB_def (r t₂ t₃ : ℝ) :
    cHB r t₂ t₃ =
      !₂[2 * r * t₃ / (1 + t₂ * t₃), r * t₃ * (1 - t₂ ^ 2) / (t₂ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cHB r t₂ t₃`. -/
@[simp, grind =] theorem cHB_zero (r t₂ t₃ : ℝ) :
    cHB r t₂ t₃ 0 = 2 * r * t₃ / (1 + t₂ * t₃) := rfl
/-- First coordinate of `cHB r t₂ t₃`. -/
@[simp, grind =] theorem cHB_one (r t₂ t₃ : ℝ) :
    cHB r t₂ t₃ 1 = r * t₃ * (1 - t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cHC`. -/
theorem cHC_def (r t₂ t₃ : ℝ) :
    cHC r t₂ t₃ =
      !₂[2 * r * t₂ / (1 + t₂ * t₃), r * t₂ * (1 - t₃ ^ 2) / (t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cHC r t₂ t₃`. -/
@[simp, grind =] theorem cHC_zero (r t₂ t₃ : ℝ) :
    cHC r t₂ t₃ 0 = 2 * r * t₂ / (1 + t₂ * t₃) := rfl
/-- First coordinate of `cHC r t₂ t₃`. -/
@[simp, grind =] theorem cHC_one (r t₂ t₃ : ℝ) :
    cHC r t₂ t₃ 1 = r * t₂ * (1 - t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cNa`. -/
theorem cNa_def (r t₂ t₃ : ℝ) :
    cNa r t₂ t₃ =
      !₂[r * (t₂ + t₃) * (1 + 2 * t₂ * t₃) / (t₂ * t₃ * (1 + t₂ * t₃)),
        -r * (1 + 3 * t₂ * t₃) / (1 + t₂ * t₃)] := rfl
/-- Zeroth coordinate of `cNa r t₂ t₃`. -/
@[simp, grind =] theorem cNa_zero (r t₂ t₃ : ℝ) :
    cNa r t₂ t₃ 0 = r * (t₂ + t₃) * (1 + 2 * t₂ * t₃) / (t₂ * t₃ * (1 + t₂ * t₃)) := rfl
/-- First coordinate of `cNa r t₂ t₃`. -/
@[simp, grind =] theorem cNa_one (r t₂ t₃ : ℝ) :
    cNa r t₂ t₃ 1 = -r * (1 + 3 * t₂ * t₃) / (1 + t₂ * t₃) := rfl

/-- Definitional unfolding of `cH`. -/
theorem cH_def (r t₂ t₃ : ℝ) :
    cH r t₂ t₃ =
      !₂[r * (t₂ + t₃) / (1 + t₂ * t₃),
        r * ((t₃ ^ 2 - 1) * (1 - t₂ ^ 2) - 2 * t₂ * t₃ * (1 + t₂ * t₃)) /
          (2 * t₂ * t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cH r t₂ t₃`. -/
@[simp, grind =] theorem cH_zero (r t₂ t₃ : ℝ) :
    cH r t₂ t₃ 0 = r * (t₂ + t₃) / (1 + t₂ * t₃) := rfl
/-- First coordinate of `cH r t₂ t₃`. -/
@[simp, grind =] theorem cH_one (r t₂ t₃ : ℝ) :
    cH r t₂ t₃ 1 =
      r * ((t₃ ^ 2 - 1) * (1 - t₂ ^ 2) - 2 * t₂ * t₃ * (1 + t₂ * t₃)) /
        (2 * t₂ * t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cO`. -/
theorem cO_def (r t₂ t₃ : ℝ) :
    cO r t₂ t₃ =
      !₂[r * (t₂ + t₃) / (2 * t₂ * t₃),
        r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2) /
          (4 * t₂ * t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cO r t₂ t₃`. -/
@[simp, grind =] theorem cO_zero (r t₂ t₃ : ℝ) :
    cO r t₂ t₃ 0 = r * (t₂ + t₃) / (2 * t₂ * t₃) := rfl
/-- First coordinate of `cO r t₂ t₃`. -/
@[simp, grind =] theorem cO_one (r t₂ t₃ : ℝ) :
    cO r t₂ t₃ 1 =
      r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2) /
        (4 * t₂ * t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cOa`. -/
theorem cOa_def (r t₂ t₃ : ℝ) :
    cOa r t₂ t₃ = !₂[r * (t₂ + t₃) / (2 * t₂ * t₃), -r * (1 + 3 * t₂ * t₃) / (2 * t₂ * t₃)] := rfl
/-- Zeroth coordinate of `cOa r t₂ t₃`. -/
@[simp, grind =] theorem cOa_zero (r t₂ t₃ : ℝ) :
    cOa r t₂ t₃ 0 = r * (t₂ + t₃) / (2 * t₂ * t₃) := rfl
/-- First coordinate of `cOa r t₂ t₃`. -/
@[simp, grind =] theorem cOa_one (r t₂ t₃ : ℝ) :
    cOa r t₂ t₃ 1 = -r * (1 + 3 * t₂ * t₃) / (2 * t₂ * t₃) := rfl

/-- Definitional unfolding of `cOb`. -/
theorem cOb_def (r t₂ t₃ : ℝ) :
    cOb r t₂ t₃ =
      !₂[r * (1 + t₂ ^ 2 + 4 * t₂ * t₃) / (2 * t₂ * (1 + t₂ * t₃)),
        r * t₃ * (1 - 3 * t₂ ^ 2) / (2 * t₂ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cOb r t₂ t₃`. -/
@[simp, grind =] theorem cOb_zero (r t₂ t₃ : ℝ) :
    cOb r t₂ t₃ 0 = r * (1 + t₂ ^ 2 + 4 * t₂ * t₃) / (2 * t₂ * (1 + t₂ * t₃)) := rfl
/-- First coordinate of `cOb r t₂ t₃`. -/
@[simp, grind =] theorem cOb_one (r t₂ t₃ : ℝ) :
    cOb r t₂ t₃ 1 = r * t₃ * (1 - 3 * t₂ ^ 2) / (2 * t₂ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cOc`. -/
theorem cOc_def (r t₂ t₃ : ℝ) :
    cOc r t₂ t₃ =
      !₂[r * (1 + t₃ ^ 2 + 4 * t₂ * t₃) / (2 * t₃ * (1 + t₂ * t₃)),
        r * t₂ * (1 - 3 * t₃ ^ 2) / (2 * t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cOc r t₂ t₃`. -/
@[simp, grind =] theorem cOc_zero (r t₂ t₃ : ℝ) :
    cOc r t₂ t₃ 0 = r * (1 + t₃ ^ 2 + 4 * t₂ * t₃) / (2 * t₃ * (1 + t₂ * t₃)) := rfl
/-- First coordinate of `cOc r t₂ t₃`. -/
@[simp, grind =] theorem cOc_one (r t₂ t₃ : ℝ) :
    cOc r t₂ t₃ 1 = r * t₂ * (1 - 3 * t₃ ^ 2) / (2 * t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cOA`. -/
theorem cOA_def (r t₂ t₃ : ℝ) :
    cOA r t₂ t₃ =
      !₂[r * (t₂ + t₃) * (t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃)),
        r * (t₂ + t₃) ^ 2 / (2 * t₂ * t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cOA r t₂ t₃`. -/
@[simp, grind =] theorem cOA_zero (r t₂ t₃ : ℝ) :
    cOA r t₂ t₃ 0 = r * (t₂ + t₃) * (t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃)) := rfl
/-- First coordinate of `cOA r t₂ t₃`. -/
@[simp, grind =] theorem cOA_one (r t₂ t₃ : ℝ) :
    cOA r t₂ t₃ 1 = r * (t₂ + t₃) ^ 2 / (2 * t₂ * t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cOB`. -/
theorem cOB_def (r t₂ t₃ : ℝ) :
    cOB r t₂ t₃ =
      !₂[r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * (1 + t₂ * t₃)),
        r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cOB r t₂ t₃`. -/
@[simp, grind =] theorem cOB_zero (r t₂ t₃ : ℝ) :
    cOB r t₂ t₃ 0 = r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * (1 + t₂ * t₃)) := rfl
/-- First coordinate of `cOB r t₂ t₃`. -/
@[simp, grind =] theorem cOB_one (r t₂ t₃ : ℝ) :
    cOB r t₂ t₃ 1 = r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cOC`. -/
theorem cOC_def (r t₂ t₃ : ℝ) :
    cOC r t₂ t₃ =
      !₂[r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₃ * (1 + t₂ * t₃)),
        r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cOC r t₂ t₃`. -/
@[simp, grind =] theorem cOC_zero (r t₂ t₃ : ℝ) :
    cOC r t₂ t₃ 0 = r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₃ * (1 + t₂ * t₃)) := rfl
/-- First coordinate of `cOC r t₂ t₃`. -/
@[simp, grind =] theorem cOC_one (r t₂ t₃ : ℝ) :
    cOC r t₂ t₃ 1 = r * (t₃ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `cOr`. -/
theorem cOr_def (r t₂ t₃ : ℝ) :
    cOr r t₂ t₃ =
      !₂[-r * (t₂ + t₃) / (2 * t₂ * t₃),
        -r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2) /
          (4 * t₂ * t₃ * (1 + t₂ * t₃))] := rfl
/-- Zeroth coordinate of `cOr r t₂ t₃`. -/
@[simp, grind =] theorem cOr_zero (r t₂ t₃ : ℝ) :
    cOr r t₂ t₃ 0 = -r * (t₂ + t₃) / (2 * t₂ * t₃) := rfl
/-- First coordinate of `cOr r t₂ t₃`. -/
@[simp, grind =] theorem cOr_one (r t₂ t₃ : ℝ) :
    cOr r t₂ t₃ 1 =
      -r * ((1 - t₂ ^ 2) * (1 - t₃ ^ 2) - 4 * t₂ ^ 2 * t₃ ^ 2) /
        (4 * t₂ * t₃ * (1 + t₂ * t₃)) := rfl

/-- Definitional unfolding of `denomX`. -/
theorem denomX_def (t₂ t₃ : ℝ) :
    denomX t₂ t₃ = 1 + t₂ ^ 2 + t₃ ^ 2 + 8 * t₂ * t₃ + 9 * t₂ ^ 2 * t₃ ^ 2 := rfl

/-- Definitional unfolding of `cX`. -/
theorem cX_def (r t₂ t₃ : ℝ) :
    cX r t₂ t₃ =
      (1 - -((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃) • cOr r t₂ t₃ +
        (-((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃) • cH r t₂ t₃ := rfl

/-- Zeroth coordinate of `cX r t₂ t₃`. -/
@[simp, grind =] theorem cX_zero (r t₂ t₃ : ℝ) :
    cX r t₂ t₃ 0 =
      (1 - -((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃) * cOr r t₂ t₃ 0 +
        (-((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃) * cH r t₂ t₃ 0 := rfl

/-- First coordinate of `cX r t₂ t₃`. -/
@[simp, grind =] theorem cX_one (r t₂ t₃ : ℝ) :
    cX r t₂ t₃ 1 =
      (1 - -((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃) * cOr r t₂ t₃ 1 +
        (-((1 + t₂ ^ 2) * (1 + t₃ ^ 2)) / denomX t₂ t₃) * cH r t₂ t₃ 1 := rfl

/-- Equivalence of affine independence under an isometric planar chart `e`. -/
theorem affineIndependent_chart_iff
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C : P} {A' B' C' : EuclideanSpace ℝ (Fin 2)}
    (hA : e A = A') (hB : e B = B') (hC : e C = C') :
    AffineIndependent ℝ ![A, B, C] ↔ AffineIndependent ℝ ![A', B', C'] := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · convert h.map' e.toAffineMap e.injective using 1; funext i; fin_cases i <;> simp [hA, hB, hC]
  · convert h.map' e.symm.toAffineMap e.symm.injective using 1
    funext i; fin_cases i <;> simp [← hA, ← hB, ← hC]

/-- Characterization of circumcircle membership in an isometric planar chart `e`. -/
theorem mem_circumsphere_chart_iff
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    (T : Affine.Triangle ℝ P) {O' P0' : EuclideanSpace ℝ (Fin 2)}
    (hO : e T.circumcenter = O') (hP0 : e (T.points 0) = P0') (X : P) :
    X ∈ T.circumsphere ↔
      (e X 0 - O' 0) ^ 2 + (e X 1 - O' 1) ^ 2 = (P0' 0 - O' 0) ^ 2 + (P0' 1 - O' 1) ^ 2 := by
  rw [mem_sphere, Affine.Simplex.circumsphere_center, Affine.Simplex.circumsphere_radius,
    ← Affine.Simplex.dist_circumcenter_eq_circumradius' T 0, dist_comm T.circumcenter,
    ← e.dist_map X, ← e.dist_map (T.points 0), hO, hP0,
    ← sq_eq_sq₀ dist_nonneg dist_nonneg, eucl_dist_sq, eucl_dist_sq]

/-- Pullback of line membership along an isometric planar chart `e`. -/
theorem mem_line_of_chart_mem
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B X : P} {A' B' : EuclideanSpace ℝ (Fin 2)}
    (hA : e A = A') (hB : e B = B') (hmem : e X ∈ line[ℝ, A', B']) :
    X ∈ line[ℝ, A, B] := by
  have hmap : (line[ℝ, A, B]).map e.toAffineMap = line[ℝ, A', B'] := by
    rw [AffineSubspace.map_span, Set.image_pair]
    change line[ℝ, e A, e B] = line[ℝ, A', B']; rw [hA, hB]
  rw [← hmap] at hmem
  rcases hmem with ⟨Y, hY, hYX⟩
  exact e.injective hYX ▸ hY

/-- Coordinate criterion for a point reflection about the midpoint of $H$ and $I$ when
$e I = 0$. -/
theorem pointReflection_chart_eq
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {H I X Y : P} {H' X' Y' : EuclideanSpace ℝ (Fin 2)}
    (hH : e H = H') (hI : e I = !₂[0, 0]) (hX : e X = X') (hY : e Y = Y')
    (h0 : H' 0 - X' 0 = Y' 0) (h1 : H' 1 - X' 1 = Y' 1) :
    Equiv.pointReflection (midpoint ℝ H I) X = Y := by
  apply e.injective
  have heM : e (midpoint ℝ H I) = midpoint ℝ H' !₂[0, 0] := by
    change e.toAffineEquiv (midpoint ℝ H I) = midpoint ℝ H' !₂[0, 0]
    rw [e.toAffineEquiv.map_midpoint]; exact congrArg₂ (midpoint ℝ) hH hI
  rw [Equiv.pointReflection_apply, e.map_vadd, e.map_vsub, heM, hX, hY]
  ext i; fin_cases i <;>
    · simp only [midpoint_eq_smul_add, vadd_eq_add, vsub_eq_sub, PiLp.add_apply, PiLp.sub_apply,
        PiLp.smul_apply, smul_eq_mul, invOf_eq_inv]
      first
      | (change (2 : ℝ)⁻¹ * (H' 0 + 0) - X' 0 + (2 : ℝ)⁻¹ * (H' 0 + 0) = Y' 0; linarith)
      | (change (2 : ℝ)⁻¹ * (H' 1 + 0) - X' 1 + (2 : ℝ)⁻¹ * (H' 1 + 0) = Y' 1; linarith)

private theorem map_mkTriangle_eq'
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C])
    {A' B' C' : EuclideanSpace ℝ (Fin 2)} (h' : AffineIndependent ℝ ![A', B', C'])
    (hA : e A = A') (hB : e B = B') (hC : e C = C') :
    (mkTriangle h).map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective =
      mkTriangle h' := by
  ext i; fin_cases i <;> simp [mkTriangle_def, hA, hB, hC]

private theorem eucl_inner_eq'' (x y : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, y⟫ = x 0 * y 0 + x 1 * y 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]
  simp only [RCLike.inner_apply, conj_trivial, mul_comm]

private theorem affineSpan_eucl_triangle_top'
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) :
    affineSpan ℝ (Set.range T.points) = ⊤ := by
  have hdir : (affineSpan ℝ (Set.range T.points)).direction = ⊤ := by
    refine Submodule.eq_top_of_finrank_eq ?_
    rw [direction_affineSpan, T.independent.finrank_vectorSpan, finrank_euclideanSpace]; simp
  rw [eq_top_iff]; intro x _
  have hy : T.points 0 ∈ affineSpan ℝ (Set.range T.points) := subset_affineSpan ℝ _ ⟨0, rfl⟩
  exact (AffineSubspace.vsub_right_mem_direction_iff_mem hy _).mp (by rw [hdir]; trivial)

private theorem orthocenter_eucl_eq'
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (X : EuclideanSpace ℝ (Fin 2))
    (h1 : ⟪X -ᵥ T.points 0, T.points 1 -ᵥ T.points 2⟫ = 0)
    (h2 : ⟪X -ᵥ T.points 1, T.points 2 -ᵥ T.points 0⟫ = 0) :
    T.orthocenter = X := by
  have hmem : X ∈ affineSpan ℝ (Set.range T.points) := by
    rw [affineSpan_eucl_triangle_top' T]; trivial
  refine (T.eq_orthocenter_of_forall_mem_altitude (i₁ := 0) (i₂ := 1) (by decide) ?_ ?_).symm <;>
    · first
      | rw [T.altitude_eq_mongePlane (i₂ := 1) (i₃ := 2) (by decide) (by decide) (by decide)]
      | rw [T.altitude_eq_mongePlane (i₂ := 2) (i₃ := 0) (by decide) (by decide) (by decide)]
      rw [Affine.Simplex.mongePlane_def, AffineSubspace.mem_inf_iff]
      refine ⟨?_, hmem⟩
      first
      | have hc : ({1, 2}ᶜ : Finset (Fin 3)) = {0} := by decide
        rw [hc]
      | have hc : ({2, 0}ᶜ : Finset (Fin 3)) = {1} := by decide
        rw [hc]
      rw [Finset.centroid_singleton, ← AffineSubspace.vsub_right_mem_direction_iff_mem
        (AffineSubspace.self_mem_mk' _ _),
        AffineSubspace.direction_mk', Submodule.mem_orthogonal']
      rintro z hz; rcases Submodule.mem_span_singleton.mp hz with ⟨r, rfl⟩
      first | rw [real_inner_smul_right, h1, mul_zero] | rw [real_inner_smul_right, h2, mul_zero]

/-- Characterization of the circumcenter of a triangle in `EuclideanSpace ℝ (Fin 2)` by equal
squared distances to its three vertices. -/
theorem circumcenter_eucl_eq'
    (T : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2))) (X : EuclideanSpace ℝ (Fin 2))
    (h1 : dist (T.points 1) X ^ 2 = dist (T.points 0) X ^ 2)
    (h2 : dist (T.points 2) X ^ 2 = dist (T.points 0) X ^ 2) :
    T.circumcenter = X := by
  have hmem : X ∈ affineSpan ℝ (Set.range T.points) := by
    rw [affineSpan_eucl_triangle_top' T]; trivial
  refine (T.eq_circumcenter_of_dist_eq hmem (r := dist (T.points 0) X) fun i ↦ ?_).symm
  fin_cases i <;> [rfl; exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h1;
    exact (sq_eq_sq₀ dist_nonneg dist_nonneg).mp h2]

private theorem eucl_incircle_signed_coords'
    (T₁ : Affine.Triangle ℝ (EuclideanSpace ℝ (Fin 2)))
    (hT₁I : T₁.incenter = !₂[0, 0])
    (hT₁D : T₁.touchpoint ∅ 0 = !₂[0, -T₁.inradius]) :
    ∃ t₂ t₃ : ℝ,
      ((0 < t₂ ∧ t₃ < 0) ∨ (t₂ < 0 ∧ 0 < t₃)) ∧ 0 < 1 + t₂ * t₃ ∧
      T₁.points 0 = cA T₁.inradius t₂ t₃ ∧
      T₁.points 1 = cB T₁.inradius t₃ ∧
      T₁.points 2 = cC T₁.inradius t₂ := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨by simp⟩
  set r := T₁.inradius
  have hr : 0 < r := T₁.inradius_pos
  set A₁ := T₁.points 0; set B₁ := T₁.points 1; set C₁ := T₁.points 2
  set E₁ := T₁.touchpoint ∅ 1; set F₁ := T₁.touchpoint ∅ 2
  have hBC_orth : line[ℝ, B₁, C₁] = T₁.insphere.orthRadius !₂[0, -r] := by
    rw [← hT₁D]
    exact T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
  have hCA_orth : line[ℝ, C₁, A₁] = T₁.insphere.orthRadius E₁ :=
    T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
  have hAB_orth : line[ℝ, A₁, B₁] = T₁.insphere.orthRadius F₁ :=
    T₁.affineSpan_pair_eq_orthRadius_insphere (by decide) (by decide) (by decide)
  have hy_neg_r : ∀ Q : EuclideanSpace ℝ (Fin 2),
      Q ∈ T₁.insphere.orthRadius !₂[0, -r] → Q 1 = -r := by
    intro Q hQ
    rw [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I, eucl_inner_eq''] at hQ
    change (Q 0 - 0) * (0 - 0) + (Q 1 - -r) * (-r - 0) = 0 at hQ
    have hz := (mul_eq_zero.mp (show (Q 1 + r) * r = 0 by linarith)).resolve_right hr.ne'
    linarith
  have hB₁_y : B₁ 1 = -r := hy_neg_r B₁ (hBC_orth ▸ left_mem_affineSpan_pair ℝ B₁ C₁)
  have hC₁_y : C₁ 1 = -r := hy_neg_r C₁ (hBC_orth ▸ right_mem_affineSpan_pair ℝ B₁ C₁)
  have h_touch_sq : ∀ {i : Fin 3}, T₁.touchpoint ∅ i 0 ^ 2 + T₁.touchpoint ∅ i 1 ^ 2 = r ^ 2 := by
    intro i; have hd := T₁.dist_incenter i
    rw [hT₁I, ← sq_eq_sq₀ dist_nonneg hr.le, eucl_dist_sq] at hd
    change (0 - T₁.touchpoint ∅ i 0) ^ 2 + (0 - T₁.touchpoint ∅ i 1) ^ 2 = r ^ 2 at hd; linarith
  have hE₁_sq : E₁ 0 ^ 2 + E₁ 1 ^ 2 = r ^ 2 := h_touch_sq
  have hF₁_sq : F₁ 0 ^ 2 + F₁ 1 ^ 2 = r ^ 2 := h_touch_sq
  have hA₁_not_BC : A₁ ∉ line[ℝ, B₁, C₁] := by
    intro hA₁_in
    have hdet0 : (B₁ 0 - A₁ 0) * (C₁ 1 - A₁ 1) - (B₁ 1 - A₁ 1) * (C₁ 0 - A₁ 0) = 0 := by
      have hcol : Collinear ℝ ({A₁, B₁, C₁} : Set (EuclideanSpace ℝ (Fin 2))) :=
        collinear_insert_of_mem_affineSpan_pair hA₁_in
      rwa [← affineToProj_det_eq_zero_iff_collinear, det_affineToProj] at hcol
    have hp : ![A₁, B₁, C₁] = T₁.points := by funext i; fin_cases i <;> rfl
    exact (affineIndependent_eucl_iff A₁ B₁ C₁).mp (hp.symm ▸ T₁.independent) hdet0
  have hE₁_y_ne : E₁ 1 + r ≠ 0 := fun h0 ↦ by
    have hEy : E₁ 1 = -r := by linarith
    have hEx : E₁ 0 = 0 := by nlinarith [sq_nonneg (E₁ 0)]
    have hED : E₁ = !₂[0, -r] := by ext i; fin_cases i <;> [exact hEx; exact hEy]
    apply hA₁_not_BC; rw [hBC_orth, ← hED, ← hCA_orth]; exact right_mem_affineSpan_pair ℝ C₁ A₁
  have hF₁_y_ne : F₁ 1 + r ≠ 0 := fun h0 ↦ by
    have hFy : F₁ 1 = -r := by linarith
    have hFx : F₁ 0 = 0 := by nlinarith [sq_nonneg (F₁ 0)]
    have hFD : F₁ = !₂[0, -r] := by ext i; fin_cases i <;> [exact hFx; exact hFy]
    apply hA₁_not_BC; rw [hBC_orth, ← hFD, ← hAB_orth]; exact left_mem_affineSpan_pair ℝ A₁ B₁
  set t₂ := E₁ 0 / (E₁ 1 + r); set t₃ := F₁ 0 / (F₁ 1 + r)
  have ht₂_sq : 1 + t₂ ^ 2 = 2 * r / (E₁ 1 + r) := by
    dsimp [t₂]; field_simp [hE₁_y_ne]; linear_combination hE₁_sq
  have ht₃_sq : 1 + t₃ ^ 2 = 2 * r / (F₁ 1 + r) := by
    dsimp [t₃]; field_simp [hF₁_y_ne]; linear_combination hF₁_sq
  have ht₂_sq_ne : 1 + t₂ ^ 2 ≠ 0 := by rw [ht₂_sq]; exact div_ne_zero (by positivity) hE₁_y_ne
  have ht₃_sq_ne : 1 + t₃ ^ 2 ≠ 0 := by rw [ht₃_sq]; exact div_ne_zero (by positivity) hF₁_y_ne
  have hE₁_0 : E₁ 0 = 2 * r * t₂ / (1 + t₂ ^ 2) := by
    rw [ht₂_sq]; dsimp [t₂]; field_simp [hr.ne', hE₁_y_ne]
  have hE₁_1 : E₁ 1 = r * (1 - t₂ ^ 2) / (1 + t₂ ^ 2) := by
    have hnum : 1 - t₂ ^ 2 = 2 * E₁ 1 / (E₁ 1 + r) := by
      dsimp [t₂]; field_simp [hE₁_y_ne]; linear_combination -hE₁_sq
    rw [ht₂_sq, hnum]; field_simp [hr.ne', hE₁_y_ne]
  have hF₁_0 : F₁ 0 = 2 * r * t₃ / (1 + t₃ ^ 2) := by
    rw [ht₃_sq]; dsimp [t₃]; field_simp [hr.ne', hF₁_y_ne]
  have hF₁_1 : F₁ 1 = r * (1 - t₃ ^ 2) / (1 + t₃ ^ 2) := by
    have hnum : 1 - t₃ ^ 2 = 2 * F₁ 1 / (F₁ 1 + r) := by
      dsimp [t₃]; field_simp [hF₁_y_ne]; linear_combination -hF₁_sq
    rw [ht₃_sq, hnum]; field_simp [hr.ne', hF₁_y_ne]
  have horth_eq : ∀ {Q P : EuclideanSpace ℝ (Fin 2)},
      Q ∈ T₁.insphere.orthRadius P → (Q 0 - P 0) * P 0 + (Q 1 - P 1) * P 1 = 0 := by
    intro Q P hm
    rw [Sphere.mem_orthRadius_iff_inner_left, T₁.insphere_center, hT₁I, eucl_inner_eq''] at hm
    simpa [sub_zero] using hm
  have hC₁_orth := horth_eq (hCA_orth ▸ left_mem_affineSpan_pair ℝ C₁ A₁)
  have hB₁_orth := horth_eq (hAB_orth ▸ right_mem_affineSpan_pair ℝ A₁ B₁)
  have hA₁_orth1 := horth_eq (hCA_orth ▸ right_mem_affineSpan_pair ℝ C₁ A₁)
  have hA₁_orth2 := horth_eq (hAB_orth ▸ left_mem_affineSpan_pair ℝ A₁ B₁)
  have ht₂_ne : t₂ ≠ 0 := fun ht0 ↦ by
    rw [hC₁_y, hE₁_0, hE₁_1, ht0] at hC₁_orth; norm_num at hC₁_orth
    rcases hC₁_orth with h | h <;> linarith
  have ht₃_ne : t₃ ≠ 0 := fun ht0 ↦ by
    rw [hB₁_y, hF₁_0, hF₁_1, ht0] at hB₁_orth; norm_num at hB₁_orth
    rcases hB₁_orth with h | h <;> linarith
  have hC₁_0 : C₁ 0 = r / t₂ := by
    rw [hC₁_y, hE₁_0, hE₁_1] at hC₁_orth; field_simp [ht₂_sq_ne] at hC₁_orth
    have hlin : 2 * r * (1 + t₂ ^ 2) * (C₁ 0 * t₂ - r) = 0 := by linear_combination hC₁_orth
    exact eq_div_of_mul_eq ht₂_ne
      (by linarith [(mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by positivity) ht₂_sq_ne)])
  have hB₁_0 : B₁ 0 = r / t₃ := by
    rw [hB₁_y, hF₁_0, hF₁_1] at hB₁_orth; field_simp [ht₃_sq_ne] at hB₁_orth
    have hlin : 2 * r * (1 + t₃ ^ 2) * (B₁ 0 * t₃ - r) = 0 := by linear_combination hB₁_orth
    exact eq_div_of_mul_eq ht₃_ne
      (by linarith [(mul_eq_zero.mp hlin).resolve_left (mul_ne_zero (by positivity) ht₃_sq_ne)])
  have ht₂_ne_t₃ : t₂ ≠ t₃ := fun heq ↦ T₁.independent.injective.ne (by decide : (1 : Fin 3) ≠ 2)
    (by
      ext i; fin_cases i <;> [exact hB₁_0.trans (heq ▸ hC₁_0.symm); exact hB₁_y.trans hC₁_y.symm])
  have hA₁_eq1 : 2 * t₂ * A₁ 0 + (1 - t₂ ^ 2) * A₁ 1 = r * (1 + t₂ ^ 2) := by
    rw [hE₁_0, hE₁_1] at hA₁_orth1; field_simp [ht₂_sq_ne] at hA₁_orth1
    have hlin : r * (1 + t₂ ^ 2) *
        (2 * t₂ * A₁ 0 + (1 - t₂ ^ 2) * A₁ 1 - r * (1 + t₂ ^ 2)) = 0 := by
      linear_combination hA₁_orth1
    linarith [(mul_eq_zero.mp hlin).resolve_left (mul_ne_zero hr.ne' ht₂_sq_ne)]
  have hA₁_eq2 : 2 * t₃ * A₁ 0 + (1 - t₃ ^ 2) * A₁ 1 = r * (1 + t₃ ^ 2) := by
    rw [hF₁_0, hF₁_1] at hA₁_orth2; field_simp [ht₃_sq_ne] at hA₁_orth2
    have hlin : r * (1 + t₃ ^ 2) *
        (2 * t₃ * A₁ 0 + (1 - t₃ ^ 2) * A₁ 1 - r * (1 + t₃ ^ 2)) = 0 := by
      linear_combination hA₁_orth2
    linarith [(mul_eq_zero.mp hlin).resolve_left (mul_ne_zero hr.ne' ht₃_sq_ne)]
  have hA₁_lin : 2 * A₁ 0 = (t₂ + t₃) * (A₁ 1 + r) := by
    have hdiff : (t₂ - t₃) * (2 * A₁ 0 - (t₂ + t₃) * (A₁ 1 + r)) = 0 := by
      linear_combination hA₁_eq1 - hA₁_eq2
    linarith [(mul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr ht₂_ne_t₃)]
  have hA₁_y_rel : (1 + t₂ * t₃) * (A₁ 1 + r) = 2 * r := by
    linear_combination hA₁_eq1 - t₂ * hA₁_lin
  have h1t₂t₃_ne : 1 + t₂ * t₃ ≠ 0 := fun h0 ↦ by
    rw [h0, zero_mul] at hA₁_y_rel; linarith
  have hA₁_1 : A₁ 1 = r * (1 - t₂ * t₃) / (1 + t₂ * t₃) :=
    eq_div_of_mul_eq h1t₂t₃_ne (by linear_combination hA₁_y_rel)
  have hA₁_0 : A₁ 0 = r * (t₂ + t₃) / (1 + t₂ * t₃) :=
    eq_div_of_mul_eq h1t₂t₃_ne (by
      have : 2 * (1 + t₂ * t₃) * A₁ 0 = 2 * (r * (t₂ + t₃)) := by
        linear_combination (1 + t₂ * t₃) * hA₁_lin + (t₂ + t₃) * hA₁_y_rel
      linarith)
  set w0 := T₁.excenterWeights ∅ 0
  set w1 := T₁.excenterWeights ∅ 1
  set w2 := T₁.excenterWeights ∅ 2
  have hw_sum : w0 + w1 + w2 = 1 := by
    simpa [w0, w1, w2, Fin.sum_univ_three] using
      T₁.excenterExists_empty.sum_excenterWeights_eq_one
  have hw0_pos : 0 < w0 := T₁.excenterWeights_empty_pos 0
  have hw1_pos : 0 < w1 := T₁.excenterWeights_empty_pos 1
  have hw2_pos : 0 < w2 := T₁.excenterWeights_empty_pos 2
  have hI_comb : w0 • A₁ + w1 • B₁ + w2 • C₁ = !₂[0, 0] := by
    have hc : T₁.incenter =
        Finset.univ.affineCombination ℝ T₁.points (T₁.excenterWeights ∅) := rfl
    rw [hT₁I, Finset.affineCombination_eq_weightedVSubOfPoint_vadd_of_sum_eq_one _ _ _
      T₁.excenterExists_empty.sum_excenterWeights_eq_one !₂[0, 0],
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three] at hc
    have hz : (!₂[0, 0] : EuclideanSpace ℝ (Fin 2)) = 0 := by ext i; fin_cases i <;> rfl
    change !₂[0, 0] =
      w0 • (A₁ - !₂[0, 0]) + w1 • (B₁ - !₂[0, 0]) + w2 • (C₁ - !₂[0, 0]) + !₂[0, 0] at hc
    rw [hz, sub_zero, sub_zero, sub_zero, add_zero] at hc; rw [hz]; exact hc.symm
  have hI_0 : w0 * A₁ 0 + w1 * B₁ 0 + w2 * C₁ 0 = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) hI_comb
  have hI_1 : w0 * A₁ 1 + w1 * B₁ 1 + w2 * C₁ 1 = 0 := by
    simpa [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using
      congrArg (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) hI_comb
  clear_value t₂ t₃ w0 w1 w2
  have h1t₂t₃_pos : 0 < 1 + t₂ * t₃ := by
    rw [hA₁_1, hB₁_y, hC₁_y] at hI_1
    have hrel : w0 * (2 * r / (1 + t₂ * t₃)) = r := by
      have h1 : w0 * (r * (1 - t₂ * t₃) / (1 + t₂ * t₃) + r) = r := by
        linear_combination hI_1 + r * hw_sum
      have h2 : r * (1 - t₂ * t₃) / (1 + t₂ * t₃) + r = 2 * r / (1 + t₂ * t₃) := by
        field_simp [h1t₂t₃_ne]; ring
      rwa [h2] at h1
    refine (div_pos_iff_of_pos_left (by positivity)).mp (by_contra fun hle ↦ ?_)
    push Not at hle
    have hle2 : 2 * r / (1 + t₂ * t₃) ≤ 0 := by
      rw [mul_div_assoc]; exact mul_nonpos_of_nonneg_of_nonpos (by norm_num) hle
    have : w0 * (2 * r / (1 + t₂ * t₃)) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hw0_pos.le hle2
    linarith
  have hw0_eq : w0 = (1 + t₂ * t₃) / 2 := by
    rw [hA₁_1, hB₁_y, hC₁_y] at hI_1; field_simp [h1t₂t₃_ne] at hI_1
    have hrel : r * (2 * w0 - (1 + t₂ * t₃)) = 0 := by
      linear_combination hI_1 + r * (1 + t₂ * t₃) * hw_sum
    linarith [(mul_eq_zero.mp hrel).resolve_left hr.ne']
  have hw1_rel : 2 * (w1 * (t₂ - t₃)) = -t₃ * (1 + t₂ ^ 2) := by
    rw [hA₁_0, hB₁_0, hC₁_0, hw0_eq] at hI_0; field_simp [h1t₂t₃_ne, ht₂_ne, ht₃_ne] at hI_0
    have hrel : r * (2 * w1 * (t₂ - t₃) + t₃ * (1 + t₂ ^ 2)) = 0 := by
      linear_combination hI_0 - 2 * r * t₃ * (hw_sum - hw0_eq)
    linarith [(mul_eq_zero.mp hrel).resolve_left hr.ne']
  have hw2_rel : 2 * (w2 * (t₂ - t₃)) = t₂ * (1 + t₃ ^ 2) := by
    rw [hA₁_0, hB₁_0, hC₁_0, hw0_eq] at hI_0; field_simp [h1t₂t₃_ne, ht₂_ne, ht₃_ne] at hI_0
    have hrel : r * (2 * w2 * (t₂ - t₃) - t₂ * (1 + t₃ ^ 2)) = 0 := by
      linear_combination -hI_0 + 2 * r * t₂ * (hw_sum - hw0_eq)
    linarith [(mul_eq_zero.mp hrel).resolve_left hr.ne']
  have hsigns : (0 < t₂ ∧ t₃ < 0) ∨ (t₂ < 0 ∧ 0 < t₃) := by
    have hsq2 : 0 < 1 + t₂ ^ 2 := by positivity
    have hsq3 : 0 < 1 + t₃ ^ 2 := by positivity
    rcases lt_or_gt_of_ne (sub_ne_zero.mpr ht₂_ne_t₃) with hneg | hpos
    · right
      have h1 : -t₃ * (1 + t₂ ^ 2) < 0 :=
        hw1_rel ▸ mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hw1_pos hneg)
      have h2 : t₂ * (1 + t₃ ^ 2) < 0 :=
        hw2_rel ▸ mul_neg_of_pos_of_neg (by norm_num) (mul_neg_of_pos_of_neg hw2_pos hneg)
      exact ⟨neg_of_mul_neg_left h2 hsq3.le, neg_lt_zero.mp (neg_of_mul_neg_left h1 hsq2.le)⟩
    · left
      have h1 : 0 < -t₃ * (1 + t₂ ^ 2) := hw1_rel ▸ mul_pos (by norm_num) (mul_pos hw1_pos hpos)
      have h2 : 0 < t₂ * (1 + t₃ ^ 2) := hw2_rel ▸ mul_pos (by norm_num) (mul_pos hw2_pos hpos)
      exact ⟨pos_of_mul_pos_left h2 hsq3.le, neg_pos.mp (pos_of_mul_pos_left h1 hsq2.le)⟩
  refine ⟨t₂, t₃, hsigns, h1t₂t₃_pos, ?_, ?_, ?_⟩ <;> ext i <;> fin_cases i <;>
    first | exact hA₁_0 | exact hA₁_1 | exact hB₁_0 | exact hB₁_y | exact hC₁_0 | exact hC₁_y

private theorem exists_incircle_rational_chart'
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (T : Affine.Triangle ℝ P) :
    ∃ (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (r t₂ t₃ : ℝ),
      0 < r ∧ 0 < t₂ ∧ t₃ < 0 ∧ 0 < 1 + t₂ * t₃ ∧
      e T.incenter = !₂[0, 0] ∧ e (T.points 0) = cA r t₂ t₃ ∧
      e (T.points 1) = cB r t₃ ∧ e (T.points 2) = cC r t₂ := by
  set I := T.incenter; set D := T.touchpoint ∅ 0; set r := T.inradius
  have hr : 0 < r := T.inradius_pos
  have hID_dist : dist I D = r := T.dist_incenter 0
  have hID : I ≠ D := fun h ↦ by rw [h, dist_self] at hID_dist; linarith
  obtain ⟨e₀, he₀I, he₀D⟩ := exists_unitBase_chart hID
  let e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2) := e₀.trans quarterTurnIso'.toAffineIsometryEquiv
  have heI : e I = !₂[0, 0] := by
    ext i; fin_cases i
    · change (e₀ I) 1 = 0; rw [he₀I]; rfl
    · change -((e₀ I) 0) = 0; rw [he₀I]; change -(0 : ℝ) = 0; ring
  have heD : e D = !₂[0, -r] := by
    ext i; fin_cases i
    · change (e₀ D) 1 = 0; rw [he₀D]; rfl
    · change -((e₀ D) 0) = -r; rw [he₀D, hID_dist]; rfl
  obtain ⟨T₁, hT₁⟩ : ∃ T₁, T₁ = T.map e.toAffineMap e.injective := ⟨_, rfl⟩
  have hT₁I : T₁.incenter = !₂[0, 0] := by
    rw [hT₁]; exact (T.incenter_map e.toAffineIsometry).trans heI
  have hT₁r : T₁.inradius = r := by rw [hT₁]; exact T.inradius_map e.toAffineIsometry
  have hT₁D : T₁.touchpoint ∅ 0 = !₂[0, -T₁.inradius] := by
    rw [hT₁r, hT₁]; exact (T.excenterExists_empty.touchpoint_map e.toAffineIsometry 0).trans heD
  obtain ⟨t₂, t₃, hsigns, h1t, hA₁, hB₁, hC₁⟩ := eucl_incircle_signed_coords' T₁ hT₁I hT₁D
  rw [hT₁r] at hA₁ hB₁ hC₁
  have hp0 : e (T.points 0) = T₁.points 0 := by rw [hT₁]; rfl
  have hp1 : e (T.points 1) = T₁.points 1 := by rw [hT₁]; rfl
  have hp2 : e (T.points 2) = T₁.points 2 := by rw [hT₁]; rfl
  rcases hsigns with ⟨ht₂, ht₃⟩ | ⟨ht₂, ht₃⟩
  · exact ⟨e, r, t₂, t₃, hr, ht₂, ht₃, h1t, heI, hp0.trans hA₁, hp1.trans hB₁, hp2.trans hC₁⟩
  · refine ⟨e.trans reflXIso'.toAffineIsometryEquiv, r, -t₂, -t₃, hr, by linarith, by linarith,
      by linarith [show 1 + -t₂ * -t₃ = 1 + t₂ * t₃ from by ring], ?_, ?_, ?_, ?_⟩
    · change reflXIso' (e I) = !₂[0, 0]; rw [heI]; ext i; fin_cases i <;> simp [reflXIso']
    · change reflXIso' (e (T.points 0)) = cA r (-t₂) (-t₃); rw [hp0, hA₁]; ext i; fin_cases i
      · change -(r * (t₂ + t₃) / (1 + t₂ * t₃)) = r * (-t₂ + -t₃) / (1 + -t₂ * -t₃); ring
      · change r * (1 - t₂ * t₃) / (1 + t₂ * t₃) = r * (1 - -t₂ * -t₃) / (1 + -t₂ * -t₃); ring
    · change reflXIso' (e (T.points 1)) = cB r (-t₃); rw [hp1, hB₁]; ext i; fin_cases i
      · change -(r / t₃) = r / -t₃; ring
      · rfl
    · change reflXIso' (e (T.points 2)) = cC r (-t₂); rw [hp2, hC₁]; ext i; fin_cases i
      · change -(r / t₂) = r / -t₂; ring
      · rfl

private theorem orthocenter_eucl_chart_eq'
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {A' B' C' X' : EuclideanSpace ℝ (Fin 2)}
    (hA : e A = A') (hB : e B = B') (hC : e C = C')
    (h1 : (X' 0 - A' 0) * (B' 0 - C' 0) + (X' 1 - A' 1) * (B' 1 - C' 1) = 0)
    (h2 : (X' 0 - B' 0) * (C' 0 - A' 0) + (X' 1 - B' 1) * (C' 1 - A' 1) = 0) :
    e (mkTriangle h).orthocenter = X' := by
  have h' := (affineIndependent_chart_iff e hA hB hC).mp h
  have htri := map_mkTriangle_eq' e h h' hA hB hC
  change e.toAffineIsometry (mkTriangle h).orthocenter = X'
  rw [← orthocenter_map (mkTriangle h) e.toAffineIsometry]
  change Affine.Triangle.orthocenter ((mkTriangle h).map e.toAffineIsometry.toAffineMap
    e.toAffineIsometry.injective) = X'
  rw [htri]; refine orthocenter_eucl_eq' _ _ ?_ ?_ <;>
    · rw [eucl_inner_eq'']
      simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
      first | exact h1 | exact h2

private theorem circumcenter_eucl_chart_eq
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2))
    {A B C : P} (h : AffineIndependent ℝ ![A, B, C]) {A' B' C' X' : EuclideanSpace ℝ (Fin 2)}
    (hA : e A = A') (hB : e B = B') (hC : e C = C')
    (h1 : (B' 0 - X' 0) ^ 2 + (B' 1 - X' 1) ^ 2 = (A' 0 - X' 0) ^ 2 + (A' 1 - X' 1) ^ 2)
    (h2 : (C' 0 - X' 0) ^ 2 + (C' 1 - X' 1) ^ 2 = (A' 0 - X' 0) ^ 2 + (A' 1 - X' 1) ^ 2) :
    e (mkTriangle h).circumcenter = X' := by
  have h' := (affineIndependent_chart_iff e hA hB hC).mp h
  have htri := map_mkTriangle_eq' e h h' hA hB hC
  change e.toAffineIsometry (mkTriangle h).circumcenter = X'
  rw [← (mkTriangle h).circumcenter_map e.toAffineIsometry, htri]
  refine circumcenter_eucl_eq' _ _ ?_ ?_ <;>
    · simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two,
        eucl_dist_sq]
      first | exact h1 | exact h2

private theorem chart_nagelPoint'
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {T : Affine.Triangle ℝ P} {e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {r t₂ t₃ : ℝ} (hr : 0 < r) (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃)
    (heA : e (T.points 0) = cA r t₂ t₃) (heB : e (T.points 1) = cB r t₃)
    (heC : e (T.points 2) = cC r t₂) : e (nagelPoint T) = cNa r t₂ t₃ := by
  have hdist_BC : dist (cB r t₃) (cC r t₂) = -r * (t₂ - t₃) / (t₂ * t₃) := by
    rw [← sq_eq_sq₀ dist_nonneg (div_pos_of_neg_of_neg (by nlinarith) (by nlinarith)).le,
      eucl_dist_sq]
    change (r / t₃ - r / t₂) ^ 2 + (-r - -r) ^ 2 = (-r * (t₂ - t₃) / (t₂ * t₃)) ^ 2
    field_simp [ht₂.ne, ht₃.ne]; ring
  have hdist_CA : dist (cC r t₂) (cA r t₂ t₃) = r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) := by
    rw [← sq_eq_sq₀ dist_nonneg (by positivity), eucl_dist_sq]
    change (r / t₂ - r * (t₂ + t₃) / (1 + t₂ * t₃)) ^ 2 +
      (-r - r * (1 - t₂ * t₃) / (1 + t₂ * t₃)) ^ 2 =
      (r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃))) ^ 2
    field_simp [ht₂.ne, h1t.ne']; ring
  have hdist_AB : dist (cA r t₂ t₃) (cB r t₃) = -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) := by
    rw [← sq_eq_sq₀ dist_nonneg
      (div_pos_of_neg_of_neg (by nlinarith [sq_nonneg t₃]) (by nlinarith)).le, eucl_dist_sq]
    change (r * (t₂ + t₃) / (1 + t₂ * t₃) - r / t₃) ^ 2 +
      (r * (1 - t₂ * t₃) / (1 + t₂ * t₃) - -r) ^ 2 =
      (-r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃))) ^ 2
    field_simp [ht₃.ne, h1t.ne']; ring
  change e.toAffineIsometry (nagelPoint T) = cNa r t₂ t₃
  rw [← nagelPoint_map T e.toAffineIsometry, nagelPoint_def]
  change baryPoint (e (T.points 0)) (e (T.points 1)) (e (T.points 2))
    (dist (e (T.points 2)) (e (T.points 0)) + dist (e (T.points 0)) (e (T.points 1)) -
      dist (e (T.points 1)) (e (T.points 2)))
    (dist (e (T.points 0)) (e (T.points 1)) + dist (e (T.points 1)) (e (T.points 2)) -
      dist (e (T.points 2)) (e (T.points 0)))
    (dist (e (T.points 1)) (e (T.points 2)) + dist (e (T.points 2)) (e (T.points 0)) -
      dist (e (T.points 0)) (e (T.points 1))) = cNa r t₂ t₃
  rw [heA, heB, heC, hdist_BC, hdist_CA, hdist_AB]
  set u := r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) +
    -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) - -r * (t₂ - t₃) / (t₂ * t₃)
  set v := -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃)) +
    -r * (t₂ - t₃) / (t₂ * t₃) - r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃))
  set w := -r * (t₂ - t₃) / (t₂ * t₃) +
    r * (1 + t₂ ^ 2) / (t₂ * (1 + t₂ * t₃)) - -r * (1 + t₃ ^ 2) / (t₃ * (1 + t₂ * t₃))
  have hsum : u + v + w ≠ 0 := by
    dsimp [u, v, w]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; nlinarith
  rw [← vsub_eq_zero_iff_eq,
    baryPoint_vsub_right (cA r t₂ t₃) (cB r t₃) (cC r t₂) (cNa r t₂ t₃) hsum]
  ext i; fin_cases i
  · suffices h0 : u * (cA r t₂ t₃ 0 - cNa r t₂ t₃ 0) +
        v * (cB r t₃ 0 - cNa r t₂ t₃ 0) + w * (cC r t₂ 0 - cNa r t₂ t₃ 0) = 0 by
      change (u + v + w)⁻¹ * u * (cA r t₂ t₃ 0 - cNa r t₂ t₃ 0) +
        (u + v + w)⁻¹ * v * (cB r t₃ 0 - cNa r t₂ t₃ 0) +
        (u + v + w)⁻¹ * w * (cC r t₂ 0 - cNa r t₂ t₃ 0) = 0
      linear_combination (u + v + w)⁻¹ * h0
    dsimp [u, v, w, cA, cB, cC, cNa]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne']; ring
  · suffices h1 : u * (cA r t₂ t₃ 1 - cNa r t₂ t₃ 1) +
        v * (cB r t₃ 1 - cNa r t₂ t₃ 1) + w * (cC r t₂ 1 - cNa r t₂ t₃ 1) = 0 by
      change (u + v + w)⁻¹ * u * (cA r t₂ t₃ 1 - cNa r t₂ t₃ 1) +
        (u + v + w)⁻¹ * v * (cB r t₃ 1 - cNa r t₂ t₃ 1) +
        (u + v + w)⁻¹ * w * (cC r t₂ 1 - cNa r t₂ t₃ 1) = 0
      linear_combination (u + v + w)⁻¹ * h1
    dsimp [u, v, w, cA, cB, cC, cNa]; field_simp [hr.ne', ht₂.ne, ht₃.ne, h1t.ne']; ring

/-- Existential rational incircle chart setup for a triangle $T$, expressing its vertices,
incenter-triangle orthocenters, classical centers, Anti-Fuhrmann vertices, and Anti-Fuhrmann
circle center in terms of `(r, t₂, t₃)`. -/
theorem antiFuhrmann_chart_setup
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] [Fact (Module.finrank ℝ V = 2)] (T : Affine.Triangle ℝ P)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    {hA : AffineIndependent ℝ ![T.points 0, subOrthocenterB hCIA, subOrthocenterC hIAB]}
    {hB : AffineIndependent ℝ ![T.points 1, subOrthocenterC hIAB, subOrthocenterA hBIC]}
    {hC : AffineIndependent ℝ ![T.points 2, subOrthocenterA hBIC, subOrthocenterB hCIA]}
    {hr : AffineIndependent ℝ
      ![(orthocenterTriangleA hA).circumcenter,
        (orthocenterTriangleB hB).circumcenter,
        (orthocenterTriangleC hC).circumcenter]} :
    ∃ (e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)) (r t₂ t₃ : ℝ),
      0 < r ∧ 0 < t₂ ∧ t₃ < 0 ∧ 0 < 1 + t₂ * t₃ ∧ denomX t₂ t₃ ≠ 0 ∧
      e T.incenter = !₂[0, 0] ∧ e (T.points 0) = cA r t₂ t₃ ∧ e (T.points 1) = cB r t₃ ∧
      e (T.points 2) = cC r t₂ ∧ e (subOrthocenterA hBIC) = cHA r t₂ t₃ ∧
      e (subOrthocenterB hCIA) = cHB r t₂ t₃ ∧ e (subOrthocenterC hIAB) = cHC r t₂ t₃ ∧
      e T.orthocenter = cH r t₂ t₃ ∧ e T.circumcenter = cO r t₂ t₃ ∧
      e (nagelPoint T) = cNa r t₂ t₃ ∧
      e (orthocenterTriangleA hA).circumcenter = cOA r t₂ t₃ ∧
      e (orthocenterTriangleB hB).circumcenter = cOB r t₂ t₃ ∧
      e (orthocenterTriangleC hC).circumcenter = cOC r t₂ t₃ ∧
      e (antiFuhrmannCircle hA hB hC hr).center = cOr r t₂ t₃ ∧
      AffineIndependent ℝ ![cOA r t₂ t₃, cOB r t₂ t₃, cOC r t₂ t₃] := by
  obtain ⟨e, r, t₂, t₃, hr_pos, ht₂, ht₃, h1t, heI, heA, heB, heC⟩ :=
    exists_incircle_rational_chart' T
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  have heHA : e (subOrthocenterA hBIC) = cHA r t₂ t₃ := by
    rw [subOrthocenterA_def]; refine orthocenter_eucl_chart_eq' e hBIC heB heI heC ?_ ?_ <;>
      · dsimp [cHA, cB, cC]; field_simp [ht₂.ne, ht₃.ne]; ring
  have heHB : e (subOrthocenterB hCIA) = cHB r t₂ t₃ := by
    rw [subOrthocenterB_def]; refine orthocenter_eucl_chart_eq' e hCIA heC heI heA ?_ ?_ <;>
      · dsimp [cHB, cC, cA]; field_simp [ht₂.ne, h1t.ne', h1t']; ring
  have heHC : e (subOrthocenterC hIAB) = cHC r t₂ t₃ := by
    rw [subOrthocenterC_def]; refine orthocenter_eucl_chart_eq' e hIAB heI heA heB ?_ ?_ <;>
      · dsimp [cHC, cA, cB]; field_simp [ht₃.ne, h1t.ne']; ring
  have hABC' : AffineIndependent ℝ ![cA r t₂ t₃, cB r t₃, cC r t₂] := by
    convert T.independent.map' e.toAffineMap e.injective using 1
    funext i; fin_cases i <;> simp [heA, heB, heC]
  have htriT : T.map e.toAffineIsometry.toAffineMap e.toAffineIsometry.injective =
      mkTriangle hABC' := by ext i; fin_cases i <;> simp [mkTriangle_def, heA, heB, heC]
  have heH : e T.orthocenter = cH r t₂ t₃ := by
    change e.toAffineIsometry T.orthocenter = cH r t₂ t₃
    rw [← orthocenter_map T e.toAffineIsometry]
    change Affine.Triangle.orthocenter (T.map e.toAffineIsometry.toAffineMap
      e.toAffineIsometry.injective) = cH r t₂ t₃
    rw [htriT]; refine orthocenter_eucl_eq' _ _ ?_ ?_ <;>
      · rw [eucl_inner_eq'']
        simp only [mkTriangle_points_zero, mkTriangle_points_one, mkTriangle_points_two]
        dsimp [cH, cA, cB, cC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have heO : e T.circumcenter = cO r t₂ t₃ := by
    have h1t_sq : 1 + t₂ * t₃ * 2 + t₂ ^ 2 * t₃ ^ 2 ≠ 0 := by
      convert pow_ne_zero 2 h1t.ne' using 1; ring
    change e.toAffineIsometry T.circumcenter = cO r t₂ t₃
    rw [← T.circumcenter_map e.toAffineIsometry, htriT]
    refine circumcenter_eucl_eq' _ _ ?_ ?_
    · simp only [mkTriangle_points_zero, mkTriangle_points_one, eucl_dist_sq]
      dsimp [cO, cA, cB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t', h1t_sq]; ring
    · simp only [mkTriangle_points_zero, mkTriangle_points_two, eucl_dist_sq]
      dsimp [cO, cA, cC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t', h1t_sq]; ring
  have heNa := chart_nagelPoint' hr_pos ht₂ ht₃ h1t heA heB heC
  have heOA : e (orthocenterTriangleA hA).circumcenter = cOA r t₂ t₃ := by
    rw [orthocenterTriangleA_def]; refine circumcenter_eucl_chart_eq e hA heA heHB heHC ?_ ?_
    · dsimp [cOA, cA, cHB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
    · dsimp [cOA, cA, cHC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have heOB : e (orthocenterTriangleB hB).circumcenter = cOB r t₂ t₃ := by
    rw [orthocenterTriangleB_def]; refine circumcenter_eucl_chart_eq e hB heB heHC heHA ?_ ?_
    · dsimp [cOB, cB, cHC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
    · dsimp [cOB, cB, cHA]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have heOC : e (orthocenterTriangleC hC).circumcenter = cOC r t₂ t₃ := by
    rw [orthocenterTriangleC_def]; refine circumcenter_eucl_chart_eq e hC heC heHA heHB ?_ ?_
    · dsimp [cOC, cC, cHA]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
    · dsimp [cOC, cC, cHB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have hr' := (affineIndependent_chart_iff e heOA heOB heOC).mp hr
  have heOr : e (antiFuhrmannCircle hA hB hC hr).center = cOr r t₂ t₃ := by
    rw [antiFuhrmannCircle_def, Affine.Simplex.circumsphere_center, antiFuhrmannTriangle_def]
    refine circumcenter_eucl_chart_eq e hr heOA heOB heOC ?_ ?_
    · dsimp [cOr, cOA, cOB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
    · dsimp [cOr, cOA, cOC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
  have hdenomX : denomX t₂ t₃ ≠ 0 := by
    intro h0
    have hsos : denomX t₂ t₃ = (1 + 3 * t₂ * t₃) ^ 2 + (t₂ + t₃) ^ 2 := by dsimp [denomX]; ring
    rw [hsos] at h0
    have hs : t₂ + t₃ = 0 := by nlinarith [sq_nonneg (1 + 3 * t₂ * t₃), sq_nonneg (t₂ + t₃)]
    have hp : 1 + 3 * t₂ * t₃ = 0 := by
      nlinarith [sq_nonneg (1 + 3 * t₂ * t₃), sq_nonneg (t₂ + t₃)]
    have hOA0 : cOA r t₂ t₃ = !₂[0, 0] := by
      ext i; fin_cases i
      · change r * (t₂ + t₃) * (t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃)) = 0; rw [hs]; ring
      · change r * (t₂ + t₃) ^ 2 / (2 * t₂ * t₃ * (1 + t₂ * t₃)) = 0; rw [hs]; ring
    have hOB0 : cOB r t₂ t₃ = !₂[0, 0] := by
      have hquad : t₂ ^ 2 - 2 * t₂ * t₃ - 1 = 0 := by linear_combination t₂ * hs - hp
      ext i; fin_cases i
      · change r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * (1 + t₂ * t₃)) = 0; rw [hquad]; ring
      · change r * (t₂ ^ 2 - 2 * t₂ * t₃ - 1) / (2 * t₂ * t₃ * (1 + t₂ * t₃)) = 0
        rw [hquad]; ring
    exact hr'.injective.ne (by decide : (0 : Fin 3) ≠ 1) (hOA0.trans hOB0.symm)
  exact ⟨e, r, t₂, t₃, hr_pos, ht₂, ht₃, h1t, hdenomX, heI, heA, heB, heC,
    heHA, heHB, heHC, heH, heO, heNa, heOA, heOB, heOC, heOr, hr'⟩

/-- Rational chart coordinates for the circumcenters of the Fuhrmann sub-triangles
$\triangle_a, \triangle_b, \triangle_c$. -/
theorem chart_fuhrmann_circumcenters
    {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
    [NormedAddTorsor V P] {T : Affine.Triangle ℝ P} {e : P ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin 2)}
    {r t₂ t₃ : ℝ} (ht₂ : 0 < t₂) (ht₃ : t₃ < 0) (h1t : 0 < 1 + t₂ * t₃)
    (heA : e (T.points 0) = cA r t₂ t₃) (heB : e (T.points 1) = cB r t₃)
    (heC : e (T.points 2) = cC r t₂)
    {hBIC : AffineIndependent ℝ ![T.points 1, T.incenter, T.points 2]}
    {hCIA : AffineIndependent ℝ ![T.points 2, T.incenter, T.points 0]}
    {hIAB : AffineIndependent ℝ ![T.incenter, T.points 0, T.points 1]}
    (heHA : e (subOrthocenterA hBIC) = cHA r t₂ t₃)
    (heHB : e (subOrthocenterB hCIA) = cHB r t₂ t₃)
    (heHC : e (subOrthocenterC hIAB) = cHC r t₂ t₃)
    {ha : AffineIndependent ℝ ![subOrthocenterA hBIC, T.points 1, T.points 2]}
    {hb : AffineIndependent ℝ ![subOrthocenterB hCIA, T.points 2, T.points 0]}
    {hc : AffineIndependent ℝ ![subOrthocenterC hIAB, T.points 1, T.points 0]} :
    e (fuhrmannSubTriangleA ha).circumcenter = cOa r t₂ t₃ ∧
      e (fuhrmannSubTriangleB hb).circumcenter = cOb r t₂ t₃ ∧
      e (fuhrmannSubTriangleC hc).circumcenter = cOc r t₂ t₃ := by
  have h1t' : 1 + t₃ * t₂ ≠ 0 := by linarith
  refine ⟨?_, ?_, ?_⟩
  · rw [fuhrmannSubTriangleA_def]; refine circumcenter_eucl_chart_eq e ha heHA heB heC ?_ ?_
    · dsimp [cOa, cHA, cB]; field_simp [ht₂.ne, ht₃.ne]; ring
    · dsimp [cOa, cHA, cC]; field_simp [ht₂.ne, ht₃.ne]; ring
  · rw [fuhrmannSubTriangleB_def]; refine circumcenter_eucl_chart_eq e hb heHB heC heA ?_ ?_
    · dsimp [cOb, cHB, cC]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
    · dsimp [cOb, cHB, cA]; field_simp [ht₂.ne, ht₃.ne, h1t.ne', h1t']; ring
  · rw [fuhrmannSubTriangleC_def]; refine circumcenter_eucl_chart_eq e hc heHC heB heA ?_ ?_
    · dsimp [cOc, cHC, cB]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring
    · dsimp [cOc, cHC, cA]; field_simp [ht₂.ne, ht₃.ne, h1t.ne']; ring

end RationalIncircleAntiFuhrmann

end Papers.arxiv_2312_02024
