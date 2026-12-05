module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bogdan Anghelina, Radu Miculescu, "Covers
   of fractal interpolation surfaces with finite families of octahedrons", arXiv:2311.09512v1,
   https://arxiv.org/abs/2311.09512. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Papers.arxiv_2311_09512.BilinearRho

/-!
# Fractal Interpolation Surface Grid Data, Coefficients, and Contraction Bounds

This module formalizes the rectangular grid interpolation setup, coefficient formulas, corner
interpolation equations, metric weight $\theta$, and $\rho$-contraction bounds of Section 4
(*Fractal interpolation surfaces*) and Appendix Algorithms 1–2 of Bogdan Anghelina and Radu
Miculescu, *"Covers of fractal interpolation surfaces with finite families of octahedrons"*
(`arXiv:2311.09512v1`):

1. **Grid interpolation data and Section 4 coefficient derivations**:
   - `Papers.arxiv_2311_09512.GridInterpolationData`: grid data $\mathcal{D}$ on
     $I \times J = [a, b] \times [c, d]$ with collinear boundary point sets $(\ast)$.
   - `Papers.arxiv_2311_09512.GridInterpolationData.ak`, `bk`, `cl`, `dl`, `pkl`, `qkl`, `rkl`,
     `tkl`, `alphakl`, `ekl`, `fkl`, `betakl`, `branchCoeffs`, and `branchMap`: the explicit
     coefficients (equations 267–316) and the 4 corner interpolation equations (234)–(238).
2. **Metric weight $\theta$, contraction factors $C_{k, l}$, and fixed points $\gamma_{k, l}$**:
   - `Papers.arxiv_2311_09512.GridInterpolationData.delta`, `theta1`, `theta2`, `theta`,
     `contractionConst`, `contractionConst_lt_one`, and `rhoDist_branchMap_le`: proof that each
     $F_{k, l}$ is a contraction on $I \times J \times \mathbb{R}$ with respect to $\rho$
     (Section 4, lines 318–352).
   - `Papers.arxiv_2311_09512.GridInterpolationData.fixedPoint`,
     `Papers.arxiv_2311_09512.GridInterpolationData.branchMap_fixedPoint`, and
     `Papers.arxiv_2311_09512.GridInterpolationData.fixedPoint_mem_domainSlab`: fixed points
     $\gamma_{k, l} \in I \times J \times \mathbb{R}$ (Section 4, lines 368–391).
-/

public section

namespace Papers.arxiv_2311_09512

open Set Filter Metric
open scoped NNReal Topology

/-! ## Section 4: Fractal Interpolation Surface Data, Coefficients, and Contractions -/

section GridInterpolation

/-- Section 4 interpolation dataset $\mathcal{D} = \{(x_k, y_l, z_{k, l})\}$ on a rectangular grid
$I \times J = [x_0, x_n] \times [y_0, y_m]$ ($n, m \ge 2$) with vertical scaling factors
$g_{k, l} \in (0, 1)$ and collinear boundary edges $(\ast)$ (lines 214–228 & 302). -/
structure GridInterpolationData (n m : ℕ) where
  /-- At least two grid subintervals along the $x$-axis ($n \ge 2$). -/
  hn : 2 ≤ n
  /-- At least two grid subintervals along the $y$-axis ($m \ge 2$). -/
  hm : 2 ≤ m
  /-- Grid nodes $a = x_0 < x_1 < \dots < x_n = b$. -/
  x : Fin (n + 1) → ℝ
  /-- Grid nodes $c = y_0 < y_1 < \dots < y_m = d$. -/
  y : Fin (m + 1) → ℝ
  /-- Prescribed vertical values $z_{k, l}$ at the grid nodes $(x_k, y_l)$. -/
  z : Fin (n + 1) → Fin (m + 1) → ℝ
  /-- Vertical scaling factors $g_{k, l} \in (0, 1)$ for $k \in \{1, \dots, n\}$ and
  $l \in \{1, \dots, m\}$. -/
  g : Fin n → Fin m → ℝ
  /-- Strict monotonicity $x_0 < x_1 < \dots < x_n$ (line 217). -/
  strictMono_x : StrictMono x
  /-- Strict monotonicity $y_0 < y_1 < \dots < y_m$ (line 218). -/
  strictMono_y : StrictMono y
  /-- Positivity $0 < g_{k, l}$ (line 302). -/
  g_pos : ∀ k l, 0 < g k l
  /-- Upper bound $g_{k, l} < 1$ (line 302). -/
  g_lt_one : ∀ k l, g k l < 1
  /-- Collinearity condition $(\ast)$ on the left edge $x = x_0$ (line 223). -/
  collinear_left : Collinear ℝ (Set.range fun l : Fin (m + 1) ↦ (x 0, y l, z 0 l))
  /-- Collinearity condition $(\ast)$ on the right edge $x = x_n$ (line 224). -/
  collinear_right :
    Collinear ℝ (Set.range fun l : Fin (m + 1) ↦ (x (Fin.last n), y l, z (Fin.last n) l))
  /-- Collinearity condition $(\ast)$ on the bottom edge $y = y_0$ (line 225). -/
  collinear_bottom : Collinear ℝ (Set.range fun k : Fin (n + 1) ↦ (x k, y 0, z k 0))
  /-- Collinearity condition $(\ast)$ on the top edge $y = y_m$ (line 227). -/
  collinear_top :
    Collinear ℝ (Set.range fun k : Fin (n + 1) ↦ (x k, y (Fin.last m), z k (Fin.last m)))

/-- Helper criterion: a family of points $(x_0, y_l, z_l) \in \mathbb{R}^3$ whose $z$-coordinates
satisfy the affine relation $(y_l - y_0)(z_m - z_0) = (y_m - y_0)(z_l - z_0)$ with $y_m \ne y_0$
is collinear in $\mathbb{R}^3$. -/
lemma collinear_vertical_edge {m : ℕ} (x₀ : ℝ) (y z : Fin (m + 1) → ℝ)
    (hy : y (Fin.last m) - y 0 ≠ 0)
    (haff : ∀ l : Fin (m + 1),
      (y l - y 0) * (z (Fin.last m) - z 0) = (y (Fin.last m) - y 0) * (z l - z 0)) :
    Collinear ℝ (Set.range fun l : Fin (m + 1) ↦ (x₀, y l, z l)) := by
  rw [collinear_iff_of_mem (⟨0, rfl⟩ : (x₀, y 0, z 0) ∈ Set.range _)]
  refine ⟨(0, y (Fin.last m) - y 0, z (Fin.last m) - z 0), ?_⟩
  rintro _ ⟨l, rfl⟩
  refine ⟨(y l - y 0) / (y (Fin.last m) - y 0), ?_⟩
  have h1 : (y l - y 0) / (y (Fin.last m) - y 0) * (y (Fin.last m) - y 0) + y 0 = y l := by
    rw [div_mul_cancel₀ _ hy, sub_add_cancel]
  have h2 : (y l - y 0) / (y (Fin.last m) - y 0) * (z (Fin.last m) - z 0) + z 0 = z l := by
    rw [div_mul_eq_mul_div, haff l, mul_div_cancel_left₀ _ hy, sub_add_cancel]
  ext <;> dsimp [vadd_eq_add]
  · ring
  · exact h1.symm
  · exact h2.symm

/-- Helper criterion: a family of points $(x_k, y_0, z_k) \in \mathbb{R}^3$ whose $z$-coordinates
satisfy the affine relation $(x_k - x_0)(z_n - z_0) = (x_n - x_0)(z_k - z_0)$ with $x_n \ne x_0$
is collinear in $\mathbb{R}^3$. -/
lemma collinear_horizontal_edge {n : ℕ} (x z : Fin (n + 1) → ℝ) (y₀ : ℝ)
    (hx : x (Fin.last n) - x 0 ≠ 0)
    (haff : ∀ k : Fin (n + 1),
      (x k - x 0) * (z (Fin.last n) - z 0) = (x (Fin.last n) - x 0) * (z k - z 0)) :
    Collinear ℝ (Set.range fun k : Fin (n + 1) ↦ (x k, y₀, z k)) := by
  rw [collinear_iff_of_mem (⟨0, rfl⟩ : (x 0, y₀, z 0) ∈ Set.range _)]
  refine ⟨(x (Fin.last n) - x 0, 0, z (Fin.last n) - z 0), ?_⟩
  rintro _ ⟨k, rfl⟩
  refine ⟨(x k - x 0) / (x (Fin.last n) - x 0), ?_⟩
  have h1 : (x k - x 0) / (x (Fin.last n) - x 0) * (x (Fin.last n) - x 0) + x 0 = x k := by
    rw [div_mul_cancel₀ _ hx, sub_add_cancel]
  have h2 : (x k - x 0) / (x (Fin.last n) - x 0) * (z (Fin.last n) - z 0) + z 0 = z k := by
    rw [div_mul_eq_mul_div, haff k, mul_div_cancel_left₀ _ hx, sub_add_cancel]
  ext <;> dsimp [vadd_eq_add]
  · exact h1.symm
  · ring
  · exact h2.symm

namespace GridInterpolationData

variable {n m : ℕ} (D : GridInterpolationData n m)

/-- First index $0 \in \mathrm{Fin}\,n$ (since $n \ge 2$). -/
def finNZero (D : GridInterpolationData n m) : Fin n := ⟨0, by have := D.hn; omega⟩

/-- First index $0 \in \mathrm{Fin}\,m$ (since $m \ge 2$). -/
def finMZero (D : GridInterpolationData n m) : Fin m := ⟨0, by have := D.hm; omega⟩

/-- `Fin n` is nontrivial since $n \ge 2$. -/
lemma nontrivial_finN (D : GridInterpolationData n m) : Nontrivial (Fin n) :=
  Fin.nontrivial_iff_two_le.mpr D.hn

/-- `Fin m` is nontrivial since $m \ge 2$. -/
lemma nontrivial_finM (D : GridInterpolationData n m) : Nontrivial (Fin m) :=
  Fin.nontrivial_iff_two_le.mpr D.hm

/-- `Fin n × Fin m` is nontrivial since $n, m \ge 2$. -/
lemma nontrivial_prod (D : GridInterpolationData n m) : Nontrivial (Fin n × Fin m) :=
  have : Nontrivial (Fin n) := D.nontrivial_finN
  have : Nonempty (Fin m) := ⟨D.finMZero⟩
  inferInstance

lemma univ_finN_nonempty (D : GridInterpolationData n m) :
    (Finset.univ : Finset (Fin n)).Nonempty :=
  ⟨D.finNZero, Finset.mem_univ _⟩

lemma univ_finM_nonempty (D : GridInterpolationData n m) :
    (Finset.univ : Finset (Fin m)).Nonempty :=
  ⟨D.finMZero, Finset.mem_univ _⟩

lemma univ_prod_nonempty (D : GridInterpolationData n m) :
    (Finset.univ : Finset (Fin n × Fin m)).Nonempty :=
  ⟨(D.finNZero, D.finMZero), Finset.mem_univ _⟩

/-- Left endpoint $a = x_0$ of $I = [a, b]$ (line 217). -/
@[expose]
def a : ℝ := D.x 0

lemma a_def : D.a = D.x 0 := rfl

/-- Right endpoint $b = x_n$ of $I = [a, b]$ (line 217). -/
@[expose]
def b : ℝ := D.x (Fin.last n)

lemma b_def : D.b = D.x (Fin.last n) := rfl

/-- Left endpoint $c = y_0$ of $J = [c, d]$ (line 218). -/
@[expose]
def c : ℝ := D.y 0

lemma c_def : D.c = D.y 0 := rfl

/-- Right endpoint $d = y_m$ of $J = [c, d]$ (line 218). -/
@[expose]
def d : ℝ := D.y (Fin.last m)

lemma d_def : D.d = D.y (Fin.last m) := rfl

/-- The interval $I = [a, b] = [x_0, x_n]$ (line 214). -/
@[expose]
def intervalI : Set ℝ := Icc D.a D.b

lemma intervalI_def : D.intervalI = Icc D.a D.b := rfl

/-- The interval $J = [c, d] = [y_0, y_m]$ (line 214). -/
@[expose]
def intervalJ : Set ℝ := Icc D.c D.d

lemma intervalJ_def : D.intervalJ = Icc D.c D.d := rfl

/-- The rectangular domain $I \times J \subseteq \mathbb{R}^2$ (line 214). -/
@[expose]
def domainRect : Set (ℝ × ℝ) := D.intervalI ×ˢ D.intervalJ

lemma domainRect_def : D.domainRect = D.intervalI ×ˢ D.intervalJ := rfl

/-- The three-dimensional slab $I \times J \times \mathbb{R} \subseteq \mathbb{R}^3$ (line 229). -/
@[expose]
def domainSlab : Set (ℝ × ℝ × ℝ) :=
  {p : ℝ × ℝ × ℝ | p.1 ∈ D.intervalI ∧ p.2.1 ∈ D.intervalJ}

lemma domainSlab_def :
    D.domainSlab = {p : ℝ × ℝ × ℝ | p.1 ∈ D.intervalI ∧ p.2.1 ∈ D.intervalJ} := rfl

/-- Strict inequality $a = x_0 < x_n = b$. -/
lemma a_lt_b : D.a < D.b := by
  have hlt : (0 : Fin (n + 1)) < Fin.last n := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
    have := D.hn; omega
  exact D.strictMono_x hlt

/-- Positivity $x_n - x_0 > 0$. -/
lemma sub_x_pos : 0 < D.b - D.a :=
  sub_pos.mpr D.a_lt_b

/-- Nonzero denominator $x_n - x_0 \ne 0$. -/
lemma sub_x_ne_zero : D.b - D.a ≠ 0 :=
  D.sub_x_pos.ne'

/-- Strict inequality $c = y_0 < y_m = d$. -/
lemma c_lt_d : D.c < D.d := by
  have hlt : (0 : Fin (m + 1)) < Fin.last m := by
    rw [Fin.lt_def, Fin.val_zero, Fin.val_last]
    have := D.hm; omega
  exact D.strictMono_y hlt

/-- Positivity $y_m - y_0 > 0$. -/
lemma sub_y_pos : 0 < D.d - D.c :=
  sub_pos.mpr D.c_lt_d

/-- Nonzero denominator $y_m - y_0 \ne 0$. -/
lemma sub_y_ne_zero : D.d - D.c ≠ 0 :=
  D.sub_y_pos.ne'

/-- From `D.collinear_left`, the left-edge values $z_{0, l}$ satisfy the affine interpolation
identity $(y_l - y_0)(z_{0, m} - z_{0, 0}) = (y_m - y_0)(z_{0, l} - z_{0, 0})$. -/
lemma collinear_left_mul_eq (l : Fin (m + 1)) :
    (D.y l - D.y 0) * (D.z 0 (Fin.last m) - D.z 0 0) =
      (D.y (Fin.last m) - D.y 0) * (D.z 0 l - D.z 0 0) := by
  have hcol := D.collinear_left
  rw [collinear_iff_of_mem (⟨0, rfl⟩ : (D.x 0, D.y 0, D.z 0 0) ∈ Set.range _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rl, hrl⟩ := hv (D.x 0, D.y l, D.z 0 l) ⟨l, rfl⟩
  obtain ⟨rm, hrm⟩ := hv (D.x 0, D.y (Fin.last m), D.z 0 (Fin.last m)) ⟨Fin.last m, rfl⟩
  have hyl : D.y l = rl * v.2.1 + D.y 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hrl
  have hzl : D.z 0 l = rl * v.2.2 + D.z 0 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrl
  have hym : D.y (Fin.last m) = rm * v.2.1 + D.y 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hrm
  have hzm : D.z 0 (Fin.last m) = rm * v.2.2 + D.z 0 0 :=
    congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrm
  rw [hyl, hzl, hym, hzm]
  ring

/-- From `D.collinear_right`, the right-edge values $z_{n, l}$ satisfy the affine interpolation
identity $(y_l - y_0)(z_{n, m} - z_{n, 0}) = (y_m - y_0)(z_{n, l} - z_{n, 0})$. -/
lemma collinear_right_mul_eq (l : Fin (m + 1)) :
    (D.y l - D.y 0) * (D.z (Fin.last n) (Fin.last m) - D.z (Fin.last n) 0) =
      (D.y (Fin.last m) - D.y 0) * (D.z (Fin.last n) l - D.z (Fin.last n) 0) := by
  have hcol := D.collinear_right
  rw [collinear_iff_of_mem
    (⟨0, rfl⟩ : (D.x (Fin.last n), D.y 0, D.z (Fin.last n) 0) ∈ Set.range _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rl, hrl⟩ := hv (D.x (Fin.last n), D.y l, D.z (Fin.last n) l) ⟨l, rfl⟩
  obtain ⟨rm, hrm⟩ :=
    hv (D.x (Fin.last n), D.y (Fin.last m), D.z (Fin.last n) (Fin.last m)) ⟨Fin.last m, rfl⟩
  have hyl : D.y l = rl * v.2.1 + D.y 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hrl
  have hzl : D.z (Fin.last n) l = rl * v.2.2 + D.z (Fin.last n) 0 :=
    congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrl
  have hym : D.y (Fin.last m) = rm * v.2.1 + D.y 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.1) hrm
  have hzm : D.z (Fin.last n) (Fin.last m) = rm * v.2.2 + D.z (Fin.last n) 0 :=
    congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrm
  rw [hyl, hzl, hym, hzm]
  ring

/-- From `D.collinear_bottom`, the bottom-edge values $z_{k, 0}$ satisfy the affine interpolation
identity $(x_k - x_0)(z_{n, 0} - z_{0, 0}) = (x_n - x_0)(z_{k, 0} - z_{0, 0})$. -/
lemma collinear_bottom_mul_eq (k : Fin (n + 1)) :
    (D.x k - D.x 0) * (D.z (Fin.last n) 0 - D.z 0 0) =
      (D.x (Fin.last n) - D.x 0) * (D.z k 0 - D.z 0 0) := by
  have hcol := D.collinear_bottom
  rw [collinear_iff_of_mem (⟨0, rfl⟩ : (D.x 0, D.y 0, D.z 0 0) ∈ Set.range _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rk, hrk⟩ := hv (D.x k, D.y 0, D.z k 0) ⟨k, rfl⟩
  obtain ⟨rn, hrn⟩ := hv (D.x (Fin.last n), D.y 0, D.z (Fin.last n) 0) ⟨Fin.last n, rfl⟩
  have hxk : D.x k = rk * v.1 + D.x 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.1) hrk
  have hzk : D.z k 0 = rk * v.2.2 + D.z 0 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrk
  have hxn : D.x (Fin.last n) = rn * v.1 + D.x 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.1) hrn
  have hzn : D.z (Fin.last n) 0 = rn * v.2.2 + D.z 0 0 :=
    congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrn
  rw [hxk, hzk, hxn, hzn]
  ring

/-- From `D.collinear_top`, the top-edge values $z_{k, m}$ satisfy the affine interpolation
identity $(x_k - x_0)(z_{n, m} - z_{0, m}) = (x_n - x_0)(z_{k, m} - z_{0, m})$. -/
lemma collinear_top_mul_eq (k : Fin (n + 1)) :
    (D.x k - D.x 0) * (D.z (Fin.last n) (Fin.last m) - D.z 0 (Fin.last m)) =
      (D.x (Fin.last n) - D.x 0) * (D.z k (Fin.last m) - D.z 0 (Fin.last m)) := by
  have hcol := D.collinear_top
  rw [collinear_iff_of_mem
    (⟨0, rfl⟩ : (D.x 0, D.y (Fin.last m), D.z 0 (Fin.last m)) ∈ Set.range _)] at hcol
  obtain ⟨v, hv⟩ := hcol
  obtain ⟨rk, hrk⟩ := hv (D.x k, D.y (Fin.last m), D.z k (Fin.last m)) ⟨k, rfl⟩
  obtain ⟨rn, hrn⟩ :=
    hv (D.x (Fin.last n), D.y (Fin.last m), D.z (Fin.last n) (Fin.last m)) ⟨Fin.last n, rfl⟩
  have hxk : D.x k = rk * v.1 + D.x 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.1) hrk
  have hzk : D.z k (Fin.last m) = rk * v.2.2 + D.z 0 (Fin.last m) :=
    congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrk
  have hxn : D.x (Fin.last n) = rn * v.1 + D.x 0 := congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.1) hrn
  have hzn : D.z (Fin.last n) (Fin.last m) = rn * v.2.2 + D.z 0 (Fin.last m) :=
    congr_arg (fun p : ℝ × ℝ × ℝ ↦ p.2.2) hrn
  rw [hxk, hzk, hxn, hzn]
  ring

/-- Coefficient $a_k = \frac{x_k - x_{k-1}}{x_n - x_0}$ (Section 4, line 267). -/
@[expose]
noncomputable def ak (k : Fin n) : ℝ :=
  (D.x k.succ - D.x k.castSucc) / (D.b - D.a)

lemma ak_def (k : Fin n) : D.ak k = (D.x k.succ - D.x k.castSucc) / (D.b - D.a) := rfl

/-- Coefficient $b_k = \frac{x_{k-1} x_n - x_k x_0}{x_n - x_0}$ (Section 4, line 268). -/
@[expose]
noncomputable def bk (k : Fin n) : ℝ :=
  (D.x k.castSucc * D.b - D.x k.succ * D.a) / (D.b - D.a)

lemma bk_def (k : Fin n) :
    D.bk k = (D.x k.castSucc * D.b - D.x k.succ * D.a) / (D.b - D.a) := rfl

/-- Coefficient $c_l = \frac{y_l - y_{l-1}}{y_m - y_0}$ (Section 4, line 269). -/
@[expose]
noncomputable def cl (l : Fin m) : ℝ :=
  (D.y l.succ - D.y l.castSucc) / (D.d - D.c)

lemma cl_def (l : Fin m) : D.cl l = (D.y l.succ - D.y l.castSucc) / (D.d - D.c) := rfl

/-- Coefficient $d_l = \frac{y_{l-1} y_m - y_l y_0}{y_m - y_0}$ (Section 4, line 270). -/
@[expose]
noncomputable def dl (l : Fin m) : ℝ :=
  (D.y l.castSucc * D.d - D.y l.succ * D.c) / (D.d - D.c)

lemma dl_def (l : Fin m) :
    D.dl l = (D.y l.castSucc * D.d - D.y l.succ * D.c) / (D.d - D.c) := rfl

/-- Auxiliary quantity $p_{k, l} = z_{k, l} - g_{k, l} z_{n, m}$ (Section 4, line 281). -/
@[expose]
def pkl (k : Fin n) (l : Fin m) : ℝ :=
  D.z k.succ l.succ - D.g k l * D.z (Fin.last n) (Fin.last m)

lemma pkl_def (k : Fin n) (l : Fin m) :
    D.pkl k l = D.z k.succ l.succ - D.g k l * D.z (Fin.last n) (Fin.last m) := rfl

/-- Auxiliary quantity $q_{k, l} = z_{k-1, l} - g_{k, l} z_{0, m}$ (Section 4, line 282). -/
@[expose]
def qkl (k : Fin n) (l : Fin m) : ℝ :=
  D.z k.castSucc l.succ - D.g k l * D.z 0 (Fin.last m)

lemma qkl_def (k : Fin n) (l : Fin m) :
    D.qkl k l = D.z k.castSucc l.succ - D.g k l * D.z 0 (Fin.last m) := rfl

/-- Auxiliary quantity $r_{k, l} = z_{k, l-1} - g_{k, l} z_{n, 0}$ (Section 4, line 283). -/
@[expose]
def rkl (k : Fin n) (l : Fin m) : ℝ :=
  D.z k.succ l.castSucc - D.g k l * D.z (Fin.last n) 0

lemma rkl_def (k : Fin n) (l : Fin m) :
    D.rkl k l = D.z k.succ l.castSucc - D.g k l * D.z (Fin.last n) 0 := rfl

/-- Auxiliary quantity $t_{k, l} = z_{k-1, l-1} - g_{k, l} z_{0, 0}$ (Section 4, line 284). -/
@[expose]
def tkl (k : Fin n) (l : Fin m) : ℝ :=
  D.z k.castSucc l.castSucc - D.g k l * D.z 0 0

lemma tkl_def (k : Fin n) (l : Fin m) :
    D.tkl k l = D.z k.castSucc l.castSucc - D.g k l * D.z 0 0 := rfl

/-- Coefficient $\alpha_{k, l} =
\frac{p_{k, l} - q_{k, l} - r_{k, l} + t_{k, l}}{(x_n - x_0)(y_m - y_0)}$
(Section 4, line 304). -/
@[expose]
noncomputable def alphakl (k : Fin n) (l : Fin m) : ℝ :=
  (D.pkl k l - D.qkl k l - D.rkl k l + D.tkl k l) / ((D.b - D.a) * (D.d - D.c))

lemma alphakl_def (k : Fin n) (l : Fin m) :
    D.alphakl k l =
      (D.pkl k l - D.qkl k l - D.rkl k l + D.tkl k l) / ((D.b - D.a) * (D.d - D.c)) := rfl

/-- Coefficient $e_{k, l} =
\frac{y_0(q_{k, l} - p_{k, l}) - y_m(t_{k, l} - r_{k, l})}{(x_n - x_0)(y_m - y_0)}$
(Section 4, line 308). -/
@[expose]
noncomputable def ekl (k : Fin n) (l : Fin m) : ℝ :=
  (D.c * (D.qkl k l - D.pkl k l) - D.d * (D.tkl k l - D.rkl k l)) /
    ((D.b - D.a) * (D.d - D.c))

lemma ekl_def (k : Fin n) (l : Fin m) :
    D.ekl k l =
      (D.c * (D.qkl k l - D.pkl k l) - D.d * (D.tkl k l - D.rkl k l)) /
        ((D.b - D.a) * (D.d - D.c)) := rfl

/-- Coefficient $f_{k, l} =
\frac{x_0(r_{k, l} - p_{k, l}) - x_n(t_{k, l} - q_{k, l})}{(x_n - x_0)(y_m - y_0)}$
(Section 4, line 311). -/
@[expose]
noncomputable def fkl (k : Fin n) (l : Fin m) : ℝ :=
  (D.a * (D.rkl k l - D.pkl k l) - D.b * (D.tkl k l - D.qkl k l)) /
    ((D.b - D.a) * (D.d - D.c))

lemma fkl_def (k : Fin n) (l : Fin m) :
    D.fkl k l =
      (D.a * (D.rkl k l - D.pkl k l) - D.b * (D.tkl k l - D.qkl k l)) /
        ((D.b - D.a) * (D.d - D.c)) := rfl

/-- Coefficient $\beta_{k, l} =
\frac{y_0(x_0 p_{k, l} - x_n q_{k, l}) - y_m(x_0 r_{k, l} - x_n t_{k, l})}{(x_n - x_0)(y_m - y_0)}$
(Section 4, line 315). -/
@[expose]
noncomputable def betakl (k : Fin n) (l : Fin m) : ℝ :=
  (D.c * (D.a * D.pkl k l - D.b * D.qkl k l) -
      D.d * (D.a * D.rkl k l - D.b * D.tkl k l)) /
    ((D.b - D.a) * (D.d - D.c))

lemma betakl_def (k : Fin n) (l : Fin m) :
    D.betakl k l =
      (D.c * (D.a * D.pkl k l - D.b * D.qkl k l) -
          D.d * (D.a * D.rkl k l - D.b * D.tkl k l)) /
        ((D.b - D.a) * (D.d - D.c)) := rfl

/-- The 9 coefficients of $F_{k, l}$ bundled as a `BilinearSkewCoeffs` (Section 4, lines 267–316,
and Appendix Algorithm 1 `coeff`, lines 608–644). -/
@[expose]
noncomputable def branchCoeffs (k : Fin n) (l : Fin m) : BilinearSkewCoeffs where
  a := D.ak k
  b := D.bk k
  c := D.cl l
  d := D.dl l
  e := D.ekl k l
  f := D.fkl k l
  g := D.g k l
  α := D.alphakl k l
  β := D.betakl k l

lemma branchCoeffs_def (k : Fin n) (l : Fin m) :
    D.branchCoeffs k l =
      ⟨D.ak k, D.bk k, D.cl l, D.dl l, D.ekl k l, D.fkl k l, D.g k l,
        D.alphakl k l, D.betakl k l⟩ := rfl

/-- The $(k, l)$-th branch map $F_{k, l} : \mathbb{R}^3 \to \mathbb{R}^3$ of the fractal
interpolation surface IFS $\mathscr{S}$ (Section 4, line 231). -/
@[expose]
noncomputable def branchMap (k : Fin n) (l : Fin m) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  evalBilinearSkew (D.branchCoeffs k l) p

lemma branchMap_def (k : Fin n) (l : Fin m) (p : ℝ × ℝ × ℝ) :
    D.branchMap k l p = evalBilinearSkew (D.branchCoeffs k l) p := rfl

@[simp]
lemma branchMap_apply (k : Fin n) (l : Fin m) (x y z : ℝ) :
    D.branchMap k l (x, y, z) =
      (D.ak k * x + D.bk k, D.cl l * y + D.dl l,
        D.ekl k l * x + D.fkl k l * y + D.g k l * z + D.alphakl k l * x * y + D.betakl k l) := rfl

/-- Positivity $0 < a_k$ for all $k \in \{1, \dots, n\}$. -/
lemma ak_pos (k : Fin n) : 0 < D.ak k :=
  div_pos (sub_pos.mpr (D.strictMono_x Fin.castSucc_lt_succ)) D.sub_x_pos

/-- Strict upper bound $a_k < 1$ for all $k \in \{1, \dots, n\}$ (since $n \ge 2$). -/
lemma ak_lt_one (k : Fin n) : D.ak k < 1 := by
  rw [ak, div_lt_one D.sub_x_pos]
  have hle0 : D.a ≤ D.x k.castSucc := D.strictMono_x.monotone (Fin.zero_le _)
  have hlen : D.x k.succ ≤ D.b := D.strictMono_x.monotone (Fin.le_last _)
  by_cases hk0 : (k : ℕ) = 0
  · have hlt : k.succ < Fin.last n := by
      rw [Fin.lt_def, Fin.val_succ, hk0, Fin.val_last]
      have := D.hn; omega
    have hlt_x : D.x k.succ < D.b := D.strictMono_x hlt
    linarith
  · have hlt : (0 : Fin (n + 1)) < k.castSucc := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_castSucc]
      omega
    have hlt_x : D.a < D.x k.castSucc := D.strictMono_x hlt
    linarith

/-- Nonzero denominator $1 - a_k \ne 0$. -/
lemma one_sub_ak_ne_zero (k : Fin n) : 1 - D.ak k ≠ 0 :=
  (sub_pos.mpr (D.ak_lt_one k)).ne'

/-- Positivity $0 < c_l$ for all $l \in \{1, \dots, m\}$. -/
lemma cl_pos (l : Fin m) : 0 < D.cl l :=
  div_pos (sub_pos.mpr (D.strictMono_y Fin.castSucc_lt_succ)) D.sub_y_pos

/-- Strict upper bound $c_l < 1$ for all $l \in \{1, \dots, m\}$ (since $m \ge 2$). -/
lemma cl_lt_one (l : Fin m) : D.cl l < 1 := by
  rw [cl, div_lt_one D.sub_y_pos]
  have hle0 : D.c ≤ D.y l.castSucc := D.strictMono_y.monotone (Fin.zero_le _)
  have hlem : D.y l.succ ≤ D.d := D.strictMono_y.monotone (Fin.le_last _)
  by_cases hl0 : (l : ℕ) = 0
  · have hlt : l.succ < Fin.last m := by
      rw [Fin.lt_def, Fin.val_succ, hl0, Fin.val_last]
      have := D.hm; omega
    have hlt_y : D.y l.succ < D.d := D.strictMono_y hlt
    linarith
  · have hlt : (0 : Fin (m + 1)) < l.castSucc := by
      rw [Fin.lt_def, Fin.val_zero, Fin.val_castSucc]
      omega
    have hlt_y : D.c < D.y l.castSucc := D.strictMono_y hlt
    linarith

/-- Nonzero denominator $1 - c_l \ne 0$. -/
lemma one_sub_cl_ne_zero (l : Fin m) : 1 - D.cl l ≠ 0 :=
  (sub_pos.mpr (D.cl_lt_one l)).ne'

/-- Nonzero denominator $1 - g_{k, l} \ne 0$. -/
lemma one_sub_g_ne_zero (k : Fin n) (l : Fin m) : 1 - D.g k l ≠ 0 :=
  (sub_pos.mpr (D.g_lt_one k l)).ne'

/-- Horizontal endpoint equation $a_k x_0 + b_k = x_{k-1}$ (Section 4, lines 243 & 253). -/
@[simp]
lemma ak_mul_a_add_bk (k : Fin n) : D.ak k * D.a + D.bk k = D.x k.castSucc := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  dsimp [ak, bk]
  field_simp [hx]
  ring

/-- Horizontal endpoint equation $a_k x_n + b_k = x_k$ (Section 4, lines 248 & 259). -/
@[simp]
lemma ak_mul_b_add_bk (k : Fin n) : D.ak k * D.b + D.bk k = D.x k.succ := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  dsimp [ak, bk]
  field_simp [hx]
  ring

/-- Horizontal endpoint equation $c_l y_0 + d_l = y_{l-1}$ (Section 4, lines 244 & 249). -/
@[simp]
lemma cl_mul_c_add_dl (l : Fin m) : D.cl l * D.c + D.dl l = D.y l.castSucc := by
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  dsimp [cl, dl]
  field_simp [hy]
  ring

/-- Horizontal endpoint equation $c_l y_m + d_l = y_l$ (Section 4, lines 254 & 260). -/
@[simp]
lemma cl_mul_d_add_dl (l : Fin m) : D.cl l * D.d + D.dl l = D.y l.succ := by
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  dsimp [cl, dl]
  field_simp [hy]
  ring

/-- Vertical corner equation at $(x_0, y_0)$:
$e_{k, l} x_0 + f_{k, l} y_0 + \alpha_{k, l} x_0 y_0 + \beta_{k, l} = t_{k, l}$
(Section 4, line 290). -/
lemma vertical_eq_tkl (k : Fin n) (l : Fin m) :
    D.ekl k l * D.a + D.fkl k l * D.c + D.alphakl k l * D.a * D.c + D.betakl k l =
      D.tkl k l := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  dsimp [ekl, fkl, alphakl, betakl]
  field_simp [hx, hy]
  ring

/-- Vertical corner equation at $(x_n, y_0)$:
$e_{k, l} x_n + f_{k, l} y_0 + \alpha_{k, l} x_n y_0 + \beta_{k, l} = r_{k, l}$
(Section 4, line 289). -/
lemma vertical_eq_rkl (k : Fin n) (l : Fin m) :
    D.ekl k l * D.b + D.fkl k l * D.c + D.alphakl k l * D.b * D.c + D.betakl k l =
      D.rkl k l := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  dsimp [ekl, fkl, alphakl, betakl]
  field_simp [hx, hy]
  ring

/-- Vertical corner equation at $(x_0, y_m)$:
$e_{k, l} x_0 + f_{k, l} y_m + \alpha_{k, l} x_0 y_m + \beta_{k, l} = q_{k, l}$
(Section 4, line 288). -/
lemma vertical_eq_qkl (k : Fin n) (l : Fin m) :
    D.ekl k l * D.a + D.fkl k l * D.d + D.alphakl k l * D.a * D.d + D.betakl k l =
      D.qkl k l := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  dsimp [ekl, fkl, alphakl, betakl]
  field_simp [hx, hy]
  ring

/-- Vertical corner equation at $(x_n, y_m)$:
$e_{k, l} x_n + f_{k, l} y_m + \alpha_{k, l} x_n y_m + \beta_{k, l} = p_{k, l}$
(Section 4, line 287). -/
lemma vertical_eq_pkl (k : Fin n) (l : Fin m) :
    D.ekl k l * D.b + D.fkl k l * D.d + D.alphakl k l * D.b * D.d + D.betakl k l =
      D.pkl k l := by
  have hx : D.b - D.a ≠ 0 := D.sub_x_ne_zero
  have hy : D.d - D.c ≠ 0 := D.sub_y_ne_zero
  dsimp [ekl, fkl, alphakl, betakl]
  field_simp [hx, hy]
  ring

/-- **Corner interpolation condition 1 (Section 4, line 234)**:
$F_{k, l}(x_0, y_0, z_{0, 0}) = (x_{k-1}, y_{l-1}, z_{k-1, l-1})$. -/
theorem branchMap_corner_00 (k : Fin n) (l : Fin m) :
    D.branchMap k l (D.x 0, D.y 0, D.z 0 0) =
      (D.x k.castSucc, D.y l.castSucc, D.z k.castSucc l.castSucc) := by
  have h1 := D.ak_mul_a_add_bk k
  have h2 := D.cl_mul_c_add_dl l
  have h3 := D.vertical_eq_tkl k l
  rw [D.branchMap_apply]
  dsimp [a, c, tkl] at h1 h2 h3 ⊢
  exact Prod.ext h1 (Prod.ext h2 (by linarith))

/-- **Corner interpolation condition 2 (Section 4, line 235)**:
$F_{k, l}(x_n, y_0, z_{n, 0}) = (x_k, y_{l-1}, z_{k, l-1})$. -/
theorem branchMap_corner_n0 (k : Fin n) (l : Fin m) :
    D.branchMap k l (D.x (Fin.last n), D.y 0, D.z (Fin.last n) 0) =
      (D.x k.succ, D.y l.castSucc, D.z k.succ l.castSucc) := by
  have h1 := D.ak_mul_b_add_bk k
  have h2 := D.cl_mul_c_add_dl l
  have h3 := D.vertical_eq_rkl k l
  rw [D.branchMap_apply]
  dsimp [b, c, rkl] at h1 h2 h3 ⊢
  exact Prod.ext h1 (Prod.ext h2 (by linarith))

/-- **Corner interpolation condition 3 (Section 4, line 236)**:
$F_{k, l}(x_0, y_m, z_{0, m}) = (x_{k-1}, y_l, z_{k-1, l})$. -/
theorem branchMap_corner_0m (k : Fin n) (l : Fin m) :
    D.branchMap k l (D.x 0, D.y (Fin.last m), D.z 0 (Fin.last m)) =
      (D.x k.castSucc, D.y l.succ, D.z k.castSucc l.succ) := by
  have h1 := D.ak_mul_a_add_bk k
  have h2 := D.cl_mul_d_add_dl l
  have h3 := D.vertical_eq_qkl k l
  rw [D.branchMap_apply]
  dsimp [a, d, qkl] at h1 h2 h3 ⊢
  exact Prod.ext h1 (Prod.ext h2 (by linarith))

/-- **Corner interpolation condition 4 (Section 4, line 238)**:
$F_{k, l}(x_n, y_m, z_{n, m}) = (x_k, y_l, z_{k, l})$. -/
theorem branchMap_corner_nm (k : Fin n) (l : Fin m) :
    D.branchMap k l (D.x (Fin.last n), D.y (Fin.last m), D.z (Fin.last n) (Fin.last m)) =
      (D.x k.succ, D.y l.succ, D.z k.succ l.succ) := by
  have h1 := D.ak_mul_b_add_bk k
  have h2 := D.cl_mul_d_add_dl l
  have h3 := D.vertical_eq_pkl k l
  rw [D.branchMap_apply]
  dsimp [b, d, pkl] at h1 h2 h3 ⊢
  exact Prod.ext h1 (Prod.ext h2 (by linarith))

/-- If $x \in I = [x_0, x_n]$, then $a_k x + b_k \in [x_{k-1}, x_k] \subseteq I$. -/
lemma ak_mul_add_bk_mem_Icc (k : Fin n) {x : ℝ} (hx : x ∈ D.intervalI) :
    D.ak k * x + D.bk k ∈ Icc (D.x k.castSucc) (D.x k.succ) := by
  rcases hx with ⟨hx0, hxn⟩
  have hak : 0 ≤ D.ak k := (D.ak_pos k).le
  constructor
  · have := mul_le_mul_of_nonneg_left hx0 hak
    linarith [D.ak_mul_a_add_bk k]
  · have := mul_le_mul_of_nonneg_left hxn hak
    linarith [D.ak_mul_b_add_bk k]

/-- If $y \in J = [y_0, y_m]$, then $c_l y + d_l \in [y_{l-1}, y_l] \subseteq J$. -/
lemma cl_mul_add_dl_mem_Icc (l : Fin m) {y : ℝ} (hy : y ∈ D.intervalJ) :
    D.cl l * y + D.dl l ∈ Icc (D.y l.castSucc) (D.y l.succ) := by
  rcases hy with ⟨hy0, hym⟩
  have hcl : 0 ≤ D.cl l := (D.cl_pos l).le
  constructor
  · have := mul_le_mul_of_nonneg_left hy0 hcl
    linarith [D.cl_mul_c_add_dl l]
  · have := mul_le_mul_of_nonneg_left hym hcl
    linarith [D.cl_mul_d_add_dl l]

/-- Each branch map $F_{k, l}$ maps the slab $I \times J \times \mathbb{R}$ into itself
(Section 4, line 229). -/
theorem branchMap_mem_domainSlab (k : Fin n) (l : Fin m) {p : ℝ × ℝ × ℝ}
    (hp : p ∈ D.domainSlab) :
    D.branchMap k l p ∈ D.domainSlab := by
  rcases hp with ⟨hx, hy⟩
  rcases D.ak_mul_add_bk_mem_Icc k hx with ⟨hx1, hx2⟩
  rcases D.cl_mul_add_dl_mem_Icc l hy with ⟨hy1, hy2⟩
  refine ⟨⟨(D.strictMono_x.monotone (Fin.zero_le _)).trans hx1,
      hx2.trans (D.strictMono_x.monotone (Fin.le_last _))⟩,
    ⟨(D.strictMono_y.monotone (Fin.zero_le _)).trans hy1,
      hy2.trans (D.strictMono_y.monotone (Fin.le_last _))⟩⟩

/-- The fixed point $\gamma_{k, l}$ of $F_{k, l}$ (Section 4, lines 390 & 431):
$$\gamma_{k, l} = \left(\frac{b_k}{1 - a_k},\; \frac{d_l}{1 - c_l},\;
  \frac{1}{1 - g_{k, l}}\left[e_{k, l}\frac{b_k}{1 - a_k} + f_{k, l}\frac{d_l}{1 - c_l} +
  \alpha_{k, l}\frac{b_k d_l}{(1 - a_k)(1 - c_l)} + \beta_{k, l}\right]\right).$$ -/
noncomputable def fixedPoint (k : Fin n) (l : Fin m) : ℝ × ℝ × ℝ :=
  fixedPointBilinearSkew (D.branchCoeffs k l)

/-- Definitional unfolding of `D.fixedPoint`. -/
lemma fixedPoint_def (k : Fin n) (l : Fin m) :
    D.fixedPoint k l = fixedPointBilinearSkew (D.branchCoeffs k l) := by
  rfl

/-- `D.fixedPoint k l` is a fixed point of `D.branchMap k l`. -/
@[simp]
theorem branchMap_fixedPoint (k : Fin n) (l : Fin m) :
    D.branchMap k l (D.fixedPoint k l) = D.fixedPoint k l :=
  evalBilinearSkew_fixedPointBilinearSkew (D.one_sub_ak_ne_zero k)
    (D.one_sub_cl_ne_zero l) (D.one_sub_g_ne_zero k l)

/-- Uniqueness of the fixed point $\gamma_{k, l}$ of $F_{k, l}$ (Section 4, lines 371–390). -/
theorem branchMap_eq_self_iff (k : Fin n) (l : Fin m) {p : ℝ × ℝ × ℝ} :
    D.branchMap k l p = p ↔ p = D.fixedPoint k l :=
  evalBilinearSkew_eq_self_iff (D.one_sub_ak_ne_zero k)
    (D.one_sub_cl_ne_zero l) (D.one_sub_g_ne_zero k l)

/-- Every fixed point $\gamma_{k, l}$ lies in the domain slab $I \times J \times \mathbb{R}$. -/
theorem fixedPoint_mem_domainSlab (k : Fin n) (l : Fin m) :
    D.fixedPoint k l ∈ D.domainSlab := by
  have hx0 : D.a ≤ D.x k.castSucc := D.strictMono_x.monotone (Fin.zero_le _)
  have hxn : D.x k.succ ≤ D.b := D.strictMono_x.monotone (Fin.le_last _)
  have hy0 : D.c ≤ D.y l.castSucc := D.strictMono_y.monotone (Fin.zero_le _)
  have hym : D.y l.succ ≤ D.d := D.strictMono_y.monotone (Fin.le_last _)
  have h1a : 0 < 1 - D.ak k := sub_pos.mpr (D.ak_lt_one k)
  have h1c : 0 < 1 - D.cl l := sub_pos.mpr (D.cl_lt_one l)
  have hbk_lo : D.a * (1 - D.ak k) ≤ D.bk k := by linarith [D.ak_mul_a_add_bk k]
  have hbk_hi : D.bk k ≤ D.b * (1 - D.ak k) := by linarith [D.ak_mul_b_add_bk k]
  have hdl_lo : D.c * (1 - D.cl l) ≤ D.dl l := by linarith [D.cl_mul_c_add_dl l]
  have hdl_hi : D.dl l ≤ D.d * (1 - D.cl l) := by linarith [D.cl_mul_d_add_dl l]
  rw [D.fixedPoint_def, fixedPointBilinearSkew_def, D.domainSlab_def, D.intervalI_def,
    D.intervalJ_def]
  exact ⟨⟨(le_div_iff₀ h1a).mpr hbk_lo, (div_le_iff₀ h1a).mpr hbk_hi⟩,
    ⟨(le_div_iff₀ h1c).mpr hdl_lo, (div_le_iff₀ h1c).mpr hdl_hi⟩⟩

/-- Domain coordinate bound $\delta := \max\{|a|, |b|, |c|, |d|\}$ (Section 4, lines 332 & 416). -/
@[expose]
def delta : ℝ :=
  max (max |D.a| |D.b|) (max |D.c| |D.d|)

/-- Definitional unfolding of `D.delta`. -/
lemma delta_def : D.delta = max (max |D.a| |D.b|) (max |D.c| |D.d|) := by
  rfl

/-- Nonnegativity $\delta \ge 0$. -/
lemma delta_nonneg : 0 ≤ D.delta :=
  (abs_nonneg D.a).trans ((le_max_left _ _).trans (le_max_left _ _))

/-- For any $x \in I = [a, b]$, $|x| \le \delta$. -/
lemma abs_le_delta_of_mem_intervalI {x : ℝ} (hx : x ∈ D.intervalI) : |x| ≤ D.delta := by
  rcases hx with ⟨hx0, hxn⟩
  have h1 : |x| ≤ max |D.a| |D.b| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -|D.a| ≤ D.a := neg_abs_le D.a
      linarith [le_max_left |D.a| |D.b|]
    · have : D.b ≤ |D.b| := le_abs_self D.b
      linarith [le_max_right |D.a| |D.b|]
  exact h1.trans (le_max_left _ _)

/-- For any $y \in J = [c, d]$, $|y| \le \delta$. -/
lemma abs_le_delta_of_mem_intervalJ {y : ℝ} (hy : y ∈ D.intervalJ) : |y| ≤ D.delta := by
  rcases hy with ⟨hy0, hym⟩
  have h1 : |y| ≤ max |D.c| |D.d| := by
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have : -|D.c| ≤ D.c := neg_abs_le D.c
      linarith [le_max_left |D.c| |D.d|]
    · have : D.d ≤ |D.d| := le_abs_self D.d
      linarith [le_max_right |D.c| |D.d|]
  exact h1.trans (le_max_right _ _)

/-- Maximum of $a_k$ over $k \in \{1, \dots, n\}$. -/
noncomputable def maxAk : ℝ :=
  Finset.univ.sup' D.univ_finN_nonempty D.ak

/-- Maximum of $c_l$ over $l \in \{1, \dots, m\}$. -/
noncomputable def maxCl : ℝ :=
  Finset.univ.sup' D.univ_finM_nonempty D.cl

/-- Maximum of $|e_{k, l}| + \delta |\alpha_{k, l}|$ over $k, l$ (Section 4, line 321). -/
noncomputable def maxEAlpha : ℝ :=
  Finset.univ.sup' D.univ_prod_nonempty fun p : Fin n × Fin m ↦
    |D.ekl p.1 p.2| + D.delta * |D.alphakl p.1 p.2|

/-- Maximum of $|f_{k, l}| + \delta |\alpha_{k, l}|$ over $k, l$ (Section 4, line 326). -/
noncomputable def maxFAlpha : ℝ :=
  Finset.univ.sup' D.univ_prod_nonempty fun p : Fin n × Fin m ↦
    |D.fkl p.1 p.2| + D.delta * |D.alphakl p.1 p.2|

lemma le_maxAk (k : Fin n) : D.ak k ≤ D.maxAk := by
  dsimp [maxAk]
  exact Finset.le_sup' D.ak (Finset.mem_univ k)

lemma maxAk_lt_one : D.maxAk < 1 := by
  dsimp [maxAk]
  rw [Finset.sup'_lt_iff]
  intro k _
  exact D.ak_lt_one k

lemma le_maxCl (l : Fin m) : D.cl l ≤ D.maxCl := by
  dsimp [maxCl]
  exact Finset.le_sup' D.cl (Finset.mem_univ l)

lemma maxCl_lt_one : D.maxCl < 1 := by
  dsimp [maxCl]
  rw [Finset.sup'_lt_iff]
  intro l _
  exact D.cl_lt_one l

lemma le_maxEAlpha (k : Fin n) (l : Fin m) :
    |D.ekl k l| + D.delta * |D.alphakl k l| ≤ D.maxEAlpha := by
  dsimp [maxEAlpha]
  exact Finset.le_sup'
    (fun p : Fin n × Fin m ↦ |D.ekl p.1 p.2| + D.delta * |D.alphakl p.1 p.2|)
    (Finset.mem_univ (k, l))

lemma maxEAlpha_nonneg : 0 ≤ D.maxEAlpha := by
  have h0 : 0 ≤ |D.ekl D.finNZero D.finMZero| + D.delta * |D.alphakl D.finNZero D.finMZero| :=
    add_nonneg (abs_nonneg _) (mul_nonneg D.delta_nonneg (abs_nonneg _))
  exact h0.trans (D.le_maxEAlpha D.finNZero D.finMZero)

lemma le_maxFAlpha (k : Fin n) (l : Fin m) :
    |D.fkl k l| + D.delta * |D.alphakl k l| ≤ D.maxFAlpha := by
  dsimp [maxFAlpha]
  exact Finset.le_sup'
    (fun p : Fin n × Fin m ↦ |D.fkl p.1 p.2| + D.delta * |D.alphakl p.1 p.2|)
    (Finset.mem_univ (k, l))

lemma maxFAlpha_nonneg : 0 ≤ D.maxFAlpha := by
  have h0 : 0 ≤ |D.fkl D.finNZero D.finMZero| + D.delta * |D.alphakl D.finNZero D.finMZero| :=
    add_nonneg (abs_nonneg _) (mul_nonneg D.delta_nonneg (abs_nonneg _))
  exact h0.trans (D.le_maxFAlpha D.finNZero D.finMZero)

/-- Constant $\theta_1$ of Section 4 (lines 319–322 & 420–423, and Appendix Algorithm 2 `theta`,
lines 693–695). -/
noncomputable def theta1 : ℝ :=
  @ite ℝ (∀ k l, D.ekl k l = 0 ∧ D.alphakl k l = 0)
    (Classical.propDecidable _)
    1
    ((1 - D.maxAk) / (2 * D.maxEAlpha))

/-- When all $e_{k, l} = \alpha_{k, l} = 0$, $\theta_1 = 1$. -/
lemma theta1_eq_one_of_zero (h : ∀ k l, D.ekl k l = 0 ∧ D.alphakl k l = 0) :
    D.theta1 = 1 := by
  simp [theta1, h]

/-- Constant $\theta_2$ of Section 4 (lines 323–327 & 424–428, and Appendix Algorithm 2 `theta`,
lines 693–696). -/
noncomputable def theta2 : ℝ :=
  @ite ℝ (∀ k l, D.fkl k l = 0 ∧ D.alphakl k l = 0)
    (Classical.propDecidable _)
    1
    ((1 - D.maxCl) / (2 * D.maxFAlpha))

/-- When all $f_{k, l} = \alpha_{k, l} = 0$, $\theta_2 = 1$. -/
lemma theta2_eq_one_of_zero (h : ∀ k l, D.fkl k l = 0 ∧ D.alphakl k l = 0) :
    D.theta2 = 1 := by
  simp [theta2, h]

/-- Metric weight $\theta = \min\{\theta_1, \theta_2\}$ (Section 4, lines 329–331 & 417–419). -/
noncomputable def theta : ℝ :=
  min D.theta1 D.theta2

/-- Definitional unfolding of `D.theta`. -/
lemma theta_def : D.theta = min D.theta1 D.theta2 := by
  rfl

private lemma maxEAlpha_pos_of_not_all_zero (h : ¬∀ k l, D.ekl k l = 0 ∧ D.alphakl k l = 0) :
    0 < D.maxEAlpha := by
  push Not at h
  rcases h with ⟨k, l, hkl⟩
  have hpos_term : 0 < |D.ekl k l| + D.delta * |D.alphakl k l| := by
    by_cases he : D.ekl k l = 0
    · have hα : D.alphakl k l ≠ 0 := hkl he
      have hδ : 0 < D.delta := by
        have := D.a_lt_b
        have : 0 < max |D.a| |D.b| := by
          by_cases ha : D.a = 0
          · exact (abs_pos.mpr (by linarith)).trans_le (le_max_right _ _)
          · exact (abs_pos.mpr ha).trans_le (le_max_left _ _)
        exact this.trans_le (le_max_left _ _)
      positivity
    · have : 0 < |D.ekl k l| := abs_pos.mpr he
      have : 0 ≤ D.delta * |D.alphakl k l| := mul_nonneg D.delta_nonneg (abs_nonneg _)
      linarith
  exact hpos_term.trans_le (D.le_maxEAlpha k l)

private lemma maxFAlpha_pos_of_not_all_zero (h : ¬∀ k l, D.fkl k l = 0 ∧ D.alphakl k l = 0) :
    0 < D.maxFAlpha := by
  push Not at h
  rcases h with ⟨k, l, hkl⟩
  have hpos_term : 0 < |D.fkl k l| + D.delta * |D.alphakl k l| := by
    by_cases hf : D.fkl k l = 0
    · have hα : D.alphakl k l ≠ 0 := hkl hf
      have hδ : 0 < D.delta := by
        have := D.a_lt_b
        have : 0 < max |D.a| |D.b| := by
          by_cases ha : D.a = 0
          · exact (abs_pos.mpr (by linarith)).trans_le (le_max_right _ _)
          · exact (abs_pos.mpr ha).trans_le (le_max_left _ _)
        exact this.trans_le (le_max_left _ _)
      positivity
    · have : 0 < |D.fkl k l| := abs_pos.mpr hf
      have : 0 ≤ D.delta * |D.alphakl k l| := mul_nonneg D.delta_nonneg (abs_nonneg _)
      linarith
  exact hpos_term.trans_le (D.le_maxFAlpha k l)

/-- Positivity $\theta_1 > 0$. -/
lemma theta1_pos : 0 < D.theta1 := by
  dsimp [theta1]
  split_ifs with h
  · exact zero_lt_one
  · have hmax_pos : 0 < D.maxEAlpha := D.maxEAlpha_pos_of_not_all_zero h
    have hnum_pos : 0 < 1 - D.maxAk := sub_pos.mpr D.maxAk_lt_one
    positivity

/-- Positivity $\theta_2 > 0$. -/
lemma theta2_pos : 0 < D.theta2 := by
  dsimp [theta2]
  split_ifs with h
  · exact zero_lt_one
  · have hmax_pos : 0 < D.maxFAlpha := D.maxFAlpha_pos_of_not_all_zero h
    have hnum_pos : 0 < 1 - D.maxCl := sub_pos.mpr D.maxCl_lt_one
    positivity

/-- Positivity $\theta > 0$ of the metric scaling constant $\theta$. -/
lemma theta_pos : 0 < D.theta :=
  lt_min D.theta1_pos D.theta2_pos

/-- Contraction constant $C_{k, l}$ of $F_{k, l}$ with respect to $\rho$ (Section 4, lines 350 &
433, and Appendix Algorithm 2 `const`, lines 714–722):
$C_{k, l} = \max\bigl\{a_k + \theta(|e_{k, l}| + \delta|\alpha_{k, l}|),\;
c_l + \theta(|f_{k, l}| + \delta|\alpha_{k, l}|),\; g_{k, l}\bigr\}$. -/
noncomputable def contractionConst (k : Fin n) (l : Fin m) : ℝ :=
  max (max (D.ak k + D.theta * (|D.ekl k l| + D.delta * |D.alphakl k l|))
           (D.cl l + D.theta * (|D.fkl k l| + D.delta * |D.alphakl k l|)))
      (D.g k l)

/-- Definitional unfolding of `D.contractionConst`. -/
lemma contractionConst_def (k : Fin n) (l : Fin m) :
    D.contractionConst k l =
      max (max (D.ak k + D.theta * (|D.ekl k l| + D.delta * |D.alphakl k l|))
               (D.cl l + D.theta * (|D.fkl k l| + D.delta * |D.alphakl k l|)))
          (D.g k l) := by
  rfl

/-- Nonnegativity $0 \le C_{k, l}$. -/
lemma contractionConst_nonneg (k : Fin n) (l : Fin m) : 0 ≤ D.contractionConst k l :=
  (D.g_pos k l).le.trans (le_max_right _ _)

/-- Key bound $a_k + \theta(|e_{k, l}| + \delta|\alpha_{k, l}|) < 1$ (Section 4, line 350). -/
lemma ak_add_theta_mul_lt_one (k : Fin n) (l : Fin m) :
    D.ak k + D.theta * (|D.ekl k l| + D.delta * |D.alphakl k l|) < 1 := by
  have hθ_le : D.theta ≤ D.theta1 := min_le_left _ _
  have hterm_nonneg : 0 ≤ |D.ekl k l| + D.delta * |D.alphakl k l| :=
    add_nonneg (abs_nonneg _) (mul_nonneg D.delta_nonneg (abs_nonneg _))
  have hmul_le : D.theta * (|D.ekl k l| + D.delta * |D.alphakl k l|) ≤
      D.theta1 * (|D.ekl k l| + D.delta * |D.alphakl k l|) :=
    mul_le_mul_of_nonneg_right hθ_le hterm_nonneg
  dsimp [theta1] at hmul_le
  split_ifs at hmul_le with hzero
  · obtain ⟨he, hα⟩ := hzero k l
    simp only [he, hα, abs_zero, mul_zero, add_zero]
    exact D.ak_lt_one k
  · have hmax_pos : 0 < D.maxEAlpha := D.maxEAlpha_pos_of_not_all_zero hzero
    have hle_max : |D.ekl k l| + D.delta * |D.alphakl k l| ≤ D.maxEAlpha := D.le_maxEAlpha k l
    have hfrac : (1 - D.maxAk) / (2 * D.maxEAlpha) *
        (|D.ekl k l| + D.delta * |D.alphakl k l|) ≤ (1 - D.maxAk) / 2 := by
      calc (1 - D.maxAk) / (2 * D.maxEAlpha) * (|D.ekl k l| + D.delta * |D.alphakl k l|)
          ≤ (1 - D.maxAk) / (2 * D.maxEAlpha) * D.maxEAlpha :=
            mul_le_mul_of_nonneg_left hle_max
              (div_nonneg (sub_pos.mpr D.maxAk_lt_one).le (by linarith))
        _ = (1 - D.maxAk) / 2 := by
            field_simp [hmax_pos.ne']
    have hak_le : D.ak k ≤ D.maxAk := D.le_maxAk k
    have hmax_lt : D.maxAk < 1 := D.maxAk_lt_one
    linarith

/-- Key bound $c_l + \theta(|f_{k, l}| + \delta|\alpha_{k, l}|) < 1$ (Section 4, line 350). -/
lemma cl_add_theta_mul_lt_one (k : Fin n) (l : Fin m) :
    D.cl l + D.theta * (|D.fkl k l| + D.delta * |D.alphakl k l|) < 1 := by
  have hθ_le : D.theta ≤ D.theta2 := min_le_right _ _
  have hterm_nonneg : 0 ≤ |D.fkl k l| + D.delta * |D.alphakl k l| :=
    add_nonneg (abs_nonneg _) (mul_nonneg D.delta_nonneg (abs_nonneg _))
  have hmul_le : D.theta * (|D.fkl k l| + D.delta * |D.alphakl k l|) ≤
      D.theta2 * (|D.fkl k l| + D.delta * |D.alphakl k l|) :=
    mul_le_mul_of_nonneg_right hθ_le hterm_nonneg
  dsimp [theta2] at hmul_le
  split_ifs at hmul_le with hzero
  · obtain ⟨hf, hα⟩ := hzero k l
    simp only [hf, hα, abs_zero, mul_zero, add_zero]
    exact D.cl_lt_one l
  · have hmax_pos : 0 < D.maxFAlpha := D.maxFAlpha_pos_of_not_all_zero hzero
    have hle_max : |D.fkl k l| + D.delta * |D.alphakl k l| ≤ D.maxFAlpha := D.le_maxFAlpha k l
    have hfrac : (1 - D.maxCl) / (2 * D.maxFAlpha) *
        (|D.fkl k l| + D.delta * |D.alphakl k l|) ≤ (1 - D.maxCl) / 2 := by
      calc (1 - D.maxCl) / (2 * D.maxFAlpha) * (|D.fkl k l| + D.delta * |D.alphakl k l|)
          ≤ (1 - D.maxCl) / (2 * D.maxFAlpha) * D.maxFAlpha :=
            mul_le_mul_of_nonneg_left hle_max
              (div_nonneg (sub_pos.mpr D.maxCl_lt_one).le (by linarith))
        _ = (1 - D.maxCl) / 2 := by
            field_simp [hmax_pos.ne']
    have hcl_le : D.cl l ≤ D.maxCl := D.le_maxCl l
    have hmax_lt : D.maxCl < 1 := D.maxCl_lt_one
    linarith

/-- **Strict contractivity $C_{k, l} < 1$ (Section 4, line 350)**. -/
theorem contractionConst_lt_one (k : Fin n) (l : Fin m) :
    D.contractionConst k l < 1 :=
  max_lt (max_lt (D.ak_add_theta_mul_lt_one k l) (D.cl_add_theta_mul_lt_one k l))
    (D.g_lt_one k l)

/-- **Section 4 contraction inequality chain (lines 338–352)**: For all
$u, v \in I \times J \times \mathbb{R}$, $k \in \{1, \dots, n\}$, and $l \in \{1, \dots, m\}$,
$\rho(F_{k, l}(u), F_{k, l}(v)) \le C_{k, l}\, \rho(u, v)$. -/
theorem rhoDist_branchMap_le (k : Fin n) (l : Fin m) {u v : ℝ × ℝ × ℝ}
    (hu : u ∈ D.domainSlab) (hv : v ∈ D.domainSlab) :
    rhoDist D.theta (D.branchMap k l u) (D.branchMap k l v) ≤
      D.contractionConst k l * rhoDist D.theta u v := by
  rcases u with ⟨x, y, z⟩
  rcases v with ⟨x', y', z'⟩
  rcases hu with ⟨hx, hy⟩
  rcases hv with ⟨hx', hy'⟩
  have hθ : 0 ≤ D.theta := D.theta_pos.le
  have hak : 0 ≤ D.ak k := (D.ak_pos k).le
  have hcl : 0 ≤ D.cl l := (D.cl_pos l).le
  have hg : 0 ≤ D.g k l := (D.g_pos k l).le
  have hx_δ : |x| ≤ D.delta := D.abs_le_delta_of_mem_intervalI hx
  have hy'_δ : |y'| ≤ D.delta := D.abs_le_delta_of_mem_intervalJ hy'
  have h1 : |D.ak k * x + D.bk k - (D.ak k * x' + D.bk k)| = D.ak k * |x - x'| := by
    calc |D.ak k * x + D.bk k - (D.ak k * x' + D.bk k)|
        = |D.ak k * (x - x')| := by ring_nf
      _ = D.ak k * |x - x'| := by rw [abs_mul, abs_of_nonneg hak]
  have h2 : |D.cl l * y + D.dl l - (D.cl l * y' + D.dl l)| = D.cl l * |y - y'| := by
    calc |D.cl l * y + D.dl l - (D.cl l * y' + D.dl l)|
        = |D.cl l * (y - y')| := by ring_nf
      _ = D.cl l * |y - y'| := by rw [abs_mul, abs_of_nonneg hcl]
  have hxy : |x * y - x' * y'| ≤ D.delta * |y - y'| + D.delta * |x - x'| := by
    have hsplit : x * y - x' * y' = x * (y - y') + y' * (x - x') := by ring
    rw [hsplit]
    calc |x * (y - y') + y' * (x - x')|
        ≤ |x * (y - y')| + |y' * (x - x')| := abs_add_le _ _
      _ = |x| * |y - y'| + |y'| * |x - x'| := by rw [abs_mul, abs_mul]
      _ ≤ D.delta * |y - y'| + D.delta * |x - x'| :=
          add_le_add (mul_le_mul_of_nonneg_right hx_δ (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hy'_δ (abs_nonneg _))
  have hz_diff :
      |(D.ekl k l * x + D.fkl k l * y + D.g k l * z + D.alphakl k l * x * y + D.betakl k l) -
        (D.ekl k l * x' + D.fkl k l * y' + D.g k l * z' + D.alphakl k l * x' * y' +
          D.betakl k l)| ≤
      |D.ekl k l| * |x - x'| + |D.fkl k l| * |y - y'| + D.g k l * |z - z'| +
        |D.alphakl k l| * (D.delta * |y - y'| + D.delta * |x - x'|) := by
    have hlin :
        (D.ekl k l * x + D.fkl k l * y + D.g k l * z + D.alphakl k l * x * y + D.betakl k l) -
          (D.ekl k l * x' + D.fkl k l * y' + D.g k l * z' + D.alphakl k l * x' * y' +
            D.betakl k l) =
        (D.ekl k l * (x - x') + D.fkl k l * (y - y')) +
          (D.g k l * (z - z') + D.alphakl k l * (x * y - x' * y')) := by ring
    rw [hlin]
    have hA : |D.ekl k l * (x - x') + D.fkl k l * (y - y')| ≤
        |D.ekl k l| * |x - x'| + |D.fkl k l| * |y - y'| := by
      simpa only [abs_mul] using abs_add_le (D.ekl k l * (x - x')) (D.fkl k l * (y - y'))
    have hB : |D.g k l * (z - z') + D.alphakl k l * (x * y - x' * y')| ≤
        D.g k l * |z - z'| + |D.alphakl k l| * (D.delta * |y - y'| + D.delta * |x - x'|) := by
      refine (abs_add_le _ _).trans ?_
      rw [abs_mul, abs_of_nonneg hg, abs_mul]
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_left hxy (abs_nonneg _))
    linarith [abs_add_le (D.ekl k l * (x - x') + D.fkl k l * (y - y'))
      (D.g k l * (z - z') + D.alphakl k l * (x * y - x' * y'))]
  have hC1 : D.ak k + D.theta * (|D.ekl k l| + D.delta * |D.alphakl k l|) ≤
      D.contractionConst k l :=
    (le_max_left _ _).trans (le_max_left _ _)
  have hC2 : D.cl l + D.theta * (|D.fkl k l| + D.delta * |D.alphakl k l|) ≤
      D.contractionConst k l :=
    (le_max_right _ _).trans (le_max_left _ _)
  have hC3 : D.g k l ≤ D.contractionConst k l := le_max_right _ _
  rw [D.branchMap_apply, D.branchMap_apply, rhoDist_apply, rhoDist_apply]
  rw [h1, h2]
  have hθz := mul_le_mul_of_nonneg_left hz_diff hθ
  calc D.ak k * |x - x'| + D.cl l * |y - y'| +
        D.theta *
          |(D.ekl k l * x + D.fkl k l * y + D.g k l * z + D.alphakl k l * x * y + D.betakl k l) -
            (D.ekl k l * x' + D.fkl k l * y' + D.g k l * z' + D.alphakl k l * x' * y' +
              D.betakl k l)|
      ≤ D.ak k * |x - x'| + D.cl l * |y - y'| +
          D.theta *
            (|D.ekl k l| * |x - x'| + |D.fkl k l| * |y - y'| + D.g k l * |z - z'| +
              |D.alphakl k l| * (D.delta * |y - y'| + D.delta * |x - x'|)) := by
        linarith [hθz]
    _ = (D.ak k + D.theta * (|D.ekl k l| + D.delta * |D.alphakl k l|)) * |x - x'| +
          (D.cl l + D.theta * (|D.fkl k l| + D.delta * |D.alphakl k l|)) * |y - y'| +
          D.g k l * (D.theta * |z - z'|) := by ring
    _ ≤ D.contractionConst k l * |x - x'| + D.contractionConst k l * |y - y'| +
          D.contractionConst k l * (D.theta * |z - z'|) :=
        add_le_add
          (add_le_add (mul_le_mul_of_nonneg_right hC1 (abs_nonneg _))
            (mul_le_mul_of_nonneg_right hC2 (abs_nonneg _)))
          (mul_le_mul_of_nonneg_right hC3 (mul_nonneg hθ (abs_nonneg _)))
    _ = D.contractionConst k l * (|x - x'| + |y - y'| + D.theta * |z - z'|) := by ring

end GridInterpolationData

end GridInterpolation

end Papers.arxiv_2311_09512
