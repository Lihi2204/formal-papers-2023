module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Guoce Xin, Xinyu Xu, "A polynomial time
   algorithm for calculating Fourier-Dedekind sums", arXiv:2303.01185,
   https://arxiv.org/abs/2303.01185v1, DOI: https://doi.org/10.1080/10586458.2024.2364264.
   Original paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01185.ConstantTerm
public import PaperLib.Geometry.Toric.SimplicialCone
public import Mathlib.Data.Matrix.Basic

import PaperLib.AlgebraicGeometry.Enumerative.QuantumKTheory.CyclotomicFraction
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Vertex Simplicial Cone and Slack-Variable Constant Term

This module formalizes the geometric simplicial cone construction and slack-variable lifting from
Guoce Xin and Xinyu Xu, *A polynomial time algorithm for calculating Fourier-Dedekind sums*
(`arXiv:2303.01185`, `arXiv:2303.01185v1`), Section 2.2 (lines 255–274):

- The cone vertex $v = (-n / b, 0, \dots, 0)^\top \in \mathbb{R}^{d+1}$ (for arbitrary $n \in
  \mathbb{Z}$) and the $(d + 1) \times d$ integer generator matrix $H$ with columns
  $(-a_j, 0, \dots, b, \dots, 0)^\top$.
- The canonical pointed recession cone `coneRecession a b : PointedCone ℝ (Fin (d + 1) → ℝ)`
  spanned by the columns of $H$, together with proofs that its generators are $\mathbb{R}$-linearly
  independent (`linearIndependent_coneColumnsR`), that it is a simplicial pointed cone
  (`isSimplicial_coneRecession`), and that it is a lattice-rational simplicial toric cone for
  $\mathbb{Z}^{d+1} \subseteq \mathbb{R}^{d+1}$ (`isSimplicialCone_coneRecession`).
- The translated vertex simplicial cone $P = v + \mathrm{coneRecession}(a, b) \subseteq
  \mathbb{R}^{d+1}$ (`vertexSimplicialCone`), its coordinate and matrix-vector characterizations,
  and the exact arithmetic characterization of its integer lattice points
  $P \cap \mathbb{Z}^{d+1}$ (`mem_vertexSimplicialCone_int_iff`).
- The slack-variable constant term
  $$\widetilde{Q}_z(z_0, z_1, \dots, z_d) = \mathrm{CT}_\lambda \frac{\lambda^n}
    {\underline{(1 - \lambda^b z_0)} \prod_{j=1}^d (1 - \lambda^{a_j} z_j)},$$
  its specialization at $z_0 = 1$ recovering $Q_z$, and its root-of-unity average formula for all
  $n \in \mathbb{Z}$.

## Main declarations

- `Papers.arxiv_2303_01185.coneVertex`,
  `Papers.arxiv_2303_01185.coneGeneratorMatrix`,
  `Papers.arxiv_2303_01185.coneRecession`: the vertex $v = (-n / b, 0, \dots, 0)^\top$,
  generator matrix $H$, and pointed recession cone $\mathrm{cone}(H) \subseteq \mathbb{R}^{d+1}$.
- `Papers.arxiv_2303_01185.isSimplicial_coneRecession`,
  `Papers.arxiv_2303_01185.isSimplicialCone_coneRecession`: proofs of `PointedCone.IsSimplicial`
  and `TauCeti.Toric.IsSimplicialCone` for `coneRecession a b`.
- `Papers.arxiv_2303_01185.vertexSimplicialCone`,
  `Papers.arxiv_2303_01185.mem_vertexSimplicialCone_mulVec_iff`,
  `Papers.arxiv_2303_01185.mem_vertexSimplicialCone_int_iff`: the vertex simplicial cone
  $P \subseteq \mathbb{R}^{d+1}$ and characterization of $P \cap \mathbb{Z}^{d+1}$.
- `Papers.arxiv_2303_01185.coneLatticePoints`,
  `Papers.arxiv_2303_01185.coneLatticePointsEquiv`: integer lattice points of $P$ and their
  bijection with $\{m \in \mathbb{N}^d \mid b \mid n + \sum_j a_j m_j\}$ in $\mathbb{Z}$.
- `Papers.arxiv_2303_01185.slackCT`,
  `Papers.arxiv_2303_01185.slackCT_one_eq_paramCT`,
  `Papers.arxiv_2303_01185.slackCT_eq_avg_rootOfUnity`: the slack-variable constant term
  $\widetilde{Q}_z$, its $z_0 = 1$ specialization, and its root-of-unity formula.

## Source correspondence

- `FDsums4.tex`:
  - Section 2.2 (lines 255–274): `Papers.arxiv_2303_01185.coneVertex`,
    `Papers.arxiv_2303_01185.coneGeneratorMatrix`,
    `Papers.arxiv_2303_01185.coneRecession`,
    `Papers.arxiv_2303_01185.isSimplicialCone_coneRecession`,
    `Papers.arxiv_2303_01185.vertexSimplicialCone`,
    `Papers.arxiv_2303_01185.mem_vertexSimplicialCone_int_iff`,
    `Papers.arxiv_2303_01185.slackCT`,
    `Papers.arxiv_2303_01185.slackCT_one_eq_paramCT`,
    `Papers.arxiv_2303_01185.slackCT_eq_avg_rootOfUnity`.

## Formalization Notes

None for the results in this module. (See `README.md#formalization-notes` for the missing
factor $1/7$ in Example 6.)
-/

public section

open scoped Polynomial Matrix Pointwise
open Finset

namespace Papers.arxiv_2303_01185

/-! ### 1. The vertex simplicial cone $P \subseteq \mathbb{R}^{d+1}$ and its lattice points -/

section SimplicialCone

/-- The vertex $v = (-n / b, 0, \dots, 0)^\top \in \mathbb{R}^{d+1}$ of the simplicial cone $P$
for any integer $n \in \mathbb{Z}$. -/
noncomputable def coneVertex (d : ℕ) (n : ℤ) (b : ℕ) : Fin (d + 1) → ℝ :=
  Fin.cases (-(n : ℝ) / (b : ℝ)) (fun _ ↦ 0)

/-- Definitional unfolding of `coneVertex`. -/
theorem coneVertex_def (d : ℕ) (n : ℤ) (b : ℕ) :
    coneVertex d n b = Fin.cases (-(n : ℝ) / (b : ℝ)) (fun _ ↦ 0) := by
  rfl

@[simp, grind =]
theorem coneVertex_zero (d : ℕ) (n : ℤ) (b : ℕ) :
    coneVertex d n b 0 = -(n : ℝ) / (b : ℝ) := by
  rfl

@[simp, grind =]
theorem coneVertex_succ (d : ℕ) (n : ℤ) (b : ℕ) (j : Fin d) :
    coneVertex d n b j.succ = 0 := by
  rfl

/-- The $(d+1) \times d$ integer generator matrix
$$H = \begin{pmatrix} -a_1 & -a_2 & \cdots & -a_d \\ b & 0 & \cdots & 0 \\
  0 & b & \cdots & 0 \\ \vdots & \vdots & \ddots & \vdots \\ 0 & 0 & \cdots & b \end{pmatrix}$$
whose column vectors generate the recession cone of $P$. -/
def coneGeneratorMatrix {d : ℕ} (a : Fin d → ℕ) (b : ℕ) : Matrix (Fin (d + 1)) (Fin d) ℤ :=
  Matrix.of fun i j ↦
    Fin.cases (-(a j : ℤ)) (fun i' ↦ if i' = j then (b : ℤ) else 0) i

/-- Definitional unfolding of `coneGeneratorMatrix`. -/
theorem coneGeneratorMatrix_def {d : ℕ} (a : Fin d → ℕ) (b : ℕ) :
    coneGeneratorMatrix a b =
      Matrix.of fun i j ↦
        Fin.cases (-(a j : ℤ)) (fun i' ↦ if i' = j then (b : ℤ) else 0) i := by
  rfl

@[simp, grind =]
theorem coneGeneratorMatrix_zero {d : ℕ} (a : Fin d → ℕ) (b : ℕ) (j : Fin d) :
    coneGeneratorMatrix a b 0 j = -(a j : ℤ) := by
  rfl

@[simp, grind =]
theorem coneGeneratorMatrix_succ {d : ℕ} (a : Fin d → ℕ) (b : ℕ) (i j : Fin d) :
    coneGeneratorMatrix a b i.succ j = if i = j then (b : ℤ) else 0 := by
  rfl

/-- The $j$-th integer column vector $(-a_j, 0, \dots, b, \dots, 0)^\top \in \mathbb{Z}^{d+1}$
of $H$. -/
def coneColumnsZ {d : ℕ} (a : Fin d → ℕ) (b : ℕ) (j : Fin d) : Fin (d + 1) → ℤ :=
  fun i ↦ coneGeneratorMatrix a b i j

@[simp, grind =]
theorem coneColumnsZ_apply {d : ℕ} (a : Fin d → ℕ) (b : ℕ) (j : Fin d) (i : Fin (d + 1)) :
    coneColumnsZ a b j i = coneGeneratorMatrix a b i j := by
  rfl

/-- The $j$-th real column vector $(-a_j, 0, \dots, b, \dots, 0)^\top \in \mathbb{R}^{d+1}$
of $H$. -/
def coneColumnsR {d : ℕ} (a : Fin d → ℕ) (b : ℕ) (j : Fin d) : Fin (d + 1) → ℝ :=
  fun i ↦ (coneGeneratorMatrix a b i j : ℝ)

@[simp, grind =]
theorem coneColumnsR_apply {d : ℕ} (a : Fin d → ℕ) (b : ℕ) (j : Fin d) (i : Fin (d + 1)) :
    coneColumnsR a b j i = (coneGeneratorMatrix a b i j : ℝ) := by
  rfl

/-- For `b ≥ 1`, the `d` column vectors `coneColumnsR a b` of $H$ are $\mathbb{R}$-linearly
independent in $\mathbb{R}^{d+1}$. -/
theorem linearIndependent_coneColumnsR {d : ℕ} (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b) :
    LinearIndependent ℝ (coneColumnsR a b) := by
  have hbR : (b : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [Fintype.linearIndependent_iff]
  intro c hc j
  have hj := congrFun hc j.succ
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coneColumnsR_apply,
    coneGeneratorMatrix_succ, Int.cast_ite, Int.cast_natCast, Int.cast_zero, mul_ite, mul_zero,
    Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, Pi.zero_apply] at hj
  exact (mul_eq_zero.mp hj).resolve_right hbR

/-- The pointed recession cone $\mathrm{cone}(H) = \mathrm{PointedCone.hull}\,\mathbb{R}
(\mathrm{range}(\mathrm{coneColumnsR}\,a\,b)) \subseteq \mathbb{R}^{d+1}$ spanned by the columns of
$H$. -/
noncomputable def coneRecession {d : ℕ} (a : Fin d → ℕ) (b : ℕ) :
    PointedCone ℝ (Fin (d + 1) → ℝ) :=
  PointedCone.hull ℝ (Set.range (coneColumnsR a b))

/-- Definitional unfolding of `coneRecession`. -/
theorem coneRecession_def {d : ℕ} (a : Fin d → ℕ) (b : ℕ) :
    coneRecession a b = PointedCone.hull ℝ (Set.range (coneColumnsR a b)) := by
  rfl

/-- Coordinate characterization of membership in `coneRecession a b`. -/
theorem mem_coneRecession_iff {d : ℕ} (a : Fin d → ℕ) (b : ℕ) (y : Fin (d + 1) → ℝ) :
    y ∈ coneRecession a b ↔
      ∃ μ : Fin d → ℝ, (∀ j, 0 ≤ μ j) ∧
        ∀ i : Fin (d + 1), y i = ∑ j : Fin d, (coneGeneratorMatrix a b i j : ℝ) * μ j := by
  have hrange : Set.range (coneColumnsR a b) = coneColumnsR a b '' (Set.univ : Set (Fin d)) := by
    simp
  rw [coneRecession_def, hrange, PointedCone.mem_hull_image_iff_linearCombination]
  constructor
  · rintro ⟨c, _, hc0, rfl⟩
    refine ⟨fun j ↦ c j, hc0, fun i ↦ ?_⟩
    have hlin : Finsupp.linearCombination ℝ (coneColumnsR a b) c =
        ∑ j : Fin d, c j • coneColumnsR a b j := by
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype c _ (fun _ ↦ zero_smul ℝ _)
    rw [hlin]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coneColumnsR_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _
  · rintro ⟨μ, hμ0, hy⟩
    let c : Fin d →₀ ℝ := Finsupp.equivFunOnFinite.symm μ
    refine ⟨c, by simp, fun j ↦ hμ0 j, ?_⟩
    ext i
    have hlin : Finsupp.linearCombination ℝ (coneColumnsR a b) c =
        ∑ j : Fin d, c j • coneColumnsR a b j := by
      rw [Finsupp.linearCombination_apply]
      exact Finsupp.sum_fintype c _ (fun _ ↦ zero_smul ℝ _)
    rw [hlin, hy i]
    simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, coneColumnsR_apply, c,
      Finsupp.equivFunOnFinite_symm_apply_apply]
    exact Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- For `b ≥ 1`, `coneRecession a b` is a simplicial pointed cone (`PointedCone.IsSimplicial`). -/
theorem isSimplicial_coneRecession {d : ℕ} (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b) :
    (coneRecession a b).IsSimplicial :=
  ⟨Set.range (coneColumnsR a b), Set.finite_range _,
    (linearIndepOn_id_range_iff (linearIndependent_coneColumnsR a hb).injective).2
      (linearIndependent_coneColumnsR a hb),
    (coneRecession_def a b).symm⟩

/-- For `b ≥ 1`, `coneRecession a b` is a lattice-rational, salient, simplicial toric cone
(`TauCeti.Toric.IsSimplicialCone`) with respect to the standard lattice
$\mathbb{Z}^{d+1} \hookrightarrow \mathbb{R}^{d+1}$. -/
theorem isSimplicialCone_coneRecession {d : ℕ} (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b) :
    TauCeti.Toric.IsSimplicialCone ((Int.castAddHom ℝ).compLeft (Fin (d + 1)))
      (coneRecession a b) := by
  have hrat : TauCeti.Toric.IsLatticeRational
      ((Int.castAddHom ℝ).compLeft (Fin (d + 1))) (coneRecession a b) := by
    classical
    refine TauCeti.Toric.isLatticeRational_iff.2 ⟨Finset.univ.image (coneColumnsZ a b), ?_⟩
    have hcol : ∀ j : Fin d,
        (Int.castAddHom ℝ).compLeft (Fin (d + 1)) (coneColumnsZ a b j) = coneColumnsR a b j := by
      intro j; ext i; simp [AddMonoidHom.compLeft, coneColumnsZ, coneColumnsR]
    rw [coneRecession_def]
    congr 1
    ext x
    simp only [Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_image, Set.mem_range]
    constructor
    · rintro ⟨j, rfl⟩
      exact ⟨coneColumnsZ a b j, ⟨j, rfl⟩, hcol j⟩
    · rintro ⟨_, ⟨j, rfl⟩, rfl⟩
      exact ⟨j, (hcol j).symm⟩
  have hsal : ((coneRecession a b : PointedCone ℝ (Fin (d + 1) → ℝ)) :
      ConvexCone ℝ (Fin (d + 1) → ℝ)).Salient :=
    coneRecession_def a b ▸ PointedCone.salient_hull_range (linearIndependent_coneColumnsR a hb)
  exact ⟨⟨hrat, hsal⟩, isSimplicial_coneRecession a hb⟩

/-- The vertex simplicial cone $P = v + \mathrm{coneRecession}(a, b) = \{v + H \mu \mid \mu \in
\mathbb{R}_{\ge 0}^d\} \subseteq \mathbb{R}^{d+1}$, defined by translating the canonical pointed
simplicial cone `coneRecession a b` by `coneVertex d n b`. -/
noncomputable def vertexSimplicialCone {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) :
    Set (Fin (d + 1) → ℝ) :=
  coneVertex d n b +ᵥ (coneRecession a b : Set (Fin (d + 1) → ℝ))

/-- Definitional unfolding of `vertexSimplicialCone`. -/
theorem vertexSimplicialCone_def {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) :
    vertexSimplicialCone n a b =
      coneVertex d n b +ᵥ (coneRecession a b : Set (Fin (d + 1) → ℝ)) := by
  rfl

/-- Coordinate characterization of `vertexSimplicialCone n a b`. -/
theorem mem_vertexSimplicialCone_iff {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ)
    (x : Fin (d + 1) → ℝ) :
    x ∈ vertexSimplicialCone n a b ↔
      ∃ μ : Fin d → ℝ, (∀ j, 0 ≤ μ j) ∧
        ∀ i : Fin (d + 1),
          x i = coneVertex d n b i + ∑ j : Fin d, (coneGeneratorMatrix a b i j : ℝ) * μ j := by
  rw [vertexSimplicialCone_def, Set.mem_vadd_set]
  constructor
  · rintro ⟨y, hy, rfl⟩
    obtain ⟨μ, hμ0, hy_eq⟩ := (mem_coneRecession_iff a b y).mp hy
    exact ⟨μ, hμ0, fun i ↦ by simp [vadd_eq_add, hy_eq i]⟩
  · rintro ⟨μ, hμ0, hx⟩
    refine ⟨x - coneVertex d n b, (mem_coneRecession_iff a b _).mpr ⟨μ, hμ0, fun i ↦ ?_⟩, ?_⟩
    · simp [hx i]
    · ext i; simp [vadd_eq_add]

/-- Matrix-vector characterization: `x ∈ vertexSimplicialCone n a b` iff `x = v + H *ᵥ μ` for
some `μ : Fin d → ℝ` with `μ j ≥ 0` for all `j`. -/
theorem mem_vertexSimplicialCone_mulVec_iff {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ)
    (x : Fin (d + 1) → ℝ) :
    x ∈ vertexSimplicialCone n a b ↔
      ∃ μ : Fin d → ℝ, (∀ j, 0 ≤ μ j) ∧
        x = coneVertex d n b + ((coneGeneratorMatrix a b).map Int.cast) *ᵥ μ := by
  simp only [mem_vertexSimplicialCone_iff, funext_iff, Pi.add_apply, Matrix.mulVec, dotProduct,
    Matrix.map_apply]

/-- Exact arithmetic characterization of $P \cap \mathbb{Z}^{d+1}$: for $b \ge 1$ and $n \in
\mathbb{Z}$, an integer vector $\alpha \in \mathbb{Z}^{d+1}$ lies in `vertexSimplicialCone n a b`
if and only if $\alpha_{j+1} \ge 0$ for all $j \in \mathrm{Fin}\,d$ and
$b \alpha_0 + \sum_{j=0}^{d-1} a_j \alpha_{j+1} = -n$. -/
theorem mem_vertexSimplicialCone_int_iff {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (α : Fin (d + 1) → ℤ) :
    (fun i ↦ (α i : ℝ)) ∈ vertexSimplicialCone n a b ↔
      (∀ j : Fin d, 0 ≤ α j.succ) ∧
        (b : ℤ) * α 0 + ∑ j : Fin d, (a j : ℤ) * α j.succ = -n := by
  have hbR : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr (by omega)
  have hbR_ne : (b : ℝ) ≠ 0 := hbR.ne'
  rw [mem_vertexSimplicialCone_iff]
  constructor
  · rintro ⟨μ, hμ0, hμeq⟩
    have hsucc : ∀ j : Fin d, (α j.succ : ℝ) = (b : ℝ) * μ j := fun j ↦ by
      have h := hμeq j.succ
      simp only [coneVertex_succ, zero_add, coneGeneratorMatrix_succ, Int.cast_ite,
        Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
        ↓reduceIte] at h
      exact h
    refine ⟨fun j ↦ ?_, ?_⟩
    · have hnonneg : (0 : ℝ) ≤ (α j.succ : ℝ) := by
        rw [hsucc j]; exact mul_nonneg hbR.le (hμ0 j)
      exact_mod_cast hnonneg
    · have h0 := hμeq 0
      simp only [coneVertex_zero, coneGeneratorMatrix_zero, Int.cast_neg, Int.cast_natCast] at h0
      have hR : (b : ℝ) * (α 0 : ℝ) + ∑ j : Fin d, (a j : ℝ) * (α j.succ : ℝ) = -(n : ℝ) := by
        have hmul : (b : ℝ) * (α 0 : ℝ) =
            -(n : ℝ) + ∑ j : Fin d, -((a j : ℝ) * ((b : ℝ) * μ j)) := by
          rw [h0, mul_add, mul_div_cancel₀ _ hbR_ne, Finset.mul_sum]
          congr 1
          refine Finset.sum_congr rfl fun j _ ↦ by ring
        have hsum : ∑ j : Fin d, (a j : ℝ) * (α j.succ : ℝ) =
            ∑ j : Fin d, (a j : ℝ) * ((b : ℝ) * μ j) :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hsucc j]
        rw [hmul, hsum, add_assoc, ← Finset.sum_add_distrib]
        simp
      exact_mod_cast hR
  · rintro ⟨hαpos, heq⟩
    refine ⟨fun j ↦ (α j.succ : ℝ) / (b : ℝ), fun j ↦ ?_, fun i ↦ ?_⟩
    · have : (0 : ℝ) ≤ (α j.succ : ℝ) := by exact_mod_cast hαpos j
      exact div_nonneg this hbR.le
    · refine Fin.cases ?_ ?_ i
      · simp only [coneVertex_zero, coneGeneratorMatrix_zero, Int.cast_neg, Int.cast_natCast]
        have hR : (b : ℝ) * (α 0 : ℝ) + ∑ j : Fin d, (a j : ℝ) * (α j.succ : ℝ) = -(n : ℝ) := by
          exact_mod_cast heq
        have hsum : ∑ j : Fin d, -(a j : ℝ) * ((α j.succ : ℝ) / (b : ℝ)) =
            -(∑ j : Fin d, (a j : ℝ) * (α j.succ : ℝ)) / (b : ℝ) := by
          rw [neg_div, div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ ↦ by rw [div_eq_mul_inv]; ring
        rw [hsum]
        field_simp [hbR_ne]
        linarith
      · intro j
        simp only [coneVertex_succ, zero_add, coneGeneratorMatrix_succ, Int.cast_ite,
          Int.cast_natCast, Int.cast_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
          ↓reduceIte]
        rw [mul_div_cancel₀ _ hbR_ne]

/-- The set of integer lattice points `P ∩ ℤ^{d+1}` of the vertex simplicial cone. -/
def coneLatticePoints {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) : Set (Fin (d + 1) → ℤ) :=
  {α | (fun i ↦ (α i : ℝ)) ∈ vertexSimplicialCone n a b}

/-- Definitional unfolding of `coneLatticePoints`. -/
theorem coneLatticePoints_def {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) :
    coneLatticePoints n a b = {α | (fun i ↦ (α i : ℝ)) ∈ vertexSimplicialCone n a b} := by
  rfl

/-- Characterization of integer lattice points in `coneLatticePoints n a b`. -/
theorem mem_coneLatticePoints_iff {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (α : Fin (d + 1) → ℤ) :
    α ∈ coneLatticePoints n a b ↔
      (∀ j : Fin d, 0 ≤ α j.succ) ∧
        (b : ℤ) * α 0 + ∑ j : Fin d, (a j : ℤ) * α j.succ = -n :=
  mem_vertexSimplicialCone_int_iff n a hb α

/-- Equivalence between `coneLatticePoints n a b` and the subtype of tuples `m : Fin d → ℕ`
satisfying `(b : ℤ) ∣ n + ∑ j, (a j : ℤ) * (m j : ℤ)`, valid for all `n : ℤ` and `b ≥ 1`. -/
def coneLatticePointsEquiv {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b) :
    coneLatticePoints n a b ≃
      {m : Fin d → ℕ // (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ)} where
  toFun α :=
    ⟨fun j ↦ (α.1 j.succ).toNat, by
      obtain ⟨hpos, heq⟩ := (mem_coneLatticePoints_iff n a hb α.1).mp α.2
      have hcast : ∀ j : Fin d, ((α.1 j.succ).toNat : ℤ) = α.1 j.succ :=
        fun j ↦ Int.toNat_of_nonneg (hpos j)
      refine ⟨-α.1 0, ?_⟩
      have hsum : ∑ j : Fin d, (a j : ℤ) * ((α.1 j.succ).toNat : ℤ) =
          ∑ j : Fin d, (a j : ℤ) * α.1 j.succ :=
        Finset.sum_congr rfl fun j _ ↦ by rw [hcast j]
      rw [hsum]
      linarith⟩
  invFun m :=
    ⟨Fin.cases (-((n + ∑ j : Fin d, (a j : ℤ) * (m.1 j : ℤ)) / (b : ℤ))) (fun j ↦ (m.1 j : ℤ)), by
      rw [mem_coneLatticePoints_iff n a hb]
      refine ⟨fun j ↦ Int.natCast_nonneg (m.1 j), ?_⟩
      simp only [Fin.cases_zero, Fin.cases_succ]
      have hmulZ : (b : ℤ) * ((n + ∑ j : Fin d, (a j : ℤ) * (m.1 j : ℤ)) / (b : ℤ)) =
          n + ∑ j : Fin d, (a j : ℤ) * (m.1 j : ℤ) :=
        Int.mul_ediv_cancel' m.2
      linarith⟩
  left_inv α := by
    have hbZ_ne : (b : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    obtain ⟨hpos, heq⟩ := (mem_coneLatticePoints_iff n a hb α.1).mp α.2
    ext i
    refine Fin.cases ?_ ?_ i
    · simp only [Fin.cases_zero]
      have hcast : ∀ j : Fin d, ((α.1 j.succ).toNat : ℤ) = α.1 j.succ :=
        fun j ↦ Int.toNat_of_nonneg (hpos j)
      have hz : n + ∑ j : Fin d, (a j : ℤ) * ((α.1 j.succ).toNat : ℤ) = (b : ℤ) * (-α.1 0) := by
        have hsum : ∑ j : Fin d, (a j : ℤ) * ((α.1 j.succ).toNat : ℤ) =
            ∑ j : Fin d, (a j : ℤ) * α.1 j.succ :=
          Finset.sum_congr rfl fun j _ ↦ by rw [hcast j]
        rw [hsum]; linarith
      rw [hz, Int.mul_ediv_cancel_left (-α.1 0) hbZ_ne, neg_neg]
    · intro j
      simp only [Fin.cases_succ]
      exact Int.toNat_of_nonneg (hpos j)
  right_inv m := by
    ext j
    simp

@[simp, grind =]
theorem coneLatticePointsEquiv_apply {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    (α : coneLatticePoints n a b) (j : Fin d) :
    (coneLatticePointsEquiv n a hb α).1 j = (α.1 j.succ).toNat := by
  rfl

@[simp, grind =]
theorem coneLatticePointsEquiv_symm_apply_zero {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ}
    (hb : 1 ≤ b)
    (m : {m : Fin d → ℕ // (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ)}) :
    ((coneLatticePointsEquiv n a hb).symm m).1 0 =
      -((n + ∑ j : Fin d, (a j : ℤ) * (m.1 j : ℤ)) / (b : ℤ)) := by
  rfl

@[simp, grind =]
theorem coneLatticePointsEquiv_symm_apply_succ {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ}
    (hb : 1 ≤ b)
    (m : {m : Fin d → ℕ // (b : ℤ) ∣ n + ∑ j : Fin d, (a j : ℤ) * (m j : ℤ)}) (j : Fin d) :
    ((coneLatticePointsEquiv n a hb).symm m).1 j.succ = (m.1 j : ℤ) := by
  rfl

end SimplicialCone

/-! ### 2. The slack-variable constant term $\widetilde{Q}_z$ and root-of-unity formula -/

section SlackVariableCT

/-- Given a nonzero complex number `z₀ ≠ 0` and `b ≥ 1`, pick a canonical `b`-th root of `z₀⁻¹`,
namely `exp (-(log z₀) / b)`. Its `b`-th power equals `z₀⁻¹`. -/
noncomputable def invRootOf (b : ℕ) (z₀ : ℂ) : ℂ :=
  Complex.exp (-(Complex.log z₀) / (b : ℂ))

/-- Definitional unfolding of `invRootOf`. -/
theorem invRootOf_def (b : ℕ) (z₀ : ℂ) :
    invRootOf b z₀ = Complex.exp (-(Complex.log z₀) / (b : ℂ)) := by
  rfl

/-- For `b ≥ 1` and `z₀ ≠ 0`, `(invRootOf b z₀) ^ b = z₀⁻¹`. -/
theorem invRootOf_pow {b : ℕ} (hb : 1 ≤ b) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    (invRootOf b z₀) ^ b = z₀⁻¹ := by
  have hbC : (b : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [invRootOf_def, ← Complex.exp_nat_mul, mul_div_cancel₀ _ hbC, Complex.exp_neg,
    Complex.exp_log hz₀]

/-- `invRootOf b z₀` is always nonzero. -/
theorem invRootOf_ne_zero (b : ℕ) (z₀ : ℂ) : invRootOf b z₀ ≠ 0 :=
  Complex.exp_ne_zero _

/-- Norm identity `‖invRootOf b z₀‖ ^ b = ‖z₀‖⁻¹` for `b ≥ 1` and `z₀ ≠ 0`. -/
theorem norm_invRootOf_pow {b : ℕ} (hb : 1 ≤ b) {z₀ : ℂ} (hz₀ : z₀ ≠ 0) :
    ‖invRootOf b z₀‖ ^ b = ‖z₀‖⁻¹ := by
  rw [← norm_pow, invRootOf_pow hb hz₀, norm_inv]

@[simp, grind =]
theorem invRootOf_one (b : ℕ) : invRootOf b 1 = 1 := by
  simp [invRootOf_def]

/-- The finite set of all `b` roots of `1 - z₀ λ^b = 0` in `ℂˣ`, namely
`{ξ_b^k * invRootOf b z₀ | 0 ≤ k < b}`. -/
noncomputable def slackRootsFinset (b : ℕ) (z₀ : ℂ) : Finset ℂ :=
  (Finset.range b).image fun k ↦ (rootOfUnity b) ^ k * invRootOf b z₀

/-- Definitional unfolding of `slackRootsFinset`. -/
theorem slackRootsFinset_def (b : ℕ) (z₀ : ℂ) :
    slackRootsFinset b z₀ =
      (Finset.range b).image fun k ↦ (rootOfUnity b) ^ k * invRootOf b z₀ := by
  rfl

@[simp, grind =]
theorem mem_slackRootsFinset_iff {b : ℕ} {z₀ w : ℂ} :
    w ∈ slackRootsFinset b z₀ ↔ ∃ k < b, (rootOfUnity b) ^ k * invRootOf b z₀ = w := by
  simp [slackRootsFinset_def]

/-- Every element of `slackRootsFinset b z₀` is nonzero. -/
theorem slackRootsFinset_ne_zero {b : ℕ} {z₀ : ℂ} : ∀ r ∈ slackRootsFinset b z₀, r ≠ 0 := by
  intro r hr
  obtain ⟨k, _, rfl⟩ := mem_slackRootsFinset_iff.mp hr
  exact mul_ne_zero (pow_ne_zero k (rootOfUnity_ne_zero b)) (invRootOf_ne_zero b z₀)

@[simp, grind =]
theorem slackRootsFinset_one (b : ℕ) : slackRootsFinset b 1 = rootsOfUnityFinset b := by
  ext w
  simp

/-- The slack-variable constant term
$$\widetilde{Q}_z(z_0, z_1, \dots, z_d) =
  \mathrm{CT}_\lambda \frac{\lambda^n}{\underline{(1 - \lambda^b z_0)}
    \prod_{j=1}^d (1 - \lambda^{a_j} z_j)},$$
defined for any integer `n : ℤ` via `underlineConstTerm` at the `b` roots of `1 - z₀ λ^b`. -/
noncomputable def slackCT {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) (z₀ : ℂ) (z : Fin d → ℂ) : ℂ :=
  underlineConstTerm (slackRootsFinset b z₀) slackRootsFinset_ne_zero
    (paramIntegrand n a z / (1 - RatFunc.C z₀ * (RatFunc.X : RatFunc ℂ) ^ b))

/-- Definitional unfolding of `slackCT`. -/
theorem slackCT_def {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) (z₀ : ℂ) (z : Fin d → ℂ) :
    slackCT n a b z₀ z =
      underlineConstTerm (slackRootsFinset b z₀) slackRootsFinset_ne_zero
        (paramIntegrand n a z / (1 - RatFunc.C z₀ * (RatFunc.X : RatFunc ℂ) ^ b)) := by
  rfl

/-- Specializing the slack variable at `z₀ = 1` recovers `paramFourierDedekindCT` (`Q_z`). -/
@[simp, grind =]
theorem slackCT_one_eq_paramCT {d : ℕ} (n : ℤ) (a : Fin d → ℕ) (b : ℕ) (z : Fin d → ℂ) :
    slackCT n a b 1 z = paramFourierDedekindCT n a b z := by
  rw [slackCT_def, paramFourierDedekindCT_def, cyclotomicUnderlineCT_def, map_one, one_mul]
  have hS : slackRootsFinset b 1 = rootsOfUnityFinset b := slackRootsFinset_one b
  simp only [underlineConstTerm_def]
  let g : ℂ → ℂ := fun r ↦
    if hr : r ≠ 0 then
      RatFunc.polarConstTerm r hr (paramIntegrand n a z / (1 - (RatFunc.X : RatFunc ℂ) ^ b))
    else 0
  have h1 : ∑ r ∈ (slackRootsFinset b 1).attach,
        RatFunc.polarConstTerm r.1 (slackRootsFinset_ne_zero r.1 r.2)
          (paramIntegrand n a z / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) =
      ∑ r ∈ slackRootsFinset b 1, g r := by
    rw [← Finset.sum_attach (slackRootsFinset b 1) g]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, slackRootsFinset_ne_zero r.1 r.2]
  have h2 : ∑ r ∈ (rootsOfUnityFinset b).attach,
        RatFunc.polarConstTerm r.1 (rootsOfUnityFinset_ne_zero r.1 r.2)
          (paramIntegrand n a z / (1 - (RatFunc.X : RatFunc ℂ) ^ b)) =
      ∑ r ∈ rootsOfUnityFinset b, g r := by
    rw [← Finset.sum_attach (rootsOfUnityFinset b) g]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, rootsOfUnityFinset_ne_zero r.1 r.2]
  rw [h1, h2, hS]

/-- Root-of-unity average formula for the slack-variable constant term $\widetilde{Q}_z$:
for $b \ge 1$, $n \in \mathbb{Z}$, $z_0 \ne 0$, and $z \in \mathbb{C}^d$ such that
$1 - z_j (\xi_b^k w_0)^{a_j} \ne 0$ for all $j$ and $0 \le k < b$
(where $w_0 = \mathrm{invRootOf}\,b\,z_0$ satisfies $w_0^b = z_0^{-1}$),
$$\widetilde{Q}_z(z_0, z) = \frac{1}{b} \sum_{k=0}^{b-1}
  \frac{(\xi_b^k w_0)^n}{\prod_{j=1}^d \bigl(1 - z_j (\xi_b^k w_0)^{a_j}\bigr)}.$$ -/
theorem slackCT_eq_avg_rootOfUnity {d : ℕ} (n : ℤ) (a : Fin d → ℕ) {b : ℕ} (hb : 1 ≤ b)
    {z₀ : ℂ} (hz₀ : z₀ ≠ 0) (z : Fin d → ℂ)
    (hz : ∀ j : Fin d, ∀ k < b,
      1 - z j * ((rootOfUnity b) ^ k * invRootOf b z₀) ^ a j ≠ 0) :
    slackCT n a b z₀ z =
      ((b : ℂ)⁻¹) * ∑ k ∈ Finset.range b,
        ((rootOfUnity b) ^ k * invRootOf b z₀) ^ n /
          ∏ j : Fin d, (1 - z j * ((rootOfUnity b) ^ k * invRootOf b z₀) ^ a j) := by
  have hb0 : b ≠ 0 := by omega
  have hprim := isPrimitiveRoot_rootOfUnity hb0
  set w₀ : ℂ := invRootOf b z₀
  have hw₀_ne : w₀ ≠ 0 := invRootOf_ne_zero b z₀
  have hw₀_pow : w₀ ^ b = z₀⁻¹ := invRootOf_pow hb hz₀
  have hfac : (1 - Polynomial.C z₀ * Polynomial.X ^ b : ℂ[X]) =
      ∏ k ∈ Finset.range b, (1 - Polynomial.C ((rootOfUnity b) ^ k * w₀⁻¹) * Polynomial.X) := by
    have h1 := PaperLib.IsPrimitiveRoot.one_sub_X_pow_eq_prod hb hprim
    have hcomp := congrArg (fun p : ℂ[X] ↦ p.comp (Polynomial.C w₀⁻¹ * Polynomial.X)) h1
    simp only [Polynomial.sub_comp, Polynomial.one_comp, Polynomial.pow_comp, Polynomial.X_comp,
      Polynomial.prod_comp, Polynomial.mul_comp, Polynomial.C_comp, mul_pow, ← Polynomial.C_pow,
      inv_pow, hw₀_pow, inv_inv, ← mul_assoc, ← Polynomial.C_mul] at hcomp
    exact hcomp
  let P : ℂ[X] := Polynomial.X ^ n.toNat
  let Q : ℂ[X] :=
    Polynomial.X ^ (-n).toNat * ∏ j : Fin d, (1 - Polynomial.C (z j) * Polynomial.X ^ a j)
  have hF_eq : paramIntegrand n a z =
      algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) Q :=
    paramIntegrand_eq_div_poly n a z
  have hterm : ∀ k < b,
      RatFunc.polarConstTerm ((rootOfUnity b) ^ k * w₀)
        (mul_ne_zero (pow_ne_zero k (rootOfUnity_ne_zero b)) hw₀_ne)
        (paramIntegrand n a z / (1 - RatFunc.C z₀ * (RatFunc.X : RatFunc ℂ) ^ b)) =
      ((b : ℂ)⁻¹) * (((rootOfUnity b) ^ k * w₀) ^ n /
        ∏ j : Fin d, (1 - z j * ((rootOfUnity b) ^ k * w₀) ^ a j)) := by
    intro k hk
    set rk : ℂ := (rootOfUnity b) ^ k * w₀
    have hrk_ne : rk ≠ 0 := mul_ne_zero (pow_ne_zero k (rootOfUnity_ne_zero b)) hw₀_ne
    have hrk_pow : rk ^ b = z₀⁻¹ := by
      rw [mul_pow, ← pow_mul, mul_comm k b, pow_mul, rootOfUnity_pow_self hb0, one_pow, one_mul,
        hw₀_pow]
    have hinv_idx : ∃ m < b, (rootOfUnity b) ^ m * w₀⁻¹ = rk⁻¹ := by
      by_cases hk0 : k = 0
      · subst hk0; exact ⟨0, by omega, by simp [rk]⟩
      · refine ⟨b - k, by omega, ?_⟩
        refine eq_inv_of_mul_eq_one_left ?_
        calc (rootOfUnity b) ^ (b - k) * w₀⁻¹ * rk
            = ((rootOfUnity b) ^ (b - k) * (rootOfUnity b) ^ k) * (w₀⁻¹ * w₀) := by
                simp only [rk]; ring
          _ = 1 := by
                rw [← pow_add, Nat.sub_add_cancel hk.le, rootOfUnity_pow_self hb0,
                  inv_mul_cancel₀ hw₀_ne, mul_one]
    obtain ⟨m, hm, hm_eq⟩ := hinv_idx
    let G : ℂ[X] := ∏ i ∈ (Finset.range b).erase m,
      (1 - Polynomial.C ((rootOfUnity b) ^ i * w₀⁻¹) * Polynomial.X)
    have h1_sub : (1 - Polynomial.C z₀ * Polynomial.X ^ b : ℂ[X]) =
        (1 - Polynomial.C rk⁻¹ * Polynomial.X) * G := by
      rw [hfac, ← hm_eq, ← Finset.mul_prod_erase (Finset.range b) _ (Finset.mem_range.mpr hm)]
    have hG_eval : G.eval rk = (b : ℂ) := by
      have hderiv := congrArg (fun p : ℂ[X] ↦ (Polynomial.derivative p).eval rk) h1_sub
      have hmul_inv : rk⁻¹ * rk = 1 := inv_mul_cancel₀ hrk_ne
      have hpow_pred : z₀ * rk ^ (b - 1) = rk⁻¹ := by
        have h1 : z₀ * rk ^ b = 1 := by rw [hrk_pow, mul_inv_cancel₀ hz₀]
        refine eq_inv_of_mul_eq_one_left ?_
        rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hb, h1]
      simp only [Polynomial.derivative_sub, Polynomial.derivative_one, Polynomial.derivative_X_pow,
        Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
        Polynomial.eval_X, Polynomial.eval_pow, Polynomial.eval_one, Polynomial.eval_neg,
        hmul_inv, sub_self, zero_mul, zero_sub, add_zero, zero_add, mul_one] at hderiv
      have hlhs : -(z₀ * ((b : ℂ) * rk ^ (b - 1))) = -(rk⁻¹ * (b : ℂ)) := by
        rw [← hpow_pred]; ring
      rw [hlhs] at hderiv
      exact mul_left_cancel₀ (neg_ne_zero.mpr (inv_ne_zero hrk_ne))
        (by linear_combination -hderiv)
    have hQ_eval : Q.eval rk = rk ^ (-n).toNat * ∏ j : Fin d, (1 - z j * rk ^ a j) := by
      simp [Q, Polynomial.eval_prod]
    have hQ_ne : Q.eval rk ≠ 0 := by
      rw [hQ_eval]
      exact mul_ne_zero (pow_ne_zero _ hrk_ne)
        (Finset.prod_ne_zero_iff.mpr fun j _ ↦ hz j k hk)
    have hG_ne : G.eval rk ≠ 0 := by rw [hG_eval]; exact Nat.cast_ne_zero.mpr hb0
    have hQG_ne : (Q * G).eval rk ≠ 0 := by
      rw [Polynomial.eval_mul]; exact mul_ne_zero hQ_ne hG_ne
    have hrew : paramIntegrand n a z / (1 - RatFunc.C z₀ * (RatFunc.X : RatFunc ℂ) ^ b) =
        (algebraMap ℂ[X] (RatFunc ℂ) P / algebraMap ℂ[X] (RatFunc ℂ) (Q * G)) /
          (1 - RatFunc.C rk⁻¹ * RatFunc.X) := by
      have hfac_rat : (1 - RatFunc.C z₀ * (RatFunc.X : RatFunc ℂ) ^ b) =
          (1 - RatFunc.C rk⁻¹ * RatFunc.X) * algebraMap ℂ[X] (RatFunc ℂ) G := by
        have hmap := congrArg (algebraMap ℂ[X] (RatFunc ℂ)) h1_sub
        simpa [RatFunc.algebraMap_C, RatFunc.algebraMap_X] using hmap
      rw [hF_eq, hfac_rat, (algebraMap ℂ[X] (RatFunc ℂ)).map_mul Q G, div_div, div_div]
      congr 1
      ring
    have hrk_zpow : rk ^ n.toNat / rk ^ (-n).toNat = rk ^ n := by
      rcases le_or_gt 0 n with hn | hn
      · have hneg : (-n).toNat = 0 := Int.toNat_of_nonpos (by omega)
        rw [hneg, pow_zero, div_one, ← zpow_natCast, Int.toNat_of_nonneg hn]
      · have hpos : n.toNat = 0 := Int.toNat_of_nonpos hn.le
        have hneg : ((-n).toNat : ℤ) = -n := Int.toNat_of_nonneg (by omega)
        rw [hpos, pow_zero, one_div, ← zpow_natCast, hneg, zpow_neg, inv_inv]
    rw [hrew, RatFunc.polarConstTerm_div_one_sub hrk_ne P hQG_ne, Polynomial.eval_mul, hG_eval,
      hQ_eval]
    simp only [P, Polynomial.eval_pow, Polynomial.eval_X]
    calc rk ^ n.toNat / (rk ^ (-n).toNat * (∏ j : Fin d, (1 - z j * rk ^ a j)) * (b : ℂ))
        = (b : ℂ)⁻¹ * ((rk ^ n.toNat / rk ^ (-n).toNat) /
            ∏ j : Fin d, (1 - z j * rk ^ a j)) := by ring
      _ = (b : ℂ)⁻¹ * (rk ^ n / ∏ j : Fin d, (1 - z j * rk ^ a j)) := by rw [hrk_zpow]
  rw [slackCT_def, underlineConstTerm_def]
  let g : ℂ → ℂ := fun r ↦
    if hr : r ≠ 0 then
      RatFunc.polarConstTerm r hr
        (paramIntegrand n a z / (1 - RatFunc.C z₀ * (RatFunc.X : RatFunc ℂ) ^ b))
    else 0
  have h1 : ∑ r ∈ (slackRootsFinset b z₀).attach,
        RatFunc.polarConstTerm r.1 (slackRootsFinset_ne_zero r.1 r.2)
          (paramIntegrand n a z / (1 - RatFunc.C z₀ * (RatFunc.X : RatFunc ℂ) ^ b)) =
      ∑ r ∈ slackRootsFinset b z₀, g r := by
    rw [← Finset.sum_attach (slackRootsFinset b z₀) g]
    exact Finset.sum_congr rfl fun r _ ↦ by simp [g, slackRootsFinset_ne_zero r.1 r.2]
  have hinj : Set.InjOn (fun k : ℕ ↦ (rootOfUnity b) ^ k * w₀) (Finset.range b : Set ℕ) := by
    intro k₁ hk₁ k₂ hk₂ heq
    exact injOn_rootOfUnity_pow hb0 hk₁ hk₂ (mul_right_cancel₀ hw₀_ne heq)
  rw [h1, slackRootsFinset_def, Finset.sum_image hinj, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k hk ↦ ?_
  have hkb := Finset.mem_range.mp hk
  have hr_ne : (rootOfUnity b) ^ k * w₀ ≠ 0 :=
    mul_ne_zero (pow_ne_zero k (rootOfUnity_ne_zero b)) hw₀_ne
  simp only [g, dite_eq_left hr_ne]
  exact hterm k hkb

end SlackVariableCT

end Papers.arxiv_2303_01185
