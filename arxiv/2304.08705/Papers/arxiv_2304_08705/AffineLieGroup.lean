module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thiago Cavalheiro, Alexandre Santana, João
   Cossich, "The chain control set of discrete-time linear system on the affine two-dimensional
   Lie group", arXiv:2304.08705 (v1), https://arxiv.org/abs/2304.08705. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SemidirectProduct.AffineSemidirect
public import PaperLib.Topology.LocallyCompactGroupLie.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Algebra.Order.Positive.Field
public import Mathlib.Analysis.InnerProductSpace.PiL2

/-!
# Connected Two-Dimensional Affine Lie Group $\mathrm{Aff}(2,\mathbb{R})_+$

This module formalizes the connected two-dimensional real affine Lie group
$\mathrm{Aff}(2,\mathbb{R})_+ \cong \mathbb{R}_+ \times \mathbb{R}$ as a dedicated structure
`AffTwoPos` (avoiding typeclass diamonds with `PosReal × ℝ`), equipped with:
- its non-abelian group structure $(x_1, y_1) \cdot (x_2, y_2) = (x_1 x_2, y_1 x_2 + y_2)$,
- its true Euclidean $L^2$ metric induced by $(x, y) \mapsto (x, y) \in \mathbb{R}^2$ and the
  canonical homeomorphism `AffTwoPos ≃ₜ PosReal × ℝ`,
- its topological group and path-connectedness instances,
- its global single-chart $2$-dimensional smooth real Lie group structure `LieGroup (𝓡 2) ∞` and
  `TopologicalGroup.IsFiniteDimRealLieGroup AffTwoPos`, and
- canonical group and topological-group isomorphisms with `AffineSemidirectGroup PosReal ℝ` and
  `TauCeti.PosRealAffine`.

All results are proved under standard Lean axioms.
-/

open Filter Set TopologicalSpace
open scoped ContDiff Manifold Topology

public section

namespace TauCeti

/-- The orientation-preserving real affine group $\mathbb{R}_+ \ltimes \mathbb{R}$ realized on
`{x : ℝ // 0 < x} × ℝ` with multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ a₂, b₁ + a₁ b₂)` and the
product topology. -/
@[expose] def PosRealAffine : Type := {x : ℝ // 0 < x} × ℝ

namespace PosRealAffine

/-- Coordinatewise extensionality for `PosRealAffine`. -/
@[ext] theorem ext {p q : PosRealAffine} (h₁ : p.1.1 = q.1.1) (h₂ : p.2 = q.2) : p = q :=
  Prod.ext (Subtype.ext h₁) h₂

/-- Identity element `(1, 0)` of `PosRealAffine`. -/
instance instOne : One PosRealAffine := ⟨(⟨1, zero_lt_one⟩, 0)⟩

/-- Group multiplication `(a₁, b₁) * (a₂, b₂) = (a₁ * a₂, b₁ + a₁ * b₂)` on `PosRealAffine`. -/
instance instMul : Mul PosRealAffine :=
  ⟨fun p q ↦ (p.1 * q.1, p.2 + p.1.1 * q.2)⟩

/-- Group inverse `(a, b)⁻¹ = (a⁻¹, -a⁻¹ * b)` on `PosRealAffine`. -/
noncomputable instance instInv : Inv PosRealAffine :=
  ⟨fun p ↦ (p.1⁻¹, -(p.1.1⁻¹ * p.2))⟩

/-- First coordinate of a product in `PosRealAffine`. -/
@[simp] theorem mul_fst_val (p q : PosRealAffine) : ((p * q).1 : ℝ) = p.1.1 * q.1.1 := rfl

/-- Second coordinate of a product in `PosRealAffine`. -/
@[simp] theorem mul_snd (p q : PosRealAffine) : (p * q).2 = p.2 + p.1.1 * q.2 := rfl

/-- Group structure on `PosRealAffine`. -/
noncomputable instance instGroup : Group PosRealAffine where
  mul_assoc p q r := by
    apply ext
    · simp only [mul_fst_val, mul_assoc]
    · simp only [mul_snd, mul_fst_val]; ring
  one_mul p := by
    apply ext
    · exact one_mul p.1.1
    · change 0 + 1 * p.2 = p.2; ring
  mul_one p := by
    apply ext
    · exact mul_one p.1.1
    · change p.2 + p.1.1 * 0 = p.2; ring
  inv_mul_cancel p := by
    apply ext
    · change p.1.1⁻¹ * p.1.1 = 1
      exact inv_mul_cancel₀ p.1.2.ne'
    · change -(p.1.1⁻¹ * p.2) + p.1.1⁻¹ * p.2 = 0
      ring
  npow := npowRec
  div a b := a * b⁻¹
  div_eq_mul_inv _ _ := rfl
  zpow := zpowRec

/-- Product topology on `PosRealAffine`. -/
instance instTopologicalSpace : TopologicalSpace PosRealAffine :=
  inferInstanceAs (TopologicalSpace ({x : ℝ // 0 < x} × ℝ))

/-- Canonical homeomorphism `PosRealAffine ≃ₜ {x : ℝ // 0 < x} × ℝ`. -/
@[expose] def homeomorphProd : PosRealAffine ≃ₜ {x : ℝ // 0 < x} × ℝ :=
  Homeomorph.refl _

/-- Underlying function of `PosRealAffine.homeomorphProd` is `id`. -/
theorem homeomorphProd_def : (homeomorphProd : PosRealAffine → {x : ℝ // 0 < x} × ℝ) = id :=
  rfl

end PosRealAffine

end TauCeti

namespace Papers.arxiv_2304_08705

/-! ### 1. Carrier type of $\mathrm{Aff}(2,\mathbb{R})_+$ -/

/-- The multiplicative group $\mathbb{R}_+ = \{x \in \mathbb{R} \mid 0 < x\}$ of positive reals. -/
abbrev PosReal := {x : ℝ // 0 < x}

/-- The connected two-dimensional affine Lie group $\mathrm{Aff}(2,\mathbb{R})_+$ realized on
$\mathbb{R}_+ \times \mathbb{R}$ without typeclass overlap with `PosReal × ℝ`. -/
@[ext]
structure AffTwoPos where
  /-- The scaling coordinate $x \in \mathbb{R}_+$. -/
  fst : PosReal
  /-- The translation coordinate $y \in \mathbb{R}$. -/
  snd : ℝ

/-- Coordinatewise extensionality for `AffTwoPos`. -/
theorem affTwoPos_ext {p q : AffTwoPos} (h₁ : p.1.1 = q.1.1) (h₂ : p.2 = q.2) : p = q :=
  AffTwoPos.ext (Subtype.ext h₁) h₂

/-- First projection of `AffTwoPos.mk`. -/
@[simp] theorem mk_fst (x : PosReal) (y : ℝ) : (AffTwoPos.mk x y).fst = x := rfl

/-- Second projection of `AffTwoPos.mk`. -/
@[simp] theorem mk_snd (x : PosReal) (y : ℝ) : (AffTwoPos.mk x y).snd = y := rfl

/-! ### 2. Group structure on `AffTwoPos` -/

/-- Identity element $(1, 0)$ of `AffTwoPos`. -/
instance instOneAffTwoPos : One AffTwoPos :=
  ⟨⟨⟨1, zero_lt_one⟩, 0⟩⟩

/-- Multiplication $(x_1, y_1) \cdot (x_2, y_2) = (x_1 x_2, y_1 x_2 + y_2)$ on `AffTwoPos`. -/
instance instMulAffTwoPos : Mul AffTwoPos :=
  ⟨fun p q ↦ ⟨⟨p.1.1 * q.1.1, mul_pos p.1.2 q.1.2⟩, p.2 * q.1.1 + q.2⟩⟩

/-- Group inverse $(x, y)^{-1} = (x^{-1}, -y x^{-1})$ on `AffTwoPos`. -/
noncomputable instance instInvAffTwoPos : Inv AffTwoPos :=
  ⟨fun p ↦ ⟨⟨p.1.1⁻¹, inv_pos.mpr p.1.2⟩, -p.2 * p.1.1⁻¹⟩⟩

/-- The first coordinate of `(1 : AffTwoPos)` has real value `1`. -/
@[simp] theorem one_fst_val : ((1 : AffTwoPos).1 : PosReal).1 = 1 := rfl

/-- The second coordinate of `(1 : AffTwoPos)` is `0`. -/
@[simp] theorem one_snd : (1 : AffTwoPos).2 = 0 := rfl

/-- The first coordinate of a product in `AffTwoPos` has real value `p.1.1 * q.1.1`. -/
@[simp] theorem mul_fst_val (p q : AffTwoPos) : ((p * q).1 : PosReal).1 = p.1.1 * q.1.1 := rfl

/-- The second coordinate of a product in `AffTwoPos` is `p.2 * q.1.1 + q.2`. -/
@[simp] theorem mul_snd (p q : AffTwoPos) : (p * q).2 = p.2 * q.1.1 + q.2 := rfl

/-- The first coordinate of an inverse in `AffTwoPos` has real value `p.1.1⁻¹`. -/
@[simp] theorem inv_fst_val (p : AffTwoPos) : (p⁻¹.1 : PosReal).1 = p.1.1⁻¹ := rfl

/-- The second coordinate of an inverse in `AffTwoPos` is `-p.2 * p.1.1⁻¹`. -/
@[simp] theorem inv_snd (p : AffTwoPos) : p⁻¹.2 = -p.2 * p.1.1⁻¹ := rfl

/-- Group structure on `AffTwoPos`. -/
noncomputable instance instGroupAffTwoPos : Group AffTwoPos where
  mul_assoc p q r := by
    apply affTwoPos_ext
    · simp only [mul_fst_val, mul_assoc]
    · simp only [mul_snd, mul_fst_val]; ring
  one_mul p := by
    apply affTwoPos_ext
    · simp only [mul_fst_val, one_fst_val, one_mul]
    · simp only [mul_snd, one_snd, zero_mul, zero_add]
  mul_one p := by
    apply affTwoPos_ext
    · simp only [mul_fst_val, one_fst_val, mul_one]
    · simp only [mul_snd, one_fst_val, one_snd, mul_one, add_zero]
  inv_mul_cancel p := by
    apply affTwoPos_ext
    · simp only [mul_fst_val, inv_fst_val, one_fst_val]
      exact inv_mul_cancel₀ p.1.2.ne'
    · simp only [mul_snd, inv_snd, one_snd]
      have hx : p.1.1 ≠ 0 := p.1.2.ne'
      calc
        -p.2 * p.1.1⁻¹ * p.1.1 + p.2 = -p.2 * (p.1.1⁻¹ * p.1.1) + p.2 := by ring
        _ = -p.2 * 1 + p.2 := by rw [inv_mul_cancel₀ hx]
        _ = 0 := by ring
  npow := npowRec
  div a b := a * b⁻¹
  div_eq_mul_inv _ _ := rfl
  zpow := zpowRec

/-- `AffTwoPos` is nontrivial, witnessed by `(1, 0) ≠ (2, 0)`. -/
instance instNontrivialAffTwoPos : Nontrivial AffTwoPos :=
  ⟨1, ⟨⟨2, two_pos⟩, 0⟩, fun h ↦ by
    have hval := congrArg (fun p : AffTwoPos ↦ p.1.1) h
    norm_num at hval⟩

/-! ### 3. Euclidean $L^2$ metric and product homeomorphism -/

/-- Canonical embedding of `AffTwoPos` into Euclidean $2$-space $\mathbb{R}^2$. -/
@[expose] def embedEuclidean (p : AffTwoPos) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![p.1.1, p.2]

/-- Definitional formula for `embedEuclidean`. -/
theorem embedEuclidean_def :
    embedEuclidean = fun p : AffTwoPos ↦ WithLp.toLp 2 ![p.1.1, p.2] :=
  rfl

/-- Zeroth Euclidean coordinate of `embedEuclidean p`. -/
@[simp] theorem embedEuclidean_apply_zero (p : AffTwoPos) : embedEuclidean p 0 = p.1.1 := rfl

/-- First Euclidean coordinate of `embedEuclidean p`. -/
@[simp] theorem embedEuclidean_apply_one (p : AffTwoPos) : embedEuclidean p 1 = p.2 := rfl

/-- Injectivity of `embedEuclidean`. -/
theorem injective_embedEuclidean : Function.Injective embedEuclidean := by
  intro p q h
  exact affTwoPos_ext (congrFun (congrArg WithLp.ofLp h) 0) (congrFun (congrArg WithLp.ofLp h) 1)

/-- True Euclidean $L^2$ metric space structure on `AffTwoPos` induced by `embedEuclidean`. -/
noncomputable instance instMetricSpaceAffTwoPos : MetricSpace AffTwoPos :=
  MetricSpace.induced embedEuclidean injective_embedEuclidean inferInstance

/-- `embedEuclidean` is topologically inducing for the induced Euclidean metric topology. -/
private theorem isInducing_embedEuclidean : Topology.IsInducing embedEuclidean :=
  ⟨rfl⟩

/-- Continuous linear embedding `(Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2)`. -/
private noncomputable def toEuclideanCLM : (Fin 2 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun := WithLp.toLp 2
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_toLp 2 _

/-- Continuous linear coordinate projection `EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ`. -/
private noncomputable def coordCLM (i : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ where
  toFun v := v i
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := PiLp.continuous_apply 2 _ i

/-- Distance in `AffTwoPos` equals Euclidean distance in $\mathbb{R}^2$. -/
theorem dist_eq_euclidean (p q : AffTwoPos) :
    dist p q = dist (embedEuclidean p) (embedEuclidean q) :=
  rfl

/-- Explicit Euclidean $L^2$ distance formula $\sqrt{(x_1 - x_2)^2 + (y_1 - y_2)^2}$. -/
theorem dist_eq_sqrt (p q : AffTwoPos) :
    dist p q = Real.sqrt ((p.1.1 - q.1.1) ^ 2 + (p.2 - q.2) ^ 2) := by
  rw [dist_eq_euclidean, EuclideanSpace.dist_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Distance between two points in the same vertical fiber $\{x\} \times \mathbb{R}$. -/
theorem dist_fiber (x : PosReal) (y z : ℝ) : dist (AffTwoPos.mk x y) ⟨x, z⟩ = |y - z| := by
  rw [dist_eq_sqrt]
  simp [Real.sqrt_sq_eq_abs]

/-- Upper bound on `AffTwoPos` distance by the sum of coordinate absolute differences. -/
theorem dist_le_abs_add_abs (p q : AffTwoPos) : dist p q ≤ |p.1.1 - q.1.1| + |p.2 - q.2| := by
  rw [dist_eq_sqrt]
  refine Real.sqrt_le_iff.mpr ⟨add_nonneg (abs_nonneg _) (abs_nonneg _), ?_⟩
  have h1 : (p.1.1 - q.1.1) ^ 2 = |p.1.1 - q.1.1| ^ 2 := (sq_abs _).symm
  have h2 : (p.2 - q.2) ^ 2 = |p.2 - q.2| ^ 2 := (sq_abs _).symm
  rw [h1, h2]
  nlinarith [abs_nonneg (p.1.1 - q.1.1), abs_nonneg (p.2 - q.2)]

/-- First-coordinate separation is bounded above by `AffTwoPos` distance. -/
theorem abs_fst_sub_le_dist (p q : AffTwoPos) : |p.1.1 - q.1.1| ≤ dist p q := by
  rw [dist_eq_sqrt]
  refine (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt ?_)
  exact le_add_of_nonneg_right (sq_nonneg _)

/-- Second-coordinate separation is bounded above by `AffTwoPos` distance. -/
theorem abs_snd_sub_le_dist (p q : AffTwoPos) : |p.2 - q.2| ≤ dist p q := by
  rw [dist_eq_sqrt]
  refine (Real.sqrt_sq_eq_abs _).symm.trans_le (Real.sqrt_le_sqrt ?_)
  exact le_add_of_nonneg_left (sq_nonneg _)

/-- Continuity of `embedEuclidean`. -/
theorem continuous_embedEuclidean : Continuous embedEuclidean :=
  isInducing_embedEuclidean.continuous

/-- Continuity of the scaling coordinate `AffTwoPos.fst`. -/
theorem continuous_affTwoPos_fst : Continuous AffTwoPos.fst := by
  refine Continuous.subtype_mk ?_ _
  exact (PiLp.continuous_apply 2 _ 0).comp continuous_embedEuclidean

/-- Continuity of the translation coordinate `AffTwoPos.snd`. -/
theorem continuous_affTwoPos_snd : Continuous AffTwoPos.snd :=
  (PiLp.continuous_apply 2 _ 1).comp continuous_embedEuclidean

/-- Continuity of the canonical embedding `(x, y) ↦ (x.1, y)` into `ℝ × ℝ`. -/
theorem continuous_embed : Continuous (fun p : AffTwoPos ↦ (p.1.1, p.2)) :=
  (continuous_subtype_val.comp continuous_affTwoPos_fst).prodMk continuous_affTwoPos_snd

/-- Canonical homeomorphism `AffTwoPos ≃ₜ PosReal × ℝ`. -/
@[expose] noncomputable def affTwoPosHomeomorphProd : AffTwoPos ≃ₜ PosReal × ℝ where
  toFun p := (p.1, p.2)
  invFun q := ⟨q.1, q.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := continuous_affTwoPos_fst.prodMk continuous_affTwoPos_snd
  continuous_invFun := by
    rw [isInducing_embedEuclidean.continuous_iff]
    have h0 : Continuous (fun q : PosReal × ℝ ↦ q.1.1) :=
      continuous_subtype_val.comp continuous_fst
    have h1 : Continuous (fun q : PosReal × ℝ ↦ q.2) := continuous_snd
    have hpi : Continuous (fun q : PosReal × ℝ ↦ ![q.1.1, q.2]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · simpa using h0
      · simpa using h1
    exact toEuclideanCLM.continuous.comp hpi

/-- Forward evaluation of `affTwoPosHomeomorphProd`. -/
@[simp] theorem affTwoPosHomeomorphProd_apply (p : AffTwoPos) :
    affTwoPosHomeomorphProd p = (p.1, p.2) :=
  rfl

/-- Inverse evaluation of `affTwoPosHomeomorphProd`. -/
@[simp] theorem affTwoPosHomeomorphProd_symm_apply (q : PosReal × ℝ) :
    affTwoPosHomeomorphProd.symm q = ⟨q.1, q.2⟩ :=
  rfl

/-! ### 4. Topological group and path-connectedness -/

/-- `AffTwoPos` is a topological group under its Euclidean topology. -/
instance instIsTopologicalGroupAffTwoPos : IsTopologicalGroup AffTwoPos where
  continuous_mul := by
    rw [affTwoPosHomeomorphProd.isInducing.continuous_iff]
    have hx₁ : Continuous (fun pq : AffTwoPos × AffTwoPos ↦ pq.1.1.1) :=
      continuous_subtype_val.comp (continuous_affTwoPos_fst.comp continuous_fst)
    have hx₂ : Continuous (fun pq : AffTwoPos × AffTwoPos ↦ pq.2.1.1) :=
      continuous_subtype_val.comp (continuous_affTwoPos_fst.comp continuous_snd)
    have hy₁ : Continuous (fun pq : AffTwoPos × AffTwoPos ↦ pq.1.2) :=
      continuous_affTwoPos_snd.comp continuous_fst
    have hy₂ : Continuous (fun pq : AffTwoPos × AffTwoPos ↦ pq.2.2) :=
      continuous_affTwoPos_snd.comp continuous_snd
    exact ((hx₁.mul hx₂).subtype_mk _).prodMk ((hy₁.mul hx₂).add hy₂)
  continuous_inv := by
    rw [affTwoPosHomeomorphProd.isInducing.continuous_iff]
    have hx : Continuous (fun p : AffTwoPos ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_affTwoPos_fst
    have hx_inv : Continuous (fun p : AffTwoPos ↦ p.1.1⁻¹) :=
      hx.inv₀ fun p ↦ p.1.2.ne'
    exact (hx_inv.subtype_mk _).prodMk (continuous_affTwoPos_snd.neg.mul hx_inv)

/-- `AffTwoPos` is path-connected, being homeomorphic to `(0, ∞) × ℝ`. -/
instance instPathConnectedSpaceAffTwoPos : PathConnectedSpace AffTwoPos := by
  let _ : PathConnectedSpace PosReal :=
    { nonempty := ⟨⟨1, zero_lt_one⟩⟩
      joined x y := ⟨{
        toFun t := ⟨(1 - (t : ℝ)) * x.1 + (t : ℝ) * y.1, by
          rcases eq_or_lt_of_le t.2.1 with ht | ht
          · simp [← ht, x.2]
          · exact add_pos_of_nonneg_of_pos
              (mul_nonneg (sub_nonneg.mpr t.2.2) x.2.le) (mul_pos ht y.2)⟩
        continuous_toFun := by fun_prop
        source' := by ext; simp
        target' := by ext; simp }⟩ }
  exact affTwoPosHomeomorphProd.symm.surjective.pathConnectedSpace
    affTwoPosHomeomorphProd.symm.continuous

/-- `AffTwoPos` is connected. -/
instance instConnectedSpaceAffTwoPos : ConnectedSpace AffTwoPos :=
  PathConnectedSpace.connectedSpace

/-! ### 5. Two-dimensional smooth real Lie group structure -/

/-- Global single-chart coordinate map `AffTwoPos → {(x, y) ∈ ℝ² | 0 < x}`. -/
@[expose] noncomputable def affTwoPosGlobalChart :
    OpenPartialHomeomorph AffTwoPos (EuclideanSpace ℝ (Fin 2)) where
  toFun := embedEuclidean
  invFun v := if h : 0 < v 0 then ⟨⟨v 0, h⟩, v 1⟩ else 1
  source := Set.univ
  target := {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0}
  map_source' p _ := p.1.2
  map_target' _ _ := Set.mem_univ _
  left_inv' p _ := by
    change (if h : 0 < p.1.1 then (⟨⟨p.1.1, h⟩, p.2⟩ : AffTwoPos) else 1) = p
    split_ifs with h
    · rfl
    · exact absurd p.1.2 h
  right_inv' v hv := by
    have hv' : 0 < v 0 := hv
    ext i
    fin_cases i <;> simp [embedEuclidean, hv']
  continuousOn_toFun := continuous_embedEuclidean.continuousOn
  continuousOn_invFun := by
    rw [isInducing_embedEuclidean.continuousOn_iff]
    refine continuousOn_id.congr fun v hv ↦ ?_
    have hv' : 0 < v 0 := hv
    ext i
    fin_cases i <;> simp [embedEuclidean, hv']
  open_source := isOpen_univ
  open_target := isOpen_lt continuous_const (PiLp.continuous_apply 2 _ 0)

/-- Domain of `affTwoPosGlobalChart` is `Set.univ`. -/
@[simp] theorem affTwoPosGlobalChart_source : affTwoPosGlobalChart.source = Set.univ := rfl

/-- Target of `affTwoPosGlobalChart` is `{v | 0 < v 0}`. -/
@[simp] theorem affTwoPosGlobalChart_target :
    affTwoPosGlobalChart.target = {v : EuclideanSpace ℝ (Fin 2) | 0 < v 0} :=
  rfl

/-- Forward application of `affTwoPosGlobalChart`. -/
@[simp] theorem affTwoPosGlobalChart_apply (p : AffTwoPos) :
    affTwoPosGlobalChart p = embedEuclidean p :=
  rfl

/-- Inverse application of `affTwoPosGlobalChart` on the upper-right half-plane `0 < v 0`. -/
@[simp] theorem affTwoPosGlobalChart_symm_apply {v : EuclideanSpace ℝ (Fin 2)} (hv : 0 < v 0) :
    affTwoPosGlobalChart.symm v = ⟨⟨v 0, hv⟩, v 1⟩ := by
  change (if h : 0 < v 0 then (⟨⟨v 0, h⟩, v 1⟩ : AffTwoPos) else 1) = ⟨⟨v 0, hv⟩, v 1⟩
  split_ifs
  rfl

/-- Single-chart `ChartedSpace` instance on `AffTwoPos` modeled on $\mathbb{R}^2$. -/
noncomputable instance instChartedSpaceAffTwoPos :
    ChartedSpace (EuclideanSpace ℝ (Fin 2)) AffTwoPos where
  atlas := {affTwoPosGlobalChart}
  chartAt _ := affTwoPosGlobalChart
  mem_chart_source _ := Set.mem_univ _
  chart_mem_atlas _ := Set.mem_singleton _

/-- `AffTwoPos` is a smooth ($C^\infty$) $2$-dimensional real manifold. -/
instance instIsManifoldAffTwoPos : IsManifold (𝓡 2) ∞ AffTwoPos := by
  refine isManifold_of_contDiffOn (𝓡 2) ∞ AffTwoPos fun e e' he he' ↦ ?_
  rcases Set.mem_singleton_iff.mp he with rfl
  rcases Set.mem_singleton_iff.mp he' with rfl
  refine contDiffOn_id.congr fun v hv ↦ ?_
  have hv0 : 0 < v 0 := (hv.1 : v ∈ (affTwoPosGlobalChart.symm ≫ₕ affTwoPosGlobalChart).source).1
  ext i
  fin_cases i <;> simp [affTwoPosGlobalChart_symm_apply hv0, embedEuclidean]

/-- `AffTwoPos` is a $2$-dimensional smooth real Lie group. -/
instance instLieGroupAffTwoPos : LieGroup (𝓡 2) ∞ AffTwoPos where
  contMDiff_mul := by
    rw [contMDiff_iff]
    refine ⟨continuous_mul, fun x y ↦ ?_⟩
    let fstE := ContinuousLinearMap.fst ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    let sndE := ContinuousLinearMap.snd ℝ (EuclideanSpace ℝ (Fin 2)) (EuclideanSpace ℝ (Fin 2))
    have hmul_cdiff : ContDiff ℝ ∞
        (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          toEuclideanCLM ![w.1 0 * w.2 0, w.1 1 * w.2 0 + w.2 1]) := by
      have hu0 : ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ w.1 0) :=
        ((coordCLM 0).comp fstE).contDiff
      have hu1 : ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ w.1 1) :=
        ((coordCLM 1).comp fstE).contDiff
      have hv0 : ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ w.2 0) :=
        ((coordCLM 0).comp sndE).contDiff
      have hv1 : ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ w.2 1) :=
        ((coordCLM 1).comp sndE).contDiff
      have hpi : ContDiff ℝ ∞
          (fun w : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            ![w.1 0 * w.2 0, w.1 1 * w.2 0 + w.2 1]) := by
        refine contDiff_pi.mpr fun i ↦ ?_
        fin_cases i
        · simpa using hu0.mul hv0
        · simpa using (hu1.mul hv0).add hv1
      exact toEuclideanCLM.contDiff.comp hpi
    refine hmul_cdiff.contDiffOn.congr fun w hw ↦ ?_
    have hwt : w ∈ (extChartAt ((𝓡 2).prod (𝓡 2)) x).target := hw.1
    rw [extChartAt_prod, PartialEquiv.prod_target] at hwt
    have hw1 : 0 < w.1 0 := hwt.1.2
    have hw2 : 0 < w.2 0 := hwt.2.2
    change affTwoPosGlobalChart (affTwoPosGlobalChart.symm w.1 * affTwoPosGlobalChart.symm w.2) =
      toEuclideanCLM ![w.1 0 * w.2 0, w.1 1 * w.2 0 + w.2 1]
    rw [affTwoPosGlobalChart_symm_apply hw1, affTwoPosGlobalChart_symm_apply hw2]
    ext i
    fin_cases i <;> rfl
  contMDiff_inv := by
    rw [contMDiff_iff]
    refine ⟨continuous_inv, fun x y ↦ ?_⟩
    let U : Set (EuclideanSpace ℝ (Fin 2)) := {v | 0 < v 0}
    have hinv_cdiff : ContDiffOn ℝ ∞
        (fun v : EuclideanSpace ℝ (Fin 2) ↦
          toEuclideanCLM ![(v 0)⁻¹, -(v 1) * (v 0)⁻¹]) U := by
      have hv0 : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) U :=
        (coordCLM 0).contDiff.contDiffOn
      have hv1 : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) U :=
        (coordCLM 1).contDiff.contDiffOn
      have hv0_inv : ContDiffOn ℝ ∞ (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0)⁻¹) U :=
        hv0.inv fun v hv ↦ hv.ne'
      have hpi : ContDiffOn ℝ ∞
          (fun v : EuclideanSpace ℝ (Fin 2) ↦ ![(v 0)⁻¹, -(v 1) * (v 0)⁻¹]) U := by
        refine contDiffOn_pi.mpr fun i ↦ ?_
        fin_cases i
        · simpa using hv0_inv
        · simpa using hv1.neg.mul hv0_inv
      exact toEuclideanCLM.contDiff.comp_contDiffOn hpi
    have hsub :
        (extChartAt (𝓡 2) x).target ∩
          ↑(extChartAt (𝓡 2) x).symm ⁻¹' (fun a : AffTwoPos ↦ a⁻¹) ⁻¹' (extChartAt (𝓡 2) y).source ⊆
        U := fun _ hv ↦ hv.1.2
    refine (hinv_cdiff.mono hsub).congr fun v hv ↦ ?_
    have hv0 : 0 < v 0 := hv.1.2
    change affTwoPosGlobalChart (affTwoPosGlobalChart.symm v)⁻¹ =
      toEuclideanCLM ![(v 0)⁻¹, -(v 1) * (v 0)⁻¹]
    rw [affTwoPosGlobalChart_symm_apply hv0]
    ext i
    fin_cases i <;> rfl

/-- Intrinsic finite-dimensional real Lie group predicate for `AffTwoPos`. -/
theorem isFiniteDimRealLieGroup_affTwoPos :
    TopologicalGroup.IsFiniteDimRealLieGroup AffTwoPos :=
  ⟨inferInstance, 2, instChartedSpaceAffTwoPos, instLieGroupAffTwoPos⟩

/-! ### 6. Canonical group and topological-group isomorphisms -/

/-- Local scalar action of `PosReal` on `ℝ` by ordinary multiplication. -/
local instance instDistribMulActionPosReal : DistribMulAction PosReal ℝ where
  smul x y := x.1 * y
  one_smul y := one_mul y
  mul_smul x₁ x₂ y := mul_assoc x₁.1 x₂.1 y
  smul_zero x := mul_zero x.1
  smul_add x y₁ y₂ := mul_add x.1 y₁ y₂

/-- Canonical multiplicative isomorphism `AffTwoPos ≃* AffineSemidirectGroup PosReal ℝ` sending
$(x, y) \mapsto \langle x^{-1}, x^{-1} y \rangle$. -/
@[expose] noncomputable def affTwoPosMulEquivSemidirect :
    AffTwoPos ≃* AffineSemidirectGroup PosReal ℝ where
  toFun p := ⟨p.1⁻¹, p.1.1⁻¹ * p.2⟩
  invFun g := ⟨g.levi⁻¹, g.levi.1⁻¹ * g.rad⟩
  left_inv p := by
    refine affTwoPos_ext (by simp) ?_
    dsimp only
    rw [Positive.coe_inv, inv_inv]
    exact mul_inv_cancel_left₀ p.1.2.ne' p.2
  right_inv g := by
    ext
    · simp
    · dsimp only
      rw [Positive.coe_inv, inv_inv]
      exact mul_inv_cancel_left₀ g.levi.2.ne' g.rad
  map_mul' p q := by
    ext
    · simp [mul_comm]
    · change (p.1.1 * q.1.1)⁻¹ * (p.2 * q.1.1 + q.2) =
        p.1.1⁻¹ * p.2 + p.1.1⁻¹ * (q.1.1⁻¹ * q.2)
      have hq : q.1.1 ≠ 0 := q.1.2.ne'
      calc
        (p.1.1 * q.1.1)⁻¹ * (p.2 * q.1.1 + q.2)
            = p.1.1⁻¹ * (q.1.1⁻¹ * q.1.1) * p.2 + p.1.1⁻¹ * (q.1.1⁻¹ * q.2) := by ring
        _ = p.1.1⁻¹ * 1 * p.2 + p.1.1⁻¹ * (q.1.1⁻¹ * q.2) := by rw [inv_mul_cancel₀ hq]
        _ = p.1.1⁻¹ * p.2 + p.1.1⁻¹ * (q.1.1⁻¹ * q.2) := by ring

/-- Forward evaluation of `affTwoPosMulEquivSemidirect`. -/
@[simp] theorem affTwoPosMulEquivSemidirect_apply (p : AffTwoPos) :
    affTwoPosMulEquivSemidirect p = ⟨p.1⁻¹, p.1.1⁻¹ * p.2⟩ :=
  rfl

/-- Inverse evaluation of `affTwoPosMulEquivSemidirect`. -/
@[simp] theorem affTwoPosMulEquivSemidirect_symm_apply (g : AffineSemidirectGroup PosReal ℝ) :
    affTwoPosMulEquivSemidirect.symm g = ⟨g.levi⁻¹, g.levi.1⁻¹ * g.rad⟩ :=
  rfl

/-- Canonical continuous group isomorphism `AffTwoPos ≃ₜ* TauCeti.PosRealAffine` sending
$(x, y) \mapsto (x^{-1}, x^{-1} y)$. -/
@[expose] noncomputable def affTwoPosContinuousMulEquivPosRealAffine :
    AffTwoPos ≃ₜ* TauCeti.PosRealAffine where
  toFun p := ((p.1⁻¹, p.1.1⁻¹ * p.2) : TauCeti.PosRealAffine)
  invFun g := ⟨g.1⁻¹, g.1.1⁻¹ * g.2⟩
  left_inv p := by
    refine affTwoPos_ext (by simp) ?_
    dsimp only
    rw [Positive.coe_inv, inv_inv]
    exact mul_inv_cancel_left₀ p.1.2.ne' p.2
  right_inv g := by
    ext
    · simp
    · dsimp only
      rw [Positive.coe_inv, inv_inv]
      exact mul_inv_cancel_left₀ g.1.2.ne' g.2
  map_mul' p q := by
    let φ : AffTwoPos → TauCeti.PosRealAffine := fun r ↦ (r.1⁻¹, r.1.1⁻¹ * r.2)
    change φ (p * q) = φ p * φ q
    refine TauCeti.PosRealAffine.ext ?_ ?_
    · rw [TauCeti.PosRealAffine.mul_fst_val]
      simp [φ, mul_comm]
    · rw [TauCeti.PosRealAffine.mul_snd]
      dsimp only [φ]
      rw [Positive.coe_inv]
      have hq : q.1.1 ≠ 0 := q.1.2.ne'
      calc
        (p.1.1 * q.1.1)⁻¹ * (p.2 * q.1.1 + q.2)
            = p.1.1⁻¹ * (q.1.1⁻¹ * q.1.1) * p.2 + p.1.1⁻¹ * (q.1.1⁻¹ * q.2) := by ring
        _ = p.1.1⁻¹ * 1 * p.2 + p.1.1⁻¹ * (q.1.1⁻¹ * q.2) := by rw [inv_mul_cancel₀ hq]
        _ = p.1.1⁻¹ * p.2 + p.1.1⁻¹ * (q.1.1⁻¹ * q.2) := by ring
  continuous_toFun := by
    have hx : Continuous (fun p : AffTwoPos ↦ p.1.1) :=
      continuous_subtype_val.comp continuous_affTwoPos_fst
    have hx_inv : Continuous (fun p : AffTwoPos ↦ p.1.1⁻¹) :=
      hx.inv₀ fun p ↦ p.1.2.ne'
    exact ((hx_inv.subtype_mk _).prodMk (hx_inv.mul continuous_affTwoPos_snd))
  continuous_invFun := by
    rw [affTwoPosHomeomorphProd.isInducing.continuous_iff]
    have hhomeo : Continuous (id : TauCeti.PosRealAffine → PosReal × ℝ) := by
      rw [← TauCeti.PosRealAffine.homeomorphProd_def]
      exact TauCeti.PosRealAffine.homeomorphProd.continuous
    have ha : Continuous (fun g : TauCeti.PosRealAffine ↦ (g.1 : ℝ)) :=
      continuous_subtype_val.comp (continuous_fst.comp hhomeo)
    have ha_inv : Continuous (fun g : TauCeti.PosRealAffine ↦ (g.1 : ℝ)⁻¹) :=
      ha.inv₀ fun g ↦ g.1.2.ne'
    have hb : Continuous (fun g : TauCeti.PosRealAffine ↦ g.2) :=
      continuous_snd.comp hhomeo
    exact (ha_inv.subtype_mk _).prodMk (ha_inv.mul hb)

/-- Forward evaluation of `affTwoPosContinuousMulEquivPosRealAffine`. -/
@[simp] theorem affTwoPosContinuousMulEquivPosRealAffine_apply (p : AffTwoPos) :
    affTwoPosContinuousMulEquivPosRealAffine p = (p.1⁻¹, p.1.1⁻¹ * p.2) :=
  rfl

/-- Inverse evaluation of `affTwoPosContinuousMulEquivPosRealAffine`. -/
@[simp] theorem affTwoPosContinuousMulEquivPosRealAffine_symm_apply (g : TauCeti.PosRealAffine) :
    affTwoPosContinuousMulEquivPosRealAffine.symm g = ⟨g.1⁻¹, g.1.1⁻¹ * g.2⟩ :=
  rfl

end Papers.arxiv_2304_08705
