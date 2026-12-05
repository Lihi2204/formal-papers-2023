module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. B. Assunção, O. P. Ferreira, L. F.
   Prudente, "A generalized conditional gradient method for multiobjective composite
   optimization problems", arXiv:2302.12912 (v1), https://arxiv.org/abs/2302.12912. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Convex.LpMinkowski.Basic
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Papers.arxiv_2302_12912.CompositeProblem

import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Robust Multiobjective Regularizer (`Section 5`)

This module formalizes the robust multiobjective regularizer model from Section 5 of P. B.
Assunção, O. P. Ferreira, and L. F. Prudente, *A generalized conditional gradient method for
multiobjective composite optimization problems* (`arXiv:2302.12912v1`):

- Box constraint set `boxDomain lb ub = {x | lb ⪯ x ⪯ ub}` and polyhedral uncertainty set
  `uncertaintySet B δ = {z | -δ e ⪯ B z ⪯ δ e}`, proved nonempty, convex, and
  compact when `lb ⪯ ub`, `0 ≤ δ`, and `B` is nonsingular.
- Robust support regularizer `Convex.supportFun (uncertaintySet B δ) x = sup_{z ∈ Z_j} ⟨z, x⟩`,
  closed-form evaluation `δ ∑_i |((Bᵀ)⁻¹ x)_i|`, and `robustRegVec lb ub B δ`,
  verifying `(A2)` (`hasProperConvexLscPart_robustRegVec`), `(A3)`
  (`hasConvexCompactDom_robustRegVec`), and `(A4)` (`hasLipschitzPart_robustRegVec`).

## Main declarations

- `Papers.arxiv_2302_12912.boxDomain`, `Papers.arxiv_2302_12912.uncertaintySet`,
  `Papers.arxiv_2302_12912.robustRegVec`.
- `Papers.arxiv_2302_12912.supportFun_uncertaintySet_eq_sum_abs`,
  `Papers.arxiv_2302_12912.hasProperConvexLscPart_robustRegVec`,
  `Papers.arxiv_2302_12912.hasConvexCompactDom_robustRegVec`,
  `Papers.arxiv_2302_12912.robustRegVecHasLipschitzPart`,
  `Papers.arxiv_2302_12912.hasLipschitzPart_robustRegVec`.

## Source correspondence

Read against `CondGradMethMutiOptSumTwo13Fev2023.tex`
(`arXiv:2302.12912v1`, `Section 5`, lines 840–853):

- `\label{gdef}`, `\label{Zdef}` (lines 840–853): `boxDomain`, `uncertaintySet`,
  `Convex.supportFun`, `robustRegVec`, `supportFun_uncertaintySet_eq_sum_abs`,
  `hasProperConvexLscPart_robustRegVec`, `hasConvexCompactDom_robustRegVec`,
  `hasLipschitzPart_robustRegVec`.

## Formalization Notes

- On line 841 (`arXiv:2302.12912v1`), `dom(g_j) = {x ∈ ℝ^n | lb ⪯ x ⪯ ub}` tacitly assumes
  `lb ⪯ ub` so `dom(G)` is nonempty (`(A3)`), and line 846 takes `B_j` nonsingular and `δ > 0`.
-/

@[expose] public section

noncomputable section

open Filter Matrix Metric Set Topology
open scoped RealInnerProductSpace

namespace Papers.arxiv_2302_12912

section RobustSets

variable {n : ℕ}

private lemma inner_euclid_eq_dot {n : ℕ} (x z : EuclideanSpace ℝ (Fin n)) :
    ⟪x, z⟫ = x.ofLp ⬝ᵥ z.ofLp := by
  rw [PiLp.inner_apply, dotProduct]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [RCLike.inner_apply, conj_trivial, mul_comm]

private lemma toLp_lin_continuous (M : Matrix (Fin n) (Fin n) ℝ) :
    Continuous fun y : Fin n → ℝ ↦ WithLp.toLp 2 (M *ᵥ y) :=
  (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ)).comp
    (LinearMap.continuous_of_finiteDimensional (Matrix.mulVecLin M))

/-- Box constraint domain `C = {x ∈ ℝ^n | lb ⪯ x ⪯ ub}` from Section 5. -/
def boxDomain (lb ub : Fin n → ℝ) : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, lb i ≤ x i ∧ x i ≤ ub i}

/-- Definitional formula for `boxDomain`. -/
theorem boxDomain_def (lb ub : Fin n → ℝ) :
    boxDomain lb ub = {x | ∀ i : Fin n, lb i ≤ x i ∧ x i ≤ ub i} := rfl

/-- Membership characterization for `boxDomain`. -/
@[simp, grind =]
theorem mem_boxDomain_iff {lb ub : Fin n → ℝ} {x : EuclideanSpace ℝ (Fin n)} :
    x ∈ boxDomain lb ub ↔ ∀ i : Fin n, lb i ≤ x i ∧ x i ≤ ub i := Iff.rfl

/-- Nonemptiness of `boxDomain lb ub` whenever `lb ⪯ ub`. -/
theorem boxDomain_nonempty {lb ub : Fin n → ℝ} (hlb : ∀ i, lb i ≤ ub i) :
    (boxDomain lb ub).Nonempty :=
  ⟨WithLp.toLp 2 lb, fun i ↦ ⟨le_rfl, hlb i⟩⟩

/-- Convexity of `boxDomain lb ub`. -/
theorem boxDomain_convex (lb ub : Fin n → ℝ) : Convex ℝ (boxDomain lb ub) := by
  intro x hx y hy a b ha hb hab i
  change lb i ≤ a * x i + b * y i ∧ a * x i + b * y i ≤ ub i
  have hlow : lb i = a * lb i + b * lb i := by rw [← add_mul, hab, one_mul]
  have hupp : a * ub i + b * ub i = ub i := by rw [← add_mul, hab, one_mul]
  exact ⟨hlow ▸ add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha)
      (mul_le_mul_of_nonneg_left (hy i).1 hb),
    (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
      (mul_le_mul_of_nonneg_left (hy i).2 hb)).trans_eq hupp⟩

/-- Compactness of `boxDomain lb ub`. -/
theorem boxDomain_compact (lb ub : Fin n → ℝ) : IsCompact (boxDomain lb ub) := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun i ↦ Icc (lb i) (ub i)
  have hS : IsCompact S := isCompact_univ_pi fun i ↦ isCompact_Icc
  have heq : boxDomain lb ub = (fun y : Fin n → ℝ ↦ WithLp.toLp 2 y) '' S := by
    ext x
    refine ⟨fun hx ↦ ⟨x.ofLp, fun i _ ↦ hx i, rfl⟩, ?_⟩
    rintro ⟨y, hy, rfl⟩ i
    exact hy i (Set.mem_univ i)
  rw [heq]
  exact hS.image (PiLp.continuous_toLp 2 (fun _ : Fin n ↦ ℝ))

/-- Closedness of `boxDomain lb ub`. -/
theorem boxDomain_closed (lb ub : Fin n → ℝ) : IsClosed (boxDomain lb ub) :=
  (boxDomain_compact lb ub).isClosed

/-- Polyhedral uncertainty set `Z = {z ∈ ℝ^n | -δ e ⪯ B z ⪯ δ e}` from `\label{Zdef}`. -/
def uncertaintySet (B : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {z | ∀ i : Fin n, -δ ≤ (B *ᵥ z.ofLp) i ∧ (B *ᵥ z.ofLp) i ≤ δ}

/-- Definitional formula for `uncertaintySet`. -/
theorem uncertaintySet_def (B : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    uncertaintySet B δ = {z | ∀ i : Fin n, -δ ≤ (B *ᵥ z.ofLp) i ∧ (B *ᵥ z.ofLp) i ≤ δ} := rfl

/-- Membership characterization for `uncertaintySet`. -/
@[simp, grind =]
theorem mem_uncertaintySet_iff {B : Matrix (Fin n) (Fin n) ℝ} {δ : ℝ}
    {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ uncertaintySet B δ ↔ ∀ i : Fin n, -δ ≤ (B *ᵥ z.ofLp) i ∧ (B *ᵥ z.ofLp) i ≤ δ := Iff.rfl

/-- Parameterization of `uncertaintySet B δ` as the image of `[-δ, δ]^n` under `B⁻¹` when
`B` is nonsingular (`IsUnit B.det`). -/
theorem mem_uncertaintySet_iff_exists_inv {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    {δ : ℝ} {z : EuclideanSpace ℝ (Fin n)} :
    z ∈ uncertaintySet B δ ↔
      ∃ y : Fin n → ℝ, (∀ i, -δ ≤ y i ∧ y i ≤ δ) ∧ z = WithLp.toLp 2 (B⁻¹ *ᵥ y) := by
  constructor
  · intro hz
    refine ⟨B *ᵥ z.ofLp, hz, ?_⟩
    ext i
    change z.ofLp i = (B⁻¹ *ᵥ (B *ᵥ z.ofLp)) i
    rw [Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hB, Matrix.one_mulVec]
  · rintro ⟨y, hy, rfl⟩ i
    change -δ ≤ (B *ᵥ (B⁻¹ *ᵥ y)) i ∧ (B *ᵥ (B⁻¹ *ᵥ y)) i ≤ δ
    rw [Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv B hB, Matrix.one_mulVec]
    exact hy i

/-- Nonemptiness of `uncertaintySet B δ` whenever `0 ≤ δ`. -/
theorem uncertaintySet_nonempty (B : Matrix (Fin n) (Fin n) ℝ) {δ : ℝ} (hδ : 0 ≤ δ) :
    (uncertaintySet B δ).Nonempty :=
  ⟨0, fun i ↦ by
    change -δ ≤ (B *ᵥ 0) i ∧ (B *ᵥ 0) i ≤ δ
    rw [Matrix.mulVec_zero, Pi.zero_apply]
    exact ⟨neg_nonpos.2 hδ, hδ⟩⟩

/-- Convexity of `uncertaintySet B δ`. -/
theorem uncertaintySet_convex (B : Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    Convex ℝ (uncertaintySet B δ) := by
  intro x hx y hy a b ha hb hab i
  change -δ ≤ (B *ᵥ (a • x.ofLp + b • y.ofLp)) i ∧ (B *ᵥ (a • x.ofLp + b • y.ofLp)) i ≤ δ
  rw [Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul, Pi.add_apply, Pi.smul_apply,
    Pi.smul_apply, smul_eq_mul, smul_eq_mul]
  have hlow : -δ = a * (-δ) + b * (-δ) := by rw [← add_mul, hab, one_mul]
  have hupp : a * δ + b * δ = δ := by rw [← add_mul, hab, one_mul]
  exact ⟨hlow ▸ add_le_add (mul_le_mul_of_nonneg_left (hx i).1 ha)
      (mul_le_mul_of_nonneg_left (hy i).1 hb),
    (add_le_add (mul_le_mul_of_nonneg_left (hx i).2 ha)
      (mul_le_mul_of_nonneg_left (hy i).2 hb)).trans_eq hupp⟩

/-- Compactness of `uncertaintySet B δ` when `B` is nonsingular. -/
theorem uncertaintySet_compact {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det) (δ : ℝ) :
    IsCompact (uncertaintySet B δ) := by
  let S : Set (Fin n → ℝ) := Set.univ.pi fun _ ↦ Icc (-δ) δ
  have hS : IsCompact S := isCompact_univ_pi fun _ ↦ isCompact_Icc
  have heq : uncertaintySet B δ = (fun y : Fin n → ℝ ↦ WithLp.toLp 2 (B⁻¹ *ᵥ y)) '' S := by
    ext z
    rw [mem_uncertaintySet_iff_exists_inv hB]
    exact ⟨fun ⟨y, hy, hz⟩ ↦ ⟨y, fun i _ ↦ hy i, hz.symm⟩,
      fun ⟨y, hy, hz⟩ ↦ ⟨y, fun i ↦ hy i (Set.mem_univ i), hz.symm⟩⟩
  rw [heq]
  exact hS.image (toLp_lin_continuous B⁻¹)

end RobustSets

section SupportAndRegularizer

variable {n m : ℕ}

/-- Closed-form evaluation of `g_j(x) = max_{z ∈ Z_j} ⟨x, z⟩` (`Convex.supportFun`) when `0 ≤ δ`
and `B` is nonsingular:
`Convex.supportFun (uncertaintySet B δ) x = δ * ∑ i, |((Bᵀ)⁻¹ *ᵥ x.ofLp) i|`. -/
theorem supportFun_uncertaintySet_eq_sum_abs {B : Matrix (Fin n) (Fin n) ℝ} (hB : IsUnit B.det)
    {δ : ℝ} (hδ : 0 ≤ δ) (x : EuclideanSpace ℝ (Fin n)) :
    Convex.supportFun (uncertaintySet B δ) x = δ * ∑ i : Fin n, |((Bᵀ)⁻¹ *ᵥ x.ofLp) i| := by
  let c : Fin n → ℝ := (Bᵀ)⁻¹ *ᵥ x.ofLp
  have hc_eq : (B⁻¹)ᵀ *ᵥ x.ofLp = c := by rw [Matrix.transpose_nonsing_inv]
  have hZc := uncertaintySet_compact hB δ
  have hZne := uncertaintySet_nonempty B hδ
  refine le_antisymm ?_ ?_
  · refine (Convex.supportFun_le_iff hZne hZc.isBounded).2 fun z hz ↦ ?_
    obtain ⟨y, hy, rfl⟩ := (mem_uncertaintySet_iff_exists_inv hB).1 hz
    rw [real_inner_comm, inner_euclid_eq_dot, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose,
      hc_eq, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hy_abs : |y i| ≤ δ := abs_le.2 (hy i)
    calc c i * y i ≤ |c i * y i| := le_abs_self _
      _ = |c i| * |y i| := abs_mul _ _
      _ ≤ |c i| * δ := mul_le_mul_of_nonneg_left hy_abs (abs_nonneg _)
      _ = δ * |c i| := mul_comm _ _
  · let y0 : Fin n → ℝ := fun i ↦ if 0 ≤ c i then δ else -δ
    have hy0 : ∀ i, -δ ≤ y0 i ∧ y0 i ≤ δ := fun i ↦ by
      dsimp only [y0]; split_ifs <;> exact ⟨by linarith, by linarith⟩
    let z0 : EuclideanSpace ℝ (Fin n) := WithLp.toLp 2 (B⁻¹ *ᵥ y0)
    have hz0 : z0 ∈ uncertaintySet B δ := (mem_uncertaintySet_iff_exists_inv hB).2 ⟨y0, hy0, rfl⟩
    have hval : ⟪z0, x⟫ = δ * ∑ i : Fin n, |c i| := by
      rw [real_inner_comm, inner_euclid_eq_dot, show z0.ofLp = B⁻¹ *ᵥ y0 from rfl,
        Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose, hc_eq, dotProduct, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [y0]; split_ifs with hci
      · rw [abs_of_nonneg hci]; ring
      · rw [abs_of_neg (lt_of_not_ge hci)]; ring
    rw [← hval]
    exact Convex.inner_le_supportFun hZc.isBounded hz0 x

/-- Lipschitz bound on `Convex.supportFun` over any bounded nonempty set `Z ⊆ closedBall 0 R`. -/
theorem abs_supportFun_sub_le {Z : Set (EuclideanSpace ℝ (Fin n))} (hZne : Z.Nonempty)
    {R : ℝ} (hZR : ∀ z ∈ Z, ‖z‖ ≤ R) (hZc : IsCompact Z)
    (x y : EuclideanSpace ℝ (Fin n)) :
    |Convex.supportFun Z x - Convex.supportFun Z y| ≤ R * dist x y := by
  have hsub : ∀ u v : EuclideanSpace ℝ (Fin n),
      Convex.supportFun Z u - Convex.supportFun Z v ≤ R * dist u v := by
    intro u v
    rw [sub_le_iff_le_add]
    refine (Convex.supportFun_le_iff hZne hZc.isBounded).2 fun z hz ↦ ?_
    have hvz : ⟪z, v⟫ ≤ Convex.supportFun Z v := Convex.inner_le_supportFun hZc.isBounded hz v
    have hcs : ⟪z, u - v⟫ ≤ ‖z‖ * ‖u - v‖ := real_inner_le_norm z (u - v)
    have hprod : ‖z‖ * ‖u - v‖ ≤ R * dist u v := by
      rw [dist_eq_norm]
      exact mul_le_mul_of_nonneg_right (hZR z hz) (norm_nonneg _)
    linarith [show ⟪z, u⟫ - ⟪z, v⟫ = ⟪z, u - v⟫ from (inner_sub_right z u v).symm]
  exact abs_sub_le_iff.2 ⟨hsub x y, by rw [dist_comm]; exact hsub y x⟩

/-- Continuity of `x ↦ Convex.supportFun Z x` for any nonempty compact `Z`. -/
theorem continuous_supportFun {Z : Set (EuclideanSpace ℝ (Fin n))} (hZne : Z.Nonempty)
    (hZc : IsCompact Z) : Continuous (Convex.supportFun Z) := by
  obtain ⟨R, hR⟩ := hZc.isBounded.subset_closedBall 0
  refine LipschitzWith.continuous (K := Real.toNNReal (max R 0)) ?_
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [Real.dist_eq, Real.coe_toNNReal _ (le_max_right R 0)]
  exact abs_supportFun_sub_le hZne (fun z hz ↦ (mem_closedBall_zero_iff.1 (hR hz)).trans
    (le_max_left R 0)) hZc x y

/-- Multiobjective robust regularizer `G(x)_j = max_{z ∈ Z_j} ⟨x, z⟩` (`Convex.supportFun`) on
`boxDomain lb ub` and `+∞` outside (`\label{gdef}`–`\label{Zdef}`). -/
def robustRegVec (lb ub : Fin n → ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) : EReal :=
  let _ := Classical.propDecidable (x ∈ boxDomain lb ub)
  if x ∈ boxDomain lb ub then ((Convex.supportFun (uncertaintySet (B j) δ) x : ℝ) : EReal) else ⊤

/-- Definitional formula for `robustRegVec`. -/
theorem robustRegVec_def (lb ub : Fin n → ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (x : EuclideanSpace ℝ (Fin n)) (j : Fin m) :
    robustRegVec lb ub B δ x j =
      let _ := Classical.propDecidable (x ∈ boxDomain lb ub)
      if x ∈ boxDomain lb ub then
        ((Convex.supportFun (uncertaintySet (B j) δ) x : ℝ) : EReal)
      else ⊤ :=
  rfl

/-- Evaluation of `robustRegVec` on `boxDomain lb ub`. -/
@[simp, grind =]
theorem robustRegVec_of_mem {lb ub : Fin n → ℝ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ boxDomain lb ub) (j : Fin m) :
    robustRegVec lb ub B δ x j = ((Convex.supportFun (uncertaintySet (B j) δ) x : ℝ) : EReal) := by
  classical
  simp [robustRegVec_def, hx]

/-- Evaluation of `robustRegVec` outside `boxDomain lb ub`. -/
@[simp, grind =]
theorem robustRegVec_of_notMem {lb ub : Fin n → ℝ} (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ∉ boxDomain lb ub) (j : Fin m) :
    robustRegVec lb ub B δ x j = ⊤ := by
  classical
  simp [robustRegVec_def, hx]

/-- Effective domain of each coordinate `robustRegVec lb ub B δ · j` equals `boxDomain lb ub`. -/
@[simp]
theorem effDom_robustRegVec (lb ub : Fin n → ℝ) (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ)
    (j : Fin m) : effDom (fun x ↦ robustRegVec lb ub B δ x j) = boxDomain lb ub := by
  ext x; by_cases hx : x ∈ boxDomain lb ub <;> simp [hx]

/-- Vector effective domain of `robustRegVec lb ub B δ` equals `boxDomain lb ub` when `m ≠ 0`. -/
@[simp]
theorem vecEffDom_robustRegVec [NeZero m] (lb ub : Fin n → ℝ)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    vecEffDom (robustRegVec lb ub B δ) = boxDomain lb ub := by
  ext x; by_cases hx : x ∈ boxDomain lb ub <;> simp [hx]

/-- Verification of `(A2)` for `robustRegVec lb ub B δ` (`Section 5`, line 853). -/
theorem hasProperConvexLscPart_robustRegVec {lb ub : Fin n → ℝ} (hlb : ∀ i, lb i ≤ ub i)
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ j, IsUnit (B j).det)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    HasProperConvexLscPart (robustRegVec lb ub B δ) := by
  refine ⟨fun j ↦ ?_⟩
  have hZc := uncertaintySet_compact (hB j) δ
  have hZne := uncertaintySet_nonempty (B j) hδ
  have hbot : ∀ x, robustRegVec lb ub B δ x j ≠ ⊥ := fun x ↦ by
    by_cases hx : x ∈ boxDomain lb ub <;> simp [hx]
  have hprop : TauCeti.IsProper (fun x ↦ robustRegVec lb ub B δ x j) :=
    TauCeti.isProper_iff.2 ⟨hbot, (boxDomain_nonempty hlb).elim fun x0 hx0 ↦
      ⟨x0, by simp [hx0]⟩⟩
  have hepi : Convex ℝ {p : EuclideanSpace ℝ (Fin n) × ℝ |
      robustRegVec lb ub B δ p.1 j ≤ p.2} := by
    have heq : {p : EuclideanSpace ℝ (Fin n) × ℝ | robustRegVec lb ub B δ p.1 j ≤ p.2} =
        (boxDomain lb ub ×ˢ univ) ∩
          ⋂ z ∈ uncertaintySet (B j) δ,
            {p : EuclideanSpace ℝ (Fin n) × ℝ | ⟪z, p.1⟫ ≤ p.2} := by
      ext ⟨x, t⟩
      simp only [mem_ofPred_eq, mem_inter_iff, mem_prod, mem_univ, and_true, mem_iInter]
      by_cases hx : x ∈ boxDomain lb ub
      · simp only [robustRegVec_of_mem _ _ hx, EReal.coe_le_coe_iff, hx, true_and]
        exact Convex.supportFun_le_iff hZne hZc.isBounded
      · simp [hx]
    rw [heq]
    refine ((boxDomain_convex lb ub).prod convex_univ).inter (convex_iInter₂ fun z _ ↦ ?_)
    intro p hp q hq a b ha hb hab
    simp only [mem_ofPred_eq, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, inner_add_right, real_inner_smul_right] at hp hq ⊢
    nlinarith
  have hlsc : LowerSemicontinuous (fun x ↦ robustRegVec lb ub B δ x j) := by
    rw [lowerSemicontinuous_iff_isOpen_preimage]
    intro y
    by_cases hy_top : y = ⊤
    · have heq : (fun x ↦ robustRegVec lb ub B δ x j) ⁻¹' Ioi y = ∅ := by ext x; simp [hy_top]
      rw [heq]; exact isOpen_empty
    · by_cases hy_bot : y = ⊥
      · have heq : (fun x ↦ robustRegVec lb ub B δ x j) ⁻¹' Ioi y = univ := by
          ext x; simp [hy_bot, lt_of_le_of_ne bot_le (hbot x).symm]
        rw [heq]; exact isOpen_univ
      · have hopen_sup :
            IsOpen {x | y < ((Convex.supportFun (uncertaintySet (B j) δ) x : ℝ) : EReal)} :=
          (continuous_coe_real_ereal.comp (continuous_supportFun hZne hZc)).isOpen_preimage _
            isOpen_Ioi
        have heq : (fun x ↦ robustRegVec lb ub B δ x j) ⁻¹' Ioi y =
            (boxDomain lb ub)ᶜ ∪
              {x | y < ((Convex.supportFun (uncertaintySet (B j) δ) x : ℝ) : EReal)} := by
          ext x
          by_cases hx : x ∈ boxDomain lb ub <;> simp [hx, lt_top_iff_ne_top.2 hy_top]
        rw [heq]
        exact (boxDomain_closed lb ub).isOpen_compl.union hopen_sup
  exact ⟨hprop, hepi, hlsc⟩

/-- Verification of `(A3)` for `robustRegVec lb ub B δ` (`Section 5`, line 853). -/
theorem hasConvexCompactDom_robustRegVec [NeZero m] {lb ub : Fin n → ℝ} (hlb : ∀ i, lb i ≤ ub i)
    (B : Fin m → Matrix (Fin n) (Fin n) ℝ) (δ : ℝ) :
    HasConvexCompactDom (robustRegVec lb ub B δ) where
  nonempty := by simpa [vecEffDom_robustRegVec] using boxDomain_nonempty hlb
  convex := by simpa [vecEffDom_robustRegVec] using boxDomain_convex lb ub
  compact := by simpa [vecEffDom_robustRegVec] using boxDomain_compact lb ub

/-- Verification of `(A4)` for `robustRegVec lb ub B δ` (`Section 5`, line 853). -/
def robustRegVecHasLipschitzPart (lb ub : Fin n → ℝ)
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ j, IsUnit (B j).det)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    HasLipschitzPart (robustRegVec lb ub B δ) where
  lg := fun j ↦ Classical.choose ((uncertaintySet_compact (hB j) δ).isBounded.subset_closedBall 0)
    |> fun R ↦ max R 0 + 1
  lg_pos := fun j ↦ by positivity
  lip := fun j x hx y hy ↦ by
    have hxB : x ∈ boxDomain lb ub := by simpa using hx
    have hyB : y ∈ boxDomain lb ub := by simpa using hy
    simp only [robustRegVec_of_mem _ _ hxB, robustRegVec_of_mem _ _ hyB, EReal.toReal_coe]
    let R := Classical.choose ((uncertaintySet_compact (hB j) δ).isBounded.subset_closedBall 0)
    have hR := Classical.choose_spec
      ((uncertaintySet_compact (hB j) δ).isBounded.subset_closedBall 0)
    have hlip := abs_supportFun_sub_le (uncertaintySet_nonempty (B j) hδ)
      (fun z hz ↦ (mem_closedBall_zero_iff.1 (hR hz)).trans (le_max_left R 0))
      (uncertaintySet_compact (hB j) δ) x y
    exact hlip.trans (mul_le_mul_of_nonneg_right (by linarith) dist_nonneg)

/-- Nonempty Lipschitz witness for `robustRegVec lb ub B δ` (`(A4)`). -/
theorem hasLipschitzPart_robustRegVec (lb ub : Fin n → ℝ)
    {B : Fin m → Matrix (Fin n) (Fin n) ℝ} (hB : ∀ j, IsUnit (B j).det)
    {δ : ℝ} (hδ : 0 ≤ δ) :
    Nonempty (HasLipschitzPart (robustRegVec lb ub B δ)) :=
  ⟨robustRegVecHasLipschitzPart lb ub hB hδ⟩

end SupportAndRegularizer

end Papers.arxiv_2302_12912
