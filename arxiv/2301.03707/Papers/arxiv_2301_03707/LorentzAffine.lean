module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Michael Kapovich, Bernhard Leeb, "Domains
   of discontinuity of Lorentzian affine group actions", arXiv:2301.03707,
   https://arxiv.org/abs/2301.03707. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03707.Hyperboloid
public import Papers.arxiv_2301_03707.TauMod

/-!
# Standard Lorentzian Space, Affine Group, Intrinsic Hyperboloid, and Horoball Embedding

This module formalizes the standard Lorentzian vector space $\mathbb{R}^{d-1, 1}$, its orthogonal
group $O(d - 1, 1)$ and affine isometry group $\mathbb{R}^d \rtimes O(d - 1, 1)$, the intrinsic
hyperboloid model $\mathbb{H}^{d-1} \subset \mathbb{R}^{d-1, 1}$ together with convex
cocompactness, and the explicit isometry and horoball embedding into the ambient space
$\mathbb{R}^{d, 2}$ for $d \ge 2$ from Michael Kapovich and Bernhard Leeb, *Domains of
discontinuity of Lorentzian affine group actions* (`arXiv:2301.03707v1`).

## Main declarations

* `Papers.arxiv_2301_03707.LorentzSpace`, `lorentzBilinFormStd`, `lorentzQuadFormStd`,
  `LorentzOrthGroup`, and `LorentzAffineGroup`: the standard signature-$(d - 1, 1)$ space and its
  orthogonal and affine groups.
* `Papers.arxiv_2301_03707.InvariantDomain`: a $\Gamma$-invariant domain $\Omega \subseteq
  \mathbb{R}^{d-1, 1}$ equipped with the subspace topology and restricted group action.
* `Papers.arxiv_2301_03707.StdHyperboloid`, `stdHypDist`, `stdHypAct`, `stdHypGeodesic`, and
  `StdIsConvexCocompact`: the intrinsic hyperboloid $\mathbb{H}^{d-1}$ and convex cocompactness.
* `Papers.arxiv_2301_03707.stdLorentzIso`, `stdLorentzOrthIso`, `stdHyperboloidHomeomorph`,
  and `stdHoroballEmbed`: the explicit isometry with `(stdOppositeFrame (d - 2)).lorentzSubspace`
  and equivariant embedding of $\mathbb{R}^d \rtimes O(d - 1, 1)$ into the horoball stabilizer
  for $d \ge 2$.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter

/-! ### 1. Standard Lorentzian Space $\mathbb{R}^{d-1, 1}$, $O(d - 1, 1)$, and Affine Group -/

/-- The standard Lorentzian vector space $\mathbb{R}^{d-1, 1} = \mathbb{R} \times \mathbb{R}^{d-1}$
with the first coordinate timelike and the remaining $d - 1$ coordinates spacelike. -/
abbrev LorentzSpace (d : ℕ) : Type :=
  ℝ × EuclideanSpace ℝ (Fin (d - 1))

/-- The standard signature-$(d - 1, 1)$ symmetric bilinear form
$\langle (u_0, u'), (v_0, v') \rangle = -u_0 v_0 + \sum_i u'_i v'_i$ on $\mathbb{R}^{d-1, 1}$. -/
noncomputable def lorentzBilinFormStd (d : ℕ) : LinearMap.BilinForm ℝ (LorentzSpace d) where
  toFun u :=
    { toFun := fun v ↦ -u.1 * v.1 + ∑ i : Fin (d - 1), u.2 i * v.2 i
      map_add' := fun v w ↦ by
        simp only [Prod.fst_add, Prod.snd_add, PiLp.add_apply, mul_add, Finset.sum_add_distrib]
        ring
      map_smul' := fun c v ↦ by
        simp only [Prod.smul_fst, Prod.smul_snd, PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
        have hsum : ∑ i : Fin (d - 1), u.2 i * (c * v.2 i) =
            c * ∑ i : Fin (d - 1), u.2 i * v.2 i := by
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun i _ ↦ by ring
        rw [hsum]
        ring }
  map_add' u₁ u₂ := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add,
      PiLp.add_apply, add_mul, Finset.sum_add_distrib]
    ring
  map_smul' c u := LinearMap.ext fun v ↦ by
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      PiLp.smul_apply, smul_eq_mul, RingHom.id_apply]
    have hsum : ∑ i : Fin (d - 1), c * u.2 i * v.2 i =
        c * ∑ i : Fin (d - 1), u.2 i * v.2 i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ ↦ by ring
    rw [hsum]
    ring

@[simp]
theorem lorentzBilinFormStd_apply (d : ℕ) (u v : LorentzSpace d) :
    lorentzBilinFormStd d u v = -u.1 * v.1 + ∑ i : Fin (d - 1), u.2 i * v.2 i := by rfl

theorem lorentzBilinFormStd_comm (d : ℕ) (u v : LorentzSpace d) :
    lorentzBilinFormStd d u v = lorentzBilinFormStd d v u := by
  simp only [lorentzBilinFormStd_apply]
  have hsum : ∑ i : Fin (d - 1), u.2 i * v.2 i = ∑ i : Fin (d - 1), v.2 i * u.2 i :=
    Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
  rw [hsum]
  ring

/-- The standard signature-$(d - 1, 1)$ quadratic form
$q(v_0, v') = -v_0^2 + \sum_i (v'_i)^2$ on $\mathbb{R}^{d-1, 1}$. -/
noncomputable def lorentzQuadFormStd (d : ℕ) : QuadraticForm ℝ (LorentzSpace d) :=
  (lorentzBilinFormStd d).toQuadraticMap

theorem lorentzQuadFormStd_apply_eq_bilinForm_self (d : ℕ) (v : LorentzSpace d) :
    lorentzQuadFormStd d v = lorentzBilinFormStd d v v := by rfl

theorem lorentzQuadFormStd_apply (d : ℕ) (v : LorentzSpace d) :
    lorentzQuadFormStd d v = -(v.1 ^ 2) + ∑ i : Fin (d - 1), v.2 i ^ 2 := by
  simp only [lorentzQuadFormStd_apply_eq_bilinForm_self, lorentzBilinFormStd_apply, sq]
  ring

theorem lorentzQuadFormStd_add (d : ℕ) (u v : LorentzSpace d) :
    lorentzQuadFormStd d (u + v) =
      lorentzQuadFormStd d u + lorentzQuadFormStd d v + 2 * lorentzBilinFormStd d u v := by
  simp only [lorentzQuadFormStd_apply_eq_bilinForm_self, map_add, LinearMap.add_apply,
    lorentzBilinFormStd_comm d v u]
  ring

theorem lorentzQuadFormStd_sub (d : ℕ) (u v : LorentzSpace d) :
    lorentzQuadFormStd d (u - v) =
      lorentzQuadFormStd d u + lorentzQuadFormStd d v - 2 * lorentzBilinFormStd d u v := by
  simp only [lorentzQuadFormStd_apply_eq_bilinForm_self, map_sub, LinearMap.sub_apply,
    lorentzBilinFormStd_comm d v u]
  ring

theorem lorentzQuadFormStd_smul (d : ℕ) (c : ℝ) (v : LorentzSpace d) :
    lorentzQuadFormStd d (c • v) = c ^ 2 * lorentzQuadFormStd d v := by
  simp only [lorentzQuadFormStd_apply_eq_bilinForm_self, map_smul, LinearMap.smul_apply,
    smul_eq_mul]
  ring

/-- The standard Lorentzian orthogonal group $O(d - 1, 1)$ preserving `lorentzQuadFormStd d`. -/
noncomputable abbrev LorentzOrthGroup (d : ℕ) :
    Subgroup (LorentzSpace d ≃ₗ[ℝ] LorentzSpace d) :=
  TauCeti.QuadraticMap.orthogonalGroup (lorentzQuadFormStd d)

theorem mem_lorentzOrthGroup_iff {d : ℕ} (A : LorentzSpace d ≃ₗ[ℝ] LorentzSpace d) :
    A ∈ LorentzOrthGroup d ↔
      ∀ v : LorentzSpace d, lorentzQuadFormStd d (A v) = lorentzQuadFormStd d v :=
  TauCeti.QuadraticMap.mem_orthogonalGroup_iff

theorem lorentzBilinFormStd_map_of_mem_lorentzOrthGroup {d : ℕ}
    {A : LorentzSpace d ≃ₗ[ℝ] LorentzSpace d} (hA : A ∈ LorentzOrthGroup d)
    (u v : LorentzSpace d) :
    lorentzBilinFormStd d (A u) (A v) = lorentzBilinFormStd d u v := by
  have h := (mem_lorentzOrthGroup_iff A).mp hA
  have huv := h (u + v)
  rw [map_add, lorentzQuadFormStd_add, lorentzQuadFormStd_add, h u, h v] at huv
  linarith

/-- The Lorentzian affine isometry group $\mathbb{R}^d \rtimes O(d - 1, 1)$, consisting of pairs
$(v, A)$ acting on $\mathbb{R}^{d-1, 1}$ by $w \mapsto A w + v$. -/
@[ext]
structure LorentzAffineGroup (d : ℕ) where
  /-- The translation vector $v \in \mathbb{R}^{d-1, 1}$. -/
  transl : LorentzSpace d
  /-- The linear Lorentzian orthogonal part $A \in O(d - 1, 1)$. -/
  lin : LorentzOrthGroup d

namespace LorentzAffineGroup

noncomputable instance instGroupLorentzAffineGroup (d : ℕ) : Group (LorentzAffineGroup d) where
  one := ⟨0, 1⟩
  mul g₁ g₂ := ⟨g₁.transl + g₁.lin.1 g₂.transl, g₁.lin * g₂.lin⟩
  inv g := ⟨-(g.lin⁻¹.1 g.transl), g.lin⁻¹⟩
  mul_assoc g₁ g₂ g₃ := by
    ext : 1
    · change g₁.transl + g₁.lin.1 g₂.transl + (g₁.lin * g₂.lin).1 g₃.transl =
        g₁.transl + g₁.lin.1 (g₂.transl + g₂.lin.1 g₃.transl)
      rw [map_add, add_assoc]
      rfl
    · exact mul_assoc g₁.lin g₂.lin g₃.lin
  one_mul g := by
    ext : 1
    · change 0 + (1 : LorentzOrthGroup d).1 g.transl = g.transl
      rw [zero_add]
      rfl
    · exact one_mul g.lin
  mul_one g := by
    ext : 1
    · change g.transl + g.lin.1 0 = g.transl
      rw [map_zero, add_zero]
    · exact mul_one g.lin
  inv_mul_cancel g := by
    ext : 1
    · change -(g.lin⁻¹.1 g.transl) + g.lin⁻¹.1 g.transl = 0
      exact neg_add_cancel _
    · exact inv_mul_cancel g.lin

@[simp]
theorem one_transl (d : ℕ) : (1 : LorentzAffineGroup d).transl = 0 := by rfl

@[simp]
theorem one_lin (d : ℕ) : (1 : LorentzAffineGroup d).lin = 1 := by rfl

@[simp]
theorem mul_transl {d : ℕ} (g₁ g₂ : LorentzAffineGroup d) :
    (g₁ * g₂).transl = g₁.transl + g₁.lin.1 g₂.transl := by rfl

@[simp]
theorem mul_lin {d : ℕ} (g₁ g₂ : LorentzAffineGroup d) :
    (g₁ * g₂).lin = g₁.lin * g₂.lin := by rfl

@[simp]
theorem inv_transl {d : ℕ} (g : LorentzAffineGroup d) :
    g⁻¹.transl = -(g.lin⁻¹.1 g.transl) := by rfl

@[simp]
theorem inv_lin {d : ℕ} (g : LorentzAffineGroup d) :
    g⁻¹.lin = g.lin⁻¹ := by rfl

noncomputable instance instMulActionLorentzAffineGroup (d : ℕ) :
    MulAction (LorentzAffineGroup d) (LorentzSpace d) where
  smul g w := g.lin.1 w + g.transl
  one_smul w := by
    change (1 : LorentzOrthGroup d).1 w + 0 = w
    rw [add_zero]
    rfl
  mul_smul g₁ g₂ w := by
    change (g₁.lin * g₂.lin).1 w + (g₁.transl + g₁.lin.1 g₂.transl) =
      g₁.lin.1 (g₂.lin.1 w + g₂.transl) + g₁.transl
    rw [map_add, add_comm g₁.transl, add_assoc]
    rfl

theorem smul_def {d : ℕ} (g : LorentzAffineGroup d) (w : LorentzSpace d) :
    g • w = g.lin.1 w + g.transl := by rfl

noncomputable instance instContinuousConstSMulLorentzAffineGroup (d : ℕ) :
    ContinuousConstSMul (LorentzAffineGroup d) (LorentzSpace d) where
  continuous_const_smul g :=
    g.lin.1.toLinearMap.continuous_of_finiteDimensional.add continuous_const

/-- The linear projection homomorphism $\mathbb{R}^d \rtimes O(d - 1, 1) \to O(d - 1, 1)$. -/
noncomputable def linearProj (d : ℕ) : LorentzAffineGroup d →* LorentzOrthGroup d where
  toFun := LorentzAffineGroup.lin
  map_one' := rfl
  map_mul' _ _ := rfl

@[simp]
theorem linearProj_apply (d : ℕ) (g : LorentzAffineGroup d) :
    linearProj d g = g.lin := by rfl

end LorentzAffineGroup

/-- A $\Gamma$-invariant domain $\Omega \subseteq \mathbb{R}^{d-1, 1}$, equipped with the subspace
topology and the restricted action of $\Gamma \le \mathbb{R}^d \rtimes O(d - 1, 1)$. -/
@[ext]
structure InvariantDomain {d : ℕ} (Γ : Subgroup (LorentzAffineGroup d))
    (Ω : Set (LorentzSpace d)) (hΩ : ∀ γ ∈ Γ, ∀ x ∈ Ω, γ • x ∈ Ω) where
  /-- The underlying point in $\mathbb{R}^{d-1, 1}$. -/
  val : LorentzSpace d
  /-- Membership of `val` in $\Omega$. -/
  mem : val ∈ Ω

namespace InvariantDomain

variable {d : ℕ} {Γ : Subgroup (LorentzAffineGroup d)} {Ω : Set (LorentzSpace d)}
  {hΩ : ∀ γ ∈ Γ, ∀ x ∈ Ω, γ • x ∈ Ω}

instance instTopologicalSpaceInvariantDomain :
    TopologicalSpace (InvariantDomain Γ Ω hΩ) :=
  TopologicalSpace.induced InvariantDomain.val inferInstance

theorem continuous_val :
    Continuous (InvariantDomain.val : InvariantDomain Γ Ω hΩ → LorentzSpace d) :=
  continuous_induced_dom

noncomputable instance instSMulInvariantDomain : SMul Γ (InvariantDomain Γ Ω hΩ) where
  smul γ x := ⟨γ.1 • x.val, hΩ γ.1 γ.2 x.val x.mem⟩

@[simp]
theorem val_smul (γ : Γ) (x : InvariantDomain Γ Ω hΩ) :
    (γ • x).val = γ.1 • x.val := by rfl

noncomputable instance instMulActionInvariantDomain : MulAction Γ (InvariantDomain Γ Ω hΩ) where
  one_smul x := by
    ext1
    change (1 : LorentzAffineGroup d) • x.val = x.val
    exact one_smul _ _
  mul_smul γ₁ γ₂ x := by
    ext1
    change (γ₁.1 * γ₂.1) • x.val = γ₁.1 • (γ₂.1 • x.val)
    exact mul_smul _ _ _

end InvariantDomain

/-! ### 2. Intrinsic Standard Hyperboloid $\mathbb{H}^{d-1}$ and Convex Cocompactness -/

/-- The upper sheet $\mathbb{H}^{d-1} = \{ x \in \mathbb{R}^{d-1, 1} \mid q(x) = -1,\ x_0 > 0 \}$
of the two-sheeted hyperboloid. -/
abbrev StdHyperboloid (d : ℕ) : Type :=
  { x : LorentzSpace d // lorentzQuadFormStd d x = -1 ∧ 0 < x.1 }

/-- The basepoint $(1, 0) \in \mathbb{H}^{d-1}$. -/
noncomputable def stdHypOrigin (d : ℕ) : StdHyperboloid d :=
  ⟨(1, 0), by simp [lorentzQuadFormStd_apply], one_pos⟩

@[simp]
theorem coe_stdHypOrigin (d : ℕ) : (stdHypOrigin d).1 = (1, 0) := by rfl

/-- Reverse Cauchy–Schwarz on $\mathbb{H}^{d-1}$: $-\langle x, y \rangle \ge 1$ for all
$x, y \in \mathbb{H}^{d-1}$. -/
theorem one_le_neg_lorentzBilinFormStd (d : ℕ) (x y : StdHyperboloid d) :
    1 ≤ -lorentzBilinFormStd d x.1 y.1 := by
  have hx : ∑ i : Fin (d - 1), x.1.2 i ^ 2 = x.1.1 ^ 2 - 1 := by
    have h := x.2.1; rw [lorentzQuadFormStd_apply] at h; linarith
  have hy : ∑ i : Fin (d - 1), y.1.2 i ^ 2 = y.1.1 ^ 2 - 1 := by
    have h := y.2.1; rw [lorentzQuadFormStd_apply] at h; linarith
  have hxs : 0 ≤ ∑ i : Fin (d - 1), x.1.2 i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (x.1.2 i)
  have hys : 0 ≤ ∑ i : Fin (d - 1), y.1.2 i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (y.1.2 i)
  have hx1 : 1 ≤ x.1.1 := by nlinarith [x.2.2]
  have hy1 : 1 ≤ y.1.1 := by nlinarith [y.2.2]
  have hcs : (∑ i : Fin (d - 1), x.1.2 i * y.1.2 i) ^ 2 ≤
      (∑ i : Fin (d - 1), x.1.2 i ^ 2) * (∑ i : Fin (d - 1), y.1.2 i ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x.1.2 i) (fun i ↦ y.1.2 i)
  rw [hx, hy] at hcs
  have hsq : (∑ i : Fin (d - 1), x.1.2 i * y.1.2 i) ^ 2 ≤ (x.1.1 * y.1.1 - 1) ^ 2 := by
    nlinarith [sq_nonneg (x.1.1 - y.1.1)]
  have hxy : 0 ≤ x.1.1 * y.1.1 - 1 := by nlinarith
  have hle : ∑ i : Fin (d - 1), x.1.2 i * y.1.2 i ≤ x.1.1 * y.1.1 - 1 := by nlinarith
  rw [lorentzBilinFormStd_apply]
  linarith

/-- Hyperbolic distance $d(x, y) = \mathrm{arcosh}(-\langle x, y \rangle)$ on
$\mathbb{H}^{d-1}$. -/
noncomputable def stdHypDist (d : ℕ) (x y : StdHyperboloid d) : ℝ :=
  Real.arcosh (-lorentzBilinFormStd d x.1 y.1)

theorem stdHypDist_nonneg (d : ℕ) (x y : StdHyperboloid d) :
    0 ≤ stdHypDist d x y :=
  Real.arcosh_nonneg (one_le_neg_lorentzBilinFormStd d x y)

theorem cosh_stdHypDist (d : ℕ) (x y : StdHyperboloid d) :
    Real.cosh (stdHypDist d x y) = -lorentzBilinFormStd d x.1 y.1 :=
  Real.cosh_arcosh (one_le_neg_lorentzBilinFormStd d x y)

@[simp]
theorem stdHypDist_self (d : ℕ) (x : StdHyperboloid d) :
    stdHypDist d x x = 0 := by
  have hxx : lorentzBilinFormStd d x.1 x.1 = -1 := x.2.1
  rw [stdHypDist, hxx, neg_neg, Real.arcosh_zero]

theorem stdHypDist_comm (d : ℕ) (x y : StdHyperboloid d) :
    stdHypDist d x y = stdHypDist d y x := by
  rw [stdHypDist, stdHypDist, lorentzBilinFormStd_comm]

theorem stdHypDist_eq_zero (d : ℕ) (x y : StdHyperboloid d) :
    stdHypDist d x y = 0 ↔ x = y := by
  constructor
  · intro h
    have h1 : -lorentzBilinFormStd d x.1 y.1 = 1 :=
      (Real.arcosh_eq_zero_iff (one_le_neg_lorentzBilinFormStd d x y)).mp h
    have hx : ∑ i : Fin (d - 1), x.1.2 i ^ 2 = x.1.1 ^ 2 - 1 := by
      have hq := x.2.1; rw [lorentzQuadFormStd_apply] at hq; linarith
    have hy : ∑ i : Fin (d - 1), y.1.2 i ^ 2 = y.1.1 ^ 2 - 1 := by
      have hq := y.2.1; rw [lorentzQuadFormStd_apply] at hq; linarith
    have hsum_xy : ∑ i : Fin (d - 1), x.1.2 i * y.1.2 i = x.1.1 * y.1.1 - 1 := by
      rw [lorentzBilinFormStd_apply] at h1; linarith
    have hcs : (∑ i : Fin (d - 1), x.1.2 i * y.1.2 i) ^ 2 ≤
        (∑ i : Fin (d - 1), x.1.2 i ^ 2) * (∑ i : Fin (d - 1), y.1.2 i ^ 2) :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i ↦ x.1.2 i) (fun i ↦ y.1.2 i)
    rw [hx, hy, hsum_xy] at hcs
    have hfst : x.1.1 = y.1.1 := by nlinarith [sq_nonneg (x.1.1 - y.1.1)]
    have hdiff_sum : ∑ i : Fin (d - 1), (x.1.2 i - y.1.2 i) ^ 2 = 0 := by
      have hexp : ∑ i : Fin (d - 1), (x.1.2 i - y.1.2 i) ^ 2 =
          (∑ i : Fin (d - 1), x.1.2 i ^ 2) + (∑ i : Fin (d - 1), y.1.2 i ^ 2) -
            2 * ∑ i : Fin (d - 1), x.1.2 i * y.1.2 i := by
        rw [Finset.mul_sum, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hexp, hx, hy, hsum_xy, hfst]
      ring
    have hsnd : x.1.2 = y.1.2 := by
      ext i
      have hi := (Finset.sum_eq_zero_iff_of_nonneg
        fun j _ ↦ sq_nonneg (x.1.2 j - y.1.2 j)).mp hdiff_sum i (Finset.mem_univ i)
      exact sub_eq_zero.mp (sq_eq_zero_iff.mp hi)
    exact Subtype.ext (Prod.ext hfst hsnd)
  · rintro rfl
    exact stdHypDist_self d x

/-- Sheet-preserving sign $\varepsilon(A) \in \{1, -1\}$ of $A \in O(d - 1, 1)$. -/
noncomputable def stdTimeSign {d : ℕ} (A : LorentzOrthGroup d) : ℝ :=
  if 0 < (A.1 (1, 0)).1 then 1 else -1

theorem stdTimeSign_eq_one_or_neg_one {d : ℕ} (A : LorentzOrthGroup d) :
    stdTimeSign A = 1 ∨ stdTimeSign A = -1 := by
  dsimp only [stdTimeSign]
  split_ifs <;> simp

@[simp]
theorem stdTimeSign_sq {d : ℕ} (A : LorentzOrthGroup d) : stdTimeSign A ^ 2 = 1 := by
  rcases stdTimeSign_eq_one_or_neg_one A with h | h <;> simp [h]

private theorem fst_ne_zero_of_lorentzQuadFormStd_eq_neg_one {d : ℕ} {v : LorentzSpace d}
    (hv : lorentzQuadFormStd d v = -1) : v.1 ≠ 0 := by
  rw [lorentzQuadFormStd_apply] at hv
  have hsum : 0 ≤ ∑ i : Fin (d - 1), v.2 i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg (v.2 i)
  intro h0
  rw [h0] at hv
  nlinarith

private theorem fst_stdTimeSign_smul_pos {d : ℕ} (A : LorentzOrthGroup d) (x : StdHyperboloid d) :
    0 < (stdTimeSign A • A.1 x.1).1 := by
  have hA := (mem_lorentzOrthGroup_iff A.1).mp A.2
  have hqo : lorentzQuadFormStd d (A.1 (1, 0)) = -1 := by
    rw [hA, lorentzQuadFormStd_apply]; simp
  have hqx : lorentzQuadFormStd d (A.1 x.1) = -1 := by rw [hA, x.2.1]
  let u₁ : LorentzSpace d := stdTimeSign A • A.1 (1, 0)
  let u₂ : LorentzSpace d := stdTimeSign A • A.1 x.1
  have hu₁_q : lorentzQuadFormStd d u₁ = -1 := by
    simp [u₁, lorentzQuadFormStd_smul, hqo]
  have hu₂_q : lorentzQuadFormStd d u₂ = -1 := by
    simp [u₂, lorentzQuadFormStd_smul, hqx]
  have hu₁_pos : 0 < u₁.1 := by
    have hne := fst_ne_zero_of_lorentzQuadFormStd_eq_neg_one hqo
    dsimp only [u₁, stdTimeSign]
    simp only [Prod.smul_fst, smul_eq_mul]
    split_ifs with h
    · linarith
    · push Not at h
      have hneg : (A.1 (1, 0)).1 < 0 := lt_of_le_of_ne h hne
      linarith
  have hu₂_ne : u₂.1 ≠ 0 := fst_ne_zero_of_lorentzQuadFormStd_eq_neg_one hu₂_q
  by_contra hnot
  push Not at hnot
  have hu₂_neg : u₂.1 < 0 := lt_of_le_of_ne hnot hu₂_ne
  let y₁ : StdHyperboloid d := ⟨u₁, hu₁_q, hu₁_pos⟩
  let y₂ : StdHyperboloid d :=
    ⟨-u₂, by rw [← neg_one_smul ℝ u₂, lorentzQuadFormStd_smul, hu₂_q]; norm_num,
      by simp [hu₂_neg]⟩
  have h1 := one_le_neg_lorentzBilinFormStd d y₁ y₂
  have h2 : -lorentzBilinFormStd d y₁.1 y₂.1 = -x.1.1 := by
    change -lorentzBilinFormStd d (stdTimeSign A • A.1 (1, 0)) (-(stdTimeSign A • A.1 x.1)) = _
    rw [map_neg, neg_neg, LinearMap.map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul,
      lorentzBilinFormStd_map_of_mem_lorentzOrthGroup A.2]
    have hsq : stdTimeSign A * stdTimeSign A = 1 := by simpa [sq] using stdTimeSign_sq A
    have hbx : lorentzBilinFormStd d (1, 0) x.1 = -x.1.1 := by
      simp [lorentzBilinFormStd_apply]
    rw [hbx]
    calc stdTimeSign A * (stdTimeSign A * -x.1.1)
        = (stdTimeSign A * stdTimeSign A) * -x.1.1 := by ring
      _ = -x.1.1 := by rw [hsq, one_mul]
  linarith [x.2.2]

/-- The full isometric action of $O(d - 1, 1)$ on $\mathbb{H}^{d-1}$, sending $x$ to
$\varepsilon(A) A x$. -/
noncomputable def stdHypAct {d : ℕ} (A : LorentzOrthGroup d) (x : StdHyperboloid d) :
    StdHyperboloid d :=
  ⟨stdTimeSign A • A.1 x.1,
    by
      have hA := (mem_lorentzOrthGroup_iff A.1).mp A.2
      rw [lorentzQuadFormStd_smul, stdTimeSign_sq, one_mul, hA, x.2.1],
    fst_stdTimeSign_smul_pos A x⟩

@[simp]
theorem coe_stdHypAct {d : ℕ} (A : LorentzOrthGroup d) (x : StdHyperboloid d) :
    (stdHypAct A x).1 = stdTimeSign A • A.1 x.1 := by rfl

@[simp]
theorem stdTimeSign_one (d : ℕ) : stdTimeSign (1 : LorentzOrthGroup d) = 1 := by
  dsimp only [stdTimeSign]
  have h : 0 < ((1 : LorentzOrthGroup d).1 (1, 0)).1 := one_pos
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

@[simp]
theorem stdHypAct_one {d : ℕ} (x : StdHyperboloid d) : stdHypAct 1 x = x := by
  ext1
  change stdTimeSign (1 : LorentzOrthGroup d) • (1 : LorentzOrthGroup d).1 x.1 = x.1
  rw [stdTimeSign_one, one_smul]
  rfl

theorem stdTimeSign_mul {d : ℕ} (A B : LorentzOrthGroup d) :
    stdTimeSign (A * B) = stdTimeSign A * stdTimeSign B := by
  have h1 : 0 < (stdHypAct A (stdHypAct B (stdHypOrigin d))).1.1 :=
    (stdHypAct A (stdHypAct B (stdHypOrigin d))).2.2
  have h2 : 0 < (stdHypAct (A * B) (stdHypOrigin d)).1.1 :=
    (stdHypAct (A * B) (stdHypOrigin d)).2.2
  have h1' : 0 < (stdTimeSign A * stdTimeSign B) * ((A * B).1 (1, 0)).1 := by
    have heq : (stdHypAct A (stdHypAct B (stdHypOrigin d))).1 =
        (stdTimeSign A * stdTimeSign B) • (A * B).1 (1, 0) := by
      simp only [coe_stdHypAct, coe_stdHypOrigin, map_smul, smul_smul]; rfl
    rw [heq, Prod.smul_fst, smul_eq_mul] at h1
    exact h1
  have h2' : 0 < stdTimeSign (A * B) * ((A * B).1 (1, 0)).1 := by
    simpa only [coe_stdHypAct, coe_stdHypOrigin, Prod.smul_fst, smul_eq_mul] using h2
  rcases stdTimeSign_eq_one_or_neg_one (A * B) with hAB | hAB <;>
    rcases stdTimeSign_eq_one_or_neg_one A with hA | hA <;>
    rcases stdTimeSign_eq_one_or_neg_one B with hB | hB <;>
    simp only [hAB, hA, hB] at h1' h2' ⊢ <;> linarith

theorem stdHypAct_mul {d : ℕ} (A B : LorentzOrthGroup d) (x : StdHyperboloid d) :
    stdHypAct (A * B) x = stdHypAct A (stdHypAct B x) := by
  ext1
  simp only [coe_stdHypAct, stdTimeSign_mul, map_smul, smul_smul]
  rfl

theorem stdHypDist_stdHypAct {d : ℕ} (A : LorentzOrthGroup d) (x y : StdHyperboloid d) :
    stdHypDist d (stdHypAct A x) (stdHypAct A y) = stdHypDist d x y := by
  have hb : lorentzBilinFormStd d (stdHypAct A x).1 (stdHypAct A y).1 =
      lorentzBilinFormStd d x.1 y.1 := by
    simp only [coe_stdHypAct, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [lorentzBilinFormStd_map_of_mem_lorentzOrthGroup A.2]
    have hsq : stdTimeSign A * stdTimeSign A = 1 := by simpa [sq] using stdTimeSign_sq A
    calc stdTimeSign A * (stdTimeSign A * lorentzBilinFormStd d x.1 y.1)
        = (stdTimeSign A * stdTimeSign A) * lorentzBilinFormStd d x.1 y.1 := by ring
      _ = lorentzBilinFormStd d x.1 y.1 := by rw [hsq, one_mul]
  rw [stdHypDist, stdHypDist, hb]

private theorem sinh_sq_add_sinh_sq_add_two_mul_cosh (α β : ℝ) :
    Real.sinh α ^ 2 + Real.sinh β ^ 2 +
      2 * Real.sinh α * Real.sinh β * Real.cosh (α + β) = Real.sinh (α + β) ^ 2 := by
  rw [Real.sinh_add, Real.cosh_add]
  have hα := Real.cosh_sq_sub_sinh_sq α
  have hβ := Real.cosh_sq_sub_sinh_sq β
  nlinarith

/-- Unit-speed hyperbolic geodesic segment from $x$ to $y$ in $\mathbb{H}^{d-1}$, parameterized
by $t \in [0, d(x, y)]$. -/
noncomputable def stdHypGeodesic {d : ℕ} (x y : StdHyperboloid d) (t : ℝ)
    (ht0 : 0 ≤ t) (htr : t ≤ stdHypDist d x y) : StdHyperboloid d :=
  if hr : stdHypDist d x y = 0 then x
  else
    let r := stdHypDist d x y
    let a := Real.sinh (r - t) / Real.sinh r
    let b := Real.sinh t / Real.sinh r
    ⟨a • x.1 + b • y.1,
      by
        have hr_pos : 0 < r := lt_of_le_of_ne (stdHypDist_nonneg d x y) (Ne.symm hr)
        have hsr_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
        have hsr_ne : Real.sinh r ≠ 0 := ne_of_gt hsr_pos
        have hbilin : lorentzBilinFormStd d x.1 y.1 = -Real.cosh r := by
          linarith [cosh_stdHypDist d x y]
        rw [lorentzQuadFormStd_add, lorentzQuadFormStd_smul, lorentzQuadFormStd_smul,
          x.2.1, y.2.1, LinearMap.map_smul, LinearMap.map_smul₂, smul_eq_mul, smul_eq_mul,
          hbilin]
        have hid := sinh_sq_add_sinh_sq_add_two_mul_cosh (r - t) t
        have hrt : r - t + t = r := sub_add_cancel r t
        rw [hrt] at hid
        dsimp only [a, b]
        field_simp [hsr_ne]
        linarith,
      by
        have hr_pos : 0 < r := lt_of_le_of_ne (stdHypDist_nonneg d x y) (Ne.symm hr)
        have hsr_pos : 0 < Real.sinh r := Real.sinh_pos_iff.mpr hr_pos
        have ha_nn : 0 ≤ a := div_nonneg (Real.sinh_nonneg_iff.mpr (sub_nonneg.mpr htr))
          (le_of_lt hsr_pos)
        have hb_nn : 0 ≤ b := div_nonneg (Real.sinh_nonneg_iff.mpr ht0) (le_of_lt hsr_pos)
        simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]
        rcases eq_or_lt_of_le ht0 with rfl | ht_pos
        · have ha_pos : 0 < a := by
            dsimp only [a]
            rw [sub_zero, div_self (ne_of_gt hsr_pos)]
            exact one_pos
          nlinarith [x.2.2, y.2.2]
        · have hb_pos : 0 < b := div_pos (Real.sinh_pos_iff.mpr ht_pos) hsr_pos
          nlinarith [x.2.2, y.2.2]⟩

/-- Geodesic convexity of a subset $C \subseteq \mathbb{H}^{d-1}$. -/
def StdIsGeodesicallyConvex {d : ℕ} (C : Set (StdHyperboloid d)) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ t (ht0 : 0 ≤ t) (htr : t ≤ stdHypDist d x y),
    stdHypGeodesic x y t ht0 htr ∈ C

/-- Discreteness of a subgroup $\Gamma_0 \le O(d - 1, 1)$ in terms of finite orbit balls in
$\mathbb{H}^{d-1}$. -/
def StdIsDiscreteLorentzSubgroup {d : ℕ} (Γ₀ : Subgroup (LorentzOrthGroup d)) : Prop :=
  ∀ B : ℝ, { A : Γ₀ | stdHypDist d (stdHypOrigin d) (stdHypAct A.1 (stdHypOrigin d)) ≤ B }.Finite

/-- Convex cocompactness of a subgroup $\Gamma_0 \le O(d - 1, 1)$ acting on $\mathbb{H}^{d-1}$:
$\Gamma_0$ is discrete and preserves a nonempty closed geodesically convex subset
$C \subseteq \mathbb{H}^{d-1}$ with compact quotient. -/
def StdIsConvexCocompact (d : ℕ) (Γ₀ : Subgroup (LorentzOrthGroup d)) : Prop :=
  StdIsDiscreteLorentzSubgroup Γ₀ ∧
    ∃ (C K : Set (StdHyperboloid d)),
      C.Nonempty ∧ IsClosed C ∧ StdIsGeodesicallyConvex C ∧
      (∀ A ∈ Γ₀, ∀ x ∈ C, stdHypAct A x ∈ C) ∧
      IsCompact K ∧ C ⊆ ⋃ A : Γ₀, (stdHypAct A.1) '' K

theorem stdHypGeodesic_self {d : ℕ} (x : StdHyperboloid d) (t : ℝ)
    (ht0 : 0 ≤ t) (htr : t ≤ stdHypDist d x x) :
    stdHypGeodesic x x t ht0 htr = x := by
  dsimp only [stdHypGeodesic]
  split_ifs with hr
  · rfl
  · exact absurd (stdHypDist_self d x) hr

theorem coe_stdHypGeodesic_of_ne {d : ℕ} {x y : StdHyperboloid d} (hxy : x ≠ y) (t : ℝ)
    (ht0 : 0 ≤ t) (htr : t ≤ stdHypDist d x y) :
    (stdHypGeodesic x y t ht0 htr).1 =
      (Real.sinh (stdHypDist d x y - t) / Real.sinh (stdHypDist d x y)) • x.1 +
      (Real.sinh t / Real.sinh (stdHypDist d x y)) • y.1 := by
  dsimp only [stdHypGeodesic]
  split_ifs with hr
  · exact absurd ((stdHypDist_eq_zero d x y).mp hr) hxy
  · rfl

theorem stdIsGeodesicallyConvex_iff {d : ℕ} (C : Set (StdHyperboloid d)) :
    StdIsGeodesicallyConvex C ↔
      ∀ x ∈ C, ∀ y ∈ C, ∀ t (ht0 : 0 ≤ t) (htr : t ≤ stdHypDist d x y),
        stdHypGeodesic x y t ht0 htr ∈ C := by rfl

theorem stdIsDiscreteLorentzSubgroup_iff {d : ℕ} (Γ₀ : Subgroup (LorentzOrthGroup d)) :
    StdIsDiscreteLorentzSubgroup Γ₀ ↔
      ∀ B : ℝ,
        { A : Γ₀ | stdHypDist d (stdHypOrigin d) (stdHypAct A.1 (stdHypOrigin d)) ≤ B }.Finite :=
  by rfl

theorem stdHypDist_def (d : ℕ) (x y : StdHyperboloid d) :
    stdHypDist d x y = Real.arcosh (-lorentzBilinFormStd d x.1 y.1) := by rfl

theorem stdTimeSign_def {d : ℕ} (A : LorentzOrthGroup d) :
    stdTimeSign A = if 0 < (A.1 (1, 0)).1 then 1 else -1 := by rfl

theorem stdIsConvexCocompact_iff (d : ℕ) (Γ₀ : Subgroup (LorentzOrthGroup d)) :
    StdIsConvexCocompact d Γ₀ ↔
      StdIsDiscreteLorentzSubgroup Γ₀ ∧
        ∃ (C K : Set (StdHyperboloid d)),
          C.Nonempty ∧ IsClosed C ∧ StdIsGeodesicallyConvex C ∧
          (∀ A ∈ Γ₀, ∀ x ∈ C, stdHypAct A x ∈ C) ∧
          IsCompact K ∧ C ⊆ ⋃ A : Γ₀, (stdHypAct A.1) '' K := by rfl

/-! ### 3. Explicit Isometry with `stdOppositeFrame (d - 2)` and Horoball Embedding -/

private theorem mem_stdLorentzSubspace_iff (n : ℕ) (v : AmbientSpace n) :
    v ∈ (stdOppositeFrame n).lorentzSubspace ↔ v (idxX1 n) = 0 ∧ v (idxY1 n) = 0 := by
  rw [OppositeFrame.mem_lorentzSubspace_iff, stdOppositeFrame_e, stdOppositeFrame_f,
    bilinForm_apply, bilinForm_apply]
  have he : (1 / 2 : ℝ) * (EuclideanSpace.single (idxX1 n) (1 : ℝ) (idxX1 n) * v (idxY1 n) +
        EuclideanSpace.single (idxX1 n) (1 : ℝ) (idxY1 n) * v (idxX1 n)) +
      (1 / 2 : ℝ) * (EuclideanSpace.single (idxX1 n) (1 : ℝ) (idxX2 n) * v (idxY2 n) +
        EuclideanSpace.single (idxX1 n) (1 : ℝ) (idxY2 n) * v (idxX2 n)) +
      ∑ i : Fin n, EuclideanSpace.single (idxX1 n) (1 : ℝ) (idxZ n i) * v (idxZ n i) =
      (1 / 2 : ℝ) * v (idxY1 n) := by
    simp
  have hf : (1 / 2 : ℝ) * (EuclideanSpace.single (idxY1 n) (2 : ℝ) (idxX1 n) * v (idxY1 n) +
        EuclideanSpace.single (idxY1 n) (2 : ℝ) (idxY1 n) * v (idxX1 n)) +
      (1 / 2 : ℝ) * (EuclideanSpace.single (idxY1 n) (2 : ℝ) (idxX2 n) * v (idxY2 n) +
        EuclideanSpace.single (idxY1 n) (2 : ℝ) (idxY2 n) * v (idxX2 n)) +
      ∑ i : Fin n, EuclideanSpace.single (idxY1 n) (2 : ℝ) (idxZ n i) * v (idxZ n i) =
      v (idxX1 n) := by
    simp
  rw [he, hf]
  constructor
  · rintro ⟨hy, hx⟩; exact ⟨hx, by linarith⟩
  · rintro ⟨hx, hy⟩; exact ⟨by linarith, hx⟩

private noncomputable def stdLorentzIsoFun (d : ℕ) (hd : 2 ≤ d) (u : LorentzSpace d) :
    AmbientSpace (d - 2) :=
  WithLp.toLp 2 fun k ↦
    match k with
    | Sum.inl _ => 0
    | Sum.inr (Sum.inl 0) => u.2 ⟨0, by omega⟩ - u.1
    | Sum.inr (Sum.inl 1) => u.2 ⟨0, by omega⟩ + u.1
    | Sum.inr (Sum.inr i) => u.2 ⟨i.1 + 1, by omega⟩

private theorem stdLorentzIsoFun_idxX1 (d : ℕ) (hd : 2 ≤ d) (u : LorentzSpace d) :
    stdLorentzIsoFun d hd u (idxX1 (d - 2)) = 0 := by rfl

private theorem stdLorentzIsoFun_idxY1 (d : ℕ) (hd : 2 ≤ d) (u : LorentzSpace d) :
    stdLorentzIsoFun d hd u (idxY1 (d - 2)) = 0 := by rfl

private theorem stdLorentzIsoFun_idxX2 (d : ℕ) (hd : 2 ≤ d) (u : LorentzSpace d) :
    stdLorentzIsoFun d hd u (idxX2 (d - 2)) = u.2 ⟨0, by omega⟩ - u.1 := by rfl

private theorem stdLorentzIsoFun_idxY2 (d : ℕ) (hd : 2 ≤ d) (u : LorentzSpace d) :
    stdLorentzIsoFun d hd u (idxY2 (d - 2)) = u.2 ⟨0, by omega⟩ + u.1 := by rfl

private theorem stdLorentzIsoFun_idxZ (d : ℕ) (hd : 2 ≤ d) (u : LorentzSpace d)
    (i : Fin (d - 2)) :
    stdLorentzIsoFun d hd u (idxZ (d - 2) i) = u.2 ⟨i.1 + 1, by omega⟩ := by rfl

private noncomputable def stdLorentzIsoInvFun (d : ℕ) (hd : 2 ≤ d)
    (w : (stdOppositeFrame (d - 2)).lorentzSubspace) : LorentzSpace d :=
  ((w.1 (idxY2 (d - 2)) - w.1 (idxX2 (d - 2))) / 2,
    WithLp.toLp 2 fun j : Fin (d - 1) ↦
      if h : j.1 = 0 then (w.1 (idxY2 (d - 2)) + w.1 (idxX2 (d - 2))) / 2
      else w.1 (idxZ (d - 2) ⟨j.1 - 1, by omega⟩))

/-- Explicit linear isometry between the standard Lorentzian space $\mathbb{R}^{d-1, 1}$ and the
codimension-two Lorentzian subspace `(stdOppositeFrame (d - 2)).lorentzSubspace` for $d \ge 2$. -/
noncomputable def stdLorentzIso (d : ℕ) (hd : 2 ≤ d) :
    LorentzSpace d ≃ₗ[ℝ] (stdOppositeFrame (d - 2)).lorentzSubspace where
  toFun u := ⟨stdLorentzIsoFun d hd u, (mem_stdLorentzSubspace_iff (d - 2) _).mpr ⟨rfl, rfl⟩⟩
  map_add' u v := by
    ext k
    rcases k with (i | (i | i))
    · fin_cases i <;> simp [stdLorentzIsoFun]
    · fin_cases i
      · change (u.2 ⟨0, by omega⟩ + v.2 ⟨0, by omega⟩) - (u.1 + v.1) =
          (u.2 ⟨0, by omega⟩ - u.1) + (v.2 ⟨0, by omega⟩ - v.1)
        ring
      · change (u.2 ⟨0, by omega⟩ + v.2 ⟨0, by omega⟩) + (u.1 + v.1) =
          (u.2 ⟨0, by omega⟩ + u.1) + (v.2 ⟨0, by omega⟩ + v.1)
        ring
    · rfl
  map_smul' c u := by
    ext k
    rcases k with (i | (i | i))
    · fin_cases i <;> simp [stdLorentzIsoFun]
    · fin_cases i
      · change c * u.2 ⟨0, by omega⟩ - c * u.1 = c * (u.2 ⟨0, by omega⟩ - u.1)
        ring
      · change c * u.2 ⟨0, by omega⟩ + c * u.1 = c * (u.2 ⟨0, by omega⟩ + u.1)
        ring
    · rfl
  invFun := stdLorentzIsoInvFun d hd
  left_inv u := by
    refine Prod.ext ?_ ?_
    · change ((u.2 ⟨0, by omega⟩ + u.1) - (u.2 ⟨0, by omega⟩ - u.1)) / 2 = u.1
      ring
    · ext j
      change (if h : j.1 = 0 then ((u.2 ⟨0, by omega⟩ + u.1) + (u.2 ⟨0, by omega⟩ - u.1)) / 2
        else u.2 ⟨j.1 - 1 + 1, by omega⟩) = u.2 j
      split_ifs with h
      · have hj : (⟨0, by omega⟩ : Fin (d - 1)) = j := Fin.ext h.symm
        rw [hj]; ring
      · have hj : (⟨j.1 - 1 + 1, by omega⟩ : Fin (d - 1)) = j := Fin.ext (by dsimp only; omega)
        rw [hj]
  right_inv w := by
    have hmem := (mem_stdLorentzSubspace_iff (d - 2) w.1).mp w.2
    ext k
    rcases k with (i | (i | i))
    · fin_cases i
      · exact hmem.1.symm
      · exact hmem.2.symm
    · fin_cases i
      · change (w.1 (idxY2 (d - 2)) + w.1 (idxX2 (d - 2))) / 2 -
          (w.1 (idxY2 (d - 2)) - w.1 (idxX2 (d - 2))) / 2 = w.1 (idxX2 (d - 2))
        ring
      · change (w.1 (idxY2 (d - 2)) + w.1 (idxX2 (d - 2))) / 2 +
          (w.1 (idxY2 (d - 2)) - w.1 (idxX2 (d - 2))) / 2 = w.1 (idxY2 (d - 2))
        ring
    · change (if h : i.1 + 1 = 0 then (w.1 (idxY2 (d - 2)) + w.1 (idxX2 (d - 2))) / 2
        else w.1 (idxZ (d - 2) ⟨i.1 + 1 - 1, by omega⟩)) = w.1 (idxZ (d - 2) i)
      rw [dite_eq_right (fun h ↦ False.elim (Nat.succ_ne_zero i.1 h))]
      have hi : (⟨i.1 + 1 - 1, by omega⟩ : Fin (d - 2)) = i := Fin.ext (by dsimp only; omega)
      rw [hi]

private theorem fin_sum_split {d : ℕ} (hd : 2 ≤ d) (f : Fin (d - 1) → ℝ) :
    ∑ j : Fin (d - 1), f j =
      f ⟨0, by omega⟩ + ∑ i : Fin (d - 2), f ⟨i.1 + 1, by omega⟩ := by
  have hlen : d - 1 = (d - 2) + 1 := by omega
  let e : Fin ((d - 2) + 1) ≃ Fin (d - 1) := finCongr hlen.symm
  rw [← Equiv.sum_comp e f, Fin.sum_univ_succ]
  rfl

theorem stdLorentzIso_quadForm (d : ℕ) (hd : 2 ≤ d) (v : LorentzSpace d) :
    (stdOppositeFrame (d - 2)).lorentzQuadForm (stdLorentzIso d hd v) =
      lorentzQuadFormStd d v := by
  rw [OppositeFrame.lorentzQuadForm_apply, quadForm_apply, lorentzQuadFormStd_apply]
  change stdLorentzIsoFun d hd v (idxX1 (d - 2)) * stdLorentzIsoFun d hd v (idxY1 (d - 2)) +
    stdLorentzIsoFun d hd v (idxX2 (d - 2)) * stdLorentzIsoFun d hd v (idxY2 (d - 2)) +
    ∑ i : Fin (d - 2), stdLorentzIsoFun d hd v (idxZ (d - 2) i) ^ 2 = _
  rw [stdLorentzIsoFun_idxX1, stdLorentzIsoFun_idxY1, stdLorentzIsoFun_idxX2,
    stdLorentzIsoFun_idxY2, fin_sum_split hd (fun j ↦ v.2 j ^ 2)]
  have hsum : ∑ i : Fin (d - 2), stdLorentzIsoFun d hd v (idxZ (d - 2) i) ^ 2 =
      ∑ i : Fin (d - 2), v.2 ⟨i.1 + 1, by omega⟩ ^ 2 :=
    Finset.sum_congr rfl fun i _ ↦ by rw [stdLorentzIsoFun_idxZ]
  rw [hsum]
  ring

theorem stdLorentzIso_bilinForm (d : ℕ) (hd : 2 ≤ d) (u v : LorentzSpace d) :
    bilinForm (d - 2) (stdLorentzIso d hd u).1 (stdLorentzIso d hd v).1 =
      lorentzBilinFormStd d u v := by
  have huv := stdLorentzIso_quadForm d hd (u + v)
  have hu := stdLorentzIso_quadForm d hd u
  have hv := stdLorentzIso_quadForm d hd v
  simp only [OppositeFrame.lorentzQuadForm_apply, map_add, Submodule.coe_add, quadForm_add,
    lorentzQuadFormStd_add] at huv hu hv
  linarith

/-- The linear isometry `stdLorentzIso d hd` promoted to a homeomorphism. -/
noncomputable def stdLorentzIso_homeomorph (d : ℕ) (hd : 2 ≤ d) :
    LorentzSpace d ≃ₜ (stdOppositeFrame (d - 2)).lorentzSubspace where
  toEquiv := (stdLorentzIso d hd).toEquiv
  continuous_toFun := (stdLorentzIso d hd).toLinearMap.continuous_of_finiteDimensional
  continuous_invFun := (stdLorentzIso d hd).symm.toLinearMap.continuous_of_finiteDimensional

/-- The group isomorphism $O(d - 1, 1) \simeq^* O(V', q')$ induced by `stdLorentzIso d hd`. -/
noncomputable def stdLorentzOrthIso (d : ℕ) (hd : 2 ≤ d) :
    LorentzOrthGroup d ≃* (stdOppositeFrame (d - 2)).LorentzOrthogonalGroup where
  toFun A :=
    ⟨(stdLorentzIso d hd).symm.trans (A.1.trans (stdLorentzIso d hd)), by
      rw [OppositeFrame.mem_lorentzOrthogonalGroup_iff, OppositeFrame.isLorentzOrthogonal_iff]
      intro w
      change (stdOppositeFrame (d - 2)).lorentzQuadForm
        (stdLorentzIso d hd (A.1 ((stdLorentzIso d hd).symm w))) = _
      rw [stdLorentzIso_quadForm, (mem_lorentzOrthGroup_iff A.1).mp A.2,
        ← stdLorentzIso_quadForm d hd ((stdLorentzIso d hd).symm w),
        LinearEquiv.apply_symm_apply]⟩
  invFun B :=
    ⟨(stdLorentzIso d hd).trans (B.1.trans (stdLorentzIso d hd).symm), by
      rw [mem_lorentzOrthGroup_iff]
      intro v
      change lorentzQuadFormStd d ((stdLorentzIso d hd).symm (B.1 (stdLorentzIso d hd v))) = _
      rw [← stdLorentzIso_quadForm d hd, LinearEquiv.apply_symm_apply,
        (OppositeFrame.isLorentzOrthogonal_iff _ _).mp
          ((OppositeFrame.mem_lorentzOrthogonalGroup_iff _ _).mp B.2),
        stdLorentzIso_quadForm]⟩
  left_inv A := by
    refine Subtype.ext (LinearEquiv.ext fun v ↦ ?_)
    change (stdLorentzIso d hd).symm (stdLorentzIso d hd (A.1 ((stdLorentzIso d hd).symm
      (stdLorentzIso d hd v)))) = A.1 v
    simp
  right_inv B := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    change stdLorentzIso d hd ((stdLorentzIso d hd).symm (B.1 (stdLorentzIso d hd
      ((stdLorentzIso d hd).symm w)))) = B.1 w
    simp
  map_mul' A₁ A₂ := by
    refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
    change stdLorentzIso d hd (A₁.1 (A₂.1 ((stdLorentzIso d hd).symm w))) =
      stdLorentzIso d hd (A₁.1 ((stdLorentzIso d hd).symm
        (stdLorentzIso d hd (A₂.1 ((stdLorentzIso d hd).symm w)))))
    simp

@[simp]
theorem stdLorentzOrthIso_apply (d : ℕ) (hd : 2 ≤ d) (A : LorentzOrthGroup d)
    (w : (stdOppositeFrame (d - 2)).lorentzSubspace) :
    (stdLorentzOrthIso d hd A).1 w = stdLorentzIso d hd (A.1 ((stdLorentzIso d hd).symm w)) := by
  rfl

/-- Sign $\pm 1$ aligning the upper sheet $\mathbb{H}^{d-1}$ with the sheet containing
`(stdOppositeFrame (d - 2)).timelikeVec`. -/
noncomputable def stdSheetSign (d : ℕ) (hd : 2 ≤ d) : ℝ :=
  if bilinForm (d - 2) (stdOppositeFrame (d - 2)).timelikeVec.1
      (stdLorentzIso d hd (1, 0)).1 < 0 then 1 else -1

private theorem stdSheetSign_eq_one_or_neg_one (d : ℕ) (hd : 2 ≤ d) :
    stdSheetSign d hd = 1 ∨ stdSheetSign d hd = -1 := by
  dsimp only [stdSheetSign]
  split_ifs <;> simp

private theorem stdSheetSign_sq (d : ℕ) (hd : 2 ≤ d) : stdSheetSign d hd ^ 2 = 1 := by
  rcases stdSheetSign_eq_one_or_neg_one d hd with h | h <;> simp [h]

private theorem bilinForm_timelikeVec_stdSheetSign_neg (d : ℕ) (hd : 2 ≤ d)
    (x : StdHyperboloid d) :
    bilinForm (d - 2) (stdOppositeFrame (d - 2)).timelikeVec.1
      (stdSheetSign d hd • stdLorentzIso d hd x.1).1 < 0 := by
  let F := stdOppositeFrame (d - 2)
  have hqo : quadForm (d - 2) (stdLorentzIso d hd (1, 0)).1 = -1 := by
    have h := stdLorentzIso_quadForm d hd (1, 0)
    rw [OppositeFrame.lorentzQuadForm_apply, lorentzQuadFormStd_apply] at h
    simpa using h
  have hqx : quadForm (d - 2) (stdLorentzIso d hd x.1).1 = -1 := by
    have h := stdLorentzIso_quadForm d hd x.1
    rw [OppositeFrame.lorentzQuadForm_apply, x.2.1] at h
    exact h
  let u₁ : F.lorentzSubspace := stdSheetSign d hd • stdLorentzIso d hd (1, 0)
  let u₂ : F.lorentzSubspace := stdSheetSign d hd • stdLorentzIso d hd x.1
  have hu₁_q : quadForm (d - 2) u₁.1 = -1 := by
    simp [u₁, quadForm_smul, stdSheetSign_sq, hqo]
  have hu₂_q : quadForm (d - 2) u₂.1 = -1 := by
    simp [u₂, quadForm_smul, stdSheetSign_sq, hqx]
  have hne_of_q : ∀ w : F.lorentzSubspace, quadForm (d - 2) w.1 = -1 →
      bilinForm (d - 2) F.timelikeVec.1 w.1 ≠ 0 := by
    intro w hw h0
    linarith [F.quadForm_nonneg_of_ortho_timelikeVec h0]
  have hu₁_neg : bilinForm (d - 2) F.timelikeVec.1 u₁.1 < 0 := by
    have hne := hne_of_q (stdLorentzIso d hd (1, 0)) hqo
    dsimp only [u₁, stdSheetSign, F]
    simp only [Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul]
    split_ifs with h
    · linarith
    · push Not at h
      have hpos : 0 < bilinForm (d - 2) (stdOppositeFrame (d - 2)).timelikeVec.1
          (stdLorentzIso d hd (1, 0)).1 := lt_of_le_of_ne h (Ne.symm hne)
      linarith
  have hu₂_ne : bilinForm (d - 2) F.timelikeVec.1 u₂.1 ≠ 0 := hne_of_q u₂ hu₂_q
  by_contra hnot
  push Not at hnot
  have hu₂_pos : 0 < bilinForm (d - 2) F.timelikeVec.1 u₂.1 := lt_of_le_of_ne hnot (Ne.symm hu₂_ne)
  let y₁ : F.Hyperboloid := ⟨u₁, hu₁_q, hu₁_neg⟩
  let y₂ : F.Hyperboloid := ⟨-u₂, by simp [hu₂_q], by simp; linarith⟩
  have h1 := F.one_le_neg_bilinForm y₁ y₂
  have h2 : -bilinForm (d - 2) y₁.1.1 y₂.1.1 = -x.1.1 := by
    change -bilinForm (d - 2) (stdSheetSign d hd • stdLorentzIso d hd (1, 0)).1
      (-(stdSheetSign d hd • stdLorentzIso d hd x.1)).1 = _
    simp only [Submodule.coe_neg, Submodule.coe_smul, map_neg, neg_neg, LinearMap.map_smul,
      LinearMap.smul_apply, smul_eq_mul]
    rw [stdLorentzIso_bilinForm]
    have hsq : stdSheetSign d hd * stdSheetSign d hd = 1 := by
      simpa [sq] using stdSheetSign_sq d hd
    have hbx : lorentzBilinFormStd d (1, 0) x.1 = -x.1.1 := by
      simp [lorentzBilinFormStd_apply]
    rw [hbx]
    calc stdSheetSign d hd * (stdSheetSign d hd * -x.1.1)
        = (stdSheetSign d hd * stdSheetSign d hd) * -x.1.1 := by ring
      _ = -x.1.1 := by rw [hsq, one_mul]
  linarith [x.2.2]

/-- Sheet-preserving isometric homeomorphism between the intrinsic hyperboloid $\mathbb{H}^{d-1}$
and `(stdOppositeFrame (d - 2)).Hyperboloid`. -/
noncomputable def stdHyperboloidHomeomorph (d : ℕ) (hd : 2 ≤ d) :
    StdHyperboloid d ≃ₜ (stdOppositeFrame (d - 2)).Hyperboloid where
  toFun x :=
    ⟨stdSheetSign d hd • stdLorentzIso d hd x.1,
      by
        have hq : quadForm (d - 2) (stdLorentzIso d hd x.1).1 = -1 := by
          have h := stdLorentzIso_quadForm d hd x.1
          rw [OppositeFrame.lorentzQuadForm_apply, x.2.1] at h
          exact h
        simp [quadForm_smul, stdSheetSign_sq, hq],
      bilinForm_timelikeVec_stdSheetSign_neg d hd x⟩
  invFun y :=
    ⟨stdSheetSign d hd • (stdLorentzIso d hd).symm y.1,
      by
        rw [lorentzQuadFormStd_smul, stdSheetSign_sq, one_mul,
          ← stdLorentzIso_quadForm d hd, LinearEquiv.apply_symm_apply,
          OppositeFrame.lorentzQuadForm_apply, y.2.1],
      by
        let F := stdOppositeFrame (d - 2)
        let o : F.Hyperboloid :=
          ⟨stdSheetSign d hd • stdLorentzIso d hd (1, 0),
            by
              have h := stdLorentzIso_quadForm d hd (1, 0)
              rw [OppositeFrame.lorentzQuadForm_apply, lorentzQuadFormStd_apply] at h
              simp only [Submodule.coe_smul, quadForm_smul, stdSheetSign_sq, one_mul]
              simpa using h,
            bilinForm_timelikeVec_stdSheetSign_neg d hd (stdHypOrigin d)⟩
        have h1 := F.one_le_neg_bilinForm o y
        have h2 : -bilinForm (d - 2) o.1.1 y.1.1 =
            (stdSheetSign d hd • (stdLorentzIso d hd).symm y.1).1 := by
          have hiso := stdLorentzIso_bilinForm d hd (1, 0) ((stdLorentzIso d hd).symm y.1)
          rw [LinearEquiv.apply_symm_apply] at hiso
          change -bilinForm (d - 2) (stdSheetSign d hd • stdLorentzIso d hd (1, 0)).1 y.1.1 = _
          rw [Submodule.coe_smul, LinearMap.map_smul₂, smul_eq_mul, hiso]
          simp [lorentzBilinFormStd_apply]
        linarith⟩
  left_inv x := by
    ext1
    change stdSheetSign d hd • (stdLorentzIso d hd).symm
      (stdSheetSign d hd • stdLorentzIso d hd x.1) = x.1
    rw [map_smul, LinearEquiv.symm_apply_apply, smul_smul]
    have hsq : stdSheetSign d hd * stdSheetSign d hd = 1 := by
      simpa [sq] using stdSheetSign_sq d hd
    rw [hsq, one_smul]
  right_inv y := by
    ext1
    change stdSheetSign d hd • stdLorentzIso d hd
      (stdSheetSign d hd • (stdLorentzIso d hd).symm y.1) = y.1
    rw [map_smul, LinearEquiv.apply_symm_apply, smul_smul]
    have hsq : stdSheetSign d hd * stdSheetSign d hd = 1 := by
      simpa [sq] using stdSheetSign_sq d hd
    rw [hsq, one_smul]
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((stdLorentzIso_homeomorph d hd).continuous.comp continuous_subtype_val).const_smul
      (stdSheetSign d hd)
  continuous_invFun := by
    refine Continuous.subtype_mk ?_ _
    exact ((stdLorentzIso_homeomorph d hd).symm.continuous.comp continuous_subtype_val).const_smul
      (stdSheetSign d hd)

theorem stdHyperboloidHomeomorph_val (d : ℕ) (hd : 2 ≤ d) (x : StdHyperboloid d) :
    (stdHyperboloidHomeomorph d hd x).1 = stdSheetSign d hd • stdLorentzIso d hd x.1 := by rfl

theorem stdHyperboloidHomeomorph_dist (d : ℕ) (hd : 2 ≤ d) (x y : StdHyperboloid d) :
    (stdOppositeFrame (d - 2)).hypDist
      (stdHyperboloidHomeomorph d hd x) (stdHyperboloidHomeomorph d hd y) =
      stdHypDist d x y := by
  let F := stdOppositeFrame (d - 2)
  have hb : bilinForm (d - 2) (stdHyperboloidHomeomorph d hd x).1.1
      (stdHyperboloidHomeomorph d hd y).1.1 = lorentzBilinFormStd d x.1 y.1 := by
    rw [stdHyperboloidHomeomorph_val, stdHyperboloidHomeomorph_val]
    simp only [Submodule.coe_smul, LinearMap.map_smul, LinearMap.smul_apply, smul_eq_mul]
    rw [stdLorentzIso_bilinForm]
    have hsq : stdSheetSign d hd * stdSheetSign d hd = 1 := by
      simpa [sq] using stdSheetSign_sq d hd
    calc stdSheetSign d hd * (stdSheetSign d hd * lorentzBilinFormStd d x.1 y.1)
        = (stdSheetSign d hd * stdSheetSign d hd) * lorentzBilinFormStd d x.1 y.1 := by ring
      _ = lorentzBilinFormStd d x.1 y.1 := by rw [hsq, one_mul]
  rw [← Real.arcosh_cosh (F.hypDist_nonneg _ _), F.cosh_hypDist, hb, stdHypDist]

theorem stdHyperboloidHomeomorph_act (d : ℕ) (hd : 2 ≤ d) (A : LorentzOrthGroup d)
    (x : StdHyperboloid d) :
    (stdOppositeFrame (d - 2)).hypAct (stdLorentzOrthIso d hd A)
      (stdHyperboloidHomeomorph d hd x) =
      stdHyperboloidHomeomorph d hd (stdHypAct A x) := by
  let F := stdOppositeFrame (d - 2)
  have hsign : F.timeSign (stdLorentzOrthIso d hd A) = stdTimeSign A := by
    let y₁ := F.hypAct (stdLorentzOrthIso d hd A)
      (stdHyperboloidHomeomorph d hd (stdHypOrigin d))
    let y₂ := stdHyperboloidHomeomorph d hd (stdHypAct A (stdHypOrigin d))
    have hy₁ : bilinForm (d - 2) F.timelikeVec.1 y₁.1.1 < 0 := y₁.2.2
    have hy₂ : bilinForm (d - 2) F.timelikeVec.1 y₂.1.1 < 0 := y₂.2.2
    have heq₁ : y₁.1 = (F.timeSign (stdLorentzOrthIso d hd A) * stdSheetSign d hd) •
        stdLorentzIso d hd (A.1 (1, 0)) := by
      dsimp only [y₁]
      rw [F.coe_hypAct, stdHyperboloidHomeomorph_val, coe_stdHypOrigin, map_smul,
        stdLorentzOrthIso_apply, LinearEquiv.symm_apply_apply, smul_smul]
    have heq₂ : y₂.1 = (stdTimeSign A * stdSheetSign d hd) •
        stdLorentzIso d hd (A.1 (1, 0)) := by
      dsimp only [y₂]
      rw [stdHyperboloidHomeomorph_val, coe_stdHypAct, coe_stdHypOrigin, map_smul, smul_smul,
        mul_comm]
    rw [heq₁, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul] at hy₁
    rw [heq₂, Submodule.coe_smul, LinearMap.map_smul, smul_eq_mul] at hy₂
    rcases F.timeSign_eq_one_or_neg_one (stdLorentzOrthIso d hd A) with h1 | h1 <;>
      rcases stdTimeSign_eq_one_or_neg_one A with h2 | h2 <;>
      simp only [h1, h2] at hy₁ hy₂ ⊢ <;> linarith
  ext1
  rw [F.coe_hypAct, stdHyperboloidHomeomorph_val, stdHyperboloidHomeomorph_val, coe_stdHypAct,
    hsign, map_smul, map_smul, stdLorentzOrthIso_apply, LinearEquiv.symm_apply_apply,
    smul_smul, smul_smul, mul_comm]

private theorem liftLorentzOrthogonal_one_eq {n : ℕ} (F : OppositeFrame n) :
    F.liftLorentzOrthogonal 1 = 1 := by
  refine Subtype.ext (LinearEquiv.ext fun u ↦ ?_)
  rw [F.liftLorentzOrthogonal_apply]
  exact (F.decomp_eq u).symm

private theorem liftLorentzOrthogonal_mul_eq {n : ℕ} (F : OppositeFrame n)
    (A₁ A₂ : F.LorentzOrthogonalGroup) :
    F.liftLorentzOrthogonal (A₁ * A₂) =
      F.liftLorentzOrthogonal A₁ * F.liftLorentzOrthogonal A₂ := by
  refine Subtype.ext (LinearEquiv.ext fun u ↦ ?_)
  change (F.liftLorentzOrthogonal (A₁ * A₂)).1 u =
    (F.liftLorentzOrthogonal A₁).1 ((F.liftLorentzOrthogonal A₂).1 u)
  conv_lhs => rw [F.decomp_eq u]
  conv_rhs => rw [F.decomp_eq u]
  simp only [map_add, map_smul, F.liftLorentzOrthogonal_apply_e, F.liftLorentzOrthogonal_apply_f,
    F.liftLorentzOrthogonal_apply_coe]
  rfl

/-- The injective group homomorphism embedding $\mathbb{R}^d \rtimes O(d - 1, 1)$ into the horoball
stabilizer `(stdOppositeFrame (d - 2)).HoroballStabilizer` for $d \ge 2$. -/
noncomputable def stdHoroballEmbed (d : ℕ) (hd : 2 ≤ d) :
    LorentzAffineGroup d →* (stdOppositeFrame (d - 2)).HoroballStabilizer where
  toFun g :=
    ⟨(stdOppositeFrame (d - 2)).shearOrth (stdLorentzIso d hd g.transl) *
        (stdOppositeFrame (d - 2)).liftLorentzOrthogonal (stdLorentzOrthIso d hd g.lin),
      (stdOppositeFrame (d - 2)).HoroballStabilizer.mul_mem
        ((stdOppositeFrame (d - 2)).shearOrth_mem_horoballStabilizer _)
        ((stdOppositeFrame (d - 2)).liftLorentzOrthogonal_mem_horoballStabilizer _)⟩
  map_one' := by
    ext1
    change (stdOppositeFrame (d - 2)).shearOrth (stdLorentzIso d hd 0) *
      (stdOppositeFrame (d - 2)).liftLorentzOrthogonal (stdLorentzOrthIso d hd 1) = 1
    rw [map_zero, map_one, OppositeFrame.shearOrth_zero, liftLorentzOrthogonal_one_eq, mul_one]
  map_mul' g₁ g₂ := by
    let F := stdOppositeFrame (d - 2)
    ext1
    change F.shearOrth (stdLorentzIso d hd (g₁.transl + g₁.lin.1 g₂.transl)) *
      F.liftLorentzOrthogonal (stdLorentzOrthIso d hd (g₁.lin * g₂.lin)) =
      (F.shearOrth (stdLorentzIso d hd g₁.transl) *
        F.liftLorentzOrthogonal (stdLorentzOrthIso d hd g₁.lin)) *
      (F.shearOrth (stdLorentzIso d hd g₂.transl) *
        F.liftLorentzOrthogonal (stdLorentzOrthIso d hd g₂.lin))
    have hact : stdLorentzIso d hd (g₁.lin.1 g₂.transl) =
        (stdLorentzOrthIso d hd g₁.lin).1 (stdLorentzIso d hd g₂.transl) := by
      rw [stdLorentzOrthIso_apply, LinearEquiv.symm_apply_apply]
    rw [map_add, hact, F.shearOrth_add, F.prop_P1_shear_conj, map_mul,
      liftLorentzOrthogonal_mul_eq]
    group

theorem horoballLinearProj_stdHoroballEmbed (d : ℕ) (hd : 2 ≤ d)
    (g : LorentzAffineGroup d) :
    (stdOppositeFrame (d - 2)).horoballLinearProj (stdHoroballEmbed d hd g) =
      stdLorentzOrthIso d hd g.lin := by
  let F := stdOppositeFrame (d - 2)
  refine Subtype.ext (LinearEquiv.ext fun w ↦ ?_)
  rw [F.horoballLinearProj_apply]
  change F.leviEnd (F.shearOrth (stdLorentzIso d hd g.transl) *
    F.liftLorentzOrthogonal (stdLorentzOrthIso d hd g.lin)) w =
    (stdLorentzOrthIso d hd g.lin).1 w
  rw [F.leviEnd_mul_of_fix_e (F.shearOrth_apply_e _) (F.liftLorentzOrthogonal_apply_e _),
    F.leviEnd_shearOrth, F.leviEnd_liftLorentzOrthogonal]
  rfl

theorem horoballTranslPart_stdHoroballEmbed (d : ℕ) (hd : 2 ≤ d)
    (g : LorentzAffineGroup d) :
    (stdOppositeFrame (d - 2)).horoballTranslPart (stdHoroballEmbed d hd g) =
      stdLorentzIso d hd g.transl := by
  let F := stdOppositeFrame (d - 2)
  rw [F.horoballTranslPart_apply]
  change F.projLorentz ((F.shearOrth (stdLorentzIso d hd g.transl)).1
    ((F.liftLorentzOrthogonal (stdLorentzOrthIso d hd g.lin)).1 F.f)) = _
  rw [F.liftLorentzOrthogonal_apply_f, OppositeFrame.coe_shearOrth, F.shear_apply_f,
    F.projLorentz_schubertVec]

theorem stdHoroballEmbed_injective (d : ℕ) (hd : 2 ≤ d) :
    Function.Injective (stdHoroballEmbed d hd) := by
  intro g₁ g₂ h
  have hlin : stdLorentzOrthIso d hd g₁.lin = stdLorentzOrthIso d hd g₂.lin := by
    rw [← horoballLinearProj_stdHoroballEmbed d hd g₁,
      ← horoballLinearProj_stdHoroballEmbed d hd g₂, h]
  have htr : stdLorentzIso d hd g₁.transl = stdLorentzIso d hd g₂.transl := by
    rw [← horoballTranslPart_stdHoroballEmbed d hd g₁,
      ← horoballTranslPart_stdHoroballEmbed d hd g₂, h]
  exact LorentzAffineGroup.ext ((stdLorentzIso d hd).injective htr)
    ((stdLorentzOrthIso d hd).injective hlin)

theorem stdHoroballEmbed_smul_schubertMap (d : ℕ) (hd : 2 ≤ d)
    (g : LorentzAffineGroup d) (w : LorentzSpace d) :
    (stdHoroballEmbed d hd g).1 •
      (stdOppositeFrame (d - 2)).schubertMap (stdLorentzIso d hd w) =
      (stdOppositeFrame (d - 2)).schubertMap (stdLorentzIso d hd (g • w)) := by
  rw [(stdOppositeFrame (d - 2)).horoballStabilizer_smul_schubertMap,
    horoballLinearProj_stdHoroballEmbed, horoballTranslPart_stdHoroballEmbed,
    stdLorentzOrthIso_apply, LinearEquiv.symm_apply_apply, ← map_add,
    LorentzAffineGroup.smul_def]

end Papers.arxiv_2301_03707
