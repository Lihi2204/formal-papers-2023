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

public import Papers.arxiv_2301_03707.LorentzAffine
public import Papers.arxiv_2301_03707.MainTheorem

/-!
# Concrete Non-Vacuity Witness in $\mathbb{R}^3 \rtimes O(2, 1)$

This module constructs an explicit infinite cyclic loxodromic affine subgroup
$\Gamma = \langle \gamma \rangle \le \mathbb{R}^3 \rtimes O(2, 1)$ with nonzero spacelike
translation cocycle, proved under standard Lean axioms to satisfy all hypotheses of the main
discontinuity theorem for Michael Kapovich and Bernhard Leeb, *Domains of discontinuity of
Lorentzian affine group actions* (`arXiv:2301.03707v1`).

## Main declarations

* `Papers.arxiv_2301_03707.boostLinearEquiv` and `boostOrth`: the one-parameter hyperbolic boost
  subgroup in $O(2, 1)$ acting on the $(t, x_0)$-plane while fixing $x_1$.
* `Papers.arxiv_2301_03707.screwTransl`, `loxodromicAffineGen`, and
  `loxodromicAffineSubgroup`: the invariant spacelike translation vector $(0, (0, 1))$, the
  loxodromic affine screw generator, and the infinite cyclic subgroup it generates.
* `Papers.arxiv_2301_03707.boostAxisPt`: the invariant geodesic axis in $\mathbb{H}^2$.
* `Papers.arxiv_2301_03707.nonvacuity_thm_main_hypotheses`: unconditional joint-hypothesis
  non-vacuity witness showing that `loxodromicAffineSubgroup` is infinite, has a nonzero
  translation part, maps injectively to $O(2, 1)$, and has convex-cocompact linear part.
-/

public section

namespace Papers.arxiv_2301_03707

open Set Topology Filter

/-! ### 1. One-Parameter Hyperbolic Boost Subgroup in $O(2, 1)$ -/

private theorem lorentzSpace3_ext {u v : LorentzSpace 3}
    (h1 : u.1 = v.1) (h20 : u.2 0 = v.2 0) (h21 : u.2 1 = v.2 1) : u = v := by
  refine Prod.ext h1 ?_
  ext i
  fin_cases i
  · exact h20
  · exact h21

private noncomputable def boostFun (s : ℝ) (v : LorentzSpace 3) : LorentzSpace 3 :=
  (Real.cosh s * v.1 + Real.sinh s * v.2 0,
    WithLp.toLp 2 ![Real.sinh s * v.1 + Real.cosh s * v.2 0, v.2 1])

private theorem boostFun_fst (s : ℝ) (v : LorentzSpace 3) :
    (boostFun s v).1 = Real.cosh s * v.1 + Real.sinh s * v.2 0 := by rfl

private theorem boostFun_snd_zero (s : ℝ) (v : LorentzSpace 3) :
    (boostFun s v).2 0 = Real.sinh s * v.1 + Real.cosh s * v.2 0 := by rfl

private theorem boostFun_snd_one (s : ℝ) (v : LorentzSpace 3) :
    (boostFun s v).2 1 = v.2 1 := by rfl

private theorem boostFun_zero (v : LorentzSpace 3) : boostFun 0 v = v := by
  refine lorentzSpace3_ext ?_ ?_ ?_
  · rw [boostFun_fst, Real.cosh_zero, Real.sinh_zero]
    ring
  · rw [boostFun_snd_zero, Real.sinh_zero, Real.cosh_zero]
    ring
  · exact boostFun_snd_one 0 v

private theorem boostFun_add (s₁ s₂ : ℝ) (v : LorentzSpace 3) :
    boostFun s₁ (boostFun s₂ v) = boostFun (s₁ + s₂) v := by
  refine lorentzSpace3_ext ?_ ?_ ?_
  · rw [boostFun_fst, boostFun_fst, boostFun_fst, boostFun_snd_zero,
      Real.cosh_add, Real.sinh_add]
    ring
  · rw [boostFun_snd_zero, boostFun_fst, boostFun_snd_zero, boostFun_snd_zero,
      Real.sinh_add, Real.cosh_add]
    ring
  · rw [boostFun_snd_one, boostFun_snd_one, boostFun_snd_one]

/-- The hyperbolic boost linear automorphism of $\mathbb{R}^{2, 1}$ of rapidity $s \in \mathbb{R}$,
acting by $\begin{pmatrix} \cosh s & \sinh s \\ \sinh s & \cosh s \end{pmatrix}$ on $(t, x_0)$
and fixing $x_1$. -/
noncomputable def boostLinearEquiv (s : ℝ) : LorentzSpace 3 ≃ₗ[ℝ] LorentzSpace 3 where
  toFun := boostFun s
  map_add' u v := by
    refine lorentzSpace3_ext ?_ ?_ ?_
    · simp only [Prod.fst_add, boostFun_fst, Prod.snd_add, PiLp.add_apply]
      ring
    · simp only [Prod.snd_add, PiLp.add_apply, boostFun_snd_zero, Prod.fst_add]
      ring
    · simp only [Prod.snd_add, PiLp.add_apply, boostFun_snd_one]
  map_smul' c v := by
    refine lorentzSpace3_ext ?_ ?_ ?_
    · simp only [RingHom.id_apply, Prod.smul_fst, boostFun_fst, Prod.smul_snd, PiLp.smul_apply,
        smul_eq_mul]
      ring
    · simp only [RingHom.id_apply, Prod.smul_snd, PiLp.smul_apply, boostFun_snd_zero,
        Prod.smul_fst, smul_eq_mul]
      ring
    · simp only [RingHom.id_apply, Prod.smul_snd, PiLp.smul_apply, boostFun_snd_one]
  invFun := boostFun (-s)
  left_inv v := by rw [boostFun_add, neg_add_cancel, boostFun_zero]
  right_inv v := by rw [boostFun_add, add_neg_cancel, boostFun_zero]

@[simp]
theorem boostLinearEquiv_fst (s : ℝ) (v : LorentzSpace 3) :
    (boostLinearEquiv s v).1 = Real.cosh s * v.1 + Real.sinh s * v.2 0 := by rfl

@[simp]
theorem boostLinearEquiv_snd_zero (s : ℝ) (v : LorentzSpace 3) :
    (boostLinearEquiv s v).2 0 = Real.sinh s * v.1 + Real.cosh s * v.2 0 := by rfl

@[simp]
theorem boostLinearEquiv_snd_one (s : ℝ) (v : LorentzSpace 3) :
    (boostLinearEquiv s v).2 1 = v.2 1 := by rfl

/-- The hyperbolic boost of rapidity $s \in \mathbb{R}$ as an element of $O(2, 1)$. -/
noncomputable def boostOrth (s : ℝ) : LorentzOrthGroup 3 :=
  ⟨boostLinearEquiv s, by
    rw [mem_lorentzOrthGroup_iff]
    intro v
    rw [lorentzQuadFormStd_apply, lorentzQuadFormStd_apply, Fin.sum_univ_two, Fin.sum_univ_two,
      boostLinearEquiv_fst, boostLinearEquiv_snd_zero, boostLinearEquiv_snd_one]
    have h := Real.cosh_sq_sub_sinh_sq s
    linear_combination -(v.1 ^ 2 - v.2 0 ^ 2) * h⟩

@[simp]
theorem boostOrth_apply (s : ℝ) (v : LorentzSpace 3) :
    (boostOrth s).1 v = boostLinearEquiv s v := by rfl

@[simp]
theorem boostOrth_zero : boostOrth 0 = 1 :=
  Subtype.ext (LinearEquiv.ext fun v ↦ boostFun_zero v)

theorem boostOrth_add (s₁ s₂ : ℝ) : boostOrth (s₁ + s₂) = boostOrth s₁ * boostOrth s₂ :=
  Subtype.ext (LinearEquiv.ext fun v ↦ (boostFun_add s₁ s₂ v).symm)

theorem boostOrth_neg (s : ℝ) : boostOrth (-s) = (boostOrth s)⁻¹ := by
  refine eq_inv_of_mul_eq_one_left ?_
  rw [← boostOrth_add, neg_add_cancel, boostOrth_zero]

theorem boostOrth_one_zpow (m : ℤ) : (boostOrth 1) ^ m = boostOrth (m : ℝ) := by
  have hnat : ∀ k : ℕ, (boostOrth 1) ^ k = boostOrth (k : ℝ) := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ih, ← boostOrth_add]
      push_cast
      rfl
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using hnat k
  | negSucc k =>
    rw [zpow_negSucc, hnat (k + 1), ← boostOrth_neg]
    congr 1
    push_cast
    ring

/-! ### 2. Infinite Cyclic Loxodromic Affine Group with Nonzero Translation -/

/-- The unit spacelike translation vector $(0, (0, 1)) \in \mathbb{R}^{2, 1}$ fixed by all
hyperbolic boosts `boostOrth s`. -/
def screwTransl : LorentzSpace 3 :=
  (0, WithLp.toLp 2 ![0, 1])

@[simp]
theorem screwTransl_fst : screwTransl.1 = 0 := by rfl

@[simp]
theorem screwTransl_snd_zero : screwTransl.2 0 = 0 := by rfl

@[simp]
theorem screwTransl_snd_one : screwTransl.2 1 = 1 := by rfl

theorem screwTransl_ne_zero : screwTransl ≠ 0 := by
  intro h
  have h1 : screwTransl.2 1 = (0 : LorentzSpace 3).2 1 := congrArg (fun v ↦ v.2 1) h
  rw [screwTransl_snd_one] at h1
  exact one_ne_zero h1

theorem boostOrth_screwTransl (s : ℝ) : (boostOrth s).1 screwTransl = screwTransl := by
  refine lorentzSpace3_ext ?_ ?_ ?_
  · rw [boostOrth_apply, boostLinearEquiv_fst, screwTransl_fst, screwTransl_snd_zero]
    ring
  · rw [boostOrth_apply, boostLinearEquiv_snd_zero, screwTransl_fst, screwTransl_snd_zero]
    ring
  · rw [boostOrth_apply, boostLinearEquiv_snd_one, screwTransl_snd_one]

/-- The loxodromic affine screw generator $\gamma = ((0, (0, 1)), \mathrm{boost}(1))$ in
$\mathbb{R}^3 \rtimes O(2, 1)$. -/
noncomputable def loxodromicAffineGen : LorentzAffineGroup 3 :=
  ⟨screwTransl, boostOrth 1⟩

@[simp]
theorem loxodromicAffineGen_transl : loxodromicAffineGen.transl = screwTransl := by rfl

@[simp]
theorem loxodromicAffineGen_lin : loxodromicAffineGen.lin = boostOrth 1 := by rfl

/-- The infinite cyclic loxodromic affine subgroup $\Gamma = \langle \gamma \rangle$ of
$\mathbb{R}^3 \rtimes O(2, 1)$. -/
noncomputable def loxodromicAffineSubgroup : Subgroup (LorentzAffineGroup 3) :=
  Subgroup.zpowers loxodromicAffineGen

theorem loxodromicAffineGen_zpow (m : ℤ) :
    loxodromicAffineGen ^ m = ⟨(m : ℝ) • screwTransl, boostOrth (m : ℝ)⟩ := by
  have hnat : ∀ k : ℕ,
      loxodromicAffineGen ^ k = ⟨(k : ℝ) • screwTransl, boostOrth (k : ℝ)⟩ := fun k ↦ by
    induction k with
    | zero =>
      ext1
      · simp
      · simp
    | succ k ih =>
      rw [pow_succ, ih]
      ext1
      · rw [LorentzAffineGroup.mul_transl]
        change (k : ℝ) • screwTransl + (boostOrth (k : ℝ)).1 screwTransl =
          ((k + 1 : ℕ) : ℝ) • screwTransl
        rw [boostOrth_screwTransl]
        push_cast
        rw [add_smul, one_smul]
      · rw [LorentzAffineGroup.mul_lin]
        change boostOrth (k : ℝ) * boostOrth 1 = boostOrth ((k + 1 : ℕ) : ℝ)
        rw [← boostOrth_add]
        push_cast
        rfl
  cases m with
  | ofNat k =>
    simpa only [Int.ofNat_eq_natCast, zpow_natCast, Int.cast_natCast] using hnat k
  | negSucc k =>
    rw [zpow_negSucc, hnat (k + 1)]
    ext1
    · rw [LorentzAffineGroup.inv_transl]
      change -((boostOrth ((k + 1 : ℕ) : ℝ))⁻¹.1 (((k + 1 : ℕ) : ℝ) • screwTransl)) =
        ((Int.negSucc k : ℤ) : ℝ) • screwTransl
      rw [← boostOrth_neg, map_smul, boostOrth_screwTransl, ← neg_smul]
      congr 1
      push_cast
      ring
    · rw [LorentzAffineGroup.inv_lin]
      change (boostOrth ((k + 1 : ℕ) : ℝ))⁻¹ = boostOrth ((Int.negSucc k : ℤ) : ℝ)
      rw [← boostOrth_neg]
      congr 1
      push_cast
      ring

theorem loxodromicAffineSubgroup_infinite :
    (loxodromicAffineSubgroup : Set (LorentzAffineGroup 3)).Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun m : ℤ ↦ loxodromicAffineGen ^ m) ?_ ?_
  · intro m₁ m₂ h
    have h1 := congrArg (fun g : LorentzAffineGroup 3 ↦ g.transl.2 1) h
    dsimp only at h1
    rw [loxodromicAffineGen_zpow, loxodromicAffineGen_zpow] at h1
    change (m₁ : ℝ) * screwTransl.2 1 = (m₂ : ℝ) * screwTransl.2 1 at h1
    rw [screwTransl_snd_one, mul_one, mul_one] at h1
    exact Int.cast_injective h1
  · intro m
    exact Subgroup.zpow_mem_zpowers loxodromicAffineGen m

theorem loxodromicAffineSubgroup_exists_transl_ne_zero :
    ∃ g ∈ loxodromicAffineSubgroup, g.transl ≠ 0 :=
  ⟨loxodromicAffineGen, Subgroup.mem_zpowers loxodromicAffineGen, screwTransl_ne_zero⟩

theorem boostOrth_injective : Function.Injective boostOrth := by
  intro s₁ s₂ h
  have h1 := congrArg (fun A : LorentzOrthGroup 3 ↦ (A.1 (1, 0)).2 0) h
  simp only [boostOrth_apply, boostLinearEquiv_snd_zero, PiLp.zero_apply, mul_one, mul_zero,
    add_zero] at h1
  exact Real.sinh_strictMono.injective h1

theorem linearProj_domRestrict_loxodromicAffineSubgroup_injective :
    Function.Injective
      ((LorentzAffineGroup.linearProj 3).domRestrict loxodromicAffineSubgroup) := by
  intro g₁ g₂ h
  rcases g₁.2 with ⟨m₁, hm₁⟩
  rcases g₂.2 with ⟨m₂, hm₂⟩
  dsimp only at hm₁ hm₂
  have hlin : boostOrth (m₁ : ℝ) = boostOrth (m₂ : ℝ) := by
    have hproj : g₁.1.lin = g₂.1.lin := by
      simpa only [MonoidHom.domRestrict_apply, LorentzAffineGroup.linearProj_apply] using h
    rw [← hm₁, ← hm₂, loxodromicAffineGen_zpow, loxodromicAffineGen_zpow] at hproj
    exact hproj
  have hm : m₁ = m₂ := Int.cast_injective (boostOrth_injective hlin)
  exact Subtype.ext (by rw [← hm₁, ← hm₂, hm])

/-! ### 3. Hyperbolic Axis and Convex-Cocompactness of the Linear Part -/

/-- Point $(\cosh s, (\sinh s, 0)) \in \mathbb{H}^2$ along the invariant geodesic axis of the
boost subgroup `boostOrth`. -/
noncomputable def boostAxisPt (s : ℝ) : StdHyperboloid 3 :=
  ⟨(Real.cosh s, WithLp.toLp 2 ![Real.sinh s, 0]),
    by
      rw [lorentzQuadFormStd_apply, Fin.sum_univ_two]
      change -(Real.cosh s ^ 2) + (Real.sinh s ^ 2 + (0 : ℝ) ^ 2) = -1
      linarith [Real.cosh_sq_sub_sinh_sq s],
    Real.cosh_pos s⟩

@[simp]
theorem boostAxisPt_fst (s : ℝ) : (boostAxisPt s).1.1 = Real.cosh s := by rfl

@[simp]
theorem boostAxisPt_snd_zero (s : ℝ) : (boostAxisPt s).1.2 0 = Real.sinh s := by rfl

@[simp]
theorem boostAxisPt_snd_one (s : ℝ) : (boostAxisPt s).1.2 1 = 0 := by rfl

@[simp]
theorem boostAxisPt_zero : boostAxisPt 0 = stdHypOrigin 3 := by
  refine Subtype.ext (lorentzSpace3_ext ?_ ?_ ?_)
  · simp [Real.cosh_zero]
  · simp [Real.sinh_zero]
  · simp

@[simp]
theorem stdTimeSign_boostOrth (s : ℝ) : stdTimeSign (boostOrth s) = 1 := by
  rw [stdTimeSign_def]
  have h : 0 < ((boostOrth s).1 (1, 0)).1 := by
    simp [Real.cosh_pos s]
  exact ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

@[simp]
theorem stdHypAct_boostOrth_boostAxisPt (s₁ s₂ : ℝ) :
    stdHypAct (boostOrth s₁) (boostAxisPt s₂) = boostAxisPt (s₁ + s₂) := by
  refine Subtype.ext (lorentzSpace3_ext ?_ ?_ ?_)
  · rw [coe_stdHypAct, stdTimeSign_boostOrth, one_smul, boostOrth_apply, boostLinearEquiv_fst,
      boostAxisPt_fst, boostAxisPt_snd_zero, boostAxisPt_fst, Real.cosh_add]
  · rw [coe_stdHypAct, stdTimeSign_boostOrth, one_smul, boostOrth_apply,
      boostLinearEquiv_snd_zero, boostAxisPt_fst, boostAxisPt_snd_zero, boostAxisPt_snd_zero,
      Real.sinh_add]
  · rw [coe_stdHypAct, stdTimeSign_boostOrth, one_smul, boostOrth_apply,
      boostLinearEquiv_snd_one, boostAxisPt_snd_one, boostAxisPt_snd_one]

theorem stdHypDist_origin_boostAxisPt (s : ℝ) :
    stdHypDist 3 (stdHypOrigin 3) (boostAxisPt s) = |s| := by
  rw [stdHypDist_def, lorentzBilinFormStd_apply, Fin.sum_univ_two]
  simp only [coe_stdHypOrigin, boostAxisPt_fst, boostAxisPt_snd_zero, boostAxisPt_snd_one,
    PiLp.zero_apply, neg_mul, one_mul, zero_mul, add_zero, neg_neg]
  rw [← Real.cosh_abs, Real.arcosh_cosh (abs_nonneg s)]

private theorem continuous_boostAxisPt : Continuous boostAxisPt := by
  refine Continuous.subtype_mk (Real.continuous_cosh.prodMk ?_) _
  have hpi : Continuous fun s : ℝ ↦ (![Real.sinh s, 0] : Fin 2 → ℝ) := by
    refine continuous_pi fun i ↦ ?_
    fin_cases i
    · exact Real.continuous_sinh
    · exact continuous_const
  exact (PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp hpi

private theorem mem_range_boostAxisPt_iff (x : StdHyperboloid 3) :
    x ∈ Set.range boostAxisPt ↔ x.1.2 1 = 0 := by
  constructor
  · rintro ⟨s, rfl⟩
    exact boostAxisPt_snd_one s
  · intro hx1
    have hq : x.1.1 ^ 2 - x.1.2 0 ^ 2 = 1 := by
      have h := x.2.1
      rw [lorentzQuadFormStd_apply, Fin.sum_univ_two, hx1] at h
      linarith
    have hprod : (x.1.1 + x.1.2 0) * (x.1.1 - x.1.2 0) = 1 := by linarith
    have hpos : 0 < x.1.1 + x.1.2 0 := by
      by_contra hle
      push Not at hle
      have hsub : 0 < x.1.1 - x.1.2 0 := by linarith [x.2.2]
      nlinarith
    refine ⟨Real.log (x.1.1 + x.1.2 0), ?_⟩
    have hexp : Real.exp (Real.log (x.1.1 + x.1.2 0)) = x.1.1 + x.1.2 0 := Real.exp_log hpos
    have hexp_neg : Real.exp (-Real.log (x.1.1 + x.1.2 0)) = x.1.1 - x.1.2 0 := by
      rw [Real.exp_neg, hexp]
      exact inv_eq_of_mul_eq_one_right hprod
    refine Subtype.ext (lorentzSpace3_ext ?_ ?_ ?_)
    · rw [boostAxisPt_fst, Real.cosh_eq, hexp, hexp_neg]
      ring
    · rw [boostAxisPt_snd_zero, Real.sinh_eq, hexp, hexp_neg]
      ring
    · rw [boostAxisPt_snd_one, hx1]

private theorem mem_linearPart_iff (A : LorentzOrthGroup 3) :
    A ∈ loxodromicAffineSubgroup.map (LorentzAffineGroup.linearProj 3) ↔
      ∃ m : ℤ, boostOrth (m : ℝ) = A := by
  constructor
  · rintro ⟨g, ⟨m, rfl⟩, rfl⟩
    refine ⟨m, ?_⟩
    dsimp only
    rw [LorentzAffineGroup.linearProj_apply, loxodromicAffineGen_zpow]
  · rintro ⟨m, rfl⟩
    refine ⟨loxodromicAffineGen ^ m, Subgroup.zpow_mem_zpowers loxodromicAffineGen m, ?_⟩
    rw [LorentzAffineGroup.linearProj_apply, loxodromicAffineGen_zpow]

/-- The linear projection of `loxodromicAffineSubgroup` is convex-cocompact in $O(2, 1)$. -/
theorem stdIsConvexCocompact_loxodromicAffineSubgroup :
    StdIsConvexCocompact 3
      (loxodromicAffineSubgroup.map (LorentzAffineGroup.linearProj 3)) := by
  let Γ₀ := loxodromicAffineSubgroup.map (LorentzAffineGroup.linearProj 3)
  rw [stdIsConvexCocompact_iff]
  refine ⟨?_, Set.range boostAxisPt, boostAxisPt '' Set.Icc 0 1, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · -- Discreteness
    rw [stdIsDiscreteLorentzSubgroup_iff]
    intro B
    let f : ℤ → Γ₀ := fun m ↦ ⟨boostOrth (m : ℝ), (mem_linearPart_iff _).mpr ⟨m, rfl⟩⟩
    have hfinI : ({ m : ℤ | |(m : ℝ)| ≤ B }).Finite := by
      refine (Set.finite_Icc (⌈-B⌉ : ℤ) (⌊B⌋ : ℤ)).subset fun m hm ↦ ?_
      have habs : -B ≤ (m : ℝ) ∧ (m : ℝ) ≤ B := abs_le.mp hm
      exact ⟨Int.ceil_le.mpr habs.1, Int.le_floor.mpr habs.2⟩
    refine (hfinI.image f).subset fun A hA ↦ ?_
    obtain ⟨m, hm⟩ := (mem_linearPart_iff A.1).mp A.2
    refine ⟨m, ?_, Subtype.ext hm⟩
    have hd : stdHypDist 3 (stdHypOrigin 3) (stdHypAct A.1 (stdHypOrigin 3)) = |(m : ℝ)| := by
      rw [← hm, ← boostAxisPt_zero, stdHypAct_boostOrth_boostAxisPt, add_zero,
        boostAxisPt_zero, stdHypDist_origin_boostAxisPt]
    change |(m : ℝ)| ≤ B
    rw [← hd]
    exact hA
  · -- Nonemptiness of the invariant axis
    exact ⟨boostAxisPt 0, 0, rfl⟩
  · -- Closedness of the invariant axis
    have heq : Set.range boostAxisPt = { x : StdHyperboloid 3 | x.1.2 1 = 0 } :=
      Set.ext mem_range_boostAxisPt_iff
    rw [heq]
    have hcont : Continuous fun x : StdHyperboloid 3 ↦ x.1.2 1 :=
      ((EuclideanSpace.proj (1 : Fin 2)).continuous.comp continuous_snd).comp continuous_subtype_val
    exact isClosed_eq hcont continuous_const
  · -- Geodesic convexity of the invariant axis
    rw [stdIsGeodesicallyConvex_iff]
    intro x hx y hy t ht0 htr
    rw [mem_range_boostAxisPt_iff] at hx hy ⊢
    by_cases hxy : x = y
    · subst hxy
      rw [stdHypGeodesic_self]
      exact hx
    · rw [coe_stdHypGeodesic_of_ne hxy t ht0 htr]
      simp [hx, hy]
  · -- Invariance under Γ₀
    rintro A hA x ⟨s, rfl⟩
    obtain ⟨m, rfl⟩ := (mem_linearPart_iff A).mp hA
    exact ⟨(m : ℝ) + s, (stdHypAct_boostOrth_boostAxisPt (m : ℝ) s).symm⟩
  · -- Compactness of the fundamental domain
    exact isCompact_Icc.image continuous_boostAxisPt
  · -- Orbit covering of the invariant axis
    rintro x ⟨s, rfl⟩
    let m : ℤ := ⌊s⌋
    let A : Γ₀ := ⟨boostOrth (m : ℝ), (mem_linearPart_iff _).mpr ⟨m, rfl⟩⟩
    refine Set.mem_iUnion.mpr ⟨A, boostAxisPt (s - (m : ℝ)), ?_, ?_⟩
    · refine ⟨s - (m : ℝ), ⟨?_, ?_⟩, rfl⟩
      · linarith [Int.floor_le s]
      · linarith [Int.lt_floor_add_one s]
    · change stdHypAct (boostOrth (m : ℝ)) (boostAxisPt (s - (m : ℝ))) = boostAxisPt s
      rw [stdHypAct_boostOrth_boostAxisPt, add_sub_cancel]

/-- Unconditional joint-hypothesis non-vacuity witness in $\mathbb{R}^3 \rtimes O(2, 1)$:
there exists an infinite subgroup $\Gamma \le \mathbb{R}^3 \rtimes O(2, 1)$ containing an element
with nonzero translation vector, on which the linear projection $\Gamma \to O(2, 1)$ is injective
and whose linear image is convex-cocompact. -/
theorem nonvacuity_thm_main_hypotheses :
    ∃ Γ : Subgroup (LorentzAffineGroup 3),
      (Γ : Set (LorentzAffineGroup 3)).Infinite ∧
      (∃ g ∈ Γ, g.transl ≠ 0) ∧
      Function.Injective ((LorentzAffineGroup.linearProj 3).domRestrict Γ) ∧
      StdIsConvexCocompact 3 (Γ.map (LorentzAffineGroup.linearProj 3)) :=
  ⟨loxodromicAffineSubgroup,
    loxodromicAffineSubgroup_infinite,
    loxodromicAffineSubgroup_exists_transl_ne_zero,
    linearProj_domRestrict_loxodromicAffineSubgroup_injective,
    stdIsConvexCocompact_loxodromicAffineSubgroup⟩

/-- Unconditional joint-hypothesis non-vacuity witness for Corollary L630
(`cor_convexCocompact_discontinuity`) and Proposition `prop:pd` (`prop_pd`): the embedded
infinite loxodromic affine subgroup inside `G'_L < O(3, 2)` is infinite, lies in
`HoroballStabilizer`, has injective convex-cocompact linear projection, is
$\tau_{\mathrm{mod}}$-regular, and satisfies $L \notin \Lambda_{\tau_{\mathrm{mod}}}(\Gamma)$. -/
theorem nonvacuity_cor_and_prop_pd_hypotheses :
    let F := stdOppositeFrame 1
    ∃ (Γ : Subgroup (OrthogonalGroup 1)) (hΓ : Γ ≤ F.HoroballStabilizer),
      (Γ : Set (OrthogonalGroup 1)).Infinite ∧
      Function.Injective (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)) ∧
      F.IsConvexCocompact (F.horoballLinearProj.comp (Subgroup.inclusion hΓ)).range ∧
      IsTauModRegular Γ ∧
      F.L ∉ tauModLimitSet Γ := by
  intro F
  have hd2 : 2 ≤ (3 : ℕ) := by norm_num
  let emb : LorentzAffineGroup 3 →* OrthogonalGroup 1 :=
    F.HoroballStabilizer.subtype.comp (stdHoroballEmbed 3 hd2)
  have hemb_inj : Function.Injective emb :=
    Subtype.val_injective.comp (stdHoroballEmbed_injective 3 hd2)
  let Γ' : Subgroup (OrthogonalGroup 1) := loxodromicAffineSubgroup.map emb
  let eΓ : loxodromicAffineSubgroup ≃* Γ' :=
    loxodromicAffineSubgroup.equivMapOfInjective emb hemb_inj
  have hΓ' : Γ' ≤ F.HoroballStabilizer := by
    rintro _ ⟨g, _, rfl⟩
    exact (stdHoroballEmbed 3 hd2 g).2
  let ℓ : Γ' →* F.LorentzOrthogonalGroup := F.horoballLinearProj.comp (Subgroup.inclusion hΓ')
  have hℓ_eΓ : ∀ g : loxodromicAffineSubgroup, ℓ (eΓ g) = stdLorentzOrthIso 3 hd2 g.1.lin :=
    fun g ↦ horoballLinearProj_stdHoroballEmbed 3 hd2 g.1
  have hfaith' : Function.Injective ℓ := by
    intro x y hxy
    apply eΓ.symm.injective
    apply linearProj_domRestrict_loxodromicAffineSubgroup_injective
    apply (stdLorentzOrthIso 3 hd2).injective
    have hx : ℓ (eΓ (eΓ.symm x)) = ℓ x := by rw [eΓ.apply_symm_apply]
    have hy : ℓ (eΓ (eΓ.symm y)) = ℓ y := by rw [eΓ.apply_symm_apply]
    change stdLorentzOrthIso 3 hd2 (LorentzAffineGroup.linearProj 3 (eΓ.symm x).1) =
      stdLorentzOrthIso 3 hd2 (LorentzAffineGroup.linearProj 3 (eΓ.symm y).1)
    rw [LorentzAffineGroup.linearProj_apply, LorentzAffineGroup.linearProj_apply,
      ← hℓ_eΓ, ← hℓ_eΓ, hx, hy, hxy]
  have hrange_eq : ℓ.range =
      (loxodromicAffineSubgroup.map (LorentzAffineGroup.linearProj 3)).map
        (stdLorentzOrthIso 3 hd2).toMonoidHom := by
    ext A
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨(eΓ.symm x).1.lin,
        ⟨(eΓ.symm x).1, (eΓ.symm x).2, LorentzAffineGroup.linearProj_apply 3 _⟩, ?_⟩
      rw [MulEquiv.coe_toMonoidHom, ← hℓ_eΓ, eΓ.apply_symm_apply]
    · rintro ⟨B, ⟨g, hg, rfl⟩, rfl⟩
      refine ⟨eΓ ⟨g, hg⟩, ?_⟩
      rw [hℓ_eΓ, MulEquiv.coe_toMonoidHom, LorentzAffineGroup.linearProj_apply]
  have hcc' : F.IsConvexCocompact ℓ.range := by
    rw [hrange_eq]
    exact (stdIsConvexCocompact_iff_oppositeFrame 3 hd2 _).mp
      stdIsConvexCocompact_loxodromicAffineSubgroup
  have hinf' : (Γ' : Set (OrthogonalGroup 1)).Infinite := by
    have himg : (Γ' : Set (OrthogonalGroup 1)) = emb '' (loxodromicAffineSubgroup : Set _) := by
      ext y; rfl
    rw [himg]
    exact loxodromicAffineSubgroup_infinite.image hemb_inj.injOn
  exact ⟨Γ', hΓ', hinf', hfaith', hcc',
    F.isTauModRegular_of_convexCocompact hΓ' hfaith' hcc',
    F.not_mem_tauModLimitSet_of_convexCocompact hΓ' hfaith' hcc'⟩

/-- Direct instantiation of `thm_main` on the infinite loxodromic affine subgroup
`loxodromicAffineSubgroup` in $\mathbb{R}^3 \rtimes O(2, 1)$. -/
theorem nonvacuity_thm_main_applied :
    ∃ (Ω : Set (LorentzSpace 3))
      (hΩ_inv : ∀ γ ∈ loxodromicAffineSubgroup, ∀ x ∈ Ω, γ • x ∈ Ω),
      Ω.Nonempty ∧ IsOpen Ω ∧
      ProperlyDiscontinuousSMul loxodromicAffineSubgroup
        (InvariantDomain loxodromicAffineSubgroup Ω hΩ_inv) :=
  thm_main (by norm_num) loxodromicAffineSubgroup
    linearProj_domRestrict_loxodromicAffineSubgroup_injective
    stdIsConvexCocompact_loxodromicAffineSubgroup

end Papers.arxiv_2301_03707
