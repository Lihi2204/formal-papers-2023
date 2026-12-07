module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrian P. C. Lim, "An unitary
   representation of inhomogeneous ${\rm SL}(2,\mathbb{C})$ using surfaces in $\mathbb{R}^4$",
   arXiv:2303.00156 (v4), https://arxiv.org/abs/2303.00156. Original paper copyright (c) 2023
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Papers.arxiv_2303_00156.PoincareGroup
public import Papers.arxiv_2303_00156.SurfaceIntegrals

import Mathlib.Analysis.SpecialFunctions.Artanh
import Mathlib.Tactic.FinCases

/-!
# Space-Like and Time-Like Planes

Formalizes planar rectangular surfaces in $\mathbb{R}^4$, the infimum characterization of
space-like and time-like planes (Definition `d.ts.1`, Remark `r.s.1`, Eqs. `e.inf.1`, `e.inf.2`),
Lorentz invariance of space-like and time-like planes, and the hyperbolic boost parametrizations
(Eq. `e.a.1`) from Section 3 of Adrian P. C. Lim, *An unitary representation of inhomogeneous
$\mathrm{SL}(2, \mathbb{C})$ using surfaces in $\mathbb{R}^4$* (`arXiv:2303.00156v4`), under
standard Lean axioms.
-/

public section

namespace Papers.arxiv_2303_00156

open scoped ENNReal

/-! ### Norm Identities and Canonical Planar Rectangles -/

/-- Euclidean norm squared on $\mathbb{R}^2$. -/
theorem normSq_fin2 (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = u 0 ^ 2 + u 1 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
    sq_abs, sq_abs]

/-- Euclidean norm squared of the spatial projection `(v 1, v 2, v 3)` in $\mathbb{R}^3$. -/
theorem normSq_spatialPart (v : Spacetime) :
    ‖spatialPart v‖ ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
  simp only [spatialPart_apply, Real.norm_eq_abs, sq_abs]
  change v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2 = v 1 ^ 2 + v 2 ^ 2 + v 3 ^ 2
  rfl

/-- Decomposition of the Euclidean norm squared on $\mathbb{R}^4$ into time and spatial parts. -/
theorem normSq_spacetime (v : Spacetime) :
    ‖v‖ ^ 2 = v 0 ^ 2 + ‖spatialPart v‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, normSq_spatialPart]
  simp only [Real.norm_eq_abs, sq_abs]; ring

/-- Decomposition of `minkowskiInner v v` into time and spatial Euclidean norm squared. -/
theorem minkowskiInner_self_eq (v : Spacetime) :
    minkowskiInner v v = -v 0 ^ 2 + ‖spatialPart v‖ ^ 2 := by
  rw [minkowskiInner_def, normSq_spatialPart]; ring

/-- Affine planar rectangle parametrization $(s, t) \mapsto a + s b_1 + t b_2$. -/
def affineRectParam (a b₁ b₂ : Spacetime) (p : EuclideanSpace ℝ (Fin 2)) : Spacetime :=
  a + p 0 • b₁ + p 1 • b₂

theorem affineRectParam_def (a b₁ b₂ : Spacetime) :
    affineRectParam a b₁ b₂ = fun p ↦ a + p 0 • b₁ + p 1 • b₂ := by rfl

@[simp] theorem affineRectParam_apply (a b₁ b₂ : Spacetime) (p : EuclideanSpace ℝ (Fin 2)) :
    affineRectParam a b₁ b₂ p = a + p 0 • b₁ + p 1 • b₂ := by rfl

theorem continuous_affineRectParam (a b₁ b₂ : Spacetime) :
    Continuous (affineRectParam a b₁ b₂) := by
  rw [affineRectParam_def]
  exact (continuous_const.add ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 0).smul continuous_const)).add
    ((PiLp.continuous_apply 2 (fun _ ↦ ℝ) 1).smul continuous_const)

/-- Compact affine planar rectangle $\{a + s b_1 + t b_2 : s, t \in [0, 1]\}$. -/
def affineRectSet (a b₁ b₂ : Spacetime) : Set Spacetime :=
  affineRectParam a b₁ b₂ '' unitSquare

theorem affineRectSet_def (a b₁ b₂ : Spacetime) :
    affineRectSet a b₁ b₂ = affineRectParam a b₁ b₂ '' unitSquare := by rfl

theorem mem_affineRectSet_iff (a b₁ b₂ x : Spacetime) :
    x ∈ affineRectSet a b₁ b₂ ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1, x = a + s • b₁ + t • b₂ := by
  rw [affineRectSet_def]
  constructor
  · rintro ⟨p, hp, rfl⟩
    rw [mem_unitSquare_iff] at hp
    exact ⟨p 0, hp.1, p 1, hp.2, rfl⟩
  · rintro ⟨s, hs, t, ht, rfl⟩
    refine ⟨WithLp.toLp 2 ![s, t], ?_, by simp [affineRectParam_apply]⟩
    rw [mem_unitSquare_iff]
    exact ⟨hs, ht⟩

theorem isCompact_affineRectSet (a b₁ b₂ : Spacetime) : IsCompact (affineRectSet a b₁ b₂) := by
  rw [affineRectSet_def]
  exact isCompact_unitSquare.image (continuous_affineRectParam a b₁ b₂)

/-- Canonical rectangular surface parametrization $(s, t) \mapsto (a^0 + s b^0, a^1, a^2 + s b^2,
a^3 + t b^3)$ from Definition `d.ts.1`. -/
noncomputable def canonRectParam (a : Spacetime) (b0 b2 b3 : ℝ) :
    EuclideanSpace ℝ (Fin 2) → Spacetime :=
  affineRectParam a (b0 • e₀ + b2 • e₂) (b3 • e₃)

theorem canonRectParam_def (a : Spacetime) (b0 b2 b3 : ℝ) :
    canonRectParam a b0 b2 b3 = affineRectParam a (b0 • e₀ + b2 • e₂) (b3 • e₃) := by rfl

@[simp] theorem canonRectParam_apply (a : Spacetime) (b0 b2 b3 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    canonRectParam a b0 b2 b3 p = a + p 0 • (b0 • e₀ + b2 • e₂) + p 1 • (b3 • e₃) := by rfl

theorem canonRectParam_apply_coords (a : Spacetime) (b0 b2 b3 : ℝ)
    (p : EuclideanSpace ℝ (Fin 2)) :
    canonRectParam a b0 b2 b3 p = WithLp.toLp 2
      ![a 0 + p 0 * b0, a 1, a 2 + p 0 * b2, a 3 + p 1 * b3] := by
  ext i; fin_cases i <;> simp

/-- Canonical rectangular surface $\{ (a^0 + s b^0, a^1, a^2 + s b^2, a^3 + t b^3) : s, t \in
[0, 1] \}$ from Definition `d.ts.1`. -/
noncomputable def canonRectSet (a : Spacetime) (b0 b2 b3 : ℝ) : Set Spacetime :=
  affineRectSet a (b0 • e₀ + b2 • e₂) (b3 • e₃)

theorem canonRectSet_def (a : Spacetime) (b0 b2 b3 : ℝ) :
    canonRectSet a b0 b2 b3 = affineRectSet a (b0 • e₀ + b2 • e₂) (b3 • e₃) := by rfl

theorem mem_canonRectSet_iff (a : Spacetime) (b0 b2 b3 : ℝ) (x : Spacetime) :
    x ∈ canonRectSet a b0 b2 b3 ↔
      ∃ s ∈ Set.Icc (0 : ℝ) 1, ∃ t ∈ Set.Icc (0 : ℝ) 1,
        x = WithLp.toLp 2 ![a 0 + s * b0, a 1, a 2 + s * b2, a 3 + t * b3] := by
  rw [canonRectSet_def, mem_affineRectSet_iff]
  constructor <;> rintro ⟨s, hs, t, ht, hx⟩ <;> refine ⟨s, hs, t, ht, ?_⟩ <;>
    · rw [hx]; ext i; fin_cases i <;> simp

/-- Direction subspace spanned by $(b^0, 0, b^2, 0)$ and $(0, 0, 0, b^3)$. -/
noncomputable def canonPlane (b0 b2 b3 : ℝ) : Submodule ℝ Spacetime :=
  Submodule.span ℝ ({b0 • e₀ + b2 • e₂, b3 • e₃} : Set Spacetime)

theorem canonPlane_def (b0 b2 b3 : ℝ) :
    canonPlane b0 b2 b3 = Submodule.span ℝ ({b0 • e₀ + b2 • e₂, b3 • e₃} : Set Spacetime) := by
  rfl

theorem mem_canonPlane_iff (b0 b2 b3 : ℝ) (v : Spacetime) :
    v ∈ canonPlane b0 b2 b3 ↔ ∃ s t : ℝ, v = s • (b0 • e₀ + b2 • e₂) + t • (b3 • e₃) := by
  rw [canonPlane_def, Submodule.mem_span_pair]
  exact ⟨fun ⟨s, t, h⟩ ↦ ⟨s, t, h.symm⟩, fun ⟨s, t, h⟩ ↦ ⟨s, t, h.symm⟩⟩

/-! ### Infimum Characterization and Boost Parametrization -/

/-- Extended-nonnegative squared spatial-to-temporal ratio $|v|^2 / (v^0)^2 \in [0, \infty]$
for $\vec{v} = (v^0, v)$, taking the value $\top$ when $v^0 = 0$ and $\vec{v} \neq 0$. -/
noncomputable def ratioSq (v : Spacetime) : ℝ≥0∞ :=
  ENNReal.ofReal (‖spatialPart v‖ ^ 2) / ENNReal.ofReal (v 0 ^ 2)

theorem ratioSq_def (v : Spacetime) :
    ratioSq v = ENNReal.ofReal (‖spatialPart v‖ ^ 2) / ENNReal.ofReal (v 0 ^ 2) := by rfl

private theorem spatialPart_zero : spatialPart 0 = 0 := by
  ext i; simp [spatialPart_apply]

theorem ratioSq_smul {c : ℝ} (hc : c ≠ 0) (v : Spacetime) : ratioSq (c • v) = ratioSq v := by
  have hc2 : 0 < c ^ 2 := sq_pos_of_ne_zero hc
  have hne0 : ENNReal.ofReal (c ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hc2).ne'
  have hnetop : ENNReal.ofReal (c ^ 2) ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [ratioSq_def, ratioSq_def, spatialPart_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    PiLp.smul_apply, smul_eq_mul, mul_pow, ENNReal.ofReal_mul hc2.le,
    ENNReal.ofReal_mul hc2.le, ENNReal.mul_div_mul_left _ _ hne0 hnetop]

theorem ratioSq_eq_top_of_zero {v : Spacetime} (hv : v ≠ 0) (hv0 : v 0 = 0) :
    ratioSq v = ⊤ := by
  have hsp : 0 < ‖spatialPart v‖ ^ 2 := by
    have hnorm : 0 < ‖v‖ ^ 2 := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
    rw [normSq_spacetime, hv0, sq, mul_zero, zero_add] at hnorm
    exact hnorm
  rw [ratioSq_def, hv0]
  simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, ENNReal.ofReal_zero]
  exact ENNReal.div_zero (ENNReal.ofReal_pos.mpr hsp).ne'

theorem one_lt_ratioSq_iff (v : Spacetime) : 1 < ratioSq v ↔ IsSpacelikeVec v := by
  rw [isSpacelikeVec_iff, minkowskiInner_self_eq]
  by_cases hv0 : v 0 = 0
  · by_cases hv : v = 0
    · subst hv; rw [ratioSq_def, spatialPart_zero]; simp
    · rw [ratioSq_eq_top_of_zero hv hv0, hv0]
      have hsp : 0 < ‖spatialPart v‖ ^ 2 := by
        have := sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hv)
        rwa [normSq_spacetime, hv0, sq, mul_zero, zero_add] at this
      simp [hsp]
  · have hb : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
    have hy0 : ENNReal.ofReal (v 0 ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
    rw [ratioSq_def, ENNReal.lt_div_iff_mul_lt (Or.inl hy0) (Or.inl ENNReal.ofReal_ne_top),
      one_mul, ENNReal.ofReal_lt_ofReal_iff_of_nonneg (sq_nonneg _)]
    constructor <;> intro h <;> linarith

theorem ratioSq_lt_one_iff {v : Spacetime} (hv : v ≠ 0) :
    ratioSq v < 1 ↔ IsTimelikeVec v := by
  rw [isTimelikeVec_iff, minkowskiInner_self_eq]
  by_cases hv0 : v 0 = 0
  · rw [ratioSq_eq_top_of_zero hv hv0, hv0]
    simp
  · have hb : 0 < v 0 ^ 2 := sq_pos_of_ne_zero hv0
    have hy0 : ENNReal.ofReal (v 0 ^ 2) ≠ 0 := (ENNReal.ofReal_pos.mpr hb).ne'
    rw [ratioSq_def, ENNReal.div_lt_iff (Or.inl hy0) (Or.inl ENNReal.ofReal_ne_top),
      one_mul, ENNReal.ofReal_lt_ofReal_iff hb]
    constructor <;> intro h <;> linarith

theorem one_le_ratioSq_iff {v : Spacetime} (hv : v ≠ 0) :
    1 ≤ ratioSq v ↔ 0 ≤ minkowskiInner v v := by
  rw [← not_lt, ← not_lt, ratioSq_lt_one_iff hv, isTimelikeVec_iff]

/-- A non-trivial direction subspace $TS \subset \mathbb{R}^4$ is space-like when
$1 < \inf_{0 \neq v \in TS} |v|^2 / (v^0)^2$ (Eq. `e.inf.2`). -/
def IsSpacelikePlane (TS : Submodule ℝ Spacetime) : Prop :=
  (∃ v ∈ TS, v ≠ 0) ∧ 1 < ⨅ v ∈ { v ∈ TS | v ≠ 0 }, ratioSq v

/-- A non-trivial direction subspace $TS \subset \mathbb{R}^4$ is time-like when
$\inf_{0 \neq v \in TS} |v|^2 / (v^0)^2 < 1$ (Eq. `e.inf.1`). -/
def IsTimelikePlane (TS : Submodule ℝ Spacetime) : Prop :=
  (∃ v ∈ TS, v ≠ 0) ∧ ⨅ v ∈ { v ∈ TS | v ≠ 0 }, ratioSq v < 1

theorem isSpacelikePlane_def (TS : Submodule ℝ Spacetime) :
    IsSpacelikePlane TS ↔ (∃ v ∈ TS, v ≠ 0) ∧ 1 < ⨅ v ∈ { v ∈ TS | v ≠ 0 }, ratioSq v := by
  rfl

theorem isTimelikePlane_def (TS : Submodule ℝ Spacetime) :
    IsTimelikePlane TS ↔ (∃ v ∈ TS, v ≠ 0) ∧ ⨅ v ∈ { v ∈ TS | v ≠ 0 }, ratioSq v < 1 := by
  rfl

theorem not_isSpacelikePlane_bot : ¬ IsSpacelikePlane ⊥ := by
  rintro ⟨⟨v, hv, hne⟩, _⟩
  simp only [Submodule.mem_bot] at hv
  exact hne hv

theorem not_isTimelikePlane_bot : ¬ IsTimelikePlane ⊥ := by
  rintro ⟨⟨v, hv, hne⟩, _⟩
  simp only [Submodule.mem_bot] at hv
  exact hne hv

/-- Equivalence of the infimum characterization `e.inf.2` with every nonzero vector in $TS$ being
space-like (proved via compactness of the Euclidean unit sphere in $TS$). -/
theorem isSpacelikePlane_iff (TS : Submodule ℝ Spacetime) :
    IsSpacelikePlane TS ↔ (∃ v ∈ TS, v ≠ 0) ∧ ∀ v ∈ TS, v ≠ 0 → IsSpacelikeVec v := by
  rw [isSpacelikePlane_def]
  constructor
  · rintro ⟨hne, hinf⟩
    refine ⟨hne, fun v hv hv0 ↦ ?_⟩
    rw [← one_lt_ratioSq_iff]
    exact lt_of_lt_of_le hinf (iInf₂_le v ⟨hv, hv0⟩)
  · rintro ⟨⟨v₀, hv₀, hv₀ne⟩, hall⟩
    refine ⟨⟨v₀, hv₀, hv₀ne⟩, ?_⟩
    let K : Set Spacetime := (TS : Set Spacetime) ∩ Metric.sphere 0 1
    have hK_compact : IsCompact K :=
      (isCompact_sphere (0 : Spacetime) 1).inter_left TS.isClosed_of_finiteDimensional
    have hK_ne : K.Nonempty := by
      refine ⟨‖v₀‖⁻¹ • v₀, TS.smul_mem _ hv₀, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hv₀ne)]
    obtain ⟨u_max, hu_max, hmax⟩ :=
      hK_compact.exists_isMaxOn hK_ne
        (by fun_prop : Continuous fun u : Spacetime ↦ u 0 ^ 2).continuousOn
    set M : ℝ := u_max 0 ^ 2
    have hu_max_norm : ‖u_max‖ = 1 := by simpa [K] using hu_max.2
    have hu_max_ne : u_max ≠ 0 := norm_ne_zero_iff.mp (by rw [hu_max_norm]; exact one_ne_zero)
    have hM_lt : M < 1 / 2 := by
      have hsp := hall u_max hu_max.1 hu_max_ne
      rw [isSpacelikeVec_iff, minkowskiInner_self_eq] at hsp
      have hsum : u_max 0 ^ 2 + ‖spatialPart u_max‖ ^ 2 = 1 := by
        rw [← normSq_spacetime, hu_max_norm, one_pow]
      linarith
    have hc_gt : (1 : ℝ≥0∞) < ENNReal.ofReal (1 - M) / ENNReal.ofReal (1 / 2) := by
      have hy0 : ENNReal.ofReal (1 / 2 : ℝ) ≠ 0 := (ENNReal.ofReal_pos.mpr (by norm_num)).ne'
      rw [ENNReal.lt_div_iff_mul_lt (Or.inl hy0) (Or.inl ENNReal.ofReal_ne_top), one_mul,
        ENNReal.ofReal_lt_ofReal_iff (by linarith)]
      linarith
    refine lt_of_lt_of_le hc_gt (le_iInf₂ fun v ⟨hvTS, hvne⟩ ↦ ?_)
    let u : Spacetime := ‖v‖⁻¹ • v
    have huK : u ∈ K := by
      refine ⟨TS.smul_mem _ hvTS, ?_⟩
      rw [Metric.mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),
        inv_mul_cancel₀ (norm_ne_zero_iff.mpr hvne)]
    have hu_norm : ‖u‖ = 1 := by simpa [K] using huK.2
    have hu_sum : u 0 ^ 2 + ‖spatialPart u‖ ^ 2 = 1 := by
      rw [← normSq_spacetime, hu_norm, one_pow]
    have hu0 : u 0 ^ 2 ≤ M := hmax huK
    have hsp_ge : 1 - M ≤ ‖spatialPart u‖ ^ 2 := by linarith
    have hrat : ratioSq v = ratioSq u :=
      (ratioSq_smul (inv_ne_zero (norm_ne_zero_iff.mpr hvne)) v).symm
    rw [hrat, ratioSq_def]
    exact ENNReal.div_le_div (ENNReal.ofReal_le_ofReal hsp_ge)
      (ENNReal.ofReal_le_ofReal (le_trans hu0 hM_lt.le))

/-- Equivalence of the infimum characterization `e.inf.1` with existence of a time-like vector
in $TS$. -/
theorem isTimelikePlane_iff (TS : Submodule ℝ Spacetime) :
    IsTimelikePlane TS ↔ ∃ v ∈ TS, IsTimelikeVec v := by
  rw [isTimelikePlane_def]
  constructor
  · rintro ⟨_, hinf⟩
    by_contra hno
    push Not at hno
    have hge : 1 ≤ ⨅ v ∈ { v ∈ TS | v ≠ 0 }, ratioSq v := by
      refine le_iInf₂ fun v ⟨hvTS, hvne⟩ ↦ ?_
      rw [one_le_ratioSq_iff hvne]
      have hnt := hno v hvTS
      rw [isTimelikeVec_iff] at hnt
      exact not_lt.mp hnt
    exact (not_le_of_gt hinf) hge
  · rintro ⟨v, hvTS, hv⟩
    have hvne : v ≠ 0 := by
      rintro rfl
      rw [isTimelikeVec_iff, minkowskiInner_zero_left] at hv
      exact lt_irrefl 0 hv
    refine ⟨⟨v, hvTS, hvne⟩, ?_⟩
    exact lt_of_le_of_lt (iInf₂_le v ⟨hvTS, hvne⟩) ((ratioSq_lt_one_iff hvne).mpr hv)

theorem lorentzGroup4_isSpacelikePlane_iff (Λ : LorentzGroup4) (TS : Submodule ℝ Spacetime) :
    IsSpacelikePlane (TS.map (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap) ↔
      IsSpacelikePlane TS := by
  rw [isSpacelikePlane_iff, isSpacelikePlane_iff]
  constructor
  · rintro ⟨⟨w, ⟨v, hv, rfl⟩, hw⟩, hall⟩
    have hvne : v ≠ 0 := fun h ↦ hw (by simp [h])
    refine ⟨⟨v, hv, hvne⟩, fun u hu hune ↦ ?_⟩
    rw [← lorentzGroup4_isSpacelikeVec_iff Λ u]
    exact hall _ (Submodule.mem_map_of_mem hu) fun h ↦
      hune ((Λ : Spacetime ≃L[ℝ] Spacetime).injective (by simpa using h))
  · rintro ⟨⟨v, hv, hvne⟩, hall⟩
    refine ⟨⟨(Λ : Spacetime ≃L[ℝ] Spacetime) v, Submodule.mem_map_of_mem hv, fun h ↦
      hvne ((Λ : Spacetime ≃L[ℝ] Spacetime).injective (by simpa using h))⟩, ?_⟩
    rintro w ⟨u, hu, rfl⟩ hwne
    have hune : u ≠ 0 := fun h ↦ hwne (by simp [h])
    change IsSpacelikeVec ((Λ : Spacetime ≃L[ℝ] Spacetime) u)
    rw [lorentzGroup4_isSpacelikeVec_iff]
    exact hall u hu hune

theorem lorentzGroup4_isTimelikePlane_iff (Λ : LorentzGroup4) (TS : Submodule ℝ Spacetime) :
    IsTimelikePlane (TS.map (Λ : Spacetime ≃L[ℝ] Spacetime).toLinearMap) ↔
      IsTimelikePlane TS := by
  rw [isTimelikePlane_iff, isTimelikePlane_iff]
  constructor
  · rintro ⟨w, ⟨v, hv, rfl⟩, hw⟩
    exact ⟨v, hv, (lorentzGroup4_isTimelikeVec_iff Λ v).mp hw⟩
  · rintro ⟨v, hv, hv_tl⟩
    exact ⟨(Λ : Spacetime ≃L[ℝ] Spacetime) v, Submodule.mem_map_of_mem hv,
      (lorentzGroup4_isTimelikeVec_iff Λ v).mpr hv_tl⟩

private theorem minkowskiInner_canon_comb (b0 b2 b3 s t : ℝ) :
    minkowskiInner (s • (b0 • e₀ + b2 • e₂) + t • (b3 • e₃))
      (s • (b0 • e₀ + b2 • e₂) + t • (b3 • e₃)) =
      s ^ 2 * (b2 ^ 2 - b0 ^ 2) + t ^ 2 * b3 ^ 2 := by
  simp [minkowskiInner_def]; ring

/-- Definition `d.ts.1`: a non-degenerate canonical rectangular plane is space-like iff
$|b^0| < |b^2|$. -/
theorem canonRect_spacelike_iff {b0 b2 b3 : ℝ} (hb : b0 ≠ 0 ∨ b2 ≠ 0) :
    IsSpacelikePlane (canonPlane b0 b2 b3) ↔ |b0| < |b2| := by
  have hv₁_ne : b0 • e₀ + b2 • e₂ ≠ 0 := by
    intro h
    have h0 := congrArg (fun x : Spacetime ↦ x 0) h
    have h2 := congrArg (fun x : Spacetime ↦ x 2) h
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, e₀_apply, e₂_apply, PiLp.zero_apply]
      at h0 h2
    norm_num at h0 h2
    rcases hb with h0' | h2'
    · exact h0' h0
    · exact h2' h2
  have hv₁_mem : b0 • e₀ + b2 • e₂ ∈ canonPlane b0 b2 b3 := by
    rw [mem_canonPlane_iff]; exact ⟨1, 0, by simp⟩
  rw [isSpacelikePlane_iff]
  constructor
  · rintro ⟨_, hall⟩
    have hsp := hall _ hv₁_mem hv₁_ne
    rw [isSpacelikeVec_iff] at hsp
    have hnorm := minkowskiInner_canon_comb b0 b2 b3 1 0
    simp only [one_smul, zero_smul, add_zero, one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul] at hnorm
    rw [hnorm] at hsp
    exact sq_lt_sq.mp (by linarith)
  · intro hlt
    refine ⟨⟨_, hv₁_mem, hv₁_ne⟩, fun v hv hvne ↦ ?_⟩
    rw [mem_canonPlane_iff] at hv
    rcases hv with ⟨s, t, rfl⟩
    rw [isSpacelikeVec_iff, minkowskiInner_canon_comb]
    have hdiff : 0 < b2 ^ 2 - b0 ^ 2 := by nlinarith [sq_lt_sq.mpr hlt]
    by_cases hs : s = 0
    · subst hs
      have htb : t * b3 ≠ 0 := by
        intro h
        apply hvne
        simp [smul_smul, h]
      nlinarith [sq_pos_of_ne_zero htb, show (t * b3) ^ 2 = t ^ 2 * b3 ^ 2 by ring]
    · nlinarith [sq_pos_of_ne_zero hs, sq_nonneg (t * b3)]

/-- Definition `d.ts.1`: a canonical rectangular plane is time-like iff $|b^2| < |b^0|$. -/
theorem canonRect_timelike_iff (b0 b2 b3 : ℝ) :
    IsTimelikePlane (canonPlane b0 b2 b3) ↔ |b2| < |b0| := by
  rw [isTimelikePlane_iff]
  constructor
  · rintro ⟨v, hv, htl⟩
    rw [mem_canonPlane_iff] at hv
    rcases hv with ⟨s, t, rfl⟩
    rw [isTimelikeVec_iff, minkowskiInner_canon_comb] at htl
    have hdiff : b2 ^ 2 - b0 ^ 2 < 0 := by
      by_contra hge
      push Not at hge
      nlinarith [sq_nonneg s, sq_nonneg (t * b3)]
    exact sq_lt_sq.mp (by linarith)
  · intro hlt
    refine ⟨b0 • e₀ + b2 • e₂, (mem_canonPlane_iff b0 b2 b3 _).mpr ⟨1, 0, by simp⟩, ?_⟩
    rw [isTimelikeVec_iff]
    have hnorm := minkowskiInner_canon_comb b0 b2 b3 1 0
    simp only [one_smul, zero_smul, add_zero, one_pow, one_mul, ne_eq, OfNat.ofNat_ne_zero,
      not_false_eq_true, zero_pow, zero_mul] at hnorm
    rw [hnorm]
    linarith [sq_lt_sq.mpr hlt]

/-- Hyperbolic boost parametrization for a time-like canonical rectangular surface (`|b²| < |b⁰|`).
Expresses `canonRectParam a b0 b2 b3` as a translation by `a` of a `boostX2 φ` boost applied to a
rectangle in the $x^0$-$x^3$ plane. -/
theorem boostX2_timelike_param (a : Spacetime) {b0 b2 : ℝ} (b3 : ℝ) (h : |b2| < |b0|) :
    ∃ (α φ : ℝ), α ≠ 0 ∧ ∀ p : EuclideanSpace ℝ (Fin 2),
      canonRectParam a b0 b2 b3 p =
        a + ((boostX2 φ : LorentzGroup4) : Spacetime → Spacetime)
          (affineRectParam 0 (α • e₀) (b3 • e₃) p) := by
  have hb0 : b0 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h; exact absurd h (not_lt_of_ge (abs_nonneg b2))
  have hq : |b2 / b0| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hb0)]; exact h
  let φ : ℝ := Real.artanh (b2 / b0)
  let α : ℝ := b0 / Real.cosh φ
  have hch : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have htanh : Real.tanh φ = b2 / b0 := Real.tanh_artanh (abs_lt.mp hq)
  have hα0 : α ≠ 0 := div_ne_zero hb0 hch
  have hαch : α * Real.cosh φ = b0 := div_mul_cancel₀ b0 hch
  have hαsh : α * Real.sinh φ = b2 := by
    calc α * Real.sinh φ
        = b0 * (Real.sinh φ / Real.cosh φ) := by dsimp [α]; ring
      _ = b0 * Real.tanh φ := by rw [Real.tanh_eq_sinh_div_cosh]
      _ = b2 := by rw [htanh]; exact mul_div_cancel₀ b2 hb0
  refine ⟨α, φ, hα0, fun p ↦ ?_⟩
  rw [canonRectParam_apply_coords]
  change _ = a + ((boostX2 φ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
    (affineRectParam 0 (α • e₀) (b3 • e₃) p)
  rw [boostX2_apply]
  ext i; fin_cases i <;> simp [affineRectParam_apply]
  · linear_combination -p 0 * hαch
  · linear_combination -p 0 * hαsh

/-- Equation `e.a.1`: hyperbolic boost parametrization for a space-like canonical rectangular
surface (`|b⁰| < |b²|`). Expresses `canonRectParam a b0 b2 b3` as a translation by `a` of a
`boostX2 φ` boost applied to a rectangle in the $x^2$-$x^3$ plane. -/
theorem boostX2_spacelike_param (a : Spacetime) {b0 b2 : ℝ} (b3 : ℝ) (h : |b0| < |b2|) :
    ∃ (α φ : ℝ), α ≠ 0 ∧ ∀ p : EuclideanSpace ℝ (Fin 2),
      canonRectParam a b0 b2 b3 p =
        a + ((boostX2 φ : LorentzGroup4) : Spacetime → Spacetime)
          (affineRectParam 0 (α • e₂) (b3 • e₃) p) := by
  have hb2 : b2 ≠ 0 := by
    intro h0; rw [h0, abs_zero] at h; exact absurd h (not_lt_of_ge (abs_nonneg b0))
  have hq : |b0 / b2| < 1 := by
    rw [abs_div, div_lt_one (abs_pos.mpr hb2)]; exact h
  let φ : ℝ := Real.artanh (b0 / b2)
  let α : ℝ := b2 / Real.cosh φ
  have hch : Real.cosh φ ≠ 0 := (Real.cosh_pos φ).ne'
  have htanh : Real.tanh φ = b0 / b2 := Real.tanh_artanh (abs_lt.mp hq)
  have hα0 : α ≠ 0 := div_ne_zero hb2 hch
  have hαch : α * Real.cosh φ = b2 := div_mul_cancel₀ b2 hch
  have hαsh : α * Real.sinh φ = b0 := by
    calc α * Real.sinh φ
        = b2 * (Real.sinh φ / Real.cosh φ) := by dsimp [α]; ring
      _ = b2 * Real.tanh φ := by rw [Real.tanh_eq_sinh_div_cosh]
      _ = b0 := by rw [htanh]; exact mul_div_cancel₀ b0 hb2
  refine ⟨α, φ, hα0, fun p ↦ ?_⟩
  rw [canonRectParam_apply_coords]
  change _ = a + ((boostX2 φ : LorentzGroup4) : Spacetime ≃L[ℝ] Spacetime)
    (affineRectParam 0 (α • e₂) (b3 • e₃) p)
  rw [boostX2_apply]
  ext i; fin_cases i <;> simp [affineRectParam_apply]
  · linear_combination -p 0 * hαsh
  · linear_combination -p 0 * hαch

end Papers.arxiv_2303_00156
