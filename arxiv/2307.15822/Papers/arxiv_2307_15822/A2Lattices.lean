module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Doug Hardin, Nathaniel Tenpas, "Universally
   Optimal Periodic Configurations in the Plane", arXiv:2307.15822v4,
   https://arxiv.org/abs/2307.15822, DOI: https://doi.org/10.19086/da.144978. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_15822.PolyLPFramework

/-!
# Planar Hexagonal and Rectangular Lattices, Symmetries, Duals, and Configurations

Formalizes the planar rectangular lattice `L = ℤ × √3 ℤ`, hexagonal lattice `A₂`, rotated/scaled
hexagonal lattice `(1 / √3) R_{-π/6} A₂`, their duals, point symmetry groups, fundamental domains,
cosine-transformed domain `tildeDeltaA2`, dual fundamental domains, index sets, interpolation
nodes, and explicit periodic configurations (`omega2Star`, `omega3Star`, `honeycomb2Config`,
`omega4Star`, `omega6Star`) from Sections 1 and 3 of Hardin and Tenpas, *Universally Optimal
Periodic Configurations in the Plane* (`arXiv:2307.15822v4`), proved under standard Lean axioms.

## Main declarations

* `vec2`, `rot2`, `aL`, `rectLatticeL`, `a2RealBasis`, `hexLatticeA2`, `rotHexRealBasis`,
  `rotHexLattice`.
* `pointSymGroup_rectLatticeL_eq_coordReflGroup`, `pointSymGroup_rotHexLattice`, `hexSym`,
  `equivHexSym`, `card_pointSymGroup_hexLatticeA2`.
* `fundDomL`, `fundDomA2`, `tildeDeltaA2`, `mem_image_cosTransform_fundDomA2_iff`,
  `dualFundDomL`, `dualFundDomA2`.
* `indexSet1`, `indexSet2`, `indexSet3`, `indexSet6`, `tildeNodes1`, `tildeNodes2`,
  `tildeNodes3`, `tildeNodes6`.
* `omega2Star`, `omega3Star`, `honeycomb2Config`, `omega4Star`, `omega6Star`, and their
  `IsCosetReps` and cosine-node characterizations.
-/

@[expose] public section

namespace Papers.arxiv_2307_15822

noncomputable section

open Module Submodule
open scoped InnerProductSpace Pointwise

/-! ### 1. Planar Vector and Rotation API -/

/-- Planar vector `(x₁, x₂)` in `EuclideanSpace ℝ (Fin 2)`. -/
def vec2 (x₁ x₂ : ℝ) : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![x₁, x₂]

theorem vec2_def (x₁ x₂ : ℝ) : vec2 x₁ x₂ = WithLp.toLp 2 ![x₁, x₂] := rfl
@[simp] theorem vec2_apply_zero (x₁ x₂ : ℝ) : vec2 x₁ x₂ 0 = x₁ := rfl
@[simp] theorem vec2_apply_one (x₁ x₂ : ℝ) : vec2 x₁ x₂ 1 = x₂ := rfl

theorem vec2_ext {x y : EuclideanSpace ℝ (Fin 2)} (h0 : x 0 = y 0) (h1 : x 1 = y 1) : x = y := by
  ext i; fin_cases i <;> assumption

theorem eq_vec2 (x : EuclideanSpace ℝ (Fin 2)) : x = vec2 (x 0) (x 1) := vec2_ext rfl rfl
@[simp] theorem vec2_zero : vec2 0 0 = 0 := by apply vec2_ext <;> simp
@[simp] theorem vec2_add (x₁ x₂ y₁ y₂ : ℝ) :
    vec2 x₁ x₂ + vec2 y₁ y₂ = vec2 (x₁ + y₁) (x₂ + y₂) := by apply vec2_ext <;> simp
@[simp] theorem vec2_sub (x₁ x₂ y₁ y₂ : ℝ) :
    vec2 x₁ x₂ - vec2 y₁ y₂ = vec2 (x₁ - y₁) (x₂ - y₂) := by apply vec2_ext <;> simp
@[simp] theorem vec2_neg (x₁ x₂ : ℝ) : -vec2 x₁ x₂ = vec2 (-x₁) (-x₂) :=
  vec2_ext (by simp) (by simp)
@[simp] theorem vec2_smul (c x₁ x₂ : ℝ) : c • vec2 x₁ x₂ = vec2 (c * x₁) (c * x₂) :=
  vec2_ext (by simp) (by simp)
@[simp] theorem vec2_zsmul (k : ℤ) (x₁ x₂ : ℝ) : k • vec2 x₁ x₂ = vec2 (k * x₁) (k * x₂) := by
  apply vec2_ext <;> simp [zsmul_eq_mul]
@[simp] theorem inner_vec2 (x₁ x₂ y₁ y₂ : ℝ) :
    ⟪vec2 x₁ x₂, vec2 y₁ y₂⟫_ℝ = x₁ * y₁ + x₂ * y₂ := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
theorem norm_sq_vec2 (x₁ x₂ : ℝ) : ‖vec2 x₁ x₂‖ ^ 2 = x₁ ^ 2 + x₂ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Planar counterclockwise rotation by angle `θ` as a linear isometry equivalence. -/
def rot2 (θ : ℝ) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) where
  toFun x := vec2 (Real.cos θ * x 0 - Real.sin θ * x 1) (Real.sin θ * x 0 + Real.cos θ * x 1)
  invFun x := vec2 (Real.cos θ * x 0 + Real.sin θ * x 1) (-Real.sin θ * x 0 + Real.cos θ * x 1)
  map_add' x y := by apply vec2_ext <;> simp <;> ring
  map_smul' c x := by apply vec2_ext <;> simp <;> ring
  left_inv x := vec2_ext (by simp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ)
    (by simp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ)
  right_inv x := vec2_ext (by simp; linear_combination x 0 * Real.cos_sq_add_sin_sq θ)
    (by simp; linear_combination x 1 * Real.cos_sq_add_sin_sq θ)
  norm_map' x := by
    change ‖vec2 (Real.cos θ * x 0 - Real.sin θ * x 1)
      (Real.sin θ * x 0 + Real.cos θ * x 1)‖ = ‖x‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), norm_sq_vec2,
      EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
    simp only; linear_combination (x 0 ^ 2 + x 1 ^ 2) * Real.cos_sq_add_sin_sq θ

@[simp] theorem rot2_apply_zero (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ x 0 = Real.cos θ * x 0 - Real.sin θ * x 1 := rfl
@[simp] theorem rot2_apply_one (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rot2 θ x 1 = Real.sin θ * x 0 + Real.cos θ * x 1 := rfl
@[simp] theorem rot2_apply_vec2 (θ x₁ x₂ : ℝ) :
    rot2 θ (vec2 x₁ x₂) =
      vec2 (Real.cos θ * x₁ - Real.sin θ * x₂) (Real.sin θ * x₁ + Real.cos θ * x₂) := rfl
@[simp] theorem rot2_zero : rot2 0 = 1 := by ext x i; fin_cases i <;> simp

theorem rot2_add (θ₁ θ₂ : ℝ) : rot2 (θ₁ + θ₂) = rot2 θ₁ * rot2 θ₂ := by
  ext x i; change rot2 (θ₁ + θ₂) x i = rot2 θ₁ (rot2 θ₂ x) i
  fin_cases i <;> simp [Real.cos_add, Real.sin_add] <;> ring

@[simp] theorem rot2_symm (θ : ℝ) : (rot2 θ).symm = rot2 (-θ) := by
  ext x i
  have h : rot2 θ ((rot2 θ).symm x) = rot2 θ (rot2 (-θ) x) := by
    rw [LinearIsometryEquiv.apply_symm_apply]; change x = (rot2 θ * rot2 (-θ)) x
    rw [← rot2_add, add_neg_cancel, rot2_zero]; rfl
  rw [(rot2 θ).injective h]

/-! ### 2. Rectangular Lattice `L`, Hexagonal Lattice `A₂`, and Rotated Hexagonal Lattice -/

/-- Side-length vector `aL = (1, √3)` generating `L = ℤ × √3 ℤ`. -/
def aL : Fin 2 → ℝ := ![1, Real.sqrt 3]

theorem aL_def : aL = ![1, Real.sqrt 3] := rfl
@[simp] theorem aL_zero : aL 0 = 1 := rfl
@[simp] theorem aL_one : aL 1 = Real.sqrt 3 := rfl
theorem aL_pos (i : Fin 2) : 0 < aL i := by fin_cases i <;> simp [Real.sqrt_pos]
theorem aL_ne_zero (i : Fin 2) : aL i ≠ 0 := (aL_pos i).ne'

@[simp] theorem cosTransform_aL_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    cosTransform aL x 0 = Real.cos (2 * Real.pi * x 0) := by simp [cosTransform_def]
@[simp] theorem cosTransform_aL_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    cosTransform aL x 1 = Real.cos (2 * Real.pi * x 1 / Real.sqrt 3) := by simp [cosTransform_def]

/-- The rectangular lattice `L = ℤ × √3 ℤ` in `EuclideanSpace ℝ (Fin 2)`. -/
def rectLatticeL : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) := rectLattice aL

theorem rectLatticeL_def : rectLatticeL = rectLattice aL := rfl
instance instDiscreteTopologyRectLatticeL : DiscreteTopology rectLatticeL :=
  instDiscreteTopologyRectLattice aL
instance instIsZLatticeRectLatticeL : IsZLattice ℝ rectLatticeL :=
  isZLattice_rectLattice aL_ne_zero

theorem mem_rectLatticeL_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rectLatticeL ↔ ∃ m n : ℤ, x = vec2 m (n * Real.sqrt 3) := by
  rw [rectLatticeL_def, mem_rectLattice_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k 0, k 1, vec2_ext (by simpa using hk 0) (by simpa using hk 1)⟩, ?_⟩
  rintro ⟨m, n, rfl⟩; exact ⟨![m, n], fun j ↦ by fin_cases j <;> simp⟩

theorem mem_dual_rectLatticeL_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ ZLattice.dual rectLatticeL ↔ ∃ k₁ k₂ : ℤ, v = vec2 k₁ (k₂ / Real.sqrt 3) := by
  rw [rectLatticeL_def, dual_rectLattice aL_ne_zero, mem_rectLattice_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k 0, k 1, vec2_ext (by simpa using hk 0)
    (by simpa [div_eq_mul_inv] using hk 1)⟩, ?_⟩
  rintro ⟨k₁, k₂, rfl⟩; exact ⟨![k₁, k₂], fun j ↦ by fin_cases j <;> simp [div_eq_mul_inv]⟩

/-- Explicit `ℝ`-basis `(1, 0), (1/2, √3/2)` generating the hexagonal lattice `A₂`. -/
def a2RealBasis : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Basis.ofEquivFun
    { toFun := fun x ↦ ![x 0 - x 1 / Real.sqrt 3, 2 * x 1 / Real.sqrt 3]
      invFun := fun c ↦ vec2 (c 0 + c 1 / 2) (c 1 * Real.sqrt 3 / 2)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        exact vec2_ext (by simp; field_simp [hne]; ring) (by simp [hne])
      right_inv := fun c ↦ by
        have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        ext i; fin_cases i
        · simp; field_simp [hne]; ring
        · simp; field_simp [hne] }

@[simp] theorem a2RealBasis_zero : a2RealBasis 0 = vec2 1 0 := by
  apply vec2_ext <;> simp [a2RealBasis, Basis.ofEquivFun]
@[simp] theorem a2RealBasis_one : a2RealBasis 1 = vec2 (1 / 2) (Real.sqrt 3 / 2) := by
  apply vec2_ext <;> simp [a2RealBasis, Basis.ofEquivFun]

/-- The hexagonal lattice `A₂` spanned over `ℤ` by `(1, 0)` and `(1 / 2, √3 / 2)`. -/
def hexLatticeA2 : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range a2RealBasis)

theorem hexLatticeA2_def : hexLatticeA2 = Submodule.span ℤ (Set.range a2RealBasis) := rfl
instance instDiscreteTopologyHexLatticeA2 : DiscreteTopology hexLatticeA2 := by
  rw [hexLatticeA2_def]; infer_instance
instance instIsZLatticeHexLatticeA2 : IsZLattice ℝ hexLatticeA2 :=
  instIsZLatticeRealSpan a2RealBasis

theorem mem_hexLatticeA2_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ hexLatticeA2 ↔ ∃ m n : ℤ, x = vec2 (m + n / 2) (n * Real.sqrt 3 / 2) := by
  rw [hexLatticeA2_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, ?_⟩, fun ⟨m, n, hx⟩ ↦ ⟨![m, n], ?_⟩⟩
  · subst hc; rw [Fin.sum_univ_two, a2RealBasis_zero, a2RealBasis_one]
    apply vec2_ext <;> simp <;> ring
  · subst hx; rw [Fin.sum_univ_two, a2RealBasis_zero, a2RealBasis_one]
    apply vec2_ext <;> simp <;> ring

theorem rectLatticeL_le_hexLatticeA2 : rectLatticeL ≤ hexLatticeA2 := by
  intro x hx; obtain ⟨m, n, rfl⟩ := (mem_rectLatticeL_iff x).mp hx
  exact (mem_hexLatticeA2_iff _).mpr ⟨m - n, 2 * n, by apply vec2_ext <;> simp; ring⟩

/-- Two-point coset configuration `ω₂^* = {(0, 0), (1 / 2, √3 / 2)}` representing `A₂ ⧸ L`. -/
def omega2Star : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, vec2 (1 / 2) (Real.sqrt 3 / 2)]

theorem omega2Star_def : omega2Star = ![0, vec2 (1 / 2) (Real.sqrt 3 / 2)] := rfl
@[simp] theorem omega2Star_zero : omega2Star 0 = 0 := rfl
@[simp] theorem omega2Star_one : omega2Star 1 = vec2 (1 / 2) (Real.sqrt 3 / 2) := rfl

theorem isCosetReps_omega2Star : IsCosetReps rectLatticeL hexLatticeA2 omega2Star := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  rw [isCosetReps_iff]; refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
    · simp [zero_mem]
    · exact (mem_hexLatticeA2_iff _).mpr ⟨0, 1, by apply vec2_ext <;> simp⟩
  · obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff x).mp hx
    rcases (by omega : n % 2 = 0 ∨ n % 2 = 1) with hn | hn
    · refine ⟨0, ?_, fun j hj ↦ ?_⟩
      · dsimp only; rw [omega2Star_zero, sub_zero, mem_rectLatticeL_iff]
        have hn' : (n : ℝ) = 2 * ((n / 2 : ℤ) : ℝ) := by
          exact_mod_cast (by omega : n = 2 * (n / 2))
        exact ⟨m + n / 2, n / 2, by apply vec2_ext <;> simp [hn']; ring⟩
      · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl; · rfl
        obtain ⟨p, q, hpq⟩ := (mem_rectLatticeL_iff _).mp hj
        have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpq
        simp only [omega2Star_one, PiLp.sub_apply, vec2_apply_one] at h1
        have h2z : n - 1 = 2 * q := by
          exact_mod_cast mul_right_cancel₀ hne (by linear_combination 2 * h1 :
            ((n : ℝ) - 1) * Real.sqrt 3 = (2 * q) * Real.sqrt 3)
        omega
    · refine ⟨1, ?_, fun j hj ↦ ?_⟩
      · dsimp only; rw [omega2Star_one, mem_rectLatticeL_iff]
        have hn' : (n : ℝ) = 2 * (((n - 1) / 2 : ℤ) : ℝ) + 1 := by
          exact_mod_cast (by omega : n = 2 * ((n - 1) / 2) + 1)
        exact ⟨m + (n - 1) / 2, (n - 1) / 2, by apply vec2_ext <;> simp [hn'] <;> ring⟩
      · rcases Fin.exists_fin_two.mp ⟨j, rfl⟩ with rfl | rfl
        · obtain ⟨p, q, hpq⟩ := (mem_rectLatticeL_iff _).mp hj
          have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpq
          simp only [omega2Star_zero, sub_zero, vec2_apply_one] at h1
          have h2z : n = 2 * q := by
            exact_mod_cast mul_right_cancel₀ hne (by linear_combination 2 * h1 :
              (n : ℝ) * Real.sqrt 3 = (2 * q) * Real.sqrt 3)
          omega
        · rfl

/-- Dual lattice characterization `A₂^* = {(k₁, k₂ / √3) | k₁ ≡ k₂ (mod 2)}`. -/
theorem mem_dual_hexLatticeA2_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ ZLattice.dual hexLatticeA2 ↔
      ∃ k₁ k₂ : ℤ, Int.ModEq 2 k₁ k₂ ∧ v = vec2 k₁ (k₂ / Real.sqrt 3) := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro hv
    obtain ⟨k₁, k₂, rfl⟩ := (mem_dual_rectLatticeL_iff v).mp
      (ZLattice.dual_anti rectLatticeL_le_hexLatticeA2 hv)
    have hu₁ : vec2 (1 / 2) (Real.sqrt 3 / 2) ∈ hexLatticeA2 := by
      rw [← a2RealBasis_one, hexLatticeA2_def]; exact Submodule.subset_span ⟨1, rfl⟩
    obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hv _ hu₁; rw [inner_vec2] at hm
    have hmz : k₁ + k₂ = 2 * m := by exact_mod_cast (by field_simp [hne] at hm; linarith :
      (k₁ : ℝ) + k₂ = 2 * m)
    exact ⟨k₁, k₂, Int.modEq_iff_dvd.mpr ⟨m - k₁, by omega⟩, rfl⟩
  · rintro ⟨k₁, k₂, hmod, rfl⟩; rw [ZLattice.mem_dual]; intro x hx
    obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff x).mp hx
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    have hk2 : (k₂ : ℝ) = k₁ + 2 * q := by exact_mod_cast (by omega : k₂ = k₁ + 2 * q)
    exact ⟨k₁ * m + (k₁ * n + q * n), by
      rw [inner_vec2]; field_simp [hne]; rw [hk2]; push_cast; ring⟩

/-- Explicit `ℝ`-basis `(1/2, √3/6), (0, √3/3)` generating `(1 / √3) R_{-π/6} A₂`. -/
def rotHexRealBasis : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2)) :=
  Basis.ofEquivFun
    { toFun := fun x ↦ ![2 * x 0, Real.sqrt 3 * x 1 - x 0]
      invFun := fun c ↦ vec2 (c 0 / 2) (c 0 * Real.sqrt 3 / 6 + c 1 * Real.sqrt 3 / 3)
      map_add' := fun x y ↦ by ext i; fin_cases i <;> simp <;> ring
      map_smul' := fun r x ↦ by ext i; fin_cases i <;> simp <;> ring
      left_inv := fun x ↦ by
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        exact vec2_ext (by simp) (by simp; linear_combination x 1 * hsq / 3)
      right_inv := fun c ↦ by
        have hsq : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
        ext i; fin_cases i
        · simp; ring
        · simp; linear_combination (c 0 + 2 * c 1) * hsq / 6 }

@[simp] theorem rotHexRealBasis_zero : rotHexRealBasis 0 = vec2 (1 / 2) (Real.sqrt 3 / 6) := by
  apply vec2_ext <;> simp [rotHexRealBasis, Basis.ofEquivFun]
@[simp] theorem rotHexRealBasis_one : rotHexRealBasis 1 = vec2 0 (Real.sqrt 3 / 3) := by
  apply vec2_ext <;> simp [rotHexRealBasis, Basis.ofEquivFun]

/-- The rotated and scaled hexagonal lattice `(1 / √3) R_{-π/6} A₂ = (1 / √3) A₂^{π/6}` spanned
over `ℤ` by `(1 / 2, √3 / 6)` and `(0, √3 / 3)`. -/
def rotHexLattice : Submodule ℤ (EuclideanSpace ℝ (Fin 2)) :=
  Submodule.span ℤ (Set.range rotHexRealBasis)

theorem rotHexLattice_def : rotHexLattice = Submodule.span ℤ (Set.range rotHexRealBasis) := rfl
instance instDiscreteTopologyRotHexLattice : DiscreteTopology rotHexLattice := by
  rw [rotHexLattice_def]; infer_instance
instance instIsZLatticeRotHexLattice : IsZLattice ℝ rotHexLattice :=
  instIsZLatticeRealSpan rotHexRealBasis

theorem mem_rotHexLattice_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ rotHexLattice ↔ ∃ m n : ℤ, x = vec2 (m / 2) ((m + 2 * n) * Real.sqrt 3 / 6) := by
  rw [rotHexLattice_def, Submodule.mem_span_range_iff_exists_fun]
  refine ⟨fun ⟨c, hc⟩ ↦ ⟨c 0, c 1, ?_⟩, fun ⟨m, n, hx⟩ ↦ ⟨![m, n], ?_⟩⟩
  · subst hc; rw [Fin.sum_univ_two, rotHexRealBasis_zero, rotHexRealBasis_one]
    apply vec2_ext <;> simp <;> ring
  · subst hx; rw [Fin.sum_univ_two, rotHexRealBasis_zero, rotHexRealBasis_one]
    apply vec2_ext <;> simp <;> ring

theorem hexLatticeA2_le_rotHexLattice : hexLatticeA2 ≤ rotHexLattice := by
  intro x hx; obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff x).mp hx
  exact (mem_rotHexLattice_iff _).mpr ⟨2 * m + n, n - m, by apply vec2_ext <;> simp <;> ring⟩

theorem rectLatticeL_le_rotHexLattice : rectLatticeL ≤ rotHexLattice :=
  rectLatticeL_le_hexLatticeA2.trans hexLatticeA2_le_rotHexLattice

theorem mem_dual_rotHexLattice_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ ZLattice.dual rotHexLattice ↔
      ∃ k₁ k₂ : ℤ, Int.ModEq 2 k₁ k₂ ∧ (3 : ℤ) ∣ k₂ ∧ v = vec2 k₁ (k₂ / Real.sqrt 3) := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  constructor
  · intro hv
    obtain ⟨k₁, k₂, hmod, rfl⟩ := (mem_dual_hexLatticeA2_iff v).mp
      (ZLattice.dual_anti hexLatticeA2_le_rotHexLattice hv)
    have hw₁ : vec2 0 (Real.sqrt 3 / 3) ∈ rotHexLattice := by
      rw [← rotHexRealBasis_one, rotHexLattice_def]; exact Submodule.subset_span ⟨1, rfl⟩
    obtain ⟨m, hm⟩ := ZLattice.mem_dual.mp hv _ hw₁; rw [inner_vec2] at hm
    have hmz : k₂ = 3 * m := by exact_mod_cast (by field_simp [hne] at hm; linarith :
      (k₂ : ℝ) = 3 * m)
    exact ⟨k₁, k₂, hmod, ⟨m, hmz⟩, rfl⟩
  · rintro ⟨k₁, k₂, hmod, ⟨r, rfl⟩, rfl⟩; rw [ZLattice.mem_dual]; intro x hx
    obtain ⟨m, n, rfl⟩ := (mem_rotHexLattice_iff x).mp hx
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod
    set s : ℤ := 2 * r - q
    have hs' : (k₁ : ℝ) + r = 2 * s := by exact_mod_cast (by omega : k₁ + r = 2 * s)
    have hterm : ((3 * r : ℤ) / Real.sqrt 3) * (((m : ℝ) + 2 * (n : ℝ)) * Real.sqrt 3 / 6) =
        (r : ℝ) * ((m : ℝ) + 2 * (n : ℝ)) / 2 := by push_cast; field_simp [hne]; ring
    refine ⟨s * m + r * n, ?_⟩
    rw [inner_vec2, hterm]; push_cast; linear_combination (m : ℝ) * hs' / 2

theorem inv_sqrt_three_rot_neg_pi_div_six_comp (Φ : Submodule ℤ (EuclideanSpace ℝ (Fin 2))) :
    (Real.sqrt 3)⁻¹ • Submodule.map ((rot2 (-Real.pi / 6)).toLinearMap.restrictScalars ℤ)
      ((Real.sqrt 3) • Submodule.map ((rot2 (Real.pi / 6)).toLinearMap.restrictScalars ℤ) Φ) =
        Φ := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hrot : ∀ w : EuclideanSpace ℝ (Fin 2),
      rot2 (-Real.pi / 6) (Real.sqrt 3 • rot2 (Real.pi / 6) w) = Real.sqrt 3 • w := fun w ↦ by
    rw [map_smul, show -Real.pi / 6 = -(Real.pi / 6) by ring, ← rot2_symm,
      LinearIsometryEquiv.symm_apply_apply]
  ext x; simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map,
    LinearMap.restrictScalars_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  refine ⟨?_, fun hx ↦ ⟨rot2 (-Real.pi / 6) (Real.sqrt 3 • rot2 (Real.pi / 6) x),
    ⟨Real.sqrt 3 • rot2 (Real.pi / 6) x, ⟨rot2 (Real.pi / 6) x, ⟨x, hx, rfl⟩, rfl⟩, rfl⟩,
    by rw [hrot x, smul_smul, inv_mul_cancel₀ hne, one_smul]⟩⟩
  rintro ⟨_, ⟨_, ⟨y, ⟨w, hw, rfl⟩, rfl⟩, rfl⟩, rfl⟩
  rwa [hrot w, smul_smul, inv_mul_cancel₀ hne, one_smul]

theorem inv_sqrt_three_rot_neg_pi_div_six_hexLatticeA2 :
    (Real.sqrt 3)⁻¹ •
      Submodule.map ((rot2 (-Real.pi / 6)).toLinearMap.restrictScalars ℤ) hexLatticeA2 =
        rotHexLattice := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hcos : Real.cos (-Real.pi / 6) = Real.sqrt 3 / 2 := by
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.cos_neg, Real.cos_pi_div_six]
  have hsin : Real.sin (-Real.pi / 6) = -(1 / 2) := by
    rw [show -Real.pi / 6 = -(Real.pi / 6) by ring, Real.sin_neg, Real.sin_pi_div_six]
  ext x; simp only [Submodule.mem_smul_pointwise_iff_exists, Submodule.mem_map,
    LinearMap.restrictScalars_apply, LinearIsometryEquiv.coe_toLinearEquiv, LinearEquiv.coe_coe]
  constructor
  · rintro ⟨y, ⟨z, hz, rfl⟩, rfl⟩; obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff z).mp hz
    exact (mem_rotHexLattice_iff _).mpr ⟨m + n, -m, vec2_ext
      (by simp [hcos, hsin]; field_simp [hne]; ring)
      (by simp [hcos, hsin]; field_simp [hne]; rw [hsq]; ring)⟩
  · intro hx; obtain ⟨m, n, rfl⟩ := (mem_rotHexLattice_iff x).mp hx
    refine ⟨rot2 (-Real.pi / 6) (vec2 (-n + (m + n) / 2) ((m + n) * Real.sqrt 3 / 2)),
      ⟨_, (mem_hexLatticeA2_iff _).mpr ⟨-n, m + n, by apply vec2_ext <;> simp⟩, rfl⟩, vec2_ext
      (by simp [hcos, hsin]; field_simp [hne]; ring)
      (by simp [hcos, hsin]; field_simp [hne]; rw [hsq]; ring)⟩

/-! ### 3. Point Symmetry Groups and Fundamental Domains -/

private lemma mem_pointSymGroup_of_maps {d : ℕ}
    {Λ : Submodule ℤ (EuclideanSpace ℝ (Fin d))}
    {σ : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d)}
    (h1 : ∀ v ∈ Λ, σ v ∈ Λ) (h2 : ∀ v ∈ Λ, σ.symm v ∈ Λ) : σ ∈ pointSymGroup Λ := by
  rw [mem_pointSymGroup_iff]; exact fun v ↦ ⟨fun hv ↦ by simpa using h2 (σ v) hv, h1 v⟩

private lemma exists_signFlip_of_mem_pointSymGroup_rectLatticeL
    {σ : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)}
    (hσ : σ ∈ pointSymGroup rectLatticeL) : ∃ ε : Fin 2 → Bool, σ = signFlip ε := by
  have he0 : vec2 1 0 ∈ rectLatticeL := (mem_rectLatticeL_iff _).mpr ⟨1, 0, by simp⟩
  have he1 : vec2 0 (Real.sqrt 3) ∈ rectLatticeL := (mem_rectLatticeL_iff _).mpr ⟨0, 1, by simp⟩
  obtain ⟨m₀, n₀, h0⟩ := (mem_rectLatticeL_iff _).mp
    (((mem_pointSymGroup_iff rectLatticeL σ).mp hσ _).mpr he0)
  obtain ⟨m₁, n₁, h1⟩ := (mem_rectLatticeL_iff _).mp
    (((mem_pointSymGroup_iff rectLatticeL σ).mp hσ _).mpr he1)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hn0_sq : (m₀ : ℝ) ^ 2 + 3 * (n₀ : ℝ) ^ 2 = 1 := by
    have hsq : ‖σ (vec2 1 0)‖ ^ 2 = ‖vec2 1 0‖ ^ 2 := by rw [σ.norm_map]
    rw [h0, norm_sq_vec2, norm_sq_vec2, mul_pow, hsq3] at hsq; linarith
  have hn0_z : m₀ ^ 2 + 3 * n₀ ^ 2 = 1 := by exact_mod_cast hn0_sq
  have hn0_zero : n₀ = 0 := by nlinarith
  have hm0_pm : m₀ = 1 ∨ m₀ = -1 := sq_eq_one_iff.mp (by nlinarith : m₀ ^ 2 = 1)
  have horth : (m₀ : ℝ) * m₁ = 0 := by
    have hin := σ.inner_map_map (vec2 1 0) (vec2 0 (Real.sqrt 3))
    rw [h0, h1, hn0_zero, inner_vec2, inner_vec2] at hin; simpa using hin
  have hm1_zero : m₁ = 0 := by
    have hz : m₀ * m₁ = 0 := by exact_mod_cast horth
    rcases hm0_pm with rfl | rfl <;> omega
  have hn1_sq : 3 * (n₁ : ℝ) ^ 2 = 3 := by
    have hsq : ‖σ (vec2 0 (Real.sqrt 3))‖ ^ 2 = ‖vec2 0 (Real.sqrt 3)‖ ^ 2 := by rw [σ.norm_map]
    rw [h1, hm1_zero, norm_sq_vec2, norm_sq_vec2, mul_pow, hsq3] at hsq
    push_cast at hsq; linarith
  have hn1_pm : n₁ = 1 ∨ n₁ = -1 := sq_eq_one_iff.mp (by
    have h3z : 3 * n₁ ^ 2 = 3 := by exact_mod_cast hn1_sq
    nlinarith : n₁ ^ 2 = 1)
  refine ⟨![decide (m₀ = -1), decide (n₁ = -1)], ?_⟩
  ext x i
  have hx_d : x = x 0 • vec2 1 0 + (x 1 / Real.sqrt 3) • vec2 0 (Real.sqrt 3) :=
    vec2_ext (by simp) (by simp [div_mul_cancel₀ _ hne3])
  conv_lhs => rw [hx_d]
  rw [map_add, map_smul, map_smul, h0, h1, hn0_zero, hm1_zero]
  fin_cases i
  · rcases hm0_pm with rfl | rfl <;> simp
  · rcases hn1_pm with rfl | rfl <;> simp [div_mul_cancel₀ _ hne3]

theorem pointSymGroup_rectLatticeL_eq_coordReflGroup :
    pointSymGroup rectLatticeL = coordReflGroup 2 := by
  refine le_antisymm (fun σ hσ ↦ ?_)
    (by rw [rectLatticeL_def]; exact coordReflGroup_le_pointSymGroup_rectLattice aL)
  obtain ⟨ε, rfl⟩ := exists_signFlip_of_mem_pointSymGroup_rectLatticeL hσ
  exact signFlip_mem_coordReflGroup ε

private lemma signFlip_mem_pointSymGroup_hexLatticeA2 (ε : Fin 2 → Bool) :
    signFlip ε ∈ pointSymGroup hexLatticeA2 := by
  have hmap : ∀ {v}, v ∈ hexLatticeA2 → signFlip ε v ∈ hexLatticeA2 := by
    intro v hv; obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff v).mp hv; rw [mem_hexLatticeA2_iff]
    cases h0 : ε 0 <;> cases h1 : ε 1
    · exact ⟨m, n, vec2_ext (by simp [h0]) (by simp [h1])⟩
    · exact ⟨m + n, -n, vec2_ext (by simp [h0]; ring) (by simp [h1]; ring)⟩
    · exact ⟨-m - n, n, vec2_ext (by simp [h0]; ring) (by simp [h1])⟩
    · exact ⟨-m, -n, vec2_ext (by simp [h0]; ring) (by simp [h1]; ring)⟩
  rw [mem_pointSymGroup_iff]; refine fun v ↦ ⟨fun hv ↦ ?_, hmap⟩
  convert hmap hv using 1; ext j; simp only [signFlip_apply]; cases ε j <;> simp

theorem pointSymGroup_rectLatticeL_le_hexLatticeA2 :
    pointSymGroup rectLatticeL ≤ pointSymGroup hexLatticeA2 := by
  intro σ hσ; obtain ⟨ε, rfl⟩ := exists_signFlip_of_mem_pointSymGroup_rectLatticeL hσ
  exact signFlip_mem_pointSymGroup_hexLatticeA2 ε

theorem coordReflGroup_le_pointSymGroup_hexLatticeA2 :
    coordReflGroup 2 ≤ pointSymGroup hexLatticeA2 :=
  pointSymGroup_rectLatticeL_eq_coordReflGroup ▸ pointSymGroup_rectLatticeL_le_hexLatticeA2

theorem rot2_pi_div_three_mem_pointSymGroup_hexLatticeA2 :
    rot2 (Real.pi / 3) ∈ pointSymGroup hexLatticeA2 := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  refine mem_pointSymGroup_of_maps (fun v hv ↦ ?_) (fun v hv ↦ ?_)
  · obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff v).mp hv
    refine (mem_hexLatticeA2_iff _).mpr ⟨-n, m + n, vec2_ext ?_ ?_⟩
    · simp [Real.cos_pi_div_three, Real.sin_pi_div_three]; linear_combination -(n : ℝ) * hsq3 / 4
    · simp [Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · rw [rot2_symm]; obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff v).mp hv
    refine (mem_hexLatticeA2_iff _).mpr ⟨m + n, -m, vec2_ext ?_ ?_⟩
    · simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]
      linear_combination (n : ℝ) * hsq3 / 4
    · simp [Real.cos_neg, Real.sin_neg, Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

theorem dual_rotHexLattice_eq_two_smul_hexLatticeA2 :
    ZLattice.dual rotHexLattice = (2 : ℝ) • hexLatticeA2 := by
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  ext v; rw [mem_dual_rotHexLattice_iff, Submodule.mem_smul_pointwise_iff_exists]; constructor
  · rintro ⟨k₁, k₂, hmod, ⟨r, rfl⟩, rfl⟩
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod; set m : ℤ := r - q
    have hm' : (k₁ : ℝ) = 2 * m + r := by exact_mod_cast (by omega : k₁ = 2 * m + r)
    refine ⟨vec2 (m + r / 2) (r * Real.sqrt 3 / 2), (mem_hexLatticeA2_iff _).mpr ⟨m, r, rfl⟩,
      vec2_ext (by simp [hm']; ring) (by simp; field_simp [hne3]; rw [hsq3])⟩
  · rintro ⟨w, hw, rfl⟩; obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff w).mp hw
    exact ⟨2 * m + n, 3 * n, Int.modEq_iff_dvd.mpr ⟨n - m, by omega⟩, ⟨n, rfl⟩,
      vec2_ext (by simp; ring) (by simp; field_simp [hne3]; rw [hsq3])⟩

theorem pointSymGroup_rotHexLattice :
    pointSymGroup rotHexLattice = pointSymGroup hexLatticeA2 := by
  rw [← pointSymGroup_dual rotHexLattice, dual_rotHexLattice_eq_two_smul_hexLatticeA2,
    pointSymGroup_smul _ two_ne_zero]

theorem pointSymGroup_rectLatticeL_le_rotHexLattice :
    pointSymGroup rectLatticeL ≤ pointSymGroup rotHexLattice :=
  pointSymGroup_rotHexLattice ▸ pointSymGroup_rectLatticeL_le_hexLatticeA2

/-- Explicit parameterization `R_{k π / 3} ∘ R_2^b` (`(k, b) ∈ Fin 6 × Bool`) of the 12 elements
of the dihedral point symmetry group `G_{A₂}`. -/
def hexSym (p : Fin 6 × Bool) : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  rot2 ((p.1.1 : ℝ) * (Real.pi / 3)) * if p.2 then coordRefl 1 else 1
theorem hexSym_def (p : Fin 6 × Bool) :
    hexSym p = rot2 ((p.1.1 : ℝ) * (Real.pi / 3)) * if p.2 then coordRefl 1 else 1 := rfl

private lemma rot2_nat_mul_pi_div_three_mem (k : ℕ) :
    rot2 ((k : ℝ) * (Real.pi / 3)) ∈ pointSymGroup hexLatticeA2 := by
  induction k with
  | zero => simp [(pointSymGroup hexLatticeA2).one_mem]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, rot2_add]
    exact (pointSymGroup hexLatticeA2).mul_mem ih rot2_pi_div_three_mem_pointSymGroup_hexLatticeA2

theorem hexSym_mem_pointSymGroup_hexLatticeA2 (p : Fin 6 × Bool) :
    hexSym p ∈ pointSymGroup hexLatticeA2 := by
  rw [hexSym_def]; refine (pointSymGroup hexLatticeA2).mul_mem
    (rot2_nat_mul_pi_div_three_mem p.1.1) (by
      cases p.2; · simp [(pointSymGroup hexLatticeA2).one_mem]
      · exact coordReflGroup_le_pointSymGroup_hexLatticeA2 (coordRefl_mem_coordReflGroup 1))

private lemma rot2_fin6_vec2_one_zero (k : Fin 6) :
    rot2 ((k.1 : ℝ) * (Real.pi / 3)) (vec2 1 0) =
      match k.1 with
      | 0 => vec2 1 0 | 1 => vec2 (1 / 2) (Real.sqrt 3 / 2)
      | 2 => vec2 (-1 / 2) (Real.sqrt 3 / 2) | 3 => vec2 (-1) 0
      | 4 => vec2 (-1 / 2) (-Real.sqrt 3 / 2) | _ => vec2 (1 / 2) (-Real.sqrt 3 / 2) := by
  fin_cases k
  · simp
  · apply vec2_ext <;> simp [Real.cos_pi_div_three, Real.sin_pi_div_three]
  · rw [show ((2 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi - Real.pi / 3 by push_cast; ring]
    apply vec2_ext <;> simp [Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; ring
  · rw [show ((3 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi by push_cast; ring]
    apply vec2_ext <;> simp [Real.cos_pi, Real.sin_pi]
  · rw [show ((4 : ℕ) : ℝ) * (Real.pi / 3) = Real.pi / 3 + Real.pi by push_cast; ring]
    apply vec2_ext <;> simp [Real.cos_add_pi, Real.sin_add_pi,
      Real.cos_pi_div_three, Real.sin_pi_div_three] <;> ring
  · rw [show ((5 : ℕ) : ℝ) * (Real.pi / 3) = 2 * Real.pi - Real.pi / 3 by push_cast; ring]
    apply vec2_ext <;> simp [Real.cos_two_pi_sub, Real.sin_two_pi_sub,
      Real.cos_pi_div_three, Real.sin_pi_div_three]; ring

theorem hexSym_injective : Function.Injective hexSym := by
  intro ⟨k₁, b₁⟩ ⟨k₂, b₂⟩ h
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hu0 : ∀ (k : Fin 6) (b : Bool),
      hexSym (k, b) (vec2 1 0) = rot2 ((k.1 : ℝ) * (Real.pi / 3)) (vec2 1 0) := fun k b ↦ by
    change rot2 _ ((if b then coordRefl 1 else 1) (vec2 1 0)) = _
    cases b; · simp
    · simp only [↓reduceIte]; congr 1; apply vec2_ext <;> simp [coordRefl_apply]
  have hk_eq : rot2 ((k₁.1 : ℝ) * (Real.pi / 3)) (vec2 1 0) =
      rot2 ((k₂.1 : ℝ) * (Real.pi / 3)) (vec2 1 0) := by rw [← hu0 k₁ b₁, ← hu0 k₂ b₂, h]
  rw [rot2_fin6_vec2_one_zero k₁, rot2_fin6_vec2_one_zero k₂] at hk_eq
  have hk12 : k₁ = k₂ := by
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hk_eq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hk_eq
    fin_cases k₁ <;> fin_cases k₂ <;> simp only [vec2_apply_zero, vec2_apply_one] at h0 h1 <;>
      first | rfl | exfalso; linarith
  subst hk12
  have hb_eq : (if b₁ then coordRefl (1 : Fin 2) else 1) (vec2 0 1) =
      (if b₂ then coordRefl (1 : Fin 2) else 1) (vec2 0 1) :=
    (rot2 ((k₁.1 : ℝ) * (Real.pi / 3))).injective (congrArg (· (vec2 0 1)) h)
  have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hb_eq
  have hb12 : b₁ = b₂ := by
    cases b₁ <;> cases b₂ <;> simp [coordRefl_apply] at h1 <;> first | rfl | linarith
  subst hb12; rfl

theorem hexSym_surjective (σ : pointSymGroup hexLatticeA2) :
    ∃ p : Fin 6 × Bool, hexSym p = σ.1 := by
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hu0_mem : vec2 1 0 ∈ hexLatticeA2 := by
    rw [← a2RealBasis_zero, hexLatticeA2_def]; exact Submodule.subset_span ⟨0, rfl⟩
  obtain ⟨m, n, hσu⟩ := (mem_hexLatticeA2_iff _).mp
    (((mem_pointSymGroup_iff hexLatticeA2 σ.1).mp σ.2 _).mpr hu0_mem)
  have hnorm : (2 * (m : ℝ) + n) ^ 2 + 3 * (n : ℝ) ^ 2 = 4 := by
    have hsq : ‖σ.1 (vec2 1 0)‖ ^ 2 = ‖vec2 1 0‖ ^ 2 := by rw [σ.1.norm_map]
    rw [hσu, norm_sq_vec2, norm_sq_vec2, div_pow, mul_pow, hsq3] at hsq; linarith
  have hnorm_z : (2 * m + n) ^ 2 + 3 * n ^ 2 = 4 := by exact_mod_cast hnorm
  have hex_k : ∃ k : Fin 6, σ.1 (vec2 1 0) = rot2 ((k.1 : ℝ) * (Real.pi / 3)) (vec2 1 0) := by
    have hn_lo : -1 ≤ n := by nlinarith
    have hn_hi : n ≤ 1 := by nlinarith
    rcases (by omega : n = -1 ∨ n = 0 ∨ n = 1) with rfl | rfl | rfl
    · rcases sq_eq_one_iff.mp (by nlinarith : (2 * m - 1) ^ 2 = 1) with hm | hm
      · obtain rfl : m = 1 := by omega
        exact ⟨5, by rw [hσu, rot2_fin6_vec2_one_zero 5]; apply vec2_ext <;> simp; ring⟩
      · obtain rfl : m = 0 := by omega
        exact ⟨4, by rw [hσu, rot2_fin6_vec2_one_zero 4]; apply vec2_ext <;> simp⟩
    · rcases sq_eq_one_iff.mp (by nlinarith : m ^ 2 = 1) with rfl | rfl
      · exact ⟨0, by rw [hσu, rot2_fin6_vec2_one_zero 0]; apply vec2_ext <;> simp⟩
      · exact ⟨3, by rw [hσu, rot2_fin6_vec2_one_zero 3]; apply vec2_ext <;> simp⟩
    · rcases sq_eq_one_iff.mp (by nlinarith : (2 * m + 1) ^ 2 = 1) with hm | hm
      · obtain rfl : m = 0 := by omega
        exact ⟨1, by rw [hσu, rot2_fin6_vec2_one_zero 1]; apply vec2_ext <;> simp⟩
      · obtain rfl : m = -1 := by omega
        exact ⟨2, by rw [hσu, rot2_fin6_vec2_one_zero 2]; apply vec2_ext <;> simp; ring⟩
  obtain ⟨k, hk⟩ := hex_k; let τ := (rot2 ((k.1 : ℝ) * (Real.pi / 3))).symm * σ.1
  have hτ0 : τ (vec2 1 0) = vec2 1 0 := by
    change (rot2 _).symm (σ.1 (vec2 1 0)) = vec2 1 0
    rw [hk, LinearIsometryEquiv.symm_apply_apply]
  set w := τ (vec2 0 1)
  have hw0 : w 0 = 0 := by
    have hin : ⟪τ (vec2 1 0), w⟫_ℝ = ⟪vec2 1 0, vec2 0 1⟫_ℝ := τ.inner_map_map _ _
    rw [hτ0, eq_vec2 w, inner_vec2, inner_vec2] at hin; linarith
  have hw1_sq : w 1 ^ 2 = 1 := by
    have hsq : ‖w‖ ^ 2 = ‖vec2 0 1‖ ^ 2 := by rw [τ.norm_map]
    rw [eq_vec2 w, hw0, norm_sq_vec2, norm_sq_vec2] at hsq; linarith
  let b : Bool := decide (w 1 = -1)
  have hτ_eq : τ = if b then coordRefl 1 else 1 := by
    ext x i; have hx_eq : x = x 0 • vec2 1 0 + x 1 • vec2 0 1 := by apply vec2_ext <;> simp
    conv_lhs => rw [hx_eq]; rw [map_add, map_smul, map_smul, hτ0]
    change (x 0 • vec2 1 0 + x 1 • w) i = _
    rcases sq_eq_one_iff.mp hw1_sq with hw1 | hw1
    · have hb : b = false := by simp [b, hw1]; norm_num
      rw [hb, eq_vec2 w, hw0, hw1]; fin_cases i <;> simp
    · have hb : b = true := by simp [b, hw1]
      rw [hb, eq_vec2 w, hw0, hw1]; fin_cases i <;> simp [coordRefl_apply]
  refine ⟨(k, b), ?_⟩; rw [hexSym_def, ← hτ_eq]; ext x i
  change rot2 _ ((rot2 _).symm (σ.1 x)) i = σ.1 x i; rw [LinearIsometryEquiv.apply_symm_apply]

/-- Canonical equivalence `(Fin 6 × Bool) ≃ pointSymGroup hexLatticeA2`. -/
def equivHexSym : (Fin 6 × Bool) ≃ pointSymGroup hexLatticeA2 :=
  Equiv.ofBijective (fun p ↦ ⟨hexSym p, hexSym_mem_pointSymGroup_hexLatticeA2 p⟩)
    ⟨fun _ _ h ↦ hexSym_injective (congrArg Subtype.val h),
      fun σ ↦ ⟨(hexSym_surjective σ).choose, Subtype.ext (hexSym_surjective σ).choose_spec⟩⟩
@[simp] theorem coe_equivHexSym (p : Fin 6 × Bool) :
    (equivHexSym p : EuclideanSpace ℝ (Fin 2) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 2)) = hexSym p := rfl
@[simp] theorem card_pointSymGroup_hexLatticeA2 :
    Fintype.card (pointSymGroup hexLatticeA2) = 12 := by
  rw [← Fintype.card_congr equivHexSym]; decide

/-- Fundamental domain `[0, 1 / 2] × [0, √3 / 2]` for `ℝ² / S_L`. -/
def fundDomL : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | x 0 ∈ Set.Icc 0 (1 / 2) ∧ x 1 ∈ Set.Icc 0 (Real.sqrt 3 / 2)}
theorem fundDomL_def :
    fundDomL = {x | x 0 ∈ Set.Icc 0 (1 / 2) ∧ x 1 ∈ Set.Icc 0 (Real.sqrt 3 / 2)} := rfl
@[simp] theorem mem_fundDomL_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fundDomL ↔ x 0 ∈ Set.Icc 0 (1 / 2) ∧ x 1 ∈ Set.Icc 0 (Real.sqrt 3 / 2) := Iff.rfl

theorem exists_mem_fundDomL (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ y ∈ fundDomL, ∃ σ ∈ pointSymGroup rectLatticeL, ∃ v ∈ rectLatticeL, x = σ y + v := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  let m : ℤ := round (x 0); let n : ℤ := round (x 1 / Real.sqrt 3)
  set u₀ : ℝ := x 0 - m; set u₁ : ℝ := x 1 - n * Real.sqrt 3
  have hu₀ : |u₀| ≤ 1 / 2 := abs_sub_round (x 0)
  have hu₁ : |u₁| ≤ Real.sqrt 3 / 2 := by
    have hr := abs_sub_round (x 1 / Real.sqrt 3)
    have hdiv : x 1 / Real.sqrt 3 * Real.sqrt 3 = x 1 := div_mul_cancel₀ _ hs3.ne'
    rw [abs_le] at hr ⊢; exact ⟨by nlinarith [hr.1], by nlinarith [hr.2]⟩
  let ε : Fin 2 → Bool := ![decide (u₀ < 0), decide (u₁ < 0)]
  refine ⟨vec2 |u₀| |u₁|, ⟨⟨abs_nonneg _, hu₀⟩, ⟨abs_nonneg _, hu₁⟩⟩,
    signFlip ε, pointSymGroup_rectLatticeL_eq_coordReflGroup ▸ signFlip_mem_coordReflGroup ε,
    vec2 m (n * Real.sqrt 3), (mem_rectLatticeL_iff _).mpr ⟨m, n, rfl⟩, ?_⟩
  apply vec2_ext <;> dsimp only [ε]
  · by_cases h0 : u₀ < 0 <;> simp [h0, abs_of_neg, abs_of_nonneg, not_lt.mp, u₀]
  · by_cases h1 : u₁ < 0 <;> simp [h1, abs_of_neg, abs_of_nonneg, not_lt.mp, u₁]

theorem image_cosTransform_fundDomL :
    cosTransform aL '' fundDomL = {t | t 0 ∈ Set.Icc (-1) 1 ∧ t 1 ∈ Set.Icc (-1) 1} := by
  ext t; refine ⟨fun ⟨x, _, hx⟩ ↦ hx ▸ ⟨Real.cos_mem_Icc _, Real.cos_mem_Icc _⟩, ?_⟩
  rintro ⟨ht0, ht1⟩
  have ht_all : ∀ i : Fin 2, t i ∈ Set.Icc (-1) 1 := fun i ↦ by
    rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl <;> assumption
  refine ⟨invCosTransform aL t, ?_, cosTransform_invCosTransform aL_ne_zero ht_all⟩
  rw [mem_fundDomL_iff, invCosTransform_def]
  have h0_lo := Real.arccos_nonneg (t 0); have h0_hi := Real.arccos_le_pi (t 0)
  have h1_lo := Real.arccos_nonneg (t 1); have h1_hi := Real.arccos_le_pi (t 1)
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  refine ⟨⟨by dsimp; positivity, ?_⟩, ⟨by dsimp; positivity, ?_⟩⟩
  · dsimp; rw [one_mul, div_le_iff₀ (by positivity)]; linarith
  · dsimp; rw [div_le_div_iff₀ (by positivity) two_pos]; nlinarith

/-- Triangular fundamental domain `Δ_{A₂} = {(x₁, x₂) | 0 ≤ x₁ ≤ 1/2, 0 ≤ x₂ ≤ x₁ / √3}`
for `ℝ² / S_{A₂}`. -/
def fundDomA2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0 / Real.sqrt 3}
theorem fundDomA2_def :
    fundDomA2 = {x | 0 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0 / Real.sqrt 3} := rfl
@[simp] theorem mem_fundDomA2_iff (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ fundDomA2 ↔ 0 ≤ x 0 ∧ x 0 ≤ 1 / 2 ∧ 0 ≤ x 1 ∧ x 1 ≤ x 0 / Real.sqrt 3 := Iff.rfl

private lemma exists_mem_fundDomA2_of_voronoi (z : EuclideanSpace ℝ (Fin 2))
    (hz0 : 0 ≤ z 0) (hz0_hi : z 0 ≤ 1 / 2) (hz1 : 0 ≤ z 1)
    (hsum : z 0 + Real.sqrt 3 * z 1 ≤ 1) :
    ∃ y ∈ fundDomA2, ∃ σ ∈ pointSymGroup hexLatticeA2, z = σ y := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  by_cases h1 : Real.sqrt 3 * z 1 ≤ z 0
  · exact ⟨z, ⟨hz0, hz0_hi, hz1, (le_div_iff₀ hs3).mpr (by linarith)⟩,
      1, (pointSymGroup hexLatticeA2).one_mem, by simp⟩
  · push Not at h1; by_cases h2 : z 1 ≤ Real.sqrt 3 * z 0
    · let y := vec2 ((z 0 + Real.sqrt 3 * z 1) / 2) ((Real.sqrt 3 * z 0 - z 1) / 2)
      refine ⟨y, ⟨by dsimp [y]; linarith, by dsimp [y]; linarith, by dsimp [y]; linarith,
        by dsimp [y]; rw [le_div_iff₀ hs3]; nlinarith [hsq3]⟩,
        hexSym (1, true), hexSym_mem_pointSymGroup_hexLatticeA2 (1, true), ?_⟩
      rw [hexSym_def]
      change z = rot2 (((1 : ℕ) : ℝ) * (Real.pi / 3)) ((if true then coordRefl 1 else 1) y)
      apply vec2_ext <;> simp [y, coordRefl_apply, Real.cos_pi_div_three, Real.sin_pi_div_three]
      · linear_combination -(z 0) * hsq3 / 4
      · linear_combination -(z 1) * hsq3 / 4
    · push Not at h2
      let y := vec2 ((z 0 + Real.sqrt 3 * z 1) / 2) ((z 1 - Real.sqrt 3 * z 0) / 2)
      refine ⟨y, ⟨by dsimp [y]; linarith, by dsimp [y]; linarith, by dsimp [y]; linarith,
        by dsimp [y]; rw [le_div_iff₀ hs3]; nlinarith [hsq3]⟩,
        hexSym (1, false), hexSym_mem_pointSymGroup_hexLatticeA2 (1, false), ?_⟩
      rw [hexSym_def]
      change z = rot2 (((1 : ℕ) : ℝ) * (Real.pi / 3)) ((if false then coordRefl 1 else 1) y)
      apply vec2_ext <;> simp [y, Real.cos_pi_div_three, Real.sin_pi_div_three]
      · linear_combination -(z 0) * hsq3 / 4
      · linear_combination -(z 1) * hsq3 / 4

theorem exists_mem_fundDomA2 (x : EuclideanSpace ℝ (Fin 2)) :
    ∃ y ∈ fundDomA2, ∃ σ ∈ pointSymGroup hexLatticeA2, ∃ v ∈ hexLatticeA2, x = σ y + v := by
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  obtain ⟨z, ⟨⟨hz0, hz0_hi⟩, ⟨hz1, hz1_hi⟩⟩, σ₁, hσ₁, v₁, hv₁, rfl⟩ := exists_mem_fundDomL x
  have hσ₁' := pointSymGroup_rectLatticeL_le_hexLatticeA2 hσ₁
  have hv₁' := rectLatticeL_le_hexLatticeA2 hv₁
  by_cases hsum : z 0 + Real.sqrt 3 * z 1 ≤ 1
  · obtain ⟨y, hy, σ₂, hσ₂, rfl⟩ := exists_mem_fundDomA2_of_voronoi z hz0 hz0_hi hz1 hsum
    exact ⟨y, hy, σ₁ * σ₂, (pointSymGroup hexLatticeA2).mul_mem hσ₁' hσ₂, v₁, hv₁', rfl⟩
  · push Not at hsum; let z' := vec2 (1 / 2 - z 0) (Real.sqrt 3 / 2 - z 1)
    obtain ⟨y, hy, σ₂, hσ₂, hz'_eq⟩ := exists_mem_fundDomA2_of_voronoi z'
      (by dsimp [z']; linarith) (by dsimp [z']; linarith) (by dsimp [z']; linarith)
      (by dsimp [z']; nlinarith [hsq3])
    let τ := signFlip ![true, true]
    have hτ : τ ∈ pointSymGroup hexLatticeA2 :=
      coordReflGroup_le_pointSymGroup_hexLatticeA2 (signFlip_mem_coordReflGroup _)
    have hu₁ : vec2 (1 / 2) (Real.sqrt 3 / 2) ∈ hexLatticeA2 :=
      (mem_hexLatticeA2_iff _).mpr ⟨0, 1, by apply vec2_ext <;> simp⟩
    have hz_eq : z = τ z' + vec2 (1 / 2) (Real.sqrt 3 / 2) := by apply vec2_ext <;> simp [τ, z']
    refine ⟨y, hy, σ₁ * (τ * σ₂),
      (pointSymGroup hexLatticeA2).mul_mem hσ₁' ((pointSymGroup hexLatticeA2).mul_mem hτ hσ₂),
      σ₁ (vec2 (1 / 2) (Real.sqrt 3 / 2)) + v₁,
      add_mem (((mem_pointSymGroup_iff hexLatticeA2 σ₁).mp hσ₁' _).mpr hu₁) hv₁', ?_⟩
    rw [hz_eq, hz'_eq, map_add]
    change σ₁ (τ (σ₂ y)) + σ₁ (vec2 (1 / 2) (Real.sqrt 3 / 2)) + v₁ =
      σ₁ (τ (σ₂ y)) + (σ₁ (vec2 (1 / 2) (Real.sqrt 3 / 2)) + v₁); abel

/-- Cosine-transformed fundamental domain
`Δ̃ = {(t₁, t₂) ∈ [-1, 1] × [1 / 2, 1] | t₁ ≤ 4 t₂³ - 3 t₂}` for `A₂`. -/
def tildeDeltaA2 : Set (ℝ × ℝ) :=
  {p | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (1 / 2) 1 ∧ p.1 ≤ 4 * p.2 ^ 3 - 3 * p.2}
theorem tildeDeltaA2_def : tildeDeltaA2 =
    {p | p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (1 / 2) 1 ∧ p.1 ≤ 4 * p.2 ^ 3 - 3 * p.2} := rfl
@[simp] theorem mem_tildeDeltaA2_iff (p : ℝ × ℝ) : p ∈ tildeDeltaA2 ↔
    p.1 ∈ Set.Icc (-1) 1 ∧ p.2 ∈ Set.Icc (1 / 2) 1 ∧ p.1 ≤ 4 * p.2 ^ 3 - 3 * p.2 := Iff.rfl

theorem mem_image_cosTransform_fundDomA2_iff (t : Fin 2 → ℝ) :
    t ∈ cosTransform aL '' fundDomA2 ↔ (t 0, t 1) ∈ tildeDeltaA2 := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  constructor
  · rintro ⟨x, ⟨hx0, hx0_hi, hx1, hx1_hi⟩, rfl⟩; rw [mem_tildeDeltaA2_iff]
    set θ₁ := 2 * Real.pi * x 0; set θ₂ := 2 * Real.pi * x 1 / Real.sqrt 3
    have hθ₁ : θ₁ ∈ Set.Icc 0 Real.pi := ⟨by positivity, by dsimp [θ₁]; nlinarith [Real.pi_pos]⟩
    have hθ₂_lo : 0 ≤ θ₂ := by positivity
    have h3θ₂_le : 3 * θ₂ ≤ θ₁ := by
      have hx1' : x 1 * Real.sqrt 3 ≤ x 0 := (le_div_iff₀ hs3).mp hx1_hi
      have h3_eq : 3 * θ₂ = 2 * Real.pi * (x 1 * Real.sqrt 3) := by
        dsimp [θ₂]; field_simp [hs3.ne']; rw [hsq3]; ring
      rw [h3_eq]; dsimp [θ₁]; nlinarith [Real.pi_pos]
    rw [cosTransform_aL_apply_zero, cosTransform_aL_apply_one]
    refine ⟨Real.cos_mem_Icc θ₁, ⟨?_, Real.cos_le_one θ₂⟩, ?_⟩
    · rw [← Real.cos_pi_div_three]
      exact Real.strictAntiOn_cos.antitoneOn ⟨hθ₂_lo, by linarith [hθ₁.2]⟩
        ⟨by positivity, by linarith [Real.pi_pos]⟩ (by linarith [hθ₁.2])
    · rw [← Real.cos_three_mul]
      exact Real.strictAntiOn_cos.antitoneOn ⟨by positivity, by linarith [hθ₁.2]⟩ hθ₁ h3θ₂_le
  · rintro ⟨ht0, ht1, hcubic⟩
    have ht_all : ∀ i : Fin 2, t i ∈ Set.Icc (-1) 1 := fun i ↦ by
      rcases Fin.exists_fin_two.mp ⟨i, rfl⟩ with rfl | rfl
      · exact ht0
      · exact ⟨by linarith [ht1.1], ht1.2⟩
    refine ⟨invCosTransform aL t, ?_, cosTransform_invCosTransform aL_ne_zero ht_all⟩
    rw [mem_fundDomA2_iff, invCosTransform_def]
    set θ₁ := Real.arccos (t 0); set θ₂ := Real.arccos (t 1)
    have hθ₁_lo := Real.arccos_nonneg (t 0); have hθ₁_hi := Real.arccos_le_pi (t 0)
    have hθ₂_lo := Real.arccos_nonneg (t 1)
    have hθ₂_hi : θ₂ ≤ Real.pi / 3 := by
      rw [← Real.arccos_eq_of_eq_cos (by positivity : 0 ≤ Real.pi / 3)
        (by linarith [Real.pi_pos]) Real.cos_pi_div_three.symm]
      exact Real.strictAntiOn_arccos.antitoneOn ⟨by norm_num, by norm_num⟩
        ⟨by linarith [ht1.1], ht1.2⟩ ht1.1
    have hcos3 : Real.cos (3 * θ₂) = 4 * (t 1) ^ 3 - 3 * (t 1) := by
      rw [Real.cos_three_mul, Real.cos_arccos (by linarith [ht1.1]) ht1.2]
    have h3θ₂_le : 3 * θ₂ ≤ θ₁ := by
      rw [← Real.arccos_cos (by positivity : 0 ≤ 3 * θ₂) (by linarith)]
      exact Real.strictAntiOn_arccos.antitoneOn ht0 (Real.cos_mem_Icc _) (hcos3 ▸ hcubic)
    refine ⟨by dsimp; positivity, ?_, by dsimp; positivity, ?_⟩
    · dsimp; rw [one_mul, div_le_iff₀ (by positivity)]; linarith
    · dsimp; rw [one_mul, le_div_iff₀ hs3]
      have hmul : Real.sqrt 3 * θ₂ / (2 * Real.pi) * Real.sqrt 3 = 3 * θ₂ / (2 * Real.pi) := by
        field_simp [Real.pi_ne_zero]; rw [hsq3]; ring
      rw [hmul]; exact div_le_div_of_nonneg_right h3θ₂_le (by positivity)

/-! ### 4. Dual Fundamental Domains, Index Sets, Interpolation Nodes, and Configurations -/

/-- Dual fundamental domain `W_L = {(k₁, k₂ / √3) | k₁, k₂ ∈ ℕ}` for `L^* / G_L`. -/
def dualFundDomL : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∃ k₁ k₂ : ℕ, v = vec2 k₁ (k₂ / Real.sqrt 3)}

theorem dualFundDomL_def :
    dualFundDomL = {v | ∃ k₁ k₂ : ℕ, v = vec2 k₁ (k₂ / Real.sqrt 3)} := rfl
@[simp] theorem mem_dualFundDomL_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ dualFundDomL ↔ ∃ k₁ k₂ : ℕ, v = vec2 k₁ (k₂ / Real.sqrt 3) := Iff.rfl

theorem dualFundDomL_subset_dual :
    dualFundDomL ⊆ (ZLattice.dual rectLatticeL : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro v ⟨k₁, k₂, rfl⟩; exact (mem_dual_rectLatticeL_iff _).mpr ⟨k₁, k₂, by simp⟩

private lemma signFlip_natAbs_vec2 (z₁ z₂ : ℤ) :
    vec2 z₁ (z₂ / Real.sqrt 3) = signFlip ![decide (z₁ < 0), decide (z₂ < 0)]
      (vec2 z₁.natAbs (z₂.natAbs / Real.sqrt 3)) := by
  apply vec2_ext
  · by_cases h1 : z₁ < 0
    · simp [h1, abs_of_neg (by exact_mod_cast h1 : (z₁ : ℝ) < 0)]
    · simp [h1, abs_of_nonneg (by exact_mod_cast not_lt.mp h1 : (0 : ℝ) ≤ z₁)]
  · by_cases h2 : z₂ < 0
    · simp [h2, abs_of_neg (by exact_mod_cast h2 : (z₂ : ℝ) < 0)]; ring
    · simp [h2, abs_of_nonneg (by exact_mod_cast not_lt.mp h2 : (0 : ℝ) ≤ z₂)]

theorem exists_mem_dualFundDomL {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ ZLattice.dual rectLatticeL) :
    ∃ w ∈ dualFundDomL, ∃ σ ∈ pointSymGroup rectLatticeL, v = σ w := by
  obtain ⟨k₁, k₂, rfl⟩ := (mem_dual_rectLatticeL_iff v).mp hv
  exact ⟨vec2 k₁.natAbs (k₂.natAbs / Real.sqrt 3), ⟨k₁.natAbs, k₂.natAbs, rfl⟩,
    signFlip ![decide (k₁ < 0), decide (k₂ < 0)],
    pointSymGroup_rectLatticeL_eq_coordReflGroup ▸ signFlip_mem_coordReflGroup _,
    signFlip_natAbs_vec2 k₁ k₂⟩

/-- Dual fundamental domain
`W_{A₂} = {(k₁, k₂ / √3) | k₁, k₂ ∈ ℕ, k₂ ≤ k₁, k₁ ≡ k₂ (mod 2)}` for `A₂^* / G_{A₂}`. -/
def dualFundDomA2 : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v | ∃ k₁ k₂ : ℕ, k₂ ≤ k₁ ∧ k₁ % 2 = k₂ % 2 ∧ v = vec2 k₁ (k₂ / Real.sqrt 3)}

theorem dualFundDomA2_def :
    dualFundDomA2 =
      {v | ∃ k₁ k₂ : ℕ, k₂ ≤ k₁ ∧ k₁ % 2 = k₂ % 2 ∧ v = vec2 k₁ (k₂ / Real.sqrt 3)} := rfl
@[simp] theorem mem_dualFundDomA2_iff (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ dualFundDomA2 ↔
      ∃ k₁ k₂ : ℕ, k₂ ≤ k₁ ∧ k₁ % 2 = k₂ % 2 ∧ v = vec2 k₁ (k₂ / Real.sqrt 3) := Iff.rfl

theorem dualFundDomA2_subset_dual :
    dualFundDomA2 ⊆ (ZLattice.dual hexLatticeA2 : Set (EuclideanSpace ℝ (Fin 2))) := by
  rintro v ⟨k₁, k₂, _, hmod, rfl⟩
  exact (mem_dual_hexLatticeA2_iff _).mpr ⟨k₁, k₂,
    Int.modEq_iff_dvd.mpr ⟨((k₂ : ℤ) - k₁) / 2, by omega⟩, by simp⟩

theorem exists_mem_dualFundDomA2 {v : EuclideanSpace ℝ (Fin 2)}
    (hv : v ∈ ZLattice.dual hexLatticeA2) :
    ∃ w ∈ dualFundDomA2, ∃ σ ∈ pointSymGroup hexLatticeA2, v = σ w := by
  have hne3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  obtain ⟨z₁, z₂, hmod, rfl⟩ := (mem_dual_hexLatticeA2_iff v).mp hv
  rw [signFlip_natAbs_vec2 z₁ z₂]
  let ε : Fin 2 → Bool := ![decide (z₁ < 0), decide (z₂ < 0)]
  have hε : signFlip ε ∈ pointSymGroup hexLatticeA2 :=
    coordReflGroup_le_pointSymGroup_hexLatticeA2 (signFlip_mem_coordReflGroup ε)
  have hk_par : z₁.natAbs % 2 = z₂.natAbs % 2 := by
    obtain ⟨q, hq⟩ := Int.modEq_iff_dvd.mp hmod; omega
  generalize z₁.natAbs = k₁ at hk_par ⊢; generalize z₂.natAbs = k₂ at hk_par ⊢
  by_cases hle : k₂ ≤ k₁
  · exact ⟨vec2 k₁ (k₂ / Real.sqrt 3), ⟨k₁, k₂, hle, hk_par, rfl⟩, signFlip ε, hε, rfl⟩
  · set a : ℕ := (k₁ + k₂) / 2
    have ha' : (a : ℝ) = ((k₁ : ℝ) + k₂) / 2 := by
      have har : 2 * (a : ℝ) = k₁ + k₂ := by exact_mod_cast (by omega : 2 * (a : ℤ) = k₁ + k₂)
      linarith
    by_cases h3 : k₂ ≤ 3 * k₁
    · set b : ℕ := (3 * k₁ - k₂) / 2
      have hb' : (b : ℝ) = (3 * (k₁ : ℝ) - k₂) / 2 := by
        have hbr : 2 * (b : ℝ) = 3 * k₁ - k₂ := by
          exact_mod_cast (by omega : 2 * (b : ℤ) = 3 * k₁ - k₂)
        linarith
      refine ⟨vec2 a (b / Real.sqrt 3), ⟨a, b, by omega, by omega, rfl⟩,
        signFlip ε * hexSym (1, true),
        (pointSymGroup hexLatticeA2).mul_mem hε (hexSym_mem_pointSymGroup_hexLatticeA2 _), ?_⟩
      change _ = signFlip ε (hexSym (1, true) _); congr 1; rw [hexSym_def]
      change _ = rot2 (((1 : ℕ) : ℝ) * (Real.pi / 3)) ((if true then coordRefl 1 else 1) _)
      apply vec2_ext <;> simp [coordRefl_apply, Real.cos_pi_div_three, Real.sin_pi_div_three,
        ha', hb']
      · field_simp [hne3]; ring
      · field_simp [hne3]; rw [hsq3]; ring
    · set b : ℕ := (k₂ - 3 * k₁) / 2
      have hb' : (b : ℝ) = ((k₂ : ℝ) - 3 * k₁) / 2 := by
        have hbr : 2 * (b : ℝ) = k₂ - 3 * k₁ := by
          exact_mod_cast (by omega : 2 * (b : ℤ) = k₂ - 3 * k₁)
        linarith
      refine ⟨vec2 a (b / Real.sqrt 3), ⟨a, b, by omega, by omega, rfl⟩,
        signFlip ε * hexSym (1, false),
        (pointSymGroup hexLatticeA2).mul_mem hε (hexSym_mem_pointSymGroup_hexLatticeA2 _), ?_⟩
      change _ = signFlip ε (hexSym (1, false) _); congr 1; rw [hexSym_def]
      change _ = rot2 (((1 : ℕ) : ℝ) * (Real.pi / 3)) ((if false then coordRefl 1 else 1) _)
      apply vec2_ext <;> simp [Real.cos_pi_div_three, Real.sin_pi_div_three, ha', hb']
      · field_simp [hne3]; ring
      · field_simp [hne3]; rw [hsq3]; ring

/-- Non-redundant dual index set `ℐ_{m²} = W_{A₂} \ m A₂^*` for the `ω^*_{m²}` family. -/
def indexSet1 (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v ∈ dualFundDomA2 | v ∉ (m : ℝ) • ZLattice.dual hexLatticeA2}
theorem indexSet1_def (m : ℕ) :
    indexSet1 m = {v ∈ dualFundDomA2 | v ∉ (m : ℝ) • ZLattice.dual hexLatticeA2} := rfl
@[simp] theorem mem_indexSet1_iff (m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ indexSet1 m ↔ v ∈ dualFundDomA2 ∧ v ∉ (m : ℝ) • ZLattice.dual hexLatticeA2 := Iff.rfl
/-- Non-redundant dual index set `ℐ_{2m²} = W_L \ m A₂^*` for the `ω^*_{2m²}` family. -/
def indexSet2 (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v ∈ dualFundDomL | v ∉ (m : ℝ) • ZLattice.dual hexLatticeA2}
theorem indexSet2_def (m : ℕ) :
    indexSet2 m = {v ∈ dualFundDomL | v ∉ (m : ℝ) • ZLattice.dual hexLatticeA2} := rfl
@[simp] theorem mem_indexSet2_iff (m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ indexSet2 m ↔ v ∈ dualFundDomL ∧ v ∉ (m : ℝ) • ZLattice.dual hexLatticeA2 := Iff.rfl
/-- Non-redundant dual index set `ℐ_{3m²} = W_{A₂} \ m ((1 / √3) A₂^{π/6})^*` for `ω^*_{3m²}`. -/
def indexSet3 (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v ∈ dualFundDomA2 | v ∉ (m : ℝ) • ZLattice.dual rotHexLattice}
theorem indexSet3_def (m : ℕ) :
    indexSet3 m = {v ∈ dualFundDomA2 | v ∉ (m : ℝ) • ZLattice.dual rotHexLattice} := rfl
@[simp] theorem mem_indexSet3_iff (m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ indexSet3 m ↔ v ∈ dualFundDomA2 ∧ v ∉ (m : ℝ) • ZLattice.dual rotHexLattice := Iff.rfl
/-- Non-redundant dual index set `ℐ_{6m²} = W_L \ m ((1 / √3) A₂^{π/6})^*` for `ω^*_{6m²}`. -/
def indexSet6 (m : ℕ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {v ∈ dualFundDomL | v ∉ (m : ℝ) • ZLattice.dual rotHexLattice}
theorem indexSet6_def (m : ℕ) :
    indexSet6 m = {v ∈ dualFundDomL | v ∉ (m : ℝ) • ZLattice.dual rotHexLattice} := rfl
@[simp] theorem mem_indexSet6_iff (m : ℕ) (v : EuclideanSpace ℝ (Fin 2)) :
    v ∈ indexSet6 m ↔ v ∈ dualFundDomL ∧ v ∉ (m : ℝ) • ZLattice.dual rotHexLattice := Iff.rfl

/-- Cosine interpolation node set `τ̃_{m²}` (`main.tex` line 1014). -/
def tildeNodes1 (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ k₁ k₂ : ℕ, 3 * k₂ ≤ k₁ ∧ k₁ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
    p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / m))}
theorem tildeNodes1_def (m : ℕ) :
    tildeNodes1 m = {p | ∃ k₁ k₂ : ℕ, 3 * k₂ ≤ k₁ ∧ k₁ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / m))} := rfl
@[simp] theorem mem_tildeNodes1_iff (m : ℕ) (p : ℝ × ℝ) :
    p ∈ tildeNodes1 m ↔ ∃ k₁ k₂ : ℕ, 3 * k₂ ≤ k₁ ∧ k₁ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / m)) := Iff.rfl
/-- Cosine interpolation node set `τ̃_{2m²}` (`main.tex` line 1015). -/
def tildeNodes2 (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ k₁ k₂ : ℕ, k₁ ≤ m ∧ k₂ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
    p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / m))}
theorem tildeNodes2_def (m : ℕ) :
    tildeNodes2 m = {p | ∃ k₁ k₂ : ℕ, k₁ ≤ m ∧ k₂ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / m))} := rfl
@[simp] theorem mem_tildeNodes2_iff (m : ℕ) (p : ℝ × ℝ) :
    p ∈ tildeNodes2 m ↔ ∃ k₁ k₂ : ℕ, k₁ ≤ m ∧ k₂ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / m)) := Iff.rfl
/-- Cosine interpolation node set `τ̃_{3m²}` (`main.tex` line 1016). -/
def tildeNodes3 (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ k₁ k₂ : ℕ, k₂ ≤ k₁ ∧ k₁ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
    p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / (3 * m)))}
theorem tildeNodes3_def (m : ℕ) :
    tildeNodes3 m = {p | ∃ k₁ k₂ : ℕ, k₂ ≤ k₁ ∧ k₁ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / (3 * m)))} := rfl
@[simp] theorem mem_tildeNodes3_iff (m : ℕ) (p : ℝ × ℝ) :
    p ∈ tildeNodes3 m ↔ ∃ k₁ k₂ : ℕ, k₂ ≤ k₁ ∧ k₁ ≤ m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / (3 * m))) := Iff.rfl
/-- Cosine interpolation node set `τ̃_{6m²}` (`main.tex` line 1017). -/
def tildeNodes6 (m : ℕ) : Set (ℝ × ℝ) :=
  {p | ∃ k₁ k₂ : ℕ, k₁ ≤ m ∧ k₂ ≤ 3 * m ∧ k₁ % 2 = k₂ % 2 ∧
    p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / (3 * m)))}
theorem tildeNodes6_def (m : ℕ) :
    tildeNodes6 m = {p | ∃ k₁ k₂ : ℕ, k₁ ≤ m ∧ k₂ ≤ 3 * m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / (3 * m)))} := rfl
@[simp] theorem mem_tildeNodes6_iff (m : ℕ) (p : ℝ × ℝ) :
    p ∈ tildeNodes6 m ↔ ∃ k₁ k₂ : ℕ, k₁ ≤ m ∧ k₂ ≤ 3 * m ∧ k₁ % 2 = k₂ % 2 ∧
      p = (Real.cos (Real.pi * k₁ / m), Real.cos (Real.pi * k₂ / (3 * m))) := Iff.rfl

/-- Three-point coset configuration `ω₃^* = {(0, 0), (1 / 2, √3 / 6), (0, √3 / 3)}` representing
`rotHexLattice ⧸ hexLatticeA2`. -/
def omega3Star : Fin 3 → EuclideanSpace ℝ (Fin 2) :=
  ![0, vec2 (1 / 2) (Real.sqrt 3 / 6), vec2 0 (Real.sqrt 3 / 3)]
theorem omega3Star_def :
    omega3Star = ![0, vec2 (1 / 2) (Real.sqrt 3 / 6), vec2 0 (Real.sqrt 3 / 3)] := rfl
@[simp] theorem omega3Star_zero : omega3Star 0 = 0 := rfl
@[simp] theorem omega3Star_one : omega3Star 1 = vec2 (1 / 2) (Real.sqrt 3 / 6) := rfl
@[simp] theorem omega3Star_two : omega3Star 2 = vec2 0 (Real.sqrt 3 / 3) := rfl

private lemma mem_hexLatticeA2_of_rotHex (a b : ℤ) (hpar : a % 2 = b % 2) :
    vec2 (a / 2) (b * Real.sqrt 3 / 6) ∈ hexLatticeA2 ↔ (3 : ℤ) ∣ b := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨fun hx ↦ ?_, fun ⟨q, hq⟩ ↦ ?_⟩
  · obtain ⟨m, n, hmn⟩ := (mem_hexLatticeA2_iff _).mp hx
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hmn
    simp only [vec2_apply_one] at h1
    exact ⟨n, by exact_mod_cast mul_right_cancel₀ hne (by linear_combination 6 * h1 :
      (b : ℝ) * Real.sqrt 3 = (3 * n) * Real.sqrt 3)⟩
  · subst hq; set m : ℤ := (a - q) / 2
    have hm : (a : ℝ) = 2 * m + q := by exact_mod_cast (by omega : a = 2 * m + q)
    exact (mem_hexLatticeA2_iff _).mpr ⟨m, q, vec2_ext (by simp [hm]; ring) (by simp; ring)⟩

theorem isCosetReps_omega3Star : IsCosetReps hexLatticeA2 rotHexLattice omega3Star := by
  rw [isCosetReps_iff]; refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i
    · simp [zero_mem]
    · exact (mem_rotHexLattice_iff _).mpr ⟨1, 0, vec2_ext (by simp) (by simp)⟩
    · exact (mem_rotHexLattice_iff _).mpr ⟨0, 1, vec2_ext (by simp) (by simp; ring)⟩
  · obtain ⟨m, n, rfl⟩ := (mem_rotHexLattice_iff x).mp hx
    let b : ℤ := m + 2 * n; let r : Fin 3 := ⟨(b % 3).toNat, by omega⟩
    have hr_val : (r.1 : ℤ) = b % 3 := Int.toNat_of_nonneg (Int.emod_nonneg b (by norm_num))
    have hsub : ∀ j : Fin 3, vec2 (m / 2) ((m + 2 * n) * Real.sqrt 3 / 6) - omega3Star j =
        vec2 (((m - (j.1 % 2 : ℕ) : ℤ) : ℝ) / 2) (((b - j.1 : ℤ) : ℝ) * Real.sqrt 3 / 6) :=
      fun j ↦ by fin_cases j <;> apply vec2_ext <;> simp [b] <;> ring
    refine ⟨r, ?_, fun j hj ↦ ?_⟩
    · dsimp only; rw [hsub r]
      exact (mem_hexLatticeA2_of_rotHex _ _ (by omega)).mpr ⟨b / 3, by omega⟩
    · dsimp only at hj; rw [hsub j, mem_hexLatticeA2_of_rotHex _ _ (by omega)] at hj
      obtain ⟨q, hq⟩ := hj; ext; omega

/-- Two-point honeycomb configuration `{(0, 0), (1 / 2, √3 / 6)}` (`main.tex` line 1123). -/
def honeycomb2Config : Fin 2 → EuclideanSpace ℝ (Fin 2) := ![0, vec2 (1 / 2) (Real.sqrt 3 / 6)]
theorem honeycomb2Config_def : honeycomb2Config = ![0, vec2 (1 / 2) (Real.sqrt 3 / 6)] := rfl
@[simp] theorem honeycomb2Config_zero : honeycomb2Config 0 = 0 := rfl
@[simp] theorem honeycomb2Config_one : honeycomb2Config 1 = vec2 (1 / 2) (Real.sqrt 3 / 6) := rfl

/-- Four-point configuration
`ω₄^* = {(0, 0), (1 / 2, 0), (1 / 4, √3 / 4), (3 / 4, √3 / 4)}` representing `(1/2) A₂ ⧸ A₂`. -/
def omega4Star : Fin 4 → EuclideanSpace ℝ (Fin 2) :=
  ![0, vec2 (1 / 2) 0, vec2 (1 / 4) (Real.sqrt 3 / 4), vec2 (3 / 4) (Real.sqrt 3 / 4)]
theorem omega4Star_def : omega4Star =
    ![0, vec2 (1 / 2) 0, vec2 (1 / 4) (Real.sqrt 3 / 4), vec2 (3 / 4) (Real.sqrt 3 / 4)] := rfl
@[simp] theorem omega4Star_zero : omega4Star 0 = 0 := rfl
@[simp] theorem omega4Star_one : omega4Star 1 = vec2 (1 / 2) 0 := rfl
@[simp] theorem omega4Star_two : omega4Star 2 = vec2 (1 / 4) (Real.sqrt 3 / 4) := rfl
@[simp] theorem omega4Star_three : omega4Star 3 = vec2 (3 / 4) (Real.sqrt 3 / 4) := rfl

private lemma mem_hexLatticeA2_quarter (m n : ℤ) :
    vec2 ((2 * (m : ℝ) + n) / 4) ((n : ℝ) * Real.sqrt 3 / 4) ∈ hexLatticeA2 ↔
      (2 : ℤ) ∣ m ∧ (2 : ℤ) ∣ n := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨fun hx ↦ ?_, fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_⟩
  · obtain ⟨p, q, hpq⟩ := (mem_hexLatticeA2_iff _).mp hx
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpq
    simp only [vec2_apply_zero, vec2_apply_one] at h0 h1
    have hnz : n = 2 * q := by
      exact_mod_cast mul_right_cancel₀ hne
        (by linear_combination 4 * h1 : (n : ℝ) * Real.sqrt 3 = (2 * q) * Real.sqrt 3)
    have hnr : (n : ℝ) = 2 * q := by exact_mod_cast hnz
    exact ⟨⟨p, by exact_mod_cast (by linarith : (m : ℝ) = 2 * p)⟩, ⟨q, hnz⟩⟩
  · subst hp hq
    exact (mem_hexLatticeA2_iff _).mpr ⟨p, q, vec2_ext (by simp; ring) (by simp; ring)⟩

theorem isCosetReps_omega4Star :
    IsCosetReps hexLatticeA2 ((2 : ℝ)⁻¹ • hexLatticeA2) omega4Star := by
  rw [isCosetReps_iff]; refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · rw [Submodule.mem_smul_pointwise_iff_exists]; fin_cases i
    · exact ⟨0, zero_mem _, by simp⟩
    · exact ⟨vec2 1 0, (mem_hexLatticeA2_iff _).mpr ⟨1, 0, by simp⟩, vec2_ext (by simp) (by simp)⟩
    · exact ⟨vec2 (1 / 2) (Real.sqrt 3 / 2), (mem_hexLatticeA2_iff _).mpr ⟨0, 1, by simp⟩,
        vec2_ext (by simp; ring) (by simp; ring)⟩
    · exact ⟨vec2 (3 / 2) (Real.sqrt 3 / 2),
        (mem_hexLatticeA2_iff _).mpr ⟨1, 1, vec2_ext (by simp; ring) (by simp)⟩,
        vec2_ext (by simp; ring) (by simp; ring)⟩
  · rw [Submodule.mem_smul_pointwise_iff_exists] at hx
    obtain ⟨w, hw, rfl⟩ := hx; obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff w).mp hw
    let r : Fin 4 := ⟨(m % 2).toNat + 2 * (n % 2).toNat, by omega⟩
    have hm_r : ((r.1 % 2 : ℕ) : ℤ) = m % 2 := by
      dsimp [r]; have := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0); omega
    have hn_r : ((r.1 / 2 : ℕ) : ℤ) = n % 2 := by
      dsimp [r]; have := Int.emod_nonneg m (by norm_num : (2 : ℤ) ≠ 0)
      have := Int.emod_nonneg n (by norm_num : (2 : ℤ) ≠ 0); omega
    have hsub : ∀ j : Fin 4,
        (2 : ℝ)⁻¹ • vec2 (m + n / 2) (n * Real.sqrt 3 / 2) - omega4Star j =
          vec2 ((2 * ((m - (j.1 % 2 : ℕ) : ℤ) : ℝ) + ((n - (j.1 / 2 : ℕ) : ℤ) : ℝ)) / 4)
            (((n - (j.1 / 2 : ℕ) : ℤ) : ℝ) * Real.sqrt 3 / 4) :=
      fun j ↦ by fin_cases j <;> apply vec2_ext <;> simp <;> ring
    refine ⟨r, ?_, fun j hj ↦ ?_⟩
    · dsimp only; rw [hsub r, mem_hexLatticeA2_quarter]
      exact ⟨⟨m / 2, by omega⟩, ⟨n / 2, by omega⟩⟩
    · dsimp only at hj; rw [hsub j, mem_hexLatticeA2_quarter] at hj
      rcases hj with ⟨⟨p, hp⟩, ⟨q, hq⟩⟩; ext; omega

theorem image_cosTransform_omega4_nodes :
    (cosTransform aL '' (((((2 : ℝ)⁻¹ • hexLatticeA2 :
        Submodule ℤ (EuclideanSpace ℝ (Fin 2))) : Set (EuclideanSpace ℝ (Fin 2))) ∩
        fundDomA2))) \ {fun _ ↦ 1} = {![-1, 1]} := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hsq3 : Real.sqrt 3 * Real.sqrt 3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hw0 : cosTransform aL (vec2 (1 / 2) 0) = ![-1, 1] := by
    ext i; fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, cosTransform_aL_apply_zero, vec2_apply_zero,
        Matrix.cons_val_zero]
      rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, Real.cos_pi]
    · simp
  ext t; simp only [Set.mem_sdiff, Set.mem_image, Set.mem_inter_iff, SetLike.mem_coe,
    Submodule.mem_smul_pointwise_iff_exists, Set.mem_singleton_iff]
  constructor
  · rintro ⟨⟨y, ⟨⟨w, hw, rfl⟩, hy0, hy0_hi, hy1, hy1_hi⟩, rfl⟩, ht_ne⟩
    obtain ⟨m, n, rfl⟩ := (mem_hexLatticeA2_iff w).mp hw
    simp only [PiLp.smul_apply, smul_eq_mul, vec2_apply_zero, vec2_apply_one]
      at hy0 hy0_hi hy1 hy1_hi
    have hn0 : 0 ≤ n := by exact_mod_cast (by nlinarith : (0 : ℝ) ≤ n)
    have hnm : n ≤ m := by
      have h1 : (2 : ℝ)⁻¹ * ((n : ℝ) * Real.sqrt 3 / 2) * Real.sqrt 3 ≤
          (2 : ℝ)⁻¹ * ((m : ℝ) + (n : ℝ) / 2) := (le_div_iff₀ hs3).mp hy1_hi
      have h2z : 3 * n ≤ 2 * m + n := by
        exact_mod_cast (by nlinarith [hsq3] : 3 * (n : ℝ) ≤ 2 * m + n)
      omega
    have hsum2 : 2 * m + n ≤ 2 := by exact_mod_cast (by linarith : 2 * (m : ℝ) + n ≤ 2)
    rcases (by omega : (m = 0 ∧ n = 0) ∨ (m = 1 ∧ n = 0)) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; apply ht_ne; ext i; fin_cases i <;> simp
    · rw [← hw0]; congr 1; exact vec2_ext (by simp) (by simp)
  · rintro rfl
    exact ⟨⟨vec2 (1 / 2) 0, ⟨⟨vec2 1 0, (mem_hexLatticeA2_iff _).mpr ⟨1, 0, by simp⟩,
      vec2_ext (by simp) (by simp)⟩, by simp, by simp, by simp, by dsimp; positivity⟩, hw0⟩,
      fun h ↦ by have := congrFun h 0; norm_num at this⟩

/-- Six-point coset configuration `ω₆^*` representing `rotHexLattice ⧸ rectLatticeL`. -/
def omega6Star : Fin 6 → EuclideanSpace ℝ (Fin 2) :=
  ![0, vec2 (1 / 2) (Real.sqrt 3 / 6), vec2 0 (Real.sqrt 3 / 3), vec2 (1 / 2) (Real.sqrt 3 / 2),
    vec2 0 (2 * Real.sqrt 3 / 3), vec2 (1 / 2) (5 * Real.sqrt 3 / 6)]
theorem omega6Star_def : omega6Star =
    ![0, vec2 (1 / 2) (Real.sqrt 3 / 6), vec2 0 (Real.sqrt 3 / 3),
      vec2 (1 / 2) (Real.sqrt 3 / 2), vec2 0 (2 * Real.sqrt 3 / 3),
      vec2 (1 / 2) (5 * Real.sqrt 3 / 6)] := rfl
@[simp] theorem omega6Star_zero : omega6Star 0 = 0 := rfl
@[simp] theorem omega6Star_one : omega6Star 1 = vec2 (1 / 2) (Real.sqrt 3 / 6) := rfl
@[simp] theorem omega6Star_two : omega6Star 2 = vec2 0 (Real.sqrt 3 / 3) := rfl
@[simp] theorem omega6Star_three : omega6Star 3 = vec2 (1 / 2) (Real.sqrt 3 / 2) := rfl
@[simp] theorem omega6Star_four : omega6Star 4 = vec2 0 (2 * Real.sqrt 3 / 3) := rfl
@[simp] theorem omega6Star_five : omega6Star 5 = vec2 (1 / 2) (5 * Real.sqrt 3 / 6) := rfl

private lemma mem_rectLatticeL_of_rotHex (a b : ℤ) :
    vec2 (a / 2) (b * Real.sqrt 3 / 6) ∈ rectLatticeL ↔ (2 : ℤ) ∣ a ∧ (6 : ℤ) ∣ b := by
  have hne : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  refine ⟨fun hx ↦ ?_, fun ⟨⟨p, hp⟩, ⟨q, hq⟩⟩ ↦ ?_⟩
  · obtain ⟨p, q, hpq⟩ := (mem_rectLatticeL_iff _).mp hx
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hpq
    have h1 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hpq
    simp only [vec2_apply_zero, vec2_apply_one] at h0 h1
    exact ⟨⟨p, by exact_mod_cast (by linarith : (a : ℝ) = 2 * p)⟩,
      ⟨q, by exact_mod_cast mul_right_cancel₀ hne (by linear_combination 6 * h1 :
        (b : ℝ) * Real.sqrt 3 = (6 * q) * Real.sqrt 3)⟩⟩
  · subst hp hq; exact (mem_rectLatticeL_iff _).mpr ⟨p, q, vec2_ext (by simp) (by simp; ring)⟩

theorem isCosetReps_omega6Star : IsCosetReps rectLatticeL rotHexLattice omega6Star := by
  rw [isCosetReps_iff]; refine ⟨fun i ↦ ?_, fun x hx ↦ ?_⟩
  · fin_cases i
    · simp [zero_mem]
    · exact (mem_rotHexLattice_iff _).mpr ⟨1, 0, vec2_ext (by simp) (by simp)⟩
    · exact (mem_rotHexLattice_iff _).mpr ⟨0, 1, vec2_ext (by simp) (by simp; ring)⟩
    · exact (mem_rotHexLattice_iff _).mpr ⟨1, 1, vec2_ext (by simp) (by simp; ring)⟩
    · exact (mem_rotHexLattice_iff _).mpr ⟨0, 2, vec2_ext (by simp) (by simp; ring)⟩
    · exact (mem_rotHexLattice_iff _).mpr ⟨1, 2, vec2_ext (by simp) (by simp; ring)⟩
  · obtain ⟨m, n, rfl⟩ := (mem_rotHexLattice_iff x).mp hx
    let b : ℤ := m + 2 * n; let r : Fin 6 := ⟨(b % 6).toNat, by omega⟩
    have hr_val : (r.1 : ℤ) = b % 6 := Int.toNat_of_nonneg (Int.emod_nonneg b (by norm_num))
    have hsub : ∀ j : Fin 6, vec2 (m / 2) ((m + 2 * n) * Real.sqrt 3 / 6) - omega6Star j =
        vec2 (((m - (j.1 % 2 : ℕ) : ℤ) : ℝ) / 2) (((b - j.1 : ℤ) : ℝ) * Real.sqrt 3 / 6) :=
      fun j ↦ by fin_cases j <;> apply vec2_ext <;> simp [b] <;> ring
    refine ⟨r, ?_, fun j hj ↦ ?_⟩
    · dsimp only; rw [hsub r, mem_rectLatticeL_of_rotHex]
      exact ⟨⟨(m - (r.1 % 2 : ℕ)) / 2, by omega⟩, ⟨b / 6, by omega⟩⟩
    · dsimp only at hj; rw [hsub j, mem_rectLatticeL_of_rotHex] at hj
      rcases hj with ⟨_, ⟨q, hq⟩⟩; ext; omega

theorem isCosetReps_omega6Star_smul :
    IsCosetReps rectLatticeL ((1 : ℝ)⁻¹ • rotHexLattice) omega6Star := by
  simpa using isCosetReps_omega6Star

theorem image_cosTransform_omega6_nodes :
    (fun t : Fin 2 → ℝ ↦ (t 0, t 1)) ''
      ((cosTransform aL '' (((rotHexLattice : Set (EuclideanSpace ℝ (Fin 2))) ∩ fundDomL))) \
        {fun _ ↦ 1}) = {(-1, -1), (1, -1 / 2), (-1, 1 / 2)} := by
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hc2pi3 : Real.cos (2 * Real.pi / 3) = -1 / 2 := by
    rw [show 2 * Real.pi / 3 = Real.pi - Real.pi / 3 by ring, Real.cos_pi_sub,
      Real.cos_pi_div_three]; ring
  have hw1 : (cosTransform aL (omega6Star 1) 0, cosTransform aL (omega6Star 1) 1) =
      (-1, 1 / 2) := by
    simp only [cosTransform_aL_apply_zero, cosTransform_aL_apply_one, omega6Star_one,
      vec2_apply_zero, vec2_apply_one]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, show 2 * Real.pi * (Real.sqrt 3 / 6) /
      Real.sqrt 3 = Real.pi / 3 by field_simp [hs3.ne']; ring, Real.cos_pi, Real.cos_pi_div_three]
  have hw2 : (cosTransform aL (omega6Star 2) 0, cosTransform aL (omega6Star 2) 1) =
      (1, -1 / 2) := by
    simp only [cosTransform_aL_apply_zero, cosTransform_aL_apply_one, omega6Star_two,
      vec2_apply_zero, vec2_apply_one]
    rw [show 2 * Real.pi * (Real.sqrt 3 / 3) / Real.sqrt 3 = 2 * Real.pi / 3 by
      field_simp [hs3.ne'], hc2pi3]; simp
  have hw3 : (cosTransform aL (omega6Star 3) 0, cosTransform aL (omega6Star 3) 1) = (-1, -1) := by
    simp only [cosTransform_aL_apply_zero, cosTransform_aL_apply_one, omega6Star_three,
      vec2_apply_zero, vec2_apply_one]
    rw [show 2 * Real.pi * (1 / 2 : ℝ) = Real.pi by ring, show 2 * Real.pi * (Real.sqrt 3 / 2) /
      Real.sqrt 3 = Real.pi by field_simp [hs3.ne'], Real.cos_pi]
  ext p; simp only [Set.mem_image, Set.mem_sdiff, Set.mem_inter_iff, SetLike.mem_coe,
    Set.mem_singleton_iff, Set.mem_insert_iff]; constructor
  · rintro ⟨t, ⟨⟨y, ⟨hy_lat, ⟨hy0, hy0_hi⟩, ⟨hy1, hy1_hi⟩⟩, rfl⟩, ht_ne⟩, rfl⟩
    obtain ⟨m, n, rfl⟩ := (mem_rotHexLattice_iff y).mp hy_lat
    simp only [vec2_apply_zero, vec2_apply_one] at hy0 hy0_hi hy1 hy1_hi
    have hm_bd : 0 ≤ m ∧ m ≤ 1 := ⟨by exact_mod_cast (by linarith : (0 : ℝ) ≤ m),
      by exact_mod_cast (by linarith : (m : ℝ) ≤ 1)⟩
    have hb0 : 0 ≤ m + 2 * n := by exact_mod_cast (by nlinarith [hs3] : (0 : ℝ) ≤ m + 2 * n)
    have hb3 : m + 2 * n ≤ 3 := by exact_mod_cast (by nlinarith [hs3] : (m : ℝ) + 2 * n ≤ 3)
    rcases (by omega : (m = 0 ∧ n = 0) ∨ (m = 0 ∧ n = 1) ∨ (m = 1 ∧ n = 0) ∨ (m = 1 ∧ n = 1))
      with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exfalso; apply ht_ne; ext i; fin_cases i <;> simp
    · right; left; convert hw2 using 2 <;> congr 1 <;> exact vec2_ext (by simp) (by simp; ring)
    · right; right; convert hw1 using 2 <;> congr 1 <;> exact vec2_ext (by simp) (by simp)
    · left; convert hw3 using 2 <;> congr 1 <;> exact vec2_ext (by simp) (by simp; ring)
  · rintro (rfl | rfl | rfl)
    · exact ⟨_, ⟨⟨omega6Star 3, ⟨isCosetReps_omega6Star.1 3, by simp, ⟨by dsimp; positivity,
        by dsimp; linarith⟩⟩, rfl⟩, fun h ↦ by rw [h] at hw3; norm_num at hw3⟩, hw3⟩
    · exact ⟨_, ⟨⟨omega6Star 2, ⟨isCosetReps_omega6Star.1 2, by simp, ⟨by dsimp; positivity,
        by dsimp; linarith⟩⟩, rfl⟩, fun h ↦ by rw [h] at hw2; norm_num at hw2⟩, hw2⟩
    · exact ⟨_, ⟨⟨omega6Star 1, ⟨isCosetReps_omega6Star.1 1, by simp, ⟨by dsimp; positivity,
        by dsimp; linarith⟩⟩, rfl⟩, fun h ↦ by rw [h] at hw1; norm_num at hw1⟩, hw1⟩

end

end Papers.arxiv_2307_15822
