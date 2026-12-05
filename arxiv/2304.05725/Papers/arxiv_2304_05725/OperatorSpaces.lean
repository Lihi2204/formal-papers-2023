module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giorgia Bellomonte, Camillo Trapani,
   "Topological aspects of quasi *-algebras with sufficiently many *-representations",
   arXiv:2304.05725, https://arxiv.org/abs/2304.05725. Original paper copyright (c) 2023 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Extend
public import Papers.arxiv_2304_05725.BoundedElements

/-!
# Section 2: Operator Spaces, Topologies, and Partial *-Algebra Properties

This module formalizes the operator spaces, locally convex topologies, and partial \*-algebra
properties from Section 2 (`Sect_Prelim`, `main.tex:255-320, 427-441`) of Bellomonte and Trapani
(`arXiv:2304.05725`):
- The maximal O\*-algebra `ℒ†(D)` (`LDH.LD D`) as a unital \*-algebra under composition, involution,
  and `idOp D`, compatible with weak operator multiplication `□`;
- Continuous linear extensions `LDH.extendCLM` of bounded operators on a dense domain `D` in a
  Hilbert space `H`, Hilbert-space adjointness on `H`, and the unital quasi \*-algebra structure
  `(ℒ†(D, H), ℒ†(D)_b)` (`LDH.unitalQuasiStarAlgebra`);
- The operator topologies `t_w, t_s, t_{s*}` and uniform operator topologies `tt_u, tt^u, tt^u_*`
  defined by their seminorm families (`WithSeminorms`), together with the uniform seminorm bounds
  `p_ℬ(X) ≤ γ_ℬ p^ℬ(X) ≤ γ_ℬ p^ℬ_*(X)`, the quadratic identity `p_ℬ(X† □ X) = p^ℬ(X)²`, and the
  topology comparisons `tt_u ⪯ tt^u ⪯ tt^u_*`;
- Partial \*-algebra properties of the weak multiplication `◇` (`IsWeakMul`) with respect to
  addition, scalar multiplication, involution, and left module multiplication.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder InnerProductSpace

universe u v

namespace LDH

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

/-! ## Section 2.1: Maximal O*-Algebra `ℒ†(D)` -/

/-- The identity operator `I_D` belongs to the maximal O\*-algebra `ℒ†(D)`. -/
theorem idOp_mem_LD : idOp D ∈ LD D :=
  mem_LD_iff.mpr ⟨fun ξ ↦ by simp, fun ξ ↦ by
    change (star (idOp D) : LDH D) ξ ∈ D
    rw [star_idOp]
    simp⟩

/-- The maximal O\*-algebra `ℒ†(D)` is closed under the involution `†`. -/
theorem star_mem_LD {X : LDH D} (hX : X ∈ LD D) : star X ∈ LD D :=
  mem_LD_iff.mpr ⟨(mem_LD_iff.mp hX).2, (mem_LD_iff.mp hX).1⟩

/-- The identity operator `I_D` is bounded on `D` with bound `1`. -/
theorem idOp_isBoundedOnDomain : IsBoundedOnDomain (idOp D) :=
  ⟨1, zero_le_one, fun ξ ↦ by simp⟩

/-- The identity operator `I_D` belongs to `ℒ†(D)_b`. -/
theorem idOp_mem_LDb : idOp D ∈ LDb D :=
  mem_LDb_iff.mpr
    ⟨idOp_mem_LD, idOp_isBoundedOnDomain, by simpa using idOp_isBoundedOnDomain (D := D)⟩

/-- `ℒ†(D)_b` is closed under the involution `†`. -/
theorem star_mem_LDb {Y : LDH D} (hY : Y ∈ LDb D) : star Y ∈ LDb D := by
  rcases mem_LDb_iff.mp hY with ⟨hLD, hbdd, hbdd_star⟩
  exact mem_LDb_iff.mpr ⟨star_mem_LD hLD, hbdd_star, by simpa using hbdd⟩

namespace LD

/-- Every `X ∈ ℒ†(D)` maps `D` into `D`. -/
theorem map_mem (X : LD D) (ξ : D) : X.1 ξ ∈ D :=
  (mem_LD_iff.mp X.2).1 ξ

/-- For every `X ∈ ℒ†(D)`, its adjoint `X†` maps `D` into `D`. -/
theorem adj_mem (X : LD D) (η : D) : X.1.adj η ∈ D :=
  (mem_LD_iff.mp X.2).2 η

/-- Composition/multiplication on the maximal O\*-algebra `ℒ†(D)` (`main.tex:260`). -/
def mul (X Y : LD D) : LD D :=
  ⟨{ toLinearMap :=
      { toFun := fun ξ ↦ X.1 ⟨Y.1 ξ, map_mem Y ξ⟩
        map_add' := fun ξ₁ ξ₂ ↦ by
          have hsub : (⟨Y.1 (ξ₁ + ξ₂), map_mem Y (ξ₁ + ξ₂)⟩ : D) =
              ⟨Y.1 ξ₁, map_mem Y ξ₁⟩ + ⟨Y.1 ξ₂, map_mem Y ξ₂⟩ := by
            ext
            exact Y.1.toLinearMap.map_add ξ₁ ξ₂
          rw [hsub]
          exact X.1.toLinearMap.map_add _ _
        map_smul' := fun c ξ ↦ by
          have hsub : (⟨Y.1 (c • ξ), map_mem Y (c • ξ)⟩ : D) = c • ⟨Y.1 ξ, map_mem Y ξ⟩ := by
            ext
            exact Y.1.toLinearMap.map_smul c ξ
          rw [hsub]
          exact X.1.toLinearMap.map_smul c _ }
     adj :=
      { toFun := fun η ↦ Y.1.adj ⟨X.1.adj η, adj_mem X η⟩
        map_add' := fun η₁ η₂ ↦ by
          have hsub : (⟨X.1.adj (η₁ + η₂), adj_mem X (η₁ + η₂)⟩ : D) =
              ⟨X.1.adj η₁, adj_mem X η₁⟩ + ⟨X.1.adj η₂, adj_mem X η₂⟩ := by
            ext
            exact X.1.adj.map_add η₁ η₂
          rw [hsub]
          exact Y.1.adj.map_add _ _
        map_smul' := fun c η ↦ by
          have hsub : (⟨X.1.adj (c • η), adj_mem X (c • η)⟩ : D) =
              c • ⟨X.1.adj η, adj_mem X η⟩ := by
            ext
            exact X.1.adj.map_smul c η
          rw [hsub]
          exact Y.1.adj.map_smul c _ }
     inner_apply := fun ξ η ↦ by
      change ⟪X.1 ⟨Y.1 ξ, map_mem Y ξ⟩, (η : H)⟫_ℂ = ⟪(ξ : H), Y.1.adj ⟨X.1.adj η, adj_mem X η⟩⟫_ℂ
      rw [X.1.inner_apply ⟨Y.1 ξ, map_mem Y ξ⟩ η]
      exact Y.1.inner_apply ξ ⟨X.1.adj η, adj_mem X η⟩ },
   mem_LD_iff.mpr ⟨fun ξ ↦ map_mem X ⟨Y.1 ξ, map_mem Y ξ⟩,
     fun η ↦ adj_mem Y ⟨X.1.adj η, adj_mem X η⟩⟩⟩

@[simp]
theorem mul_apply (X Y : LD D) (ξ : D) :
    ((mul X Y : LD D) : LDH D) ξ = X.1 ⟨Y.1 ξ, map_mem Y ξ⟩ := by rfl

@[simp]
theorem mul_adj_apply (X Y : LD D) (η : D) :
    ((mul X Y : LD D) : LDH D).adj η = Y.1.adj ⟨X.1.adj η, adj_mem X η⟩ := by rfl

/-- Involution on the maximal O\*-algebra `ℒ†(D)` (`main.tex:258, 260`). -/
def star (X : LD D) : LD D :=
  ⟨Star.star X.1, star_mem_LD X.2⟩

@[simp]
theorem coe_star (X : LD D) :
    ((star X : LD D) : LDH D) = Star.star X.1 := by rfl

theorem star_apply (X : LD D) (ξ : D) :
    ((star X : LD D) : LDH D) ξ = X.1.adj ξ := by rfl

theorem star_adj_apply (X : LD D) (η : D) :
    ((star X : LD D) : LDH D).adj η = X.1 η := by rfl

/-- The multiplicative identity `I_D` in `ℒ†(D)`. -/
def one : LD D :=
  ⟨idOp D, idOp_mem_LD⟩

@[simp]
theorem coe_one : ((one (D := D) : LD D) : LDH D) = idOp D := by rfl

theorem one_apply (ξ : D) : ((one (D := D) : LD D) : LDH D) ξ = (ξ : H) := by
  rw [coe_one, idOp_apply]

theorem one_adj_apply (η : D) : ((one (D := D) : LD D) : LDH D).adj η = (η : H) := by
  change (Star.star (idOp D) : LDH D) η = (η : H)
  rw [star_idOp, idOp_apply]

/-- Associativity of composition in `ℒ†(D)`. -/
theorem mul_assoc (X Y Z : LD D) :
    mul (mul X Y) Z = mul X (mul Y Z) := by
  apply Subtype.ext
  apply LDH.ext <;> intro ξ <;> simp

/-- Left identity law in `ℒ†(D)`. -/
theorem one_mul (X : LD D) : mul one X = X := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    simp
  · intro η
    have hsub : (⟨(one : LD D).1.adj η, adj_mem (one : LD D) η⟩ : D) = η := by
      ext
      exact one_adj_apply η
    rw [mul_adj_apply, hsub]

/-- Right identity law in `ℒ†(D)`. -/
theorem mul_one (X : LD D) : mul X one = X := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    have hsub : (⟨(one : LD D).1 ξ, map_mem (one : LD D) ξ⟩ : D) = ξ := by
      ext
      exact one_apply ξ
    rw [mul_apply, hsub]
  · intro η
    rw [mul_adj_apply]
    exact one_adj_apply ⟨X.1.adj η, adj_mem X η⟩

/-- Right distributivity of composition over addition in `ℒ†(D)`. -/
theorem add_mul (X Y Z : LD D) : mul (X + Y) Z = mul X Z + mul Y Z := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    simp
  · intro η
    have hsub : (⟨(X + Y).1.adj η, adj_mem (X + Y) η⟩ : D) =
        ⟨X.1.adj η, adj_mem X η⟩ + ⟨Y.1.adj η, adj_mem Y η⟩ := by
      ext
      rfl
    rw [mul_adj_apply, hsub, Z.1.adj.map_add]
    rfl

/-- Left distributivity of composition over addition in `ℒ†(D)`. -/
theorem mul_add (X Y Z : LD D) : mul X (Y + Z) = mul X Y + mul X Z := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    have hsub : (⟨(Y + Z).1 ξ, map_mem (Y + Z) ξ⟩ : D) =
        ⟨Y.1 ξ, map_mem Y ξ⟩ + ⟨Z.1 ξ, map_mem Z ξ⟩ := by
      ext
      rfl
    rw [mul_apply, hsub, X.1.toLinearMap.map_add]
    rfl
  · intro η
    simp

/-- Left zero multiplication law in `ℒ†(D)`. -/
theorem zero_mul (X : LD D) : mul 0 X = 0 := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    simp
  · intro η
    have hsub : (⟨(0 : LD D).1.adj η, adj_mem (0 : LD D) η⟩ : D) = 0 := by
      ext
      rfl
    rw [mul_adj_apply, hsub]
    exact X.1.adj.map_zero

/-- Right zero multiplication law in `ℒ†(D)`. -/
theorem mul_zero (X : LD D) : mul X 0 = 0 := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    have hsub : (⟨(0 : LD D).1 ξ, map_mem (0 : LD D) ξ⟩ : D) = 0 := by
      ext
      rfl
    rw [mul_apply, hsub]
    exact X.1.toLinearMap.map_zero
  · intro η
    simp

/-- Left scalar compatibility of composition in `ℒ†(D)`. -/
theorem smul_mul (c : ℂ) (X Y : LD D) : mul (c • X) Y = c • mul X Y := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    simp
  · intro η
    have hsub : (⟨(c • X).1.adj η, adj_mem (c • X) η⟩ : D) =
        Star.star c • ⟨X.1.adj η, adj_mem X η⟩ := by
      ext
      rfl
    rw [mul_adj_apply, hsub]
    exact Y.1.adj.map_smul (Star.star c) _

/-- Right scalar compatibility of composition in `ℒ†(D)`. -/
theorem mul_smul (c : ℂ) (X Y : LD D) : mul X (c • Y) = c • mul X Y := by
  apply Subtype.ext
  apply LDH.ext
  · intro ξ
    have hsub : (⟨(c • Y).1 ξ, map_mem (c • Y) ξ⟩ : D) = c • ⟨Y.1 ξ, map_mem Y ξ⟩ := by
      ext
      rfl
    rw [mul_apply, hsub]
    exact X.1.toLinearMap.map_smul c _
  · intro η
    simp

/-- Involutivity of `†` on `ℒ†(D)`. -/
theorem star_involutive (X : LD D) : star (star X) = X := by
  apply Subtype.ext
  rw [coe_star, coe_star]
  exact _root_.star_star X.1

/-- Additivity of `†` on `ℒ†(D)`. -/
theorem star_add (X Y : LD D) : star (X + Y) = star X + star Y := by
  apply Subtype.ext
  rw [coe_star]
  exact StarAddMonoid.star_add X.1 Y.1

/-- Conjugate-linearity of `†` on `ℒ†(D)`. -/
theorem star_smul (c : ℂ) (X : LD D) : star (c • X) = Star.star c • star X := by
  apply Subtype.ext
  rw [coe_star]
  exact StarModule.star_smul c X.1

/-- The identity `I_D` is self-adjoint in `ℒ†(D)`. -/
theorem star_one : star (one (D := D)) = one := by
  apply Subtype.ext
  rw [coe_star, coe_one]
  exact star_idOp (D := D)

/-- Anti-multiplicativity `(X Y)† = Y† X†` in `ℒ†(D)`. -/
theorem star_mul (X Y : LD D) : star (mul X Y) = mul (star Y) (star X) := by
  apply Subtype.ext
  apply LDH.ext <;> intro ξ <;> simp

/-- Composition in `ℒ†(D)` agrees with the weak operator multiplication `□` (`eqn_wmult`). -/
theorem weakOpMul_mul (X Y : LD D) : WeakOpMul X.1 Y.1 (mul X Y).1 := by
  intro ξ η
  rw [mul_apply]
  exact X.1.inner_apply ⟨Y.1 ξ, map_mem Y ξ⟩ η

end LD

/-! ## Section 2.2: Bounded Operators and Quasi *-Algebra `(ℒ†(D, H), ℒ†(D)_b)` -/

/-- The domain operator norm `domainOpNorm Y` is non-negative. -/
theorem domainOpNorm_nonneg (Y : LDH D) : 0 ≤ domainOpNorm Y := by
  rw [domainOpNorm_def]
  apply Real.sSup_nonneg
  rintro r ⟨ξ, _, rfl⟩
  exact norm_nonneg _

/-- Any non-negative operator bound `C` on `D` dominates `domainOpNorm Y`. -/
theorem domainOpNorm_le_of_bound {Y : LDH D} {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ : D, ‖Y ξ‖ ≤ C * ‖(ξ : H)‖) : domainOpNorm Y ≤ C := by
  rw [domainOpNorm_def]
  apply csSup_le
  · exact ⟨0, 0, by simp, by simp⟩
  · rintro r ⟨ξ, hξ, rfl⟩
    calc
      ‖Y ξ‖ ≤ C * ‖(ξ : H)‖ := hC ξ
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hξ hC0
      _ = C := mul_one C

/-- Fundamental bound `‖Y ξ‖ ≤ domainOpNorm Y * ‖ξ‖` for bounded `Y ∈ ℒ†(D, H)`. -/
theorem norm_apply_le_domainOpNorm {Y : LDH D} (hY : IsBoundedOnDomain Y) (ξ : D) :
    ‖Y ξ‖ ≤ domainOpNorm Y * ‖(ξ : H)‖ := by
  rcases hY with ⟨C, hC0, hC⟩
  have hbdd : BddAbove {r : ℝ | ∃ η : D, ‖(η : H)‖ ≤ 1 ∧ r = ‖Y η‖} := by
    refine ⟨C, ?_⟩
    rintro r ⟨η, hη, rfl⟩
    calc
      ‖Y η‖ ≤ C * ‖(η : H)‖ := hC η
      _ ≤ C * 1 := mul_le_mul_of_nonneg_left hη hC0
      _ = C := mul_one C
  by_cases hξ0 : ‖(ξ : H)‖ = 0
  · have hξ : ξ = 0 := by
      ext
      exact norm_eq_zero.mp hξ0
    simp [hξ]
  · have hξpos : 0 < ‖(ξ : H)‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm hξ0)
    let η : D := ((‖(ξ : H)‖⁻¹ : ℝ) : ℂ) • ξ
    have hη_norm : ‖(η : H)‖ ≤ 1 := by
      change ‖((‖(ξ : H)‖⁻¹ : ℝ) : ℂ) • (ξ : H)‖ ≤ 1
      rw [norm_smul, Complex.norm_real, Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hξpos)),
        inv_mul_cancel₀ hξ0]
    have hmem : ‖Y η‖ ∈ {r : ℝ | ∃ ζ : D, ‖(ζ : H)‖ ≤ 1 ∧ r = ‖Y ζ‖} := ⟨η, hη_norm, rfl⟩
    have hle : ‖Y η‖ ≤ domainOpNorm Y := by
      rw [domainOpNorm_def]
      exact le_csSup hbdd hmem
    have hYη : ‖Y η‖ = ‖(ξ : H)‖⁻¹ * ‖Y ξ‖ := by
      change ‖Y.toLinearMap (((‖(ξ : H)‖⁻¹ : ℝ) : ℂ) • ξ)‖ = _
      rw [Y.toLinearMap.map_smul, norm_smul, Complex.norm_real,
        Real.norm_of_nonneg (inv_nonneg.mpr (le_of_lt hξpos))]
    rw [hYη, inv_mul_le_iff₀ hξpos] at hle
    simpa [mul_comm] using hle

private theorem denseRange_subtypeL (hD : Dense (D : Set H)) :
    DenseRange (D.subtypeL : D → H) := by
  rw [DenseRange]
  convert hD using 1
  ext x
  simp

private theorem isUniformInducing_subtypeL :
    IsUniformInducing (D.subtypeL : D → H) :=
  ⟨rfl⟩

/-- The unique continuous linear extension `H →L[ℂ] H` of a bounded operator `Y ∈ ℒ†(D, H)` defined
on a dense domain `D` in a Hilbert space `H` (`main.tex:256`). -/
noncomputable def extendCLM [CompleteSpace H] (_hD : Dense (D : Set H))
    {Y : LDH D} (hY : IsBoundedOnDomain Y) : H →L[ℂ] H :=
  (Y.toLinearMap.mkContinuous (domainOpNorm Y) (norm_apply_le_domainOpNorm hY)).extend D.subtypeL

@[simp]
theorem extendCLM_apply_coe [CompleteSpace H] (hD : Dense (D : Set H))
    {Y : LDH D} (hY : IsBoundedOnDomain Y) (ξ : D) :
    extendCLM hD hY (ξ : H) = Y ξ := by
  have h := ContinuousLinearMap.extend_eq
    (Y.toLinearMap.mkContinuous (domainOpNorm Y) (norm_apply_le_domainOpNorm hY))
    (denseRange_subtypeL hD) isUniformInducing_subtypeL ξ
  exact h.trans rfl

/-- Uniqueness of the continuous linear extension `extendCLM`. -/
theorem extendCLM_unique [CompleteSpace H] (hD : Dense (D : Set H))
    {Y : LDH D} (hY : IsBoundedOnDomain Y) (T : H →L[ℂ] H)
    (hT : ∀ ξ : D, T (ξ : H) = Y ξ) :
    extendCLM hD hY = T := by
  refine ContinuousLinearMap.extend_unique _ (denseRange_subtypeL hD)
    isUniformInducing_subtypeL T ?_
  ext ξ
  exact hT ξ

/-- Pointwise norm bound for `extendCLM` inherited from any operator bound on `D`. -/
theorem norm_extendCLM_apply_le [CompleteSpace H] (hD : Dense (D : Set H))
    {Y : LDH D} (hY : IsBoundedOnDomain Y) {C : ℝ} (hC : ∀ ξ : D, ‖Y ξ‖ ≤ C * ‖(ξ : H)‖)
    (u : H) :
    ‖extendCLM hD hY u‖ ≤ C * ‖u‖ := by
  refine (denseRange_subtypeL hD).induction_on u ?_ ?_
  · exact isClosed_le (extendCLM hD hY).continuous.norm (continuous_const.mul continuous_norm)
  · intro ξ
    change ‖extendCLM hD hY (ξ : H)‖ ≤ C * ‖(ξ : H)‖
    rw [extendCLM_apply_coe]
    exact hC ξ

/-- Operator norm bound `‖extendCLM hD hY‖ ≤ C` for any non-negative bound `C` on `D`. -/
theorem opNorm_extendCLM_le [CompleteSpace H] (hD : Dense (D : Set H))
    {Y : LDH D} (hY : IsBoundedOnDomain Y) {C : ℝ} (hC0 : 0 ≤ C)
    (hC : ∀ ξ : D, ‖Y ξ‖ ≤ C * ‖(ξ : H)‖) :
    ‖extendCLM hD hY‖ ≤ C :=
  ContinuousLinearMap.opNorm_le_bound _ hC0 (norm_extendCLM_apply_le hD hY hC)

/-- The operator norm of `extendCLM hD hY` equals `domainOpNorm Y`. -/
theorem opNorm_extendCLM_eq_domainOpNorm [CompleteSpace H] (hD : Dense (D : Set H))
    {Y : LDH D} (hY : IsBoundedOnDomain Y) :
    ‖extendCLM hD hY‖ = domainOpNorm Y := by
  apply le_antisymm
  · exact opNorm_extendCLM_le hD hY (domainOpNorm_nonneg Y) (norm_apply_le_domainOpNorm hY)
  · apply domainOpNorm_le_of_bound (norm_nonneg _)
    intro ξ
    rw [← extendCLM_apply_coe hD hY ξ]
    exact ContinuousLinearMap.le_opNorm (extendCLM hD hY) (ξ : H)

/-- For `Y ∈ ℒ†(D, H)` with both `Y` and `Y†` bounded on `D`, their continuous extensions to `H`
are Hilbert-space adjoints of each other (`main.tex:256`). -/
theorem inner_extendCLM_eq [CompleteSpace H] (hD : Dense (D : Set H))
    {Y : LDH D} (hY : IsBoundedOnDomain Y) (hYs : IsBoundedOnDomain (star Y)) (u v : H) :
    ⟪extendCLM hD hY u, v⟫_ℂ = ⟪u, extendCLM hD hYs v⟫_ℂ := by
  have hcl : IsClosed {p : H × H | ⟪extendCLM hD hY p.1, p.2⟫_ℂ = ⟪p.1, extendCLM hD hYs p.2⟫_ℂ} :=
    isClosed_eq
      (((extendCLM hD hY).continuous.comp continuous_fst).inner continuous_snd)
      (continuous_fst.inner ((extendCLM hD hYs).continuous.comp continuous_snd))
  exact (denseRange_subtypeL hD).induction_on₂ hcl
    (fun ξ η ↦ by
      change ⟪extendCLM hD hY (ξ : H), (η : H)⟫_ℂ = ⟪(ξ : H), extendCLM hD hYs (η : H)⟫_ℂ
      rw [extendCLM_apply_coe, extendCLM_apply_coe]
      exact Y.inner_apply ξ η)
    u v

theorem extendCLM_idOp [CompleteSpace H] (hD : Dense (D : Set H)) :
    extendCLM hD (idOp_isBoundedOnDomain (D := D)) = ContinuousLinearMap.id ℂ H :=
  extendCLM_unique hD _ _ (fun ξ ↦ by simp)

theorem extendCLM_congr [CompleteSpace H] (hD : Dense (D : Set H))
    {Y₁ Y₂ : LDH D} (hY₁ : IsBoundedOnDomain Y₁) (hY₂ : IsBoundedOnDomain Y₂)
    (h : Y₁ = Y₂) :
    extendCLM hD hY₁ = extendCLM hD hY₂ := by
  subst h
  rfl

namespace LDb

/-- Every `Y ∈ ℒ†(D)_b` belongs to `ℒ†(D)`. -/
theorem mem_LD (Y : LDb D) : Y.1 ∈ LD D :=
  (mem_LDb_iff.mp Y.2).1

/-- Every `Y ∈ ℒ†(D)_b` maps `D` into `D`. -/
theorem map_mem (Y : LDb D) (ξ : D) : Y.1 ξ ∈ D :=
  (mem_LD_iff.mp (mem_LD Y)).1 ξ

/-- For every `Y ∈ ℒ†(D)_b`, its adjoint `Y†` maps `D` into `D`. -/
theorem adj_mem (Y : LDb D) (η : D) : Y.1.adj η ∈ D :=
  (mem_LD_iff.mp (mem_LD Y)).2 η

/-- Every `Y ∈ ℒ†(D)_b` is bounded on `D`. -/
theorem isBounded (Y : LDb D) : IsBoundedOnDomain Y.1 :=
  (mem_LDb_iff.mp Y.2).2.1

/-- For every `Y ∈ ℒ†(D)_b`, its adjoint `Y†` is bounded on `D`. -/
theorem isBounded_star (Y : LDb D) : IsBoundedOnDomain (Star.star Y.1) :=
  (mem_LDb_iff.mp Y.2).2.2

/-- Involution on `ℒ†(D)_b`. -/
def star (Y : LDb D) : LDb D :=
  ⟨Star.star Y.1, star_mem_LDb Y.2⟩

@[simp]
theorem coe_star (Y : LDb D) : ((star Y : LDb D) : LDH D) = Star.star Y.1 := by rfl

@[simp]
theorem star_star (Y : LDb D) : star (star Y) = Y := by
  apply Subtype.ext
  rw [coe_star, coe_star]
  exact _root_.star_star Y.1

end LDb

/-- Right module multiplication `X · Y` of `X ∈ ℒ†(D, H)` by `Y ∈ ℒ†(D)_b` (`main.tex:256, 292`). -/
noncomputable def qrmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (X : LDH D) (Y : LDb D) : LDH D where
  toLinearMap :=
    { toFun := fun ξ ↦ X ⟨Y.1 ξ, LDb.map_mem Y ξ⟩
      map_add' := fun ξ₁ ξ₂ ↦ by
        have hsub : (⟨Y.1 (ξ₁ + ξ₂), LDb.map_mem Y (ξ₁ + ξ₂)⟩ : D) =
            ⟨Y.1 ξ₁, LDb.map_mem Y ξ₁⟩ + ⟨Y.1 ξ₂, LDb.map_mem Y ξ₂⟩ := by
          ext
          exact Y.1.toLinearMap.map_add ξ₁ ξ₂
        rw [hsub]
        exact X.toLinearMap.map_add _ _
      map_smul' := fun c ξ ↦ by
        have hsub : (⟨Y.1 (c • ξ), LDb.map_mem Y (c • ξ)⟩ : D) =
            c • ⟨Y.1 ξ, LDb.map_mem Y ξ⟩ := by
          ext
          exact Y.1.toLinearMap.map_smul c ξ
        rw [hsub]
        exact X.toLinearMap.map_smul c _ }
  adj := (extendCLM hD (LDb.isBounded_star Y)).toLinearMap.comp X.adj
  inner_apply := fun ξ η ↦ by
    change ⟪X ⟨Y.1 ξ, LDb.map_mem Y ξ⟩, (η : H)⟫_ℂ =
      ⟪(ξ : H), extendCLM hD (LDb.isBounded_star Y) (X.adj η)⟫_ℂ
    rw [X.inner_apply ⟨Y.1 ξ, LDb.map_mem Y ξ⟩ η]
    change ⟪Y.1 ξ, X.adj η⟫_ℂ = ⟪(ξ : H), extendCLM hD (LDb.isBounded_star Y) (X.adj η)⟫_ℂ
    rw [← extendCLM_apply_coe hD (LDb.isBounded Y) ξ]
    exact inner_extendCLM_eq hD (LDb.isBounded Y) (LDb.isBounded_star Y) (ξ : H) (X.adj η)

@[simp]
theorem qrmulOp_apply [CompleteSpace H] (hD : Dense (D : Set H))
    (X : LDH D) (Y : LDb D) (ξ : D) :
    qrmulOp hD X Y ξ = X ⟨Y.1 ξ, LDb.map_mem Y ξ⟩ := by rfl

@[simp]
theorem qrmulOp_adj_apply [CompleteSpace H] (hD : Dense (D : Set H))
    (X : LDH D) (Y : LDb D) (η : D) :
    (qrmulOp hD X Y).adj η = extendCLM hD (LDb.isBounded_star Y) (X.adj η) := by rfl

/-- Left module multiplication `Y · X` of `X ∈ ℒ†(D, H)` by `Y ∈ ℒ†(D)_b`, defined by
`Y · X := (X† · Y†)†` (`main.tex:256, 292`). -/
noncomputable def qlmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) (X : LDH D) : LDH D :=
  star (qrmulOp hD (star X) (LDb.star Y))

@[simp]
theorem qlmulOp_apply [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) (X : LDH D) (ξ : D) :
    qlmulOp hD Y X ξ = extendCLM hD (LDb.isBounded Y) (X ξ) := by
  change (qrmulOp hD (star X) (LDb.star Y)).adj ξ = extendCLM hD (LDb.isBounded Y) (X ξ)
  rw [qrmulOp_adj_apply]
  have heq : extendCLM hD (LDb.isBounded_star (LDb.star Y)) = extendCLM hD (LDb.isBounded Y) :=
    extendCLM_congr hD (LDb.isBounded_star (LDb.star Y)) (LDb.isBounded Y) (_root_.star_star Y.1)
  rw [heq]
  rfl

@[simp]
theorem qlmulOp_adj_apply [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) (X : LDH D) (η : D) :
    (qlmulOp hD Y X).adj η = X.adj ⟨Y.1.adj η, LDb.adj_mem Y η⟩ := by rfl

/-- Right module multiplication `qrmulOp hD X Y` realizes the weak operator product `X □ Y`. -/
theorem weakOpMul_qrmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (X : LDH D) (Y : LDb D) :
    WeakOpMul X Y.1 (qrmulOp hD X Y) := by
  intro ξ η
  rw [qrmulOp_apply, X.inner_apply ⟨Y.1 ξ, LDb.map_mem Y ξ⟩ η]

/-- Left module multiplication `qlmulOp hD Y X` realizes the weak operator product `Y □ X`. -/
theorem weakOpMul_qlmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) (X : LDH D) :
    WeakOpMul Y.1 X (qlmulOp hD Y X) := by
  intro ξ η
  rw [qlmulOp_apply,
    inner_extendCLM_eq hD (LDb.isBounded Y) (LDb.isBounded_star Y) (X ξ) (η : H),
    extendCLM_apply_coe]
  rfl

theorem qrmulOp_mem_LDb [CompleteSpace H] (hD : Dense (D : Set H))
    (X Y : LDb D) : qrmulOp hD X.1 Y ∈ LDb D := by
  have hLD : qrmulOp hD X.1 Y ∈ LD D := by
    refine mem_LD_iff.mpr ⟨fun ξ ↦ LDb.map_mem X ⟨Y.1 ξ, LDb.map_mem Y ξ⟩, fun η ↦ ?_⟩
    rw [qrmulOp_adj_apply]
    change extendCLM hD (LDb.isBounded_star Y) (⟨X.1.adj η, LDb.adj_mem X η⟩ : D) ∈ D
    rw [extendCLM_apply_coe]
    exact LDb.adj_mem Y ⟨X.1.adj η, LDb.adj_mem X η⟩
  have hbdd1 : IsBoundedOnDomain (qrmulOp hD X.1 Y) := by
    refine ⟨domainOpNorm X.1 * domainOpNorm Y.1,
      mul_nonneg (domainOpNorm_nonneg X.1) (domainOpNorm_nonneg Y.1), fun ξ ↦ ?_⟩
    rw [qrmulOp_apply]
    calc
      ‖X.1 ⟨Y.1 ξ, LDb.map_mem Y ξ⟩‖
          ≤ domainOpNorm X.1 * ‖(⟨Y.1 ξ, LDb.map_mem Y ξ⟩ : D)‖ :=
            norm_apply_le_domainOpNorm (LDb.isBounded X) _
      _ = domainOpNorm X.1 * ‖Y.1 ξ‖ := rfl
      _ ≤ domainOpNorm X.1 * (domainOpNorm Y.1 * ‖(ξ : H)‖) :=
            mul_le_mul_of_nonneg_left (norm_apply_le_domainOpNorm (LDb.isBounded Y) ξ)
              (domainOpNorm_nonneg X.1)
      _ = domainOpNorm X.1 * domainOpNorm Y.1 * ‖(ξ : H)‖ := by ring
  have hbdd2 : IsBoundedOnDomain (star (qrmulOp hD X.1 Y)) := by
    refine ⟨domainOpNorm (star Y.1) * domainOpNorm (star X.1),
      mul_nonneg (domainOpNorm_nonneg (star Y.1)) (domainOpNorm_nonneg (star X.1)), fun η ↦ ?_⟩
    change ‖(qrmulOp hD X.1 Y).adj η‖ ≤ _
    rw [qrmulOp_adj_apply]
    calc
      ‖extendCLM hD (LDb.isBounded_star Y) (X.1.adj η)‖
          ≤ domainOpNorm (star Y.1) * ‖X.1.adj η‖ :=
            norm_extendCLM_apply_le hD (LDb.isBounded_star Y)
              (norm_apply_le_domainOpNorm (LDb.isBounded_star Y)) (X.1.adj η)
      _ ≤ domainOpNorm (star Y.1) * (domainOpNorm (star X.1) * ‖(η : H)‖) :=
            mul_le_mul_of_nonneg_left (norm_apply_le_domainOpNorm (LDb.isBounded_star X) η)
              (domainOpNorm_nonneg (star Y.1))
      _ = domainOpNorm (star Y.1) * domainOpNorm (star X.1) * ‖(η : H)‖ := by ring
  exact mem_LDb_iff.mpr ⟨hLD, hbdd1, hbdd2⟩

/-- The unital quasi \*-algebra structure `(ℒ†(D, H), ℒ†(D)_b)` on a dense domain `D` of a Hilbert
space `H` (`main.tex:256, 292`). -/
@[instance_reducible]
noncomputable def unitalQuasiStarAlgebra [CompleteSpace H] (hD : Dense (D : Set H)) :
    UnitalQuasiStarAlgebra (LDH D) (LDb D) where
  star_mem := star_mem_LDb
  lmul :=
    { toFun := fun Y ↦
        { toFun := fun X ↦ qlmulOp hD Y X
          map_add' := fun X₁ X₂ ↦ by
            apply ext_of_dense hD
            intro ξ
            simp [qlmulOp_apply]
          map_smul' := fun c X ↦ by
            apply ext_of_dense hD
            intro ξ
            simp [qlmulOp_apply] }
      map_add' := fun Y₁ Y₂ ↦ by
        ext X : 1
        apply ext_of_dense hD
        intro ξ
        have heq : extendCLM hD (LDb.isBounded (Y₁ + Y₂)) =
            extendCLM hD (LDb.isBounded Y₁) + extendCLM hD (LDb.isBounded Y₂) := by
          apply extendCLM_unique hD (LDb.isBounded (Y₁ + Y₂))
          intro ζ
          simp [extendCLM_apply_coe]
        simp [qlmulOp_apply, heq]
      map_smul' := fun c Y ↦ by
        ext X : 1
        apply ext_of_dense hD
        intro ξ
        have heq : extendCLM hD (LDb.isBounded (c • Y)) = c • extendCLM hD (LDb.isBounded Y) := by
          apply extendCLM_unique hD (LDb.isBounded (c • Y))
          intro ζ
          simp [extendCLM_apply_coe]
        simp [qlmulOp_apply, heq] }
  rmul :=
    { toFun := fun X ↦
        { toFun := fun Y ↦ qrmulOp hD X Y
          map_add' := fun Y₁ Y₂ ↦ by
            apply ext_of_dense hD
            intro ξ
            have hsub : (⟨(Y₁ + Y₂).1 ξ, LDb.map_mem (Y₁ + Y₂) ξ⟩ : D) =
                ⟨Y₁.1 ξ, LDb.map_mem Y₁ ξ⟩ + ⟨Y₂.1 ξ, LDb.map_mem Y₂ ξ⟩ := by
              ext
              rfl
            rw [qrmulOp_apply, hsub, X.toLinearMap.map_add]
            rfl
          map_smul' := fun c Y ↦ by
            apply ext_of_dense hD
            intro ξ
            have hsub : (⟨(c • Y).1 ξ, LDb.map_mem (c • Y) ξ⟩ : D) =
                c • ⟨Y.1 ξ, LDb.map_mem Y ξ⟩ := by
              ext
              rfl
            rw [qrmulOp_apply, hsub, X.toLinearMap.map_smul]
            rfl }
      map_add' := fun X₁ X₂ ↦ by
        ext Y : 1
        apply ext_of_dense hD
        intro ξ
        simp [qrmulOp_apply]
      map_smul' := fun c X ↦ by
        ext Y : 1
        apply ext_of_dense hD
        intro ξ
        simp [qrmulOp_apply] }
  lmul_eq_rmul := fun X Y ↦ by
    apply ext_of_dense hD
    intro ξ
    change qlmulOp hD X Y.1 ξ = qrmulOp hD X.1 Y ξ
    rw [qlmulOp_apply, qrmulOp_apply]
    exact extendCLM_apply_coe hD (LDb.isBounded X) ⟨Y.1 ξ, LDb.map_mem Y ξ⟩
  mul_mem := fun X Y ↦ qrmulOp_mem_LDb hD X Y
  lmul_rmul_assoc := fun X A Y ↦ by
    apply ext_of_dense hD
    intro ξ
    change qrmulOp hD (qlmulOp hD X A) Y ξ = qlmulOp hD X (qrmulOp hD A Y) ξ
    simp [qrmulOp_apply, qlmulOp_apply]
  rmul_assoc := fun A X Y ↦ by
    apply ext_of_dense hD
    intro ξ
    simp [qrmulOp_apply]
  star_rmul := fun A X ↦ by
    change star (qrmulOp hD A X) = qlmulOp hD (LDb.star X) (star A)
    unfold qlmulOp
    rw [_root_.star_star, LDb.star_star]
  eq_zero_of_rmul_eq_zero := fun {A} hA ↦ by
    have h1 := hA ⟨idOp D, idOp_mem_LDb⟩
    apply ext_of_dense hD
    intro ξ
    have h2 := congrFun (congrArg (fun T : LDH D ↦ (T : D → H)) h1) ξ
    simpa [qrmulOp_apply] using h2
  eq_zero_of_all_rmul_eq_zero := fun {X} hX ↦ by
    have h1 := hX (idOp D)
    apply Subtype.ext
    apply ext_of_dense hD
    intro ξ
    have h2 := congrFun (congrArg (fun T : LDH D ↦ (T : D → H)) h1) ξ
    simpa [qrmulOp_apply] using h2
  unit := ⟨idOp D, idOp_mem_LDb⟩
  rmul_unit := fun A ↦ by
    apply ext_of_dense hD
    intro ξ
    change qrmulOp hD A ⟨idOp D, idOp_mem_LDb⟩ ξ = A ξ
    have hsub : (⟨idOp D ξ, LDb.map_mem ⟨idOp D, idOp_mem_LDb⟩ ξ⟩ : D) = ξ := by
      ext
      simp
    rw [qrmulOp_apply, hsub]
  lmul_unit := fun A ↦ by
    apply ext_of_dense hD
    intro ξ
    change qlmulOp hD ⟨idOp D, idOp_mem_LDb⟩ A ξ = A ξ
    rw [qlmulOp_apply, extendCLM_idOp hD]
    rfl

/-- Right module multiplication in the unital quasi \*-algebra `(ℒ†(D, H), ℒ†(D)_b)` equals
`qrmulOp hD`. -/
theorem qrmul_eq_qrmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (X : LDH D) (Y : LDb D) :
    @qrmul (LDH D) _ _ _ _ (LDb D) (unitalQuasiStarAlgebra hD).toQuasiStarAlgebra X Y =
      qrmulOp hD X Y := by
  let _ := unitalQuasiStarAlgebra hD
  rw [qrmul_def]
  rfl

/-- Left module multiplication in the unital quasi \*-algebra `(ℒ†(D, H), ℒ†(D)_b)` equals
`qlmulOp hD`. -/
theorem qlmul_eq_qlmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) (X : LDH D) :
    @qlmul (LDH D) _ _ _ _ (LDb D) (unitalQuasiStarAlgebra hD).toQuasiStarAlgebra Y X =
      qlmulOp hD Y X := by
  let _ := unitalQuasiStarAlgebra hD
  rw [qlmul_def]
  rfl

/-- The identity element of the unital quasi \*-algebra `(ℒ†(D, H), ℒ†(D)_b)` coerces to
`idOp D`. -/
theorem qunit_eq_idOp [CompleteSpace H] (hD : Dense (D : Set H)) :
    ((@qunit (LDH D) _ _ _ _ (LDb D) (unitalQuasiStarAlgebra hD) : LDb D) : LDH D) =
      idOp D := by
  rw [qunit_def]
  rfl

/-! ## Section 2.3: Operator Topologies and Uniform Operator Topologies -/

/-- The weak operator seminorm family `r_{ξ, η}(X) = |⟪X ξ | η⟫|` on `ℒ†(D, H)` (`main.tex:282`). -/
noncomputable def weakOpSeminormFamily (D : Submodule ℂ H) :
    SeminormFamily ℂ (LDH D) (D × D) := fun p ↦
  { toFun := fun X ↦ weakOpSeminorm p.1 p.2 X
    map_zero' := by simp
    add_le' := fun X Y ↦ by
      simp only [weakOpSeminorm_apply, add_apply, inner_add_left]
      exact norm_add_le _ _
    neg' := fun X ↦ by
      simp only [weakOpSeminorm_apply, neg_apply, inner_neg_left, norm_neg]
    smul' := fun c X ↦ by
      simp only [weakOpSeminorm_apply, smul_apply, inner_smul_left, norm_mul,
        RingHomIsometric.norm_map] }

@[simp]
theorem weakOpSeminormFamily_apply (p : D × D) (X : LDH D) :
    weakOpSeminormFamily D p X = weakOpSeminorm p.1 p.2 X := by rfl

/-- The strong operator seminorm family `p_ξ(X) = ‖X ξ‖` on `ℒ†(D, H)` (`main.tex:285`). -/
noncomputable def strongOpSeminormFamily (D : Submodule ℂ H) :
    SeminormFamily ℂ (LDH D) D := fun ξ ↦
  { toFun := fun X ↦ strongOpSeminorm ξ X
    map_zero' := by simp
    add_le' := fun X Y ↦ by
      simp only [strongOpSeminorm_apply, add_apply]
      exact norm_add_le (X ξ) (Y ξ)
    neg' := fun X ↦ by
      simp only [strongOpSeminorm_apply, neg_apply, norm_neg]
    smul' := fun c X ↦ by
      simp only [strongOpSeminorm_apply, smul_apply, norm_smul] }

@[simp]
theorem strongOpSeminormFamily_apply (ξ : D) (X : LDH D) :
    strongOpSeminormFamily D ξ X = strongOpSeminorm ξ X := by rfl

/-- The strong\* operator seminorm family `p*_ξ(X) = max {‖X ξ‖, ‖X† ξ‖}` on `ℒ†(D, H)`
(`main.tex:289`). -/
noncomputable def strongStarOpSeminormFamily (D : Submodule ℂ H) :
    SeminormFamily ℂ (LDH D) D := fun ξ ↦
  { toFun := fun X ↦ strongStarOpSeminorm ξ X
    map_zero' := by simp
    add_le' := fun X Y ↦ by
      simp only [strongStarOpSeminorm_apply, add_apply, star_add]
      exact max_le
        ((norm_add_le _ _).trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        ((norm_add_le _ _).trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    neg' := fun X ↦ by
      simp only [strongStarOpSeminorm_apply, neg_apply, star_neg, norm_neg]
    smul' := fun c X ↦ by
      simp only [strongStarOpSeminorm_apply, smul_apply, star_smul, norm_smul, norm_star]
      exact (mul_max_of_nonneg _ _ (norm_nonneg c)).symm }

@[simp]
theorem strongStarOpSeminormFamily_apply (ξ : D) (X : LDH D) :
    strongStarOpSeminormFamily D ξ X = strongStarOpSeminorm ξ X := by rfl

/-- Non-negativity of `unifStrongOpSeminorm`. -/
theorem unifStrongOpSeminorm_nonneg (B : Set D) (X : LDH D) :
    0 ≤ unifStrongOpSeminorm B X := by
  rw [unifStrongOpSeminorm_def]
  apply Real.sSup_nonneg
  rintro r ⟨ξ, _, rfl⟩
  exact norm_nonneg _

/-- Non-negativity of `unifWeakOpSeminorm`. -/
theorem unifWeakOpSeminorm_nonneg (B : Set D) (X : LDH D) :
    0 ≤ unifWeakOpSeminorm B X := by
  rw [unifWeakOpSeminorm_def]
  apply Real.sSup_nonneg
  rintro r ⟨ξ, _, η, _, rfl⟩
  exact norm_nonneg _

/-- Non-negativity of `unifStrongStarOpSeminorm`. -/
theorem unifStrongStarOpSeminorm_nonneg (B : Set D) (X : LDH D) :
    0 ≤ unifStrongStarOpSeminorm B X := by
  rw [unifStrongStarOpSeminorm_def]
  exact le_max_of_le_left (unifStrongOpSeminorm_nonneg B X)

/-- On a graph-bounded subset `ℬ ⊆ D`, the set `{|⟪X ξ | η⟫| : ξ, η ∈ ℬ}` is bounded above. -/
theorem bddAbove_image2_weakOp {B : Set D} (hB : IsGraphBounded B) (X : LDH D) :
    BddAbove (Set.image2 (fun ξ η : D ↦ ‖⟪X ξ, (η : H)⟫_ℂ‖) B B) := by
  rcases hB.1 with ⟨M₁, hM₁⟩
  rcases hB.2 X with ⟨M₂, hM₂⟩
  refine ⟨max M₂ 0 * max M₁ 0, ?_⟩
  rintro r ⟨ξ, hξ, η, hη, rfl⟩
  have h1 : ‖(η : H)‖ ≤ max M₁ 0 := (hM₁ ⟨η, hη, rfl⟩).trans (le_max_left _ _)
  have h2 : ‖X ξ‖ ≤ max M₂ 0 := (hM₂ ⟨ξ, hξ, rfl⟩).trans (le_max_left _ _)
  calc
    ‖⟪X ξ, (η : H)⟫_ℂ‖ ≤ ‖X ξ‖ * ‖(η : H)‖ := norm_inner_le_norm _ _
    _ ≤ max M₂ 0 * max M₁ 0 := mul_le_mul h2 h1 (norm_nonneg _) (le_max_right _ _)

private theorem sSup_image_mul_nonneg {α : Type*} (s : Set α) (f : α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : BddAbove (f '' s)) :
    sSup ((fun x ↦ c * f x) '' s) = c * sSup (f '' s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · apply le_antisymm
    · apply csSup_le (hs.image _)
      rintro r ⟨x, hx, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hf ⟨x, hx, rfl⟩) hc
    · rcases eq_or_lt_of_le hc with rfl | hcpos
      · rw [zero_mul]
        apply Real.sSup_nonneg
        rintro r ⟨_, _, rfl⟩
        simp
      · rw [← le_div_iff₀' hcpos]
        apply csSup_le (hs.image _)
        rintro r ⟨x, hx, rfl⟩
        rw [le_div_iff₀' hcpos]
        have hbdd : BddAbove ((fun x ↦ c * f x) '' s) := by
          rcases hf with ⟨M, hM⟩
          refine ⟨c * M, ?_⟩
          rintro y ⟨z, hz, rfl⟩
          exact mul_le_mul_of_nonneg_left (hM ⟨z, hz, rfl⟩) hc
        exact le_csSup hbdd ⟨x, hx, rfl⟩

private theorem sSup_image2_mul_nonneg {α : Type*} (s : Set α) (f : α → α → ℝ) {c : ℝ}
    (hc : 0 ≤ c) (hf : BddAbove (Set.image2 f s s)) :
    sSup (Set.image2 (fun x y ↦ c * f x y) s s) = c * sSup (Set.image2 f s s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · apply le_antisymm
    · apply csSup_le (hs.image2 hs)
      rintro r ⟨x, hx, y, hy, rfl⟩
      exact mul_le_mul_of_nonneg_left (le_csSup hf ⟨x, hx, y, hy, rfl⟩) hc
    · rcases eq_or_lt_of_le hc with rfl | hcpos
      · rw [zero_mul]
        apply Real.sSup_nonneg
        rintro r ⟨_, _, _, _, rfl⟩
        simp
      · rw [← le_div_iff₀' hcpos]
        apply csSup_le (hs.image2 hs)
        rintro r ⟨x, hx, y, hy, rfl⟩
        rw [le_div_iff₀' hcpos]
        have hbdd : BddAbove (Set.image2 (fun x y ↦ c * f x y) s s) := by
          rcases hf with ⟨M, hM⟩
          refine ⟨c * M, ?_⟩
          rintro z ⟨u, hu, v, hv, rfl⟩
          exact mul_le_mul_of_nonneg_left (hM ⟨u, hu, v, hv, rfl⟩) hc
        exact le_csSup hbdd ⟨x, hx, y, hy, rfl⟩

/-- The uniform weak seminorm family `p_ℬ(X)` for `tt_u` (`main.tex:307`). -/
noncomputable def unifWeakOpSeminormFamily (D : Submodule ℂ H) :
    SeminormFamily ℂ (LDH D) {B : Set D // IsGraphBounded B} := fun B ↦
  { toFun := fun X ↦ unifWeakOpSeminorm B.1 X
    map_zero' := by
      apply le_antisymm
      · rw [unifWeakOpSeminorm_def]
        rcases B.1.eq_empty_or_nonempty with hB | hB
        · simp [hB]
        · apply csSup_le (hB.image2 hB)
          rintro r ⟨ξ, _, η, _, rfl⟩
          simp
      · exact unifWeakOpSeminorm_nonneg B.1 0
    add_le' := fun X Y ↦ by
      rw [unifWeakOpSeminorm_def]
      rcases B.1.eq_empty_or_nonempty with hB | hB
      · simp [hB, unifWeakOpSeminorm_def]
      · apply csSup_le (hB.image2 hB)
        rintro r ⟨ξ, hξ, η, hη, rfl⟩
        calc
          ‖⟪(X + Y) ξ, (η : H)⟫_ℂ‖
              = ‖⟪X ξ, (η : H)⟫_ℂ + ⟪Y ξ, (η : H)⟫_ℂ‖ := by simp [inner_add_left]
          _ ≤ ‖⟪X ξ, (η : H)⟫_ℂ‖ + ‖⟪Y ξ, (η : H)⟫_ℂ‖ := norm_add_le _ _
          _ ≤ unifWeakOpSeminorm B.1 X + unifWeakOpSeminorm B.1 Y := by
                rw [unifWeakOpSeminorm_def, unifWeakOpSeminorm_def]
                exact add_le_add
                  (le_csSup (bddAbove_image2_weakOp B.2 X) ⟨ξ, hξ, η, hη, rfl⟩)
                  (le_csSup (bddAbove_image2_weakOp B.2 Y) ⟨ξ, hξ, η, hη, rfl⟩)
    neg' := fun X ↦ by
      simp [unifWeakOpSeminorm_def]
    smul' := fun c X ↦ by
      rw [unifWeakOpSeminorm_def, unifWeakOpSeminorm_def]
      have heq : Set.image2 (fun ξ η : D ↦ ‖⟪(c • X) ξ, (η : H)⟫_ℂ‖) B.1 B.1 =
          Set.image2 (fun ξ η : D ↦ ‖c‖ * ‖⟪X ξ, (η : H)⟫_ℂ‖) B.1 B.1 := by
        ext r
        simp [inner_smul_left]
      rw [heq]
      exact sSup_image2_mul_nonneg B.1 (fun ξ η ↦ ‖⟪X ξ, (η : H)⟫_ℂ‖) (norm_nonneg c)
        (bddAbove_image2_weakOp B.2 X) }

@[simp]
theorem unifWeakOpSeminormFamily_apply (B : {B : Set D // IsGraphBounded B}) (X : LDH D) :
    unifWeakOpSeminormFamily D B X = unifWeakOpSeminorm B.1 X := by rfl

/-- The uniform strong seminorm family `p^ℬ(X)` for `tt^u` (`main.tex:309`). -/
noncomputable def unifStrongOpSeminormFamily (D : Submodule ℂ H) :
    SeminormFamily ℂ (LDH D) {B : Set D // IsGraphBounded B} := fun B ↦
  { toFun := fun X ↦ unifStrongOpSeminorm B.1 X
    map_zero' := by
      apply le_antisymm
      · rw [unifStrongOpSeminorm_def]
        rcases B.1.eq_empty_or_nonempty with hB | hB
        · simp [hB]
        · apply csSup_le (hB.image _)
          rintro r ⟨ξ, _, rfl⟩
          simp
      · exact unifStrongOpSeminorm_nonneg B.1 0
    add_le' := fun X Y ↦ by
      rw [unifStrongOpSeminorm_def]
      rcases B.1.eq_empty_or_nonempty with hB | hB
      · simp [hB, unifStrongOpSeminorm_def]
      · apply csSup_le (hB.image _)
        rintro r ⟨ξ, hξ, rfl⟩
        calc
          ‖(X + Y) ξ‖ ≤ ‖X ξ‖ + ‖Y ξ‖ := norm_add_le _ _
          _ ≤ unifStrongOpSeminorm B.1 X + unifStrongOpSeminorm B.1 Y := by
                rw [unifStrongOpSeminorm_def, unifStrongOpSeminorm_def]
                exact add_le_add
                  (le_csSup (B.2.2 X) ⟨ξ, hξ, rfl⟩)
                  (le_csSup (B.2.2 Y) ⟨ξ, hξ, rfl⟩)
    neg' := fun X ↦ by
      simp [unifStrongOpSeminorm_def]
    smul' := fun c X ↦ by
      rw [unifStrongOpSeminorm_def, unifStrongOpSeminorm_def]
      have heq : Set.image (fun ξ : D ↦ ‖(c • X) ξ‖) B.1 =
          Set.image (fun ξ : D ↦ ‖c‖ * ‖X ξ‖) B.1 := by
        ext r
        simp [norm_smul]
      rw [heq]
      exact sSup_image_mul_nonneg B.1 (fun ξ ↦ ‖X ξ‖) (norm_nonneg c) (B.2.2 X) }

@[simp]
theorem unifStrongOpSeminormFamily_apply (B : {B : Set D // IsGraphBounded B}) (X : LDH D) :
    unifStrongOpSeminormFamily D B X = unifStrongOpSeminorm B.1 X := by rfl

/-- The uniform strong\* seminorm family `p^ℬ_*(X)` for `tt^u_*` (`main.tex:311`). -/
noncomputable def unifStrongStarOpSeminormFamily (D : Submodule ℂ H) :
    SeminormFamily ℂ (LDH D) {B : Set D // IsGraphBounded B} := fun B ↦
  { toFun := fun X ↦ unifStrongStarOpSeminorm B.1 X
    map_zero' := by
      rw [unifStrongStarOpSeminorm_def, star_zero]
      have h0 : unifStrongOpSeminorm B.1 0 = 0 :=
        map_zero (unifStrongOpSeminormFamily D B)
      simp [h0]
    add_le' := fun X Y ↦ by
      rw [unifStrongStarOpSeminorm_def, star_add]
      have h1 : unifStrongOpSeminorm B.1 (X + Y) ≤
          unifStrongOpSeminorm B.1 X + unifStrongOpSeminorm B.1 Y :=
        map_add_le_add (unifStrongOpSeminormFamily D B) X Y
      have h2 : unifStrongOpSeminorm B.1 (star X + star Y) ≤
          unifStrongOpSeminorm B.1 (star X) + unifStrongOpSeminorm B.1 (star Y) :=
        map_add_le_add (unifStrongOpSeminormFamily D B) (star X) (star Y)
      rw [unifStrongStarOpSeminorm_def, unifStrongStarOpSeminorm_def]
      exact max_le
        (h1.trans (add_le_add (le_max_left _ _) (le_max_left _ _)))
        (h2.trans (add_le_add (le_max_right _ _) (le_max_right _ _)))
    neg' := fun X ↦ by
      rw [unifStrongStarOpSeminorm_def, unifStrongStarOpSeminorm_def, star_neg]
      have h1 : unifStrongOpSeminorm B.1 (-X) = unifStrongOpSeminorm B.1 X :=
        map_neg_eq_map (unifStrongOpSeminormFamily D B) X
      have h2 : unifStrongOpSeminorm B.1 (-star X) = unifStrongOpSeminorm B.1 (star X) :=
        map_neg_eq_map (unifStrongOpSeminormFamily D B) (star X)
      rw [h1, h2]
    smul' := fun c X ↦ by
      rw [unifStrongStarOpSeminorm_def, unifStrongStarOpSeminorm_def, star_smul]
      have h1 : unifStrongOpSeminorm B.1 (c • X) = ‖c‖ * unifStrongOpSeminorm B.1 X :=
        map_smul_eq_mul (unifStrongOpSeminormFamily D B) c X
      have h2 : unifStrongOpSeminorm B.1 (star c • star X) =
          ‖c‖ * unifStrongOpSeminorm B.1 (star X) := by
        simpa [norm_star] using map_smul_eq_mul (unifStrongOpSeminormFamily D B) (star c) (star X)
      rw [h1, h2, ← mul_max_of_nonneg _ _ (norm_nonneg c)] }

@[simp]
theorem unifStrongStarOpSeminormFamily_apply (B : {B : Set D // IsGraphBounded B}) (X : LDH D) :
    unifStrongStarOpSeminormFamily D B X = unifStrongStarOpSeminorm B.1 X := by rfl

/-- The weak operator topology `t_w` on `ℒ†(D, H)` (`main.tex:281-282`). -/
@[instance_reducible]
noncomputable def weakOpTopology (D : Submodule ℂ H) : TopologicalSpace (LDH D) :=
  (weakOpSeminormFamily D).moduleFilterBasis.topology

/-- The strong operator topology `t_s` on `ℒ†(D, H)` (`main.tex:284-285`). -/
@[instance_reducible]
noncomputable def strongOpTopology (D : Submodule ℂ H) : TopologicalSpace (LDH D) :=
  (strongOpSeminormFamily D).moduleFilterBasis.topology

/-- The strong\* operator topology `t_{s*}` on `ℒ†(D, H)` (`main.tex:288-289`). -/
@[instance_reducible]
noncomputable def strongStarOpTopology (D : Submodule ℂ H) : TopologicalSpace (LDH D) :=
  (strongStarOpSeminormFamily D).moduleFilterBasis.topology

/-- The uniform weak operator topology `tt_u` on `ℒ†(D, H)` (`main.tex:307`). -/
@[instance_reducible]
noncomputable def unifWeakOpTopology (D : Submodule ℂ H) : TopologicalSpace (LDH D) :=
  (unifWeakOpSeminormFamily D).moduleFilterBasis.topology

/-- The uniform strong operator topology `tt^u` on `ℒ†(D, H)` (`main.tex:309`). -/
@[instance_reducible]
noncomputable def unifStrongOpTopology (D : Submodule ℂ H) : TopologicalSpace (LDH D) :=
  (unifStrongOpSeminormFamily D).moduleFilterBasis.topology

/-- The uniform strong\* operator topology `tt^u_*` on `ℒ†(D, H)` (`main.tex:311`). -/
@[instance_reducible]
noncomputable def unifStrongStarOpTopology (D : Submodule ℂ H) : TopologicalSpace (LDH D) :=
  (unifStrongStarOpSeminormFamily D).moduleFilterBasis.topology

/-- `weakOpTopology D` is generated by `weakOpSeminormFamily D`. -/
theorem withSeminorms_weakOpTopology (D : Submodule ℂ H) :
    @WithSeminorms ℂ (LDH D) (D × D) _ _ _ (weakOpSeminormFamily D) (weakOpTopology D) := by
  let _ : TopologicalSpace (LDH D) := weakOpTopology D
  exact ⟨rfl⟩

/-- `strongOpTopology D` is generated by `strongOpSeminormFamily D`. -/
theorem withSeminorms_strongOpTopology (D : Submodule ℂ H) :
    @WithSeminorms ℂ (LDH D) D _ _ _ (strongOpSeminormFamily D) (strongOpTopology D) := by
  let _ : TopologicalSpace (LDH D) := strongOpTopology D
  exact ⟨rfl⟩

/-- `strongStarOpTopology D` is generated by `strongStarOpSeminormFamily D`. -/
theorem withSeminorms_strongStarOpTopology (D : Submodule ℂ H) :
    @WithSeminorms ℂ (LDH D) D _ _ _ (strongStarOpSeminormFamily D) (strongStarOpTopology D) := by
  let _ : TopologicalSpace (LDH D) := strongStarOpTopology D
  exact ⟨rfl⟩

/-- `unifWeakOpTopology D` is generated by `unifWeakOpSeminormFamily D`. -/
theorem withSeminorms_unifWeakOpTopology (D : Submodule ℂ H) :
    @WithSeminorms ℂ (LDH D) {B : Set D // IsGraphBounded B} _ _ _
      (unifWeakOpSeminormFamily D) (unifWeakOpTopology D) := by
  let _ : TopologicalSpace (LDH D) := unifWeakOpTopology D
  exact ⟨rfl⟩

/-- `unifStrongOpTopology D` is generated by `unifStrongOpSeminormFamily D`. -/
theorem withSeminorms_unifStrongOpTopology (D : Submodule ℂ H) :
    @WithSeminorms ℂ (LDH D) {B : Set D // IsGraphBounded B} _ _ _
      (unifStrongOpSeminormFamily D) (unifStrongOpTopology D) := by
  let _ : TopologicalSpace (LDH D) := unifStrongOpTopology D
  exact ⟨rfl⟩

/-- `unifStrongStarOpTopology D` is generated by `unifStrongStarOpSeminormFamily D`. -/
theorem withSeminorms_unifStrongStarOpTopology (D : Submodule ℂ H) :
    @WithSeminorms ℂ (LDH D) {B : Set D // IsGraphBounded B} _ _ _
      (unifStrongStarOpSeminormFamily D) (unifStrongStarOpTopology D) := by
  let _ : TopologicalSpace (LDH D) := unifStrongStarOpTopology D
  exact ⟨rfl⟩

/-- Uniform seminorm inequality (`main.tex:314`): `p_ℬ(X) ≤ γ_ℬ p^ℬ(X)` where
`γ_ℬ = sup_{ξ ∈ ℬ} ‖ξ‖`. -/
theorem unifWeakOpSeminorm_le_mul_unifStrong {B : Set D} (hB : IsGraphBounded B) (X : LDH D) :
    unifWeakOpSeminorm B X ≤
      sSup (Set.image (fun ξ : D ↦ ‖(ξ : H)‖) B) * unifStrongOpSeminorm B X := by
  rw [unifWeakOpSeminorm_def]
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp [unifStrongOpSeminorm_def]
  · apply csSup_le (hBne.image2 hBne)
    rintro r ⟨ξ, hξ, η, hη, rfl⟩
    calc
      ‖⟪X ξ, (η : H)⟫_ℂ‖ ≤ ‖X ξ‖ * ‖(η : H)‖ := norm_inner_le_norm _ _
      _ = ‖(η : H)‖ * ‖X ξ‖ := mul_comm _ _
      _ ≤ sSup (Set.image (fun ζ : D ↦ ‖(ζ : H)‖) B) * unifStrongOpSeminorm B X := by
        rw [unifStrongOpSeminorm_def]
        exact mul_le_mul
          (le_csSup hB.1 ⟨η, hη, rfl⟩)
          (le_csSup (hB.2 X) ⟨ξ, hξ, rfl⟩)
          (norm_nonneg _)
          (Real.sSup_nonneg (fun y hy ↦ by
            rcases hy with ⟨ζ, _, rfl⟩
            exact norm_nonneg _))

/-- Uniform seminorm inequality (`main.tex:314`): `p^ℬ(X) ≤ p^ℬ_*(X)`. -/
theorem unifStrongOpSeminorm_le_unifStrongStar (B : Set D) (X : LDH D) :
    unifStrongOpSeminorm B X ≤ unifStrongStarOpSeminorm B X := by
  rw [unifStrongStarOpSeminorm_def]
  exact le_max_left _ _

/-- Uniform seminorm inequality (`main.tex:314`): `p_ℬ(X) ≤ γ_ℬ p^ℬ_*(X)`. -/
theorem unifWeakOpSeminorm_le_mul_unifStrongStar {B : Set D} (hB : IsGraphBounded B) (X : LDH D) :
    unifWeakOpSeminorm B X ≤
      sSup (Set.image (fun ξ : D ↦ ‖(ξ : H)‖) B) * unifStrongStarOpSeminorm B X := by
  have hγ : 0 ≤ sSup (Set.image (fun ξ : D ↦ ‖(ξ : H)‖) B) := by
    apply Real.sSup_nonneg
    rintro y ⟨ζ, _, rfl⟩
    exact norm_nonneg _
  exact (unifWeakOpSeminorm_le_mul_unifStrong hB X).trans
    (mul_le_mul_of_nonneg_left (unifStrongOpSeminorm_le_unifStrongStar B X) hγ)

/-- Uniform quadratic identity (`main.tex:316`): whenever `Z = X† □ X` is well-defined,
`p_ℬ(Z) = p^ℬ(X)²` for every graph-bounded `ℬ ⊆ D`. -/
theorem unifWeakOpSeminorm_star_weakMul_self {B : Set D} (hB : IsGraphBounded B)
    {X Z : LDH D} (hZ : WeakOpMul (star X) X Z) :
    unifWeakOpSeminorm B Z = (unifStrongOpSeminorm B X) ^ 2 := by
  rcases B.eq_empty_or_nonempty with rfl | hBne
  · simp [unifWeakOpSeminorm_def, unifStrongOpSeminorm_def]
  · apply le_antisymm
    · rw [unifWeakOpSeminorm_def]
      apply csSup_le (hBne.image2 hBne)
      rintro r ⟨ξ, hξ, η, hη, rfl⟩
      dsimp only
      have hinner : ⟪Z ξ, (η : H)⟫_ℂ = ⟪X ξ, X η⟫_ℂ := hZ ξ η
      rw [hinner, sq]
      calc
        ‖⟪X ξ, X η⟫_ℂ‖ ≤ ‖X ξ‖ * ‖X η‖ := norm_inner_le_norm _ _
        _ ≤ unifStrongOpSeminorm B X * unifStrongOpSeminorm B X := by
          have hnn := unifStrongOpSeminorm_nonneg B X
          rw [unifStrongOpSeminorm_def] at hnn ⊢
          exact mul_le_mul
            (le_csSup (hB.2 X) ⟨ξ, hξ, rfl⟩)
            (le_csSup (hB.2 X) ⟨η, hη, rfl⟩)
            (norm_nonneg _) hnn
    · have hsqrt : unifStrongOpSeminorm B X ≤ Real.sqrt (unifWeakOpSeminorm B Z) := by
        rw [unifStrongOpSeminorm_def]
        apply csSup_le (hBne.image _)
        rintro r ⟨ξ, hξ, rfl⟩
        apply Real.le_sqrt_of_sq_le
        have hsq : ‖X ξ‖ ^ 2 = ‖⟪Z ξ, (ξ : H)⟫_ℂ‖ := by
          rw [hZ ξ ξ]
          change ‖X ξ‖ ^ 2 = ‖⟪X ξ, X ξ⟫_ℂ‖
          rw [inner_self_eq_norm_sq_to_K]
          simp
        rw [hsq, unifWeakOpSeminorm_def]
        exact le_csSup (bddAbove_image2_weakOp hB Z) ⟨ξ, hξ, ξ, hξ, rfl⟩
      calc
        (unifStrongOpSeminorm B X) ^ 2
            ≤ (Real.sqrt (unifWeakOpSeminorm B Z)) ^ 2 := by
              nlinarith [unifStrongOpSeminorm_nonneg B X,
                Real.sqrt_nonneg (unifWeakOpSeminorm B Z)]
        _ = unifWeakOpSeminorm B Z := Real.sq_sqrt (unifWeakOpSeminorm_nonneg B Z)

/-- Topology comparison (`main.tex:313`): `tt^u_*` is finer than `tt^u` (`tt^u ⪯ tt^u_*`). -/
theorem unifStrongStarOpTopology_le_unifStrongOpTopology (D : Submodule ℂ H) :
    unifStrongStarOpTopology D ≤ unifStrongOpTopology D := by
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_unifStrongStarOpTopology D)
    (withSeminorms_unifStrongOpTopology D)
    (LinearMap.id (R := ℂ) (M := LDH D)) ?_
  refine Seminorm.IsBounded.of_real fun B ↦ ⟨{B}, 1, fun X ↦ ?_⟩
  simpa using unifStrongOpSeminorm_le_unifStrongStar B.1 X

/-- Topology comparison (`main.tex:313`): `tt^u` is finer than `tt_u` (`tt_u ⪯ tt^u`). -/
theorem unifStrongOpTopology_le_unifWeakOpTopology (D : Submodule ℂ H) :
    unifStrongOpTopology D ≤ unifWeakOpTopology D := by
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_unifStrongOpTopology D)
    (withSeminorms_unifWeakOpTopology D)
    (LinearMap.id (R := ℂ) (M := LDH D)) ?_
  refine Seminorm.IsBounded.of_real fun B ↦
    ⟨{B}, sSup (Set.image (fun ξ : D ↦ ‖(ξ : H)‖) B.1), fun X ↦ ?_⟩
  simpa using unifWeakOpSeminorm_le_mul_unifStrong B.2 X

/-- Topology comparison (`main.tex:313`): `tt^u_*` is finer than `tt_u` (`tt_u ⪯ tt^u_*`). -/
theorem unifStrongStarOpTopology_le_unifWeakOpTopology (D : Submodule ℂ H) :
    unifStrongStarOpTopology D ≤ unifWeakOpTopology D :=
  (unifStrongStarOpTopology_le_unifStrongOpTopology D).trans
    (unifStrongOpTopology_le_unifWeakOpTopology D)

/-- Topology comparison: `t_{s*}` is finer than `t_s` (`t_s ⪯ t_{s*}`). -/
theorem strongStarOpTopology_le_strongOpTopology (D : Submodule ℂ H) :
    strongStarOpTopology D ≤ strongOpTopology D := by
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_strongStarOpTopology D)
    (withSeminorms_strongOpTopology D)
    (LinearMap.id (R := ℂ) (M := LDH D)) ?_
  refine Seminorm.IsBounded.of_real fun ξ ↦ ⟨{ξ}, 1, fun X ↦ ?_⟩
  simp

/-- Topology comparison: `t_s` is finer than `t_w` (`t_w ⪯ t_s`). -/
theorem strongOpTopology_le_weakOpTopology (D : Submodule ℂ H) :
    strongOpTopology D ≤ weakOpTopology D := by
  rw [← continuous_id_iff_le]
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_strongOpTopology D)
    (withSeminorms_weakOpTopology D)
    (LinearMap.id (R := ℂ) (M := LDH D)) ?_
  refine Seminorm.IsBounded.of_real fun p ↦ ⟨{p.1}, ‖(p.2 : H)‖, fun X ↦ ?_⟩
  simpa [mul_comm] using norm_inner_le_norm (X p.1) (p.2 : H)

end LDH

/-! ## Section 2.4: Partial *-Algebra Properties of Weak Multiplication `◇` -/

section WeakMultiplication

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-- Left additivity of the weak multiplication `◇` (`main.tex:436-437`):
`(a₁ + a₂) ◇ b = a₁ ◇ b + a₂ ◇ b`. -/
theorem isWeakMul_add_left [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {a₁ a₂ b c₁ c₂ : A} (h₁ : IsWeakMul (A₀ := A₀) M a₁ b c₁)
    (h₂ : IsWeakMul (A₀ := A₀) M a₂ b c₂) :
    IsWeakMul (A₀ := A₀) M (a₁ + a₂) b (c₁ + c₂) := by
  intro φ hφ x y
  rw [star_add, qrmul_add_left, map_add, qrmul_add_left, map_add, LinearMap.add_apply,
    h₁ φ hφ x y, h₂ φ hφ x y]

/-- Right additivity of the weak multiplication `◇` (`main.tex:436-437`):
`a ◇ (b₁ + b₂) = a ◇ b₁ + a ◇ b₂`. -/
theorem isWeakMul_add_right [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {a b₁ b₂ c₁ c₂ : A} (h₁ : IsWeakMul (A₀ := A₀) M a b₁ c₁)
    (h₂ : IsWeakMul (A₀ := A₀) M a b₂ c₂) :
    IsWeakMul (A₀ := A₀) M a (b₁ + b₂) (c₁ + c₂) := by
  intro φ hφ x y
  rw [qrmul_add_left, map_add, LinearMap.add_apply, qrmul_add_left, map_add, LinearMap.add_apply,
    h₁ φ hφ x y, h₂ φ hφ x y]

/-- Left scalar compatibility of the weak multiplication `◇` (`main.tex:436-437`):
`(c • a) ◇ b = c • (a ◇ b)`. -/
theorem isWeakMul_smul_left [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {a b c : A} (μ : ℂ) (h : IsWeakMul (A₀ := A₀) M a b c) :
    IsWeakMul (A₀ := A₀) M (μ • a) b (μ • c) := by
  intro φ hφ x y
  rw [star_smul, qrmul_smul_left, sesquilinear_smul_right, Complex.star_def,
    RingHomCompTriple.comp_apply, RingHom.id_apply, h φ hφ x y, qrmul_smul_left, map_smul,
    LinearMap.smul_apply, smul_eq_mul]

/-- Right scalar compatibility of the weak multiplication `◇` (`main.tex:436-437`):
`a ◇ (c • b) = c • (a ◇ b)`. -/
theorem isWeakMul_smul_right [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    {a b c : A} (μ : ℂ) (h : IsWeakMul (A₀ := A₀) M a b c) :
    IsWeakMul (A₀ := A₀) M a (μ • b) (μ • c) := by
  intro φ hφ x y
  rw [qrmul_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul, h φ hφ x y,
    qrmul_smul_left, map_smul, LinearMap.smul_apply, smul_eq_mul]

/-- Involution anti-multiplicativity of the weak multiplication `◇` (`main.tex:436-437`):
for `ℳ ⊆ 𝒬_{A₀}(A)`, `c = a ◇ b` implies `c* = b* ◇ a*`. -/
theorem isWeakMul_star [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) {a b c : A} (h : IsWeakMul (A₀ := A₀) M a b c) :
    IsWeakMul (A₀ := A₀) M (star b) (star a) (star c) := by
  intro φ hφ x y
  have hφQA := hM hφ
  rw [star_star, QA_conj_symm hφQA (qrmul b y) (qrmul (star a) x), h φ hφ y x,
    ← QA_conj_symm hφQA (qrmul c y) (x : A)]
  have hinv := hφQA.2 (star c) x y
  rw [star_star] at hinv
  exact hinv.symm

/-- For `ℳ ⊆ 𝒬_{A₀}(A)`, `x ∈ A₀`, and `a ∈ A`, the left module product `x a` is the weak
product `x ◇ a` (`main.tex:436-437`). -/
theorem isWeakMul_qlmul [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) (x : A₀) (a : A) :
    IsWeakMul (A₀ := A₀) M (x : A) a (qlmul x a) := by
  have h := isWeakMul_star hM (isWeakMul_qrmul hM (star a) (subStar x))
  simpa [star_qrmul] using h

end WeakMultiplication

end Papers.arxiv_2304_05725
