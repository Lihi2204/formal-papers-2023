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

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Papers.arxiv_2304_05725.OperatorSpaces

/-!
# Section 2: Strong\* Operator Completeness and Quasi \*-Algebra Structure

This module completes Section 2 (`Sect_Prelim`, `main.tex:255-293`) of Bellomonte and Trapani
(`arXiv:2304.05725`):
- Canonical `Ring`, `StarRing`, `Algebra ℂ`, and `StarModule ℂ` structures on the maximal
  O\*-algebra `ℒ†(D)` (`LDH.LD.instRing`, `LDH.LD.instStarRing`, `LDH.LD.instAlgebra`,
  `LDH.LD.instStarModule`);
- The canonical `t_{s*}`-uniformity `strongStarOpUniformSpace` on `ℒ†(D, H)`, Hausdorffness
  (`t2Space_strongStarOp`), and `t_{s*}`-completeness (`completeSpace_strongStarOp`);
- Continuity of involution (`continuous_star_strongStarOp`), right/left module multiplications by
  elements of `ℒ†(D)_b` (`continuous_qrmulOp_left_strongStarOp`,
  `continuous_qlmulOp_right_strongStarOp`), and `t_{s*}`-density of `ℒ†(D)_b` in `ℒ†(D, H)`
  (`dense_LDb_strongStarOp`) via finite-rank approximations;
- The main Section 2 theorem (`main.tex:292-293`): for any dense domain `D ≤ H` in a Hilbert
  space `H`, `(ℒ†(D, H)[t_{s*}], ℒ†(D)_b)` is a complete locally convex quasi \*-algebra
  (`LDH.isLocallyConvexQuasiStarAlgebra_strongStarOp`).

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder Topology Uniformity NNReal InnerProductSpace

universe v

namespace LDH

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

/-! ## Section 2.1: Canonical `StarRing` and `Algebra ℂ` on `ℒ†(D)` -/

namespace LD

/-- The unital associative ring structure on `ℒ†(D)` given by composition `LD.mul` and identity
`LD.one` (`main.tex:260`). -/
scoped instance instRing : Ring (LD D) :=
  { (inferInstance : AddCommGroup (LD D)) with
    mul := mul
    one := one
    left_distrib := mul_add
    right_distrib := add_mul
    zero_mul := zero_mul
    mul_zero := mul_zero
    mul_assoc := mul_assoc
    one_mul := one_mul
    mul_one := mul_one }

/-- The \*-ring structure on `ℒ†(D)` with involution `LD.star` (`main.tex:258, 260`). -/
scoped instance instStarRing : StarRing (LD D) where
  star := star
  star_involutive := star_involutive
  star_mul := star_mul
  star_add := star_add

theorem mul_def (X Y : LD D) : X * Y = mul X Y := rfl

theorem one_def : (1 : LD D) = one := rfl

theorem star_def (X : LD D) : Star.star X = star X := rfl

/-- The `ℂ`-algebra structure on `ℒ†(D)` (`main.tex:260`). -/
scoped instance instAlgebra : Algebra ℂ (LD D) where
  smul := (· • ·)
  algebraMap :=
    { toFun := fun c ↦ c • (one (D := D))
      map_one' := one_smul ℂ (one (D := D))
      map_mul' := fun c₁ c₂ ↦ by
        change (c₁ * c₂) • (one (D := D)) = (c₁ • (one (D := D))) * (c₂ • (one (D := D)))
        rw [mul_def, smul_mul, mul_smul, one_mul, smul_smul]
      map_zero' := zero_smul ℂ (one (D := D))
      map_add' := fun c₁ c₂ ↦ add_smul c₁ c₂ (one (D := D)) }
  commutes' c X := by
    change (c • (one (D := D))) * X = X * (c • (one (D := D)))
    rw [mul_def, mul_def, smul_mul, mul_smul, one_mul, mul_one]
  smul_def' c X := by
    change c • X = (c • (one (D := D))) * X
    rw [mul_def, smul_mul, one_mul]

/-- Compatibility of the `ℂ`-module scalar multiplication and involution on `ℒ†(D)`. -/
scoped instance instStarModule : StarModule ℂ (LD D) where
  star_smul := star_smul

theorem algebraMap_apply (c : ℂ) : algebraMap ℂ (LD D) c = c • (one (D := D)) := rfl

end LD

/-! ## Section 2.3: Completeness and Locally Convex Quasi *-Algebra `(ℒ†(D, H)[t_{s*}], ℒ†(D)_b)` -/

/-- Canonical uniform space induced by `strongStarOpTopology D`. -/
@[instance_reducible]
noncomputable def strongStarOpUniformSpace (D : Submodule ℂ H) : UniformSpace (LDH D) :=
  @IsTopologicalAddGroup.rightUniformSpace (LDH D) _ (strongStarOpTopology D)
    (let _ := strongStarOpTopology D
     (withSeminorms_strongStarOpTopology D).isTopologicalAddGroup)

@[simp]
theorem strongStarOpUniformSpace_toTopologicalSpace (D : Submodule ℂ H) :
    (strongStarOpUniformSpace D).toTopologicalSpace = strongStarOpTopology D := by rfl

/-- The strong\* operator topology `t_{s*}` on `ℒ†(D, H)` is Hausdorff. -/
theorem t2Space_strongStarOp (D : Submodule ℂ H) :
    @T2Space (LDH D) (strongStarOpTopology D) := by
  let _ : TopologicalSpace (LDH D) := strongStarOpTopology D
  have hW := withSeminorms_strongStarOpTopology D
  have _ : IsTopologicalAddGroup (LDH D) := hW.isTopologicalAddGroup
  have _ : T1Space (LDH D) := hW.T1_of_separating fun X hX ↦ by
    by_contra hall
    push Not at hall
    apply hX
    apply LDH.ext <;> intro ξ
    · have h0 := hall ξ
      rw [strongStarOpSeminormFamily_apply, strongStarOpSeminorm_apply] at h0
      exact norm_eq_zero.mp (le_antisymm (h0 ▸ le_max_left _ _) (norm_nonneg _))
    · have h0 := hall ξ
      rw [strongStarOpSeminormFamily_apply, strongStarOpSeminorm_apply] at h0
      exact norm_eq_zero.mp (le_antisymm (h0 ▸ le_max_right _ _) (norm_nonneg _))
  infer_instance

/-- The involution `X ↦ X†` is `t_{s*}`-continuous on `ℒ†(D, H)`. -/
theorem continuous_star_strongStarOp (D : Submodule ℂ H) :
    @Continuous (LDH D) (LDH D) (strongStarOpTopology D) (strongStarOpTopology D)
      (star : LDH D → LDH D) := by
  let _ := strongStarOpTopology D
  have hW := withSeminorms_strongStarOpTopology D
  have _ : IsTopologicalAddGroup (LDH D) := hW.isTopologicalAddGroup
  refine continuous_of_continuousAt_zero (AddMonoidHom.mk' star star_add) ?_
  rw [ContinuousAt, map_zero, hW.tendsto_nhds _ 0]
  intro ξ ε hε
  have hmem : {X : LDH D | strongStarOpSeminorm ξ X < ε} ∈ 𝓝 (0 : LDH D) :=
    hW.hasBasis_zero_ball.mem_iff.mpr ⟨({ξ}, ε), hε, fun _ hX ↦ by simpa using hX⟩
  filter_upwards [hmem] with X hX
  rw [strongStarOpSeminormFamily_apply, sub_zero]
  change strongStarOpSeminorm ξ (star X) < ε
  rwa [strongStarOpSeminorm_apply, star_star, max_comm, ← strongStarOpSeminorm_apply]

/-- Right multiplication `X ↦ X · Y` by `Y ∈ ℒ†(D)_b` is `t_{s*}`-continuous on `ℒ†(D, H)`. -/
theorem continuous_qrmulOp_left_strongStarOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) :
    @Continuous (LDH D) (LDH D) (strongStarOpTopology D) (strongStarOpTopology D)
      (fun X : LDH D ↦ qrmulOp hD X Y) := by
  refine WithSeminorms.continuous_of_isBounded (withSeminorms_strongStarOpTopology D)
    (withSeminorms_strongStarOpTopology D)
    ({ toFun := fun X ↦ qrmulOp hD X Y
       map_add' := fun _ _ ↦ ext_of_dense hD fun ξ ↦ by simp [qrmulOp_apply]
       map_smul' := fun _ _ ↦ ext_of_dense hD fun ξ ↦ by simp [qrmulOp_apply] } :
      LDH D →ₗ[ℂ] LDH D) fun ξ ↦ ?_
  classical
  let η : D := ⟨Y.1 ξ, LDb.map_mem Y ξ⟩
  let S : Finset D := {η, ξ}
  let C : ℝ≥0 := ⟨max 1 (domainOpNorm (star Y.1)), le_trans zero_le_one (le_max_left _ _)⟩
  refine ⟨S, C, fun X ↦ ?_⟩
  let q := S.sup (strongStarOpSeminormFamily D)
  have hq : ∀ ζ ∈ S, strongStarOpSeminorm ζ X ≤ q X := fun ζ hζ ↦
    strongStarOpSeminormFamily_apply ζ X ▸
      (Finset.le_sup (f := strongStarOpSeminormFamily D) hζ) X
  simp only [Seminorm.comp_apply, strongStarOpSeminormFamily_apply]
  change strongStarOpSeminorm ξ (qrmulOp hD X Y) ≤ (C : ℝ) * q X
  rw [strongStarOpSeminorm_apply]
  refine max_le ?_ ?_
  · rw [qrmulOp_apply]
    have h1 : ‖X η‖ ≤ q X := by
      calc
        ‖X η‖ ≤ strongStarOpSeminorm η X := by
          rw [strongStarOpSeminorm_apply]
          exact le_max_left _ _
        _ ≤ q X := hq η (Finset.mem_insert_self _ _)
    have hC1 : (1 : ℝ) ≤ (C : ℝ) := le_max_left _ _
    nlinarith [apply_nonneg q X]
  · change ‖(qrmulOp hD X Y).adj ξ‖ ≤ (C : ℝ) * q X
    rw [qrmulOp_adj_apply]
    have hbound : ‖extendCLM hD (LDb.isBounded_star Y) (X.adj ξ)‖ ≤
        domainOpNorm (star Y.1) * ‖X.adj ξ‖ :=
      norm_extendCLM_apply_le hD (LDb.isBounded_star Y)
        (norm_apply_le_domainOpNorm (LDb.isBounded_star Y)) (X.adj ξ)
    have hX : ‖X.adj ξ‖ ≤ q X := by
      calc
        ‖X.adj ξ‖ ≤ strongStarOpSeminorm ξ X := by
          rw [strongStarOpSeminorm_apply]
          exact le_max_right _ _
        _ ≤ q X := hq ξ (Finset.mem_insert_of_mem (Finset.mem_singleton_self ξ))
    exact (hbound.trans (mul_le_mul_of_nonneg_left hX (domainOpNorm_nonneg _))).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (apply_nonneg q X))

private theorem qlmulOp_eq_star_qrmulOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) (X : LDH D) : qlmulOp hD Y X = star (qrmulOp hD (star X) (LDb.star Y)) :=
  ext_of_dense hD fun ξ ↦ by
    rw [qlmulOp_apply, star_apply, qrmulOp_adj_apply,
      extendCLM_congr hD (LDb.isBounded_star (LDb.star Y)) (LDb.isBounded Y)
        (by rw [LDb.coe_star, star_star])]
    rfl

/-- Left multiplication `X ↦ Y · X` by `Y ∈ ℒ†(D)_b` is `t_{s*}`-continuous on `ℒ†(D, H)`. -/
theorem continuous_qlmulOp_right_strongStarOp [CompleteSpace H] (hD : Dense (D : Set H))
    (Y : LDb D) :
    @Continuous (LDH D) (LDH D) (strongStarOpTopology D) (strongStarOpTopology D)
      (fun X : LDH D ↦ qlmulOp hD Y X) := by
  let _ := strongStarOpTopology D
  rw [show (fun X : LDH D ↦ qlmulOp hD Y X) = fun X ↦ star (qrmulOp hD (star X) (LDb.star Y))
    from funext (qlmulOp_eq_star_qrmulOp hD Y)]
  exact (continuous_star_strongStarOp D).comp
    ((continuous_qrmulOp_left_strongStarOp hD (LDb.star Y)).comp
      (continuous_star_strongStarOp D))

/-- Completeness of `ℒ†(D, H)[t_{s*}]` (`main.tex:292-293`). -/
theorem completeSpace_strongStarOp [CompleteSpace H] (D : Submodule ℂ H) :
    @CompleteSpace (LDH D) (strongStarOpUniformSpace D) := by
  let _ := strongStarOpUniformSpace D
  have hW := withSeminorms_strongStarOpTopology D
  have _ : IsTopologicalAddGroup (LDH D) := hW.isTopologicalAddGroup
  have _ : IsUniformAddGroup (LDH D) := isUniformAddGroup_of_addCommGroup
  have hunif : 𝓤 (LDH D) = Filter.comap (fun p : LDH D × LDH D ↦ p.2 - p.1) (𝓝 (0 : LDH D)) := by
    simpa [sub_eq_add_neg] using uniformity_eq_comap_nhds_zero' (LDH D)
  refine ⟨fun {f} hf ↦ ?_⟩
  have hcont_eval : ∀ ξ : D, Continuous (fun X : LDH D ↦ X ξ) := fun ξ ↦
    WithSeminorms.continuous_of_isBounded hW (norm_withSeminorms ℂ H)
      (⟨⟨fun X ↦ X ξ, fun _ _ ↦ rfl⟩, fun _ _ ↦ rfl⟩ : LDH D →ₗ[ℂ] H) fun _ ↦
      ⟨{ξ}, 1, fun X ↦ by simp [strongStarOpSeminorm_apply]⟩
  have hex_eval : ∀ ξ : D, ∃ v : H, Filter.Tendsto (fun X : LDH D ↦ X ξ) f (𝓝 v) := fun ξ ↦
    CompleteSpace.complete (hf.map (uniformContinuous_of_continuousAt_zero
      (AddMonoidHom.mk' (fun X : LDH D ↦ X ξ) (fun _ _ ↦ rfl)) (hcont_eval ξ).continuousAt))
  have hex_adj : ∀ ξ : D, ∃ v : H, Filter.Tendsto (fun X : LDH D ↦ X.adj ξ) f (𝓝 v) := fun ξ ↦
    CompleteSpace.complete (hf.map (uniformContinuous_of_continuousAt_zero
      (AddMonoidHom.mk' (fun X : LDH D ↦ X.adj ξ) (fun _ _ ↦ rfl))
      ((hcont_eval ξ).comp (continuous_star_strongStarOp D)).continuousAt))
  have hTlim := fun ξ ↦ Classical.choose_spec (hex_eval ξ)
  have hSlim := fun ξ ↦ Classical.choose_spec (hex_adj ξ)
  have : Filter.NeBot f := hf.1
  let mkLin : ∀ (ev : LDH D → D →ₗ[ℂ] H) (g : D → H),
      (∀ ξ, Filter.Tendsto (fun X ↦ ev X ξ) f (𝓝 (g ξ))) → D →ₗ[ℂ] H := fun ev g hg ↦
    { toFun := g
      map_add' := fun ξ η ↦ tendsto_nhds_unique (hg (ξ + η))
        (by simpa [map_add] using (hg ξ).add (hg η))
      map_smul' := fun c ξ ↦ tendsto_nhds_unique (hg (c • ξ))
        (by simpa [map_smul] using tendsto_const_nhds.smul (hg ξ)) }
  let X₀ : LDH D :=
    { toLinearMap := mkLin LDH.toLinearMap (fun ξ ↦ Classical.choose (hex_eval ξ)) hTlim
      adj := mkLin LDH.adj (fun ξ ↦ Classical.choose (hex_adj ξ)) hSlim
      inner_apply := fun ξ η ↦ tendsto_nhds_unique ((hTlim ξ).inner tendsto_const_nhds)
        ((funext fun X : LDH D ↦ X.inner_apply ξ η) ▸ (tendsto_const_nhds.inner (hSlim η))) }
  refine ⟨X₀, Filter.le_def.mpr fun V hV ↦ ?_⟩
  rcases (hW.hasBasis_ball (x := X₀)).mem_iff.mp hV with ⟨⟨s, r⟩, hr, hsub⟩
  have hmem_single : ∀ ξ ∈ s, {X : LDH D | strongStarOpSeminorm ξ (X - X₀) < r} ∈ f := by
    intro ξ _
    have hball0 : {Z : LDH D | strongStarOpSeminorm ξ Z < r / 2} ∈ 𝓝 (0 : LDH D) :=
      hW.hasBasis_zero_ball.mem_iff.mpr ⟨({ξ}, r / 2), half_pos hr, fun _ hZ ↦ by simpa using hZ⟩
    obtain ⟨U, hUf, hU⟩ := (cauchy_iff.mp hf).2 _ (hunif ▸ Filter.preimage_mem_comap hball0)
    refine Filter.mem_of_superset hUf fun X hXU ↦ lt_of_le_of_lt ?_ (half_lt_self hr)
    have hle1 : ‖(X - X₀) ξ‖ ≤ r / 2 := by
      have h0 := le_of_tendsto (((hTlim ξ).sub tendsto_const_nhds).norm)
        (Filter.mem_of_superset hUf fun Y hYU ↦ by
          change ‖Y ξ - X ξ‖ ≤ r / 2
          have hle_st : ‖(Y - X) ξ‖ ≤ strongStarOpSeminorm ξ (Y - X) := by
            rw [strongStarOpSeminorm_apply]
            exact le_max_left _ _
          exact hle_st.trans (hU (Set.mk_mem_prod hXU hYU)).le)
      rwa [norm_sub_rev] at h0
    have hle2 : ‖(X - X₀).adj ξ‖ ≤ r / 2 := by
      have h0 := le_of_tendsto (((hSlim ξ).sub tendsto_const_nhds).norm)
        (Filter.mem_of_superset hUf fun Y hYU ↦ by
          change ‖Y.adj ξ - X.adj ξ‖ ≤ r / 2
          have hle_st : ‖(Y - X).adj ξ‖ ≤ strongStarOpSeminorm ξ (Y - X) := by
            rw [strongStarOpSeminorm_apply]
            exact le_max_right _ _
          exact hle_st.trans (hU (Set.mk_mem_prod hXU hYU)).le)
      rwa [norm_sub_rev] at h0
    rw [strongStarOpSeminorm_apply]
    exact max_le hle1 hle2
  refine Filter.mem_of_superset ((Filter.biInter_finset_mem s).mpr hmem_single) fun X hX ↦ hsub ?_
  rw [Seminorm.mem_ball]
  exact Seminorm.finset_sup_apply_lt hr fun ξ hξs ↦ by simpa using Set.mem_iInter₂.mp hX ξ hξs

private noncomputable def restrictCLM [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H) :
    LDH D where
  toLinearMap := T.toLinearMap.comp D.subtype
  adj := (ContinuousLinearMap.adjoint T).toLinearMap.comp D.subtype
  inner_apply ξ η := (ContinuousLinearMap.adjoint_inner_right T (ξ : H) (η : H)).symm

private theorem restrictCLM_apply [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H) (ξ : D) :
    restrictCLM D T ξ = T (ξ : H) := by rfl

private theorem restrictCLM_adj_apply [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H)
    (ξ : D) :
    (restrictCLM D T).adj ξ = (ContinuousLinearMap.adjoint T) (ξ : H) := by rfl

private theorem restrictCLM_mem_LDb [CompleteSpace H] (D : Submodule ℂ H) (T : H →L[ℂ] H)
    (hT : ∀ ξ : D, T (ξ : H) ∈ D)
    (hTadj : ∀ η : D, (ContinuousLinearMap.adjoint T) (η : H) ∈ D) :
    restrictCLM D T ∈ LDb D :=
  mem_LDb_iff.mpr
    ⟨mem_LD_iff.mpr ⟨hT, hTadj⟩,
     ⟨‖T‖, norm_nonneg _, fun ξ ↦ T.le_opNorm (ξ : H)⟩,
     ⟨‖ContinuousLinearMap.adjoint T‖, norm_nonneg _,
       fun η ↦ (ContinuousLinearMap.adjoint T).le_opNorm (η : H)⟩⟩

private theorem approx_LDb_strongStarOp [CompleteSpace H] (hD : Dense (D : Set H))
    (X : LDH D) (F : Finset D) {ε : ℝ} (hε : 0 < ε) :
    ∃ Y ∈ LDb D, ∀ ξ ∈ F, strongStarOpSeminorm ξ (Y - X) < ε := by
  let V : Submodule ℂ H := Submodule.span ℂ ((Subtype.val : D → H) '' (F : Set D))
  have hVD : V ≤ D := Submodule.span_le.mpr fun _ ⟨ξ, _, hξ⟩ ↦ hξ ▸ ξ.2
  have hVfin : FiniteDimensional ℂ V :=
    FiniteDimensional.span_of_finite ℂ (F.finite_toSet.image Subtype.val)
  by_cases hn : Module.finrank ℂ V = 0
  · have hVbot : V = ⊥ := Submodule.finrank_eq_zero.mp hn
    refine ⟨0, (LDb D).zero_mem, fun ξ hξF ↦ ?_⟩
    have hξ0 : ξ = 0 := by
      ext
      have hmem : (ξ : H) ∈ V := Submodule.subset_span ⟨ξ, hξF, rfl⟩
      rwa [hVbot, Submodule.mem_bot] at hmem
    subst hξ0
    simpa [strongStarOpSeminorm_apply] using hε
  · have hn_pos : 0 < Module.finrank ℂ V := Nat.pos_of_ne_zero hn
    let n : ℕ := Module.finrank ℂ V
    let b : OrthonormalBasis (Fin n) ℂ V := stdOrthonormalBasis ℂ V
    let bD : Fin n → D := fun i ↦ ⟨(b i : H), hVD (b i).2⟩
    let P : H →L[ℂ] H := V.starProjection
    let R : ℝ := 1 + ∑ ξ ∈ F, ‖(ξ : H)‖
    have hR_ge : 1 ≤ R := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one hR_ge
    let δ : ℝ := ε / ((n : ℝ) * ((n : ℝ) + 2) * R)
    have hnR_pos : 0 < (n : ℝ) := Nat.cast_pos.mpr hn_pos
    have hden_pos : 0 < (n : ℝ) * ((n : ℝ) + 2) * R :=
      mul_pos (mul_pos hnR_pos (by linarith)) hR_pos
    have hδ_pos : 0 < δ := div_pos hε hden_pos
    have hu_ex : ∀ i : Fin n, ∃ u : D, ‖(u : H) - X (bD i)‖ < δ := fun i ↦ by
      rcases Metric.mem_closure_iff.mp (hD (X (bD i))) δ hδ_pos with ⟨u, huD, hdist⟩
      exact ⟨⟨u, huD⟩, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
    have hv_ex : ∀ i : Fin n,
        ∃ v' : D, ‖(v' : H) - (X.adj (bD i) - P (X.adj (bD i)))‖ < δ := fun i ↦ by
      rcases Metric.mem_closure_iff.mp (hD (X.adj (bD i) - P (X.adj (bD i)))) δ hδ_pos with
        ⟨v', hv'D, hdist⟩
      exact ⟨⟨v', hv'D⟩, by simpa [dist_eq_norm, norm_sub_rev] using hdist⟩
    let u : Fin n → D := fun i ↦ Classical.choose (hu_ex i)
    let v' : Fin n → D := fun i ↦ Classical.choose (hv_ex i)
    have hu_lt : ∀ i : Fin n, ‖(u i : H) - X (bD i)‖ < δ :=
      fun i ↦ Classical.choose_spec (hu_ex i)
    have hv'_lt : ∀ i : Fin n, ‖(v' i : H) - (X.adj (bD i) - P (X.adj (bD i)))‖ < δ :=
      fun i ↦ Classical.choose_spec (hv_ex i)
    let v : Fin n → H := fun i ↦ (v' i : H) - P (v' i : H)
    have hv_mem_D : ∀ i : Fin n, v i ∈ D := fun i ↦
      D.sub_mem (v' i).2 (hVD (V.starProjection_apply_mem (v' i : H)))
    have hv_orth : ∀ i : Fin n, v i ∈ Vᗮ := fun i ↦
      V.sub_starProjection_mem_orthogonal (v' i : H)
    let T : H →L[ℂ] H :=
      ∑ i : Fin n, InnerProductSpace.rankOne ℂ (u i : H) (b i : H) +
        ∑ j : Fin n, InnerProductSpace.rankOne ℂ (b j : H) (v j)
    have hT_mem : ∀ ξ : D, T (ξ : H) ∈ D := fun ξ ↦ by
      simp only [T, _root_.add_apply, _root_.sum_apply, InnerProductSpace.rankOne_apply]
      exact D.add_mem (D.sum_mem fun i _ ↦ D.smul_mem _ (u i).2)
        (D.sum_mem fun j _ ↦ D.smul_mem _ (hVD (b j).2))
    have hTadj_eq : ContinuousLinearMap.adjoint T =
        ∑ i : Fin n, InnerProductSpace.rankOne ℂ (b i : H) (u i : H) +
          ∑ j : Fin n, InnerProductSpace.rankOne ℂ (v j) (b j : H) := by
      simp only [T, map_add, map_sum, InnerProductSpace.adjoint_rankOne]
    have hTadj_mem : ∀ η : D, ContinuousLinearMap.adjoint T (η : H) ∈ D := fun η ↦ by
      rw [hTadj_eq]
      simp only [_root_.add_apply, _root_.sum_apply, InnerProductSpace.rankOne_apply]
      exact D.add_mem (D.sum_mem fun i _ ↦ D.smul_mem _ (hVD (b i).2))
        (D.sum_mem fun j _ ↦ D.smul_mem _ (hv_mem_D j))
    let Y : LDH D := restrictCLM D T
    refine ⟨Y, restrictCLM_mem_LDb D T hT_mem hTadj_mem, fun ξ hξF ↦ ?_⟩
    have hb_norm : ∀ i : Fin n, ‖(b i : H)‖ = 1 := fun i ↦ b.orthonormal.1 i
    have hb_inner : ∀ i k : Fin n, ⟪(b i : H), (b k : H)⟫_ℂ = if i = k then 1 else 0 :=
      fun i k ↦ orthonormal_iff_ite.mp b.orthonormal i k
    have hY_basis : ∀ k : Fin n, ‖(Y - X) (bD k)‖ < ((n : ℝ) + 2) * δ := fun k ↦ by
      have hTk : T (b k : H) = (u k : H) := by
        simp only [T, _root_.add_apply, _root_.sum_apply, InnerProductSpace.rankOne_apply]
        have h1 : ∑ i : Fin n, ⟪(b i : H), (b k : H)⟫_ℂ • (u i : H) = (u k : H) := by
          simp [hb_inner]
        have h2 : ∑ j : Fin n, ⟪v j, (b k : H)⟫_ℂ • (b j : H) = 0 := by
          refine Finset.sum_eq_zero fun j _ ↦ ?_
          rw [Submodule.inner_left_of_mem_orthogonal (b k).2 (hv_orth j), zero_smul]
        rw [h1, h2, add_zero]
      have hlt : ‖(Y - X) (bD k)‖ < δ := by
        change ‖Y (bD k) - X (bD k)‖ < δ
        rw [restrictCLM_apply]
        change ‖T (b k : H) - X (bD k)‖ < δ
        rw [hTk]
        exact hu_lt k
      have hδ_le : δ ≤ ((n : ℝ) + 2) * δ := by nlinarith
      exact lt_of_lt_of_le hlt hδ_le
    have hYadj_basis : ∀ k : Fin n, ‖(Y - X).adj (bD k)‖ < ((n : ℝ) + 2) * δ := fun k ↦ by
      have hTadj_k : ContinuousLinearMap.adjoint T (b k : H) =
          (∑ i : Fin n, ⟪(u i : H), (b k : H)⟫_ℂ • (b i : H)) + v k := by
        rw [hTadj_eq]
        simp only [_root_.add_apply, _root_.sum_apply, InnerProductSpace.rankOne_apply]
        have h2 : ∑ j : Fin n, ⟪(b j : H), (b k : H)⟫_ℂ • v j = v k := by
          simp [hb_inner]
        rw [h2]
      have hPk : P (X.adj (bD k)) = ∑ i : Fin n, ⟪X (bD i), (b k : H)⟫_ℂ • (b i : H) := by
        have hproj := OrthonormalBasis.starProjection_eq_sum_rankOne b
        have happly := congrArg (fun f : H →L[ℂ] H ↦ f (X.adj (bD k))) hproj
        simp only [_root_.sum_apply, InnerProductSpace.rankOne_apply] at happly
        change P (X.adj (bD k)) = _
        rw [happly]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        exact (X.inner_apply (bD i) (bD k)).symm
      have hdiff : (Y - X).adj (bD k) =
          (∑ i : Fin n, ⟪(u i : H) - X (bD i), (b k : H)⟫_ℂ • (b i : H)) +
            (v k - (X.adj (bD k) - P (X.adj (bD k)))) := by
        calc
          (Y - X).adj (bD k) = Y.adj (bD k) - X.adj (bD k) := rfl
          _ = ContinuousLinearMap.adjoint T (b k : H) - X.adj (bD k) := by
                rw [restrictCLM_adj_apply]
          _ = ((∑ i : Fin n, ⟪(u i : H), (b k : H)⟫_ℂ • (b i : H)) - P (X.adj (bD k))) +
                (v k - (X.adj (bD k) - P (X.adj (bD k)))) := by
                rw [hTadj_k]
                abel
          _ = (∑ i : Fin n, ⟪(u i : H) - X (bD i), (b k : H)⟫_ℂ • (b i : H)) +
                (v k - (X.adj (bD k) - P (X.adj (bD k)))) := by
                congr 1
                rw [hPk, ← Finset.sum_sub_distrib]
                refine Finset.sum_congr rfl fun i _ ↦ ?_
                rw [← sub_smul, ← inner_sub_left]
      have hterm1 : ‖∑ i : Fin n, ⟪(u i : H) - X (bD i), (b k : H)⟫_ℂ • (b i : H)‖ <
          (n : ℝ) * δ := by
        have hle : ‖∑ i : Fin n, ⟪(u i : H) - X (bD i), (b k : H)⟫_ℂ • (b i : H)‖ ≤
            ∑ i : Fin n, ‖(u i : H) - X (bD i)‖ := by
          refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
          rw [norm_smul, hb_norm i, mul_one]
          simpa [hb_norm k] using norm_inner_le_norm (𝕜 := ℂ) ((u i : H) - X (bD i)) (b k : H)
        have hne : (Finset.univ : Finset (Fin n)).Nonempty :=
          ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
        have hlt : ∑ i : Fin n, ‖(u i : H) - X (bD i)‖ < ∑ _i : Fin n, δ :=
          Finset.sum_lt_sum_of_nonempty hne fun i _ ↦ hu_lt i
        simpa using lt_of_le_of_lt hle hlt
      have hterm2 : ‖v k - (X.adj (bD k) - P (X.adj (bD k)))‖ < 2 * δ := by
        let w : H := (v' k : H) - (X.adj (bD k) - P (X.adj (bD k)))
        have hPperp : P (X.adj (bD k) - P (X.adj (bD k))) = 0 :=
          V.starProjection_apply_eq_zero_iff.mpr
            (V.sub_starProjection_mem_orthogonal (X.adj (bD k)))
        have hPw : P w = P (v' k : H) := by
          dsimp [w]
          rw [map_sub, hPperp, sub_zero]
        have hveq : v k - (X.adj (bD k) - P (X.adj (bD k))) = w - P w := by
          dsimp [v, w]
          rw [hPw]
          abel
        rw [hveq]
        have hle : ‖w - P w‖ ≤ 2 * ‖w‖ := by
          have hP : ‖P w‖ ≤ ‖w‖ := V.norm_starProjection_apply_le w
          linarith [norm_sub_le w (P w)]
        exact lt_of_le_of_lt hle (by linarith [hv'_lt k])
      rw [hdiff]
      calc
        ‖(∑ i : Fin n, ⟪(u i : H) - X (bD i), (b k : H)⟫_ℂ • (b i : H)) +
            (v k - (X.adj (bD k) - P (X.adj (bD k))))‖
            ≤ ‖∑ i : Fin n, ⟪(u i : H) - X (bD i), (b k : H)⟫_ℂ • (b i : H)‖ +
              ‖v k - (X.adj (bD k) - P (X.adj (bD k)))‖ := norm_add_le _ _
        _ < (n : ℝ) * δ + 2 * δ := add_lt_add hterm1 hterm2
        _ = ((n : ℝ) + 2) * δ := by ring
    have hξV : (ξ : H) ∈ V := Submodule.subset_span ⟨ξ, hξF, rfl⟩
    let ξV : V := ⟨(ξ : H), hξV⟩
    have hξ_eq : ξ = ∑ k : Fin n, b.repr ξV k • bD k := by
      apply Subtype.ext
      have hsum : ∑ k : Fin n, b.repr ξV k • b k = ξV := b.sum_repr ξV
      simpa [bD] using congrArg Subtype.val hsum.symm
    have hcoeff_le : ∀ k : Fin n, ‖b.repr ξV k‖ ≤ R := fun k ↦ by
      have h1 : ‖b.repr ξV k‖ = ‖⟪(b k : H), (ξ : H)⟫_ℂ‖ := by
        rw [b.repr_apply_apply ξV k]
        rfl
      have h2 : ‖⟪(b k : H), (ξ : H)⟫_ℂ‖ ≤ ‖(ξ : H)‖ := by
        simpa [hb_norm k] using norm_inner_le_norm (𝕜 := ℂ) (b k : H) (ξ : H)
      have h3 : ‖(ξ : H)‖ ≤ ∑ ζ ∈ F, ‖(ζ : H)‖ :=
        Finset.single_le_sum (f := fun ζ : D ↦ ‖(ζ : H)‖) (fun ζ _ ↦ norm_nonneg (ζ : H)) hξF
      linarith [h1, h2, h3]
    have hne : (Finset.univ : Finset (Fin n)).Nonempty := ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩
    have hε_sum : ∑ _k : Fin n, R * (((n : ℝ) + 2) * δ) = ε := by
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      dsimp [δ]
      field_simp
    have hZ_lt : ‖(Y - X) ξ‖ < ε := by
      have hmap : (Y - X) ξ = ∑ k : Fin n, b.repr ξV k • (Y - X) (bD k) := by
        conv_lhs => rw [hξ_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
      rw [hmap]
      have hle : ‖∑ k : Fin n, b.repr ξV k • (Y - X) (bD k)‖ ≤
          ∑ k : Fin n, R * ‖(Y - X) (bD k)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hcoeff_le k) (norm_nonneg _)
      have hlt : ∑ k : Fin n, R * ‖(Y - X) (bD k)‖ < ∑ _k : Fin n, R * (((n : ℝ) + 2) * δ) :=
        Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ mul_lt_mul_of_pos_left (hY_basis k) hR_pos
      exact (lt_of_le_of_lt hle hlt).trans_eq hε_sum
    have hZadj_lt : ‖(Y - X).adj ξ‖ < ε := by
      have hmap : (Y - X).adj ξ = ∑ k : Fin n, b.repr ξV k • (Y - X).adj (bD k) := by
        conv_lhs => rw [hξ_eq]
        rw [map_sum]
        refine Finset.sum_congr rfl fun k _ ↦ map_smul _ _ _
      rw [hmap]
      have hle : ‖∑ k : Fin n, b.repr ξV k • (Y - X).adj (bD k)‖ ≤
          ∑ k : Fin n, R * ‖(Y - X).adj (bD k)‖ := by
        refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (hcoeff_le k) (norm_nonneg _)
      have hlt : ∑ k : Fin n, R * ‖(Y - X).adj (bD k)‖ <
          ∑ _k : Fin n, R * (((n : ℝ) + 2) * δ) :=
        Finset.sum_lt_sum_of_nonempty hne fun k _ ↦ mul_lt_mul_of_pos_left (hYadj_basis k) hR_pos
      exact (lt_of_le_of_lt hle hlt).trans_eq hε_sum
    rw [strongStarOpSeminorm_apply]
    exact max_lt hZ_lt hZadj_lt

/-- `ℒ†(D)_b` is `t_{s*}`-dense in `ℒ†(D, H)` whenever `D` is dense in `H` (`main.tex:292-293`). -/
theorem dense_LDb_strongStarOp [CompleteSpace H] (hD : Dense (D : Set H)) :
    @Dense (LDH D) (strongStarOpTopology D) (LDb D : Set (LDH D)) := by
  let _ := strongStarOpTopology D
  have hW := withSeminorms_strongStarOpTopology D
  rw [Dense]
  intro X
  rw [mem_closure_iff_nhds]
  intro U hU
  rcases (hW.hasBasis_ball (x := X)).mem_iff.mp hU with ⟨⟨F, ε⟩, hε, hFU⟩
  rcases approx_LDb_strongStarOp hD X F hε with ⟨Y, hYL, hY⟩
  refine ⟨Y, hFU ?_, hYL⟩
  rw [Seminorm.mem_ball]
  exact Seminorm.finset_sup_apply_lt hε fun ξ hξ ↦ by simpa using hY ξ hξ

/-- For any dense domain `D ≤ H` in a Hilbert space `H`, `(ℒ†(D, H)[t_{s*}], ℒ†(D)_b)` is a
locally convex quasi \*-algebra (`main.tex:292-293`). -/
theorem isLocallyConvexQuasiStarAlgebra_strongStarOp [CompleteSpace H] (hD : Dense (D : Set H)) :
    @IsLocallyConvexQuasiStarAlgebra (LDH D) _ _ _ _ (LDb D)
      (LDH.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (strongStarOpTopology D) := by
  let _ := LDH.unitalQuasiStarAlgebra hD
  let _ := strongStarOpTopology D
  have hW := withSeminorms_strongStarOpTopology D
  exact
    { isTopologicalAddGroup := hW.isTopologicalAddGroup
      continuousSMul := hW.continuousSMul
      locallyConvex :=
        let _ : Module ℝ (LDH D) := Module.complexToReal (LDH D)
        have _ : IsScalarTower ℝ ℂ (LDH D) :=
          ⟨fun r z X ↦ by change ((r * z : ℂ)) • X = (r : ℂ) • (z • X); rw [mul_smul]⟩
        hW.toLocallyConvexSpace
      continuous_star := (continuous_star_strongStarOp D).comp continuous_subtype_val
      continuous_qrmul_left := fun Y ↦ by
        rw [show (fun X : LDH D ↦ qrmul X Y) = (fun X ↦ qrmulOp hD X Y)
          from funext fun X ↦ qrmul_eq_qrmulOp hD X Y]
        exact continuous_qrmulOp_left_strongStarOp hD Y
      continuous_qlmul_right := fun Y ↦ by
        rw [show (fun X : LDH D ↦ qlmul Y X) = (fun X ↦ qlmulOp hD Y X)
          from funext fun X ↦ qlmul_eq_qlmulOp hD Y X]
        exact continuous_qlmulOp_right_strongStarOp hD Y
      dense_subalgebra := dense_LDb_strongStarOp hD }

/-- Unconditional non-vacuity witness for Section 2 (`main.tex:292-293`): on `H = ℂ` with
`D = ⊤`, `(ℒ†(⊤, ℂ)[t_{s*}], ℒ†(⊤)_b)` is a complete locally convex quasi \*-algebra containing
the nonzero bounded operator `idOp ⊤`. -/
theorem isLocallyConvexQuasiStarAlgebra_strongStarOp_nonvacuous :
    ∃ hD : Dense ((⊤ : Submodule ℂ ℂ) : Set ℂ),
      @IsLocallyConvexQuasiStarAlgebra (LDH (⊤ : Submodule ℂ ℂ)) _ _ _ _
        (LDb (⊤ : Submodule ℂ ℂ)) (LDH.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra
        (strongStarOpTopology (⊤ : Submodule ℂ ℂ)) ∧
      @CompleteSpace (LDH (⊤ : Submodule ℂ ℂ))
        (strongStarOpUniformSpace (⊤ : Submodule ℂ ℂ)) ∧
      idOp (⊤ : Submodule ℂ ℂ) ∈ LDb (⊤ : Submodule ℂ ℂ) ∧
      idOp (⊤ : Submodule ℂ ℂ) ≠ 0 := by
  let D₁ : Submodule ℂ ℂ := ⊤
  have hD : Dense (D₁ : Set ℂ) := dense_univ.mono fun _ _ ↦ trivial
  let _ := LDH.unitalQuasiStarAlgebra hD
  let _ := strongStarOpTopology D₁
  have hW := withSeminorms_strongStarOpTopology D₁
  have _ : IsTopologicalAddGroup (LDH D₁) := hW.isTopologicalAddGroup
  have _ : ContinuousSMul ℂ (LDH D₁) := hW.continuousSMul
  let e₁ : D₁ := ⟨1, Submodule.mem_top⟩
  have hcont_ev : Continuous (fun X : LDH D₁ ↦ X e₁) :=
    WithSeminorms.continuous_of_isBounded hW (norm_withSeminorms ℂ ℂ)
      ({ toFun := fun X ↦ X e₁, map_add' := fun _ _ ↦ rfl, map_smul' := fun _ _ ↦ rfl } :
        LDH D₁ →ₗ[ℂ] ℂ) fun _ ↦ ⟨{e₁}, 1, fun X ↦ by
        simp [strongStarOpSeminorm_apply]⟩
  have hrep : ∀ X : LDH D₁, X = (X e₁) • idOp D₁ := fun X ↦
    ext_of_dense hD fun ξ ↦ by
      have hξ : ξ = (ξ : ℂ) • e₁ := Subtype.ext (by simp [e₁])
      conv_lhs => rw [hξ, X.toLinearMap.map_smul]
      simp [e₁, smul_eq_mul, mul_comm]
  have hlin_cont : ∀ L : LDH D₁ →ₗ[ℂ] LDH D₁,
      @Continuous (LDH D₁) (LDH D₁) (strongStarOpTopology D₁) (strongStarOpTopology D₁) L :=
    fun L ↦ by
      let _ : TopologicalSpace (LDH D₁) := strongStarOpTopology D₁
      let _ : ContinuousSMul ℂ (LDH D₁) := hW.continuousSMul
      have hL : (L : LDH D₁ → LDH D₁) = fun X ↦ (X e₁) • L (idOp D₁) := funext fun X ↦ by
        conv_lhs => rw [hrep X, L.map_smul]
      rw [hL]
      exact hcont_ev.smul continuous_const
  have hlc : @IsLocallyConvexQuasiStarAlgebra (LDH D₁) _ _ _ _ (LDb D₁)
      (LDH.unitalQuasiStarAlgebra hD).toQuasiStarAlgebra (strongStarOpTopology D₁) :=
    { isTopologicalAddGroup := hW.isTopologicalAddGroup
      continuousSMul := hW.continuousSMul
      locallyConvex :=
        let _ : Module ℝ (LDH D₁) := Module.complexToReal (LDH D₁)
        have _ : IsScalarTower ℝ ℂ (LDH D₁) :=
          ⟨fun r z X ↦ by change ((r * z : ℂ)) • X = (r : ℂ) • (z • X); rw [mul_smul]⟩
        hW.toLocallyConvexSpace
      continuous_star := (continuous_star_strongStarOp D₁).comp continuous_subtype_val
      continuous_qrmul_left := fun Y ↦ by
        rw [show (fun a : LDH D₁ ↦ qrmul a Y) = (QuasiStarAlgebra.rmul.flip Y : LDH D₁ →ₗ[ℂ] LDH D₁)
          from funext fun a ↦ qrmul_def a Y]
        exact hlin_cont (QuasiStarAlgebra.rmul.flip Y)
      continuous_qlmul_right := fun Y ↦ by
        rw [show (fun a : LDH D₁ ↦ qlmul Y a) = (QuasiStarAlgebra.lmul Y : LDH D₁ →ₗ[ℂ] LDH D₁)
          from funext fun a ↦ qlmul_def Y a]
        exact hlin_cont (QuasiStarAlgebra.lmul Y)
      dense_subalgebra := dense_LDb_strongStarOp hD }
  refine ⟨hD, hlc, completeSpace_strongStarOp D₁, idOp_mem_LDb, fun h0 ↦ ?_⟩
  have h1 := congrFun (congrArg (fun X : LDH D₁ ↦ (X : D₁ → ℂ)) h0) e₁
  simp [e₁] at h1

end LDH

end Papers.arxiv_2304_05725
