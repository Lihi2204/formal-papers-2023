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

public import Papers.arxiv_2304_05725.FormCompleteness
public import Papers.arxiv_2304_05725.GNSRepresentations
public import Papers.arxiv_2304_05725.OperatorSpaces

/-!
# Sections 5.8 and 6: Sufficiency Criteria and Locally Convex Quasi GA*-Algebras

This module formalizes Proposition 5.8 (`prop 2121`, `main.tex:908-916`) and Theorem 6.6
(`main.tex:983-1005`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`). Example 6.3 (`main.tex:943-950`) on operator quasi \*-algebras is formalized
in `OperatorGAStar.lean` and `OperatorGAStarPA.lean`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder Topology Uniformity NNReal InnerProductSpace

universe u v

/-! ## Section 5.8: Continuity of GNS Representations and Proposition 5.8 (`prop 2121`) -/

section Prop58

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-- For a locally convex quasi \*-algebra `(A[τ], A₀)` and `φ ∈ 𝒫_{A₀}^τ(A)`, the unclosed GNS
qu\*-representation `π°_φ` is `(τ, t_s)`-continuous (`main.tex:912-913`). -/
theorem continuous_gnsRepCirc_of_mem_PA [QuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    (hlc : IsLocallyConvexQuasiStarAlgebra A A₀) {φ : SesquilinearForm A}
    (hφ : φ ∈ PA (A₀ := A₀)) :
    let hφIA : φ ∈ IA (A₀ := A₀) := PA_subset_IA hlc hφ
    @Continuous A (LDH (gnsDomain φ (IA_subset_QA hφIA))) τ
      (LDH.strongOpTopology (gnsDomain φ (IA_subset_QA hφIA))) (gnsRepCirc φ hφIA) := by
  intro hφIA; let D := gnsDomain φ (IA_subset_QA hφIA)
  let _ : TopologicalSpace (LDH D) := LDH.strongOpTopology D
  have hW := LDH.withSeminorms_strongOpTopology D
  have _ : IsTopologicalAddGroup A := hlc.isTopologicalAddGroup
  have _ : IsTopologicalAddGroup (LDH D) := hW.isTopologicalAddGroup
  refine continuous_of_continuousAt_zero (gnsRepCirc φ hφIA).toLinearMap.toAddMonoidHom ?_
  rw [ContinuousAt, map_zero, hW.tendsto_nhds _ 0]; intro ξ ε hε
  rcases (mem_gnsDomain_iff φ (IA_subset_QA hφIA) ξ.1).mp ξ.2 with ⟨x, hx⟩
  rcases hφ.2 with ⟨p, hp_cont, hp_bound⟩
  have hnhds : {a : A | p (qrmul a x) < ε} ∈ 𝓝 (0 : A) :=
    (isOpen_lt (hp_cont.comp (hlc.continuous_qrmul_left x)) continuous_const).mem_nhds
      (by simp [hε])
  filter_upwards [hnhds] with a ha
  rw [LDH.strongOpSeminormFamily_apply, LDH.strongOpSeminorm_apply, sub_zero]
  change ‖gnsRepCirc φ hφIA a ξ‖ < ε
  rw [show ξ = ⟨gnsMap φ (IA_subset_QA hφIA) (x : A),
      gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩ from Subtype.ext hx.symm,
    gnsRepCirc_apply, norm_gnsMap]
  have h1 : (φ (qrmul a x) (qrmul a x)).re ≤ p (qrmul a x) ^ 2 :=
    (Complex.re_le_norm _).trans (by simpa [sq] using hp_bound (qrmul a x) (qrmul a x))
  exact lt_of_le_of_lt (by simpa [Real.sqrt_sq (apply_nonneg p _)] using Real.sqrt_le_sqrt h1) ha

/-- For a balanced family `ℳ ⊆ ℐ_{A₀}(A)` and `φ ∈ ℳ`, the unclosed GNS qu\*-representation
`π°_φ` is `(τ^𝔉, t_s)`-continuous (`main.tex:908-916`). -/
theorem continuous_gnsRepCirc_tauFormUpper [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsBalanced (A₀ := A₀) M)
    {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    let hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.trans IA_subset_QA
    let hφIA : φ ∈ IA (A₀ := A₀) := hM.1 hφ
    @Continuous A (LDH (gnsDomain φ (IA_subset_QA hφIA)))
      (tauFormUpperTopology (A₀ := A₀) M hM_QA)
      (LDH.strongOpTopology (gnsDomain φ (IA_subset_QA hφIA))) (gnsRepCirc φ hφIA) := by
  intro hM_QA hφIA
  refine WithSeminorms.continuous_of_isBounded (withSeminorms_tauFormUpper (A₀ := A₀) M hM_QA)
    (LDH.withSeminorms_strongOpTopology _) (gnsRepCirc φ hφIA).toLinearMap fun ξ ↦ ?_
  have hex : ∃ x : A₀, ξ = ⟨gnsMap φ (IA_subset_QA hφIA) (x : A),
      gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩ :=
    let ⟨x, hx⟩ := (mem_gnsDomain_iff φ (IA_subset_QA hφIA) ξ.1).mp ξ.2; ⟨x, Subtype.ext hx.symm⟩
  let x : A₀ := Classical.choose hex
  refine ⟨{⟨{shiftForm φ x}, isBoundedFormSet_singleton (hM.2 φ hφ x)⟩}, 1, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, tauFormUpperSeminorms_apply,
    pUpperSeminorm_apply, LDH.strongOpSeminormFamily_apply, LDH.strongOpSeminorm_apply]
  change ‖gnsRepCirc φ hφIA a ξ‖ ≤ pUpperVal {shiftForm φ x} a
  rw [Classical.choose_spec hex, gnsRepCirc_apply, norm_gnsMap, pUpperVal_singleton]
  rw [shiftForm_apply]

/-- Every vector form of a `(τ, t_s)`-continuous \*-representation belongs to `𝒫_{A₀}^τ(A)`. -/
theorem vectorForm_mem_PA_of_continuous_strongOp [QuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {π : StarRepresentation A A₀ D}
    (hcont : @Continuous A (LDH D) τ (LDH.strongOpTopology D) π) (ξ : D) :
    vectorForm π ξ ∈ PA (A₀ := A₀) :=
  ⟨vectorForm_mem_QA π ξ, (LDH.strongOpSeminormFamily D ξ).comp π.toLinearMap,
    let _ := LDH.strongOpTopology D
    ((LDH.withSeminorms_strongOpTopology D).continuous_seminorm ξ).comp hcont,
    fun a b ↦ by
      simp only [vectorForm_apply, Seminorm.comp_apply, LDH.strongOpSeminormFamily_apply,
        LDH.strongOpSeminorm_apply]
      simpa [mul_comm] using norm_inner_le_norm (π b ξ) (π a ξ)⟩

/-- Universe-polymorphic `(ii) → (i)` implication of Proposition 5.8 (`prop 2121`,
`main.tex:909-916`): if `φ(a, a) = 0` for every `φ ∈ 𝒫_{A₀}^τ(A)`, then `π(a) = 0` for every
strongly-continuous \*-representation `π` on any inner product space `H : Type v` (without
requiring `[CompleteSpace H]`, `π.IsUnital`, or `π.IsQuStar`). -/
theorem ker_of_forall_PA_zero [QuasiStarAlgebra A A₀] [τ : TopologicalSpace A] {a : A}
    (ha : ∀ φ ∈ PA (A₀ := A₀), φ a a = 0)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {π : StarRepresentation A A₀ D}
    (hcont : @Continuous A (LDH D) τ (LDH.strongOpTopology D) π) :
    π a = 0 :=
  LDH.ext_of_dense π.dense_domain fun ξ ↦ by
    rw [LDH.zero_apply]
    exact inner_self_eq_zero.mp (vectorForm_apply π ξ a a ▸
      ha (vectorForm π ξ) (vectorForm_mem_PA_of_continuous_strongOp hcont ξ))

/-- Proposition 5.8 (`prop 2121`, `main.tex:909-916`, together with the Definition 2.2 unital
convention `π(e) = I_{D_π}` at `main.tex:335-337`): For a unital locally convex quasi \*-algebra
`(A[τ], A₀)` and `a ∈ A`, the following are equivalent:
- `a ∈ ker π` for every strongly-continuous unital qu\*-representation `π`;
- `a ∈ ker π` for every strongly-continuous qu\*-representation `π` (even without assuming
  `π(e) = I_{D_π}`);
- `φ(a, a) = 0` for all `φ ∈ 𝒫_{A₀}^τ(A)`;
- `p^ℱ(a) = 0` for every bounded `ℱ ⊆ 𝒫_{A₀}^τ(A)`. -/
theorem prop_2121_tfae [UnitalQuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    (hlc : IsLocallyConvexQuasiStarAlgebra A A₀) (a : A) :
    List.TFAE
      [ ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
          π.IsUnital → π.IsQuStar →
            @Continuous A (LDH D) τ (LDH.strongOpTopology D) π → π a = 0,
        ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
          π.IsQuStar → @Continuous A (LDH D) τ (LDH.strongOpTopology D) π → π a = 0,
        ∀ φ ∈ PA (A₀ := A₀), φ a a = 0,
        ∀ F ∈ BoundedFormSets (PA (A₀ := A₀)), pUpperVal F a = 0 ] := by
  tfae_have 1 → 3 := fun h1 φ hφ ↦ by
    have hφIA := PA_subset_IA hlc hφ
    have h0 := h1 (GNSHilbert φ (IA_subset_QA hφIA)) (gnsDomain φ (IA_subset_QA hφIA))
      (gnsRepCirc φ hφIA) (gnsRepCirc_isUnital φ hφIA) (gnsRepCirc_isQuStar φ hφIA)
      (continuous_gnsRepCirc_of_mem_PA hlc hφ)
    exact (gnsMap_eq_zero_iff φ (IA_subset_QA hφIA) a).mp (by
      simpa [gnsRepCirc_apply_gnsCyclicVec] using
        congrArg (fun X : LDH (gnsDomain φ (IA_subset_QA hφIA)) ↦
          X (gnsCyclicVec φ hφIA)) h0)
  tfae_have 3 → 2 := fun h3 _ _ _ _ _ _ _ hcont ↦ ker_of_forall_PA_zero h3 hcont
  tfae_have 2 → 1 := fun h2 H _ _ _ D π _ hqu hcont ↦ h2 H D π hqu hcont
  tfae_have 3 → 4 := fun h3 F hF ↦
    le_antisymm (pUpperVal_le le_rfl fun φ hφ ↦ by simp [h3 φ (hF.1 hφ)])
      (pUpperVal_nonneg F a)
  tfae_have 4 → 3 := fun h4 φ hφ ↦ by
    have h0 := h4 {φ} (isBoundedFormSet_singleton hφ)
    rw [pUpperVal_singleton, Real.sqrt_eq_zero (QA_apply_self_re_nonneg hφ.1 a)] at h0
    rw [QA_apply_self_eq_re hφ.1 a, h0, Complex.ofReal_zero]
  tfae_finish

/-- Characterization of sufficiency of `𝒫_{A₀}^τ(A)` (`main.tex:908-916`): `𝒫_{A₀}^τ(A)` is
sufficient iff the strongly-continuous qu\*-representations separate points of `A`. -/
theorem isSufficient_PA_iff [UnitalQuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    (hlc : IsLocallyConvexQuasiStarAlgebra A A₀) :
    IsSufficient (A₀ := A₀) (PA (A₀ := A₀)) ↔
      ∀ a : A,
        (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
          π.IsQuStar → @Continuous A (LDH D) τ (LDH.strongOpTopology D) π → π a = 0) →
        a = 0 :=
  ⟨fun hS a ha ↦ by
      have h3 := ((prop_2121_tfae hlc a).out 2 3).mp ha
      by_contra hne; rcases hS.2 a hne with ⟨φ, hφ, hpos⟩; simp [h3 φ hφ] at hpos,
    fun hsep ↦ ⟨isBalanced_PA hlc, fun a hne ↦ by
      by_contra hnot; push Not at hnot
      exact hne (hsep a (((prop_2121_tfae hlc a).out 2 3).mpr fun φ hφ ↦ by
        rw [QA_apply_self_eq_re hφ.1 a,
          le_antisymm (hnot φ hφ) (QA_apply_self_re_nonneg hφ.1 a), Complex.ofReal_zero]))⟩⟩

/-- Unital variant of `isSufficient_PA_iff` (`main.tex:335-337, 908-916`): `𝒫_{A₀}^τ(A)` is
sufficient iff the strongly-continuous unital qu\*-representations separate points of `A`. -/
theorem isSufficient_PA_iff_unital [UnitalQuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    (hlc : IsLocallyConvexQuasiStarAlgebra A A₀) :
    IsSufficient (A₀ := A₀) (PA (A₀ := A₀)) ↔
      ∀ a : A,
        (∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
          (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
          π.IsUnital → π.IsQuStar →
            @Continuous A (LDH D) τ (LDH.strongOpTopology D) π → π a = 0) →
        a = 0 := by
  rw [isSufficient_PA_iff hlc]
  refine ⟨fun h a ha ↦ h a fun H _ _ _ D π hqu hcont ↦ ?_,
    fun h a ha ↦ h a fun H _ _ _ D π _ hqu hcont ↦ ha H D π hqu hcont⟩
  have h12 := (prop_2121_tfae hlc a).out 1 2
  exact h12.mp ha H D π hqu hcont

end Prop58

/-! ## Section 6: Theorem 6.6 (`main.tex:983-1005`) -/

section Theorem66

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-- Theorem 6.6(a) (`main.tex:986, 992`): In a unital locally convex quasi GA\*-algebra
`(A[τ], A₀)` with strongly well-behaved `ℳ` (`τ = τ^𝔉_*`), every `φ ∈ ℳ` belongs to
`𝒫_{A₀}^τ(A)`. -/
theorem thm_6_6_a [UnitalQuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    {M : Set (SesquilinearForm A)} (hM : IsStronglyWellBehaved (A₀ := A₀) M)
    (htop : τ = tauFormStarTopology (A₀ := A₀) M (hM.sufficient.1.1.trans IA_subset_QA))
    {φ : SesquilinearForm A} (hφ : φ ∈ M) : φ ∈ PA (A₀ := A₀) := by
  have h := mem_PA_tauFormStar (A₀ := A₀) (hM.sufficient.1.1.trans IA_subset_QA) hφ
  rwa [← htop] at h

/-- Theorem 6.6(b) (`main.tex:987, 993-994`): In a unital locally convex quasi GA\*-algebra
`(A[τ], A₀)` with strongly well-behaved `ℳ` (`τ = τ^𝔉_*`), every `ℳ`-regular \*-representation
`π` is `(τ, t_{s*})`-continuous. -/
theorem thm_6_6_b [UnitalQuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    {M : Set (SesquilinearForm A)} (hM : IsStronglyWellBehaved (A₀ := A₀) M)
    (htop : τ = tauFormStarTopology (A₀ := A₀) M (hM.sufficient.1.1.trans IA_subset_QA))
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {π : StarRepresentation A A₀ D} (hReg : IsMRegular (A₀ := A₀) M π) :
    @Continuous A (LDH D) τ (LDH.strongStarOpTopology D) π := by
  rw [htop]
  refine WithSeminorms.continuous_of_isBounded
    (withSeminorms_tauFormStar (A₀ := A₀) M (hM.sufficient.1.1.trans IA_subset_QA))
    (LDH.withSeminorms_strongStarOpTopology D) π.toLinearMap fun ξ ↦
      ⟨{⟨{vectorForm π ξ}, isBoundedFormSet_singleton (hReg ξ)⟩}, 1, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, tauFormStarSeminorms_apply,
    pStarSeminorm_apply, pStarVal_def, LDH.strongStarOpSeminormFamily_apply,
    LDH.strongStarOpSeminorm_apply, pUpperVal_singleton, vectorForm_apply]
  rw [← π.map_star a]; exact le_of_eq (by simp only [norm_eq_sqrt_re_inner (𝕜 := ℂ)]; rfl)

/-- Theorem 6.6(c) (`main.tex:988, 995-1005`): For a strongly well-behaved family `ℳ`, the set
`A^ℳ_b` (`BoundedElem M`) of `ℳ`-bounded elements is a `CStarAlgebra` with weak multiplication `◇`,
involution `*`, norm `‖·‖^ℳ_b`, and unit `e`. -/
@[instance_reducible]
noncomputable def thm_6_6_c_cstarAlgebra [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsStronglyWellBehaved (A₀ := A₀) M) :
    CStarAlgebra (BoundedElem (A₀ := A₀) M) :=
  cstarAlgebra_of_tauFormStar_complete hM.sufficient hM.conditionC hM.complete

section Thm66Proj

variable [UnitalQuasiStarAlgebra A A₀]
variable {M : Set (SesquilinearForm A)} (hM : IsStronglyWellBehaved (A₀ := A₀) M)

/-- The multiplication of `thm_6_6_c_cstarAlgebra` is `bddsWeakMul`. -/
theorem thm_6_6_c_mul (a b : BoundedElem (A₀ := A₀) M) :
    let _ := thm_6_6_c_cstarAlgebra hM
    (a * b).val = bddsWeakMul hM.sufficient.1.1 hM.conditionC a.val b.val :=
  cstarAlgebra_of_tauFormStar_complete_mul hM.sufficient hM.conditionC hM.complete a b

/-- The involution of `thm_6_6_c_cstarAlgebra` is `bddsStar`. -/
theorem thm_6_6_c_star (a : BoundedElem (A₀ := A₀) M) :
    let _ := thm_6_6_c_cstarAlgebra hM
    (star a).val = bddsStar (hM.sufficient.1.1.trans IA_subset_QA) a.val :=
  cstarAlgebra_of_tauFormStar_complete_star hM.sufficient hM.conditionC hM.complete a

/-- The norm of `thm_6_6_c_cstarAlgebra` is `bddsNorm` (`‖·‖^ℳ_b`). -/
theorem thm_6_6_c_norm (a : BoundedElem (A₀ := A₀) M) :
    let _ := thm_6_6_c_cstarAlgebra hM
    ‖a‖ = bddsNorm a.val :=
  cstarAlgebra_of_tauFormStar_complete_norm hM.sufficient hM.conditionC hM.complete a

/-- The unit of `thm_6_6_c_cstarAlgebra` is `bddsOne` (`qunit A A₀`). -/
theorem thm_6_6_c_one :
    let _ := thm_6_6_c_cstarAlgebra hM
    (1 : BoundedElem (A₀ := A₀) M).val = bddsOne hM.sufficient.1.1 :=
  cstarAlgebra_of_tauFormStar_complete_one hM.sufficient hM.conditionC hM.complete

/-- The addition of `thm_6_6_c_cstarAlgebra` agrees with `bddsSubmodule` addition. -/
theorem thm_6_6_c_add (a b : BoundedElem (A₀ := A₀) M) :
    let _ := thm_6_6_c_cstarAlgebra hM
    (a + b).val = a.val + b.val :=
  cstarAlgebra_of_tauFormStar_complete_add hM.sufficient hM.conditionC hM.complete a b

/-- The scalar multiplication of `thm_6_6_c_cstarAlgebra` agrees with `bddsSubmodule`. -/
theorem thm_6_6_c_smul (c : ℂ) (a : BoundedElem (A₀ := A₀) M) :
    let _ := thm_6_6_c_cstarAlgebra hM
    (c • a).val = c • a.val :=
  cstarAlgebra_of_tauFormStar_complete_smul hM.sufficient hM.conditionC hM.complete c a

end Thm66Proj

/-- Theorem 6.6 (`main.tex:983-1005`) stated directly for any unital locally convex quasi
GA\*-algebra `(A[τ], A₀)`: there exists a strongly well-behaved family `ℳ ⊆ ℐ_{A₀}(A)` with
`τ = τ^𝔉_*` satisfying (a), (b), and (c). -/
theorem thm_6_6_of_quasiGAStarAlgebra [UnitalQuasiStarAlgebra A A₀] [τ : TopologicalSpace A]
    (hGA : IsLocallyConvexQuasiGAStarAlgebra A A₀) :
    ∃ (M : Set (SesquilinearForm A)) (_ : IsStronglyWellBehaved (A₀ := A₀) M),
      (∀ φ ∈ M, φ ∈ PA (A₀ := A₀)) ∧
      (∀ {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
        {π : StarRepresentation A A₀ D}, IsMRegular (A₀ := A₀) M π →
          @Continuous A (LDH D) τ (LDH.strongStarOpTopology D) π) ∧
      Nonempty (CStarAlgebra (BoundedElem (A₀ := A₀) M)) := by
  rcases hGA.exists_wellBehaved with ⟨M, hM, htop⟩
  exact ⟨M, hM, fun _ hφ ↦ thm_6_6_a hM htop hφ, fun hReg ↦ thm_6_6_b hM htop hReg,
    ⟨thm_6_6_c_cstarAlgebra hM⟩⟩

end Theorem66

end Papers.arxiv_2304_05725
