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

public import Papers.arxiv_2304_05725.BoundedAlgebra

/-!
# Section 5: Topologies Defined by Families of Sesquilinear Forms

This module formalizes Section 5 (`Sect_Topologies`, `main.tex:739-906`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`):
- Locally convex topologies `τ^ℳ_w`, `τ^ℳ_s`, `τ^ℳ_{s*}`, `τ^𝔉`, `τ_𝔉`, and `τ^𝔉_*` induced by
  families of invariant positive sesquilinear forms, together with their canonical uniformities.
- Closure properties of `𝔉` and Lemma 5.2 (`lemma1`).
- Inequalities for `p_ℱ`, Remark 5.3, Proposition 5.4, topology comparisons, and automatic
  continuity of `φ ∈ ℳ`.
- Automatic continuity of `φ ∈ ℳ` (`main.tex:832`) and canonical uniformity API.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder Topology Uniformity NNReal

universe u

section BasicFormSets

variable {A : Type u} [AddCommGroup A] [Module ℂ A]

/-! ## Generic Helpers for Complex Seminorm Families -/

private lemma complexToReal_isScalarTower :
    @IsScalarTower ℝ ℂ A _ _ (Module.complexToReal A).toSMul := by
  let _ : Module ℝ A := Module.complexToReal A
  exact ⟨fun r z a ↦ by change ((r * z : ℂ)) • a = (r : ℂ) • (z • a); rw [mul_smul]⟩

private lemma isTopologicalAddGroup_of_withSeminorms {ι : Type*}
    {p : SeminormFamily ℂ A ι} {τ : TopologicalSpace A} (hp : @WithSeminorms ℂ A ι _ _ _ p τ) :
    @IsTopologicalAddGroup A τ _ := by
  let _ : TopologicalSpace A := τ
  exact hp.isTopologicalAddGroup

private lemma continuousSMul_of_withSeminorms {ι : Type*}
    {p : SeminormFamily ℂ A ι} {τ : TopologicalSpace A} (hp : @WithSeminorms ℂ A ι _ _ _ p τ) :
    @ContinuousSMul ℂ A _ _ τ := by
  let _ : TopologicalSpace A := τ
  exact hp.continuousSMul

private lemma locallyConvexSpace_of_withSeminorms {ι : Type*}
    {p : SeminormFamily ℂ A ι} {τ : TopologicalSpace A} (hp : @WithSeminorms ℂ A ι _ _ _ p τ) :
    @LocallyConvexSpace ℝ A _ _ _ (Module.complexToReal A) τ := by
  let _ : TopologicalSpace A := τ
  let _ : Module ℝ A := Module.complexToReal A
  have _ : IsScalarTower ℝ ℂ A := complexToReal_isScalarTower
  exact hp.toLocallyConvexSpace

private lemma t2Space_of_separating_seminorms {ι : Type*}
    {p : SeminormFamily ℂ A ι} {τ : TopologicalSpace A} (hp : @WithSeminorms ℂ A ι _ _ _ p τ)
    (hsep : ∀ a : A, a ≠ 0 → ∃ i : ι, p i a ≠ 0) :
    @T2Space A τ := by
  let _ : TopologicalSpace A := τ
  have _ : IsTopologicalAddGroup A := hp.isTopologicalAddGroup
  have _ : T1Space A := hp.T1_of_separating hsep
  infer_instance

private lemma seminorm_topology_le_of_isBounded {ι₁ ι₂ : Type*}
    {p₁ : SeminormFamily ℂ A ι₁} {p₂ : SeminormFamily ℂ A ι₂}
    (hb : Seminorm.IsBounded p₁ p₂ (LinearMap.id : A →ₗ[ℂ] A)) :
    p₁.moduleFilterBasis.topology ≤ p₂.moduleFilterBasis.topology := by
  have h1 : @WithSeminorms ℂ A ι₁ _ _ _ p₁ p₁.moduleFilterBasis.topology :=
    @WithSeminorms.mk ℂ A ι₁ _ _ _ p₁ p₁.moduleFilterBasis.topology rfl
  have h2 : @WithSeminorms ℂ A ι₂ _ _ _ p₂ p₂.moduleFilterBasis.topology :=
    @WithSeminorms.mk ℂ A ι₂ _ _ _ p₂ p₂.moduleFilterBasis.topology rfl
  exact continuous_id_iff_le.mp
    (WithSeminorms.continuous_of_isBounded h1 h2 (LinearMap.id : A →ₗ[ℂ] A) hb)

omit [Module ℂ A] in
private lemma rightUniformSpace_le_of_topology_le {t₁ t₂ : TopologicalSpace A}
    (h1 : @IsTopologicalAddGroup A t₁ _) (h2 : @IsTopologicalAddGroup A t₂ _)
    (hle : t₁ ≤ t₂) :
    @IsTopologicalAddGroup.rightUniformSpace A _ t₁ h1 ≤
      @IsTopologicalAddGroup.rightUniformSpace A _ t₂ h2 :=
  Filter.comap_mono (nhds_mono hle)

private noncomputable def sSupSeminorm {ι : Type*} (q : ι → Seminorm ℂ A) (S : Set ι)
    (hbdd : ∀ a : A, BddAbove (Set.image (fun i ↦ q i a) S)) : Seminorm ℂ A where
  toFun a := sSup (Set.image (fun i ↦ q i a) S)
  map_zero' := le_antisymm
    (Real.sSup_le (fun _ ⟨i, _, hr⟩ ↦ hr ▸ (map_zero (q i)).le) le_rfl)
    (Real.sSup_nonneg fun _ ⟨i, _, hr⟩ ↦ hr ▸ apply_nonneg (q i) 0)
  add_le' a b := by
    have hnn : ∀ x : A, 0 ≤ sSup (Set.image (fun i ↦ q i x) S) := fun x ↦
      Real.sSup_nonneg fun _ ⟨i, _, hr⟩ ↦ hr ▸ apply_nonneg (q i) x
    refine Real.sSup_le (fun _ ⟨i, hi, hr⟩ ↦ hr ▸ (map_add_le_add (q i) a b).trans
      (add_le_add (le_csSup (hbdd a) ⟨i, hi, rfl⟩) (le_csSup (hbdd b) ⟨i, hi, rfl⟩)))
      (add_nonneg (hnn a) (hnn b))
  neg' a := by congr 1; ext r; simp [map_neg_eq_map]
  smul' c a := by
    have hnn : ∀ x : A, 0 ≤ sSup (Set.image (fun i ↦ q i x) S) := fun x ↦
      Real.sSup_nonneg fun _ ⟨i, _, hr⟩ ↦ hr ▸ apply_nonneg (q i) x
    have hle : ∀ (z : ℂ) (b : A),
        sSup (Set.image (fun i ↦ q i (z • b)) S) ≤
          ‖z‖ * sSup (Set.image (fun i ↦ q i b) S) := fun z b ↦ by
      refine Real.sSup_le ?_ (mul_nonneg (norm_nonneg z) (hnn b))
      rintro _ ⟨i, hi, rfl⟩
      dsimp only
      rw [map_smul_eq_mul]
      exact mul_le_mul_of_nonneg_left (le_csSup (hbdd b) ⟨i, hi, rfl⟩) (norm_nonneg z)
    apply le_antisymm (hle c a)
    by_cases hc : c = 0
    · subst hc; simp only [zero_smul, norm_zero, zero_mul]; exact hnn 0
    · have hpos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      have hback := hle c⁻¹ (c • a)
      rw [inv_smul_smul₀ hc, norm_inv] at hback
      have hmul := mul_le_mul_of_nonneg_left hback hpos.le
      rwa [← mul_assoc, mul_inv_cancel₀ hpos.ne', one_mul] at hmul

/-! ## Closure Properties of `𝔉` and Basic Properties of `p^ℱ` -/

/-- The empty subset of `ℳ` is bounded (`∅ ∈ 𝔉`). -/
theorem isBoundedFormSet_empty (M : Set (SesquilinearForm A)) : IsBoundedFormSet M ∅ :=
  ⟨Set.empty_subset M, fun _ ↦ by simp⟩

/-- Any subset of a bounded set of forms is bounded. -/
theorem isBoundedFormSet_subset {M F G : Set (SesquilinearForm A)}
    (hFG : F ⊆ G) (hG : IsBoundedFormSet M G) : IsBoundedFormSet M F :=
  ⟨hFG.trans hG.1, fun a ↦ (hG.2 a).mono (Set.image_mono hFG)⟩

/-- Property (a) (`main.tex:762`): Countable intersection of bounded sets of forms is bounded. -/
theorem isBoundedFormSet_iInter {M : Set (SesquilinearForm A)}
    {F : ℕ → Set (SesquilinearForm A)} (hF : ∀ n : ℕ, IsBoundedFormSet M (F n)) :
    IsBoundedFormSet M (⋂ n : ℕ, F n) :=
  isBoundedFormSet_subset (Set.iInter_subset F 0) (hF 0)

/-- Property (b) (`main.tex:763`): Finite union of two bounded sets of forms is bounded. -/
theorem isBoundedFormSet_union {M F G : Set (SesquilinearForm A)}
    (hF : IsBoundedFormSet M F) (hG : IsBoundedFormSet M G) : IsBoundedFormSet M (F ∪ G) :=
  ⟨Set.union_subset hF.1 hG.1, fun a ↦ Set.image_union _ F G ▸ (hF.2 a).union (hG.2 a)⟩

/-- Every singleton `{φ}` with `φ ∈ ℳ` is a bounded set of forms. -/
theorem isBoundedFormSet_singleton {M : Set (SesquilinearForm A)}
    {φ : SesquilinearForm A} (hφ : φ ∈ M) : IsBoundedFormSet M {φ} :=
  ⟨Set.singleton_subset_iff.mpr hφ, fun _ ↦ by simp⟩

/-- A finite union of bounded sets of forms is bounded. -/
theorem isBoundedFormSet_biUnion_finset {ι : Type*} {M : Set (SesquilinearForm A)}
    (s : Finset ι) (F : ι → Set (SesquilinearForm A))
    (hF : ∀ i ∈ s, IsBoundedFormSet M (F i)) : IsBoundedFormSet M (⋃ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using isBoundedFormSet_empty M
  | insert i s _ ih =>
    rw [Finset.set_biUnion_insert]
    exact isBoundedFormSet_union (hF i (Finset.mem_insert_self i s))
      (ih fun j hj ↦ hF j (Finset.mem_insert_of_mem hj))

/-- For `ℱ ∈ 𝔉`, `{φ(a, a)^{1/2} : φ ∈ ℱ}` is bounded above. -/
theorem bddAbove_sqrt_image_of_isBoundedFormSet {M F : Set (SesquilinearForm A)}
    (hF : IsBoundedFormSet M F) (a : A) :
    BddAbove (Set.image (fun φ : SesquilinearForm A ↦ Real.sqrt (φ a a).re) F) := by
  rcases hF.2 a with ⟨C, hC⟩
  exact ⟨Real.sqrt C, fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ Real.sqrt_le_sqrt (hC ⟨φ, hφ, rfl⟩)⟩

/-- `p^ℱ(a) ≥ 0` for every subset `ℱ` and `a ∈ A`. -/
theorem pUpperVal_nonneg (F : Set (SesquilinearForm A)) (a : A) : 0 ≤ pUpperVal F a := by
  rw [pUpperVal_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ Real.sqrt_nonneg _

@[simp]
theorem pUpperVal_empty (a : A) : pUpperVal (∅ : Set (SesquilinearForm A)) a = 0 := by
  rw [pUpperVal_def]; simp

@[simp]
theorem pUpperVal_singleton (φ : SesquilinearForm A) (a : A) :
    pUpperVal ({φ} : Set (SesquilinearForm A)) a = Real.sqrt (φ a a).re := by
  rw [pUpperVal_def]; simp

/-- For `ℱ ∈ 𝔉` and `φ ∈ ℱ`, `φ(a, a)^{1/2} ≤ p^ℱ(a)`. -/
theorem le_pUpperVal {M F : Set (SesquilinearForm A)}
    (hF : IsBoundedFormSet M F) {φ : SesquilinearForm A} (hφ : φ ∈ F) (a : A) :
    Real.sqrt (φ a a).re ≤ pUpperVal F a := by
  rw [pUpperVal_def]
  exact le_csSup (bddAbove_sqrt_image_of_isBoundedFormSet hF a) ⟨φ, hφ, rfl⟩

/-- Upper bound criterion for `p^ℱ(a)`. -/
theorem pUpperVal_le {F : Set (SesquilinearForm A)} {a : A} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ φ ∈ F, Real.sqrt (φ a a).re ≤ C) : pUpperVal F a ≤ C := by
  rw [pUpperVal_def]; exact Real.sSup_le (fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ h φ hφ) hC

/-- Monotonicity of `p^ℱ(a)` in `ℱ`. -/
theorem pUpperVal_mono {M F G : Set (SesquilinearForm A)}
    (hFG : F ⊆ G) (hG : IsBoundedFormSet M G) (a : A) : pUpperVal F a ≤ pUpperVal G a :=
  pUpperVal_le (pUpperVal_nonneg G a) (fun _ hφ ↦ le_pUpperVal hG (hFG hφ) a)

end BasicFormSets

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-! ## Lemma 5.2 and Form Seminorms -/

/-- Lemma 5.2(a) (`lemma1`, `main.tex:771-773`): `p^ℱ` is a `ℂ`-seminorm on `A` for `ℱ ∈ 𝔉`. -/
noncomputable def pUpperSeminorm [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) {F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F) :
    Seminorm ℂ A :=
  sSupSeminorm (fun φ : F ↦ formSeminorm φ.1 (hM (hF.1 φ.2))) Set.univ fun a ↦ by
    obtain ⟨C, hC⟩ := bddAbove_sqrt_image_of_isBoundedFormSet hF a
    refine ⟨C, fun _ ⟨φ, _, hr⟩ ↦ hr ▸ ?_⟩
    dsimp only
    rw [formSeminorm_apply]
    exact hC ⟨φ.1, φ.2, rfl⟩

@[simp]
theorem pUpperSeminorm_apply [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ QA (A₀ := A₀)) {F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F) (a : A) :
    pUpperSeminorm hM hF a = pUpperVal F a := by
  rw [pUpperSeminorm, sSupSeminorm, pUpperVal_def]
  change sSup _ = _
  congr 1; ext r; simp [formSeminorm_apply]

/-- Lemma 5.2(b) (`lemma1`, `main.tex:774`): If `ℳ` is balanced and `ℱ ∈ 𝔉`, then `ℱ^x ∈ 𝔉`. -/
theorem isBoundedFormSet_shiftFormSet [QuasiStarAlgebra A A₀] {M F : Set (SesquilinearForm A)}
    (hM : IsBalanced (A₀ := A₀) M) (hF : IsBoundedFormSet M F) (x : A₀) :
    IsBoundedFormSet M (shiftFormSet (A₀ := A₀) F x) := by
  refine ⟨fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ (isBalanced_iff.mp hM).2 φ (hF.1 hφ) x, fun a ↦ ?_⟩
  rw [shiftFormSet_def, Set.image_image]; simpa [shiftForm_apply] using hF.2 (qrmul a x)

/-- Lemma 5.2(c) (`lemma1`, `main.tex:775-776`): `p^ℱ(a x) = p^{ℱ^x}(a)` for `a ∈ A, x ∈ A₀`. -/
theorem pUpperVal_qrmul [QuasiStarAlgebra A A₀] (F : Set (SesquilinearForm A))
    (a : A) (x : A₀) :
    pUpperVal F (qrmul a x) = pUpperVal (shiftFormSet (A₀ := A₀) F x) a := by
  rw [pUpperVal_def, pUpperVal_def, shiftFormSet_def, Set.image_image]
  congr 1; ext r; simp [shiftForm_apply]

/-- Continuity bound for `π^∘_φ` (`main.tex:868-871`): `φ(a x, a x)^{1/2} ≤ p^{ℱ^x}(a)`. -/
theorem sqrt_form_qrmul_le_pUpperVal_shift [QuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F)
    {φ : SesquilinearForm A} (hφ : φ ∈ F) (a : A) (x : A₀) :
    Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤ pUpperVal (shiftFormSet (A₀ := A₀) F x) a := by
  rw [← pUpperVal_qrmul]; exact le_pUpperVal hF hφ (qrmul a x)

/-- The star-composed seminorm `a ↦ p(a*)`. -/
def starSeminorm (p : Seminorm ℂ A) : Seminorm ℂ A where
  toFun a := p (star a)
  map_zero' := by simp
  add_le' a b := by rw [star_add]; exact map_add_le_add p (star a) (star b)
  neg' a := by rw [star_neg]; exact map_neg_eq_map p (star a)
  smul' c a := by rw [star_smul, map_smul_eq_mul, norm_star]

@[simp]
theorem starSeminorm_apply (p : Seminorm ℂ A) (a : A) : starSeminorm p a = p (star a) := by rfl

/-- Weak form seminorm `a ↦ |φ(a x, y)|` (`main.tex:748`). -/
noncomputable def weakFormSeminorm [QuasiStarAlgebra A A₀]
    (φ : SesquilinearForm A) (x y : A₀) : Seminorm ℂ A where
  toFun a := ‖φ (qrmul a x) (y : A)‖
  map_zero' := by simp
  add_le' a b := by
    simpa [qrmul_add_left] using norm_add_le (φ (qrmul a x) (y : A)) (φ (qrmul b x) (y : A))
  neg' a := by simp
  smul' c a := by simp

@[simp]
theorem weakFormSeminorm_apply [QuasiStarAlgebra A A₀]
    (φ : SesquilinearForm A) (x y : A₀) (a : A) :
    weakFormSeminorm φ x y a = ‖φ (qrmul a x) (y : A)‖ := by rfl

/-- Strong\* form seminorm `a ↦ max {φ(a, a)^{1/2}, φ(a*, a*)^{1/2}}` (`main.tex:752`). -/
noncomputable def formStarSeminorm [QuasiStarAlgebra A A₀]
    (φ : SesquilinearForm A) (hφ : φ ∈ QA (A₀ := A₀)) : Seminorm ℂ A :=
  formSeminorm φ hφ ⊔ starSeminorm (formSeminorm φ hφ)

@[simp]
theorem formStarSeminorm_apply [QuasiStarAlgebra A A₀]
    (φ : SesquilinearForm A) (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    formStarSeminorm φ hφ a = max (formSeminorm φ hφ a) (formSeminorm φ hφ (star a)) := by rfl

/-- Bound `p_ℱ(a) ≤ p^ℱ(e) · p^ℱ(a)` (`main.tex:798`). -/
theorem pLowerVal_le_mul_pUpperVal [UnitalQuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    (hF : IsBoundedFormSet M F) (a : A) :
    pLowerVal (A₀ := A₀) F a ≤ pUpperVal F (qunit A A₀ : A) * pUpperVal F a := by
  rw [pLowerVal_def]
  refine Real.sSup_le ?_ (mul_nonneg (pUpperVal_nonneg F _) (pUpperVal_nonneg F a))
  rintro _ ⟨φ, hφ, rfl⟩
  calc
    ‖φ a (qunit A A₀ : A)‖
        ≤ Real.sqrt (φ a a).re * Real.sqrt (φ (qunit A A₀ : A) (qunit A A₀ : A)).re :=
          QA_cauchy_schwarz (hM (hF.1 hφ)) a _
    _ = Real.sqrt (φ (qunit A A₀ : A) (qunit A A₀ : A)).re * Real.sqrt (φ a a).re := mul_comm _ _
    _ ≤ pUpperVal F (qunit A A₀ : A) * pUpperVal F a :=
        mul_le_mul (le_pUpperVal hF hφ _) (le_pUpperVal hF hφ a)
          (Real.sqrt_nonneg _) (pUpperVal_nonneg F _)

/-- Boundedness above of `{|φ(a, e)| : φ ∈ ℱ}` for `ℱ ∈ 𝔉`. -/
theorem bddAbove_lower_image_of_isBoundedFormSet [UnitalQuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    (hF : IsBoundedFormSet M F) (a : A) :
    BddAbove (Set.image (fun φ : SesquilinearForm A ↦ ‖φ a (qunit A A₀ : A)‖) F) := by
  refine ⟨pUpperVal F (qunit A A₀ : A) * pUpperVal F a, fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ ?_⟩
  calc
    ‖φ a (qunit A A₀ : A)‖
        ≤ Real.sqrt (φ a a).re * Real.sqrt (φ (qunit A A₀ : A) (qunit A A₀ : A)).re :=
          QA_cauchy_schwarz (hM (hF.1 hφ)) a _
    _ = Real.sqrt (φ (qunit A A₀ : A) (qunit A A₀ : A)).re * Real.sqrt (φ a a).re := mul_comm _ _
    _ ≤ pUpperVal F (qunit A A₀ : A) * pUpperVal F a :=
        mul_le_mul (le_pUpperVal hF hφ _) (le_pUpperVal hF hφ a)
          (Real.sqrt_nonneg _) (pUpperVal_nonneg F _)

/-- `p_ℱ(a) ≥ 0` for every subset `ℱ` and `a ∈ A`. -/
theorem pLowerVal_nonneg [UnitalQuasiStarAlgebra A A₀]
    (F : Set (SesquilinearForm A)) (a : A) : 0 ≤ pLowerVal (A₀ := A₀) F a := by
  rw [pLowerVal_def]; exact Real.sSup_nonneg fun _ ⟨_, _, hr⟩ ↦ hr ▸ norm_nonneg _

/-- For `ℱ ∈ 𝔉` and `φ ∈ ℱ`, `|φ(a, e)| ≤ p_ℱ(a)`. -/
theorem le_pLowerVal [UnitalQuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    (hF : IsBoundedFormSet M F) {φ : SesquilinearForm A} (hφ : φ ∈ F) (a : A) :
    ‖φ a (qunit A A₀ : A)‖ ≤ pLowerVal (A₀ := A₀) F a := by
  rw [pLowerVal_def]
  exact le_csSup (bddAbove_lower_image_of_isBoundedFormSet hM hF a) ⟨φ, hφ, rfl⟩

/-- Upper bound criterion for `p_ℱ(a)`. -/
theorem pLowerVal_le [UnitalQuasiStarAlgebra A A₀]
    {F : Set (SesquilinearForm A)} {a : A} {C : ℝ}
    (hC : 0 ≤ C) (h : ∀ φ ∈ F, ‖φ a (qunit A A₀ : A)‖ ≤ C) : pLowerVal (A₀ := A₀) F a ≤ C := by
  rw [pLowerVal_def]; exact Real.sSup_le (fun _ ⟨φ, hφ, hr⟩ ↦ hr ▸ h φ hφ) hC

/-- The seminorm `p_ℱ(a) = sup_{φ ∈ ℱ} |φ(a, e)|` (`main.tex:796, 807`). -/
noncomputable def pLowerSeminorm [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    {F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F) : Seminorm ℂ A :=
  sSupSeminorm (fun φ : F ↦ weakFormSeminorm φ.1 (qunit A A₀) (qunit A A₀)) Set.univ fun a ↦ by
    obtain ⟨C, hC⟩ := bddAbove_lower_image_of_isBoundedFormSet hM hF a
    refine ⟨C, fun _ ⟨φ, _, hr⟩ ↦ hr ▸ ?_⟩
    simpa [weakFormSeminorm_apply, qrmul_qunit] using hC ⟨φ.1, φ.2, rfl⟩

@[simp]
theorem pLowerSeminorm_apply [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    {F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F) (a : A) :
    pLowerSeminorm hM hF a = pLowerVal (A₀ := A₀) F a := by
  rw [pLowerSeminorm, sSupSeminorm, pLowerVal_def]
  change sSup _ = _
  congr 1; ext r; simp [weakFormSeminorm_apply, qrmul_qunit]

/-- The star-symmetrized seminorm `p^ℱ_*(a) = max {p^ℱ(a), p^ℱ(a*)}` (`main.tex:823`). -/
noncomputable def pStarSeminorm [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    {F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F) : Seminorm ℂ A :=
  pUpperSeminorm hM hF ⊔ starSeminorm (pUpperSeminorm hM hF)

@[simp]
theorem pStarSeminorm_apply [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    {F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F) (a : A) :
    pStarSeminorm hM hF a = pStarVal F a := by
  rw [pStarSeminorm, Seminorm.sup_apply, pUpperSeminorm_apply, starSeminorm_apply,
    pUpperSeminorm_apply, pStarVal_def]

/-! ## The Six Seminorm Families, Topologies, and Canonical Uniformities -/

/-- The weak seminorm family generating `τ^ℳ_w` (`main.tex:747-748`). -/
noncomputable def tauWeakSeminorms [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    SeminormFamily ℂ A (M × A₀ × A₀) := fun i ↦ weakFormSeminorm i.1.1 i.2.1 i.2.2

/-- The topology `τ^ℳ_w` (`main.tex:747`). -/
@[instance_reducible] noncomputable def tauWeakTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) : TopologicalSpace A :=
  (tauWeakSeminorms (A₀ := A₀) M).moduleFilterBasis.topology

theorem withSeminorms_tauWeak [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    @WithSeminorms ℂ A (M × A₀ × A₀) _ _ _ (tauWeakSeminorms (A₀ := A₀) M)
      (tauWeakTopology (A₀ := A₀) M) :=
  @WithSeminorms.mk ℂ A (M × A₀ × A₀) _ _ _
    (tauWeakSeminorms (A₀ := A₀) M) (tauWeakTopology (A₀ := A₀) M) rfl

theorem isTopologicalAddGroup_tauWeak [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    @IsTopologicalAddGroup A (tauWeakTopology (A₀ := A₀) M) _ :=
  isTopologicalAddGroup_of_withSeminorms (withSeminorms_tauWeak (A₀ := A₀) M)

theorem continuousSMul_tauWeak [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    @ContinuousSMul ℂ A _ _ (tauWeakTopology (A₀ := A₀) M) :=
  continuousSMul_of_withSeminorms (withSeminorms_tauWeak (A₀ := A₀) M)

theorem locallyConvexSpace_tauWeak [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    @LocallyConvexSpace ℝ A _ _ _ (Module.complexToReal A) (tauWeakTopology (A₀ := A₀) M) :=
  locallyConvexSpace_of_withSeminorms (withSeminorms_tauWeak (A₀ := A₀) M)

/-- The canonical additive uniformity for `τ^ℳ_w`. -/
@[instance_reducible] noncomputable def tauWeakUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) : UniformSpace A :=
  @IsTopologicalAddGroup.rightUniformSpace A _ (tauWeakTopology (A₀ := A₀) M)
    (isTopologicalAddGroup_tauWeak (A₀ := A₀) M)

/-- The strong seminorm family generating `τ^ℳ_s` (`main.tex:749-750`). -/
noncomputable def tauStrongSeminorms [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : SeminormFamily ℂ A M :=
  fun φ ↦ formSeminorm φ.1 (hM φ.2)

/-- The topology `τ^ℳ_s` (`main.tex:749`). -/
@[instance_reducible] noncomputable def tauStrongTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : TopologicalSpace A :=
  (tauStrongSeminorms (A₀ := A₀) M hM).moduleFilterBasis.topology

theorem withSeminorms_tauStrong [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @WithSeminorms ℂ A M _ _ _ (tauStrongSeminorms (A₀ := A₀) M hM)
      (tauStrongTopology (A₀ := A₀) M hM) :=
  @WithSeminorms.mk ℂ A M _ _ _
    (tauStrongSeminorms (A₀ := A₀) M hM) (tauStrongTopology (A₀ := A₀) M hM) rfl

theorem isTopologicalAddGroup_tauStrong [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @IsTopologicalAddGroup A (tauStrongTopology (A₀ := A₀) M hM) _ :=
  isTopologicalAddGroup_of_withSeminorms (withSeminorms_tauStrong (A₀ := A₀) M hM)

theorem continuousSMul_tauStrong [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @ContinuousSMul ℂ A _ _ (tauStrongTopology (A₀ := A₀) M hM) :=
  continuousSMul_of_withSeminorms (withSeminorms_tauStrong (A₀ := A₀) M hM)

theorem locallyConvexSpace_tauStrong [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @LocallyConvexSpace ℝ A _ _ _ (Module.complexToReal A) (tauStrongTopology (A₀ := A₀) M hM) :=
  locallyConvexSpace_of_withSeminorms (withSeminorms_tauStrong (A₀ := A₀) M hM)

/-- The canonical additive uniformity for `τ^ℳ_s`. -/
@[instance_reducible] noncomputable def tauStrongUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : UniformSpace A :=
  @IsTopologicalAddGroup.rightUniformSpace A _ (tauStrongTopology (A₀ := A₀) M hM)
    (isTopologicalAddGroup_tauStrong (A₀ := A₀) M hM)

/-- The strong\* seminorm family generating `τ^ℳ_{s*}` (`main.tex:751-752`). -/
noncomputable def tauStrongStarSeminorms [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : SeminormFamily ℂ A M :=
  fun φ ↦ formStarSeminorm φ.1 (hM φ.2)

/-- The topology `τ^ℳ_{s*}` (`main.tex:751`). -/
@[instance_reducible] noncomputable def tauStrongStarTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : TopologicalSpace A :=
  (tauStrongStarSeminorms (A₀ := A₀) M hM).moduleFilterBasis.topology

theorem withSeminorms_tauStrongStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @WithSeminorms ℂ A M _ _ _ (tauStrongStarSeminorms (A₀ := A₀) M hM)
      (tauStrongStarTopology (A₀ := A₀) M hM) :=
  @WithSeminorms.mk ℂ A M _ _ _
    (tauStrongStarSeminorms (A₀ := A₀) M hM) (tauStrongStarTopology (A₀ := A₀) M hM) rfl

theorem isTopologicalAddGroup_tauStrongStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @IsTopologicalAddGroup A (tauStrongStarTopology (A₀ := A₀) M hM) _ :=
  isTopologicalAddGroup_of_withSeminorms (withSeminorms_tauStrongStar (A₀ := A₀) M hM)

theorem continuousSMul_tauStrongStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @ContinuousSMul ℂ A _ _ (tauStrongStarTopology (A₀ := A₀) M hM) :=
  continuousSMul_of_withSeminorms (withSeminorms_tauStrongStar (A₀ := A₀) M hM)

theorem locallyConvexSpace_tauStrongStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @LocallyConvexSpace ℝ A _ _ _ (Module.complexToReal A)
      (tauStrongStarTopology (A₀ := A₀) M hM) :=
  locallyConvexSpace_of_withSeminorms (withSeminorms_tauStrongStar (A₀ := A₀) M hM)

/-- The canonical additive uniformity for `τ^ℳ_{s*}`. -/
@[instance_reducible] noncomputable def tauStrongStarUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : UniformSpace A :=
  @IsTopologicalAddGroup.rightUniformSpace A _ (tauStrongStarTopology (A₀ := A₀) M hM)
    (isTopologicalAddGroup_tauStrongStar (A₀ := A₀) M hM)

/-- The upper uniform seminorm family `{p^ℱ : ℱ ∈ 𝔉}` generating `τ^𝔉` (`main.tex:790`). -/
noncomputable def tauFormUpperSeminorms [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    SeminormFamily ℂ A (BoundedFormSets M) :=
  fun F ↦ pUpperSeminorm hM (mem_boundedFormSets_iff.mp F.2)

/-- The locally convex topology `τ^𝔉` (`main.tex:790`). -/
@[instance_reducible] noncomputable def tauFormUpperTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : TopologicalSpace A :=
  (tauFormUpperSeminorms (A₀ := A₀) M hM).moduleFilterBasis.topology

theorem withSeminorms_tauFormUpper [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @WithSeminorms ℂ A (BoundedFormSets M) _ _ _ (tauFormUpperSeminorms (A₀ := A₀) M hM)
      (tauFormUpperTopology (A₀ := A₀) M hM) :=
  @WithSeminorms.mk ℂ A (BoundedFormSets M) _ _ _
    (tauFormUpperSeminorms (A₀ := A₀) M hM) (tauFormUpperTopology (A₀ := A₀) M hM) rfl

theorem isTopologicalAddGroup_tauFormUpper [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @IsTopologicalAddGroup A (tauFormUpperTopology (A₀ := A₀) M hM) _ :=
  isTopologicalAddGroup_of_withSeminorms (withSeminorms_tauFormUpper (A₀ := A₀) M hM)

theorem continuousSMul_tauFormUpper [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @ContinuousSMul ℂ A _ _ (tauFormUpperTopology (A₀ := A₀) M hM) :=
  continuousSMul_of_withSeminorms (withSeminorms_tauFormUpper (A₀ := A₀) M hM)

theorem locallyConvexSpace_tauFormUpper [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @LocallyConvexSpace ℝ A _ _ _ (Module.complexToReal A)
      (tauFormUpperTopology (A₀ := A₀) M hM) :=
  locallyConvexSpace_of_withSeminorms (withSeminorms_tauFormUpper (A₀ := A₀) M hM)

/-- The canonical additive uniformity for `τ^𝔉`. -/
@[instance_reducible] noncomputable def tauFormUpperUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : UniformSpace A :=
  @IsTopologicalAddGroup.rightUniformSpace A _ (tauFormUpperTopology (A₀ := A₀) M hM)
    (isTopologicalAddGroup_tauFormUpper (A₀ := A₀) M hM)

/-- The lower uniform seminorm family `{p_ℱ : ℱ ∈ 𝔉}` generating `τ_𝔉` (`main.tex:807`). -/
noncomputable def tauFormLowerSeminorms [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    SeminormFamily ℂ A (BoundedFormSets M) :=
  fun F ↦ pLowerSeminorm (A₀ := A₀) hM (mem_boundedFormSets_iff.mp F.2)

/-- The locally convex topology `τ_𝔉` (`main.tex:807`). -/
@[instance_reducible] noncomputable def tauFormLowerTopology [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : TopologicalSpace A :=
  (tauFormLowerSeminorms (A₀ := A₀) M hM).moduleFilterBasis.topology

theorem withSeminorms_tauFormLower [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @WithSeminorms ℂ A (BoundedFormSets M) _ _ _ (tauFormLowerSeminorms (A₀ := A₀) M hM)
      (tauFormLowerTopology (A₀ := A₀) M hM) :=
  @WithSeminorms.mk ℂ A (BoundedFormSets M) _ _ _
    (tauFormLowerSeminorms (A₀ := A₀) M hM) (tauFormLowerTopology (A₀ := A₀) M hM) rfl

theorem isTopologicalAddGroup_tauFormLower [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @IsTopologicalAddGroup A (tauFormLowerTopology (A₀ := A₀) M hM) _ :=
  isTopologicalAddGroup_of_withSeminorms (withSeminorms_tauFormLower (A₀ := A₀) M hM)

theorem continuousSMul_tauFormLower [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @ContinuousSMul ℂ A _ _ (tauFormLowerTopology (A₀ := A₀) M hM) :=
  continuousSMul_of_withSeminorms (withSeminorms_tauFormLower (A₀ := A₀) M hM)

theorem locallyConvexSpace_tauFormLower [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @LocallyConvexSpace ℝ A _ _ _ (Module.complexToReal A)
      (tauFormLowerTopology (A₀ := A₀) M hM) :=
  locallyConvexSpace_of_withSeminorms (withSeminorms_tauFormLower (A₀ := A₀) M hM)

/-- The canonical additive uniformity for `τ_𝔉`. -/
@[instance_reducible] noncomputable def tauFormLowerUniformSpace [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : UniformSpace A :=
  @IsTopologicalAddGroup.rightUniformSpace A _ (tauFormLowerTopology (A₀ := A₀) M hM)
    (isTopologicalAddGroup_tauFormLower (A₀ := A₀) M hM)

/-- The star-symmetrized uniform seminorm family `{p^ℱ_* : ℱ ∈ 𝔉}` generating `τ^𝔉_*`
(`main.tex:822-823`). -/
noncomputable def tauFormStarSeminorms [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    SeminormFamily ℂ A (BoundedFormSets M) :=
  fun F ↦ pStarSeminorm hM (mem_boundedFormSets_iff.mp F.2)

/-- The locally convex topology `τ^𝔉_*` (`main.tex:822`). -/
@[instance_reducible] noncomputable def tauFormStarTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : TopologicalSpace A :=
  (tauFormStarSeminorms (A₀ := A₀) M hM).moduleFilterBasis.topology

theorem withSeminorms_tauFormStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @WithSeminorms ℂ A (BoundedFormSets M) _ _ _ (tauFormStarSeminorms (A₀ := A₀) M hM)
      (tauFormStarTopology (A₀ := A₀) M hM) :=
  @WithSeminorms.mk ℂ A (BoundedFormSets M) _ _ _
    (tauFormStarSeminorms (A₀ := A₀) M hM) (tauFormStarTopology (A₀ := A₀) M hM) rfl

theorem isTopologicalAddGroup_tauFormStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @IsTopologicalAddGroup A (tauFormStarTopology (A₀ := A₀) M hM) _ :=
  isTopologicalAddGroup_of_withSeminorms (withSeminorms_tauFormStar (A₀ := A₀) M hM)

theorem continuousSMul_tauFormStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @ContinuousSMul ℂ A _ _ (tauFormStarTopology (A₀ := A₀) M hM) :=
  continuousSMul_of_withSeminorms (withSeminorms_tauFormStar (A₀ := A₀) M hM)

theorem locallyConvexSpace_tauFormStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @LocallyConvexSpace ℝ A _ _ _ (Module.complexToReal A)
      (tauFormStarTopology (A₀ := A₀) M hM) :=
  locallyConvexSpace_of_withSeminorms (withSeminorms_tauFormStar (A₀ := A₀) M hM)

/-- The canonical additive uniformity for `τ^𝔉_*`. -/
@[instance_reducible] noncomputable def tauFormStarUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) : UniformSpace A :=
  @IsTopologicalAddGroup.rightUniformSpace A _ (tauFormStarTopology (A₀ := A₀) M hM)
    (isTopologicalAddGroup_tauFormStar (A₀ := A₀) M hM)

private def starSemilinear : A →ₛₗ[starRingEnd ℂ] A where
  toFun := star
  map_add' := star_add
  map_smul' := star_smul

/-- Involution `a ↦ a*` is continuous for `τ^𝔉_*`. -/
theorem continuous_star_tauFormStar [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @Continuous A A (tauFormStarTopology (A₀ := A₀) M hM)
      (tauFormStarTopology (A₀ := A₀) M hM) star :=
  WithSeminorms.continuous_of_isBounded (withSeminorms_tauFormStar M hM)
    (withSeminorms_tauFormStar M hM) (starSemilinear (A := A)) fun F ↦
    ⟨{F}, 1, fun a ↦ by
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, tauFormStarSeminorms]
      rw [pStarSeminorm_apply, pStarSeminorm_apply]
      change pStarVal F.1 (star a) ≤ pStarVal F.1 a
      rw [pStarVal_def, pStarVal_def, star_star, max_comm]⟩

/-! ### Section 6 Definitions: Strongly Well-Behaved Families & Quasi GA*-Algebras -/

/-- Definition 6.1 (`def:wbehaved`, `main.tex:929-938`): A family `ℳ ⊆ ℐ_{A₀}(A)` is *strongly
well-behaved* if:
- `(wb1)` `ℳ` is sufficient;
- `(wb2)` every `x ∈ A₀` is `ℳ`-bounded;
- `(wb3)` condition `(C)` holds;
- `(wb4)` `A` is `τ^𝔉_*`-complete. -/
structure IsStronglyWellBehaved [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) : Prop where
  /-- `(wb1)` `ℳ` is sufficient. -/
  sufficient : IsSufficient (A₀ := A₀) M
  /-- `(wb2)` Every `x ∈ A₀` is `ℳ`-bounded. -/
  subalgebra_mBounded : ∀ x : A₀, IsMBounded (A₀ := A₀) M (x : A)
  /-- `(wb3)` Condition `(C)` holds for `ℳ`. -/
  conditionC : ConditionC (A₀ := A₀) M
  /-- `(wb4)` `A` is complete with respect to `τ^𝔉_*`. -/
  complete :
    @CompleteSpace A (tauFormStarUniformSpace (A₀ := A₀) M (sufficient.1.1.trans IA_subset_QA))

/-- Definition 6.2 (`main.tex:939-941`): A locally convex quasi \*-algebra `(A[τ], A₀)` is a
*locally convex quasi GA\*-algebra* if there exists a strongly well-behaved family `ℳ ⊆ ℐ_{A₀}(A)`
such that `τ` is equivalent to `τ^𝔉_*` (`τ ≈ τ^𝔉_*`). -/
structure IsLocallyConvexQuasiGAStarAlgebra (B : Type u) [AddCommGroup B] [Module ℂ B]
    [StarAddMonoid B] [StarModule ℂ B] (B₀ : Submodule ℂ B) [QuasiStarAlgebra B B₀]
    [τ : TopologicalSpace B] : Prop where
  /-- `(B[τ], B₀)` is a locally convex quasi \*-algebra. -/
  locallyConvex : IsLocallyConvexQuasiStarAlgebra B B₀
  /-- Existence of a strongly well-behaved family `ℳ ⊆ ℐ_{B₀}(B)` with `τ = τ^𝔉_*`. -/
  exists_wellBehaved : ∃ (M : Set (SesquilinearForm B)) (hM : IsStronglyWellBehaved (A₀ := B₀) M),
    τ = tauFormStarTopology (A₀ := B₀) M (hM.sufficient.1.1.trans IA_subset_QA)

/-- In a locally convex quasi GA\*-algebra `(B[τ], B₀)`, the involution `star : B → B` is
globally `τ`-continuous (`τ = τ^𝔉_*`). -/
theorem IsLocallyConvexQuasiGAStarAlgebra.continuous_star {B : Type u} [AddCommGroup B]
    [Module ℂ B] [StarAddMonoid B] [StarModule ℂ B] {B₀ : Submodule ℂ B}
    [QuasiStarAlgebra B B₀] [TopologicalSpace B]
    (hGA : IsLocallyConvexQuasiGAStarAlgebra B B₀) :
    Continuous (star : B → B) := by
  rcases hGA.exists_wellBehaved with ⟨M, hM, htop⟩
  exact htop ▸ continuous_star_tauFormStar (A₀ := B₀) M (hM.sufficient.1.1.trans IA_subset_QA)

/-! ### Hausdorffness for Sufficient Families (`main.tex:789-790`) -/

/-- When `ℳ` is sufficient, `τ^ℳ_s` is Hausdorff (`T2Space`). -/
theorem t2Space_tauStrong [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) :
    @T2Space A (tauStrongTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) := by
  refine t2Space_of_separating_seminorms (withSeminorms_tauStrong M _) fun a ha ↦ ?_
  rcases hM.2 a ha with ⟨φ, hφ, hpos⟩
  exact ⟨⟨φ, hφ⟩, by simpa [tauStrongSeminorms] using ne_of_gt (Real.sqrt_pos.mpr hpos)⟩

/-- When `ℳ` is sufficient, `τ^ℳ_{s*}` is Hausdorff (`T2Space`). -/
theorem t2Space_tauStrongStar [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) :
    @T2Space A (tauStrongStarTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) := by
  refine t2Space_of_separating_seminorms (withSeminorms_tauStrongStar M _) fun a ha ↦ ?_
  rcases hM.2 a ha with ⟨φ, hφ, hpos⟩
  refine ⟨⟨φ, hφ⟩, ne_of_gt ?_⟩
  rw [tauStrongStarSeminorms, formStarSeminorm_apply, formSeminorm_apply]
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hpos) (le_max_left _ _)

/-- When `ℳ` is sufficient, `τ^𝔉` is Hausdorff (`main.tex:789-790`). -/
theorem t2Space_tauFormUpper [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) :
    @T2Space A (tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  refine t2Space_of_separating_seminorms (withSeminorms_tauFormUpper M hM_QA) fun a ha ↦ ?_
  rcases hM.2 a ha with ⟨φ, hφ, hpos⟩
  refine ⟨⟨{φ}, isBoundedFormSet_singleton hφ⟩, ?_⟩
  change pUpperSeminorm hM_QA (isBoundedFormSet_singleton hφ) a ≠ 0
  rw [pUpperSeminorm_apply, pUpperVal_singleton]
  exact ne_of_gt (Real.sqrt_pos.mpr hpos)

/-- When `ℳ` is sufficient, `τ^𝔉_*` is Hausdorff (`T2Space`). -/
theorem t2Space_tauFormStar [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) :
    @T2Space A (tauFormStarTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  refine t2Space_of_separating_seminorms (withSeminorms_tauFormStar M hM_QA) fun a ha ↦ ?_
  rcases hM.2 a ha with ⟨φ, hφ, hpos⟩
  refine ⟨⟨{φ}, isBoundedFormSet_singleton hφ⟩, ne_of_gt ?_⟩
  change 0 < pStarSeminorm hM_QA (isBoundedFormSet_singleton hφ) a
  rw [pStarSeminorm_apply, pStarVal_def, pUpperVal_singleton]
  exact lt_of_lt_of_le (Real.sqrt_pos.mpr hpos) (le_max_left _ _)

/-! ## Properties of `p_ℱ`, Remark 5.3, Proposition 5.4, and Topology Comparisons -/

/-- `p_ℱ(a*) = p_ℱ(a)` (`main.tex:800`). -/
theorem pLowerVal_star [UnitalQuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀)) (hFM : F ⊆ M) (a : A) :
    pLowerVal (A₀ := A₀) F (star a) = pLowerVal (A₀ := A₀) F a := by
  have heq : ∀ φ ∈ F, ‖φ (star a) (qunit A A₀ : A)‖ = ‖φ a (qunit A A₀ : A)‖ := fun φ hφ ↦ by
    have hφQA := hM (hFM hφ)
    have h1 : φ (star a) (qunit A A₀ : A) = star (φ a (qunit A A₀ : A)) := by
      calc
        φ (star a) (qunit A A₀ : A)
            = φ (qrmul (star a) (qunit A A₀)) (qunit A A₀ : A) := by rw [qrmul_qunit]
        _ = φ (qunit A A₀ : A) (qrmul (star (star a)) (qunit A A₀)) :=
            hφQA.2 (star a) (qunit A A₀) (qunit A A₀)
        _ = φ (qunit A A₀ : A) a := by rw [star_star, qrmul_qunit]
        _ = star (φ a (qunit A A₀ : A)) := QA_conj_symm hφQA _ _
    rw [h1, norm_star]
  rw [pLowerVal_def, pLowerVal_def]
  exact congrArg sSup (Set.image_congr heq)

/-- `p_ℱ(a x) ≤ p^ℱ(x) p^ℱ(a*)` (`main.tex:801`). -/
theorem pLowerVal_qrmul_le [UnitalQuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    (hF : IsBoundedFormSet M F) (a : A) (x : A₀) :
    pLowerVal (A₀ := A₀) F (qrmul a x) ≤ pUpperVal F (x : A) * pUpperVal F (star a) := by
  refine pLowerVal_le
    (mul_nonneg (pUpperVal_nonneg F (x : A)) (pUpperVal_nonneg F (star a))) fun φ hφ ↦ ?_
  have hφQA := hM (hF.1 hφ)
  have hinv : φ (qrmul a x) (qunit A A₀ : A) = φ (x : A) (star a) := by
    simpa [qrmul_qunit] using hφQA.2 a x (qunit A A₀)
  rw [hinv]
  exact (QA_cauchy_schwarz hφQA (x : A) (star a)).trans
    (mul_le_mul (le_pUpperVal hF hφ (x : A)) (le_pUpperVal hF hφ (star a))
      (Real.sqrt_nonneg _) (pUpperVal_nonneg F (x : A)))

/-- `p_ℱ(a* ◇ a) = p^ℱ(a)²` (`main.tex:802`). -/
theorem pLowerVal_star_weakMul_self [UnitalQuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    (hF : IsBoundedFormSet M F) {a c : A}
    (hc : IsWeakMul (A₀ := A₀) M (star a) a c) :
    pLowerVal (A₀ := A₀) F c = (pUpperVal F a) ^ 2 := by
  have hnorm_eq : ∀ φ ∈ F, ‖φ c (qunit A A₀ : A)‖ = (Real.sqrt (φ a a).re) ^ 2 := fun φ hφ ↦ by
    have hφQA := hM (hF.1 hφ)
    have hwm := hc φ (hF.1 hφ) (qunit A A₀) (qunit A A₀)
    simp only [qrmul_qunit, star_star] at hwm
    have hnn := QA_apply_self_re_nonneg hφQA a
    rw [← hwm]
    calc
      ‖φ a a‖ = ‖((φ a a).re : ℂ)‖ := by rw [← QA_apply_self_eq_re hφQA a]
      _ = (φ a a).re := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = (Real.sqrt (φ a a).re) ^ 2 := (Real.sq_sqrt hnn).symm
  apply le_antisymm
  · exact pLowerVal_le (sq_nonneg _) fun φ hφ ↦
      hnorm_eq φ hφ ▸ pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_pUpperVal hF hφ a) 2
  · have hle_sqrt : pUpperVal F a ≤ Real.sqrt (pLowerVal (A₀ := A₀) F c) :=
      pUpperVal_le (Real.sqrt_nonneg _) fun φ hφ ↦ by
        rw [← Real.sqrt_sq (Real.sqrt_nonneg _), ← hnorm_eq φ hφ]
        exact Real.sqrt_le_sqrt (le_pLowerVal hM hF hφ c)
    calc
      (pUpperVal F a) ^ 2 ≤ (Real.sqrt (pLowerVal (A₀ := A₀) F c)) ^ 2 :=
        pow_le_pow_left₀ (pUpperVal_nonneg F a) hle_sqrt 2
      _ = pLowerVal (A₀ := A₀) F c := Real.sq_sqrt (pLowerVal_nonneg F c)

/-- Remark 5.3 (`main.tex:810`): If `ℳ` is sufficient and `a* ◇ a = 0`, then
`p^ℱ(a) = 0` for every bounded set `ℱ ∈ 𝔉` and `a = 0`. -/
theorem remark_5_3 [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsSufficient (A₀ := A₀) M) {a : A}
    (ha : IsWeakMul (A₀ := A₀) M (star a) a 0) :
    (∀ F ∈ BoundedFormSets M, pUpperVal F a = 0) ∧ a = 0 := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  have hall : ∀ F ∈ BoundedFormSets M, pUpperVal F a = 0 := fun F hF ↦ by
    have hsq := pLowerVal_star_weakMul_self hM_QA hF ha
    have hzero : pLowerVal (A₀ := A₀) F 0 = 0 := by
      rw [← pLowerSeminorm_apply hM_QA hF, map_zero]
    rw [hzero] at hsq
    exact sq_eq_zero_iff.mp hsq.symm
  refine ⟨hall, ?_⟩
  by_contra hne
  rcases hM.2 a hne with ⟨φ, hφ, hpos⟩
  have h0 := hall {φ} (isBoundedFormSet_singleton hφ)
  rw [pUpperVal_singleton] at h0
  exact (ne_of_gt (Real.sqrt_pos.mpr hpos)) h0

/-- Involution `a ↦ a*` is continuous for `τ_𝔉`. -/
theorem continuous_star_tauFormLower [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @Continuous A A (tauFormLowerTopology (A₀ := A₀) M hM)
      (tauFormLowerTopology (A₀ := A₀) M hM) star :=
  WithSeminorms.continuous_of_isBounded (withSeminorms_tauFormLower M hM)
    (withSeminorms_tauFormLower M hM) (starSemilinear (A := A)) fun F ↦
    ⟨{F}, 1, fun a ↦ by
      simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, tauFormLowerSeminorms]
      rw [pLowerSeminorm_apply, pLowerSeminorm_apply]
      exact (pLowerVal_star hM F.2.1 a).le⟩

/-- Proposition 5.4(i) (`main.tex:813-815`): If `τ_𝔉 = τ^𝔉`, then `a ↦ a*` is `τ^𝔉`-continuous. -/
theorem prop_5_4_continuous_star [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    (heq : tauFormLowerTopology (A₀ := A₀) M hM = tauFormUpperTopology (A₀ := A₀) M hM) :
    @Continuous A A (tauFormUpperTopology (A₀ := A₀) M hM)
      (tauFormUpperTopology (A₀ := A₀) M hM) star :=
  heq ▸ continuous_star_tauFormLower M hM

/-- Proposition 5.4(ii) (`main.tex:816-817`): If `ℳ` is sufficient and `τ_𝔉 = τ^𝔉`, then for every
`ℱ ∈ 𝔉` there exists `𝒢 ∈ 𝔉` with `p_ℱ(a x) ≤ p^𝒢(a) p^𝒢(x)` for all `a ∈ A, x ∈ A₀`. -/
theorem prop_5_4_mul_bound [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (heq : tauFormLowerTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA) =
      tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) :
    ∀ F ∈ BoundedFormSets M, ∃ G ∈ BoundedFormSets M,
      ∀ (a : A) (x : A₀),
        pLowerVal (A₀ := A₀) F (qrmul a x) ≤ pUpperVal G a * pUpperVal G (x : A) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  let _ : TopologicalSpace A := tauFormUpperTopology (A₀ := A₀) M hM_QA
  have hU : WithSeminorms (tauFormUpperSeminorms (A₀ := A₀) M hM_QA) :=
    withSeminorms_tauFormUpper M hM_QA
  have hstar : Continuous (star : A → A) := prop_5_4_continuous_star hM_QA heq
  intro F hF
  have hFb : IsBoundedFormSet M F := mem_boundedFormSets_iff.mp hF
  have hcont_p : Continuous (starSeminorm (pUpperSeminorm (A₀ := A₀) hM_QA hFb)) :=
    (hU.continuous_seminorm ⟨F, hF⟩).comp hstar
  obtain ⟨s, C, _, hbound⟩ := Seminorm.bound_of_continuous hU _ hcont_p
  let H : Set (SesquilinearForm A) := ⋃ K ∈ s, (K : Set (SesquilinearForm A))
  have hH : IsBoundedFormSet M H :=
    isBoundedFormSet_biUnion_finset s (fun K ↦ (K : Set (SesquilinearForm A))) (fun K _ ↦ K.2)
  let y : A₀ := ((C : ℝ) : ℂ) • qunit A A₀
  have hHy : IsBoundedFormSet M (shiftFormSet (A₀ := A₀) H y) :=
    isBoundedFormSet_shiftFormSet hM.1 hH y
  let G : Set (SesquilinearForm A) := F ∪ shiftFormSet (A₀ := A₀) H y
  have hG : IsBoundedFormSet M G := isBoundedFormSet_union hFb hHy
  refine ⟨G, hG, fun a x ↦ ?_⟩
  have hsup_le : (s.sup (tauFormUpperSeminorms (A₀ := A₀) M hM_QA)) a ≤ pUpperVal H a :=
    Seminorm.finset_sup_apply_le (pUpperVal_nonneg H a) fun K hK ↦ by
      rw [tauFormUpperSeminorms, pUpperSeminorm_apply]
      exact pUpperVal_mono (Set.subset_biUnion_of_mem hK) hH a
  have hscale : pUpperVal (shiftFormSet (A₀ := A₀) H y) a = (C : ℝ) * pUpperVal H a := by
    rw [← pUpperVal_qrmul]
    change pUpperVal H (qrmul a (((C : ℝ) : ℂ) • qunit A A₀)) = _
    rw [qrmul_smul_right, qrmul_qunit]
    simpa [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg C.coe_nonneg] using
      map_smul_eq_mul (pUpperSeminorm (A₀ := A₀) hM_QA hH) ((C : ℝ) : ℂ) a
  have hstar_le : pUpperVal F (star a) ≤ pUpperVal (shiftFormSet (A₀ := A₀) H y) a := by
    have h1 : pUpperVal F (star a) ≤
        (C : ℝ) * (s.sup (tauFormUpperSeminorms (A₀ := A₀) M hM_QA)) a := by
      have hb := hbound a
      change (pUpperSeminorm (A₀ := A₀) hM_QA hFb) (star a) ≤
        (C : ℝ) * (s.sup (tauFormUpperSeminorms (A₀ := A₀) M hM_QA)) a at hb
      rwa [pUpperSeminorm_apply] at hb
    linarith [mul_le_mul_of_nonneg_left hsup_le C.coe_nonneg]
  calc
    pLowerVal (A₀ := A₀) F (qrmul a x)
        ≤ pUpperVal F (x : A) * pUpperVal F (star a) := pLowerVal_qrmul_le hM_QA hF a x
    _ ≤ pUpperVal G (x : A) * pUpperVal G a :=
        mul_le_mul (pUpperVal_mono Set.subset_union_left hG (x : A))
          (hstar_le.trans (pUpperVal_mono Set.subset_union_right hG a))
          (pUpperVal_nonneg F (star a)) (pUpperVal_nonneg G (x : A))
    _ = pUpperVal G a * pUpperVal G (x : A) := mul_comm _ _

/-- Proposition 5.4 (`main.tex:817`): Under `ℳ` sufficient and `τ_𝔉 = τ^𝔉`, right multiplication
`(a, x) ↦ a x` is jointly continuous from `A[τ^𝔉] × A₀[τ^𝔉]` into `A[τ^𝔉]`. -/
theorem prop_5_4_continuous_qrmul [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (heq : tauFormLowerTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA) =
      tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) :
    let _ := tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)
    Continuous (fun p : A × A₀ ↦ qrmul p.1 p.2) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  let _ : TopologicalSpace A := tauFormUpperTopology (A₀ := A₀) M hM_QA
  have hU : WithSeminorms (tauFormUpperSeminorms (A₀ := A₀) M hM_QA) :=
    withSeminorms_tauFormUpper M hM_QA
  have hL : @WithSeminorms ℂ A (BoundedFormSets M) _ _ _
      (tauFormLowerSeminorms (A₀ := A₀) M hM_QA) (tauFormUpperTopology (A₀ := A₀) M hM_QA) :=
    heq ▸ withSeminorms_tauFormLower M hM_QA
  rw [continuous_iff_continuousAt]
  rintro ⟨a₀, x₀⟩
  rw [ContinuousAt, hL.tendsto_nhds (fun p : A × A₀ ↦ qrmul p.1 p.2) (qrmul a₀ x₀)]
  intro F ε hε
  obtain ⟨G, hG, hmul⟩ := prop_5_4_mul_bound hM heq F.1 F.2
  let M₁ : ℝ := pUpperVal G (x₀ : A) + 1
  let M₂ : ℝ := pUpperVal G a₀ + 1
  have hM₁ : 0 < M₁ := by linarith [pUpperVal_nonneg G (x₀ : A)]
  have hM₂ : 0 < M₂ := by linarith [pUpperVal_nonneg G a₀]
  let δ : ℝ := min (Real.sqrt (ε / 3)) (min (ε / (3 * M₁)) (ε / (3 * M₂)))
  have hδ : 0 < δ := lt_min (Real.sqrt_pos.mpr (by linarith))
    (lt_min (div_pos hε (by positivity)) (div_pos hε (by positivity)))
  have hball_mem : ∀ z : A, {b : A | pUpperVal G (b - z) < δ} ∈ 𝓝 z := fun z ↦ by
    rw [(hU.hasBasis_ball (x := z)).mem_iff]
    exact ⟨({⟨G, hG⟩}, δ), hδ, fun b hb' ↦ by
      simpa [tauFormUpperSeminorms, pUpperSeminorm_apply] using hb'⟩
  have hprod : {a : A | pUpperVal G (a - a₀) < δ} ×ˢ
      {x : A₀ | pUpperVal G ((x : A) - (x₀ : A)) < δ} ∈ 𝓝 (a₀, x₀) := by
    rw [nhds_prod_eq]
    exact Filter.prod_mem_prod (hball_mem a₀) (continuous_subtype_val.continuousAt (hball_mem x₀))
  filter_upwards [hprod] with ⟨a, x⟩ ⟨ha, hx⟩
  change pUpperVal G (a - a₀) < δ at ha
  change pUpperVal G ((x : A) - (x₀ : A)) < δ at hx
  let p := pLowerSeminorm (A₀ := A₀) hM_QA (mem_boundedFormSets_iff.mp F.2)
  change p (qrmul a x - qrmul a₀ x₀) < ε
  have hsplit : qrmul a x - qrmul a₀ x₀ =
      qrmul (a - a₀) (x - x₀) + qrmul (a - a₀) x₀ + qrmul a₀ (x - x₀) := by
    simp only [qrmul_sub_left, qrmul_sub_right]; abel
  rw [hsplit]
  have htri : p (qrmul (a - a₀) (x - x₀) + qrmul (a - a₀) x₀ + qrmul a₀ (x - x₀)) ≤
      p (qrmul (a - a₀) (x - x₀)) + p (qrmul (a - a₀) x₀) + p (qrmul a₀ (x - x₀)) := by
    linarith [map_add_le_add p (qrmul (a - a₀) (x - x₀) + qrmul (a - a₀) x₀) (qrmul a₀ (x - x₀)),
      map_add_le_add p (qrmul (a - a₀) (x - x₀)) (qrmul (a - a₀) x₀)]
  have ht1 : p (qrmul (a - a₀) (x - x₀)) < ε / 3 := by
    rw [pLowerSeminorm_apply]
    calc
      pLowerVal (A₀ := A₀) F.1 (qrmul (a - a₀) (x - x₀))
          ≤ pUpperVal G (a - a₀) * pUpperVal G ((x : A) - (x₀ : A)) := hmul (a - a₀) (x - x₀)
      _ < Real.sqrt (ε / 3) * Real.sqrt (ε / 3) :=
          mul_lt_mul'' (lt_of_lt_of_le ha (min_le_left _ _))
            (lt_of_lt_of_le hx (min_le_left _ _)) (pUpperVal_nonneg G _) (pUpperVal_nonneg G _)
      _ = ε / 3 := Real.mul_self_sqrt (by linarith)
  have ht2 : p (qrmul (a - a₀) x₀) < ε / 3 := by
    rw [pLowerSeminorm_apply]
    calc
      pLowerVal (A₀ := A₀) F.1 (qrmul (a - a₀) x₀)
          ≤ pUpperVal G (a - a₀) * pUpperVal G (x₀ : A) := hmul (a - a₀) x₀
      _ ≤ pUpperVal G (a - a₀) * M₁ :=
          mul_le_mul_of_nonneg_left (by dsimp [M₁]; linarith) (pUpperVal_nonneg G _)
      _ < (ε / (3 * M₁)) * M₁ :=
          mul_lt_mul_of_pos_right (lt_of_lt_of_le ha ((min_le_right _ _).trans (min_le_left _ _)))
            hM₁
      _ = ε / 3 := by have := hM₁.ne'; field_simp
  have ht3 : p (qrmul a₀ (x - x₀)) < ε / 3 := by
    rw [pLowerSeminorm_apply]
    calc
      pLowerVal (A₀ := A₀) F.1 (qrmul a₀ (x - x₀))
          ≤ pUpperVal G a₀ * pUpperVal G ((x : A) - (x₀ : A)) := hmul a₀ (x - x₀)
      _ ≤ M₂ * pUpperVal G ((x : A) - (x₀ : A)) :=
          mul_le_mul_of_nonneg_right (by dsimp [M₂]; linarith) (pUpperVal_nonneg G _)
      _ < M₂ * (ε / (3 * M₂)) :=
          mul_lt_mul_of_pos_left (lt_of_lt_of_le hx ((min_le_right _ _).trans (min_le_right _ _)))
            hM₂
      _ = ε / 3 := by have := hM₂.ne'; field_simp
  linarith

/-- Proposition 5.4 (`main.tex:817`): Under `ℳ` sufficient and `τ_𝔉 = τ^𝔉`, left multiplication
`(x, a) ↦ x a` is jointly continuous from `A₀[τ^𝔉] × A[τ^𝔉]` into `A[τ^𝔉]`. -/
theorem prop_5_4_continuous_qlmul [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (heq : tauFormLowerTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA) =
      tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) :
    let _ := tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)
    Continuous (fun p : A₀ × A ↦ qlmul p.1 p.2) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  let _ : TopologicalSpace A := tauFormUpperTopology (A₀ := A₀) M hM_QA
  have hstar : Continuous (star : A → A) := prop_5_4_continuous_star hM_QA heq
  have hqrmul : Continuous (fun p : A × A₀ ↦ qrmul p.1 p.2) := prop_5_4_continuous_qrmul hM heq
  have hsubStar : Continuous (subStar (A := A) (A₀ := A₀)) := by
    rw [continuous_induced_rng]
    have hcomp : Subtype.val ∘ subStar (A := A) (A₀ := A₀) = star ∘ Subtype.val :=
      funext coe_subStar
    rw [hcomp]
    exact hstar.comp continuous_subtype_val
  have heq_fn : (fun p : A₀ × A ↦ qlmul p.1 p.2) =
      fun p ↦ star (qrmul (star p.2) (subStar p.1)) := by
    ext ⟨x, a⟩; exact star_injective (by rw [star_star, star_qlmul])
  rw [heq_fn]
  exact hstar.comp (hqrmul.comp ((hstar.comp continuous_snd).prodMk
    (hsubStar.comp continuous_fst)))

/-- Proposition 5.4 (`main.tex:818`): If `ℳ` is sufficient, `τ_𝔉 = τ^𝔉`, and `A₀` is `τ^𝔉`-dense in
`A`, then `(A[τ^𝔉], A₀)` is a locally convex quasi \*-algebra. -/
theorem prop_5_4_locallyConvexQuasiStarAlgebra [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (heq : tauFormLowerTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA) =
      tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))
    (hdense : @Dense A (tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))
      (A₀ : Set A)) :
    @IsLocallyConvexQuasiStarAlgebra A _ _ _ _ A₀ _
      (tauFormUpperTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  let _ : TopologicalSpace A := tauFormUpperTopology (A₀ := A₀) M hM_QA
  have hqrmul : Continuous (fun p : A × A₀ ↦ qrmul p.1 p.2) := prop_5_4_continuous_qrmul hM heq
  have hqlmul : Continuous (fun p : A₀ × A ↦ qlmul p.1 p.2) := prop_5_4_continuous_qlmul hM heq
  exact
    { isTopologicalAddGroup := isTopologicalAddGroup_tauFormUpper M hM_QA
      continuousSMul := continuousSMul_tauFormUpper M hM_QA
      locallyConvex := locallyConvexSpace_tauFormUpper M hM_QA
      continuous_star := (prop_5_4_continuous_star hM_QA heq).comp continuous_subtype_val
      continuous_qrmul_left := fun x ↦ hqrmul.comp (continuous_id.prodMk continuous_const)
      continuous_qlmul_right := fun x ↦ hqlmul.comp (continuous_const.prodMk continuous_id)
      dense_subalgebra := hdense }

/-! ### Topology Comparisons (`main.tex:822-824`) and Automatic Continuity (`main.tex:832`) -/

/-- `τ^𝔉_*` is finer than `τ^𝔉` (`τ^𝔉 ⪯ τ^𝔉_*`, `main.tex:824`). -/
theorem tauFormStarTopology_le_tauFormUpperTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    tauFormStarTopology (A₀ := A₀) M hM ≤ tauFormUpperTopology (A₀ := A₀) M hM := by
  refine seminorm_topology_le_of_isBounded fun F ↦ ⟨{F}, 1, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
    tauFormUpperSeminorms, tauFormStarSeminorms, pUpperSeminorm_apply, pStarSeminorm_apply,
    pStarVal_def]
  exact le_max_left _ _

/-- `τ^𝔉` is finer than `τ_𝔉` (`τ_𝔉 ⪯ τ^𝔉`, `main.tex:824`). -/
theorem tauFormUpperTopology_le_tauFormLowerTopology [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    tauFormUpperTopology (A₀ := A₀) M hM ≤ tauFormLowerTopology (A₀ := A₀) M hM := by
  refine seminorm_topology_le_of_isBounded fun F ↦
    ⟨{F}, ⟨pUpperVal F.1 (qunit A A₀ : A), pUpperVal_nonneg F.1 _⟩, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, Seminorm.comp_apply, LinearMap.id_apply,
    tauFormLowerSeminorms, tauFormUpperSeminorms]
  change pLowerSeminorm hM (mem_boundedFormSets_iff.mp F.2) a ≤
    pUpperVal F.1 (qunit A A₀ : A) * pUpperSeminorm hM (mem_boundedFormSets_iff.mp F.2) a
  rw [pLowerSeminorm_apply, pUpperSeminorm_apply]
  exact pLowerVal_le_mul_pUpperVal hM F.2 a

/-- `τ^ℳ_{s*}` is finer than `τ^ℳ_s`. -/
theorem tauStrongStarTopology_le_tauStrongTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    tauStrongStarTopology (A₀ := A₀) M hM ≤ tauStrongTopology (A₀ := A₀) M hM := by
  refine seminorm_topology_le_of_isBounded fun φ ↦ ⟨{φ}, 1, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
    tauStrongSeminorms, tauStrongStarSeminorms, formStarSeminorm_apply]
  exact le_max_left _ _

/-- `τ^𝔉` is finer than `τ^ℳ_s`. -/
theorem tauFormUpperTopology_le_tauStrongTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    tauFormUpperTopology (A₀ := A₀) M hM ≤ tauStrongTopology (A₀ := A₀) M hM := by
  refine seminorm_topology_le_of_isBounded fun φ ↦
    ⟨{⟨{φ.1}, isBoundedFormSet_singleton φ.2⟩}, 1, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
    tauStrongSeminorms, tauFormUpperSeminorms, pUpperSeminorm_apply, pUpperVal_singleton,
    formSeminorm_apply]
  exact le_rfl

/-- `τ^𝔉_*` is finer than `τ^ℳ_{s*}`. -/
theorem tauFormStarTopology_le_tauStrongStarTopology [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    tauFormStarTopology (A₀ := A₀) M hM ≤ tauStrongStarTopology (A₀ := A₀) M hM := by
  refine seminorm_topology_le_of_isBounded fun φ ↦
    ⟨{⟨{φ.1}, isBoundedFormSet_singleton φ.2⟩}, 1, fun a ↦ ?_⟩
  simp only [Finset.sup_singleton, one_smul, Seminorm.comp_apply, LinearMap.id_apply,
    tauStrongStarSeminorms, tauFormStarSeminorms, pStarSeminorm_apply, pStarVal_def,
    pUpperVal_singleton, formStarSeminorm_apply, formSeminorm_apply]
  exact le_rfl

/-- If `τ_𝔉 = τ^𝔉`, then `τ^𝔉_* = τ^𝔉` (`main.tex:824`). -/
theorem tauFormStarTopology_eq_tauFormUpperTopology_of_lower_eq_upper
    [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    (heq : tauFormLowerTopology (A₀ := A₀) M hM = tauFormUpperTopology (A₀ := A₀) M hM) :
    tauFormStarTopology (A₀ := A₀) M hM = tauFormUpperTopology (A₀ := A₀) M hM := by
  apply le_antisymm (tauFormStarTopology_le_tauFormUpperTopology M hM)
  let _ : TopologicalSpace A := tauFormUpperTopology (A₀ := A₀) M hM
  have hU : WithSeminorms (tauFormUpperSeminorms (A₀ := A₀) M hM) :=
    withSeminorms_tauFormUpper M hM
  have hstar : Continuous (star : A → A) := prop_5_4_continuous_star hM heq
  refine seminorm_topology_le_of_isBounded fun F ↦ ?_
  have hcont_star : Continuous (pStarSeminorm (A₀ := A₀) hM (mem_boundedFormSets_iff.mp F.2)) :=
    (hU.continuous_seminorm F).max ((hU.continuous_seminorm F).comp hstar)
  obtain ⟨s, C, _, hbound⟩ := Seminorm.bound_of_continuous hU _ hcont_star
  exact ⟨s, C, fun a ↦ hbound a⟩

/-- Automatic continuity (`main.tex:832`): every `φ ∈ ℳ` belongs to `𝒫_{A₀}^τ(A)` for any
topology `τ` finer than `τ^ℳ_s`. -/
theorem mem_PA_of_le_tauStrong [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀))
    {τ : TopologicalSpace A} (hle : τ ≤ tauStrongTopology (A₀ := A₀) M hM)
    {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    φ ∈ @PA A _ _ _ _ A₀ _ τ := by
  refine ⟨hM hφ, formSeminorm φ (hM hφ), ?_, fun a b ↦ by
    simpa [formSeminorm_apply] using QA_cauchy_schwarz (hM hφ) a b⟩
  have hcont_s :
      @Continuous A ℝ (tauStrongTopology (A₀ := A₀) M hM) _ (formSeminorm φ (hM hφ)) := by
    let _ : TopologicalSpace A := tauStrongTopology (A₀ := A₀) M hM
    exact (withSeminorms_tauStrong M hM).continuous_seminorm ⟨φ, hφ⟩
  exact @Continuous.comp A A ℝ τ (tauStrongTopology (A₀ := A₀) M hM) _ _ _ hcont_s
    ((@continuous_id_iff_le A τ (tauStrongTopology (A₀ := A₀) M hM)).mpr hle)

/-- Every `φ ∈ ℳ` belongs to `𝒫_{A₀}^{τ^ℳ_s}(A)` (`main.tex:832`). -/
theorem mem_PA_tauStrong [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀)) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    φ ∈ @PA A _ _ _ _ A₀ _ (tauStrongTopology (A₀ := A₀) M hM) :=
  mem_PA_of_le_tauStrong hM le_rfl hφ

/-- Every `φ ∈ ℳ` belongs to `𝒫_{A₀}^{τ^ℳ_{s*}}(A)` (`main.tex:832`). -/
theorem mem_PA_tauStrongStar [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀)) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    φ ∈ @PA A _ _ _ _ A₀ _ (tauStrongStarTopology (A₀ := A₀) M hM) :=
  mem_PA_of_le_tauStrong hM (tauStrongStarTopology_le_tauStrongTopology M hM) hφ

/-- Every `φ ∈ ℳ` belongs to `𝒫_{A₀}^{τ^𝔉}(A)` (`main.tex:832`). -/
theorem mem_PA_tauFormUpper [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀)) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    φ ∈ @PA A _ _ _ _ A₀ _ (tauFormUpperTopology (A₀ := A₀) M hM) :=
  mem_PA_of_le_tauStrong hM (tauFormUpperTopology_le_tauStrongTopology M hM) hφ

/-- Every `φ ∈ ℳ` belongs to `𝒫_{A₀}^{τ^𝔉_*}(A)` (`main.tex:832`). -/
theorem mem_PA_tauFormStar [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀)) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    φ ∈ @PA A _ _ _ _ A₀ _ (tauFormStarTopology (A₀ := A₀) M hM) :=
  mem_PA_of_le_tauStrong hM
    ((tauFormStarTopology_le_tauFormUpperTopology M hM).trans
      (tauFormUpperTopology_le_tauStrongTopology M hM)) hφ


/-- Canonical uniformity characterization for `τ^𝔉_*`. -/
theorem uniformity_tauFormStarUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @uniformity A (tauFormStarUniformSpace (A₀ := A₀) M hM) =
      Filter.comap (fun p : A × A ↦ p.2 - p.1)
        (@nhds A (tauFormStarTopology (A₀ := A₀) M hM) 0) := by
  let _ : TopologicalSpace A := tauFormStarTopology (A₀ := A₀) M hM
  have _ : IsTopologicalAddGroup A := isTopologicalAddGroup_tauFormStar (A₀ := A₀) M hM
  let _ : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  simpa [sub_eq_add_neg] using uniformity_eq_comap_nhds_zero' A

/-- Canonical uniformity characterization for `τ^ℳ_{s*}`. -/
theorem uniformity_tauStrongStarUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    @uniformity A (tauStrongStarUniformSpace (A₀ := A₀) M hM) =
      Filter.comap (fun p : A × A ↦ p.2 - p.1)
        (@nhds A (tauStrongStarTopology (A₀ := A₀) M hM) 0) := by
  let _ : TopologicalSpace A := tauStrongStarTopology (A₀ := A₀) M hM
  have _ : IsTopologicalAddGroup A := isTopologicalAddGroup_tauStrongStar (A₀ := A₀) M hM
  let _ : UniformSpace A := IsTopologicalAddGroup.rightUniformSpace A
  have _ : IsUniformAddGroup A := isUniformAddGroup_of_addCommGroup
  simpa [sub_eq_add_neg] using uniformity_eq_comap_nhds_zero' A

/-- The `τ^𝔉_*` uniformity is finer than the `τ^ℳ_{s*}` uniformity. -/
theorem tauFormStarUniformSpace_le_tauStrongStarUniformSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    tauFormStarUniformSpace (A₀ := A₀) M hM ≤ tauStrongStarUniformSpace (A₀ := A₀) M hM :=
  rightUniformSpace_le_of_topology_le (isTopologicalAddGroup_tauFormStar M hM)
    (isTopologicalAddGroup_tauStrongStar M hM)
    (tauFormStarTopology_le_tauStrongStarTopology M hM)


@[simp]
theorem tauStrongSeminorms_apply [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) (φ : M) :
    tauStrongSeminorms (A₀ := A₀) M hM φ = formSeminorm φ.1 (hM φ.2) := by rfl

@[simp]
theorem tauStrongStarSeminorms_apply [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) (φ : M) :
    tauStrongStarSeminorms (A₀ := A₀) M hM φ = formStarSeminorm φ.1 (hM φ.2) := by rfl

@[simp]
theorem tauFormUpperSeminorms_apply [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) (F : BoundedFormSets M) :
    tauFormUpperSeminorms (A₀ := A₀) M hM F =
      pUpperSeminorm (A₀ := A₀) hM (mem_boundedFormSets_iff.mp F.2) := by rfl

@[simp]
theorem tauFormLowerSeminorms_apply [UnitalQuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) (F : BoundedFormSets M) :
    tauFormLowerSeminorms (A₀ := A₀) M hM F =
      pLowerSeminorm (A₀ := A₀) hM (mem_boundedFormSets_iff.mp F.2) := by rfl

@[simp]
theorem tauFormStarSeminorms_apply [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) (F : BoundedFormSets M) :
    tauFormStarSeminorms (A₀ := A₀) M hM F =
      pStarSeminorm (A₀ := A₀) hM (mem_boundedFormSets_iff.mp F.2) := by rfl

@[simp]
theorem tauFormStarUniformSpace_toTopologicalSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    (tauFormStarUniformSpace (A₀ := A₀) M hM).toTopologicalSpace =
      tauFormStarTopology (A₀ := A₀) M hM := by rfl

@[simp]
theorem tauStrongStarUniformSpace_toTopologicalSpace [QuasiStarAlgebra A A₀]
    (M : Set (SesquilinearForm A)) (hM : M ⊆ QA (A₀ := A₀)) :
    (tauStrongStarUniformSpace (A₀ := A₀) M hM).toTopologicalSpace =
      tauStrongStarTopology (A₀ := A₀) M hM := by rfl

end Papers.arxiv_2304_05725
