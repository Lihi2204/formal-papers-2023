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

public import Papers.arxiv_2304_05725.FormTopologies

/-!
# Section 5 (Continued): Equation (5.1), Density, Completeness, and Theorem 5.7

This module continues Section 5 (`Sect_Topologies`, `main.tex:844-906`) of Bellomonte and Trapani,
*Topological aspects of quasi \*-algebras with sufficiently many \*-representations*
(`arXiv:2304.05725`):
- Equation (5.1) (`eqn_leftbou`), its sharp repair (`Real.sqrt γ_x`) and a counterexample on
  `(ℂ, ⊤)` to the un-square-rooted bound stated in the source text.
- Lemma 5.5 (density of `A₀` in `A[τ^ℳ_s]` for directed `ℳ`) and Proposition 5.6 (completeness of
  `τ^𝔉_*` from `τ^ℳ_{s*}`).
- Theorem 5.7 (`thm struct`): canonical Mathlib `CStarAlgebra` structure on `A^ℳ_b`.

All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder Topology Uniformity NNReal

universe u

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-! ## Equation (5.1) (`eqn_leftbou`), Sharp Repair, and Erratum Witness -/

/-- Under equation (5.1) (`eqn_leftbou`, `main.tex:844-847`), every `x ∈ A₀` is `ℳ`-bounded. -/
theorem isMBounded_of_left_bound [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ QA (A₀ := A₀)) {x : A₀} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ φ ∈ M, ∀ a : A, (φ (qlmul x a) (qlmul x a)).re ≤ γ * (φ a a).re) :
    IsMBounded (A₀ := A₀) M (x : A) := by
  refine ⟨Real.sqrt γ, Real.sqrt_pos.mpr hγ, fun φ hφ y z ↦ ?_⟩
  rw [← qlmul_coe_eq_qrmul]
  calc
    ‖φ (qlmul x (y : A)) (z : A)‖
        ≤ Real.sqrt (φ (qlmul x (y : A)) (qlmul x (y : A))).re * Real.sqrt (φ (z : A) (z : A)).re :=
          QA_cauchy_schwarz (hM hφ) _ _
    _ ≤ Real.sqrt (γ * (φ (y : A) (y : A)).re) * Real.sqrt (φ (z : A) (z : A)).re :=
          mul_le_mul_of_nonneg_right (Real.sqrt_le_sqrt (hbound φ hφ (y : A))) (Real.sqrt_nonneg _)
    _ = Real.sqrt γ * Real.sqrt (φ (y : A) (y : A)).re * Real.sqrt (φ (z : A) (z : A)).re := by
          rw [Real.sqrt_mul hγ.le]

/-- Sharp repair of `main.tex:849`: under equation (5.1) (`φ(x a, x a) ≤ γ_x φ(a, a)`),
`p^ℱ(x a) ≤ γ_x^{1/2} p^ℱ(a)`. -/
theorem pUpperVal_qlmul_le_of_left_bound [QuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hF : IsBoundedFormSet M F) {x : A₀} {γ : ℝ} (hγ : 0 < γ)
    (hbound : ∀ φ ∈ M, ∀ a : A, (φ (qlmul x a) (qlmul x a)).re ≤ γ * (φ a a).re) (a : A) :
    pUpperVal F (qlmul x a) ≤ Real.sqrt γ * pUpperVal F a := by
  refine pUpperVal_le (mul_nonneg (Real.sqrt_nonneg γ) (pUpperVal_nonneg F a)) fun φ hφ ↦ ?_
  calc
    Real.sqrt (φ (qlmul x a) (qlmul x a)).re
        ≤ Real.sqrt (γ * (φ a a).re) := Real.sqrt_le_sqrt (hbound φ (hF.1 hφ) a)
    _ = Real.sqrt γ * Real.sqrt (φ a a).re := Real.sqrt_mul hγ.le _
    _ ≤ Real.sqrt γ * pUpperVal F a :=
        mul_le_mul_of_nonneg_left (le_pUpperVal hF hφ a) (Real.sqrt_nonneg γ)

/-- Under equation (5.1) (`main.tex:844-850`), `a ↦ a x` is `τ^𝔉_*`-continuous for `x ∈ A₀`. -/
theorem continuous_qrmul_tauFormStar_of_left_bound [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsBalanced (A₀ := A₀) M)
    (hleft : ∀ y : A₀, ∃ γ : ℝ, 0 < γ ∧
      ∀ φ ∈ M, ∀ a : A, (φ (qlmul y a) (qlmul y a)).re ≤ γ * (φ a a).re) (x : A₀) :
    @Continuous A A
      (tauFormStarTopology (A₀ := A₀) M (hM.1.trans IA_subset_QA))
      (tauFormStarTopology (A₀ := A₀) M (hM.1.trans IA_subset_QA)) (fun a : A ↦ qrmul a x) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.trans IA_subset_QA
  let L : A →ₗ[ℂ] A := ⟨⟨fun a ↦ qrmul a x, fun a b ↦ qrmul_add_left a b x⟩,
    fun c a ↦ qrmul_smul_left c a x⟩
  obtain ⟨γ, hγ, hbound⟩ := hleft (subStar x)
  refine WithSeminorms.continuous_of_isBounded (withSeminorms_tauFormStar M hM_QA)
    (withSeminorms_tauFormStar M hM_QA) L fun F ↦ ?_
  classical
  let Fx : BoundedFormSets M :=
    ⟨shiftFormSet (A₀ := A₀) F.1 x, isBoundedFormSet_shiftFormSet hM F.2 x⟩
  let S : Finset (BoundedFormSets M) := {Fx, F}
  let C : ℝ≥0 := ⟨max 1 (Real.sqrt γ), le_trans zero_le_one (le_max_left _ _)⟩
  refine ⟨S, C, fun a ↦ ?_⟩
  let q := S.sup (tauFormStarSeminorms (A₀ := A₀) M hM_QA)
  have hq_nn : 0 ≤ q a := apply_nonneg q a
  have hq1 : pStarVal Fx.1 a ≤ q a := by
    have h : tauFormStarSeminorms (A₀ := A₀) M hM_QA Fx a ≤ q a :=
      (Finset.le_sup (f := tauFormStarSeminorms (A₀ := A₀) M hM_QA)
        (Finset.mem_insert_self Fx {F})) a
    rwa [tauFormStarSeminorms_apply, pStarSeminorm_apply] at h
  have hq2 : pStarVal F.1 a ≤ q a := by
    have h : tauFormStarSeminorms (A₀ := A₀) M hM_QA F a ≤ q a :=
      (Finset.le_sup (f := tauFormStarSeminorms (A₀ := A₀) M hM_QA)
        (Finset.mem_insert_of_mem (Finset.mem_singleton_self F))) a
    rwa [tauFormStarSeminorms_apply, pStarSeminorm_apply] at h
  simp only [Seminorm.comp_apply, tauFormStarSeminorms_apply, pStarSeminorm_apply,
    smul_apply, NNReal.smul_def, smul_eq_mul]
  change pStarVal F.1 (qrmul a x) ≤ (C : ℝ) * q a
  rw [pStarVal_def]
  refine max_le ?_ ?_
  · calc
      pUpperVal F.1 (qrmul a x) = pUpperVal Fx.1 a := pUpperVal_qrmul F.1 a x
      _ ≤ pStarVal Fx.1 a := by rw [pStarVal_def]; exact le_max_left _ _
      _ ≤ 1 * q a := by linarith
      _ ≤ (C : ℝ) * q a := mul_le_mul_of_nonneg_right (le_max_left _ _) hq_nn
  · rw [star_qrmul]
    calc
      pUpperVal F.1 (qlmul (subStar x) (star a))
          ≤ Real.sqrt γ * pUpperVal F.1 (star a) :=
            pUpperVal_qlmul_le_of_left_bound F.2 hγ hbound (star a)
      _ ≤ Real.sqrt γ * pStarVal F.1 a :=
            mul_le_mul_of_nonneg_left (by rw [pStarVal_def]; exact le_max_right _ _)
              (Real.sqrt_nonneg γ)
      _ ≤ Real.sqrt γ * q a := mul_le_mul_of_nonneg_left hq2 (Real.sqrt_nonneg γ)
      _ ≤ (C : ℝ) * q a := mul_le_mul_of_nonneg_right (le_max_right _ _) hq_nn

/-- Under equation (5.1) (`main.tex:844-850`), `a ↦ x a` is `τ^𝔉_*`-continuous for `x ∈ A₀`. -/
theorem continuous_qlmul_tauFormStar_of_left_bound [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsBalanced (A₀ := A₀) M)
    (hleft : ∀ y : A₀, ∃ γ : ℝ, 0 < γ ∧
      ∀ φ ∈ M, ∀ a : A, (φ (qlmul y a) (qlmul y a)).re ≤ γ * (φ a a).re) (x : A₀) :
    @Continuous A A
      (tauFormStarTopology (A₀ := A₀) M (hM.1.trans IA_subset_QA))
      (tauFormStarTopology (A₀ := A₀) M (hM.1.trans IA_subset_QA)) (fun a : A ↦ qlmul x a) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.trans IA_subset_QA
  let _ : TopologicalSpace A := tauFormStarTopology (A₀ := A₀) M hM_QA
  have hstar : Continuous (star : A → A) := continuous_star_tauFormStar M hM_QA
  have hright : Continuous (fun a : A ↦ qrmul a (subStar x)) :=
    continuous_qrmul_tauFormStar_of_left_bound hM hleft (subStar x)
  have heq : (fun a : A ↦ qlmul x a) = fun a ↦ star (qrmul (star a) (subStar x)) := by
    ext a; exact star_injective (by rw [star_star, star_qlmul])
  rw [heq]; exact hstar.comp (hright.comp hstar)

/-- Erratum witness for `main.tex:849`: on `(ℂ, ⊤)` with the sufficient family
`ℳ = {c · φ₀ : c ≥ 0}` (`φ₀(a, b) = a * star b`), `x = (1/2) • e` and `γ_x = 1/4` satisfy equation
(5.1) `φ(x a, x a) ≤ γ_x φ(a, a)` for all `φ ∈ ℳ` and `a ∈ ℂ`, yet
`p^{{φ₀}}(x · 1) = 1/2 > 1/4 = γ_x · p^{{φ₀}}(1)`. -/
theorem erratum_eq_5_1_counterexample :
    ∃ (_ : UnitalQuasiStarAlgebra ℂ (⊤ : Submodule ℂ ℂ))
      (M : Set (SesquilinearForm ℂ)) (φ : SesquilinearForm ℂ)
      (x : (⊤ : Submodule ℂ ℂ)) (γ : ℝ),
      IsSufficient (A₀ := (⊤ : Submodule ℂ ℂ)) M ∧ φ ∈ M ∧ IsBoundedFormSet M {φ} ∧ 0 < γ ∧
      (∀ ψ ∈ M, ∀ a : ℂ, (ψ (qlmul x a) (qlmul x a)).re ≤ γ * (ψ a a).re) ∧
      ¬ (pUpperVal {φ} (qlmul x (1 : ℂ)) ≤ γ * pUpperVal {φ} (1 : ℂ)) := by
  let qsa : UnitalQuasiStarAlgebra ℂ (⊤ : Submodule ℂ ℂ) :=
    { star_mem := fun _ ↦ Submodule.mem_top
      lmul :=
        { toFun := fun x ↦ ⟨⟨fun a ↦ (x : ℂ) * a, fun a b ↦ mul_add _ a b⟩,
            fun c a ↦ by simp [mul_left_comm]⟩
          map_add' := fun x y ↦ by ext; simp [add_mul]
          map_smul' := fun c x ↦ by ext; simp [mul_assoc] }
      rmul :=
        { toFun := fun a ↦ ⟨⟨fun x ↦ a * (x : ℂ), fun x y ↦ mul_add a _ _⟩,
            fun c x ↦ by simp [mul_left_comm]⟩
          map_add' := fun a b ↦ by ext; simp [add_mul]
          map_smul' := fun c a ↦ by ext; simp [mul_assoc] }
      lmul_eq_rmul := fun _ _ ↦ rfl
      mul_mem := fun _ _ ↦ Submodule.mem_top
      lmul_rmul_assoc := fun _ _ _ ↦ mul_assoc _ _ _
      rmul_assoc := fun _ _ _ ↦ (mul_assoc _ _ _).symm
      star_rmul := fun a x ↦ by simp [mul_comm]
      eq_zero_of_rmul_eq_zero := fun h ↦ by simpa using h ⟨1, Submodule.mem_top⟩
      eq_zero_of_all_rmul_eq_zero := fun h ↦ by ext; simpa using h 1
      unit := ⟨1, Submodule.mem_top⟩
      rmul_unit := mul_one
      lmul_unit := one_mul }
  let _ : UnitalQuasiStarAlgebra ℂ (⊤ : Submodule ℂ ℂ) := qsa
  let u : ℂ := ((qunit ℂ (⊤ : Submodule ℂ ℂ) : (⊤ : Submodule ℂ ℂ)) : ℂ)
  have hu : u ≠ 0 := by
    intro h0
    have he0 : qunit ℂ (⊤ : Submodule ℂ ℂ) = 0 := Subtype.ext h0
    have h1 : (1 : ℂ) = 0 := by
      calc (1 : ℂ) = qrmul (1 : ℂ) (qunit ℂ (⊤ : Submodule ℂ ℂ)) := (qrmul_qunit 1).symm
        _ = qrmul (1 : ℂ) 0 := by rw [he0]
        _ = 0 := qrmul_zero_right 1
    exact one_ne_zero h1
  have hstar_u : star u = u := star_coe_qunit (A := ℂ) (A₀ := (⊤ : Submodule ℂ ℂ))
  have hrmul : ∀ (a : ℂ) (y : (⊤ : Submodule ℂ ℂ)), qrmul a y = ((y : ℂ) * u⁻¹) * a := fun a y ↦ by
    have hy : y = ((y : ℂ) * u⁻¹) • qunit ℂ (⊤ : Submodule ℂ ℂ) := by
      apply Subtype.ext
      change (y : ℂ) = ((y : ℂ) * u⁻¹) * u
      rw [mul_assoc, inv_mul_cancel₀ hu, mul_one]
    conv_lhs => rw [hy]
    rw [qrmul_smul_right, qrmul_qunit, smul_eq_mul]
  let φ₀ : SesquilinearForm ℂ :=
    { toFun := fun a ↦ ⟨⟨fun b ↦ a * star b, fun b₁ b₂ ↦ by simp [mul_add]⟩,
        fun c b ↦ by simp [mul_left_comm]⟩
      map_add' := fun a₁ a₂ ↦ by ext; simp [add_mul]
      map_smul' := fun c a ↦ by ext; simp [mul_assoc] }
  let M : Set (SesquilinearForm ℂ) :=
    {ψ : SesquilinearForm ℂ | ∃ c : ℝ, 0 ≤ c ∧ ∀ a b : ℂ, ψ a b = (c : ℂ) * (a * star b)}
  have hM_suff : IsSufficient (A₀ := (⊤ : Submodule ℂ ℂ)) M := by
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rintro ψ ⟨c, hc, hψ⟩
      refine ⟨⟨fun a ↦ ?_, fun a y z ↦ ?_⟩, fun a ε hε ↦ ⟨⟨a, Submodule.mem_top⟩, by simpa [hψ]⟩⟩
      · rw [hψ a a, Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow,
          ← Complex.ofReal_mul]
        exact Complex.zero_le_real.mpr (mul_nonneg hc (sq_nonneg ‖a‖))
      · rw [hψ, hψ, hrmul, hrmul, star_mul', star_mul', star_inv₀, hstar_u, star_star]; ring
    · rintro ψ ⟨c, hc, hψ⟩ y
      refine ⟨c * ‖(y : ℂ) * u⁻¹‖ ^ 2, mul_nonneg hc (sq_nonneg _), fun a b ↦ ?_⟩
      rw [shiftForm_apply, hψ, hrmul, hrmul, star_mul']
      have hxx : ((y : ℂ) * u⁻¹) * star ((y : ℂ) * u⁻¹) = ((‖(y : ℂ) * u⁻¹‖ ^ 2 : ℝ) : ℂ) := by
        rw [Complex.star_def, Complex.mul_conj', Complex.ofReal_pow]
      rw [Complex.ofReal_mul, ← hxx]; ring
    · intro a ha
      refine ⟨φ₀, ⟨1, zero_le_one, fun _ _ ↦ by simp [φ₀]⟩, ?_⟩
      have hre : (φ₀ a a).re = ‖a‖ ^ 2 := by
        change (a * star a).re = ‖a‖ ^ 2
        rw [Complex.star_def, Complex.mul_conj', ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre]; exact sq_pos_of_pos (norm_pos_iff.mpr ha)
  let x : (⊤ : Submodule ℂ ℂ) := (2⁻¹ : ℂ) • qunit ℂ (⊤ : Submodule ℂ ℂ)
  have hxlmul : ∀ a : ℂ, qlmul x a = (2⁻¹ : ℂ) * a := fun a ↦ by
    dsimp [x]; rw [qlmul_smul_left, qlmul_qunit, smul_eq_mul]
  have hφ₀_mem : φ₀ ∈ M := ⟨1, zero_le_one, fun _ _ ↦ by simp [φ₀]⟩
  refine ⟨qsa, M, φ₀, x, (4⁻¹ : ℝ),
    hM_suff, hφ₀_mem, isBoundedFormSet_singleton hφ₀_mem, by norm_num, ?_, ?_⟩
  · rintro ψ ⟨c, _, hψ⟩ a
    have h1 : ψ (qlmul x a) (qlmul x a) = ((4⁻¹ : ℝ) : ℂ) * ψ a a := by
      rw [hψ, hψ, hxlmul, star_mul']
      have h2 : star (2⁻¹ : ℂ) = (2⁻¹ : ℂ) := by simp
      rw [h2]; push_cast; ring
    rw [h1, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
  · rw [pUpperVal_singleton, pUpperVal_singleton, hxlmul]
    have h1 : (φ₀ ((2⁻¹ : ℂ) * 1) ((2⁻¹ : ℂ) * 1)).re = (4⁻¹ : ℝ) := by
      change (((2⁻¹ : ℂ) * 1) * star ((2⁻¹ : ℂ) * 1)).re = (4⁻¹ : ℝ); norm_num
    have h2 : (φ₀ (1 : ℂ) (1 : ℂ)).re = 1 := by
      change ((1 : ℂ) * star (1 : ℂ)).re = 1; norm_num
    rw [h1, h2, Real.sqrt_one, mul_one,
      show (4⁻¹ : ℝ) = (2⁻¹ : ℝ) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num

/-! ## Lemma 5.5 (Density in `τ^ℳ_s`) and Proposition 5.6 (`τ^𝔉_*`-Completeness) -/

/-- Lemma 5.5 (`main.tex:852-865`): If `ℳ ⊆ ℐ_{A₀}(A)` is sufficient and directed upward under
`formLe`, then `A₀` is dense in `A[τ^ℳ_s]`. -/
theorem lemma_5_5_dense_tauStrong [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hdir : DirectedOn formLe M) :
    @Dense A (tauStrongTopology (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) (A₀ : Set A) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  let _ : TopologicalSpace A := tauStrongTopology (A₀ := A₀) M hM_QA
  have hS : WithSeminorms (tauStrongSeminorms (A₀ := A₀) M hM_QA) :=
    withSeminorms_tauStrong M hM_QA
  have hex_ub : ∀ s : Finset M, s.Nonempty → ∃ χ ∈ M, ∀ φ ∈ s, formLe φ.1 χ := by
    classical
    intro s
    induction s using Finset.induction_on with
    | empty => intro hs; exact absurd hs Finset.not_nonempty_empty
    | insert φ s' _ ih =>
      intro _
      by_cases hs' : s'.Nonempty
      · obtain ⟨χ₁, hχ₁M, hχ₁⟩ := ih hs'
        obtain ⟨χ, hχM, hφχ, hχ₁χ⟩ := hdir φ.1 φ.2 χ₁ hχ₁M
        refine ⟨χ, hχM, fun ψ hψ ↦ ?_⟩
        rcases Finset.mem_insert.mp hψ with rfl | hψ'
        · exact hφχ
        · exact fun b ↦ (hχ₁ ψ hψ' b).trans (hχ₁χ b)
      · rw [Finset.not_nonempty_iff_eq_empty] at hs'; subst hs'
        exact ⟨φ.1, φ.2, fun ψ hψ ↦ Finset.mem_singleton.mp hψ ▸ fun _ ↦ le_rfl⟩
  intro a
  rw [mem_closure_iff_nhds_basis (hS.hasBasis_ball (x := a))]
  rintro ⟨s, r⟩ hr
  by_cases hs : s.Nonempty
  · obtain ⟨χ, hχM, hχub⟩ := hex_ub s hs
    obtain ⟨x, hx⟩ := (hM.1.1 hχM).2 a hr
    refine ⟨(x : A), x.2, ?_⟩
    rw [Seminorm.mem_ball]
    refine Seminorm.finset_sup_apply_lt hr fun φ hφs ↦ ?_
    rw [tauStrongSeminorms_apply, formSeminorm_apply]
    have hneg : φ.1 ((x : A) - a) ((x : A) - a) = φ.1 (a - (x : A)) (a - (x : A)) := by
      have hneg1 : φ.1 (-(a - (x : A))) = -φ.1 (a - (x : A)) := map_neg _ _
      rw [← neg_sub a (x : A), hneg1, LinearMap.neg_apply, map_neg, neg_neg]
    rw [hneg]
    exact lt_of_le_of_lt (Real.sqrt_le_sqrt (hχub φ hφs (a - (x : A)))) hx
  · rw [Finset.not_nonempty_iff_eq_empty] at hs; subst hs
    exact ⟨(0 : A₀), (0 : A₀).2, by rw [Seminorm.mem_ball]; simpa using hr⟩

/-- Proposition 5.6 (`main.tex:873-882`): If `ℳ ⊆ ℐ_{A₀}(A)` is sufficient and `A` is
`τ^ℳ_{s*}`-complete, then `A` is also `τ^𝔉_*`-complete. -/
theorem prop_5_6_complete_tauFormStar [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauStrongStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))) :
    @CompleteSpace A (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.1.1.trans IA_subset_QA
  let tF := tauFormStarTopology (A₀ := A₀) M hM_QA
  let uF := tauFormStarUniformSpace (A₀ := A₀) M hM_QA
  let tS := tauStrongStarTopology (A₀ := A₀) M hM_QA
  let uS := tauStrongStarUniformSpace (A₀ := A₀) M hM_QA
  have hWF : @WithSeminorms ℂ A (BoundedFormSets M) _ _ _
      (tauFormStarSeminorms (A₀ := A₀) M hM_QA) tF := withSeminorms_tauFormStar M hM_QA
  have hWS : @WithSeminorms ℂ A M _ _ _
      (tauStrongStarSeminorms (A₀ := A₀) M hM_QA) tS := withSeminorms_tauStrongStar M hM_QA
  have hu_le : uF ≤ uS := tauFormStarUniformSpace_le_tauStrongStarUniformSpace M hM_QA
  refine @CompleteSpace.mk A uF fun {f} hf ↦ ?_
  obtain ⟨a, haS⟩ := @CompleteSpace.complete A uS hcomp f ⟨hf.1, hf.2.trans hu_le⟩
  have haS_tS : f ≤ @nhds A tS a := by
    change f ≤ @nhds A (tauStrongStarUniformSpace (A₀ := A₀) M hM_QA).toTopologicalSpace a at haS
    rwa [tauStrongStarUniformSpace_toTopologicalSpace] at haS
  refine ⟨a, ?_⟩
  change Filter.Tendsto id f (@nhds A uF.toTopologicalSpace a)
  rw [tauFormStarUniformSpace_toTopologicalSpace]
  let _ : TopologicalSpace A := tF
  rw [hWF.tendsto_nhds id a]
  intro F ε hε
  let δ : ℝ := ε / 2
  have hδ : 0 < δ := half_pos hε
  have hball0 : (pStarSeminorm (A₀ := A₀) hM_QA (mem_boundedFormSets_iff.mp F.2)).ball (0 : A) δ ∈
      𝓝 (0 : A) := by
    rw [hWF.hasBasis_zero_ball.mem_iff]
    exact ⟨({F}, δ), hδ, by simp [tauFormStarSeminorms_apply]⟩
  have hent : (fun p : A × A ↦ p.2 - p.1) ⁻¹'
      (pStarSeminorm (A₀ := A₀) hM_QA (mem_boundedFormSets_iff.mp F.2)).ball (0 : A) δ ∈
      @uniformity A uF := by
    rw [uniformity_tauFormStarUniformSpace]
    exact Filter.preimage_mem_comap hball0
  have hprod_mem : {p : A × A | pStarVal F.1 (p.2 - p.1) < δ} ∈ f ×ˢ f := by
    refine hf.2 (Filter.mem_of_superset hent fun p hp ↦ ?_)
    have hp' : pStarSeminorm (A₀ := A₀) hM_QA (mem_boundedFormSets_iff.mp F.2) (p.2 - p.1) < δ :=
      by simpa [Seminorm.mem_ball_zero] using hp
    rwa [pStarSeminorm_apply] at hp'
  obtain ⟨S, hSf, hS⟩ := Filter.mem_prod_self_iff.mp hprod_mem
  have hpoint : ∀ b ∈ S, ∀ (φ : SesquilinearForm A) (hφF : φ ∈ F.1),
      formSeminorm φ (hM_QA (F.2.1 hφF)) (b - a) ≤ δ ∧
      formSeminorm φ (hM_QA (F.2.1 hφF)) (star (b - a)) ≤ δ := by
    intro b hbS φ hφF
    have hφM : φ ∈ M := F.2.1 hφF
    have hpick : ∀ η > 0, ∃ c ∈ S,
        formSeminorm φ (hM_QA hφM) (c - a) < η ∧
        formSeminorm φ (hM_QA hφM) (star (c - a)) < η := fun η hη ↦ by
      have hnhdS : (formStarSeminorm φ (hM_QA hφM)).ball a η ∈ @nhds A tS a := by
        let _ : TopologicalSpace A := tS
        rw [(hWS.hasBasis_ball (x := a)).mem_iff]
        exact ⟨({⟨φ, hφM⟩}, η), hη, by simp [tauStrongStarSeminorms_apply]⟩
      obtain ⟨c, hcS, hcη⟩ :=
        @Filter.nonempty_of_mem A f hf.1 _ (Filter.inter_mem hSf (haS_tS hnhdS))
      rw [Seminorm.mem_ball, formStarSeminorm_apply] at hcη
      exact ⟨c, hcS, lt_of_le_of_lt (le_max_left _ _) hcη, lt_of_le_of_lt (le_max_right _ _) hcη⟩
    constructor <;> refine le_of_forall_pos_lt_add fun η hη ↦ ?_
    · obtain ⟨c, hcS, hca, _⟩ := hpick η hη
      have hbc : pStarVal F.1 (b - c) < δ := hS (Set.mk_mem_prod hcS hbS)
      have htri : formSeminorm φ (hM_QA hφM) (b - a) ≤
          formSeminorm φ (hM_QA hφM) (b - c) + formSeminorm φ (hM_QA hφM) (c - a) := by
        simpa [sub_add_sub_cancel] using
          map_add_le_add (formSeminorm φ (hM_QA hφM)) (b - c) (c - a)
      have h1 : formSeminorm φ (hM_QA hφM) (b - c) ≤ pStarVal F.1 (b - c) := by
        rw [formSeminorm_apply, pStarVal_def]
        exact (le_pUpperVal F.2 hφF (b - c)).trans (le_max_left _ _)
      linarith
    · obtain ⟨c, hcS, _, hca⟩ := hpick η hη
      have hbc : pStarVal F.1 (b - c) < δ := hS (Set.mk_mem_prod hcS hbS)
      have htri : formSeminorm φ (hM_QA hφM) (star (b - a)) ≤
          formSeminorm φ (hM_QA hφM) (star (b - c)) +
            formSeminorm φ (hM_QA hφM) (star (c - a)) := by
        have hsub : star (b - a) = star (b - c) + star (c - a) := by
          rw [← star_add, sub_add_sub_cancel]
        rw [hsub]; exact map_add_le_add (formSeminorm φ (hM_QA hφM)) _ _
      have h1 : formSeminorm φ (hM_QA hφM) (star (b - c)) ≤ pStarVal F.1 (b - c) := by
        rw [formSeminorm_apply, pStarVal_def]
        exact (le_pUpperVal F.2 hφF (star (b - c))).trans (le_max_right _ _)
      linarith
  refine Filter.mem_of_superset hSf fun b hbS ↦ ?_
  simp only [Set.mem_ofPred_eq, id_eq, tauFormStarSeminorms_apply, pStarSeminorm_apply]
  have hleδ : pStarVal F.1 (b - a) ≤ δ := by
    rw [pStarVal_def]
    exact max_le
      (pUpperVal_le hδ.le fun φ hφF ↦ by simpa [formSeminorm_apply] using (hpoint b hbS φ hφF).1)
      (pUpperVal_le hδ.le fun φ hφF ↦ by simpa [formSeminorm_apply] using (hpoint b hbS φ hφF).2)
  exact lt_of_le_of_lt hleδ (half_lt_self hε)

/-! ## Theorem 5.7 (`thm struct`): Canonical Mathlib `CStarAlgebra` on `A^ℳ_b` -/

/-- Wrapper type around `bddsSubmodule M` (`A^ℳ_b`) carrying the canonical `CStarAlgebra`
structure of Theorem 5.7 (`thm struct`, `main.tex:884-906`). -/
@[ext]
structure BoundedElem [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) where
  /-- The underlying `ℳ`-bounded element in `bddsSubmodule M`. -/
  val : bddsSubmodule (A₀ := A₀) M

/-- Additive commutative group structure on `BoundedElem M`. -/
@[instance_reducible]
def bddsAddCommGroup [QuasiStarAlgebra A A₀] (M : Set (SesquilinearForm A)) :
    AddCommGroup (BoundedElem (A₀ := A₀) M) where
  add a b := ⟨a.val + b.val⟩
  add_assoc a b c := by ext; exact add_assoc _ _ _
  zero := ⟨0⟩
  zero_add a := by ext; exact zero_add _
  add_zero a := by ext; exact add_zero _
  nsmul n a := ⟨n • a.val⟩
  nsmul_zero a := by ext; exact zero_nsmul _
  nsmul_succ n a := by ext; exact succ_nsmul _ _
  neg a := ⟨-a.val⟩
  sub a b := ⟨a.val - b.val⟩
  sub_eq_add_neg a b := by ext; exact sub_eq_add_neg _ _
  zsmul n a := ⟨n • a.val⟩
  zsmul_zero' a := by ext; exact zero_zsmul _
  zsmul_succ' n a := by
    apply BoundedElem.ext; change ((n.succ : ℤ) • a.val) = (n : ℤ) • a.val + a.val
    push_cast; rw [add_zsmul, one_zsmul]
  zsmul_neg' n a := by
    apply BoundedElem.ext; change (Int.negSucc n • a.val) = -((n.succ : ℤ) • a.val)
    rw [Int.negSucc_eq, neg_zsmul, Nat.cast_succ]
  neg_add_cancel a := by ext; exact neg_add_cancel _
  add_comm a b := by ext; exact add_comm _ _

/-- `NormedAddCommGroup` structure on `BoundedElem M` induced by `‖·‖^ℳ_b` (`bddsNorm`). -/
@[instance_reducible]
noncomputable def bddsNormedAddCommGroup [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M) :
    NormedAddCommGroup (BoundedElem (A₀ := A₀) M) :=
  { bddsAddCommGroup M with
    norm := fun a ↦ bddsNorm a.val
    dist := fun a b ↦ bddsNorm (-a.val + b.val)
    dist_self := fun a ↦ by
      rw [neg_add_cancel, bddsNorm_coe, Submodule.coe_zero, mBoundNorm_zero]
    dist_comm := fun a b ↦ by
      rw [bddsNorm_coe, bddsNorm_coe, ← mBoundNorm_neg M]
      congr 1; simp only [Submodule.coe_add, Submodule.coe_neg]; abel
    dist_triangle := fun a b c ↦ by
      have h1 : (-a.val + c.val : bddsSubmodule (A₀ := A₀) M) =
          (-a.val + b.val) + (-b.val + c.val) := by abel
      rw [h1, bddsNorm_coe, bddsNorm_coe, bddsNorm_coe, Submodule.coe_add]
      exact mBoundNorm_add_le (mem_bddsSubmodule_iff.mp (-a.val + b.val).2)
        (mem_bddsSubmodule_iff.mp (-b.val + c.val).2)
    eq_of_dist_eq_zero := fun {a b} h ↦ by
      rw [bddsNorm_coe,
        mBoundNorm_eq_zero_iff hM (mem_bddsSubmodule_iff.mp (-a.val + b.val).2)] at h
      apply BoundedElem.ext; apply Subtype.ext
      simp only [Submodule.coe_add, Submodule.coe_neg] at h
      exact neg_add_eq_zero.mp h
    dist_eq := fun _ _ ↦ rfl }

/-- Uniform bound comparing `p^ℱ_*` with `‖·‖^ℳ_b` on a unital quasi \*-algebra. -/
theorem pStarVal_le_mBoundNorm_mul [UnitalQuasiStarAlgebra A A₀]
    {M F : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀))
    (hF : IsBoundedFormSet M F) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    pStarVal F a ≤ mBoundNorm (A₀ := A₀) M a * pUpperVal F (qunit A A₀ : A) := by
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM.trans IA_subset_QA
  rw [pStarVal_def]
  refine max_le ?_ ?_
  · refine pUpperVal_le (mul_nonneg (mBoundNorm_nonneg M a) (pUpperVal_nonneg F _)) fun φ hφ ↦ ?_
    have h1 := sqrt_form_qrmul_self_le_mBoundNorm hM ha (hF.1 hφ) (qunit A A₀)
    rw [qrmul_qunit] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_pUpperVal hF hφ _) (mBoundNorm_nonneg M a))
  · refine pUpperVal_le (mul_nonneg (mBoundNorm_nonneg M a) (pUpperVal_nonneg F _)) fun φ hφ ↦ ?_
    have h1 := sqrt_form_qrmul_self_le_mBoundNorm hM (isMBounded_star hM_QA ha) (hF.1 hφ)
      (qunit A A₀)
    rw [qrmul_qunit, mBoundNorm_star hM_QA a] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left (le_pUpperVal hF hφ _) (mBoundNorm_nonneg M a))

/-- Completeness of `A^ℳ_b` under `‖·‖^ℳ_b` whenever `A` is `τ^𝔉_*`-complete
(reused for both Theorem 5.7 and Section 6). -/
theorem bdds_complete_of_tauFormStar_complete [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))) :
    @CompleteSpace (BoundedElem (A₀ := A₀) M) (bddsNormedAddCommGroup hM).toUniformSpace := by
  have hM_IA : M ⊆ IA (A₀ := A₀) := hM.1.1
  have hM_QA : M ⊆ QA (A₀ := A₀) := hM_IA.trans IA_subset_QA
  let _ : NormedAddCommGroup (BoundedElem (A₀ := A₀) M) := bddsNormedAddCommGroup hM
  let tF := tauFormStarTopology (A₀ := A₀) M hM_QA
  let uF := tauFormStarUniformSpace (A₀ := A₀) M hM_QA
  have hWF : @WithSeminorms ℂ A (BoundedFormSets M) _ _ _
      (tauFormStarSeminorms (A₀ := A₀) M hM_QA) tF := withSeminorms_tauFormStar M hM_QA
  have hnorm_eq : ∀ x : BoundedElem (A₀ := A₀) M, ‖x‖ = mBoundNorm (A₀ := A₀) M x.val.1 :=
    fun _ ↦ bddsNorm_coe _
  have hdist_eq : ∀ x y : BoundedElem (A₀ := A₀) M,
      dist x y = mBoundNorm (A₀ := A₀) M (x.val.1 - y.val.1) := fun x y ↦ by
    rw [dist_eq_norm, hnorm_eq]; rfl
  refine Metric.complete_of_cauchySeq_tendsto fun u hu ↦ ?_
  have hcauchyF : @CauchySeq A ℕ uF _ (fun n ↦ (u n).val.1) := by
    rw [CauchySeq, cauchy_map_iff]
    refine ⟨Filter.atTop_neBot, ?_⟩
    rw [uniformity_tauFormStarUniformSpace]
    rw [Filter.tendsto_comap_iff]
    let _ : TopologicalSpace A := tF
    rw [hWF.hasBasis_zero_ball.tendsto_right_iff]
    rintro ⟨s, r⟩ hr
    let G : Set (SesquilinearForm A) := ⋃ F ∈ s, (F : Set (SesquilinearForm A))
    have hG : IsBoundedFormSet M G :=
      isBoundedFormSet_biUnion_finset s (fun F ↦ (F : Set (SesquilinearForm A))) (fun F _ ↦ F.2)
    let C : ℝ := pUpperVal G (qunit A A₀ : A) + 1
    have hC : 0 < C := by linarith [pUpperVal_nonneg G (qunit A A₀ : A)]
    obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (r / C) (div_pos hr hC)
    refine Filter.mem_of_superset
      (Filter.prod_mem_prod (Filter.Ici_mem_atTop N) (Filter.Ici_mem_atTop N)) ?_
    rintro ⟨n, m⟩ ⟨hn, hm⟩
    simp only [Set.mem_ofPred_eq, Function.comp_apply, Seminorm.mem_ball_zero]
    refine Seminorm.finset_sup_apply_lt hr fun F hFs ↦ ?_
    rw [tauFormStarSeminorms_apply, pStarSeminorm_apply]
    have hbd : IsMBounded (A₀ := A₀) M ((u m).val.1 - (u n).val.1) :=
      isMBounded_sub (mem_bddsSubmodule_iff.mp (u m).val.2) (mem_bddsSubmodule_iff.mp (u n).val.2)
    have h2 : mBoundNorm (A₀ := A₀) M ((u m).val.1 - (u n).val.1) < r / C :=
      hdist_eq (u m) (u n) ▸ hN m hm n hn
    calc
      pStarVal F.1 ((u m).val.1 - (u n).val.1)
          ≤ mBoundNorm (A₀ := A₀) M ((u m).val.1 - (u n).val.1) * pUpperVal F.1 (qunit A A₀ : A) :=
            pStarVal_le_mBoundNorm_mul hM_IA F.2 hbd
      _ ≤ mBoundNorm (A₀ := A₀) M ((u m).val.1 - (u n).val.1) * C :=
            mul_le_mul_of_nonneg_left
              ((pUpperVal_mono (show F.1 ⊆ G from Set.subset_biUnion_of_mem hFs) hG _).trans
                (by dsimp [C]; linarith))
              (mBoundNorm_nonneg M _)
      _ < (r / C) * C := mul_lt_mul_of_pos_right h2 hC
      _ = r := div_mul_cancel₀ r hC.ne'
  obtain ⟨a, ha⟩ := @cauchySeq_tendsto_of_complete A ℕ uF _ hcomp (fun n ↦ (u n).val.1) hcauchyF
  have hform_zero : ∀ (φ : SesquilinearForm A) (hφ : φ ∈ M) (x : A₀),
      Filter.Tendsto (fun n ↦ formSeminorm φ (hM_QA hφ) (qrmul ((u n).val.1 - a) x))
        Filter.atTop (nhds 0) := by
    intro φ hφ x
    have hFx : IsBoundedFormSet M {shiftForm φ x} :=
      isBoundedFormSet_singleton (hM.1.2 φ hφ x)
    have ha_tF : Filter.Tendsto (fun n ↦ (u n).val.1) Filter.atTop (@nhds A tF a) := by
      change Filter.Tendsto (fun n ↦ (u n).val.1) Filter.atTop
        (@nhds A (tauFormStarUniformSpace (A₀ := A₀) M hM_QA).toTopologicalSpace a) at ha
      rwa [tauFormStarUniformSpace_toTopologicalSpace] at ha
    have hlim : ∀ ε > 0, ∀ᶠ n in Filter.atTop,
        pStarSeminorm hM_QA hFx ((u n).val.1 - a) < ε := by
      let _ : TopologicalSpace A := tF
      simpa [tauFormStarSeminorms_apply] using
        (hWF.tendsto_nhds (fun n ↦ (u n).val.1) a).mp ha_tF ⟨{shiftForm φ x}, hFx⟩
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp (hlim ε hε)
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)]
    have heq : formSeminorm φ (hM_QA hφ) (qrmul ((u n).val.1 - a) x) =
        pUpperVal {shiftForm φ x} ((u n).val.1 - a) := by
      rw [pUpperVal_singleton, formSeminorm_apply, shiftForm_apply]
    have hle : formSeminorm φ (hM_QA hφ) (qrmul ((u n).val.1 - a) x) ≤
        pStarVal {shiftForm φ x} ((u n).val.1 - a) := by
      rw [heq, pStarVal_def]; exact le_max_left _ _
    exact lt_of_le_of_lt hle (pStarSeminorm_apply hM_QA hFx _ ▸ hN n hn)
  have hform_tendsto : ∀ (φ : SesquilinearForm A) (hφ : φ ∈ M) (x : A₀),
      Filter.Tendsto (fun n ↦ formSeminorm φ (hM_QA hφ) (qrmul (u n).val.1 x))
        Filter.atTop (nhds (formSeminorm φ (hM_QA hφ) (qrmul a x))) := by
    intro φ hφ x
    rw [Metric.tendsto_atTop]
    intro ε hε
    obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp (hform_zero φ hφ x) ε hε
    refine ⟨N, fun n hn ↦ ?_⟩
    rw [Real.dist_eq]
    have htri := abs_sub_map_le_sub (formSeminorm φ (hM_QA hφ)) (qrmul (u n).val.1 x) (qrmul a x)
    rw [← qrmul_sub_left] at htri
    have hlt := hN n hn
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at hlt
    exact lt_of_le_of_lt htri hlt
  have ha_bdd : IsMBounded (A₀ := A₀) M a := by
    obtain ⟨K, hK⟩ := hu.isBounded_range.subset_closedBall 0
    let K' : ℝ := max K 1
    have hnorm_le : ∀ n : ℕ, mBoundNorm (A₀ := A₀) M (u n).val.1 ≤ K' := fun n ↦ by
      have hmem := hK (Set.mem_range_self n)
      rw [Metric.mem_closedBall, dist_zero_right, hnorm_eq] at hmem
      exact hmem.trans (le_max_left K 1)
    refine ⟨K', lt_of_lt_of_le zero_lt_one (le_max_right K 1), fun φ hφ x y ↦ ?_⟩
    have hqrmul_le : formSeminorm φ (hM_QA hφ) (qrmul a x) ≤
        K' * formSeminorm φ (hM_QA hφ) (x : A) := by
      refine le_of_tendsto (hform_tendsto φ hφ x) (Filter.Eventually.of_forall fun n ↦ ?_)
      rw [formSeminorm_apply, formSeminorm_apply]
      have hu_bdd : IsMBounded (A₀ := A₀) M (u n).val.1 := mem_bddsSubmodule_iff.mp (u n).val.2
      exact (sqrt_form_qrmul_self_le_mBoundNorm hM_IA hu_bdd hφ x).trans
        (mul_le_mul_of_nonneg_right (hnorm_le n) (Real.sqrt_nonneg _))
    rw [formSeminorm_apply, formSeminorm_apply] at hqrmul_le
    exact (QA_cauchy_schwarz (hM_QA hφ) (qrmul a x) (y : A)).trans
      (mul_le_mul_of_nonneg_right hqrmul_le (Real.sqrt_nonneg _))
  refine ⟨⟨⟨a, mem_bddsSubmodule_iff.mpr ha_bdd⟩⟩, ?_⟩
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hu (ε / 2) (half_pos hε)
  refine ⟨N, fun n hn ↦ ?_⟩
  rw [hdist_eq]
  have hle_half : mBoundNorm (A₀ := A₀) M ((u n).val.1 - a) ≤ ε / 2 := by
    refine mBoundNorm_le_of_bound (half_pos hε).le fun φ hφ x y ↦ ?_
    have hlim_m : Filter.Tendsto
        (fun m ↦ formSeminorm φ (hM_QA hφ) (qrmul ((u n).val.1 - (u m).val.1) x))
        Filter.atTop (nhds (formSeminorm φ (hM_QA hφ) (qrmul ((u n).val.1 - a) x))) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨N', hN'⟩ := Metric.tendsto_atTop.mp (hform_zero φ hφ x) η hη
      refine ⟨N', fun m hm ↦ ?_⟩
      rw [Real.dist_eq]
      have hsub : qrmul ((u n).val.1 - (u m).val.1) x - qrmul ((u n).val.1 - a) x =
          -(qrmul ((u m).val.1 - a) x) := by simp only [qrmul_sub_left]; abel
      have htri := abs_sub_map_le_sub (formSeminorm φ (hM_QA hφ))
        (qrmul ((u n).val.1 - (u m).val.1) x) (qrmul ((u n).val.1 - a) x)
      rw [hsub, map_neg_eq_map] at htri
      have hlt := hN' m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (apply_nonneg _ _)] at hlt
      exact lt_of_le_of_lt htri hlt
    have hqrmul_le : formSeminorm φ (hM_QA hφ) (qrmul ((u n).val.1 - a) x) ≤
        (ε / 2) * formSeminorm φ (hM_QA hφ) (x : A) := by
      refine le_of_tendsto hlim_m (Filter.eventually_atTop.mpr ⟨N, fun m hm ↦ ?_⟩)
      have hbd := isMBounded_sub (mem_bddsSubmodule_iff.mp (u n).val.2)
        (mem_bddsSubmodule_iff.mp (u m).val.2)
      rw [formSeminorm_apply, formSeminorm_apply]
      exact (sqrt_form_qrmul_self_le_mBoundNorm hM_IA hbd hφ x).trans
        (mul_le_mul_of_nonneg_right (hdist_eq (u n) (u m) ▸ (hN n hn m hm).le) (Real.sqrt_nonneg _))
    rw [formSeminorm_apply, formSeminorm_apply] at hqrmul_le
    exact (QA_cauchy_schwarz (hM_QA hφ) (qrmul ((u n).val.1 - a) x) (y : A)).trans
      (mul_le_mul_of_nonneg_right hqrmul_le (Real.sqrt_nonneg _))
  exact lt_of_le_of_lt hle_half (half_lt_self hε)

/-- Completeness of `A^ℳ_b` under `‖·‖^ℳ_b` whenever `A` is `τ^ℳ_{s*}`-complete
(Theorem 5.7, `main.tex:884-906`). -/
theorem bdds_complete_of_tauStrongStar_complete [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauStrongStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))) :
    @CompleteSpace (BoundedElem (A₀ := A₀) M) (bddsNormedAddCommGroup hM).toUniformSpace :=
  bdds_complete_of_tauFormStar_complete hM (prop_5_6_complete_tauFormStar hM hcomp)

/-- The unit element `e ∈ A^ℳ_b` of a unital quasi \*-algebra (`isMBounded_qunit`). -/
def bddsOne [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) : bddsSubmodule (A₀ := A₀) M :=
  ⟨(qunit A A₀ : A), mem_bddsSubmodule_iff.mpr (isMBounded_qunit hM)⟩

@[simp]
theorem coe_bddsOne [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) :
    ((bddsOne (A₀ := A₀) hM : bddsSubmodule (A₀ := A₀) M) : A) = (qunit A A₀ : A) := by rfl

theorem bddsWeakMul_one_left [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC (bddsOne hM) a = a := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ _ x y
  rw [coe_bddsOne, star_coe_qunit, ← qlmul_coe_eq_qrmul, qlmul_qunit]

theorem bddsWeakMul_one_right [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (hC : ConditionC (A₀ := A₀) M)
    (a : bddsSubmodule (A₀ := A₀) M) :
    bddsWeakMul hM hC a (bddsOne hM) = a := by
  apply bddsWeakMul_eq_of_isWeakMul hM hC
  intro φ hφ x y
  rw [coe_bddsOne, ← qlmul_coe_eq_qrmul, qlmul_qunit]
  exact ((hM hφ).1.2 (a : A) x y).symm

/-- Canonical Mathlib `CStarAlgebra` structure on `BoundedElem M` (`A^ℳ_b`) under
`τ^𝔉_*`-completeness (reused for Theorem 5.7 and Section 6). -/
@[instance_reducible]
noncomputable def cstarAlgebra_of_tauFormStar_complete [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))) :
    CStarAlgebra (BoundedElem (A₀ := A₀) M) :=
  let hM_IA : M ⊆ IA (A₀ := A₀) := hM.1.1
  let hM_QA : M ⊆ QA (A₀ := A₀) := hM_IA.trans IA_subset_QA
  let nag : NormedAddCommGroup (BoundedElem (A₀ := A₀) M) := bddsNormedAddCommGroup hM
  let hcs : @CompleteSpace (BoundedElem (A₀ := A₀) M) nag.toUniformSpace :=
    bdds_complete_of_tauFormStar_complete hM hcomp
  let ringInst : Ring (BoundedElem (A₀ := A₀) M) :=
    { nag.toAddCommGroup with
      mul := fun a b ↦ ⟨bddsWeakMul hM_IA hC a.val b.val⟩
      one := ⟨bddsOne hM_IA⟩
      left_distrib := fun a b c ↦ BoundedElem.ext (bddsWeakMul_add_right hM_IA hC a.val b.val c.val)
      right_distrib := fun a b c ↦ BoundedElem.ext (bddsWeakMul_add_left hM_IA hC a.val b.val c.val)
      zero_mul := fun a ↦ BoundedElem.ext (bddsWeakMul_zero_left hM_IA hC a.val)
      mul_zero := fun a ↦ BoundedElem.ext (bddsWeakMul_zero_right hM_IA hC a.val)
      mul_assoc := fun a b c ↦ BoundedElem.ext (bddsWeakMul_assoc hM_IA hC a.val b.val c.val)
      one_mul := fun a ↦ BoundedElem.ext (bddsWeakMul_one_left hM_IA hC a.val)
      mul_one := fun a ↦ BoundedElem.ext (bddsWeakMul_one_right hM_IA hC a.val) }
  let normedRingInst : NormedRing (BoundedElem (A₀ := A₀) M) :=
    { nag.toMetricSpace, ringInst with
      norm := fun a ↦ bddsNorm a.val
      dist_eq := fun _ _ ↦ rfl
      norm_mul_le := fun a b ↦ bddsNorm_bddsWeakMul_le hM_IA hC a.val b.val }
  let starRingInst : @StarRing (BoundedElem (A₀ := A₀) M)
      normedRingInst.toNonUnitalNonAssocSemiring :=
    { star := fun a ↦ ⟨bddsStar hM_QA a.val⟩
      star_involutive := fun a ↦ BoundedElem.ext (bddsStar_bddsStar hM_QA a.val)
      star_mul := fun a b ↦ BoundedElem.ext (bddsStar_bddsWeakMul hM_IA hC a.val b.val)
      star_add := fun a b ↦ BoundedElem.ext (bddsStar_add hM_QA a.val b.val) }
  let cstarRingInst : @CStarRing (BoundedElem (A₀ := A₀) M) normedRingInst.toNonUnitalNormedRing
      starRingInst :=
    { norm_mul_self_le := fun a ↦ by
        change bddsNorm a.val * bddsNorm a.val ≤
          bddsNorm (bddsWeakMul hM_IA hC (bddsStar hM_QA a.val) a.val)
        rw [bddsNorm_bddsStar_bddsWeakMul_self hM_IA hC a.val, sq] }
  let algInst : @Algebra ℂ (BoundedElem (A₀ := A₀) M) _ normedRingInst.toSemiring :=
    { smul := fun c a ↦ ⟨c • a.val⟩
      algebraMap :=
        { toFun := fun c ↦ ⟨c • bddsOne hM_IA⟩
          map_one' := BoundedElem.ext (one_smul ℂ _)
          map_mul' := fun c₁ c₂ ↦ BoundedElem.ext (by
            change (c₁ * c₂) • bddsOne hM_IA =
              bddsWeakMul hM_IA hC (c₁ • bddsOne hM_IA) (c₂ • bddsOne hM_IA)
            rw [bddsWeakMul_smul_left, bddsWeakMul_smul_right, bddsWeakMul_one_left, mul_smul])
          map_zero' := BoundedElem.ext (zero_smul ℂ _)
          map_add' := fun c₁ c₂ ↦ BoundedElem.ext (add_smul c₁ c₂ _) }
      commutes' := fun c a ↦ BoundedElem.ext (by
        change bddsWeakMul hM_IA hC (c • bddsOne hM_IA) a.val =
          bddsWeakMul hM_IA hC a.val (c • bddsOne hM_IA)
        rw [bddsWeakMul_smul_left, bddsWeakMul_smul_right, bddsWeakMul_one_left,
          bddsWeakMul_one_right])
      smul_def' := fun c a ↦ BoundedElem.ext (by
        change c • a.val = bddsWeakMul hM_IA hC (c • bddsOne hM_IA) a.val
        rw [bddsWeakMul_smul_left, bddsWeakMul_one_left]) }
  let normedAlgInst : @NormedAlgebra ℂ (BoundedElem (A₀ := A₀) M) _
      normedRingInst.toSeminormedRing :=
    { algInst with
      norm_smul_le := fun c a ↦ by
        change bddsNorm (c • a.val) ≤ ‖c‖ * bddsNorm a.val
        rw [bddsNorm_coe, bddsNorm_coe]
        exact (mBoundNorm_smul (mem_bddsSubmodule_iff.mp a.val.2) c).le }
  let starModInst : @StarModule ℂ (BoundedElem (A₀ := A₀) M) _ starRingInst.toStar
      normedAlgInst.toSMul :=
    { star_smul := fun c a ↦ BoundedElem.ext (bddsStar_smul hM_QA c a.val) }
  { normedRingInst, starRingInst, hcs, cstarRingInst, normedAlgInst, starModInst with }

/-- The multiplication of `cstarAlgebra_of_tauFormStar_complete` is `bddsWeakMul`. -/
theorem cstarAlgebra_of_tauFormStar_complete_mul [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (a b : BoundedElem (A₀ := A₀) M) :
    let _ := cstarAlgebra_of_tauFormStar_complete hM hC hcomp
    (a * b).val = bddsWeakMul hM.1.1 hC a.val b.val := by rfl

/-- The involution of `cstarAlgebra_of_tauFormStar_complete` is `bddsStar`. -/
theorem cstarAlgebra_of_tauFormStar_complete_star [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (a : BoundedElem (A₀ := A₀) M) :
    let _ := cstarAlgebra_of_tauFormStar_complete hM hC hcomp
    (star a).val = bddsStar (hM.1.1.trans IA_subset_QA) a.val := by rfl

/-- The norm of `cstarAlgebra_of_tauFormStar_complete` is `bddsNorm` (`‖·‖^ℳ_b`). -/
theorem cstarAlgebra_of_tauFormStar_complete_norm [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (a : BoundedElem (A₀ := A₀) M) :
    let _ := cstarAlgebra_of_tauFormStar_complete hM hC hcomp
    ‖a‖ = bddsNorm a.val := by rfl

/-- The unit of `cstarAlgebra_of_tauFormStar_complete` is `bddsOne` (`qunit A A₀`). -/
theorem cstarAlgebra_of_tauFormStar_complete_one [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))) :
    let _ := cstarAlgebra_of_tauFormStar_complete hM hC hcomp
    (1 : BoundedElem (A₀ := A₀) M).val = bddsOne hM.1.1 := by rfl

/-- The addition of `cstarAlgebra_of_tauFormStar_complete` agrees with `bddsSubmodule` addition. -/
theorem cstarAlgebra_of_tauFormStar_complete_add [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (a b : BoundedElem (A₀ := A₀) M) :
    let _ := cstarAlgebra_of_tauFormStar_complete hM hC hcomp
    (a + b).val = a.val + b.val := by rfl

/-- The scalar multiplication of `cstarAlgebra_of_tauFormStar_complete` agrees with
`bddsSubmodule`. -/
theorem cstarAlgebra_of_tauFormStar_complete_smul [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauFormStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (c : ℂ) (a : BoundedElem (A₀ := A₀) M) :
    let _ := cstarAlgebra_of_tauFormStar_complete hM hC hcomp
    (c • a).val = c • a.val := by rfl

/-- Theorem 5.7 (`thm struct`, `main.tex:884-906`): If `(A, A₀)` is a unital quasi \*-algebra,
`ℳ ⊆ ℐ_{A₀}(A)` is sufficient, condition `(C)` holds, and `A` is `τ^ℳ_{s*}`-complete, then
`A^ℳ_b` (`BoundedElem M`) is a `CStarAlgebra` with weak multiplication `◇`, involution `*`,
and norm `‖·‖^ℳ_b`. -/
@[instance_reducible]
noncomputable def thm_struct_cstarAlgebra [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauStrongStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))) :
    CStarAlgebra (BoundedElem (A₀ := A₀) M) :=
  cstarAlgebra_of_tauFormStar_complete hM hC (prop_5_6_complete_tauFormStar hM hcomp)

/-- The multiplication of `thm_struct_cstarAlgebra` is `bddsWeakMul`. -/
theorem thm_struct_mul [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauStrongStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (a b : BoundedElem (A₀ := A₀) M) :
    let _ := thm_struct_cstarAlgebra hM hC hcomp
    (a * b).val = bddsWeakMul hM.1.1 hC a.val b.val := by rfl

/-- The involution of `thm_struct_cstarAlgebra` is `bddsStar`. -/
theorem thm_struct_star [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauStrongStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (a : BoundedElem (A₀ := A₀) M) :
    let _ := thm_struct_cstarAlgebra hM hC hcomp
    (star a).val = bddsStar (hM.1.1.trans IA_subset_QA) a.val := by rfl

/-- The norm of `thm_struct_cstarAlgebra` is `bddsNorm` (`‖·‖^ℳ_b`). -/
theorem thm_struct_norm [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauStrongStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA)))
    (a : BoundedElem (A₀ := A₀) M) :
    let _ := thm_struct_cstarAlgebra hM hC hcomp
    ‖a‖ = bddsNorm a.val := by rfl

/-- The unit of `thm_struct_cstarAlgebra` is `bddsOne` (`qunit A A₀`). -/
theorem thm_struct_one [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : IsSufficient (A₀ := A₀) M)
    (hC : ConditionC (A₀ := A₀) M)
    (hcomp : @CompleteSpace A
      (tauStrongStarUniformSpace (A₀ := A₀) M (hM.1.1.trans IA_subset_QA))) :
    let _ := thm_struct_cstarAlgebra hM hC hcomp
    (1 : BoundedElem (A₀ := A₀) M).val = bddsOne hM.1.1 := by rfl

end Papers.arxiv_2304_05725
