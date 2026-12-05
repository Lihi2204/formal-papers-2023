module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tatjana Petek, Valery G. Romanovski,
   "Computation of Normal Forms for Systems with Many Parameters", arXiv:2305.01739,
   https://arxiv.org/abs/2305.01739. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01739.ParamVectorField

/-!
# Generalized Formal Vector Fields and the Isomorphism with M

This module formalizes the space `𝒜` of generalized formal vector fields `∑_μ θ_μ a^μ` over a
commutative ring `F`, its commuting weighted-Euler derivations, its unconditional Lie-algebra
structure, the derivative matrix operator `𝔇`, the level filtration `𝒜_k`, the admissible Lie
subalgebra, the Lie-algebra isomorphism `𝔗` onto `paramFieldLieSubalgebra`, and concrete negative
witnesses when `Ltilde` has `-1` entries.

## Main declarations

- `Papers.arxiv_2305_01739.GeneralizedVectorField`,
  `Papers.arxiv_2305_01739.coeffVec`, `Papers.arxiv_2305_01739.monomial`,
  `Papers.arxiv_2305_01739.gvfHadamardSMul`: the generalized formal vector field carrier `𝒜`,
  parameter-indexed vector coefficients `θ_μ`, monomial fields `θ a^μ`, and the Hadamard
  `(Fin n → F)`-module action compatible with the `F`-module structure.
- `Papers.arxiv_2305_01739.weightedDeriv`, `Papers.arxiv_2305_01739.weightedDeriv_comm`,
  `Papers.arxiv_2305_01739.coeffVec_lie`,
  `Papers.arxiv_2305_01739.instLieRingGeneralizedVectorField`,
  `Papers.arxiv_2305_01739.instLieAlgebraGeneralizedVectorField`: commuting weighted-Euler
  derivations on `MvPowerSeries (Fin ℓ) F`, the explicit bracket expansion, and the unconditional
  `F`-Lie algebra structure on `𝒜`.
- `Papers.arxiv_2305_01739.gvfDerivMatrix`,
  `Papers.arxiv_2305_01739.gvfDerivMatrix_mulVec_sub_eq_bracketCoeffVec`: the matrix operator `𝔇`
  and its bracket identity.
- `Papers.arxiv_2305_01739.gvfLevelSubmodule`,
  `Papers.arxiv_2305_01739.gvfLevelGeSubmodule`, `Papers.arxiv_2305_01739.gvfLevelProj`,
  `Papers.arxiv_2305_01739.lie_mem_gvfLevelSubmodule`,
  `Papers.arxiv_2305_01739.iterate_ad_mem_gvfLevelSubmodule`: level submodules `𝒜_k`, level-ge
  filtration, level projections, and iterated-adjoint level lifting.
- `Papers.arxiv_2305_01739.IsAdmissibleGVF`,
  `Papers.arxiv_2305_01739.admissibleGVFSubalgebra`,
  `Papers.arxiv_2305_01739.toParamFieldEquiv`,
  `Papers.arxiv_2305_01739.admissibleGVFSubalgebra_eq_top_of_nonneg`: the admissible Lie
  subalgebra of `𝒜`, its `F`-Lie algebra isomorphism onto `paramFieldLieSubalgebra`, and full
  equality with `⊤` when `Ltilde` is entrywise nonnegative.
- `Papers.arxiv_2305_01739.errata_gvf_ex_level_one_not_mem`,
  `Papers.arxiv_2305_01739.errata_gvf_ex_level_two_not_mem`,
  `Papers.arxiv_2305_01739.admissibleGVFSubalgebra_ex_ne_top`,
  `Papers.arxiv_2305_01739.errata_gvf_minimal_level_one_not_mem`,
  `Papers.arxiv_2305_01739.errata_gvf_minimal_level_two_not_mem`,
  `Papers.arxiv_2305_01739.admissibleGVFSubalgebra_minimal_ne_top`: explicit witnesses showing
  `admissibleGVFSubalgebra Ltilde ≠ ⊤` when `Ltilde` has `-1` entries.

## Source correspondence

- `main.tex` (`arXiv:2305.01739v1`, Section 4):
  - Generalized vector fields `\mathcal{A}` and `\mathcal{A}_k`: `GeneralizedVectorField`,
    `coeffVec`, `monomial`, `gvfHadamardSMul`, `instModuleHadamard`, `gvfLevelSubmodule`,
    `eq_sum_monomial_of_mem_gvfLevelSubmodule`.
  - Isomorphism `\mathfrak{T}` (`\eqref{T}`): `IsAdmissibleGVF`, `admissibleGVFSubalgebra`,
    `toParamField`, `toParamFieldEquiv`, `paramVecCoeff_toParamFieldEquiv`,
    `toParamFieldEquiv_mem_levelSubmodule_iff`, `toParamFieldEquiv_monomial`,
    `admissibleGVFSubalgebra_eq_top_of_nonneg`.
  - Lie bracket `\eqref{lie_di}` and Lie algebra `\mathcal{A}`: `weightedDeriv`,
    `weightedDeriv_comm`, `coeffVec_lie`, `instLieRingGeneralizedVectorField`,
    `instLieAlgebraGeneralizedVectorField`.
  - Matrix operator `\mathfrak{D}`: `gvfDerivMatrix`, `gvfDerivMatrix_mulVec`,
    `gvfDerivMatrix_mulVec_sub_eq_bracketCoeffVec`.

## Formalization Notes

In `main.tex` (`arXiv:2305.01739v1`, Section 4), `\eqref{T}` is
stated as an isomorphism `\mathfrak{T} : \mathcal{A} \to M` on all of `\mathcal{A}`. When
`\tilde L` contains `-1` entries (including `\eqref{ex}`), `\mathcal{A}` contains terms outside
the domain of `\mathfrak{T}` into `M` (at level `1` when `L_i(\mu) = -1` and `\theta_{\mu, j} \ne 0`
for `j \ne i`, and at level `s \ge 2` when `L_i(\mu) \le -2`), witnessed by
`errata_gvf_ex_level_one_not_mem`, `errata_gvf_ex_level_two_not_mem`,
`admissibleGVFSubalgebra_ex_ne_top`, and the minimal `1 \times 2` matrix witnesses. Restricting to
`admissibleGVFSubalgebra Ltilde` yields a genuine Lie-algebra isomorphism onto `M` (and equals
`\top` whenever `\tilde L` has nonnegative entries), while `\eqref{lie_di}` still makes all of
`\mathcal{A}` an `F`-Lie algebra via the commuting weighted-Euler derivations `weightedDeriv`.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2305_01739

open PaperLib

/-! ### 1. Carrier `GeneralizedVectorField`, coefficients, monomials, and Hadamard module -/

/-- A generalized formal vector field `∑_μ θ_μ a^μ` associated with the parameter exponent matrix
`Ltilde : Matrix (Fin ℓ) (Fin n) ℤ`, represented by an `n`-tuple of parameter power series. -/
@[ext]
structure GeneralizedVectorField {ℓ n : ℕ} (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (F : Type*) where
  /-- The component power series `(θ_1(a), ..., θ_n(a))` in `MvPowerSeries (Fin ℓ) F`. -/
  val : Fin n → MvPowerSeries (Fin ℓ) F

section Carrier

variable {ℓ n : ℕ} {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {F : Type*}

/-- Componentwise extensionality characterization for `GeneralizedVectorField`. -/
theorem ext_gvf_val_iff {θ φ : GeneralizedVectorField Ltilde F} :
    θ = φ ↔ ∀ j : Fin n, θ.val j = φ.val j :=
  ⟨fun h j ↦ congrArg (fun w ↦ w.val j) h, fun h ↦ GeneralizedVectorField.ext (funext h)⟩

private lemma ext_gvf_val {θ φ : GeneralizedVectorField Ltilde F}
    (h : ∀ j : Fin n, θ.val j = φ.val j) : θ = φ :=
  GeneralizedVectorField.ext (funext h)

instance [Zero F] : Zero (GeneralizedVectorField Ltilde F) := ⟨⟨0⟩⟩
instance [Zero F] : Inhabited (GeneralizedVectorField Ltilde F) := ⟨0⟩
instance [AddMonoid F] : Add (GeneralizedVectorField Ltilde F) := ⟨fun θ φ ↦ ⟨θ.val + φ.val⟩⟩
instance [AddGroup F] : Neg (GeneralizedVectorField Ltilde F) := ⟨fun θ ↦ ⟨-θ.val⟩⟩
instance [AddGroup F] : Sub (GeneralizedVectorField Ltilde F) := ⟨fun θ φ ↦ ⟨θ.val - φ.val⟩⟩

instance instSMulGeneralizedVectorField {S : Type*} [SMul S (MvPowerSeries (Fin ℓ) F)] :
    SMul S (GeneralizedVectorField Ltilde F) :=
  ⟨fun c θ ↦ ⟨c • θ.val⟩⟩

@[simp, grind =] theorem val_gvf_zero [Zero F] :
    (0 : GeneralizedVectorField Ltilde F).val = 0 := rfl
@[simp, grind =] theorem val_gvf_add [AddMonoid F] (θ φ : GeneralizedVectorField Ltilde F) :
    (θ + φ).val = θ.val + φ.val := rfl
@[simp, grind =] theorem val_gvf_neg [AddGroup F] (θ : GeneralizedVectorField Ltilde F) :
    (-θ).val = -θ.val := rfl
@[simp, grind =] theorem val_gvf_sub [AddGroup F] (θ φ : GeneralizedVectorField Ltilde F) :
    (θ - φ).val = θ.val - φ.val := rfl
@[simp, grind =] theorem val_gvf_smul {S : Type*} [SMul S (MvPowerSeries (Fin ℓ) F)]
    (c : S) (θ : GeneralizedVectorField Ltilde F) : (c • θ).val = c • θ.val := rfl

instance [AddCommMonoid F] : AddCommMonoid (GeneralizedVectorField Ltilde F) where
  add := (· + ·)
  add_assoc _ _ _ := by refine ext_gvf_val fun _ ↦ add_assoc _ _ _
  zero := 0
  zero_add _ := by refine ext_gvf_val fun _ ↦ zero_add _
  add_zero _ := by refine ext_gvf_val fun _ ↦ add_zero _
  nsmul := (· • ·)
  nsmul_zero _ := by refine ext_gvf_val fun _ ↦ zero_nsmul _
  nsmul_succ _ _ := by refine ext_gvf_val fun _ ↦ succ_nsmul _ _
  add_comm _ _ := by refine ext_gvf_val fun _ ↦ add_comm _ _

instance [AddCommGroup F] : AddCommGroup (GeneralizedVectorField Ltilde F) where
  neg := (- ·)
  sub := (· - ·)
  sub_eq_add_neg _ _ := by refine ext_gvf_val fun _ ↦ sub_eq_add_neg _ _
  zsmul := (· • ·)
  zsmul_zero' _ := by refine ext_gvf_val fun _ ↦ zero_zsmul _
  zsmul_succ' k θ := by refine ext_gvf_val fun j ↦ SubNegMonoid.zsmul_succ' k (θ.val j)
  zsmul_neg' k θ := by refine ext_gvf_val fun j ↦ SubNegMonoid.zsmul_neg' k (θ.val j)
  neg_add_cancel _ := by refine ext_gvf_val fun _ ↦ neg_add_cancel _

instance instModuleGeneralizedVectorField [Semiring F] :
    Module F (GeneralizedVectorField Ltilde F) where
  smul := (· • ·)
  one_smul θ := by refine ext_gvf_val fun j ↦ one_smul F (θ.val j)
  mul_smul r s θ := by refine ext_gvf_val fun j ↦ mul_smul r s (θ.val j)
  smul_zero r := by refine ext_gvf_val fun j ↦ (smul_zero r : r • (0 : MvPowerSeries (Fin ℓ) F) = 0)
  smul_add r θ φ := by refine ext_gvf_val fun j ↦ smul_add r (θ.val j) (φ.val j)
  add_smul r s θ := by refine ext_gvf_val fun j ↦ add_smul r s (θ.val j)
  zero_smul θ := by refine ext_gvf_val fun j ↦ zero_smul F (θ.val j)

@[simp, grind =] theorem val_gvf_sum {ι : Type*} [AddCommMonoid F] (s : Finset ι)
    (f : ι → GeneralizedVectorField Ltilde F) :
    (∑ i ∈ s, f i).val = ∑ i ∈ s, (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

end Carrier

section CoeffVecAndMonomial

variable {ℓ n : ℕ} {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {F : Type*}

section Semiring

variable [Semiring F]

/-- The vector coefficient `θ_μ ∈ Fin n → F` of `a^μ` in a generalized formal vector field `θ`. -/
def coeffVec (θ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) : Fin n → F :=
  fun j ↦ MvPowerSeries.coeff μ (θ.val j)

theorem coeffVec_def (θ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec θ μ = fun j ↦ MvPowerSeries.coeff μ (θ.val j) := rfl
@[simp, grind =] theorem coeffVec_apply (θ : GeneralizedVectorField Ltilde F)
    (μ : Fin ℓ →₀ ℕ) (j : Fin n) : coeffVec θ μ j = MvPowerSeries.coeff μ (θ.val j) := rfl

/-- Two generalized vector fields with identical `coeffVec` at every multi-index are equal. -/
theorem ext_coeffVec {θ φ : GeneralizedVectorField Ltilde F}
    (h : ∀ μ : Fin ℓ →₀ ℕ, coeffVec θ μ = coeffVec φ μ) : θ = φ :=
  ext_gvf_val fun j ↦ MvPowerSeries.ext fun μ ↦ congrFun (h μ) j

theorem ext_coeffVec_iff {θ φ : GeneralizedVectorField Ltilde F} :
    θ = φ ↔ ∀ μ : Fin ℓ →₀ ℕ, coeffVec θ μ = coeffVec φ μ :=
  ⟨fun h _ ↦ h ▸ rfl, ext_coeffVec⟩

@[simp] theorem coeffVec_zero (μ : Fin ℓ →₀ ℕ) :
    coeffVec (0 : GeneralizedVectorField Ltilde F) μ = 0 := by ext j; simp
@[simp] theorem coeffVec_add (θ φ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (θ + φ) μ = coeffVec θ μ + coeffVec φ μ := by ext j; simp
@[simp] theorem coeffVec_smul (c : F) (θ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (c • θ) μ = c • coeffVec θ μ := by ext j; simp

/-- Monomial generalized vector field `θ a^μ`. -/
def monomial (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) : GeneralizedVectorField Ltilde F :=
  ⟨fun j ↦ MvPowerSeries.monomial μ (θ j)⟩

theorem monomial_def (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    (monomial μ θ : GeneralizedVectorField Ltilde F) =
      ⟨fun j ↦ MvPowerSeries.monomial μ (θ j)⟩ := rfl
@[simp, grind =] theorem val_monomial (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) (j : Fin n) :
    (monomial (Ltilde := Ltilde) μ θ).val j = MvPowerSeries.monomial μ (θ j) := rfl

@[simp] theorem coeffVec_monomial (μ ν : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    coeffVec (monomial (Ltilde := Ltilde) μ θ) ν = if ν = μ then θ else 0 := by
  classical
  ext j; rw [coeffVec_apply, val_monomial, MvPowerSeries.coeff_monomial]; split_ifs <;> simp

theorem coeffVec_monomial_same (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    coeffVec (monomial (Ltilde := Ltilde) μ θ) μ = θ := by simp
theorem coeffVec_monomial_of_ne {μ ν : Fin ℓ →₀ ℕ} (h : ν ≠ μ) (θ : Fin n → F) :
    coeffVec (monomial (Ltilde := Ltilde) μ θ) ν = 0 := by simp [h]
@[simp] theorem monomial_zero_right (μ : Fin ℓ →₀ ℕ) :
    (monomial μ (0 : Fin n → F) : GeneralizedVectorField Ltilde F) = 0 :=
  ext_gvf_val fun j ↦ by simp
theorem monomial_add_right (μ : Fin ℓ →₀ ℕ) (θ₁ θ₂ : Fin n → F) :
    (monomial μ (θ₁ + θ₂) : GeneralizedVectorField Ltilde F) =
      monomial μ θ₁ + monomial μ θ₂ :=
  ext_gvf_val fun j ↦ by simp [map_add]
@[simp] theorem smul_monomial (c : F) (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    c • (monomial μ θ : GeneralizedVectorField Ltilde F) = monomial μ (c • θ) :=
  ext_coeffVec fun ν ↦ by
    rw [coeffVec_smul, coeffVec_monomial, coeffVec_monomial]; split_ifs <;> simp

/-- Componentwise Hadamard `(Fin n → F)`-action on generalized vector fields:
`(φ ⊙ θ)_j = φ_j θ_j`. -/
def gvfHadamardSMul (φ : Fin n → F) (θ : GeneralizedVectorField Ltilde F) :
    GeneralizedVectorField Ltilde F :=
  ⟨fun j ↦ MvPowerSeries.C (φ j) * θ.val j⟩

theorem gvfHadamardSMul_def (φ : Fin n → F) (θ : GeneralizedVectorField Ltilde F) :
    gvfHadamardSMul φ θ = ⟨fun j ↦ MvPowerSeries.C (φ j) * θ.val j⟩ := rfl
@[simp, grind =] theorem val_gvfHadamardSMul (φ : Fin n → F)
    (θ : GeneralizedVectorField Ltilde F) (j : Fin n) :
    (gvfHadamardSMul φ θ).val j = MvPowerSeries.C (φ j) * θ.val j := rfl
@[simp] theorem coeffVec_gvfHadamardSMul (φ : Fin n → F)
    (θ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (gvfHadamardSMul φ θ) μ = φ * coeffVec θ μ := by
  ext j; simp [coeffVec_apply, val_gvfHadamardSMul]

@[simp] theorem gvfHadamardSMul_one (θ : GeneralizedVectorField Ltilde F) :
    gvfHadamardSMul (fun _ ↦ (1 : F)) θ = θ := ext_gvf_val fun j ↦ by simp
@[simp] theorem gvfHadamardSMul_zero (φ : Fin n → F) :
    gvfHadamardSMul φ (0 : GeneralizedVectorField Ltilde F) = 0 := ext_gvf_val fun j ↦ by simp
@[simp] theorem zero_gvfHadamardSMul (θ : GeneralizedVectorField Ltilde F) :
    gvfHadamardSMul (0 : Fin n → F) θ = 0 := ext_gvf_val fun j ↦ by simp
theorem gvfHadamardSMul_add (φ : Fin n → F) (θ₁ θ₂ : GeneralizedVectorField Ltilde F) :
    gvfHadamardSMul φ (θ₁ + θ₂) = gvfHadamardSMul φ θ₁ + gvfHadamardSMul φ θ₂ :=
  ext_gvf_val fun j ↦ by simp [mul_add]
theorem add_gvfHadamardSMul (φ ψ : Fin n → F) (θ : GeneralizedVectorField Ltilde F) :
    gvfHadamardSMul (φ + ψ) θ = gvfHadamardSMul φ θ + gvfHadamardSMul ψ θ :=
  ext_gvf_val fun j ↦ by simp [add_mul]
theorem gvfHadamardSMul_mul (φ ψ : Fin n → F) (θ : GeneralizedVectorField Ltilde F) :
    gvfHadamardSMul (φ * ψ) θ = gvfHadamardSMul φ (gvfHadamardSMul ψ θ) :=
  ext_gvf_val fun j ↦ by simp [mul_assoc]
theorem gvfHadamardSMul_const (c : F) (θ : GeneralizedVectorField Ltilde F) :
    gvfHadamardSMul (fun _ ↦ c) θ = c • θ :=
  ext_gvf_val fun j ↦ by
    rw [val_gvfHadamardSMul, val_gvf_smul, Pi.smul_apply, MvPowerSeries.smul_eq_C_mul]
theorem gvfHadamardSMul_monomial (φ : Fin n → F) (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    gvfHadamardSMul φ (monomial (Ltilde := Ltilde) μ θ) = monomial μ (φ * θ) :=
  ext_coeffVec fun ν ↦ by
    rw [coeffVec_gvfHadamardSMul, coeffVec_monomial, coeffVec_monomial]; split_ifs <;> simp

instance instSMulHadamard : SMul (Fin n → F) (GeneralizedVectorField Ltilde F) :=
  ⟨gvfHadamardSMul⟩

theorem smul_hadamard_eq (φ : Fin n → F) (θ : GeneralizedVectorField Ltilde F) :
    φ • θ = gvfHadamardSMul φ θ := rfl

end Semiring

section CommSemiring

variable [CommSemiring F]

instance instModuleHadamard : Module (Fin n → F) (GeneralizedVectorField Ltilde F) where
  smul := gvfHadamardSMul
  one_smul θ := by exact gvfHadamardSMul_one θ
  mul_smul φ ψ θ := by exact gvfHadamardSMul_mul φ ψ θ
  smul_zero φ := by exact gvfHadamardSMul_zero φ
  smul_add φ θ₁ θ₂ := by exact gvfHadamardSMul_add φ θ₁ θ₂
  add_smul φ ψ θ := by exact add_gvfHadamardSMul φ ψ θ
  zero_smul θ := by exact zero_gvfHadamardSMul θ

instance instIsScalarTowerHadamard :
    IsScalarTower F (Fin n → F) (GeneralizedVectorField Ltilde F) where
  smul_assoc c φ θ := by
    refine ext_gvf_val fun j ↦ ?_
    change MvPowerSeries.C (c * φ j) * θ.val j = c • (MvPowerSeries.C (φ j) * θ.val j)
    rw [map_mul, MvPowerSeries.smul_eq_C_mul, mul_assoc]

instance instSMulCommClassHadamard :
    SMulCommClass F (Fin n → F) (GeneralizedVectorField Ltilde F) where
  smul_comm c φ θ := by
    refine ext_gvf_val fun j ↦ ?_
    change c • (MvPowerSeries.C (φ j) * θ.val j) = MvPowerSeries.C (φ j) * (c • θ.val j)
    rw [MvPowerSeries.smul_eq_C_mul, MvPowerSeries.smul_eq_C_mul, mul_left_comm]

end CommSemiring

section Ring

variable [Ring F]

@[simp] theorem coeffVec_neg (θ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (-θ) μ = -coeffVec θ μ := by ext j; simp
@[simp] theorem coeffVec_sub (θ φ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (θ - φ) μ = coeffVec θ μ - coeffVec φ μ := by ext j; simp
@[simp] theorem coeffVec_sum {ι : Type*} (s : Finset ι)
    (f : ι → GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (∑ i ∈ s, f i) μ = ∑ i ∈ s, coeffVec (f i) μ := by
  ext j; simp [coeffVec_apply, Finset.sum_apply, map_sum]
theorem monomial_neg_right (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    (monomial μ (-θ) : GeneralizedVectorField Ltilde F) = -monomial μ θ :=
  ext_gvf_val fun j ↦ by simp
theorem monomial_sub_right (μ : Fin ℓ →₀ ℕ) (θ₁ θ₂ : Fin n → F) :
    (monomial μ (θ₁ - θ₂) : GeneralizedVectorField Ltilde F) =
      monomial μ θ₁ - monomial μ θ₂ := ext_gvf_val fun j ↦ by simp [map_sub]

end Ring

end CoeffVecAndMonomial

/-! ### 2. Weighted-Euler derivations and Lie algebra structure on `𝒜` -/

section WeightedDeriv

variable {ℓ n : ℕ} {F : Type*} [CommRing F]

/-- The `j`-th weighted-Euler `F`-derivation on `MvPowerSeries (Fin ℓ) F` associated with
`Ltilde`, acting by multiplying the `μ`-coefficient by `(paramExpMap Ltilde μ j : F)`. -/
def weightedDeriv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (j : Fin n) :
    Derivation F (MvPowerSeries (Fin ℓ) F) (MvPowerSeries (Fin ℓ) F) where
  toLinearMap :=
    { toFun := fun p μ ↦ (paramExpMap Ltilde μ j : F) * MvPowerSeries.coeff μ p
      map_add' := fun p q ↦ funext fun μ ↦ by
        change (paramExpMap Ltilde μ j : F) * MvPowerSeries.coeff μ (p + q) = _
        rw [map_add, mul_add]; rfl
      map_smul' := fun r p ↦ funext fun μ ↦ by
        change (paramExpMap Ltilde μ j : F) * MvPowerSeries.coeff μ (r • p) =
          r • ((paramExpMap Ltilde μ j : F) * MvPowerSeries.coeff μ p)
        rw [MvPowerSeries.coeff_smul, smul_eq_mul, mul_left_comm] }
  map_one_eq_zero' := by
    classical
    ext μ
    change (paramExpMap Ltilde μ j : F) * MvPowerSeries.coeff μ (1 : MvPowerSeries (Fin ℓ) F) = 0
    rw [MvPowerSeries.coeff_one]; split_ifs with hμ
    · subst hμ; simp
    · simp
  leibniz' p q := by
    classical
    ext μ
    let D : MvPowerSeries (Fin ℓ) F → MvPowerSeries (Fin ℓ) F :=
      fun h ν ↦ (paramExpMap Ltilde ν j : F) * MvPowerSeries.coeff ν h
    have hD : ∀ h ν, MvPowerSeries.coeff ν (D h) =
        (paramExpMap Ltilde ν j : F) * MvPowerSeries.coeff ν h := fun _ _ ↦ rfl
    change (paramExpMap Ltilde μ j : F) * MvPowerSeries.coeff μ (p * q) =
      MvPowerSeries.coeff μ (p • D q + q • D p)
    rw [map_add, smul_eq_mul, smul_eq_mul, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul,
      mul_comm q, MvPowerSeries.coeff_mul, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    have hadd : paramExpMap Ltilde μ j = paramExpMap Ltilde ab.1 j + paramExpMap Ltilde ab.2 j := by
      rw [← Finset.mem_antidiagonal.mp hab, paramExpMap_add, Pi.add_apply]
    rw [hD, hD, hadd, Int.cast_add]; ring

@[simp, grind =] theorem coeff_weightedDeriv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (j : Fin n)
    (p : MvPowerSeries (Fin ℓ) F) (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (weightedDeriv Ltilde j p) =
      (paramExpMap Ltilde μ j : F) * MvPowerSeries.coeff μ p := rfl

@[simp] theorem weightedDeriv_monomial (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (j : Fin n)
    (μ : Fin ℓ →₀ ℕ) (c : F) :
    weightedDeriv Ltilde j (MvPowerSeries.monomial μ c) =
      (paramExpMap Ltilde μ j : F) • MvPowerSeries.monomial μ c := by
  classical
  ext ν; rw [coeff_weightedDeriv, MvPowerSeries.coeff_smul, MvPowerSeries.coeff_monomial]
  split_ifs with hν
  · subst hν; rfl
  · simp

@[simp] theorem weightedDeriv_C (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (j : Fin n) (c : F) :
    weightedDeriv Ltilde j (MvPowerSeries.C c) = 0 := by
  rw [← MvPowerSeries.monomial_zero_eq_C_apply, weightedDeriv_monomial, paramExpMap_zero,
    Pi.zero_apply, Int.cast_zero, zero_smul]

@[simp] theorem weightedDeriv_X (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (j : Fin n) (q : Fin ℓ) :
    weightedDeriv Ltilde j (MvPowerSeries.X q : MvPowerSeries (Fin ℓ) F) =
      (Ltilde q j : F) • MvPowerSeries.X q := by
  rw [MvPowerSeries.X_def, weightedDeriv_monomial, paramExpMap_single]

/-- Any two weighted-Euler derivations `weightedDeriv Ltilde j` and `weightedDeriv Ltilde k`
commute on `MvPowerSeries (Fin ℓ) F`. -/
theorem weightedDeriv_comm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (j k : Fin n)
    (p : MvPowerSeries (Fin ℓ) F) :
    weightedDeriv Ltilde j (weightedDeriv Ltilde k p) =
      weightedDeriv Ltilde k (weightedDeriv Ltilde j p) := by
  ext μ; simp only [coeff_weightedDeriv]; exact mul_left_comm _ _ _

@[simp] theorem weightedDeriv_lie (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (j k : Fin n) :
    ⁅weightedDeriv (F := F) Ltilde j, weightedDeriv (F := F) Ltilde k⁆ = 0 := by
  ext p; rw [Derivation.commutator_apply, FunLike.coe_zero, Pi.zero_apply,
    weightedDeriv_comm, sub_self]

end WeightedDeriv

section LieStructure

variable {ℓ n : ℕ} {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {F : Type*} [CommRing F]

/-- The Lie bracket on `GeneralizedVectorField Ltilde F` induced by the commuting
weighted-Euler derivations `weightedDeriv Ltilde j`. -/
instance instBracketGeneralizedVectorField :
    Bracket (GeneralizedVectorField Ltilde F) (GeneralizedVectorField Ltilde F) where
  bracket θ φ := ⟨fun r ↦ ∑ j : Fin n,
    (θ.val j * weightedDeriv Ltilde j (φ.val r) - φ.val j * weightedDeriv Ltilde j (θ.val r))⟩

@[simp, grind =] theorem val_gvf_lie (θ φ : GeneralizedVectorField Ltilde F) (r : Fin n) :
    ⁅θ, φ⁆.val r = ∑ j : Fin n,
      (θ.val j * weightedDeriv Ltilde j (φ.val r) -
        φ.val j * weightedDeriv Ltilde j (θ.val r)) := rfl

private lemma coeff_mul_weightedDeriv (j : Fin n) (p q : MvPowerSeries (Fin ℓ) F)
    (κ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff κ (p * weightedDeriv Ltilde j q) =
      ∑ mn ∈ Finset.antidiagonal κ,
        (paramExpMap Ltilde mn.2 j : F) * MvPowerSeries.coeff mn.1 p *
          MvPowerSeries.coeff mn.2 q := by
  classical
  rw [MvPowerSeries.coeff_mul]
  refine Finset.sum_congr rfl fun mn _ ↦ ?_
  rw [coeff_weightedDeriv]; ring

/-- Coefficient formula for the Lie bracket on `GeneralizedVectorField Ltilde F`. -/
theorem coeffVec_lie (θ φ : GeneralizedVectorField Ltilde F) (κ : Fin ℓ →₀ ℕ) :
    coeffVec ⁅θ, φ⁆ κ =
      ∑ mn ∈ Finset.antidiagonal κ,
        bracketCoeffVec Ltilde mn.1 mn.2 (coeffVec θ mn.1) (coeffVec φ mn.2) := by
  classical
  ext r
  rw [coeffVec_apply, val_gvf_lie, map_sum, Finset.sum_apply]
  simp_rw [map_sub, coeff_mul_weightedDeriv, Finset.sum_sub_distrib,
    Finset.sum_comm (s := Finset.univ) (t := Finset.antidiagonal κ)]
  have hswap :
      ∑ mn ∈ Finset.antidiagonal κ, ∑ j : Fin n,
        (paramExpMap Ltilde mn.2 j : F) * MvPowerSeries.coeff mn.1 (φ.val j) *
          MvPowerSeries.coeff mn.2 (θ.val r) =
      ∑ mn ∈ Finset.antidiagonal κ, ∑ j : Fin n,
        (paramExpMap Ltilde mn.1 j : F) * MvPowerSeries.coeff mn.2 (φ.val j) *
          MvPowerSeries.coeff mn.1 (θ.val r) :=
    Finset.sum_equiv (Equiv.prodComm _ _)
      (fun _ ↦ by simp [Finset.mem_antidiagonal, add_comm]) (fun _ _ ↦ rfl)
  rw [hswap, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun mn _ ↦ ?_
  rw [bracketCoeffVec_apply, Finset.sum_mul, Finset.sum_mul]
  simp_rw [← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [coeffVec_apply]

/-- Lie bracket of two monomial generalized vector fields. -/
theorem lie_monomial (μ ν : Fin ℓ →₀ ℕ) (θ φ : Fin n → F) :
    ⁅(monomial μ θ : GeneralizedVectorField Ltilde F),
        (monomial ν φ : GeneralizedVectorField Ltilde F)⁆ =
      monomial (μ + ν) (bracketCoeffVec Ltilde μ ν θ φ) := by
  classical
  refine ext_coeffVec fun κ ↦ ?_
  rw [coeffVec_lie, coeffVec_monomial]
  have hsingle : ∀ a b : Fin ℓ →₀ ℕ,
      bracketCoeffVec Ltilde a b (coeffVec (monomial (Ltilde := Ltilde) μ θ) a)
        (coeffVec (monomial (Ltilde := Ltilde) ν φ) b) =
      if a = μ ∧ b = ν then bracketCoeffVec Ltilde μ ν θ φ else 0 := fun a b ↦ by
    rw [coeffVec_monomial, coeffVec_monomial]
    by_cases ha : a = μ <;> by_cases hb : b = ν
    · rw [ite_eq_left ha, ite_eq_left hb, ite_eq_left ⟨ha, hb⟩, ha, hb]
    · rw [ite_eq_right hb, bracketCoeffVec_zero_right, ite_eq_right fun h ↦ hb h.2]
    · rw [ite_eq_right ha, bracketCoeffVec_zero_left, ite_eq_right fun h ↦ ha h.1]
    · rw [ite_eq_right ha, bracketCoeffVec_zero_left, ite_eq_right fun h ↦ ha h.1]
  simp_rw [hsingle]
  by_cases hκ : κ = μ + ν
  · subst hκ
    rw [ite_eq_left rfl, Finset.sum_eq_single (μ, ν)
      (fun ⟨a, b⟩ _ hne ↦ ite_eq_right fun ⟨ha, hb⟩ ↦ hne (Prod.ext ha hb))
      (fun hn ↦ absurd (Finset.mem_antidiagonal.mpr rfl) hn), ite_eq_left ⟨rfl, rfl⟩]
  · rw [ite_eq_right hκ]
    exact Finset.sum_eq_zero fun mn hmn ↦ ite_eq_right fun ⟨ha, hb⟩ ↦
      hκ ((Finset.mem_antidiagonal.mp hmn).symm.trans (by rw [ha, hb]))

private def gvfDirDeriv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (u : Fin n → MvPowerSeries (Fin ℓ) F) (f : MvPowerSeries (Fin ℓ) F) :
    MvPowerSeries (Fin ℓ) F :=
  ∑ j : Fin n, u j * weightedDeriv Ltilde j f

private lemma val_lie_eq_gvfDirDeriv (θ φ : GeneralizedVectorField Ltilde F) (r : Fin n) :
    ⁅θ, φ⁆.val r = gvfDirDeriv Ltilde θ.val (φ.val r) - gvfDirDeriv Ltilde φ.val (θ.val r) := by
  rw [val_gvf_lie, gvfDirDeriv, gvfDirDeriv, Finset.sum_sub_distrib]

private lemma gvfDirDeriv_sub_right (u : Fin n → MvPowerSeries (Fin ℓ) F)
    (f g : MvPowerSeries (Fin ℓ) F) :
    gvfDirDeriv Ltilde u (f - g) = gvfDirDeriv Ltilde u f - gvfDirDeriv Ltilde u g := by
  simp [gvfDirDeriv, mul_sub, Finset.sum_sub_distrib]

private lemma gvfDirDeriv_smul_left (c : F) (u : Fin n → MvPowerSeries (Fin ℓ) F)
    (f : MvPowerSeries (Fin ℓ) F) :
    gvfDirDeriv Ltilde (c • u) f = c • gvfDirDeriv Ltilde u f := by
  simp only [gvfDirDeriv, Pi.smul_apply, Finset.smul_sum, smul_mul_assoc]

private lemma gvfDirDeriv_smul_right (c : F) (u : Fin n → MvPowerSeries (Fin ℓ) F)
    (f : MvPowerSeries (Fin ℓ) F) :
    gvfDirDeriv Ltilde u (c • f) = c • gvfDirDeriv Ltilde u f := by
  simp only [gvfDirDeriv, Derivation.map_smul, mul_smul_comm, Finset.smul_sum]

private lemma gvfDirDeriv_bracket (θ φ : GeneralizedVectorField Ltilde F)
    (f : MvPowerSeries (Fin ℓ) F) :
    gvfDirDeriv Ltilde ⁅θ, φ⁆.val f =
      gvfDirDeriv Ltilde θ.val (gvfDirDeriv Ltilde φ.val f) -
        gvfDirDeriv Ltilde φ.val (gvfDirDeriv Ltilde θ.val f) := by
  have expand : ∀ (u v : Fin n → MvPowerSeries (Fin ℓ) F),
      gvfDirDeriv Ltilde u (gvfDirDeriv Ltilde v f) =
        ∑ j : Fin n, ∑ k : Fin n,
          (u j * weightedDeriv Ltilde j (v k) * weightedDeriv Ltilde k f +
            u j * v k * weightedDeriv Ltilde j (weightedDeriv Ltilde k f)) := fun u v ↦ by
    simp only [gvfDirDeriv, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Derivation.leibniz, smul_eq_mul, smul_eq_mul]; ring
  rw [expand θ.val φ.val, expand φ.val θ.val]
  simp_rw [Finset.sum_add_distrib]
  have hsecond :
      (∑ j : Fin n, ∑ k : Fin n,
        θ.val j * φ.val k * weightedDeriv Ltilde j (weightedDeriv Ltilde k f)) =
      ∑ j : Fin n, ∑ k : Fin n,
        φ.val j * θ.val k * weightedDeriv Ltilde j (weightedDeriv Ltilde k f) := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [weightedDeriv_comm, mul_comm (θ.val k)]
  rw [hsecond, show ∀ a b c : MvPowerSeries (Fin ℓ) F, (a + c) - (b + c) = a - b from
    fun a b c ↦ by ring]
  rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦
      θ.val j * weightedDeriv Ltilde j (φ.val k) * weightedDeriv Ltilde k f),
    Finset.sum_comm (s := Finset.univ) (t := Finset.univ) (f := fun j k ↦
      φ.val j * weightedDeriv Ltilde j (θ.val k) * weightedDeriv Ltilde k f),
    ← Finset.sum_sub_distrib]
  simp only [gvfDirDeriv, val_gvf_lie, Finset.sum_mul, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring

instance instLieRingGeneralizedVectorField : LieRing (GeneralizedVectorField Ltilde F) where
  add_lie θ₁ θ₂ φ := by
    refine ext_gvf_val fun r ↦ ?_
    simp only [val_gvf_lie, val_gvf_add, Pi.add_apply, add_mul, map_add, mul_add]
    simp only [sub_eq_add_neg, neg_add, Finset.sum_add_distrib]; abel
  lie_add θ φ₁ φ₂ := by
    refine ext_gvf_val fun r ↦ ?_
    simp only [val_gvf_lie, val_gvf_add, Pi.add_apply, map_add, mul_add, add_mul]
    simp only [sub_eq_add_neg, neg_add, Finset.sum_add_distrib]; abel
  lie_self θ := by refine ext_gvf_val fun r ↦ ?_; simp [val_gvf_lie]
  leibniz_lie θ φ ψ := by
    refine ext_gvf_val fun r ↦ ?_
    rw [val_gvf_add, Pi.add_apply]
    simp only [val_lie_eq_gvfDirDeriv, gvfDirDeriv_sub_right, gvfDirDeriv_bracket]; ring

instance instLieAlgebraGeneralizedVectorField :
    LieAlgebra F (GeneralizedVectorField Ltilde F) where
  lie_smul c θ φ := by
    refine ext_gvf_val fun r ↦ ?_
    rw [val_lie_eq_gvfDirDeriv, val_gvf_smul, Pi.smul_apply, gvfDirDeriv_smul_right,
      gvfDirDeriv_smul_left, ← smul_sub, ← val_lie_eq_gvfDirDeriv, val_gvf_smul, Pi.smul_apply]

end LieStructure

/-! ### 3. Matrix operator `𝔇` -/

section DerivMatrix

open scoped Matrix

variable {ℓ n : ℕ} {F : Type*} [CommRing F]

/-- The `n × n` matrix `𝔇(θ_μ a^μ) = θ_μ L(μ)` associated with a monomial generalized vector
field `θ a^μ`. -/
def gvfDerivMatrix (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    Matrix (Fin n) (Fin n) F :=
  Matrix.of fun i j ↦ θ i * (paramExpMap Ltilde μ j : F)

theorem gvfDerivMatrix_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) :
    gvfDerivMatrix Ltilde μ θ = Matrix.of fun i j ↦ θ i * (paramExpMap Ltilde μ j : F) := rfl
@[simp, grind =] theorem gvfDerivMatrix_apply (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (μ : Fin ℓ →₀ ℕ) (θ : Fin n → F) (i j : Fin n) :
    gvfDerivMatrix Ltilde μ θ i j = θ i * (paramExpMap Ltilde μ j : F) := rfl
@[simp] theorem gvfDerivMatrix_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) :
    gvfDerivMatrix Ltilde μ (0 : Fin n → F) = 0 := by ext i j; simp
theorem gvfDerivMatrix_add (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ)
    (θ₁ θ₂ : Fin n → F) : gvfDerivMatrix Ltilde μ (θ₁ + θ₂) =
      gvfDerivMatrix Ltilde μ θ₁ + gvfDerivMatrix Ltilde μ θ₂ := by ext i j; simp [add_mul]
theorem gvfDerivMatrix_smul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ) (c : F)
    (θ : Fin n → F) : gvfDerivMatrix Ltilde μ (c • θ) = c • gvfDerivMatrix Ltilde μ θ := by
  ext i j; simp [mul_assoc]

/-- Action of `gvfDerivMatrix Ltilde μ θ` on a column vector `φ : Fin n → F`. -/
theorem gvfDerivMatrix_mulVec (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (μ : Fin ℓ →₀ ℕ)
    (θ φ : Fin n → F) :
    (gvfDerivMatrix Ltilde μ θ) *ᵥ φ =
      (∑ j : Fin n, (paramExpMap Ltilde μ j : F) * φ j) • θ := by
  ext i
  change ∑ j : Fin n, (θ i * (paramExpMap Ltilde μ j : F)) * φ j =
    (∑ j : Fin n, (paramExpMap Ltilde μ j : F) * φ j) * θ i
  rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun j _ ↦ by ring

/-- Matrix characterization of the bracket vector `bracketCoeffVec`:
`𝔇(φ_ν) θ_μ - 𝔇(θ_μ) φ_ν = bracketCoeffVec Ltilde μ ν θ φ`. -/
theorem gvfDerivMatrix_mulVec_sub_eq_bracketCoeffVec (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (μ ν : Fin ℓ →₀ ℕ) (θ φ : Fin n → F) :
    (gvfDerivMatrix Ltilde ν φ) *ᵥ θ - (gvfDerivMatrix Ltilde μ θ) *ᵥ φ =
      bracketCoeffVec Ltilde μ ν θ φ := by
  rw [gvfDerivMatrix_mulVec, gvfDerivMatrix_mulVec, bracketCoeffVec_def]

/-- Monomial Lie bracket expressed via `gvfDerivMatrix`. -/
theorem lie_monomial_eq_gvfDerivMatrix (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (μ ν : Fin ℓ →₀ ℕ) (θ φ : Fin n → F) :
    ⁅(monomial μ θ : GeneralizedVectorField Ltilde F),
        (monomial ν φ : GeneralizedVectorField Ltilde F)⁆ =
      monomial (μ + ν)
        ((gvfDerivMatrix Ltilde ν φ) *ᵥ θ - (gvfDerivMatrix Ltilde μ θ) *ᵥ φ) := by
  rw [lie_monomial, gvfDerivMatrix_mulVec_sub_eq_bracketCoeffVec]

end DerivMatrix

/-! ### 4. Level filtration `𝒜_k` on `GeneralizedVectorField` -/

section LevelFiltration

variable {ℓ n : ℕ} {F : Type*} [CommRing F]

private lemma gvf_mem_degree_pred_add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {P : ℕ → Prop}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : ∀ μ : Fin ℓ →₀ ℕ, ¬ P μ.degree → coeffVec θ μ = 0)
    (hφ : ∀ μ : Fin ℓ →₀ ℕ, ¬ P μ.degree → coeffVec φ μ = 0) :
    ∀ μ : Fin ℓ →₀ ℕ, ¬ P μ.degree → coeffVec (θ + φ) μ = 0 := fun μ hμ ↦ by
  rw [coeffVec_add, hθ μ hμ, hφ μ hμ, add_zero]

private lemma gvf_mem_degree_pred_smul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {P : ℕ → Prop}
    (c : F) {θ : GeneralizedVectorField Ltilde F}
    (hθ : ∀ μ : Fin ℓ →₀ ℕ, ¬ P μ.degree → coeffVec θ μ = 0) :
    ∀ μ : Fin ℓ →₀ ℕ, ¬ P μ.degree → coeffVec (c • θ) μ = 0 := fun μ hμ ↦ by
  rw [coeffVec_smul, hθ μ hμ, smul_zero]

private lemma gvf_mem_degree_pred_lie {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {P₁ P₂ P₃ : ℕ → Prop} {θ φ : GeneralizedVectorField Ltilde F}
    (hadd : ∀ a b, P₁ a → P₂ b → P₃ (a + b))
    (hθ : ∀ μ : Fin ℓ →₀ ℕ, ¬ P₁ μ.degree → coeffVec θ μ = 0)
    (hφ : ∀ ν : Fin ℓ →₀ ℕ, ¬ P₂ ν.degree → coeffVec φ ν = 0) :
    ∀ κ : Fin ℓ →₀ ℕ, ¬ P₃ κ.degree → coeffVec ⁅θ, φ⁆ κ = 0 := fun κ hκ ↦ by
  rw [coeffVec_lie]
  refine Finset.sum_eq_zero fun mn hmn ↦ ?_
  have hsum : mn.1.degree + mn.2.degree = κ.degree := by
    rw [← map_add, Finset.mem_antidiagonal.mp hmn]
  by_cases h1 : P₁ mn.1.degree
  · rw [hφ mn.2 fun h2 ↦ hκ (hsum ▸ hadd _ _ h1 h2), bracketCoeffVec_zero_right]
  · rw [hθ mn.1 h1, bracketCoeffVec_zero_left]

/-- The `F`-submodule `𝒜_k` of generalized vector fields homogeneous of parameter degree `k`. -/
def gvfLevelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (k : ℕ) :
    Submodule F (GeneralizedVectorField Ltilde F) where
  carrier := {θ | ∀ μ : Fin ℓ →₀ ℕ, μ.degree ≠ k → coeffVec θ μ = 0}
  zero_mem' μ _ := coeffVec_zero μ
  add_mem' hθ hφ := by exact gvf_mem_degree_pred_add (P := fun d ↦ d = k) hθ hφ
  smul_mem' c _ hθ := by exact gvf_mem_degree_pred_smul (P := fun d ↦ d = k) c hθ

@[simp, grind =] theorem mem_gvfLevelSubmodule_iff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {k : ℕ}
    {θ : GeneralizedVectorField Ltilde F} :
    θ ∈ gvfLevelSubmodule (F := F) Ltilde k ↔
      ∀ μ : Fin ℓ →₀ ℕ, μ.degree ≠ k → coeffVec θ μ = 0 := Iff.rfl

theorem mem_gvfLevelSubmodule_iff_coeff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {k : ℕ}
    {θ : GeneralizedVectorField Ltilde F} :
    θ ∈ gvfLevelSubmodule (F := F) Ltilde k ↔
      ∀ (j : Fin n) (μ : Fin ℓ →₀ ℕ), MvPowerSeries.coeff μ (θ.val j) ≠ 0 → μ.degree = k := by
  refine ⟨fun h j μ hc ↦ ?_, fun h μ hμ ↦ funext fun j ↦ ?_⟩
  · by_contra hne; exact hc (congrFun (h μ hne) j)
  · by_contra hc; exact hμ (h j μ hc)

theorem monomial_mem_gvfLevelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ : Fin ℓ →₀ ℕ}
    {k : ℕ} (hμ : μ.degree = k) (θ : Fin n → F) :
    (monomial μ θ : GeneralizedVectorField Ltilde F) ∈ gvfLevelSubmodule Ltilde k := fun ν hν ↦ by
  rw [coeffVec_monomial]
  split_ifs with h
  · exact absurd (h ▸ hμ) hν
  · rfl

theorem gvfHadamardSMul_mem_gvfLevelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {k : ℕ}
    (φ : Fin n → F) {θ : GeneralizedVectorField Ltilde F}
    (hθ : θ ∈ gvfLevelSubmodule (F := F) Ltilde k) :
    gvfHadamardSMul φ θ ∈ gvfLevelSubmodule Ltilde k := fun μ hμ ↦ by
  rw [coeffVec_gvfHadamardSMul, hθ μ hμ, mul_zero]

/-- Any `θ ∈ 𝒜_k` expands as the finite sum `∑_{|μ|=k} θ_μ a^μ`. -/
theorem eq_sum_monomial_of_mem_gvfLevelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {k : ℕ}
    {θ : GeneralizedVectorField Ltilde F} (hθ : θ ∈ gvfLevelSubmodule (F := F) Ltilde k) :
    θ = ∑ μ ∈ (Finsupp.finite_of_degree_le (σ := Fin ℓ) k).toFinset.filter
        (fun μ ↦ μ.degree = k), monomial μ (coeffVec θ μ) := by
  classical
  set S := (Finsupp.finite_of_degree_le (σ := Fin ℓ) k).toFinset.filter (fun μ ↦ μ.degree = k)
  refine ext_coeffVec fun κ ↦ ?_
  rw [coeffVec_sum]
  by_cases hκ : κ.degree = k
  · have hmem : κ ∈ S := Finset.mem_filter.mpr
      ⟨(Finsupp.finite_of_degree_le (σ := Fin ℓ) k).mem_toFinset.mpr (le_of_eq hκ), hκ⟩
    rw [Finset.sum_eq_single κ (fun μ _ hμκ ↦ by
        rw [coeffVec_monomial, ite_eq_right hμκ.symm])
      (fun hn ↦ absurd hmem hn), coeffVec_monomial_same]
  · rw [hθ κ hκ]
    refine (Finset.sum_eq_zero fun μ hμ ↦ ?_).symm
    have hne : κ ≠ μ := fun h ↦ hκ (h ▸ (Finset.mem_filter.mp hμ).2)
    rw [coeffVec_monomial, ite_eq_right hne]

/-- The `F`-submodule of generalized vector fields of level at least `s`. -/
def gvfLevelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    Submodule F (GeneralizedVectorField Ltilde F) where
  carrier := {θ | ∀ μ : Fin ℓ →₀ ℕ, μ.degree < s → coeffVec θ μ = 0}
  zero_mem' μ _ := coeffVec_zero μ
  add_mem' hθ hφ := by
    exact fun μ hμ ↦ gvf_mem_degree_pred_add (P := fun k ↦ s ≤ k)
      (fun ν hν ↦ hθ ν (not_le.mp hν)) (fun ν hν ↦ hφ ν (not_le.mp hν)) μ (not_le.mpr hμ)
  smul_mem' c _ hθ := by
    exact fun μ hμ ↦ gvf_mem_degree_pred_smul (P := fun k ↦ s ≤ k) c
      (fun ν hν ↦ hθ ν (not_le.mp hν)) μ (not_le.mpr hμ)

@[simp, grind =] theorem mem_gvfLevelGeSubmodule_iff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {θ : GeneralizedVectorField Ltilde F} :
    θ ∈ gvfLevelGeSubmodule (F := F) Ltilde s ↔
      ∀ μ : Fin ℓ →₀ ℕ, μ.degree < s → coeffVec θ μ = 0 := Iff.rfl

theorem mem_gvfLevelGeSubmodule_iff_coeff {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {θ : GeneralizedVectorField Ltilde F} :
    θ ∈ gvfLevelGeSubmodule (F := F) Ltilde s ↔
      ∀ (j : Fin n) (μ : Fin ℓ →₀ ℕ), MvPowerSeries.coeff μ (θ.val j) ≠ 0 → s ≤ μ.degree := by
  refine ⟨fun h j μ hc ↦ ?_, fun h μ hμ ↦ funext fun j ↦ ?_⟩
  · by_contra hlt; exact hc (congrFun (h μ (not_le.mp hlt)) j)
  · by_contra hc; have hle := h j μ hc; omega

@[simp] theorem gvfLevelGeSubmodule_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    gvfLevelGeSubmodule (F := F) Ltilde 0 = ⊤ :=
  eq_top_iff.mpr fun _ _ _ hμ ↦ absurd hμ (Nat.not_lt_zero _)
theorem gvfLevelGeSubmodule_antitone (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    Antitone (gvfLevelGeSubmodule (F := F) Ltilde) := fun _ _ hst _ hθ μ hμ ↦
  hθ μ (lt_of_lt_of_le hμ hst)
theorem gvfLevelSubmodule_le_gvfLevelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    gvfLevelSubmodule (F := F) Ltilde s ≤ gvfLevelGeSubmodule (F := F) Ltilde s :=
  fun _ hθ μ hμ ↦ hθ μ (ne_of_lt hμ)
@[simp] theorem iInf_gvfLevelGeSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    ⨅ s : ℕ, gvfLevelGeSubmodule (F := F) Ltilde s = ⊥ := by
  rw [eq_bot_iff]; intro θ hθ; rw [Submodule.mem_iInf] at hθ; rw [Submodule.mem_bot]
  exact ext_coeffVec fun μ ↦ hθ (μ.degree + 1) μ (Nat.lt_succ_self _)
theorem gvfHadamardSMul_mem_gvfLevelGeSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    (φ : Fin n → F) {θ : GeneralizedVectorField Ltilde F}
    (hθ : θ ∈ gvfLevelGeSubmodule (F := F) Ltilde s) :
    gvfHadamardSMul φ θ ∈ gvfLevelGeSubmodule Ltilde s := fun μ hμ ↦ by
  rw [coeffVec_gvfHadamardSMul, hθ μ hμ, mul_zero]

/-- The `F`-linear projection onto the degree-`s` parameter level `gvfLevelSubmodule Ltilde s`. -/
def gvfLevelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) :
    GeneralizedVectorField Ltilde F →ₗ[F] GeneralizedVectorField Ltilde F where
  toFun θ := ⟨fun j μ ↦ if μ.degree = s then MvPowerSeries.coeff μ (θ.val j) else 0⟩
  map_add' θ₁ θ₂ := by
    refine ext_gvf_val fun j ↦ MvPowerSeries.ext fun μ ↦ ?_
    change (if μ.degree = s then MvPowerSeries.coeff μ (θ₁.val j + θ₂.val j) else 0) =
      (if μ.degree = s then MvPowerSeries.coeff μ (θ₁.val j) else 0) +
        (if μ.degree = s then MvPowerSeries.coeff μ (θ₂.val j) else 0)
    split_ifs <;> simp
  map_smul' c θ := by
    refine ext_gvf_val fun j ↦ MvPowerSeries.ext fun μ ↦ ?_
    let w : MvPowerSeries (Fin ℓ) F :=
      fun ν ↦ if ν.degree = s then MvPowerSeries.coeff ν (θ.val j) else 0
    change (if μ.degree = s then MvPowerSeries.coeff μ (c • θ.val j) else 0) =
      MvPowerSeries.coeff μ (c • w)
    rw [MvPowerSeries.coeff_smul, MvPowerSeries.coeff_smul]
    change (if μ.degree = s then c * MvPowerSeries.coeff μ (θ.val j) else 0) =
      c * (if μ.degree = s then MvPowerSeries.coeff μ (θ.val j) else 0)
    split_ifs <;> simp

@[simp] theorem coeffVec_gvfLevelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    (θ : GeneralizedVectorField Ltilde F) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (gvfLevelProj Ltilde s θ) μ = if μ.degree = s then coeffVec θ μ else 0 := by
  ext j; change (if μ.degree = s then MvPowerSeries.coeff μ (θ.val j) else 0) = _
  split_ifs <;> rfl

theorem gvfLevelProj_mem_gvfLevelSubmodule (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    (θ : GeneralizedVectorField Ltilde F) :
    gvfLevelProj Ltilde s θ ∈ gvfLevelSubmodule Ltilde s := fun μ hμ ↦ by
  rw [coeffVec_gvfLevelProj, ite_eq_right hμ]
theorem gvfLevelProj_gvfLevelProj (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s t : ℕ)
    (θ : GeneralizedVectorField Ltilde F) :
    gvfLevelProj Ltilde s (gvfLevelProj Ltilde t θ) =
      if s = t then gvfLevelProj Ltilde s θ else 0 := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfLevelProj, coeffVec_gvfLevelProj]; split_ifs <;> simp_all
theorem gvfLevelProj_eq_self_of_mem {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {θ : GeneralizedVectorField Ltilde F} (hθ : θ ∈ gvfLevelSubmodule (F := F) Ltilde s) :
    gvfLevelProj Ltilde s θ = θ := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfLevelProj]; split_ifs with hdeg
  · rfl
  · exact (hθ μ hdeg).symm
theorem mem_gvfLevelSubmodule_iff_gvfLevelProj {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {θ : GeneralizedVectorField Ltilde F} :
    θ ∈ gvfLevelSubmodule (F := F) Ltilde s ↔ gvfLevelProj Ltilde s θ = θ :=
  ⟨gvfLevelProj_eq_self_of_mem, fun h ↦ h ▸ gvfLevelProj_mem_gvfLevelSubmodule Ltilde s θ⟩
theorem mem_gvfLevelGeSubmodule_iff_gvfLevelProj {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s : ℕ}
    {θ : GeneralizedVectorField Ltilde F} :
    θ ∈ gvfLevelGeSubmodule (F := F) Ltilde s ↔ ∀ t < s, gvfLevelProj Ltilde t θ = 0 := by
  refine ⟨fun hθ t hts ↦ ext_coeffVec fun μ ↦ ?_, fun hθ μ hμ ↦ ?_⟩
  · rw [coeffVec_gvfLevelProj, coeffVec_zero]; split_ifs with hdeg
    · exact hθ μ (hdeg ▸ hts)
    · rfl
  · have h0 := congrArg (fun w : GeneralizedVectorField Ltilde F ↦ coeffVec w μ) (hθ μ.degree hμ)
    rw [coeffVec_gvfLevelProj, ite_eq_left rfl, coeffVec_zero] at h0; exact h0
theorem gvfLevelProj_gvfHadamardSMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ) (φ : Fin n → F)
    (θ : GeneralizedVectorField Ltilde F) :
    gvfLevelProj Ltilde s (gvfHadamardSMul φ θ) =
      gvfHadamardSMul φ (gvfLevelProj Ltilde s θ) := by
  refine ext_coeffVec fun μ ↦ ?_
  rw [coeffVec_gvfLevelProj, coeffVec_gvfHadamardSMul, coeffVec_gvfHadamardSMul,
    coeffVec_gvfLevelProj]; split_ifs <;> simp

/-- Level additivity of the Lie bracket on `GeneralizedVectorField`: if `θ ∈ 𝒜_s` and `φ ∈ 𝒜_t`,
then `⁅θ, φ⁆ ∈ 𝒜_{s+t}`. -/
theorem lie_mem_gvfLevelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : θ ∈ gvfLevelSubmodule (F := F) Ltilde s)
    (hφ : φ ∈ gvfLevelSubmodule (F := F) Ltilde t) :
    ⁅θ, φ⁆ ∈ gvfLevelSubmodule (F := F) Ltilde (s + t) :=
  gvf_mem_degree_pred_lie (P₁ := fun k ↦ k = s) (P₂ := fun k ↦ k = t)
    (P₃ := fun k ↦ k = s + t) (fun _ _ ha hb ↦ by rw [ha, hb]) hθ hφ

/-- Filtration compatibility of the Lie bracket on `gvfLevelGeSubmodule`. -/
theorem lie_mem_gvfLevelGeSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : θ ∈ gvfLevelGeSubmodule (F := F) Ltilde s)
    (hφ : φ ∈ gvfLevelGeSubmodule (F := F) Ltilde t) :
    ⁅θ, φ⁆ ∈ gvfLevelGeSubmodule (F := F) Ltilde (s + t) := fun κ hκ ↦
  gvf_mem_degree_pred_lie (P₁ := fun k ↦ s ≤ k) (P₂ := fun k ↦ t ≤ k)
    (P₃ := fun k ↦ s + t ≤ k) (fun _ _ ha hb ↦ Nat.add_le_add ha hb)
    (fun μ hμ ↦ hθ μ (not_le.mp hμ)) (fun ν hν ↦ hφ ν (not_le.mp hν)) κ (not_le.mpr hκ)

/-- Iterated adjoint level-lifting on `GeneralizedVectorField`: if `θ ∈ 𝒜_s` and `φ ∈ 𝒜_t`, then
`(ad θ)^i(φ) ∈ 𝒜_{i * s + t}`. -/
theorem iterate_ad_mem_gvfLevelSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : θ ∈ gvfLevelSubmodule (F := F) Ltilde s)
    (hφ : φ ∈ gvfLevelSubmodule (F := F) Ltilde t) (i : ℕ) :
    ((LieAlgebra.ad F (GeneralizedVectorField Ltilde F) θ)^[i]) φ ∈
      gvfLevelSubmodule (F := F) Ltilde (i * s + t) := by
  induction i with
  | zero => simpa using hφ
  | succ i ih =>
    rw [Function.iterate_succ_apply', LieAlgebra.ad_apply]
    simpa [show s + (i * s + t) = (i + 1) * s + t by ring] using lie_mem_gvfLevelSubmodule hθ ih

/-- Iterated adjoint level-lifting for `gvfLevelGeSubmodule`. -/
theorem iterate_ad_mem_gvfLevelGeSubmodule {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {s t : ℕ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : θ ∈ gvfLevelGeSubmodule (F := F) Ltilde s)
    (hφ : φ ∈ gvfLevelGeSubmodule (F := F) Ltilde t) (i : ℕ) :
    ((LieAlgebra.ad F (GeneralizedVectorField Ltilde F) θ)^[i]) φ ∈
      gvfLevelGeSubmodule (F := F) Ltilde (i * s + t) := by
  induction i with
  | zero => simpa using hφ
  | succ i ih =>
    rw [Function.iterate_succ_apply', LieAlgebra.ad_apply]
    simpa [show s + (i * s + t) = (i + 1) * s + t by ring] using
      lie_mem_gvfLevelGeSubmodule hθ ih

end LevelFiltration

/-! ### 5. Admissible Lie subalgebra and isomorphism `𝔗` onto `M` -/

section AdmissibleAndIso

variable {ℓ n : ℕ} {F : Type*} [CommRing F]

/-- Admissibility predicate on `GeneralizedVectorField Ltilde F`: every nonzero parameter vector
coefficient `θ_μ` has `L(μ) ∈ admissibleTargetSet Ltilde`, and whenever `L_i(μ) = -1`, all
other coordinates `θ_{μ, j}` (`j ≠ i`) vanish. -/
def IsAdmissibleGVF (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : GeneralizedVectorField Ltilde F) : Prop :=
  ∀ μ : Fin ℓ →₀ ℕ, coeffVec θ μ ≠ 0 →
    paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde ∧
      ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → coeffVec θ μ j = 0

theorem isAdmissibleGVF_def (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : GeneralizedVectorField Ltilde F) :
    IsAdmissibleGVF Ltilde θ ↔
      ∀ μ : Fin ℓ →₀ ℕ, coeffVec θ μ ≠ 0 →
        paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde ∧
          ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → coeffVec θ μ j = 0 :=
  Iff.rfl

theorem isAdmissibleGVF_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : GeneralizedVectorField Ltilde F) :
    IsAdmissibleGVF Ltilde θ ↔
      ∀ μ : Fin ℓ →₀ ℕ,
        (coeffVec θ μ ≠ 0 → paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde) ∧
          ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → coeffVec θ μ j = 0 := by
  refine forall_congr' fun μ ↦ ⟨fun h ↦ ⟨fun hne ↦ (h hne).1, fun i hi j hji ↦ ?_⟩,
    fun h hne ↦ ⟨h.1 hne, h.2⟩⟩
  by_cases hc : coeffVec θ μ = 0
  · exact congrFun hc j
  · exact (h hc).2 i hi j hji

theorem isAdmissibleGVF_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    IsAdmissibleGVF Ltilde (0 : GeneralizedVectorField Ltilde F) := fun μ hμ ↦ by simp at hμ

theorem IsAdmissibleGVF.add {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : IsAdmissibleGVF Ltilde θ) (hφ : IsAdmissibleGVF Ltilde φ) :
    IsAdmissibleGVF Ltilde (θ + φ) := by
  rw [isAdmissibleGVF_iff] at hθ hφ ⊢; intro μ; rw [coeffVec_add]
  refine ⟨fun hne ↦ ?_, fun i hi j hji ↦ ?_⟩
  · by_cases hc : coeffVec θ μ = 0
    · rw [hc, zero_add] at hne; exact (hφ μ).1 hne
    · exact (hθ μ).1 hc
  · rw [Pi.add_apply, (hθ μ).2 i hi j hji, (hφ μ).2 i hi j hji, add_zero]

theorem IsAdmissibleGVF.neg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ : GeneralizedVectorField Ltilde F} (hθ : IsAdmissibleGVF Ltilde θ) :
    IsAdmissibleGVF Ltilde (-θ) := fun μ hμ ↦ by
  rw [coeffVec_neg, neg_ne_zero] at hμ; have h := hθ μ hμ
  refine ⟨h.1, fun i hi j hji ↦ ?_⟩
  rw [coeffVec_neg, Pi.neg_apply, h.2 i hi j hji, neg_zero]

theorem IsAdmissibleGVF.sub {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : IsAdmissibleGVF Ltilde θ) (hφ : IsAdmissibleGVF Ltilde φ) :
    IsAdmissibleGVF Ltilde (θ - φ) := by rw [sub_eq_add_neg]; exact hθ.add hφ.neg

theorem IsAdmissibleGVF.smul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (c : F)
    {θ : GeneralizedVectorField Ltilde F} (hθ : IsAdmissibleGVF Ltilde θ) :
    IsAdmissibleGVF Ltilde (c • θ) := fun μ hμ ↦ by
  rw [coeffVec_smul] at hμ
  have h := hθ μ fun h0 ↦ hμ (by rw [h0, smul_zero])
  refine ⟨h.1, fun i hi j hji ↦ ?_⟩
  rw [coeffVec_smul, Pi.smul_apply, h.2 i hi j hji, smul_zero]

theorem IsAdmissibleGVF.gvfHadamardSMul {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (ψ : Fin n → F)
    {θ : GeneralizedVectorField Ltilde F} (hθ : IsAdmissibleGVF Ltilde θ) :
    IsAdmissibleGVF Ltilde (gvfHadamardSMul ψ θ) := fun μ hμ ↦ by
  rw [coeffVec_gvfHadamardSMul] at hμ
  have h := hθ μ fun h0 ↦ hμ (by rw [h0, mul_zero])
  refine ⟨h.1, fun i hi j hji ↦ ?_⟩
  rw [coeffVec_gvfHadamardSMul, Pi.mul_apply, h.2 i hi j hji, mul_zero]

theorem IsAdmissibleGVF.gvfLevelProj {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} (s : ℕ)
    {θ : GeneralizedVectorField Ltilde F} (hθ : IsAdmissibleGVF Ltilde θ) :
    IsAdmissibleGVF Ltilde (gvfLevelProj Ltilde s θ) := fun μ hμ ↦ by
  rw [coeffVec_gvfLevelProj] at hμ; split_ifs at hμ with hdeg
  · have h := hθ μ hμ
    exact ⟨h.1, fun i hi j hji ↦ by rw [coeffVec_gvfLevelProj, ite_eq_left hdeg, h.2 i hi j hji]⟩
  · exact (hμ rfl).elim

theorem isAdmissibleGVF_monomial {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ : Fin ℓ →₀ ℕ}
    {θ : Fin n → F} (hμ : paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde)
    (hθ : ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → θ j = 0) :
    IsAdmissibleGVF Ltilde (monomial (Ltilde := Ltilde) μ θ) := fun ν hν ↦ by
  rw [coeffVec_monomial] at hν; split_ifs at hν with hνμ
  · subst hνμ; refine ⟨hμ, fun i hi j hji ↦ ?_⟩
    rw [coeffVec_monomial_same]; exact hθ i hi j hji
  · exact (hν rfl).elim

theorem IsAdmissibleGVF.lie {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : IsAdmissibleGVF Ltilde θ) (hφ : IsAdmissibleGVF Ltilde φ) :
    IsAdmissibleGVF Ltilde ⁅θ, φ⁆ := by
  have hadm_mn : ∀ mn : (Fin ℓ →₀ ℕ) × (Fin ℓ →₀ ℕ),
      (paramExpMap Ltilde (mn.1 + mn.2) ∉ admissibleTargetSet Ltilde →
        bracketCoeffVec Ltilde mn.1 mn.2 (coeffVec θ mn.1) (coeffVec φ mn.2) = 0) ∧
      (∀ i : Fin n, paramExpMap Ltilde (mn.1 + mn.2) i = -1 → ∀ r : Fin n, r ≠ i →
        bracketCoeffVec Ltilde mn.1 mn.2 (coeffVec θ mn.1) (coeffVec φ mn.2) r = 0) :=
    fun ⟨a, b⟩ ↦ by
      by_cases ha : coeffVec θ a = 0
      · simp [ha]
      · by_cases hb : coeffVec φ b = 0
        · simp [hb]
        · exact bracketCoeffVec_admissible (hθ a ha).1 (hθ a ha).2 (hφ b hb).1 (hφ b hb).2
  intro κ hκ; rw [coeffVec_lie] at hκ; refine ⟨?_, fun i hi r hri ↦ ?_⟩
  · by_contra hnot; apply hκ
    refine Finset.sum_eq_zero fun mn hmn ↦ ?_
    have h0 := (hadm_mn mn).1; rw [Finset.mem_antidiagonal.mp hmn] at h0; exact h0 hnot
  · rw [coeffVec_lie, Finset.sum_apply]
    refine Finset.sum_eq_zero fun mn hmn ↦ ?_
    have h0 := (hadm_mn mn).2; rw [Finset.mem_antidiagonal.mp hmn] at h0; exact h0 i hi r hri

/-- The `F`-Lie subalgebra of admissible generalized formal vector fields in `𝒜`. -/
def admissibleGVFSubalgebra (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    LieSubalgebra F (GeneralizedVectorField Ltilde F) where
  carrier := {θ | IsAdmissibleGVF Ltilde θ}
  zero_mem' := by exact isAdmissibleGVF_zero Ltilde
  add_mem' hθ hφ := by exact hθ.add hφ
  smul_mem' c _ hθ := by exact hθ.smul c
  lie_mem' hθ hφ := by exact hθ.lie hφ

@[simp, grind =] theorem mem_admissibleGVFSubalgebra_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : GeneralizedVectorField Ltilde F) :
    θ ∈ admissibleGVFSubalgebra (F := F) Ltilde ↔ IsAdmissibleGVF Ltilde θ := Iff.rfl

/-- The formal expansion map `𝔗 : θ ↦ ∑_μ (θ_μ ⊙ x) a^μ x^{L(μ)}` from generalized vector fields
to `Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)`. -/
def toParamField (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (θ : GeneralizedVectorField Ltilde F) :
    Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F) :=
  ⟨fun j d μ ↦
    if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde μ) then
      coeffVec θ μ j else 0⟩

@[simp, grind =] theorem coeff_toParamField (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : GeneralizedVectorField Ltilde F) (j : Fin n) (d : Fin n →₀ ℕ) (μ : Fin ℓ →₀ ℕ) :
    MvPowerSeries.coeff μ (Dynamics.FormalVectorField.coeff j d (toParamField Ltilde θ)) =
      if (fun i : Fin n ↦ (d i : ℤ)) = shiftExp j (paramExpMap Ltilde μ) then
        coeffVec θ μ j else 0 := by rw [Dynamics.FormalVectorField.coeff_def]; rfl

theorem memParamField_toParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ : GeneralizedVectorField Ltilde F} (hθ : IsAdmissibleGVF Ltilde θ) :
    MemParamField Ltilde (toParamField Ltilde θ) := fun j d μ hμ ↦ by
  rw [coeff_toParamField] at hμ; split_ifs at hμ with hd
  · exact ⟨(hθ μ (fun h0 ↦ hμ (congrFun h0 j))).1, congrFun hd⟩
  · exact (hμ rfl).elim

theorem paramVecCoeff_toParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ : GeneralizedVectorField Ltilde F} (hθ : IsAdmissibleGVF Ltilde θ) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (toParamField Ltilde θ) μ = coeffVec θ μ := by
  ext j; rw [paramVecCoeff_def]; split_ifs with hnonneg
  · rw [coeff_toParamField, ite_eq_left (funext (natCast_shiftNatExp_eq hnonneg))]
  · by_contra hc
    have hspec := hθ μ (fun h0 ↦ hc (congrFun h0 j).symm)
    refine hnonneg (shiftExp_nonneg_of_mem_admissible hspec.1 fun i hij ↦ ?_)
    have hge := hspec.1.1 i
    have hne1 : paramExpMap Ltilde μ i ≠ -1 := fun hi ↦ hc (hspec.2 i hi j hij.symm).symm
    omega

theorem toParamField_zero (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    toParamField Ltilde (0 : GeneralizedVectorField Ltilde F) = 0 :=
  Dynamics.FormalVectorField.ext_coeff fun _ _ ↦ MvPowerSeries.ext fun _ ↦ by
    rw [coeff_toParamField, coeffVec_zero]; split_ifs <;> simp

theorem toParamField_add (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ φ : GeneralizedVectorField Ltilde F) :
    toParamField Ltilde (θ + φ) = toParamField Ltilde θ + toParamField Ltilde φ :=
  Dynamics.FormalVectorField.ext_coeff fun _ _ ↦ MvPowerSeries.ext fun _ ↦ by
    simp only [Dynamics.FormalVectorField.coeff_add, map_add, coeff_toParamField, coeffVec_add,
      Pi.add_apply]; split_ifs <;> simp

theorem toParamField_smul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (c : F)
    (θ : GeneralizedVectorField Ltilde F) :
    toParamField Ltilde (c • θ) = c • toParamField Ltilde θ :=
  Dynamics.FormalVectorField.ext_coeff fun _ _ ↦ MvPowerSeries.ext fun _ ↦ by
    simp only [Dynamics.FormalVectorField.coeff_smul_of_tower, MvPowerSeries.coeff_smul,
      coeff_toParamField, coeffVec_smul, Pi.smul_apply]; split_ifs <;> simp

theorem toParamField_gvfHadamardSMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (φ : Fin n → F)
    (θ : GeneralizedVectorField Ltilde F) :
    toParamField Ltilde (gvfHadamardSMul φ θ) = hadamardSMul φ (toParamField Ltilde θ) :=
  Dynamics.FormalVectorField.ext_coeff fun _ _ ↦ MvPowerSeries.ext fun _ ↦ by
    simp only [coeff_hadamardSMul, MvPowerSeries.coeff_C_mul, coeff_toParamField,
      coeffVec_gvfHadamardSMul, Pi.mul_apply]; split_ifs <;> simp

theorem toParamField_lie {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ φ : GeneralizedVectorField Ltilde F}
    (hθ : IsAdmissibleGVF Ltilde θ) (hφ : IsAdmissibleGVF Ltilde φ) :
    toParamField Ltilde ⁅θ, φ⁆ = ⁅toParamField Ltilde θ, toParamField Ltilde φ⁆ := by
  have h1 := memParamField_toParamField hθ; have h2 := memParamField_toParamField hφ
  refine ext_paramVecCoeff (memParamField_toParamField (hθ.lie hφ)) (h1.lie h2) (funext fun κ ↦ ?_)
  rw [paramVecCoeff_toParamField (hθ.lie hφ), coeffVec_lie, paramVecCoeff_lie h1 h2]
  exact Finset.sum_congr rfl fun mn _ ↦ by
    rw [paramVecCoeff_toParamField hθ, paramVecCoeff_toParamField hφ]

/-- The inverse map `ofParamField : M → 𝒜` extracting `θ_μ = paramVecCoeff Ltilde v μ`. -/
def ofParamField (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    GeneralizedVectorField Ltilde F :=
  ⟨fun j μ ↦ paramVecCoeff Ltilde v μ j⟩

@[simp, grind =] theorem coeffVec_ofParamField (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) (μ : Fin ℓ →₀ ℕ) :
    coeffVec (ofParamField Ltilde v) μ = paramVecCoeff Ltilde v μ := rfl

theorem isAdmissibleGVF_ofParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) :
    IsAdmissibleGVF Ltilde (ofParamField Ltilde v) := fun μ hμ ↦ by
  rw [coeffVec_ofParamField] at hμ ⊢; exact paramVecCoeff_ne_zero_spec hv hμ

theorem ofParamField_toParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {θ : GeneralizedVectorField Ltilde F} (hθ : IsAdmissibleGVF Ltilde θ) :
    ofParamField Ltilde (toParamField Ltilde θ) = θ :=
  ext_coeffVec fun μ ↦ by rw [coeffVec_ofParamField, paramVecCoeff_toParamField hθ]

theorem toParamField_ofParamField {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    {v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)}
    (hv : MemParamField Ltilde v) :
    toParamField Ltilde (ofParamField Ltilde v) = v :=
  ext_paramVecCoeff (memParamField_toParamField (isAdmissibleGVF_ofParamField hv)) hv
    (funext fun μ ↦ by
      rw [paramVecCoeff_toParamField (isAdmissibleGVF_ofParamField hv), coeffVec_ofParamField])

/-- The `F`-Lie algebra isomorphism `𝔗` from `admissibleGVFSubalgebra (F := F) Ltilde` onto
`paramFieldLieSubalgebra (F := F) Ltilde`. -/
def toParamFieldEquiv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) :
    admissibleGVFSubalgebra (F := F) Ltilde ≃ₗ⁅F⁆ paramFieldLieSubalgebra (F := F) Ltilde where
  toFun θ := ⟨toParamField Ltilde θ.1, memParamField_toParamField θ.2⟩
  invFun v := ⟨ofParamField Ltilde v.1, isAdmissibleGVF_ofParamField v.2⟩
  left_inv θ := Subtype.ext (ofParamField_toParamField θ.2)
  right_inv v := Subtype.ext (toParamField_ofParamField v.2)
  map_add' θ φ := Subtype.ext (toParamField_add Ltilde θ.1 φ.1)
  map_smul' c θ := Subtype.ext (by
    simp only [RingHom.id_apply]; exact toParamField_smul Ltilde c θ.1)
  map_lie' {θ φ} := Subtype.ext (toParamField_lie θ.2 φ.2)

@[grind =] theorem coe_toParamFieldEquiv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : admissibleGVFSubalgebra (F := F) Ltilde) :
    (toParamFieldEquiv (F := F) Ltilde θ).1 = toParamField Ltilde θ.1 := rfl
@[grind =] theorem coe_toParamFieldEquiv_symm (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) :
    ((toParamFieldEquiv (F := F) Ltilde).symm v).1 = ofParamField Ltilde v.1 := rfl

/-- Coefficient recovery under `toParamFieldEquiv`: `paramVecCoeff` of the image equals `coeffVec`
of the original generalized vector field. -/
@[simp] theorem paramVecCoeff_toParamFieldEquiv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : admissibleGVFSubalgebra (F := F) Ltilde) (μ : Fin ℓ →₀ ℕ) :
    paramVecCoeff Ltilde (toParamFieldEquiv (F := F) Ltilde θ).1 μ = coeffVec θ.1 μ :=
  paramVecCoeff_toParamField θ.2 μ

/-- Compatibility of `toParamFieldEquiv` with the Hadamard `(Fin n → F)`-actions on `𝒜` and `M`. -/
theorem coe_toParamFieldEquiv_gvfHadamardSMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (φ : Fin n → F) (θ : admissibleGVFSubalgebra (F := F) Ltilde) :
    (toParamFieldEquiv (F := F) Ltilde ⟨gvfHadamardSMul φ θ.1, θ.2.gvfHadamardSMul φ⟩).1 =
      hadamardSMul φ (toParamFieldEquiv (F := F) Ltilde θ).1 :=
  toParamField_gvfHadamardSMul Ltilde φ θ.1

theorem ofParamField_hadamardSMul (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (φ : Fin n → F)
    (v : Dynamics.FormalVectorField (Fin n) (MvPowerSeries (Fin ℓ) F)) :
    ofParamField Ltilde (hadamardSMul φ v) = gvfHadamardSMul φ (ofParamField Ltilde v) :=
  ext_coeffVec fun μ ↦ by
    rw [coeffVec_ofParamField, coeffVec_gvfHadamardSMul, coeffVec_ofParamField,
      paramVecCoeff_hadamardSMul]

/-- Level-`s` membership compatibility under `toParamFieldEquiv`. -/
theorem toParamFieldEquiv_mem_levelSubmodule_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : admissibleGVFSubalgebra (F := F) Ltilde) (s : ℕ) :
    toParamFieldEquiv (F := F) Ltilde θ ∈ levelSubmodule Ltilde s ↔
      θ.1 ∈ gvfLevelSubmodule Ltilde s := by
  rw [mem_levelSubmodule_iff_paramVecCoeff, mem_gvfLevelSubmodule_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [paramVecCoeff_toParamFieldEquiv]

theorem toParamFieldEquiv_symm_mem_gvfLevelSubmodule_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) (s : ℕ) :
    ((toParamFieldEquiv (F := F) Ltilde).symm v).1 ∈ gvfLevelSubmodule Ltilde s ↔
      v ∈ levelSubmodule Ltilde s := by
  rw [← toParamFieldEquiv_mem_levelSubmodule_iff, LieEquiv.apply_symm_apply]

/-- Level-at-least-`s` membership compatibility under `toParamFieldEquiv`. -/
theorem toParamFieldEquiv_mem_levelGeSubmodule_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (θ : admissibleGVFSubalgebra (F := F) Ltilde) (s : ℕ) :
    toParamFieldEquiv (F := F) Ltilde θ ∈ levelGeSubmodule Ltilde s ↔
      θ.1 ∈ gvfLevelGeSubmodule Ltilde s := by
  rw [mem_levelGeSubmodule_iff_paramVecCoeff, mem_gvfLevelGeSubmodule_iff]
  refine forall_congr' fun μ ↦ ?_
  rw [paramVecCoeff_toParamFieldEquiv]

theorem toParamFieldEquiv_symm_mem_gvfLevelGeSubmodule_iff (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ)
    (v : paramFieldLieSubalgebra (F := F) Ltilde) (s : ℕ) :
    ((toParamFieldEquiv (F := F) Ltilde).symm v).1 ∈ gvfLevelGeSubmodule Ltilde s ↔
      v ∈ levelGeSubmodule Ltilde s := by
  rw [← toParamFieldEquiv_mem_levelGeSubmodule_iff, LieEquiv.apply_symm_apply]

/-- Compatibility of `toParamFieldEquiv` with the level projections `levelProj` and
`gvfLevelProj`. -/
theorem levelProj_toParamFieldEquiv (Ltilde : Matrix (Fin ℓ) (Fin n) ℤ) (s : ℕ)
    (θ : admissibleGVFSubalgebra (F := F) Ltilde) :
    levelProj Ltilde s (toParamFieldEquiv (F := F) Ltilde θ) =
      toParamFieldEquiv (F := F) Ltilde ⟨gvfLevelProj Ltilde s θ.1, θ.2.gvfLevelProj s⟩ := by
  refine Subtype.ext (ext_paramVecCoeff (levelProj Ltilde s _).2
    (toParamFieldEquiv (F := F) Ltilde _).2 (funext fun μ ↦ ?_))
  rw [paramVecCoeff_levelProj, paramVecCoeff_toParamFieldEquiv, paramVecCoeff_toParamFieldEquiv,
    coeffVec_gvfLevelProj]

/-- Correspondence `monomial μ θ ↦ paramTerm Ltilde μ θ` for admissible `(μ, θ)` under
`toParamFieldEquiv`. -/
theorem toParamFieldEquiv_monomial {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ} {μ : Fin ℓ →₀ ℕ}
    {θ : Fin n → F} (hμ : paramExpMap Ltilde μ ∈ admissibleTargetSet Ltilde)
    (hθ : ∀ i : Fin n, paramExpMap Ltilde μ i = -1 → ∀ j : Fin n, j ≠ i → θ j = 0) :
    (toParamFieldEquiv (F := F) Ltilde
        ⟨monomial μ θ, isAdmissibleGVF_monomial hμ hθ⟩).1 = paramTerm Ltilde μ θ := by
  refine ext_paramVecCoeff (toParamFieldEquiv (F := F) Ltilde _).2 (memParamField_paramTerm θ hμ)
    (funext fun ν ↦ ?_)
  rw [paramVecCoeff_toParamFieldEquiv, coeffVec_monomial, paramVecCoeff_paramTerm hμ hθ]

/-- When every entry of `Ltilde` is nonnegative, every generalized formal vector field is
admissible, so `admissibleGVFSubalgebra Ltilde = ⊤`. -/
theorem admissibleGVFSubalgebra_eq_top_of_nonneg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hnonneg : ∀ q j, 0 ≤ Ltilde q j) : admissibleGVFSubalgebra (F := F) Ltilde = ⊤ := by
  rw [eq_top_iff]; intro θ _ μ _
  have hge0 : ∀ j : Fin n, 0 ≤ paramExpMap Ltilde μ j := fun j ↦
    Finset.sum_nonneg fun q _ ↦ mul_nonneg (Int.natCast_nonneg _) (hnonneg q j)
  refine ⟨⟨fun j ↦ le_trans (by decide) (hge0 j), Finset.sum_nonneg fun j _ ↦ hge0 j,
    ⟨μ, rfl⟩, fun i _ hi _ ↦ by have := hge0 i; omega⟩,
    fun i hi _ _ ↦ by have := hge0 i; omega⟩

/-- When all entries of `Ltilde` are nonnegative, `𝔗` gives an `F`-Lie algebra isomorphism from
all of `GeneralizedVectorField Ltilde F` onto `paramFieldLieSubalgebra (F := F) Ltilde`. -/
def toParamFieldEquivOfNonneg {Ltilde : Matrix (Fin ℓ) (Fin n) ℤ}
    (hnonneg : ∀ q j, 0 ≤ Ltilde q j) :
    GeneralizedVectorField Ltilde F ≃ₗ⁅F⁆ paramFieldLieSubalgebra (F := F) Ltilde :=
  let htop : ∀ θ : GeneralizedVectorField Ltilde F,
      θ ∈ admissibleGVFSubalgebra (F := F) Ltilde := fun θ ↦ by
    rw [admissibleGVFSubalgebra_eq_top_of_nonneg hnonneg]; trivial
  { toFun := fun θ ↦ toParamFieldEquiv (F := F) Ltilde ⟨θ, htop θ⟩
    invFun := fun v ↦ ((toParamFieldEquiv (F := F) Ltilde).symm v).1
    left_inv := fun θ ↦
      congrArg Subtype.val ((toParamFieldEquiv (F := F) Ltilde).left_inv ⟨θ, htop θ⟩)
    right_inv := fun v ↦ (toParamFieldEquiv (F := F) Ltilde).right_inv v
    map_add' := fun θ φ ↦
      map_add (toParamFieldEquiv (F := F) Ltilde).toLieHom ⟨θ, htop θ⟩ ⟨φ, htop φ⟩
    map_smul' := fun c θ ↦
      map_smul (toParamFieldEquiv (F := F) Ltilde).toLieHom c ⟨θ, htop θ⟩
    map_lie' := fun {θ φ} ↦
      LieHom.map_lie (toParamFieldEquiv (F := F) Ltilde).toLieHom ⟨θ, htop θ⟩ ⟨φ, htop φ⟩ }

end AdmissibleAndIso

/-! ### 6. Errata witnesses: `𝔗(𝒜) ⊈ M` when `Ltilde` has `-1` entries -/

section ErrataWitnesses

variable {F : Type*} [CommRing F] [Nontrivial F]

/-- On `LtildeEx`, the level-`1` monomial `(0, 1) a^{(1)}_{-1,3}` has `L_0(μ) = -1` and nonzero
second coordinate, so it lies outside `admissibleGVFSubalgebra LtildeEx` and has no image in `M`. -/
theorem errata_gvf_ex_level_one_not_mem :
    let μ : Fin 6 →₀ ℕ := Finsupp.single 2 1
    let θ : GeneralizedVectorField LtildeEx F := monomial μ ![0, 1]
    θ ∈ gvfLevelSubmodule LtildeEx 1 ∧ paramExpMap LtildeEx μ = ![-1, 3] ∧
      θ ∉ admissibleGVFSubalgebra (F := F) LtildeEx ∧
      ¬ ∃ v : paramFieldLieSubalgebra (F := F) LtildeEx,
        paramVecCoeff LtildeEx v.1 = coeffVec θ := by
  intro μ θ
  have hL : paramExpMap LtildeEx μ = ![-1, 3] := (errata_ex_degree_one_witness (F := F)).2.1
  have hnot : θ ∉ admissibleGVFSubalgebra (F := F) LtildeEx := by
    intro hadm
    have hc : coeffVec θ μ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 1
      simp only [θ, coeffVec_monomial_same, Pi.zero_apply] at h1; exact one_ne_zero h1
    have h0 : coeffVec θ μ 1 = 0 :=
      (hadm μ hc).2 0 (by rw [hL]; rfl) 1 (by decide)
    simp only [θ, coeffVec_monomial_same] at h0; exact one_ne_zero h0
  refine ⟨monomial_mem_gvfLevelSubmodule (by simp [μ]) _, hL, hnot, ?_⟩
  rintro ⟨v, hv⟩
  refine hnot fun κ hκ ↦ ?_
  rw [← hv] at hκ ⊢
  exact paramVecCoeff_ne_zero_spec v.2 hκ

/-- On `LtildeEx`, the level-`2` monomial `(1, 0) (a^{(1)}_{-1,3})^2` has `L_0(μ) = -2`, so it
lies outside `admissibleGVFSubalgebra LtildeEx` and has no image in `M`. -/
theorem errata_gvf_ex_level_two_not_mem :
    let μ : Fin 6 →₀ ℕ := 2 • Finsupp.single 2 1
    let θ : GeneralizedVectorField LtildeEx F := monomial μ ![1, 0]
    θ ∈ gvfLevelSubmodule LtildeEx 2 ∧ paramExpMap LtildeEx μ = ![-2, 6] ∧
      paramExpMap LtildeEx μ ∉ admissibleTargetSet LtildeEx ∧
      θ ∉ admissibleGVFSubalgebra (F := F) LtildeEx ∧
      ¬ ∃ v : paramFieldLieSubalgebra (F := F) LtildeEx,
        paramVecCoeff LtildeEx v.1 = coeffVec θ := by
  intro μ θ
  have hL : paramExpMap LtildeEx μ = ![-2, 6] := errata_ex_degree_two_witness.2.1
  have hnot_target : paramExpMap LtildeEx μ ∉ admissibleTargetSet LtildeEx :=
    errata_ex_degree_two_witness.2.2.1
  have hnot : θ ∉ admissibleGVFSubalgebra (F := F) LtildeEx := by
    intro hadm
    have hc : coeffVec θ μ ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      simp only [θ, coeffVec_monomial_same, Pi.zero_apply] at h00; exact one_ne_zero h00
    exact hnot_target (hadm μ hc).1
  refine ⟨monomial_mem_gvfLevelSubmodule (by simp [μ]) _, hL, hnot_target, hnot, ?_⟩
  rintro ⟨v, hv⟩
  refine hnot fun κ hκ ↦ ?_
  rw [← hv] at hκ ⊢
  exact paramVecCoeff_ne_zero_spec v.2 hκ

/-- `admissibleGVFSubalgebra LtildeEx ≠ ⊤` over any nontrivial commutative ring `F`. -/
theorem admissibleGVFSubalgebra_ex_ne_top :
    admissibleGVFSubalgebra (F := F) LtildeEx ≠ ⊤ := by
  intro htop
  have hmem : (monomial (Finsupp.single 2 1) ![0, 1] : GeneralizedVectorField LtildeEx F) ∈
      admissibleGVFSubalgebra (F := F) LtildeEx := by rw [htop]; trivial
  exact (errata_gvf_ex_level_one_not_mem (F := F)).2.2.1 hmem

/-- On the minimal `1 × 2` matrix `![![-1, 3]]`, the level-`1` monomial `(0, 1) a_0` lies outside
`admissibleGVFSubalgebra` and has no image in `M`. -/
theorem errata_gvf_minimal_level_one_not_mem :
    let Ltilde : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![-1, 3]]
    let μ : Fin 1 →₀ ℕ := Finsupp.single 0 1
    let θ : GeneralizedVectorField Ltilde F := monomial μ ![0, 1]
    θ ∈ gvfLevelSubmodule Ltilde 1 ∧ paramExpMap Ltilde μ = ![-1, 3] ∧
      θ ∉ admissibleGVFSubalgebra (F := F) Ltilde ∧
      ¬ ∃ v : paramFieldLieSubalgebra (F := F) Ltilde, paramVecCoeff Ltilde v.1 = coeffVec θ := by
  intro Ltilde μ θ
  have hL : paramExpMap Ltilde μ = ![-1, 3] := by
    ext j; fin_cases j <;> simp [μ, paramExpMap_apply, Ltilde]
  have hnot : θ ∉ admissibleGVFSubalgebra (F := F) Ltilde := by
    intro hadm
    have hc : coeffVec θ μ ≠ 0 := fun h0 ↦ by
      have h1 := congrFun h0 1
      simp only [θ, coeffVec_monomial_same, Pi.zero_apply] at h1; exact one_ne_zero h1
    have h0 : coeffVec θ μ 1 = 0 :=
      (hadm μ hc).2 0 (by rw [hL]; rfl) 1 (by decide)
    simp only [θ, coeffVec_monomial_same] at h0; exact one_ne_zero h0
  refine ⟨monomial_mem_gvfLevelSubmodule (by simp [μ]) _, hL, hnot, ?_⟩
  rintro ⟨v, hv⟩
  refine hnot fun κ hκ ↦ ?_
  rw [← hv] at hκ ⊢
  exact paramVecCoeff_ne_zero_spec v.2 hκ

/-- On the minimal `1 × 2` matrix `![![-1, 3]]`, the level-`2` monomial `(1, 0) a_0^2` has
`L_0(μ) = -2`, lies outside `admissibleGVFSubalgebra`, and has no image in `M`. -/
theorem errata_gvf_minimal_level_two_not_mem :
    let Ltilde : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![-1, 3]]
    let μ : Fin 1 →₀ ℕ := 2 • Finsupp.single 0 1
    let θ : GeneralizedVectorField Ltilde F := monomial μ ![1, 0]
    θ ∈ gvfLevelSubmodule Ltilde 2 ∧ paramExpMap Ltilde μ = ![-2, 6] ∧
      paramExpMap Ltilde μ ∉ admissibleTargetSet Ltilde ∧
      θ ∉ admissibleGVFSubalgebra (F := F) Ltilde ∧
      ¬ ∃ v : paramFieldLieSubalgebra (F := F) Ltilde, paramVecCoeff Ltilde v.1 = coeffVec θ := by
  intro Ltilde μ θ
  have hL : paramExpMap Ltilde μ = ![-2, 6] := by
    ext j; fin_cases j <;> simp [μ, paramExpMap_apply, Ltilde]
  have hnot_target : paramExpMap Ltilde μ ∉ admissibleTargetSet Ltilde := by
    intro hm; have hge := hm.1 0; rw [hL] at hge; simp at hge
  have hnot : θ ∉ admissibleGVFSubalgebra (F := F) Ltilde := by
    intro hadm
    have hc : coeffVec θ μ ≠ 0 := fun h0 ↦ by
      have h00 := congrFun h0 0
      simp only [θ, coeffVec_monomial_same, Pi.zero_apply] at h00; exact one_ne_zero h00
    exact hnot_target (hadm μ hc).1
  refine ⟨monomial_mem_gvfLevelSubmodule (by simp [μ]) _, hL, hnot_target, hnot, ?_⟩
  rintro ⟨v, hv⟩
  refine hnot fun κ hκ ↦ ?_
  rw [← hv] at hκ ⊢
  exact paramVecCoeff_ne_zero_spec v.2 hκ

/-- `admissibleGVFSubalgebra (Matrix.of ![![-1, 3]]) ≠ ⊤` over any nontrivial commutative
ring `F`. -/
theorem admissibleGVFSubalgebra_minimal_ne_top :
    admissibleGVFSubalgebra (F := F) (Matrix.of ![![-1, 3]]) ≠ ⊤ := by
  intro htop
  let Ltilde : Matrix (Fin 1) (Fin 2) ℤ := Matrix.of ![![-1, 3]]
  have hmem : (monomial (Finsupp.single 0 1) ![0, 1] : GeneralizedVectorField Ltilde F) ∈
      admissibleGVFSubalgebra (F := F) Ltilde := by rw [htop]; trivial
  exact (errata_gvf_minimal_level_one_not_mem (F := F)).2.2.1 hmem

end ErrataWitnesses

end Papers.arxiv_2305_01739
