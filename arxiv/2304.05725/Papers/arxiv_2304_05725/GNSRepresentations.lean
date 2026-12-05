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

public import Papers.arxiv_2304_05725.BoundedLambda
public import Papers.arxiv_2304_05725.OperatorSpaces

/-!
# GNS Construction, Closed *-Representations, and Section 4 Representation Theorems

This module formalizes the GNS construction, closed \*-representations, and all representation
theorems of Sections 2 and 4 of Bellomonte and Trapani, *Topological aspects of quasi \*-algebras
with sufficiently many \*-representations* (`arXiv:2304.05725`), under standard Lean axioms:
- GNS pre-Hilbert quotient `GNSQuot`, Hilbert completion `GNSHilbert` (`H_φ`), canonical map
  `gnsMap` (`λ_φ`), dense domain `gnsDomain` (`λ_φ(A₀)`), and the unclosed GNS representation
  `gnsRepCirc` (`π°_φ`, Remark 2.5);
- Closed \*-representations (`StarRepresentation.IsClosed`) and the closure `π.closureRep` of any
  \*-representation, yielding the closed GNS representation `gnsRep` (`π_φ`);
- Proposition 2.4 (`idix`): equivalence between `φ ∈ ℐ_{A₀}(A)` and representability of `φ` as the
  vector form of a unital, closed, cyclic \*-representation;
- Remark 4.2 (`equalities`): operator norm equality `‖π_φ(a)‖ = ‖π°_φ(a)‖` and supremum formula
  `‖a‖^ℳ_b = sup_{φ ∈ ℳ} ‖π_φ(a)‖` (including unconditional extended-real `mBoundLambda`);
- Proposition 4.4 (`prop_23`): weak multiplication preservation `π_φ(a ◇ b) = π_φ(a) □ π_φ(b)`;
- Condition `(C)` equivalence in terms of GNS representations `π_φ`;
- Remark 4.11: `ℳ`-regularity of `π°_φ` when `ℳ` is balanced;
- Proposition 4.12 (`prop: positive elem`) & Remark 4.13: positivity of `π(a)` vs. `𝒦_ℳ` and
  `𝒦_ℐ`;
- Proposition 4.14 (`bounddn of operators`) & Remark 4.15 (`rem_414`): characterization of
  `ℳ`-boundedness via uniform boundedness of `ℳ`-regular \*-representations;
- Proposition 4.17: characterization of the algebraic \*-radical `R^ℳ(A)`.
-/

public section

namespace Papers.arxiv_2304_05725

open scoped ComplexOrder InnerProductSpace ENNReal NNReal

universe u v

variable {A : Type u} [AddCommGroup A] [Module ℂ A] [StarAddMonoid A] [StarModule ℂ A]
variable {A₀ : Submodule ℂ A}

/-! ## Section 1: GNS Pre-Hilbert Space, Hilbert Completion, and Unclosed GNS Representation -/

/-- The pre-Hilbert quotient space `A / N_φ` associated to a positive invariant sesquilinear form
`φ ∈ 𝒬_{A₀}(A)`, wrapped in a dedicated structure to own its inner product space instances. -/
structure GNSQuot [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) where
  /-- The underlying coset in `A ⧸ nullSpace φ`. -/
  val : A ⧸ nullSpace φ

namespace GNSQuot

variable [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A} {hφ : φ ∈ QA (A₀ := A₀)}

@[ext]
theorem ext {x y : GNSQuot φ hφ} (h : x.val = y.val) : x = y := by
  cases x; cases y; congr

instance instZero : Zero (GNSQuot φ hφ) where zero := ⟨0⟩
instance instAdd : Add (GNSQuot φ hφ) where add x y := ⟨x.val + y.val⟩
instance instNeg : Neg (GNSQuot φ hφ) where neg x := ⟨-x.val⟩
instance instSub : Sub (GNSQuot φ hφ) where sub x y := ⟨x.val - y.val⟩
instance instSMul : SMul ℂ (GNSQuot φ hφ) where smul c x := ⟨c • x.val⟩

@[simp] theorem val_zero : (0 : GNSQuot φ hφ).val = 0 := by rfl
@[simp] theorem val_add (x y : GNSQuot φ hφ) : (x + y).val = x.val + y.val := by rfl
@[simp] theorem val_neg (x : GNSQuot φ hφ) : (-x).val = -x.val := by rfl
@[simp] theorem val_sub (x y : GNSQuot φ hφ) : (x - y).val = x.val - y.val := by rfl
@[simp] theorem val_smul (c : ℂ) (x : GNSQuot φ hφ) : (c • x).val = c • x.val := by rfl

instance instAddCommGroup : AddCommGroup (GNSQuot φ hφ) where
  add_assoc x y z := by ext; exact add_assoc x.val y.val z.val
  zero_add x := by ext; exact zero_add x.val
  add_zero x := by ext; exact add_zero x.val
  nsmul := nsmulRec
  zsmul := zsmulRec
  neg_add_cancel x := by ext; exact neg_add_cancel x.val
  add_comm x y := by ext; exact add_comm x.val y.val
  sub_eq_add_neg x y := by ext; exact sub_eq_add_neg x.val y.val

instance instModule : Module ℂ (GNSQuot φ hφ) where
  one_smul x := by ext; exact one_smul ℂ x.val
  mul_smul c₁ c₂ x := by ext; exact mul_smul c₁ c₂ x.val
  smul_zero c := by ext; exact smul_zero c
  smul_add c x y := by ext; exact smul_add c x.val y.val
  add_smul c₁ c₂ x := by ext; exact add_smul c₁ c₂ x.val
  zero_smul x := by ext; exact zero_smul ℂ x.val

/-- The canonical quotient linear map `A →ₗ[ℂ] GNSQuot φ hφ`. -/
def quotMap (φ : SesquilinearForm A) (hφ : φ ∈ QA (A₀ := A₀)) : A →ₗ[ℂ] GNSQuot φ hφ where
  toFun a := ⟨Submodule.Quotient.mk a⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

@[simp]
theorem val_quotMap (a : A) : (quotMap φ hφ a).val = Submodule.Quotient.mk a := by rfl

theorem quotMap_surjective : Function.Surjective (quotMap φ hφ) := by
  rintro ⟨q⟩
  rcases Submodule.Quotient.mk_surjective _ q with ⟨a, rfl⟩
  exact ⟨a, rfl⟩

/-- Sesquilinear pairing `(x, y) ↦ φ(b, a)` lifted to `GNSQuot φ hφ`, matching Mathlib's
conjugate-linear-first, linear-second inner product convention. -/
def innerAux (φ : SesquilinearForm A) (hφ : φ ∈ QA (A₀ := A₀))
    (x y : GNSQuot φ hφ) : ℂ :=
  Quotient.liftOn₂' x.val y.val (fun a b ↦ φ b a) (by
    intro a₁ b₁ a₂ b₂ ha hb
    have ha_null : a₁ - a₂ ∈ nullSpace φ := (Submodule.quotientRel_def (nullSpace φ)).mp ha
    have hb_null : b₁ - b₂ ∈ nullSpace φ := (Submodule.quotientRel_def (nullSpace φ)).mp hb
    have hdiff : φ b₁ a₁ - φ b₂ a₂ = φ (b₁ - b₂) a₁ + φ b₂ (a₁ - a₂) := by
      simp [map_sub, LinearMap.sub_apply]
    have h1 : φ (b₁ - b₂) a₁ = 0 := (mem_nullSpace_forall_iff φ (b₁ - b₂)).mp hb_null a₁
    have h2 : φ b₂ (a₁ - a₂) = 0 := by
      rw [QA_conj_symm hφ (a₁ - a₂) b₂, (mem_nullSpace_forall_iff φ (a₁ - a₂)).mp ha_null b₂,
        star_zero]
    rw [h1, h2, add_zero] at hdiff
    exact sub_eq_zero.mp hdiff)

/-- Inner product space core on `GNSQuot φ hφ` with `⟪[a], [b]⟫_ℂ = φ(b, a)`. -/
@[instance_reducible]
noncomputable def core (φ : SesquilinearForm A) (hφ : φ ∈ QA (A₀ := A₀)) :
    InnerProductSpace.Core ℂ (GNSQuot φ hφ) where
  inner := innerAux φ hφ
  conj_inner_symm x y := by
    rcases quotMap_surjective x with ⟨a, rfl⟩
    rcases quotMap_surjective y with ⟨b, rfl⟩
    change (starRingEnd ℂ) (φ a b) = φ b a
    rw [← Complex.star_def, QA_conj_symm hφ a b]
  re_inner_nonneg x := by
    rcases quotMap_surjective x with ⟨a, rfl⟩
    exact QA_apply_self_re_nonneg hφ a
  add_left x y z := by
    rcases quotMap_surjective x with ⟨a, rfl⟩
    rcases quotMap_surjective y with ⟨b, rfl⟩
    rcases quotMap_surjective z with ⟨c, rfl⟩
    exact map_add (φ c) a b
  smul_left x y c := by
    rcases quotMap_surjective x with ⟨a, rfl⟩
    rcases quotMap_surjective y with ⟨b, rfl⟩
    exact sesquilinear_smul_right φ b c a
  definite x hx := by
    rcases quotMap_surjective x with ⟨a, rfl⟩
    have hmem : a ∈ nullSpace φ := (mem_nullSpace_iff φ hφ a).mpr hx
    ext
    exact (Submodule.Quotient.mk_eq_zero (nullSpace φ)).mpr hmem

noncomputable instance instNormedAddCommGroup (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) : NormedAddCommGroup (GNSQuot φ hφ) :=
  @InnerProductSpace.Core.toNormedAddCommGroup ℂ (GNSQuot φ hφ) _ _ _ (core φ hφ)

noncomputable instance instInnerProductSpace (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) : InnerProductSpace ℂ (GNSQuot φ hφ) :=
  InnerProductSpace.ofCore (core φ hφ).toCore

theorem inner_quotMap (a b : A) :
    ⟪quotMap φ hφ b, quotMap φ hφ a⟫_ℂ = φ a b := by
  rfl

theorem norm_quotMap (a : A) :
    ‖quotMap φ hφ a‖ = Real.sqrt (φ a a).re := by
  rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), inner_quotMap]
  rfl

end GNSQuot

/-- The GNS Hilbert space `H_φ` obtained by completing the pre-Hilbert space `A / N_φ`. -/
abbrev GNSHilbert [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) : Type u :=
  UniformSpace.Completion (GNSQuot φ hφ)

/-- The canonical GNS linear map `λ_φ : A →ₗ[ℂ] H_φ`. -/
noncomputable def gnsMap [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) : A →ₗ[ℂ] GNSHilbert φ hφ where
  toFun a := ((GNSQuot.quotMap φ hφ a : GNSQuot φ hφ) : GNSHilbert φ hφ)
  map_add' a b := by
    rw [map_add]
    exact UniformSpace.Completion.coe_add _ _
  map_smul' c a := by
    rw [map_smul, RingHom.id_apply]
    exact UniformSpace.Completion.coe_smul _ _

theorem gnsMap_apply [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    gnsMap φ hφ a = ((GNSQuot.quotMap φ hφ a : GNSQuot φ hφ) : GNSHilbert φ hφ) := by
  rfl

@[simp]
theorem inner_gnsMap [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (a b : A) :
    ⟪gnsMap φ hφ b, gnsMap φ hφ a⟫_ℂ = φ a b := by
  rw [gnsMap_apply, gnsMap_apply, UniformSpace.Completion.inner_coe, GNSQuot.inner_quotMap]

theorem norm_gnsMap [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    ‖gnsMap φ hφ a‖ = Real.sqrt (φ a a).re := by
  rw [gnsMap_apply, UniformSpace.Completion.norm_coe, GNSQuot.norm_quotMap]

theorem gnsMap_eq_zero_iff [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (a : A) :
    gnsMap φ hφ a = 0 ↔ φ a a = 0 := by
  constructor
  · intro h
    rw [← inner_gnsMap φ hφ a a, h, inner_zero_left]
  · intro h
    apply norm_eq_zero.mp
    rw [norm_gnsMap φ hφ a, h, Complex.zero_re, Real.sqrt_zero]

theorem denseRange_gnsMap [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) :
    DenseRange (gnsMap φ hφ) := by
  have hrange : Set.range (gnsMap φ hφ) =
      Set.range (UniformSpace.Completion.coe' : GNSQuot φ hφ → GNSHilbert φ hφ) := by
    ext ξ
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨GNSQuot.quotMap φ hφ a, (gnsMap_apply φ hφ a).symm⟩
    · rintro ⟨q, rfl⟩
      rcases GNSQuot.quotMap_surjective q with ⟨a, rfl⟩
      exact ⟨a, gnsMap_apply φ hφ a⟩
  rw [DenseRange, hrange]
  exact UniformSpace.Completion.denseRange_coe

/-- The domain `λ_φ(A₀) ≤ H_φ` of the unclosed GNS representation `π°_φ`. -/
noncomputable def gnsDomain [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) : Submodule ℂ (GNSHilbert φ hφ) :=
  LinearMap.range ((gnsMap φ hφ).comp A₀.subtype)

@[simp]
theorem mem_gnsDomain_iff [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (ξ : GNSHilbert φ hφ) :
    ξ ∈ gnsDomain φ hφ ↔ ∃ x : A₀, gnsMap φ hφ (x : A) = ξ := by
  rfl

theorem gnsMap_mem_gnsDomain [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφ : φ ∈ QA (A₀ := A₀)) (x : A₀) :
    gnsMap φ hφ (x : A) ∈ gnsDomain φ hφ :=
  (mem_gnsDomain_iff φ hφ _).mpr ⟨x, rfl⟩

/-- For `φ ∈ ℐ_{A₀}(A)`, the subspace `λ_φ(A₀)` is dense in `H_φ`. -/
theorem dense_gnsDomain [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    Dense (gnsDomain φ (IA_subset_QA hφIA) : Set (GNSHilbert φ (IA_subset_QA hφIA))) := by
  intro ξ
  rw [Metric.mem_closure_iff]
  intro ε hε
  have hcl : ξ ∈ closure (Set.range (gnsMap φ (IA_subset_QA hφIA))) :=
    denseRange_gnsMap φ (IA_subset_QA hφIA) ξ
  rcases Metric.mem_closure_iff.mp hcl (ε / 2) (half_pos hε) with ⟨_, ⟨a, rfl⟩, ha⟩
  rcases hφIA.2 a (half_pos hε) with ⟨x, hx⟩
  refine ⟨gnsMap φ (IA_subset_QA hφIA) (x : A),
    gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x, ?_⟩
  have hax : dist (gnsMap φ (IA_subset_QA hφIA) a) (gnsMap φ (IA_subset_QA hφIA) (x : A)) <
      ε / 2 := by
    rw [dist_eq_norm, ← map_sub, norm_gnsMap]
    exact hx
  calc
    dist ξ (gnsMap φ (IA_subset_QA hφIA) (x : A))
        ≤ dist ξ (gnsMap φ (IA_subset_QA hφIA) a) +
            dist (gnsMap φ (IA_subset_QA hφIA) a) (gnsMap φ (IA_subset_QA hφIA) (x : A)) :=
          dist_triangle _ _ _
    _ < ε / 2 + ε / 2 := add_lt_add ha hax
    _ = ε := add_halves ε

/-- Well-definedness of `π°_φ`: for `φ ∈ ℐ_{A₀}(A)`, if `λ_φ(x) = 0` for `x ∈ A₀`, then
`λ_φ(a x) = 0` for every `a ∈ A`. -/
theorem gnsMap_qrmul_eq_zero_of_eq_zero [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) {x : A₀}
    (hx : gnsMap φ (IA_subset_QA hφIA) (x : A) = 0) :
    gnsMap φ (IA_subset_QA hφIA) (qrmul a x) = 0 := by
  have hφQA : φ ∈ QA (A₀ := A₀) := IA_subset_QA hφIA
  have hx_null : (x : A) ∈ nullSpace φ :=
    (mem_nullSpace_iff φ hφQA (x : A)).mpr ((gnsMap_eq_zero_iff φ hφQA (x : A)).mp hx)
  have horth : ∀ y : A₀, φ (qrmul a x) (y : A) = 0 := by
    intro y
    rw [hφQA.2 a x y]
    exact (mem_nullSpace_forall_iff φ (x : A)).mp hx_null (qrmul (star a) y)
  rw [gnsMap_eq_zero_iff]
  by_contra hne
  have hpos : 0 < (φ (qrmul a x) (qrmul a x)).re :=
    lt_of_le_of_ne (QA_apply_self_re_nonneg hφQA _) (fun h0 ↦
      hne (by rw [QA_apply_self_eq_re hφQA, ← h0, Complex.ofReal_zero]))
  rcases hφIA.2 (qrmul a x) (Real.sqrt_pos.mpr hpos) with ⟨y, hy⟩
  have hy0 : φ (qrmul a x) (y : A) = 0 := horth y
  have hy0' : φ (y : A) (qrmul a x) = 0 := by
    rw [QA_conj_symm hφQA, hy0, star_zero]
  have hexp : φ (qrmul a x - (y : A)) (qrmul a x - (y : A)) =
      φ (qrmul a x) (qrmul a x) + φ (y : A) (y : A) := by
    simp [hy0, hy0', sub_eq_add_neg]
  have hre_le : (φ (qrmul a x) (qrmul a x)).re ≤
      (φ (qrmul a x - (y : A)) (qrmul a x - (y : A))).re := by
    rw [hexp, Complex.add_re]
    linarith [QA_apply_self_re_nonneg hφQA (y : A)]
  exact not_le_of_gt hy (Real.sqrt_le_sqrt hre_le)

private theorem gnsMap_qrmul_congr [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) {x y : A₀}
    (hxy : gnsMap φ (IA_subset_QA hφIA) (x : A) = gnsMap φ (IA_subset_QA hφIA) (y : A)) :
    gnsMap φ (IA_subset_QA hφIA) (qrmul a x) = gnsMap φ (IA_subset_QA hφIA) (qrmul a y) := by
  have h0 := gnsMap_qrmul_eq_zero_of_eq_zero φ hφIA a (x := x - y) (by simp [hxy])
  rw [qrmul_sub_right, map_sub] at h0
  exact sub_eq_zero.mp h0

private noncomputable def gnsDomainChoose [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    {hφ : φ ∈ QA (A₀ := A₀)} (ξ : gnsDomain φ hφ) : A₀ :=
  Classical.choose ((mem_gnsDomain_iff φ hφ (ξ : GNSHilbert φ hφ)).mp ξ.2)

private theorem gnsMap_gnsDomainChoose [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    {hφ : φ ∈ QA (A₀ := A₀)} (ξ : gnsDomain φ hφ) :
    gnsMap φ hφ (gnsDomainChoose ξ : A) = (ξ : GNSHilbert φ hφ) :=
  Classical.choose_spec ((mem_gnsDomain_iff φ hφ (ξ : GNSHilbert φ hφ)).mp ξ.2)

private noncomputable def gnsRepCircOp [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) :
    gnsDomain φ (IA_subset_QA hφIA) →ₗ[ℂ] GNSHilbert φ (IA_subset_QA hφIA) where
  toFun ξ := gnsMap φ (IA_subset_QA hφIA) (qrmul a (gnsDomainChoose ξ))
  map_add' ξ η := by
    have hsum : gnsMap φ (IA_subset_QA hφIA) (gnsDomainChoose (ξ + η) : A) =
        gnsMap φ (IA_subset_QA hφIA) ((gnsDomainChoose ξ + gnsDomainChoose η : A₀) : A) := by
      have hcoe : ((gnsDomainChoose ξ + gnsDomainChoose η : A₀) : A) =
          (gnsDomainChoose ξ : A) + (gnsDomainChoose η : A) := rfl
      rw [hcoe, map_add, gnsMap_gnsDomainChoose, gnsMap_gnsDomainChoose, gnsMap_gnsDomainChoose]
      rfl
    rw [gnsMap_qrmul_congr φ hφIA a hsum, qrmul_add_right, map_add]
  map_smul' c ξ := by
    have hsm : gnsMap φ (IA_subset_QA hφIA) (gnsDomainChoose (c • ξ) : A) =
        gnsMap φ (IA_subset_QA hφIA) ((c • gnsDomainChoose ξ : A₀) : A) := by
      have hcoe : ((c • gnsDomainChoose ξ : A₀) : A) = c • (gnsDomainChoose ξ : A) := rfl
      rw [hcoe, map_smul, gnsMap_gnsDomainChoose, gnsMap_gnsDomainChoose]
      rfl
    rw [gnsMap_qrmul_congr φ hφIA a hsm, qrmul_smul_right, map_smul, RingHom.id_apply]

private theorem gnsRepCircOp_apply [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) (x : A₀) :
    gnsRepCircOp φ hφIA a
        ⟨gnsMap φ (IA_subset_QA hφIA) (x : A), gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩ =
      gnsMap φ (IA_subset_QA hφIA) (qrmul a x) :=
  gnsMap_qrmul_congr φ hφIA a
    (gnsMap_gnsDomainChoose
      ⟨gnsMap φ (IA_subset_QA hφIA) (x : A), gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩)

private theorem gnsDomain_eq_mk [QuasiStarAlgebra A A₀] {φ : SesquilinearForm A}
    {hφ : φ ∈ QA (A₀ := A₀)} (ξ : gnsDomain φ hφ) :
    ∃ x : A₀, ξ = ⟨gnsMap φ hφ (x : A), gnsMap_mem_gnsDomain φ hφ x⟩ := by
  rcases (mem_gnsDomain_iff φ hφ (ξ : GNSHilbert φ hφ)).mp ξ.2 with ⟨x, hx⟩
  exact ⟨x, Subtype.ext hx.symm⟩

private theorem gnsRepCircOp_add_alg [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a b : A) (ξ : gnsDomain φ (IA_subset_QA hφIA)) :
    gnsRepCircOp φ hφIA (a + b) ξ = gnsRepCircOp φ hφIA a ξ + gnsRepCircOp φ hφIA b ξ := by
  rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
  rw [gnsRepCircOp_apply, gnsRepCircOp_apply, gnsRepCircOp_apply, qrmul_add_left, map_add]

private theorem gnsRepCircOp_smul_alg [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (c : ℂ) (a : A) (ξ : gnsDomain φ (IA_subset_QA hφIA)) :
    gnsRepCircOp φ hφIA (c • a) ξ = c • gnsRepCircOp φ hφIA a ξ := by
  rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
  rw [gnsRepCircOp_apply, gnsRepCircOp_apply, qrmul_smul_left, map_smul]

private theorem gnsRepCircOp_inner [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) (ξ η : gnsDomain φ (IA_subset_QA hφIA)) :
    ⟪gnsRepCircOp φ hφIA a ξ, (η : GNSHilbert φ (IA_subset_QA hφIA))⟫_ℂ =
      ⟪(ξ : GNSHilbert φ (IA_subset_QA hφIA)), gnsRepCircOp φ hφIA (star a) η⟫_ℂ := by
  rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
  rcases gnsDomain_eq_mk η with ⟨y, rfl⟩
  rw [gnsRepCircOp_apply, gnsRepCircOp_apply, inner_gnsMap, inner_gnsMap,
    (IA_subset_QA hφIA).2 (star a) y x, star_star]

private theorem gnsRepCircOp_qrmul [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) (x : A₀) (ξ η : gnsDomain φ (IA_subset_QA hφIA)) :
    ⟪gnsRepCircOp φ hφIA (qrmul a x) ξ, (η : GNSHilbert φ (IA_subset_QA hφIA))⟫_ℂ =
      ⟪gnsRepCircOp φ hφIA (x : A) ξ, gnsRepCircOp φ hφIA (star a) η⟫_ℂ := by
  rcases gnsDomain_eq_mk ξ with ⟨y, rfl⟩
  rcases gnsDomain_eq_mk η with ⟨z, rfl⟩
  rw [gnsRepCircOp_apply, gnsRepCircOp_apply, gnsRepCircOp_apply, inner_gnsMap, inner_gnsMap]
  have h1 := (IA_subset_QA hφIA).2 (star a) z (subMul x y)
  rw [star_star, coe_subMul, qrmul_subMul] at h1
  exact h1.symm

/-- Remark 2.5 (`main.tex:409-411`): The unclosed GNS \*-representation `π°_φ` defined on
`λ_φ(A₀)` by `π°_φ(a) λ_φ(x) = λ_φ(a x)`. -/
noncomputable def gnsRepCirc [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    StarRepresentation A A₀ (gnsDomain φ (IA_subset_QA hφIA)) where
  toLinearMap :=
    { toFun := fun a ↦
        { toLinearMap := gnsRepCircOp φ hφIA a
          adj := gnsRepCircOp φ hφIA (star a)
          inner_apply := gnsRepCircOp_inner φ hφIA a }
      map_add' := fun a b ↦ by
        ext ξ
        · exact gnsRepCircOp_add_alg φ hφIA a b ξ
        · change gnsRepCircOp φ hφIA (star (a + b)) ξ =
            gnsRepCircOp φ hφIA (star a) ξ + gnsRepCircOp φ hφIA (star b) ξ
          rw [star_add]
          exact gnsRepCircOp_add_alg φ hφIA (star a) (star b) ξ
      map_smul' := fun c a ↦ by
        ext ξ
        · exact gnsRepCircOp_smul_alg φ hφIA c a ξ
        · change gnsRepCircOp φ hφIA (star (c • a)) ξ =
            star c • gnsRepCircOp φ hφIA (star a) ξ
          rw [star_smul]
          exact gnsRepCircOp_smul_alg φ hφIA (star c) (star a) ξ }
  dense_domain := dense_gnsDomain φ hφIA
  map_star' a := by
    ext ξ
    · rfl
    · change gnsRepCircOp φ hφIA (star (star a)) ξ = gnsRepCircOp φ hφIA a ξ
      rw [star_star]
  map_qrmul' a x ξ η := gnsRepCircOp_qrmul φ hφIA a x ξ η

@[simp]
theorem gnsRepCirc_apply [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) (x : A₀) :
    (gnsRepCirc φ hφIA a)
        ⟨gnsMap φ (IA_subset_QA hφIA) (x : A), gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩ =
      gnsMap φ (IA_subset_QA hφIA) (qrmul a x) :=
  gnsRepCircOp_apply φ hφIA a x

theorem gnsRepCirc_isQuStar [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    (gnsRepCirc φ hφIA).IsQuStar := by
  intro x
  rw [LDH.mem_LD_iff]
  refine ⟨fun ξ ↦ ?_, fun ξ ↦ ?_⟩
  · rcases gnsDomain_eq_mk ξ with ⟨y, rfl⟩
    rw [gnsRepCirc_apply, ← coe_subMul]
    exact gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) (subMul x y)
  · rcases gnsDomain_eq_mk ξ with ⟨y, rfl⟩
    change gnsRepCircOp φ hφIA (star (x : A)) _ ∈ _
    rw [gnsRepCircOp_apply, ← coe_subStar, ← coe_subMul]
    exact gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) (subMul (subStar x) y)

theorem gnsRepCirc_isUnital [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    (gnsRepCirc φ hφIA).IsUnital := by
  apply LDH.ext_of_dense (dense_gnsDomain φ hφIA)
  intro ξ
  rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
  rw [gnsRepCirc_apply, LDH.idOp_apply, ← qlmul_coe_eq_qrmul, qlmul_qunit]

/-- The cyclic vector `ξ_φ = λ_φ(e)` in `gnsDomain φ (IA_subset_QA hφIA)` for a unital quasi
\*-algebra. -/
noncomputable def gnsCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) : gnsDomain φ (IA_subset_QA hφIA) :=
  ⟨gnsMap φ (IA_subset_QA hφIA) (qunit A A₀ : A),
    gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) (qunit A A₀)⟩

@[simp]
theorem coe_gnsCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    (gnsCyclicVec φ hφIA : GNSHilbert φ (IA_subset_QA hφIA)) =
      gnsMap φ (IA_subset_QA hφIA) (qunit A A₀ : A) := by
  rfl

@[simp]
theorem gnsRepCirc_apply_gnsCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) :
    (gnsRepCirc φ hφIA a) (gnsCyclicVec φ hφIA) = gnsMap φ (IA_subset_QA hφIA) a := by
  rw [gnsCyclicVec, gnsRepCirc_apply, qrmul_qunit]

theorem isCyclicVector_gnsCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    (gnsRepCirc φ hφIA).IsCyclicVector (gnsCyclicVec φ hφIA) := by
  rw [StarRepresentation.isCyclicVector_iff]
  have hrange : Set.range (fun x : A₀ ↦ (gnsRepCirc φ hφIA (x : A)) (gnsCyclicVec φ hφIA)) =
      (gnsDomain φ (IA_subset_QA hφIA) : Set (GNSHilbert φ (IA_subset_QA hφIA))) := by
    ext ξ
    simp [gnsRepCirc_apply_gnsCyclicVec]
  rw [hrange]
  exact dense_gnsDomain φ hφIA

theorem vectorForm_gnsRepCirc_gnsCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    vectorForm (gnsRepCirc φ hφIA) (gnsCyclicVec φ hφIA) = φ := by
  ext a b
  rw [vectorForm_apply, gnsRepCirc_apply_gnsCyclicVec, gnsRepCirc_apply_gnsCyclicVec, inner_gnsMap]

/-! ## Section 2: Closed *-Representations and Closure `π̄` -/

private theorem eq_zero_of_inner_eq_zero_on_dense {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} (hD : Dense (D : Set H)) {v : H}
    (hv : ∀ ζ : D, ⟪v, (ζ : H)⟫_ℂ = 0) : v = 0 := by
  have hcl : ∀ z ∈ closure (D : Set H), ⟪v, z⟫_ℂ = 0 := by
    intro z hz
    rcases mem_closure_iff_seq_limit.mp hz with ⟨u, huD, hu⟩
    have hlim : Filter.Tendsto (fun n ↦ ⟪v, u n⟫_ℂ) Filter.atTop (nhds ⟪v, z⟫_ℂ) :=
      ((Continuous.inner continuous_const continuous_id).tendsto z).comp hu
    have hzero : (fun n ↦ ⟪v, u n⟫_ℂ) = fun _ ↦ 0 := by
      ext n
      exact hv ⟨u n, huD n⟩
    rw [hzero] at hlim
    exact tendsto_nhds_unique hlim tendsto_const_nhds
  exact inner_self_eq_zero.mp (hcl v (hD v))

private theorem norm_inner_sub_inner_le {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] (u₁ v₁ u₂ v₂ : H) :
    ‖⟪u₁, v₁⟫_ℂ - ⟪u₂, v₂⟫_ℂ‖ ≤ ‖u₁ - u₂‖ * ‖v₁‖ + ‖u₂‖ * ‖v₁ - v₂‖ := by
  have h : ⟪u₁, v₁⟫_ℂ - ⟪u₂, v₂⟫_ℂ = ⟪u₁ - u₂, v₁⟫_ℂ + ⟪u₂, v₁ - v₂⟫_ℂ := by
    rw [inner_sub_left, inner_sub_right]
    ring
  rw [h]
  exact (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))

namespace StarRepresentation

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

/-- Membership of `ξ ∈ H` in the domain `D(π̄)` of the closure of a \*-representation `π` in the
graph topology `t_π` generated by the seminorms `ξ ↦ ‖π(a) ξ‖` (`a ∈ A`) and `ξ ↦ ‖ξ‖`. -/
@[expose]
def InClosureDomain [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (ξ : H) : Prop :=
  ∃ f : A → H, ∀ (s : Finset A) (ε : ℝ), 0 < ε →
    ∃ η : D, ‖(η : H) - ξ‖ < ε ∧ ∀ a ∈ s, ‖π a η - f a‖ < ε

theorem inClosureDomain_iff [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (ξ : H) :
    π.InClosureDomain ξ ↔
      ∃ f : A → H, ∀ (s : Finset A) (ε : ℝ), 0 < ε →
        ∃ η : D, ‖(η : H) - ξ‖ < ε ∧ ∀ a ∈ s, ‖π a η - f a‖ < ε :=
  Iff.rfl

/-- A \*-representation `π` is *closed* (`main.tex:401`) if `D(π̄) = D_π`. -/
@[expose]
def IsClosed [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) : Prop :=
  ∀ ξ : H, π.InClosureDomain ξ → ξ ∈ D

theorem isClosed_iff [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    π.IsClosed ↔ ∀ ξ : H, π.InClosureDomain ξ → ξ ∈ D :=
  Iff.rfl

private theorem adj_apply_eq_star [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (a : A) (ζ : D) :
    (π a).adj ζ = π (star a) ζ :=
  (congrArg (fun X : LDH D ↦ X ζ) (π.map_star a)).symm

private theorem closureWitness_inner [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    {ξ : H} {f : A → H}
    (hf : ∀ (s : Finset A) (ε : ℝ), 0 < ε →
      ∃ η : D, ‖(η : H) - ξ‖ < ε ∧ ∀ a ∈ s, ‖π a η - f a‖ < ε)
    (a : A) (ζ : D) :
    ⟪f a, (ζ : H)⟫_ℂ = ⟪ξ, (π (star a)) ζ⟫_ℂ := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  let M : ℝ := ‖(ζ : H)‖ + ‖(π (star a)) ζ‖ + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := δ / M
  rcases hf {a} ε (div_pos hδ hM_pos) with ⟨η, hη, ha⟩
  have ha' : ‖π a η - f a‖ < ε := ha a (Finset.mem_singleton_self a)
  have hinner : ⟪π a η, (ζ : H)⟫_ℂ = ⟪(η : H), (π (star a)) ζ⟫_ℂ := by
    rw [(π a).inner_apply η ζ, adj_apply_eq_star]
  have hsplit : ⟪f a, (ζ : H)⟫_ℂ - ⟪ξ, (π (star a)) ζ⟫_ℂ =
      ⟪f a - π a η, (ζ : H)⟫_ℂ + ⟪(η : H) - ξ, (π (star a)) ζ⟫_ℂ := by
    rw [inner_sub_left, inner_sub_left, hinner]; ring
  rw [hsplit]
  calc
    ‖⟪f a - π a η, (ζ : H)⟫_ℂ + ⟪(η : H) - ξ, (π (star a)) ζ⟫_ℂ‖
        ≤ ‖f a - π a η‖ * ‖(ζ : H)‖ + ‖(η : H) - ξ‖ * ‖(π (star a)) ζ‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ = ‖π a η - f a‖ * ‖(ζ : H)‖ + ‖(η : H) - ξ‖ * ‖(π (star a)) ζ‖ := by rw [norm_sub_rev]
    _ ≤ ε * M := by
          have h1 := mul_le_mul_of_nonneg_right (le_of_lt ha') (norm_nonneg (ζ : H))
          have h2 := mul_le_mul_of_nonneg_right (le_of_lt hη) (norm_nonneg ((π (star a)) ζ))
          have hε : 0 < ε := div_pos hδ hM_pos
          dsimp [M]; nlinarith
    _ = δ := div_mul_cancel₀ δ (ne_of_gt hM_pos)

private theorem closureWitness_unique [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    {ξ : H} {f₁ f₂ : A → H}
    (hf₁ : ∀ (s : Finset A) (ε : ℝ), 0 < ε →
      ∃ η : D, ‖(η : H) - ξ‖ < ε ∧ ∀ a ∈ s, ‖π a η - f₁ a‖ < ε)
    (hf₂ : ∀ (s : Finset A) (ε : ℝ), 0 < ε →
      ∃ η : D, ‖(η : H) - ξ‖ < ε ∧ ∀ a ∈ s, ‖π a η - f₂ a‖ < ε) :
    f₁ = f₂ := by
  funext a
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_eq_zero_on_dense π.dense_domain
  intro ζ
  rw [inner_sub_left, closureWitness_inner π hf₁ a ζ, closureWitness_inner π hf₂ a ζ, sub_self]

/-- The domain `D(π̄)` of the closure of a \*-representation `π`, as a submodule of `H`. -/
def closureDomain [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) : Submodule ℂ H where
  carrier := {ξ : H | π.InClosureDomain ξ}
  zero_mem' := ⟨fun _ ↦ 0, fun _ _ hε ↦ ⟨0, by simpa using hε, fun _ _ ↦ by simpa using hε⟩⟩
  add_mem' {ξ₁ ξ₂} h₁ h₂ := by
    rcases h₁ with ⟨f₁, hf₁⟩
    rcases h₂ with ⟨f₂, hf₂⟩
    refine ⟨fun a ↦ f₁ a + f₂ a, fun s ε hε ↦ ?_⟩
    rcases hf₁ s (ε / 2) (half_pos hε) with ⟨η₁, hη₁, ha₁⟩
    rcases hf₂ s (ε / 2) (half_pos hε) with ⟨η₂, hη₂, ha₂⟩
    refine ⟨η₁ + η₂, ?_, fun a ha ↦ ?_⟩
    · have h1 : ((η₁ + η₂ : D) : H) - (ξ₁ + ξ₂) = ((η₁ : H) - ξ₁) + ((η₂ : H) - ξ₂) := by
        simp only [Submodule.coe_add]; abel_nf
      rw [h1]
      exact (norm_add_le _ _).trans_lt (by linarith)
    · have h1 : π a (η₁ + η₂) - (f₁ a + f₂ a) = (π a η₁ - f₁ a) + (π a η₂ - f₂ a) := by
        have hmap : π a (η₁ + η₂) = π a η₁ + π a η₂ := (π a).toLinearMap.map_add η₁ η₂
        rw [hmap]; abel_nf
      rw [h1]
      exact (norm_add_le _ _).trans_lt (by linarith [ha₁ a ha, ha₂ a ha])
  smul_mem' c {ξ} hξ := by
    rcases hξ with ⟨f, hf⟩
    refine ⟨fun a ↦ c • f a, fun s ε hε ↦ ?_⟩
    by_cases hc : c = 0
    · subst hc; exact ⟨0, by simpa using hε, fun _ _ ↦ by simpa using hε⟩
    · have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr hc
      rcases hf s (ε / ‖c‖) (div_pos hε hc_pos) with ⟨η, hη, ha⟩
      refine ⟨c • η, ?_, fun a ha' ↦ ?_⟩
      · have h1 : ((c • η : D) : H) - c • ξ = c • ((η : H) - ξ) := by simp [smul_sub]
        rw [h1, norm_smul]
        exact (mul_lt_mul_of_pos_left hη hc_pos).trans_eq (mul_div_cancel₀ ε (ne_of_gt hc_pos))
      · have h1 : π a (c • η) - c • f a = c • (π a η - f a) := by
          have hmap : π a (c • η) = c • π a η := (π a).toLinearMap.map_smul c η
          rw [hmap, smul_sub]
        rw [h1, norm_smul]
        exact (mul_lt_mul_of_pos_left (ha a ha') hc_pos).trans_eq
          (mul_div_cancel₀ ε (ne_of_gt hc_pos))

@[simp]
theorem mem_closureDomain_iff [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (ξ : H) :
    ξ ∈ π.closureDomain ↔ π.InClosureDomain ξ := by
  rfl

theorem le_closureDomain [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    D ≤ π.closureDomain := fun ξ hξ ↦
  ⟨fun a ↦ π a ⟨ξ, hξ⟩, fun _ _ hε ↦ ⟨⟨ξ, hξ⟩, by simpa using hε, fun _ _ ↦ by simpa using hε⟩⟩

theorem dense_closureDomain [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    Dense (π.closureDomain : Set H) :=
  π.dense_domain.mono (le_closureDomain π)

private noncomputable def closureFun [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (ξ : π.closureDomain) : A → H :=
  Classical.choose ((mem_closureDomain_iff π (ξ : H)).mp ξ.2)

private theorem closureFun_spec [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (ξ : π.closureDomain) (s : Finset A) {ε : ℝ} (hε : 0 < ε) :
    ∃ η : D, ‖(η : H) - (ξ : H)‖ < ε ∧ ∀ a ∈ s, ‖π a η - closureFun π ξ a‖ < ε :=
  Classical.choose_spec ((mem_closureDomain_iff π (ξ : H)).mp ξ.2) s ε hε

private theorem closureFun_eq_of_spec [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (ξ : π.closureDomain) {f : A → H}
    (hf : ∀ (s : Finset A) (ε : ℝ), 0 < ε →
      ∃ η : D, ‖(η : H) - (ξ : H)‖ < ε ∧ ∀ a ∈ s, ‖π a η - f a‖ < ε) :
    closureFun π ξ = f :=
  closureWitness_unique π (fun s _ hε ↦ closureFun_spec π ξ s hε) hf

private theorem closureFun_inner_D [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (ξ : π.closureDomain) (a : A) (ζ : D) :
    ⟪closureFun π ξ a, (ζ : H)⟫_ℂ = ⟪(ξ : H), (π (star a)) ζ⟫_ℂ :=
  closureWitness_inner π (fun s _ hε ↦ closureFun_spec π ξ s hε) a ζ

private theorem closureFun_add_vec [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (ξ₁ ξ₂ : π.closureDomain) (a : A) :
    closureFun π (ξ₁ + ξ₂) a = closureFun π ξ₁ a + closureFun π ξ₂ a := by
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_eq_zero_on_dense π.dense_domain
  intro ζ
  rw [inner_sub_left, inner_add_left, closureFun_inner_D, closureFun_inner_D, closureFun_inner_D,
    Submodule.coe_add, inner_add_left, sub_self]

private theorem closureFun_smul_vec [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (c : ℂ) (ξ : π.closureDomain) (a : A) :
    closureFun π (c • ξ) a = c • closureFun π ξ a := by
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_eq_zero_on_dense π.dense_domain
  intro ζ
  rw [inner_sub_left, inner_smul_left, closureFun_inner_D, closureFun_inner_D,
    Submodule.coe_smul_of_tower, inner_smul_left, sub_self]

private theorem closureFun_add_alg [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (ξ : π.closureDomain) (a b : A) :
    closureFun π ξ (a + b) = closureFun π ξ a + closureFun π ξ b := by
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_eq_zero_on_dense π.dense_domain
  intro ζ
  rw [inner_sub_left, inner_add_left, closureFun_inner_D, closureFun_inner_D, closureFun_inner_D,
    star_add, π.map_add, LDH.add_apply, inner_add_right, sub_self]

private theorem closureFun_smul_alg [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (ξ : π.closureDomain) (c : ℂ) (a : A) :
    closureFun π ξ (c • a) = c • closureFun π ξ a := by
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_eq_zero_on_dense π.dense_domain
  intro ζ
  rw [inner_sub_left, inner_smul_left, closureFun_inner_D, closureFun_inner_D,
    star_smul, π.map_smul, LDH.smul_apply, inner_smul_right, Complex.star_def, sub_self]

private theorem closureFun_inner [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (a : A) (ξ η : π.closureDomain) :
    ⟪closureFun π ξ a, (η : H)⟫_ℂ = ⟪(ξ : H), closureFun π η (star a)⟫_ℂ := by
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  let M : ℝ := ‖closureFun π ξ a‖ + ‖(ξ : H)‖ + 1
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := δ / M
  rcases closureFun_spec π η {star a} (div_pos hδ hM_pos) with ⟨ζ, hζ, hstar⟩
  have hstar' : ‖π (star a) ζ - closureFun π η (star a)‖ < ε :=
    hstar (star a) (Finset.mem_singleton_self (star a))
  have hsplit : ⟪closureFun π ξ a, (η : H)⟫_ℂ - ⟪(ξ : H), closureFun π η (star a)⟫_ℂ =
      ⟪closureFun π ξ a, (η : H) - (ζ : H)⟫_ℂ +
        ⟪(ξ : H), π (star a) ζ - closureFun π η (star a)⟫_ℂ := by
    rw [inner_sub_right, inner_sub_right, closureFun_inner_D π ξ a ζ]; ring
  rw [hsplit]
  calc
    ‖⟪closureFun π ξ a, (η : H) - (ζ : H)⟫_ℂ +
        ⟪(ξ : H), π (star a) ζ - closureFun π η (star a)⟫_ℂ‖
        ≤ ‖closureFun π ξ a‖ * ‖(η : H) - (ζ : H)‖ +
            ‖(ξ : H)‖ * ‖π (star a) ζ - closureFun π η (star a)‖ :=
          (norm_add_le _ _).trans (add_le_add (norm_inner_le_norm _ _) (norm_inner_le_norm _ _))
    _ = ‖closureFun π ξ a‖ * ‖(ζ : H) - (η : H)‖ +
          ‖(ξ : H)‖ * ‖π (star a) ζ - closureFun π η (star a)‖ := by rw [norm_sub_rev]
    _ ≤ ε * M := by
          have h1 := mul_le_mul_of_nonneg_left (le_of_lt hζ) (norm_nonneg (closureFun π ξ a))
          have h2 := mul_le_mul_of_nonneg_left (le_of_lt hstar') (norm_nonneg (ξ : H))
          have hε : 0 < ε := div_pos hδ hM_pos
          dsimp [M]; nlinarith
    _ = δ := div_mul_cancel₀ δ (ne_of_gt hM_pos)

private theorem closureFun_weakOpMul [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    {a b c : A} (hw : LDH.WeakOpMul (π a) (π b) (π c)) (ξ η : π.closureDomain) :
    ⟪closureFun π ξ c, (η : H)⟫_ℂ = ⟪closureFun π ξ b, closureFun π η (star a)⟫_ℂ := by
  classical
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply le_of_forall_pos_le_add
  intro δ hδ
  rw [zero_add]
  let M : ℝ := ‖closureFun π ξ c‖ + ‖(η : H)‖ + ‖closureFun π ξ b‖ +
    ‖closureFun π η (star a)‖ + 2
  have hM_pos : 0 < M := by positivity
  let ε : ℝ := min 1 (δ / M)
  have hε_pos : 0 < ε := lt_min one_pos (div_pos hδ hM_pos)
  have hε_le1 : ε ≤ 1 := min_le_left _ _
  have hε_le2 : ε ≤ δ / M := min_le_right _ _
  rcases closureFun_spec π ξ {c, b} hε_pos with ⟨ξ', _, hξ'⟩
  rcases closureFun_spec π η {star a} hε_pos with ⟨η', hη', hη'star⟩
  have hc' : ‖π c ξ' - closureFun π ξ c‖ < ε := hξ' c (by simp)
  have hb' : ‖π b ξ' - closureFun π ξ b‖ < ε := hξ' b (by simp)
  have ha' : ‖π (star a) η' - closureFun π η (star a)‖ < ε := hη'star (star a) (by simp)
  have hw' : ⟪π c ξ', (η' : H)⟫_ℂ = ⟪π b ξ', π (star a) η'⟫_ℂ := by
    rw [hw ξ' η', adj_apply_eq_star]
  have hpc_le : ‖π c ξ'‖ ≤ ‖closureFun π ξ c‖ + 1 := by
    have h := norm_add_le (π c ξ' - closureFun π ξ c) (closureFun π ξ c)
    rw [sub_add_cancel] at h
    linarith
  have hpb_le : ‖π b ξ'‖ ≤ ‖closureFun π ξ b‖ + 1 := by
    have h := norm_add_le (π b ξ' - closureFun π ξ b) (closureFun π ξ b)
    rw [sub_add_cancel] at h
    linarith
  have h1 := norm_inner_sub_inner_le (closureFun π ξ c) (η : H) (π c ξ') (η' : H)
  have h2 := norm_inner_sub_inner_le (closureFun π ξ b) (closureFun π η (star a))
    (π b ξ') (π (star a) η')
  rw [norm_sub_rev (closureFun π ξ c), norm_sub_rev (η : H)] at h1
  rw [norm_sub_rev (closureFun π ξ b), norm_sub_rev (closureFun π η (star a))] at h2
  have hsplit : ⟪closureFun π ξ c, (η : H)⟫_ℂ - ⟪closureFun π ξ b, closureFun π η (star a)⟫_ℂ =
      (⟪closureFun π ξ c, (η : H)⟫_ℂ - ⟪π c ξ', (η' : H)⟫_ℂ) -
        (⟪closureFun π ξ b, closureFun π η (star a)⟫_ℂ - ⟪π b ξ', π (star a) η'⟫_ℂ) := by
    rw [hw']; ring
  have htri : ‖⟪closureFun π ξ c, (η : H)⟫_ℂ - ⟪closureFun π ξ b, closureFun π η (star a)⟫_ℂ‖ ≤
      ε * M := by
    rw [hsplit]
    have ht := norm_sub_le (⟪closureFun π ξ c, (η : H)⟫_ℂ - ⟪π c ξ', (η' : H)⟫_ℂ)
      (⟪closureFun π ξ b, closureFun π η (star a)⟫_ℂ - ⟪π b ξ', π (star a) η'⟫_ℂ)
    have hb1 : ‖π c ξ' - closureFun π ξ c‖ * ‖(η : H)‖ ≤ ε * ‖(η : H)‖ :=
      mul_le_mul_of_nonneg_right (le_of_lt hc') (norm_nonneg _)
    have hb2 : ‖π c ξ'‖ * ‖(η' : H) - (η : H)‖ ≤ (‖closureFun π ξ c‖ + 1) * ε :=
      mul_le_mul hpc_le (le_of_lt hη') (norm_nonneg _) (by positivity)
    have hb3 : ‖π b ξ' - closureFun π ξ b‖ * ‖closureFun π η (star a)‖ ≤
        ε * ‖closureFun π η (star a)‖ :=
      mul_le_mul_of_nonneg_right (le_of_lt hb') (norm_nonneg _)
    have hb4 : ‖π b ξ'‖ * ‖π (star a) η' - closureFun π η (star a)‖ ≤
        (‖closureFun π ξ b‖ + 1) * ε :=
      mul_le_mul hpb_le (le_of_lt ha') (norm_nonneg _) (by positivity)
    dsimp [M]; linarith
  exact htri.trans ((mul_le_mul_of_nonneg_right hε_le2 (le_of_lt hM_pos)).trans_eq
    (div_mul_cancel₀ δ (ne_of_gt hM_pos)))

private noncomputable def closureOp [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D)
    (a : A) : π.closureDomain →ₗ[ℂ] H where
  toFun ξ := closureFun π ξ a
  map_add' ξ₁ ξ₂ := closureFun_add_vec π ξ₁ ξ₂ a
  map_smul' c ξ := closureFun_smul_vec π c ξ a

/-- The closure `π̄` of a \*-representation `π` on its closure domain `π.closureDomain`
(`main.tex:409-410`). -/
noncomputable def closureRep [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    StarRepresentation A A₀ π.closureDomain where
  toLinearMap :=
    { toFun := fun a ↦
        { toLinearMap := closureOp π a
          adj := closureOp π (star a)
          inner_apply := fun ξ η ↦ closureFun_inner π a ξ η }
      map_add' := fun a b ↦ by
        ext ξ
        · exact closureFun_add_alg π ξ a b
        · change closureFun π ξ (star (a + b)) = closureFun π ξ (star a) + closureFun π ξ (star b)
          rw [star_add]
          exact closureFun_add_alg π ξ (star a) (star b)
      map_smul' := fun c a ↦ by
        ext ξ
        · exact closureFun_smul_alg π ξ c a
        · change closureFun π ξ (star (c • a)) = star c • closureFun π ξ (star a)
          rw [star_smul]
          exact closureFun_smul_alg π ξ (star c) (star a) }
  dense_domain := dense_closureDomain π
  map_star' a := by
    ext ξ
    · rfl
    · change closureFun π ξ (star (star a)) = closureFun π ξ a
      rw [star_star]
  map_qrmul' a x ξ η := closureFun_weakOpMul π (π.map_qrmul a x) ξ η

@[simp]
theorem closureRep_apply_coe [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) (a : A)
    (ξ : D) :
    π.closureRep a ⟨(ξ : H), le_closureDomain π ξ.2⟩ = π a ξ := by
  change closureFun π ⟨(ξ : H), le_closureDomain π ξ.2⟩ a = π a ξ
  have h := closureFun_eq_of_spec π ⟨(ξ : H), le_closureDomain π ξ.2⟩
    (f := fun b ↦ π b ξ) (fun _ _ hε ↦ ⟨ξ, by simpa using hε, fun _ _ ↦ by simpa using hε⟩)
  exact congrFun h a

theorem isClosed_closureRep [QuasiStarAlgebra A A₀] (π : StarRepresentation A A₀ D) :
    π.closureRep.IsClosed := by
  intro ξ ⟨f, hf⟩
  refine ⟨f, fun s ε hε ↦ ?_⟩
  rcases hf s (ε / 2) (half_pos hε) with ⟨ζ, hζ, hζa⟩
  rcases closureFun_spec π ζ s (half_pos hε) with ⟨η, hη, hηa⟩
  refine ⟨η, ?_, fun a ha ↦ ?_⟩
  · have h1 : (η : H) - ξ = ((η : H) - (ζ : H)) + ((ζ : H) - ξ) := by abel_nf
    rw [h1]
    exact (norm_add_le _ _).trans_lt (by linarith)
  · have h1 : π a η - f a = (π a η - closureFun π ζ a) + (π.closureRep a ζ - f a) := by
      change π a η - f a = (π a η - closureFun π ζ a) + (closureFun π ζ a - f a)
      abel_nf
    rw [h1]
    exact (norm_add_le _ _).trans_lt (by linarith [hηa a ha, hζa a ha])

theorem isUnital_closureRep [UnitalQuasiStarAlgebra A A₀] {π : StarRepresentation A A₀ D}
    (h : π.IsUnital) : π.closureRep.IsUnital := by
  apply LDH.ext_of_dense (dense_closureDomain π)
  intro ξ
  rw [LDH.idOp_apply]
  apply sub_eq_zero.mp
  apply eq_zero_of_inner_eq_zero_on_dense π.dense_domain
  intro ζ
  change ⟪closureFun π ξ (qunit A A₀ : A) - (ξ : H), (ζ : H)⟫_ℂ = 0
  rw [inner_sub_left, closureFun_inner_D, star_coe_qunit]
  have hq : π (qunit A A₀ : A) ζ = (ζ : H) := by rw [h, LDH.idOp_apply]
  rw [hq, sub_self]

theorem isCyclicVector_closureRep [QuasiStarAlgebra A A₀] {π : StarRepresentation A A₀ D}
    {ξ : D} (h : π.IsCyclicVector ξ) :
    π.closureRep.IsCyclicVector ⟨(ξ : H), le_closureDomain π ξ.2⟩ := by
  rw [isCyclicVector_iff] at h ⊢
  simpa only [closureRep_apply_coe] using h

theorem weakOpMul_closureRep [QuasiStarAlgebra A A₀] {π : StarRepresentation A A₀ D}
    {a b c : A} (h : LDH.WeakOpMul (π a) (π b) (π c)) :
    LDH.WeakOpMul (π.closureRep a) (π.closureRep b) (π.closureRep c) :=
  fun ξ η ↦ closureFun_weakOpMul π h ξ η

end StarRepresentation

/-- The closed GNS \*-representation `π_φ := (π°_φ)̄` (`main.tex:401-411`). -/
noncomputable def gnsRep [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    StarRepresentation A A₀ (gnsRepCirc φ hφIA).closureDomain :=
  (gnsRepCirc φ hφIA).closureRep

/-- The cyclic vector `ξ_φ` in the domain of the closed GNS representation `π_φ`. -/
noncomputable def gnsRepCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) : (gnsRepCirc φ hφIA).closureDomain :=
  ⟨(gnsCyclicVec φ hφIA : GNSHilbert φ (IA_subset_QA hφIA)),
    StarRepresentation.le_closureDomain (gnsRepCirc φ hφIA) (gnsCyclicVec φ hφIA).2⟩

theorem gnsRep_apply_gnsMap [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) (a : A) (x : A₀) :
    (gnsRep φ hφIA a)
      ⟨gnsMap φ (IA_subset_QA hφIA) (x : A),
        StarRepresentation.le_closureDomain (gnsRepCirc φ hφIA)
          (gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x)⟩ =
      gnsMap φ (IA_subset_QA hφIA) (qrmul a x) := by
  change (gnsRepCirc φ hφIA).closureRep a
    ⟨((⟨gnsMap φ (IA_subset_QA hφIA) (x : A),
      gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩ :
      gnsDomain φ (IA_subset_QA hφIA)) : GNSHilbert φ (IA_subset_QA hφIA)), _⟩ = _
  rw [StarRepresentation.closureRep_apply_coe, gnsRepCirc_apply]

theorem gnsRep_isClosed [QuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    (gnsRep φ hφIA).IsClosed :=
  StarRepresentation.isClosed_closureRep (gnsRepCirc φ hφIA)

theorem gnsRep_isUnital [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    (gnsRep φ hφIA).IsUnital :=
  StarRepresentation.isUnital_closureRep (gnsRepCirc_isUnital φ hφIA)

theorem isCyclicVector_gnsRepCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    (gnsRep φ hφIA).IsCyclicVector (gnsRepCyclicVec φ hφIA) :=
  StarRepresentation.isCyclicVector_closureRep (isCyclicVector_gnsCyclicVec φ hφIA)

theorem vectorForm_gnsRep_gnsRepCyclicVec [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A)
    (hφIA : φ ∈ IA (A₀ := A₀)) :
    vectorForm (gnsRep φ hφIA) (gnsRepCyclicVec φ hφIA) = φ := by
  ext a b
  rw [vectorForm_apply, gnsRep, gnsRepCyclicVec, StarRepresentation.closureRep_apply_coe,
    StarRepresentation.closureRep_apply_coe, gnsRepCirc_apply_gnsCyclicVec,
    gnsRepCirc_apply_gnsCyclicVec, inner_gnsMap]

/-! ## Section 3: Proposition 2.4 (`idix`) -/

/-- Every vector form `φ_ξ(a, b) = ⟪π(b) ξ, π(a) ξ⟫_ℂ` of a \*-representation belongs to
`𝒬_{A₀}(A)`. -/
theorem vectorForm_mem_QA [QuasiStarAlgebra A A₀] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} (π : StarRepresentation A A₀ D) (ξ : D) :
    vectorForm π ξ ∈ QA (A₀ := A₀) := by
  have hadj : ∀ (c : A) (ζ : D), (π c).adj ζ = π (star c) ζ := fun c ζ ↦
    (congrArg (fun X : LDH D ↦ X ζ) (π.map_star c)).symm
  have hqlmul : ∀ (z : A₀) (b : A) (η ζ : D),
      ⟪π (qlmul z b) η, (ζ : H)⟫_ℂ = ⟪π b η, π (subStar z : A) ζ⟫_ℂ := by
    intro z b η ζ
    calc
      ⟪π (qlmul z b) η, (ζ : H)⟫_ℂ
          = ⟪(η : H), (π (qlmul z b)).adj ζ⟫_ℂ := (π (qlmul z b)).inner_apply η ζ
      _ = ⟪(η : H), π (star (qlmul z b)) ζ⟫_ℂ := by rw [hadj]
      _ = ⟪(η : H), π (qrmul (star b) (subStar z)) ζ⟫_ℂ := by rw [star_qlmul]
      _ = (starRingEnd ℂ) ⟪π (qrmul (star b) (subStar z)) ζ, (η : H)⟫_ℂ :=
            (inner_conj_symm _ _).symm
      _ = (starRingEnd ℂ) ⟪π (subStar z : A) ζ, (π (star b)).adj η⟫_ℂ := by
            rw [π.map_qrmul (star b) (subStar z) ζ η]
      _ = (starRingEnd ℂ) ⟪π (subStar z : A) ζ, π b η⟫_ℂ := by rw [hadj, star_star]
      _ = ⟪π b η, π (subStar z : A) ζ⟫_ℂ := inner_conj_symm _ _
  refine ⟨fun a ↦ ?_, fun a x y ↦ ?_⟩
  · rw [vectorForm_apply, Complex.nonneg_iff]
    exact ⟨inner_self_nonneg (𝕜 := ℂ), (inner_self_im (𝕜 := ℂ) (π a ξ)).symm⟩
  · rw [vectorForm_apply, vectorForm_apply]
    have hkey : ⟪π (qrmul a x) ξ, π (y : A) ξ⟫_ℂ = ⟪π (x : A) ξ, π (qrmul (star a) y) ξ⟫_ℂ := by
      calc
        ⟪π (qrmul a x) ξ, π (y : A) ξ⟫_ℂ
            = ⟪π (qrmul a x) ξ, π (subStar (subStar y) : A) ξ⟫_ℂ := by rw [subStar_subStar]
        _ = ⟪π (qlmul (subStar y) (qrmul a x)) ξ, (ξ : H)⟫_ℂ :=
              (hqlmul (subStar y) (qrmul a x) ξ ξ).symm
        _ = ⟪π (qrmul (qlmul (subStar y) a) x) ξ, (ξ : H)⟫_ℂ := by rw [qlmul_qrmul_assoc]
        _ = ⟪π (x : A) ξ, (π (qlmul (subStar y) a)).adj ξ⟫_ℂ :=
              π.map_qrmul (qlmul (subStar y) a) x ξ ξ
        _ = ⟪π (x : A) ξ, π (star (qlmul (subStar y) a)) ξ⟫_ℂ := by rw [hadj]
        _ = ⟪π (x : A) ξ, π (qrmul (star a) y) ξ⟫_ℂ := by rw [star_qlmul, subStar_subStar]
    have hconj := congrArg (starRingEnd ℂ) hkey
    simpa only [inner_conj_symm] using hconj

/-- The vector form of a \*-representation at a cyclic vector belongs to `ℐ_{A₀}(A)`. -/
theorem vectorForm_mem_IA_of_isCyclicVector [QuasiStarAlgebra A A₀] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    (π : StarRepresentation A A₀ D) {ξ : D} (hξ : π.IsCyclicVector ξ) :
    vectorForm π ξ ∈ IA (A₀ := A₀) := by
  refine ⟨vectorForm_mem_QA π ξ, fun a {ε} hε ↦ ?_⟩
  have hcl : π a ξ ∈ closure (Set.range (fun x : A₀ ↦ π (x : A) ξ)) := hξ (π a ξ)
  rcases Metric.mem_closure_iff.mp hcl ε hε with ⟨_, ⟨x, rfl⟩, hx⟩
  refine ⟨x, ?_⟩
  have hnorm : Real.sqrt (vectorForm π ξ (a - (x : A)) (a - (x : A))).re =
      dist (π a ξ) (π (x : A) ξ) := by
    rw [vectorForm_apply, dist_eq_norm, π.map_sub, LDH.sub_apply,
      norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    rfl
  rwa [hnorm]

/-- Proposition 2.4 (`idix`, `main.tex:394-407`): For a unital quasi \*-algebra `(A, A₀)` and a
sesquilinear form `φ` on `A × A`, `φ ∈ ℐ_{A₀}(A)` if and only if `φ` is represented as the vector
form of a unital, closed, cyclic \*-representation on a Hilbert space. -/
theorem prop_2_4_idix [UnitalQuasiStarAlgebra A A₀] (φ : SesquilinearForm A) :
    φ ∈ IA (A₀ := A₀) ↔
      ∃ (H : Type u) (_ : NormedAddCommGroup H) (_ : InnerProductSpace ℂ H) (_ : CompleteSpace H)
        (D : Submodule ℂ H) (π : StarRepresentation A A₀ D) (ξ : D),
        π.IsUnital ∧ π.IsClosed ∧ π.IsCyclicVector ξ ∧
          ∀ a b : A, φ a b = ⟪(π b) ξ, (π a) ξ⟫_ℂ := by
  constructor
  · intro hφIA
    refine ⟨GNSHilbert φ (IA_subset_QA hφIA), inferInstance, inferInstance, inferInstance,
      (gnsRepCirc φ hφIA).closureDomain, gnsRep φ hφIA, gnsRepCyclicVec φ hφIA,
      gnsRep_isUnital φ hφIA, gnsRep_isClosed φ hφIA, isCyclicVector_gnsRepCyclicVec φ hφIA,
      fun a b ↦ ?_⟩
    have h := congrArg (fun ψ : SesquilinearForm A ↦ ψ a b)
      (vectorForm_gnsRep_gnsRepCyclicVec φ hφIA)
    simpa [vectorForm_apply] using h.symm
  · rintro ⟨H, _, _, _, D, π, ξ, _, _, hCyclic, hφ⟩
    have heq : φ = vectorForm π ξ := by
      ext a b
      rw [vectorForm_apply]
      exact hφ a b
    rw [heq]
    exact vectorForm_mem_IA_of_isCyclicVector π hCyclic

/-! ## Section 4: Section 4 GNS and Representation Theorems -/

namespace LDH

variable {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}

/-- Positivity of an operator `X ∈ ℒ†(D, H)`: `⟪ξ, X ξ⟫_ℂ ≥ 0` for all `ξ ∈ D`
(`main.tex:664-669`). -/
@[expose]
def IsPositive (X : LDH D) : Prop :=
  ∀ ξ : D, 0 ≤ ⟪(ξ : H), X ξ⟫_ℂ

theorem isPositive_iff {X : LDH D} :
    X.IsPositive ↔ ∀ ξ : D, 0 ≤ ⟪(ξ : H), X ξ⟫_ℂ :=
  Iff.rfl

/-- Extended-real operator norm `sup {‖X ξ‖ : ξ ∈ D, ‖ξ‖ ≤ 1}` in `[0, ∞]` (`main.tex:547`). -/
noncomputable def domainOpLambda (X : LDH D) : ℝ≥0∞ :=
  ⨆ (ξ : D) (_ : ‖(ξ : H)‖ ≤ 1), ENNReal.ofReal ‖X ξ‖

theorem domainOpLambda_def (X : LDH D) :
    domainOpLambda X = ⨆ (ξ : D) (_ : ‖(ξ : H)‖ ≤ 1), ENNReal.ofReal ‖X ξ‖ := by rfl

end LDH

/-- Any operator norm bound for `π(a)` on `D` extends with the same constant to the closure
`π.closureRep(a)` on `π.closureDomain`. -/
theorem norm_closureRep_le_of_bound [QuasiStarAlgebra A A₀] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} {π : StarRepresentation A A₀ D} {a : A}
    {C : ℝ} (hC : 0 ≤ C) (h : ∀ η : D, ‖π a η‖ ≤ C * ‖(η : H)‖)
    (ξ : π.closureDomain) :
    ‖π.closureRep a ξ‖ ≤ C * ‖(ξ : H)‖ := by
  apply le_of_forall_pos_le_add
  intro δ hδ
  let ε : ℝ := δ / (C + 1)
  have hε_pos : 0 < ε := div_pos hδ (by positivity)
  rcases StarRepresentation.closureFun_spec π ξ {a} hε_pos with ⟨η, hη, ha⟩
  have ha' : ‖π a η - π.closureRep a ξ‖ < ε := ha a (Finset.mem_singleton_self a)
  have hη_le : ‖(η : H)‖ ≤ ‖(ξ : H)‖ + ε := by
    have ht := norm_add_le ((η : H) - (ξ : H)) (ξ : H)
    rw [sub_add_cancel] at ht
    linarith
  have ht := norm_add_le (π.closureRep a ξ - π a η) (π a η)
  rw [sub_add_cancel, norm_sub_rev] at ht
  have hCη := mul_le_mul_of_nonneg_left hη_le hC
  have hεC : ε * (C + 1) = δ := div_mul_cancel₀ δ (by positivity)
  have hπ := h η
  nlinarith

theorem isBoundedOnDomain_closureRep_iff [QuasiStarAlgebra A A₀] {H : Type v}
    [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    (π : StarRepresentation A A₀ D) (a : A) :
    LDH.IsBoundedOnDomain (π.closureRep a) ↔ LDH.IsBoundedOnDomain (π a) := by
  constructor
  · rintro ⟨C, hC, h⟩
    refine ⟨C, hC, fun η ↦ ?_⟩
    simpa [StarRepresentation.closureRep_apply_coe] using
      h ⟨(η : H), StarRepresentation.le_closureDomain π η.2⟩
  · rintro ⟨C, hC, h⟩
    exact ⟨C, hC, norm_closureRep_le_of_bound hC h⟩

theorem domainOpNorm_closureRep_eq [QuasiStarAlgebra A A₀] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} {π : StarRepresentation A A₀ D} {a : A}
    (ha : LDH.IsBoundedOnDomain (π a)) :
    LDH.domainOpNorm (π.closureRep a) = LDH.domainOpNorm (π a) := by
  have ha_cl : LDH.IsBoundedOnDomain (π.closureRep a) :=
    (isBoundedOnDomain_closureRep_iff π a).mpr ha
  apply le_antisymm
  · apply LDH.domainOpNorm_le_of_bound (LDH.domainOpNorm_nonneg (π a))
    exact norm_closureRep_le_of_bound (LDH.domainOpNorm_nonneg (π a))
      (fun η ↦ LDH.norm_apply_le_domainOpNorm ha η)
  · apply LDH.domainOpNorm_le_of_bound (LDH.domainOpNorm_nonneg (π.closureRep a))
    intro η
    simpa [StarRepresentation.closureRep_apply_coe] using
      LDH.norm_apply_le_domainOpNorm ha_cl ⟨(η : H), StarRepresentation.le_closureDomain π η.2⟩

theorem domainOpLambda_closureRep_eq [QuasiStarAlgebra A A₀] {H : Type v} [NormedAddCommGroup H]
    [InnerProductSpace ℂ H] {D : Submodule ℂ H} (π : StarRepresentation A A₀ D) (a : A) :
    LDH.domainOpLambda (π.closureRep a) = LDH.domainOpLambda (π a) := by
  refine le_antisymm ?_ ?_
  · by_cases htop : LDH.domainOpLambda (π a) = ⊤
    · simp [htop]
    · let g : ℝ≥0 := (LDH.domainOpLambda (π a)).toNNReal
      have hg : (g : ℝ≥0∞) = LDH.domainOpLambda (π a) := ENNReal.coe_toNNReal htop
      have hbound : ∀ η : D, ‖π a η‖ ≤ (g : ℝ) * ‖(η : H)‖ := by
        intro η
        by_cases h0 : (η : H) = 0
        · simp [show η = 0 from Subtype.ext h0]
        · have ht : 0 < ‖(η : H)‖ := norm_pos_iff.mpr h0
          let η₁ : D := ((‖(η : H)‖⁻¹ : ℝ) : ℂ) • η
          have hη₁ : ‖(η₁ : H)‖ ≤ 1 := by simp [η₁, norm_smul, ht.ne']
          have hle : ‖π a η₁‖ ≤ (g : ℝ) := ENNReal.ofReal_le_coe.mp
            (by rw [hg, LDH.domainOpLambda_def]; exact le_iSup₂_of_le η₁ hη₁ le_rfl)
          have h1 : π a η = ((‖(η : H)‖ : ℝ) : ℂ) • π a η₁ := by
            rw [← map_smul]; congr 1
            rw [smul_smul, ← Complex.ofReal_mul, mul_inv_cancel₀ ht.ne',
              Complex.ofReal_one, one_smul]
          rw [h1, norm_smul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (norm_nonneg _), mul_comm]
          exact mul_le_mul_of_nonneg_right hle (norm_nonneg _)
      rw [LDH.domainOpLambda_def]
      refine iSup₂_le fun ξ hξ ↦ (ENNReal.ofReal_le_coe.mpr ?_).trans_eq hg
      exact (norm_closureRep_le_of_bound g.2 hbound ξ).trans
        ((mul_le_mul_of_nonneg_left hξ g.2).trans_eq (mul_one _))
  · rw [LDH.domainOpLambda_def, LDH.domainOpLambda_def]
    refine iSup₂_le fun η hη ↦ ?_
    rw [← StarRepresentation.closureRep_apply_coe π a η]
    exact le_iSup₂_of_le (⟨(η : H), StarRepresentation.le_closureDomain π η.2⟩ : π.closureDomain)
      hη le_rfl

/-- Remark 4.15 (`rem_414`, `main.tex:701-703`, unclosed version): For `ℳ ⊆ ℐ_{A₀}(A)`,
`a ∈ A^ℳ_b`, and `φ ∈ ℳ`, `π°_φ(a)` is bounded on `λ_φ(A₀)` with `‖π°_φ(a)‖ ≤ ‖a‖^ℳ_b`. -/
theorem isBoundedOnDomain_gnsRepCirc_of_isMBounded [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A}
    (ha : a ∈ bdds (A₀ := A₀) M) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    LDH.IsBoundedOnDomain (gnsRepCirc φ (hM hφ) a) ∧
      LDH.domainOpNorm (gnsRepCirc φ (hM hφ) a) ≤ mBoundNorm (A₀ := A₀) M a := by
  have hbound : ∀ ξ : gnsDomain φ (IA_subset_QA (hM hφ)),
      ‖gnsRepCirc φ (hM hφ) a ξ‖ ≤
        mBoundNorm (A₀ := A₀) M a * ‖(ξ : GNSHilbert φ (IA_subset_QA (hM hφ)))‖ := by
    intro ξ
    rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
    rw [gnsRepCirc_apply, norm_gnsMap, norm_gnsMap]
    exact sqrt_form_qrmul_self_le_mBoundNorm hM ha hφ x
  exact ⟨⟨mBoundNorm (A₀ := A₀) M a, mBoundNorm_nonneg M a, hbound⟩,
    LDH.domainOpNorm_le_of_bound (mBoundNorm_nonneg M a) hbound⟩

/-- Remark 4.15 (`rem_414`, `main.tex:701-703`): For `ℳ ⊆ ℐ_{A₀}(A)`, `a ∈ A^ℳ_b`, and `φ ∈ ℳ`,
`π_φ(a)` is bounded on its domain with `‖π_φ(a)‖ ≤ ‖a‖^ℳ_b`. -/
theorem isBoundedOnDomain_gnsRep_of_isMBounded [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A}
    (ha : a ∈ bdds (A₀ := A₀) M) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    LDH.IsBoundedOnDomain (gnsRep φ (hM hφ) a) ∧
      LDH.domainOpNorm (gnsRep φ (hM hφ) a) ≤ mBoundNorm (A₀ := A₀) M a := by
  rcases isBoundedOnDomain_gnsRepCirc_of_isMBounded hM ha hφ with ⟨hb, hn⟩
  exact ⟨(isBoundedOnDomain_closureRep_iff (gnsRepCirc φ (hM hφ)) a).mpr hb,
    (domainOpNorm_closureRep_eq (A₀ := A₀) hb).symm ▸ hn⟩

/-- Remark 4.2 (`main.tex:547`): For `ℳ ⊆ ℐ_{A₀}(A)`, `a ∈ A^ℳ_b`, and `φ ∈ ℳ`,
`‖π°_φ(a)‖ = ‖π_φ(a)‖`. -/
theorem domainOpNorm_gnsRepCirc_eq_domainOpNorm_gnsRep [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A}
    (ha : a ∈ bdds (A₀ := A₀) M) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    LDH.domainOpNorm (gnsRepCirc φ (hM hφ) a) = LDH.domainOpNorm (gnsRep φ (hM hφ) a) :=
  (domainOpNorm_closureRep_eq (A₀ := A₀)
    (isBoundedOnDomain_gnsRepCirc_of_isMBounded hM ha hφ).1).symm

/-- Remark 4.2 (`equalities`, `main.tex:547`, unclosed version): For `ℳ ⊆ ℐ_{A₀}(A)` and an
`ℳ`-bounded element `a ∈ A`, `‖a‖^ℳ_b = sup {‖π°_φ(a)‖ : φ ∈ ℳ}`. -/
theorem mBoundNorm_eq_sSup_gnsRepCirc [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    mBoundNorm (A₀ := A₀) M a =
      sSup {r : ℝ | ∃ (φ : SesquilinearForm A) (hφ : φ ∈ M),
        r = LDH.domainOpNorm (gnsRepCirc φ (hM hφ) a)} := by
  let S : Set ℝ := {r : ℝ | ∃ (φ : SesquilinearForm A) (hφ : φ ∈ M),
    r = LDH.domainOpNorm (gnsRepCirc φ (hM hφ) a)}
  change mBoundNorm (A₀ := A₀) M a = sSup S
  have hS_bdd : BddAbove S := ⟨mBoundNorm (A₀ := A₀) M a, by
    rintro r ⟨φ, hφ, rfl⟩; exact (isBoundedOnDomain_gnsRepCirc_of_isMBounded hM ha hφ).2⟩
  have hS_nonneg : 0 ≤ sSup S :=
    Real.sSup_nonneg fun r ⟨_, _, hr⟩ ↦ hr ▸ LDH.domainOpNorm_nonneg _
  refine le_antisymm (mBoundNorm_le_of_bound hS_nonneg fun φ hφ x y ↦ ?_) ?_
  · have hbdd := (isBoundedOnDomain_gnsRepCirc_of_isMBounded hM ha hφ).1
    have hle_sup := le_csSup hS_bdd ⟨φ, hφ, rfl⟩
    let ξ : gnsDomain φ (IA_subset_QA (hM hφ)) :=
      ⟨gnsMap φ (IA_subset_QA (hM hφ)) (x : A),
        gnsMap_mem_gnsDomain φ (IA_subset_QA (hM hφ)) x⟩
    have h2 : ‖gnsRepCirc φ (hM hφ) a ξ‖ ≤ sSup S * Real.sqrt (φ (x : A) (x : A)).re := by
      have hop := (LDH.norm_apply_le_domainOpNorm hbdd ξ).trans
        (mul_le_mul_of_nonneg_right hle_sup (norm_nonneg _))
      rwa [norm_gnsMap] at hop
    rw [show ‖φ (qrmul a x) (y : A)‖ =
        ‖⟪gnsMap φ (IA_subset_QA (hM hφ)) (y : A), gnsRepCirc φ (hM hφ) a ξ⟫_ℂ‖ by
      rw [gnsRepCirc_apply, inner_gnsMap]]
    refine (norm_inner_le_norm _ _).trans ?_
    rw [norm_gnsMap]
    exact (mul_le_mul_of_nonneg_left h2 (Real.sqrt_nonneg _)).trans_eq (by ring)
  · by_cases hS_emp : S = ∅
    · rw [hS_emp, Real.sSup_empty]; exact mBoundNorm_nonneg M a
    · refine csSup_le (Set.nonempty_iff_ne_empty.mpr hS_emp) ?_
      rintro r ⟨φ, hφ, rfl⟩; exact (isBoundedOnDomain_gnsRepCirc_of_isMBounded hM ha hφ).2

/-- Remark 4.2 (`equalities`, `main.tex:547`): For `ℳ ⊆ ℐ_{A₀}(A)` and an `ℳ`-bounded element
`a ∈ A`, `‖a‖^ℳ_b = sup {‖π_φ(a)‖ : φ ∈ ℳ}`. -/
theorem mBoundNorm_eq_sSup_gnsRep [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : IsMBounded (A₀ := A₀) M a) :
    mBoundNorm (A₀ := A₀) M a =
      sSup {r : ℝ | ∃ (φ : SesquilinearForm A) (hφ : φ ∈ M),
        r = LDH.domainOpNorm (gnsRep φ (hM hφ) a)} := by
  rw [mBoundNorm_eq_sSup_gnsRepCirc hM ha]
  congr 1; ext r; simp only [Set.mem_ofPred_eq]
  refine exists_congr fun φ ↦ exists_congr fun hφ ↦ ?_
  rw [domainOpNorm_gnsRepCirc_eq_domainOpNorm_gnsRep hM ha hφ]

/-- Remark 4.2 (`equalities`, `main.tex:547`, unclosed version): For `ℳ ⊆ ℐ_{A₀}(A)` and any
`a ∈ A`, `Λ_a = sup_{φ ∈ ℳ} ‖π°_φ(a)‖` in `[0, ∞]`. -/
theorem mBoundLambda_eq_iSup_gnsRepCirc [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ : SesquilinearForm A) (hφ : φ ∈ M), LDH.domainOpLambda (gnsRepCirc φ (hM hφ) a) := by
  rw [mBoundLambda_eq_iSup_sqrt hM a]
  refine iSup_congr fun φ ↦ iSup_congr fun hφ ↦ ?_
  rw [LDH.domainOpLambda_def]
  refine le_antisymm (iSup₂_le fun x hx ↦ ?_) (iSup₂_le fun ξ hξ ↦ ?_)
  · rw [← norm_gnsMap φ (IA_subset_QA (hM hφ)) (qrmul a x), ← gnsRepCirc_apply φ (hM hφ) a x]
    exact le_iSup₂_of_le (⟨gnsMap φ (IA_subset_QA (hM hφ)) (x : A),
      gnsMap_mem_gnsDomain φ (IA_subset_QA (hM hφ)) x⟩ :
        gnsDomain φ (IA_subset_QA (hM hφ))) (by rw [norm_gnsMap, Real.sqrt_le_one]; exact hx)
      le_rfl
  · rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
    rw [norm_gnsMap, Real.sqrt_le_one] at hξ
    rw [gnsRepCirc_apply, norm_gnsMap]
    exact le_iSup₂_of_le x hξ le_rfl

/-- Remark 4.2 (`equalities`, `main.tex:547`): For `ℳ ⊆ ℐ_{A₀}(A)` and any `a ∈ A`,
`Λ_a = sup_{φ ∈ ℳ} ‖π_φ(a)‖` in `[0, ∞]`. -/
theorem mBoundLambda_eq_iSup_gnsRep [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) (a : A) :
    mBoundLambda (A₀ := A₀) M a =
      ⨆ (φ : SesquilinearForm A) (hφ : φ ∈ M), LDH.domainOpLambda (gnsRep φ (hM hφ) a) := by
  rw [mBoundLambda_eq_iSup_gnsRepCirc hM a]
  exact iSup_congr fun φ ↦ iSup_congr fun hφ ↦
    (domainOpLambda_closureRep_eq (A₀ := A₀) (gnsRepCirc φ (hM hφ)) a).symm

/-- Helper for Proposition 4.4: `IsWeakMul M a b c` implies weak operator multiplication for every
unclosed GNS representation `π°_φ` (`φ ∈ ℳ`). -/
theorem weakOpMul_gnsRepCirc_of_isWeakMul [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a b c : A}
    (hc : IsWeakMul (A₀ := A₀) M a b c) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    LDH.WeakOpMul (gnsRepCirc φ (hM hφ) a) (gnsRepCirc φ (hM hφ) b) (gnsRepCirc φ (hM hφ) c) := by
  intro ξ η
  rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
  rcases gnsDomain_eq_mk η with ⟨y, rfl⟩
  have hadj : (gnsRepCirc φ (hM hφ) a).adj
      ⟨gnsMap φ (IA_subset_QA (hM hφ)) (y : A),
        gnsMap_mem_gnsDomain φ (IA_subset_QA (hM hφ)) y⟩ =
      gnsMap φ (IA_subset_QA (hM hφ)) (qrmul (star a) y) := by
    have h := congrArg (fun X : LDH (gnsDomain φ (IA_subset_QA (hM hφ))) ↦
      X ⟨gnsMap φ (IA_subset_QA (hM hφ)) (y : A),
        gnsMap_mem_gnsDomain φ (IA_subset_QA (hM hφ)) y⟩)
      ((gnsRepCirc φ (hM hφ)).map_star a)
    rw [LDH.star_apply, gnsRepCirc_apply] at h
    exact h.symm
  rw [gnsRepCirc_apply, gnsRepCirc_apply, hadj, inner_gnsMap, inner_gnsMap,
    QA_conj_symm (IA_subset_QA (hM hφ)) (qrmul c x) (y : A),
    QA_conj_symm (IA_subset_QA (hM hφ)) (qrmul b x) (qrmul (star a) y), hc φ hφ x y]

/-- Proposition 4.4 (`prop_23`, `main.tex:572-573`): If `ℳ ⊆ ℐ_{A₀}(A)`, `a, b ∈ A^ℳ_b`,
`c = a ◇ b`, and `φ ∈ ℳ`, then both `π°_φ` and `π_φ` preserve the weak product:
`π°_φ(a) □ π°_φ(b) = π°_φ(c)` and `π_φ(a) □ π_φ(b) = π_φ(c)`. -/
theorem prop_4_4_weakOpMul_gnsRep [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a b c : A}
    (_ha : a ∈ bdds (A₀ := A₀) M) (_hb : b ∈ bdds (A₀ := A₀) M)
    (hc : IsWeakMul (A₀ := A₀) M a b c) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    LDH.WeakOpMul (gnsRepCirc φ (hM hφ) a) (gnsRepCirc φ (hM hφ) b) (gnsRepCirc φ (hM hφ) c) ∧
      LDH.WeakOpMul (gnsRep φ (hM hφ) a) (gnsRep φ (hM hφ) b) (gnsRep φ (hM hφ) c) := by
  have hcirc := weakOpMul_gnsRepCirc_of_isWeakMul hM hc hφ
  exact ⟨hcirc, StarRepresentation.weakOpMul_closureRep hcirc⟩

/-- Equivalence between `IsWeakMul M a b c` and weak operator multiplication in all closed GNS
representations `π_φ` (`φ ∈ ℳ`). -/
theorem isWeakMul_iff_forall_gnsRep [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a b c : A} :
    IsWeakMul (A₀ := A₀) M a b c ↔
      ∀ (φ : SesquilinearForm A) (hφ : φ ∈ M),
        LDH.WeakOpMul (gnsRep φ (hM hφ) a) (gnsRep φ (hM hφ) b) (gnsRep φ (hM hφ) c) := by
  constructor
  · intro hc φ hφ
    exact StarRepresentation.weakOpMul_closureRep (weakOpMul_gnsRepCirc_of_isWeakMul hM hc hφ)
  · intro h φ hφ x y
    let ξ : (gnsRepCirc φ (hM hφ)).closureDomain :=
      ⟨gnsMap φ (IA_subset_QA (hM hφ)) (x : A), StarRepresentation.le_closureDomain _
        (gnsMap_mem_gnsDomain φ (IA_subset_QA (hM hφ)) x)⟩
    let η : (gnsRepCirc φ (hM hφ)).closureDomain :=
      ⟨gnsMap φ (IA_subset_QA (hM hφ)) (y : A), StarRepresentation.le_closureDomain _
        (gnsMap_mem_gnsDomain φ (IA_subset_QA (hM hφ)) y)⟩
    have hw := h φ hφ ξ η
    have hadj : (gnsRep φ (hM hφ) a).adj η =
        gnsMap φ (IA_subset_QA (hM hφ)) (qrmul (star a) y) := by
      have hstar := congrArg (fun X : LDH _ ↦ X η) ((gnsRep φ (hM hφ)).map_star a)
      rw [LDH.star_apply, gnsRep_apply_gnsMap] at hstar; exact hstar.symm
    dsimp only [ξ] at hw
    rw [gnsRep_apply_gnsMap, gnsRep_apply_gnsMap, hadj] at hw
    dsimp only [η] at hw
    rw [inner_gnsMap, inner_gnsMap] at hw
    have hconj := congrArg star hw
    rw [← QA_conj_symm (IA_subset_QA (hM hφ)) (y : A) (qrmul c x),
      ← QA_conj_symm (IA_subset_QA (hM hφ)) (qrmul (star a) y) (qrmul b x)] at hconj
    exact hconj.symm

/-- Condition `(C)` equivalence (`main.tex:706-707`): For `ℳ ⊆ ℐ_{A₀}(A)`, `ConditionC M` holds if
and only if for all `a, b ∈ A^ℳ_b` there exists a unique `c ∈ A` such that
`π_φ(a) □ π_φ(b) = π_φ(c)` for every `φ ∈ ℳ`. -/
theorem conditionC_iff_gnsRep [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) :
    ConditionC (A₀ := A₀) M ↔
      ∀ a ∈ bdds (A₀ := A₀) M, ∀ b ∈ bdds (A₀ := A₀) M,
        ∃! c : A, ∀ (φ : SesquilinearForm A) (hφ : φ ∈ M),
          LDH.WeakOpMul (gnsRep φ (hM hφ) a) (gnsRep φ (hM hφ) b) (gnsRep φ (hM hφ) c) := by
  rw [conditionC_iff]
  refine forall₂_congr fun a _ ↦ forall₂_congr fun b _ ↦ existsUnique_congr fun c ↦ ?_
  exact isWeakMul_iff_forall_gnsRep hM

/-- Remark 4.11 (`main.tex:658-659`): If `ℳ ⊆ ℐ_{A₀}(A)` is balanced and `φ ∈ ℳ`, then the
unclosed GNS representation `π°_φ` is `ℳ`-regular. -/
theorem isMRegular_gnsRepCirc [QuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsBalanced (A₀ := A₀) M) {φ : SesquilinearForm A} (hφ : φ ∈ M) :
    IsMRegular (A₀ := A₀) M (gnsRepCirc φ (hM.1 hφ)) := by
  have hφIA : φ ∈ IA (A₀ := A₀) := hM.1 hφ
  intro ξ; rcases gnsDomain_eq_mk ξ with ⟨x, rfl⟩
  have heq : vectorForm (gnsRepCirc φ hφIA)
      ⟨gnsMap φ (IA_subset_QA hφIA) (x : A), gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩ =
      shiftForm φ x := by
    ext a b
    rw [vectorForm_apply, gnsRepCirc_apply, gnsRepCirc_apply, inner_gnsMap, shiftForm_apply]
  change vectorForm (gnsRepCirc φ hφIA) _ ∈ M
  rw [heq]; exact hM.2 φ hφ x

/-- Remark 4.13 (`main.tex:671-673`): For `ℳ ⊆ ℐ_{A₀}(A)`, if `π_φ(a) ≥ 0` for every `φ ∈ ℳ`,
then `a ∈ 𝒦_ℳ`. -/
theorem mem_KI_of_forall_gnsRep_isPositive [QuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} (hM : M ⊆ IA (A₀ := A₀)) {a : A}
    (hpos : ∀ (φ : SesquilinearForm A) (hφ : φ ∈ M), LDH.IsPositive (gnsRep φ (hM hφ) a)) :
    a ∈ KI (A₀ := A₀) M := by
  intro φ hφ x
  have h := hpos φ hφ ⟨gnsMap φ (IA_subset_QA (hM hφ)) (x : A),
    StarRepresentation.le_closureDomain _ (gnsMap_mem_gnsDomain φ (IA_subset_QA (hM hφ)) x)⟩
  simpa [gnsRep_apply_gnsMap, inner_gnsMap] using h

/-- Proposition 4.12, forward direction (`prop: positive elem`, `main.tex:662-667`): In a unital
quasi \*-algebra `(A, A₀)`, if `π(a) ≥ 0` for every unital \*-representation `π`, then
`a ∈ 𝒦_ℐ`. -/
theorem mem_KII_of_forall_starRep_isPositive [UnitalQuasiStarAlgebra A A₀] {a : A}
    (hpos : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
      π.IsUnital → LDH.IsPositive (π a)) :
    a ∈ KII (A₀ := A₀) := by
  apply mem_KI_of_forall_gnsRep_isPositive (M := IA (A₀ := A₀)) subset_rfl
  intro φ hφ
  exact hpos (GNSHilbert φ (IA_subset_QA hφ)) (gnsRepCirc φ hφ).closureDomain (gnsRep φ hφ)
    (gnsRep_isUnital φ hφ)

/-- Proposition 4.12, converse direction (`prop: positive elem`, `main.tex:665-669`): In a unital
quasi \*-algebra `(A, A₀)`, if `a ∈ 𝒦_ℳ`, then `π(a) ≥ 0` for every unital `ℳ`-regular
\*-representation `π`. -/
theorem isPositive_of_mem_KI_of_isMRegular [UnitalQuasiStarAlgebra A A₀]
    {M : Set (SesquilinearForm A)} {a : A} (ha : a ∈ KI (A₀ := A₀) M)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {π : StarRepresentation A A₀ D} (hUnital : π.IsUnital) (hReg : IsMRegular (A₀ := A₀) M π) :
    LDH.IsPositive (π a) := by
  intro ξ
  have h := ha (vectorForm π ξ) (hReg ξ) (qunit A A₀)
  rw [qrmul_qunit, vectorForm_apply, hUnital, LDH.idOp_apply] at h
  exact h

/-- Proposition 4.14(i) (`bounddn of operators`, `main.tex:678-694`): In a unital quasi
\*-algebra `(A, A₀)` with `ℳ ⊆ ℐ_{A₀}(A)`, if `a ∈ A^ℳ_b`, then for every unital `ℳ`-regular
\*-representation `π`, `π(a)` is bounded on `D_π` with `‖π(a)‖ ≤ ‖a‖^ℳ_b`. -/
theorem prop_4_14_i [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : M ⊆ IA (A₀ := A₀)) {a : A} (ha : a ∈ bdds (A₀ := A₀) M)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H] {D : Submodule ℂ H}
    {π : StarRepresentation A A₀ D} (hUnital : π.IsUnital) (hReg : IsMRegular (A₀ := A₀) M π) :
    LDH.IsBoundedOnDomain (π a) ∧ LDH.domainOpNorm (π a) ≤ mBoundNorm (A₀ := A₀) M a := by
  have hbound : ∀ ξ : D, ‖π a ξ‖ ≤ mBoundNorm (A₀ := A₀) M a * ‖(ξ : H)‖ := by
    intro ξ
    have h := sqrt_form_qrmul_self_le_mBoundNorm hM ha (hReg ξ) (qunit A A₀)
    rw [qrmul_qunit, vectorForm_apply, vectorForm_apply, hUnital, LDH.idOp_apply] at h
    rw [norm_eq_sqrt_re_inner (𝕜 := ℂ), norm_eq_sqrt_re_inner (𝕜 := ℂ)]
    exact h
  exact ⟨⟨mBoundNorm (A₀ := A₀) M a, mBoundNorm_nonneg M a, hbound⟩,
    LDH.domainOpNorm_le_of_bound (mBoundNorm_nonneg M a) hbound⟩

/-- Proposition 4.14(ii) (`bounddn of operators`, `main.tex:684-697`): In a unital quasi
\*-algebra `(A, A₀)` with balanced `ℳ ⊆ ℐ_{A₀}(A)`, if there exists `γ ≥ 0` such that every unital
`ℳ`-regular \*-representation `π` satisfies `‖π(a)‖ ≤ γ`, then `a ∈ A^ℳ_b` and `‖a‖^ℳ_b ≤ γ`. -/
theorem prop_4_14_ii [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsBalanced (A₀ := A₀) M) {a : A} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ (H : Type u) [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
      (D : Submodule ℂ H) (π : StarRepresentation A A₀ D),
      π.IsUnital → IsMRegular (A₀ := A₀) M π →
        LDH.IsBoundedOnDomain (π a) ∧ LDH.domainOpNorm (π a) ≤ γ) :
    a ∈ bdds (A₀ := A₀) M ∧ mBoundNorm (A₀ := A₀) M a ≤ γ := by
  have hbound : ∀ φ ∈ M, ∀ x y : A₀,
      ‖φ (qrmul a x) (y : A)‖ ≤ γ * Real.sqrt (φ (x : A) (x : A)).re *
        Real.sqrt (φ (y : A) (y : A)).re := by
    intro φ hφ x y
    have hφIA : φ ∈ IA (A₀ := A₀) := hM.1 hφ
    rcases h (GNSHilbert φ (IA_subset_QA hφIA)) (gnsDomain φ (IA_subset_QA hφIA))
      (gnsRepCirc φ hφIA) (gnsRepCirc_isUnital φ hφIA)
      (isMRegular_gnsRepCirc hM hφ) with ⟨hbdd, hnorm⟩
    have hax : Real.sqrt (φ (qrmul a x) (qrmul a x)).re ≤
        γ * Real.sqrt (φ (x : A) (x : A)).re := by
      have hstep := LDH.norm_apply_le_domainOpNorm hbdd
        ⟨gnsMap φ (IA_subset_QA hφIA) (x : A), gnsMap_mem_gnsDomain φ (IA_subset_QA hφIA) x⟩
      rw [gnsRepCirc_apply, norm_gnsMap, norm_gnsMap] at hstep
      exact hstep.trans (mul_le_mul_of_nonneg_right hnorm (Real.sqrt_nonneg _))
    exact (QA_cauchy_schwarz (IA_subset_QA hφIA) (qrmul a x) (y : A)).trans
      (mul_le_mul_of_nonneg_right hax (Real.sqrt_nonneg _))
  refine ⟨⟨γ + 1, by linarith, fun φ hφ x y ↦ ?_⟩, mBoundNorm_le_of_bound hγ hbound⟩
  have hnonneg : 0 ≤ Real.sqrt (φ (x : A) (x : A)).re * Real.sqrt (φ (y : A) (y : A)).re :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  have hb := hbound φ hφ x y
  nlinarith

/-- Proposition 4.17 (`main.tex:726-732`): In a unital quasi \*-algebra `(A, A₀)` with balanced
`ℳ ⊆ ℐ_{A₀}(A)`, the algebraic \*-radical `R^ℳ(A)` equals `{a ∈ A | ∀ φ ∈ ℳ, φ(a, a) = 0}`. -/
theorem radicalM_eq [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsBalanced (A₀ := A₀) M) :
    radicalM (A₀ := A₀) M = {a : A | ∀ φ ∈ M, φ a a = 0} := by
  ext a
  rw [mem_radicalM_iff, Set.mem_ofPred_eq]
  constructor
  · intro ha φ hφ
    have hφIA : φ ∈ IA (A₀ := A₀) := hM.1 hφ
    have h0 := ha (GNSHilbert φ (IA_subset_QA hφIA)) (gnsDomain φ (IA_subset_QA hφIA))
      (gnsRepCirc φ hφIA) (gnsRepCirc_isUnital φ hφIA) (isMRegular_gnsRepCirc hM hφ)
    have hmap : gnsMap φ (IA_subset_QA hφIA) a = 0 := by
      have happ := congrArg (fun X : LDH (gnsDomain φ (IA_subset_QA hφIA)) ↦
        X (gnsCyclicVec φ hφIA)) h0
      simpa [gnsRepCirc_apply_gnsCyclicVec] using happ
    exact (gnsMap_eq_zero_iff φ (IA_subset_QA hφIA) a).mp hmap
  · intro ha H _ _ _ D π _ hReg
    apply LDH.ext_of_dense π.dense_domain
    intro ξ
    rw [LDH.zero_apply]
    have h0 := ha (vectorForm π ξ) (hReg ξ)
    rw [vectorForm_apply] at h0
    exact inner_self_eq_zero.mp h0

/-- Elements of `R^ℳ(A)` vanish in every `ℳ`-regular \*-representation on any inner product space
(in particular any Hilbert space) `H : Type v` (`main.tex:727-728`). -/
theorem eq_zero_of_mem_radicalM [UnitalQuasiStarAlgebra A A₀] {M : Set (SesquilinearForm A)}
    (hM : IsBalanced (A₀ := A₀) M) {a : A} (ha : a ∈ radicalM (A₀ := A₀) M)
    {H : Type v} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {D : Submodule ℂ H} {π : StarRepresentation A A₀ D}
    (hReg : IsMRegular (A₀ := A₀) M π) :
    π a = 0 := by
  rw [radicalM_eq hM] at ha
  apply LDH.ext_of_dense π.dense_domain
  intro ξ
  rw [LDH.zero_apply]
  have h0 := ha (vectorForm π ξ) (hReg ξ)
  rw [vectorForm_apply] at h0
  exact inner_self_eq_zero.mp h0

end Papers.arxiv_2304_05725
