module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: H. V. Dedania, J. G. Patel, "Uniqueness of
   Norm and Faithfulness of some Product Banach Algebras", arXiv:2301.03948 (v1),
   https://arxiv.org/abs/2301.03948v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_03948.Foundations
public import Papers.arxiv_2301_03948.DirectSumConvolution
public import Papers.arxiv_2301_03948.ModuleProduct
public import Papers.arxiv_2301_03948.ModuleProductCounterexample
public import Papers.arxiv_2301_03948.NullProductExamples

/-!
# Joint-Hypothesis Witnesses for Product Banach Algebras

Unconditional, non-degenerate joint-hypothesis witness theorems for every headline theorem in
H. V. Dedania and J. G. Patel (`arXiv:2301.03948v1`) that involves local ideal, subalgebra,
bimodule, uniqueness-of-norm, faithfulness, or density hypotheses.
-/

@[expose] public section

noncomputable section

namespace Papers.arxiv_2301_03948

section TowerAndProductWitnesses

/-- The proper nonzero closed two-sided algebra ideal `ℂ × {0}` inside `ℂ × ℂ`. -/
def fstComplexIdeal : Submodule ℂ (ℂ × ℂ) where
  carrier := {p | p.2 = 0}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.2 = 0 at ha
    change b.2 = 0 at hb
    change a.2 + b.2 = 0
    rw [ha, hb, add_zero]
  smul_mem' c {a} ha := by
    change a.2 = 0 at ha
    change c * a.2 = 0
    rw [ha, mul_zero]

@[simp]
theorem mem_fstComplexIdeal_iff {p : ℂ × ℂ} : p ∈ fstComplexIdeal ↔ p.2 = 0 := Iff.rfl

instance : IsAlgebraIdeal fstComplexIdeal where
  mul_mem_left a {_} hx := by
    rw [mem_fstComplexIdeal_iff] at hx ⊢
    change a.2 * _ = 0
    rw [hx, mul_zero]
  mul_mem_right a {_} hx := by
    rw [mem_fstComplexIdeal_iff] at hx ⊢
    change _ * a.2 = 0
    rw [hx, zero_mul]

instance : IsClosed (fstComplexIdeal : Set (ℂ × ℂ)) :=
  isClosed_singleton.preimage continuous_snd

/-- `fstComplexIdeal` is non-degenerate (`⊥ < fstComplexIdeal < ⊤`). -/
theorem fstComplexIdeal_nontrivial :
    fstComplexIdeal ≠ ⊥ ∧ fstComplexIdeal ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : ((1 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ)) := h ▸ rfl
    rw [Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · have hmem : ((0 : ℂ), (1 : ℂ)) ∈ fstComplexIdeal := h.symm ▸ Submodule.mem_top
    exact one_ne_zero hmem

/-- Non-unital `ℂ`-algebra isomorphism `fstComplexIdeal ≃ₙₐ[ℂ] ℂ`. -/
def fstComplexIdealAlgEquiv : fstComplexIdeal ≃ₙₐ[ℂ] ℂ where
  toFun x := x.1.1
  invFun z := ⟨(z, 0), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2.symm)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Non-unital `ℂ`-algebra isomorphism `((ℂ × ℂ) ⧸ fstComplexIdeal) ≃ₙₐ[ℂ] ℂ`. -/
def quotientFstComplexIdealAlgEquiv : ((ℂ × ℂ) ⧸ fstComplexIdeal) ≃ₙₐ[ℂ] ℂ := by
  let sndHom : (ℂ × ℂ) →ₙₐ[ℂ] ℂ :=
    { toFun := Prod.snd, map_smul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  have hker : fstComplexIdeal = kerSubmodule sndHom := by ext p; rfl
  let eKer : ((ℂ × ℂ) ⧸ fstComplexIdeal) ≃ₙₐ[ℂ] ((ℂ × ℂ) ⧸ kerSubmodule sndHom) :=
    { (Submodule.quotEquivOfEq _ _ hker).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker).map_smul' }
  exact eKer.trans (quotientKerAlgEquivOfSurjective sndHom fun z => ⟨(0, z), rfl⟩)

/-- The diagonal closed non-unital subalgebra `{(z, z) : z ∈ ℂ}` of `ℂ × ℂ`. -/
def diagComplexSubalg : NonUnitalSubalgebra ℂ (ℂ × ℂ) where
  carrier := {p | p.1 = p.2}
  zero_mem' := rfl
  add_mem' {a b} ha hb := by
    change a.1 = a.2 at ha
    change b.1 = b.2 at hb
    change a.1 + b.1 = a.2 + b.2
    rw [ha, hb]
  mul_mem' {a b} ha hb := by
    change a.1 = a.2 at ha
    change b.1 = b.2 at hb
    change a.1 * b.1 = a.2 * b.2
    rw [ha, hb]
  smul_mem' c {a} ha := by
    change a.1 = a.2 at ha
    change c * a.1 = c * a.2
    rw [ha]

@[simp]
theorem mem_diagComplexSubalg_iff {p : ℂ × ℂ} : p ∈ diagComplexSubalg ↔ p.1 = p.2 := Iff.rfl

instance : IsClosed (diagComplexSubalg : Set (ℂ × ℂ)) :=
  isClosed_eq continuous_fst continuous_snd

/-- `diagComplexSubalg` is a proper nonzero subalgebra (`⊥ < diagComplexSubalg < ⊤`). -/
theorem diagComplexSubalg_nontrivial :
    diagComplexSubalg ≠ ⊥ ∧ diagComplexSubalg ≠ ⊤ := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · have hmem : ((1 : ℂ), (1 : ℂ)) ∈ (⊥ : NonUnitalSubalgebra ℂ (ℂ × ℂ)) := h ▸ rfl
    rw [NonUnitalAlgebra.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  · have hmem : ((1 : ℂ), (0 : ℂ)) ∈ diagComplexSubalg :=
      h.symm ▸ (NonUnitalAlgebra.mem_top :
        ((1 : ℂ), (0 : ℂ)) ∈ (⊤ : NonUnitalSubalgebra ℂ (ℂ × ℂ)))
    exact one_ne_zero hmem

/-- Non-unital `ℂ`-algebra isomorphism `diagComplexSubalg ≃ₙₐ[ℂ] ℂ`. -/
def diagComplexSubalgAlgEquiv : diagComplexSubalg ≃ₙₐ[ℂ] ℂ where
  toFun x := x.1.1
  invFun z := ⟨(z, z), rfl⟩
  left_inv x := Subtype.ext (Prod.ext rfl x.2)
  right_inv _ := rfl
  map_mul' _ _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Non-unital `ℂ`-algebra isomorphism `ConvolutionProd ℂ ⊤ ≃ₙₐ[ℂ] ℂ × ℂ` sending `(a, x)` to
`(a + x, a - x)`. -/
def convolutionProdComplexTopAlgEquiv :
    ConvolutionProd ℂ (⊤ : Submodule ℂ ℂ) ≃ₙₐ[ℂ] ℂ × ℂ where
  toFun z := (z.fst + z.snd.1, z.fst - z.snd.1)
  invFun p := ⟨(2 : ℂ)⁻¹ * (p.1 + p.2), ⟨(2 : ℂ)⁻¹ * (p.1 - p.2), Submodule.mem_top⟩⟩
  left_inv z := by
    ext
    · change (2 : ℂ)⁻¹ * ((z.fst + z.snd.1) + (z.fst - z.snd.1)) = z.fst; ring
    · change (2 : ℂ)⁻¹ * ((z.fst + z.snd.1) - (z.fst - z.snd.1)) = z.snd.1; ring
  right_inv p := by
    ext
    · change (2 : ℂ)⁻¹ * (p.1 + p.2) + (2 : ℂ)⁻¹ * (p.1 - p.2) = p.1; ring
    · change (2 : ℂ)⁻¹ * (p.1 + p.2) - (2 : ℂ)⁻¹ * (p.1 - p.2) = p.2; ring
  map_mul' z w := by
    ext
    · change (z.fst * w.fst + z.snd.1 * w.snd.1) + (z.fst * w.snd.1 + z.snd.1 * w.fst) =
        (z.fst + z.snd.1) * (w.fst + w.snd.1); ring
    · change (z.fst * w.fst + z.snd.1 * w.snd.1) - (z.fst * w.snd.1 + z.snd.1 * w.fst) =
        (z.fst - z.snd.1) * (w.fst - w.snd.1); ring
  map_add' z w := by
    ext
    · change (z.fst + w.fst) + (z.snd.1 + w.snd.1) = (z.fst + z.snd.1) + (w.fst + w.snd.1); ring
    · change (z.fst + w.fst) - (z.snd.1 + w.snd.1) = (z.fst - z.snd.1) + (w.fst - w.snd.1); ring
  map_smul' c z := by
    ext
    · change c * z.fst + c * z.snd.1 = c * (z.fst + z.snd.1); ring
    · change c * z.fst - c * z.snd.1 = c * (z.fst - z.snd.1); ring

/-- Joint non-degenerate witness for Proposition 2.1 (`unique_algebraNorm_of_ideal_and_quotient`
and `unique_algebraNorm_quotient_of_tower`): `A = ℂ × ℂ` and the proper nonzero closed two-sided
ideal `I = fstComplexIdeal` satisfy `⊥ < I < ⊤`, both `A ⧸ I` and `I` have unique algebra norms,
and `A` has a unique algebra norm. -/
theorem witness_proposition_2_1 :
    fstComplexIdeal ≠ ⊥ ∧ fstComplexIdeal ≠ ⊤ ∧
      HasUniqueAlgebraNorm ((ℂ × ℂ) ⧸ fstComplexIdeal) ∧
      HasUniqueAlgebraNorm fstComplexIdeal ∧
      HasUniqueAlgebraNorm (ℂ × ℂ) := by
  have hQuot : HasUniqueAlgebraNorm ((ℂ × ℂ) ⧸ fstComplexIdeal) :=
    (exists_algebraNormClasses_eq_singleton_congr quotientFstComplexIdealAlgEquiv).mpr
      unique_algebraNorm_complex
  have hIdeal : HasUniqueAlgebraNorm fstComplexIdeal :=
    (exists_algebraNormClasses_eq_singleton_congr fstComplexIdealAlgEquiv).mpr
      unique_algebraNorm_complex
  exact ⟨fstComplexIdeal_nontrivial.1, fstComplexIdeal_nontrivial.2, hQuot, hIdeal,
    unique_algebraNorm_of_ideal_and_quotient fstComplexIdeal hQuot hIdeal⟩

/-- Joint non-degenerate witness for the ideal-tower Proposition 2.1
(`unique_algebraNorm_quotient_of_tower`): on `A = ℂ × ℂ × ℂ` with proper nested closed ideals
`I₁ = ℂ × {0} × {0}` and `I₂ = ℂ × ℂ × {0}` (`⊥ < I₁ < I₂ < ⊤`), both `A ⧸ I₂` and
`I₂ ⧸ (I₁.comap I₂.subtype)` have unique algebra norms, so `A ⧸ I₁` has a unique algebra norm. -/
theorem witness_proposition_2_1_tower :
    ∃ (I₁ I₂ : Submodule ℂ (ℂ × ℂ × ℂ)) (_ : IsAlgebraIdeal I₁) (_ : IsAlgebraIdeal I₂)
      (_ : IsClosed (I₁ : Set (ℂ × ℂ × ℂ))) (_ : IsClosed (I₂ : Set (ℂ × ℂ × ℂ))),
      I₁ ≠ ⊥ ∧ I₁ < I₂ ∧ I₂ ≠ ⊤ ∧
        HasUniqueAlgebraNorm ((ℂ × ℂ × ℂ) ⧸ I₂) ∧
        HasUniqueAlgebraNorm (I₂ ⧸ I₁.comap I₂.subtype) ∧
        HasUniqueAlgebraNorm ((ℂ × ℂ × ℂ) ⧸ I₁) := by
  let I₁ : Submodule ℂ (ℂ × ℂ × ℂ) :=
    { carrier := {p | p.2.1 = 0 ∧ p.2.2 = 0}
      zero_mem' := ⟨rfl, rfl⟩
      add_mem' := fun {a b} ha hb => ⟨by
        change a.2.1 = 0 ∧ a.2.2 = 0 at ha
        change b.2.1 = 0 ∧ b.2.2 = 0 at hb
        change a.2.1 + b.2.1 = 0
        rw [ha.1, hb.1, add_zero], by
        change a.2.1 = 0 ∧ a.2.2 = 0 at ha
        change b.2.1 = 0 ∧ b.2.2 = 0 at hb
        change a.2.2 + b.2.2 = 0
        rw [ha.2, hb.2, add_zero]⟩
      smul_mem' := fun c {a} ha => ⟨by
        change a.2.1 = 0 ∧ a.2.2 = 0 at ha
        change c * a.2.1 = 0
        rw [ha.1, mul_zero], by
        change a.2.1 = 0 ∧ a.2.2 = 0 at ha
        change c * a.2.2 = 0
        rw [ha.2, mul_zero]⟩ }
  let I₂ : Submodule ℂ (ℂ × ℂ × ℂ) :=
    { carrier := {p | p.2.2 = 0}
      zero_mem' := rfl
      add_mem' := fun {a b} ha hb => by
        change a.2.2 = 0 at ha
        change b.2.2 = 0 at hb
        change a.2.2 + b.2.2 = 0
        rw [ha, hb, add_zero]
      smul_mem' := fun c {a} ha => by
        change a.2.2 = 0 at ha
        change c * a.2.2 = 0
        rw [ha, mul_zero] }
  have hI₁ : IsAlgebraIdeal I₁ :=
    { mul_mem_left := fun a _ hx => ⟨by
        change a.2.1 * _ = 0
        rw [hx.1, mul_zero], by
        change a.2.2 * _ = 0
        rw [hx.2, mul_zero]⟩
      mul_mem_right := fun a _ hx => ⟨by
        change _ * a.2.1 = 0
        rw [hx.1, zero_mul], by
        change _ * a.2.2 = 0
        rw [hx.2, zero_mul]⟩ }
  have hI₂ : IsAlgebraIdeal I₂ :=
    { mul_mem_left := fun a _ hx => by
        change a.2.2 * _ = 0
        rw [hx, mul_zero]
      mul_mem_right := fun a _ hx => by
        change _ * a.2.2 = 0
        rw [hx, zero_mul] }
  have hC₁ : IsClosed (I₁ : Set (ℂ × ℂ × ℂ)) :=
    (isClosed_singleton.preimage (continuous_fst.comp continuous_snd)).inter
      (isClosed_singleton.preimage (continuous_snd.comp continuous_snd))
  have hC₂ : IsClosed (I₂ : Set (ℂ × ℂ × ℂ)) :=
    isClosed_singleton.preimage (continuous_snd.comp continuous_snd)
  have hle : I₁ ≤ I₂ := fun _ hx => hx.2
  have hne_bot : I₁ ≠ ⊥ := fun h => by
    have hmem : ((1 : ℂ), (0 : ℂ), (0 : ℂ)) ∈ (⊥ : Submodule ℂ (ℂ × ℂ × ℂ)) := h ▸ ⟨rfl, rfl⟩
    rw [Submodule.mem_bot] at hmem
    exact one_ne_zero (congrArg Prod.fst hmem)
  have hlt : I₁ < I₂ := lt_of_le_of_ne hle fun h => by
    have hmem : ((0 : ℂ), (1 : ℂ), (0 : ℂ)) ∈ I₁ := h.symm ▸ (rfl : (0 : ℂ) = 0)
    exact one_ne_zero hmem.1
  have hne_top : I₂ ≠ ⊤ := fun h => by
    have hmem : ((0 : ℂ), (0 : ℂ), (1 : ℂ)) ∈ I₂ := h.symm ▸ Submodule.mem_top
    exact one_ne_zero hmem
  let proj₃ : (ℂ × ℂ × ℂ) →ₙₐ[ℂ] ℂ :=
    { toFun := fun p => p.2.2, map_smul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  have hker₂ : I₂ = kerSubmodule proj₃ := by ext p; rfl
  let eKer₂ : ((ℂ × ℂ × ℂ) ⧸ I₂) ≃ₙₐ[ℂ] ((ℂ × ℂ × ℂ) ⧸ kerSubmodule proj₃) :=
    { (Submodule.quotEquivOfEq _ _ hker₂).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker₂).map_smul' }
  let eQuot₂ : ((ℂ × ℂ × ℂ) ⧸ I₂) ≃ₙₐ[ℂ] ℂ :=
    eKer₂.trans (quotientKerAlgEquivOfSurjective proj₃ fun z => ⟨(0, 0, z), rfl⟩)
  let proj₂ : I₂ →ₙₐ[ℂ] ℂ :=
    { toFun := fun p => p.1.2.1, map_smul' := fun _ _ => rfl, map_zero' := rfl,
      map_add' := fun _ _ => rfl, map_mul' := fun _ _ => rfl }
  have hker₁ : I₁.comap I₂.subtype = kerSubmodule proj₂ := by
    ext ⟨⟨a, b, c⟩, hc⟩
    simp only [Submodule.mem_comap, Submodule.coe_subtype, mem_kerSubmodule_iff, proj₂]
    change (b = 0 ∧ c = 0) ↔ b = 0
    exact ⟨fun h => h.1, fun hb => ⟨hb, hc⟩⟩
  let eKer₁ : (I₂ ⧸ I₁.comap I₂.subtype) ≃ₙₐ[ℂ] (I₂ ⧸ kerSubmodule proj₂) :=
    { (Submodule.quotEquivOfEq _ _ hker₁).toAddEquiv with
      map_mul' := fun x y => by
        obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
        obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y; rfl
      map_smul' := (Submodule.quotEquivOfEq _ _ hker₁).map_smul' }
  let eSubquot : (I₂ ⧸ I₁.comap I₂.subtype) ≃ₙₐ[ℂ] ℂ :=
    eKer₁.trans (quotientKerAlgEquivOfSurjective proj₂ fun z => ⟨⟨(0, z, 0), rfl⟩, rfl⟩)
  have hQuot₂ : HasUniqueAlgebraNorm ((ℂ × ℂ × ℂ) ⧸ I₂) :=
    (exists_algebraNormClasses_eq_singleton_congr eQuot₂).mpr unique_algebraNorm_complex
  have hSubquot : HasUniqueAlgebraNorm (I₂ ⧸ I₁.comap I₂.subtype) :=
    (exists_algebraNormClasses_eq_singleton_congr eSubquot).mpr unique_algebraNorm_complex
  exact ⟨I₁, I₂, hI₁, hI₂, hC₁, hC₂, hne_bot, hlt, hne_top, hQuot₂, hSubquot,
    unique_algebraNorm_quotient_of_tower hle hQuot₂ hSubquot⟩

/-- Joint non-degenerate witness for Lemma 2.4 and Theorem 2.5 (`DirectSumProd`): for `A = ℂ × ℂ`
and its proper nonzero closed subalgebra `B = diagComplexSubalg`, both `A` and `B` are faithful
and have unique algebra norms, and `DirectSumProd (ℂ × ℂ) diagComplexSubalg` is both faithful and
has a unique algebra norm. -/
theorem witness_directSumProd :
    diagComplexSubalg ≠ ⊥ ∧ diagComplexSubalg ≠ ⊤ ∧
      IsFaithfulAlgebra (DirectSumProd (ℂ × ℂ) diagComplexSubalg) ∧
      HasUniqueAlgebraNorm (DirectSumProd (ℂ × ℂ) diagComplexSubalg) := by
  have hFaithA : IsFaithfulAlgebra (ℂ × ℂ) := fun a ha => by simpa using ha 1
  have hFaithB : IsFaithfulAlgebra diagComplexSubalg :=
    (isFaithfulAlgebra_congr diagComplexSubalgAlgEquiv).mpr fun z hz => by simpa using hz 1
  have hUniqB : HasUniqueAlgebraNorm diagComplexSubalg :=
    (exists_algebraNormClasses_eq_singleton_congr diagComplexSubalgAlgEquiv).mpr
      unique_algebraNorm_complex
  exact ⟨diagComplexSubalg_nontrivial.1, diagComplexSubalg_nontrivial.2,
    (isFaithfulAlgebra_directSumProd_iff diagComplexSubalg).mpr ⟨hFaithA, hFaithB⟩,
    (hasUniqueAlgebraNorm_directSumProd_iff diagComplexSubalg).mpr
      ⟨witness_proposition_2_1.2.2.2.2, hUniqB⟩⟩

/-- Joint non-degenerate witness for Lemma 2.8 and Theorem 2.10 (`ConvolutionProd`): for
`A = ℂ × ℂ` and its proper nonzero closed ideal `I = fstComplexIdeal`, `ConvolutionProd A I` is
faithful and has a unique algebra norm. -/
theorem witness_convolutionProd :
    fstComplexIdeal ≠ ⊥ ∧ fstComplexIdeal ≠ ⊤ ∧
      IsFaithfulAlgebra (ConvolutionProd (ℂ × ℂ) fstComplexIdeal) ∧
      HasUniqueAlgebraNorm (ConvolutionProd (ℂ × ℂ) fstComplexIdeal) := by
  have hFaithA : IsFaithfulAlgebra (ℂ × ℂ) := fun a ha => by simpa using ha 1
  let eIdealSelf :
      ConvolutionProd fstComplexIdeal (⊤ : Submodule ℂ fstComplexIdeal) ≃ₙₐ[ℂ]
        ConvolutionProd ℂ (⊤ : Submodule ℂ ℂ) :=
    { toFun := fun z => ⟨fstComplexIdealAlgEquiv z.fst,
        ⟨fstComplexIdealAlgEquiv z.snd.1, Submodule.mem_top⟩⟩
      invFun := fun w => ⟨fstComplexIdealAlgEquiv.symm w.fst,
        ⟨fstComplexIdealAlgEquiv.symm w.snd.1, Submodule.mem_top⟩⟩
      left_inv := fun z => ConvolutionProd.ext
        (fstComplexIdealAlgEquiv.symm_apply_apply z.fst)
        (Subtype.ext (fstComplexIdealAlgEquiv.symm_apply_apply z.snd.1))
      right_inv := fun w => ConvolutionProd.ext
        (fstComplexIdealAlgEquiv.apply_symm_apply w.fst)
        (Subtype.ext (fstComplexIdealAlgEquiv.apply_symm_apply w.snd.1))
      map_mul' := fun _ _ => ConvolutionProd.ext
        (by simp only [ConvolutionProd.fst_mul, map_add, map_mul])
        (Subtype.ext (by simp only [ConvolutionProd.snd_mul, map_add, map_mul]))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have hConvC : HasUniqueAlgebraNorm (ConvolutionProd ℂ (⊤ : Submodule ℂ ℂ)) :=
    (exists_algebraNormClasses_eq_singleton_congr convolutionProdComplexTopAlgEquiv).mpr
      witness_proposition_2_1.2.2.2.2
  have hIdealSelf :
      HasUniqueAlgebraNorm (ConvolutionProd fstComplexIdeal (⊤ : Submodule ℂ fstComplexIdeal)) :=
    (exists_algebraNormClasses_eq_singleton_congr eIdealSelf).mpr hConvC
  exact ⟨fstComplexIdeal_nontrivial.1, fstComplexIdeal_nontrivial.2,
    (isFaithfulAlgebra_convolutionProd_iff fstComplexIdeal).mpr hFaithA,
    hasUniqueAlgebraNorm_convolutionProd_of_quotient_and_idealSelf
      fstComplexIdeal witness_proposition_2_1.2.2.1 hIdealSelf⟩

/-- One-dimensional complex Banach space endowed with trivial left and right
`ZeroMulAlgebra ℂ`-module actions, used to witness
`hasUniqueAlgebraNorm_moduleProd_iff_of_zero_action` without orphan instances. -/
@[ext]
structure ZeroActionComplex where
  /-- Underlying complex scalar. -/
  val : ℂ

namespace ZeroActionComplex

instance : Zero ZeroActionComplex where zero := ⟨0⟩
instance : Add ZeroActionComplex where add x y := ⟨x.val + y.val⟩
instance : Neg ZeroActionComplex where neg x := ⟨-x.val⟩
instance : Sub ZeroActionComplex where sub x y := ⟨x.val - y.val⟩
instance : SMul ℕ ZeroActionComplex where smul n x := ⟨n • x.val⟩
instance : SMul ℤ ZeroActionComplex where smul n x := ⟨n • x.val⟩
instance : SMul ℂ ZeroActionComplex where smul c x := ⟨c * x.val⟩
instance : Norm ZeroActionComplex where norm x := ‖x.val‖

instance instAddCommGroup : AddCommGroup ZeroActionComplex :=
  Function.Injective.addCommGroup ZeroActionComplex.val (fun _ _ h => ZeroActionComplex.ext h)
    rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)

instance instNormedAddCommGroup : NormedAddCommGroup ZeroActionComplex :=
  { instAddCommGroup, (inferInstance : Norm ZeroActionComplex) with
    dist := fun x y => ‖-x.val + y.val‖
    dist_self := fun x => by simp
    dist_comm := fun x y => by
      have h : -x.val + y.val = -(-y.val + x.val) := by abel
      rw [h, norm_neg]
    dist_triangle := fun x y z => by
      have h : -x.val + z.val = (-x.val + y.val) + (-y.val + z.val) := by abel
      rw [h]
      exact norm_add_le _ _
    eq_of_dist_eq_zero := fun h => ZeroActionComplex.ext (neg_add_eq_zero.mp (norm_eq_zero.mp h))
    dist_eq := fun _ _ => rfl }

instance instNormedSpace : NormedSpace ℂ ZeroActionComplex where
  one_smul x := ZeroActionComplex.ext (one_mul x.val)
  mul_smul c d x := ZeroActionComplex.ext (mul_assoc c d x.val)
  smul_zero c := ZeroActionComplex.ext (mul_zero c)
  smul_add c x y := ZeroActionComplex.ext (mul_add c x.val y.val)
  add_smul c d x := ZeroActionComplex.ext (add_mul c d x.val)
  zero_smul x := ZeroActionComplex.ext (zero_mul x.val)
  norm_smul_le c x := (norm_mul c x.val).le

/-- Linear isometric equivalence `ZeroActionComplex ≃ₗᵢ[ℂ] ℂ`. -/
def toComplex : ZeroActionComplex ≃ₗᵢ[ℂ] ℂ where
  toFun := ZeroActionComplex.val
  invFun z := ⟨z⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  norm_map' _ := rfl

instance instCompleteSpace : CompleteSpace ZeroActionComplex :=
  (IsometryEquiv.completeSpace_iff toComplex.toIsometryEquiv).mpr inferInstance

/-- Trivial left `(ZeroMulAlgebra ℂ)`-action on `ZeroActionComplex`. -/
instance instSMulZeroMul : SMul (ZeroMulAlgebra ℂ) ZeroActionComplex where
  smul _ _ := 0

instance instNonUnitalModuleZeroMul :
    NonUnitalModule (ZeroMulAlgebra ℂ) ZeroActionComplex where
  smul_zero _ := rfl
  smul_add _ _ _ := (add_zero 0).symm
  add_smul _ _ _ := (add_zero 0).symm
  zero_smul _ := rfl

instance instIsBoundedSMulZeroMul :
    IsBoundedSMul (ZeroMulAlgebra ℂ) ZeroActionComplex where
  dist_smul_pair' _ _ _ := by
    change dist (0 : ZeroActionComplex) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg dist_nonneg dist_nonneg
  dist_pair_smul' _ _ _ := by
    change dist (0 : ZeroActionComplex) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg dist_nonneg dist_nonneg

instance instIsScalarTowerZeroMul :
    IsScalarTower (ZeroMulAlgebra ℂ) (ZeroMulAlgebra ℂ) ZeroActionComplex where
  smul_assoc _ _ _ := rfl

/-- Trivial right `(ZeroMulAlgebra ℂ)`-action on `ZeroActionComplex`. -/
instance instSMulZeroMulOpposite :
    SMul (ZeroMulAlgebra ℂ)ᵐᵒᵖ ZeroActionComplex where
  smul _ _ := 0

instance instNonUnitalModuleZeroMulOpposite :
    NonUnitalModule (ZeroMulAlgebra ℂ)ᵐᵒᵖ ZeroActionComplex where
  smul_zero _ := rfl
  smul_add _ _ _ := (add_zero 0).symm
  add_smul _ _ _ := (add_zero 0).symm
  zero_smul _ := rfl

instance instIsBoundedSMulZeroMulOpposite :
    IsBoundedSMul (ZeroMulAlgebra ℂ)ᵐᵒᵖ ZeroActionComplex where
  dist_smul_pair' _ _ _ := by
    change dist (0 : ZeroActionComplex) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg dist_nonneg dist_nonneg
  dist_pair_smul' _ _ _ := by
    change dist (0 : ZeroActionComplex) 0 ≤ _
    rw [dist_self]
    exact mul_nonneg dist_nonneg dist_nonneg

instance instIsScalarTowerZeroMulOpposite :
    IsScalarTower (ZeroMulAlgebra ℂ)ᵐᵒᵖ (ZeroMulAlgebra ℂ)ᵐᵒᵖ ZeroActionComplex where
  smul_assoc _ _ _ := rfl

instance instSMulCommClassZeroMulOpposite :
    SMulCommClass (ZeroMulAlgebra ℂ) (ZeroMulAlgebra ℂ)ᵐᵒᵖ ZeroActionComplex where
  smul_comm _ _ _ := rfl

end ZeroActionComplex

/-- Joint non-degenerate witnesses for Lemma 2.14 (`isFaithfulAlgebra_moduleProd_of_faithful`),
Theorem 2.15 (`hasUniqueAlgebraNorm_moduleProd_of_unique`), and its zero-action equivalence
(`hasUniqueAlgebraNorm_moduleProd_iff_of_zero_action`):
1. For `A = ℂ` and `X = ℂ` (standard `ℂ`-bimodule), `ModuleProd ℂ ℂ` is faithful and has a unique
   algebra norm.
2. For the 1-dimensional complex Banach algebra `A = ZeroMulAlgebra ℂ` and the 1-dimensional
   complex Banach space `X = ZeroActionComplex` with zero bimodule action,
   `HasUniqueAlgebraNorm (ModuleProd (ZeroMulAlgebra ℂ) ZeroActionComplex)` holds and is
   equivalent to `HasUniqueAlgebraNorm (ZeroMulAlgebra ℂ) ∧ HasUniqueAlgebraNorm (ZeroMulAlgebra
   ZeroActionComplex)`. -/
theorem witness_moduleProd :
    Nontrivial ℂ ∧ IsFaithfulAlgebra ℂ ∧ IsRightFaithfulModule ℂ ℂ ∧
      IsFaithfulAlgebra (ModuleProd ℂ ℂ) ∧ HasUniqueAlgebraNorm (ModuleProd ℂ ℂ) ∧
      (HasUniqueAlgebraNorm (ModuleProd (ZeroMulAlgebra ℂ) ZeroActionComplex) ↔
        HasUniqueAlgebraNorm (ZeroMulAlgebra ℂ) ∧
          HasUniqueAlgebraNorm (ZeroMulAlgebra ZeroActionComplex)) ∧
      HasUniqueAlgebraNorm (ModuleProd (ZeroMulAlgebra ℂ) ZeroActionComplex) := by
  have _ : FiniteDimensional ℂ (ZeroMulAlgebra ℂ) :=
    LinearEquiv.finiteDimensional (ZeroMulAlgebra.equiv ℂ)
  have _ : FiniteDimensional ℂ ZeroActionComplex :=
    LinearEquiv.finiteDimensional ZeroActionComplex.toComplex.toLinearEquiv.symm
  have _ : FiniteDimensional ℂ (ZeroMulAlgebra ZeroActionComplex) :=
    LinearEquiv.finiteDimensional (ZeroMulAlgebra.equiv ZeroActionComplex)
  have hFaithA : IsFaithfulAlgebra ℂ := fun z hz => by simpa using hz 1
  have hFaithX : IsRightFaithfulModule ℂ ℂ := fun x hx => by
    have h1 := hx 1
    change x * 1 = 0 at h1
    simpa using h1
  have hUniqZero : HasUniqueAlgebraNorm (ZeroMulAlgebra ℂ) :=
    unique_algebraNorm_of_finiteDimensional_of_mul_eq_zero fun _ _ => rfl
  have hUniqZeroAct : HasUniqueAlgebraNorm (ZeroMulAlgebra ZeroActionComplex) :=
    unique_algebraNorm_of_finiteDimensional_of_mul_eq_zero fun _ _ => rfl
  have hiff :
      HasUniqueAlgebraNorm (ModuleProd (ZeroMulAlgebra ℂ) ZeroActionComplex) ↔
        HasUniqueAlgebraNorm (ZeroMulAlgebra ℂ) ∧
          HasUniqueAlgebraNorm (ZeroMulAlgebra ZeroActionComplex) :=
    hasUniqueAlgebraNorm_moduleProd_iff_of_zero_action fun _ _ => ⟨rfl, rfl⟩
  exact ⟨inferInstance, hFaithA, hFaithX,
    isFaithfulAlgebra_moduleProd_of_faithful hFaithA hFaithX,
    hasUniqueAlgebraNorm_moduleProd_of_unique unique_algebraNorm_complex hUniqZero,
    hiff, hiff.mpr ⟨hUniqZero, hUniqZeroAct⟩⟩

/-- Joint non-degenerate witnesses for Definition 2.16, Theorem 2.17, Corollary 2.18, and
Example 3.3 (`NullProd` and `algSquare`):
1. `NullProd ℂ` has Jacobson radical `NullProd.scalarIdeal ℂ` and a unique algebra norm, and
   `algSquare ℂ = ⊤`.
2. For `A = ZeroMulAlgebra SeqL2`, `A / A²` is infinite-dimensional and `N_c(A)` is nonempty, so
   both `N(A ×₀ ℂ)` and `N_c(A ×₀ ℂ)` are infinite.
3. For the commutative semisimple algebra `ℂ × ℂ` and proper nonzero ideal `fstComplexIdeal`,
   `IsFaithfulAlgebra fstComplexIdeal` holds. -/
theorem witness_nullProd_and_examples :
    (TauCeti.nonUnitalJacobsonSubmodule ℂ (NullProd ℂ) = NullProd.scalarIdeal ℂ ∧
      HasUniqueAlgebraNorm (NullProd ℂ) ∧ algSquare ℂ = ⊤) ∧
    ((algebraNormClasses (NullProd (ZeroMulAlgebra SeqL2))).Infinite ∧
      (completeAlgebraNormClasses (NullProd (ZeroMulAlgebra SeqL2))).Infinite) ∧
    (fstComplexIdeal ≠ ⊥ ∧ fstComplexIdeal ≠ ⊤ ∧ IsFaithfulAlgebra fstComplexIdeal) := by
  have hradC : TauCeti.nonUnitalJacobson ℂ ℂ = ⊥ := by
    ext z
    simp only [TwoSidedIdeal.mem_bot,
      TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul, isQuasiregular_iff]
    refine ⟨fun hz => ?_, fun hz => by subst hz; intro c b; exact ⟨0, by simp, by simp⟩⟩
    by_contra hz0
    obtain ⟨y, hy, _⟩ := hz (-z⁻¹) 0
    simp only [smul_eq_mul, zero_mul, add_zero, neg_mul, inv_mul_cancel₀ hz0] at hy
    have hcontra : (-1 : ℂ) = 0 := by linear_combination hy
    norm_num at hcontra
  have hNullC : HasUniqueAlgebraNorm (NullProd ℂ) :=
    hasUniqueAlgebraNorm_nullProd_of_unique unique_algebraNorm_complex
      completeAlgebraNormClasses_nonempty
  have hDenseC : Dense (algSquare ℂ : Set ℂ) := by
    have htop : algSquare ℂ = ⊤ := by
      rw [eq_top_iff]
      intro z _
      have h1 : (1 : ℂ) ∈ algSquare ℂ := by simpa using mul_mem_algSquare (1 : ℂ) (1 : ℂ)
      simpa using (algSquare ℂ).smul_mem z h1
    rw [htop]
    exact dense_univ
  have hSqC : algSquare ℂ = ⊤ :=
    algSquare_eq_top_of_unique_of_dense_of_completeSpace unique_algebraNorm_complex hDenseC
  have hSqZero : algSquare (ZeroMulAlgebra SeqL2) = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    induction hx using Submodule.span_induction with
    | mem _ h => rcases h with ⟨a, b, rfl⟩; simp
    | zero => exact Submodule.zero_mem _
    | add _ _ _ _ hu hv => exact Submodule.add_mem _ hu hv
    | smul c _ _ hu => exact Submodule.smul_mem _ c hu
  have hNotFin :
      ¬ FiniteDimensional ℂ (ZeroMulAlgebra SeqL2 ⧸ algSquare (ZeroMulAlgebra SeqL2)) := by
    intro hfin
    have hfinZero : FiniteDimensional ℂ (ZeroMulAlgebra SeqL2) :=
      LinearEquiv.finiteDimensional
        (Submodule.quotEquivOfEqBot (algSquare (ZeroMulAlgebra SeqL2)) hSqZero)
    have hinf := infinite_algebraNormClasses_zeroMul_seqL2
    obtain ⟨c, hc⟩ := unique_algebraNorm_of_finiteDimensional_of_mul_eq_zero
      (A := ZeroMulAlgebra SeqL2) fun _ _ => rfl
    rw [hc] at hinf
    exact hinf (Set.finite_singleton c)
  have hSemiProd : TauCeti.nonUnitalJacobson ℂ (ℂ × ℂ) = ⊥ := by
    ext p
    simp only [TwoSidedIdeal.mem_bot,
      TauCeti.mem_nonUnitalJacobson_iff_isQuasiregular_smul_add_mul, isQuasiregular_iff]
    refine ⟨fun hp => ?_, fun hp => by subst hp; intro c b; exact ⟨0, by simp, by simp⟩⟩
    ext
    · by_contra hp1
      obtain ⟨y, hy, _⟩ := hp (-(p.1)⁻¹) 0
      have hy1 := congrArg Prod.fst hy
      simp only [Prod.smul_fst, smul_eq_mul, Prod.fst_zero, zero_mul, Prod.fst_add,
        Prod.fst_mul, add_zero, neg_mul, inv_mul_cancel₀ hp1] at hy1
      have hcontra : (-1 : ℂ) = 0 := by linear_combination hy1
      norm_num at hcontra
    · by_contra hp2
      obtain ⟨y, hy, _⟩ := hp (-(p.2)⁻¹) 0
      have hy2 := congrArg Prod.snd hy
      simp only [Prod.smul_snd, smul_eq_mul, Prod.snd_zero, zero_mul, Prod.snd_add,
        Prod.snd_mul, add_zero, neg_mul, inv_mul_cancel₀ hp2] at hy2
      have hcontra : (-1 : ℂ) = 0 := by linear_combination hy2
      norm_num at hcontra
  exact ⟨⟨nonUnitalJacobson_nullProd_eq_scalarIdeal_iff.mpr hradC, hNullC, hSqC⟩,
    ⟨infinite_algebraNormClasses_nullProd_of_not_finiteDimensional_quotient hNotFin,
      infinite_completeAlgebraNormClasses_nullProd_of_nonempty hNotFin
        completeAlgebraNormClasses_nonempty⟩,
    ⟨fstComplexIdeal_nontrivial.1, fstComplexIdeal_nontrivial.2,
      isFaithfulAlgebra_ideal_of_comm_semisimple hSemiProd fstComplexIdeal⟩⟩

end TowerAndProductWitnesses

end Papers.arxiv_2301_03948
