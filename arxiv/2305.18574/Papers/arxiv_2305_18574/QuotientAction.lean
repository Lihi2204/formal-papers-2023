module
/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Riad Youmbai and Gang Chen,
"On the number of primitive and quasi-primitive irreducible characters in finite groups",
arXiv:2305.18574 (v2), https://arxiv.org/abs/2305.18574v2.
Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.RepresentationTheory.Induction.QuasiPrimitive
import TauCeti.RepresentationTheory.CharacterTable.Determined
import TauCeti.RepresentationTheory.CharacterTable.VirtualCharacter

/-!
# Quotient-Group Linear Character Groups and Actions

For a subgroup $H \le G$ containing $G' = [G, G]$, the quotient $G / H$ is abelian and its
irreducible characters over an algebraically closed field $k$ form a commutative group
`Papers.arxiv_2305_18574.quotientIrr` under pointwise multiplication, canonically isomorphic to
$\mathrm{Hom}(G / H, k^\times)$ via `Papers.arxiv_2305_18574.quotientIrrMulEquiv`, with
cardinality $|G : H|$ in characteristic zero (`Papers.arxiv_2305_18574.card_quotientIrr`).
Inflation and pointwise multiplication give actions of $\mathrm{Irr}_k(G / H)$ on
`TauCeti.irreducibleCharacters k G`, `TauCeti.primitiveCharacters k G`, and
`TauCeti.quasiPrimitiveCharacters k G` preserving restrictions to $H$ and character degrees, with
trivial orbit when $\mathbf{V}(\chi) \le H$.

## Main declarations

* `Papers.arxiv_2305_18574.quotientIrr`, `Papers.arxiv_2305_18574.quotientIrr_def`,
  `Papers.arxiv_2305_18574.quotientIrr.ext`, `Papers.arxiv_2305_18574.quotientIrr_apply_one`,
  `Papers.arxiv_2305_18574.quotientIrr_apply_mk_one`,
  `Papers.arxiv_2305_18574.quotientIrr_apply_mk_of_mem`,
  `Papers.arxiv_2305_18574.quotientIrr_apply_mul`,
  `Papers.arxiv_2305_18574.quotientIrr_apply_mk_mul`,
  `Papers.arxiv_2305_18574.quotientIrr_apply_ne_zero`,
  `Papers.arxiv_2305_18574.quotientIrr_apply_mk_inv`,
  `Papers.arxiv_2305_18574.instCommGroupQuotientIrr`,
  `Papers.arxiv_2305_18574.coe_one_quotientIrr_apply`,
  `Papers.arxiv_2305_18574.coe_mul_quotientIrr_apply`,
  `Papers.arxiv_2305_18574.coe_inv_quotientIrr_apply`,
  `Papers.arxiv_2305_18574.coe_div_quotientIrr_apply`,
  `Papers.arxiv_2305_18574.inflate_quotientIrr_eq_one_iff`,
  `Papers.arxiv_2305_18574.quotientIrrMulEquiv`,
  `Papers.arxiv_2305_18574.coe_quotientIrrMulEquiv_apply`,
  `Papers.arxiv_2305_18574.coe_quotientIrrMulEquiv_symm_apply`,
  `Papers.arxiv_2305_18574.instFiniteQuotientIrr`,
  `Papers.arxiv_2305_18574.card_quotientIrr`.
* `Papers.arxiv_2305_18574.instMulActionQuotientIrrIrreducibleCharacters`,
  `Papers.arxiv_2305_18574.coe_smul_irreducibleCharacters_apply`,
  `Papers.arxiv_2305_18574.coe_smul_irreducibleCharacters_comp_subtype`,
  `Papers.arxiv_2305_18574.coe_smul_irreducibleCharacters_apply_one`,
  `Papers.arxiv_2305_18574.smul_mem_primitiveCharacters`,
  `Papers.arxiv_2305_18574.smul_mem_primitiveCharacters_iff`,
  `Papers.arxiv_2305_18574.smul_mem_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.smul_mem_quasiPrimitiveCharacters_iff`,
  `Papers.arxiv_2305_18574.instMulActionQuotientIrrPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.coe_smul_primitiveCharacters_apply`,
  `Papers.arxiv_2305_18574.setInclusion_primitiveCharacters_smul`,
  `Papers.arxiv_2305_18574.stabilizer_primitiveCharacters`,
  `Papers.arxiv_2305_18574.instMulActionQuotientIrrQuasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.coe_smul_quasiPrimitiveCharacters_apply`,
  `Papers.arxiv_2305_18574.setInclusion_quasiPrimitiveCharacters_smul`,
  `Papers.arxiv_2305_18574.stabilizer_quasiPrimitiveCharacters`,
  `Papers.arxiv_2305_18574.smul_eq_self_of_vanishingOffSubgroup_le`,
  `Papers.arxiv_2305_18574.orbit_eq_singleton_of_vanishingOffSubgroup_le`.

## Source correspondence

* `On_number_of_primitive_and_quasi-primitive_characters.tex`:
  - Section 1 (Introduction, line 69): `Papers.arxiv_2305_18574.quotientIrr`,
    `Papers.arxiv_2305_18574.quotientIrrMulEquiv`, `Papers.arxiv_2305_18574.card_quotientIrr`,
    `Papers.arxiv_2305_18574.instMulActionQuotientIrrIrreducibleCharacters`,
    `Papers.arxiv_2305_18574.instMulActionQuotientIrrPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.instMulActionQuotientIrrQuasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.smul_mem_primitiveCharacters`,
    `Papers.arxiv_2305_18574.smul_mem_quasiPrimitiveCharacters`,
    `Papers.arxiv_2305_18574.smul_eq_self_of_vanishingOffSubgroup_le`,
    `Papers.arxiv_2305_18574.orbit_eq_singleton_of_vanishingOffSubgroup_le`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2305_18574

open CategoryTheory TauCeti PaperLib.RepresentationTheory
open scoped Pointwise

universe u v

/-! ### 1. Irreducible Characters of Abelian Quotients -/
section QuotientIrrDef
/-- The type of irreducible characters of `G ⧸ H` over `k` when `commutator G ≤ H`. -/
@[expose] def quotientIrr (k : Type u) {G : Type v} [Field k] [Group G]
    {H : Subgroup G} (hH : commutator G ≤ H) : Type (max u v) :=
  let _ : H.Normal := .of_commutator_le G hH; ↥(irreducibleCharacters k (G ⧸ H))
theorem quotientIrr_def (k : Type u) {G : Type v} [Field k] [Group G]
    {H : Subgroup G} (hH : commutator G ≤ H) :
    quotientIrr k hH =
      (let _ : H.Normal := .of_commutator_le G hH; ↥(irreducibleCharacters k (G ⧸ H))) := rfl
@[ext] theorem quotientIrr.ext {k : Type u} {G : Type v} [Field k] [Group G]
    {H : Subgroup G} {hH : commutator G ≤ H} {lam mu : quotientIrr k hH}
    (h : ∀ q : G ⧸ H, lam.1 q = mu.1 q) : lam = mu := Subtype.ext (funext h)
end QuotientIrrDef

section QuotientIrrGroup
variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  {H : Subgroup G} {hH : commutator G ≤ H}
private theorem exists_monoidHom_of_quotientIrr (lam : quotientIrr k hH) :
    let _ : H.Normal := .of_commutator_le G hH
    ∃ φ : (G ⧸ H) →* kˣ, lam.1 = fun q ↦ (φ q : k) := by
  let _ : H.Normal := .of_commutator_le G hH
  have : IsMulCommutative (G ⧸ H) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hH
  obtain ⟨_, ρ, hρ, hchar⟩ := mem_irreducibleCharacters_iff.mp lam.2
  let W : FDRep k (G ⧸ H) := FDRep.of ρ
  have : Simple W := (FDRep.simple_iff_isIrreducible W).mpr hρ
  obtain ⟨φ, hφ⟩ := FDRep.exists_character_eq_of_commute W fun q₁ q₂ ↦ by
    change W.ρ q₁ * W.ρ q₂ = W.ρ q₂ * W.ρ q₁; rw [← map_mul, ← map_mul, mul_comm']
  exact ⟨φ, (FDRep.character_of ρ ▸ hchar.symm).trans hφ⟩
omit [IsAlgClosed k] in
private theorem mem_quotientIrr_of_monoidHom [H.Normal] (φ : (G ⧸ H) →* kˣ) :
    (fun q : G ⧸ H ↦ (φ q : k)) ∈ irreducibleCharacters k (G ⧸ H) := by
  have hchar : (Representation.ofLinearCharacter φ).character = fun q : G ⧸ H ↦ (φ q : k) :=
    funext (Representation.char_ofLinearCharacter φ)
  exact hchar ▸ character_mem_irreducibleCharacters (Representation.ofLinearCharacter φ)

/-- Every irreducible character in `Papers.arxiv_2305_18574.quotientIrr k hH` has degree `1` on
`G ⧸ H`. -/
theorem quotientIrr_apply_one (lam : quotientIrr k hH) :
    let _ : H.Normal := .of_commutator_le G hH; lam.1 1 = 1 := by
  let _ : H.Normal := .of_commutator_le G hH
  obtain ⟨φ, hφ⟩ := exists_monoidHom_of_quotientIrr lam; change lam.1 1 = 1; simp [hφ]
@[simp, grind =] theorem quotientIrr_apply_mk_one (lam : quotientIrr k hH) :
    lam.1 (QuotientGroup.mk 1) = 1 := quotientIrr_apply_one lam
/-- Every element of `Papers.arxiv_2305_18574.quotientIrr k hH` takes value `1` on cosets of
elements of `H`. -/
theorem quotientIrr_apply_mk_of_mem (lam : quotientIrr k hH) {g : G} (hg : g ∈ H) :
    lam.1 (QuotientGroup.mk g) = 1 := by
  rw [QuotientGroup.eq.mpr (by simpa using H.inv_mem hg : g⁻¹ * 1 ∈ H), quotientIrr_apply_mk_one]
/-- Every element of `Papers.arxiv_2305_18574.quotientIrr k hH` is multiplicative on `G ⧸ H`. -/
theorem quotientIrr_apply_mul (lam : quotientIrr k hH) (x y : G ⧸ H) :
    let _ : H.Normal := .of_commutator_le G hH; lam.1 (x * y) = lam.1 x * lam.1 y := by
  let _ : H.Normal := .of_commutator_le G hH
  obtain ⟨φ, hφ⟩ := exists_monoidHom_of_quotientIrr lam
  change lam.1 (x * y) = lam.1 x * lam.1 y; simp [hφ]
@[simp, grind =] theorem quotientIrr_apply_mk_mul (lam : quotientIrr k hH) (g₁ g₂ : G) :
    lam.1 (QuotientGroup.mk (g₁ * g₂)) =
      lam.1 (QuotientGroup.mk g₁) * lam.1 (QuotientGroup.mk g₂) :=
  quotientIrr_apply_mul lam (QuotientGroup.mk g₁) (QuotientGroup.mk g₂)
/-- Every value of an element of `Papers.arxiv_2305_18574.quotientIrr k hH` is nonzero. -/
@[simp] theorem quotientIrr_apply_ne_zero (lam : quotientIrr k hH) (x : G ⧸ H) :
    lam.1 x ≠ 0 := by
  let _ : H.Normal := .of_commutator_le G hH
  obtain ⟨φ, hφ⟩ := exists_monoidHom_of_quotientIrr lam; rw [hφ]; exact Units.ne_zero (φ x)
@[simp, grind =] theorem quotientIrr_apply_mk_inv (lam : quotientIrr k hH) (g : G) :
    lam.1 (QuotientGroup.mk g⁻¹) = (lam.1 (QuotientGroup.mk g))⁻¹ :=
  eq_inv_of_mul_eq_one_left <| by
    rw [← quotientIrr_apply_mk_mul, inv_mul_cancel, quotientIrr_apply_mk_one]

/-- Pointwise multiplication endows `Papers.arxiv_2305_18574.quotientIrr k hH` with a `CommGroup`
structure. -/
instance instCommGroupQuotientIrr : CommGroup (quotientIrr k hH) where
  one := ⟨1, by
    let _ : H.Normal := .of_commutator_le G hH
    exact mem_quotientIrr_of_monoidHom (1 : (G ⧸ H) →* kˣ)⟩
  mul lam mu := ⟨lam.1 * mu.1, by
    let _ : H.Normal := .of_commutator_le G hH
    obtain ⟨φ, hφ⟩ := exists_monoidHom_of_quotientIrr lam
    obtain ⟨ψ, hψ⟩ := exists_monoidHom_of_quotientIrr mu
    convert mem_quotientIrr_of_monoidHom (φ * ψ) using 1; ext q; simp [hφ, hψ]⟩
  inv lam := ⟨(lam.1)⁻¹, by
    let _ : H.Normal := .of_commutator_le G hH
    obtain ⟨φ, hφ⟩ := exists_monoidHom_of_quotientIrr lam
    convert mem_quotientIrr_of_monoidHom φ⁻¹ using 1; ext q; simp [hφ]⟩
  mul_assoc _ _ _ := quotientIrr.ext fun _ ↦ mul_assoc _ _ _
  one_mul _ := quotientIrr.ext fun _ ↦ one_mul _
  mul_one _ := quotientIrr.ext fun _ ↦ mul_one _
  inv_mul_cancel lam := quotientIrr.ext fun q ↦ inv_mul_cancel₀ (quotientIrr_apply_ne_zero lam q)
  mul_comm _ _ := quotientIrr.ext fun _ ↦ mul_comm _ _
@[simp] theorem coe_one_quotientIrr_apply (q : G ⧸ H) : (1 : quotientIrr k hH).1 q = 1 := rfl
@[simp, grind =] theorem coe_mul_quotientIrr_apply (lam mu : quotientIrr k hH) (q : G ⧸ H) :
    (lam * mu).1 q = lam.1 q * mu.1 q := rfl
@[simp, grind =] theorem coe_inv_quotientIrr_apply (lam : quotientIrr k hH) (q : G ⧸ H) :
    (lam⁻¹).1 q = (lam.1 q)⁻¹ := rfl
@[simp, grind =] theorem coe_div_quotientIrr_apply (lam mu : quotientIrr k hH) (q : G ⧸ H) :
    (lam / mu).1 q = lam.1 q / mu.1 q := by
  rw [div_eq_mul_inv, coe_mul_quotientIrr_apply, coe_inv_quotientIrr_apply, div_eq_mul_inv]

/-- Inflating `lam : quotientIrr k hH` to `G` yields `1` if and only if `lam = 1`. -/
theorem inflate_quotientIrr_eq_one_iff (lam : quotientIrr k hH) :
    (fun g : G ↦ lam.1 (QuotientGroup.mk g)) = 1 ↔ lam = 1 := by
  refine ⟨fun h ↦ quotientIrr.ext fun q ↦ ?_, fun h ↦ by subst h; rfl⟩
  induction q using QuotientGroup.induction_on with | H g => exact congrFun h g

variable (k hH) in
/-- Canonical multiplicative isomorphism `quotientIrr k hH ≃* ((G ⧸ H) →* kˣ)`. -/
@[expose] def quotientIrrMulEquiv :
    let _ : H.Normal := .of_commutator_le G hH; quotientIrr k hH ≃* ((G ⧸ H) →* kˣ) :=
  let _ : H.Normal := .of_commutator_le G hH
  { toFun lam :=
      { toFun q := Units.mk0 (lam.1 q) (quotientIrr_apply_ne_zero lam q)
        map_one' := Units.ext (quotientIrr_apply_one lam)
        map_mul' x y := Units.ext (quotientIrr_apply_mul lam x y) }
    invFun φ := ⟨fun q ↦ (φ q : k), by exact mem_quotientIrr_of_monoidHom φ⟩
    left_inv _ := quotientIrr.ext fun _ ↦ rfl
    right_inv _ := MonoidHom.ext fun _ ↦ Units.ext rfl
    map_mul' _ _ := MonoidHom.ext fun _ ↦ Units.ext rfl }

theorem coe_quotientIrrMulEquiv_apply (lam : quotientIrr k hH) (q : G ⧸ H) :
    let _ : H.Normal := .of_commutator_le G hH
    ((quotientIrrMulEquiv k hH lam q : kˣ) : k) = lam.1 q := rfl
theorem coe_quotientIrrMulEquiv_symm_apply :
    let _ : H.Normal := .of_commutator_le G hH
    ∀ (φ : (G ⧸ H) →* kˣ) (q : G ⧸ H),
      ((quotientIrrMulEquiv k hH).symm φ).1 q = (φ q : k) := fun _ _ ↦ rfl
end QuotientIrrGroup

section QuotientIrrFinite
variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [CharZero k] [Group G] [Finite G]
  {H : Subgroup G}

/-- `Papers.arxiv_2305_18574.quotientIrr k hH` is finite when `G` is finite in characteristic
zero. -/
instance instFiniteQuotientIrr {hH : commutator G ≤ H} : Finite (quotientIrr k hH) := by
  let _ : H.Normal := .of_commutator_le G hH
  let _ : Invertible (Nat.card (G ⧸ H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  rw [quotientIrr_def]; infer_instance

/-- Over an algebraically closed field of characteristic zero, `Nat.card (quotientIrr k hH)`
equals `H.index`. -/
theorem card_quotientIrr (hH : commutator G ≤ H) : Nat.card (quotientIrr k hH) = H.index := by
  let _ : H.Normal := .of_commutator_le G hH
  have : IsMulCommutative (G ⧸ H) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hH
  let _ : Invertible (Nat.card (G ⧸ H) : k) :=
    invertibleOfNonzero (Nat.cast_ne_zero.mpr Nat.card_pos.ne')
  have hconj : Nat.card (ConjClasses (G ⧸ H)) = Nat.card (G ⧸ H) := by
    refine (Nat.card_congr (Equiv.ofBijective ConjClasses.mk
      ⟨fun x y h ↦ ?_, ConjClasses.mk_surjective⟩)).symm
    obtain ⟨c, hc⟩ := ConjClasses.mk_eq_mk_iff_isConj.mp h
    have hc' : (c : G ⧸ H) * x = y * (c : G ⧸ H) := hc.eq
    rw [mul_comm' (c : G ⧸ H) x] at hc'; exact mul_right_cancel hc'
  exact (card_irreducibleCharacters k (G ⧸ H)).trans (hconj.trans H.index_eq_card.symm)
end QuotientIrrFinite

/-! ### 2. Actions on Irreducible, Primitive, and Quasi-Primitive Characters -/
section Actions
variable {k : Type u} {G : Type v} [Field k] [IsAlgClosed k] [Group G]
  {H : Subgroup G} {hH : commutator G ≤ H}

private def inflateUnitsHom (lam : quotientIrr k hH) : G →* kˣ where
  toFun g := Units.mk0 (lam.1 (QuotientGroup.mk g)) (quotientIrr_apply_ne_zero lam _)
  map_one' := Units.ext (quotientIrr_apply_mk_one lam)
  map_mul' g₁ g₂ := Units.ext (quotientIrr_apply_mk_mul lam g₁ g₂)

@[simp] private theorem coe_inflateUnitsHom_apply (lam : quotientIrr k hH) (g : G) :
    ((inflateUnitsHom lam g : kˣ) : k) = lam.1 (QuotientGroup.mk g) := rfl

omit [IsAlgClosed k] in
private theorem inflate_mem_classFunction (lam : quotientIrr k hH) :
    (fun g : G ↦ lam.1 (QuotientGroup.mk g)) ∈ ClassFunction k G := by
  let _ : H.Normal := .of_commutator_le G hH
  have : IsMulCommutative (G ⧸ H) :=
    Subgroup.Normal.quotient_commutative_iff_commutator_le.mpr hH
  refine ClassFunction.mem_iff.mpr fun g c ↦ congrArg lam.1 ?_
  change (QuotientGroup.mk c : G ⧸ H) * QuotientGroup.mk g * (QuotientGroup.mk c)⁻¹ =
    QuotientGroup.mk g
  rw [mul_comm' (QuotientGroup.mk c : G ⧸ H), mul_inv_cancel_right]

private theorem smul_mem_irreducibleCharacters (lam : quotientIrr k hH)
    {χ : G → k} (hχ : χ ∈ irreducibleCharacters k G) :
    (fun g : G ↦ lam.1 (QuotientGroup.mk g) * χ g) ∈ irreducibleCharacters k G := by
  obtain ⟨n, ρ, hρ, rfl⟩ := mem_irreducibleCharacters_iff.mp hχ
  refine mem_irreducibleCharacters_iff.mpr
    ⟨n, Representation.charTwist (inflateUnitsHom lam) ρ, inferInstance, funext fun g ↦ ?_⟩
  rw [Representation.char_charTwist, coe_inflateUnitsHom_apply]

/-- Action of `Papers.arxiv_2305_18574.quotientIrr k hH` on
`↥(TauCeti.irreducibleCharacters k G)`. -/
instance instMulActionQuotientIrrIrreducibleCharacters :
    MulAction (quotientIrr k hH) ↥(irreducibleCharacters k G) where
  smul lam χ := ⟨fun g ↦ lam.1 (QuotientGroup.mk g) * χ.1 g, by
    exact smul_mem_irreducibleCharacters lam χ.2⟩
  one_smul χ := Subtype.ext (funext fun g ↦ one_mul (χ.1 g))
  mul_smul _ _ _ := Subtype.ext (funext fun _ ↦ mul_assoc _ _ _)

@[simp, grind =] theorem coe_smul_irreducibleCharacters_apply (lam : quotientIrr k hH)
    (χ : irreducibleCharacters k G) (g : G) :
    ((lam • χ : irreducibleCharacters k G) : G → k) g =
      lam.1 (QuotientGroup.mk g) * (χ : G → k) g := rfl

/-- Acting by `lam : quotientIrr k hH` leaves the restriction of `χ` to `H` unchanged. -/
theorem coe_smul_irreducibleCharacters_comp_subtype (lam : quotientIrr k hH)
    (χ : irreducibleCharacters k G) :
    ((lam • χ : irreducibleCharacters k G) : G → k) ∘ H.subtype = (χ : G → k) ∘ H.subtype :=
  funext fun x ↦ by simp [quotientIrr_apply_mk_of_mem lam x.2]

/-- Acting by `lam : quotientIrr k hH` preserves the character degree `χ(1)`. -/
theorem coe_smul_irreducibleCharacters_apply_one (lam : quotientIrr k hH)
    (χ : irreducibleCharacters k G) :
    ((lam • χ : irreducibleCharacters k G) : G → k) 1 = (χ : G → k) 1 := by simp

/-- Twisting a primitive character by `lam : quotientIrr k hH` yields a primitive character. -/
theorem smul_mem_primitiveCharacters (lam : quotientIrr k hH)
    {χ : irreducibleCharacters k G} (hχ : (χ : G → k) ∈ primitiveCharacters k G) :
    ((lam • χ : irreducibleCharacters k G) : G → k) ∈ primitiveCharacters k G := by
  rw [mem_primitiveCharacters_iff, isPrimitiveCharacter_iff] at hχ ⊢
  refine ⟨(lam • χ).2, fun ⟨K, hKfin, hKtop, W, hWnontriv, hInd⟩ ↦ hχ.2 ?_⟩
  let W' : FDRep k K :=
    FDRep.of (Representation.charTwist ((inflateUnitsHom lam⁻¹).comp K.subtype) W.ρ)
  have : Nontrivial W' := hWnontriv; refine ⟨K, hKfin, hKtop, W', inferInstance, ?_⟩
  have hW'char : W'.character =
      (fun s : K ↦ (lam⁻¹).1 (QuotientGroup.mk (s : G))) * W.character :=
    funext fun s ↦ by rw [FDRep.character_of, Representation.char_charTwist]; rfl
  rw [hW'char, Subgroup.indClassFun_comp_subtype_mul K (inflate_mem_classFunction lam⁻¹), hInd]
  funext g; simp

/-- Primitivity of `χ : irreducibleCharacters k G` is invariant under twisting by
`lam : quotientIrr k hH`. -/
@[grind =] theorem smul_mem_primitiveCharacters_iff (lam : quotientIrr k hH)
    (χ : irreducibleCharacters k G) :
    ((lam • χ : irreducibleCharacters k G) : G → k) ∈ primitiveCharacters k G ↔
      (χ : G → k) ∈ primitiveCharacters k G :=
  ⟨fun h ↦ by simpa using smul_mem_primitiveCharacters lam⁻¹ h, smul_mem_primitiveCharacters lam⟩

/-- Twisting a quasi-primitive character by `lam : quotientIrr k hH` yields a quasi-primitive
character. -/
theorem smul_mem_quasiPrimitiveCharacters (lam : quotientIrr k hH)
    {χ : irreducibleCharacters k G} (hχ : (χ : G → k) ∈ quasiPrimitiveCharacters k G) :
    ((lam • χ : irreducibleCharacters k G) : G → k) ∈ quasiPrimitiveCharacters k G := by
  rw [mem_quasiPrimitiveCharacters_iff, isQuasiPrimitiveCharacter_iff] at hχ ⊢
  refine ⟨(lam • χ).2, fun N hN ↦ ?_⟩
  obtain ⟨e, φ, he, hφ, hres⟩ := hχ.2 N hN
  obtain ⟨d, σ, hσ, rfl⟩ := mem_irreducibleCharacters_iff.mp hφ
  refine ⟨e, (Representation.charTwist ((inflateUnitsHom lam).comp N.subtype) σ).character, he,
    mem_irreducibleCharacters_iff.mpr ⟨d, _, inferInstance, rfl⟩, funext fun n ↦ ?_⟩
  have hn := congrFun hres n; simp only [Function.comp_apply, Pi.smul_apply] at hn ⊢
  rw [coe_smul_irreducibleCharacters_apply, hn, Representation.char_charTwist,
    MonoidHom.comp_apply, coe_inflateUnitsHom_apply, Subgroup.coe_subtype, mul_smul_comm]

/-- Quasi-primitivity of `χ : irreducibleCharacters k G` is invariant under twisting by
`lam : quotientIrr k hH`. -/
@[grind =] theorem smul_mem_quasiPrimitiveCharacters_iff (lam : quotientIrr k hH)
    (χ : irreducibleCharacters k G) :
    ((lam • χ : irreducibleCharacters k G) : G → k) ∈ quasiPrimitiveCharacters k G ↔
      (χ : G → k) ∈ quasiPrimitiveCharacters k G :=
  ⟨fun h ↦ by simpa using smul_mem_quasiPrimitiveCharacters lam⁻¹ h,
    smul_mem_quasiPrimitiveCharacters lam⟩

/-- Induced action of `Papers.arxiv_2305_18574.quotientIrr k hH` on
`↥(TauCeti.primitiveCharacters k G)`. -/
instance instMulActionQuotientIrrPrimitiveCharacters :
    MulAction (quotientIrr k hH) ↥(primitiveCharacters k G) where
  smul lam χ := ⟨fun g ↦ lam.1 (QuotientGroup.mk g) * χ.1 g, by
    exact smul_mem_primitiveCharacters lam
      (χ := ⟨χ.1, (mem_primitiveCharacters_iff.mp χ.2).1⟩) χ.2⟩
  one_smul χ := Subtype.ext (funext fun g ↦ one_mul (χ.1 g))
  mul_smul _ _ _ := Subtype.ext (funext fun _ ↦ mul_assoc _ _ _)
@[simp, grind =] theorem coe_smul_primitiveCharacters_apply (lam : quotientIrr k hH)
    (χ : primitiveCharacters k G) (g : G) :
    ((lam • χ : primitiveCharacters k G) : G → k) g =
      lam.1 (QuotientGroup.mk g) * (χ : G → k) g := rfl
@[simp] theorem setInclusion_primitiveCharacters_smul
    (hsub : primitiveCharacters k G ⊆ irreducibleCharacters k G)
    (lam : quotientIrr k hH) (χ : primitiveCharacters k G) :
    Set.inclusion hsub (lam • χ) = lam • Set.inclusion hsub χ := by ext g; simp
@[simp] theorem stabilizer_primitiveCharacters (χ : primitiveCharacters k G) :
    MulAction.stabilizer (quotientIrr k hH) χ =
      MulAction.stabilizer (quotientIrr k hH)
        (⟨χ.1, (mem_primitiveCharacters_iff.mp χ.2).1⟩ : irreducibleCharacters k G) := by
  ext lam; simp [MulAction.mem_stabilizer_iff, Subtype.ext_iff, funext_iff]

/-- Induced action of `Papers.arxiv_2305_18574.quotientIrr k hH` on
`↥(TauCeti.quasiPrimitiveCharacters k G)`. -/
instance instMulActionQuotientIrrQuasiPrimitiveCharacters :
    MulAction (quotientIrr k hH) ↥(quasiPrimitiveCharacters k G) where
  smul lam χ := ⟨fun g ↦ lam.1 (QuotientGroup.mk g) * χ.1 g, by
    exact smul_mem_quasiPrimitiveCharacters lam
      (χ := ⟨χ.1, (mem_quasiPrimitiveCharacters_iff.mp χ.2).1⟩) χ.2⟩
  one_smul χ := Subtype.ext (funext fun g ↦ one_mul (χ.1 g))
  mul_smul _ _ _ := Subtype.ext (funext fun _ ↦ mul_assoc _ _ _)
@[simp, grind =] theorem coe_smul_quasiPrimitiveCharacters_apply (lam : quotientIrr k hH)
    (χ : quasiPrimitiveCharacters k G) (g : G) :
    ((lam • χ : quasiPrimitiveCharacters k G) : G → k) g =
      lam.1 (QuotientGroup.mk g) * (χ : G → k) g := rfl
@[simp] theorem setInclusion_quasiPrimitiveCharacters_smul
    (hsub : quasiPrimitiveCharacters k G ⊆ irreducibleCharacters k G)
    (lam : quotientIrr k hH) (χ : quasiPrimitiveCharacters k G) :
    Set.inclusion hsub (lam • χ) = lam • Set.inclusion hsub χ := by ext g; simp
@[simp] theorem stabilizer_quasiPrimitiveCharacters (χ : quasiPrimitiveCharacters k G) :
    MulAction.stabilizer (quotientIrr k hH) χ =
      MulAction.stabilizer (quotientIrr k hH)
        (⟨χ.1, (mem_quasiPrimitiveCharacters_iff.mp χ.2).1⟩ : irreducibleCharacters k G) := by
  ext lam; simp [MulAction.mem_stabilizer_iff, Subtype.ext_iff, funext_iff]

/-- If `vanishingOffSubgroup χ ≤ H`, then every `lam : quotientIrr k hH` fixes `χ`. -/
theorem smul_eq_self_of_vanishingOffSubgroup_le {χ : irreducibleCharacters k G}
    (hle : vanishingOffSubgroup (χ : G → k) ≤ H) (lam : quotientIrr k hH) : lam • χ = χ := by
  classical
  refine Subtype.ext (funext fun g ↦ ?_); by_cases hg : g ∈ H
  · simp [quotientIrr_apply_mk_of_mem lam hg]
  · rw [coe_smul_irreducibleCharacters_apply, vanishingOffSubgroup_le_iff.mp hle g hg, mul_zero]

/-- If `vanishingOffSubgroup χ ≤ H`, then the `quotientIrr k hH`-orbit of `χ` is `{χ}`. -/
theorem orbit_eq_singleton_of_vanishingOffSubgroup_le {χ : irreducibleCharacters k G}
    (hle : vanishingOffSubgroup (χ : G → k) ≤ H) :
    MulAction.orbit (quotientIrr k hH) χ = {χ} := by
  ext ψ; simp only [MulAction.mem_orbit_iff, Set.mem_singleton_iff]
  exact ⟨fun ⟨lam, hlam⟩ ↦ hlam.symm.trans (smul_eq_self_of_vanishingOffSubgroup_le hle lam),
    fun hψ ↦ ⟨1, by simp [hψ]⟩⟩
end Actions

end Papers.arxiv_2305_18574
