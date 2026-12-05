module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minnumol P K, P G Romeo, "On bi-ideals of
   ordered full transformation semigroups", arXiv:2312.02036, https://arxiv.org/abs/2312.02036.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02036.BiIdealRelations
public import PaperLib.GroupTheory.Semigroup.TransformationGreen

/-!
# Ordered Full Transformation Semigroups $(\mathcal{T}_X, \le)$

This module formalizes the general results of Section 3 of Minnumol P K and P G Romeo, *On bi-ideals
of ordered full transformation semigroups* (`arXiv:2312.02036`):

1. **Full transformation semigroup with natural partial order `OrdFullTrans X`**:
   - Diagram-order multiplication `(f * g).toFun x = g.toFun (f.toFun x)` modeled via
     `(Function.End X)ᵐᵒᵖ`, equipped with the natural partial order
     $f \le g \iff R(f) \subseteq R(g) \land \exists \alpha \in \mathcal{T}_X,\,
     f = \alpha f = \alpha g$.
   - Equivalence with Hartwig–Nambooripad's natural partial order `Semigroup.RegularLE`
     (`le_iff_regularLE`) and ordered regularity `OrdFullTrans.isOrdRegular`.
2. **Coincidence of Green's relations on $(\mathcal{T}_X, \le)$ and $\mathcal{T}_X$**
   (Lemmas 3.1 and 3.2):
   - `ordFullTrans_ordGreenL_iff_greenL` and `ordFullTrans_ordGreenL_iff_range_eq`.
   - `ordFullTrans_ordGreenR_iff_greenR` and `ordFullTrans_ordGreenR_iff_ker_eq`.
3. **Compatibility scope of the natural partial order on $\mathcal{T}_X$**:
   - Compiling counterexamples (`errata_ordFullTrans_not_mulRightMono` and
     `errata_ordFullTrans_not_mulLeftMono`) showing that on $\mathcal{T}_3$, the natural partial
     order fails left and right multiplication monotonicity (left monotonicity already fails for
     $|X| = 2$ in `FiniteTransformationExamples.lean`, whereas discrete-ordered
     `DiscreteOrdFullTrans X` is an ordered regular semigroup for every type $X$).
4. **Principal bi-ideals and regularity of $\mathcal{B}(\mathcal{T}_X)$**
   (Definitions 3.9–3.10 and Proposition 3.11):
   - `prop311_ordGreenL_iff_biIdealGreenLPrime`, `prop311_ordGreenL_iff_greenL`,
     `prop311_ordGreenR_iff_biIdealGreenRPrime`, `prop311_ordGreenR_iff_greenR`, and
     `isRegular_biIdeal_discreteOrdFullTrans`.

## Main declarations

- `OrdFullTrans`, `OrdFullTrans.ofFun`, `OrdFullTrans.toFun`, `OrdFullTrans.le_iff_regularLE`,
  `OrdFullTrans.isOrdRegular`.
- `ordFullTrans_ordGreenL_iff_greenL`, `ordFullTrans_ordGreenL_iff_range_eq`,
  `ordFullTrans_ordGreenR_iff_greenR`, `ordFullTrans_ordGreenR_iff_ker_eq`.
- `errata_ordFullTrans_not_mulRightMono`, `errata_ordFullTrans_not_mulLeftMono`.
- `DiscreteOrdFullTrans`, `DiscreteOrdFullTrans.isOrdRegular`,
  `prop311_ordGreenL_iff_biIdealGreenLPrime`, `prop311_ordGreenL_iff_greenL`,
  `prop311_ordGreenR_iff_biIdealGreenRPrime`, `prop311_ordGreenR_iff_greenR`,
  `isRegular_biIdeal_discreteOrdFullTrans`.

## Source correspondence

- `main.tex` (`arXiv:2312.02036`):
  - Section 3 (`\label{def1}`): natural partial order on $\mathcal{T}_X$, Lemma 3.1, Lemma 3.2,
    Definitions 3.9–3.10, Proposition 3.11, and regularity of $\mathcal{B}(\mathcal{T}_X)$. See
    `README.md#formalization-notes` for `errata_ordFullTrans_not_mulRightMono` and
    `errata_ordFullTrans_not_mulLeftMono` on $(\mathcal{T}_3, \le_{\mathrm{nat}})$ and the
    `DiscreteOrdFullTrans` resolution.
-/

@[expose] public section

namespace Papers.arxiv_2312_02036

/-! ### 1. Full Transformation Semigroup with Natural Partial Order -/

/-- The full transformation semigroup $\mathcal{T}_X$ on a type `X`, realized via
`(Function.End X)ᵐᵒᵖ` so that `(f * g).toFun x = g.toFun (f.toFun x)`, equipped with the natural
partial order. -/
@[ext]
structure OrdFullTrans (X : Type*) where
  /-- Underlying element of `(Function.End X)ᵐᵒᵖ`. -/
  toEndOp : (Function.End X)ᵐᵒᵖ

namespace OrdFullTrans

variable {X : Type*}

/-- Construct an element of `OrdFullTrans X` from a self-map `f : X → X`. -/
def ofFun (f : X → X) : OrdFullTrans X :=
  ⟨MulOpposite.op f⟩

/-- Underlying self-map `X → X` of an element of `OrdFullTrans X`. -/
def toFun (f : OrdFullTrans X) : X → X :=
  f.toEndOp.unop

@[simp, grind =] theorem toFun_ofFun (f : X → X) : (ofFun f).toFun = f := rfl

@[simp, grind =] theorem ofFun_toFun (f : OrdFullTrans X) : ofFun f.toFun = f := by
  ext; rfl

@[simp, grind =] theorem toEndOp_ofFun (f : X → X) :
    (ofFun f).toEndOp = MulOpposite.op f := rfl

instance : Semigroup (OrdFullTrans X) where
  mul f g := ⟨f.toEndOp * g.toEndOp⟩
  mul_assoc f g h := by
    ext
    exact mul_assoc f.toEndOp g.toEndOp h.toEndOp

instance : Monoid (OrdFullTrans X) where
  one := ⟨1⟩
  one_mul f := by ext; exact one_mul f.toEndOp
  mul_one f := by ext; exact mul_one f.toEndOp

@[simp, grind =] theorem toEndOp_mul (f g : OrdFullTrans X) :
    (f * g).toEndOp = f.toEndOp * g.toEndOp := rfl

@[simp, grind =] theorem toFun_mul (f g : OrdFullTrans X) (x : X) :
    (f * g).toFun x = g.toFun (f.toFun x) := rfl

@[simp, grind =] theorem toFun_one (x : X) : (1 : OrdFullTrans X).toFun x = x := rfl

/-- Multiplicative equivalence between `OrdFullTrans X` and `(Function.End X)ᵐᵒᵖ`. -/
def mulEquivEndOp (X : Type*) : OrdFullTrans X ≃* (Function.End X)ᵐᵒᵖ where
  toFun := toEndOp
  invFun a := ⟨a⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

/-- Natural partial order on $\mathcal{T}_X$:
$f \le g \iff R(f) \subseteq R(g) \land
  \exists \alpha \in \mathcal{T}_X,\, f = \alpha f = \alpha g$. -/
def natLE (f g : OrdFullTrans X) : Prop :=
  Semigroup.GreenRLE f.toEndOp g.toEndOp ∧
    ∃ α : OrdFullTrans X, f = α * f ∧ f = α * g

/-- Equivalence between `OrdFullTrans.natLE` and Hartwig–Nambooripad's natural partial order
`Semigroup.RegularLE` on `(Function.End X)ᵐᵒᵖ`. -/
theorem natLE_iff_regularLE {f g : OrdFullTrans X} :
    natLE f g ↔ Semigroup.RegularLE f.toEndOp g.toEndOp := by
  refine ⟨fun ⟨hR, α, hfαf, hfαg⟩ ↦ ?_, fun hReg ↦ ?_⟩
  · obtain ⟨v, hv⟩ := Semigroup.isRegular_endOp X f.toEndOp
    let e : (Function.End X)ᵐᵒᵖ := f.toEndOp * v * α.toEndOp
    have hαf : α.toEndOp * f.toEndOp = f.toEndOp := congrArg toEndOp hfαf.symm
    have hαg : α.toEndOp * g.toEndOp = f.toEndOp := congrArg toEndOp hfαg.symm
    have he_idem : IsIdempotentElem e := by
      rw [IsIdempotentElem]
      calc (f.toEndOp * v * α.toEndOp) * (f.toEndOp * v * α.toEndOp) =
            (f.toEndOp * v * (α.toEndOp * f.toEndOp)) * v * α.toEndOp := by simp only [mul_assoc]
        _ = (f.toEndOp * v * f.toEndOp) * v * α.toEndOp := by rw [hαf]
        _ = f.toEndOp * v * α.toEndOp := by rw [hv]
    have heR : Semigroup.GreenR e f.toEndOp := by
      refine ⟨⟨v * α.toEndOp, (WithOne.coe_mul _ _).symm.trans
          (congrArg _ (mul_assoc _ _ _))⟩, ⟨f.toEndOp, ?_⟩⟩
      rw [← WithOne.coe_mul]
      simp only [e, mul_assoc]
      rw [hαf, ← mul_assoc f.toEndOp, hv]
    have hfeg : f.toEndOp = e * g.toEndOp := by
      calc f.toEndOp = f.toEndOp * v * f.toEndOp := hv.symm
        _ = f.toEndOp * v * (α.toEndOp * g.toEndOp) := by rw [hαg]
        _ = e * g.toEndOp := by simp only [e, mul_assoc]
    exact (Semigroup.regularLE_iff_exists_greenR_mul (Semigroup.isRegular_endOp X)).mpr
      ⟨hR, e, he_idem, heR, hfeg⟩
  · obtain ⟨e, α, _, hα_idem, hge, hαg⟩ := hReg
    refine ⟨⟨e, (WithOne.coe_mul _ _).symm.trans (congrArg _ hge.symm)⟩, ⟨α⟩, ?_, ?_⟩
    · ext
      change f.toEndOp = α * f.toEndOp
      rw [hαg, ← mul_assoc, hα_idem.eq]
    · ext
      exact hαg

instance : PartialOrder (OrdFullTrans X) where
  le := natLE
  le_refl f := natLE_iff_regularLE.mpr
    (Semigroup.RegularLE.refl (Semigroup.isRegular_endOp X) f.toEndOp)
  le_trans _ _ _ hab hbc := natLE_iff_regularLE.mpr
    (Semigroup.RegularLE.trans (Semigroup.isRegular_endOp X)
      (natLE_iff_regularLE.mp hab) (natLE_iff_regularLE.mp hbc))
  le_antisymm _ _ hab hba := OrdFullTrans.ext
    (Semigroup.RegularLE.antisymm (natLE_iff_regularLE.mp hab) (natLE_iff_regularLE.mp hba))

/-- Characterization of the natural partial order on `OrdFullTrans X` via `Semigroup.RegularLE`. -/
theorem le_iff_regularLE {f g : OrdFullTrans X} :
    f ≤ g ↔ Semigroup.RegularLE f.toEndOp g.toEndOp :=
  natLE_iff_regularLE

/-- Every `OrdFullTrans X` is ordered regular (`∀ f, ∃ x, f ≤ f * x * f`). -/
theorem isOrdRegular (X : Type*) : IsOrdRegular (OrdFullTrans X) := by
  intro f
  obtain ⟨x, hx⟩ := Semigroup.isRegular_endOp X f.toEndOp
  refine ⟨⟨x⟩, ?_⟩
  have heq : f * ⟨x⟩ * f = f := OrdFullTrans.ext hx
  rw [heq]

end OrdFullTrans

/-! ### 2. Lemmas 3.1 and 3.2: Green's Relations on $(\mathcal{T}_X, \le)$ -/

section TransformationGreens

variable {X : Type*}

/-- Lemma 3.1: for $f, g \in (\mathcal{T}_X, \le)$, $f \mathrel{\mathscr{L}} g$ in the ordered
full transformation semigroup if and only if $f \mathrel{\mathscr{L}} g$ in $\mathcal{T}_X$. -/
theorem ordFullTrans_ordGreenL_iff_greenL {f g : OrdFullTrans X} :
    OrdGreenL f g ↔ Semigroup.GreenL f.toEndOp g.toEndOp := by
  refine ⟨fun hfg ↦ ?_, fun hfg ↦ ?_⟩
  · have hf : f ∈ principalLeftIdeal g := hfg ▸ self_mem_principalLeftIdeal f
    have hg : g ∈ principalLeftIdeal f := hfg.symm ▸ self_mem_principalLeftIdeal g
    rw [principalLeftIdeal_eq_lowerClosure_mul (OrdFullTrans.isOrdRegular X)] at hf hg
    rcases hf with ⟨_, ⟨x, _, _, rfl, rfl⟩, hxfg⟩
    rcases hg with ⟨_, ⟨y, _, _, rfl, rfl⟩, hygf⟩
    obtain ⟨_, α, _, hfαxg⟩ := hxfg
    obtain ⟨_, β, _, hgβyf⟩ := hygf
    refine ⟨⟨α.toEndOp * x.toEndOp, (WithOne.coe_mul _ _).symm.trans
        (congrArg _ ((mul_assoc _ _ _).trans
          (congrArg OrdFullTrans.toEndOp hfαxg).symm))⟩,
      ⟨β.toEndOp * y.toEndOp, (WithOne.coe_mul _ _).symm.trans
        (congrArg _ ((mul_assoc _ _ _).trans
          (congrArg OrdFullTrans.toEndOp hgβyf).symm))⟩⟩
  · rcases hfg with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨x, hfx⟩ : ∃ x : OrdFullTrans X, f = x * g := by
      cases u with
      | one =>
        rw [one_mul, WithOne.coe_inj] at hu
        exact ⟨1, OrdFullTrans.ext (hu.symm.trans (one_mul _).symm)⟩
      | coe x =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
        exact ⟨⟨x⟩, OrdFullTrans.ext hu.symm⟩
    obtain ⟨y, hgy⟩ : ∃ y : OrdFullTrans X, g = y * f := by
      cases v with
      | one =>
        rw [one_mul, WithOne.coe_inj] at hv
        exact ⟨1, OrdFullTrans.ext (hv.symm.trans (one_mul _).symm)⟩
      | coe y =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
        exact ⟨⟨y⟩, OrdFullTrans.ext hv.symm⟩
    ext t
    simp only [mem_principalLeftIdeal_iff]
    refine ⟨?_, ?_⟩
    · rintro (htf | ⟨s, htsf⟩)
      · rw [hfx] at htf
        exact Or.inr ⟨x, htf⟩
      · rw [hfx, ← mul_assoc] at htsf
        exact Or.inr ⟨s * x, htsf⟩
    · rintro (htg | ⟨s, htsg⟩)
      · rw [hgy] at htg
        exact Or.inr ⟨y, htg⟩
      · rw [hgy, ← mul_assoc] at htsg
        exact Or.inr ⟨s * y, htsg⟩

/-- Lemma 3.1 (range form): in $(\mathcal{T}_X, \le)$, $f \mathrel{\mathscr{L}} g$ if and only
if $\mathrm{range}(f) = \mathrm{range}(g)$. -/
theorem ordFullTrans_ordGreenL_iff_range_eq {f g : OrdFullTrans X} :
    OrdGreenL f g ↔ Set.range f.toFun = Set.range g.toFun :=
  ordFullTrans_ordGreenL_iff_greenL.trans Semigroup.endOp_greenL_iff_range_eq

/-- Lemma 3.2: for $f, g \in (\mathcal{T}_X, \le)$, $f \mathrel{\mathscr{R}} g$ in the ordered
full transformation semigroup if and only if $f \mathrel{\mathscr{R}} g$ in $\mathcal{T}_X$. -/
theorem ordFullTrans_ordGreenR_iff_greenR {f g : OrdFullTrans X} :
    OrdGreenR f g ↔ Semigroup.GreenR f.toEndOp g.toEndOp := by
  refine ⟨fun hfg ↦ ?_, fun hfg ↦ ?_⟩
  · have hf : f ∈ principalRightIdeal g := hfg ▸ self_mem_principalRightIdeal f
    have hg : g ∈ principalRightIdeal f := hfg.symm ▸ self_mem_principalRightIdeal g
    rw [principalRightIdeal_eq_lowerClosure_mul (OrdFullTrans.isOrdRegular X)] at hf hg
    rcases hf with ⟨_, ⟨_, rfl, u, _, rfl⟩, hfgu⟩
    rcases hg with ⟨_, ⟨_, rfl, v, _, rfl⟩, hgfv⟩
    refine ⟨hfgu.1.trans ⟨u.toEndOp, (WithOne.coe_mul _ _).symm⟩,
      hgfv.1.trans ⟨v.toEndOp, (WithOne.coe_mul _ _).symm⟩⟩
  · rcases hfg with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
    obtain ⟨x, hfx⟩ : ∃ x : OrdFullTrans X, f = g * x := by
      cases u with
      | one =>
        rw [mul_one, WithOne.coe_inj] at hu
        exact ⟨1, OrdFullTrans.ext (hu.symm.trans (mul_one _).symm)⟩
      | coe x =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
        exact ⟨⟨x⟩, OrdFullTrans.ext hu.symm⟩
    obtain ⟨y, hgy⟩ : ∃ y : OrdFullTrans X, g = f * y := by
      cases v with
      | one =>
        rw [mul_one, WithOne.coe_inj] at hv
        exact ⟨1, OrdFullTrans.ext (hv.symm.trans (mul_one _).symm)⟩
      | coe y =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
        exact ⟨⟨y⟩, OrdFullTrans.ext hv.symm⟩
    ext t
    simp only [mem_principalRightIdeal_iff]
    refine ⟨?_, ?_⟩
    · rintro (htf | ⟨s, htfs⟩)
      · rw [hfx] at htf
        exact Or.inr ⟨x, htf⟩
      · rw [hfx, mul_assoc] at htfs
        exact Or.inr ⟨x * s, htfs⟩
    · rintro (htg | ⟨s, htgs⟩)
      · rw [hgy] at htg
        exact Or.inr ⟨y, htg⟩
      · rw [hgy, mul_assoc] at htgs
        exact Or.inr ⟨y * s, htgs⟩

/-- Lemma 3.2 (kernel form): in $(\mathcal{T}_X, \le)$, $f \mathrel{\mathscr{R}} g$ if and only
if $\ker(f) = \ker(g)$. -/
theorem ordFullTrans_ordGreenR_iff_ker_eq {f g : OrdFullTrans X} :
    OrdGreenR f g ↔ Setoid.ker f.toFun = Setoid.ker g.toFun :=
  ordFullTrans_ordGreenR_iff_greenR.trans Semigroup.endOp_greenR_iff_ker_eq

end TransformationGreens

/-! ### 3. Non-Monotonicity of Natural Partial Order on $\mathcal{T}_3$ -/

section NaturalOrderNonMonotone

private def fin3Proj011 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 1

private def fin3Fold010 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 1
  | 2 => 0

private def fin3Map022 : Fin 3 → Fin 3
  | 0 => 0
  | 1 => 2
  | 2 => 2

/-- On $(\mathcal{T}_3, \le_{\mathrm{nat}})$, the natural partial order fails right-multiplication
compatibility: $(0, 1, 1) \le (0, 1, 2)$, yet $(0, 1, 1)(0, 1, 0) \not\le (0, 1, 2)(0, 1, 0)$. -/
theorem errata_ordFullTrans_not_mulRightMono :
    ∃ f g h : OrdFullTrans (Fin 3), f ≤ g ∧ ¬ (f * h ≤ g * h) := by
  let f : OrdFullTrans (Fin 3) := OrdFullTrans.ofFun fin3Proj011
  let g : OrdFullTrans (Fin 3) := 1
  let h : OrdFullTrans (Fin 3) := OrdFullTrans.ofFun fin3Fold010
  have hff : f = f * f := by
    ext; apply MulOpposite.unop_injective; funext x; fin_cases x <;> rfl
  have hfg : f = f * g := by
    ext; apply MulOpposite.unop_injective; funext x; rfl
  refine ⟨f, g, h, ?_, ?_⟩
  · exact ⟨⟨f.toEndOp, (WithOne.coe_mul _ _).symm.trans
        (congrArg _ (congrArg OrdFullTrans.toEndOp hfg))⟩, f, hff, hfg⟩
  · rintro ⟨⟨u, hu⟩, _⟩
    cases u with
    | one =>
      rw [mul_one, WithOne.coe_inj] at hu
      have h2 := congrFun (congrArg MulOpposite.unop hu) 2
      change (g * h).toFun 2 = (f * h).toFun 2 at h2
      simp [f, g, h, fin3Proj011, fin3Fold010] at h2
    | coe u =>
      rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
      have h0 := congrFun (congrArg MulOpposite.unop hu) 0
      have h2 := congrFun (congrArg MulOpposite.unop hu) 2
      change u.unop ((g * h).toFun 0) = (f * h).toFun 0 at h0
      change u.unop ((g * h).toFun 2) = (f * h).toFun 2 at h2
      have hgh02 : (g * h).toFun 0 = (g * h).toFun 2 := rfl
      rw [hgh02, h2] at h0
      simp [f, h, fin3Proj011, fin3Fold010] at h0

/-- On $(\mathcal{T}_3, \le_{\mathrm{nat}})$, the natural partial order fails left-multiplication
compatibility: $(0, 1, 1) \le (0, 1, 2)$, yet $(0, 2, 2)(0, 1, 1) \not\le (0, 2, 2)(0, 1, 2)$. -/
theorem errata_ordFullTrans_not_mulLeftMono :
    ∃ f g h : OrdFullTrans (Fin 3), f ≤ g ∧ ¬ (h * f ≤ h * g) := by
  let f : OrdFullTrans (Fin 3) := OrdFullTrans.ofFun fin3Proj011
  let g : OrdFullTrans (Fin 3) := 1
  let h : OrdFullTrans (Fin 3) := OrdFullTrans.ofFun fin3Map022
  have hff : f = f * f := by
    ext; apply MulOpposite.unop_injective; funext x; fin_cases x <;> rfl
  have hfg : f = f * g := by
    ext; apply MulOpposite.unop_injective; funext x; rfl
  refine ⟨f, g, h, ?_, ?_⟩
  · exact ⟨⟨f.toEndOp, (WithOne.coe_mul _ _).symm.trans
        (congrArg _ (congrArg OrdFullTrans.toEndOp hfg))⟩, f, hff, hfg⟩
  · rintro ⟨_, α, _, hfαg⟩
    have h2 := congrArg (fun k : OrdFullTrans (Fin 3) ↦ k.toFun 2) hfαg
    simp only [OrdFullTrans.toFun_mul] at h2
    have hmem : (h * f).toFun 2 ∈ Set.range h.toFun := ⟨α.toFun 2, h2.symm⟩
    rcases hmem with ⟨w, hw⟩
    fin_cases w <;> simp [h, f, fin3Map022, fin3Proj011] at hw

end NaturalOrderNonMonotone

/-! ### 4. Ordered Full Transformation Semigroup $\mathcal{T}_X$ and Proposition 3.11 -/

/-- The full transformation semigroup $\mathcal{T}_X$ equipped with the discrete partial order
$f \le g \iff f = g$, which is an ordered regular semigroup for every type `X : Type*`. -/
@[ext]
structure DiscreteOrdFullTrans (X : Type*) where
  /-- Underlying element of `(Function.End X)ᵐᵒᵖ`. -/
  toEndOp : (Function.End X)ᵐᵒᵖ

namespace DiscreteOrdFullTrans

variable {X : Type*}

/-- Construct an element of `DiscreteOrdFullTrans X` from a self-map `f : X → X`. -/
def ofFun (f : X → X) : DiscreteOrdFullTrans X :=
  ⟨MulOpposite.op f⟩

/-- Underlying self-map `X → X` of an element of `DiscreteOrdFullTrans X`. -/
def toFun (f : DiscreteOrdFullTrans X) : X → X :=
  f.toEndOp.unop

@[simp, grind =] theorem toFun_ofFun (f : X → X) : (ofFun f).toFun = f := rfl

@[simp, grind =] theorem ofFun_toFun (f : DiscreteOrdFullTrans X) : ofFun f.toFun = f := by
  ext; rfl

@[simp, grind =] theorem toEndOp_ofFun (f : X → X) :
    (ofFun f).toEndOp = MulOpposite.op f := rfl

instance : Semigroup (DiscreteOrdFullTrans X) where
  mul f g := ⟨f.toEndOp * g.toEndOp⟩
  mul_assoc f g h := by
    ext
    exact mul_assoc f.toEndOp g.toEndOp h.toEndOp

instance : Monoid (DiscreteOrdFullTrans X) where
  one := ⟨1⟩
  one_mul f := by ext; exact one_mul f.toEndOp
  mul_one f := by ext; exact mul_one f.toEndOp

@[simp, grind =] theorem toEndOp_mul (f g : DiscreteOrdFullTrans X) :
    (f * g).toEndOp = f.toEndOp * g.toEndOp := rfl

@[simp, grind =] theorem toFun_mul (f g : DiscreteOrdFullTrans X) (x : X) :
    (f * g).toFun x = g.toFun (f.toFun x) := rfl

instance : PartialOrder (DiscreteOrdFullTrans X) where
  le f g := f = g
  le_refl _ := rfl
  le_trans _ _ _ := Eq.trans
  le_antisymm _ _ h _ := h

instance : MulLeftMono (DiscreteOrdFullTrans X) where
  elim _ _ _ h := h ▸ rfl

instance : MulRightMono (DiscreteOrdFullTrans X) where
  elim _ _ _ h := h ▸ rfl

/-- `DiscreteOrdFullTrans X` is ordered regular for every type `X : Type*`. -/
theorem isOrdRegular (X : Type*) : IsOrdRegular (DiscreteOrdFullTrans X) := by
  intro f
  obtain ⟨x, hx⟩ := Semigroup.isRegular_endOp X f.toEndOp
  exact ⟨⟨x⟩, DiscreteOrdFullTrans.ext hx.symm⟩

/-- In `DiscreteOrdFullTrans X`, `OrdGreenL f g` coincides with `Semigroup.GreenL` and hence with
`Set.range f.toFun = Set.range g.toFun`. -/
theorem ordGreenL_iff_range_eq {f g : DiscreteOrdFullTrans X} :
    OrdGreenL f g ↔ Set.range f.toFun = Set.range g.toFun := by
  change OrdGreenL f g ↔ Set.range f.toEndOp.unop = Set.range g.toEndOp.unop
  rw [ordGreenL_iff_exists_le_mul (isOrdRegular X), ← Semigroup.endOp_greenL_iff_range_eq,
    Semigroup.greenL_iff, Semigroup.greenLLE_monoid_iff, Semigroup.greenLLE_monoid_iff]
  refine ⟨fun ⟨x, y, hfx, hgy⟩ ↦ ⟨⟨x.toEndOp, congrArg toEndOp hfx.symm⟩,
      ⟨y.toEndOp, congrArg toEndOp hgy.symm⟩⟩,
    fun ⟨⟨x, hfx⟩, ⟨y, hgy⟩⟩ ↦ ⟨⟨x⟩, ⟨y⟩, DiscreteOrdFullTrans.ext hfx.symm,
      DiscreteOrdFullTrans.ext hgy.symm⟩⟩

/-- In `DiscreteOrdFullTrans X`, `OrdGreenR f g` coincides with `Semigroup.GreenR` and hence with
`Setoid.ker f.toFun = Setoid.ker g.toFun`. -/
theorem ordGreenR_iff_ker_eq {f g : DiscreteOrdFullTrans X} :
    OrdGreenR f g ↔ Setoid.ker f.toFun = Setoid.ker g.toFun := by
  change OrdGreenR f g ↔ Setoid.ker f.toEndOp.unop = Setoid.ker g.toEndOp.unop
  rw [ordGreenR_iff_exists_le_mul (isOrdRegular X), ← Semigroup.endOp_greenR_iff_ker_eq,
    Semigroup.greenR_iff, Semigroup.greenRLE_monoid_iff, Semigroup.greenRLE_monoid_iff]
  refine ⟨fun ⟨u, v, hfu, hgv⟩ ↦ ⟨⟨u.toEndOp, congrArg toEndOp hfu.symm⟩,
      ⟨v.toEndOp, congrArg toEndOp hgv.symm⟩⟩,
    fun ⟨⟨u, hfu⟩, ⟨v, hgv⟩⟩ ↦ ⟨⟨u⟩, ⟨v⟩, DiscreteOrdFullTrans.ext hfu.symm,
      DiscreteOrdFullTrans.ext hgv.symm⟩⟩

end DiscreteOrdFullTrans

section Proposition311

variable {X : Type*}

/-- Proposition 3.11 (first equivalence): for $f, g \in \mathcal{T}_X$,
$f \mathrel{\mathscr{L}_{\mathcal{T}_X}} g \iff B(f) \mathrel{\mathscr{L}'} B(g)$. -/
theorem prop311_ordGreenL_iff_biIdealGreenLPrime {f g : DiscreteOrdFullTrans X} :
    OrdGreenL f g ↔ BiIdealGreenLPrime (principalBiIdeal f) (principalBiIdeal g) := by
  classical
  refine ⟨fun hfg ↦ ?_, fun h ↦ ?_⟩
  · have hrange : Set.range f.toFun = Set.range g.toFun :=
      DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mp hfg
    have hside : ∀ {a b : DiscreteOrdFullTrans X},
        Set.range a.toFun = Set.range b.toFun →
        ∀ t ∈ principalBiIdeal a, ∃ t' ∈ principalBiIdeal b, OrdGreenL t t' := by
      intro a b hab t ht
      rcases (mem_principalBiIdeal_iff_of_isOrdRegular
        (DiscreteOrdFullTrans.isOrdRegular X)).mp ht with ⟨h, hta⟩
      cases isEmpty_or_nonempty X with
      | inl hempty =>
        have htb : t = b := by
          ext; apply MulOpposite.unop_injective; funext x; exact hempty.elim x
        exact ⟨b, self_mem_principalBiIdeal b, htb ▸ rfl⟩
      | inr hne =>
        obtain ⟨x₀⟩ := hne
        have hsub : Set.range t.toFun ⊆ Set.range b.toFun := by
          rw [← hab]
          rintro _ ⟨x, rfl⟩
          exact ⟨h.toFun (a.toFun x), by rw [hta]; rfl⟩
        have ht₀ : t.toFun x₀ ∈ Set.range b.toFun := hsub ⟨x₀, rfl⟩
        let y : X → X := fun z ↦
          if hz : z ∈ Set.range t.toFun then Classical.choose (hsub hz)
          else Classical.choose ht₀
        let t' : DiscreteOrdFullTrans X := b * DiscreteOrdFullTrans.ofFun y * b
        refine ⟨t', mem_principalBiIdeal_iff.mpr
          (Or.inr ⟨DiscreteOrdFullTrans.ofFun y, le_rfl⟩), ?_⟩
        rw [DiscreteOrdFullTrans.ordGreenL_iff_range_eq]
        ext z
        refine ⟨?_, ?_⟩
        · intro hz
          have hzb : z ∈ Set.range b.toFun := hsub hz
          obtain ⟨w, hw⟩ := hzb
          refine ⟨w, ?_⟩
          change b.toFun (y (b.toFun w)) = z
          rw [hw]
          simp only [y, hz, ↓reduceDIte]
          exact Classical.choose_spec (hsub hz)
        · rintro ⟨x, rfl⟩
          change b.toFun (y (b.toFun x)) ∈ Set.range t.toFun
          by_cases hbx : b.toFun x ∈ Set.range t.toFun
          · simp only [y, hbx, ↓reduceDIte]
            rw [Classical.choose_spec (hsub hbx)]
            exact hbx
          · simp only [y, hbx, ↓reduceDIte]
            rw [Classical.choose_spec ht₀]
            exact ⟨x₀, rfl⟩
    exact ⟨hside hrange, fun b' hb' ↦
      let ⟨a', ha', hL⟩ := hside hrange.symm b' hb'
      ⟨a', ha', hL.symm⟩⟩
  · exact (greenL_principalBiIdeal_iff_ordGreenL (DiscreteOrdFullTrans.isOrdRegular X)).mp
      (biIdealGreenLPrime_principalBiIdeal_implies_greenL
        (DiscreteOrdFullTrans.isOrdRegular X) h)

/-- Proposition 3.11 (second equivalence): for $f, g \in \mathcal{T}_X$,
$f \mathrel{\mathscr{L}_{\mathcal{T}_X}} g \iff
  B(f) \mathrel{\mathscr{L}_{\mathcal{B}(\mathcal{T}_X)}} B(g)$. -/
theorem prop311_ordGreenL_iff_greenL {f g : DiscreteOrdFullTrans X} :
    OrdGreenL f g ↔ Semigroup.GreenL (principalBiIdeal f) (principalBiIdeal g) :=
  (greenL_principalBiIdeal_iff_ordGreenL (DiscreteOrdFullTrans.isOrdRegular X)).symm

/-- Dual of Proposition 3.11 (first equivalence): for $f, g \in \mathcal{T}_X$,
$f \mathrel{\mathscr{R}_{\mathcal{T}_X}} g \iff B(f) \mathrel{\mathscr{R}'} B(g)$. -/
theorem prop311_ordGreenR_iff_biIdealGreenRPrime {f g : DiscreteOrdFullTrans X} :
    OrdGreenR f g ↔ BiIdealGreenRPrime (principalBiIdeal f) (principalBiIdeal g) := by
  classical
  refine ⟨fun hfg ↦ ?_, fun h ↦ ?_⟩
  · have hker : Setoid.ker f.toFun = Setoid.ker g.toFun :=
      DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mp hfg
    have hside : ∀ {a b : DiscreteOrdFullTrans X},
        Setoid.ker a.toFun = Setoid.ker b.toFun →
        ∀ t ∈ principalBiIdeal a, ∃ t' ∈ principalBiIdeal b, OrdGreenR t t' := by
      intro a b hab t ht
      rcases (mem_principalBiIdeal_iff_of_isOrdRegular
        (DiscreteOrdFullTrans.isOrdRegular X)).mp ht with ⟨h, hta⟩
      have hkert : Setoid.ker b.toFun ≤ Setoid.ker t.toFun := by
        rw [← hab]
        intro x₁ x₂ hx
        change t.toFun x₁ = t.toFun x₂
        rw [hta]
        change a.toFun (h.toFun (a.toFun x₁)) = a.toFun (h.toFun (a.toFun x₂))
        rw [show a.toFun x₁ = a.toFun x₂ from hx]
      let y : X → X := fun z ↦
        if hz : z ∈ Set.range b.toFun then
          Classical.choose (⟨Classical.choose hz, rfl⟩ :
            t.toFun (Classical.choose hz) ∈ Set.range t.toFun)
        else z
      let t' : DiscreteOrdFullTrans X := b * DiscreteOrdFullTrans.ofFun y * b
      refine ⟨t', mem_principalBiIdeal_iff.mpr
        (Or.inr ⟨DiscreteOrdFullTrans.ofFun y, le_rfl⟩), ?_⟩
      rw [DiscreteOrdFullTrans.ordGreenR_iff_ker_eq]
      ext x₁ x₂
      have hy_spec : ∀ x : X,
          t.toFun (y (b.toFun x)) = t.toFun x := by
        intro x
        have hbx : b.toFun x ∈ Set.range b.toFun := ⟨x, rfl⟩
        simp only [y, hbx, ↓reduceDIte]
        have hw : b.toFun (Classical.choose hbx) = b.toFun x := Classical.choose_spec hbx
        have htw : t.toFun (Classical.choose hbx) = t.toFun x := hkert hw
        exact (Classical.choose_spec (⟨Classical.choose hbx, rfl⟩ :
          t.toFun (Classical.choose hbx) ∈ Set.range t.toFun)).trans htw
      change t.toFun x₁ = t.toFun x₂ ↔ b.toFun (y (b.toFun x₁)) = b.toFun (y (b.toFun x₂))
      refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
      · have hbx₁ : b.toFun x₁ ∈ Set.range b.toFun := ⟨x₁, rfl⟩
        have hbx₂ : b.toFun x₂ ∈ Set.range b.toFun := ⟨x₂, rfl⟩
        have htw_eq : t.toFun (Classical.choose hbx₁) = t.toFun (Classical.choose hbx₂) := by
          rw [hkert (Classical.choose_spec hbx₁), hkert (Classical.choose_spec hbx₂), hEq]
        have hy_eq : y (b.toFun x₁) = y (b.toFun x₂) := by
          simp only [y, hbx₁, hbx₂, ↓reduceDIte]
          congr 2
          funext w
          exact propext ⟨fun h ↦ h.trans htw_eq, fun h ↦ h.trans htw_eq.symm⟩
        exact congrArg b.toFun hy_eq
      · have h1 := hkert hEq
        change t.toFun (y (b.toFun x₁)) = t.toFun (y (b.toFun x₂)) at h1
        rwa [hy_spec x₁, hy_spec x₂] at h1
    exact ⟨hside hker, fun b' hb' ↦
      let ⟨a', ha', hR⟩ := hside hker.symm b' hb'
      ⟨a', ha', hR.symm⟩⟩
  · exact (greenR_principalBiIdeal_iff_ordGreenR (DiscreteOrdFullTrans.isOrdRegular X)).mp
      (biIdealGreenRPrime_principalBiIdeal_implies_greenR
        (DiscreteOrdFullTrans.isOrdRegular X) h)

/-- Dual of Proposition 3.11 (second equivalence): for $f, g \in \mathcal{T}_X$,
$f \mathrel{\mathscr{R}_{\mathcal{T}_X}} g \iff
  B(f) \mathrel{\mathscr{R}_{\mathcal{B}(\mathcal{T}_X)}} B(g)$. -/
theorem prop311_ordGreenR_iff_greenR {f g : DiscreteOrdFullTrans X} :
    OrdGreenR f g ↔ Semigroup.GreenR (principalBiIdeal f) (principalBiIdeal g) :=
  (greenR_principalBiIdeal_iff_ordGreenR (DiscreteOrdFullTrans.isOrdRegular X)).symm

/-- Concluding theorem of Section 3: the semigroup of bi-ideals $\mathcal{B}(\mathcal{T}_X)$ is
von Neumann regular for every type `X : Type*`. -/
theorem isRegular_biIdeal_discreteOrdFullTrans (X : Type*) :
    Semigroup.IsRegular (BiIdeal (DiscreteOrdFullTrans X)) :=
  isOrdRegular_iff_isRegular_biIdeal.mp (DiscreteOrdFullTrans.isOrdRegular X)

end Proposition311

end Papers.arxiv_2312_02036
