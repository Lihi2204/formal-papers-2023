module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v2. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Defs
public import Papers.arxiv_2302_10387.IsogenyStep
public import Papers.arxiv_2302_10387.JellyfishGraph
import Mathlib.Data.Set.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Papers.arxiv_2302_10387.IsogenyPeriod
import Papers.arxiv_2302_10387.LegendreCurves
import Papers.arxiv_2302_10387.LegendreLambdas
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange

/-!
# Jellyfish Sizes, Multiplicities, and Proof of Theorem 1.3

This module proves **Theorem 1.3 (`thm: jellysize`)** and the remark immediately following Example
$q = 271$ in McSpirit and Ono (`arXiv:2302.10387`) under standard Lean axioms:

1. **Order isomorphism and class-order transfer**: the variable-change isomorphism between
   `agmCurve v` and `legendreCurve v.legendreParam` induces an isomorphism of quadratic
   endomorphism orders `agmCurveOrderEquivLegendreCurve` and preserves `orderOf [𝔭₂]` in
   `Pic O` across `agmCurve (agmStep hnsq v)`, `agmCurve v`, and `legendreCurve v.legendreParam`.
2. **Fiber characterization of `jellyfishCurveSet`**: two jellyfish have the same set of
   `F`-isomorphism classes of Legendre curves if and only if they lie in the same `Fˣ`-scaling
   orbit (`jellyfishCurveSet_eq_iff_mem_scaleOrbit`), so `jellyfishMultiplicity J` equals the
   scaling orbit cardinality (`jellyfishMultiplicity_eq_scaleOrbit_ncard`).
3. **Theorem 1.3 and divisibility remark**: for `q = p^r ≡ 3 (mod 4)` with `p > 3`,
   `2 * h₂(O) ∣ #J` and `m(J) * #J = 2 * (q - 1) * h₂(O)` (`thm_jellysize`), and both
   `#J / (2 * h₂(O))` and `m(J)` divide `q - 1` (`remark_jellysize_quotient_dvd_card_sub_one`).

## Main declarations

* `Papers.arxiv_2302_10387.agmToLegendreIsogeny` and
  `Papers.arxiv_2302_10387.agmCurveOrderEquivLegendreCurve`: degree-1 isogeny and ring
  isomorphism between endomorphism orders of `agmCurve v` and `legendreCurve v.legendreParam`.
* `Papers.arxiv_2302_10387.agmStep_pic_orderOf_eq`,
  `Papers.arxiv_2302_10387.agmCurve_pic_orderOf_eq_legendreCurve`, and
  `Papers.arxiv_2302_10387.agmStep_pic_orderOf_eq_legendreCurve`: `Pic` order invariance
  for primes above `(2)`.
* `Papers.arxiv_2302_10387.jellyfishCurveSet_eq_iff_mem_scaleOrbit`,
  `Papers.arxiv_2302_10387.jellyfishCurveSet_fiber_eq_scaleOrbit`, and
  `Papers.arxiv_2302_10387.jellyfishMultiplicity_eq_scaleOrbit_ncard`: equality of
  `jellyfishCurveSet` fibers with `Fˣ`-scaling orbits.
* `Papers.arxiv_2302_10387.thm_jellysize` and
  `Papers.arxiv_2302_10387.thm_jellysize_of_primePow`: Theorem 1.3 (`thm: jellysize`).
* `Papers.arxiv_2302_10387.remark_jellysize_quotient_dvd_card_sub_one`: divisibility remark
  after Example `q = 271`.

## Source correspondence

* Section 1 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 304–309): Theorem 1.3
  (`thm: jellysize`).
* Section 1 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 339–341): Remark following Example
  $q = 271$.
* Section 4 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex`): synthesis of Section 3 period and
  scaling-orbit results.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10387

open WeierstrassCurve TauCeti TauCeti.BurnsideMass TauCeti.EndomorphismOrder
open TauCeti.GlobalNumberFields TauCeti.IdealQuotient TauCeti.Isogeny NumberField
open scoped NumberField

/-! ### Part 1: Endomorphism Order Isomorphism and `Pic` Order Transfer -/

/-- A degree-1 isogeny preserves membership in the endomorphism order under `isogenyAlgEquiv`. -/
theorem isogenyAlgEquiv_mem_order_iff_of_degree_one {F : Type*} [Field F] [Finite F]
    {W₁ W₂ : WeierstrassCurve F} [W₁.IsElliptic] [W₂.IsElliptic]
    (φ : Isogeny W₁.toAffine W₂.toAffine) (hdeg : φ.degree = 1)
    (hπ₁ : Hom.ofIsogeny (frobeniusIsogeny W₁.toAffine) ∉ Set.range Int.cast)
    (hπ₂ : Hom.ofIsogeny (frobeniusIsogeny W₂.toAffine) ∉ Set.range Int.cast)
    (x : QuadraticEnd.FractionField hπ₁) :
    x ∈ (QuadraticEnd.order hπ₁).toSubalgebra ↔
      isogenyAlgEquiv φ hπ₁ hπ₂ x ∈ (QuadraticEnd.order hπ₂).toSubalgebra := by
  constructor
  · intro hx
    simpa [hdeg] using degree_mul_isogenyAlgEquiv_mem_order φ hπ₁ hπ₂ hx
  · intro hy
    simpa [hdeg] using degree_mul_isogenyAlgEquiv_symm_mem_order φ hπ₁ hπ₂ hy

/-- The degree-1 variable-change isogeny from `agmCurve v` to `legendreCurve v.legendreParam`. -/
noncomputable def agmToLegendreIsogeny {F : Type*} [Field F] (v : AdmissiblePair F) :
    Isogeny (agmCurve v).toAffine (legendreCurve v.legendreParam).toAffine :=
  variableChangeIsogeny (agmToLegendreChange v)
    (congrArg WeierstrassCurve.toAffine (agmCurve_iso_legendreCurve v))

/-- Unapplied definition of `agmToLegendreIsogeny`. -/
theorem agmToLegendreIsogeny_def {F : Type*} [Field F] (v : AdmissiblePair F) :
    agmToLegendreIsogeny v =
      variableChangeIsogeny (agmToLegendreChange v)
        (congrArg WeierstrassCurve.toAffine (agmCurve_iso_legendreCurve v)) := by
  rfl

/-- `agmToLegendreIsogeny v` has degree `1`. -/
@[simp]
theorem agmToLegendreIsogeny_degree {F : Type*} [Field F] (v : AdmissiblePair F) :
    (agmToLegendreIsogeny v).degree = 1 :=
  degree_variableChangeIsogeny _ _

/-- The variable-change isomorphism `agmCurve v ≃ legendreCurve v.legendreParam` identifies their
quadratic endomorphism orders under `isogenyAlgEquiv`. -/
theorem agmCurve_isogenyAlgEquiv_legendreCurve_mem_order_iff {F : Type*} [Field F] [Finite F]
    (v : AdmissiblePair F) [(agmCurve v).IsElliptic] [(legendreCurve v.legendreParam).IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny (agmCurve v).toAffine) ∉ Set.range Int.cast)
    (hπL : Hom.ofIsogeny (frobeniusIsogeny (legendreCurve v.legendreParam).toAffine) ∉
      Set.range Int.cast)
    (x : QuadraticEnd.FractionField hπ) :
    x ∈ (QuadraticEnd.order hπ).toSubalgebra ↔
      isogenyAlgEquiv (agmToLegendreIsogeny v) hπ hπL x ∈
        (QuadraticEnd.order hπL).toSubalgebra :=
  isogenyAlgEquiv_mem_order_iff_of_degree_one
    (agmToLegendreIsogeny v) (agmToLegendreIsogeny_degree v) hπ hπL x

/-- Ring isomorphism between the endomorphism orders of `agmCurve v` and
`legendreCurve v.legendreParam` induced by `agmToLegendreChange v`. -/
noncomputable def agmCurveOrderEquivLegendreCurve {F : Type*} [Field F] [Finite F]
    (v : AdmissiblePair F) [(agmCurve v).IsElliptic] [(legendreCurve v.legendreParam).IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny (agmCurve v).toAffine) ∉ Set.range Int.cast)
    (hπL : Hom.ofIsogeny (frobeniusIsogeny (legendreCurve v.legendreParam).toAffine) ∉
      Set.range Int.cast) :
    (QuadraticEnd.order hπ).toSubalgebra ≃+* (QuadraticEnd.order hπL).toSubalgebra :=
  let e := isogenyAlgEquiv (agmToLegendreIsogeny v) hπ hπL
  let hord := agmCurve_isogenyAlgEquiv_legendreCurve_mem_order_iff v hπ hπL
  { toFun := fun x ↦ ⟨e x.1, (hord x.1).mp x.2⟩
    invFun := fun y ↦ ⟨e.symm y.1, (hord (e.symm y.1)).mpr (by
      change e (e.symm y.1) ∈ (QuadraticEnd.order hπL).toSubalgebra
      rw [e.apply_symm_apply]
      exact y.2)⟩
    left_inv := fun x ↦ Subtype.ext (e.symm_apply_apply x.1)
    right_inv := fun y ↦ Subtype.ext (e.apply_symm_apply y.1)
    map_mul' := fun x y ↦ Subtype.ext (map_mul e x.1 y.1)
    map_add' := fun x y ↦ Subtype.ext (map_add e x.1 y.1) }

/-- Coercion of `agmCurveOrderEquivLegendreCurve` to the quadratic fraction fields agrees with
`isogenyAlgEquiv`. -/
theorem agmCurveOrderEquivLegendreCurve_coe {F : Type*} [Field F] [Finite F]
    (v : AdmissiblePair F) [(agmCurve v).IsElliptic] [(legendreCurve v.legendreParam).IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny (agmCurve v).toAffine) ∉ Set.range Int.cast)
    (hπL : Hom.ofIsogeny (frobeniusIsogeny (legendreCurve v.legendreParam).toAffine) ∉
      Set.range Int.cast)
    (x : (QuadraticEnd.order hπ).toSubalgebra) :
    ((agmCurveOrderEquivLegendreCurve v hπ hπL x :
        (QuadraticEnd.order hπL).toSubalgebra) : QuadraticEnd.FractionField hπL) =
      isogenyAlgEquiv (agmToLegendreIsogeny v) hπ hπL x.1 := by
  rfl

/-- Preserved name for `agmCurveOrderEquivLegendreCurve_coe`. -/
theorem agmCurve_order_equiv_legendreCurve_coe {F : Type*} [Field F] [Finite F]
    (v : AdmissiblePair F) [(agmCurve v).IsElliptic] [(legendreCurve v.legendreParam).IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny (agmCurve v).toAffine) ∉ Set.range Int.cast)
    (hπL : Hom.ofIsogeny (frobeniusIsogeny (legendreCurve v.legendreParam).toAffine) ∉
      Set.range Int.cast)
    (x : (QuadraticEnd.order hπ).toSubalgebra) :
    ((agmCurveOrderEquivLegendreCurve v hπ hπL x :
        (QuadraticEnd.order hπL).toSubalgebra) : QuadraticEnd.FractionField hπL) =
      isogenyAlgEquiv (agmToLegendreIsogeny v) hπ hπL x.1 :=
  agmCurveOrderEquivLegendreCurve_coe v hπ hπL x

/-- `agmCurve v` and `legendreCurve v.legendreParam` have the same endomorphism discriminant. -/
theorem agmCurve_endDiscr_eq_legendreCurve {F : Type*} [Field F] [Finite F]
    (v : AdmissiblePair F) [(agmCurve v).IsElliptic] [(legendreCurve v.legendreParam).IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny (agmCurve v).toAffine) ∉ Set.range Int.cast)
    (hπL : Hom.ofIsogeny (frobeniusIsogeny (legendreCurve v.legendreParam).toAffine) ∉
      Set.range Int.cast) :
    QuadraticEnd.endDiscr (agmCurve v) hπ =
      QuadraticEnd.endDiscr (legendreCurve v.legendreParam) hπL :=
  endDiscr_eq_of_isogeny_degree_one
    (agmToLegendreIsogeny v) (agmToLegendreIsogeny_degree v) hπ hπL

/-- Transfer of `orderOf (O.picClass ⟨𝔭, _⟩)` for primes above `(2)` across any `ℚ`-algebra
equivalence preserving orders of discriminant `-D` with `D % 8 = 7`. -/
private theorem orderOf_picClass_eq_of_algEquiv {K₁ K₂ : Type*} [Field K₁] [Field K₂]
    [NumberField K₁] [NumberField K₂]
    (hK₁ : Module.finrank ℚ K₁ = 2) (hK₂ : Module.finrank ℚ K₂ = 2)
    {O₁ : NumberFieldOrder K₁} {O₂ : NumberFieldOrder K₂}
    (e : K₁ ≃ₐ[ℚ] K₂) (hord : ∀ x, x ∈ O₁.toSubalgebra ↔ e x ∈ O₂.toSubalgebra)
    {D : ℕ} (hdiscr₁ : O₁.discr = -(D : ℤ)) (hD8 : D % 8 = 7)
    {𝔭₁ : Ideal (𝓞 K₁)} (h𝔭₁ : 𝔭₁.IsPrime) (h2₁ : (2 : 𝓞 K₁) ∈ 𝔭₁)
    {𝔭₂ : Ideal (𝓞 K₂)} (h𝔭₂ : 𝔭₂.IsPrime) (h2₂ : (2 : 𝓞 K₂) ∈ 𝔭₂) :
    ∃ (h𝔭₁_mem : 𝔭₁ ∈ integralIdealsPrimeTo O₁.conductorModulus)
      (h𝔭₂_mem : 𝔭₂ ∈ integralIdealsPrimeTo O₂.conductorModulus),
      orderOf (O₁.picClass ⟨𝔭₁, h𝔭₁_mem⟩) = orderOf (O₂.picClass ⟨𝔭₂, h𝔭₂_mem⟩) := by
  have hdiscr₂ : O₂.discr = -(D : ℤ) := (index_eq_of_order_iff e hord).2.trans hdiscr₁
  let eR : 𝓞 K₁ ≃+* 𝓞 K₂ := ringOfIntegersEquiv e
  let 𝔮₂ : Ideal (𝓞 K₂) := 𝔭₁.map eR.toRingHom
  have h𝔮₂ : 𝔮₂.IsPrime := by
    let _ : 𝔭₁.IsPrime := h𝔭₁
    exact Ideal.map_isPrime_of_equiv eR (I := 𝔭₁)
  have h2q : (2 : 𝓞 K₂) ∈ 𝔮₂ := by
    simpa only [map_ofNat] using Ideal.mem_map_of_mem eR.toRingHom h2₁
  obtain ⟨h𝔭₁_mem, -, -⟩ :=
    prime_above_two_pic_orderOf hK₁ O₁ hdiscr₁ hD8 h𝔭₁ h2₁ h𝔭₁ h2₁
  obtain ⟨h𝔮₂_mem, h𝔭₂_mem, hord_q₂⟩ :=
    prime_above_two_pic_orderOf hK₂ O₂ hdiscr₂ hD8 h𝔮₂ h2q h𝔭₂ h2₂
  refine ⟨h𝔭₁_mem, h𝔭₂_mem, ?_⟩
  rw [← hord_q₂]
  have hmem₁ : ∀ α : 𝓞 K₁, α ∈ O₁.toRingOfIntegers ↔ eR α ∈ O₂.toRingOfIntegers := fun α ↦ by
    rw [NumberFieldOrder.mem_toRingOfIntegers, NumberFieldOrder.mem_toRingOfIntegers]
    exact hord (α : K₁)
  have hmem₂ : ∀ β : 𝓞 K₂, β ∈ O₂.toRingOfIntegers ↔ eR.symm β ∈ O₁.toRingOfIntegers :=
    fun β ↦ by
      rw [hmem₁ (eR.symm β), eR.apply_symm_apply]
  have hdvd_iff : ∀ n : ℕ,
      orderOf (O₁.picClass ⟨𝔭₁, h𝔭₁_mem⟩) ∣ n ↔
        orderOf (O₂.picClass ⟨𝔮₂, h𝔮₂_mem⟩) ∣ n := fun n ↦ by
    rw [orderOf_dvd_iff_pow_eq_one, orderOf_dvd_iff_pow_eq_one]
    have hpow₁ : O₁.picClass ⟨𝔭₁, h𝔭₁_mem⟩ ^ n =
        O₁.picClass (⟨𝔭₁, h𝔭₁_mem⟩ ^ n) := (map_pow O₁.picClass _ n).symm
    have hpow₂ : O₂.picClass ⟨𝔮₂, h𝔮₂_mem⟩ ^ n =
        O₂.picClass (⟨𝔮₂, h𝔮₂_mem⟩ ^ n) := (map_pow O₂.picClass _ n).symm
    rw [hpow₁, hpow₂, O₁.picClass_eq_one_iff, O₂.picClass_eq_one_iff]
    change (∃ α ∈ O₁.toRingOfIntegers, 𝔭₁ ^ n = Ideal.span {α}) ↔
      ∃ β ∈ O₂.toRingOfIntegers, 𝔮₂ ^ n = Ideal.span {β}
    constructor
    · rintro ⟨α, hαO, hαspan⟩
      refine ⟨eR α, (hmem₁ α).mp hαO, ?_⟩
      dsimp only [𝔮₂]
      rw [← Ideal.map_pow, hαspan, Ideal.map_span, Set.image_singleton,
        RingEquiv.toRingHom_eq_coe, RingHom.coe_coe]
    · rintro ⟨β, hβO, hβspan⟩
      refine ⟨eR.symm β, (hmem₂ β).mp hβO, ?_⟩
      have hback := congrArg (Ideal.map eR.symm.toRingHom) hβspan
      have hid : Ideal.map eR.symm.toRingHom (𝔮₂ ^ n) = 𝔭₁ ^ n := by
        dsimp only [𝔮₂]
        rw [← Ideal.map_pow, Ideal.map_map,
          show eR.symm.toRingHom.comp eR.toRingHom = RingHom.id _ from
            RingHom.ext fun x ↦ eR.symm_apply_apply x,
          Ideal.map_id]
      rw [hid, Ideal.map_span, Set.image_singleton, RingEquiv.toRingHom_eq_coe,
        RingHom.coe_coe] at hback
      exact hback
  exact Nat.dvd_antisymm
    ((hdvd_iff _).mpr dvd_rfl)
    ((hdvd_iff _).mp dvd_rfl)

/-- For `q ≡ 3 (mod 4)`, `orderOf [𝔭₂]` in `Pic` is invariant between primes above `(2)` on
`agmCurve (agmStep hnsq v)` and `agmCurve v`. -/
theorem agmStep_pic_orderOf_eq {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ₀ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve (agmStep hnsq v))
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    let O₀ := QuadraticEnd.order hπ₀
    let O := QuadraticEnd.order hπ
    ∀ {𝔭₀ : Ideal (𝓞 (QuadraticEnd.FractionField hπ₀))}, 𝔭₀.IsPrime → (2 : 𝓞 _) ∈ 𝔭₀ →
    ∀ {𝔭 : Ideal (𝓞 (QuadraticEnd.FractionField hπ))}, 𝔭.IsPrime → (2 : 𝓞 _) ∈ 𝔭 →
      ∃ (h𝔭₀_mem : 𝔭₀ ∈ integralIdealsPrimeTo O₀.conductorModulus)
        (h𝔭_mem : 𝔭 ∈ integralIdealsPrimeTo O.conductorModulus),
        orderOf (O₀.picClass ⟨𝔭₀, h𝔭₀_mem⟩) = orderOf (O.picClass ⟨𝔭, h𝔭_mem⟩) := by
  classical
  intro hnsq h2 _ _ hπ₀ hπ O₀ O 𝔭₀ h𝔭₀ h2₀ 𝔭 h𝔭 h2₁
  let e : QuadraticEnd.FractionField hπ₀ ≃ₐ[ℚ] QuadraticEnd.FractionField hπ :=
    (isogenyAlgEquiv (agmIsogeny hnsq v) hπ hπ₀).symm
  have hord_step := agmIsogeny_preserves_order hq4 v
  have hord : ∀ x, x ∈ O₀.toSubalgebra ↔ e x ∈ O.toSubalgebra := fun x ↦ by
    dsimp only [e, O₀, O]
    rw [hord_step, AlgEquiv.apply_symm_apply]
  exact orderOf_picClass_eq_of_algEquiv
    (QuadraticEnd.finrank_fractionField_eq_two hπ₀)
    (QuadraticEnd.finrank_fractionField_eq_two hπ)
    e hord (QuadraticEnd.neg_endDiscr_eq_discr hπ₀).symm
    (endDiscr_agmCurve_mod_eight hq4 (agmStep hnsq v)) h𝔭₀ h2₀ h𝔭 h2₁

/-- For `q ≡ 3 (mod 4)`, `orderOf [𝔭₂]` in `Pic` is invariant between primes above `(2)` on
`agmCurve v` and `legendreCurve v.legendreParam`. -/
theorem agmCurve_pic_orderOf_eq_legendreCurve {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : (legendreCurve v.legendreParam).IsElliptic :=
      isElliptic_legendreCurve h2 v.legendreParam_ne_zero v.legendreParam_ne_one
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    let hπL := frobenius_notMem_intCast_of_card_mod_four hq4 (legendreCurve v.legendreParam)
    let O := QuadraticEnd.order hπ
    let OL := QuadraticEnd.order hπL
    ∀ {𝔭 : Ideal (𝓞 (QuadraticEnd.FractionField hπ))}, 𝔭.IsPrime → (2 : 𝓞 _) ∈ 𝔭 →
    ∀ {𝔭₂ : Ideal (𝓞 (QuadraticEnd.FractionField hπL))}, 𝔭₂.IsPrime → (2 : 𝓞 _) ∈ 𝔭₂ →
      ∃ (h𝔭_mem : 𝔭 ∈ integralIdealsPrimeTo O.conductorModulus)
        (h𝔭₂_mem : 𝔭₂ ∈ integralIdealsPrimeTo OL.conductorModulus),
        orderOf (O.picClass ⟨𝔭, h𝔭_mem⟩) = orderOf (OL.picClass ⟨𝔭₂, h𝔭₂_mem⟩) := by
  intro h2 _ _ hπ hπL O OL 𝔭 h𝔭 h2₁ 𝔭₂ h𝔭₂ h2₂
  exact orderOf_picClass_eq_of_algEquiv
    (QuadraticEnd.finrank_fractionField_eq_two hπ)
    (QuadraticEnd.finrank_fractionField_eq_two hπL)
    (isogenyAlgEquiv (agmToLegendreIsogeny v) hπ hπL)
    (agmCurve_isogenyAlgEquiv_legendreCurve_mem_order_iff v hπ hπL)
    (QuadraticEnd.neg_endDiscr_eq_discr hπ).symm
    (endDiscr_agmCurve_mod_eight hq4 v) h𝔭 h2₁ h𝔭₂ h2₂

/-- For `q ≡ 3 (mod 4)`, `orderOf [𝔭₂]` in `Pic` is invariant between primes above `(2)` on
`agmCurve (agmStep hnsq v)` and `legendreCurve v.legendreParam`. -/
theorem agmStep_pic_orderOf_eq_legendreCurve {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
    let _ : (legendreCurve v.legendreParam).IsElliptic :=
      isElliptic_legendreCurve h2 v.legendreParam_ne_zero v.legendreParam_ne_one
    let hπ₀ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve (agmStep hnsq v))
    let hπL := frobenius_notMem_intCast_of_card_mod_four hq4 (legendreCurve v.legendreParam)
    let O₀ := QuadraticEnd.order hπ₀
    let O := QuadraticEnd.order hπL
    ∀ {𝔭₀ : Ideal (𝓞 (QuadraticEnd.FractionField hπ₀))}, 𝔭₀.IsPrime → (2 : 𝓞 _) ∈ 𝔭₀ →
    ∀ {𝔭₂ : Ideal (𝓞 (QuadraticEnd.FractionField hπL))}, 𝔭₂.IsPrime → (2 : 𝓞 _) ∈ 𝔭₂ →
      ∃ (h𝔭₀_mem : 𝔭₀ ∈ integralIdealsPrimeTo O₀.conductorModulus)
        (h𝔭₂_mem : 𝔭₂ ∈ integralIdealsPrimeTo O.conductorModulus),
        orderOf (O₀.picClass ⟨𝔭₀, h𝔭₀_mem⟩) = orderOf (O.picClass ⟨𝔭₂, h𝔭₂_mem⟩) := by
  classical
  intro hnsq h2 _ _ hπ₀ hπL O₀ O 𝔭₀ h𝔭₀ h2₀ 𝔭₂ h𝔭₂ h2₂
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
  let φ := agmIsogeny hnsq v
  let e : QuadraticEnd.FractionField hπ₀ ≃ₐ[ℚ] QuadraticEnd.FractionField hπL :=
    (isogenyAlgEquiv φ hπ hπ₀).symm.trans (isogenyAlgEquiv (agmToLegendreIsogeny v) hπ hπL)
  have hord_step := agmIsogeny_preserves_order hq4 v
  have hord_leg := agmCurve_isogenyAlgEquiv_legendreCurve_mem_order_iff v hπ hπL
  have hord : ∀ x, x ∈ O₀.toSubalgebra ↔ e x ∈ O.toSubalgebra := fun x ↦ by
    dsimp only [e, AlgEquiv.trans_apply, O₀, O]
    rw [← hord_leg ((isogenyAlgEquiv φ hπ hπ₀).symm x), hord_step, AlgEquiv.apply_symm_apply]
  exact orderOf_picClass_eq_of_algEquiv
    (QuadraticEnd.finrank_fractionField_eq_two hπ₀)
    (QuadraticEnd.finrank_fractionField_eq_two hπL)
    e hord (QuadraticEnd.neg_endDiscr_eq_discr hπ₀).symm
    (endDiscr_agmCurve_mod_eight hq4 (agmStep hnsq v)) h𝔭₀ h2₀ h𝔭₂ h2₂


/-! ### Part 2: Scaling Orbits and Multiplicity Fiber Equality -/

private theorem isCycleVertex_iff_isSquare_one_sub_legendreParam {F : Type*} [Field F]
    (v : AdmissiblePair F) :
    isCycleVertex v ↔ IsSquare (1 - v.legendreParam) := by
  rw [isCycleVertex_iff, AdmissiblePair.legendreParam_def]
  constructor
  · rintro ⟨r, hr⟩
    refine ⟨r / v.a, ?_⟩
    field_simp [v.ha]
    rw [hr]
    ring
  · rintro ⟨r, hr⟩
    refine ⟨v.a * r, ?_⟩
    have hmul := congrArg (fun t : F ↦ v.a ^ 2 * t) hr
    have h1 : v.a ^ 2 * (1 - v.b ^ 2 / v.a ^ 2) = v.a ^ 2 - v.b ^ 2 := by
      field_simp [v.ha]
    rw [h1] at hmul
    linear_combination hmul

private theorem reachable_swap_self {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (w : AdmissiblePair F) :
    (agmGraph hnsq).Reachable w.swap w :=
  (agmGraph_reachable_iff hnsq w.swap w).mpr ⟨1, 1, by simp [agmStep_swap]⟩

private theorem cycle_pairIsoClass_eq_iff_exists_scale {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0)
    {v₀ w₀ : AdmissiblePair F} (hv₀ : isCycleVertex v₀) (hw₀ : isCycleVertex w₀) :
    pairIsoClass (two_ne_zero_of_not_isSquare_neg_one hnsq) w₀ =
        pairIsoClass (two_ne_zero_of_not_isSquare_neg_one hnsq) v₀ ↔
      ∃ s : Fˣ, w₀ = v₀.scale s := by
  let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
  constructor
  · intro heq
    have hv_mem : v₀.legendreParam ∈ squareParams F :=
      mem_squareParams.mpr
        ⟨v₀.legendreParam_isSquare, v₀.legendreParam_ne_zero, v₀.legendreParam_ne_one⟩
    have hw_mem : w₀.legendreParam ∈ squareParams F :=
      mem_squareParams.mpr
        ⟨w₀.legendreParam_isSquare, w₀.legendreParam_ne_zero, w₀.legendreParam_ne_one⟩
    have huniq := existsUnique_cycle_squareParam hnsq h3
      (c := pairIsoClass h2 v₀) ⟨v₀.legendreParam, hv_mem, (pairIsoClass_def h2 v₀).symm⟩
    have hlam_eq : w₀.legendreParam = v₀.legendreParam := by
      have hw_sol : ∃ h₀ : w₀.legendreParam ∈ squareParams F,
          legendreIsoClass h2 (mem_squareParams.mp h₀).2.1 (mem_squareParams.mp h₀).2.2 =
              pairIsoClass h2 v₀ ∧
            IsSquare (1 - w₀.legendreParam) :=
        ⟨hw_mem, (pairIsoClass_def h2 w₀).symm.trans heq,
          (isCycleVertex_iff_isSquare_one_sub_legendreParam w₀).mp hw₀⟩
      have hv_sol : ∃ h₀ : v₀.legendreParam ∈ squareParams F,
          legendreIsoClass h2 (mem_squareParams.mp h₀).2.1 (mem_squareParams.mp h₀).2.2 =
              pairIsoClass h2 v₀ ∧
            IsSquare (1 - v₀.legendreParam) :=
        ⟨hv_mem, (pairIsoClass_def h2 v₀).symm,
          (isCycleVertex_iff_isSquare_one_sub_legendreParam v₀).mp hv₀⟩
      exact huniq.unique hw_sol hv_sol
    exact (legendreParam_eq_iff_exists_scale hnsq v₀ w₀).mp hlam_eq.symm
  · rintro ⟨s, rfl⟩
    exact pairIsoClass_scale h2 s v₀

/-- Two jellyfish have the same set of `F`-isomorphism classes of Legendre curves if and only if
one lies in the `Fˣ`-scaling orbit of the other. -/
theorem jellyfishCurveSet_eq_iff_mem_scaleOrbit {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0) (J J' : Jellyfish hnsq) :
    jellyfishCurveSet J' = jellyfishCurveSet J ↔
      J' ∈ Set.range (fun s : Fˣ ↦ scaleJellyfish s J) := by
  classical
  constructor
  · intro hset
    induction J using SimpleGraph.ConnectedComponent.ind with
    | h v =>
      let v₀ := agmStep hnsq v
      have hv₀ : isCycleVertex v₀ := isCycleVertex_agmStep hnsq v
      have hJ_eq : (agmGraph hnsq).connectedComponentMk v =
          (agmGraph hnsq).connectedComponentMk v₀ :=
        SimpleGraph.ConnectedComponent.sound
          (SimpleGraph.Adj.reachable ((agmGraph_adj hnsq _ _).mpr (Or.inl rfl)))
      rw [hJ_eq] at hset ⊢
      let h2 := two_ne_zero_of_not_isSquare_neg_one hnsq
      have hv₀_mem : pairIsoClass h2 v₀ ∈
          jellyfishCurveSet ((agmGraph hnsq).connectedComponentMk v₀) :=
        mem_jellyfishCurveSet.mpr
          ⟨v₀, (SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mpr rfl, rfl⟩
      rw [← hset, mem_jellyfishCurveSet] at hv₀_mem
      obtain ⟨w, hw_supp, hw_iso⟩ := hv₀_mem
      have hJ'_w : J' = (agmGraph hnsq).connectedComponentMk w :=
        ((SimpleGraph.ConnectedComponent.mem_supp_iff _ _).mp hw_supp).symm
      let w₀ := if isCycleVertex w then w else w.swap
      have hw₀_cyc : isCycleVertex w₀ := by
        dsimp only [w₀]
        split_ifs with hcw
        · exact hcw
        · exact (isCycleVertex_swap_iff hnsq w).mpr hcw
      have hw₀_iso : pairIsoClass h2 w₀ = pairIsoClass h2 v₀ := by
        dsimp only [w₀]
        split_ifs
        · exact hw_iso
        · rw [pairIsoClass_swap]; exact hw_iso
      have hJ'_w₀ : J' = (agmGraph hnsq).connectedComponentMk w₀ := by
        rw [hJ'_w]
        dsimp only [w₀]
        split_ifs
        · rfl
        · exact SimpleGraph.ConnectedComponent.sound (reachable_swap_self hnsq w).symm
      obtain ⟨s, hs⟩ := (cycle_pairIsoClass_eq_iff_exists_scale hnsq h3 hv₀ hw₀_cyc).mp hw₀_iso
      refine ⟨s, ?_⟩
      dsimp only
      rw [scaleJellyfish_mk, ← hs, ← hJ'_w₀]
  · rintro ⟨s, rfl⟩
    exact jellyfishCurveSet_scaleJellyfish s J

/-- The fiber of jellyfish having the same Legendre curve set as `J` equals the `Fˣ`-scaling
orbit of `J`. -/
theorem jellyfishCurveSet_fiber_eq_scaleOrbit {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0) (J : Jellyfish hnsq) :
    { J' : Jellyfish hnsq | jellyfishCurveSet J' = jellyfishCurveSet J } =
      Set.range (fun s : Fˣ ↦ scaleJellyfish s J) := by
  ext J'
  exact jellyfishCurveSet_eq_iff_mem_scaleOrbit hnsq h3 J J'

/-- The multiplicity `m(J)` equals the cardinality of the `Fˣ`-scaling orbit of `J`. -/
theorem jellyfishMultiplicity_eq_scaleOrbit_ncard {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (h3 : (3 : F) ≠ 0) (J : Jellyfish hnsq) :
    jellyfishMultiplicity J = (Set.range (fun s : Fˣ ↦ scaleJellyfish s J)).ncard := by
  rw [jellyfishMultiplicity_def, jellyfishCurveSet_fiber_eq_scaleOrbit hnsq h3 J]

/-! ### Part 3: Theorem 1.3 (`thm: jellysize`) and Divisibility Remark -/

/-- **Theorem 1.3 (`thm: jellysize`)**: over a finite field `F` of cardinality `q ≡ 3 (mod 4)` and
characteristic `> 3`, for any admissible pair `(a, b)` on a jellyfish `J` and any prime ideal
`𝔭₂` above `(2)` in the endomorphism order `O = End(E_λ)` (`λ = b² / a²`), letting
`h₂(O) = orderOf [𝔭₂]` in `Pic O`, we have
`2 * h₂(O) ∣ #J` and `m(J) * #J = 2 * (q - 1) * h₂(O)`. -/
theorem thm_jellysize {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (h3 : (3 : F) ≠ 0) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (legendreCurve v.legendreParam).IsElliptic :=
      isElliptic_legendreCurve h2 v.legendreParam_ne_zero v.legendreParam_ne_one
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (legendreCurve v.legendreParam)
    let O := QuadraticEnd.order hπ
    let J := (agmGraph hnsq).connectedComponentMk v
    ∀ {𝔭₂ : Ideal (𝓞 (QuadraticEnd.FractionField hπ))},
      𝔭₂.IsPrime → (2 : 𝓞 (QuadraticEnd.FractionField hπ)) ∈ 𝔭₂ →
      ∃ h𝔭_mem : 𝔭₂ ∈ integralIdealsPrimeTo O.conductorModulus,
        let h₂O := orderOf (O.picClass ⟨𝔭₂, h𝔭_mem⟩)
        (2 * h₂O ∣ jellyfishSize J) ∧
        jellyfishMultiplicity J * jellyfishSize J = 2 * (Nat.card F - 1) * h₂O := by
  intro hnsq h2 _ hπ O J 𝔭₂ h𝔭₂ h2₂
  let v₀ := agmStep hnsq v
  have hv₀ : isCycleVertex v₀ := isCycleVertex_agmStep hnsq v
  have hJ_eq : J = (agmGraph hnsq).connectedComponentMk v₀ :=
    SimpleGraph.ConnectedComponent.sound
      (SimpleGraph.Adj.reachable ((agmGraph_adj hnsq _ _).mpr (Or.inl rfl)))
  let _ : (agmCurve v₀).IsElliptic := isElliptic_agmCurve h2 v₀
  let hπ₀ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v₀)
  let O₀ := QuadraticEnd.order hπ₀
  obtain ⟨𝔭₀, h𝔭₀_mem, h𝔭₀_p, h𝔭₀_2, -, hper₀⟩ := pairIsoClass_agmStep_iterate_eq_iff hq4 v₀
  obtain ⟨h𝔭₀_mem', h𝔭₂_mem, hord_eq⟩ :=
    agmStep_pic_orderOf_eq_legendreCurve hq4 v h𝔭₀_p h𝔭₀_2 h𝔭₂ h2₂
  have hord_eq' : orderOf (O₀.picClass ⟨𝔭₀, h𝔭₀_mem⟩) = orderOf (O.picClass ⟨𝔭₂, h𝔭₂_mem⟩) :=
    hord_eq
  let n₀ := orderOf (O.picClass ⟨𝔭₂, h𝔭₂_mem⟩)
  have hn₀_pos : 0 < n₀ := orderOf_pos (O.picClass ⟨𝔭₂, h𝔭₂_mem⟩)
  have hscale_iff : ∀ n : ℕ,
      (∃ s : Fˣ, (agmStep hnsq)^[n] v₀ = v₀.scale s) ↔ n₀ ∣ n := fun n ↦ by
    have hcyc_n : isCycleVertex ((agmStep hnsq)^[n] v₀) :=
      isCycleVertex_of_mem_cycleOrbit hnsq hv₀ ((mem_cycleOrbit_iff hnsq).mpr ⟨n, rfl⟩)
    rw [← cycle_pairIsoClass_eq_iff_exists_scale hnsq h3 hv₀ hcyc_n]
    exact (hper₀ n).trans (by rw [hord_eq'])
  obtain ⟨k, hk⟩ := (hscale_iff n₀).mpr dvd_rfl
  have hmin : ∀ r : ℕ, 0 < r → r < n₀ → ¬ ∃ s : Fˣ, (agmStep hnsq)^[r] v₀ = v₀.scale s :=
    fun r hr_pos hr_lt h ↦
      Nat.not_dvd_of_pos_of_lt hr_pos hr_lt ((hscale_iff r).mp h)
  have hsize : jellyfishSize J = 2 * n₀ * orderOf k := by
    rw [hJ_eq]
    exact skewProduct_jellyfishSize_eq hnsq hv₀ hn₀_pos hk hmin
  have hmult : jellyfishMultiplicity J = (Nat.card F - 1) / orderOf k := by
    rw [jellyfishMultiplicity_eq_scaleOrbit_ncard hnsq h3 J, hJ_eq]
    exact skewProduct_scaleOrbit_ncard hnsq hv₀ hn₀_pos hk hmin
  have hprod : jellyfishMultiplicity J * jellyfishSize J = 2 * (Nat.card F - 1) * n₀ := by
    rw [hmult, hJ_eq]
    exact skewProduct_scaleOrbit_mul_size hnsq hv₀ hn₀_pos hk hmin
  refine ⟨h𝔭₂_mem, ?_, hprod⟩
  rw [hsize]
  exact ⟨orderOf k, rfl⟩

/-- Over a field of characteristic `p > 3`, `(3 : F) ≠ 0`. -/
theorem three_ne_zero_of_charP {F : Type*} [Field F] (p : ℕ) [CharP F p] (hp3 : 3 < p) :
    (3 : F) ≠ 0 := by
  intro h0
  have hdvd : p ∣ 3 := (CharP.cast_eq_zero_iff F p 3).mp h0
  have hle := Nat.le_of_dvd (by norm_num) hdvd
  omega

/-- Over a field with `3 < ringChar F`, `(3 : F) ≠ 0`. -/
theorem three_ne_zero_of_lt_ringChar {F : Type*} [Field F] (hchar : 3 < ringChar F) :
    (3 : F) ≠ 0 := by
  have : CharP F (ringChar F) := ringChar.charP F
  exact three_ne_zero_of_charP (ringChar F) hchar

/-- Prime-power phrasing of **Theorem 1.3 (`thm: jellysize`)** matching `q = p ^ r ≡ 3 (mod 4)`
with `p > 3`. -/
theorem thm_jellysize_of_primePow {F : Type*} [Field F] [Finite F] {p r : ℕ}
    [CharP F p] (hp3 : 3 < p) (hq : Nat.card F = p ^ r) (hq4 : p ^ r % 4 = 3)
    (v : AdmissiblePair F) :
    let hq4' : Nat.card F % 4 = 3 := hq ▸ hq4
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4'
    let h2 := two_ne_zero_of_card_mod_four hq4'
    let _ : (legendreCurve v.legendreParam).IsElliptic :=
      isElliptic_legendreCurve h2 v.legendreParam_ne_zero v.legendreParam_ne_one
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4' (legendreCurve v.legendreParam)
    let O := QuadraticEnd.order hπ
    let J := (agmGraph hnsq).connectedComponentMk v
    ∀ {𝔭₂ : Ideal (𝓞 (QuadraticEnd.FractionField hπ))},
      𝔭₂.IsPrime → (2 : 𝓞 (QuadraticEnd.FractionField hπ)) ∈ 𝔭₂ →
      ∃ h𝔭_mem : 𝔭₂ ∈ integralIdealsPrimeTo O.conductorModulus,
        let h₂O := orderOf (O.picClass ⟨𝔭₂, h𝔭_mem⟩)
        (2 * h₂O ∣ jellyfishSize J) ∧
        jellyfishMultiplicity J * jellyfishSize J = 2 * (Nat.card F - 1) * h₂O := by
  intro hq4' hnsq h2 _ hπ O J 𝔭₂ h𝔭₂ h2₂
  exact thm_jellysize hq4' (three_ne_zero_of_charP p hp3) v h𝔭₂ h2₂

/-- **Remark after Example `q = 271`**: under the hypotheses of Theorem 1.3, both
`#J / (2 * h₂(O))` and `m(J)` divide `q - 1`. -/
theorem remark_jellysize_quotient_dvd_card_sub_one {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (h3 : (3 : F) ≠ 0) (v : AdmissiblePair F) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (legendreCurve v.legendreParam).IsElliptic :=
      isElliptic_legendreCurve h2 v.legendreParam_ne_zero v.legendreParam_ne_one
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (legendreCurve v.legendreParam)
    ∀ {𝔭₂ : Ideal (𝓞 (QuadraticEnd.FractionField hπ))},
      𝔭₂.IsPrime → (2 : 𝓞 (QuadraticEnd.FractionField hπ)) ∈ 𝔭₂ →
      ∃ h𝔭_mem : 𝔭₂ ∈ integralIdealsPrimeTo (QuadraticEnd.order hπ).conductorModulus,
        let J := (agmGraph (not_isSquare_neg_one_of_card_mod_four hq4)).connectedComponentMk v
        let h₂O := orderOf ((QuadraticEnd.order hπ).picClass ⟨𝔭₂, h𝔭_mem⟩)
        (jellyfishSize J / (2 * h₂O) ∣ Nat.card F - 1) ∧
        (jellyfishMultiplicity J ∣ Nat.card F - 1) := by
  intro h2 _ hπ 𝔭₂ h𝔭₂ h2₂
  obtain ⟨h𝔭_mem, hdvd, hprod⟩ := thm_jellysize hq4 h3 v h𝔭₂ h2₂
  let J := (agmGraph (not_isSquare_neg_one_of_card_mod_four hq4)).connectedComponentMk v
  let h₂O := orderOf ((QuadraticEnd.order hπ).picClass ⟨𝔭₂, h𝔭_mem⟩)
  have hpos : 0 < 2 * h₂O :=
    Nat.mul_pos (by norm_num) (orderOf_pos ((QuadraticEnd.order hπ).picClass ⟨𝔭₂, h𝔭_mem⟩))
  have hdecomp : jellyfishSize J = 2 * h₂O * (jellyfishSize J / (2 * h₂O)) :=
    (Nat.mul_div_cancel' hdvd).symm
  have hmul : (2 * h₂O) * (jellyfishMultiplicity J * (jellyfishSize J / (2 * h₂O))) =
      (2 * h₂O) * (Nat.card F - 1) := by
    calc (2 * h₂O) * (jellyfishMultiplicity J * (jellyfishSize J / (2 * h₂O)))
        = jellyfishMultiplicity J * (2 * h₂O * (jellyfishSize J / (2 * h₂O))) := by ring
      _ = jellyfishMultiplicity J * jellyfishSize J := by rw [← hdecomp]
      _ = 2 * (Nat.card F - 1) * h₂O := hprod
      _ = (2 * h₂O) * (Nat.card F - 1) := by ring
  have hq : jellyfishMultiplicity J * (jellyfishSize J / (2 * h₂O)) = Nat.card F - 1 :=
    Nat.eq_of_mul_eq_mul_left hpos hmul
  exact ⟨h𝔭_mem, ⟨jellyfishMultiplicity J, by linarith⟩,
    ⟨jellyfishSize J / (2 * h₂O), hq.symm⟩⟩

end Papers.arxiv_2302_10387
