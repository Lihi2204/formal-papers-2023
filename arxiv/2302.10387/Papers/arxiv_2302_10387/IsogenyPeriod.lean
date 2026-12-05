module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eleanor McSpirit, Ken Ono, "Hypergeometry
   and the AGM over Finite Fields", arXiv:2302.10387, https://arxiv.org/abs/2302.10387v1. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_10387.Hypergeometric
public import Papers.arxiv_2302_10387.IsogenyStep
public import Papers.arxiv_2302_10387.LegendreCurves
public import Mathlib.GroupTheory.OrderOfElement
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Degree
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.BaseChange.Separability
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Frobenius.Isogenous
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.BaseChange
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.PointMap
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.Hom.Ring
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.MulByInt.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.PointHom.Kernel
import TauCeti.AlgebraicGeometry.EllipticCurve.Isogeny.VariableChange
import TauCeti.NumberTheory.NumberField.Global.Orders.Quadratic.OrderOfConductor
import TauCeti.NumberTheory.NumberField.Global.Orders.RayClass
import TauCeti.NumberTheory.NumberField.Global.RayClass.Exact
import TauCeti.NumberTheory.NumberField.Global.RayClass.Integral

/-!
# Horizontal Order Preservation, AGM Periodicity, and Hypergeometric Period Sum

This module completes the 2-isogeny and class-group period analysis for the finite-field AGM
iteration over finite fields `F` with `|F| ≡ 3 (mod 4)` (proved under standard Lean axioms):

1. **Horizontal order preservation**: `agmIsogeny : agmCurve v → agmCurve (agmStep hnsq v)`
   preserves the Frobenius trace and maps `QuadraticEnd.order hπ` onto `QuadraticEnd.order hπ'`.
2. **Ideal-kernel identification**: `ker (agmIsogeny hnsq v)` equals `idealKernel (agmCurve v) hπ 𝔭`
   for one of the two split prime ideals `𝔭` above `(2)` in `𝓞 K`.
3. **Non-backtracking iteration and exact period**: `agmIsogenyIterate hnsq v n` has geometric
   kernel `idealKernel (agmCurve v) hπ (𝔭 ^ n)`, yielding
   `pairIsoClass h2 ((agmStep hnsq)^[n] v) = pairIsoClass h2 v ↔ orderOf [𝔭] ∣ n`.
4. **Unnormalized AGM period sum**: `agmPeriodSum F v` equals `(agmCurve v).frobeniusTrace`,
   is invariant under `agmStep`, and evaluates to
   `φ(-1) * q * greene2F1 φ φ 1 (1 - v.legendreParam)` (and `-q * greene2F1 ...` for `q ≡ 3 (4)`).

## Source correspondence

* Section 1 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex` lines 153–188): unnormalized period sum
  (repair of Eqs. (1.4)–(1.5) documented in `README.md#formalization-notes`).
* Section 3 (`arXiv:2302.10387`, `Hyper_Jelly_Draft.tex`), Lemma 1.4 / Theorem 1.3 period step.

## Formalization Notes

See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2302_10387

open WeierstrassCurve WeierstrassCurve.Affine
open TauCeti TauCeti.Isogeny TauCeti.BurnsideMass TauCeti.EndomorphismOrder
open TauCeti.IdealQuotient TauCeti.GlobalNumberFields NumberField
open scoped WeierstrassCurve NumberField

/-! ### Part 1: CRT Helpers, Ideal-Quotient Freeness, and Multiplicativity -/

private theorem coprime_two_of_prime_ne_two {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) :
    Nat.Coprime 2 p :=
  Nat.coprime_two_left.mpr (Nat.odd_iff.mpr (hp.eq_two_or_odd.resolve_left hp2))

private theorem idealKernel_le_isogenyOfOrderElem {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {W : WeierstrassCurve F} [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))} {α : 𝓞 (QuadraticEnd.FractionField hπ)}
    (hαJ : α ∈ J) (hαO : α ∈ (QuadraticEnd.order hπ).toRingOfIntegers) (hα0 : α ≠ 0) :
    idealKernel W hπ J ≤
      ((isogenyOfOrderElem hπ α hαO hα0).map (algebraMap F (AlgebraicClosure F))).ker :=
  iInf_le (fun β : { β : 𝓞 (QuadraticEnd.FractionField hπ) //
      β ∈ J ∧ β ∈ (QuadraticEnd.order hπ).toRingOfIntegers ∧ β ≠ 0 } ↦
      ((isogenyOfOrderElem hπ β.1 β.2.2.1 β.2.2.2).map
        (algebraMap F (AlgebraicClosure F))).ker) ⟨α, hαJ, hαO, hα0⟩

private theorem idealKernel_crt_sep {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} (hp : p.Prime) [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))} (hJ_bot : J ≠ ⊥)
    (hJ_cop : J ⊔ Ideal.span {((p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤)
    {M : ℕ} (hM : M ≠ 0) :
    let K := QuadraticEnd.FractionField hπ
    let O := QuadraticEnd.order hπ
    let N := Ideal.absNorm J
    let hN : N ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ_bot
    let Kbar := AlgebraicClosure F
    ∃ (a : 𝓞 K) (L : Ideal (𝓞 K)) (ha_mem : a ∈ O.toRingOfIntegers) (ha0 : a ≠ 0),
      Ideal.span {a} = J * L ∧ L ≠ ⊥ ∧
      L ⊔ Ideal.span {((N * M * p * O.index : ℕ) : 𝓞 K)} = ⊤ ∧
      Algebra.IsSeparable (isogenyOfOrderElem hπ a ha_mem ha0).fieldPullback.fieldRange
        W.toAffine.FunctionField ∧
      idealKernel W hπ J =
        ((isogenyOfOrderElem hπ a ha_mem ha0).map (algebraMap F Kbar)).ker ⊓
          ((mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN)).map
            (algebraMap F Kbar)).ker ∧
      Nat.card ↥(((isogenyOfOrderElem hπ a ha_mem ha0).map (algebraMap F Kbar)).ker ⊓
        ((mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN)).map
          (algebraMap F Kbar)).ker) = N := by
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let N := Ideal.absNorm J
  have hK2 : Module.finrank ℚ K = 2 := QuadraticEnd.finrank_fractionField_eq_two hπ
  have hN : N ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ_bot
  have hB : N * M * p * O.index ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero hN hM) hp.ne_zero) O.index_ne_zero
  have hN_cop_pf : Nat.Coprime N (p * O.index) :=
    coprime_absNorm_of_sup_span_natCast_eq_top hJ_bot hJ_cop
  have hJ_cond : J ⊔ O.conductor = ⊤ := by
    rw [O.conductor_eq_span_index hK2]
    exact sup_span_natCast_eq_top_of_coprime_absNorm hN_cop_pf.coprime_mul_left_right
  obtain ⟨a, L, ha_mem, ha0, hspan, hL_bot, hL_cop⟩ := exists_crt_generator O hJ_bot hJ_cond hB
  have hL_cop' : Nat.Coprime (Ideal.absNorm L) (N * M * p * O.index) :=
    coprime_absNorm_of_sup_span_natCast_eq_top hL_bot hL_cop
  have hL_cop_Npf : L ⊔ Ideal.span {((N * p * O.index : ℕ) : 𝓞 K)} = ⊤ :=
    sup_span_natCast_eq_top_of_coprime_absNorm
      ((hL_cop'.coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right.mul_right
        hL_cop'.coprime_mul_right_right.coprime_mul_left_right).mul_right
        hL_cop'.coprime_mul_left_right)
  obtain ⟨hker_eq, hcard, -⟩ :=
    idealKernel_eq_inf_crt hp W hπ hJ_bot hJ_cop ha_mem ha0 hspan hL_bot hL_cop_Npf
  have hsep : Algebra.IsSeparable
      (isogenyOfOrderElem hπ a ha_mem ha0).fieldPullback.fieldRange
      W.toAffine.FunctionField := by
    refine isSeparable_of_not_dvd_degree hp _ fun hdvd ↦ ?_
    rw [degree_isogenyOfOrderElem, hspan, map_mul] at hdvd
    have hcop : Nat.Coprime (N * Ideal.absNorm L) p :=
      hN_cop_pf.coprime_mul_right_right.mul_left
        hL_cop'.coprime_mul_right_right.coprime_mul_left_right
    exact hp.not_dvd_one (hcop.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) hdvd)
  exact ⟨a, L, ha_mem, ha0, hspan, hL_bot, hL_cop, hsep, hker_eq, hcard⟩

private theorem degree_eq_absNorm_of_ker_eq {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} (hp : p.Prime) [CharP F p]
    {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))} (hJ_bot : J ≠ ⊥)
    (hJ_cop : J ⊔ Ideal.span {((p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤)
    {ψ : Isogeny W.toAffine W'.toAffine}
    [Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField]
    (hψ_ker : (ψ.map (algebraMap F (AlgebraicClosure F))).ker = idealKernel W hπ J) :
    ψ.degree = Ideal.absNorm J := by
  obtain ⟨a, _, ha_mem, ha0, -, -, -, -, hker_eq, hcard⟩ :=
    idealKernel_crt_sep hp W hπ hJ_bot hJ_cop one_ne_zero
  have := Isogeny.isSeparable_map ψ (algebraMap F (AlgebraicClosure F))
  rw [← Isogeny.degree_map ψ (algebraMap F (AlgebraicClosure F)),
    ← Isogeny.card_ker_eq_degree, hψ_ker, hker_eq, hcard]

/-- **Freeness of the ideal action**: the `J`-quotient `W'` is `F`-isomorphic to `W` iff `J` is
generated by an element of `O`. -/
private theorem idealQuotient_iso_self_iff {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} (hp : p.Prime) [CharP F p]
    {W W' : WeierstrassCurve F} [W.IsElliptic] [W'.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))} (hJ_bot : J ≠ ⊥)
    (hJ_cop : J ⊔ Ideal.span {((p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤)
    {ψ : Isogeny W.toAffine W'.toAffine}
    [Algebra.IsSeparable ψ.fieldPullback.fieldRange W.toAffine.FunctionField]
    (hψ_ker : (ψ.map (algebraMap F (AlgebraicClosure F))).ker = idealKernel W hπ J) :
    (∃ C : VariableChange F, C • W' = W) ↔
      ∃ β ∈ (QuadraticEnd.order hπ).toRingOfIntegers, J = Ideal.span {β} := by
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let Kbar := AlgebraicClosure F
  let N := Ideal.absNorm J
  have hN : N ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ_bot
  obtain ⟨a, L, ha_mem, ha0, hspan, hL_bot, hL_cop, -, -, -⟩ :=
    idealKernel_crt_sep hp W hπ hJ_bot hJ_cop one_ne_zero
  have hψ_deg : ψ.degree = N := degree_eq_absNorm_of_ker_eq hp hπ hJ_bot hJ_cop hψ_ker
  constructor
  · rintro ⟨C, hC⟩
    have hC' : C • W'.toAffine = W.toAffine := by rw [← hC]
    let φβ : Isogeny W.toAffine W.toAffine := (variableChangeIsogeny C hC').comp ψ
    have hβ_mem_sub := QuadraticEnd.toFractionField_mem_order hπ (Hom.ofIsogeny φβ)
    let β : 𝓞 K := ⟨QuadraticEnd.toFractionField hπ (Hom.ofIsogeny φβ),
      O.le_ringOfIntegers hβ_mem_sub⟩
    have hβ_mem : β ∈ O.toRingOfIntegers := (NumberFieldOrder.mem_toRingOfIntegers _).mpr hβ_mem_sub
    have hβ0 : β ≠ 0 := fun h ↦ Hom.ofIsogeny_ne_zero φβ <|
      QuadraticEnd.toFractionField_injective hπ (by rw [map_zero]; exact congrArg Subtype.val h)
    have hφβ_eq : isogenyOfOrderElem hπ β hβ_mem hβ0 = φβ := by
      apply Hom.ofIsogeny_injective; apply QuadraticEnd.toFractionField_injective hπ
      rw [ofIsogeny_isogenyOfOrderElem, toFractionField_homOfOrderElem]; rfl
    have hβ_norm : Ideal.absNorm (Ideal.span {β}) = N := by
      rw [← degree_isogenyOfOrderElem hπ β hβ_mem hβ0, hφβ_eq, Isogeny.degree_comp,
        degree_variableChangeIsogeny, one_mul, hψ_deg]
    have dvd_of_ker_le : ∀ {b : 𝓞 K} (hb_mem : b ∈ O.toRingOfIntegers) (hb0 : b ≠ 0),
        (ψ.map (algebraMap F Kbar)).ker ≤
          ((isogenyOfOrderElem hπ b hb_mem hb0).map (algebraMap F Kbar)).ker → β ∣ b := by
      intro b hb_mem hb0 hle
      obtain ⟨g, hg⟩ := exists_comp_eq_of_ker_le (ψ₁ := ψ) hle
      have hCinv : C⁻¹ • W.toAffine = W'.toAffine := by rw [← hC', inv_smul_smul]
      let h : Isogeny W.toAffine W.toAffine := g.comp (variableChangeIsogeny C⁻¹ hCinv)
      have hh : h.comp φβ = isogenyOfOrderElem hπ b hb_mem hb0 := by
        simp only [h, φβ, Isogeny.comp_assoc,
          ← Isogeny.comp_assoc (variableChangeIsogeny C⁻¹ hCinv),
          variableChangeIsogeny_comp, inv_mul_cancel, variableChangeIsogeny_one,
          Isogeny.id_comp, hg]
      refine ⟨⟨QuadraticEnd.toFractionField hπ (Hom.ofIsogeny h),
        O.le_ringOfIntegers (QuadraticEnd.toFractionField_mem_order hπ _)⟩, Subtype.ext ?_⟩
      have heq := congrArg (fun ξ ↦ QuadraticEnd.toFractionField hπ (Hom.ofIsogeny ξ)) hh
      rw [← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.mul_def, map_mul, ofIsogeny_isogenyOfOrderElem,
        toFractionField_homOfOrderElem, mul_comm] at heq
      change (b : QuadraticEnd.FractionField hπ) = (β : QuadraticEnd.FractionField hπ) * _
      exact heq.symm
    have hβ_dvd_a : β ∣ a := dvd_of_ker_le ha_mem ha0 (hψ_ker ▸ idealKernel_le_isogenyOfOrderElem hπ
      ((hspan ▸ Ideal.mul_le_left) (Ideal.subset_span (Set.mem_singleton a))) ha_mem ha0)
    have hβ_dvd_N : β ∣ (N : 𝓞 K) := dvd_of_ker_le (natCast_mem _ _) (Nat.cast_ne_zero.mpr hN)
      (hψ_ker ▸ idealKernel_le_isogenyOfOrderElem hπ (Ideal.absNorm_mem J) _ _)
    have hL_cop_N : L ⊔ Ideal.span {(N : 𝓞 K)} = ⊤ :=
      sup_span_natCast_eq_top_of_coprime_absNorm
        (coprime_absNorm_of_sup_span_natCast_eq_top hL_bot
          hL_cop).coprime_mul_right_right.coprime_mul_right_right.coprime_mul_right_right
    have hβ_cop_L : Ideal.span {β} ⊔ L = ⊤ := top_unique (by
      rw [← hL_cop_N, sup_comm]
      exact sup_le_sup_right (Ideal.span_singleton_le_span_singleton.mpr hβ_dvd_N) L)
    have hJ_le_β : J ≤ Ideal.span {β} := by
      calc J = J * ⊤ := (Ideal.mul_top J).symm
        _ = J * (Ideal.span {β} ⊔ L) := by rw [hβ_cop_L]
        _ = J * Ideal.span {β} ⊔ J * L := Ideal.mul_sup J _ L
        _ ≤ Ideal.span {β} ⊔ Ideal.span {β} := sup_le_sup Ideal.mul_le_right
              (hspan ▸ Ideal.span_singleton_le_span_singleton.mpr hβ_dvd_a)
        _ = Ideal.span {β} := sup_idem _
    obtain ⟨R, hR⟩ := Ideal.dvd_iff_le.mpr hJ_le_β
    have hRnorm : Ideal.absNorm R = 1 := by
      have h := congrArg Ideal.absNorm hR
      rw [map_mul, hβ_norm] at h
      exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero hN) (by simpa using h.symm)
    rw [Ideal.absNorm_eq_one_iff.mp hRnorm, Ideal.mul_top] at hR
    exact ⟨β, hβ_mem, hR⟩
  · rintro ⟨β, hβ_mem, rfl⟩
    have hβ0 : β ≠ 0 := fun h ↦ hJ_bot (by simp [h])
    let φβ := isogenyOfOrderElem hπ β hβ_mem hβ0
    have hφβ_deg : φβ.degree = N := degree_isogenyOfOrderElem hπ β hβ_mem hβ0
    have hN_cop_p : Nat.Coprime N p :=
      (coprime_absNorm_of_sup_span_natCast_eq_top hJ_bot hJ_cop).coprime_mul_right_right
    have : Algebra.IsSeparable φβ.fieldPullback.fieldRange W.toAffine.FunctionField :=
      isSeparable_of_not_dvd_degree hp φβ (fun h ↦
        hp.not_dvd_one (hN_cop_p.symm.gcd_eq_one ▸ Nat.dvd_gcd (dvd_refl p) (hφβ_deg ▸ h)))
    have := Isogeny.isSeparable_map φβ (algebraMap F Kbar)
    have := Isogeny.isSeparable_map ψ (algebraMap F Kbar)
    have hle : (ψ.map (algebraMap F Kbar)).ker ≤ (φβ.map (algebraMap F Kbar)).ker := by
      rw [hψ_ker]
      exact idealKernel_le_isogenyOfOrderElem hπ (Ideal.subset_span (Set.mem_singleton β))
        hβ_mem hβ0
    have hcard_eq : Nat.card (φβ.map (algebraMap F Kbar)).ker =
        Nat.card (ψ.map (algebraMap F Kbar)).ker := by
      rw [Isogeny.card_ker_eq_degree, Isogeny.degree_map, hφβ_deg,
        Isogeny.card_ker_eq_degree, Isogeny.degree_map, hψ_deg]
    obtain ⟨C, hC, -⟩ :=
      exists_variableChange_of_ker_eq (AddSubgroup.eq_of_le_of_card_ge hle hcard_eq.le)
    exact ⟨C, by simpa using hC⟩

/-- **Multiplicativity of ideal quotients**: quotienting by `J₁` and then by the transported ideal
`J₂'` yields the same kernel as quotienting by `J₁ * J₂`. -/
private theorem ker_comp_eq_idealKernel_mul {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} (hp : p.Prime) [CharP F p]
    {W W₁ W₂ : WeierstrassCurve F} [W.IsElliptic] [W₁.IsElliptic] [W₂.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    {J₁ J₂ : Ideal (𝓞 (QuadraticEnd.FractionField hπ))} (hJ₁_bot : J₁ ≠ ⊥) (hJ₂_bot : J₂ ≠ ⊥)
    (hJ₁_cop : J₁ ⊔ Ideal.span {((p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤)
    (hJ₂_cop : J₂ ⊔ Ideal.span {((p * (QuadraticEnd.order hπ).index : ℕ) :
      𝓞 (QuadraticEnd.FractionField hπ))} = ⊤)
    {ψ₁ : Isogeny W.toAffine W₁.toAffine}
    [Algebra.IsSeparable ψ₁.fieldPullback.fieldRange W.toAffine.FunctionField]
    (hψ₁_ker : (ψ₁.map (algebraMap F (AlgebraicClosure F))).ker = idealKernel W hπ J₁)
    (horder : let hπ₁ := frobenius_notMem_intCast_of_isogeny ψ₁ hπ
      ∀ x, x ∈ (QuadraticEnd.order hπ).toSubalgebra ↔
        isogenyAlgEquiv ψ₁ hπ hπ₁ x ∈ (QuadraticEnd.order hπ₁).toSubalgebra)
    {ψ₂ : Isogeny W₁.toAffine W₂.toAffine}
    [Algebra.IsSeparable ψ₂.fieldPullback.fieldRange W₁.toAffine.FunctionField]
    (hψ₂_ker : let hπ₁ := frobenius_notMem_intCast_of_isogeny ψ₁ hπ
      (ψ₂.map (algebraMap F (AlgebraicClosure F))).ker =
        idealKernel W₁ hπ₁
          (J₂.map (ringOfIntegersEquiv (isogenyAlgEquiv ψ₁ hπ hπ₁)).toRingHom)) :
    ((ψ₂.comp ψ₁).map (algebraMap F (AlgebraicClosure F))).ker = idealKernel W hπ (J₁ * J₂) := by
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let hπ₁ := frobenius_notMem_intCast_of_isogeny ψ₁ hπ
  let e := ringOfIntegersEquiv (isogenyAlgEquiv ψ₁ hπ hπ₁)
  let Kbar := AlgebraicClosure F
  let N₁ := Ideal.absNorm J₁
  let N₂ := Ideal.absNorm J₂
  have hN₁ : N₁ ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ₁_bot
  have hN₂ : N₂ ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ₂_bot
  obtain ⟨a₁, L₁, ha₁_mem, ha₁0, hspan₁, hL₁_bot, hL₁_cop, -, -, -⟩ :=
    idealKernel_crt_sep hp W hπ hJ₁_bot hJ₁_cop hN₂
  obtain ⟨a₂, L₂, ha₂_mem, ha₂0, hspan₂, hL₂_bot, hL₂_cop, -, -, -⟩ :=
    idealKernel_crt_sep hp W hπ hJ₂_bot hJ₂_cop hN₁
  have hJ₁₂_bot : J₁ * J₂ ≠ ⊥ := mul_ne_zero hJ₁_bot hJ₂_bot
  have hJ₁₂_cop : (J₁ * J₂) ⊔ Ideal.span {((p * O.index : ℕ) : 𝓞 K)} = ⊤ :=
    Ideal.isCoprime_iff_sup_eq.mp <|
      (Ideal.isCoprime_iff_sup_eq.mpr hJ₁_cop).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hJ₂_cop)
  have hL₁₂_cop :
      (L₁ * L₂) ⊔ Ideal.span {((Ideal.absNorm (J₁ * J₂) * p * O.index : ℕ) : 𝓞 K)} = ⊤ := by
    rw [map_mul]; rw [mul_comm (Ideal.absNorm J₂) N₁] at hL₂_cop
    exact Ideal.isCoprime_iff_sup_eq.mp <|
      (Ideal.isCoprime_iff_sup_eq.mpr hL₁_cop).mul_left (Ideal.isCoprime_iff_sup_eq.mpr hL₂_cop)
  obtain ⟨hker₁₂, hcard₁₂, -⟩ := idealKernel_eq_inf_crt hp W hπ hJ₁₂_bot hJ₁₂_cop
    (mul_mem ha₁_mem ha₂_mem) (mul_ne_zero ha₁0 ha₂0)
    (by rw [← Ideal.span_singleton_mul_span_singleton, hspan₁, hspan₂]; ring)
    (mul_ne_zero hL₁_bot hL₂_bot) hL₁₂_cop
  obtain ⟨hJ₂'_bot, hJ₂'_cop⟩ :=
    ideal_map_coprime_prime_index (isogenyAlgEquiv ψ₁ hπ hπ₁) horder hJ₂_bot hJ₂_cop
  have hψ₁_deg : ψ₁.degree = N₁ := degree_eq_absNorm_of_ker_eq hp hπ hJ₁_bot hJ₁_cop hψ₁_ker
  have hψ₂_deg : ψ₂.degree = N₂ :=
    (degree_eq_absNorm_of_ker_eq hp hπ₁ hJ₂'_bot hJ₂'_cop hψ₂_ker).trans
      (absNorm_map_ringEquiv e J₂)
  have : Algebra.IsSeparable (ψ₂.comp ψ₁).fieldPullback.fieldRange W.toAffine.FunctionField :=
    (Isogeny.isSeparable_comp_iff ψ₂ ψ₁).mpr ⟨inferInstance, inferInstance⟩
  have := Isogeny.isSeparable_map (ψ₂.comp ψ₁) (algebraMap F Kbar)
  have ker_mul_le : ∀ {x₁ x₂ : 𝓞 K} (hx₁J : x₁ ∈ J₁) (hx₁O : x₁ ∈ O.toRingOfIntegers)
      (hx₁0 : x₁ ≠ 0) (hx₂J : x₂ ∈ J₂) (hx₂O : x₂ ∈ O.toRingOfIntegers) (hx₂0 : x₂ ≠ 0),
      ((ψ₂.comp ψ₁).map (algebraMap F Kbar)).ker ≤
        ((isogenyOfOrderElem hπ (x₁ * x₂) (mul_mem hx₁O hx₂O)
          (mul_ne_zero hx₁0 hx₂0)).map (algebraMap F Kbar)).ker := by
    intro x₁ x₂ hx₁J hx₁O hx₁0 hx₂J hx₂O hx₂0
    let φx₁ := isogenyOfOrderElem hπ x₁ hx₁O hx₁0
    let φx₂ := isogenyOfOrderElem hπ x₂ hx₂O hx₂0
    have hex₂_mem : e x₂ ∈ (QuadraticEnd.order hπ₁).toRingOfIntegers :=
      (NumberFieldOrder.mem_toRingOfIntegers _).mpr
        ((horder x₂.1).mp ((NumberFieldOrder.mem_toRingOfIntegers _).mp hx₂O))
    have hex₂0 : e x₂ ≠ 0 := by simpa using hx₂0
    let φex₂ := isogenyOfOrderElem hπ₁ (e x₂) hex₂_mem hex₂0
    let φx₁₂ := isogenyOfOrderElem hπ (x₁ * x₂) (mul_mem hx₁O hx₂O) (mul_ne_zero hx₁0 hx₂0)
    obtain ⟨g1, hg1⟩ := exists_comp_eq_of_ker_le (ψ₁ := ψ₁) (ψ₂ := φx₁)
      (by rw [hψ₁_ker]; exact idealKernel_le_isogenyOfOrderElem hπ hx₁J hx₁O hx₁0)
    obtain ⟨g2, hg2⟩ := exists_comp_eq_of_ker_le (ψ₁ := ψ₂) (ψ₂ := φex₂) (by
      rw [hψ₂_ker]
      exact idealKernel_le_isogenyOfOrderElem hπ₁ (Ideal.mem_map_of_mem e.toRingHom hx₂J)
        hex₂_mem hex₂0)
    have hcomm : (Hom.ofIsogeny ψ₁).comp (Hom.ofIsogeny φx₂) =
        (Hom.ofIsogeny φex₂).comp (Hom.ofIsogeny ψ₁) := by
      rw [comp_eq_iff_isogenyAlgEquiv ψ₁ hπ hπ₁, ofIsogeny_isogenyOfOrderElem,
        ofIsogeny_isogenyOfOrderElem, toFractionField_homOfOrderElem,
        toFractionField_homOfOrderElem]; rfl
    have hfact : φx₁₂ = (g1.comp g2).comp (ψ₂.comp ψ₁) := by
      apply Hom.ofIsogeny_injective
      have hmul_hom : Hom.ofIsogeny φx₁₂ = (Hom.ofIsogeny φx₁).comp (Hom.ofIsogeny φx₂) := by
        apply QuadraticEnd.toFractionField_injective hπ
        rw [← Hom.mul_def, map_mul, ofIsogeny_isogenyOfOrderElem, ofIsogeny_isogenyOfOrderElem,
          ofIsogeny_isogenyOfOrderElem, toFractionField_homOfOrderElem,
          toFractionField_homOfOrderElem, toFractionField_homOfOrderElem]; rfl
      rw [hmul_hom, ← hg1, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_assoc, hcomm, ← hg2,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny,
        ← Hom.ofIsogeny_comp_ofIsogeny, ← Hom.ofIsogeny_comp_ofIsogeny, Hom.comp_assoc,
        Hom.comp_assoc]
    change ((ψ₂.comp ψ₁).map (algebraMap F Kbar)).ker ≤ (φx₁₂.map (algebraMap F Kbar)).ker
    rw [hfact, Isogeny.comp_map (g1.comp g2) (ψ₂.comp ψ₁)]
    exact Isogeny.ker_le_ker_comp _ _
  have hle : ((ψ₂.comp ψ₁).map (algebraMap F Kbar)).ker ≤ idealKernel W hπ (J₁ * J₂) := by
    rw [hker₁₂]
    refine le_inf (ker_mul_le ((hspan₁ ▸ Ideal.mul_le_left) (Ideal.subset_span
        (Set.mem_singleton a₁))) ha₁_mem ha₁0
      ((hspan₂ ▸ Ideal.mul_le_left) (Ideal.subset_span (Set.mem_singleton a₂))) ha₂_mem ha₂0) ?_
    have hN₁₂_eq : mulByIntIsogenyOfNeZero W.toAffine
          (Int.natCast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ₁₂_bot)) =
        isogenyOfOrderElem hπ ((N₁ : 𝓞 K) * (N₂ : 𝓞 K))
          (mul_mem (natCast_mem _ _) (natCast_mem _ _))
          (mul_ne_zero (Nat.cast_ne_zero.mpr hN₁) (Nat.cast_ne_zero.mpr hN₂)) := by
      apply Hom.ofIsogeny_injective; apply QuadraticEnd.toFractionField_injective hπ
      dsimp only [mulByIntIsogenyOfNeZero]
      rw [ofIsogeny_mulByIntIsogeny, ofIsogeny_isogenyOfOrderElem, toFractionField_homOfOrderElem,
        map_zsmul, ← Hom.one_def, map_one, zsmul_eq_mul, mul_one,
        show Ideal.absNorm (J₁ * J₂) = N₁ * N₂ from map_mul _ _ _]
      push_cast; rfl
    rw [hN₁₂_eq]
    exact ker_mul_le (Ideal.absNorm_mem J₁) (natCast_mem _ _) (Nat.cast_ne_zero.mpr hN₁)
      (Ideal.absNorm_mem J₂) (natCast_mem _ _) (Nat.cast_ne_zero.mpr hN₂)
  let Φ₁₂ := ((isogenyOfOrderElem hπ (a₁ * a₂) (mul_mem ha₁_mem ha₂_mem)
      (mul_ne_zero ha₁0 ha₂0)).map (algebraMap F Kbar)).ker ⊓
    ((mulByIntIsogenyOfNeZero W.toAffine
      (Int.natCast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp hJ₁₂_bot))).map
      (algebraMap F Kbar)).ker
  rw [hker₁₂] at hle
  have hcard_eq : Nat.card Φ₁₂ = Nat.card ((ψ₂.comp ψ₁).map (algebraMap F Kbar)).ker := by
    rw [hcard₁₂, map_mul, Isogeny.card_ker_eq_degree, Isogeny.degree_map,
      Isogeny.degree_comp, hψ₁_deg, hψ₂_deg, mul_comm]
  have : Finite ↥Φ₁₂ := Nat.finite_of_card_ne_zero (by
    rw [hcard_eq, Isogeny.card_ker_eq_degree]; exact Isogeny.degree_ne_zero _)
  rw [hker₁₂]
  exact AddSubgroup.eq_of_le_of_card_ge hle hcard_eq.le

private theorem ker_id_eq_idealKernel_top {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} (hp : p.Prime) [CharP F p]
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine)) :
    ((Isogeny.id W.toAffine).map (algebraMap F (AlgebraicClosure F))).ker =
      idealKernel W hπ ⊤ := by
  have h1_mem : (1 : 𝓞 (QuadraticEnd.FractionField hπ)) ∈
      (QuadraticEnd.order hπ).toRingOfIntegers := one_mem _
  have hone : isogenyOfOrderElem hπ 1 h1_mem one_ne_zero = Isogeny.id W.toAffine := by
    apply Hom.ofIsogeny_injective; apply QuadraticEnd.toFractionField_injective hπ
    rw [ofIsogeny_isogenyOfOrderElem, toFractionField_homOfOrderElem, ← Hom.id_def,
      ← Hom.one_def, map_one]; rfl
  have hle : idealKernel W hπ ⊤ ≤
      ((Isogeny.id W.toAffine).map (algebraMap F (AlgebraicClosure F))).ker :=
    hone ▸ idealKernel_le_isogenyOfOrderElem hπ Submodule.mem_top h1_mem one_ne_zero
  have : Algebra.IsSeparable (Isogeny.id W.toAffine).fieldPullback.fieldRange
      W.toAffine.FunctionField :=
    isSeparable_of_not_dvd_degree hp _ (by rw [Isogeny.degree_id]; exact hp.not_dvd_one)
  have := Isogeny.isSeparable_map (Isogeny.id W.toAffine) (algebraMap F (AlgebraicClosure F))
  have hbot : ((Isogeny.id W.toAffine).map (algebraMap F (AlgebraicClosure F))).ker = ⊥ :=
    AddSubgroup.eq_bot_of_card_le _ (by
      rw [Isogeny.card_ker_eq_degree, Isogeny.degree_map, Isogeny.degree_id])
  exact hbot.trans (le_antisymm (hle.trans hbot.le) bot_le).symm

/-! ### Part 2: Horizontal Order Preservation and Frobenius Trace Invariance -/

/-- One AGM step induces an `F`-isogeny `agmCurve v → agmCurve (agmStep hnsq v)`. -/
theorem agmCurve_isogenous_step {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    Nonempty (Isogeny (agmCurve v).toAffine (agmCurve (agmStep hnsq v)).toAffine) := by
  classical
  exact ⟨agmIsogeny hnsq v⟩

/-- An AGM step preserves the Frobenius trace of `agmCurve`. -/
theorem agmCurve_frobeniusTrace_step {F : Type*} [Field F] [Finite F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    (agmCurve (agmStep hnsq v)).frobeniusTrace = (agmCurve v).frobeniusTrace := by
  classical
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
  let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
  exact (agmIsogeny hnsq v).frobeniusTrace_eq.symm

private theorem mem_toRingOfIntegers_of_two_mul_mem {K : Type*} [Field K] [NumberField K]
    (hK : Module.finrank ℚ K = 2) {O : NumberFieldOrder K} (hodd : Odd O.index) {y : 𝓞 K}
    (h2y : 2 * y ∈ O.toRingOfIntegers) : y ∈ O.toRingOfIntegers := by
  obtain ⟨k, hk⟩ := hodd
  have hy_cond : (O.index : 𝓞 K) * y ∈ O.conductor := by
    rw [O.conductor_eq_span_index hK, Ideal.mem_span_singleton]; exact ⟨y, rfl⟩
  have hmem : ((k + 1 : ℕ) : 𝓞 K) * (2 * y) - (O.index : 𝓞 K) * y ∈ O.toRingOfIntegers :=
    sub_mem (mul_mem (natCast_mem _ _) h2y) (O.conductor_le_toRingOfIntegers hy_cond)
  rwa [show ((k + 1 : ℕ) : 𝓞 K) * (2 * y) - (O.index : 𝓞 K) * y = y by
    rw [hk]; push_cast; ring] at hmem

/-- **Horizontal order preservation**: the explicit AGM 2-isogeny `agmIsogeny` maps
`QuadraticEnd.order hπ` isomorphically onto `QuadraticEnd.order hπ'`. -/
theorem agmIsogeny_preserves_order {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    let hπ' := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve (agmStep hnsq v))
    ∀ x, x ∈ (QuadraticEnd.order hπ).toSubalgebra ↔
      isogenyAlgEquiv (agmIsogeny hnsq v) hπ hπ' x ∈ (QuadraticEnd.order hπ').toSubalgebra := by
  intro hnsq h2 _ _ hπ hπ' x
  let O := QuadraticEnd.order hπ
  let O' := QuadraticEnd.order hπ'
  let φ := agmIsogeny hnsq v
  let e := isogenyAlgEquiv φ hπ hπ'
  have hidx_odd : Odd O.index :=
    (exists_splitting_two_of_discr_mod_eight (QuadraticEnd.finrank_fractionField_eq_two hπ) O
      (QuadraticEnd.neg_endDiscr_eq_discr hπ).symm (endDiscr_agmCurve_mod_eight hq4 v)).1
  have hidx'_odd : Odd O'.index :=
    (exists_splitting_two_of_discr_mod_eight (QuadraticEnd.finrank_fractionField_eq_two hπ') O'
      (QuadraticEnd.neg_endDiscr_eq_discr hπ').symm
      (endDiscr_agmCurve_mod_eight hq4 (agmStep hnsq v))).1
  constructor
  · intro hx
    have h2x := degree_mul_isogenyAlgEquiv_mem_order φ hπ hπ' hx
    rw [agmIsogeny_degree, Nat.cast_ofNat] at h2x
    let yO : 𝓞 (QuadraticEnd.FractionField hπ') :=
      ringOfIntegersEquiv e ⟨x, O.le_ringOfIntegers hx⟩
    have h2yO : (2 : 𝓞 _) * yO ∈ O'.toRingOfIntegers := by
      rw [NumberFieldOrder.mem_toRingOfIntegers]
      push_cast
      change (2 : QuadraticEnd.FractionField hπ') * e x ∈ O'.toSubalgebra
      exact h2x
    exact (NumberFieldOrder.mem_toRingOfIntegers O').mp
      (mem_toRingOfIntegers_of_two_mul_mem (QuadraticEnd.finrank_fractionField_eq_two hπ')
        hidx'_odd h2yO)
  · intro hy
    have h2y := degree_mul_isogenyAlgEquiv_symm_mem_order φ hπ hπ' hy
    rw [agmIsogeny_degree, Nat.cast_ofNat, AlgEquiv.symm_apply_apply] at h2y
    let xO : 𝓞 (QuadraticEnd.FractionField hπ) :=
      ringOfIntegersEquiv e.symm ⟨e x, O'.le_ringOfIntegers hy⟩
    have h2xO : (2 : 𝓞 _) * xO ∈ O.toRingOfIntegers := by
      rw [NumberFieldOrder.mem_toRingOfIntegers]
      push_cast
      change (2 : QuadraticEnd.FractionField hπ) * e.symm (e x) ∈ O.toSubalgebra
      rw [AlgEquiv.symm_apply_apply]
      exact h2y
    have hxO := (NumberFieldOrder.mem_toRingOfIntegers O).mp
      (mem_toRingOfIntegers_of_two_mul_mem (QuadraticEnd.finrank_fractionField_eq_two hπ)
        hidx_odd h2xO)
    change e.symm (e x) ∈ O.toSubalgebra at hxO
    rwa [AlgEquiv.symm_apply_apply] at hxO

/-! ### Part 3: Ideal-Kernel Identification for `agmIsogeny` -/

private theorem ringChar_prime_ne_two {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) : (ringChar F).Prime ∧ ringChar F ≠ 2 :=
  ⟨CharP.prime_ringChar F, fun h ↦ two_ne_zero_of_card_mod_four hq4 <| by
    have hc : ((ringChar F : ℕ) : F) = 0 := ringChar.Nat.cast_ringChar
    rwa [h, Nat.cast_ofNat] at hc⟩

private theorem mem_idealKernel_span_two_pair {F : Type*} [Field F] [Finite F]
    [DecidableEq (AlgebraicClosure F)] {p : ℕ} (hp : p.Prime) [CharP F p] (hp2 : p ≠ 2)
    (W : WeierstrassCurve F) [W.IsElliptic]
    (hπ : Hom.ofIsogeny (frobeniusIsogeny W.toAffine) ∉
      Set.range (Int.cast : ℤ → Hom W.toAffine W.toAffine))
    (hidx : Odd (QuadraticEnd.order hπ).index)
    {ξ : 𝓞 (QuadraticEnd.FractionField hπ)}
    (hξ_mem : ξ ∈ (QuadraticEnd.order hπ).toRingOfIntegers)
    {J : Ideal (𝓞 (QuadraticEnd.FractionField hπ))}
    (hJ_eq : J = Ideal.span {(2 : 𝓞 (QuadraticEnd.FractionField hπ)), ξ})
    (hJ_norm : Ideal.absNorm J = 2 ∨ Ideal.absNorm J = 4)
    {P : (W.toAffine.map (algebraMap F (AlgebraicClosure F))).Point}
    (h2P : (2 : ℕ) • P = 0)
    (hkill : ((homOfOrderElem hπ ξ hξ_mem).map (algebraMap F (AlgebraicClosure F))).pointMap P =
      0) :
    Affine.Point.equivBaseChangeSelf (W.toAffine.map (algebraMap F (AlgebraicClosure F))) P ∈
      idealKernel W hπ J := by
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let Kbar := AlgebraicClosure F
  let ι := algebraMap F Kbar
  have hK2 : Module.finrank ℚ K = 2 := QuadraticEnd.finrank_fractionField_eq_two hπ
  have hJ_bot : J ≠ ⊥ := fun h ↦ by
    rw [h, Ideal.absNorm_bot] at hJ_norm; rcases hJ_norm with h1 | h1 <;> omega
  have hcop2 : Nat.Coprime 2 (p * O.index) :=
    (coprime_two_of_prime_ne_two hp hp2).mul_right (Nat.coprime_two_left.mpr hidx)
  have hJ_cop : J ⊔ Ideal.span {((p * O.index : ℕ) : 𝓞 K)} = ⊤ := by
    refine sup_span_natCast_eq_top_of_coprime_absNorm ?_
    rcases hJ_norm with hn | hn <;> rw [hn]
    · exact hcop2
    · simpa [show (4 : ℕ) = 2 ^ 2 by norm_num] using hcop2.pow_left 2
  obtain ⟨a, L, ha_mem, ha0, hspan, -, -, hφa_sep, hker_eq, -⟩ :=
    idealKernel_crt_sep hp W hπ hJ_bot hJ_cop one_ne_zero
  let φa := isogenyOfOrderElem hπ a ha_mem ha0
  have hN : Ideal.absNorm J ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp hJ_bot
  let φN := mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN)
  have h1 : Affine.Point.equivBaseChangeSelf (W.toAffine.map ι) P ∈ (φa.map ι).ker := by
    let _ := hφa_sep
    have := Isogeny.isSeparable_map φa ι
    rw [Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← Hom.ofIsogeny_map, ofIsogeny_isogenyOfOrderElem]
    obtain ⟨u, w, huw⟩ := Ideal.mem_span_pair.mp
      (hJ_eq ▸ (hspan ▸ Ideal.mul_le_left) (Ideal.subset_span (Set.mem_singleton a)))
    let u' : 𝓞 K := (O.index : 𝓞 K) * u
    let w' : 𝓞 K := (O.index : 𝓞 K) * w
    have hu_cond : u' ∈ O.conductor := by
      rw [O.conductor_eq_span_index hK2, Ideal.mem_span_singleton]; exact ⟨u, rfl⟩
    have hw_cond : w' ∈ O.conductor := by
      rw [O.conductor_eq_span_index hK2, Ideal.mem_span_singleton]; exact ⟨w, rfl⟩
    have hu' : u' ∈ O.toRingOfIntegers := O.conductor_le_toRingOfIntegers hu_cond
    have hw' : w' ∈ O.toRingOfIntegers := O.conductor_le_toRingOfIntegers hw_cond
    have hlin_hom : O.index • homOfOrderElem hπ a ha_mem =
        (homOfOrderElem hπ u' hu') * ((2 : ℕ) • 1) +
          (homOfOrderElem hπ w' hw') * homOfOrderElem hπ ξ hξ_mem := by
      apply QuadraticEnd.toFractionField_injective hπ
      rw [map_nsmul, map_add, map_mul, map_mul, map_nsmul, map_one,
        toFractionField_homOfOrderElem, toFractionField_homOfOrderElem,
        toFractionField_homOfOrderElem, toFractionField_homOfOrderElem,
        nsmul_eq_mul, nsmul_eq_mul, mul_one]
      have hZ := congrArg (fun z : 𝓞 K ↦ (O.index : K) * (z : K)) huw.symm
      simp only [map_add, map_mul, map_ofNat] at hZ
      rw [show (u' : K) = (O.index : K) * (u : K) by push_cast [u']; rfl,
        show (w' : K) = (O.index : K) * (w : K) by push_cast [w']; rfl]
      linear_combination hZ
    obtain ⟨k, hk⟩ := hidx
    have hidx_P : O.index • P = P := by
      rw [hk, add_nsmul, mul_comm 2 k, mul_nsmul', h2P, smul_zero, zero_add, one_nsmul]
    calc ((homOfOrderElem hπ a ha_mem).map ι).pointMap P
        = ((homOfOrderElem hπ a ha_mem).map ι).pointMap (O.index • P) := by rw [hidx_P]
      _ = ((O.index • homOfOrderElem hπ a ha_mem).map ι).pointMap P := by
          rw [Hom.pointMap_nsmul, Hom.map_nsmul, Hom.nsmul_pointMap]
      _ = ((homOfOrderElem hπ u' hu').map ι).pointMap (2 • P) +
            ((homOfOrderElem hπ w' hw').map ι).pointMap
              (((homOfOrderElem hπ ξ hξ_mem).map ι).pointMap P) := by
          rw [hlin_hom]; simp only [Hom.map_add, Hom.add_pointMap, Hom.mul_def, Hom.comp_map,
            Hom.comp_pointMap, Hom.map_nsmul, Hom.one_def, Hom.id_map, Hom.nsmul_pointMap,
            Hom.id_pointMap]
      _ = 0 := by rw [h2P, hkill, Hom.pointMap_zero, Hom.pointMap_zero, add_zero]
  have h2 : Affine.Point.equivBaseChangeSelf (W.toAffine.map ι) P ∈ (φN.map ι).ker := by
    have hφN_map : φN.map ι =
        mulByIntIsogenyOfNeZero (W.toAffine.map ι) (Int.natCast_ne_zero.mpr hN) := by
      apply Hom.ofIsogeny_injective
      dsimp only [φN, mulByIntIsogenyOfNeZero]
      rw [← Hom.ofIsogeny_map, ofIsogeny_mulByIntIsogeny, ofIsogeny_mulByIntIsogeny]
      simpa [Hom.mapAddHom_apply, Hom.id_map] using
        map_zsmul (Hom.mapAddHom (W₁ := W.toAffine) (W₂ := W.toAffine) ι)
          (Ideal.absNorm J : ℤ) (Hom.id W.toAffine)
    rw [hφN_map, mem_ker_mulByIntIsogenyOfNeZero_iff, ← map_zsmul]
    have hNz : (Ideal.absNorm J : ℤ) • P = 0 := by
      rw [natCast_zsmul]
      rcases hJ_norm with hn | hn <;> rw [hn]
      · exact h2P
      · rw [show (4 : ℕ) = 2 * 2 by norm_num, mul_nsmul', h2P, smul_zero]
    rw [hNz, map_zero]
  exact hker_eq.symm ▸ (⟨h1, h2⟩ : Affine.Point.equivBaseChangeSelf (W.toAffine.map ι) P ∈
    (φa.map ι).ker ⊓ (φN.map ι).ker)

/-- **Ideal-kernel identification for `agmIsogeny`**: over a finite field of cardinality
`q ≡ 3 (mod 4)`, the geometric kernel of `agmIsogeny hnsq v` equals `idealKernel (agmCurve v) hπ 𝔭`
for a prime ideal `𝔭` of `𝓞 K` lying above `(2)`. -/
theorem exists_prime_above_two_ker_agmIsogeny {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    ∃ 𝔭 : Ideal (𝓞 (QuadraticEnd.FractionField hπ)),
      𝔭.IsPrime ∧ (2 : 𝓞 (QuadraticEnd.FractionField hπ)) ∈ 𝔭 ∧
      Ideal.absNorm 𝔭 = 2 ∧
      ((agmIsogeny hnsq v).map (algebraMap F (AlgebraicClosure F))).ker =
        idealKernel (agmCurve v) hπ 𝔭 := by
  intro hnsq h2 _ hπ
  let W := agmCurve v
  let W' := agmCurve (agmStep hnsq v)
  let _ : W'.IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
  let hπ' := frobenius_notMem_intCast_of_card_mod_four hq4 W'
  let K := QuadraticEnd.FractionField hπ
  let O := QuadraticEnd.order hπ
  let ι := algebraMap F (AlgebraicClosure F)
  let φ := agmIsogeny hnsq v
  let φK := φ.map ι
  obtain ⟨hp, hp2⟩ := ringChar_prime_ne_two hq4
  have : CharP F (ringChar F) := ringChar.charP F
  have := agmIsogeny_isSeparable hnsq v
  have := Isogeny.isSeparable_map φ ι
  have hcard_ker : Nat.card φK.ker = 2 := by
    rw [Isogeny.card_ker_eq_degree, Isogeny.degree_map, agmIsogeny_degree]
  have : Finite φK.ker := Isogeny.finite_ker φK
  let _ := Fintype.ofFinite φK.ker
  obtain ⟨P₀_sub, hP₀_ne⟩ := Fintype.exists_ne_of_one_lt_card
    (by rw [← Nat.card_eq_fintype_card, hcard_ker]; omega : 1 < Fintype.card φK.ker) 0
  let P₀ := (Affine.Point.equivBaseChangeSelf (W.toAffine.map ι)).symm P₀_sub.1
  have hP₀_mem : Affine.Point.equivBaseChangeSelf (W.toAffine.map ι) P₀ ∈ φK.ker := by simp [P₀]
  have h2P₀ : (2 : ℕ) • P₀ = 0 := by
    have hsub : (2 : ℕ) • P₀_sub = 0 := by
      have h := card_nsmul_eq_zero' (x := P₀_sub); rwa [hcard_ker] at h
    simpa [P₀, map_nsmul] using
      congrArg (Affine.Point.equivBaseChangeSelf (W.toAffine.map ι)).symm
        (congrArg Subtype.val hsub)
  have hker_mem : ∀ Q ∈ φK.ker,
      Q = 0 ∨ Q = Affine.Point.equivBaseChangeSelf (W.toAffine.map ι) P₀ := by
    intro Q hQ
    let S : Finset φK.ker := {0, P₀_sub}
    have hS : S.card = Fintype.card φK.ker := by
      rw [Finset.card_pair hP₀_ne.symm, ← Nat.card_eq_fintype_card, hcard_ker]
    have hmem : (⟨Q, hQ⟩ : φK.ker) ∈ S := (Finset.eq_univ_of_card S hS).symm ▸ Finset.mem_univ _
    simp only [S, Finset.mem_insert, Finset.mem_singleton, Subtype.ext_iff] at hmem
    simpa [P₀] using hmem
  obtain ⟨hidx_odd, ω, 𝔭₁, 𝔭₂, hω_mem, h𝔭₁_eq, h𝔭₂_eq, h𝔭₁_p, h𝔭₂_p, -, h𝔭₁_n, h𝔭₂_n, -⟩ :=
    exists_splitting_two_of_discr_mod_eight (QuadraticEnd.finrank_fractionField_eq_two hπ) O
      (QuadraticEnd.neg_endDiscr_eq_discr hπ).symm (endDiscr_agmCurve_mod_eight hq4 v)
  let ω' := ringOfIntegersEquiv (isogenyAlgEquiv φ hπ hπ') ω
  have hω'_mem : ω' ∈ (QuadraticEnd.order hπ').toRingOfIntegers :=
    (NumberFieldOrder.mem_toRingOfIntegers _).mpr
      ((agmIsogeny_preserves_order hq4 v ω.1).mp
        ((NumberFieldOrder.mem_toRingOfIntegers _).mp hω_mem))
  let fω := homOfOrderElem hπ ω hω_mem
  have hcomm : (Hom.ofIsogeny φ).comp fω =
      (homOfOrderElem hπ' ω' hω'_mem).comp (Hom.ofIsogeny φ) := by
    rw [comp_eq_iff_isogenyAlgEquiv φ hπ hπ', toFractionField_homOfOrderElem,
      toFractionField_homOfOrderElem]; rfl
  have hfω_ker :
      Affine.Point.equivBaseChangeSelf (W.toAffine.map ι) ((fω.map ι).pointMap P₀) ∈ φK.ker := by
    have hφP₀ : ((Hom.ofIsogeny φ).map ι).pointMap P₀ = 0 := by
      rw [Hom.ofIsogeny_map, Hom.pointMap_ofIsogeny_eq_toPointHom,
        ← Isogeny.mem_ker_iff_toPointHom_eq_zero]
      exact hP₀_mem
    rw [Isogeny.mem_ker_iff_toPointHom_eq_zero, ← Hom.pointMap_ofIsogeny_eq_toPointHom,
      ← Hom.ofIsogeny_map, ← Hom.comp_pointMap, ← Hom.comp_map, hcomm, Hom.comp_map,
      Hom.comp_pointMap, hφP₀, Hom.pointMap_zero]
  have finish : ∀ {ξ : 𝓞 K} (hξ_mem : ξ ∈ O.toRingOfIntegers) {𝔭 : Ideal (𝓞 K)},
      𝔭 = Ideal.span {(2 : 𝓞 K), ξ} → 𝔭.IsPrime → Ideal.absNorm 𝔭 = 2 →
      ((homOfOrderElem hπ ξ hξ_mem).map ι).pointMap P₀ = 0 →
      𝔭.IsPrime ∧ (2 : 𝓞 K) ∈ 𝔭 ∧ Ideal.absNorm 𝔭 = 2 ∧ φK.ker = idealKernel W hπ 𝔭 := by
    intro ξ hξ_mem 𝔭 h𝔭_eq h𝔭_p h𝔭_n hkill
    have hP₀_ideal := mem_idealKernel_span_two_pair hp hp2 W hπ hidx_odd hξ_mem h𝔭_eq
      (Or.inl h𝔭_n) h2P₀ hkill
    have hle : φK.ker ≤ idealKernel W hπ 𝔭 := fun Q hQ ↦ by
      rcases hker_mem Q hQ with rfl | rfl; exacts [zero_mem _, hP₀_ideal]
    have h𝔭_bot : 𝔭 ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at h𝔭_n; omega
    have h𝔭_cop : 𝔭 ⊔ Ideal.span {((ringChar F * O.index : ℕ) : 𝓞 K)} = ⊤ :=
      sup_span_natCast_eq_top_of_coprime_absNorm
        (h𝔭_n ▸ (coprime_two_of_prime_ne_two hp hp2).mul_right (Nat.coprime_two_left.mpr hidx_odd))
    obtain ⟨a, -, ha_mem, ha0, -, -, -, -, hker_ideal, hcard_ideal⟩ :=
      idealKernel_crt_sep hp W hπ h𝔭_bot h𝔭_cop one_ne_zero
    have hN : Ideal.absNorm 𝔭 ≠ 0 := mt Ideal.absNorm_eq_zero_iff.mp h𝔭_bot
    let Φ := ((isogenyOfOrderElem hπ a ha_mem ha0).map ι).ker ⊓
      ((mulByIntIsogenyOfNeZero W.toAffine (Int.natCast_ne_zero.mpr hN)).map ι).ker
    rw [hker_ideal] at hle
    have : Finite ↥Φ :=
      Nat.finite_of_card_ne_zero (by rw [hcard_ideal]; omega)
    refine ⟨h𝔭_p, h𝔭_eq ▸ Ideal.subset_span (Set.mem_insert _ _), h𝔭_n, ?_⟩
    rw [hker_ideal]
    exact AddSubgroup.eq_of_le_of_card_ge hle
      (by rw [hcard_ideal, h𝔭_n, hcard_ker])
  rcases hker_mem _ hfω_ker with h0 | h1
  · exact ⟨𝔭₁, finish hω_mem h𝔭₁_eq h𝔭₁_p h𝔭₁_n
      ((Affine.Point.equivBaseChangeSelf _).injective (by simpa using h0))⟩
  · have hω1_mem : ω - 1 ∈ O.toRingOfIntegers := sub_mem hω_mem (one_mem _)
    have hfω1 : homOfOrderElem hπ (ω - 1) hω1_mem = fω - 1 := by
      apply QuadraticEnd.toFractionField_injective hπ
      rw [map_sub, map_one, toFractionField_homOfOrderElem, toFractionField_homOfOrderElem]; rfl
    have hkill : ((homOfOrderElem hπ (ω - 1) hω1_mem).map ι).pointMap P₀ = 0 := by
      rw [hfω1, Hom.map_sub, Hom.one_def, Hom.id_map, Hom.sub_pointMap, Hom.id_pointMap,
        (Affine.Point.equivBaseChangeSelf _).injective h1, sub_self]
    exact ⟨𝔭₂, finish hω1_mem h𝔭₂_eq h𝔭₂_p h𝔭₂_n hkill⟩

/-! ### Part 4: Iterated Non-Backtracking and Exact Period -/

private noncomputable def agmIsogenyIterateAux {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) :
    (n : ℕ) → (v : AdmissiblePair F) →
      Isogeny (agmCurve v).toAffine (agmCurve ((agmStep hnsq)^[n] v)).toAffine
  | 0, v => Isogeny.id (agmCurve v).toAffine
  | n + 1, v => (agmIsogenyIterateAux hnsq n (agmStep hnsq v)).comp (agmIsogeny hnsq v)

/-- The `n`-fold composition `agmCurve v → agmCurve ((agmStep hnsq)^[n] v)` of `agmIsogeny`. -/
noncomputable def agmIsogenyIterate {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) (n : ℕ) :
    Isogeny (agmCurve v).toAffine (agmCurve ((agmStep hnsq)^[n] v)).toAffine :=
  agmIsogenyIterateAux hnsq n v

@[simp]
theorem agmIsogenyIterate_zero {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmIsogenyIterate hnsq v 0 = Isogeny.id (agmCurve v).toAffine := by rfl

@[simp]
theorem agmIsogenyIterate_succ {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) (n : ℕ) :
    agmIsogenyIterate hnsq v (n + 1) =
      (agmIsogenyIterate hnsq (agmStep hnsq v) n).comp (agmIsogeny hnsq v) := by rfl

/-- `agmIsogenyIterate hnsq v n` is separable for every `n`. -/
theorem agmIsogenyIterate_isSeparable {F : Type*} [Field F] [Finite F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) (n : ℕ) :
    Algebra.IsSeparable (agmIsogenyIterate hnsq v n).fieldPullback.fieldRange
      (agmCurve v).toAffine.FunctionField := by
  have hp : (ringChar F).Prime := CharP.prime_ringChar F
  have : CharP F (ringChar F) := ringChar.charP F
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  induction n generalizing v with
  | zero =>
    have hsep : Algebra.IsSeparable (Isogeny.id (agmCurve v).toAffine).fieldPullback.fieldRange
        (agmCurve v).toAffine.FunctionField :=
      isSeparable_of_not_dvd_degree hp _ (by rw [Isogeny.degree_id]; exact hp.not_dvd_one)
    rwa [agmIsogenyIterate_zero]
  | succ n ih =>
    rw [agmIsogenyIterate_succ]
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
    let _ : (agmCurve ((agmStep hnsq)^[n] (agmStep hnsq v))).IsElliptic :=
      isElliptic_agmCurve h2 _
    exact (Isogeny.isSeparable_comp_iff _ _).mpr
      ⟨ih (agmStep hnsq v), agmIsogeny_isSeparable hnsq v⟩

private noncomputable def agmPrime {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    Ideal (𝓞 (QuadraticEnd.FractionField hπ)) :=
  Classical.choose (exists_prime_above_two_ker_agmIsogeny hq4 v)

private theorem agmPrime_spec {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    (agmPrime hq4 v).IsPrime ∧ (2 : 𝓞 (QuadraticEnd.FractionField hπ)) ∈ agmPrime hq4 v ∧
      Ideal.absNorm (agmPrime hq4 v) = 2 ∧
      ((agmIsogeny hnsq v).map (algebraMap F (AlgebraicClosure F))).ker =
        idealKernel (agmCurve v) hπ (agmPrime hq4 v) :=
  Classical.choose_spec (exists_prime_above_two_ker_agmIsogeny hq4 v)

private theorem agmPrime_map_eq {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let _ : (agmCurve (agmStep hnsq v)).IsElliptic := isElliptic_agmCurve h2 (agmStep hnsq v)
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    let hπ' := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve (agmStep hnsq v))
    (agmPrime hq4 v).map
        (ringOfIntegersEquiv (isogenyAlgEquiv (agmIsogeny hnsq v) hπ hπ')).toRingHom =
      agmPrime hq4 (agmStep hnsq v) := by
  intro hnsq h2 _ _ hπ hπ'
  let e := ringOfIntegersEquiv (isogenyAlgEquiv (agmIsogeny hnsq v) hπ hπ')
  let 𝔮' := (agmPrime hq4 v).map e.toRingHom
  let 𝔭' := agmPrime hq4 (agmStep hnsq v)
  obtain ⟨hp, hp2⟩ := ringChar_prime_ne_two hq4
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨h𝔭_p, h𝔭_2, h𝔭_n, h𝔭_ker⟩ := agmPrime_spec hq4 v
  obtain ⟨h𝔭'_p, h𝔭'_2, h𝔭'_n, h𝔭'_ker⟩ := agmPrime_spec hq4 (agmStep hnsq v)
  have h𝔮'_n : Ideal.absNorm 𝔮' = 2 := (absNorm_map_ringEquiv e (agmPrime hq4 v)).trans h𝔭_n
  have h𝔮'_p : 𝔮'.IsPrime := Ideal.isPrime_of_irreducible_absNorm (h𝔮'_n ▸ Nat.prime_two)
  have h𝔮'_2 : (2 : 𝓞 (QuadraticEnd.FractionField hπ')) ∈ 𝔮' := by
    simpa only [map_ofNat] using Ideal.mem_map_of_mem e.toRingHom h𝔭_2
  let O := QuadraticEnd.order hπ
  let O' := QuadraticEnd.order hπ'
  obtain ⟨-, _, 𝔭₁, 𝔭₂, -, -, -, hp1, hp2', -, hnorm1, hnorm2, hmul12⟩ :=
    exists_splitting_two_of_discr_mod_eight (QuadraticEnd.finrank_fractionField_eq_two hπ') O'
      (QuadraticEnd.neg_endDiscr_eq_discr hπ').symm
      (endDiscr_agmCurve_mod_eight hq4 (agmStep hnsq v))
  have hmem_cases : ∀ I : Ideal (𝓞 (QuadraticEnd.FractionField hπ')),
      I.IsPrime → (2 : 𝓞 _) ∈ I → I = 𝔭₁ ∨ I = 𝔭₂ := fun I hI h2I ↦ by
    rcases (hI.mul_le).mp (by rw [hmul12, Ideal.span_singleton_le_iff_mem]; exact h2I) with h1 | h2'
    · exact Or.inl ((hp1.isMaximal (fun hb ↦ by
        rw [hb, Ideal.absNorm_bot] at hnorm1; omega)).eq_of_le hI.ne_top h1).symm
    · exact Or.inr ((hp2'.isMaximal (fun hb ↦ by
        rw [hb, Ideal.absNorm_bot] at hnorm2; omega)).eq_of_le hI.ne_top h2').symm
  by_contra hne
  have hmul' : 𝔮' * 𝔭' = Ideal.span {(2 : 𝓞 (QuadraticEnd.FractionField hπ'))} := by
    rcases hmem_cases 𝔮' h𝔮'_p h𝔮'_2 with h1 | h1 <;>
      rcases hmem_cases 𝔭' h𝔭'_p h𝔭'_2 with h2' | h2'
    · exact (hne (h1.trans h2'.symm)).elim
    · rw [h1, h2', hmul12]
    · rw [h1, h2', mul_comm, hmul12]
    · exact (hne (h1.trans h2'.symm)).elim
  let 𝔮 := 𝔭'.map e.symm.toRingHom
  have h𝔮_map : 𝔮.map e.toRingHom = 𝔭' := by
    rw [Ideal.map_map, show e.toRingHom.comp e.symm.toRingHom = RingHom.id _ from
      RingHom.ext fun x ↦ e.apply_symm_apply x, Ideal.map_id]
  have h𝔭𝔮_mul : agmPrime hq4 v * 𝔮 = Ideal.span {(2 : 𝓞 (QuadraticEnd.FractionField hπ))} := by
    have h1 := congrArg (Ideal.map e.symm.toRingHom) hmul'
    rw [Ideal.map_mul, Ideal.map_map, show e.symm.toRingHom.comp e.toRingHom = RingHom.id _ from
      RingHom.ext fun x ↦ e.symm_apply_apply x, Ideal.map_id, Ideal.map_span,
      Set.image_singleton, map_ofNat] at h1
    exact h1
  have hidx_odd : Odd O.index :=
    (exists_splitting_two_of_discr_mod_eight (QuadraticEnd.finrank_fractionField_eq_two hπ) O
      (QuadraticEnd.neg_endDiscr_eq_discr hπ).symm (endDiscr_agmCurve_mod_eight hq4 v)).1
  have h𝔮_n : Ideal.absNorm 𝔮 = 2 := (absNorm_map_ringEquiv e.symm 𝔭').trans h𝔭'_n
  have h𝔭_bot : agmPrime hq4 v ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at h𝔭_n; omega
  have h𝔮_bot : 𝔮 ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at h𝔮_n; omega
  have hcop_base : Nat.Coprime 2 (ringChar F * O.index) :=
    (coprime_two_of_prime_ne_two hp hp2).mul_right (Nat.coprime_two_left.mpr hidx_odd)
  have h𝔭_cop : agmPrime hq4 v ⊔ Ideal.span {((ringChar F * O.index : ℕ) : 𝓞 _)} = ⊤ :=
    sup_span_natCast_eq_top_of_coprime_absNorm (h𝔭_n ▸ hcop_base)
  have h𝔮_cop : 𝔮 ⊔ Ideal.span {((ringChar F * O.index : ℕ) : 𝓞 _)} = ⊤ :=
    sup_span_natCast_eq_top_of_coprime_absNorm (h𝔮_n ▸ hcop_base)
  let _ : (agmCurve (agmStep hnsq (agmStep hnsq v))).IsElliptic :=
    isElliptic_agmCurve h2 (agmStep hnsq (agmStep hnsq v))
  let _ := agmIsogeny_isSeparable hnsq v
  let _ := agmIsogeny_isSeparable hnsq (agmStep hnsq v)
  have hker2 := ker_comp_eq_idealKernel_mul hp hπ h𝔭_bot h𝔮_bot h𝔭_cop h𝔮_cop h𝔭_ker
    (agmIsogeny_preserves_order hq4 v) (by dsimp only; rw [h𝔮_map]; exact h𝔭'_ker)
  rw [h𝔭𝔮_mul] at hker2
  let ι := algebraMap F (AlgebraicClosure F)
  have h2Pa : (2 : ℕ) • ((agmASqPoint h2 v).mapAlong ι ι.injective) = 0 := by
    have h0 : ((2 : ℕ) : ℤ) • agmASqPoint h2 v = 0 := by
      rw [natCast_zsmul]
      exact two_nsmul_agmASqPoint h2 v
    rw [← natCast_zsmul, ← Affine.Point.mapAlong_zsmul, h0, Affine.Point.mapAlong_zero]
  have hnorm4 : Ideal.absNorm (Ideal.span {(2 : 𝓞 (QuadraticEnd.FractionField hπ))}) = 4 := by
    rw [Ideal.absNorm_span_singleton,
      show (2 : 𝓞 (QuadraticEnd.FractionField hπ)) = algebraMap ℤ (𝓞 _) 2 by simp,
      Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank,
      QuadraticEnd.finrank_fractionField_eq_two hπ]
    norm_num
  have h0kill : ((homOfOrderElem hπ 0 (zero_mem _)).map ι).pointMap
      ((agmASqPoint h2 v).mapAlong ι ι.injective) = 0 := by
    have hz : homOfOrderElem hπ 0 (zero_mem _) = 0 :=
      QuadraticEnd.toFractionField_injective hπ (by simp [toFractionField_homOfOrderElem])
    rw [hz, Hom.zero_map, Hom.zero_pointMap]
  have hmem := mem_idealKernel_span_two_pair hp hp2 (agmCurve v) hπ hidx_odd (zero_mem _)
    (by simp : Ideal.span {(2 : 𝓞 (QuadraticEnd.FractionField hπ))} = Ideal.span {2, 0})
    (Or.inr hnorm4) h2Pa h0kill
  rw [← hker2] at hmem
  exact agmIsogeny_twoStep_not_ker_aSq hnsq v hmem

private theorem ker_agmIsogeny_iterate_aux {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (hq4 : Nat.card F % 4 = 3) (n : ℕ) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    ((agmIsogenyIterate hnsq v n).map (algebraMap F (AlgebraicClosure F))).ker =
      idealKernel (agmCurve v) hπ (agmPrime hq4 v ^ n) := by
  intro hnsq h2 _ hπ
  obtain ⟨hp, hp2⟩ := ringChar_prime_ne_two hq4
  have : CharP F (ringChar F) := ringChar.charP F
  induction n generalizing v with
  | zero =>
    rw [agmIsogenyIterate_zero, pow_zero, Ideal.one_eq_top]
    exact ker_id_eq_idealKernel_top hp (agmCurve v) hπ
  | succ n ih =>
    rw [agmIsogenyIterate_succ]
    let v' := agmStep hnsq v
    let _ : (agmCurve v').IsElliptic := isElliptic_agmCurve h2 v'
    let _ : (agmCurve ((agmStep hnsq)^[n] v')).IsElliptic := isElliptic_agmCurve h2 _
    let O := QuadraticEnd.order hπ
    have hidx_odd : Odd O.index :=
      (exists_splitting_two_of_discr_mod_eight (QuadraticEnd.finrank_fractionField_eq_two hπ) O
        (QuadraticEnd.neg_endDiscr_eq_discr hπ).symm (endDiscr_agmCurve_mod_eight hq4 v)).1
    obtain ⟨-, -, h𝔭_n, h𝔭_ker⟩ := agmPrime_spec hq4 v
    have h𝔭_bot : agmPrime hq4 v ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at h𝔭_n; omega
    have h𝔭_cop : agmPrime hq4 v ⊔ Ideal.span {((ringChar F * O.index : ℕ) : 𝓞 _)} = ⊤ :=
      sup_span_natCast_eq_top_of_coprime_absNorm (h𝔭_n ▸
        (coprime_two_of_prime_ne_two hp hp2).mul_right (Nat.coprime_two_left.mpr hidx_odd))
    have h𝔭n_cop : agmPrime hq4 v ^ n ⊔ Ideal.span {((ringChar F * O.index : ℕ) : 𝓞 _)} = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr h𝔭_cop).pow_left)
    let _ := agmIsogeny_isSeparable hnsq v
    let _ := agmIsogenyIterate_isSeparable hnsq v' n
    have hres := ker_comp_eq_idealKernel_mul hp hπ h𝔭_bot (pow_ne_zero n h𝔭_bot) h𝔭_cop h𝔭n_cop
      h𝔭_ker (agmIsogeny_preserves_order hq4 v)
      (by dsimp only; rw [Ideal.map_pow, agmPrime_map_eq hq4 v]; exact ih v')
    rwa [← pow_succ'] at hres

/-- **Iterated AGM ideal-kernel formula**: there is a prime ideal `𝔭` above `(2)` such that for
every `n : ℕ`, the geometric kernel of `agmIsogenyIterate hnsq v n` equals
`idealKernel (agmCurve v) hπ (𝔭 ^ n)`. -/
theorem ker_agmIsogeny_iterate {F : Type*} [Field F] [Finite F]
    [DecidableEq F] [DecidableEq (AlgebraicClosure F)]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    ∃ 𝔭 : Ideal (𝓞 (QuadraticEnd.FractionField hπ)),
      𝔭.IsPrime ∧ (2 : 𝓞 (QuadraticEnd.FractionField hπ)) ∈ 𝔭 ∧
      Ideal.absNorm 𝔭 = 2 ∧
      ∀ n : ℕ,
        ((agmIsogenyIterate hnsq v n).map (algebraMap F (AlgebraicClosure F))).ker =
          idealKernel (agmCurve v) hπ (𝔭 ^ n) := by
  intro hnsq h2 _ hπ
  obtain ⟨h𝔭_p, h𝔭_2, h𝔭_n, -⟩ := agmPrime_spec hq4 v
  exact ⟨agmPrime hq4 v, h𝔭_p, h𝔭_2, h𝔭_n, fun n ↦ ker_agmIsogeny_iterate_aux hq4 n v⟩

/-- **Exact period of isomorphism classes along the AGM orbit** (Lemma 1.4 / Section 3 period
step of Theorem 1.3): for `|F| ≡ 3 (mod 4)`, there is a prime ideal `𝔭` above `(2)` coprime to
the conductor of `O = QuadraticEnd.order hπ` such that for all `n : ℕ`,
`pairIsoClass h2 ((agmStep hnsq)^[n] v) = pairIsoClass h2 v ↔ orderOf (O.picClass ⟨𝔭, _⟩) ∣ n`. -/
theorem pairIsoClass_agmStep_iterate_eq_iff {F : Type*} [Field F] [Finite F]
    (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let hnsq := not_isSquare_neg_one_of_card_mod_four hq4
    let h2 := two_ne_zero_of_card_mod_four hq4
    let _ : (agmCurve v).IsElliptic := isElliptic_agmCurve h2 v
    let hπ := frobenius_notMem_intCast_of_card_mod_four hq4 (agmCurve v)
    let O := QuadraticEnd.order hπ
    ∃ (𝔭 : Ideal (𝓞 (QuadraticEnd.FractionField hπ)))
      (h𝔭_mem : 𝔭 ∈ integralIdealsPrimeTo O.conductorModulus),
      𝔭.IsPrime ∧ (2 : 𝓞 _) ∈ 𝔭 ∧ Ideal.absNorm 𝔭 = 2 ∧
      (∀ n : ℕ, pairIsoClass h2 ((agmStep hnsq)^[n] v) = pairIsoClass h2 v ↔
        orderOf (O.picClass ⟨𝔭, h𝔭_mem⟩) ∣ n) := by
  classical
  intro hnsq h2 _ hπ O
  obtain ⟨hp, hp2⟩ := ringChar_prime_ne_two hq4
  have : CharP F (ringChar F) := ringChar.charP F
  obtain ⟨𝔭, h𝔭_p, h𝔭_2, h𝔭_n, hker⟩ := ker_agmIsogeny_iterate hq4 v
  have hK2 : Module.finrank ℚ (QuadraticEnd.FractionField hπ) = 2 :=
    QuadraticEnd.finrank_fractionField_eq_two hπ
  have hidx_odd : Odd O.index :=
    (exists_splitting_two_of_discr_mod_eight hK2 O (QuadraticEnd.neg_endDiscr_eq_discr hπ).symm
      (endDiscr_agmCurve_mod_eight hq4 v)).1
  have h𝔭_bot : 𝔭 ≠ ⊥ := fun h ↦ by rw [h, Ideal.absNorm_bot] at h𝔭_n; omega
  have h𝔭_cop : 𝔭 ⊔ Ideal.span {((ringChar F * O.index : ℕ) : 𝓞 _)} = ⊤ :=
    sup_span_natCast_eq_top_of_coprime_absNorm (h𝔭_n ▸
      (coprime_two_of_prime_ne_two hp hp2).mul_right (Nat.coprime_two_left.mpr hidx_odd))
  have h𝔭_cond : 𝔭 ⊔ O.conductor = ⊤ := by
    rw [O.conductor_eq_span_index hK2]
    exact sup_span_natCast_eq_top_of_coprime_absNorm
      (coprime_absNorm_of_sup_span_natCast_eq_top h𝔭_bot h𝔭_cop).coprime_mul_left_right
  have h𝔭_mem : 𝔭 ∈ integralIdealsPrimeTo O.conductorModulus :=
    O.mem_integralIdealsPrimeTo_conductorModulus_iff.mpr ⟨h𝔭_bot, h𝔭_cond⟩
  refine ⟨𝔭, h𝔭_mem, h𝔭_p, h𝔭_2, h𝔭_n, fun n ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | _
  · simp [Function.iterate_zero]
  · let vn := (agmStep hnsq)^[n] v
    let _ : (agmCurve vn).IsElliptic := isElliptic_agmCurve h2 vn
    have hcls_eq : pairIsoClass h2 vn = pairIsoClass h2 v ↔
        ∃ C : VariableChange F, C • agmCurve vn = agmCurve v := by
      rw [pairIsoClass_def, pairIsoClass_def, legendreIsoClass_def, legendreIsoClass_def,
        ← agmCurve_isoClass_eq_legendreCurve h2 vn, ← agmCurve_isoClass_eq_legendreCurve h2 v,
        Quotient.eq]
      exact ⟨fun ⟨C, hC⟩ ↦ ⟨C, hC⟩, fun ⟨C, hC⟩ ↦ ⟨C, hC⟩⟩
    let _ := agmIsogenyIterate_isSeparable hnsq v n
    have h𝔭n_cop : 𝔭 ^ n ⊔ Ideal.span {((ringChar F * O.index : ℕ) : 𝓞 _)} = ⊤ :=
      Ideal.isCoprime_iff_sup_eq.mp ((Ideal.isCoprime_iff_sup_eq.mpr h𝔭_cop).pow_left)
    have hfree := idealQuotient_iso_self_iff hp hπ (pow_ne_zero n h𝔭_bot) h𝔭n_cop (hker n)
    have hpow_pic : orderOf (O.picClass ⟨𝔭, h𝔭_mem⟩) ∣ n ↔
        ∃ β ∈ O.toRingOfIntegers, 𝔭 ^ n = Ideal.span {β} := by
      rw [orderOf_dvd_iff_pow_eq_one, ← map_pow, O.picClass_eq_one_iff]; rfl
    exact hcls_eq.trans (hfree.trans hpow_pic.symm)

/-! ### Part 5: Unnormalized AGM Period Sum and Greene `${}_2F_1$` -/

/-- The unnormalized AGM quadratic-character period sum
$\sum_{x \in \mathbb{F}_q} \phi_q(x(x - 1)(x - (1 - \lambda)))$ where $\lambda = b^2 / a^2$. -/
def agmPeriodSum (F : Type*) [Field F] [Fintype F] [DecidableEq F] (v : AdmissiblePair F) : ℤ :=
  ∑ x : F, quadraticChar F (x * (x - 1) * (x - (1 - v.legendreParam)))

theorem agmPeriodSum_def (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (v : AdmissiblePair F) :
    agmPeriodSum F v =
      ∑ x : F, quadraticChar F (x * (x - 1) * (x - (1 - v.legendreParam))) := by rfl

/-- When `-1` is not a square in `F`, `agmPeriodSum F v` equals `(agmCurve v).frobeniusTrace`. -/
theorem agmPeriodSum_eq_agmCurve_frobeniusTrace {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmPeriodSum F v = (agmCurve v).frobeniusTrace := by
  have h2 : (2 : F) ≠ 0 := two_ne_zero_of_not_isSquare_neg_one hnsq
  have hF : ringChar F ≠ 2 := fun h ↦ h2 <| by
    have hc : ((ringChar F : ℕ) : F) = 0 := ringChar.Nat.cast_ringChar
    rwa [h, Nat.cast_ofNat] at hc
  have h1 := legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar hF (1 - v.legendreParam)
  have h2' := legendreCurve_one_sub_frobeniusTrace hnsq
    v.legendreParam_ne_zero v.legendreParam_ne_one
  have htr : (legendreCurve v.legendreParam).frobeniusTrace =
      -(legendreCurve (1 - v.legendreParam)).frobeniusTrace := by rw [h2', neg_neg]
  rw [agmPeriodSum_def, agmCurve_def, ← pairCurve_def, pairCurve_frobeniusTrace v, htr, h1, neg_neg]

/-- **AGM invariance of the unnormalized period sum**:
`agmPeriodSum F (agmStep hnsq v) = agmPeriodSum F v`. -/
theorem agmPeriodSum_agmStep {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hnsq : ¬ IsSquare (-1 : F)) (v : AdmissiblePair F) :
    agmPeriodSum F (agmStep hnsq v) = agmPeriodSum F v := by
  rw [agmPeriodSum_eq_agmCurve_frobeniusTrace hnsq (agmStep hnsq v),
    agmPeriodSum_eq_agmCurve_frobeniusTrace hnsq v, agmCurve_frobeniusTrace_step]

/-- Exact evaluation of `agmPeriodSum F v` in terms of Greene's `${}_2F_1$` hypergeometric
function for any finite field of odd characteristic. -/
theorem agmPeriodSum_eq_greene2F1 {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    (hF : ringChar F ≠ 2) (v : AdmissiblePair F) :
    let φ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
    (agmPeriodSum F v : ℂ) =
      φ (-1) * (Fintype.card F : ℂ) * greene2F1 φ φ 1 (1 - v.legendreParam) := by
  intro φ
  have h0 : 1 - v.legendreParam ≠ 0 := sub_ne_zero.mpr v.legendreParam_ne_one.symm
  have h1 : 1 - v.legendreParam ≠ 1 := fun h ↦ v.legendreParam_ne_zero (sub_eq_self.mp h)
  have hsum : agmPeriodSum F v = -(legendreCurve (1 - v.legendreParam)).frobeniusTrace := by
    rw [agmPeriodSum_def,
      legendreCurve_frobeniusTrace_eq_neg_sum_quadraticChar hF (1 - v.legendreParam), neg_neg]
  have hg := legendreCurve_frobeniusTrace_eq_greene2F1 hF h0 h1
  dsimp only at hg; rw [hsum, Int.cast_neg, hg]; ring

/-- Specialization of `agmPeriodSum_eq_greene2F1` when `|F| ≡ 3 (mod 4)`:
`(agmPeriodSum F v : ℂ) = -(Fintype.card F : ℂ) * greene2F1 φ φ 1 (1 - v.legendreParam)`. -/
theorem agmPeriodSum_eq_greene2F1_of_card_mod_four {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] (hq4 : Nat.card F % 4 = 3) (v : AdmissiblePair F) :
    let φ : MulChar F ℂ := (quadraticChar F).ringHomComp (Int.castRingHom ℂ)
    (agmPeriodSum F v : ℂ) =
      -(Fintype.card F : ℂ) * greene2F1 φ φ 1 (1 - v.legendreParam) := by
  intro φ
  have hnsq : ¬ IsSquare (-1 : F) := not_isSquare_neg_one_of_card_mod_four hq4
  have hφ_neg1 : φ (-1) = -1 := by
    have : φ (-1) = (quadraticChar F (-1) : ℂ) := by simp [φ, MulChar.ringHomComp]
    rw [this, quadraticChar_neg_one_iff_not_isSquare.mpr hnsq]; norm_num
  have hg := agmPeriodSum_eq_greene2F1 (ringChar_prime_ne_two hq4).2 v
  dsimp only at hg; rw [hg, hφ_neg1]; ring

end Papers.arxiv_2302_10387
