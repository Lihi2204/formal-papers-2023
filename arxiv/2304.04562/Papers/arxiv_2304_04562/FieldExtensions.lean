module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Francesca Balestrieri, "Degrees of closed
   points on hypersurfaces", arXiv:2304.04562v2, https://arxiv.org/abs/2304.04562v2, DOI:
   https://doi.org/10.1002/mana.202300160. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.NumberTheory.NumberField.Basic
public import Papers.arxiv_2304_04562.MainTheorems
import PaperLib.LinearAlgebra.Projectivization.Spread
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.Data.ZMod.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Algebra
import Mathlib.FieldTheory.Separable
import Mathlib.RingTheory.Adjoin.Polynomial.Basic
import Mathlib.RingTheory.DedekindDomain.Ideal.Lemmas
import Mathlib.RingTheory.Ideal.GoingUp
import Mathlib.RingTheory.Ideal.Int
import Mathlib.RingTheory.Ideal.Over
import Mathlib.RingTheory.Polynomial.Eisenstein.Basic
import TauCeti.RingTheory.Polynomial.Eisenstein.Basic

/-!
# Quadratic Field Extensions and Corollary 1.3 Counterexample

Field-theoretic helper results supporting Corollary 1.3 (`L410-414`) of Francesca Balestrieri,
*Degrees of closed points on hypersurfaces* (`arXiv:2304.04562v2`), under standard Lean axioms.

## Main declarations

- `IsSmoothProjHypersurface`: smoothness predicate for a homogeneous degree-`d` polynomial
  defining a projective hypersurface (Jacobian criterion over the algebraic closure).
- `exists_quadratic_extension_of_odd_finrank`: if a base field `k` admits a quadratic extension
  and `L / k` has odd degree, then `L` also admits a quadratic extension.
- `exists_quadratic_extension_of_numberField`: every number field admits a quadratic extension.
- `exists_quadratic_extension_of_finite`: every finite field admits a quadratic extension.
- `cor1_3_quadratic_extension_counterexample`: explicit counterexample showing that over an
  arbitrary field `k`, a degree-`5` extension `L' / k` (even carrying a point on a smooth cubic
  surface over `k`) need not admit any quadratic extension `L'' / L'`.
-/

public section

noncomputable section

namespace Papers.arxiv_2304_04562

/-- A polynomial `F : MvPolynomial σ k` defines a smooth projective hypersurface of degree `d`
over `k` if `F` is homogeneous of degree `d`, nonzero, and has no singular point over
`AlgebraicClosure k` (at every nonzero zero of `F` over `AlgebraicClosure k`, at least one partial
derivative `MvPolynomial.pderiv i F` is nonzero). -/
structure IsSmoothProjHypersurface {k : Type*} [Field k] {σ : Type*}
    (F : MvPolynomial σ k) (d : ℕ) : Prop where
  isHomogeneous : F.IsHomogeneous d
  ne_zero : F ≠ 0
  smooth : ∀ x : σ → AlgebraicClosure k, x ≠ 0 →
    MvPolynomial.eval x (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) F) = 0 →
    ∃ i : σ,
      MvPolynomial.eval x
        (MvPolynomial.map (algebraMap k (AlgebraicClosure k)) (MvPolynomial.pderiv i F)) ≠ 0

section QuadraticExtensionExistence

universe u

/-- If `k` admits a quadratic extension `E / k` and `L / k` has odd degree, then `L` also admits
a quadratic extension `L'' / L` with `[L'' : k] = 2 * [L : k]`. -/
theorem exists_quadratic_extension_of_odd_finrank {k : Type*} [Field k]
    (hex : ∃ (E : Type*) (_ : Field E) (_ : Algebra k E), Module.finrank k E = 2)
    {L : Type u} [Field L] [Algebra k L] (hodd : Odd (Module.finrank k L)) :
    ∃ (L'' : Type u) (_ : Field L'') (_ : Algebra L L'') (_ : Algebra k L'')
      (_ : IsScalarTower k L L''),
      Module.finrank L L'' = 2 ∧ Module.finrank k L'' = 2 * Module.finrank k L := by
  classical
  have : Module.Finite k L := Module.finite_of_finrank_pos hodd.pos
  obtain ⟨E, hFE, hAE, hE2⟩ := hex
  let _ := hFE
  let _ := hAE
  have hsimple : IsSimpleExtension k E :=
    isSimpleExtension_of_finrank_prime (hE2 ▸ (by decide : Nat.Prime 2))
  obtain ⟨α, hα⟩ := (isSimpleExtension_iff _ _).mp hsimple
  have : Module.Finite k E := Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  let p : Polynomial k := minpoly k α
  have hp_irr : Irreducible p := minpoly.irreducible hint
  have hp_monic : p.Monic := minpoly.monic hint
  have hp_deg : p.natDegree = 2 := by
    change (minpoly k α).natDegree = 2
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top', hE2]
  let q : Polynomial L := p.map (algebraMap k L)
  have hq_monic : q.Monic := hp_monic.map (algebraMap k L)
  have hq_deg : q.natDegree = 2 := by
    rw [Polynomial.Monic.natDegree_map hp_monic, hp_deg]
  have hq_roots : q.roots = 0 := by
    rw [Multiset.eq_zero_iff_forall_notMem]
    intro β hβ
    have hrt : Polynomial.aeval β p = 0 := by
      rw [Polynomial.aeval_def, ← Polynomial.eval_map]
      exact (Polynomial.mem_roots hq_monic.ne_zero).mp hβ
    have hintβ : IsIntegral k β := Algebra.IsIntegral.isIntegral β
    have hdvd : minpoly k β ∣ p := minpoly.dvd k β hrt
    have hirrβ : Irreducible (minpoly k β) := minpoly.irreducible hintβ
    have hassoc : Associated (minpoly k β) p := hirrβ.associated_of_dvd hp_irr hdvd
    have hdegβ : (minpoly k β).natDegree = 2 := by
      obtain ⟨u0, hu0⟩ := hassoc
      have hmin_ne : minpoly k β ≠ 0 := hirrβ.ne_zero
      rw [← hp_deg, ← hu0, Polynomial.natDegree_mul hmin_ne u0.ne_zero,
        Polynomial.natDegree_eq_zero_of_isUnit u0.isUnit, add_zero]
    have hdvd2 : 2 ∣ Module.finrank k L := by
      have hmul := Module.finrank_mul_finrank k (IntermediateField.adjoin k {β}) L
      rw [IntermediateField.adjoin.finrank hintβ, hdegβ] at hmul
      exact ⟨_, hmul.symm⟩
    exact Nat.not_odd_iff_even.mpr (even_iff_two_dvd.mpr hdvd2) hodd
  have hq_irr : Irreducible q :=
    (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three (by omega) (by omega)).mpr
      hq_roots
  have : Fact (Irreducible q) := ⟨hq_irr⟩
  let L'' := AdjoinRoot q
  have hrankL'' : Module.finrank L L'' = 2 := by
    let pb := AdjoinRoot.powerBasis hq_irr.ne_zero
    rw [pb.finrank, AdjoinRoot.powerBasis_dim, hq_deg]
  have hrankk : Module.finrank k L'' = 2 * Module.finrank k L := by
    rw [← Module.finrank_mul_finrank k L L'', hrankL'', mul_comm]
  exact ⟨L'', inferInstance, inferInstance, inferInstance, inferInstance, hrankL'', hrankk⟩

/-- Every number field `k : Type u` admits a quadratic extension `E / k` in `Type u`,
constructed as `AdjoinRoot (X^2 - ϖ)` for a uniformizer `ϖ ∈ P \ P^2` at a prime ideal `P` of
`𝓞 k` lying over `2ℤ`. -/
theorem exists_quadratic_extension_of_numberField {k : Type u} [Field k] [NumberField k] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E), Module.finrank k E = 2 := by
  let p2 : Ideal ℤ := Ideal.span {(2 : ℤ)}
  have hp2_ne : p2 ≠ ⊥ := by
    rw [ne_eq, Ideal.span_singleton_eq_bot]
    decide
  have : Fact (Nat.Prime 2) := ⟨by decide⟩
  have : p2.IsMaximal := Int.ideal_span_isMaximal_of_prime 2
  have : p2.IsPrime := Ideal.IsMaximal.isPrime ‹_›
  have hcard : 1 ≤ (p2.primesOver (NumberField.RingOfIntegers k)).ncard :=
    IsDedekindDomain.one_le_primesOver_ncard p2 (NumberField.RingOfIntegers k)
  obtain ⟨P, hP_mem⟩ := Set.nonempty_of_ncard_ne_zero (Nat.ne_of_gt hcard)
  have hP_prime : P.IsPrime := hP_mem.1
  have hP_max : P.IsMaximal := Ideal.isMaximal_of_mem_primesOver hP_mem
  have hP_ne : P ≠ ⊥ := Ideal.ne_bot_of_mem_primesOver hp2_ne hP_mem
  have hlt : P ^ 2 < P := Ideal.pow_lt_self P hP_ne hP_max.ne_top 2 (by decide)
  have hnotle : ¬ P ≤ P ^ 2 := hlt.not_ge
  rw [IsConcreteLE.le_iff] at hnotle
  push Not at hnotle
  obtain ⟨ϖ, hϖ_mem, hϖ_not⟩ := hnotle
  let f : Polynomial (NumberField.RingOfIntegers k) := Polynomial.X ^ 2 - Polynomial.C ϖ
  have hf_monic : f.Monic := Polynomial.monic_X_pow_sub_C ϖ (by decide)
  have hf_deg : f.natDegree = 2 := by
    change (Polynomial.X ^ 2 - Polynomial.C ϖ).natDegree = 2
    rw [Polynomial.natDegree_X_pow_sub_C]
  have hf_eis : f.IsEisensteinAt P :=
    TauCeti.isEisensteinAt_X_pow_sub_C hϖ_mem hϖ_not (by decide)
  have hf_irr : Irreducible f :=
    hf_eis.irreducible hP_prime hf_monic.isPrimitive (by rw [hf_deg]; decide)
  let g : Polynomial k := f.map (algebraMap (NumberField.RingOfIntegers k) k)
  have hg_irr : Irreducible g :=
    hf_monic.irreducible_iff_irreducible_map_fraction_map.mp hf_irr
  have hg_deg : g.natDegree = 2 := by
    rw [Polynomial.Monic.natDegree_map hf_monic, hf_deg]
  have : Fact (Irreducible g) := ⟨hg_irr⟩
  let pb := AdjoinRoot.powerBasis hg_irr.ne_zero
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, ?_⟩
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, hg_deg]

/-- Every finite field `k : Type u` admits a quadratic extension `E / k` in `Type u`. -/
theorem exists_quadratic_extension_of_finite {k : Type u} [Field k] [Finite k] :
    ∃ (E : Type u) (_ : Field E) (_ : Algebra k E), Module.finrank k E = 2 := by
  obtain ⟨E, hFE, -, hAE, hrank⟩ :=
    Projectivization.exists_finiteField_extension_finrank k (t := 2) (by decide)
  let _ := hFE
  let _ := hAE
  have hsimple : IsSimpleExtension k E :=
    isSimpleExtension_of_finrank_prime (hrank ▸ (by decide : Nat.Prime 2))
  obtain ⟨α, hα⟩ := (isSimpleExtension_iff _ _).mp hsimple
  have : Module.Finite k E := Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral k α := Algebra.IsIntegral.isIntegral α
  let f : Polynomial k := minpoly k α
  have hf_irr : Irreducible f := minpoly.irreducible hint
  have hf_deg : f.natDegree = 2 := by
    change (minpoly k α).natDegree = 2
    rw [← IntermediateField.adjoin.finrank hint, hα, IntermediateField.finrank_top', hrank]
  have : Fact (Irreducible f) := ⟨hf_irr⟩
  let pb := AdjoinRoot.powerBasis hf_irr.ne_zero
  refine ⟨AdjoinRoot f, inferInstance, inferInstance, ?_⟩
  rw [pb.finrank, AdjoinRoot.powerBasis_dim, hf_deg]

end QuadraticExtensionExistence

section Corollary13Counterexample

private lemma zmod2_cases (x : ZMod 2) : x = 0 ∨ x = 1 := by
  revert x
  decide

private lemma pow_two_pow_mul {R : Type*} [CommMonoidWithZero R] (x : R) (a : ℕ)
    (hx : x ^ 2 ^ a = x) : ∀ k : ℕ, 0 < k → x ^ 2 ^ (a * k) = x := by
  intro k hk
  induction k with
  | zero => exact absurd hk (Nat.lt_irrefl 0)
  | succ m ih =>
    rcases m with _ | m
    · simpa using hx
    · have hm : 0 < m + 1 := Nat.succ_pos m
      have ihm := ih hm
      rw [Nat.mul_succ, pow_add, pow_mul, ihm, hx]

private lemma not_five_dvd_lcm {a b : ℕ} (ha : ¬ 5 ∣ a) (hb : ¬ 5 ∣ b) :
    ¬ 5 ∣ Nat.lcm a b := by
  intro hdvd
  have hmul : 5 ∣ a * b := hdvd.trans (Nat.lcm_dvd_mul a b)
  rcases (by decide : Nat.Prime 5).dvd_mul.mp hmul with h1 | h2
  · exact ha h1
  · exact hb h2

private lemma not_twentyFive_dvd_lcm {a b : ℕ} (ha : ¬ 25 ∣ a) (hb : ¬ 25 ∣ b) :
    ¬ 25 ∣ Nat.lcm a b := by
  intro hdvd
  have hp5 : Nat.Prime 5 := by decide
  by_cases ha5 : 5 ∣ a
  · by_cases hb5 : 5 ∣ b
    · obtain ⟨a', rfl⟩ := ha5
      obtain ⟨b', rfl⟩ := hb5
      have ha'5 : ¬ 5 ∣ a' := fun h ↦ ha (mul_dvd_mul_left 5 h)
      have hb'5 : ¬ 5 ∣ b' := fun h ↦ hb (mul_dvd_mul_left 5 h)
      have hlcm_dvd : Nat.lcm (5 * a') (5 * b') ∣ 5 * (a' * b') := by
        apply Nat.lcm_dvd
        · exact ⟨b', by ring⟩
        · exact ⟨a', by ring⟩
      have h25_dvd : 5 * 5 ∣ 5 * (a' * b') := hdvd.trans hlcm_dvd
      have h5_ab : 5 ∣ a' * b' := (Nat.mul_dvd_mul_iff_left hp5.pos).mp h25_dvd
      rcases hp5.dvd_mul.mp h5_ab with h1 | h2
      · exact ha'5 h1
      · exact hb'5 h2
    · have hcop : Nat.Coprime 25 b := (hp5.coprime_iff_not_dvd.mpr hb5).pow_left 2
      have hmul : 25 ∣ a * b := hdvd.trans (Nat.lcm_dvd_mul a b)
      exact ha (hcop.dvd_of_dvd_mul_right hmul)
  · have hcop : Nat.Coprime 25 a := (hp5.coprime_iff_not_dvd.mpr ha5).pow_left 2
    have hmul : 25 ∣ a * b := hdvd.trans (Nat.lcm_dvd_mul a b)
    exact hb (hcop.dvd_of_dvd_mul_left hmul)

private lemma charP_algebraicClosure_zmod2 : CharP (AlgebraicClosure (ZMod 2)) 2 :=
  charP_of_injective_algebraMap (algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2))).injective 2

private def twoPowSubfield (m : ℕ) : Subfield (AlgebraicClosure (ZMod 2)) where
  carrier := { x | x ^ 2 ^ m = x }
  zero_mem' := zero_pow (pow_ne_zero m (by decide))
  one_mem' := one_pow _
  add_mem' {x y} hx hy := by
    have : Fact (Nat.Prime 2) := ⟨by decide⟩
    have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algebraicClosure_zmod2
    change (x + y) ^ 2 ^ m = x + y
    rw [add_pow_char_pow, hx, hy]
  neg_mem' {x} hx := by
    have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algebraicClosure_zmod2
    have h2 : (2 : AlgebraicClosure (ZMod 2)) = 0 := CharP.cast_eq_zero _ 2
    have hneg : -x = x := by
      refine (eq_neg_of_add_eq_zero_left ?_).symm
      calc
        x + x = 2 * x := by ring
        _ = 0 * x := by rw [h2]
        _ = 0 := zero_mul x
    change (-x) ^ 2 ^ m = -x
    rw [hneg]
    exact hx
  mul_mem' {x y} hx hy := by
    change (x * y) ^ 2 ^ m = x * y
    rw [mul_pow, hx, hy]
  inv_mem' {x} hx := by
    change x⁻¹ ^ 2 ^ m = x⁻¹
    rw [inv_pow, hx]

private lemma mem_twoPowSubfield_of_dvd {a b : ℕ} (hb : 0 < b) (hdvd : a ∣ b)
    {x : AlgebraicClosure (ZMod 2)} (hx : x ∈ twoPowSubfield a) :
    x ∈ twoPowSubfield b := by
  obtain ⟨k, rfl⟩ := hdvd
  have hk : 0 < k := Nat.pos_of_ne_zero fun h ↦ by simp [h] at hb
  exact pow_two_pow_mul x a hx k hk

private lemma natCard_twoPowSubfield {m : ℕ} (hm : 0 < m) :
    Nat.card (twoPowSubfield m) = 2 ^ m := by
  classical
  let Kbar := AlgebraicClosure (ZMod 2)
  let P : Polynomial Kbar := Polynomial.X ^ 2 ^ m - Polynomial.X
  have h1 : 1 < 2 ^ m := one_lt_pow₀ (by decide) hm.ne'
  have hP_ne : P ≠ 0 := Polynomial.X_pow_sub_X_ne_zero h1
  have hP_deg : P.natDegree = 2 ^ m := Polynomial.natDegree_X_pow_sub_X h1
  have hP_splits : P.Splits := IsAlgClosed.splits P
  have hP_deriv : P.derivative = -1 := by
    dsimp only [P]
    rw [Polynomial.derivative_sub, Polynomial.derivative_X_pow, Polynomial.derivative_X]
    have : CharP Kbar 2 := charP_algebraicClosure_zmod2
    have h2m_dvd : 2 ∣ 2 ^ m := dvd_pow_self 2 hm.ne'
    have hzero : ((2 ^ m : ℕ) : Kbar) = 0 := (CharP.cast_eq_zero_iff Kbar 2 _).mpr h2m_dvd
    simp [hzero]
  have hP_sep : P.Separable := by
    refine ⟨0, -1, ?_⟩
    rw [hP_deriv]
    ring
  have hP_nodup : P.roots.Nodup := Polynomial.nodup_roots hP_sep
  have hP_card : P.roots.card = 2 ^ m := by
    rw [← hP_deg, ← hP_splits.natDegree_eq_card_roots]
  have hmem_iff : ∀ x : Kbar, x ∈ twoPowSubfield m ↔ x ∈ P.roots.toFinset := by
    intro x
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    change x ^ 2 ^ m = x ↔ P.eval x = 0
    simp only [P, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, sub_eq_zero]
  let e : twoPowSubfield m ≃ P.roots.toFinset :=
    { toFun := fun ⟨x, hx⟩ ↦ ⟨x, (hmem_iff x).mp hx⟩
      invFun := fun ⟨x, hx⟩ ↦ ⟨x, (hmem_iff x).mpr hx⟩
      left_inv := fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, _⟩ ↦ rfl }
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe,
    Multiset.toFinset_card_of_nodup hP_nodup, hP_card]

private def nonDvdSubfield (d : ℕ) (hd1 : ¬ d ∣ 1)
    (hlcm : ∀ {a b : ℕ}, ¬ d ∣ a → ¬ d ∣ b → ¬ d ∣ Nat.lcm a b) :
    Subfield (AlgebraicClosure (ZMod 2)) where
  carrier := { x | ∃ m : ℕ, 0 < m ∧ ¬ d ∣ m ∧ x ∈ twoPowSubfield m }
  zero_mem' := ⟨1, by decide, hd1, zero_mem _⟩
  one_mem' := ⟨1, by decide, hd1, one_mem _⟩
  add_mem' := by
    rintro x y ⟨m₁, hm₁, hn₁, hx⟩ ⟨m₂, hm₂, hn₂, hy⟩
    refine ⟨Nat.lcm m₁ m₂, Nat.lcm_pos hm₁ hm₂, hlcm hn₁ hn₂, ?_⟩
    exact add_mem
      (mem_twoPowSubfield_of_dvd (Nat.lcm_pos hm₁ hm₂) (Nat.dvd_lcm_left m₁ m₂) hx)
      (mem_twoPowSubfield_of_dvd (Nat.lcm_pos hm₁ hm₂) (Nat.dvd_lcm_right m₁ m₂) hy)
  neg_mem' := by
    rintro x ⟨m, hm, hn, hx⟩
    exact ⟨m, hm, hn, neg_mem hx⟩
  mul_mem' := by
    rintro x y ⟨m₁, hm₁, hn₁, hx⟩ ⟨m₂, hm₂, hn₂, hy⟩
    refine ⟨Nat.lcm m₁ m₂, Nat.lcm_pos hm₁ hm₂, hlcm hn₁ hn₂, ?_⟩
    exact mul_mem
      (mem_twoPowSubfield_of_dvd (Nat.lcm_pos hm₁ hm₂) (Nat.dvd_lcm_left m₁ m₂) hx)
      (mem_twoPowSubfield_of_dvd (Nat.lcm_pos hm₁ hm₂) (Nat.dvd_lcm_right m₁ m₂) hy)
  inv_mem' := by
    rintro x ⟨m, hm, hn, hx⟩
    exact ⟨m, hm, hn, inv_mem hx⟩

private def kSub : Subfield (AlgebraicClosure (ZMod 2)) :=
  nonDvdSubfield 5 (by decide) not_five_dvd_lcm

private def lSub : Subfield (AlgebraicClosure (ZMod 2)) :=
  nonDvdSubfield 25 (by decide) not_twentyFive_dvd_lcm

private lemma kSub_le_lSub : kSub ≤ lSub := by
  rintro x ⟨m, hm, hn5, hx⟩
  exact ⟨m, hm, fun h25 ↦ hn5 (dvd_trans (by decide : 5 ∣ 25) h25), hx⟩

private def f5 : Polynomial (ZMod 2) :=
  Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1

private lemma f5_natDegree : f5.natDegree = 5 := by
  dsimp only [f5]
  compute_degree!

private lemma f5_monic : f5.Monic := by
  dsimp only [f5]
  monicity!

private lemma zmod2_quad_cubic_not_f5 :
    ∀ a₀ a₁ b₀ b₁ b₂ : ZMod 2,
      ¬ (a₀ * b₀ = 1 ∧ a₀ * b₁ + a₁ * b₀ = 0 ∧
        a₀ * b₂ + a₁ * b₁ + b₀ = 1 ∧ a₀ + a₁ * b₂ + b₁ = 0) := by
  decide

private lemma irreducible_f5 : Irreducible f5 := by
  have hnot_deg1 : ∀ d : Polynomial (ZMod 2), d ∣ f5 → d.natDegree ≠ 1 := by
    intro d hdvd hdeg
    have hmonic_eq : d = Polynomial.X + Polynomial.C (d.coeff 0) := by
      have hlead : d.leadingCoeff = 1 := by
        have hne : d.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr (fun h0 ↦ by
          rw [h0, Polynomial.natDegree_zero] at hdeg; omega)
        exact (zmod2_cases d.leadingCoeff).resolve_left hne
      ext n
      rcases eq_or_ne n 0 with rfl | hn0
      · simp
      · rcases eq_or_ne n 1 with rfl | hn1
        · have : d.coeff 1 = d.leadingCoeff := by rw [← hdeg, Polynomial.leadingCoeff]
          simp [this, hlead]
        · have hgt : d.natDegree < n := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
            Polynomial.coeff_X_of_ne_one hn1, Polynomial.coeff_C_of_ne_zero hn0]
    rcases zmod2_cases (d.coeff 0) with hc0 | hc1
    · have h0 : f5.eval 0 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        rw [hq, hmonic_eq, hc0]
        simp
      have h1 : f5.eval 0 = 1 := by
        simp only [f5, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        decide
      rw [h1] at h0
      exact one_ne_zero h0
    · have h0 : f5.eval 1 = 0 := by
        obtain ⟨q, hq⟩ := hdvd
        have h11 : (1 + 1 : ZMod 2) = 0 := by decide
        rw [hq, hmonic_eq, hc1, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_C, h11, zero_mul]
      have h1 : f5.eval 1 = 1 := by
        simp only [f5, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_one]
        decide
      rw [h1] at h0
      exact one_ne_zero h0
  have hnot_deg2 : ∀ a b : Polynomial (ZMod 2), f5 = a * b → a.natDegree ≠ 2 := by
    intro a b hab hdeg
    have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hab; exact f5_monic.ne_zero hab
    have hb0 : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hab; exact f5_monic.ne_zero hab
    have hdeg_sum : a.natDegree + b.natDegree = 5 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, f5_natDegree]
    have hdegb : b.natDegree = 3 := by omega
    have ha_lead : a.leadingCoeff = 1 :=
      (zmod2_cases a.leadingCoeff).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr ha0)
    have hb_lead : b.leadingCoeff = 1 :=
      (zmod2_cases b.leadingCoeff).resolve_left (Polynomial.leadingCoeff_ne_zero.mpr hb0)
    have ha_coeff2 : a.coeff 2 = 1 := by
      rw [← ha_lead, Polynomial.leadingCoeff, hdeg]
    have hb_coeff3 : b.coeff 3 = 1 := by
      rw [← hb_lead, Polynomial.leadingCoeff, hdegb]
    have hc0 : (a * b).coeff 0 = f5.coeff 0 := congrArg (fun p ↦ p.coeff 0) hab.symm
    have hc1 : (a * b).coeff 1 = f5.coeff 1 := congrArg (fun p ↦ p.coeff 1) hab.symm
    have hc2 : (a * b).coeff 2 = f5.coeff 2 := congrArg (fun p ↦ p.coeff 2) hab.symm
    have hc3 : (a * b).coeff 3 = f5.coeff 3 := congrArg (fun p ↦ p.coeff 3) hab.symm
    have h0eq : (a * b).coeff 0 = a.coeff 0 * b.coeff 0 := by
      simp [Polynomial.coeff_mul]
    have h1eq : (a * b).coeff 1 = a.coeff 0 * b.coeff 1 + a.coeff 1 * b.coeff 0 := by
      simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ', add_comm]
    have h2eq : (a * b).coeff 2 =
        a.coeff 0 * b.coeff 2 + a.coeff 1 * b.coeff 1 + b.coeff 0 := by
      simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ', ha_coeff2, add_comm,
        add_left_comm]
    have h3eq : (a * b).coeff 3 =
        a.coeff 0 + a.coeff 1 * b.coeff 2 + b.coeff 1 := by
      have ha3 : a.coeff 3 = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
      simp [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_succ', ha_coeff2, hb_coeff3, ha3,
        add_comm, add_left_comm, add_assoc]
    have hf0 : f5.coeff 0 = 1 := by
      simp only [f5, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]; decide
    have hf1 : f5.coeff 1 = 0 := by
      simp only [f5, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]; decide
    have hf2 : f5.coeff 2 = 1 := by
      simp only [f5, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]; decide
    have hf3 : f5.coeff 3 = 0 := by
      simp only [f5, Polynomial.coeff_add, Polynomial.coeff_X_pow, Polynomial.coeff_one]; decide
    exact zmod2_quad_cubic_not_f5 (a.coeff 0) (a.coeff 1) (b.coeff 0) (b.coeff 1) (b.coeff 2)
      ⟨by rw [← h0eq, hc0, hf0], by rw [← h1eq, hc1, hf1],
       by rw [← h2eq, hc2, hf2], by rw [← h3eq, hc3, hf3]⟩
  refine ⟨fun hu ↦ ?_, fun a b hab ↦ ?_⟩
  · have hdeg := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [f5_natDegree] at hdeg
    omega
  · by_contra hnu
    push Not at hnu
    have ha0 : a ≠ 0 := fun h ↦ by rw [h, zero_mul] at hab; exact f5_monic.ne_zero hab
    have hb0 : b ≠ 0 := fun h ↦ by rw [h, mul_zero] at hab; exact f5_monic.ne_zero hab
    have hda : 1 ≤ a.natDegree := by
      by_contra h0
      have hdz : a.natDegree = 0 := by omega
      exact hnu.1 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree ha0, hdz]; rfl))
    have hdb : 1 ≤ b.natDegree := by
      by_contra h0
      have hdz : b.natDegree = 0 := by omega
      exact hnu.2 (Polynomial.isUnit_iff_degree_eq_zero.mpr
        (by rw [Polynomial.degree_eq_natDegree hb0, hdz]; rfl))
    have hsum : a.natDegree + b.natDegree = 5 := by
      rw [← Polynomial.natDegree_mul ha0 hb0, ← hab, f5_natDegree]
    have hcases : a.natDegree = 1 ∨ a.natDegree = 2 ∨ b.natDegree = 1 ∨ b.natDegree = 2 := by
      omega
    rcases hcases with ha1 | ha2 | hb1 | hb2
    · exact hnot_deg1 a ⟨b, hab⟩ ha1
    · exact hnot_deg2 a b hab ha2
    · exact hnot_deg1 b ⟨a, hab.trans (mul_comm a b)⟩ hb1
    · exact hnot_deg2 b a (hab.trans (mul_comm a b)) hb2

private lemma mem_adjoin_simple_iff_exists_polynomial {F E : Type*} [Field F] [Field E]
    [Algebra F E] {α : E} (hα : IsAlgebraic F α) {y : E} :
    y ∈ IntermediateField.adjoin F {α} ↔ ∃ p : Polynomial F, Polynomial.aeval α p = y := by
  change y ∈ (IntermediateField.adjoin F {α}).toSubalgebra ↔ _
  rw [IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic hα,
    Algebra.adjoin_singleton_eq_range_aeval]
  rfl

private lemma adjoin_simple_toSubfield_le {F E : Type*} [Field F] [Field E] [Algebra F E]
    {S : Subfield E} (hF : ∀ x : F, algebraMap F E x ∈ S) {α : E} (hα : IsAlgebraic F α)
    (hαS : α ∈ S) : (IntermediateField.adjoin F {α}).toSubfield ≤ S := by
  intro y hy
  obtain ⟨p, rfl⟩ := (mem_adjoin_simple_iff_exists_polynomial hα).mp hy
  clear hy
  rw [Polynomial.aeval_def]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.eval₂_add]
    exact add_mem hp hq
  | monomial n a =>
    simp only [Polynomial.eval₂_monomial]
    exact mul_mem (hF a) (pow_mem hαS n)

private lemma algebraMap_zmod2_mem_subfield (S : Subfield (AlgebraicClosure (ZMod 2)))
    (a : ZMod 2) : algebraMap (ZMod 2) (AlgebraicClosure (ZMod 2)) a ∈ S := by
  rcases zmod2_cases a with rfl | rfl
  · rw [map_zero]; exact zero_mem S
  · rw [map_one]; exact one_mem S

private lemma natCard_adjoin_f5 {α : AlgebraicClosure (ZMod 2)}
    (hα_aeval : Polynomial.aeval α f5 = 0) :
    Nat.card (IntermediateField.adjoin (ZMod 2) {α}) = 2 ^ 5 := by
  let Kbar := AlgebraicClosure (ZMod 2)
  let E5 : IntermediateField (ZMod 2) Kbar := IntermediateField.adjoin (ZMod 2) {α}
  have hmin : minpoly (ZMod 2) α = f5 :=
    (minpoly.eq_of_irreducible_of_monic irreducible_f5 hα_aeval f5_monic).symm
  have hE5_rank : Module.finrank (ZMod 2) E5 = 5 := by
    rw [IntermediateField.adjoin.finrank (Algebra.IsIntegral.isIntegral α), hmin, f5_natDegree]
  have : Module.Finite (ZMod 2) E5 := Module.finite_of_finrank_pos (by omega)
  rw [Module.natCard_eq_pow_finrank (K := ZMod 2) (V := E5), hE5_rank,
    Nat.card_eq_fintype_card, ZMod.card]

private lemma five_dvd_finrank_adjoin_twoPowSubfield {m : ℕ} (hm : 0 < m) (hn5 : ¬ 5 ∣ m)
    {α : AlgebraicClosure (ZMod 2)} (hα_aeval : Polynomial.aeval α f5 = 0)
    (hα_int : IsIntegral (twoPowSubfield m) α) :
    5 ≤ Module.finrank (twoPowSubfield m)
      (IntermediateField.adjoin (twoPowSubfield m) {α}) ∧
      Nat.card (IntermediateField.adjoin (twoPowSubfield m) {α}) =
        2 ^ (m * Module.finrank (twoPowSubfield m)
          (IntermediateField.adjoin (twoPowSubfield m) {α})) := by
  let Kbar := AlgebraicClosure (ZMod 2)
  let Km := twoPowSubfield m
  let Am : IntermediateField Km Kbar := IntermediateField.adjoin Km {α}
  let E5 : IntermediateField (ZMod 2) Kbar := IntermediateField.adjoin (ZMod 2) {α}
  have hAm_pos : 0 < Module.finrank Km Am := by
    rw [IntermediateField.adjoin.finrank hα_int]
    exact (minpoly.irreducible hα_int).natDegree_pos
  have hE5_sub : (E5.toSubfield : Subfield Kbar) ≤ Am.toSubfield :=
    adjoin_simple_toSubfield_le
      (fun a ↦ (Am.toSubfield).mem_carrier.mp (algebraMap_zmod2_mem_subfield Am.toSubfield a))
      (Algebra.IsAlgebraic.isAlgebraic α) (IntermediateField.mem_adjoin_simple_self Km α)
  let _ : Algebra E5 Am := (Subfield.inclusion hE5_sub).toAlgebra
  have : Finite Km :=
    Nat.finite_of_card_ne_zero (by rw [natCard_twoPowSubfield hm]; exact pow_ne_zero _ (by decide))
  have : Module.Finite Km Am := Module.finite_of_finrank_pos hAm_pos
  have : Finite Am := Module.finite_of_finite Km
  have : Module.Finite E5 Am := Module.Finite.of_finite
  have hcard1 := Module.natCard_eq_pow_finrank (K := Km) (V := Am)
  have hcard2 := Module.natCard_eq_pow_finrank (K := E5) (V := Am)
  rw [natCard_twoPowSubfield hm, ← pow_mul] at hcard1
  rw [natCard_adjoin_f5 hα_aeval, ← pow_mul] at hcard2
  have hexp : m * Module.finrank Km Am = 5 * Module.finrank E5 Am :=
    Nat.pow_right_injective (by decide : 1 < 2) (hcard1.symm.trans hcard2)
  have h5m : 5 ∣ m * Module.finrank Km Am := ⟨Module.finrank E5 Am, hexp⟩
  have hdvd5 : 5 ∣ Module.finrank Km Am :=
    ((by decide : Nat.Prime 5).coprime_iff_not_dvd.mpr hn5).dvd_of_dvd_mul_left h5m
  exact ⟨Nat.le_of_dvd hAm_pos hdvd5, hcard1⟩

private lemma exists_alpha_in_lSub :
    ∃ α : AlgebraicClosure (ZMod 2),
      α ∈ twoPowSubfield 5 ∧
      α ∈ lSub ∧
      Polynomial.aeval α f5 = 0 ∧
      (∀ m : ℕ, 0 < m → ¬ 5 ∣ m → α ∉ twoPowSubfield m) := by
  let Kbar := AlgebraicClosure (ZMod 2)
  have hf5_map_deg : (f5.map (algebraMap (ZMod 2) Kbar)).degree ≠ 0 := by
    rw [Polynomial.degree_map_eq_of_injective (algebraMap (ZMod 2) Kbar).injective,
      Polynomial.degree_eq_natDegree f5_monic.ne_zero, f5_natDegree]
    decide
  obtain ⟨α, hα_root⟩ := IsAlgClosed.exists_root (f5.map (algebraMap (ZMod 2) Kbar)) hf5_map_deg
  have hα_aeval : Polynomial.aeval α f5 = 0 := by
    rwa [Polynomial.aeval_def, ← Polynomial.eval_map]
  let E5 : IntermediateField (ZMod 2) Kbar := IntermediateField.adjoin (ZMod 2) {α}
  have hE5_natCard : Nat.card E5 = 2 ^ 5 := natCard_adjoin_f5 hα_aeval
  have hE5_fin : Finite E5 :=
    Nat.finite_of_card_ne_zero (by rw [hE5_natCard]; exact pow_ne_zero _ (by decide))
  let _ : Fintype E5 := Fintype.ofFinite E5
  have hE5_card : Fintype.card E5 = 2 ^ 5 := by
    simpa [Nat.card_eq_fintype_card] using hE5_natCard
  have hα_pow5 : α ^ 2 ^ 5 = α := by
    let αE : E5 := ⟨α, IntermediateField.mem_adjoin_simple_self (ZMod 2) α⟩
    have hpow := FiniteField.pow_card αE
    have hpow' : (αE : Kbar) ^ Fintype.card E5 = (αE : Kbar) := by
      exact_mod_cast congrArg Subtype.val hpow
    rwa [hE5_card] at hpow'
  refine ⟨α, hα_pow5, ⟨5, by decide, by decide, hα_pow5⟩, hα_aeval, ?_⟩
  intro m hm hn5 hα_m
  have hE5_sub : (E5.toSubfield : Subfield Kbar) ≤ twoPowSubfield m :=
    adjoin_simple_toSubfield_le (fun a ↦ algebraMap_zmod2_mem_subfield (twoPowSubfield m) a)
      (Algebra.IsAlgebraic.isAlgebraic α) hα_m
  let _ : Algebra E5 (twoPowSubfield m) := (Subfield.inclusion hE5_sub).toAlgebra
  have : Finite (twoPowSubfield m) :=
    Nat.finite_of_card_ne_zero (by rw [natCard_twoPowSubfield hm]; exact pow_ne_zero _ (by decide))
  have : Module.Finite E5 (twoPowSubfield m) := Module.Finite.of_finite
  have hcard_eq := Module.natCard_eq_pow_finrank (K := E5) (V := twoPowSubfield m)
  rw [natCard_twoPowSubfield hm, hE5_natCard, ← pow_mul] at hcard_eq
  have hm_eq : m = 5 * Module.finrank E5 (twoPowSubfield m) :=
    Nat.pow_right_injective (by decide : 1 < 2) hcard_eq
  exact hn5 ⟨Module.finrank E5 (twoPowSubfield m), hm_eq⟩

private lemma exists_lcm_twoPowSubfield_of_finset {ι : Type*} (s : Finset ι)
    (c : ι → kSub) :
    ∃ m : ℕ, 0 < m ∧ ¬ 5 ∣ m ∧
      ∀ i ∈ s, ((c i : AlgebraicClosure (ZMod 2)) ∈ twoPowSubfield m) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨1, by decide, by decide, fun i hi ↦ absurd hi (Finset.notMem_empty i)⟩
  | @insert a s ha ih =>
    obtain ⟨m₁, hm₁, hn₁, hs⟩ := ih
    obtain ⟨m₂, hm₂, hn₂, ha₂⟩ := (c a).2
    refine ⟨Nat.lcm m₁ m₂, Nat.lcm_pos hm₁ hm₂, not_five_dvd_lcm hn₁ hn₂, ?_⟩
    intro i hi
    rcases Finset.mem_insert.mp hi with rfl | his
    · exact mem_twoPowSubfield_of_dvd (Nat.lcm_pos hm₁ hm₂) (Nat.dvd_lcm_right m₁ m₂) ha₂
    · exact mem_twoPowSubfield_of_dvd (Nat.lcm_pos hm₁ hm₂) (Nat.dvd_lcm_left m₁ m₂) (hs i his)

private lemma intermediateField_adjoin_eq_top_of_card_le {F E : Type*} [Field F] [Field E]
    [Algebra F E] {S : Subfield E} (hF : ∀ x : F, algebraMap F E x ∈ S)
    {α : E} (hα_alg : IsAlgebraic F α) (hα : α ∈ S)
    (hcard : Nat.card S ≤ Nat.card (IntermediateField.adjoin F {α}))
    [Finite S] : (IntermediateField.adjoin F {α}).toSubfield = S := by
  classical
  let A := IntermediateField.adjoin F {α}
  have hAS : A.toSubfield ≤ S := adjoin_simple_toSubfield_le hF hα_alg hα
  let _ : Fintype S := Fintype.ofFinite S
  let f : A → S := fun x ↦ ⟨x.1, hAS x.2⟩
  have hfinj : Function.Injective f := fun _ _ h ↦
    Subtype.ext (congrArg (fun z : S ↦ (z : E)) h)
  have hfsurj : Function.Surjective f := by
    have : Finite A := Finite.of_injective f hfinj
    let _ : Fintype A := Fintype.ofFinite A
    have hcard_fin : Fintype.card S ≤ Fintype.card A := by
      simpa [Nat.card_eq_fintype_card] using hcard
    exact (Fintype.bijective_iff_injective_and_card f).mpr
      ⟨hfinj, le_antisymm (Fintype.card_le_of_injective f hfinj) hcard_fin⟩ |>.2
  ext x
  refine ⟨fun hx ↦ hAS hx, fun hx ↦ ?_⟩
  obtain ⟨y, hy⟩ := hfsurj ⟨x, hx⟩
  have hyx : (y : E) = x := congrArg Subtype.val hy
  exact hyx ▸ y.2

private lemma isIntegral_of_aeval_f5 {S : Subfield (AlgebraicClosure (ZMod 2))}
    {α : AlgebraicClosure (ZMod 2)} (hα_aeval : Polynomial.aeval α f5 = 0) :
    IsIntegral S α := by
  refine ⟨Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1, by monicity!, ?_⟩
  rw [Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow, Polynomial.eval₂_X,
    Polynomial.eval₂_one]
  simpa [f5] using hα_aeval

private lemma lSub_finrank_eq_five :
    let _ : Algebra kSub lSub := (Subfield.inclusion kSub_le_lSub).toAlgebra
    Module.finrank kSub lSub = 5 := by
  classical
  intro _
  let Kbar := AlgebraicClosure (ZMod 2)
  obtain ⟨α, hα_two5, hα_L, hα_aeval, _⟩ := exists_alpha_in_lSub
  let αL : lSub := ⟨α, hα_L⟩
  have hg_zero : Polynomial.aeval αL (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial kSub) =
      0 := by
    apply Subtype.ext
    rw [map_add, map_add, map_pow, map_pow, map_one, Polynomial.aeval_X]
    simpa [f5] using hα_aeval
  have hα_int : IsIntegral kSub αL :=
    ⟨Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1, by monicity!, by simpa [Polynomial.aeval_def] using
      hg_zero⟩
  have hmin_dvd : minpoly kSub αL ∣ (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial kSub) :=
    minpoly.dvd kSub αL hg_zero
  have hg_ne : (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial kSub) ≠ 0 := by
    intro h0
    have hc : (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial kSub).coeff 5 = 0 := by
      rw [h0, Polynomial.coeff_zero]
    have hc1 : (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial kSub).coeff 5 = 1 := by
      compute_degree!
    rw [hc1] at hc
    exact one_ne_zero hc
  have hmin_le5 : (minpoly kSub αL).natDegree ≤ 5 := by
    have hle := Polynomial.natDegree_le_of_dvd hmin_dvd hg_ne
    have hg_deg : (Polynomial.X ^ 5 + Polynomial.X ^ 2 + 1 : Polynomial kSub).natDegree = 5 := by
      compute_degree!
    omega
  have hmin_deg5 : (minpoly kSub αL).natDegree = 5 := by
    let P := minpoly kSub αL
    have hP_monic : P.Monic := minpoly.monic hα_int
    obtain ⟨m, hm_pos, hn5_m, hm_coeff⟩ :=
      exists_lcm_twoPowSubfield_of_finset (Finset.range (P.natDegree + 1)) (fun i ↦ P.coeff i)
    let Km := twoPowSubfield m
    have hcoeff_all : ∀ i : ℕ, (P.coeff i : Kbar) ∈ Km := by
      intro i
      by_cases hi : i < P.natDegree + 1
      · exact hm_coeff i (Finset.mem_range.mpr hi)
      · have h0 : P.coeff i = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
        rw [h0, ZeroMemClass.coe_zero]
        exact zero_mem Km
    let Pm : Polynomial Km := ∑ i ∈ Finset.range (P.natDegree + 1),
      Polynomial.C ⟨(P.coeff i : Kbar), hcoeff_all i⟩ * Polynomial.X ^ i
    have hPc : Pm.coeff P.natDegree = ⟨(P.coeff P.natDegree : Kbar), hcoeff_all P.natDegree⟩ := by
      dsimp only [Pm]
      rw [Polynomial.finsetSum_coeff, Finset.sum_eq_single P.natDegree]
      · simp [Polynomial.coeff_C_mul]
      · intro i _ hine
        simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, hine.symm]
      · intro hmem
        exact absurd (Finset.mem_range.mpr (Nat.lt_succ_self P.natDegree)) hmem
    have hPc1 : Pm.coeff P.natDegree = 1 := by
      rw [hPc]
      apply Subtype.ext
      have hlead : P.coeff P.natDegree = 1 := hP_monic.leadingCoeff
      simp [hlead]
    have hPm_deg : Pm.natDegree ≤ P.natDegree := by
      refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      refine (Polynomial.natDegree_C_mul_le _ _).trans ?_
      rw [Polynomial.natDegree_X_pow]
      exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
    have hPm_deg_eq : Pm.natDegree = P.natDegree := by
      refine le_antisymm hPm_deg (Polynomial.le_natDegree_of_ne_zero ?_)
      rw [hPc1]
      exact one_ne_zero
    have hPm_monic : Pm.Monic := by
      rw [Polynomial.Monic, Polynomial.leadingCoeff, hPm_deg_eq, hPc1]
    have hPm_aeval : Polynomial.aeval α Pm = 0 := by
      have hP_eval : (Subfield.subtype lSub) (Polynomial.aeval αL P) = 0 := by
        rw [minpoly.aeval, map_zero]
      have hsub : Polynomial.aeval α Pm = (Subfield.subtype lSub) (Polynomial.aeval αL P) := by
        have hP_sum := P.as_sum_range_C_mul_X_pow
        conv_rhs => rw [hP_sum]
        dsimp only [Pm]
        simp only [map_sum, map_mul, map_pow, Polynomial.aeval_C, Polynomial.aeval_X]
        rfl
      rw [hsub, hP_eval]
    let Em : IntermediateField Km Kbar := IntermediateField.adjoin Km {α}
    have hα_int_m : IsIntegral Km α := ⟨Pm, hPm_monic, by simpa [Polynomial.aeval_def] using
      hPm_aeval⟩
    have hEm_le : Module.finrank Km Em ≤ P.natDegree := by
      rw [IntermediateField.adjoin.finrank hα_int_m]
      exact (Polynomial.natDegree_le_of_dvd (minpoly.dvd Km α hPm_aeval) hPm_monic.ne_zero).trans
        hPm_deg
    have h5_le : 5 ≤ Module.finrank Km Em :=
      (five_dvd_finrank_adjoin_twoPowSubfield hm_pos hn5_m hα_aeval hα_int_m).1
    exact le_antisymm hmin_le5 (h5_le.trans hEm_le)
  have hadj_top : IntermediateField.adjoin kSub ({αL} : Set lSub) = ⊤ := by
    rw [eq_top_iff]
    intro β _
    obtain ⟨m, hm_pos, hn25, hβ_m⟩ := β.2
    by_cases hn5 : ¬ 5 ∣ m
    · have hβ_k : (β : Kbar) ∈ kSub := ⟨m, hm_pos, hn5, hβ_m⟩
      have hβ_eq : β = algebraMap kSub lSub ⟨(β : Kbar), hβ_k⟩ := rfl
      rw [hβ_eq]
      exact IntermediateField.algebraMap_mem _ _
    · push Not at hn5
      obtain ⟨r, rfl⟩ := hn5
      have hr_pos : 0 < r := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hm_pos
      have hn5_r : ¬ 5 ∣ r := fun h5r ↦ hn25 (mul_dvd_mul_left 5 h5r)
      let Fr := twoPowSubfield r
      let Fm := twoPowSubfield (5 * r)
      have hFr_le_Fm : Fr ≤ Fm := fun x hx ↦
        mem_twoPowSubfield_of_dvd hm_pos ⟨5, by ring⟩ hx
      have hα_Fm : α ∈ Fm := mem_twoPowSubfield_of_dvd hm_pos ⟨r, rfl⟩ hα_two5
      let FrA : IntermediateField Fr Kbar := IntermediateField.adjoin Fr {α}
      have hα_int_Fr : IsIntegral Fr α := isIntegral_of_aeval_f5 hα_aeval
      have hFr5 := five_dvd_finrank_adjoin_twoPowSubfield hr_pos hn5_r hα_aeval hα_int_Fr
      have hcard_Fm_le : Nat.card Fm ≤ Nat.card FrA := by
        rw [natCard_twoPowSubfield hm_pos, hFr5.2]
        exact Nat.pow_le_pow_right (by decide : 1 ≤ 2)
          (by rw [mul_comm r]; exact Nat.mul_le_mul_right r hFr5.1)
      have : Finite Fm :=
        Nat.finite_of_card_ne_zero
          (by rw [natCard_twoPowSubfield hm_pos]; exact pow_ne_zero (5 * r) (by decide))
      have hFrA_eq_Fm : FrA.toSubfield = Fm :=
        intermediateField_adjoin_eq_top_of_card_le (fun x ↦ hFr_le_Fm x.2)
          hα_int_Fr.isAlgebraic hα_Fm hcard_Fm_le
      have hβ_FrA : (β : Kbar) ∈ FrA := by
        rw [← IntermediateField.mem_toSubfield, hFrA_eq_Fm]
        exact hβ_m
      obtain ⟨p, hp⟩ := (mem_adjoin_simple_iff_exists_polynomial
        hα_int_Fr.isAlgebraic).mp hβ_FrA
      have hFr_k : Fr ≤ kSub := fun x hx ↦ ⟨r, hr_pos, hn5_r, hx⟩
      let pk : Polynomial kSub := p.map (Subfield.inclusion hFr_k)
      have hβ_eq : β = Polynomial.aeval αL pk := by
        apply Subtype.ext
        rw [← hp]
        have heq : ∀ q : Polynomial Fr,
            (Subfield.subtype lSub) (Polynomial.aeval αL (q.map (Subfield.inclusion hFr_k))) =
              Polynomial.aeval α q := by
          intro q
          induction q using Polynomial.induction_on' with
          | add q₁ q₂ hq₁ hq₂ =>
            simp only [Polynomial.map_add, map_add, hq₁, hq₂]
          | monomial n a =>
            simp only [Polynomial.map_monomial, Polynomial.aeval_monomial, map_mul, map_pow]
            rfl
        exact (heq p).symm
      rw [hβ_eq]
      exact (mem_adjoin_simple_iff_exists_polynomial hα_int.isAlgebraic).mpr ⟨pk, rfl⟩
  rw [← IntermediateField.finrank_top' (F := kSub) (E := lSub), ← hadj_top,
    IntermediateField.adjoin.finrank hα_int, hmin_deg5]

private lemma lSub_no_quadratic_extension (L'' : Type*) [Field L''] [Algebra lSub L''] :
    Module.finrank lSub L'' ≠ 2 := by
  classical
  let Kbar := AlgebraicClosure (ZMod 2)
  intro hrank
  have hsimple : IsSimpleExtension lSub L'' :=
    isSimpleExtension_of_finrank_prime (by rw [hrank]; decide)
  obtain ⟨γ, hγ⟩ := (isSimpleExtension_iff _ _).mp hsimple
  have : Module.Finite lSub L'' := Module.finite_of_finrank_pos (by omega)
  have hint : IsIntegral lSub γ := Algebra.IsIntegral.isIntegral γ
  let h : Polynomial lSub := minpoly lSub γ
  have hh_irr : Irreducible h := minpoly.irreducible hint
  have hh_monic : h.Monic := minpoly.monic hint
  have hh_deg : h.natDegree = 2 := by
    change (minpoly lSub γ).natDegree = 2
    rw [← IntermediateField.adjoin.finrank hint, hγ, IntermediateField.finrank_top', hrank]
  let a₀ : lSub := h.coeff 0
  let a₁ : lSub := h.coeff 1
  obtain ⟨m₀, hm₀, hn25_0, ha₀⟩ := a₀.2
  obtain ⟨m₁, hm₁, hn25_1, ha₁⟩ := a₁.2
  let m := Nat.lcm m₀ m₁
  have hm_pos : 0 < m := Nat.lcm_pos hm₀ hm₁
  have hn25_m : ¬ 25 ∣ m := not_twentyFive_dvd_lcm hn25_0 hn25_1
  let Km := twoPowSubfield m
  have ha₀_m : (a₀ : Kbar) ∈ Km :=
    mem_twoPowSubfield_of_dvd hm_pos (Nat.dvd_lcm_left m₀ m₁) ha₀
  have ha₁_m : (a₁ : Kbar) ∈ Km :=
    mem_twoPowSubfield_of_dvd hm_pos (Nat.dvd_lcm_right m₀ m₁) ha₁
  let hK : Polynomial Kbar :=
    Polynomial.X ^ 2 + Polynomial.C (a₁ : Kbar) * Polynomial.X + Polynomial.C (a₀ : Kbar)
  have hh_eq : h = Polynomial.X ^ 2 + Polynomial.C a₁ * Polynomial.X + Polynomial.C a₀ := by
    ext n
    rcases eq_or_ne n 0 with rfl | hn0
    · simp [a₀]
    · rcases eq_or_ne n 1 with rfl | hn1
      · simp [a₁]
      · rcases eq_or_ne n 2 with rfl | hn2
        · have hlead : h.coeff 2 = 1 := by
            rw [← hh_monic.leadingCoeff, Polynomial.leadingCoeff, hh_deg]
          simp [hlead]
        · have hgt : h.natDegree < n := by omega
          simp [Polynomial.coeff_eq_zero_of_natDegree_lt hgt,
            Polynomial.coeff_X_pow, hn2, Polynomial.coeff_X_of_ne_one hn1,
            Polynomial.coeff_C_of_ne_zero hn0]
  have hhK_deg : hK.degree ≠ 0 := by
    have hdeg2 : hK.natDegree = 2 := by dsimp only [hK]; compute_degree!
    have hne : hK ≠ 0 := fun h0 ↦ by rw [h0, Polynomial.natDegree_zero] at hdeg2; omega
    rw [Polynomial.degree_eq_natDegree hne, hdeg2]
    decide
  obtain ⟨δ, hδ_root⟩ := IsAlgClosed.exists_root hK hhK_deg
  let hmPoly : Polynomial Km :=
    Polynomial.X ^ 2 + Polynomial.C ⟨(a₁ : Kbar), ha₁_m⟩ * Polynomial.X +
      Polynomial.C ⟨(a₀ : Kbar), ha₀_m⟩
  have hmPoly_monic : hmPoly.Monic := by dsimp only [hmPoly]; monicity!
  have hmPoly_deg : hmPoly.natDegree = 2 := by dsimp only [hmPoly]; compute_degree!
  have hmPoly_aeval : Polynomial.aeval δ hmPoly = 0 := by
    dsimp only [hmPoly]
    rw [Polynomial.aeval_def, Polynomial.eval₂_add, Polynomial.eval₂_add, Polynomial.eval₂_pow,
      Polynomial.eval₂_mul, Polynomial.eval₂_C, Polynomial.eval₂_X, Polynomial.eval₂_C]
    rw [Polynomial.IsRoot] at hδ_root
    dsimp only [hK] at hδ_root
    rw [Polynomial.eval_add, Polynomial.eval_add, Polynomial.eval_pow, Polynomial.eval_mul,
      Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C] at hδ_root
    exact hδ_root
  have hδ_int : IsIntegral Km δ :=
    ⟨hmPoly, hmPoly_monic, by simpa [Polynomial.aeval_def] using hmPoly_aeval⟩
  let Em : IntermediateField Km Kbar := IntermediateField.adjoin Km {δ}
  have hEm_pos : 0 < Module.finrank Km Em := by
    rw [IntermediateField.adjoin.finrank hδ_int]
    exact (minpoly.irreducible hδ_int).natDegree_pos
  have hEm_le2 : Module.finrank Km Em ≤ 2 := by
    rw [IntermediateField.adjoin.finrank hδ_int]
    calc
      (minpoly Km δ).natDegree ≤ hmPoly.natDegree :=
        Polynomial.natDegree_le_of_dvd (minpoly.dvd Km δ hmPoly_aeval) hmPoly_monic.ne_zero
      _ = 2 := hmPoly_deg
  let t := Module.finrank Km Em
  have hEm_natCard : Nat.card Em = 2 ^ (m * t) := by
    have : Finite Km :=
      Nat.finite_of_card_ne_zero
        (by rw [natCard_twoPowSubfield hm_pos]; exact pow_ne_zero m (by decide))
    have : Module.Finite Km Em := Module.finite_of_finrank_pos hEm_pos
    rw [Module.natCard_eq_pow_finrank (K := Km) (V := Em), natCard_twoPowSubfield hm_pos,
      ← pow_mul]
  have hEm_fin : Finite Em :=
    Nat.finite_of_card_ne_zero (by rw [hEm_natCard]; exact pow_ne_zero (m * t) (by decide))
  let _ : Fintype Em := Fintype.ofFinite Em
  have hEm_card : Fintype.card Em = 2 ^ (m * t) := by
    simpa [Nat.card_eq_fintype_card] using hEm_natCard
  have hδ_pow : δ ^ 2 ^ (m * t) = δ := by
    let δE : Em := ⟨δ, IntermediateField.mem_adjoin_simple_self Km δ⟩
    have hpow := FiniteField.pow_card δE
    have hpow' : (δE : Kbar) ^ Fintype.card Em = (δE : Kbar) := by
      exact_mod_cast congrArg Subtype.val hpow
    rwa [hEm_card] at hpow'
  have ht_pos : 0 < t := hEm_pos
  have hn25_mt : ¬ 25 ∣ m * t := by
    have ht_cases : t = 1 ∨ t = 2 := by omega
    rcases ht_cases with h1 | h2
    · simpa [t, h1] using hn25_m
    · rw [show t = 2 from h2]
      intro hdvd
      have hcop : Nat.Coprime 25 2 := by decide
      exact hn25_m (hcop.dvd_of_dvd_mul_right hdvd)
  have hδ_L : δ ∈ lSub := ⟨m * t, Nat.mul_pos hm_pos ht_pos, hn25_mt, hδ_pow⟩
  have hroot_L : h.IsRoot ⟨δ, hδ_L⟩ := by
    rw [Polynomial.IsRoot, hh_eq]
    apply Subtype.ext
    simpa [hK] using hδ_root
  have hroots_eq := (Polynomial.irreducible_iff_roots_eq_zero_of_degree_le_three
    (by omega) (by omega)).mp hh_irr
  have hmem_roots := (Polynomial.mem_roots hh_monic.ne_zero).mpr hroot_L
  rw [hroots_eq] at hmem_roots
  exact Multiset.notMem_zero _ hmem_roots

private lemma isSmoothProjHypersurface_diagCubic_kSub :
    let F : MvPolynomial (Fin 4) kSub :=
      MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 + MvPolynomial.X 3 ^ 3
    IsSmoothProjHypersurface F 3 := by
  intro F
  refine ⟨?_, ?_, ?_⟩
  · have hX (i : Fin 4) : (MvPolynomial.X i ^ 3 : MvPolynomial (Fin 4) kSub).IsHomogeneous 3 :=
      (MvPolynomial.isHomogeneous_X kSub i).pow 3
    exact (((hX 0).add (hX 1)).add (hX 2)).add (hX 3)
  · intro h0
    have hev := congrArg (MvPolynomial.eval (Pi.single 0 (1 : kSub))) h0
    simp [F] at hev
  · intro x hx _
    have hex : ∃ i : Fin 4, x i ≠ 0 := by
      by_contra! h
      exact hx (_root_.funext h)
    obtain ⟨i, hi⟩ := hex
    refine ⟨i, ?_⟩
    have h2k : (2 : kSub) = 0 := by
      apply Subtype.ext
      have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algebraicClosure_zmod2
      exact CharP.cast_eq_zero _ 2
    have h3 : ((3 : ℕ) : MvPolynomial (Fin 4) kSub) = 1 := by
      have h3k : ((3 : ℕ) : kSub) = 1 := by
        calc
          ((3 : ℕ) : kSub) = 2 + 1 := by norm_num
          _ = 0 + 1 := by rw [h2k]
          _ = 1 := zero_add 1
      rw [← MvPolynomial.C_eq_natCast]
      exact congrArg MvPolynomial.C h3k
    have hp : MvPolynomial.pderiv i F = MvPolynomial.X i ^ 2 := by
      have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
      dsimp only [F]
      rw [map_add, map_add, map_add, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow,
        MvPolynomial.pderiv_pow, MvPolynomial.pderiv_pow, h3]
      rcases hi4 with rfl | rfl | rfl | rfl <;> simp
    rw [hp, map_pow, MvPolynomial.map_X, MvPolynomial.eval_pow, MvPolynomial.eval_X]
    exact pow_ne_zero 2 hi

/-- Counterexample demonstrating that the quadratic-extension step at `L413` of Corollary 1.3
(`arXiv:2304.04562v2`) cannot hold unconditionally over an arbitrary field `k`: taking
`k = ⋃_{0 < m, 5 ∤ m} 𝔽_{2^m}` and `L' = ⋃_{0 < m, 25 ∤ m} 𝔽_{2^m}` inside
`AlgebraicClosure (ZMod 2)` with the smooth cubic surface `X₀³ + X₁³ + X₂³ + X₃³ = 0`, we have
`[L' : k] = 5` and `X(L') ≠ ∅`, yet `L'` admits no quadratic extension `L'' / L'`. -/
theorem cor1_3_quadratic_extension_counterexample :
    ∃ (k : Type) (_ : Field k) (L' : Type) (_ : Field L') (_ : Algebra k L')
      (F : MvPolynomial (Fin 4) k),
      IsSmoothProjHypersurface F 3 ∧
      Module.finrank k L' = 5 ∧
      (F.projectiveZeroSet L').Nonempty ∧
      ¬ ∃ (L'' : Type*) (_ : Field L'') (_ : Algebra L' L''),
        Module.finrank L' L'' = 2 := by
  let _ : Algebra kSub lSub := (Subfield.inclusion kSub_le_lSub).toAlgebra
  let F : MvPolynomial (Fin 4) kSub :=
    MvPolynomial.X 0 ^ 3 + MvPolynomial.X 1 ^ 3 + MvPolynomial.X 2 ^ 3 + MvPolynomial.X 3 ^ 3
  have hF : IsSmoothProjHypersurface F 3 := isSmoothProjHypersurface_diagCubic_kSub
  let v : Fin 4 → lSub := ![1, 1, 0, 0]
  have hv : v ≠ 0 := by
    intro h0
    have h1 := congrFun h0 0
    simp [v] at h1
  have hvF : MvPolynomial.aeval v F = 0 := by
    have h2 : (2 : lSub) = 0 := by
      apply Subtype.ext
      have : CharP (AlgebraicClosure (ZMod 2)) 2 := charP_algebraicClosure_zmod2
      exact CharP.cast_eq_zero _ 2
    simp [F, v, one_add_one_eq_two, h2]
  refine ⟨kSub, inferInstance, lSub, inferInstance, inferInstance, F, hF, lSub_finrank_eq_five,
    ⟨Projectivization.mk lSub v hv, (hF.isHomogeneous.mem_projectiveZeroSet_mk_iff hv).mpr hvF⟩,
    ?_⟩
  rintro ⟨L'', hFL'', hAL'', hrank⟩
  let _ := hFL''
  let _ := hAL''
  exact lSub_no_quadratic_extension L'' hrank

end Corollary13Counterexample

end Papers.arxiv_2304_04562
