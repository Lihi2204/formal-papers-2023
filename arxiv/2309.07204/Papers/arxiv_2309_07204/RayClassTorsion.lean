module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Koymans, Jesse Thorner, "Bounds for
   moments of $\ell$-torsion in class groups", arXiv:2309.07204v1,
   https://arxiv.org/abs/2309.07204v1, DOI: https://doi.org/10.1007/s00208-024-02839-3. Original
   paper copyright © 2023–2024 Peter Koymans, Jesse Thorner, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_07204.Basic
public import TauCeti.NumberTheory.ClassFieldTheory.ClassFields.RayClassField

import PaperLib.NumberTheory.MulChar.Orthogonality
import Mathlib.Data.Nat.Squarefree
import Mathlib.GroupTheory.FiniteAbelian.Duality
import Mathlib.NumberTheory.RamificationInertia.Ramification
import Mathlib.RingTheory.Ideal.Norm.AbsNorm
import Mathlib.RingTheory.Ideal.Quotient.Operations
import TauCeti.NumberTheory.NumberField.Global.RayClass.ClassNumber
import TauCeti.NumberTheory.NumberField.ResidueDegree

/-!
# Ray Class Group $p$-Torsion Bounds and Degree-$p$ Subextension Counting

This module establishes the finite abelian $p$-torsion, Chinese Remainder Theorem, and ray-class
counting estimates used in Klüners' reduction for Corollary 1.2 of Koymans and Thorner, *Bounds for
moments of $\ell$-torsion in class groups* (`TorsionV7.tex`,
Section 1, lines 268–283):

1. **Finite abelian $p$-torsion and index-$p$ subgroup bounds**: $|A[p]| = |A / A^p|$ is monotone
   under surjections, submultiplicative across exact sequences, and bounds the number of index-$p$
   subgroups of a finite abelian group `A`.
2. **Ray class group and unit-quotient $p$-torsion**: for a modulus `𝔪` with empty infinite part,
   $|\mathrm{Cl}_{\mathfrak{m}}[p]| \le |(\mathcal{O}_F / \mathfrak{m}_0)^\times[p]| \cdot
   |\mathrm{Cl}_F[p]|$, and for $[F : \mathbb{Q}] = 2$ and $\mathfrak{m}_0 = \mathfrak{a}_p (m)$
   with $\mathfrak{a}_p \mid (p^2)$, $m \ge 1$ squarefree and coprime to $p$, and primes dividing
   $m$ unramified over $\mathbb{Z}$,
   $|(\mathcal{O}_F / \mathfrak{a}_p (m))^\times[p]| \le p^4 (p^2)^{\omega(m)}$.
3. **Ray class field counting and divisor bound**: at most $|\mathrm{Cl}_{\mathfrak{m}}[p]|$
   degree-$p$ subextensions of `rayClassField 𝔪 / F` exist, and at most $25$ ideals of
   $\mathcal{O}_F$ divide $(p^2)$ when $[F : \mathbb{Q}] = 2$.

## Main declarations

- `Papers.arxiv_2309_07204.card_powKer_eq_card_quotient_powRange`,
  `Papers.arxiv_2309_07204.card_powKer_le_of_surjective`,
  `Papers.arxiv_2309_07204.card_powKer_le_mul_of_exact`,
  `Papers.arxiv_2309_07204.ncard_subgroup_index_eq_prime_le`.
- `Papers.arxiv_2309_07204.card_rayClassGroup_powKer_le`,
  `Papers.arxiv_2309_07204.absNorm_span_natCast`,
  `Papers.arxiv_2309_07204.card_units_quotient_powKer_le_of_decomposition`.
- `Papers.arxiv_2309_07204.ncard_degree_prime_subextensions_le_rayClassGroup_powKer`,
  `Papers.arxiv_2309_07204.ncard_divisors_span_prime_sq_le`.

## Source correspondence

- `TorsionV7.tex`, Section 1 (lines 268–283): ray-class-group
  $p$-torsion and divisor bounds supporting Corollary 1.2.

## Formalization notes

None in the finite-abelian and ray-class estimates formalized here.
-/

public section

open Ideal IntermediateField IsDedekindDomain Module NumberField
open TauCeti.ClassFieldTheory TauCeti.GlobalNumberFields
open scoped NumberField

namespace Papers.arxiv_2309_07204

/-! ### 1. Finite Abelian $p$-Torsion and Index-$p$ Subgroup Bounds -/

section FiniteAbelianTorsion

/-- In a finite abelian group `A`, the $p$-torsion subgroup `A[p]` has the same cardinality as the
quotient `A / A^p`. -/
theorem card_powKer_eq_card_quotient_powRange {A : Type*} [CommGroup A] [Finite A] (p : ℕ) :
    Nat.card (powMonoidHom p : A →* A).ker =
      Nat.card (A ⧸ (powMonoidHom p : A →* A).range) := by
  have h1 : Nat.card (powMonoidHom p : A →* A).ker *
      Nat.card (powMonoidHom p : A →* A).range = Nat.card A := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have h2 : Nat.card (powMonoidHom p : A →* A).range *
      Nat.card (A ⧸ (powMonoidHom p : A →* A).range) = Nat.card A := by
    rw [← Subgroup.index, Subgroup.card_mul_index]
  have hpos : 0 < Nat.card (powMonoidHom p : A →* A).range := Nat.card_pos
  exact Nat.mul_right_cancel hpos (h1.trans (mul_comm _ _ |>.trans h2).symm)

/-- Under a surjective homomorphism `f : A →* B` of finite abelian groups, `|B[p]| ≤ |A[p]|`. -/
theorem card_powKer_le_of_surjective {A B : Type*} [CommGroup A] [CommGroup B]
    [Finite A] [Finite B] {f : A →* B} (hf : Function.Surjective f) (p : ℕ) :
    Nat.card (powMonoidHom p : B →* B).ker ≤ Nat.card (powMonoidHom p : A →* A).ker := by
  rw [card_powKer_eq_card_quotient_powRange, card_powKer_eq_card_quotient_powRange]
  let g : (A ⧸ (powMonoidHom p : A →* A).range) →* (B ⧸ (powMonoidHom p : B →* B).range) :=
    QuotientGroup.map _ _ f (by
      rintro _ ⟨a, rfl⟩
      exact ⟨f a, by simp [powMonoidHom_apply]⟩)
  have hg : Function.Surjective g := by
    intro q
    obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective q
    obtain ⟨a, rfl⟩ := hf b
    exact ⟨QuotientGroup.mk a, rfl⟩
  exact Nat.card_le_card_of_surjective g hg

/-- For any homomorphism `f : A →* B` of finite abelian groups,
`|A[p]| ≤ |ker(f)[p]| * |B[p]|`. -/
theorem card_powKer_le_mul_of_exact {A B : Type*} [CommGroup A] [CommGroup B]
    [Finite B] (f : A →* B) (p : ℕ) :
    Nat.card (powMonoidHom p : A →* A).ker ≤
      Nat.card (powMonoidHom p : f.ker →* f.ker).ker *
        Nat.card (powMonoidHom p : B →* B).ker := by
  let φ : (powMonoidHom p : A →* A).ker →* (powMonoidHom p : B →* B).ker :=
    { toFun := fun a ↦ ⟨f a.1, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow]
        have ha : a.1 ^ p = 1 := a.2
        rw [ha, map_one]⟩
      map_one' := Subtype.ext (map_one f)
      map_mul' := fun a b ↦ Subtype.ext (map_mul f a.1 b.1) }
  have hlag : Nat.card φ.ker * Nat.card φ.range = Nat.card (powMonoidHom p : A →* A).ker := by
    rw [← Subgroup.index_ker, Subgroup.card_mul_index]
  have hker : Nat.card φ.ker = Nat.card (powMonoidHom p : f.ker →* f.ker).ker := by
    refine Nat.card_congr
      { toFun := fun x ↦ ⟨⟨x.1.1, by
          have hx : φ x.1 = 1 := x.2
          exact congrArg Subtype.val hx⟩, Subtype.ext x.1.2⟩
        invFun := fun y ↦ ⟨⟨y.1.1, congrArg Subtype.val y.2⟩, Subtype.ext y.1.2⟩
        left_inv := fun _ ↦ rfl
        right_inv := fun _ ↦ rfl }
  have hrange : Nat.card φ.range ≤ Nat.card (powMonoidHom p : B →* B).ker := by
    have _ := Fintype.ofFinite φ.range
    have _ := Fintype.ofFinite (powMonoidHom p : B →* B).ker
    rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
    exact Fintype.card_le_of_injective Subtype.val Subtype.val_injective
  rw [← hlag, hker]
  exact Nat.mul_le_mul_left _ hrange

/-- Multiplicative equivalences preserve $p$-torsion cardinality. -/
private theorem card_powKer_eq_of_mulEquiv {A B : Type*} [CommGroup A] [CommGroup B]
    (e : A ≃* B) (p : ℕ) :
    Nat.card (powMonoidHom p : A →* A).ker = Nat.card (powMonoidHom p : B →* B).ker :=
  Nat.card_congr
    { toFun := fun a ↦ ⟨e a.1, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow]
        have ha : a.1 ^ p = 1 := a.2
        rw [ha, map_one]⟩
      invFun := fun b ↦ ⟨e.symm b.1, by
        rw [MonoidHom.mem_ker, powMonoidHom_apply, ← map_pow]
        have hb : b.1 ^ p = 1 := b.2
        rw [hb, map_one]⟩
      left_inv := fun a ↦ Subtype.ext (e.symm_apply_apply a.1)
      right_inv := fun b ↦ Subtype.ext (e.apply_symm_apply b.1) }

/-- The $p$-torsion of a binary product of commutative groups has cardinality equal to the product
of the $p$-torsion cardinalities. -/
private theorem card_powKer_prod {A B : Type*} [CommGroup A] [CommGroup B] (p : ℕ) :
    Nat.card (powMonoidHom p : A × B →* A × B).ker =
      Nat.card (powMonoidHom p : A →* A).ker * Nat.card (powMonoidHom p : B →* B).ker := by
  rw [← Nat.card_prod]
  refine Nat.card_congr
    { toFun := fun x ↦ (⟨x.1.1, congrArg Prod.fst x.2⟩, ⟨x.1.2, congrArg Prod.snd x.2⟩)
      invFun := fun y ↦ ⟨(y.1.1, y.2.1), Prod.ext y.1.2 y.2.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- The $p$-torsion of a finite indexed product of commutative groups has cardinality equal to the
product of the $p$-torsion cardinalities. -/
private theorem card_powKer_pi {ι : Type*} [Fintype ι] {G : ι → Type*}
    [∀ i, CommGroup (G i)] (p : ℕ) :
    Nat.card (powMonoidHom p : (∀ i, G i) →* (∀ i, G i)).ker =
      ∏ i, Nat.card (powMonoidHom p : G i →* G i).ker := by
  rw [← Nat.card_pi]
  refine Nat.card_congr
    { toFun := fun x i ↦ ⟨x.1 i, congrFun x.2 i⟩
      invFun := fun y ↦ ⟨fun i ↦ (y i).1, funext fun i ↦ (y i).2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }

/-- For a prime `p` and a finite abelian group `A`, the number of subgroups of `A` of index `p` is
at most `|A[p]|`. -/
theorem ncard_subgroup_index_eq_prime_le {A : Type*} [CommGroup A] [Finite A]
    {p : ℕ} (hp : p.Prime) :
    {H : Subgroup A | H.index = p}.ncard ≤ Nat.card (powMonoidHom p : A →* A).ker := by
  classical
  have _ : Fact p.Prime := ⟨hp⟩
  let Q := A ⧸ (powMonoidHom p : A →* A).range
  have hQ_exp_dvd : Monoid.exponent Q ∣ p := by
    refine Monoid.exponent_dvd_of_forall_pow_eq_one fun q ↦ ?_
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    rw [← QuotientGroup.mk_pow, QuotientGroup.eq_one_iff]
    exact ⟨a, rfl⟩
  have hQ_exp_ne : Monoid.exponent Q ≠ 0 := Monoid.exponent_ne_zero_of_finite
  have _ : NeZero (Monoid.exponent Q) := ⟨hQ_exp_ne⟩
  have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent Q) :=
    MulChar.hasEnoughRootsOfUnity_complex (Monoid.exponent Q)
  have _ : NeZero p := ⟨hp.ne_zero⟩
  have _ : HasEnoughRootsOfUnity ℂ p := MulChar.hasEnoughRootsOfUnity_complex p
  have hdual : Nat.card (Q →* ℂˣ) = Nat.card Q :=
    CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G := Q) ℂ
  have hcard_Q : Nat.card Q = Nat.card (powMonoidHom p : A →* A).ker :=
    (card_powKer_eq_card_quotient_powRange (A := A) p).symm
  let S : Set (Subgroup A) := {H : Subgroup A | H.index = p}
  have hS_fin : S.Finite := Set.toFinite S
  let φ : (Q →* ℂˣ) → Subgroup A := fun χ ↦ (χ.comp (QuotientGroup.mk' _)).ker
  have hcover : S ⊆ Set.range φ := by
    intro H hH
    have hcard_AH : Nat.card (A ⧸ H) = p := by
      rw [← Subgroup.index]; exact hH
    have hAH_exp : Monoid.exponent (A ⧸ H) ∣ p := by
      have _ := Fintype.ofFinite (A ⧸ H)
      rw [← hcard_AH, Nat.card_eq_fintype_card]
      exact Group.exponent_dvd_card
    have _ : NeZero (Monoid.exponent (A ⧸ H)) := ⟨Monoid.exponent_ne_zero_of_finite⟩
    have _ : HasEnoughRootsOfUnity ℂ (Monoid.exponent (A ⧸ H)) :=
      MulChar.hasEnoughRootsOfUnity_complex _
    have hcard_hom : Nat.card ((A ⧸ H) →* ℂˣ) = p := by
      rw [CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity (G := A ⧸ H) ℂ, hcard_AH]
    have hnt : Nontrivial ((A ⧸ H) →* ℂˣ) := by
      rw [← Finite.one_lt_card_iff_nontrivial, hcard_hom]; exact hp.one_lt
    obtain ⟨ψ, hψ_ne⟩ := exists_ne (1 : (A ⧸ H) →* ℂˣ)
    have hψ_ker : ψ.ker = ⊥ := by
      have hdvd : Nat.card ψ.ker ∣ p := by
        rw [← hcard_AH]; exact Subgroup.card_subgroup_dvd_card ψ.ker
      rcases (Nat.dvd_prime hp).mp hdvd with h1 | hp_eq
      · exact (Subgroup.card_eq_one.mp h1)
      · exfalso
        have htop : ψ.ker = ⊤ := Subgroup.eq_top_of_card_eq ψ.ker (hp_eq.trans hcard_AH.symm)
        exact hψ_ne (MonoidHom.ker_eq_top_iff.mp htop)
    have hAp_le : (powMonoidHom p : A →* A).range ≤ H := by
      rintro _ ⟨a, rfl⟩
      rw [powMonoidHom_apply, ← QuotientGroup.eq_one_iff, QuotientGroup.mk_pow]
      have hd := Monoid.pow_exponent_eq_one (QuotientGroup.mk a : A ⧸ H)
      obtain ⟨k, hk⟩ := hAH_exp
      rw [hk, pow_mul, hd, one_pow]
    let π : Q →* (A ⧸ H) := QuotientGroup.map _ _ (MonoidHom.id A) (by simpa using hAp_le)
    refine ⟨ψ.comp π, ?_⟩
    ext a
    change ψ (QuotientGroup.mk a) = 1 ↔ a ∈ H
    rw [← MonoidHom.mem_ker, hψ_ker, Subgroup.mem_bot, QuotientGroup.eq_one_iff]
  have hQ_hom_fin : Finite (Q →* ℂˣ) := by
    have _ : Finite Q := inferInstance
    have hcard_pos : 0 < Nat.card (Q →* ℂˣ) := by rw [hdual]; exact Nat.card_pos
    exact Nat.finite_of_card_ne_zero hcard_pos.ne'
  calc S.ncard ≤ (Set.range φ).ncard := Set.ncard_le_ncard hcover (Set.finite_range φ)
    _ ≤ Nat.card (Q →* ℂˣ) := by
        rw [← Set.image_univ]
        exact (Set.ncard_image_le (Set.toFinite Set.univ)).trans_eq (Set.ncard_univ (Q →* ℂˣ))
    _ = Nat.card (powMonoidHom p : A →* A).ker := hdual.trans hcard_Q

/-- For a modulus `𝔪` with empty infinite part, the $p$-torsion of the ray class group satisfies
`|(RayClassGroup 𝔪)[p]| ≤ |(𝓞 F ⧸ 𝔪.finitePart)ˣ[p]| * |Cl_F[p]|`. -/
theorem card_rayClassGroup_powKer_le {F : Type*} [Field F] [NumberField F]
    (𝔪 : Modulus F) (hinf : 𝔪.infinitePart = ∅) (p : ℕ) :
    Nat.card (powMonoidHom p : RayClassGroup 𝔪 →* RayClassGroup 𝔪).ker ≤
      Nat.card (powMonoidHom p : (𝓞 F ⧸ 𝔪.finitePart)ˣ →* (𝓞 F ⧸ 𝔪.finitePart)ˣ).ker *
        classGroupTorsionCard F p := by
  have hfin_quot : Finite (𝓞 F ⧸ 𝔪.finitePart) := by
    have hpos : 0 < Ideal.absNorm 𝔪.finitePart :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr 𝔪.finitePart_ne_zero)
    rw [Ideal.absNorm_eq_natCard] at hpos
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hexact := card_powKer_le_mul_of_exact (rayClassToClassGroup 𝔪) p
  rw [← classGroupTorsion_def, ← classGroupTorsionCard_def] at hexact
  have hsurj : Function.Surjective
      ((residueSignRayClass 𝔪).codRestrict (rayClassToClassGroup 𝔪).ker fun x ↦ by
        rw [← range_residueSignRayClass 𝔪]; exact ⟨x, rfl⟩) := by
    rintro ⟨c, hc⟩
    rw [← range_residueSignRayClass 𝔪] at hc
    obtain ⟨x, rfl⟩ := hc
    exact ⟨x, rfl⟩
  have hker_le := card_powKer_le_of_surjective hsurj p
  have hprod_eq : Nat.card (powMonoidHom p :
      ((𝓞 F ⧸ 𝔪.finitePart)ˣ × (𝔪.infinitePart → ℤˣ)) →* _).ker =
      Nat.card (powMonoidHom p : (𝓞 F ⧸ 𝔪.finitePart)ˣ →* (𝓞 F ⧸ 𝔪.finitePart)ˣ).ker := by
    rw [card_powKer_prod]
    have huniq : Subsingleton (𝔪.infinitePart → ℤˣ) :=
      ⟨fun _ _ ↦ funext fun ⟨w, hw⟩ ↦ False.elim (by
        rw [hinf] at hw; exact Finset.notMem_empty w hw)⟩
    have h1 : Nat.card (powMonoidHom p : (𝔪.infinitePart → ℤˣ) →* _).ker = 1 := Nat.card_unique
    rw [h1, mul_one]
  exact hexact.trans (Nat.mul_le_mul_right _ (hker_le.trans_eq hprod_eq))

/-- In any field `k`, the $p$-torsion of `kˣ` has cardinality at most `p`. -/
private theorem card_units_powKer_le_of_field {k : Type*} [Field k] [Finite k]
    {p : ℕ} (hp : 0 < p) :
    Nat.card (powMonoidHom p : kˣ →* kˣ).ker ≤ p := by
  classical
  have _ := Fintype.ofFinite k
  have _ := Fintype.ofFinite (powMonoidHom p : kˣ →* kˣ).ker
  let f : Polynomial k := Polynomial.X ^ p - 1
  have hf_ne : f ≠ 0 := by
    intro h0
    have h1 := congrArg (Polynomial.eval (0 : k)) h0
    simp [f, zero_pow hp.ne'] at h1
  have hf_deg : f.natDegree ≤ p :=
    (Polynomial.natDegree_sub_le _ _).trans
      (max_le (Polynomial.natDegree_X_pow_le p) (by simp))
  let ι : (powMonoidHom p : kˣ →* kˣ).ker → {r : k // r ∈ f.roots.toFinset} := fun u ↦
    ⟨(u.1 : k), Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hf_ne).mpr (by
      simp only [Polynomial.IsRoot.def, f, Polynomial.eval_sub, Polynomial.eval_pow,
        Polynomial.eval_X, Polynomial.eval_one]
      have hu : u.1 ^ p = 1 := u.2
      have hu' : (u.1 : k) ^ p = 1 := by rw [← Units.val_pow_eq_pow_val, hu, Units.val_one]
      rw [hu', sub_self]))⟩
  have hι_inj : Function.Injective ι := fun u v h ↦
    Subtype.ext (Units.ext (congrArg Subtype.val h))
  rw [Nat.card_eq_fintype_card]
  calc Fintype.card (powMonoidHom p : kˣ →* kˣ).ker
      ≤ Fintype.card {r : k // r ∈ f.roots.toFinset} := Fintype.card_le_of_injective ι hι_inj
    _ = f.roots.toFinset.card := Fintype.card_coe _
    _ ≤ f.roots.card := Multiset.toFinset_card_le _
    _ ≤ f.natDegree := Polynomial.card_roots' f
    _ ≤ p := hf_deg

/-- Absolute norm of the principal ideal generated by a natural number `n` in a number field `F`. -/
theorem absNorm_span_natCast {F : Type*} [Field F] [NumberField F] (n : ℕ) :
    Ideal.absNorm (Ideal.span {(n : 𝓞 F)}) = n ^ Module.finrank ℚ F := by
  rw [Ideal.absNorm_span_singleton]
  have hcast : (n : 𝓞 F) = algebraMap ℤ (𝓞 F) (n : ℤ) := by simp
  rw [hcast, Algebra.norm_algebraMap, NumberField.RingOfIntegers.rank]
  simp [Int.natAbs_pow]

/-- For a quadratic number field `F`, a prime `p`, `a_p ∣ (p^2)`, and a squarefree `m ≥ 1` coprime
to `p` whose dividing primes in `𝓞 F` are unramified over `ℤ`, the $p$-torsion of
`(𝓞 F ⧸ (a_p * (m)))ˣ` has order at most `p ^ 4 * (p ^ 2) ^ m.primeFactors.card`. -/
theorem card_units_quotient_powKer_le_of_decomposition {F : Type*} [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) {p : ℕ} (hp : p.Prime)
    {a_p : Ideal (𝓞 F)} (hap : a_p ∣ Ideal.span {(p ^ 2 : 𝓞 F)})
    {m : ℕ} (hm0 : m ≠ 0) (hmsf : Squarefree m) (hmp : Nat.Coprime m p)
    (hunram : ∀ v : HeightOneSpectrum (𝓞 F),
      v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} → v.asIdeal.ramificationIdx ℤ = 1) :
    Nat.card (powMonoidHom p :
        (𝓞 F ⧸ (a_p * Ideal.span {(m : 𝓞 F)}))ˣ →*
          (𝓞 F ⧸ (a_p * Ideal.span {(m : 𝓞 F)}))ˣ).ker ≤
      p ^ 4 * (p ^ 2) ^ m.primeFactors.card := by
  classical
  have hcop_pm : IsCoprime a_p (Ideal.span {(m : 𝓞 F)}) := by
    have hcop_nat : IsCoprime (p ^ 2 : ℤ) (m : ℤ) := by
      have h1 : Nat.Coprime (p ^ 2) m := hmp.symm.pow_left 2
      have h2 := Nat.isCoprime_iff_coprime.mpr h1
      simpa using h2
    obtain ⟨u, v, huv⟩ := hcop_nat
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨(u : 𝓞 F) * (p ^ 2 : 𝓞 F), Ideal.le_of_dvd hap (Ideal.mul_mem_left _ _
      (Ideal.subset_span rfl)), (v : 𝓞 F) * (m : 𝓞 F),
      Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    have hcast := congrArg (Int.cast : ℤ → 𝓞 F) huv
    simpa [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_natCast] using hcast
  have hsplit : a_p * Ideal.span {(m : 𝓞 F)} = a_p ⊓ Ideal.span {(m : 𝓞 F)} :=
    Ideal.mul_eq_inf_of_isCoprime hcop_pm
  let f2 : Bool → Ideal (𝓞 F) := fun b ↦ if b then a_p else Ideal.span {(m : 𝓞 F)}
  have hf2_cop : Pairwise (Function.onFun IsCoprime f2) := by
    intro b₁ b₂ hne
    cases b₁ <;> cases b₂
    · exact (hne rfl).elim
    · exact hcop_pm.symm
    · exact hcop_pm
    · exact (hne rfl).elim
  have hinf2 : (⨅ b : Bool, f2 b) = a_p * Ideal.span {(m : 𝓞 F)} := by
    simp [f2, iInf_bool_eq, hsplit]
  let e2 : (𝓞 F ⧸ (a_p * Ideal.span {(m : 𝓞 F)})) ≃+* (∀ b : Bool, 𝓞 F ⧸ f2 b) :=
    (Ideal.quotientEquivAlgOfEq ℤ hinf2.symm).toRingEquiv.trans
      (Ideal.quotientInfRingEquivPiQuotient f2 hf2_cop)
  have he2_card : Nat.card (powMonoidHom p :
        (𝓞 F ⧸ (a_p * Ideal.span {(m : 𝓞 F)}))ˣ →* _).ker =
      Nat.card (powMonoidHom p : (𝓞 F ⧸ a_p)ˣ →* _).ker *
        Nat.card (powMonoidHom p : (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})ˣ →* _).ker := by
    rw [card_powKer_eq_of_mulEquiv
      ((Units.mapEquiv e2.toMulEquiv).trans MulEquiv.piUnits) p,
      card_powKer_pi, Fintype.prod_bool]
    rfl
  -- Bound the `a_p` factor by `p ^ 4`.
  have hap_ne : a_p ≠ 0 := by
    intro h0
    rw [h0, zero_dvd_iff] at hap
    have hpn : ((p ^ 2 : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp.ne_zero)
    have : ((p ^ 2 : ℕ) : 𝓞 F) ∈ (0 : Ideal (𝓞 F)) := by
      rw [← hap]; exact Ideal.subset_span (by simp)
    exact hpn (Ideal.mem_bot.mp this)
  have hap_fin : Finite (𝓞 F ⧸ a_p) := by
    have hpos : 0 < Ideal.absNorm a_p :=
      Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hap_ne)
    rw [Ideal.absNorm_eq_natCard] at hpos
    exact Nat.finite_of_card_ne_zero hpos.ne'
  have hbound_ap : Nat.card (powMonoidHom p : (𝓞 F ⧸ a_p)ˣ →* _).ker ≤ p ^ 4 := by
    have _ := Fintype.ofFinite (𝓞 F ⧸ a_p)
    have _ := Fintype.ofFinite (𝓞 F ⧸ a_p)ˣ
    have _ := Fintype.ofFinite (powMonoidHom p : (𝓞 F ⧸ a_p)ˣ →* _).ker
    have h1 : Nat.card (powMonoidHom p : (𝓞 F ⧸ a_p)ˣ →* _).ker ≤ Nat.card (𝓞 F ⧸ a_p) := by
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      exact Fintype.card_le_of_injective (fun u ↦ (u.1 : 𝓞 F ⧸ a_p))
        fun _ _ h ↦ Subtype.ext (Units.ext h)
    have h2 : Ideal.absNorm a_p ≤ Ideal.absNorm (Ideal.span {(p ^ 2 : 𝓞 F)}) := by
      obtain ⟨b, hb⟩ := hap
      have hb_ne : b ≠ 0 := by
        intro h0; rw [h0, mul_zero] at hb
        have hpn : ((p ^ 2 : ℕ) : 𝓞 F) ≠ 0 := Nat.cast_ne_zero.mpr (pow_ne_zero 2 hp.ne_zero)
        have : ((p ^ 2 : ℕ) : 𝓞 F) ∈ (0 : Ideal (𝓞 F)) := by
          rw [← hb]; exact Ideal.subset_span (by simp)
        exact hpn (Ideal.mem_bot.mp this)
      have hb_pos : 0 < Ideal.absNorm b :=
        Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr hb_ne)
      rw [hb, map_mul]
      exact Nat.le_mul_of_pos_right _ hb_pos
    have h3 : Ideal.absNorm (Ideal.span {(p ^ 2 : 𝓞 F)}) = p ^ 4 := by
      have hcast : (p ^ 2 : 𝓞 F) = ((p ^ 2 : ℕ) : 𝓞 F) := by push_cast; rfl
      rw [hcast, absNorm_span_natCast, hF, ← pow_mul]
    rw [← Ideal.absNorm_eq_natCard] at h1
    exact h1.trans (h2.trans_eq h3)
  -- Factor `Ideal.span {(m : 𝓞 F)}` across prime factors `q ∈ m.primeFactors`.
  have hspan_prod : ∀ s : Finset ℕ,
      Ideal.span {(∏ q ∈ s, (q : 𝓞 F))} = ∏ q ∈ s, Ideal.span {(q : 𝓞 F)} := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha, ← ih,
        Ideal.span_singleton_mul_span_singleton]
  have hm_prod : Ideal.span {(m : 𝓞 F)} = ∏ q ∈ m.primeFactors, Ideal.span {(q : 𝓞 F)} := by
    have hprod_nat : ∏ q ∈ m.primeFactors, q = m := Nat.prod_primeFactors_of_squarefree hmsf
    nth_rw 1 [← hprod_nat]
    rw [Nat.cast_prod, hspan_prod]
  have hcop_q : (m.primeFactors : Set ℕ).Pairwise
      (Function.onFun IsCoprime fun q : ℕ ↦ Ideal.span {(q : 𝓞 F)}) := by
    intro q₁ hq₁ q₂ hq₂ hne
    have hp1 : q₁.Prime := Nat.prime_of_mem_primeFactors hq₁
    have hp2 : q₂.Prime := Nat.prime_of_mem_primeFactors hq₂
    have hcop_int : IsCoprime (q₁ : ℤ) (q₂ : ℤ) :=
      Nat.isCoprime_iff_coprime.mpr ((hp1.coprime_iff_not_dvd).mpr fun hd ↦
        hne ((Nat.prime_dvd_prime_iff_eq hp1 hp2).mp hd))
    obtain ⟨u, v, huv⟩ := hcop_int
    change IsCoprime (Ideal.span {(q₁ : 𝓞 F)}) (Ideal.span {(q₂ : 𝓞 F)})
    rw [Ideal.isCoprime_iff_exists]
    refine ⟨(u : 𝓞 F) * (q₁ : 𝓞 F), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl),
      (v : 𝓞 F) * (q₂ : 𝓞 F), Ideal.mul_mem_left _ _ (Ideal.subset_span rfl), ?_⟩
    have hcast := congrArg (Int.cast : ℤ → 𝓞 F) huv
    simpa [Int.cast_add, Int.cast_mul, Int.cast_natCast] using hcast
  have hm_inf : (⨅ q : m.primeFactors, Ideal.span {(q.1 : 𝓞 F)}) = Ideal.span {(m : 𝓞 F)} := by
    rw [hm_prod, Ideal.prod_eq_iInf_of_pairwise_isCoprime hcop_q, iInf_subtype]
  let em : (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)}) ≃+*
      (∀ q : m.primeFactors, 𝓞 F ⧸ Ideal.span {(q.1 : 𝓞 F)}) :=
    (Ideal.quotientEquivAlgOfEq ℤ hm_inf.symm).toRingEquiv.trans
      (Ideal.quotientInfRingEquivPiQuotient (fun q : m.primeFactors ↦ Ideal.span {(q.1 : 𝓞 F)})
        (fun q₁ q₂ hne ↦ hcop_q q₁.2 q₂.2 (fun h ↦ hne (Subtype.ext h))))
  -- Bound each prime factor `|(𝓞 F ⧸ (q))ˣ[p]| ≤ p ^ 2`.
  have hbound_q : ∀ q : m.primeFactors,
      Nat.card (powMonoidHom p : (𝓞 F ⧸ Ideal.span {(q.1 : 𝓞 F)})ˣ →* _).ker ≤ p ^ 2 := by
    intro ⟨q, hq⟩
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have hqm : q ∣ m := Nat.dvd_of_mem_primeFactors hq
    have hqI_ne : (Ideal.span {(q : 𝓞 F)} : Ideal (𝓞 F)) ≠ 0 := by
      rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
      exact Nat.cast_ne_zero.mpr hqp.ne_zero
    let Sq : Finset (HeightOneSpectrum (𝓞 F)) :=
      (TauCeti.primesDividing F q (Int.natCast_ne_zero.mpr hqp.ne_zero))
    have hSq_mem : ∀ v : HeightOneSpectrum (𝓞 F),
        v ∈ Sq ↔ v.asIdeal ∣ Ideal.span {(q : 𝓞 F)} := by
      intro v
      rw [TauCeti.mem_primesDividing, HeightOneSpectrum.asIdeal_dvd_span_natCast_iff]
      exact Int.natCast_dvd_natCast
    have hmult_one : ∀ v ∈ Sq, multiplicity v.asIdeal (Ideal.span {(q : 𝓞 F)}) = 1 := by
      intro v hv
      have hvdvd_q : v.asIdeal ∣ Ideal.span {(q : 𝓞 F)} := (hSq_mem v).mp hv
      have hvdvd_m : v.asIdeal ∣ Ideal.span {(m : 𝓞 F)} := by
        obtain ⟨k, rfl⟩ := hqm
        exact hvdvd_q.trans ⟨Ideal.span {(k : 𝓞 F)}, by
          rw [Nat.cast_mul, Ideal.span_singleton_mul_span_singleton]⟩
      have he1 : v.asIdeal.ramificationIdx ℤ = 1 := hunram v hvdvd_m
      have hunder : v.asIdeal.under ℤ = Ideal.span {(q : ℤ)} := by
        rw [TauCeti.under_eq_span_rationalPrimeBelow]
        have hdvd := (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff v q).mp hvdvd_q
        rw [(Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow v) hqp).mp hdvd]
      have hmap_eq : (Ideal.span {(q : ℤ)}).map (algebraMap ℤ (𝓞 F)) =
          Ideal.span {(q : 𝓞 F)} := by
        rw [Ideal.map_span, Set.image_singleton]; simp
      have _ : v.asIdeal.LiesOver (Ideal.span {(q : ℤ)}) := ⟨hunder.symm⟩
      have hq_irred : Irreducible (Ideal.span {(q : ℤ)} : Ideal ℤ) := by
        have hq_prime : Prime (Ideal.span {(q : ℤ)} : Ideal ℤ) := by
          rw [Ideal.prime_iff_isPrime (by simp [hqp.ne_zero])]
          exact Ideal.span_singleton_prime (Int.natCast_ne_zero.mpr hqp.ne_zero) |>.mpr
            (Nat.prime_iff_prime_int.mp hqp)
        exact hq_prime.irreducible
      have hfin_q : FiniteMultiplicity v.asIdeal (Ideal.span {(q : 𝓞 F)}) :=
        .of_prime_left v.prime hqI_ne
      have hfin_self : FiniteMultiplicity (Ideal.span {(q : ℤ)}) (Ideal.span {(q : ℤ)}) :=
        .of_prime_left hq_irred.prime (by simp [hqp.ne_zero])
      have hem := Ideal.IsDedekindDomain.emultiplicity_map_eq_ramificationIdx'_mul
        (R := ℤ) (S := 𝓞 F) (v := Ideal.span {(q : ℤ)}) (w := v.asIdeal)
        (I := Ideal.span {(q : ℤ)}) (by simp [hqp.ne_zero]) hq_irred v.prime.irreducible v.ne_bot
      rw [hmap_eq, hfin_q.emultiplicity_eq_multiplicity, hfin_self.emultiplicity_self,
        mul_one] at hem
      have hram : (Ideal.span {(q : ℤ)}).ramificationIdx' v.asIdeal =
          v.asIdeal.ramificationIdx ℤ :=
        Ideal.ramificationIdx'_eq_ramificationIdx (Ideal.span {(q : ℤ)}) v.asIdeal
          (by rw [ne_eq, Ideal.span_singleton_eq_bot]; exact Int.natCast_ne_zero.mpr hqp.ne_zero)
      rw [hram, he1] at hem
      exact Nat.cast_injective hem
    have hq_prod : Ideal.span {(q : 𝓞 F)} = ∏ v ∈ Sq, v.asIdeal := by
      rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity hqI_ne,
        finprod_eq_prod_of_mulSupport_subset _ (s := Sq)]
      · refine Finset.prod_congr rfl fun v hv ↦ ?_
        rw [hmult_one v hv, pow_one]
      · intro v hv
        rw [Function.mem_mulSupport] at hv
        rw [Finset.mem_coe, hSq_mem]
        by_contra hndvd
        have hzero : multiplicity v.asIdeal (Ideal.span {(q : 𝓞 F)}) = 0 :=
          (multiplicity_eq_zero (.of_prime_left v.prime hqI_ne)).mpr hndvd
        exact hv (by rw [hzero, pow_zero])
    have hSq_cop : (Sq : Set (HeightOneSpectrum (𝓞 F))).Pairwise
        (Function.onFun IsCoprime fun v : HeightOneSpectrum (𝓞 F) ↦ v.asIdeal) := by
      intro v₁ _ v₂ _ hne
      change IsCoprime v₁.asIdeal v₂.asIdeal
      rw [Ideal.isCoprime_iff_sup_eq]
      exact v₁.isMaximal.coprime_of_ne v₂.isMaximal (fun h ↦ hne (HeightOneSpectrum.ext h))
    have hq_inf : (⨅ v : Sq, v.1.asIdeal) = Ideal.span {(q : 𝓞 F)} := by
      rw [hq_prod, Ideal.prod_eq_iInf_of_pairwise_isCoprime hSq_cop, iInf_subtype]
    let eq_ring : (𝓞 F ⧸ Ideal.span {(q : 𝓞 F)}) ≃+* (∀ v : Sq, 𝓞 F ⧸ v.1.asIdeal) :=
      (Ideal.quotientEquivAlgOfEq ℤ hq_inf.symm).toRingEquiv.trans
        (Ideal.quotientInfRingEquivPiQuotient (fun v : Sq ↦ v.1.asIdeal)
          (fun v₁ v₂ hne ↦ hSq_cop v₁.2 v₂.2 (fun h ↦ hne (Subtype.ext h))))
    have hSq_card : Sq.card ≤ 2 := by
      have hle : Sq.card ≤ Module.finrank ℚ F := by
        have hsub : Sq ⊆ (TauCeti.primesDividing F q (Int.natCast_ne_zero.mpr hqp.ne_zero)).filter
            (fun v ↦ TauCeti.rationalPrimeBelow v = q) := by
          intro v hv
          rw [Finset.mem_filter]
          refine ⟨hv, ?_⟩
          have hdvd := (HeightOneSpectrum.asIdeal_dvd_span_natCast_iff v q).mp ((hSq_mem v).mp hv)
          exact (Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow v) hqp).mp hdvd
        exact (Finset.card_le_card hsub).trans
          (TauCeti.card_filter_rationalPrimeBelow_le_finrank
            (TauCeti.primesDividing F q (Int.natCast_ne_zero.mpr hqp.ne_zero)) q)
      omega
    rw [card_powKer_eq_of_mulEquiv
      ((Units.mapEquiv eq_ring.toMulEquiv).trans MulEquiv.piUnits) p, card_powKer_pi]
    calc (∏ v : Sq, Nat.card (powMonoidHom p : (𝓞 F ⧸ v.1.asIdeal)ˣ →* _).ker)
        ≤ ∏ _v : Sq, p := Finset.prod_le_prod fun v _ ↦ by
          let _ : Field (𝓞 F ⧸ v.1.asIdeal) := Ideal.Quotient.field v.1.asIdeal
          have hfin_res : Finite (𝓞 F ⧸ v.1.asIdeal) := by
            have hpos : 0 < Ideal.absNorm v.1.asIdeal :=
              Nat.pos_of_ne_zero (Ideal.absNorm_eq_zero_iff.not.mpr v.1.ne_bot)
            rw [Ideal.absNorm_eq_natCard] at hpos
            exact Nat.finite_of_card_ne_zero hpos.ne'
          exact card_units_powKer_le_of_field hp.pos
      _ = p ^ Sq.card := by simp
      _ ≤ p ^ 2 := Nat.pow_le_pow_right hp.pos hSq_card
  have hbound_m : Nat.card (powMonoidHom p : (𝓞 F ⧸ Ideal.span {(m : 𝓞 F)})ˣ →* _).ker ≤
      (p ^ 2) ^ m.primeFactors.card := by
    rw [card_powKer_eq_of_mulEquiv
      ((Units.mapEquiv em.toMulEquiv).trans MulEquiv.piUnits) p, card_powKer_pi]
    calc (∏ q : m.primeFactors,
            Nat.card (powMonoidHom p : (𝓞 F ⧸ Ideal.span {(q.1 : 𝓞 F)})ˣ →* _).ker)
        ≤ ∏ _q : m.primeFactors, p ^ 2 :=
          Finset.prod_le_prod fun q _ ↦ hbound_q q
      _ = (p ^ 2) ^ m.primeFactors.card := by simp
  rw [he2_card]
  exact Nat.mul_le_mul hbound_ap hbound_m

end FiniteAbelianTorsion

/-! ### 2. Ray Class Field Subextension Counting and Divisor Bound -/

section RayClassFieldCounting

/-- The number of degree-$p$ subextensions of `rayClassField 𝔪 / F` is at most
`|(RayClassGroup 𝔪)[p]|`. -/
theorem ncard_degree_prime_subextensions_le_rayClassGroup_powKer {F : Type}
    [Field F] [NumberField F] (𝔪 : Modulus F) {p : ℕ} (hp : p.Prime) :
    {E : IntermediateField F (rayClassField 𝔪) | Module.finrank F E = p}.ncard ≤
      Nat.card (powMonoidHom p : RayClassGroup 𝔪 →* RayClassGroup 𝔪).ker := by
  classical
  let G := rayClassField 𝔪 ≃ₐ[F] rayClassField 𝔪
  let eG : RayClassGroup 𝔪 ≃* G := rayClassArtinEquiv 𝔪
  let iso : IntermediateField F (rayClassField 𝔪) ≃ Subgroup G :=
    (IsGalois.intermediateFieldEquivSubgroup (F := F) (E := rayClassField 𝔪)).toEquiv.trans
      OrderDual.ofDual
  let S : Set (IntermediateField F (rayClassField 𝔪)) :=
    {E | Module.finrank F E = p}
  let T : Set (Subgroup G) := {H | H.index = p}
  have hmap_eq : iso '' S = T := by
    ext H
    simp only [Set.mem_image, S, T, Set.mem_ofPred_eq]
    constructor
    · rintro ⟨E, hE, rfl⟩
      have hcard := IntermediateField.finrank_fixedField_eq_card (iso E)
      have h2 : fixedField (iso E) = E := iso.left_inv E
      have hFE : Module.finrank F (fixedField (iso E)) = p :=
        ((IntermediateField.equivOfEq h2).toLinearEquiv.finrank_eq).trans hE
      have htower := Module.finrank_mul_finrank F (fixedField (iso E)) (rayClassField 𝔪)
      have hmul := Subgroup.card_mul_index (iso E)
      rw [IsGalois.card_aut_eq_finrank] at hmul
      rw [hcard, hFE] at htower
      exact Nat.mul_right_cancel Nat.card_pos (by rw [mul_comm, hmul, ← htower, mul_comm])
    · intro hH
      refine ⟨iso.symm H, ?_, iso.apply_symm_apply H⟩
      have hcard : Module.finrank (iso.symm H) (rayClassField 𝔪) = Nat.card H :=
        IntermediateField.finrank_fixedField_eq_card H
      have htower := Module.finrank_mul_finrank F (iso.symm H) (rayClassField 𝔪)
      have hmul := Subgroup.card_mul_index H
      rw [IsGalois.card_aut_eq_finrank] at hmul
      rw [hcard] at htower
      rw [hH] at hmul
      exact Nat.mul_right_cancel Nat.card_pos (by rw [htower, ← hmul, mul_comm])
  have hS_eq : S.ncard = T.ncard := by
    rw [← hmap_eq, Set.ncard_image_of_injective S iso.injective]
  let U : Set (Subgroup (RayClassGroup 𝔪)) := {H | H.index = p}
  have hTU : T.ncard = U.ncard := by
    let f : Subgroup (RayClassGroup 𝔪) ≃ Subgroup G :=
      { toFun := fun H ↦ H.map eG.toMonoidHom
        invFun := fun K ↦ K.comap eG.toMonoidHom
        left_inv := fun H ↦ Subgroup.comap_map_eq_self_of_injective eG.injective H
        right_inv := fun K ↦ Subgroup.map_comap_eq_self_of_surjective eG.surjective K }
    have hf : f '' U = T := by
      ext K
      simp only [Set.mem_image, U, T, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨H, hH, rfl⟩
        rw [← hH]
        exact Subgroup.index_map_equiv H eG
      · intro hK
        refine ⟨f.symm K, ?_, f.apply_symm_apply K⟩
        rw [← hK]
        exact Subgroup.index_comap_of_surjective K eG.surjective
    rw [← hf, Set.ncard_image_of_injective U f.injective]
  rw [hS_eq, hTU]
  exact ncard_subgroup_index_eq_prime_le hp

/-- In a quadratic number field `F`, at most `25` ideals divide `Ideal.span {(p ^ 2 : 𝓞 F)}`. -/
theorem ncard_divisors_span_prime_sq_le {F : Type*} [Field F] [NumberField F]
    (hF : Module.finrank ℚ F = 2) {p : ℕ} (hp : p.Prime) :
    {a : Ideal (𝓞 F) | a ∣ Ideal.span {(p ^ 2 : 𝓞 F)}}.ncard ≤ 25 := by
  classical
  have hp2_ne : (Ideal.span {(p ^ 2 : 𝓞 F)} : Ideal (𝓞 F)) ≠ 0 := by
    rw [Ideal.zero_eq_bot, ne_eq, Ideal.span_singleton_eq_bot]
    exact pow_ne_zero 2 (Nat.cast_ne_zero.mpr hp.ne_zero)
  let Sp : Finset (HeightOneSpectrum (𝓞 F)) :=
    (TauCeti.primesDividing F p (Int.natCast_ne_zero.mpr hp.ne_zero)).filter
      (fun v ↦ TauCeti.rationalPrimeBelow v = p)
  have hSp_card : Sp.card ≤ 2 := by
    have h1 := TauCeti.card_filter_rationalPrimeBelow_le_finrank
      (TauCeti.primesDividing F p (Int.natCast_ne_zero.mpr hp.ne_zero)) p
    dsimp only [Sp]; omega
  have hmult_le4 : ∀ v : HeightOneSpectrum (𝓞 F),
      multiplicity v.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) ≤ 4 := by
    intro v
    have hpow_dvd : v.asIdeal ^ multiplicity v.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) ∣
        Ideal.span {(p ^ 2 : 𝓞 F)} := pow_multiplicity_dvd _ _
    have hnorm_dvd : (Ideal.absNorm v.asIdeal) ^
        multiplicity v.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) ∣ p ^ 4 := by
      have hN := map_dvd Ideal.absNorm hpow_dvd
      have hcast : (p ^ 2 : 𝓞 F) = ((p ^ 2 : ℕ) : 𝓞 F) := by push_cast; rfl
      have hnorm_p2 : Ideal.absNorm (Ideal.span {(p ^ 2 : 𝓞 F)}) = p ^ 4 := by
        rw [hcast, absNorm_span_natCast, hF, ← pow_mul]
      rw [map_pow, hnorm_p2] at hN
      exact hN
    have hle_p4 : (Ideal.absNorm v.asIdeal) ^
        multiplicity v.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) ≤ p ^ 4 :=
      Nat.le_of_dvd (pow_pos hp.pos 4) hnorm_dvd
    by_cases hvp : TauCeti.rationalPrimeBelow v = p
    · have hv_gep : p ≤ Ideal.absNorm v.asIdeal := by
        rw [TauCeti.absNorm_eq_rationalPrimeBelow_pow, hvp]
        have hfpos : 0 < v.asIdeal.inertiaDeg ℤ := Ideal.inertiaDeg_pos (R := ℤ) (q := v.asIdeal)
        exact Nat.le_self_pow hfpos.ne' p
      have hpow_p : p ^ multiplicity v.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) ≤ p ^ 4 :=
        (Nat.pow_le_pow_left hv_gep _).trans hle_p4
      exact (Nat.pow_le_pow_iff_right hp.one_lt).mp hpow_p
    · have hndvd : ¬ v.asIdeal ∣ Ideal.span {(p ^ 2 : 𝓞 F)} := by
        intro hdvd
        have hcast : (p ^ 2 : 𝓞 F) = ((p ^ 2 : ℕ) : 𝓞 F) := by push_cast; rfl
        rw [hcast, HeightOneSpectrum.asIdeal_dvd_span_natCast_iff] at hdvd
        have hq := (TauCeti.prime_rationalPrimeBelow v).dvd_of_dvd_pow hdvd
        exact hvp ((Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow v) hp).mp hq)
      rw [(multiplicity_eq_zero (.of_prime_left v.prime hp2_ne)).mpr hndvd]; exact Nat.zero_le 4
  -- Map each divisor `a ∣ (p ^ 2)` injectively into `Sp → Fin 5`.
  let S := {a : Ideal (𝓞 F) | a ∣ Ideal.span {(p ^ 2 : 𝓞 F)}}
  let f : S → (Sp → Fin 5) := fun a v ↦
    ⟨multiplicity v.1.asIdeal a.1, by
      have ha_ne : a.1 ≠ 0 := fun h0 ↦ hp2_ne (zero_dvd_iff.mp (h0 ▸ a.2))
      have hle : multiplicity v.1.asIdeal a.1 ≤
          multiplicity v.1.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) := by
        have hfin_a : FiniteMultiplicity v.1.asIdeal a.1 := .of_prime_left v.1.prime ha_ne
        have hfin_p : FiniteMultiplicity v.1.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) :=
          .of_prime_left v.1.prime hp2_ne
        have h1 : (multiplicity v.1.asIdeal a.1 : ℕ∞) ≤
            multiplicity v.1.asIdeal (Ideal.span {(p ^ 2 : 𝓞 F)}) := by
          rw [← hfin_a.emultiplicity_eq_multiplicity, ← hfin_p.emultiplicity_eq_multiplicity]
          exact emultiplicity_le_emultiplicity_of_dvd_right a.2
        exact Nat.cast_le.mp h1
      have := hmult_le4 v.1
      omega⟩
  have hf_inj : Function.Injective f := by
    intro a b hab
    have ha_ne : a.1 ≠ 0 := fun h0 ↦ hp2_ne (zero_dvd_iff.mp (h0 ▸ a.2))
    have hb_ne : b.1 ≠ 0 := fun h0 ↦ hp2_ne (zero_dvd_iff.mp (h0 ▸ b.2))
    apply Subtype.ext
    rw [← Ideal.finprod_heightOneSpectrum_pow_multiplicity ha_ne,
      ← Ideal.finprod_heightOneSpectrum_pow_multiplicity hb_ne]
    refine finprod_congr fun v ↦ congrArg (v.asIdeal ^ ·) ?_
    by_cases hv : v ∈ Sp
    · exact congrArg Fin.val (congrFun hab ⟨v, hv⟩)
    · have hndvd_p : ¬ v.asIdeal ∣ Ideal.span {(p ^ 2 : 𝓞 F)} := by
        intro hdvd
        have hcast : (p ^ 2 : 𝓞 F) = ((p ^ 2 : ℕ) : 𝓞 F) := by push_cast; rfl
        rw [hcast, HeightOneSpectrum.asIdeal_dvd_span_natCast_iff] at hdvd
        have hq := (TauCeti.prime_rationalPrimeBelow v).dvd_of_dvd_pow hdvd
        have hvp := (Nat.prime_dvd_prime_iff_eq (TauCeti.prime_rationalPrimeBelow v) hp).mp hq
        apply hv
        rw [Finset.mem_filter, TauCeti.mem_primesDividing]
        exact ⟨by rw [hvp], hvp⟩
      rw [(multiplicity_eq_zero (.of_prime_left v.prime ha_ne)).mpr fun h ↦ hndvd_p (h.trans a.2),
        (multiplicity_eq_zero (.of_prime_left v.prime hb_ne)).mpr fun h ↦ hndvd_p (h.trans b.2)]
  have hS_fin : S.Finite := Set.finite_coe_iff.mp (Finite.of_injective f hf_inj)
  have _ := hS_fin.fintype
  calc S.ncard = Fintype.card S := Set.ncard_eq_toFinset_card S hS_fin |>.trans (by simp)
    _ ≤ Fintype.card (Sp → Fin 5) := Fintype.card_le_of_injective f hf_inj
    _ = 5 ^ Sp.card := by simp
    _ ≤ 5 ^ 2 := Nat.pow_le_pow_right (by norm_num) hSp_card
    _ = 25 := by norm_num

end RayClassFieldCounting

end Papers.arxiv_2309_07204
