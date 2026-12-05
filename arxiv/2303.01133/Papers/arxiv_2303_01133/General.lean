module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Saikat Panja, "Acceptability of classical
   groups in non-zero characteristic", arXiv:2303.01133, https://arxiv.org/abs/2303.01133, DOI:
   https://doi.org/10.1016/j.laa.2023.03.025. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2303_01133.Defs
public import Mathlib.Data.ZMod.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.CharP.Lemmas
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Fintype.Card
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.FieldTheory.Separable
import Mathlib.GroupTheory.SpecificGroups.Cyclic
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# General Results on Acceptable Groups and Shared Matrix Criteria

This module formalizes Section 2 (`gen.tex`) of `arXiv:2303.01133` together with the shared
positive-characteristic field existence lemmas and the unified square-zero nilpotent
unacceptability criterion used across all classical group families.

## Main declarations

- `isAcceptable_prod_iff`: Lemma 2.1 (`lem:product`, `gen.tex:2-4`): `G₁ × G₂` is acceptable iff
  `G₁` and `G₂` are acceptable.
- `isAcceptable_centralizer_of_isOfFinOrder`: repaired Lemma 2.2 (`lem:centralizer`,
  `gen.tex:10-12`): the centralizer of any finite-order element of an acceptable group is
  acceptable.
- `isAcceptable_centralizer_of_finite`: repaired Lemma 2.3 (`lem:abelian-centralizer`,
  `gen.tex:24-26`): the centralizer of any finite subgroup of an acceptable group is acceptable.
- `not_isAcceptable_subgroup_gl_of_sq_zero`: unified unacceptability criterion for matrix
  subgroups containing a conjugate family `I + c • N` with `N ≠ 0`, `N * N = 0`.
- `exists_not_in_primeSubfield_of_isAlgClosed`: in any algebraically closed field `K` of prime
  characteristic `p`, there exists `b : K` such that `1, b` are `𝔽_p`-linearly independent and
  `1 ^ 2 ≠ b ^ 2`.
- `exists_isOfFinOrder_pow_ne_one`: in any algebraically closed field `K` of prime characteristic
  `p`, for every `m > 0` there exists a finite-order unit `λ : Kˣ` with `λ ^ m ≠ 1`.

## Source correspondence

- `gen.tex:2-9` (`lem:product`): `isAcceptable_prod_iff`.
- `gen.tex:10-23` (`lem:centralizer`): `isAcceptable_centralizer_of_isOfFinOrder`.
- `gen.tex:24-37` (`lem:abelian-centralizer`): `isAcceptable_centralizer_of_finite`.

## Formalization notes

The literal statements of `lem:centralizer` (`gen.tex:10-12`) and `lem:abelian-centralizer`
(`gen.tex:24-26`) omit finiteness hypotheses (`IsOfFinOrder a` / `Finite A`) needed for the
proof's product groups `H × ⟨a⟩` and `H × A` to be finite. Both literal statements are disproved
in `Papers.arxiv_2303_01133.CentralizerCounterexample`; see `Papers/arxiv-2303.01133/README.md`.
-/

public section

namespace Papers.arxiv_2303_01133

universe u v

section GeneralLemmas

/-- **Lemma 2.1** (`lem:product`, `gen.tex:2-4`, citing Proposition 1.1 of Larsen 1994):
a direct product `G₁ × G₂` is acceptable if and only if both `G₁` and `G₂` are acceptable. -/
theorem isAcceptable_prod_iff {G₁ : Type u} {G₂ : Type v} [Group G₁] [Group G₂] :
    IsAcceptable (G₁ × G₂) ↔ IsAcceptable G₁ ∧ IsAcceptable G₂ := by
  constructor
  · intro hprod
    constructor
    · rw [isAcceptable_def]
      intro H _ _ φ₁ φ₂ hec
      let ι₁ : G₁ →* G₁ × G₂ := MonoidHom.inl G₁ G₂
      have hec' : IsElementConjugate (ι₁.comp φ₁) (ι₁.comp φ₂) := hec.map_comp ι₁
      obtain ⟨⟨g₁, g₂⟩, hg⟩ :=
        (isGloballyConjugate_iff _ _).mp (hprod.isGloballyConjugate_of_finite hec')
      rw [isGloballyConjugate_iff]
      refine ⟨g₁, fun h ↦ ?_⟩
      have hh := congrArg Prod.fst (hg h)
      simpa [ι₁] using hh
    · rw [isAcceptable_def]
      intro H _ _ φ₁ φ₂ hec
      let ι₂ : G₂ →* G₁ × G₂ := MonoidHom.inr G₁ G₂
      have hec' : IsElementConjugate (ι₂.comp φ₁) (ι₂.comp φ₂) := hec.map_comp ι₂
      obtain ⟨⟨g₁, g₂⟩, hg⟩ :=
        (isGloballyConjugate_iff _ _).mp (hprod.isGloballyConjugate_of_finite hec')
      rw [isGloballyConjugate_iff]
      refine ⟨g₂, fun h ↦ ?_⟩
      have hh := congrArg Prod.snd (hg h)
      simpa [ι₂] using hh
  · rintro ⟨h₁, h₂⟩
    rw [isAcceptable_def]
    intro H _ _ φ₁ φ₂ hec
    have hec₁ : IsElementConjugate ((MonoidHom.fst G₁ G₂).comp φ₁)
        ((MonoidHom.fst G₁ G₂).comp φ₂) := hec.map_comp (MonoidHom.fst G₁ G₂)
    have hec₂ : IsElementConjugate ((MonoidHom.snd G₁ G₂).comp φ₁)
        ((MonoidHom.snd G₁ G₂).comp φ₂) := hec.map_comp (MonoidHom.snd G₁ G₂)
    obtain ⟨g₁, hg₁⟩ :=
      (isGloballyConjugate_iff _ _).mp (h₁.isGloballyConjugate_of_finite hec₁)
    obtain ⟨g₂, hg₂⟩ :=
      (isGloballyConjugate_iff _ _).mp (h₂.isGloballyConjugate_of_finite hec₂)
    rw [isGloballyConjugate_iff]
    refine ⟨(g₁, g₂), fun h ↦ ?_⟩
    exact Prod.ext (hg₁ h) (hg₂ h)

/-- **Repaired Lemma 2.3** (`lem:abelian-centralizer`, `gen.tex:24-26`):
if `G` is acceptable and `A ≤ G` is a finite subgroup (not necessarily abelian), then the
centralizer `Subgroup.centralizer (A : Set G)` is acceptable. See `README.md` and
`CentralizerCounterexample.lean` for the disproof without finiteness of `A`. -/
theorem isAcceptable_centralizer_of_finite {G : Type u} [Group G]
    (hG : IsAcceptable G) (A : Subgroup G) [Finite A] :
    IsAcceptable (Subgroup.centralizer (A : Set G)) := by
  rw [isAcceptable_def]
  intro H _ _ φ₁ φ₂ hec
  let mkExt : (H →* Subgroup.centralizer (A : Set G)) → (H × A →* G) := fun φ ↦
    { toFun := fun p ↦ (φ p.1 : G) * (p.2 : G)
      map_one' := by simp
      map_mul' := fun p q ↦ by
        simp only [Prod.fst_mul, Prod.snd_mul, map_mul, Subgroup.coe_mul]
        have hcomm : (p.2 : G) * (φ q.1 : G) = (φ q.1 : G) * (p.2 : G) :=
          (φ q.1).2 (p.2 : G) p.2.2
        calc
          (φ p.1 : G) * (φ q.1 : G) * ((p.2 : G) * (q.2 : G)) =
              (φ p.1 : G) * ((φ q.1 : G) * (p.2 : G)) * (q.2 : G) := by group
          _ = (φ p.1 : G) * ((p.2 : G) * (φ q.1 : G)) * (q.2 : G) := by rw [← hcomm]
          _ = (φ p.1 : G) * (p.2 : G) * ((φ q.1 : G) * (q.2 : G)) := by group }
  have hec' : IsElementConjugate (mkExt φ₁) (mkExt φ₂) := by
    rw [isElementConjugate_iff] at hec ⊢
    intro ⟨h, a⟩
    obtain ⟨c, hc⟩ := hec h
    refine ⟨(c : G), ?_⟩
    have hc_val : (c : G) * (φ₁ h : G) * (c : G)⁻¹ = (φ₂ h : G) := by
      have := congrArg (fun x : Subgroup.centralizer (A : Set G) ↦ (x : G)) hc
      simpa using this
    have hc_comm : (c : G) * (a : G) * (c : G)⁻¹ = (a : G) := by
      have hca : (a : G) * (c : G) = (c : G) * (a : G) := c.2 (a : G) a.2
      rw [← hca, mul_inv_cancel_right]
    change (c : G) * ((φ₁ h : G) * (a : G)) * (c : G)⁻¹ = (φ₂ h : G) * (a : G)
    calc
      (c : G) * ((φ₁ h : G) * (a : G)) * (c : G)⁻¹ =
          ((c : G) * (φ₁ h : G) * (c : G)⁻¹) * ((c : G) * (a : G) * (c : G)⁻¹) := by group
      _ = (φ₂ h : G) * (a : G) := by rw [hc_val, hc_comm]
  obtain ⟨g, hg⟩ :=
    (isGloballyConjugate_iff _ _).mp (hG.isGloballyConjugate_of_finite hec')
  have hg_mem : g ∈ Subgroup.centralizer (A : Set G) := by
    intro a ha
    have h1 := hg (1, ⟨a, ha⟩)
    change g * ((φ₁ 1 : G) * a) * g⁻¹ = (φ₂ 1 : G) * a at h1
    simp only [map_one, OneMemClass.coe_one, one_mul] at h1
    have h2 := congrArg (· * g) h1
    simpa [mul_assoc] using h2.symm
  rw [isGloballyConjugate_iff]
  refine ⟨⟨g, hg_mem⟩, fun h ↦ ?_⟩
  apply Subtype.ext
  have hh := hg (h, 1)
  simpa [mkExt] using hh

/-- **Repaired Lemma 2.2** (`lem:centralizer`, `gen.tex:10-12`):
if `G` is acceptable and `a ∈ G` has finite order, then `Subgroup.centralizer {a}` is acceptable.
See `README.md` and `CentralizerCounterexample.lean` for the disproof when `a` has infinite
order. -/
theorem isAcceptable_centralizer_of_isOfFinOrder {G : Type u} [Group G]
    (hG : IsAcceptable G) {a : G} (ha : IsOfFinOrder a) :
    IsAcceptable (Subgroup.centralizer ({a} : Set G)) := by
  obtain ⟨n, hn, hpow⟩ := isOfFinOrder_iff_pow_eq_one.mp ha
  have _ : Finite (Subgroup.zpowers a) := by
    refine Finite.of_surjective
      (fun i : Fin n ↦ (⟨a ^ i.1, ⟨(i.1 : ℤ), zpow_natCast a i.1⟩⟩ : Subgroup.zpowers a)) ?_
    rintro ⟨x, ⟨k, rfl⟩⟩
    have hnZ : (n : ℤ) ≠ 0 := by omega
    have hrem_nn : 0 ≤ k % (n : ℤ) := Int.emod_nonneg k hnZ
    have hrem_lt : k % (n : ℤ) < (n : ℤ) := Int.emod_lt_of_pos k (by omega)
    refine ⟨⟨(k % (n : ℤ)).toNat, by omega⟩, ?_⟩
    apply Subtype.ext
    change a ^ (k % (n : ℤ)).toNat = a ^ k
    have hk : k = (n : ℤ) * (k / (n : ℤ)) + k % (n : ℤ) := (Int.mul_ediv_add_emod k n).symm
    conv_rhs => rw [hk]
    rw [zpow_add, zpow_mul, zpow_natCast, hpow, one_zpow, one_mul, ← zpow_natCast,
      Int.toNat_of_nonneg hrem_nn]
  have hcent_eq : Subgroup.centralizer ({a} : Set G) =
      Subgroup.centralizer (Subgroup.zpowers a : Set G) := by
    ext g
    simp only [Subgroup.mem_centralizer_iff, Set.mem_singleton_iff, SetLike.mem_coe,
      Subgroup.mem_zpowers_iff]
    constructor
    · rintro h _ ⟨k, rfl⟩
      have hcomm : Commute a g := h a rfl
      exact hcomm.zpow_left k
    · rintro h x rfl
      exact h x ⟨1, zpow_one x⟩
  rw [hcent_eq]
  exact isAcceptable_centralizer_of_finite hG (Subgroup.zpowers a)

end GeneralLemmas

section NilpotentCriterion

/-- Unified unacceptability criterion in characteristic `p > 0`: if `G ≤ GL ι K` contains a
family of matrices `1 + c • N` (`N ≠ 0`, `N * N = 0`) for all `c` in the `𝔽_p`-span of `a, b`
(with `a, b` `𝔽_p`-linearly independent and `a ^ 2 ≠ b ^ 2`), and any two nonzero elements of
this family are conjugate in `G`, then `G` is not acceptable. -/
theorem not_isAcceptable_subgroup_gl_of_sq_zero
    {ι : Type*} [Fintype ι] [DecidableEq ι] {K : Type u} [Field K]
    {p : ℕ} [Fact p.Prime] [CharP K p]
    (G : Subgroup (GL ι K))
    (N : Matrix ι ι K) (hN0 : N ≠ 0) (hN2 : N * N = 0)
    (a b : K)
    (hlin : ∀ x y : ZMod p,
      ZMod.castHom (dvd_refl p) K x * a + ZMod.castHom (dvd_refl p) K y * b = 0 →
        x = 0 ∧ y = 0)
    (hsq : a ^ 2 ≠ b ^ 2)
    (hmem : ∀ c : K,
      (∃ x y : ZMod p, c = ZMod.castHom (dvd_refl p) K x * a + ZMod.castHom (dvd_refl p) K y * b) →
      ∃ g : G, ((g : GL ι K) : Matrix ι ι K) = 1 + c • N)
    (hconj : ∀ c₁ c₂ : K,
      (∃ x y : ZMod p,
        c₁ = ZMod.castHom (dvd_refl p) K x * a + ZMod.castHom (dvd_refl p) K y * b) →
      (∃ x y : ZMod p,
        c₂ = ZMod.castHom (dvd_refl p) K x * a + ZMod.castHom (dvd_refl p) K y * b) →
      c₁ ≠ 0 → c₂ ≠ 0 →
      ∀ g₁ g₂ : G, ((g₁ : GL ι K) : Matrix ι ι K) = 1 + c₁ • N →
        ((g₂ : GL ι K) : Matrix ι ι K) = 1 + c₂ • N →
        IsConj g₁ g₂) :
    ¬ IsAcceptable G := by
  classical
  let f : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hmul_mat : ∀ c d : K, (1 + c • N) * (1 + d • N) = 1 + (c + d) • N := by
    intro c d
    simp only [mul_add, add_mul, Matrix.one_mul, Matrix.mul_one, Matrix.smul_mul,
      Matrix.mul_smul, hN2, smul_zero, add_zero, add_smul, add_assoc]
  have hval_inj : Function.Injective (fun g : G ↦ ((g : GL ι K) : Matrix ι ι K)) :=
    Units.val_injective.comp Subtype.val_injective
  let mkPair : ZMod p → ZMod p → G :=
    fun x y ↦ (hmem (f x * a + f y * b) ⟨x, y, rfl⟩).choose
  have hmkPair : ∀ x y : ZMod p,
      ((mkPair x y : GL ι K) : Matrix ι ι K) = 1 + (f x * a + f y * b) • N :=
    fun x y ↦ (hmem (f x * a + f y * b) ⟨x, y, rfl⟩).choose_spec
  let H := Multiplicative (ZMod p × ZMod p)
  let φ₁ : H →* G :=
    { toFun := fun v ↦ mkPair (Multiplicative.toAdd v).1 (Multiplicative.toAdd v).2
      map_one' := by
        apply hval_inj
        dsimp only
        rw [hmkPair]
        simp
      map_mul' := fun v w ↦ by
        apply hval_inj
        dsimp only
        simp only [Subgroup.coe_mul, Units.val_mul, hmkPair]
        rw [hmul_mat]
        have hadd : Multiplicative.toAdd (v * w) =
            Multiplicative.toAdd v + Multiplicative.toAdd w := toAdd_mul v w
        rw [hadd, Prod.fst_add, Prod.snd_add, map_add, map_add]
        congr 2
        ring }
  let φ₂ : H →* G :=
    { toFun := fun v ↦ mkPair (Multiplicative.toAdd v).2 (Multiplicative.toAdd v).1
      map_one' := by
        apply hval_inj
        dsimp only
        rw [hmkPair]
        simp
      map_mul' := fun v w ↦ by
        apply hval_inj
        dsimp only
        simp only [Subgroup.coe_mul, Units.val_mul, hmkPair]
        rw [hmul_mat]
        have hadd : Multiplicative.toAdd (v * w) =
            Multiplicative.toAdd v + Multiplicative.toAdd w := toAdd_mul v w
        rw [hadd, Prod.fst_add, Prod.snd_add, map_add, map_add]
        congr 2
        ring }
  intro hacc
  have hec : IsElementConjugate φ₁ φ₂ := by
    rw [isElementConjugate_def]
    intro v
    set xy := Multiplicative.toAdd v
    by_cases hxy : xy = (0, 0)
    · have hv1 : v = 1 := by
        apply Multiplicative.toAdd.injective
        exact hxy
      rw [hv1, map_one, map_one]
      exact IsConj.refl 1
    · have h1 : f xy.1 * a + f xy.2 * b ≠ 0 := by
        intro hz
        obtain ⟨hx, hy⟩ := hlin xy.1 xy.2 hz
        exact hxy (Prod.ext hx hy)
      have h2 : f xy.2 * a + f xy.1 * b ≠ 0 := by
        intro hz
        obtain ⟨hy, hx⟩ := hlin xy.2 xy.1 hz
        exact hxy (Prod.ext hx hy)
      exact hconj _ _ ⟨xy.1, xy.2, rfl⟩ ⟨xy.2, xy.1, rfl⟩ h1 h2 (φ₁ v) (φ₂ v)
        (hmkPair xy.1 xy.2) (hmkPair xy.2 xy.1)
  obtain ⟨P, hP⟩ := (isGloballyConjugate_iff _ _).mp (hacc.isGloballyConjugate_of_finite hec)
  have h10 := hP (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p)))
  have h01 := hP (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p)))
  have heq1 : ((P : GL ι K) : Matrix ι ι K) * (1 + a • N) =
      (1 + b • N) * ((P : GL ι K) : Matrix ι ι K) := by
    have hmulG : P * φ₁ (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) =
        φ₂ (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) * P := by
      simpa only [inv_mul_cancel_right] using congrArg (· * P) h10
    have hmul := congrArg (fun g : G ↦ ((g : GL ι K) : Matrix ι ι K)) hmulG
    simp only [Subgroup.coe_mul, Units.val_mul] at hmul
    have hφ1 : ((φ₁ (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) : GL ι K) :
        Matrix ι ι K) = 1 + a • N := by
      change ((mkPair 1 0 : GL ι K) : Matrix ι ι K) = 1 + a • N
      rw [hmkPair]
      simp
    have hφ2 : ((φ₂ (Multiplicative.ofAdd ((1 : ZMod p), (0 : ZMod p))) : GL ι K) :
        Matrix ι ι K) = 1 + b • N := by
      change ((mkPair 0 1 : GL ι K) : Matrix ι ι K) = 1 + b • N
      rw [hmkPair]
      simp
    rw [hφ1, hφ2] at hmul
    exact hmul
  have heq2 : ((P : GL ι K) : Matrix ι ι K) * (1 + b • N) =
      (1 + a • N) * ((P : GL ι K) : Matrix ι ι K) := by
    have hmulG : P * φ₁ (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) =
        φ₂ (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) * P := by
      simpa only [inv_mul_cancel_right] using congrArg (· * P) h01
    have hmul := congrArg (fun g : G ↦ ((g : GL ι K) : Matrix ι ι K)) hmulG
    simp only [Subgroup.coe_mul, Units.val_mul] at hmul
    have hφ1 : ((φ₁ (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) : GL ι K) :
        Matrix ι ι K) = 1 + b • N := by
      change ((mkPair 0 1 : GL ι K) : Matrix ι ι K) = 1 + b • N
      rw [hmkPair]
      simp
    have hφ2 : ((φ₂ (Multiplicative.ofAdd ((0 : ZMod p), (1 : ZMod p))) : GL ι K) :
        Matrix ι ι K) = 1 + a • N := by
      change ((mkPair 1 0 : GL ι K) : Matrix ι ι K) = 1 + a • N
      rw [hmkPair]
      simp
    rw [hφ1, hφ2] at hmul
    exact hmul
  set M : Matrix ι ι K := ((P : GL ι K) : Matrix ι ι K)
  have hPN1 : a • (M * N) = b • (N * M) := by
    have h := heq1
    simp only [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul] at h
    exact add_left_cancel h
  have hPN2 : b • (M * N) = a • (N * M) := by
    have h := heq2
    simp only [mul_add, add_mul, Matrix.mul_one, Matrix.one_mul, Matrix.mul_smul,
      Matrix.smul_mul] at h
    exact add_left_cancel h
  have hdiff : (a ^ 2 - b ^ 2) • (M * N) = 0 := by
    rw [sub_smul, sq, sq, mul_smul, hPN1, smul_comm, ← hPN2, ← mul_smul, sub_self]
  have hMN : M * N = 0 := (smul_eq_zero.mp hdiff).resolve_left (sub_ne_zero.mpr hsq)
  have hNzero : N = 0 := by
    have hinv : ((P⁻¹ : G) : GL ι K).1 * M = 1 := by
      change (((P⁻¹ : G) : GL ι K) * (P : GL ι K) : Matrix ι ι K) = 1
      simp
    calc
      N = 1 * N := (Matrix.one_mul N).symm
      _ = (((P⁻¹ : G) : GL ι K).1 * M) * N := by rw [hinv]
      _ = ((P⁻¹ : G) : GL ι K).1 * (M * N) := Matrix.mul_assoc _ _ _
      _ = 0 := by rw [hMN, Matrix.mul_zero]
  exact hN0 hNzero

end NilpotentCriterion

section PositiveCharFieldHelpers

open Polynomial

/-- In any algebraically closed field `K` of prime characteristic `p`, there exists an element
`b : K` outside the prime subfield `𝔽_p`; consequently `1` and `b` are `𝔽_p`-linearly independent
and `1 ^ 2 ≠ b ^ 2`. -/
theorem exists_not_in_primeSubfield_of_isAlgClosed
    (K : Type u) [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p] :
    ∃ b : K,
      (∀ x y : ZMod p,
        ZMod.castHom (dvd_refl p) K x * 1 + ZMod.castHom (dvd_refl p) K y * b = 0 →
          x = 0 ∧ y = 0) ∧
      (1 : K) ^ 2 ≠ b ^ 2 := by
  let f : ZMod p →+* K := ZMod.castHom (dvd_refl p) K
  have hfin : (Set.range f).Finite := Set.finite_range f
  have hinf : (Set.univ : Set K).Infinite := Set.infinite_univ
  obtain ⟨b, -, hb⟩ := (hinf.sdiff hfin).nonempty
  have hb' : ∀ z : ZMod p, f z ≠ b := fun z hz ↦ hb ⟨z, hz⟩
  refine ⟨b, ?_, ?_⟩
  · intro x y hxy
    by_cases hy : y = 0
    · subst hy
      simp only [map_zero, zero_mul, add_zero, mul_one] at hxy
      exact ⟨f.injective (by simpa [f] using hxy), rfl⟩
    · exfalso
      have hyK : f y ≠ 0 := fun hz ↦ hy (f.injective (by simpa using hz))
      have hbf : f (-x * y⁻¹) = b := by
        simp only [map_mul, map_neg, map_inv₀]
        have hxy' : f x + f y * b = 0 := by simpa [f] using hxy
        have h1 : f y * b = -f x := eq_neg_of_add_eq_zero_right hxy'
        rw [← h1]
        field_simp [hyK]
      exact hb' (-x * y⁻¹) hbf
  · intro hsq
    have h1 : b = 1 ∨ b = -1 := sq_eq_one_iff.mp (by simpa using hsq.symm)
    rcases h1 with rfl | rfl
    · exact hb' 1 (map_one f)
    · exact hb' (-1) (by simp)

/-- In any algebraically closed field `K` of prime characteristic `p`, for every `m > 0` there
exists a finite-order unit `λ : Kˣ` with `λ ^ m ≠ 1`. -/
theorem exists_isOfFinOrder_pow_ne_one
    (K : Type u) [Field K] [IsAlgClosed K] {p : ℕ} [Fact p.Prime] [CharP K p]
    {m : ℕ} (hm : 0 < m) :
    ∃ u : Kˣ, IsOfFinOrder u ∧ u ^ m ≠ 1 := by
  classical
  have hp : 2 ≤ p := (Fact.out : p.Prime).two_le
  set k : ℕ := m + 1
  set N : ℕ := p ^ k
  have hN_gt : m + 1 < N := by
    have h2 : m + 1 < 2 ^ (m + 1) := Nat.lt_two_pow_self
    exact lt_of_lt_of_le h2 (Nat.pow_le_pow_left hp k)
  let F : K[X] := X ^ N - X
  have hF_deg : F.natDegree = N := by
    have hlt : (X : K[X]).natDegree < (X ^ N : K[X]).natDegree := by
      simp only [natDegree_X, natDegree_X_pow]
      omega
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hF_ne : F ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hF_deg
    omega
  have hF_deriv : derivative F = -1 := by
    have hpK : (N : K) = 0 := by
      have hdiv : p ∣ N := dvd_pow_self p (by omega : k ≠ 0)
      exact (CharP.cast_eq_zero_iff K p N).mpr hdiv
    simp [F, derivative_sub, derivative_X_pow, derivative_X, hpK]
  have hF_sep : F.Separable := by
    rw [Separable, hF_deriv]
    exact isCoprime_one_right.neg_right
  have hF_card : F.roots.card = N := by
    have hsplit : F.Splits := IsAlgClosed.splits F
    rw [hsplit.natDegree_eq_card_roots.symm, hF_deg]
  have hF_nodup : F.roots.Nodup := nodup_roots hF_sep
  let S : Finset K := F.roots.toFinset
  have hS_card : S.card = N := by
    rw [Multiset.toFinset_card_of_nodup hF_nodup, hF_card]
  let G : K[X] := X ^ m - 1
  have hG_deg : G.natDegree = m := by
    have hlt : (1 : K[X]).natDegree < (X ^ m : K[X]).natDegree := by
      simp only [natDegree_one, natDegree_X_pow]
      exact hm
    rw [natDegree_sub_eq_left_of_natDegree_lt hlt, natDegree_X_pow]
  have hG_ne : G ≠ 0 := by
    intro h0
    rw [h0, natDegree_zero] at hG_deg
    omega
  let T : Finset K := insert 0 G.roots.toFinset
  have hT_card : T.card ≤ m + 1 := by
    calc
      T.card ≤ G.roots.toFinset.card + 1 := Finset.card_insert_le _ _
      _ ≤ G.roots.card + 1 := Nat.add_le_add_right (Multiset.toFinset_card_le _) 1
      _ ≤ G.natDegree + 1 := Nat.add_le_add_right (card_roots' G) 1
      _ = m + 1 := by rw [hG_deg]
  have hdiff : (S \ T).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hempty
    have hsub : S ⊆ T := Finset.sdiff_eq_empty_iff_subset.mp hempty
    have hle : S.card ≤ T.card := Finset.card_le_card hsub
    omega
  obtain ⟨r, hr⟩ := hdiff
  rw [Finset.mem_sdiff] at hr
  have hrS : r ∈ F.roots := Multiset.mem_toFinset.mp hr.1
  have hr0 : r ≠ 0 := fun h ↦ hr.2 (Finset.mem_insert_self 0 _ |> fun h0 ↦ h ▸ h0)
  have hrG : r ∉ G.roots := fun h ↦
    hr.2 (Finset.mem_insert_of_mem (Multiset.mem_toFinset.mpr h))
  have hrF : r ^ N - r = 0 := by
    simpa [F, IsRoot] using (mem_roots hF_ne).mp hrS
  have hr_pow : r ^ (N - 1) = 1 := by
    have h1 : r * r ^ (N - 1) = r := by
      rw [← pow_succ', Nat.sub_add_cancel (by omega : 1 ≤ N)]
      exact sub_eq_zero.mp hrF
    exact mul_left_cancel₀ hr0 (by simpa using h1)
  refine ⟨Units.mk0 r hr0, ?_, ?_⟩
  · rw [isOfFinOrder_iff_pow_eq_one]
    refine ⟨N - 1, by omega, ?_⟩
    ext
    simpa using hr_pow
  · intro hpow
    have hval : r ^ m = 1 := by
      have := congrArg Units.val hpow
      simpa using this
    have hroot : G.IsRoot r := by
      simp [G, IsRoot, hval]
    exact hrG ((mem_roots hG_ne).mpr hroot)

end PositiveCharFieldHelpers

end Papers.arxiv_2303_01133
