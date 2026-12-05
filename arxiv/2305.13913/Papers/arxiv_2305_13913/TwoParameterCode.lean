module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yun Li, Hongwei Liu, Sihem Mesnager,
   "Constructions of Constant Dimension Subspace Codes", arXiv:2305.13913 (v1),
   https://arxiv.org/abs/2305.13913. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_13913.SidonSpace
public import Papers.arxiv_2305_13913.FieldTowerBasis

import TauCeti.FieldTheory.Finite.FrobeniusFixed

/-!
# Two-Parameter and One-Parameter Sidon Subspace Codes

This module formalizes Conjecture 2.4, Lemma 3.1,
Lemma 3.3, Theorem 3.4, and Example 3.5 of Li, Liu, and
Mesnager (`arXiv:2305.13913v1`), building directly on `SidonSpace` and `FieldTowerBasis`:

1. **Single-orbit Sidon conjecture**:
   `SingleOrbitSidonConjecture q k n` asserts the existence of a cyclic single-orbit subspace
   code in $\mathbb{F}_{q^n}$ of dimension $k$, cardinality $(q^n - 1)/(q - 1)$, and minimum
   subspace distance $2k - 2$.
2. **Two-parameter Sidon family**:
   `twoParamSubspace E γ τ δ l` and the cyclic code `twoParamCode E γ T e` of cardinality
   $e(q^k - 1)(q^n - 1)$ and minimum distance $2k - 2$, together with
   `singleOrbitSidonConjecture_of_dvd` establishing Conjecture 2.4 whenever $k \mid n$ with
   $k \ge 2$ and $n / k > 2$.
3. **One-parameter Sidon family**:
   `oneParamSubspace E γ η l` and the cyclic code `oneParamCode E γ T e` of cardinality
   $e(q^n - 1)$ and minimum distance $2k - 2$.
4. **Combined three-family construction and Example 3.5**:
   `theorem3_4` combines `twoParamCode`, `oneParamCode`, and `cyclicOrbit F K E.toSubmodule` into
   a cyclic constant-dimension-$k$ code of minimum distance $2k - 2$ and cardinality
   $e q^k (q^n - 1) + (q^n - 1)/(q^k - 1)$, yielding `theorem3_4_le_maxCodeCard` and the concrete
   lower bound `example3_5` for $q = 4, k = 5, n = 15$.
-/

@[expose] public section

namespace Papers.arxiv_2305_13913

open scoped IntermediateField Polynomial

section Conjecture2_4

/-- **Conjecture 2.4**: for prime power $q$ and positive integers $k, n$ with
$n > 2k$, there exists a cyclic single-orbit subspace code $\mathrm{orb}(U)$ in $\mathbb{F}_{q^n}$
of constant dimension $k$, cardinality $\frac{q^n - 1}{q - 1}$, and minimum subspace distance
$2k - 2$. -/
def SingleOrbitSidonConjecture (q k n : ℕ) : Prop :=
  ∀ (F K : Type) [Field F] [Finite F] [Field K] [Finite K] [Algebra F K],
    Nat.card F = q → Module.finrank F K = n →
      ∃ U : Submodule F K,
        Module.finrank F U = k ∧
        (cyclicOrbit F K U).ncard = (q ^ n - 1) / (q - 1) ∧
        HasMinSubspaceDist (2 * k - 2) (cyclicOrbit F K U)

/-- Definitional unfolding of `SingleOrbitSidonConjecture`. -/
@[simp]
lemma singleOrbitSidonConjecture_def (q k n : ℕ) :
    SingleOrbitSidonConjecture q k n ↔
      ∀ (F K : Type) [Field F] [Finite F] [Field K] [Finite K] [Algebra F K],
        Nat.card F = q → Module.finrank F K = n →
          ∃ U : Submodule F K,
            Module.finrank F U = k ∧
            (cyclicOrbit F K U).ncard = (q ^ n - 1) / (q - 1) ∧
            HasMinSubspaceDist (2 * k - 2) (cyclicOrbit F K U) :=
  Iff.rfl

end Conjecture2_4

section FrobeniusHelpers

private lemma pow_natCard_add {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    (u v : E) : (u + v) ^ Nat.card F = u ^ Nat.card F + v ^ Nat.card F := by
  have _ : Fintype F := Fintype.ofFinite F
  obtain ⟨p, hp⟩ := CharP.exists F
  obtain ⟨m, hp_prime, hm⟩ := FiniteField.card F p
  have _ : Fact p.Prime := ⟨hp_prime⟩
  have _ : CharP E p := (RingHom.charP_iff (algebraMap F E) (algebraMap F E).injective p).mp hp
  rw [Nat.card_eq_fintype_card, hm]
  exact add_pow_char_pow u v p m

private lemma pow_natCard_smul {F E : Type*} [Field F] [Finite F] [Field E] [Algebra F E]
    (a : F) (u : E) : (a • u) ^ Nat.card F = a • u ^ Nat.card F := by
  rw [Algebra.smul_def, mul_pow,
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap _).mpr ⟨a, rfl⟩,
    ← Algebra.smul_def]

private lemma algebraMap_sub_smul {F E K : Type*} [Field F] [Field E] [Field K]
    [Algebra F E] [Algebra E K] [Algebra F K] [IsScalarTower F E K] (a : F) (y : E) :
    algebraMap E K (a • y) = a • algebraMap E K y := by
  rw [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply F E K, Algebra.smul_def]

private lemma span_eq_of_units_smul {F K : Type*} [Field F] [Field K] [Algebra F K]
    {a c : K} (ha0 : a ≠ 0) (lam : Fˣ) (h : (lam : F) • c = a) :
    Submodule.span F {a} = Submodule.span F {c} :=
  ((span_singleton_eq_iff_exists_units_smul (F := F) ha0).mpr ⟨lam, h⟩).symm

private lemma exists_units_smul_of_pow_natCard_eq {F E : Type*} [Field F] [Finite F]
    [Field E] [Algebra F E] {x y : E} (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hpow : (x / y) ^ Nat.card F = x / y) :
    ∃ lam : Fˣ, x = algebraMap F E lam * y := by
  obtain ⟨lam, hlam⟩ :=
    (TauCeti.FiniteField.pow_natCard_eq_self_iff_mem_range_algebraMap (x / y)).mp hpow
  have hlam0 : lam ≠ 0 := by
    rintro rfl
    rw [map_zero] at hlam
    rcases div_eq_zero_iff.mp hlam.symm with h | h
    · exact hx0 h
    · exact hy0 h
  refine ⟨Units.mk0 lam hlam0, ?_⟩
  rw [Units.val_mk0, hlam, div_mul_cancel₀ _ hy0]

private lemma eq_units_mul_of_mul_eq {F E : Type*} [Field F] [Field E] [Algebra F E]
    {u u' v v' : E} (hu'0 : u' ≠ 0) (huv : u * v = u' * v')
    {lam : Fˣ} (hlam : u = algebraMap F E lam * u') :
    v' = algebraMap F E lam * v := by
  apply mul_left_cancel₀ hu'0
  calc u' * v' = u * v := huv.symm
    _ = (algebraMap F E lam * u') * v := by rw [hlam]
    _ = u' * (algebraMap F E lam * v) := by ring

private lemma pow_natCard_div_eq_of_mul_eq {F E : Type*} [Field E]
    {u u' v v' : E} (hu'0 : u' ≠ 0) (hv0 : v ≠ 0)
    (huv : u * v = u' * v') (hquv : u ^ Nat.card F * v = u' ^ Nat.card F * v') :
    (u / u') ^ Nat.card F = u / u' := by
  calc (u / u') ^ Nat.card F
      = u ^ Nat.card F / u' ^ Nat.card F := div_pow _ _ _
    _ = (u ^ Nat.card F * v) / (u' ^ Nat.card F * v) := (mul_div_mul_right _ _ hv0).symm
    _ = (u' ^ Nat.card F * v') / (u' ^ Nat.card F * v) := by rw [hquv]
    _ = v' / v := mul_div_mul_left _ _ (pow_ne_zero _ hu'0)
    _ = u / u' := by
        rw [div_eq_div_iff hv0 hu'0]
        linear_combination -huv

private lemma pow_natCard_div_eq_of_pow_sub_one_eq {F E : Type*} [Field F] [Finite F]
    [Field E] {u u' : E} (hu'0 : u' ≠ 0)
    (hsub : u ^ (Nat.card F - 1) = u' ^ (Nat.card F - 1)) :
    (u / u') ^ Nat.card F = u / u' := by
  have hq1 : 1 ≤ Nat.card F := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
  have hqu : u ^ Nat.card F = u ^ (Nat.card F - 1) * u := by
    rw [← pow_succ, Nat.sub_add_cancel hq1]
  have hqu' : u' ^ Nat.card F = u' ^ (Nat.card F - 1) * u' := by
    rw [← pow_succ, Nat.sub_add_cancel hq1]
  rw [div_pow, div_eq_div_iff (pow_ne_zero _ hu'0) hu'0, hqu, hqu', hsub]
  ring

private lemma eq_or_eq_of_add_eq_of_mul_eq {E : Type*} [Field E] {X Y X' Y' : E}
    (hsum : X + Y = X' + Y') (hmul : X * Y = X' * Y') :
    X = X' ∨ X = Y' := by
  have hfac : (X - X') * (X - Y') = 0 := by
    have hsub : Y = X' + Y' - X := eq_sub_of_add_eq' hsum
    rw [hsub] at hmul
    linear_combination -hmul
  exact (mul_eq_zero.mp hfac).imp sub_eq_zero.mp sub_eq_zero.mp

private lemma exists_subfield_tower_basis (F K : Type*) [Field F] [Finite F]
    [Field K] [Finite K] [Algebra F K] {k r : ℕ} (hk : 1 ≤ k)
    (hrk : Module.finrank F K = r * k) :
    ∃ (E : IntermediateField F K) (γ : K) (T : Finset E),
      Module.finrank F E = k ∧ Module.finrank E K = r ∧
      LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)) ∧
      IsPowTransversal (Nat.card F) T := by
  let E : IntermediateField F K := IntermediateField.frobeniusPow F K k
  have hk_dvd : k ∣ Module.finrank F K := ⟨r, by rw [hrk, mul_comm]⟩
  have hfin_E : Module.finrank F E = k :=
    IntermediateField.finrank_frobeniusPow_of_dvd (K := F) (L := K) hk_dvd
  have hfin_EK : Module.finrank E K = r := by
    have hmul := Module.finrank_mul_finrank F E K
    rw [hfin_E, hrk] at hmul
    exact Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero (by omega)) (hmul.trans (mul_comm r k))
  obtain ⟨γ₀, hγ₀⟩ := IsCyclic.exists_generator (α := Kˣ)
  let γ : K := (γ₀ : K)
  have hx : IsIntegral E γ := Algebra.IsIntegral.isIntegral γ
  have htop : E⟮γ⟯ = ⊤ := by
    rw [eq_top_iff]
    intro x _
    by_cases hx0 : x = 0
    · subst hx0; exact zero_mem _
    · obtain ⟨m, hm⟩ := hγ₀ (Units.mk0 x hx0)
      have hpow : γ ^ m = x := by simpa [γ] using congrArg (fun u : Kˣ ↦ (u : K)) hm
      rw [← hpow]
      exact zpow_mem (IntermediateField.mem_adjoin_simple_self E γ) m
  have hdeg : (minpoly E γ).natDegree = r := by
    rw [← IntermediateField.adjoin.finrank hx, htop, IntermediateField.finrank_top', hfin_EK]
  have hlin := linearIndependent_powers_of_root_irreducible hfin_EK
    ⟨minpoly E γ, minpoly.irreducible hx, hdeg, minpoly.aeval E γ⟩
  obtain ⟨T, hT⟩ := exists_isPowTransversal F E
  exact ⟨E, γ, T, hfin_E, hfin_EK, hlin, hT⟩

end FrobeniusHelpers

section TwoParamConstruction

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- The two-parameter $F$-subspace
$U_{\tau,\delta,l} = \{u + (\tau u^q + u)\delta \gamma^l \mid u \in E\} \le K$ of Lemma 3.1. -/
def twoParamSubspace (E : IntermediateField F K) (γ : K) (τ : E) (δ : Eˣ) (l : ℕ) :
    Submodule F K where
  carrier := {algebraMap E K u + algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E)) * γ ^ l |
    u : E}
  zero_mem' := ⟨0, by simp [zero_pow Nat.card_pos.ne']⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    rw [pow_natCard_add]
    have hcoeff : (τ * (u ^ Nat.card F + v ^ Nat.card F) + (u + v)) * (δ : E) =
        (τ * u ^ Nat.card F + u) * (δ : E) + (τ * v ^ Nat.card F + v) * (δ : E) := by ring
    rw [hcoeff, map_add, map_add, add_mul]
    ring
  smul_mem' := by
    rintro a _ ⟨u, rfl⟩
    refine ⟨a • u, ?_⟩
    rw [pow_natCard_smul]
    have hcoeff : (τ * (a • u ^ Nat.card F) + a • u) * (δ : E) =
        a • ((τ * u ^ Nat.card F + u) * (δ : E)) := by
      simp only [Algebra.smul_def]
      ring
    rw [hcoeff, algebraMap_sub_smul a u, algebraMap_sub_smul a ((τ * u ^ Nat.card F + u) * (δ : E)),
      smul_add, smul_mul_assoc]

/-- Definitional unfolding of `twoParamSubspace`. -/
lemma twoParamSubspace_def (E : IntermediateField F K) (γ : K) (τ : E) (δ : Eˣ) (l : ℕ) :
    (twoParamSubspace E γ τ δ l : Set K) =
      {algebraMap E K u + algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E)) * γ ^ l |
        u : E} :=
  rfl

/-- Membership characterization of `twoParamSubspace`. -/
@[simp, grind =]
lemma mem_twoParamSubspace {E : IntermediateField F K} {γ : K} {τ : E} {δ : Eˣ} {l : ℕ} {x : K} :
    x ∈ twoParamSubspace E γ τ δ l ↔
      ∃ u : E, algebraMap E K u + algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E)) * γ ^ l =
        x :=
  Iff.rfl

private noncomputable def twoParamLinearMap (E : IntermediateField F K) (γ : K) (τ : E) (δ : Eˣ)
    (l : ℕ) : E →ₗ[F] K where
  toFun u := algebraMap E K u + algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E)) * γ ^ l
  map_add' u v := by
    rw [pow_natCard_add]
    have hcoeff : (τ * (u ^ Nat.card F + v ^ Nat.card F) + (u + v)) * (δ : E) =
        (τ * u ^ Nat.card F + u) * (δ : E) + (τ * v ^ Nat.card F + v) * (δ : E) := by ring
    rw [hcoeff, map_add, map_add, add_mul]
    ring
  map_smul' a u := by
    simp only [RingHom.id_apply]
    rw [pow_natCard_smul]
    have hcoeff : (τ * (a • u ^ Nat.card F) + a • u) * (δ : E) =
        a • ((τ * u ^ Nat.card F + u) * (δ : E)) := by
      simp only [Algebra.smul_def]
      ring
    rw [hcoeff, algebraMap_sub_smul a u, algebraMap_sub_smul a ((τ * u ^ Nat.card F + u) * (δ : E)),
      smul_add, smul_mul_assoc]

/-- Each subspace `twoParamSubspace E γ τ δ l` ($0 < l < r$) has $F$-dimension $[E : F] = k$. -/
theorem finrank_twoParamSubspace {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    (τ : E) (δ : Eˣ) {l : ℕ} (hl0 : 0 < l) (hlr : l < r) :
    Module.finrank F (twoParamSubspace E γ τ δ l) = Module.finrank F E := by
  have hinj : Function.Injective (twoParamLinearMap E γ τ δ l) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have heq : algebraMap E K u + algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E)) * γ ^ l =
        algebraMap E K 0 + algebraMap E K 0 * γ ^ l := by
      simpa [twoParamLinearMap] using hu
    exact (eq_of_linear_two_powers_eq hlin hl0 hlr heq).1
  have hrange : LinearMap.range (twoParamLinearMap E γ τ δ l) = twoParamSubspace E γ τ δ l := by
    ext x
    simp [twoParamLinearMap]
  rw [← hrange]
  exact (LinearEquiv.ofInjective (twoParamLinearMap E γ τ δ l) hinj).finrank_eq.symm

/-- Distinct triples $(\tau, \delta, l) \in T \times E^\times \times \{1, \dots, e\}$ define
distinct subspaces `twoParamSubspace E γ τ δ l`. -/
theorem twoParamSubspace_injective [Finite K] {E : IntermediateField F K}
    (hk : 2 ≤ Module.finrank F E) {r : ℕ} (hr : 2 < r) {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} :
    Set.InjOn (fun p : E × Eˣ × ℕ ↦ twoParamSubspace E γ p.1 p.2.1 p.2.2)
      ((T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ)) := by
  rintro ⟨τ₁, δ₁, l₁⟩ hp₁ ⟨τ₂, δ₂, l₂⟩ hp₂ heq
  dsimp only at heq
  simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, true_and, Finset.mem_Icc] at hp₁ hp₂
  rcases hp₁ with ⟨_, hl₁_ge, hl₁_le⟩
  rcases hp₂ with ⟨_, hl₂_ge, hl₂_le⟩
  have hl₁_lt : l₁ < r := by omega
  have hl₂_lt : l₂ < r := by omega
  have _ : Finite E := Subtype.finite
  obtain ⟨u₀, _, hu₀_ne⟩ := exists_pow_natCard_ne (F := F) (E := E) hk
  have heval : ∀ u : E, ∃ u' : E,
      algebraMap E K u + algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E)) * γ ^ l₁ =
        algebraMap E K u' + algebraMap E K ((τ₂ * u' ^ Nat.card F + u') * (δ₂ : E)) * γ ^ l₂ := by
    intro u
    have hmem : algebraMap E K u +
        algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E)) * γ ^ l₁ ∈
          twoParamSubspace E γ τ₂ δ₂ l₂ := by
      rw [← heq]
      exact ⟨u, rfl⟩
    rcases mem_twoParamSubspace.mp hmem with ⟨u', hu'⟩
    exact ⟨u', hu'.symm⟩
  have hl_eq : l₁ = l₂ := by
    by_contra hne
    have hzero : ∀ u : E, (τ₁ * u ^ Nat.card F + u) * (δ₁ : E) = 0 := by
      intro u
      obtain ⟨u', hu'⟩ := heval u
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · have hrew : algebraMap E K u +
            algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E)) * γ ^ l₁ +
            algebraMap E K 0 * γ ^ l₂ =
          algebraMap E K u' + algebraMap E K 0 * γ ^ l₁ +
            algebraMap E K ((τ₂ * u' ^ Nat.card F + u') * (δ₂ : E)) * γ ^ l₂ := by
          simpa using hu'
        exact (eq_of_linear_three_powers_eq hlin (by omega) hlt hl₂_lt hrew).2.1
      · have hrew : algebraMap E K u' +
            algebraMap E K ((τ₂ * u' ^ Nat.card F + u') * (δ₂ : E)) * γ ^ l₂ +
            algebraMap E K 0 * γ ^ l₁ =
          algebraMap E K u + algebraMap E K 0 * γ ^ l₂ +
            algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E)) * γ ^ l₁ := by
          simpa using hu'.symm
        exact (eq_of_linear_three_powers_eq hlin (by omega) hgt hl₁_lt hrew).2.2.symm
    have h1' : τ₁ = -1 := by
      rcases mul_eq_zero.mp (hzero 1) with h1 | hδ
      · simp only [one_pow, mul_one] at h1
        exact eq_neg_of_add_eq_zero_left h1
      · exact absurd hδ (Units.ne_zero δ₁)
    rcases mul_eq_zero.mp (hzero u₀) with h2 | hδ
    · rw [h1'] at h2
      apply hu₀_ne
      linear_combination -h2
    · exact absurd hδ (Units.ne_zero δ₁)
  subst hl_eq
  obtain ⟨u₁', hu₁'⟩ := heval 1
  obtain ⟨u₀', hu₀'⟩ := heval u₀
  obtain ⟨h1_eq, hc1⟩ := eq_of_linear_two_powers_eq hlin (by omega) hl₁_lt hu₁'
  obtain ⟨h0_eq, hc0⟩ := eq_of_linear_two_powers_eq hlin (by omega) hl₁_lt hu₀'
  subst h1_eq h0_eq
  simp only [one_pow, mul_one] at hc1
  have hsub_u₀ : u₀ ^ Nat.card F - u₀ ≠ 0 := sub_ne_zero.mpr hu₀_ne
  have hmul_eq : τ₁ * (δ₁ : E) = τ₂ * (δ₂ : E) := by
    have hdiff : (τ₁ * (δ₁ : E) - τ₂ * (δ₂ : E)) * (u₀ ^ Nat.card F - u₀) = 0 := by
      linear_combination hc0 - u₀ * hc1
    rcases mul_eq_zero.mp hdiff with h | h
    · exact sub_eq_zero.mp h
    · exact absurd h hsub_u₀
  have hδ_eq : δ₁ = δ₂ := Units.ext (by linear_combination hc1 - hmul_eq)
  subst hδ_eq
  have hτ_eq : τ₁ = τ₂ := mul_right_cancel₀ (Units.ne_zero δ₁) hmul_eq
  subst hτ_eq
  rfl

private lemma twoParam_smul_eq_of_units {E : IntermediateField F K} {γ : K} {τ : E} {δ : Eˣ}
    {l : ℕ} {u u' : E} (lam : Fˣ) (hlam : u = algebraMap F E lam * u') :
    (lam : F) • (algebraMap E K u' +
      algebraMap E K ((τ * u' ^ Nat.card F + u') * (δ : E)) * γ ^ l) =
      algebraMap E K u + algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E)) * γ ^ l := by
  have huq : u ^ Nat.card F = (lam : F) • u' ^ Nat.card F := by
    rw [hlam, ← Algebra.smul_def, pow_natCard_smul]
  have hcoeff : (τ * u ^ Nat.card F + u) * (δ : E) =
      (lam : F) • ((τ * u' ^ Nat.card F + u') * (δ : E)) := by
    rw [huq, hlam]
    simp only [Algebra.smul_def]
    ring
  rw [hcoeff, algebraMap_sub_smul, smul_add, smul_mul_assoc, ← algebraMap_sub_smul]
  congr 2
  rw [Algebra.smul_def, hlam]

private lemma twoParamSubspace_mul_eq_imp {E : IntermediateField F K} {r : ℕ}
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T)
    {p₁ p₂ : E × Eˣ × ℕ}
    (hp₁ : p₁ ∈ (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    (hp₂ : p₂ ∈ (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    {a c b d : K} (ha : a ∈ twoParamSubspace E γ p₁.1 p₁.2.1 p₁.2.2)
    (hc : c ∈ twoParamSubspace E γ p₁.1 p₁.2.1 p₁.2.2)
    (hb : b ∈ twoParamSubspace E γ p₂.1 p₂.2.1 p₂.2.2)
    (hd : d ∈ twoParamSubspace E γ p₂.1 p₂.2.1 p₂.2.2)
    (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0) (hab : a * b = c * d) :
    (Submodule.span F {a} = Submodule.span F {c} ∧
      Submodule.span F {b} = Submodule.span F {d}) ∨
    (p₁ = p₂ ∧ Submodule.span F {a} = Submodule.span F {d} ∧
      Submodule.span F {b} = Submodule.span F {c}) := by
  rcases p₁ with ⟨τ₁, δ₁, l₁⟩
  rcases p₂ with ⟨τ₂, δ₂, l₂⟩
  dsimp only at ha hc hb hd ha0 hc0 hb0 hd0 hab
  simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, true_and, Finset.mem_Icc] at hp₁ hp₂
  rcases hp₁ with ⟨hτ₁, hl₁_ge, hl₁_le⟩
  rcases hp₂ with ⟨hτ₂, hl₂_ge, hl₂_le⟩
  have hτ₁0 : τ₁ ≠ 0 := hT.1 τ₁ hτ₁
  rcases mem_twoParamSubspace.mp ha with ⟨u, rfl⟩
  rcases mem_twoParamSubspace.mp hc with ⟨u', rfl⟩
  rcases mem_twoParamSubspace.mp hb with ⟨v, rfl⟩
  rcases mem_twoParamSubspace.mp hd with ⟨v', rfl⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at ha0
  have hu'0 : u' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hc0
  have hv0 : v ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hb0
  have hv'0 : v' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hd0
  have hfinish_ac : ∀ (huv : u * v = u' * v') (hlam : ∃ lam : Fˣ, u = algebraMap F E lam * u'),
      Submodule.span F
        {algebraMap E K u + algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E)) * γ ^ l₁} =
      Submodule.span F
        {algebraMap E K u' + algebraMap E K ((τ₁ * u' ^ Nat.card F + u') * (δ₁ : E)) * γ ^ l₁} ∧
      Submodule.span F
        {algebraMap E K v + algebraMap E K ((τ₂ * v ^ Nat.card F + v) * (δ₂ : E)) * γ ^ l₂} =
      Submodule.span F
        {algebraMap E K v' + algebraMap E K ((τ₂ * v' ^ Nat.card F + v') * (δ₂ : E)) * γ ^ l₂} := by
    rintro huv ⟨lam, hlam⟩
    have hv'lam := eq_units_mul_of_mul_eq hu'0 huv hlam
    exact ⟨span_eq_of_units_smul ha0 lam (twoParam_smul_eq_of_units lam hlam),
      (span_eq_of_units_smul hd0 lam (twoParam_smul_eq_of_units lam hv'lam)).symm⟩
  by_cases hl : l₁ = l₂
  · subst hl
    have hmul_exp :
        algebraMap E K (u * v) +
          algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E) * v +
            u * ((τ₂ * v ^ Nat.card F + v) * (δ₂ : E))) * γ ^ l₁ +
          algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E) *
            ((τ₂ * v ^ Nat.card F + v) * (δ₂ : E))) * γ ^ (2 * l₁) =
        algebraMap E K (u' * v') +
          algebraMap E K ((τ₁ * u' ^ Nat.card F + u') * (δ₁ : E) * v' +
            u' * ((τ₂ * v' ^ Nat.card F + v') * (δ₂ : E))) * γ ^ l₁ +
          algebraMap E K ((τ₁ * u' ^ Nat.card F + u') * (δ₁ : E) *
            ((τ₂ * v' ^ Nat.card F + v') * (δ₂ : E))) * γ ^ (2 * l₁) := by
      have hpow2 : γ ^ (2 * l₁) = γ ^ l₁ * γ ^ l₁ := by rw [two_mul, pow_add]
      simp only [map_add, map_mul, hpow2] at hab ⊢
      linear_combination hab
    obtain ⟨huv, hc1, hc2⟩ := eq_of_linear_three_powers_eq hlin (by omega) (by omega)
      (show 2 * l₁ < r by omega) hmul_exp
    have hprod_cancel :
        (τ₁ * u ^ Nat.card F + u) * (τ₂ * v ^ Nat.card F + v) =
          (τ₁ * u' ^ Nat.card F + u') * (τ₂ * v' ^ Nat.card F + v') := by
      apply mul_right_cancel₀ (mul_ne_zero (Units.ne_zero δ₁) (Units.ne_zero δ₂))
      linear_combination hc2
    have hq_uv : (u * v) ^ Nat.card F = (u' * v') ^ Nat.card F := congrArg (· ^ Nat.card F) huv
    have hsum_q :
        τ₁ * u ^ Nat.card F * v + τ₂ * u * v ^ Nat.card F =
          τ₁ * u' ^ Nat.card F * v' + τ₂ * u' * v' ^ Nat.card F := by
      have h1 : τ₁ * τ₂ * (u * v) ^ Nat.card F = τ₁ * τ₂ * (u' * v') ^ Nat.card F := by rw [hq_uv]
      simp only [mul_pow] at h1
      linear_combination hprod_cancel - h1 - huv
    by_cases hδ : δ₁ = δ₂
    · subst hδ
      have hq1 : 1 ≤ Nat.card F := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
      have huq : u ^ Nat.card F = u * u ^ (Nat.card F - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq1]
      have hvq : v ^ Nat.card F = v * v ^ (Nat.card F - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq1]
      have hu'q : u' ^ Nat.card F = u' * u' ^ (Nat.card F - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq1]
      have hv'q : v' ^ Nat.card F = v' * v' ^ (Nat.card F - 1) := by
        rw [← pow_succ', Nat.sub_add_cancel hq1]
      set X := τ₁ * u ^ (Nat.card F - 1)
      set Y := τ₂ * v ^ (Nat.card F - 1)
      set X' := τ₁ * u' ^ (Nat.card F - 1)
      set Y' := τ₂ * v' ^ (Nat.card F - 1)
      have hXY_sum : X + Y = X' + Y' := by
        apply mul_left_cancel₀ (mul_ne_zero hu0 hv0)
        have hrew : u * v * (X + Y) = u' * v' * (X' + Y') := by
          have : τ₁ * (u * u ^ (Nat.card F - 1)) * v + τ₂ * u * (v * v ^ (Nat.card F - 1)) =
              τ₁ * (u' * u' ^ (Nat.card F - 1)) * v' + τ₂ * u' * (v' * v' ^ (Nat.card F - 1)) := by
            simpa only [← huq, ← hvq, ← hu'q, ← hv'q] using hsum_q
          linear_combination this
        rwa [← huv] at hrew
      have hXY_mul : X * Y = X' * Y' := by
        have hpow_sub : (u * v) ^ (Nat.card F - 1) = (u' * v') ^ (Nat.card F - 1) :=
          congrArg (· ^ (Nat.card F - 1)) huv
        simp only [X, Y, X', Y', mul_pow] at hpow_sub ⊢
        linear_combination τ₁ * τ₂ * hpow_sub
      rcases eq_or_eq_of_add_eq_of_mul_eq hXY_sum hXY_mul with hXX' | hXY'
      · left
        have hpow_eq := mul_left_cancel₀ hτ₁0 hXX'
        exact hfinish_ac huv (exists_units_smul_of_pow_natCard_eq hu0 hu'0
          (pow_natCard_div_eq_of_pow_sub_one_eq hu'0 hpow_eq))
      · have hτ_rel : τ₁ = τ₂ * (v' / u) ^ (Nat.card F - 1) := by
          rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ hu0)]
          linear_combination hXY'
        by_cases hτ : τ₁ = τ₂
        · subst hτ
          right
          have hpow_eq := mul_left_cancel₀ hτ₁0 hXY'
          obtain ⟨lam, hlam⟩ := exists_units_smul_of_pow_natCard_eq hu0 hv'0
            (pow_natCard_div_eq_of_pow_sub_one_eq hv'0 hpow_eq)
          have hvlam :=
            eq_units_mul_of_mul_eq hv'0 (by linear_combination huv : u * v = v' * u') hlam
          refine ⟨rfl,
            span_eq_of_units_smul ha0 lam (twoParam_smul_eq_of_units lam hlam),
            (span_eq_of_units_smul hc0 lam (twoParam_smul_eq_of_units lam hvlam)).symm⟩
        · exact absurd hτ_rel (hT.2.2 τ₁ hτ₁ τ₂ hτ₂ hτ (v' / u) (div_ne_zero hv'0 hu0))
    · left
      have hδ_ne : (δ₂ : E) - (δ₁ : E) ≠ 0 := sub_ne_zero.mpr fun h ↦ hδ (Units.ext h).symm
      have hquv : u ^ Nat.card F * v = u' ^ Nat.card F * v' := by
        have hdiff :
            ((δ₂ : E) - (δ₁ : E)) * τ₁ * (u ^ Nat.card F * v - u' ^ Nat.card F * v') = 0 := by
          linear_combination (δ₂ : E) * hsum_q - hc1 + ((δ₁ : E) + (δ₂ : E)) * huv
        rcases mul_eq_zero.mp hdiff with h | h
        · exact absurd h (mul_ne_zero hδ_ne hτ₁0)
        · exact sub_eq_zero.mp h
      exact hfinish_ac huv (exists_units_smul_of_pow_natCard_eq hu0 hu'0
        (pow_natCard_div_eq_of_mul_eq hu'0 hv0 huv hquv))
  · left
    have hmul_exp :
        algebraMap E K (u * v) +
          algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E) * v) * γ ^ l₁ +
          algebraMap E K (u * ((τ₂ * v ^ Nat.card F + v) * (δ₂ : E))) * γ ^ l₂ +
          algebraMap E K ((τ₁ * u ^ Nat.card F + u) * (δ₁ : E) *
            ((τ₂ * v ^ Nat.card F + v) * (δ₂ : E))) * γ ^ (l₁ + l₂) =
        algebraMap E K (u' * v') +
          algebraMap E K ((τ₁ * u' ^ Nat.card F + u') * (δ₁ : E) * v') * γ ^ l₁ +
          algebraMap E K (u' * ((τ₂ * v' ^ Nat.card F + v') * (δ₂ : E))) * γ ^ l₂ +
          algebraMap E K ((τ₁ * u' ^ Nat.card F + u') * (δ₁ : E) *
            ((τ₂ * v' ^ Nat.card F + v') * (δ₂ : E))) * γ ^ (l₁ + l₂) := by
      simp only [map_add, map_mul, pow_add] at hab ⊢
      linear_combination hab
    obtain ⟨huv, hc1, _, _⟩ := eq_of_linear_four_powers_eq hlin (by omega) (by omega) hl
      (by omega) hmul_exp
    have hquv : u ^ Nat.card F * v = u' ^ Nat.card F * v' := by
      have h1 : (τ₁ * u ^ Nat.card F + u) * v = (τ₁ * u' ^ Nat.card F + u') * v' :=
        mul_right_cancel₀ (Units.ne_zero δ₁) (by linear_combination hc1)
      apply mul_left_cancel₀ hτ₁0
      linear_combination h1 - huv
    exact hfinish_ac huv (exists_units_smul_of_pow_natCard_eq hu0 hu'0
      (pow_natCard_div_eq_of_mul_eq hu'0 hv0 huv hquv))

/-- Every subspace `twoParamSubspace E γ τ δ l` in the family is a Sidon space. -/
theorem twoParamSubspace_isSidonSpace {E : IntermediateField F K} {r : ℕ}
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T)
    {τ : E} (hτ : τ ∈ T) (δ : Eˣ) {l : ℕ} (hl1 : 1 ≤ l) (hle : l ≤ (r + 1) / 2 - 1) :
    IsSidonSpace F (twoParamSubspace E γ τ δ l) := by
  have hp : (τ, δ, l) ∈
      (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ) := by
    simp [hτ, hl1, hle]
  intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 hab
  rcases twoParamSubspace_mul_eq_imp hlin hT hp hp ha hc hb hd ha0 hc0 hb0 hd0 hab with
    ⟨hac, hbd⟩ | ⟨_, had, hbc⟩
  · rw [hac, hbd]
  · rw [had, hbc, Set.pair_comm]

/-- Distinct subspaces in the two-parameter family have cyclic-shift intersections of dimension at
most $1$. -/
theorem finrank_inf_twoParamSubspace_le_one [Finite K] {E : IntermediateField F K} {r : ℕ}
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T)
    {p₁ p₂ : E × Eˣ × ℕ}
    (hp₁ : p₁ ∈ (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    (hp₂ : p₂ ∈ (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    (hne : p₁ ≠ p₂) (α : Kˣ) :
    Module.finrank F
      ↥(twoParamSubspace E γ p₁.1 p₁.2.1 p₁.2.2 ⊓
        cyclicShift (α : K) (twoParamSubspace E γ p₂.1 p₂.2.1 p₂.2.2)) ≤ 1 := by
  refine (finrank_inf_cyclicShift_le_one_iff _ _).mpr ?_ α
  intro a ha c hc b hb d hd ha0 hc0 hb0 hd0 hab
  rcases twoParamSubspace_mul_eq_imp hlin hT hp₁ hp₂ ha hc hb hd ha0 hc0 hb0 hd0 hab with
    h | ⟨heq, _⟩
  · exact h
  · exact absurd heq hne

variable (F K) in
/-- The cyclic subspace code
$\mathcal{C}_1 = \bigcup_{(\tau,\delta,l)} \mathrm{orb}(U_{\tau,\delta,l})$ of Lemma 3.1. -/
def twoParamCode (E : IntermediateField F K) (γ : K) (T : Finset E) (e : ℕ) :
    Set (Submodule F K) :=
  ⋃ p ∈ (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 e : Set ℕ),
    cyclicOrbit F K (twoParamSubspace E γ p.1 p.2.1 p.2.2)

/-- Definitional unfolding of `twoParamCode`. -/
lemma twoParamCode_def (E : IntermediateField F K) (γ : K) (T : Finset E) (e : ℕ) :
    twoParamCode F K E γ T e =
      ⋃ p ∈ (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 e : Set ℕ),
        cyclicOrbit F K (twoParamSubspace E γ p.1 p.2.1 p.2.2) :=
  rfl

/-- **Lemma 3.1**: for $k \ge 2$, $n = rk$ with $r > 2$, and
$e = \lceil r / 2 \rceil - 1$, `twoParamCode F K E γ T e` is a cyclic constant-dimension-$k$
subspace code with minimum subspace distance $2k - 2$ and cardinality $e(q^k - 1)(q^n - 1)$. -/
theorem twoParamCode_props [Finite K] {E : IntermediateField F K} {k r : ℕ}
    (hk : Module.finrank F E = k) (hk2 : 2 ≤ k) (hr : 2 < r) (hrk : Module.finrank E K = r)
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T) :
    let e := (r + 1) / 2 - 1
    let C := twoParamCode F K E γ T e
    IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      HasMinSubspaceDist (2 * k - 2) C ∧
      C.ncard = e * (Nat.card F ^ k - 1) * (Nat.card F ^ Module.finrank F K - 1) := by
  intro e C
  let _ : Fintype E := Fintype.ofFinite E
  let _ : Fintype Eˣ := Fintype.ofFinite Eˣ
  let _ : DecidableEq E := Classical.decEq E
  let _ : DecidableEq Eˣ := Classical.decEq Eˣ
  let I : Finset (E × Eˣ × ℕ) := T ×ˢ Finset.univ ×ˢ Finset.Icc 1 e
  have hI_nonempty : I.Nonempty := by
    have hT_pos : 0 < T.card := by rw [hT.2.1]; have := Finite.one_lt_card (α := F); omega
    obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hT_pos
    exact ⟨(τ₀, 1, 1), by simp [I, hτ₀, e]; omega⟩
  have _ : Nonempty I := hI_nonempty.to_subtype
  have hC_eq : C = ⋃ i : I, cyclicOrbit F K (twoParamSubspace E γ i.1.1 i.1.2.1 i.1.2.2) := by
    ext W
    simp [C, twoParamCode_def, I]
  have hmem_I : ∀ i : I,
      i.1 ∈ (T : Set E) ×ˢ (Set.univ : Set Eˣ) ×ˢ (Finset.Icc 1 e : Set ℕ) := fun i ↦ by
    have hi := i.2
    simp only [I, Finset.mem_product, Finset.mem_univ, true_and, Finset.mem_Icc,
      Set.mem_prod, Finset.mem_coe, Set.mem_univ] at hi ⊢
    exact hi
  have hdim : ∀ i : I, Module.finrank F (twoParamSubspace E γ i.1.1 i.1.2.1 i.1.2.2) = k := by
    intro i
    have hi := hmem_I i
    simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, true_and, Finset.mem_Icc] at hi
    rw [finrank_twoParamSubspace hlin _ _ (by omega) (by omega), hk]
  have hsidon : ∀ i : I, IsSidonSpace F (twoParamSubspace E γ i.1.1 i.1.2.1 i.1.2.2) := by
    intro i
    have hi := hmem_I i
    simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, true_and, Finset.mem_Icc] at hi
    exact twoParamSubspace_isSidonSpace hlin hT hi.1 _ hi.2.1 hi.2.2
  have hcross : ∀ i j : I, i ≠ j → ∀ α : Kˣ,
      Module.finrank F ↥(twoParamSubspace E γ i.1.1 i.1.2.1 i.1.2.2 ⊓
        cyclicShift (α : K) (twoParamSubspace E γ j.1.1 j.1.2.1 j.1.2.2)) ≤ 1 := fun i j hij α ↦
    finrank_inf_twoParamSubspace_le_one hlin hT (hmem_I i) (hmem_I j)
      (fun h ↦ hij (Subtype.ext h)) α
  obtain ⟨hcyc, hcdim, _, hcard⟩ := multiOrbitCode_card_and_isMinDistCode hk2 _ hdim hsidon hcross
  have hmin := multiOrbitCode_hasMinSubspaceDist hk2 _ hdim hsidon hcross
  rw [← hC_eq] at hcyc hcdim hmin hcard
  refine ⟨hcyc, hcdim, hmin, ?_⟩
  rw [hcard]
  have hI_card : Nat.card I = e * (Nat.card F - 1) * (Nat.card F ^ k - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    simp only [I, Finset.card_product, Finset.card_univ, Nat.card_Icc]
    rw [hT.2.1, ← Nat.card_eq_fintype_card, Nat.card_units,
      Module.natCard_eq_pow_finrank (K := F) (V := E), hk]
    have he_eq : e + 1 - 1 = e := by omega
    rw [he_eq]
    ring
  have hdvd : Nat.card F - 1 ∣ Nat.card F ^ Module.finrank F K - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (Module.finrank F K)
  calc Nat.card I * ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1))
      = e * (Nat.card F ^ k - 1) *
          ((Nat.card F - 1) * ((Nat.card F ^ Module.finrank F K - 1) / (Nat.card F - 1))) := by
        rw [hI_card]; ring
    _ = e * (Nat.card F ^ k - 1) * (Nat.card F ^ Module.finrank F K - 1) := by
        rw [Nat.mul_div_cancel' hdvd]

/-- **Conjecture 2.4 for composite degrees $n = rk$ ($k \ge 2, r > 2$)**:
every finite field extension $K / F$ of degree $n = rk$ with $k \ge 2$ and $r > 2$ admits a
$k$-dimensional Sidon space, hence a cyclic single-orbit code of cardinality $\frac{q^n - 1}{q - 1}$
and minimum subspace distance $2k - 2$. -/
theorem singleOrbitSidonConjecture_of_dvd {q k r : ℕ} (hk : 2 ≤ k) (hr : 2 < r) :
    SingleOrbitSidonConjecture q k (r * k) := by
  intro F K _ _ _ _ _ hq hn
  obtain ⟨E, γ, T, hfin_E, _, hlin, hT⟩ :=
    exists_subfield_tower_basis F K (by omega) hn
  have hT_pos : 0 < T.card := by rw [hT.2.1]; have := Finite.one_lt_card (α := F); omega
  obtain ⟨τ₀, hτ₀⟩ := Finset.card_pos.mp hT_pos
  let U := twoParamSubspace E γ τ₀ 1 1
  have hU_dim : Module.finrank F U = k := by
    rw [finrank_twoParamSubspace hlin τ₀ 1 (by omega) (by omega), hfin_E]
  have hU_sidon : IsSidonSpace F U :=
    twoParamSubspace_isSidonSpace hlin hT hτ₀ 1 le_rfl (by omega)
  obtain ⟨hcard, hmin⟩ :=
    (card_cyclicOrbit_and_hasMinSubspaceDist_iff_isSidonSpace hk hU_dim).mpr hU_sidon
  rw [hq, hn] at hcard
  exact ⟨U, hU_dim, hcard, hmin⟩

end TwoParamConstruction

section OneParamConstruction

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- The one-parameter $F$-subspace
$V_{\eta,l} = \{u + \eta u^q \gamma^l \mid u \in E\} \le K$ of Lemma 3.3. -/
def oneParamSubspace (E : IntermediateField F K) (γ : K) (η : E) (l : ℕ) : Submodule F K where
  carrier := {algebraMap E K u + algebraMap E K (η * u ^ Nat.card F) * γ ^ l | u : E}
  zero_mem' := ⟨0, by simp [zero_pow Nat.card_pos.ne']⟩
  add_mem' := by
    rintro _ _ ⟨u, rfl⟩ ⟨v, rfl⟩
    refine ⟨u + v, ?_⟩
    rw [pow_natCard_add, mul_add, map_add, map_add, add_mul]
    ring
  smul_mem' := by
    rintro a _ ⟨u, rfl⟩
    refine ⟨a • u, ?_⟩
    rw [pow_natCard_smul, mul_smul_comm, algebraMap_sub_smul a u,
      algebraMap_sub_smul a (η * u ^ Nat.card F), smul_add, smul_mul_assoc]

/-- Definitional unfolding of `oneParamSubspace`. -/
lemma oneParamSubspace_def (E : IntermediateField F K) (γ : K) (η : E) (l : ℕ) :
    (oneParamSubspace E γ η l : Set K) =
      {algebraMap E K u + algebraMap E K (η * u ^ Nat.card F) * γ ^ l | u : E} :=
  rfl

/-- Membership characterization of `oneParamSubspace`. -/
@[simp, grind =]
lemma mem_oneParamSubspace {E : IntermediateField F K} {γ : K} {η : E} {l : ℕ} {x : K} :
    x ∈ oneParamSubspace E γ η l ↔
      ∃ u : E, algebraMap E K u + algebraMap E K (η * u ^ Nat.card F) * γ ^ l = x :=
  Iff.rfl

private noncomputable def oneParamLinearMap (E : IntermediateField F K) (γ : K) (η : E) (l : ℕ) :
    E →ₗ[F] K where
  toFun u := algebraMap E K u + algebraMap E K (η * u ^ Nat.card F) * γ ^ l
  map_add' u v := by
    rw [pow_natCard_add, mul_add, map_add, map_add, add_mul]
    ring
  map_smul' a u := by
    simp only [RingHom.id_apply]
    rw [pow_natCard_smul, mul_smul_comm, algebraMap_sub_smul a u,
      algebraMap_sub_smul a (η * u ^ Nat.card F), smul_add, smul_mul_assoc]

/-- Each subspace `oneParamSubspace E γ η l` ($0 < l < r$) has $F$-dimension $[E : F] = k$. -/
theorem finrank_oneParamSubspace {E : IntermediateField F K} {r : ℕ} {γ : K}
    (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    (η : E) {l : ℕ} (hl0 : 0 < l) (hlr : l < r) :
    Module.finrank F (oneParamSubspace E γ η l) = Module.finrank F E := by
  have hinj : Function.Injective (oneParamLinearMap E γ η l) := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    intro u hu
    rw [LinearMap.mem_ker] at hu
    have heq : algebraMap E K u + algebraMap E K (η * u ^ Nat.card F) * γ ^ l =
        algebraMap E K 0 + algebraMap E K 0 * γ ^ l := by
      simpa [oneParamLinearMap] using hu
    exact (eq_of_linear_two_powers_eq hlin hl0 hlr heq).1
  have hrange : LinearMap.range (oneParamLinearMap E γ η l) = oneParamSubspace E γ η l := by
    ext x
    simp [oneParamLinearMap]
  rw [← hrange]
  exact (LinearEquiv.ofInjective (oneParamLinearMap E γ η l) hinj).finrank_eq.symm

/-- Distinct pairs $(\eta, l) \in T \times \{1, \dots, e\}$ define distinct subspaces
`oneParamSubspace E γ η l`. -/
theorem oneParamSubspace_injective {E : IntermediateField F K} {r : ℕ} (hr : 2 < r)
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T) :
    Set.InjOn (fun p : E × ℕ ↦ oneParamSubspace E γ p.1 p.2)
      ((T : Set E) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ)) := by
  rintro ⟨η₁, l₁⟩ hp₁ ⟨η₂, l₂⟩ hp₂ heq
  dsimp only at heq
  simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hp₁ hp₂
  rcases hp₁ with ⟨hη₁, hl₁_ge, hl₁_le⟩
  rcases hp₂ with ⟨hη₂, hl₂_ge, hl₂_le⟩
  have hmem : algebraMap E K 1 + algebraMap E K (η₁ * (1 : E) ^ Nat.card F) * γ ^ l₁ ∈
      oneParamSubspace E γ η₂ l₂ := by
    rw [← heq]
    exact show _ ∈ oneParamSubspace E γ η₁ l₁ from ⟨1, rfl⟩
  rcases mem_oneParamSubspace.mp hmem with ⟨u', hu'⟩
  simp only [one_pow, mul_one] at hu'
  by_cases hl : l₁ = l₂
  · subst hl
    obtain ⟨h1, hη⟩ := eq_of_linear_two_powers_eq hlin (by omega) (by omega) hu'.symm
    subst h1
    simp only [one_pow, mul_one] at hη
    subst hη
    rfl
  · exfalso
    apply hT.1 η₁ hη₁
    rcases lt_or_gt_of_ne hl with hlt | hgt
    · have hrew : algebraMap E K 1 + algebraMap E K η₁ * γ ^ l₁ + algebraMap E K 0 * γ ^ l₂ =
          algebraMap E K u' + algebraMap E K 0 * γ ^ l₁ +
            algebraMap E K (η₂ * u' ^ Nat.card F) * γ ^ l₂ := by
        simpa using hu'.symm
      exact (eq_of_linear_three_powers_eq hlin (by omega) hlt (by omega) hrew).2.1
    · have hrew : algebraMap E K u' + algebraMap E K (η₂ * u' ^ Nat.card F) * γ ^ l₂ +
          algebraMap E K 0 * γ ^ l₁ =
        algebraMap E K 1 + algebraMap E K 0 * γ ^ l₂ + algebraMap E K η₁ * γ ^ l₁ := by
        simpa using hu'
      exact (eq_of_linear_three_powers_eq hlin (by omega) hgt (by omega) hrew).2.2.symm

private lemma oneParam_smul_eq_of_units {E : IntermediateField F K} {γ : K} {η : E}
    {l : ℕ} {u u' : E} (lam : Fˣ) (hlam : u = algebraMap F E lam * u') :
    (lam : F) • (algebraMap E K u' + algebraMap E K (η * u' ^ Nat.card F) * γ ^ l) =
      algebraMap E K u + algebraMap E K (η * u ^ Nat.card F) * γ ^ l := by
  have huq : u ^ Nat.card F = (lam : F) • u' ^ Nat.card F := by
    rw [hlam, ← Algebra.smul_def, pow_natCard_smul]
  have hcoeff : η * u ^ Nat.card F = (lam : F) • (η * u' ^ Nat.card F) := by
    rw [huq]
    simp only [Algebra.smul_def]
    ring
  rw [hcoeff, algebraMap_sub_smul, smul_add, smul_mul_assoc, ← algebraMap_sub_smul]
  congr 2
  rw [Algebra.smul_def, hlam]

private lemma oneParamSubspace_mul_eq_imp {E : IntermediateField F K} {r : ℕ}
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T)
    {p₁ p₂ : E × ℕ}
    (hp₁ : p₁ ∈ (T : Set E) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    (hp₂ : p₂ ∈ (T : Set E) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    {a c b d : K} (ha : a ∈ oneParamSubspace E γ p₁.1 p₁.2)
    (hc : c ∈ oneParamSubspace E γ p₁.1 p₁.2)
    (hb : b ∈ oneParamSubspace E γ p₂.1 p₂.2)
    (hd : d ∈ oneParamSubspace E γ p₂.1 p₂.2)
    (ha0 : a ≠ 0) (hc0 : c ≠ 0) (hb0 : b ≠ 0) (hd0 : d ≠ 0) (hab : a * b = c * d) :
    (Submodule.span F {a} = Submodule.span F {c} ∧
      Submodule.span F {b} = Submodule.span F {d}) ∨
    (p₁ = p₂ ∧ Submodule.span F {a} = Submodule.span F {d} ∧
      Submodule.span F {b} = Submodule.span F {c}) := by
  rcases p₁ with ⟨η₁, l₁⟩
  rcases p₂ with ⟨η₂, l₂⟩
  dsimp only at ha hc hb hd ha0 hc0 hb0 hd0 hab
  simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hp₁ hp₂
  rcases hp₁ with ⟨hη₁, hl₁_ge, hl₁_le⟩
  rcases hp₂ with ⟨hη₂, hl₂_ge, hl₂_le⟩
  have hη₁0 : η₁ ≠ 0 := hT.1 η₁ hη₁
  rcases mem_oneParamSubspace.mp ha with ⟨u, rfl⟩
  rcases mem_oneParamSubspace.mp hc with ⟨u', rfl⟩
  rcases mem_oneParamSubspace.mp hb with ⟨v, rfl⟩
  rcases mem_oneParamSubspace.mp hd with ⟨v', rfl⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at ha0
  have hu'0 : u' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hc0
  have hv0 : v ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hb0
  have hv'0 : v' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hd0
  have hfinish_ac : ∀ (huv : u * v = u' * v') (hlam : ∃ lam : Fˣ, u = algebraMap F E lam * u'),
      Submodule.span F {algebraMap E K u + algebraMap E K (η₁ * u ^ Nat.card F) * γ ^ l₁} =
      Submodule.span F {algebraMap E K u' + algebraMap E K (η₁ * u' ^ Nat.card F) * γ ^ l₁} ∧
      Submodule.span F {algebraMap E K v + algebraMap E K (η₂ * v ^ Nat.card F) * γ ^ l₂} =
      Submodule.span F {algebraMap E K v' + algebraMap E K (η₂ * v' ^ Nat.card F) * γ ^ l₂} := by
    rintro huv ⟨lam, hlam⟩
    have hv'lam := eq_units_mul_of_mul_eq hu'0 huv hlam
    exact ⟨span_eq_of_units_smul ha0 lam (oneParam_smul_eq_of_units lam hlam),
      (span_eq_of_units_smul hd0 lam (oneParam_smul_eq_of_units lam hv'lam)).symm⟩
  by_cases hl : l₁ = l₂
  · subst hl
    have hmul_exp :
        algebraMap E K (u * v) +
          algebraMap E K (η₁ * u ^ Nat.card F * v + u * (η₂ * v ^ Nat.card F)) * γ ^ l₁ +
          algebraMap E K (η₁ * u ^ Nat.card F * (η₂ * v ^ Nat.card F)) * γ ^ (2 * l₁) =
        algebraMap E K (u' * v') +
          algebraMap E K (η₁ * u' ^ Nat.card F * v' + u' * (η₂ * v' ^ Nat.card F)) * γ ^ l₁ +
          algebraMap E K (η₁ * u' ^ Nat.card F * (η₂ * v' ^ Nat.card F)) * γ ^ (2 * l₁) := by
      have hpow2 : γ ^ (2 * l₁) = γ ^ l₁ * γ ^ l₁ := by rw [two_mul, pow_add]
      simp only [map_add, map_mul, hpow2] at hab ⊢
      linear_combination hab
    obtain ⟨huv, hc1, _⟩ := eq_of_linear_three_powers_eq hlin (by omega) (by omega)
      (show 2 * l₁ < r by omega) hmul_exp
    have hq1 : 1 ≤ Nat.card F := Nat.one_le_iff_ne_zero.mpr Nat.card_pos.ne'
    have huq : u ^ Nat.card F = u * u ^ (Nat.card F - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq1]
    have hvq : v ^ Nat.card F = v * v ^ (Nat.card F - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq1]
    have hu'q : u' ^ Nat.card F = u' * u' ^ (Nat.card F - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq1]
    have hv'q : v' ^ Nat.card F = v' * v' ^ (Nat.card F - 1) := by
      rw [← pow_succ', Nat.sub_add_cancel hq1]
    set X := η₁ * u ^ (Nat.card F - 1)
    set Y := η₂ * v ^ (Nat.card F - 1)
    set X' := η₁ * u' ^ (Nat.card F - 1)
    set Y' := η₂ * v' ^ (Nat.card F - 1)
    have hXY_sum : X + Y = X' + Y' := by
      apply mul_left_cancel₀ (mul_ne_zero hu0 hv0)
      have hrew : u * v * (X + Y) = u' * v' * (X' + Y') := by
        have : η₁ * (u * u ^ (Nat.card F - 1)) * v + u * (η₂ * (v * v ^ (Nat.card F - 1))) =
            η₁ * (u' * u' ^ (Nat.card F - 1)) * v' + u' * (η₂ * (v' * v' ^ (Nat.card F - 1))) := by
          simpa only [← huq, ← hvq, ← hu'q, ← hv'q] using hc1
        linear_combination this
      rwa [← huv] at hrew
    have hXY_mul : X * Y = X' * Y' := by
      have hpow_sub : (u * v) ^ (Nat.card F - 1) = (u' * v') ^ (Nat.card F - 1) :=
        congrArg (· ^ (Nat.card F - 1)) huv
      simp only [X, Y, X', Y', mul_pow] at hpow_sub ⊢
      linear_combination η₁ * η₂ * hpow_sub
    rcases eq_or_eq_of_add_eq_of_mul_eq hXY_sum hXY_mul with hXX' | hXY'
    · left
      have hpow_eq := mul_left_cancel₀ hη₁0 hXX'
      exact hfinish_ac huv (exists_units_smul_of_pow_natCard_eq hu0 hu'0
        (pow_natCard_div_eq_of_pow_sub_one_eq hu'0 hpow_eq))
    · have hη_rel : η₁ = η₂ * (v' / u) ^ (Nat.card F - 1) := by
        rw [div_pow, mul_div_assoc', eq_div_iff (pow_ne_zero _ hu0)]
        linear_combination hXY'
      by_cases hη : η₁ = η₂
      · subst hη
        right
        have hpow_eq := mul_left_cancel₀ hη₁0 hXY'
        obtain ⟨lam, hlam⟩ := exists_units_smul_of_pow_natCard_eq hu0 hv'0
          (pow_natCard_div_eq_of_pow_sub_one_eq hv'0 hpow_eq)
        have hvlam :=
          eq_units_mul_of_mul_eq hv'0 (by linear_combination huv : u * v = v' * u') hlam
        refine ⟨rfl,
          span_eq_of_units_smul ha0 lam (oneParam_smul_eq_of_units lam hlam),
          (span_eq_of_units_smul hc0 lam (oneParam_smul_eq_of_units lam hvlam)).symm⟩
      · exact absurd hη_rel (hT.2.2 η₁ hη₁ η₂ hη₂ hη (v' / u) (div_ne_zero hv'0 hu0))
  · left
    have hmul_exp :
        algebraMap E K (u * v) +
          algebraMap E K (η₁ * u ^ Nat.card F * v) * γ ^ l₁ +
          algebraMap E K (u * (η₂ * v ^ Nat.card F)) * γ ^ l₂ +
          algebraMap E K (η₁ * u ^ Nat.card F * (η₂ * v ^ Nat.card F)) * γ ^ (l₁ + l₂) =
        algebraMap E K (u' * v') +
          algebraMap E K (η₁ * u' ^ Nat.card F * v') * γ ^ l₁ +
          algebraMap E K (u' * (η₂ * v' ^ Nat.card F)) * γ ^ l₂ +
          algebraMap E K (η₁ * u' ^ Nat.card F * (η₂ * v' ^ Nat.card F)) * γ ^ (l₁ + l₂) := by
      simp only [map_mul, pow_add] at hab ⊢
      linear_combination hab
    obtain ⟨huv, hc1, _, _⟩ := eq_of_linear_four_powers_eq hlin (by omega) (by omega) hl
      (by omega) hmul_exp
    have hquv : u ^ Nat.card F * v = u' ^ Nat.card F * v' :=
      mul_left_cancel₀ hη₁0 (by linear_combination hc1)
    exact hfinish_ac huv (exists_units_smul_of_pow_natCard_eq hu0 hu'0
      (pow_natCard_div_eq_of_mul_eq hu'0 hv0 huv hquv))

/-- Every subspace `oneParamSubspace E γ η l` in the family is a Sidon space. -/
theorem oneParamSubspace_isSidonSpace {E : IntermediateField F K} {r : ℕ}
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T)
    {η : E} (hη : η ∈ T) {l : ℕ} (hl1 : 1 ≤ l) (hle : l ≤ (r + 1) / 2 - 1) :
    IsSidonSpace F (oneParamSubspace E γ η l) := by
  have hp : (η, l) ∈ (T : Set E) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ) := by
    simp [hη, hl1, hle]
  intro a ha b hb c hc d hd ha0 hb0 hc0 hd0 hab
  rcases oneParamSubspace_mul_eq_imp hlin hT hp hp ha hc hb hd ha0 hc0 hb0 hd0 hab with
    ⟨hac, hbd⟩ | ⟨_, had, hbc⟩
  · rw [hac, hbd]
  · rw [had, hbc, Set.pair_comm]

/-- Distinct subspaces in the one-parameter family have cyclic-shift intersections of dimension at
most $1$. -/
theorem finrank_inf_oneParamSubspace_le_one [Finite K] {E : IntermediateField F K} {r : ℕ}
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T)
    {p₁ p₂ : E × ℕ}
    (hp₁ : p₁ ∈ (T : Set E) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    (hp₂ : p₂ ∈ (T : Set E) ×ˢ (Finset.Icc 1 ((r + 1) / 2 - 1) : Set ℕ))
    (hne : p₁ ≠ p₂) (α : Kˣ) :
    Module.finrank F
      ↥(oneParamSubspace E γ p₁.1 p₁.2 ⊓
        cyclicShift (α : K) (oneParamSubspace E γ p₂.1 p₂.2)) ≤ 1 := by
  refine (finrank_inf_cyclicShift_le_one_iff _ _).mpr ?_ α
  intro a ha c hc b hb d hd ha0 hc0 hb0 hd0 hab
  rcases oneParamSubspace_mul_eq_imp hlin hT hp₁ hp₂ ha hc hb hd ha0 hc0 hb0 hd0 hab with
    h | ⟨heq, _⟩
  · exact h
  · exact absurd heq hne

variable (F K) in
/-- The cyclic subspace code $\mathcal{C}_2 = \bigcup_{(\eta,l) \in T \times \{1,\dots,e\}}
\mathrm{orb}(V_{\eta,l})$ over all $e(q - 1)$ pairs $(\eta, l)$ of Lemma 3.3. -/
def oneParamCode (E : IntermediateField F K) (γ : K) (T : Finset E) (e : ℕ) :
    Set (Submodule F K) :=
  ⋃ p ∈ (T : Set E) ×ˢ (Finset.Icc 1 e : Set ℕ),
    cyclicOrbit F K (oneParamSubspace E γ p.1 p.2)

/-- Definitional unfolding of `oneParamCode`. -/
lemma oneParamCode_def (E : IntermediateField F K) (γ : K) (T : Finset E) (e : ℕ) :
    oneParamCode F K E γ T e =
      ⋃ p ∈ (T : Set E) ×ˢ (Finset.Icc 1 e : Set ℕ),
        cyclicOrbit F K (oneParamSubspace E γ p.1 p.2) :=
  rfl

/-- **Lemma 3.3**: for $k \ge 2$, $n = rk$ with $r > 2$, and
$e = \lceil r / 2 \rceil - 1$, `oneParamCode F K E γ T e` is a cyclic constant-dimension-$k$
subspace code with minimum subspace distance $2k - 2$ and cardinality $e(q^n - 1)$. -/
theorem oneParamCode_props [Finite K] {E : IntermediateField F K} {k r : ℕ}
    (hk : Module.finrank F E = k) (hk2 : 2 ≤ k) (hr : 2 < r) (hrk : Module.finrank E K = r)
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T) :
    let e := (r + 1) / 2 - 1
    let C := oneParamCode F K E γ T e
    IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      HasMinSubspaceDist (2 * k - 2) C ∧
      C.ncard = e * (Nat.card F ^ Module.finrank F K - 1) := by
  intro e C
  let _ : DecidableEq E := Classical.decEq E
  let I : Finset (E × ℕ) := T ×ˢ Finset.Icc 1 e
  have hI_nonempty : I.Nonempty := by
    have hT_pos : 0 < T.card := by rw [hT.2.1]; have := Finite.one_lt_card (α := F); omega
    obtain ⟨η₀, hη₀⟩ := Finset.card_pos.mp hT_pos
    exact ⟨(η₀, 1), by simp [I, hη₀, e]; omega⟩
  have _ : Nonempty I := hI_nonempty.to_subtype
  have hC_eq : C = ⋃ i : I, cyclicOrbit F K (oneParamSubspace E γ i.1.1 i.1.2) := by
    ext W
    simp [C, oneParamCode_def, I]
  have hmem_I : ∀ i : I, i.1 ∈ (T : Set E) ×ˢ (Finset.Icc 1 e : Set ℕ) := fun i ↦ by
    have hi := i.2
    simp only [I, Finset.mem_product, Finset.mem_Icc, Set.mem_prod, Finset.mem_coe] at hi ⊢
    exact hi
  have hdim : ∀ i : I, Module.finrank F (oneParamSubspace E γ i.1.1 i.1.2) = k := by
    intro i
    have hi := hmem_I i
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hi
    rw [finrank_oneParamSubspace hlin _ (by omega) (by omega), hk]
  have hsidon : ∀ i : I, IsSidonSpace F (oneParamSubspace E γ i.1.1 i.1.2) := by
    intro i
    have hi := hmem_I i
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hi
    exact oneParamSubspace_isSidonSpace hlin hT hi.1 hi.2.1 hi.2.2
  have hcross : ∀ i j : I, i ≠ j → ∀ α : Kˣ,
      Module.finrank F ↥(oneParamSubspace E γ i.1.1 i.1.2 ⊓
        cyclicShift (α : K) (oneParamSubspace E γ j.1.1 j.1.2)) ≤ 1 := fun i j hij α ↦
    finrank_inf_oneParamSubspace_le_one hlin hT (hmem_I i) (hmem_I j)
      (fun h ↦ hij (Subtype.ext h)) α
  obtain ⟨hcyc, hcdim, _, hcard⟩ := multiOrbitCode_card_and_isMinDistCode hk2 _ hdim hsidon hcross
  have hmin := multiOrbitCode_hasMinSubspaceDist hk2 _ hdim hsidon hcross
  rw [← hC_eq] at hcyc hcdim hmin hcard
  refine ⟨hcyc, hcdim, hmin, ?_⟩
  rw [hcard]
  have hI_card : Nat.card I = e * (Nat.card F - 1) := by
    rw [Nat.card_eq_fintype_card, Fintype.card_coe]
    simp only [I, Finset.card_product, Nat.card_Icc]
    rw [hT.2.1]
    have he_eq : e + 1 - 1 = e := by omega
    rw [he_eq]
    ring
  have hdvd : Nat.card F - 1 ∣ Nat.card F ^ Module.finrank F K - 1 := by
    simpa only [one_pow] using Nat.sub_dvd_pow_sub_pow (Nat.card F) 1 (Module.finrank F K)
  rw [hI_card, mul_assoc, Nat.mul_div_cancel' hdvd]

end OneParamConstruction

section Theorem3_4AndExample3_5

variable {F K : Type*} [Field F] [Finite F] [Field K] [Algebra F K]

/-- Properties of the subfield cyclic orbit $\mathcal{C}_3 = \mathrm{orb}(E)$: it is a cyclic
constant-dimension-$k$ code of minimum subspace distance $2k$ and cardinality
$\frac{q^n - 1}{q^k - 1}$. -/
theorem subfieldOrbit_props [Finite K] (E : IntermediateField F K) {k : ℕ}
    (hk : Module.finrank F E = k) :
    let C₃ := cyclicOrbit F K E.toSubmodule
    IsCyclicSubspaceCode F K C₃ ∧
      SubspaceCode.IsConstantDimCode k C₃ ∧
      SubspaceCode.IsMinDistCode (2 * k) C₃ ∧
      C₃.ncard = (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F ^ k - 1) := by
  intro C₃
  have hfin_E : Module.finrank F E.toSubmodule = k := hk
  have hlargest : IsLargestSubfieldLinear E E.toSubmodule := by
    refine ⟨fun c hc u hu ↦ E.mul_mem hc hu, fun E' hE' c hc ↦ ?_⟩
    have h1 := hE' c hc 1 E.one_mem
    rwa [mul_one] at h1
  have hcard : C₃.ncard = (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F ^ k - 1) := by
    rw [← hk]
    exact (card_cyclicOrbit_eq_iff_isLargestSubfieldLinear E.toSubmodule E).mp hlargest
  have hcyc : IsCyclicSubspaceCode F K C₃ := by
    intro W hW α
    rcases mem_cyclicOrbit_iff.mp hW with ⟨β, rfl⟩
    exact ⟨α * β, by simp only [Units.val_mul, cyclicShift_mul]⟩
  have hmin : SubspaceCode.IsMinDistCode (2 * k) C₃ := by
    rintro _ ⟨α₁, rfl⟩ _ ⟨α₂, rfl⟩ hne
    dsimp only
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq
      ((finrank_cyclicShift (Units.ne_zero α₁) E.toSubmodule).trans hfin_E)
      ((finrank_cyclicShift (Units.ne_zero α₂) E.toSubmodule).trans hfin_E)]
    have hinf_bot :
        cyclicShift (α₁ : K) E.toSubmodule ⊓ cyclicShift (α₂ : K) E.toSubmodule = ⊥ := by
      by_contra hbot
      obtain ⟨w, hw, hw0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hbot
      have hE_closed : ∀ c : E, (c : K) * w ∈
          cyclicShift (α₁ : K) E.toSubmodule ⊓ cyclicShift (α₂ : K) E.toSubmodule := by
        intro c
        rcases hw with ⟨⟨u₁, hu₁, hu₁_eq⟩, ⟨u₂, hu₂, hu₂_eq⟩⟩
        refine ⟨⟨(c : K) * u₁, E.mul_mem c.2 hu₁, ?_⟩, ⟨(c : K) * u₂, E.mul_mem c.2 hu₂, ?_⟩⟩
        · change (α₁ : K) * ((c : K) * u₁) = (c : K) * w
          change (α₁ : K) * u₁ = w at hu₁_eq
          calc (α₁ : K) * ((c : K) * u₁) = (c : K) * ((α₁ : K) * u₁) := mul_left_comm _ _ _
            _ = (c : K) * w := by rw [hu₁_eq]
        · change (α₂ : K) * ((c : K) * u₂) = (c : K) * w
          change (α₂ : K) * u₂ = w at hu₂_eq
          calc (α₂ : K) * ((c : K) * u₂) = (c : K) * ((α₂ : K) * u₂) := mul_left_comm _ _ _
            _ = (c : K) * w := by rw [hu₂_eq]
      let φ : E →ₗ[F] ↥(cyclicShift (α₁ : K) E.toSubmodule ⊓ cyclicShift (α₂ : K) E.toSubmodule) :=
        { toFun := fun c ↦ ⟨(c : K) * w, hE_closed c⟩
          map_add' := fun c₁ c₂ ↦ Subtype.ext (by simp [add_mul])
          map_smul' := fun r c ↦ Subtype.ext (by simp [Algebra.smul_def, mul_assoc]) }
      have hinj : Function.Injective φ := by
        intro c₁ c₂ hc
        have hval := Subtype.ext_iff.mp hc
        dsimp only [φ, LinearMap.coe_mk, AddHom.coe_mk] at hval
        exact Subtype.ext (mul_right_cancel₀ hw0 hval)
      have hle_k : Module.finrank F E ≤
          Module.finrank F
            ↥(cyclicShift (α₁ : K) E.toSubmodule ⊓ cyclicShift (α₂ : K) E.toSubmodule) :=
        φ.finrank_le_finrank_of_injective hinj
      have hge_k : Module.finrank F
          ↥(cyclicShift (α₁ : K) E.toSubmodule ⊓ cyclicShift (α₂ : K) E.toSubmodule) ≤
            Module.finrank F ↥(cyclicShift (α₁ : K) E.toSubmodule) :=
        Submodule.finrank_mono inf_le_left
      rw [finrank_cyclicShift (Units.ne_zero α₁) E.toSubmodule, hfin_E] at hge_k
      rw [hk] at hle_k
      have heq1 : cyclicShift (α₁ : K) E.toSubmodule ⊓ cyclicShift (α₂ : K) E.toSubmodule =
          cyclicShift (α₁ : K) E.toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq inf_le_left
          (by rw [finrank_cyclicShift (Units.ne_zero α₁) E.toSubmodule, hfin_E]; omega)
      have heq2 : cyclicShift (α₁ : K) E.toSubmodule ⊓ cyclicShift (α₂ : K) E.toSubmodule =
          cyclicShift (α₂ : K) E.toSubmodule :=
        Submodule.eq_of_le_of_finrank_eq inf_le_right
          (by rw [finrank_cyclicShift (Units.ne_zero α₂) E.toSubmodule, hfin_E]; omega)
      exact hne (heq1.symm.trans heq2)
    rw [hinf_bot, finrank_bot, Nat.sub_zero]
  exact ⟨hcyc, isConstantDimCode_cyclicOrbit hfin_E, hmin, hcard⟩

/-- Every subspace $U_{\tau,\delta,l}$ meets any cyclic shift $\alpha E$ in dimension at
most $1$. -/
theorem finrank_inf_twoParamSubspace_subfield_le_one [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {τ : E} (hτ : τ ≠ 0) (δ : Eˣ) {l : ℕ} (hl0 : 0 < l) (hlr : l < r) (α : Kˣ) :
    Module.finrank F
      ↥(twoParamSubspace E γ τ δ l ⊓ cyclicShift (α : K) E.toSubmodule) ≤ 1 := by
  refine (finrank_inf_cyclicShift_le_one_iff _ _).mpr ?_ α
  intro a ha c hc b hb d hd ha0 hc0 hb0 hd0 hab
  rcases mem_twoParamSubspace.mp ha with ⟨u, rfl⟩
  rcases mem_twoParamSubspace.mp hc with ⟨u', rfl⟩
  have hbE : b ∈ E := hb
  have hdE : d ∈ E := hd
  have hu0 : u ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at ha0
  have hu'0 : u' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hc0
  have hv0 : (⟨b, hbE⟩ : E) ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
  have hv'0 : (⟨d, hdE⟩ : E) ≠ 0 := fun h ↦ hd0 (congrArg Subtype.val h)
  set w : E := ⟨b, hbE⟩
  set w' : E := ⟨d, hdE⟩
  have hb_eq : b = algebraMap E K w := rfl
  have hd_eq : d = algebraMap E K w' := rfl
  have hmul_exp :
      algebraMap E K (u * w) +
        algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E) * w) * γ ^ l =
      algebraMap E K (u' * w') +
        algebraMap E K ((τ * u' ^ Nat.card F + u') * (δ : E) * w') * γ ^ l := by
    rw [hb_eq, hd_eq] at hab
    simp only [map_add, map_mul] at hab ⊢
    linear_combination hab
  obtain ⟨huw, hc1⟩ := eq_of_linear_two_powers_eq hlin hl0 hlr hmul_exp
  have hquw : u ^ Nat.card F * w = u' ^ Nat.card F * w' := by
    have h1 : (τ * u ^ Nat.card F + u) * w = (τ * u' ^ Nat.card F + u') * w' :=
      mul_right_cancel₀ (Units.ne_zero δ) (by linear_combination hc1)
    apply mul_left_cancel₀ hτ
    linear_combination h1 - huw
  obtain ⟨lam, hlam⟩ := exists_units_smul_of_pow_natCard_eq hu0 hu'0
    (pow_natCard_div_eq_of_mul_eq hu'0 hv0 huw hquw)
  have hw'lam := eq_units_mul_of_mul_eq hu'0 huw hlam
  have hd_smul : (lam : F) • b = d := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F E K, hb_eq, hd_eq, ← map_mul]
    exact congrArg (algebraMap E K) hw'lam.symm
  exact ⟨span_eq_of_units_smul ha0 lam (twoParam_smul_eq_of_units lam hlam),
    (span_eq_of_units_smul hd0 lam hd_smul).symm⟩

/-- Every subspace $V_{\eta,l}$ meets any cyclic shift $\alpha E$ in dimension at most $1$. -/
theorem finrank_inf_oneParamSubspace_subfield_le_one [Finite K] {E : IntermediateField F K}
    {r : ℕ} {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {η : E} (hη : η ≠ 0) {l : ℕ} (hl0 : 0 < l) (hlr : l < r) (α : Kˣ) :
    Module.finrank F
      ↥(oneParamSubspace E γ η l ⊓ cyclicShift (α : K) E.toSubmodule) ≤ 1 := by
  refine (finrank_inf_cyclicShift_le_one_iff _ _).mpr ?_ α
  intro a ha c hc b hb d hd ha0 hc0 hb0 hd0 hab
  rcases mem_oneParamSubspace.mp ha with ⟨u, rfl⟩
  rcases mem_oneParamSubspace.mp hc with ⟨u', rfl⟩
  have hbE : b ∈ E := hb
  have hdE : d ∈ E := hd
  have hu0 : u ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at ha0
  have hu'0 : u' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hc0
  have hv0 : (⟨b, hbE⟩ : E) ≠ 0 := fun h ↦ hb0 (congrArg Subtype.val h)
  have hv'0 : (⟨d, hdE⟩ : E) ≠ 0 := fun h ↦ hd0 (congrArg Subtype.val h)
  set w : E := ⟨b, hbE⟩
  set w' : E := ⟨d, hdE⟩
  have hb_eq : b = algebraMap E K w := rfl
  have hd_eq : d = algebraMap E K w' := rfl
  have hmul_exp :
      algebraMap E K (u * w) + algebraMap E K (η * u ^ Nat.card F * w) * γ ^ l =
      algebraMap E K (u' * w') + algebraMap E K (η * u' ^ Nat.card F * w') * γ ^ l := by
    rw [hb_eq, hd_eq] at hab
    simp only [map_mul] at hab ⊢
    linear_combination hab
  obtain ⟨huw, hc1⟩ := eq_of_linear_two_powers_eq hlin hl0 hlr hmul_exp
  have hquw : u ^ Nat.card F * w = u' ^ Nat.card F * w' :=
    mul_left_cancel₀ hη (by linear_combination hc1)
  obtain ⟨lam, hlam⟩ := exists_units_smul_of_pow_natCard_eq hu0 hu'0
    (pow_natCard_div_eq_of_mul_eq hu'0 hv0 huw hquw)
  have hw'lam := eq_units_mul_of_mul_eq hu'0 huw hlam
  have hd_smul : (lam : F) • b = d := by
    rw [Algebra.smul_def, IsScalarTower.algebraMap_apply F E K, hb_eq, hd_eq, ← map_mul]
    exact congrArg (algebraMap E K) hw'lam.symm
  exact ⟨span_eq_of_units_smul ha0 lam (oneParam_smul_eq_of_units lam hlam),
    (span_eq_of_units_smul hd0 lam hd_smul).symm⟩

/-- Cross-orbit intersection bound $\dim_F(U_{\tau,\delta,l_1} \cap \alpha V_{\eta,l_2}) \le 1$
between the two-parameter and one-parameter families. -/
theorem finrank_inf_twoParamSubspace_oneParamSubspace_le_one [Finite K]
    {E : IntermediateField F K} {r : ℕ}
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {τ η : E} (hτ : τ ≠ 0) (hη : η ≠ 0) (δ : Eˣ) {l₁ l₂ : ℕ}
    (hl₁1 : 1 ≤ l₁) (hl₁e : l₁ ≤ (r + 1) / 2 - 1)
    (hl₂1 : 1 ≤ l₂) (hl₂e : l₂ ≤ (r + 1) / 2 - 1) (α : Kˣ) :
    Module.finrank F
      ↥(twoParamSubspace E γ τ δ l₁ ⊓
        cyclicShift (α : K) (oneParamSubspace E γ η l₂)) ≤ 1 := by
  refine (finrank_inf_cyclicShift_le_one_iff _ _).mpr ?_ α
  intro a ha c hc b hb d hd ha0 hc0 hb0 hd0 hab
  rcases mem_twoParamSubspace.mp ha with ⟨u, rfl⟩
  rcases mem_twoParamSubspace.mp hc with ⟨u', rfl⟩
  rcases mem_oneParamSubspace.mp hb with ⟨v, rfl⟩
  rcases mem_oneParamSubspace.mp hd with ⟨v', rfl⟩
  have hu0 : u ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at ha0
  have hu'0 : u' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hc0
  have hv0 : v ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hb0
  have hv'0 : v' ≠ 0 := by rintro rfl; simp [zero_pow Nat.card_pos.ne'] at hd0
  by_cases hl : l₁ = l₂
  · subst hl
    have hmul_exp :
        algebraMap E K (u * v) +
          algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E) * v +
            u * (η * v ^ Nat.card F)) * γ ^ l₁ +
          algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E) *
            (η * v ^ Nat.card F)) * γ ^ (2 * l₁) =
        algebraMap E K (u' * v') +
          algebraMap E K ((τ * u' ^ Nat.card F + u') * (δ : E) * v' +
            u' * (η * v' ^ Nat.card F)) * γ ^ l₁ +
          algebraMap E K ((τ * u' ^ Nat.card F + u') * (δ : E) *
            (η * v' ^ Nat.card F)) * γ ^ (2 * l₁) := by
      have hpow2 : γ ^ (2 * l₁) = γ ^ l₁ * γ ^ l₁ := by rw [two_mul, pow_add]
      simp only [map_add, map_mul, hpow2] at hab ⊢
      linear_combination hab
    obtain ⟨huv, _, hc2⟩ := eq_of_linear_three_powers_eq hlin (by omega) (by omega)
      (show 2 * l₁ < r by omega) hmul_exp
    have hq_uv : (u * v) ^ Nat.card F = (u' * v') ^ Nat.card F := congrArg (· ^ Nat.card F) huv
    have huvq : u * v ^ Nat.card F = u' * v' ^ Nat.card F := by
      have h1 : (τ * u ^ Nat.card F + u) * v ^ Nat.card F =
          (τ * u' ^ Nat.card F + u') * v' ^ Nat.card F :=
        mul_right_cancel₀ (mul_ne_zero (Units.ne_zero δ) hη) (by linear_combination hc2)
      have h2 : τ * (u * v) ^ Nat.card F = τ * (u' * v') ^ Nat.card F := by rw [hq_uv]
      simp only [mul_pow] at h2
      linear_combination h1 - h2
    obtain ⟨lam, hlam_v⟩ := exists_units_smul_of_pow_natCard_eq hv0 hv'0
      (pow_natCard_div_eq_of_mul_eq hv'0 hu0
        (by linear_combination huv : v * u = v' * u')
        (by linear_combination huvq : v ^ Nat.card F * u = v' ^ Nat.card F * u'))
    have hu'lam := eq_units_mul_of_mul_eq hv'0 (by linear_combination huv : v * u = v' * u')
      hlam_v
    exact ⟨(span_eq_of_units_smul hc0 lam (twoParam_smul_eq_of_units lam hu'lam)).symm,
      span_eq_of_units_smul hb0 lam (oneParam_smul_eq_of_units lam hlam_v)⟩
  · have hmul_exp :
        algebraMap E K (u * v) +
          algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E) * v) * γ ^ l₁ +
          algebraMap E K (u * (η * v ^ Nat.card F)) * γ ^ l₂ +
          algebraMap E K ((τ * u ^ Nat.card F + u) * (δ : E) *
            (η * v ^ Nat.card F)) * γ ^ (l₁ + l₂) =
        algebraMap E K (u' * v') +
          algebraMap E K ((τ * u' ^ Nat.card F + u') * (δ : E) * v') * γ ^ l₁ +
          algebraMap E K (u' * (η * v' ^ Nat.card F)) * γ ^ l₂ +
          algebraMap E K ((τ * u' ^ Nat.card F + u') * (δ : E) *
            (η * v' ^ Nat.card F)) * γ ^ (l₁ + l₂) := by
      simp only [map_add, map_mul, pow_add] at hab ⊢
      linear_combination hab
    obtain ⟨huv, hc1, _, _⟩ := eq_of_linear_four_powers_eq hlin (by omega) (by omega) hl
      (by omega) hmul_exp
    have hquv : u ^ Nat.card F * v = u' ^ Nat.card F * v' := by
      have h1 : (τ * u ^ Nat.card F + u) * v = (τ * u' ^ Nat.card F + u') * v' :=
        mul_right_cancel₀ (Units.ne_zero δ) (by linear_combination hc1)
      apply mul_left_cancel₀ hτ
      linear_combination h1 - huv
    obtain ⟨lam, hlam⟩ := exists_units_smul_of_pow_natCard_eq hu0 hu'0
      (pow_natCard_div_eq_of_mul_eq hu'0 hv0 huv hquv)
    have hv'lam := eq_units_mul_of_mul_eq hu'0 huv hlam
    exact ⟨span_eq_of_units_smul ha0 lam (twoParam_smul_eq_of_units lam hlam),
      (span_eq_of_units_smul hd0 lam (oneParam_smul_eq_of_units lam hv'lam)).symm⟩

/-- **Theorem 3.4**: combining $\mathcal{C}_1 = \mathrm{twoParamCode}$,
$\mathcal{C}_2 = \mathrm{oneParamCode}$, and $\mathcal{C}_3 = \mathrm{orb}(E)$ produces a cyclic
constant-dimension-$k$ subspace code $\mathcal{C} = \mathcal{C}_1 \cup \mathcal{C}_2 \cup
\mathcal{C}_3$ of minimum subspace distance $2k - 2$ and cardinality
$e q^k (q^n - 1) + \frac{q^n - 1}{q^k - 1}$. -/
theorem theorem3_4 [Finite K] {E : IntermediateField F K} {k r : ℕ}
    (hk : Module.finrank F E = k) (hk2 : 2 ≤ k) (hr : 2 < r) (hrk : Module.finrank E K = r)
    {γ : K} (hlin : LinearIndependent E (fun i : Fin r ↦ γ ^ (i : ℕ)))
    {T : Finset E} (hT : IsPowTransversal (Nat.card F) T) :
    let e := (r + 1) / 2 - 1
    let C := twoParamCode F K E γ T e ∪ oneParamCode F K E γ T e ∪ cyclicOrbit F K E.toSubmodule
    IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      HasMinSubspaceDist (2 * k - 2) C ∧
      C.ncard = e * Nat.card F ^ k * (Nat.card F ^ Module.finrank F K - 1) +
        (Nat.card F ^ Module.finrank F K - 1) / (Nat.card F ^ k - 1) := by
  subst r
  intro e C
  let C₁ := twoParamCode F K E γ T e
  let C₂ := oneParamCode F K E γ T e
  let C₃ := cyclicOrbit F K E.toSubmodule
  obtain ⟨hcyc₁, hcdim₁, hmin₁, hcard₁⟩ := twoParamCode_props hk hk2 hr rfl hlin hT
  obtain ⟨hcyc₂, hcdim₂, hmin₂, hcard₂⟩ := oneParamCode_props hk hk2 hr rfl hlin hT
  obtain ⟨hcyc₃, hcdim₃, hmin₃, hcard₃⟩ := subfieldOrbit_props E hk
  have hcyc : IsCyclicSubspaceCode F K C := by
    intro W hW α
    rcases hW with (h1 | h2) | h3
    · exact Or.inl (Or.inl (hcyc₁ W h1 α))
    · exact Or.inl (Or.inr (hcyc₂ W h2 α))
    · exact Or.inr (hcyc₃ W h3 α)
  have hcdim : SubspaceCode.IsConstantDimCode k C := by
    intro W hW
    rcases hW with (h1 | h2) | h3
    · exact hcdim₁ W h1
    · exact hcdim₂ W h2
    · exact hcdim₃ W h3
  have h12_dist : ∀ W₁ ∈ C₁, ∀ W₂ ∈ C₂,
      2 * k - 2 ≤ SubspaceCode.subspaceDist W₁ W₂ := by
    intro W₁ hW₁ W₂ hW₂
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hcdim₁ W₁ hW₁) (hcdim₂ W₂ hW₂)]
    simp only [C₁, twoParamCode_def, Set.mem_iUnion, mem_cyclicOrbit_iff] at hW₁
    simp only [C₂, oneParamCode_def, Set.mem_iUnion, mem_cyclicOrbit_iff] at hW₂
    rcases hW₁ with ⟨⟨τ, δ, l₁⟩, hp₁, α, rfl⟩
    rcases hW₂ with ⟨⟨η, l₂⟩, hp₂, β, rfl⟩
    simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, true_and, Finset.mem_Icc] at hp₁ hp₂
    rcases hp₁ with ⟨hτ₁, hl₁1, hl₁e⟩
    rcases hp₂ with ⟨hη₂, hl₂1, hl₂e⟩
    dsimp only
    rw [finrank_inf_cyclicShift_eq]
    have hle := finrank_inf_twoParamSubspace_oneParamSubspace_le_one hlin
      (hT.1 τ hτ₁) (hT.1 η hη₂) δ hl₁1 hl₁e hl₂1 hl₂e (α⁻¹ * β)
    omega
  have h13_dist : ∀ W₁ ∈ C₁, ∀ W₃ ∈ C₃,
      2 * k - 2 ≤ SubspaceCode.subspaceDist W₁ W₃ := by
    intro W₁ hW₁ W₃ hW₃
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hcdim₁ W₁ hW₁) (hcdim₃ W₃ hW₃)]
    simp only [C₁, twoParamCode_def, Set.mem_iUnion, mem_cyclicOrbit_iff] at hW₁
    rcases hW₁ with ⟨⟨τ, δ, l₁⟩, hp₁, α, rfl⟩
    rcases mem_cyclicOrbit_iff.mp hW₃ with ⟨β, rfl⟩
    simp only [Set.mem_prod, Finset.mem_coe, Set.mem_univ, true_and, Finset.mem_Icc] at hp₁
    rcases hp₁ with ⟨hτ₁, hl₁1, hl₁e⟩
    have hlr₁ : l₁ < Module.finrank E K := by omega
    dsimp only
    rw [finrank_inf_cyclicShift_eq]
    have hle := finrank_inf_twoParamSubspace_subfield_le_one hlin (hT.1 τ hτ₁) δ
      hl₁1 hlr₁ (α⁻¹ * β)
    omega
  have h23_dist : ∀ W₂ ∈ C₂, ∀ W₃ ∈ C₃,
      2 * k - 2 ≤ SubspaceCode.subspaceDist W₂ W₃ := by
    intro W₂ hW₂ W₃ hW₃
    rw [SubspaceCode.subspaceDist_eq_two_mul_sub_of_finrank_eq (hcdim₂ W₂ hW₂) (hcdim₃ W₃ hW₃)]
    simp only [C₂, oneParamCode_def, Set.mem_iUnion, mem_cyclicOrbit_iff] at hW₂
    rcases hW₂ with ⟨⟨η, l₂⟩, hp₂, α, rfl⟩
    rcases mem_cyclicOrbit_iff.mp hW₃ with ⟨β, rfl⟩
    simp only [Set.mem_prod, Finset.mem_coe, Finset.mem_Icc] at hp₂
    rcases hp₂ with ⟨hη₂, hl₂1, hl₂e⟩
    have hlr₂ : l₂ < Module.finrank E K := by omega
    dsimp only
    rw [finrank_inf_cyclicShift_eq]
    have hle := finrank_inf_oneParamSubspace_subfield_le_one hlin (hT.1 η hη₂)
      hl₂1 hlr₂ (α⁻¹ * β)
    omega
  have hmin_all : SubspaceCode.IsMinDistCode (2 * k - 2) C := by
    intro W₁ hW₁ W₂ hW₂ hne
    rcases hW₁ with (h1 | h2) | h3 <;> rcases hW₂ with (h1' | h2') | h3'
    · exact hmin₁.1 W₁ h1 W₂ h1' hne
    · exact h12_dist W₁ h1 W₂ h2'
    · exact h13_dist W₁ h1 W₂ h3'
    · rw [SubspaceCode.subspaceDist_comm]; exact h12_dist W₂ h1' W₁ h2
    · exact hmin₂.1 W₁ h2 W₂ h2' hne
    · exact h23_dist W₁ h2 W₂ h3'
    · rw [SubspaceCode.subspaceDist_comm]; exact h13_dist W₂ h1' W₁ h3
    · rw [SubspaceCode.subspaceDist_comm]; exact h23_dist W₂ h2' W₁ h3
    · exact (hmin₃.mono (by omega : 2 * k - 2 ≤ 2 * k)) W₁ h3 W₂ h3' hne
  have hmin : HasMinSubspaceDist (2 * k - 2) C := by
    rcases hmin₁ with ⟨_, W₁, hW₁, W₂, hW₂, hne, hdist⟩
    exact ⟨hmin_all, W₁, Or.inl (Or.inl hW₁), W₂, Or.inl (Or.inl hW₂), hne, hdist⟩
  have hdisj12 : Disjoint C₁ C₂ := by
    rw [Set.disjoint_left]
    intro W hW₁ hW₂
    have hd := h12_dist W hW₁ W hW₂
    rw [SubspaceCode.subspaceDist_self] at hd
    omega
  have hdisj12_3 : Disjoint (C₁ ∪ C₂) C₃ := by
    rw [Set.disjoint_left]
    intro W hW12 hW₃
    rcases hW12 with hW₁ | hW₂
    · have hd := h13_dist W hW₁ W hW₃; rw [SubspaceCode.subspaceDist_self] at hd; omega
    · have hd := h23_dist W hW₂ W hW₃; rw [SubspaceCode.subspaceDist_self] at hd; omega
  refine ⟨hcyc, hcdim, hmin, ?_⟩
  change (C₁ ∪ C₂ ∪ C₃).ncard = _
  rw [Set.ncard_union_eq hdisj12_3 (Set.toFinite _) (Set.toFinite _),
    Set.ncard_union_eq hdisj12 (Set.toFinite _) (Set.toFinite _), hcard₁, hcard₂, hcard₃]
  have hqk1 : 1 ≤ Nat.card F ^ k := Nat.one_le_pow k _ Nat.card_pos
  have hadd_q : e * (Nat.card F ^ k - 1) * (Nat.card F ^ Module.finrank F K - 1) +
      e * (Nat.card F ^ Module.finrank F K - 1) =
      e * Nat.card F ^ k * (Nat.card F ^ Module.finrank F K - 1) := by
    have hsplit : e * ((Nat.card F ^ k - 1) + 1) * (Nat.card F ^ Module.finrank F K - 1) =
        e * Nat.card F ^ k * (Nat.card F ^ Module.finrank F K - 1) := by
      rw [Nat.sub_add_cancel hqk1]
    linear_combination hsplit
  rw [hadd_q]

/-- Existence of a cyclic constant-dimension-$k$ code realizing Theorem 3.4
over $\mathbb{F}_{q^n}$ for any prime power $q = p^m$, $k \ge 2$, and $n = rk$ with $r > 2$. -/
theorem exists_theorem3_4_code (p : ℕ) [Fact p.Prime] {m k r : ℕ}
    (hm : 1 ≤ m) (hk : 2 ≤ k) (hr : 2 < r) :
    let q := p ^ m
    let n := r * k
    let e := (r + 1) / 2 - 1
    ∃ (K : Type) (_ : Field K) (_ : Finite K) (_ : Algebra (ZMod p) K)
      (F : IntermediateField (ZMod p) K) (C : Set (Submodule F K)),
      Nat.card F = q ∧
      Module.finrank F K = n ∧
      IsCyclicSubspaceCode F K C ∧
      SubspaceCode.IsConstantDimCode k C ∧
      HasMinSubspaceDist (2 * k - 2) C ∧
      C.ncard = e * q ^ k * (q ^ n - 1) + (q ^ n - 1) / (q ^ k - 1) := by
  intro q n e
  obtain ⟨K, _, _, _, F, E, hcard_F, hfin_E, hfin_EK, hfin_FK, γ, poly, hp_irr, hp_deg, hp_eval⟩ :=
    exists_fieldTower_and_irreducible_root p (m := m) (k := k) (r := r) hm (by omega) (by omega)
  have hlin := linearIndependent_powers_of_root_irreducible hfin_EK ⟨poly, hp_irr, hp_deg, hp_eval⟩
  obtain ⟨T, hT⟩ := exists_isPowTransversal F E
  obtain ⟨hcyc, hcdim, hmin, hcard⟩ := theorem3_4 hfin_E hk hr hfin_EK hlin hT
  rw [hcard_F, hfin_FK] at hcard
  exact ⟨K, inferInstance, inferInstance, inferInstance, F, _,
    hcard_F, hfin_FK, hcyc, hcdim, hmin, hcard⟩

/-- Lower bound on the extremal constant-dimension code size $A_q(rk, k, 2k - 2)$ from
Theorem 3.4. -/
theorem theorem3_4_le_maxCodeCard {k r : ℕ} (hk : 2 ≤ k) (hr : 2 < r)
    (hrk : Module.finrank F K = r * k) [Finite K] :
    let q := Nat.card F
    let n := Module.finrank F K
    let e := (r + 1) / 2 - 1
    e * q ^ k * (q ^ n - 1) + (q ^ n - 1) / (q ^ k - 1) ≤
      SubspaceCode.maxCodeCard F K k (2 * k - 2) := by
  intro q n e
  obtain ⟨E, γ, T, hfin_E, hfin_EK, hlin, hT⟩ :=
    exists_subfield_tower_basis F K (by omega) hrk
  obtain ⟨_, hcdim, hmin, hcard⟩ := theorem3_4 hfin_E hk hr hfin_EK hlin hT
  rw [← hcard]
  exact hcdim.ncard_le_maxCodeCard hmin.1

/-- **Example 3.5**: for $q = 4$, $k = 5$, $r = 3$ ($n = 15$, $e = 1$), Theorem 3.4 yields a
cyclic constant-dimension-$5$ code of minimum subspace distance $8$ and size
$1099512676353 = 4^5(4^{15} - 1) + \frac{4^{15} - 1}{4^5 - 1} \le A_4(15, 5, 8)$. -/
theorem example3_5 [Finite K] (hq : Nat.card F = 4) (hn : Module.finrank F K = 15) :
    1099512676353 ≤ SubspaceCode.maxCodeCard F K 5 (2 * 5 - 2) := by
  have hbound := theorem3_4_le_maxCodeCard (F := F) (K := K) (k := 5) (r := 3)
    (by omega) (by omega) (by omega)
  simpa [hq, hn] using hbound

end Theorem3_4AndExample3_5

end Papers.arxiv_2305_13913
