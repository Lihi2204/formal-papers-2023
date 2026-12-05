module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jorge Caravantes, J. Rafael Sendra, David
   Sevilla, Carlos Villarino, "Sufficient conditions for the surjectivity of radical curve
   parametrizations", arXiv:2303.00368, https://arxiv.org/abs/2303.00368, DOI:
   https://doi.org/10.1016/j.jalgebra.2023.11.004. Original paper copyright (c) 2024 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Localization.FractionRing
public import Papers.arxiv_2303_00368.ProjectiveElimination
public import Papers.arxiv_2303_00368.MainTheorem

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# Missing Points, Indetermination Loci, and Lifting Obstructions

Formalizes the missing-point finiteness, indetermination-locus classification, lifting
obstructions, and nodal-tower counterexample from `main.tex` under
standard Lean axioms; the tower-index and Bézout-type cardinality bounds (Remark
`\label{rem:cota1bis}`) are formalized in `Papers.«arxiv-2303.00368».TowerDegreeBounds`:

* **Indetermination locus classification** (Remark L630–639):
  `RadicalParam.zeroLocus_indetIdeal_eq_empty_iff`,
  `RadicalParam.finite_zeroLocus_indetIdeal_of_forall_minimalPrimes`,
  `RadicalParam.finite_zeroLocus_indetIdeal_of_isPrime`.
* **Finiteness of missing points** (Section 2, L202):
  `RadicalParam.finite_projAP_diff_XP`, `RadicalParam.missingPoints_finite`.
* **Indetermination lifting and nodal-tower counterexample** (Remark `\label{rem:cota2}`,
  L780–782, Erratum 3): `RadicalParam.exists_mem_zeroLocus_indetIdeal_of_mem_AP_not_lift`,
  `RadicalParam.projAP_diff_XP_subset_proj_indetIdeal`, `nodalTower`, `nodalParam`,
  `rem_cota2_cardinality_counterexample`.
-/

namespace Papers.arxiv_2303_00368

open MvPolynomial

public section

/-! ### 1. Shared algebraic helpers for tower integrality, function fields, and finite fibers -/

section SharedHelpers

variable {m : ℕ} (T : RadicalTower m)

/-- Every radical variable `Δ_j` occurring in `T.g i` satisfies `j < i`. -/
theorem lt_of_mem_support_g {i j : Fin m} {d : TowerVar m →₀ ℕ}
    (hd : d ∈ (T.g i).support) (hj : TowerVar.delta j ∈ d.support) : j < i := by
  by_contra hge
  exact (Finsupp.mem_support_iff.mp hj) (Nat.eq_zero_of_le_zero
    ((degreeOf_le_iff.mp (T.g_vars i j (le_of_not_gt hge)).le) d hd))

private lemma isIntegral_delta_of_tower_aux {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (φ : MvPolynomial (TowerVar m) ℂ →+* B)
    (hE : ∀ i : Fin m, φ (T.E i) = 0)
    (hC : ∀ c : ℂ, ∃ a : A, algebraMap A B a = φ (C c))
    (ht : ∃ a : A, algebraMap A B a = φ (X .t)) :
    ∀ k : ℕ, ∀ i : Fin m, i.1 < k → IsIntegral A (φ (X (.delta i)))
  | 0, _, hi => absurd hi (Nat.not_lt_zero _)
  | k + 1, i, hi => by
    let sub : Subalgebra A B := Algebra.adjoin A {b | ∃ j : Fin m, j < i ∧ b = φ (X (.delta j))}
    have _ : Algebra.IsIntegral A sub := Algebra.IsIntegral.adjoin fun _ ⟨j, hji, h⟩ ↦
      h ▸ isIntegral_delta_of_tower_aux φ hE hC ht k j (lt_of_lt_of_le hji (Nat.lt_succ_iff.mp hi))
    have hg_mem : φ (T.g i) ∈ sub := by
      rw [(T.g i).as_sum, map_sum]; refine sum_mem fun d hd ↦ ?_
      rw [monomial_eq, map_mul, map_finsuppProd]
      obtain ⟨ac, hac⟩ := hC ((T.g i).coeff d)
      refine mul_mem (hac ▸ Subalgebra.algebraMap_mem sub ac) (prod_mem fun v hv ↦ ?_)
      dsimp only; rw [map_pow]; refine pow_mem ?_ _
      cases v with
      | t => obtain ⟨at0, hat0⟩ := ht; exact hat0 ▸ Subalgebra.algebraMap_mem sub at0
      | delta j => exact Algebra.subset_adjoin ⟨j, lt_of_mem_support_g T hd hv, rfl⟩
    let gSub : sub := ⟨φ (T.g i), hg_mem⟩
    have hpow : φ (X (.delta i)) ^ T.e i = (gSub : B) := by
      have h0 := hE i; rw [RadicalTower.E_def, map_sub, map_pow] at h0; exact sub_eq_zero.mp h0
    refine isIntegral_trans (φ (X (.delta i))) ⟨Polynomial.X ^ T.e i - Polynomial.C gSub,
      Polynomial.monic_X_pow_sub_C gSub (T.e_pos i).ne', ?_⟩
    simp [Polynomial.eval₂_sub, Polynomial.eval₂_X_pow, Polynomial.eval₂_C, gSub, hpow]

/-- Any ring homomorphism vanishing on `T.E` sending `ℂ` and `t` into a subalgebra `A`
makes the image of every polynomial integral over `A`. -/
theorem isIntegral_of_tower_ringHom {A B : Type*} [CommRing A] [CommRing B]
    [Algebra A B] (φ : MvPolynomial (TowerVar m) ℂ →+* B)
    (hE : ∀ i : Fin m, φ (T.E i) = 0)
    (hC : ∀ c : ℂ, ∃ a : A, algebraMap A B a = φ (C c))
    (ht : ∃ a : A, algebraMap A B a = φ (X .t))
    (f : MvPolynomial (TowerVar m) ℂ) : IsIntegral A (φ f) := by
  induction f using MvPolynomial.induction_on with
  | C c => obtain ⟨a, ha⟩ := hC c; exact ha ▸ isIntegral_algebraMap
  | add p q hp hq => rw [map_add]; exact hp.add hq
  | mul_X p v hp =>
    rw [map_mul]; refine hp.mul ?_
    cases v with
    | t => obtain ⟨a, ha⟩ := ht; exact ha ▸ isIntegral_algebraMap
    | delta i => exact isIntegral_delta_of_tower_aux T φ hE hC ht m i i.2

private lemma exists_coeff_zero_ne_zero_of_aeval_eq_zero {A R : Type*} [CommRing A] [Nontrivial A]
    [CommRing R] [IsDomain R] [Algebra A R] {x : R} (hx : x ≠ 0) :
    ∀ n : ℕ, ∀ P : Polynomial A, P.natDegree ≤ n → P ≠ 0 → Polynomial.aeval x P = 0 →
      ∃ Q : Polynomial A, Q.coeff 0 ≠ 0 ∧ Polynomial.aeval x Q = 0
  | 0, P, hdeg, hPne, hPeval => ⟨P, fun h0 ↦ hPne (by
    rw [Polynomial.eq_C_of_natDegree_eq_zero (Nat.eq_zero_of_le_zero hdeg), h0, map_zero]), hPeval⟩
  | n + 1, P, hdeg, hPne, hPeval => by
    by_cases h0 : P.coeff 0 = 0
    · obtain ⟨Q, hPQ⟩ := Polynomial.X_dvd_iff.mpr h0
      have hQne : Q ≠ 0 := fun h ↦ hPne (by rw [hPQ, h, mul_zero])
      have hQeval : Polynomial.aeval x Q = 0 := by
        rw [hPQ, map_mul, Polynomial.aeval_X] at hPeval
        exact (mul_eq_zero.mp hPeval).resolve_left hx
      have hQdeg : Q.natDegree ≤ n := by
        have h1 : P.natDegree = Q.natDegree + 1 := by rw [hPQ, Polynomial.natDegree_X_mul hQne]
        omega
      exact exists_coeff_zero_ne_zero_of_aeval_eq_zero hx n Q hQdeg hQne hQeval
    · exact ⟨P, h0, hPeval⟩

private lemma exists_liftTPoly_mem_sup_of_notMem_minimalPrime
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    {f : MvPolynomial (TowerVar m) ℂ} (hf : f ∉ 𝔭) :
    ∃ c₀ : Polynomial ℂ, c₀ ≠ 0 ∧ liftTPoly m c₀ ∈ 𝔭 ⊔ Ideal.span {f} := by
  have : 𝔭.IsPrime := h𝔭.1.1
  let R := MvPolynomial (TowerVar m) ℂ ⧸ 𝔭
  let mkR : MvPolynomial (TowerVar m) ℂ →+* R := Ideal.Quotient.mk 𝔭
  let _ : Algebra (Polynomial ℂ) R := (mkR.comp (liftTPoly m).toRingHom).toAlgebra
  obtain ⟨P, hPmon, hPeval⟩ := isIntegral_of_tower_ringHom T mkR
    (fun i ↦ (Ideal.Quotient.eq_zero_iff_mem).mpr (h𝔭.1.2 (T.E_mem_ideal i)))
    (fun c ↦ ⟨Polynomial.C c, by change mkR (liftTPoly m (Polynomial.C c)) = mkR (C c); simp⟩)
    ⟨Polynomial.X, by change mkR (liftTPoly m Polynomial.X) = mkR (X .t); simp⟩ f
  have hmk_ne : mkR f ≠ 0 := fun h0 ↦ hf ((Ideal.Quotient.eq_zero_iff_mem).mp h0)
  obtain ⟨Q, hQ0, hQeval⟩ := exists_coeff_zero_ne_zero_of_aeval_eq_zero hmk_ne P.natDegree P
    le_rfl hPmon.ne_zero (by simpa [Polynomial.aeval_def] using hPeval)
  obtain ⟨Q', hQ'⟩ := Polynomial.X_dvd_iff.mpr
    (show (Q - Polynomial.C (Q.coeff 0)).coeff 0 = 0 by simp)
  have hQeq : Q = Polynomial.C (Q.coeff 0) + Polynomial.X * Q' := by linear_combination hQ'
  obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := 𝔭) (Polynomial.aeval (mkR f) Q')
  have hsum : mkR (liftTPoly m (Q.coeff 0) + f * g) = 0 := by
    rw [map_add, map_mul]
    change algebraMap (Polynomial ℂ) R (Q.coeff 0) + mkR f * Ideal.Quotient.mk 𝔭 g = 0
    rw [hQeq, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X, ← hg] at hQeval
    exact hQeval
  refine ⟨Q.coeff 0, hQ0, ?_⟩
  rw [show liftTPoly m (Q.coeff 0) = (liftTPoly m (Q.coeff 0) + f * g) - g * f by ring]
  exact Submodule.sub_mem _ (Ideal.mem_sup_left ((Ideal.Quotient.eq_zero_iff_mem).mp hsum))
    (Ideal.mem_sup_right (Ideal.mul_mem_left _ g (Ideal.subset_span (Set.mem_singleton f))))

private lemma finite_tower_of_finite_t {Z : Set (TowerVar m → ℂ)}
    (hE : ∀ v ∈ Z, ∀ i : Fin m, aeval v (T.E i) = 0)
    (ht : ((fun v : TowerVar m → ℂ ↦ v .t) '' Z).Finite) : Z.Finite := by
  classical
  have hdelta : ∀ k : ℕ, ∀ i : Fin m, i.1 < k →
      ((fun v : TowerVar m → ℂ ↦ v (.delta i)) '' Z).Finite := by
    intro k; induction k with
    | zero => intro _ hi; exact absurd hi (Nat.not_lt_zero _)
    | succ k ih =>
      intro i hi
      let F : TowerVar m → Set ℂ := fun w ↦ match w with
        | .t => (fun v : TowerVar m → ℂ ↦ v .t) '' Z
        | .delta j => if j < i then (fun v : TowerVar m → ℂ ↦ v (.delta j)) '' Z else {0}
      have hF_fin : ∀ w : TowerVar m, (F w).Finite := by
        rintro (_ | j)
        · exact ht
        · dsimp only [F]; split_ifs with hji
          · exact ih j (lt_of_lt_of_le hji (Nat.lt_succ_iff.mp hi))
          · exact Set.finite_singleton 0
      let G : Set ℂ := (fun u ↦ aeval u (T.g i)) '' Set.univ.pi F
      have hsub : (fun v : TowerVar m → ℂ ↦ v (.delta i)) '' Z ⊆
          ⋃ c ∈ G, {z : ℂ | z ^ T.e i = c} := by
        rintro _ ⟨v, hv, rfl⟩
        let u : TowerVar m → ℂ := fun w ↦ match w with
          | .t => v .t | .delta j => if j < i then v (.delta j) else 0
        have huB : u ∈ Set.univ.pi F := by
          rintro (_ | j) _
          · exact ⟨v, hv, rfl⟩
          · dsimp only [u, F]
            split_ifs with hji
            · exact ⟨v, hv, rfl⟩
            · exact Set.mem_singleton 0
        have hgu : aeval v (T.g i) = aeval u (T.g i) := by
          rw [(T.g i).as_sum, map_sum, map_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
          rw [aeval_monomial, aeval_monomial]; congr 1; refine Finsupp.prod_congr fun w hw ↦ ?_
          congr 1; cases w with | t => rfl | delta j => simp [u, lt_of_mem_support_g T hd hw]
        refine Set.mem_biUnion (x := aeval u (T.g i)) (⟨u, huB, rfl⟩ : aeval u (T.g i) ∈ G) ?_
        have h0 := hE v hv i; rw [RadicalTower.E_def, map_sub, map_pow, aeval_X, hgu] at h0
        exact sub_eq_zero.mp h0
      refine (((Set.Finite.pi hF_fin).image _).biUnion fun c _ ↦ ?_).subset hsub
      let q : Polynomial ℂ := Polynomial.X ^ T.e i - Polynomial.C c
      have hq_ne : q ≠ 0 := (Polynomial.monic_X_pow_sub_C c (T.e_pos i).ne').ne_zero
      have hroot : {z : ℂ | z ^ T.e i = c} = (q.roots.toFinset : Set ℂ) := by
        ext z; simp [q, Polynomial.mem_roots hq_ne, Polynomial.IsRoot, sub_eq_zero]
      rw [hroot]; exact Finset.finite_toSet _
  have hcoord : ∀ w : TowerVar m, ((fun v : TowerVar m → ℂ ↦ v w) '' Z).Finite := by
    rintro (_ | i)
    · exact ht
    · exact hdelta m i i.2
  have hpi : Z ⊆ Set.univ.pi (fun w : TowerVar m ↦ (fun v : TowerVar m → ℂ ↦ v w) '' Z) :=
    fun v hv w _ ↦ ⟨v, hv, rfl⟩
  exact (Set.Finite.pi hcoord).subset hpi

/-- Total ring of fractions `FractionRing (ℂ[t, Δ] ⧸ 𝔭)` attached to an ideal `𝔭` (the function
field when `𝔭` is prime). -/
abbrev towerFrac (m : ℕ) (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) :=
  FractionRing (MvPolynomial (TowerVar m) ℂ ⧸ 𝔭)

/-- Canonical `ℂ`-algebra map `ℂ[t, Δ] →ₐ[ℂ] FractionRing (ℂ[t, Δ] ⧸ 𝔭)`. -/
noncomputable def toTowerFrac (m : ℕ) (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) :
    MvPolynomial (TowerVar m) ℂ →ₐ[ℂ] towerFrac m 𝔭 :=
  (IsScalarTower.toAlgHom ℂ (MvPolynomial (TowerVar m) ℂ ⧸ 𝔭) _).comp (Ideal.Quotient.mkₐ ℂ 𝔭)

theorem toTowerFrac_def (m : ℕ) (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ))
    (f : MvPolynomial (TowerVar m) ℂ) :
    toTowerFrac m 𝔭 f =
      algebraMap (MvPolynomial (TowerVar m) ℂ ⧸ 𝔭) (towerFrac m 𝔭)
        (Ideal.Quotient.mk 𝔭 f) := by
  rfl

/-- `toTowerFrac m 𝔭 f = 0` iff `f ∈ 𝔭`. -/
theorem toTowerFrac_eq_zero_iff (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ))
    (f : MvPolynomial (TowerVar m) ℂ) : toTowerFrac m 𝔭 f = 0 ↔ f ∈ 𝔭 := by
  change algebraMap (MvPolynomial (TowerVar m) ℂ ⧸ 𝔭) (towerFrac m 𝔭)
      (Ideal.Quotient.mk 𝔭 f) = 0 ↔ f ∈ 𝔭
  rw [← Ideal.Quotient.eq_zero_iff_mem]; exact map_eq_zero_iff _ (IsFractionRing.injective _ _)

private lemma toTowerFrac_liftTPoly_injective {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)}
    (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes) :
    Function.Injective ((toTowerFrac m 𝔭).toRingHom.comp (liftTPoly m).toRingHom) := by
  rw [injective_iff_map_eq_zero]; intro p hp
  have hcomap : p ∈ 𝔭.comap (liftTPoly m).toRingHom := (toTowerFrac_eq_zero_iff 𝔭 _).mp hp
  rwa [T.comap_liftTPoly_eq_bot_of_mem_minimalPrimes h𝔭, Ideal.mem_bot] at hcomap

/-- In `towerFrac m 𝔭` for a minimal prime `𝔭` of `T.ideal`, `t` is nonzero. -/
theorem toTowerFrac_X_t_ne_zero {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)}
    (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes) : toTowerFrac m 𝔭 (X .t) ≠ 0 := fun h0 ↦
  Polynomial.X_ne_zero (toTowerFrac_liftTPoly_injective T h𝔭 (by
    change toTowerFrac m 𝔭 (liftTPoly m Polynomial.X) = toTowerFrac m 𝔭 (liftTPoly m 0)
    rw [liftTPoly_X, map_zero, map_zero]; exact h0))

/-- Field embedding `ℂ(t) →+* FractionRing (ℂ[t, Δ] ⧸ 𝔭)` attached to a minimal prime `𝔭`. -/
noncomputable def ratFuncToTowerFrac {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes) : RatFunc ℂ →+* towerFrac m 𝔭 :=
  IsFractionRing.lift (toTowerFrac_liftTPoly_injective T h𝔭)

/-- `ratFuncToTowerFrac` extends `toTowerFrac m 𝔭 ∘ liftTPoly m` from `ℂ[t]` to `ℂ(t)`. -/
theorem ratFuncToTowerFrac_algebraMap {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes) (p : Polynomial ℂ) :
    ratFuncToTowerFrac T h𝔭 (algebraMap (Polynomial ℂ) (RatFunc ℂ) p) =
      toTowerFrac m 𝔭 (liftTPoly m p) :=
  IsFractionRing.lift_algebraMap (toTowerFrac_liftTPoly_injective T h𝔭) p

/-- For every minimal prime `𝔭` of `T.ideal`, `towerFrac m 𝔭` is finite-dimensional over
`ℂ(t)`. -/
theorem finiteDimensional_towerFrac {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime]
    (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes) :
    let _ : Algebra (RatFunc ℂ) (towerFrac m 𝔭) := (ratFuncToTowerFrac T h𝔭).toAlgebra
    FiniteDimensional (RatFunc ℂ) (towerFrac m 𝔭) := by
  let L := towerFrac m 𝔭
  let _ : Algebra (RatFunc ℂ) L := (ratFuncToTowerFrac T h𝔭).toAlgebra
  let δ : Fin m → L := fun k ↦ toTowerFrac m 𝔭 (X (.delta k))
  have heval_eq : RadicalTower.evalTowerRatFunc L δ = (toTowerFrac m 𝔭).toRingHom := by
    apply MvPolynomial.ringHom_ext
    · intro c; rw [RadicalTower.evalTowerRatFunc_C]
      exact (ratFuncToTowerFrac_algebraMap T h𝔭 (Polynomial.C c)).trans (by rw [liftTPoly_C]; rfl)
    · rintro (_ | k)
      · rw [RadicalTower.evalTowerRatFunc_X_t]
        exact (ratFuncToTowerFrac_algebraMap T h𝔭 Polynomial.X).trans (by rw [liftTPoly_X]; rfl)
      · rw [RadicalTower.evalTowerRatFunc_X_delta]; rfl
  let K : IntermediateField (RatFunc ℂ) L := IntermediateField.adjoin (RatFunc ℂ) (Set.range δ)
  have htoL_K (f : MvPolynomial (TowerVar m) ℂ) : toTowerFrac m 𝔭 f ∈ K := by
    induction f using MvPolynomial.induction_on with
    | C c =>
      change (toTowerFrac m 𝔭).toRingHom (C c) ∈ K
      rw [← heval_eq, RadicalTower.evalTowerRatFunc_C]; exact IntermediateField.algebraMap_mem K _
    | add a b ha hb => rw [map_add]; exact add_mem ha hb
    | mul_X a v ha =>
      rw [map_mul]; refine mul_mem ha ?_
      cases v with
      | t =>
        change (toTowerFrac m 𝔭).toRingHom (X .t) ∈ K
        rw [← heval_eq, RadicalTower.evalTowerRatFunc_X_t]
        exact IntermediateField.algebraMap_mem K _
      | delta k => exact IntermediateField.subset_adjoin _ _ ⟨k, rfl⟩
  have hKtop : K = ⊤ := eq_top_iff.mpr fun z _ ↦ by
    obtain ⟨⟨r, s⟩, hz⟩ :=
      IsLocalization.surj (nonZeroDivisors (MvPolynomial (TowerVar m) ℂ ⧸ 𝔭)) z
    obtain ⟨f, rfl⟩ := Ideal.Quotient.mk_surjective (I := 𝔭) r
    obtain ⟨g, hg⟩ := Ideal.Quotient.mk_surjective (I := 𝔭) s.1
    have hz_eq : z = toTowerFrac m 𝔭 f / toTowerFrac m 𝔭 g := by
      rw [eq_div_iff (by
        change algebraMap _ L (Ideal.Quotient.mk 𝔭 g) ≠ 0; rw [hg]
        exact mt (map_eq_zero_iff _ (IsFractionRing.injective _ _)).mp
          (nonZeroDivisors.ne_zero s.2))]
      change z * algebraMap _ L (Ideal.Quotient.mk 𝔭 g) =
        algebraMap _ L (Ideal.Quotient.mk 𝔭 f); rw [hg]; exact hz
    rw [hz_eq]; exact div_mem (htoL_K f) (htoL_K g)
  have _ : FiniteDimensional (RatFunc ℂ) K :=
    IntermediateField.finiteDimensional_adjoin fun _ ⟨k, hk⟩ ↦
      hk ▸ isAlgebraic_iff_isIntegral.mp (T.isAlgebraic_of_tower L (fun j ↦ by
        rw [heval_eq]; exact (toTowerFrac_eq_zero_iff 𝔭 _).mpr (h𝔭.1.2 (T.E_mem_ideal j))) k)
  exact Module.Finite.equiv ((IntermediateField.equivOfEq hKtop).trans
    (IntermediateField.topEquiv (F := RatFunc ℂ) (E := L))).toLinearEquiv

end SharedHelpers

/-! ### 2. Remark L630–639: Indetermination locus `V(I_i(P))` -/

namespace RadicalParam

variable {m n : ℕ} {T : RadicalTower m}

/-- **Remark L630–639 (empty indetermination locus)**: by Hilbert's Nullstellensatz, the
indetermination locus `V(I_i(P))` is empty if and only if `I_i(P) = ⊤`. -/
theorem zeroLocus_indetIdeal_eq_empty_iff (P : RadicalParam T n) (i : Fin n) :
    MvPolynomial.zeroLocus ℂ (P.indetIdeal i) = ∅ ↔ P.indetIdeal i = ⊤ := by
  rw [← Set.not_nonempty_iff_eq_empty, MvPolynomial.zeroLocus_nonempty_iff, not_not]

/-- **Remark L630–639 (finite indetermination locus)**: if `q_i` does not belong to any minimal
prime of `T.ideal`, then `V(I_i(P))` is finite. -/
theorem finite_zeroLocus_indetIdeal_of_forall_minimalPrimes (P : RadicalParam T n) (i : Fin n)
    (hq : ∀ 𝔭 ∈ T.ideal.minimalPrimes, P.q i ∉ 𝔭) :
    Set.Finite (MvPolynomial.zeroLocus ℂ (P.indetIdeal i)) := by
  have hsub : MvPolynomial.zeroLocus ℂ (P.indetIdeal i) ⊆
      ⋃ 𝔭 ∈ T.ideal.minimalPrimes,
        MvPolynomial.zeroLocus ℂ 𝔭 ∩ {v : TowerVar m → ℂ | aeval v (P.q i) = 0} := by
    intro v hv
    have hT : v ∈ MvPolynomial.zeroLocus ℂ T.ideal :=
      MvPolynomial.zeroLocus_anti_mono (by rw [P.indetIdeal_def]; exact le_sup_left) hv
    rw [MvPolynomial.zeroLocus_eq_biUnion_minimalPrimes] at hT
    obtain ⟨𝔭, h𝔭, hv𝔭⟩ := Set.mem_iUnion₂.mp hT
    exact Set.mem_biUnion h𝔭 ⟨hv𝔭, (MvPolynomial.mem_zeroLocus_iff.mp hv) (P.q i)
      (by rw [P.indetIdeal_def]; exact Ideal.mem_sup_right (Ideal.subset_span (by simp)))⟩
  refine ((MvPolynomial.finite_minimalPrimes T.ideal).biUnion fun 𝔭 h𝔭 ↦ ?_).subset hsub
  obtain ⟨c₀, hc₀_ne, hc₀_mem⟩ :=
    exists_liftTPoly_mem_sup_of_notMem_minimalPrime T h𝔭 (hq 𝔭 h𝔭)
  refine finite_tower_of_finite_t T (fun v hv k ↦ (MvPolynomial.mem_zeroLocus_iff.mp hv.1) _
    (h𝔭.1.2 (T.E_mem_ideal k))) ((Finset.finite_toSet c₀.roots.toFinset).subset ?_)
  rintro _ ⟨v, ⟨hv𝔭, hvq⟩, rfl⟩
  rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hc₀_ne, Polynomial.IsRoot]
  obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc₀_mem
  obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
  have h0 : aeval v (liftTPoly m c₀) = 0 := by
    rw [← hab, map_add, map_mul, (MvPolynomial.mem_zeroLocus_iff.mp hv𝔭) a ha, hvq, zero_mul,
      add_zero]
  have hcomp : (aeval (R := ℂ) v).comp (liftTPoly m) = Polynomial.aeval (v .t) := by
    apply Polynomial.algHom_ext; simp
  simpa [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using
    (AlgHom.congr_fun hcomp c₀).symm.trans h0

/-- **Remark L630–639 (prime tower ideal)**: if `T.ideal` is prime and `q_i` is in normal form,
then the indetermination locus `V(I_i(P))` is finite. -/
theorem finite_zeroLocus_indetIdeal_of_isPrime (P : RadicalParam T n) (i : Fin n)
    (hprime : T.ideal.IsPrime) (hnf : T.normalForm (P.q i) = P.q i) :
    Set.Finite (MvPolynomial.zeroLocus ℂ (P.indetIdeal i)) := by
  refine P.finite_zeroLocus_indetIdeal_of_forall_minimalPrimes i fun 𝔭 h𝔭 hq_mem ↦ ?_
  have hEq : 𝔭 = T.ideal := le_antisymm (h𝔭.2 ⟨hprime, le_rfl⟩ h𝔭.1.2) h𝔭.1.2
  rw [hEq, ← T.normalForm_eq_zero_iff, hnf] at hq_mem; exact P.q_ne_zero i hq_mem

/-! ### 3. Component decomposition, generic map, and finiteness of missing points (L202) -/

/-- Component of `π_z(DP)` lying over a minimal prime `𝔭` of `T.ideal`. -/
def towerComp (P : RadicalParam T n) (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) :
    Set (APVar m n → ℂ) :=
  {y | (∀ g ∈ 𝔭, aeval (fun v ↦ y (Sum.inl v)) g = 0) ∧
    aeval (fun v ↦ y (Sum.inl v)) P.towerLcm ≠ 0 ∧
    ∀ j : Fin n, y (Sum.inr j) =
      aeval (fun v ↦ y (Sum.inl v)) (P.p j) / aeval (fun v ↦ y (Sum.inl v)) (P.q j)}

theorem towerComp_def (P : RadicalParam T n) (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) :
    P.towerComp 𝔭 =
      {y | (∀ g ∈ 𝔭, aeval (fun v ↦ y (Sum.inl v)) g = 0) ∧
        aeval (fun v ↦ y (Sum.inl v)) P.towerLcm ≠ 0 ∧
        ∀ j : Fin n, y (Sum.inr j) =
          aeval (fun v ↦ y (Sum.inl v)) (P.p j) / aeval (fun v ↦ y (Sum.inl v)) (P.q j)} := by
  rfl

private lemma aeval_E_eq_zero_of_mem_AP (P : RadicalParam T n) {y : APVar m n → ℂ}
    (hy : y ∈ P.AP) (k : Fin m) : aeval (fun v ↦ y (Sum.inl v)) (T.E k) = 0 := by
  have hmem : rename Sum.inl (T.E k) ∈ MvPolynomial.vanishingIdeal ℂ P.AP := by
    rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, rename_rename,
      MvPolynomial.mem_vanishingIdeal_iff]
    intro pt hpt; rw [aeval_rename]; exact ((P.mem_DP_iff pt).mp hpt).2.1 k
  simpa [aeval_rename, Function.comp_def] using (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) y hy

private lemma aeval_pq_eq_zero_of_mem_AP (P : RadicalParam T n) {y : APVar m n → ℂ}
    (hy : y ∈ P.AP) (j : Fin n) :
    aeval (fun v ↦ y (Sum.inl v)) (P.p j) -
      y (Sum.inr j) * aeval (fun v ↦ y (Sum.inl v)) (P.q j) = 0 := by
  have hmem : rename Sum.inl (P.p j) - X (Sum.inr j) * rename Sum.inl (P.q j) ∈
      MvPolynomial.vanishingIdeal ℂ P.AP := by
    rw [P.vanishingIdeal_AP_eq_comap, Ideal.mem_comap, MvPolynomial.mem_vanishingIdeal_iff]
    intro pt hpt
    rw [map_sub, map_mul, rename_X, rename_rename, rename_rename, map_sub, map_mul, aeval_X,
      aeval_rename, aeval_rename]
    exact ((P.mem_DP_iff pt).mp hpt).2.2 j
  have h0 := (MvPolynomial.mem_vanishingIdeal_iff.mp hmem) y hy
  rwa [map_sub, map_mul, aeval_X, aeval_rename, aeval_rename] at h0

/-- `π_z(DP)` decomposes as the finite union of components `P.towerComp 𝔭` over minimal
primes `𝔭` of `T.ideal` not containing `P.towerLcm`. -/
theorem projDP_eq_biUnion_towerComp (P : RadicalParam T n) :
    (fun pt : DPVar m n → ℂ ↦ fun v : APVar m n ↦ pt (Option.some v)) '' P.DP =
      ⋃ 𝔭 ∈ {𝔭 ∈ T.ideal.minimalPrimes | P.towerLcm ∉ 𝔭}, P.towerComp 𝔭 := by
  ext y; simp only [Set.mem_image, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]; constructor
  · rintro ⟨pt, hpt, rfl⟩
    obtain ⟨hz, hE, hpq⟩ := (P.mem_DP_iff pt).mp hpt
    have hlcm : aeval (fun v ↦ pt (some (Sum.inl v))) P.towerLcm ≠ 0 := by
      intro h0; rw [h0, mul_zero, zero_sub] at hz; exact one_ne_zero (neg_eq_zero.mp hz)
    have hq := (P.aeval_towerLcm_ne_zero_iff _).mp hlcm
    have hT : T.ideal ≤ MvPolynomial.vanishingIdeal ℂ {fun v ↦ pt (some (Sum.inl v))} := by
      rw [T.ideal_def, Ideal.span_le]; rintro _ ⟨k, rfl⟩
      exact (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mpr (hE k)
    obtain ⟨𝔭, h𝔭min, h𝔭le⟩ := Ideal.exists_minimalPrimes_le hT
    have h𝔭zero : ∀ g ∈ 𝔭, aeval (fun v ↦ pt (some (Sum.inl v))) g = 0 := fun g hg ↦
      (MvPolynomial.mem_vanishingIdeal_singleton_iff _ _).mp (h𝔭le hg)
    exact ⟨𝔭, ⟨h𝔭min, fun hmem ↦ hlcm (h𝔭zero P.towerLcm hmem)⟩, h𝔭zero, hlcm, fun j ↦
      (eq_div_iff (hq j)).mpr (sub_eq_zero.mp (hpq j)).symm⟩
  · rintro ⟨𝔭, ⟨h𝔭min, _⟩, h𝔭zero, hlcm, hy⟩
    have hq := (P.aeval_towerLcm_ne_zero_iff _).mp hlcm
    refine ⟨Option.elim' (aeval (fun v ↦ y (Sum.inl v)) P.towerLcm)⁻¹ y,
      (P.mem_DP_iff _).mpr ⟨?_, fun k ↦ h𝔭zero _ (h𝔭min.1.2 (T.E_mem_ideal k)), fun j ↦ ?_⟩, rfl⟩
    · change (aeval (fun v ↦ y (Sum.inl v)) P.towerLcm)⁻¹ *
        aeval (fun v ↦ y (Sum.inl v)) P.towerLcm - 1 = 0
      rw [inv_mul_cancel₀ hlcm, sub_self]
    · change aeval (fun v ↦ y (Sum.inl v)) (P.p j) -
        y (Sum.inr j) * aeval (fun v ↦ y (Sum.inl v)) (P.q j) = 0
      rw [hy j, div_mul_cancel₀ _ (hq j), sub_self]

/-- The Zariski closure of a finite union is contained in the union of the Zariski closures.
-/
theorem zariskiClosure_biUnion_subset {σ ι : Type*} {s : Set ι} (hs : s.Finite)
    (f : ι → Set (σ → ℂ)) :
    MvPolynomial.zariskiClosure ℂ (⋃ i ∈ s, f i) ⊆
      ⋃ i ∈ s, MvPolynomial.zariskiClosure ℂ (f i) := by
  let _ := MvPolynomial.relZariskiTopology ℂ ℂ σ
  rw [← MvPolynomial.closure_relZariskiTopology_eq_zariskiClosure]
  refine closure_minimal
    (Set.iUnion₂_mono fun i _ ↦ (MvPolynomial.zariskiClosure ℂ).le_closure _)
    (hs.isClosed_biUnion fun i _ ↦ by
      rw [MvPolynomial.zariskiClosure_apply]
      exact MvPolynomial.isClosed_zeroLocus_relZariskiTopology _)

private noncomputable def clearAP (P : RadicalParam T n) (F : MvPolynomial (APVar m n) ℂ) :
    MvPolynomial (TowerVar m) ℂ :=
  ∑ d ∈ F.support,
    C (F.coeff d) * (∏ v : TowerVar m, X v ^ d (Sum.inl v)) *
      (∏ j : Fin n, P.p j ^ d (Sum.inr j) * P.q j ^ (F.degreeOf (Sum.inr j) - d (Sum.inr j)))

/-- Evaluation algebra homomorphism `ℂ[t, Δ, x] →ₐ[ℂ] towerFrac m 𝔭` sending `x_j` to
`p_j / q_j` on the component attached to `𝔭`. -/
noncomputable def apToFrac (P : RadicalParam T n)
    (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) [𝔭.IsPrime] :
    MvPolynomial (APVar m n) ℂ →ₐ[ℂ] towerFrac m 𝔭 :=
  aeval (Sum.elim (fun v ↦ toTowerFrac m 𝔭 (X v))
    (fun j ↦ toTowerFrac m 𝔭 (P.p j) / toTowerFrac m 𝔭 (P.q j)))

@[simp]
theorem apToFrac_X_inl (P : RadicalParam T n)
    (𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)) [𝔭.IsPrime] (v : TowerVar m) :
    P.apToFrac 𝔭 (X (Sum.inl v)) = toTowerFrac m 𝔭 (X v) := by
  rw [apToFrac, aeval_X]; rfl

private lemma eval_clearAP_eq {K : Type*} [Field K] [Algebra ℂ K] (P : RadicalParam T n)
    (φ : MvPolynomial (TowerVar m) ℂ →ₐ[ℂ] K)
    (hq : ∀ j : Fin n, φ (P.q j) ≠ 0) (F : MvPolynomial (APVar m n) ℂ) :
    φ (clearAP P F) =
      (∏ j : Fin n, φ (P.q j) ^ F.degreeOf (Sum.inr j)) *
        aeval (Sum.elim (fun v ↦ φ (X v)) (fun j ↦ φ (P.p j) / φ (P.q j))) F := by
  conv_rhs => arg 2; rw [F.as_sum]
  rw [map_sum, Finset.mul_sum, clearAP, map_sum]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [map_mul, map_mul, ← MvPolynomial.algebraMap_eq, AlgHom.commutes, map_prod, map_prod,
    aeval_monomial]
  have hprod : d.prod (fun w k ↦ Sum.elim (fun v ↦ φ (X v))
      (fun j ↦ φ (P.p j) / φ (P.q j)) w ^ k) =
      (∏ v : TowerVar m, φ (X v) ^ d (Sum.inl v)) *
        (∏ j : Fin n, (φ (P.p j) / φ (P.q j)) ^ d (Sum.inr j)) := by
    rw [Finsupp.prod_fintype _ _ (fun _ ↦ pow_zero _), Fintype.prod_sum_type]; rfl
  rw [hprod]
  have hmul : (∏ j : Fin n, φ (P.q j) ^ F.degreeOf (Sum.inr j)) *
      (∏ j : Fin n, (φ (P.p j) / φ (P.q j)) ^ d (Sum.inr j)) =
      ∏ j : Fin n, φ (P.p j) ^ d (Sum.inr j) *
        φ (P.q j) ^ (F.degreeOf (Sum.inr j) - d (Sum.inr j)) := by
    rw [← Finset.prod_mul_distrib]; refine Finset.prod_congr rfl fun j _ ↦ ?_
    rw [div_pow, mul_div_assoc', div_eq_iff (pow_ne_zero _ (hq j)), mul_assoc, ← pow_add,
      Nat.sub_add_cancel (le_degreeOf_of_mem_support _ hd), mul_comm]
  simp only [map_mul, map_pow]
  linear_combination
    algebraMap ℂ K (F.coeff d) * (∏ v : TowerVar m, φ (X v) ^ d (Sum.inl v)) * hmul.symm

/-- The vanishing ideal of `P.towerComp 𝔭` equals the kernel of `P.apToFrac 𝔭`. -/
theorem vanishingIdeal_towerComp_eq_ker (P : RadicalParam T n)
    {𝔭 : Ideal (MvPolynomial (TowerVar m) ℂ)} [𝔭.IsPrime] (h𝔭 : 𝔭 ∈ T.ideal.minimalPrimes)
    (hlcm : P.towerLcm ∉ 𝔭) :
    MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭) = RingHom.ker (P.apToFrac 𝔭).toRingHom := by
  let toL := toTowerFrac m 𝔭
  have hq_neL (j : Fin n) : toL (P.q j) ≠ 0 := fun h0 ↦ by
    obtain ⟨u, hu⟩ := P.dvd_towerLcm j
    exact hlcm (hu ▸ 𝔭.mul_mem_right u ((toTowerFrac_eq_zero_iff 𝔭 _).mp h0))
  ext F; rw [MvPolynomial.mem_vanishingIdeal_iff, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
    RingHom.coe_coe]; constructor
  · intro hF
    have hvan : P.towerLcm * clearAP P F ∈ 𝔭 := by
      rw [← h𝔭.1.1.radical, ← MvPolynomial.vanishingIdeal_zeroLocus_eq_radical (K := ℂ),
        MvPolynomial.mem_vanishingIdeal_iff]
      intro v hv; by_cases hvlcm : aeval v P.towerLcm = 0
      · rw [map_mul, hvlcm, zero_mul]
      · have hvq := (P.aeval_towerLcm_ne_zero_iff v).mp hvlcm
        have hclear := eval_clearAP_eq P (aeval v) hvq F
        have hFy := hF _ (⟨hv, hvlcm, fun _ ↦ rfl⟩ :
          Sum.elim v (fun j ↦ aeval v (P.p j) / aeval v (P.q j)) ∈ P.towerComp 𝔭)
        have hsum : Sum.elim (fun w ↦ aeval v (X w : MvPolynomial (TowerVar m) ℂ))
            (fun j ↦ aeval v (P.p j) / aeval v (P.q j)) =
            Sum.elim v (fun j ↦ aeval v (P.p j) / aeval v (P.q j)) := by
          funext w; cases w <;> simp
        rw [hsum, hFy, mul_zero] at hclear; rw [map_mul, hclear, mul_zero]
    have hcl0 : toL (clearAP P F) = 0 :=
      (toTowerFrac_eq_zero_iff 𝔭 _).mpr ((h𝔭.1.1.mem_or_mem hvan).resolve_left hlcm)
    rw [eval_clearAP_eq P toL hq_neL F] at hcl0
    exact (mul_eq_zero.mp hcl0).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hq_neL j))
  · intro hker y hy
    have hcl0 : toL (clearAP P F) = 0 := by
      rw [eval_clearAP_eq P toL hq_neL F]; change _ * P.apToFrac 𝔭 F = 0; rw [hker, mul_zero]
    have hvq := (P.aeval_towerLcm_ne_zero_iff _).mp hy.2.1
    have h0 : aeval (fun v ↦ y (Sum.inl v)) (clearAP P F) = 0 :=
      hy.1 _ ((toTowerFrac_eq_zero_iff 𝔭 _).mp hcl0)
    rw [eval_clearAP_eq P (aeval fun v ↦ y (Sum.inl v)) hvq F] at h0
    have hval0 := (mul_eq_zero.mp h0).resolve_left
      (Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero _ (hvq j))
    have hy_eq : Sum.elim (fun v ↦ aeval (fun w ↦ y (Sum.inl w)) (X v : MvPolynomial _ ℂ))
        (fun j ↦ aeval (fun w ↦ y (Sum.inl w)) (P.p j) /
          aeval (fun w ↦ y (Sum.inl w)) (P.q j)) = y := by
      funext w; cases w with | inl v => simp | inr j => exact (hy.2.2 j).symm
    rwa [hy_eq] at hval0

/-- **Section 2 (L202)**: `\pi(AP) \setminus X(P)` is finite. -/
theorem finite_projAP_diff_XP (P : RadicalParam T n) : Set.Finite (P.projAP \ P.XP) := by
  classical
  let M : Set (Ideal (MvPolynomial (TowerVar m) ℂ)) :=
    {𝔭 ∈ T.ideal.minimalPrimes | P.towerLcm ∉ 𝔭}
  have hMfin : M.Finite := (MvPolynomial.finite_minimalPrimes T.ideal).subset fun _ h ↦ h.1
  have hAP_sub : P.AP ⊆ ⋃ 𝔭 ∈ M, MvPolynomial.zariskiClosure ℂ (P.towerComp 𝔭) := by
    rw [P.AP_def, P.projDP_eq_biUnion_towerComp]
    exact zariskiClosure_biUnion_subset hMfin P.towerComp
  let Z : Set (APVar m n → ℂ) := {y ∈ P.AP | aeval (fun v ↦ y (Sum.inl v)) P.towerLcm = 0}
  have hsub : P.projAP \ P.XP ⊆ (fun y : APVar m n → ℂ ↦ fun j ↦ y (Sum.inr j)) '' Z := by
    rintro x ⟨⟨y, hyAP, rfl⟩, hxXP⟩; refine ⟨y, ⟨hyAP, ?_⟩, rfl⟩
    by_contra hlcm; have hq := (P.aeval_towerLcm_ne_zero_iff _).mp hlcm
    have hv : TowerVar.elim (y (Sum.inl .t)) (fun k ↦ y (Sum.inl (.delta k))) =
        fun v ↦ y (Sum.inl v) := by funext v; cases v <;> rfl
    apply hxXP; rw [P.XP_def]
    refine ⟨y (Sum.inl .t), fun k ↦ y (Sum.inl (.delta k)),
      fun k ↦ by rw [hv]; exact P.aeval_E_eq_zero_of_mem_AP hyAP k,
      fun j ↦ by rw [hv]; exact hq j, funext fun j ↦ ?_⟩
    rw [P.evalAt_def, hv, div_eq_iff (hq j)]
    exact sub_eq_zero.mp (P.aeval_pq_eq_zero_of_mem_AP hyAP j)
  have ht_fin : ((fun y : APVar m n → ℂ ↦ y (Sum.inl .t)) '' Z).Finite := by
    have hZsub : Z ⊆ ⋃ 𝔭 ∈ M, {y ∈ MvPolynomial.zariskiClosure ℂ (P.towerComp 𝔭) |
        aeval (fun v ↦ y (Sum.inl v)) P.towerLcm = 0} := fun y ⟨hyAP, hylcm⟩ ↦ by
      obtain ⟨𝔭, h𝔭M, hy𝔭⟩ := Set.mem_iUnion₂.mp (hAP_sub hyAP)
      exact Set.mem_biUnion h𝔭M ⟨hy𝔭, hylcm⟩
    have hZim : (fun y : APVar m n → ℂ ↦ y (Sum.inl .t)) '' Z ⊆
        ⋃ 𝔭 ∈ M, (fun y : APVar m n → ℂ ↦ y (Sum.inl .t)) ''
          {y ∈ MvPolynomial.zariskiClosure ℂ (P.towerComp 𝔭) |
            aeval (fun v ↦ y (Sum.inl v)) P.towerLcm = 0} := by
      rw [← Set.image_iUnion₂]; exact Set.image_mono hZsub
    refine (hMfin.biUnion fun 𝔭 ⟨h𝔭, hlcm⟩ ↦ ?_).subset hZim
    obtain ⟨c₀, hc₀_ne, hc₀_mem⟩ := exists_liftTPoly_mem_sup_of_notMem_minimalPrime T h𝔭 hlcm
    refine (Finset.finite_toSet c₀.roots.toFinset).subset ?_
    rintro _ ⟨y, ⟨hyCl, hylcm⟩, rfl⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots hc₀_ne, Polynomial.IsRoot]
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp hc₀_mem
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp hb
    have hya : aeval (fun v ↦ y (Sum.inl v)) a = 0 := by
      have hren : rename Sum.inl a ∈ MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭) := by
        rw [MvPolynomial.mem_vanishingIdeal_iff]; intro y' hy'; rw [aeval_rename]; exact hy'.1 a ha
      simpa [aeval_rename, Function.comp_def] using
        (MvPolynomial.mem_zariskiClosure_iff.mp hyCl) _ hren
    have h0 : aeval (fun v ↦ y (Sum.inl v)) (liftTPoly m c₀) = 0 := by
      rw [← hab, map_add, map_mul, hya, hylcm, zero_mul, add_zero]
    have hcomp : (aeval (R := ℂ) fun v ↦ y (Sum.inl v)).comp (liftTPoly m) =
        Polynomial.aeval (y (Sum.inl .t)) := by apply Polynomial.algHom_ext; simp
    simpa [AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using
      (AlgHom.congr_fun hcomp c₀).symm.trans h0
  obtain ⟨w, hw_ne, hw_gen, _, _, _⟩ := P.exists_principal_generators_rem_cota1
  have hw_ap (i : Fin n) : apXiTEmbed m n i (w i) ∈ MvPolynomial.vanishingIdeal ℂ P.AP := by
    have hmem : w i ∈ P.apXiTIdeal i := by
      rw [hw_gen i]; exact Ideal.subset_span (Set.mem_singleton _)
    exact hmem
  have hcoord_fin (i : Fin n) : ((fun y : APVar m n → ℂ ↦ y (Sum.inr i)) '' Z).Finite := by
    have heval_ne (t₀ : ℂ) : (w i).eval (Polynomial.C t₀) ≠ 0 := by
      intro h0; obtain ⟨g, hwg⟩ := Polynomial.dvd_iff_isRoot.mpr h0
      have hg_mem : g ∈ P.apXiTIdeal i := by
        rw [P.apXiTIdeal_def, Ideal.mem_comap, P.AP_def, MvPolynomial.vanishingIdeal_zariskiClosure,
          P.projDP_eq_biUnion_towerComp, MvPolynomial.mem_vanishingIdeal_iff]
        intro y hy; obtain ⟨𝔭, ⟨h𝔭, hlcm⟩, hy𝔭⟩ := Set.mem_iUnion₂.mp hy
        have : 𝔭.IsPrime := h𝔭.1.1
        have hw_van : apXiTEmbed m n i (w i) ∈ MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭) :=
          MvPolynomial.vanishingIdeal_anti_mono (by
            rw [P.AP_def, P.projDP_eq_biUnion_towerComp]
            exact (Set.subset_biUnion_of_mem (s := M) ⟨h𝔭, hlcm⟩).trans
              ((MvPolynomial.zariskiClosure ℂ).le_closure _)) (hw_ap i)
        rw [P.vanishingIdeal_towerComp_eq_ker h𝔭 hlcm, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
          RingHom.coe_coe, hwg, map_mul, map_sub, apXiTEmbed_X, apXiTEmbed_C, Polynomial.aeval_C,
          map_mul, map_sub, AlgHom.commutes] at hw_van
        have hlin_ne : P.apToFrac 𝔭 (X (Sum.inl .t)) - algebraMap ℂ (towerFrac m 𝔭) t₀ ≠ 0 := by
          intro hlin0
          have h1 : toTowerFrac m 𝔭 (liftTPoly m (Polynomial.X - Polynomial.C t₀)) = 0 := by
            rw [map_sub, liftTPoly_X, liftTPoly_C, map_sub, ← MvPolynomial.algebraMap_eq,
              AlgHom.commutes]
            simpa [apToFrac] using hlin0
          exact (Polynomial.monic_X_sub_C t₀).ne_zero
            (toTowerFrac_liftTPoly_injective T h𝔭 (h1.trans (map_zero _).symm))
        have hg_ker : apXiTEmbed m n i g ∈ MvPolynomial.vanishingIdeal ℂ (P.towerComp 𝔭) := by
          rw [P.vanishingIdeal_towerComp_eq_ker h𝔭 hlcm, RingHom.mem_ker, AlgHom.toRingHom_eq_coe,
            RingHom.coe_coe]
          exact (mul_eq_zero.mp hw_van).resolve_left hlin_ne
        exact (MvPolynomial.mem_vanishingIdeal_iff.mp hg_ker) y hy𝔭
      rw [hw_gen i, Ideal.mem_span_singleton] at hg_mem; obtain ⟨u, rfl⟩ := hg_mem
      have h1 : (Polynomial.X - Polynomial.C (Polynomial.C t₀)) * u = 1 :=
        mul_left_cancel₀ (hw_ne i) (by linear_combination -hwg)
      have hu_ne : u ≠ 0 := fun hu0 ↦ one_ne_zero (by rw [hu0, mul_zero] at h1; exact h1.symm)
      have hdeg := congrArg Polynomial.natDegree h1
      rw [Polynomial.natDegree_mul (Polynomial.monic_X_sub_C _).ne_zero hu_ne,
        Polynomial.natDegree_X_sub_C, Polynomial.natDegree_one] at hdeg; omega
    refine (ht_fin.biUnion fun t₀ _ ↦
      Finset.finite_toSet ((w i).eval (Polynomial.C t₀)).roots.toFinset).subset ?_
    rintro _ ⟨y, hyZ, rfl⟩
    refine Set.mem_biUnion (x := y (Sum.inl .t)) (y := y (Sum.inr i)) ⟨y, hyZ, rfl⟩ ?_
    rw [Finset.mem_coe, Multiset.mem_toFinset, Polynomial.mem_roots (heval_ne _), Polynomial.IsRoot]
    have h0 : aeval y (apXiTEmbed m n i (w i)) = 0 :=
      (MvPolynomial.mem_vanishingIdeal_iff.mp (hw_ap i)) y hyZ.1
    rw [aeval_apXiTEmbed] at h0
    have hcomm : ((w i).eval (Polynomial.C (y (Sum.inl .t)))).eval (y (Sum.inr i)) =
        ((w i).map (Polynomial.evalRingHom (y (Sum.inr i)))).eval (y (Sum.inl .t)) := by
      change Polynomial.evalRingHom (y (Sum.inr i))
          ((w i).eval₂ (RingHom.id _) (Polynomial.C (y (Sum.inl .t)))) = _
      rw [Polynomial.hom_eval₂, RingHom.comp_id, ← Polynomial.eval_map]; simp
    rw [hcomm]; exact h0
  have hpi : (fun y : APVar m n → ℂ ↦ fun j ↦ y (Sum.inr j)) '' Z ⊆
      Set.univ.pi (fun i : Fin n ↦ (fun y : APVar m n → ℂ ↦ y (Sum.inr i)) '' Z) := by
    rintro _ ⟨y, hyZ, rfl⟩ i _; exact ⟨y, hyZ, rfl⟩
  exact ((Set.Finite.pi hcoord_fin).subset hpi).subset hsub

/-- **Section 2 (L202)**: the set of missing points `\overline{X(P)} \setminus X(P)` of any
radical curve parametrization is finite. -/
theorem missingPoints_finite (P : RadicalParam T n) : Set.Finite P.missingPoints := by
  obtain ⟨_, _, _, _, hfin1, _⟩ := P.exists_principal_generators_rem_cota1
  refine (hfin1.union P.finite_projAP_diff_XP).subset fun x ⟨hxBar, hxXP⟩ ↦ ?_
  by_cases hxAP : x ∈ P.projAP
  · exact Or.inr ⟨hxAP, hxXP⟩
  · exact Or.inl ⟨hxBar, hxAP⟩

end RadicalParam

namespace RadicalParam

variable {m n : ℕ} {T : RadicalTower m}

/-! ### 4. Remark `\label{rem:cota2}` and nodal-tower counterexample (Erratum 3) -/

/-- **Remark `\label{rem:cota2}` (lifting obstruction on `AP`)**: any point `y ∈ AP` that does not
lift to `DP` has tower coordinates `(t, Δ)` in the indetermination locus `V(I_i(P))` for some
component `i`. -/
theorem exists_mem_zeroLocus_indetIdeal_of_mem_AP_not_lift (P : RadicalParam T n)
    {y : APVar m n → ℂ} (hy : y ∈ P.AP) (hnot : ¬ ∃ z : ℂ, Option.elim' z y ∈ P.DP) :
    ∃ i : Fin n, (fun v ↦ y (Sum.inl v)) ∈ MvPolynomial.zeroLocus ℂ (P.indetIdeal i) := by
  by_contra hno; push Not at hno
  have hq : ∀ i : Fin n, aeval (fun v ↦ y (Sum.inl v)) (P.q i) ≠ 0 := fun i hqi ↦ hno i <| by
    rw [P.indetIdeal_eq_span_insert, MvPolynomial.zeroLocus_span]
    rintro _ (rfl | rfl | ⟨k, rfl⟩)
    · have hpq := P.aeval_pq_eq_zero_of_mem_AP hy i; rwa [hqi, mul_zero, sub_zero] at hpq
    · exact hqi
    · exact P.aeval_E_eq_zero_of_mem_AP hy k
  have hlcm := (P.aeval_towerLcm_ne_zero_iff _).mpr hq
  refine hnot ⟨(aeval (fun v ↦ y (Sum.inl v)) P.towerLcm)⁻¹, (P.mem_DP_iff _).mpr
    ⟨?_, P.aeval_E_eq_zero_of_mem_AP hy, P.aeval_pq_eq_zero_of_mem_AP hy⟩⟩
  change (aeval (fun v ↦ y (Sum.inl v)) P.towerLcm)⁻¹ *
    aeval (fun v ↦ y (Sum.inl v)) P.towerLcm - 1 = 0
  rw [inv_mul_cancel₀ hlcm, sub_self]

/-- **Remark `\label{rem:cota2}` (projection of unliftable points)**: every point in
`\pi(AP) \setminus X(P)` is the `x`-projection of a point `y ∈ AP` whose tower coordinates lie in
`V(I_i(P))` for some `i`. -/
theorem projAP_diff_XP_subset_proj_indetIdeal (P : RadicalParam T n) {x : Fin n → ℂ}
    (hx : x ∈ P.projAP \ P.XP) :
    ∃ y ∈ P.AP, (fun j ↦ y (Sum.inr j)) = x ∧
      ∃ i : Fin n, (fun v ↦ y (Sum.inl v)) ∈ MvPolynomial.zeroLocus ℂ (P.indetIdeal i) := by
  obtain ⟨y, hyAP, rfl⟩ := hx.1
  have hnot : ¬ ∃ z : ℂ, Option.elim' z y ∈ P.DP := fun ⟨z, hz⟩ ↦
    hx.2 (by rw [← P.DP_proj_eq_XP]; exact ⟨Option.elim' z y, hz, rfl⟩)
  exact ⟨y, hyAP, rfl, P.exists_mem_zeroLocus_indetIdeal_of_mem_AP_not_lift hyAP hnot⟩

end RadicalParam

/-- Nodal cubic radical tower `E₀ = Δ₀² - t²(t + 1)` used to refute the cardinality inequality in
Remark `\label{rem:cota2}` (Erratum 3). -/
@[expose]
noncomputable def nodalTower : RadicalTower 1 :=
  RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num)
    (fun _ ↦ Polynomial.X ^ 2 * (Polynomial.X + 1)) (fun _ h0 ↦ by
      have h := congrArg (fun p : Polynomial ℂ ↦ p.eval 1) h0; norm_num at h)

theorem nodalTower_def :
    nodalTower = RadicalTower.ofUnnested (fun _ ↦ 2) (fun _ ↦ by norm_num)
      (fun _ ↦ Polynomial.X ^ 2 * (Polynomial.X + 1)) (fun _ h0 ↦ by
        have h := congrArg (fun p : Polynomial ℂ ↦ p.eval 1) h0; norm_num at h) := rfl

/-- Radical parametrization `P(t, Δ₀) = (t, Δ₀ / t)` over the nodal cubic tower `Δ₀² = t²(t + 1)`
(Erratum 3). -/
@[expose]
noncomputable def nodalParam : RadicalParam nodalTower 2 :=
  RadicalParam.mk
    (fun j : Fin 2 ↦ match j with | 0 => X (.t : TowerVar 1) | 1 => X (.delta 0 : TowerVar 1))
    (fun j : Fin 2 ↦ match j with | 0 => 1 | 1 => X (.t : TowerVar 1))
    (fun j ↦ by
      fin_cases j
      · exact one_ne_zero
      · exact MvPolynomial.X_ne_zero _)

theorem nodalParam_def :
    nodalParam = RadicalParam.mk
      (fun j : Fin 2 ↦ match j with | 0 => X (.t : TowerVar 1) | 1 => X (.delta 0 : TowerVar 1))
      (fun j : Fin 2 ↦ match j with | 0 => 1 | 1 => X (.t : TowerVar 1))
      (fun j ↦ by
        fin_cases j
        · exact one_ne_zero
        · exact MvPolynomial.X_ne_zero _) := rfl

private lemma nodalTower_e_zero : nodalTower.e 0 = 2 := rfl

private lemma nodalTower_g_zero :
    nodalTower.g 0 = X (.t : TowerVar 1) ^ 2 * (X (.t : TowerVar 1) + 1) := by
  rw [nodalTower_def, RadicalTower.ofUnnested_g, map_mul, map_pow, map_add, map_one, liftTPoly_X]

private lemma nodalTower_ideal_isPrime : nodalTower.ideal.IsPrime := by
  let e : MvPolynomial (TowerVar 1) ℂ ≃ₐ[ℂ] Polynomial (Polynomial ℂ) :=
    AlgEquiv.ofAlgHom
      (aeval fun v : TowerVar 1 ↦ match v with
        | .t => Polynomial.C Polynomial.X | .delta _ => Polynomial.X)
      (Polynomial.aevalTower (liftTPoly 1) (X (.delta 0 : TowerVar 1)))
      (by
        apply Polynomial.algHom_ext'
        · apply Polynomial.algHom_ext; simp [AlgHom.comp_apply]
        · simp [AlgHom.comp_apply])
      (by
        apply MvPolynomial.algHom_ext; rintro (_ | i)
        · simp [AlgHom.comp_apply]
        · rw [Subsingleton.elim i 0]; simp [AlgHom.comp_apply])
  let F : Polynomial (Polynomial ℂ) :=
    Polynomial.X ^ 2 - Polynomial.C (Polynomial.X ^ 2 * (Polynomial.X + 1))
  have hE_map : e (nodalTower.E 0) = F := by
    rw [RadicalTower.E_def, nodalTower_e_zero, nodalTower_g_zero]; simp [e, F]
  have hideal_map : nodalTower.ideal.map e.toRingHom = Ideal.span {F} := by
    rw [RadicalTower.ideal_def, Ideal.map_span]; congr 1; ext f
    simp only [Set.mem_image, Set.mem_range, Set.mem_singleton_iff]
    exact ⟨fun ⟨_, ⟨i, rfl⟩, hf⟩ ↦ by rw [← hf, Subsingleton.elim i 0]; exact hE_map,
      fun hf ↦ ⟨nodalTower.E 0, ⟨0, rfl⟩, hf ▸ hE_map⟩⟩
  have hF_monic : F.Monic := Polynomial.monic_X_pow_sub_C _ (by norm_num)
  have hF_irred : Irreducible F := by
    refine ⟨fun hu ↦ by
      have h1 := Polynomial.natDegree_eq_zero_of_isUnit hu
      have h2 : F.natDegree = 2 := by dsimp only [F]; rw [Polynomial.natDegree_X_pow_sub_C]
      omega, fun A B hAB ↦ ?_⟩
    have hAne : A ≠ 0 := fun h0 ↦ hF_monic.ne_zero (by rw [hAB, h0, zero_mul])
    have hBne : B ≠ 0 := fun h0 ↦ hF_monic.ne_zero (by rw [hAB, h0, mul_zero])
    have hdeg_sum : A.natDegree + B.natDegree = 2 := by
      rw [← Polynomial.natDegree_mul hAne hBne, ← hAB]
      dsimp only [F]; rw [Polynomial.natDegree_X_pow_sub_C]
    have hlc : A.leadingCoeff * B.leadingCoeff = 1 := by
      rw [← Polynomial.leadingCoeff_mul, ← hAB, hF_monic.leadingCoeff]
    have hAu : IsUnit A.leadingCoeff := isUnit_iff_exists_inv.mpr ⟨_, hlc⟩
    have hBu : IsUnit B.leadingCoeff := isUnit_iff_exists_inv'.mpr ⟨_, hlc⟩
    rcases (by omega : A.natDegree = 0 ∨ B.natDegree = 0 ∨ (A.natDegree = 1 ∧ B.natDegree = 1))
        with hA0 | hB0 | ⟨hA1, _⟩
    · left; rw [Polynomial.eq_C_of_natDegree_eq_zero hA0,
        show A.coeff 0 = A.leadingCoeff by rw [Polynomial.leadingCoeff, hA0]]
      exact hAu.map Polynomial.C
    · right; rw [Polynomial.eq_C_of_natDegree_eq_zero hB0,
        show B.coeff 0 = B.leadingCoeff by rw [Polynomial.leadingCoeff, hB0]]
      exact hBu.map Polynomial.C
    · exfalso; obtain ⟨u, hu⟩ := hAu
      let r : Polynomial ℂ := -(u⁻¹.val) * A.coeff 0
      have hA_eval : A.eval r = 0 := by
        rw [Polynomial.eq_X_add_C_of_natDegree_le_one hA1.le, Polynomial.eval_add,
          Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X, Polynomial.eval_C,
          show A.coeff 1 = u.val by rw [hu, Polynomial.leadingCoeff, hA1]]
        have hmul : u.val * r = -A.coeff 0 := by
          dsimp only [r]
          calc u.val * (-(u⁻¹.val) * A.coeff 0) = -((u.val * u⁻¹.val) * A.coeff 0) := by ring
            _ = -A.coeff 0 := by rw [← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
        rw [hmul, neg_add_cancel]
      have hsq : r ^ 2 = Polynomial.X ^ 2 * (Polynomial.X + 1) := by
        have hF_eval : F.eval r = 0 := by rw [hAB, Polynomial.eval_mul, hA_eval, zero_mul]
        dsimp only [F] at hF_eval
        rw [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X,
          Polynomial.eval_C] at hF_eval
        exact sub_eq_zero.mp hF_eval
      have hdeg_lhs : (r ^ 2).natDegree = 2 * r.natDegree := Polynomial.natDegree_pow r 2
      have hdeg_rhs : (Polynomial.X ^ 2 * (Polynomial.X + 1) : Polynomial ℂ).natDegree = 3 := by
        rw [show (Polynomial.X ^ 2 * (Polynomial.X + 1) : Polynomial ℂ) =
          Polynomial.X ^ 3 + Polynomial.X ^ 2 by ring]; compute_degree!
      rw [hsq, hdeg_rhs] at hdeg_lhs; omega
  have _ : (nodalTower.ideal.map e.toRingHom).IsPrime :=
    hideal_map ▸ (Ideal.span_singleton_prime hF_monic.ne_zero).mpr
      (UniqueFactorizationMonoid.irreducible_iff_prime.mp hF_irred)
  have hcomap : (nodalTower.ideal.map e.toRingHom).comap e.toRingHom = nodalTower.ideal := by
    ext f; rw [Ideal.mem_comap, Ideal.mem_map_iff_of_surjective e.toRingHom e.surjective]
    exact ⟨fun ⟨g, hg, hgf⟩ ↦ e.injective hgf ▸ hg, fun hf ↦ ⟨f, hf, rfl⟩⟩
  rw [← hcomap]; exact Ideal.IsPrime.comap e.toRingHom

/-- **Erratum 3 (`\label{rem:cota2}`, L780–782)**: over the irreducible nodal cubic tower
`Δ₀² - t²(t + 1)` with normal-form components `P(t, Δ₀) = (t, Δ₀/t)` satisfying Hypothesis 1 of
Theorem `\label{th:main}`, `\pi(AP) \setminus X(P) = {(0, 1), (0, -1)}` has cardinality `2` while
the union (and sum) of indetermination loci `V(I_0(P)) ∪ V(I_1(P)) = {(0, 0)}` has cardinality `1`,
refuting the cardinality inequality in the second sentence of Remark `\label{rem:cota2}`. -/
theorem rem_cota2_cardinality_counterexample :
    nodalTower.ideal.IsPrime ∧
    (∀ i : Fin 2, nodalTower.normalForm (nodalParam.p i) = nodalParam.p i ∧
      nodalTower.normalForm (nodalParam.q i) = nodalParam.q i) ∧
    (¬ nodalTower.IsGuilty (nodalParam.p 0) ∧
      nodalTower.towerDeg (nodalParam.q 0) < nodalTower.towerDeg (nodalParam.p 0)) ∧
    nodalParam.projAP \ nodalParam.XP = {![(0 : ℂ), 1], ![(0 : ℂ), -1]} ∧
    (nodalParam.projAP \ nodalParam.XP).ncard = 2 ∧
    (⋃ i : Fin 2, MvPolynomial.zeroLocus ℂ (nodalParam.indetIdeal i)) =
      {TowerVar.elim (0 : ℂ) (fun _ ↦ 0)} ∧
    (⋃ i : Fin 2, MvPolynomial.zeroLocus ℂ (nodalParam.indetIdeal i)).ncard = 1 ∧
    (∑ i : Fin 2, (MvPolynomial.zeroLocus ℂ (nodalParam.indetIdeal i)).ncard) = 1 ∧
    (⋃ i : Fin 2, MvPolynomial.zeroLocus ℂ (nodalParam.indetIdeal i)).ncard <
      (nodalParam.projAP \ nodalParam.XP).ncard := by
  have hnf : ∀ i : Fin 2, nodalTower.normalForm (nodalParam.p i) = nodalParam.p i ∧
      nodalTower.normalForm (nodalParam.q i) = nodalParam.q i := fun i ↦ by
    fin_cases i <;> refine ⟨nodalTower.normalForm_of_degreeOf_lt fun k ↦ ?_,
        nodalTower.normalForm_of_degreeOf_lt fun k ↦ ?_⟩
    · rw [Subsingleton.elim k 0, nodalTower_e_zero, nodalParam_def, RadicalParam.mk_p]
      dsimp only; rw [degreeOf_X_of_ne (by simp)]; norm_num
    · rw [Subsingleton.elim k 0, nodalTower_e_zero, nodalParam_def, RadicalParam.mk_q]
      dsimp only; rw [degreeOf_one]; norm_num
    · rw [Subsingleton.elim k 0, nodalTower_e_zero, nodalParam_def, RadicalParam.mk_p]
      dsimp only; rw [degreeOf_X]; norm_num
    · rw [Subsingleton.elim k 0, nodalTower_e_zero, nodalParam_def, RadicalParam.mk_q]
      dsimp only; rw [degreeOf_X_of_ne (by simp)]; norm_num
  have hhyp1 : ¬ nodalTower.IsGuilty (nodalParam.p 0) ∧
      nodalTower.towerDeg (nodalParam.q 0) < nodalTower.towerDeg (nodalParam.p 0) := by
    have hp0 : nodalParam.p 0 = liftTPoly 1 Polynomial.X := by simp [nodalParam_def]
    refine ⟨by rw [hp0]; exact nodalTower.not_isGuilty_liftTPoly Polynomial.X, ?_⟩
    change nodalTower.towerDeg 1 < nodalTower.towerDeg (nodalParam.p 0)
    rw [nodalTower.towerDeg_one, nodalParam_def, RadicalParam.mk_p]
    dsimp only; rw [nodalTower.towerDeg_X_t]; norm_num
  have hmem_AP (ε : ℂ) (hε : ε ^ 2 = 1) :
      Sum.elim (TowerVar.elim (0 : ℂ) (fun _ ↦ 0)) ![(0 : ℂ), ε] ∈ nodalParam.AP := by
    rw [RadicalParam.AP_def, MvPolynomial.mem_zariskiClosure_iff]; intro F hF
    let φ : MvPolynomial (APVar 1 2) ℂ →ₐ[ℂ] Polynomial ℂ :=
      aeval fun w : APVar 1 2 ↦ match w with
        | Sum.inl .t => Polynomial.X ^ 2 - 1
        | Sum.inl (.delta _) => Polynomial.X * (Polynomial.X ^ 2 - 1)
        | Sum.inr 0 => Polynomial.X ^ 2 - 1
        | Sum.inr 1 => Polynomial.X
    let r : Polynomial ℂ := φ F
    have hr_eval (s : ℂ) : r.eval s = aeval (Sum.elim
        (TowerVar.elim (s ^ 2 - 1) (fun _ ↦ s * (s ^ 2 - 1))) ![s ^ 2 - 1, s]) F := by
      have hcomp : (Polynomial.aeval s).comp φ = aeval (Sum.elim
          (TowerVar.elim (s ^ 2 - 1) (fun _ ↦ s * (s ^ 2 - 1))) ![s ^ 2 - 1, s]) := by
        apply MvPolynomial.algHom_ext; rintro ((_ | i) | j)
        · simp [φ]
        · rw [Subsingleton.elim i 0]; simp [φ]
        · fin_cases j <;> simp [φ]
      simpa [r, AlgHom.comp_apply, Polynomial.coe_aeval_eq_eval] using AlgHom.congr_fun hcomp F
    have hr_root (s : ℂ) (hs : s ^ 2 - 1 ≠ 0) : r.eval s = 0 := by
      rw [hr_eval s]
      let y : APVar 1 2 → ℂ := Sum.elim
        (TowerVar.elim (s ^ 2 - 1) (fun _ ↦ s * (s ^ 2 - 1))) ![s ^ 2 - 1, s]
      have hlcm : aeval (fun v ↦ y (Sum.inl v)) nodalParam.towerLcm ≠ 0 := by
        rw [nodalParam.aeval_towerLcm_ne_zero_iff]; intro j; fin_cases j
        · simp [nodalParam_def]
        · simpa [nodalParam_def, y] using hs
      let pt : DPVar 1 2 → ℂ := Option.elim' (aeval (fun v ↦ y (Sum.inl v)) nodalParam.towerLcm)⁻¹ y
      refine hF y ⟨pt, (nodalParam.mem_DP_iff pt).mpr ⟨?_, ?_, ?_⟩, rfl⟩
      · simp only [pt, Option.elim'_none, Option.elim'_some]; rw [inv_mul_cancel₀ hlcm, sub_self]
      · intro k
        rw [Subsingleton.elim k 0, RadicalTower.E_def, nodalTower_e_zero, nodalTower_g_zero]
        simp only [pt, Option.elim'_some, map_sub, map_mul, map_pow, map_add, map_one, aeval_X, y,
          Sum.elim_inl, TowerVar.elim_delta, TowerVar.elim_t]; ring
      · intro j; fin_cases j <;> simp [pt, nodalParam_def, y]
    have hr0 : r = 0 := by
      by_contra hne
      have hsub_inf : Set.range (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ)) ⊆ {s : ℂ | s ^ 2 - 1 ≠ 0} :=
        by
          rintro _ ⟨n, rfl⟩
          rw [Set.mem_ofPred_eq, show ((n + 2 : ℕ) : ℂ) ^ 2 - 1 =
            ((n + 1 : ℕ) : ℂ) * ((n + 3 : ℕ) : ℂ) by push_cast; ring]
          exact mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))
      have hinf : ({s : ℂ | s ^ 2 - 1 ≠ 0}).Infinite :=
        (Set.infinite_range_of_injective (f := fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ)) fun a b h ↦
          Nat.add_right_cancel (Nat.cast_injective (R := ℂ) h)).mono hsub_inf
      obtain ⟨s, hs_ne, hs_nmem⟩ := hinf.exists_notMem_finset r.roots.toFinset
      exact hs_nmem (by
        rw [Multiset.mem_toFinset, Polynomial.mem_roots hne, Polynomial.IsRoot.def]
        exact hr_root s hs_ne)
    have hev := hr_eval ε; rw [hr0, Polynomial.eval_zero, hε, sub_self, mul_zero] at hev
    exact hev.symm
  have hmem_diff (ε : ℂ) (hε : ε ^ 2 = 1) : ![(0 : ℂ), ε] ∈ nodalParam.projAP \ nodalParam.XP := by
    refine ⟨⟨_, hmem_AP ε hε, by funext j; fin_cases j <;> rfl⟩, ?_⟩
    rintro ⟨t₀, δ, -, hq, hval⟩
    have ht0 : t₀ = 0 := by simpa [RadicalParam.evalAt_def, nodalParam_def] using congrFun hval 0
    have hq1 := hq 1; simp [nodalParam_def, ht0] at hq1
  have hdiff_eq : nodalParam.projAP \ nodalParam.XP = {![(0 : ℂ), 1], ![(0 : ℂ), -1]} := by
    ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]; constructor
    · rintro ⟨⟨y, hyAP, rfl⟩, hxXP⟩
      have hE0 := nodalParam.aeval_E_eq_zero_of_mem_AP hyAP 0
      rw [RadicalTower.E_def, nodalTower_e_zero, nodalTower_g_zero] at hE0
      simp only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X] at hE0
      have hpq0 := nodalParam.aeval_pq_eq_zero_of_mem_AP hyAP 0
      have hpq1 := nodalParam.aeval_pq_eq_zero_of_mem_AP hyAP 1
      simp only [nodalParam_def, RadicalParam.mk_p, RadicalParam.mk_q, aeval_X,
        map_one] at hpq0 hpq1
      have hrel_mem : X (Sum.inr 1 : APVar 1 2) ^ 2 - (X (Sum.inr 0 : APVar 1 2) + 1) ∈
          MvPolynomial.vanishingIdeal ℂ nodalParam.AP := by
        rw [nodalParam.vanishingIdeal_AP_eq_comap, Ideal.mem_comap,
          MvPolynomial.mem_vanishingIdeal_iff]
        intro pt hpt; obtain ⟨hz, hE, hpq⟩ := (nodalParam.mem_DP_iff pt).mp hpt
        have hlcm : aeval (fun v ↦ pt (some (Sum.inl v))) nodalParam.towerLcm ≠ 0 := by
          intro h0; rw [h0, mul_zero, zero_sub] at hz; exact one_ne_zero (neg_eq_zero.mp hz)
        have ht_ne : pt (some (Sum.inl .t)) ≠ 0 := by
          simpa [nodalParam_def] using (nodalParam.aeval_towerLcm_ne_zero_iff _).mp hlcm 1
        have hEpt := hE 0
        rw [RadicalTower.E_def, nodalTower_e_zero, nodalTower_g_zero] at hEpt
        simp only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X] at hEpt
        have hp0 := hpq 0; have hp1 := hpq 1
        simp only [nodalParam_def, RadicalParam.mk_p, RadicalParam.mk_q, aeval_X,
          map_one] at hp0 hp1
        simp only [map_sub, map_pow, map_add, map_one, rename_X, aeval_X]
        have hmul0 : pt (some (Sum.inl .t)) ^ 2 *
            (pt (some (Sum.inr 1)) ^ 2 - (pt (some (Sum.inr 0)) + 1)) = 0 := by
          linear_combination hEpt - (pt (some (Sum.inl (.delta 0))) +
            pt (some (Sum.inr 1)) * pt (some (Sum.inl .t))) * hp1 +
            pt (some (Sum.inl .t)) ^ 2 * hp0
        exact (mul_eq_zero.mp hmul0).resolve_left (pow_ne_zero 2 ht_ne)
      have hrel := (MvPolynomial.mem_vanishingIdeal_iff.mp hrel_mem) y hyAP
      simp only [map_sub, map_pow, map_add, map_one, aeval_X] at hrel
      have ht0 : y (Sum.inl .t) = 0 := by
        by_contra htne; apply hxXP; rw [RadicalParam.XP_def]
        refine ⟨y (Sum.inl .t), fun _ ↦ y (Sum.inl (.delta 0)), fun k ↦ ?_, fun j ↦ ?_, ?_⟩
        · rw [Subsingleton.elim k 0, RadicalTower.E_def, nodalTower_e_zero, nodalTower_g_zero]
          simpa only [map_sub, map_mul, map_pow, map_add, map_one, aeval_X, TowerVar.elim_delta,
            TowerVar.elim_t] using hE0
        · fin_cases j
          · simp [nodalParam_def]
          · simpa [nodalParam_def] using htne
        · funext j; fin_cases j
          · rw [RadicalParam.evalAt_def]
            simp only [nodalParam_def, RadicalParam.mk_p, RadicalParam.mk_q, aeval_X, map_one,
              TowerVar.elim_t, div_one]
            change y (Sum.inl .t) = y (Sum.inr 0); linear_combination hpq0
          · rw [RadicalParam.evalAt_def]
            simp only [nodalParam_def, RadicalParam.mk_p, RadicalParam.mk_q, aeval_X,
              TowerVar.elim_delta, TowerVar.elim_t]
            change y (Sum.inl (.delta 0)) / y (Sum.inl .t) = y (Sum.inr 1)
            rw [div_eq_iff htne]; linear_combination hpq1
      have hx0 : y (Sum.inr 0) = 0 := by linear_combination -hpq0 + ht0
      have hx1_sq : y (Sum.inr 1) ^ 2 = 1 := by linear_combination hrel + hx0
      rcases sq_eq_one_iff.mp hx1_sq with hx1 | hx1
      · left; funext j; fin_cases j <;> simp [hx0, hx1]
      · right; funext j; fin_cases j <;> simp [hx0, hx1]
    · rintro (rfl | rfl)
      · exact hmem_diff 1 (by norm_num)
      · exact hmem_diff (-1) (by norm_num)
  have hdiff_card : (nodalParam.projAP \ nodalParam.XP).ncard = 2 := by
    rw [hdiff_eq, Set.ncard_pair]; intro heq; have h1 := congrFun heq 1; norm_num at h1
  have hindet0 : MvPolynomial.zeroLocus ℂ (nodalParam.indetIdeal 0) = ∅ := by
    rw [nodalParam.zeroLocus_indetIdeal_eq_empty_iff, Ideal.eq_top_iff_one,
      RadicalParam.indetIdeal_def]
    exact Ideal.mem_sup_right (Ideal.subset_span (by simp [nodalParam_def]))
  have hindet1 : MvPolynomial.zeroLocus ℂ (nodalParam.indetIdeal 1) =
      {TowerVar.elim (0 : ℂ) (fun _ ↦ 0)} := by
    ext v; rw [RadicalParam.indetIdeal_eq_span_insert, MvPolynomial.zeroLocus_span,
      Set.mem_singleton_iff]; constructor
    · intro hv
      have hp1 := hv _ (Set.mem_insert _ _)
      have hq1 := hv _ (Set.mem_insert_of_mem _ (Set.mem_insert _ _))
      simp only [nodalParam_def, RadicalParam.mk_p, RadicalParam.mk_q, aeval_X] at hp1 hq1
      funext w; cases w with
      | t => exact hq1
      | delta k => rw [Subsingleton.elim k 0]; exact hp1
    · rintro rfl f (rfl | rfl | ⟨k, rfl⟩)
      · simp [nodalParam_def]
      · simp [nodalParam_def]
      · rw [Subsingleton.elim k 0, RadicalTower.E_def, nodalTower_e_zero, nodalTower_g_zero]; simp
  have hunion : (⋃ i : Fin 2, MvPolynomial.zeroLocus ℂ (nodalParam.indetIdeal i)) =
      {TowerVar.elim (0 : ℂ) (fun _ ↦ 0)} := by
    ext v; simp only [Set.mem_iUnion, Fin.exists_fin_two, hindet0, Set.mem_empty_iff_false,
      false_or, hindet1]
  exact ⟨nodalTower_ideal_isPrime, hnf, hhyp1, hdiff_eq, hdiff_card, hunion,
    by rw [hunion, Set.ncard_singleton],
    by rw [Fin.sum_univ_two, hindet0, hindet1, Set.ncard_empty, Set.ncard_singleton, zero_add],
    by rw [hunion, Set.ncard_singleton, hdiff_card]; omega⟩

end

end Papers.arxiv_2303_00368
