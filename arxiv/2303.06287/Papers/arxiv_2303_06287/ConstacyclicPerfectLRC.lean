module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Weijun Fang, Fang-Wei Fu, Bin Chen, Shu-Tao
   Xia, "Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes",
   arXiv:2303.06287 (v1), https://arxiv.org/abs/2303.06287. Public domain dedication under CC0
   1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2303.06287/README.md.
-/

public import Papers.arxiv_2303_06287.ConstacyclicLocality
public import Papers.arxiv_2303_06287.HammingBound
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Constacyclic Perfect LRCs (`arXiv:2303.06287v1`, Section 4.2)

Formalization of Section 4.2 of Weijun Fang, Fang-Wei Fu, Bin Chen, and Shu-Tao Xia,
*Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes*
(`arXiv:2303.06287v1`), using only standard Lean axioms:

1. **Theorem 4 (`\label{thm4}`, lines 504–511)**: `constacyclic_perfectLRC` and
   `constacyclic_perfectLRC_exists` ($q$-ary $\lambda$-constacyclic
   $(n, \frac{2}{3}n - m, 5; 2)$-perfect LRCs for $q > 2$, $3 \mid (q+1)$, even $m > 0$).
2. **Theorem 4 odd-characteristic proof erratum (lines 541–548)**:
   `constacyclic_paperWeightFivePoly_not_codeword_of_odd_char` and non-vacuity witness
   `exists_odd_char_constacyclic_erratum_witness` (Theorem 4 uses the repaired leading
   coefficients $(\frac{1-2a}{3}, \frac{a-2}{3}, \frac{a+1}{3})$).
3. **Example 5 (lines 553–555) and errata disproofs**: `irreducible_example5MinPoly`,
   `example5_q_five_m_six_lambda_two`, `example5_unexpanded_product_erratum`,
   `example5_explicit_poly_not_three_constacyclic`, and `example5_q_five_m_six`.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset Polynomial TauCeti

/-! ### Private Arithmetic, Polynomial, and Finite-Field Helpers -/

section ConstacyclicHelpers

private lemma section42_arith_props {q m n : ℕ} (hq : 3 ≤ q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1)) :
    n * (q - 1) = q ^ m - 1 ∧ 0 < n ∧ 3 ∣ n ∧ 0 < n / 3 ∧ n = 3 * (n / 3) ∧
      m < 2 * n / 3 ∧ 2 ≤ n / 3 ∧ 5 ≤ q := by
  have hq5 : 5 ≤ q := by omega
  have hmul : n * (q - 1) = q ^ m - 1 :=
    hn ▸ Nat.div_mul_cancel (by simpa using Nat.sub_dvd_pow_sub_pow q 1 m)
  have hqm : 2 ≤ q ^ m := le_trans (by omega) (Nat.le_self_pow hm0.ne' q)
  have hn0 : 0 < n := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hmul; omega
  obtain ⟨t, rfl⟩ := hm_even
  have hqn : q + 1 ∣ n := by
    have hdvd2 : q ^ 2 - 1 ∣ q ^ (t + t) - 1 := by
      rw [show q ^ (t + t) - 1 = (q ^ 2) ^ t - 1 by rw [← pow_mul]; ring_nf]
      simpa using Nat.sub_dvd_pow_sub_pow (q ^ 2) 1 t
    rw [show q ^ 2 - 1 = (q + 1) * (q - 1) by
      zify [show 1 ≤ q by omega, show 1 ≤ q ^ 2 by nlinarith]; ring, ← hmul] at hdvd2
    exact Nat.dvd_of_mul_dvd_mul_right (by omega) hdvd2
  obtain ⟨ℓ, hℓ⟩ := dvd_trans h3 hqn
  have hdiv : n / 3 = ℓ := by rw [hℓ]; exact Nat.mul_div_cancel_left ℓ (by omega)
  have hgeom : ∀ k : ℕ, 0 < k → 3 * (k + k) * (q - 1) < 2 * (q ^ (k + k) - 1) := by
    intro k; induction k with
    | zero => omega
    | succ k ih =>
      intro _; rcases Nat.eq_zero_or_pos k with rfl | hk_pos
      · have h1 : 1 ≤ q ^ 2 := by nlinarith
        simp only [Nat.zero_add, show 1 + 1 = 2 by rfl]; zify [show 1 ≤ q by omega, h1]; nlinarith
      · have ih' := ih hk_pos; have h1 := Nat.one_le_pow (k + k) q (by omega)
        have h2 := Nat.one_le_pow (k + 1 + (k + 1)) q (by omega)
        zify [show 1 ≤ q by omega, h1, h2] at ih' ⊢
        rw [show (q : ℤ) ^ (k + 1 + (k + 1)) = (q : ℤ) ^ 2 * (q : ℤ) ^ (k + k) by ring]
        nlinarith [show (1 : ℤ) ≤ (q : ℤ) ^ (k + k) by exact_mod_cast h1,
          show (25 : ℤ) ≤ (q : ℤ) ^ 2 by nlinarith]
  have hg : 3 * (t + t) < 2 * n := Nat.lt_of_mul_lt_mul_right (a := q - 1) <| by
    rw [show 2 * n * (q - 1) = 2 * (q ^ (t + t) - 1) by rw [← hmul]; ring]; exact hgeom t (by omega)
  exact ⟨hmul, hn0, ⟨ℓ, hℓ⟩, by omega, by omega, by omega, by omega, hq5⟩

private lemma hamming_bound_eq_section4 {q m n : ℕ} (hq : 2 ≤ q) (hmul : n * (q - 1) = q ^ m - 1)
    (h3n : 3 ∣ n) (hm_le : m ≤ 2 * n / 3) :
    q ^ (2 * n / 3 - m) * hammingLRCDistFiveSixDenom q n 2 = q ^ (2 * (n / 3)) := by
  have hdenom : hammingLRCDistFiveSixDenom q n 2 = q ^ m := by
    rw [hammingLRCDistFiveSixDenom_def, show 2 * n * (q - 1) = 2 * (n * (q - 1)) by ring,
      Nat.mul_div_cancel_left _ (by omega), hmul]
    have := Nat.one_le_pow m q (by omega); omega
  rw [hdenom, ← pow_add, Nat.sub_add_cancel hm_le]; congr 1; obtain ⟨ℓ, rfl⟩ := h3n
  rw [show 2 * (3 * ℓ) = 3 * (2 * ℓ) by ring, Nat.mul_div_cancel_left _ (by omega),
    Nat.mul_div_cancel_left _ (by omega)]
private lemma isPrimitiveRoot_pow_of_mul {K : Type*} [CommMonoid K] {d k : ℕ} {g : K}
    (hg : IsPrimitiveRoot g (d * k)) (hk0 : 0 < k) : IsPrimitiveRoot (g ^ k) d :=
  ⟨by rw [← pow_mul, mul_comm k d, hg.pow_eq_one], fun l hl ↦ by
    rw [← pow_mul] at hl
    exact Nat.dvd_of_mul_dvd_mul_left hk0 (mul_comm d k ▸ hg.dvd_of_pow_eq_one _ hl)⟩
private lemma exists_primitiveRoot_of_dvd_card_sub_one (K : Type*) [Field K] [Fintype K]
    {d : ℕ} (hd : d ∣ Fintype.card K - 1) : ∃ ζ : K, IsPrimitiveRoot ζ d := by
  classical
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hprim_g : IsPrimitiveRoot (g : K) (Fintype.card K - 1) := by
    rw [show Fintype.card K - 1 = orderOf g by
      rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units],
      IsPrimitiveRoot.coe_units_iff]; exact IsPrimitiveRoot.orderOf g
  obtain ⟨k, hk⟩ := hd; have hpos : 0 < Fintype.card K - 1 := Nat.sub_pos_of_lt Fintype.one_lt_card
  exact ⟨(g : K) ^ k, isPrimitiveRoot_pow_of_mul (hk ▸ hprim_g)
    (Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk; omega)⟩
private lemma pow_inj_of_isPrimitiveRoot {K : Type*} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) {i j : ℕ} (hi : i < n) (hj : j < n) (h : α ^ i = α ^ j) :
    i = j := by
  wlog hle : i ≤ j generalizing i j
  · exact (this hj hi h.symm (Nat.le_of_not_le hle)).symm
  have hsub : α ^ (j - i) = 1 := mul_right_cancel₀ (pow_ne_zero _ (hα.ne_zero (by omega)))
    (by rw [← pow_add, Nat.sub_add_cancel hle, h, one_mul])
  have := Nat.eq_zero_of_dvd_of_lt (hα.dvd_of_pow_eq_one _ hsub) (by omega); omega
private lemma primitive_cube_root_props {K : Type*} [Field K] {n ℓ₀ : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) (h3ℓ : n = 3 * ℓ₀) (hℓ0 : 0 < ℓ₀) :
    (α ^ ℓ₀) ^ 3 = 1 ∧ α ^ ℓ₀ ≠ 1 ∧ (α ^ ℓ₀) ^ 2 + α ^ ℓ₀ + 1 = 0 := by
  have hω3 : (α ^ ℓ₀) ^ 3 = 1 := by rw [← pow_mul, mul_comm, ← h3ℓ, hα.pow_eq_one]
  have hω_ne1 : α ^ ℓ₀ ≠ 1 := fun h1 ↦ absurd
    (Nat.le_of_dvd hℓ0 (hα.dvd_of_pow_eq_one _ h1)) (not_le_of_gt (by omega))
  exact ⟨hω3, hω_ne1, (mul_eq_zero.mp (by
    rw [show (α ^ ℓ₀ - 1) * ((α ^ ℓ₀) ^ 2 + α ^ ℓ₀ + 1) = (α ^ ℓ₀) ^ 3 - 1 by ring,
      hω3, sub_self])).resolve_left (sub_ne_zero.mpr hω_ne1)⟩
private lemma pow_card_pow_add {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (x y : K) (j : ℕ) :
    (x + y) ^ (Fintype.card F ^ j) = x ^ (Fintype.card F ^ j) + y ^ (Fintype.card F ^ j) := by
  obtain ⟨p, _⟩ := CharP.exists F; obtain ⟨s, _, hcardF⟩ := FiniteField.card F p
  have : CharP K p := charP_of_injective_algebraMap (algebraMap F K).injective p
  have : ExpChar K p := ExpChar.prime (CharP.char_is_prime F p)
  have hFrob : ∀ z : K, z ^ (Fintype.card F ^ j) = iterateFrobenius K p ((s : ℕ) * j) z :=
    fun z ↦ by rw [iterateFrobenius_def, pow_mul, hcardF]
  rw [hFrob, map_add, ← hFrob, ← hFrob]
private lemma aeval_pow_card_pow {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (poly : F[X]) (x : K) (j : ℕ) :
    aeval (x ^ (Fintype.card F ^ j)) poly = (aeval x poly) ^ (Fintype.card F ^ j) := by
  induction poly using Polynomial.induction_on' with
  | add f g ihf ihg => rw [map_add, ihf, ihg, map_add, pow_card_pow_add]
  | monomial n a =>
    simp only [aeval_monomial, mul_pow, ← map_pow, FiniteField.pow_card_pow, ← pow_mul, mul_comm n]
private lemma fin5_injective_of_ne {a₀ a₁ a₂ a₃ a₄ : ℕ}
    (h01 : a₀ ≠ a₁) (h02 : a₀ ≠ a₂) (h03 : a₀ ≠ a₃) (h04 : a₀ ≠ a₄)
    (h12 : a₁ ≠ a₂) (h13 : a₁ ≠ a₃) (h14 : a₁ ≠ a₄)
    (h23 : a₂ ≠ a₃) (h24 : a₂ ≠ a₄) (h34 : a₃ ≠ a₄) :
    Function.Injective (![a₀, a₁, a₂, a₃, a₄] : Fin 5 → ℕ) := fun i j hij ↦ by
  fin_cases i <;> fin_cases j <;> simp_all [h01.symm, h02.symm, h03.symm, h04.symm,
    h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm]
private lemma aeval_five_monomial {F K : Type*} [Field F] [Field K] [Algebra F K]
    (k₀ k₁ k₂ k₃ k₄ : ℕ) (a₀ a₁ a₂ a₃ a₄ : F) (z : K) :
    aeval z (∑ i : Fin 5, monomial (![k₀, k₁, k₂, k₃, k₄] i) (![a₀, a₁, a₂, a₃, a₄] i)) =
      algebraMap F K a₀ * z ^ k₀ + algebraMap F K a₁ * z ^ k₁ +
      algebraMap F K a₂ * z ^ k₂ + algebraMap F K a₃ * z ^ k₃ +
      algebraMap F K a₄ * z ^ k₄ := by rw [map_sum]; simp [aeval_monomial, Fin.sum_univ_five]

private lemma five_monomial_poly_props {F : Type*} [Field F] [DecidableEq F] {n : ℕ}
    {k : Fin 5 → ℕ} {a : Fin 5 → F} (hk_inj : Function.Injective k)
    (hk_lt : ∀ i : Fin 5, k i < n) (ha_ne : ∀ i : Fin 5, a i ≠ 0) :
    let poly := ∑ i : Fin 5, monomial (k i) (a i)
    poly.degree < (n : WithBot ℕ) ∧
      polyToCodeword n poly ≠ 0 ∧ hammingNorm (polyToCodeword n poly) = 5 := by
  let p : F[X] := ∑ i : Fin 5, monomial (k i) (a i)
  have hp_coeff : ∀ m : ℕ, p.coeff m = ∑ i : Fin 5, if k i = m then a i else 0 := fun m ↦ by
    dsimp only [p]
    rw [← lcoeff_apply, map_sum]
    simp [lcoeff_apply, coeff_monomial, Finsupp.single_apply]
  have hp_deg : p.natDegree < n := by
    have := lt_of_le_of_lt (Nat.zero_le _) (hk_lt 0); suffices p.natDegree ≤ n - 1 by omega
    rw [natDegree_le_iff_coeff_eq_zero]; intro N hN; rw [hp_coeff]
    exact Finset.sum_eq_zero fun i _ ↦ by have := hk_lt i; simp [show k i ≠ N by omega]
  have hsupp : p.support = Finset.univ.image k := by
    ext m; rw [mem_support_iff, Finset.mem_image]
    refine ⟨fun hm ↦ ?_, fun ⟨i, _, hki⟩ ↦ by
      subst hki; rw [hp_coeff, Finset.sum_eq_single i]
      · simp [ha_ne i]
      · intro j _ hji; exact ite_eq_right_iff.mpr fun h ↦ absurd (hk_inj h) hji
      · exact fun hi ↦ absurd (Finset.mem_univ i) hi⟩
    by_contra hnot; push Not at hnot; rw [hp_coeff] at hm
    exact hm (Finset.sum_eq_zero fun i _ ↦ by simp [hnot i (Finset.mem_univ i)])
  have hwt : hammingNorm (polyToCodeword n p) = 5 := by
    rw [hammingNorm_polyToCodeword_eq_card_support hp_deg, hsupp,
      Finset.card_image_of_injective _ hk_inj, Finset.card_univ, Fintype.card_fin]
  refine ⟨?_, fun h0 ↦ by rw [h0, hammingNorm_zero] at hwt; omega, hwt⟩
  change p.degree < (n : WithBot ℕ); by_cases hp0 : p = 0
  · rw [hp0, Polynomial.degree_zero]; exact WithBot.bot_lt_coe n
  · rw [degree_eq_natDegree hp0, Nat.cast_lt]; exact hp_deg
private lemma dvd_genPolyOfRoots_of_aeval_zero {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {S : Finset K} (hmaps : ∀ a ∈ S, a ^ Fintype.card F ∈ S)
    {poly : F[X]} (hroots : ∀ z ∈ S, aeval z poly = 0) : genPolyOfRoots F S ∣ poly := by
  classical
  rw [← map_dvd_map' (algebraMap F K), map_genPolyOfRoots_of_mapsTo_pow hmaps]
  exact Finset.prod_dvd_of_coprime (fun _ _ _ _ hxy ↦
    pairwise_coprime_X_sub_C Function.injective_id hxy) fun z hz ↦ by
      rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]; exact hroots z hz
private lemma exists_galoisField_algebra {F : Type*} [Field F] [Fintype F]
    {p s q m : ℕ} [Fact p.Prime] [CharP F p] (hq : q = Fintype.card F) (hqs : q = p ^ s)
    (hm0 : 0 < m) :
    ∃ (_ : Algebra F (GaloisField p (s * m))), Nat.card (GaloisField p (s * m)) = q ^ m := by
  have h1lt := Fintype.one_lt_card (α := F)
  have hsm0 : s * m ≠ 0 := Nat.mul_ne_zero (fun h0 ↦ by subst h0; simp at hqs; omega) hm0.ne'
  let _ : Algebra (ZMod p) F := (ZMod.castHom dvd_rfl F).toAlgebra
  have hfinF : Module.finrank (ZMod p) F = s := Nat.pow_right_injective (Fact.out : p.Prime).one_lt
    (by dsimp only; rw [← hqs, hq]; exact FiniteField.pow_finrank_eq_card p F)
  obtain ⟨f⟩ := FiniteField.nonempty_algHom_of_finrank_dvd
    (by rw [hfinF, GaloisField.finrank p hsm0]; exact dvd_mul_right s m :
      Module.finrank (ZMod p) F ∣ Module.finrank (ZMod p) (GaloisField p (s * m)))
  exact ⟨f.toRingHom.toAlgebra, by rw [GaloisField.card p (s * m) hsm0, hqs, pow_mul]⟩
private lemma exists_pow_eq_of_isPrimitiveRoot_and_mem_adjoin {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {m : ℕ} (hm0 : 0 < m) {π γ : K}
    (hπ : IsPrimitiveRoot π (Fintype.card F ^ m - 1)) (hγ0 : γ ≠ 0)
    (hγ_mem : γ ∈ IntermediateField.adjoin F ({π} : Set K)) :
    ∃ kbar < Fintype.card F ^ m - 1, π ^ kbar = γ := by
  classical
  let M : ℕ := Fintype.card F ^ m - 1; let L := IntermediateField.adjoin F ({π} : Set K)
  have hM_pos : 0 < M := Nat.sub_pos_of_lt (Nat.one_lt_pow hm0.ne' Fintype.one_lt_card)
  have : FiniteDimensional F L := IntermediateField.adjoin.finiteDimensional
    ⟨X ^ M - 1, monic_X_pow_sub_C _ hM_pos.ne', by
      simp only [eval₂_sub, eval₂_X_pow, eval₂_one, M, hπ.pow_eq_one, sub_self]⟩
  have : Finite L := Finite.of_equiv (Fin (Module.finrank F L) → F)
    (Finsupp.equivFunOnFinite.symm.trans (Module.finBasis F L).repr.toEquiv.symm)
  let _ : Fintype L := Fintype.ofFinite L
  let πL : L := ⟨π, IntermediateField.mem_adjoin_simple_self F π⟩
  have hπL_ne0 : πL ≠ 0 := fun h ↦ hπ.ne_zero hM_pos.ne' (congrArg Subtype.val h)
  have hord_π : orderOf (Units.mk0 πL hπL_ne0) = M := (IsPrimitiveRoot.coe_units_iff.mp
    (IsPrimitiveRoot.of_map_of_injective (f := L.val) hπ Subtype.val_injective)).eq_orderOf.symm
  let S : IntermediateField F K :=
    { carrier := {x : K | x ^ (Fintype.card F ^ m) = x}
      mul_mem' := fun hx hy ↦ by change (_ * _) ^ _ = _; rw [mul_pow, hx, hy]
      add_mem' := fun hx hy ↦ by change (_ + _) ^ _ = _; rw [pow_card_pow_add, hx, hy]
      algebraMap_mem' := fun c ↦ by change _ ^ _ = _; rw [← map_pow, FiniteField.pow_card_pow]
      inv_mem' := fun _ hx ↦ by change _⁻¹ ^ _ = _; rw [inv_pow, hx] }
  have hLS : L ≤ S := IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr <| by
    change π ^ (Fintype.card F ^ m) = π
    rw [show Fintype.card F ^ m = M + 1 by omega, pow_succ, hπ.pow_eq_one, one_mul])
  have hcard_u : Fintype.card Lˣ = M := Nat.dvd_antisymm (by
    obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Lˣ)
    rw [← Nat.card_eq_fintype_card, ← orderOf_eq_card_of_forall_mem_zpowers hg]
    refine orderOf_dvd_of_pow_eq_one (Units.ext <| Subtype.ext ?_)
    have h1 : ((g : L) : K) ^ (Fintype.card F ^ m) = ((g : L) : K) := hLS (g : L).2
    rw [show Fintype.card F ^ m = M + 1 by omega, pow_succ] at h1
    exact mul_right_cancel₀ (Subtype.coe_ne_coe.mpr g.ne_zero) (h1.trans (one_mul _).symm))
    (by rw [← hord_π]; exact orderOf_dvd_card)
  have htop : Subgroup.zpowers (Units.mk0 πL hπL_ne0) = ⊤ := Subgroup.eq_top_of_card_eq _
    (by rw [Nat.card_zpowers, hord_π, Nat.card_eq_fintype_card, hcard_u])
  let γL : L := ⟨γ, hγ_mem⟩; have hγL_ne0 : γL ≠ 0 := fun h ↦ hγ0 (congrArg Subtype.val h)
  obtain ⟨z, hz⟩ := Subgroup.mem_zpowers_iff.mp (htop ▸ trivial :
    Units.mk0 γL hγL_ne0 ∈ Subgroup.zpowers (Units.mk0 πL hπL_ne0))
  let r : ℕ := Int.natMod z (M : ℤ)
  refine ⟨r, by simpa only [r, Int.natAbs_natCast] using Int.natMod_lt hM_pos.ne', ?_⟩
  exact congrArg (fun u : Lˣ ↦ ((u : L) : K)) (show (Units.mk0 πL hπL_ne0) ^ r =
      Units.mk0 γL hγL_ne0 by
    rw [← hz, ← zpow_natCast, ← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one,
      hord_π, show (r : ℤ) = z % (M : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg z (by exact_mod_cast hM_pos.ne'))]
    exact Int.modEq_iff_dvd.mp (Int.mod_modEq z _).symm)

end ConstacyclicHelpers

/-! ### Section 4.2: Constacyclic Perfect LRCs -/

section Section42

/-- The scaling element $\theta = \pi^{-q + 2} = (\pi^{q - 2})^{-1}$ from Section 4.2. -/
noncomputable def section42Theta {K : Type*} [Field K] (q : ℕ) (π : K) : K := (π ^ (q - 2))⁻¹
/-- Definitional equation for `section42Theta`. -/
theorem section42Theta_def {K : Type*} [Field K] (q : ℕ) (π : K) :
    section42Theta q π = (π ^ (q - 2))⁻¹ := by rfl

/-- The constacyclic shift multiplier $\lambda = \theta^n \in F$ descended to the base field $F$.
-/
noncomputable def section42Lambda (F : Type*) [Field F] [Fintype F] {K : Type*} [Field K]
    [Algebra F K] (n : ℕ) (π : K) : F :=
  descendToBase F ((section42Theta (Fintype.card F) π) ^ n)
/-- Definitional equation for `section42Lambda`. -/
theorem section42Lambda_def (F : Type*) [Field F] [Fintype F] {K : Type*} [Field K]
    [Algebra F K] (n : ℕ) (π : K) :
    section42Lambda F n π = descendToBase F ((section42Theta (Fintype.card F) π) ^ n) := by rfl

/-- The coset root set $L = \{\theta, \theta \alpha^3, \dots, \theta \alpha^{n - 3}\}$
with $\alpha = \pi^{q - 1}$. -/
noncomputable def section42RootSetL {K : Type*} [Field K] [DecidableEq K] (q n : ℕ) (π : K) :
    Finset K :=
  (Finset.range (n / 3)).image (fun i ↦ section42Theta q π * (π ^ (q - 1)) ^ (3 * i))
/-- Definitional equation for `section42RootSetL`. -/
theorem section42RootSetL_def {K : Type*} [Field K] [DecidableEq K] (q n : ℕ) (π : K) :
    section42RootSetL q n π =
      (Finset.range (n / 3)).image (fun i ↦ section42Theta q π * (π ^ (q - 1)) ^ (3 * i)) := by rfl

/-- The Frobenius orbit root set $D = \{\pi, \pi^q, \dots, \pi^{q^{m - 1}}\}$. -/
def section42RootSetD {K : Type*} [Field K] [DecidableEq K] (q m : ℕ) (π : K) : Finset K :=
  (Finset.range m).image (fun j ↦ π ^ (q ^ j))
/-- Definitional equation for `section42RootSetD`. -/
theorem section42RootSetD_def {K : Type*} [Field K] [DecidableEq K] (q m : ℕ) (π : K) :
    section42RootSetD q m π = (Finset.range m).image (fun j ↦ π ^ (q ^ j)) := by rfl

/-- The generator polynomial $g(x) = \prod_{a \in L \cup D} (x - a) \in F[X]$. -/
noncomputable def section42GenPoly (F : Type*) [Field F] [Fintype F] {K : Type*} [Field K]
    [Algebra F K] [DecidableEq K] (n m : ℕ) (π : K) : F[X] :=
  genPolyOfRoots F (section42RootSetL (Fintype.card F) n π ∪ section42RootSetD (Fintype.card F) m π)
/-- Definitional equation for `section42GenPoly`. -/
theorem section42GenPoly_def (F : Type*) [Field F] [Fintype F] {K : Type*} [Field K]
    [Algebra F K] [DecidableEq K] (n m : ℕ) (π : K) :
    section42GenPoly F n m π = genPolyOfRoots F
      (section42RootSetL (Fintype.card F) n π ∪ section42RootSetD (Fintype.card F) m π) := by rfl

/-- The $\lambda$-constacyclic code $C = \langle g(x) \rangle$ of length $n$ from Section 4.2. -/
noncomputable def section42Code (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n m : ℕ) (π : K) :
    LinearCode F (Fin n) :=
  cyclicCodeOfGenPoly n (section42GenPoly F n m π)
/-- Definitional equation for `section42Code`. -/
theorem section42Code_def (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n m : ℕ) (π : K) :
    section42Code F n m π = cyclicCodeOfGenPoly n (section42GenPoly F n m π) := by rfl

private lemma section42_theta_alpha_identities {q m n : ℕ} (hq : 3 ≤ q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {K : Type*} [Field K] {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1)) :
    let θ := section42Theta q π; let α := π ^ (q - 1)
    θ ≠ 0 ∧ IsPrimitiveRoot α n ∧ θ * α = π ∧
      (θ ^ n) ^ q = θ ^ n ∧ (θ ^ (n / 3)) ^ q = θ ^ (n / 3) ∧
      θ ^ q = θ * (α ^ 3) ^ ((2 - (q : ℤ)) / 3) := by
  obtain ⟨hmul, hn0, _, _, h3ℓ, _, _, _⟩ := section42_arith_props hq h3 hm0 hm_even hn
  have hπ0 : π ≠ 0 := hπ.ne_zero (by rw [← hmul]; exact (Nat.mul_pos hn0 (by omega)).ne')
  dsimp only
  have hfix : ∀ x : K, x ^ (q - 1) = 1 → x ^ q = x := fun x hx ↦ by
    rw [show q = (q - 1) + 1 by omega, pow_succ, hx, one_mul]
  refine ⟨by rw [section42Theta_def]; exact inv_ne_zero (pow_ne_zero _ hπ0),
    isPrimitiveRoot_pow_of_mul (hmul ▸ hπ) (by omega),
    by rw [section42Theta_def, show q - 1 = (q - 2) + 1 by omega, pow_succ, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hπ0), one_mul],
    hfix _ (by rw [section42Theta_def, inv_pow, inv_pow, ← pow_mul, ← pow_mul,
      show (q - 2) * (n * (q - 1)) = (q ^ m - 1) * (q - 2) by rw [← hmul]; ring,
      pow_mul, hπ.pow_eq_one, one_pow, inv_one]), ?_, ?_⟩
  · obtain ⟨t3, ht3⟩ : 3 ∣ q - 2 := ⟨(q + 1) / 3 - 1, by omega⟩
    exact hfix _ (by rw [section42Theta_def, inv_pow, inv_pow, ← pow_mul, ← pow_mul, ht3,
      show 3 * t3 * (n / 3 * (q - 1)) = (q ^ m - 1) * t3 by
        rw [← hmul]; linear_combination t3 * (q - 1) * h3ℓ.symm,
      pow_mul, hπ.pow_eq_one, one_pow, inv_one])
  · let uπ : Kˣ := Units.mk0 π hπ0
    have hθu : section42Theta q π = ((uπ ^ (2 - (q : ℤ)) : Kˣ) : K) := by
      rw [section42Theta_def, show (2 - (q : ℤ)) = -((q - 2 : ℕ) : ℤ) by
        zify [show 2 ≤ q by omega]; ring, zpow_neg, zpow_natCast, Units.val_inv_eq_inv_val]; rfl
    rw [hθu, show π ^ (q - 1) = ((uπ ^ ((q - 1 : ℕ) : ℤ) : Kˣ) : K) by simp [uπ]]
    simp only [← Units.val_pow_eq_pow_val, ← Units.val_zpow_eq_zpow_val, ← Units.val_mul]
    congr 1; simp only [← zpow_natCast, ← zpow_mul, ← zpow_add]; congr 1
    obtain ⟨s3, hs3⟩ := h3
    have hdiv3 : 3 * ((2 - (q : ℤ)) / 3) = 2 - (q : ℤ) := Int.mul_ediv_cancel'
      ⟨1 - (s3 : ℤ), by have : (q : ℤ) + 1 = 3 * (s3 : ℤ) := (by exact_mod_cast hs3); linarith⟩
    rw [show ((q - 1 : ℕ) : ℤ) = (q : ℤ) - 1 by zify [show 1 ≤ q by omega]]
    linear_combination ((q : ℤ) - 1) * hdiv3.symm
private lemma section42_rootSet_mapsTo_pow {q m n : ℕ} (hq : 3 ≤ q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {K : Type*} [Field K] [DecidableEq K] {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1)) :
    ∀ a ∈ section42RootSetL q n π ∪ section42RootSetD q m π,
      a ^ q ∈ section42RootSetL q n π ∪ section42RootSetD q m π := by
  obtain ⟨_, hn0, _, hℓ0, h3ℓ, _, _, _⟩ := section42_arith_props hq h3 hm0 hm_even hn
  obtain ⟨_, hα, _, _, _, hθq⟩ := section42_theta_alpha_identities hq h3 hm0 hm_even hn hπ
  have hα3 : IsPrimitiveRoot ((π ^ (q - 1)) ^ 3) (n / 3) :=
    isPrimitiveRoot_pow_of_mul (by rw [h3ℓ, mul_comm] at hα; exact hα) (by omega)
  intro a ha; rcases Finset.mem_union.mp ha with haL | haD
  · refine Finset.mem_union.mpr (.inl ?_)
    rw [section42RootSetL_def] at haL ⊢; rcases Finset.mem_image.mp haL with ⟨i, -, rfl⟩
    rw [Finset.mem_image]
    let u3 : Kˣ := Units.mk0 ((π ^ (q - 1)) ^ 3) (pow_ne_zero 3 (hα.ne_zero hn0.ne'))
    have hu3_ord : orderOf u3 = n / 3 := (orderOf_eq_iff hℓ0).mpr
      ⟨Units.ext hα3.pow_eq_one, fun k hkl hk0 hk1 ↦ absurd
        (hα3.dvd_of_pow_eq_one k (congrArg Units.val hk1)) (Nat.not_dvd_of_pos_of_lt hk0 hkl)⟩
    let expZ : ℤ := (2 - (q : ℤ)) / 3 + ((i * q : ℕ) : ℤ); let r : ℕ := Int.natMod expZ (n / 3)
    refine ⟨r, Finset.mem_range.mpr (by simpa [r] using Int.natMod_lt hℓ0.ne'), ?_⟩
    rw [mul_pow, hθq, mul_assoc]; congr 1
    rw [show (((π ^ (q - 1)) ^ 3) ^ ((2 - (q : ℤ)) / 3)) * ((π ^ (q - 1)) ^ (3 * i)) ^ q =
        ((u3 ^ expZ : Kˣ) : K) by
      rw [pow_mul (π ^ (q - 1)) 3 i, ← pow_mul ((π ^ (q - 1)) ^ 3) i q]
      simp only [u3, Units.val_zpow_eq_zpow_val, Units.val_mk0, expZ,
        zpow_add₀ (pow_ne_zero 3 (hα.ne_zero hn0.ne')), zpow_natCast],
      show (π ^ (q - 1)) ^ (3 * r) = ((u3 ^ (r : ℤ) : Kˣ) : K) by
        rw [pow_mul]; simp only [u3, zpow_natCast, Units.val_pow_eq_pow_val, Units.val_mk0]]
    congr 1; rw [← mul_inv_eq_one, ← zpow_sub, ← orderOf_dvd_iff_zpow_eq_one, hu3_ord,
      show (r : ℤ) = expZ % ((n / 3 : ℕ) : ℤ) from
        Int.toNat_of_nonneg (Int.emod_nonneg expZ (by exact_mod_cast hℓ0.ne'))]
    exact Int.modEq_iff_dvd.mp (Int.mod_modEq expZ _).symm
  · refine Finset.mem_union.mpr (.inr ?_)
    rw [section42RootSetD_def] at haD ⊢; rcases Finset.mem_image.mp haD with ⟨j, hj, rfl⟩
    have hjm : j < m := Finset.mem_range.mp hj; rw [Finset.mem_image]
    by_cases hj1 : j + 1 < m
    · exact ⟨j + 1, Finset.mem_range.mpr hj1, by rw [← pow_mul, ← pow_succ]⟩
    · refine ⟨0, Finset.mem_range.mpr hm0, ?_⟩
      have := Nat.one_le_pow m q (by omega)
      rw [← pow_mul, ← pow_succ, show j + 1 = m by omega, pow_zero, pow_one,
        show q ^ m = 1 + (q ^ m - 1) by omega, pow_add, pow_one, hπ.pow_eq_one, mul_one]
private lemma section42_disjoint_and_cards {q m n : ℕ} (hq : 3 ≤ q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {K : Type*} [Field K] [DecidableEq K] {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1)) :
    Disjoint (section42RootSetL q n π) (section42RootSetD q m π) ∧
      (section42RootSetL q n π).card = n / 3 ∧ (section42RootSetD q m π).card = m := by
  obtain ⟨hmul, hn0, h3n, _, _, _, _, _⟩ := section42_arith_props hq h3 hm0 hm_even hn
  obtain ⟨hθ0, hα, _, _, _, _⟩ := section42_theta_alpha_identities hq h3 hm0 hm_even hn hπ
  have hπ0 : π ≠ 0 := hπ.ne_zero (by rw [← hmul]; exact (Nat.mul_pos hn0 (by omega)).ne')
  have h3_qm : 3 ∣ q ^ m - 1 := dvd_trans h3n ⟨q - 1, hmul.symm⟩
  obtain ⟨t3, ht3⟩ : 3 ∣ q - 2 := ⟨(q + 1) / 3 - 1, by omega⟩
  refine ⟨?_, ?_, ?_⟩
  · rw [Finset.disjoint_left]; intro x hxL hxD
    rw [section42RootSetL_def] at hxL; rw [section42RootSetD_def] at hxD
    rcases Finset.mem_image.mp hxL with ⟨i, _, rfl⟩; rcases Finset.mem_image.mp hxD with ⟨j, _, hEq⟩
    have hmul_eq : π ^ ((q - 1) * (3 * i)) = π ^ (q ^ j + (q - 2)) := by
      rw [section42Theta_def] at hEq; rw [pow_mul, pow_add, mul_comm (π ^ q ^ j)]
      exact (inv_mul_eq_iff_eq_mul₀ (pow_ne_zero _ hπ0)).mp hEq.symm
    have hdvd_diff : 3 ∣ q ^ j + (q - 2) := by
      have h3i : 3 ∣ (q - 1) * (3 * i) := dvd_mul_of_dvd_right (dvd_mul_right 3 i) (q - 1)
      have hstep : ∀ a b : ℕ, a ≤ b → π ^ a = π ^ b → 3 ∣ b - a := fun a b hle hEq' ↦
        dvd_trans h3_qm (hπ.dvd_of_pow_eq_one _ (mul_right_cancel₀ (pow_ne_zero _ hπ0)
          (by rw [← pow_add, Nat.sub_add_cancel hle, hEq', one_mul])))
      rcases le_total ((q - 1) * (3 * i)) (q ^ j + (q - 2)) with hle | hle
      · simpa only [Nat.sub_add_cancel hle] using Nat.dvd_add (hstep _ _ hle hmul_eq) h3i
      · exact (Nat.dvd_add_right (hstep _ _ hle hmul_eq.symm)).mp
          (by rwa [Nat.sub_add_cancel hle])
    have := Nat.Prime.dvd_of_dvd_pow Nat.prime_three ((Nat.dvd_add_left ⟨t3, ht3⟩).mp hdvd_diff)
    omega
  · rw [section42RootSetL_def, Finset.card_image_of_injOn, Finset.card_range]
    intro i₁ hi₁ i₂ hi₂ hEq
    exact Nat.eq_of_mul_eq_mul_left (by omega) (pow_inj_of_isPrimitiveRoot hα
      (by have := Finset.mem_range.mp hi₁; omega)
      (by have := Finset.mem_range.mp hi₂; omega) (mul_left_cancel₀ hθ0 hEq))
  · rw [section42RootSetD_def, Finset.card_image_of_injOn, Finset.card_range]
    intro j₁ hj₁ j₂ hj₂ hEq
    have hlt : ∀ j < m, q ^ j < q ^ m - 1 := fun j hj ↦ by
      have h2 : q ^ j * 3 ≤ q ^ m := (Nat.mul_le_mul_left _ (by omega)).trans
        (by rw [← pow_succ]; exact Nat.pow_le_pow_right (by omega) hj)
      have := Nat.one_le_pow j q (by omega); omega
    exact Nat.pow_right_injective (by omega) (pow_inj_of_isPrimitiveRoot hπ
      (hlt j₁ (Finset.mem_range.mp hj₁)) (hlt j₂ (Finset.mem_range.mp hj₂)) hEq)
private lemma section42_genPoly_props {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ} (hq : q = Fintype.card F)
    (hq2 : 2 < q) (h3 : 3 ∣ q + 1) (hm0 : 0 < m) (hm_even : Even m)
    (hn : n = (q ^ m - 1) / (q - 1)) {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1)) :
    ∃ μ : Fˣ, (μ : F) = section42Lambda F n π ∧
      section42GenPoly F n m π ∣ X ^ n - C (μ : F) ∧
      IsConstacyclicCode μ (section42Code F n m π) ∧
      Module.finrank F (section42Code F n m π) = 2 * n / 3 - m ∧
      section42Code F n m π ≠ ⊥ ∧ HasDisjointRepairGroups (section42Code F n m π) 2 := by
  subst hq
  obtain ⟨_, hn0, _, hℓ0, h3ℓ, hgt_m, _, _⟩ := section42_arith_props (by omega) h3 hm0 hm_even hn
  obtain ⟨hθ0, hα, hθα, hθn_q, hθℓ_q, _⟩ :=
    section42_theta_alpha_identities (by omega) h3 hm0 hm_even hn hπ
  have : NeZero n := ⟨hn0.ne'⟩
  have hθn_mem := (mem_range_algebraMap_iff_pow_card_eq_self (F := F) _).mpr hθn_q
  let μ : Fˣ := Units.mk0 (section42Lambda F n π) fun h0 ↦ pow_ne_zero n hθ0 <| by
    rw [← algebraMap_descendToBase hθn_mem, ← section42Lambda_def, h0, map_zero]
  have hμ_spec : algebraMap F K (μ : F) = (section42Theta (Fintype.card F) π) ^ n :=
    algebraMap_descendToBase hθn_mem
  have hmaps := section42_rootSet_mapsTo_pow (by omega) h3 hm0 hm_even hn hπ
  have hθn_pow : ∀ j : ℕ, ((section42Theta (Fintype.card F) π) ^ n) ^ (Fintype.card F ^ j) =
      (section42Theta (Fintype.card F) π) ^ n := fun j ↦ by
    induction j with | zero => simp | succ j ih => rw [pow_succ', pow_mul, hθn_q, ih]
  have hdvd : section42GenPoly F n m π ∣ X ^ n - C (μ : F) := by
    rw [section42GenPoly_def]; refine genPolyOfRoots_dvd_X_pow_sub_C hmaps fun a ha ↦ ?_
    rw [hμ_spec]; rcases Finset.mem_union.mp ha with haL | haD
    · rw [section42RootSetL_def] at haL; rcases Finset.mem_image.mp haL with ⟨i, -, rfl⟩
      rw [mul_pow, ← pow_mul, mul_comm (3 * i) n, pow_mul, hα.pow_eq_one, one_pow, mul_one]
    · rw [section42RootSetD_def] at haD; rcases Finset.mem_image.mp haD with ⟨j, -, rfl⟩
      have hπn : π ^ n = (section42Theta (Fintype.card F) π) ^ n := by
        calc π ^ n = (section42Theta (Fintype.card F) π * π ^ (Fintype.card F - 1)) ^ n := by
              rw [hθα]
          _ = (section42Theta (Fintype.card F) π) ^ n := by rw [mul_pow, hα.pow_eq_one, mul_one]
      rw [← pow_mul, mul_comm, pow_mul, hπn, hθn_pow]
  obtain ⟨hdisj, hcardL, hcardD⟩ :=
    section42_disjoint_and_cards (by omega) h3 hm0 hm_even hn hπ
  have hfin : Module.finrank F (section42Code F n m π) = 2 * n / 3 - m := by
    rw [section42Code_def, finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hdvd,
      section42GenPoly_def, natDegree_genPolyOfRoots hmaps,
      Finset.card_union_of_disjoint hdisj, hcardL, hcardD]; omega
  have hθℓ_mem := (mem_range_algebraMap_iff_pow_card_eq_self (F := F) _).mpr hθℓ_q
  let μ₀ : Fˣ := Units.mk0 (descendToBase F ((section42Theta (Fintype.card F) π) ^ (n / 3)))
    fun h0 ↦ pow_ne_zero (n / 3) hθ0 <| by rw [← algebraMap_descendToBase hθℓ_mem, h0, map_zero]
  have hμ₀_spec : algebraMap F K (μ₀ : F) = (section42Theta (Fintype.card F) π) ^ (n / 3) :=
    algebraMap_descendToBase hθℓ_mem
  refine ⟨μ, rfl, hdvd, isConstacyclicCode_cyclicCodeOfGenPoly hdvd, hfin,
    fun hbot ↦ by rw [hbot, finrank_bot] at hfin; omega, ?_⟩
  rw [section42Code_def]
  refine hasDisjointRepairGroups_constacyclic_of_roots (ℓ := n / 3) (r := 2) hℓ0
    (by omega) hα (ξ := section42Theta (Fintype.card F) π) (μ := μ₀) (c := μ)
    hμ₀_spec.symm ((algebraMap F K).injective <| by
      rw [map_pow, hμ₀_spec, ← pow_mul, mul_comm, ← h3ℓ, hμ_spec]) hdvd fun i hi ↦ ?_
  rw [section42GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hmaps, section42RootSetL_def]
  exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr
    ⟨i, Finset.mem_range.mpr hi, by simp [mul_comm]⟩))
private lemma five_le_hammingMinDist_section42Code {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ}
    (hq : q = Fintype.card F) (hq2 : 2 < q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1)) :
    5 ≤ (section42Code F n m π : Set (Fin n → F)).hammingMinDist := by
  subst hq
  obtain ⟨_, hn0, _, hℓ0, _, _, hℓ2, _⟩ := section42_arith_props (by omega) h3 hm0 hm_even hn
  obtain ⟨hθ0, hα, hθα, _, _, _⟩ :=
    section42_theta_alpha_identities (by omega) h3 hm0 hm_even hn hπ
  obtain ⟨_, _, _, _, _, hne, _⟩ := section42_genPoly_props rfl hq2 h3 hm0 hm_even hn hπ
  have hmaps := section42_rootSet_mapsTo_pow (by omega) h3 hm0 hm_even hn hπ
  have : NeZero n := ⟨hn0.ne'⟩; have hm2 : 2 ≤ m := by obtain ⟨t, rfl⟩ := hm_even; omega
  rw [section42Code_def]
  refine bch_bound_constacyclic_nat hθ0 hα 0 1 (Nat.coprime_one_left n) (δ := 5) (by omega) ?_ hne
  intro i hi
  rw [section42GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hmaps, zero_add, mul_one,
    section42RootSetL_def, section42RootSetD_def]
  interval_cases i
  · exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨0, Finset.mem_range.mpr hℓ0, by simp⟩))
  · exact Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨0, Finset.mem_range.mpr hm0, by simp [hθα]⟩))
  · refine Finset.mem_union.mpr (.inr (Finset.mem_image.mpr
      ⟨1, Finset.mem_range.mpr (by omega), ?_⟩))
    rw [pow_one, pow_two, ← mul_assoc, show section42Theta (Fintype.card F) π *
      π ^ (Fintype.card F - 1) = π from hθα, mul_comm π, ← pow_succ, Nat.sub_add_cancel (by omega)]
  · exact Finset.mem_union.mpr (.inl (Finset.mem_image.mpr ⟨1, Finset.mem_range.mpr hℓ2, by simp⟩))
private lemma section42_weightFive_params {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] {m n : ℕ} (hq2 : 2 < Fintype.card F) (h3 : 3 ∣ Fintype.card F + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (Fintype.card F ^ m - 1) / (Fintype.card F - 1))
    {π : K} (hπ : IsPrimitiveRoot π (Fintype.card F ^ m - 1)) (kbar : ℕ) :
    let θ := section42Theta (Fintype.card F) π; let α := π ^ (Fintype.card F - 1)
    let ℓ₀ := n / 3; let ω := α ^ ℓ₀; let s := kbar / n; let k₃ := kbar % n
    let k₄ := (k₃ + ℓ₀) % n; let b := descendToBase F (π ^ (s * n))
    let μ₀ := descendToBase F (θ ^ ℓ₀)
    let d₄ := descendToBase F ((θ ^ ℓ₀)⁻¹ * (θ ^ n) ^ (if k₃ + ℓ₀ < n then 0 else 1))
    kbar = s * n + k₃ ∧ k₃ < n ∧ k₄ < n ∧ (k₄ = k₃ + ℓ₀ ∨ k₄ + n = k₃ + ℓ₀) ∧
      algebraMap F K b = π ^ (s * n) ∧ b ≠ 0 ∧ algebraMap F K μ₀ = θ ^ ℓ₀ ∧ μ₀ ≠ 0 ∧
      algebraMap F K d₄ * θ ^ k₄ = θ ^ k₃ ∧ d₄ ≠ 0 ∧ α ^ (3 * k₄) = α ^ (3 * k₃) ∧
      (θ ^ ℓ₀)⁻¹ * (θ * α) ^ ℓ₀ = ω ∧ ((θ ^ ℓ₀) ^ 2)⁻¹ * (θ * α) ^ (2 * ℓ₀) = ω ^ 2 ∧
      algebraMap F K b * (θ * α) ^ k₃ = π ^ kbar ∧
      -(algebraMap F K b) * algebraMap F K d₄ * (θ * α) ^ k₄ = -π ^ kbar * ω := by
  obtain ⟨hmul, hn0, _, hℓ0, h3ℓ, _, _, _⟩ :=
    section42_arith_props (by omega) h3 hm0 hm_even hn
  obtain ⟨hθ0, hα, hθα, hθn_q, hθℓ_q, _⟩ :=
    section42_theta_alpha_identities (by omega) h3 hm0 hm_even hn hπ
  have hπ0 : π ≠ 0 := hπ.ne_zero (by rw [← hmul]; exact (Nat.mul_pos hn0 (by omega)).ne')
  let θ := section42Theta (Fintype.card F) π; let α := π ^ (Fintype.card F - 1)
  let ℓ₀ := n / 3; let ω := α ^ ℓ₀; obtain ⟨hω3, _, _⟩ := primitive_cube_root_props hα h3ℓ hℓ0
  let s := kbar / n; let k₃ := kbar % n; let k₄ := (k₃ + ℓ₀) % n
  have hkbar_decomp : kbar = s * n + k₃ := by
    have := Nat.div_add_mod kbar n; dsimp only [s, k₃]; linarith
  have hk₃_lt : k₃ < n := Nat.mod_lt kbar hn0; have hk₄_lt : k₄ < n := Nat.mod_lt _ hn0
  have hk₄_or : k₄ = k₃ + ℓ₀ ∨ k₄ + n = k₃ + ℓ₀ := by
    by_cases hlt : k₃ + ℓ₀ < n
    · exact .inl (Nat.mod_eq_of_lt hlt)
    · right; have hmod : (k₃ + ℓ₀) % n = k₃ + ℓ₀ - n := by
        rw [Nat.mod_eq_sub_mod (not_lt.mp hlt), Nat.mod_eq_of_lt (by dsimp only [ℓ₀]; omega)]
      change (k₃ + ℓ₀) % n + n = k₃ + ℓ₀; omega
  let b := descendToBase F (π ^ (s * n)); let μ₀ := descendToBase F (θ ^ ℓ₀)
  let d₄ := descendToBase F ((θ ^ ℓ₀)⁻¹ * (θ ^ n) ^ (if k₃ + ℓ₀ < n then 0 else 1))
  have hb_spec : algebraMap F K b = π ^ (s * n) :=
    algebraMap_descendToBase ((mem_range_algebraMap_iff_pow_card_eq_self _).mpr <| by
      have hq1 : (π ^ (s * n)) ^ (Fintype.card F - 1) = 1 := by
        rw [← pow_mul, show s * n * (Fintype.card F - 1) = (Fintype.card F ^ m - 1) * s by
          rw [← hmul]; ring, pow_mul, hπ.pow_eq_one, one_pow]
      rw [show Fintype.card F = (Fintype.card F - 1) + 1 by omega, pow_succ, hq1, one_mul])
  have hμ₀_spec : algebraMap F K μ₀ = θ ^ ℓ₀ :=
    algebraMap_descendToBase ((mem_range_algebraMap_iff_pow_card_eq_self _).mpr hθℓ_q)
  have hd₄_spec : algebraMap F K d₄ =
      (θ ^ ℓ₀)⁻¹ * (θ ^ n) ^ (if k₃ + ℓ₀ < n then 0 else 1) := algebraMap_descendToBase <| by
    have hinv := (mem_range_algebraMap_iff_pow_card_eq_self (F := F) (θ ^ ℓ₀)⁻¹).mpr
      (by rw [inv_pow, hθℓ_q])
    split_ifs
    · simpa using hinv
    · rw [pow_one]; exact mul_mem hinv ((mem_range_algebraMap_iff_pow_card_eq_self _).mpr hθn_q)
  have hd₄_θ : algebraMap F K d₄ * θ ^ k₄ = θ ^ k₃ := by
    rw [hd₄_spec]; by_cases hlt : k₃ + ℓ₀ < n
    · simp only [hlt, ↓reduceIte, pow_zero, mul_one,
        show k₄ = k₃ + ℓ₀ from Nat.mod_eq_of_lt hlt, pow_add]
      rw [mul_comm (θ ^ k₃), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hθ0), one_mul]
    · have hk₄_eq : k₄ + n = k₃ + ℓ₀ :=
        hk₄_or.resolve_left (fun h ↦ by dsimp only [k₃, k₄, ℓ₀] at *; omega)
      simp only [hlt, ↓reduceIte, pow_one]
      rw [mul_assoc, show θ ^ n * θ ^ k₄ = θ ^ k₃ * θ ^ ℓ₀ by
        rw [← pow_add, Nat.add_comm n k₄, hk₄_eq, pow_add],
        mul_comm (θ ^ k₃), ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hθ0), one_mul]
  have hα_k34 : α ^ k₄ = α ^ k₃ * ω := by
    have hdm := Nat.div_add_mod (k₃ + ℓ₀) n
    have hpow := congrArg (fun e ↦ α ^ e) (show k₃ + ℓ₀ = k₄ + n * ((k₃ + ℓ₀) / n) by
      rw [show k₄ = (k₃ + ℓ₀) % n from rfl]; linarith)
    rw [pow_add, pow_add, pow_mul, hα.pow_eq_one, one_pow, mul_one] at hpow; exact hpow.symm
  exact ⟨hkbar_decomp, hk₃_lt, hk₄_lt, hk₄_or, hb_spec,
    fun h0 ↦ pow_ne_zero _ hπ0 (by rw [← hb_spec]; dsimp only [b]; rw [h0, map_zero]), hμ₀_spec,
    fun h0 ↦ pow_ne_zero _ hθ0 (by rw [← hμ₀_spec]; dsimp only [μ₀]; rw [h0, map_zero]), hd₄_θ,
    fun h0 ↦ mul_ne_zero (inv_ne_zero (pow_ne_zero _ hθ0)) (pow_ne_zero _ (pow_ne_zero _ hθ0))
      (by rw [← hd₄_spec]; dsimp only [d₄]; rw [h0, map_zero]),
    by rw [mul_comm 3 k₄, pow_mul, hα_k34, mul_pow, hω3, mul_one, ← pow_mul, mul_comm k₃ 3],
    by rw [mul_pow, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero _ hθ0), one_mul],
    by rw [← pow_mul θ ℓ₀ 2, mul_comm 2 ℓ₀, mul_pow, pow_mul α ℓ₀ 2, ← mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ hθ0), one_mul],
    by rw [hb_spec, hθα, ← pow_add, ← hkbar_decomp],
    by rw [mul_pow, neg_mul, neg_mul, mul_assoc (algebraMap F K b),
      ← mul_assoc (algebraMap F K d₄), hd₄_θ, hα_k34, ← mul_assoc (θ ^ k₃), ← mul_pow, hθα,
      ← mul_assoc (algebraMap F K b), hb_spec, ← pow_add, ← hkbar_decomp]; ring⟩
private lemma hammingMinDist_section42Code_le_five {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ}
    (hq : q = Fintype.card F) (hq2 : 2 < q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1)) :
    ∃ c ∈ section42Code F n m π, c ≠ 0 ∧ hammingNorm c = 5 := by
  classical
  subst hq
  obtain ⟨hmul, hn0, _, hℓ0, h3ℓ, _, hℓ2, hq5⟩ :=
    section42_arith_props (by omega) h3 hm0 hm_even hn
  obtain ⟨hθ0, hα, hθα, _, _, _⟩ :=
    section42_theta_alpha_identities (by omega) h3 hm0 hm_even hn hπ
  have hmaps := section42_rootSet_mapsTo_pow (by omega) h3 hm0 hm_even hn hπ
  have h3_ne0 : (3 : F) ≠ 0 := by
    intro h30; rcases CharP.exists F with ⟨p, _⟩
    have hp_eq : p = 3 := (Nat.prime_dvd_prime_iff_eq (CharP.char_is_prime F p) Nat.prime_three).mp
      ((CharP.cast_eq_zero_iff F p 3).mp h30)
    obtain ⟨s, _, hcardF⟩ := FiniteField.card F p; rw [hp_eq] at hcardF
    have := hcardF ▸ dvd_pow_self 3 s.ne_zero; omega
  have hex_a : ∃ a : F, a ≠ 0 ∧ a ≠ -1 ∧ a ≠ 2 ∧ 2 * a - 1 ≠ 0 := by
    by_cases h20 : (2 : F) = 0
    · obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show ({0, 1} : Finset F).card < (Finset.univ : Finset F).card by
          rw [Finset.card_univ]; exact lt_of_le_of_lt (Finset.card_insert_le _ _) (by simp; omega))
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, ha.1, fun h ↦ ha.2 (by linear_combination h - h20),
        by rw [h20]; exact ha.1, by rw [h20, zero_mul, zero_sub]; exact neg_ne_zero.mpr one_ne_zero⟩
    · let bad : Finset F := {0, -1, 2, (2 : F)⁻¹}
      have hle : bad.card ≤ 4 := (Finset.card_insert_le _ _).trans (Nat.add_le_add_right
        ((Finset.card_insert_le _ _).trans (Nat.add_le_add_right
          ((Finset.card_insert_le _ _).trans (by simp)) 1)) 1)
      obtain ⟨a, _, ha⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (show bad.card < (Finset.univ : Finset F).card by rw [Finset.card_univ]; omega)
      simp only [bad, Finset.mem_insert, Finset.mem_singleton, not_or] at ha
      exact ⟨a, ha.1, ha.2.1, ha.2.2.1, fun h21 ↦ ha.2.2.2
        (mul_left_cancel₀ h20 (by rw [mul_inv_cancel₀ h20]; linear_combination h21))⟩
  obtain ⟨a, _, ham1, ha2, h2a1⟩ := hex_a
  let θ := section42Theta (Fintype.card F) π; let α := π ^ (Fintype.card F - 1)
  let ℓ₀ : ℕ := n / 3; let ω : K := α ^ ℓ₀; let aK : K := algebraMap F K a
  obtain ⟨hω3, hω_ne1, hω_quad⟩ := primitive_cube_root_props hα h3ℓ hℓ0
  have hω0 : ω ≠ 0 := fun h ↦ by
    have h3' : ω ^ 3 = 1 := hω3; rw [h, zero_pow (by decide)] at h3'; exact zero_ne_one h3'
  have hωq : ω ^ Fintype.card F = ω⁻¹ := by
    obtain ⟨s3, hs3⟩ := h3
    have hq1 : ω ^ (Fintype.card F + 1) = 1 := by rw [hs3, pow_mul, hω3, one_pow]
    rw [pow_succ] at hq1; exact eq_inv_of_mul_eq_one_left hq1
  have h1ω_ne0 : (1 : K) - ω ≠ 0 := sub_ne_zero.mpr (Ne.symm hω_ne1)
  have haω_ne0 : aK + ω ≠ 0 := fun h0 ↦ by
    have hω_q_self : ω ^ Fintype.card F = ω := by
      rw [eq_neg_of_add_eq_zero_right h0, ← map_neg, ← map_pow, FiniteField.pow_card]
    have hω2_1 : ω ^ 2 = 1 := calc ω ^ 2 = ω ^ Fintype.card F * ω := by rw [sq, hω_q_self]
      _ = ω⁻¹ * ω := by rw [hωq]
      _ = 1 := inv_mul_cancel₀ hω0
    have hω3' : ω ^ 3 = 1 := hω3
    exact hω_ne1 (show ω = 1 by rw [← hω3', pow_succ', hω2_1, mul_one])
  let γ : K := (aK + ω) / (1 - ω)
  have hγ_mem : γ ∈ IntermediateField.adjoin F ({π} : Set K) :=
    div_mem (add_mem (IntermediateField.algebraMap_mem _ a)
      (pow_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F π) _) _))
      (sub_mem (one_mem _) (pow_mem (pow_mem (IntermediateField.mem_adjoin_simple_self F π) _) _))
  obtain ⟨kbar, _, hkbar_eq⟩ := exists_pow_eq_of_isPrimitiveRoot_and_mem_adjoin hm0 hπ
    (div_ne_zero haω_ne0 h1ω_ne0) hγ_mem
  obtain ⟨hkbar_decomp, hk₃_lt, hk₄_lt, hk₄_or, _, hb_ne0, hμ₀_spec, hμ₀_ne0, hd₄_θ, hd₄_ne0,
    hα3_k34, h1, h2, h3_term, h4_term⟩ :=
    section42_weightFive_params hq2 h3 hm0 hm_even hn hπ kbar
  let s := kbar / n; let k₃ := kbar % n; let k₄ := (k₃ + ℓ₀) % n
  let b := descendToBase F (π ^ (s * n)); let μ₀ := descendToBase F (θ ^ ℓ₀)
  let d₄ := descendToBase F ((θ ^ ℓ₀)⁻¹ * (θ ^ n) ^ (if k₃ + ℓ₀ < n then 0 else 1))
  have hμ₀' : algebraMap F K μ₀ = θ ^ ℓ₀ := hμ₀_spec
  have hd₄' : algebraMap F K d₄ * θ ^ k₄ = θ ^ k₃ := hd₄_θ
  have hℓ₀_not_dvd_k₃ : ¬ ℓ₀ ∣ k₃ := by
    intro hdvd_k₃
    obtain ⟨d, hd⟩ : ℓ₀ ∣ kbar := hkbar_decomp ▸
      dvd_add (dvd_mul_of_dvd_right ⟨3, h3ℓ.trans (mul_comm 3 ℓ₀)⟩ s) hdvd_k₃
    have hγ_q : γ ^ (3 * Fintype.card F) = γ ^ 3 := by
      dsimp only [γ]; rw [← hkbar_eq, ← pow_mul, ← pow_mul]
      have hexp : kbar * (3 * Fintype.card F) = kbar * 3 + (Fintype.card F ^ m - 1) * d := by
        calc kbar * (3 * Fintype.card F)
            = kbar * 3 + kbar * 3 * (Fintype.card F - 1) := by
              (conv_lhs => rw [show Fintype.card F = (Fintype.card F - 1) + 1 by omega]); ring
          _ = kbar * 3 + (3 * ℓ₀) * (Fintype.card F - 1) * d := by rw [hd]; ring
          _ = kbar * 3 + (Fintype.card F ^ m - 1) * d := by rw [← h3ℓ, hmul]
      rw [hexp, pow_add, pow_mul π (Fintype.card F ^ m - 1), hπ.pow_eq_one, one_pow, mul_one]
    have hγ_q' : ((aK + ω⁻¹) / (1 - ω⁻¹)) ^ 3 = ((aK + ω) / (1 - ω)) ^ 3 := by
      rw [mul_comm 3, pow_mul] at hγ_q
      have hadd1 : (aK + ω) ^ Fintype.card F = aK + ω⁻¹ := by
        simpa only [pow_one, aK, ← map_pow, FiniteField.pow_card, hωq] using
          pow_card_pow_add (F := F) aK ω 1
      have hsub1 : (1 - ω) ^ Fintype.card F = 1 - ω⁻¹ := by
        have h := pow_card_pow_add (F := F) (1 - ω) ω 1
        rw [sub_add_cancel, pow_one, one_pow, hωq] at h; exact eq_sub_of_add_eq h.symm
      rwa [show γ ^ Fintype.card F = (aK + ω⁻¹) / (1 - ω⁻¹) by
        dsimp only [γ]; rw [div_pow, hadd1, hsub1]] at hγ_q
    have hfrac : (aK + ω⁻¹) / (1 - ω⁻¹) = -(aK * ω + 1) / (1 - ω) := by
      rw [div_eq_div_iff (sub_ne_zero.mpr fun h1 ↦ hω_ne1 (inv_eq_one.mp h1.symm)) h1ω_ne0,
        show (aK + ω⁻¹) * (1 - ω) = -(aK * ω + 1) * (1 - ω⁻¹) +
          aK * (1 - ω * ω⁻¹) - (ω⁻¹ * ω - 1) by ring,
        mul_inv_cancel₀ hω0, inv_mul_cancel₀ hω0]; ring
    rw [hfrac, div_pow, div_pow,
      div_eq_div_iff (pow_ne_zero 3 h1ω_ne0) (pow_ne_zero 3 h1ω_ne0)] at hγ_q'
    have hcube_zero : (aK * ω + 1) ^ 3 + (aK + ω) ^ 3 = 0 := by
      have h1' := mul_right_cancel₀ (pow_ne_zero 3 h1ω_ne0) hγ_q'
      rw [show (-(aK * ω + 1)) ^ 3 = -((aK * ω + 1) ^ 3) by ring] at h1'; linear_combination -h1'
    have hprod0 : algebraMap F K ((a + 1) * (a - 2) * (2 * a - 1)) = 0 := by
      have hω3' : ω ^ 3 = 1 := hω3; have hω_quad' : ω ^ 2 + ω + 1 = 0 := hω_quad
      rw [map_mul, map_mul, map_add, map_sub, map_sub, map_mul, map_one, map_ofNat]
      dsimp only [aK] at hcube_zero
      linear_combination hcube_zero - (algebraMap F K a ^ 3 + 1) * hω3' -
        (3 * algebraMap F K a ^ 2 + 3 * algebraMap F K a) * hω_quad'
    rcases mul_eq_zero.mp ((algebraMap F K).injective (hprod0.trans (map_zero _).symm)) with
      h12 | h3'
    · rcases mul_eq_zero.mp h12 with h1' | h2'
      · exact ham1 (eq_neg_of_add_eq_zero_left h1')
      · exact ha2 (sub_eq_zero.mp h2')
    · exact h2a1 h3'
  have hk₃_cases : k₃ ≠ 0 ∧ k₃ ≠ ℓ₀ ∧ k₃ ≠ 2 * ℓ₀ := ⟨fun h ↦ hℓ₀_not_dvd_k₃ ⟨0, by omega⟩,
    fun h ↦ hℓ₀_not_dvd_k₃ ⟨1, by omega⟩, fun h ↦ hℓ₀_not_dvd_k₃ ⟨2, by omega⟩⟩
  have hk₄_cases : (k₄ ≠ 0 ∧ k₄ ≠ ℓ₀ ∧ k₄ ≠ 2 * ℓ₀) ∧ k₃ ≠ k₄ := by
    dsimp only [k₃, k₄, ℓ₀] at hk₃_cases hk₄_or ⊢; rcases hk₄_or with h | h <;> omega
  let A : F := (1 - 2 * a) / 3; let B : F := (a - 2) / 3; let C₀ : F := (a + 1) / 3
  let idx5 : Fin 5 → ℕ := ![0, ℓ₀, 2 * ℓ₀, k₃, k₄]
  let coeff5 : Fin 5 → F := ![A, B * μ₀⁻¹, C₀ * (μ₀ ^ 2)⁻¹, b, -b * d₄]
  obtain ⟨hdeg_lt, hcw_ne0, hcw_wt⟩ := five_monomial_poly_props (n := n) (a := coeff5)
    (fin5_injective_of_ne (by dsimp only [ℓ₀]; omega) (by dsimp only [ℓ₀]; omega)
      hk₃_cases.1.symm hk₄_cases.1.1.symm (by dsimp only [ℓ₀]; omega) hk₃_cases.2.1.symm
      hk₄_cases.1.2.1.symm hk₃_cases.2.2.symm hk₄_cases.1.2.2.symm hk₄_cases.2)
    (fun i ↦ by fin_cases i <;> [exact hn0; (change ℓ₀ < n; omega); (change 2 * ℓ₀ < n; omega);
      exact hk₃_lt; exact hk₄_lt]) fun i ↦ by
      fin_cases i <;> dsimp only [coeff5]
      · exact div_ne_zero (fun h ↦ h2a1 (by linear_combination -h)) h3_ne0
      · exact mul_ne_zero (div_ne_zero (sub_ne_zero.mpr ha2) h3_ne0) (inv_ne_zero hμ₀_ne0)
      · exact mul_ne_zero (div_ne_zero (fun h ↦ ham1 (eq_neg_of_add_eq_zero_left h)) h3_ne0)
          (inv_ne_zero (pow_ne_zero 2 hμ₀_ne0))
      · exact hb_ne0
      · exact mul_ne_zero (neg_ne_zero.mpr hb_ne0) hd₄_ne0
  let poly : F[X] := ∑ i : Fin 5, monomial (idx5 i) (coeff5 i)
  have haeval_θα : aeval (θ * α) poly = 0 := by
    rw [aeval_five_monomial]
    simp only [pow_zero, mul_one, map_mul, map_inv₀, map_pow, map_neg, hμ₀']
    rw [mul_assoc (algebraMap F K B), show (θ ^ ℓ₀)⁻¹ * (θ * α) ^ ℓ₀ = ω from h1,
      mul_assoc (algebraMap F K C₀), show ((θ ^ ℓ₀) ^ 2)⁻¹ * (θ * α) ^ (2 * ℓ₀) = ω ^ 2 from h2,
      show algebraMap F K b * (θ * α) ^ k₃ = π ^ kbar from h3_term,
      show -(algebraMap F K b) * algebraMap F K d₄ * (θ * α) ^ k₄ = -π ^ kbar * ω from h4_term]
    have hlast : π ^ kbar + -π ^ kbar * ω = aK + ω := by
      rw [show π ^ kbar + -π ^ kbar * ω = π ^ kbar * (1 - ω) by ring, hkbar_eq]
      exact div_mul_cancel₀ _ h1ω_ne0
    have hAC : algebraMap F K A - algebraMap F K C₀ = -aK := by
      rw [← map_sub, ← map_neg]; exact congrArg (algebraMap F K) <| by
        dsimp only [A, C₀]; rw [← sub_div, show 1 - 2 * a - (a + 1) = 3 * (-a) by ring,
          mul_div_cancel_left₀ _ h3_ne0]
    have hBC : algebraMap F K B - algebraMap F K C₀ = -1 := by
      rw [← map_sub, show (-1 : K) = algebraMap F K (-1) by simp]
      exact congrArg (algebraMap F K) <| by
        dsimp only [B, C₀]; rw [← sub_div, show a - 2 - (a + 1) = 3 * (-1) by ring,
          mul_div_cancel_left₀ _ h3_ne0]
    have hω_quad' : ω ^ 2 + ω + 1 = 0 := hω_quad
    linear_combination hAC + ω * hBC + hlast + algebraMap F K C₀ * hω_quad'
  have hg_dvd : section42GenPoly F n m π ∣ poly := by
    rw [section42GenPoly_def]; refine dvd_genPolyOfRoots_of_aeval_zero hmaps fun z hz ↦ ?_
    rcases Finset.mem_union.mp hz with hzL | hzD
    · rw [section42RootSetL_def] at hzL; rcases Finset.mem_image.mp hzL with ⟨i, -, rfl⟩
      rw [aeval_five_monomial]
      simp only [pow_zero, mul_one, map_mul, map_inv₀, map_pow, map_neg, hμ₀']
      have hα3i : (α ^ (3 * i)) ^ ℓ₀ = 1 := by
        rw [← pow_mul, show 3 * i * ℓ₀ = n * i by rw [h3ℓ]; ring, pow_mul, hα.pow_eq_one, one_pow]
      have h1L : (θ ^ ℓ₀)⁻¹ * (θ * α ^ (3 * i)) ^ ℓ₀ = 1 := by
        rw [mul_pow, hα3i, mul_one, inv_mul_cancel₀ (pow_ne_zero _ hθ0)]
      have h2L : ((θ ^ ℓ₀) ^ 2)⁻¹ * (θ * α ^ (3 * i)) ^ (2 * ℓ₀) = 1 := by
        rw [← pow_mul θ ℓ₀ 2, mul_comm 2 ℓ₀, mul_pow, pow_mul (α ^ (3 * i)) ℓ₀ 2, hα3i, one_pow,
          mul_one, inv_mul_cancel₀ (pow_ne_zero _ hθ0)]
      have h4L : -(algebraMap F K b) * algebraMap F K d₄ * (θ * α ^ (3 * i)) ^ k₄ =
          -(algebraMap F K b * (θ * α ^ (3 * i)) ^ k₃) := by
        rw [mul_pow, neg_mul, neg_mul, mul_assoc (algebraMap F K b),
          ← mul_assoc (algebraMap F K d₄), hd₄', ← pow_mul, show 3 * i * k₄ = 3 * k₄ * i by ring,
          pow_mul, hα3_k34, ← pow_mul, show 3 * k₃ * i = 3 * i * k₃ by ring, pow_mul, ← mul_pow]
      change algebraMap F K A + algebraMap F K B * (θ ^ ℓ₀)⁻¹ * (θ * α ^ (3 * i)) ^ ℓ₀ +
        algebraMap F K C₀ * ((θ ^ ℓ₀) ^ 2)⁻¹ * (θ * α ^ (3 * i)) ^ (2 * ℓ₀) +
        algebraMap F K b * (θ * α ^ (3 * i)) ^ k₃ +
        -(algebraMap F K b) * algebraMap F K d₄ * (θ * α ^ (3 * i)) ^ k₄ = 0
      rw [mul_assoc (algebraMap F K B), h1L, mul_one, mul_assoc (algebraMap F K C₀), h2L, mul_one,
        h4L, add_neg_cancel_right, ← map_add, ← map_add,
        show A + B + C₀ = 0 by dsimp only [A, B, C₀]; rw [← add_div, ← add_div,
          show 1 - 2 * a + (a - 2) + (a + 1) = 0 by ring, zero_div], map_zero]
    · rw [section42RootSetD_def] at hzD; rcases Finset.mem_image.mp hzD with ⟨j, -, rfl⟩
      rw [← hθα, aeval_pow_card_pow, haeval_θα, zero_pow (pow_ne_zero j (by omega))]
  rw [section42Code_def]
  exact ⟨polyToCodeword n poly,
    polyToCodeword_mem_cyclicCodeOfGenPoly_of_degree_lt hdeg_lt hg_dvd, hcw_ne0, hcw_wt⟩

/-- **Theorem 4 (`\label{thm4}`)**: for a finite field `F` of cardinality $q > 2$ with
$3 \mid (q + 1)$, an even positive integer $m$, an extension field `K` of `F`, and a
primitive $(q^m - 1)$-st root of unity $\pi \in K$ (`IsPrimitiveRoot π (q ^ m - 1)`), let
$n = \frac{q^m - 1}{q - 1}$ and let $\mu \in F^\times$ satisfy
$(\mu : F) = \mathrm{section42Lambda}\ F\ n\ \pi$. Then `section42Code F n m π` is a $q$-ary
$\lambda$-constacyclic $(n, \frac{2}{3}n - m, 5; 2)$-perfect LRC. (The distance upper bound uses
the repaired weight-$5$ codeword with leading coefficients
$(\frac{1 - 2a}{3}, \frac{a - 2}{3}, \frac{a + 1}{3})$.) -/
theorem constacyclic_perfectLRC {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] {q m n : ℕ}
    (hq : q = Fintype.card F) (hq2 : 2 < q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1)) {μ : Fˣ}
    (hμ : (μ : F) = section42Lambda F n π) :
    IsConstacyclicCode μ (section42Code F n m π) ∧
      IsPerfectLRCAt (section42Code F n m π) (2 * n / 3 - m) 5 2 := by
  obtain ⟨hmul, _, h3n, _, _, hgt_m, _, _⟩ := section42_arith_props (by omega) h3 hm0 hm_even hn
  obtain ⟨μ', hμ', _, hconst, hfin, _, hloc⟩ := section42_genPoly_props hq hq2 h3 hm0 hm_even hn hπ
  have hμ_eq : μ = μ' := Units.ext (hμ.trans hμ'.symm); subst hμ_eq
  obtain ⟨c, hc_mem, hc_ne, hc_wt⟩ :=
    hammingMinDist_section42Code_le_five hq hq2 h3 hm0 hm_even hn hπ
  have hdist5 : (section42Code F n m π : Set (Fin n → F)).hammingMinDist = 5 := le_antisymm
    (hc_wt ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hc_mem hc_ne)
    (five_le_hammingMinDist_section42Code hq hq2 h3 hm0 hm_even hn hπ)
  refine ⟨hconst, isPerfectLRCAt_dist_five_iff.mpr ⟨hfin, hdist5, by omega, by omega, hloc, ?_⟩⟩
  rw [← hq]; exact hamming_bound_eq_section4 (by omega) hmul h3n (by omega)

/-- Existential extension-field form of Theorem 4 (`\label{thm4}`): over `K = GaloisField p (s * m)`
where `Fintype.card F = p ^ s`, there exist an `F`-algebra structure on `K`, a primitive element
`π : K`, and a unit `μ : Fˣ` producing a $q$-ary $\lambda$-constacyclic
$(n, \frac{2}{3}n - m, 5; 2)$-perfect LRC. -/
theorem constacyclic_perfectLRC_exists {F : Type*} [Field F] [Fintype F] [DecidableEq F]
    {p s q m n : ℕ} [Fact p.Prime] [CharP F p] (hq : q = Fintype.card F) (hqs : q = p ^ s)
    (hq2 : 2 < q) (h3 : 3 ∣ q + 1) (hm0 : 0 < m) (hm_even : Even m)
    (hn : n = (q ^ m - 1) / (q - 1)) :
    let _ := Classical.decEq (GaloisField p (s * m))
    ∃ (_ : Algebra F (GaloisField p (s * m))) (π : GaloisField p (s * m)) (μ : Fˣ),
      IsPrimitiveRoot π (q ^ m - 1) ∧
        (μ : F) = section42Lambda F n π ∧
        IsConstacyclicCode μ (section42Code F n m π) ∧
        IsPerfectLRCAt (section42Code F n m π) (2 * n / 3 - m) 5 2 := by
  classical
  obtain ⟨instAlg, hcardK⟩ := exists_galoisField_algebra hq hqs hm0
  let _ : Algebra F (GaloisField p (s * m)) := instAlg
  let _ : Fintype (GaloisField p (s * m)) := Fintype.ofFinite _
  obtain ⟨π, hπ⟩ := exists_primitiveRoot_of_dvd_card_sub_one (GaloisField p (s * m))
    (by rw [(Fintype.card_eq_nat_card).trans hcardK])
  obtain ⟨μ, hμ, _, _, _, _, _⟩ := section42_genPoly_props hq hq2 h3 hm0 hm_even hn hπ
  obtain ⟨hconst', hperf⟩ := constacyclic_perfectLRC hq hq2 h3 hm0 hm_even hn hπ hμ
  exact ⟨instAlg, π, μ, hπ, hμ, hconst', hperf⟩

/-! ### Theorem 4 Odd-Characteristic Weight-5 Polynomial Erratum -/

/-- The literal weight-$5$ candidate polynomial
$c_{\mathrm{orig}}(x) = 1 + a\theta^{-n/3}x^{n/3} - (1+a)\theta^{-2n/3}x^{2n/3} + b x^{k_3}
- b\theta^{k_3 - k_4}x^{k_4}$ written in the proof of Theorem 4. -/
noncomputable def section42PaperWeightFivePoly (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] (n : ℕ) (π : K) (a : F) (kbar : ℕ) : F[X] :=
  let θ : K := section42Theta (Fintype.card F) π; let ℓ₀ : ℕ := n / 3
  let s : ℕ := kbar / n; let k₃ : ℕ := kbar % n; let k₄ : ℕ := (k₃ + ℓ₀) % n
  let μ₀ : F := descendToBase F (θ ^ ℓ₀); let b : F := descendToBase F (π ^ (s * n))
  let d₄ : F := descendToBase F ((θ ^ ℓ₀)⁻¹ * (θ ^ n) ^ (if k₃ + ℓ₀ < n then 0 else 1))
  C 1 + monomial ℓ₀ (a * μ₀⁻¹) + monomial (2 * ℓ₀) (-(1 + a) * (μ₀ ^ 2)⁻¹) +
    monomial k₃ b + monomial k₄ (-b * d₄)

/-- Definitional equation for `section42PaperWeightFivePoly`. -/
theorem section42PaperWeightFivePoly_def (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] (n : ℕ) (π : K) (a : F) (kbar : ℕ) :
    section42PaperWeightFivePoly F n π a kbar =
      let θ : K := section42Theta (Fintype.card F) π; let ℓ₀ : ℕ := n / 3
      let s : ℕ := kbar / n; let k₃ : ℕ := kbar % n; let k₄ : ℕ := (k₃ + ℓ₀) % n
      let μ₀ : F := descendToBase F (θ ^ ℓ₀); let b : F := descendToBase F (π ^ (s * n))
      let d₄ : F := descendToBase F ((θ ^ ℓ₀)⁻¹ * (θ ^ n) ^ (if k₃ + ℓ₀ < n then 0 else 1))
      C 1 + monomial ℓ₀ (a * μ₀⁻¹) + monomial (2 * ℓ₀) (-(1 + a) * (μ₀ ^ 2)⁻¹) +
        monomial k₃ b + monomial k₄ (-b * d₄) := by rfl

/-- **Theorem 4 odd-characteristic proof erratum**: under all hypotheses of Theorem 4 together with
odd characteristic `(2 : F) ≠ 0`, for any `a : F` with `a ≠ -1` (in particular, any `a` satisfying
the paper's `a ≠ 0, -1, 2` and `2 * a - 1 ≠ 0`) and any `kbar : ℕ` with
`π ^ kbar = (algebraMap F K a + ω) / (1 - ω)`, the literal polynomial
`c_orig = section42PaperWeightFivePoly F n π a kbar` evaluates at `θ * α` to
`2 * (algebraMap F K a + 1) * (ω + 1) ≠ 0`, hence is not divisible by `section42GenPoly F n m π`
and its codeword `polyToCodeword n c_orig` does not belong to `section42Code F n m π`. -/
theorem constacyclic_paperWeightFivePoly_not_codeword_of_odd_char
    {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K] [DecidableEq K]
    {q m n : ℕ} (hq : q = Fintype.card F) (hq2 : 2 < q) (h3 : 3 ∣ q + 1)
    (hm0 : 0 < m) (hm_even : Even m) (hn : n = (q ^ m - 1) / (q - 1))
    (hodd : (2 : F) ≠ 0) {π : K} (hπ : IsPrimitiveRoot π (q ^ m - 1))
    {a : F} (ham1 : a ≠ -1)
    {kbar : ℕ} (hkbar : π ^ kbar =
      (algebraMap F K a + (π ^ (q - 1)) ^ (n / 3)) / (1 - (π ^ (q - 1)) ^ (n / 3))) :
    let θ : K := section42Theta q π; let α : K := π ^ (q - 1); let ω : K := α ^ (n / 3)
    let c_orig : F[X] := section42PaperWeightFivePoly F n π a kbar
    aeval (θ * α) c_orig = 2 * (algebraMap F K a + 1) * (ω + 1) ∧
      aeval (θ * α) c_orig ≠ 0 ∧
      ¬ (section42GenPoly F n m π ∣ c_orig) ∧
      polyToCodeword n c_orig ∉ section42Code F n m π := by
  classical
  subst hq
  obtain ⟨_, hn0, _, hℓ0, h3ℓ, _, _, _⟩ := section42_arith_props (by omega) h3 hm0 hm_even hn
  obtain ⟨_, hα, hθα, _, _, _⟩ := section42_theta_alpha_identities (by omega) h3 hm0 hm_even hn hπ
  have hmaps := section42_rootSet_mapsTo_pow (by omega) h3 hm0 hm_even hn hπ
  obtain ⟨_, hk₃_lt, hk₄_lt, _, _, _, hμ₀_spec, _, _, _, _, h1, h2, h3_term, h4_term⟩ :=
    section42_weightFive_params hq2 h3 hm0 hm_even hn hπ kbar
  let θ := section42Theta (Fintype.card F) π; let α := π ^ (Fintype.card F - 1)
  let ℓ₀ := n / 3; let ω := α ^ ℓ₀
  obtain ⟨hω3, hω_ne1, hω_quad⟩ := primitive_cube_root_props hα h3ℓ hℓ0
  let c_orig : F[X] := section42PaperWeightFivePoly F n π a kbar
  have heval : aeval (θ * α) c_orig = 2 * (algebraMap F K a + 1) * (ω + 1) := by
    dsimp only [c_orig]; rw [section42PaperWeightFivePoly_def]
    simp only [map_add, map_one, aeval_monomial, map_mul, map_inv₀, map_pow, map_neg, hμ₀_spec]
    rw [mul_assoc (algebraMap F K a), h1, mul_assoc (-(1 + algebraMap F K a)), h2, h3_term, h4_term]
    have hlast : π ^ kbar + -π ^ kbar * ω = algebraMap F K a + ω := by
      rw [show π ^ kbar + -π ^ kbar * ω = π ^ kbar * (1 - ω) by ring, hkbar]
      exact div_mul_cancel₀ _ (sub_ne_zero.mpr (Ne.symm hω_ne1))
    linear_combination hlast - (algebraMap F K a + 1) * hω_quad
  have h2K_ne0 : (2 : K) ≠ 0 := by
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr hodd
  have ha1_ne0 : algebraMap F K a + 1 ≠ 0 := fun h0 ↦ ham1 (eq_neg_of_add_eq_zero_left
    ((algebraMap F K).injective (by rwa [map_add, map_one, map_zero])))
  have hω1_ne0 : ω + 1 ≠ 0 := fun h0 ↦ h2K_ne0 <| by
    have h1' : ω ^ 3 = 1 := hω3; rw [eq_neg_of_add_eq_zero_left h0] at h1'
    linear_combination -h1'
  have heval_ne0 : aeval (θ * α) c_orig ≠ 0 := by
    rw [heval]; exact mul_ne_zero (mul_ne_zero h2K_ne0 ha1_ne0) hω1_ne0
  have hnot_dvd : ¬ (section42GenPoly F n m π ∣ c_orig) := fun ⟨q₀, hq₀⟩ ↦ heval_ne0 <| by
    rw [hq₀, map_mul, section42GenPoly_def, (aeval_genPolyOfRoots_eq_zero_iff hmaps (θ * α)).mpr
      (Finset.mem_union.mpr (.inr (by
        rw [section42RootSetD_def]; exact Finset.mem_image.mpr
          ⟨0, Finset.mem_range.mpr hm0, by simp [θ, α, hθα]⟩))), zero_mul]
  have hdeg_lt : c_orig.degree < (n : WithBot ℕ) := by
    dsimp only [c_orig]; rw [section42PaperWeightFivePoly_def]
    have hadd : ∀ {p q : F[X]}, p.degree < (n : WithBot ℕ) → q.degree < (n : WithBot ℕ) →
        (p + q).degree < (n : WithBot ℕ) :=
      fun hp hq ↦ lt_of_le_of_lt (degree_add_le _ _) (max_lt hp hq)
    have hlt_m : ∀ (e : ℕ) (v : F), e < n → (monomial e v).degree < (n : WithBot ℕ) :=
      fun e v he ↦ lt_of_le_of_lt (degree_monomial_le e v) (Nat.cast_lt.mpr he)
    exact hadd (hadd (hadd (hadd (lt_of_le_of_lt degree_C_le (Nat.cast_lt.mpr hn0))
      (hlt_m ℓ₀ _ (by omega))) (hlt_m (2 * ℓ₀) _ (by omega))) (hlt_m _ _ hk₃_lt)) (hlt_m _ _ hk₄_lt)
  exact ⟨heval, heval_ne0, hnot_dvd, by
    rw [section42Code_def, mem_cyclicCodeOfGenPoly,
      codewordToPoly_polyToCodeword_of_degree_lt hdeg_lt]; exact hnot_dvd⟩

/-- Non-vacuity witness for `constacyclic_paperWeightFivePoly_not_codeword_of_odd_char` over
`F = ZMod 5` and `K = GaloisField 5 2` ($q = 5, m = 2, n = 6, a = 1$). -/
theorem exists_odd_char_constacyclic_erratum_witness :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := Classical.decEq (GaloisField 5 2)
    ∃ (π : GaloisField 5 2) (kbar : ℕ),
      IsPrimitiveRoot π 24 ∧
        π ^ kbar =
          (algebraMap (ZMod 5) (GaloisField 5 2) 1 + (π ^ 4) ^ 2) / (1 - (π ^ 4) ^ 2) ∧
        aeval (section42Theta 5 π * π ^ 4)
            (section42PaperWeightFivePoly (ZMod 5) 6 π 1 kbar) ≠ 0 ∧
        ¬ (section42GenPoly (ZMod 5) 6 2 π ∣
            section42PaperWeightFivePoly (ZMod 5) 6 π 1 kbar) ∧
        polyToCodeword 6 (section42PaperWeightFivePoly (ZMod 5) 6 π 1 kbar) ∉
          section42Code (ZMod 5) 6 2 π := by
  have hz5 : (2 : ZMod 5) ≠ 0 ∧ (1 : ZMod 5) ≠ 0 ∧ (1 : ZMod 5) ≠ -1 ∧
      (1 : ZMod 5) ≠ 2 ∧ (2 * 1 - 1 : ZMod 5) ≠ 0 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; classical
  let _ : Fintype (GaloisField 5 2) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 5 2) = 25 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 5 2 (by decide)]; norm_num
  obtain ⟨π, hπ⟩ := exists_primitiveRoot_of_dvd_card_sub_one (GaloisField 5 2) (by rw [hcardK])
  have hα : IsPrimitiveRoot (π ^ 4) 6 := isPrimitiveRoot_pow_of_mul (by simpa using hπ) (by decide)
  obtain ⟨hω3, hω_ne1, _⟩ := primitive_cube_root_props hα (by decide : 6 = 3 * 2) (by decide)
  let ω : GaloisField 5 2 := (π ^ 4) ^ 2
  have h1_add_ω_ne0 : algebraMap (ZMod 5) (GaloisField 5 2) 1 + ω ≠ 0 := fun h0 ↦ by
    rw [map_one] at h0; have h1 : ω ^ 3 = 1 := hω3; rw [eq_neg_of_add_eq_zero_right h0] at h1
    exact hz5.1 ((algebraMap (ZMod 5) (GaloisField 5 2)).injective
      (by rw [map_ofNat, map_zero]; linear_combination -h1))
  have hγ_mem : (algebraMap (ZMod 5) (GaloisField 5 2) 1 + ω) / (1 - ω) ∈
      IntermediateField.adjoin (ZMod 5) ({π} : Set (GaloisField 5 2)) :=
    div_mem (add_mem (IntermediateField.algebraMap_mem _ 1)
      (pow_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ π) 4) 2))
      (sub_mem (one_mem _) (pow_mem (pow_mem (IntermediateField.mem_adjoin_simple_self _ π) 4) 2))
  obtain ⟨kbar, _, hkbar⟩ := exists_pow_eq_of_isPrimitiveRoot_and_mem_adjoin (F := ZMod 5) (m := 2)
    (by decide) (by simpa [ZMod.card] using hπ)
    (div_ne_zero h1_add_ω_ne0 (sub_ne_zero.mpr (Ne.symm hω_ne1))) hγ_mem
  obtain ⟨_, hne0, hndvd, hnmem⟩ :=
    constacyclic_paperWeightFivePoly_not_codeword_of_odd_char (F := ZMod 5) (K := GaloisField 5 2)
      (q := 5) (m := 2) (n := 6) (ZMod.card 5).symm (by decide) (by decide) (by decide) (by decide)
      (by decide) hz5.1 hπ hz5.2.2.1 hkbar
  exact ⟨π, kbar, hπ, hkbar, hne0, hndvd, hnmem⟩

/-! ### Example 5, Explicit `λ = 2` Factorization, and Errata Disproofs -/

/-- The primitive degree-$6$ irreducible factor $x^6 + x^4 + 4x^3 + x^2 + 2 \in \mathbb{F}_5[x]$.
-/
noncomputable def example5MinPoly : (ZMod 5)[X] := X ^ 6 + X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2
/-- Definitional equation for `example5MinPoly`. -/
theorem example5MinPoly_def : example5MinPoly = X ^ 6 + X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2 := by rfl

/-- The explicit expanded generator polynomial printed in Example 5:
$(x^{1302} - 3)(x^6 + x^4 + 4x^3 + x^2 + 2) \in \mathbb{F}_5[x]$. -/
noncomputable def example5ExplicitGenPoly : (ZMod 5)[X] :=
  X ^ 1308 + X ^ 1306 + 4 * X ^ 1305 + X ^ 1304 + 2 * X ^ 1302 +
    2 * X ^ 6 + 2 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 4
/-- Definitional equation for `example5ExplicitGenPoly`. -/
theorem example5ExplicitGenPoly_def :
    example5ExplicitGenPoly =
      X ^ 1308 + X ^ 1306 + 4 * X ^ 1305 + X ^ 1304 + 2 * X ^ 1302 +
        2 * X ^ 6 + 2 * X ^ 4 + 3 * X ^ 3 + 2 * X ^ 2 + 4 := by rfl

/-- The literal unexpanded product $(x^{1302} - \theta\alpha)(x - \theta\alpha)
(x - (\theta\alpha)^5)(x - (\theta\alpha)^{25})(x - (\theta\alpha)^{125})
(x - (\theta\alpha)^{625})$ printed in Example 5. -/
noncomputable def example5UnexpandedPoly {K : Type*} [Field K] (π : K) : K[X] :=
  let θ : K := section42Theta 5 π; let α : K := π ^ 4
  (X ^ 1302 - C (θ * α)) * (X - C (θ * α)) * (X - C ((θ * α) ^ 5)) *
    (X - C ((θ * α) ^ 25)) * (X - C ((θ * α) ^ 125)) * (X - C ((θ * α) ^ 625))
/-- Definitional equation for `example5UnexpandedPoly`. -/
theorem example5UnexpandedPoly_def {K : Type*} [Field K] (π : K) :
    example5UnexpandedPoly π =
      let θ : K := section42Theta 5 π; let α : K := π ^ 4
      (X ^ 1302 - C (θ * α)) * (X - C (θ * α)) * (X - C ((θ * α) ^ 5)) *
        (X - C ((θ * α) ^ 25)) * (X - C ((θ * α) ^ 125)) * (X - C ((θ * α) ^ 625)) := by rfl

private structure Poly56 where
  c0 : ZMod 5
  c1 : ZMod 5
  c2 : ZMod 5
  c3 : ZMod 5
  c4 : ZMod 5
  c5 : ZMod 5
deriving DecidableEq

private def Poly56.one : Poly56 := ⟨1, 0, 0, 0, 0, 0⟩
private def Poly56.x : Poly56 := ⟨0, 1, 0, 0, 0, 0⟩
private def Poly56.const (c : ZMod 5) : Poly56 := ⟨c, 0, 0, 0, 0, 0⟩
private def Poly56.add (a b : Poly56) : Poly56 :=
  ⟨a.c0 + b.c0, a.c1 + b.c1, a.c2 + b.c2, a.c3 + b.c3, a.c4 + b.c4, a.c5 + b.c5⟩
private def Poly56.sub (a b : Poly56) : Poly56 :=
  ⟨a.c0 - b.c0, a.c1 - b.c1, a.c2 - b.c2, a.c3 - b.c3, a.c4 - b.c4, a.c5 - b.c5⟩
private def Poly56.smul (s : ZMod 5) (a : Poly56) : Poly56 :=
  ⟨s * a.c0, s * a.c1, s * a.c2, s * a.c3, s * a.c4, s * a.c5⟩
private def Poly56.mulX (a : Poly56) : Poly56 :=
  ⟨3 * a.c5, a.c0, a.c1 + 4 * a.c5, a.c2 + a.c5, a.c3 + 4 * a.c5, a.c4⟩
private def Poly56.mul (a b : Poly56) : Poly56 :=
  Poly56.add (Poly56.smul a.c0 b) (Poly56.mulX (Poly56.add (Poly56.smul a.c1 b)
    (Poly56.mulX (Poly56.add (Poly56.smul a.c2 b) (Poly56.mulX (Poly56.add (Poly56.smul a.c3 b)
      (Poly56.mulX (Poly56.add (Poly56.smul a.c4 b) (Poly56.mulX (Poly56.smul a.c5 b))))))))))
private def Poly56.powAux (a : Poly56) : ℕ → ℕ → Poly56
  | 0, _ => Poly56.one
  | k + 1, n =>
    if n = 0 then Poly56.one else
      let h := Poly56.powAux a k (n / 2); let s := Poly56.mul h h
      if n % 2 = 0 then s else Poly56.mul a s
private def Poly56.pow (a : Poly56) (n : ℕ) : Poly56 := Poly56.powAux a 16 n
private noncomputable def Poly56.toPoly (a : Poly56) : (ZMod 5)[X] :=
  monomial 0 a.c0 + monomial 1 a.c1 + monomial 2 a.c2 +
    monomial 3 a.c3 + monomial 4 a.c4 + monomial 5 a.c5
section Poly56Eval
variable {R : Type*} [CommRing R] [Algebra (ZMod 5) R]
private def Poly56.eval (t : R) (a : Poly56) : R :=
  algebraMap (ZMod 5) R a.c0 + algebraMap (ZMod 5) R a.c1 * t +
    algebraMap (ZMod 5) R a.c2 * t ^ 2 + algebraMap (ZMod 5) R a.c3 * t ^ 3 +
    algebraMap (ZMod 5) R a.c4 * t ^ 4 + algebraMap (ZMod 5) R a.c5 * t ^ 5
private lemma Poly56.eval_eq_aeval_toPoly (t : R) (a : Poly56) : a.eval t = aeval t a.toPoly := by
  simp [Poly56.eval, Poly56.toPoly, aeval_monomial]
private lemma Poly56.eval_add (t : R) (a b : Poly56) : (a.add b).eval t = a.eval t + b.eval t := by
  simp only [Poly56.eval, Poly56.add, map_add]; ring
private lemma Poly56.eval_sub (t : R) (a b : Poly56) : (a.sub b).eval t = a.eval t - b.eval t := by
  simp only [Poly56.eval, Poly56.sub, map_sub]; ring
private lemma Poly56.eval_smul (t : R) (s : ZMod 5) (a : Poly56) :
    (a.smul s).eval t = algebraMap (ZMod 5) R s * a.eval t := by
  simp only [Poly56.eval, Poly56.smul, map_mul]; ring
private lemma Poly56.eval_mulX {t : R} (ht : aeval t example5MinPoly = 0) (a : Poly56) :
    (a.mulX).eval t = a.eval t * t := by
  have h5 : (5 : R) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 5) R) (show (5 : ZMod 5) = 0 by decide)
  have ht' : t ^ 6 + t ^ 4 + 4 * t ^ 3 + t ^ 2 + 2 = 0 := by
    rw [example5MinPoly_def] at ht
    simpa only [map_add, map_pow, map_mul, aeval_X, map_ofNat] using ht
  simp only [Poly56.eval, Poly56.mulX, map_add, map_mul, map_ofNat]
  linear_combination -algebraMap (ZMod 5) R a.c5 * ht' +
    algebraMap (ZMod 5) R a.c5 * (t ^ 4 + t ^ 3 + t ^ 2 + 1) * h5
private lemma Poly56.eval_mul {t : R} (ht : aeval t example5MinPoly = 0) (a b : Poly56) :
    (a.mul b).eval t = a.eval t * b.eval t := by
  simp only [Poly56.mul, Poly56.eval_add, Poly56.eval_mulX ht, Poly56.eval_smul]
  simp only [Poly56.eval]; ring
private lemma Poly56.eval_powAux {t : R} (ht : aeval t example5MinPoly = 0) (a : Poly56) :
    ∀ k n : ℕ, n < 2 ^ k → (a.powAux k n).eval t = (a.eval t) ^ n := by
  intro k; induction k with
  | zero => intro n hn; simp [show n = 0 by omega, Poly56.powAux, Poly56.one, Poly56.eval]
  | succ k ih =>
    intro n hn; simp only [Poly56.powAux]; split_ifs with hn0 heven
    · subst hn0; simp [Poly56.one, Poly56.eval]
    · rw [Poly56.eval_mul ht, ih (n / 2) (by omega), ← pow_add, show n / 2 + n / 2 = n by omega]
    · rw [Poly56.eval_mul ht, Poly56.eval_mul ht, ih (n / 2) (by omega), ← pow_add, ← pow_succ',
        show n / 2 + n / 2 + 1 = n by omega]
end Poly56Eval
private lemma poly56_bezout_checks :
    Poly56.mul (Poly56.sub (Poly56.pow Poly56.x 5) Poly56.x) ⟨1, 0, 2, 3, 4, 4⟩ = Poly56.one ∧
      Poly56.mul (Poly56.sub (Poly56.pow Poly56.x 25) Poly56.x) ⟨4, 0, 0, 3, 3, 2⟩ = Poly56.one ∧
      Poly56.mul (Poly56.sub (Poly56.pow Poly56.x 125) Poly56.x) ⟨1, 4, 0, 0, 3, 2⟩ = Poly56.one :=
  ⟨rfl, rfl, rfl⟩
private lemma poly56_order_checks :
    Poly56.pow Poly56.x 7812 ≠ Poly56.one ∧ Poly56.pow Poly56.x 5208 ≠ Poly56.one ∧
      Poly56.pow Poly56.x 2232 ≠ Poly56.one ∧ Poly56.pow Poly56.x 504 ≠ Poly56.one ∧
      Poly56.pow Poly56.x 3906 = Poly56.const 2 := by decide
private lemma example5MinPoly_monic_and_deg :
    example5MinPoly.Monic ∧ example5MinPoly.natDegree = 6 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  let tail : (ZMod 5)[X] := X ^ 4 + 4 * X ^ 3 + X ^ 2 + 2
  have hlt : tail.degree < (X ^ 6 : (ZMod 5)[X]).degree :=
    lt_of_le_of_lt (show tail.degree ≤ 4 by dsimp only [tail]; compute_degree!)
      (by rw [degree_X_pow]; decide)
  have hsplit : example5MinPoly = X ^ 6 + tail := by rw [example5MinPoly_def]; ring
  exact ⟨hsplit ▸ (monic_X_pow 6).add_of_left hlt,
    hsplit ▸ (natDegree_add_eq_left_of_degree_lt hlt).trans (natDegree_X_pow 6)⟩

/-- The polynomial $x^6 + x^4 + 4x^3 + x^2 + 2$ is irreducible over $\mathbb{F}_5$. -/
theorem irreducible_example5MinPoly : Irreducible example5MinPoly := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  obtain ⟨hf_mon, hf_deg⟩ := example5MinPoly_monic_and_deg; have hf_ne0 := hf_mon.ne_zero
  have hcop : ∀ d ∈ ({1, 2, 3} : Finset ℕ), IsCoprime (X ^ (5 ^ d) - X) example5MinPoly := by
    intro d hd
    let R := (ZMod 5)[X] ⧸ Ideal.span ({example5MinPoly} : Set (ZMod 5)[X])
    let mk : (ZMod 5)[X] →+* R := Ideal.Quotient.mk _; let t : R := mk X
    have haev_mk : ∀ p : (ZMod 5)[X], aeval t p = mk p := fun p ↦ by
      induction p using Polynomial.induction_on' with
      | add p q ihp ihq => rw [map_add, map_add, ihp, ihq]
      | monomial n c =>
        simp only [← Polynomial.C_mul_X_pow_eq_monomial, map_mul, map_pow, aeval_C, aeval_X]; rfl
    have ht : aeval t example5MinPoly = 0 := (haev_mk _).trans
      (Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span (Set.mem_singleton _)))
    obtain ⟨hd_lt, u, hu⟩ : 5 ^ d < 2 ^ 16 ∧ ∃ u : Poly56,
        Poly56.mul (Poly56.sub (Poly56.pow Poly56.x (5 ^ d)) Poly56.x) u = Poly56.one := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact ⟨by decide, ⟨1, 0, 2, 3, 4, 4⟩, poly56_bezout_checks.1⟩
      · exact ⟨by decide, ⟨4, 0, 0, 3, 3, 2⟩, poly56_bezout_checks.2.1⟩
      · exact ⟨by decide, ⟨1, 4, 0, 0, 3, 2⟩, poly56_bezout_checks.2.2⟩
    have hev := congrArg (Poly56.eval t) hu
    rw [Poly56.eval_mul ht, Poly56.eval_sub, Poly56.pow, Poly56.eval_powAux ht _ 16 _ hd_lt,
      show Poly56.x.eval t = t by simp [Poly56.x, Poly56.eval],
      show Poly56.one.eval t = 1 by simp [Poly56.one, Poly56.eval],
      Poly56.eval_eq_aeval_toPoly] at hev
    obtain ⟨v, hv⟩ := Ideal.mem_span_singleton.mp (Ideal.Quotient.eq_zero_iff_mem.mp <|
      show mk ((X ^ (5 ^ d) - X) * u.toPoly - 1) = 0 by
        rw [map_sub, map_mul, map_sub, map_pow, ← haev_mk u.toPoly, hev, map_one, sub_self])
    exact ⟨u.toPoly, -v, by linear_combination hv⟩
  have hno_small : ∀ g : (ZMod 5)[X], Irreducible g → g ∣ example5MinPoly → 4 ≤ g.natDegree := by
    intro g hg hdvd; have hg_ne0 := hg.ne_zero
    have hg_pos : 0 < g.natDegree := Nat.pos_of_ne_zero fun h0 ↦
      hg.not_isUnit (isUnit_iff_degree_eq_zero.mpr (by rw [degree_eq_natDegree hg_ne0, h0]; rfl))
    by_contra! hlt4
    let _ : Fact (Irreducible g) := ⟨hg⟩; let K := AdjoinRoot g
    let hpb := AdjoinRoot.powerBasis hg_ne0
    have : Finite K := Finite.of_equiv (Fin hpb.dim → ZMod 5)
      (Finsupp.equivFunOnFinite.symm.trans hpb.basis.repr.toEquiv.symm)
    let _ : Fintype K := Fintype.ofFinite K
    have hcardK : Fintype.card K = 5 ^ g.natDegree := by
      have h := FiniteField.pow_finrank_eq_card 5 K
      rw [hpb.finrank, AdjoinRoot.powerBasis_dim] at h; exact h.symm
    have hg_dvd_x : g ∣ X ^ (5 ^ g.natDegree) - X := AdjoinRoot.mk_eq_zero.mp <| by
      rw [← AdjoinRoot.aeval_eq, map_sub, map_pow, aeval_X, ← hcardK, FiniteField.pow_card,
        sub_self]
    obtain ⟨u, v, huv⟩ := hcop g.natDegree
      (by simp only [Finset.mem_insert, Finset.mem_singleton]; omega)
    exact hg.not_isUnit (isUnit_of_dvd_one
      (huv ▸ dvd_add (dvd_mul_of_dvd_right hg_dvd_x u) (dvd_mul_of_dvd_right hdvd v)))
  refine ⟨fun hu ↦ absurd (by
      have h := isUnit_iff_degree_eq_zero.mp hu; rwa [degree_eq_natDegree hf_ne0, hf_deg] at h)
      (by decide), fun p q hpq ↦ ?_⟩
  by_contra hnot; push Not at hnot; obtain ⟨hp_nu, hq_nu⟩ := hnot
  have hp_ne0 := left_ne_zero_of_mul (hpq ▸ hf_ne0)
  have hq_ne0 := right_ne_zero_of_mul (hpq ▸ hf_ne0)
  obtain ⟨gp, hgp_irred, hgp_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hp_nu hp_ne0
  obtain ⟨gq, hgq_irred, hgq_dvd⟩ := WfDvdMonoid.exists_irreducible_factor hq_nu hq_ne0
  have hdeg_p := (hno_small gp hgp_irred (dvd_trans hgp_dvd ⟨q, hpq⟩)).trans
    (natDegree_le_of_dvd hgp_dvd hp_ne0)
  have hdeg_q := (hno_small gq hgq_irred (dvd_trans hgq_dvd ⟨p, by rw [hpq, mul_comm]⟩)).trans
    (natDegree_le_of_dvd hgq_dvd hq_ne0)
  have := (hpq ▸ rfl : example5MinPoly.natDegree = (p * q).natDegree).trans
    (natDegree_mul hp_ne0 hq_ne0); omega
private lemma example5ExplicitGenPoly_eq_mul :
    example5ExplicitGenPoly = (X ^ 1302 - 3) * example5MinPoly := by
  have h5 : (5 : (ZMod 5)[X]) = 0 := by
    rw [show (5 : (ZMod 5)[X]) = C (5 : ZMod 5) from (map_ofNat C 5).symm,
      show (5 : ZMod 5) = 0 by decide, map_zero]
  rw [example5ExplicitGenPoly_def, example5MinPoly_def]
  linear_combination (X ^ 6 + X ^ 4 + 3 * X ^ 3 + X ^ 2 + 2) * h5
private lemma example5ExplicitGenPoly_natDegree : example5ExplicitGenPoly.natDegree = 1308 := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  rw [example5ExplicitGenPoly_eq_mul, show (3 : (ZMod 5)[X]) = C 3 from (map_ofNat C 3).symm,
    natDegree_mul (monic_X_pow_sub_C (3 : ZMod 5) (by decide)).ne_zero
      example5MinPoly_monic_and_deg.1.ne_zero,
    natDegree_X_pow_sub_C, example5MinPoly_monic_and_deg.2]
private lemma example5_theta_pow_3906_of_lambda :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ {π : GaloisField 5 6}, IsPrimitiveRoot π 15624 →
      ∀ {c : ZMod 5}, section42Lambda (ZMod 5) 3906 π = c →
        (section42Theta 5 π) ^ 3906 = algebraMap (ZMod 5) (GaloisField 5 6) c := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; dsimp only; intro π hπ c hlam
  obtain ⟨_, _, _, hθn_q, _, _⟩ := section42_theta_alpha_identities (q := 5) (m := 6) (n := 3906)
    (by decide) (by decide) (by decide) (by decide) (by decide) hπ
  have h := algebraMap_descendToBase ((mem_range_algebraMap_iff_pow_card_eq_self (F := ZMod 5)
    ((section42Theta (Fintype.card (ZMod 5)) π) ^ 3906)).mpr (by rw [ZMod.card 5]; exact hθn_q))
  rw [← section42Lambda_def, hlam, ZMod.card 5] at h; exact h.symm

/-- **Example 5 explicit `λ = 2` theorem**: there exists a root $\pi \in \mathbb{F}_{5^6}$ of
`example5MinPoly = X^6 + X^4 + 4*X^3 + X^2 + 2` such that `IsPrimitiveRoot π 15624`,
`section42Lambda (ZMod 5) 3906 π = 2`,
`section42GenPoly (ZMod 5) 3906 6 π = example5ExplicitGenPoly`, and
`section42Code (ZMod 5) 3906 6 π` is a $5$-ary $2$-constacyclic $(3906, 2598, 5; 2)$-perfect
LRC. -/
theorem example5_q_five_m_six_lambda_two :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := Classical.decEq (GaloisField 5 6)
    ∃ π : GaloisField 5 6,
      aeval π example5MinPoly = 0 ∧
        IsPrimitiveRoot π 15624 ∧
        section42Lambda (ZMod 5) 3906 π = 2 ∧
        section42GenPoly (ZMod 5) 3906 6 π = example5ExplicitGenPoly ∧
        IsConstacyclicCode (Units.mk0 (2 : ZMod 5) (by decide))
          (section42Code (ZMod 5) 3906 6 π) ∧
        IsPerfectLRCAt (section42Code (ZMod 5) 3906 6 π) 2598 5 2 := by
  have hz5 : (2 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) * 3 = 1 ∧ (3 : ZMod 5) ^ 3 = 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; classical
  have h2_inv : (2 : ZMod 5)⁻¹ = 3 := inv_eq_of_mul_eq_one_right hz5.2.1
  let _ : Fintype (GaloisField 5 6) := Fintype.ofFinite _
  have hcardK : Fintype.card (GaloisField 5 6) = 15625 := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 5 6 (by decide)]; norm_num
  have hf_irred := irreducible_example5MinPoly
  obtain ⟨hf_mon, hf_deg⟩ := example5MinPoly_monic_and_deg
  let _ : Fact (Irreducible example5MinPoly) := ⟨hf_irred⟩
  let L := AdjoinRoot example5MinPoly; let hpb := AdjoinRoot.powerBasis hf_mon.ne_zero
  have : Finite L := Finite.of_equiv (Fin hpb.dim → ZMod 5)
    (Finsupp.equivFunOnFinite.symm.trans hpb.basis.repr.toEquiv.symm)
  let _ : Fintype L := Fintype.ofFinite L
  obtain ⟨φ⟩ := FiniteField.nonempty_algHom_of_finrank_dvd (F := ZMod 5) (K := L)
    (L := GaloisField 5 6) (by
      rw [hpb.finrank, AdjoinRoot.powerBasis_dim, hf_deg, GaloisField.finrank 5 (by decide)])
  let π : GaloisField 5 6 := φ (AdjoinRoot.root example5MinPoly)
  have hπ_root : aeval π example5MinPoly = 0 := by
    dsimp only [π]; rw [aeval_algHom_apply, AdjoinRoot.aeval_eq, AdjoinRoot.mk_self, map_zero]
  have hπ_ne0 : π ≠ 0 := fun h0 ↦ hz5.1 <| (algebraMap (ZMod 5) (GaloisField 5 6)).injective <| by
    rw [h0, example5MinPoly_def] at hπ_root; rw [map_ofNat, map_zero]
    simpa only [map_add, map_pow, map_mul, aeval_X, map_ofNat, zero_pow (by decide : 6 ≠ 0),
      zero_pow (by decide : 4 ≠ 0), zero_pow (by decide : 3 ≠ 0), zero_pow (by decide : 2 ≠ 0),
      mul_zero, zero_add] using hπ_root
  have heval_inj : ∀ a b : Poly56, a.eval π = b.eval π → a = b := by
    intro a b hab
    have hdvd : example5MinPoly ∣ (a.sub b).toPoly := by
      rw [minpoly.eq_of_irreducible_of_monic hf_irred hπ_root hf_mon]
      exact minpoly.dvd (ZMod 5) π (by
        rw [← Poly56.eval_eq_aeval_toPoly, Poly56.eval_sub, hab, sub_self])
    have hpoly0 : (a.sub b).toPoly = 0 := by
      by_contra hne0; have hle := natDegree_le_of_dvd hdvd hne0
      have hdeg5 : (a.sub b).toPoly.natDegree ≤ 5 := by dsimp only [Poly56.toPoly]; compute_degree!
      omega
    have hc : ∀ k : ℕ, (a.sub b).toPoly.coeff k = 0 := fun k ↦ by rw [hpoly0, coeff_zero]
    cases a; cases b; simp only [Poly56.mk.injEq]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact sub_eq_zero.mp (by simpa [Poly56.toPoly, Poly56.sub, coeff_monomial] using hc 0)
    · exact sub_eq_zero.mp (by simpa [Poly56.toPoly, Poly56.sub, coeff_monomial] using hc 1)
    · exact sub_eq_zero.mp (by simpa [Poly56.toPoly, Poly56.sub, coeff_monomial] using hc 2)
    · exact sub_eq_zero.mp (by simpa [Poly56.toPoly, Poly56.sub, coeff_monomial] using hc 3)
    · exact sub_eq_zero.mp (by simpa [Poly56.toPoly, Poly56.sub, coeff_monomial] using hc 4)
    · exact sub_eq_zero.mp (by simpa [Poly56.toPoly, Poly56.sub, coeff_monomial] using hc 5)
  have hpow_ne1 : ∀ e < 2 ^ 16, Poly56.pow Poly56.x e ≠ Poly56.one → π ^ e ≠ 1 :=
    fun e he hne h1 ↦ hne <| heval_inj _ _ <| by
      rw [Poly56.pow, Poly56.eval_powAux hπ_root _ 16 _ he,
        show Poly56.x.eval π = π by simp [Poly56.x, Poly56.eval],
        show Poly56.one.eval π = 1 by simp [Poly56.one, Poly56.eval], h1]
  have hπ_prim : IsPrimitiveRoot π 15624 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    obtain ⟨k, hk⟩ := orderOf_dvd_of_pow_eq_one (show π ^ 15624 = 1 by
      rw [show (15624 : ℕ) = Fintype.card (GaloisField 5 6) - 1 by rw [hcardK]]
      exact FiniteField.pow_card_sub_one_eq_one π hπ_ne0)
    by_cases hk1 : k = 1
    · rw [hk1, mul_one] at hk; exact hk.symm
    · exfalso; have hk_gt1 : 1 < k := by rcases k with _ | _ | k <;> [simp at hk; omega; omega]
      obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hk_gt1.ne'
      have hpow_div : π ^ (15624 / p) = 1 := orderOf_dvd_iff_pow_eq_one.mp <| by
        obtain ⟨k', rfl⟩ := hp_dvd
        exact ⟨k', Nat.div_eq_of_eq_mul_left hp_prime.pos (by linarith)⟩
      have hp_dvd_15624 : p ∣ 2 ^ 3 * (3 ^ 2 * (7 * 31)) :=
        dvd_trans hp_dvd ⟨orderOf π, by linarith⟩
      rcases hp_prime.dvd_mul.mp hp_dvd_15624 with h2 | hrest
      · rw [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp (hp_prime.dvd_of_dvd_pow h2)]
          at hpow_div; exact hpow_ne1 7812 (by decide) poly56_order_checks.1 hpow_div
      · rcases hp_prime.dvd_mul.mp hrest with h3 | hrest2
        · rw [(Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_three).mp (hp_prime.dvd_of_dvd_pow h3)]
            at hpow_div; exact hpow_ne1 5208 (by decide) poly56_order_checks.2.1 hpow_div
        · rcases hp_prime.dvd_mul.mp hrest2 with h7 | h31
          · rw [(Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp h7] at hpow_div
            exact hpow_ne1 2232 (by decide) poly56_order_checks.2.2.1 hpow_div
          · rw [(Nat.prime_dvd_prime_iff_eq hp_prime (by decide)).mp h31] at hpow_div
            exact hpow_ne1 504 (by decide) poly56_order_checks.2.2.2.1 hpow_div
  have hπ_3906 : π ^ 3906 = algebraMap (ZMod 5) (GaloisField 5 6) 2 := by
    have := congrArg (Poly56.eval π) poly56_order_checks.2.2.2.2
    rw [Poly56.pow, Poly56.eval_powAux hπ_root _ 16 _ (by decide),
      show Poly56.x.eval π = π by simp [Poly56.x, Poly56.eval]] at this
    simpa [Poly56.const, Poly56.eval] using this
  have hθ_1302 : (section42Theta 5 π) ^ 1302 = algebraMap (ZMod 5) (GaloisField 5 6) 3 := by
    rw [section42Theta_def, inv_pow, ← pow_mul, show (5 - 2) * 1302 = 3906 by decide, hπ_3906,
      ← map_inv₀, h2_inv]
  have hθ_3906 : (section42Theta 5 π) ^ 3906 = algebraMap (ZMod 5) (GaloisField 5 6) 2 := by
    rw [show (3906 : ℕ) = 1302 * 3 by decide, pow_mul, hθ_1302, ← map_pow, hz5.2.2]
  have hlam : section42Lambda (ZMod 5) 3906 π = 2 :=
    (algebraMap (ZMod 5) (GaloisField 5 6)).injective <| by
      rw [section42Lambda_def, algebraMap_descendToBase ⟨2, by rw [ZMod.card 5, hθ_3906]⟩,
        ZMod.card 5, hθ_3906]
  have hgen_eq : section42GenPoly (ZMod 5) 3906 6 π = example5ExplicitGenPoly := by
    apply Polynomial.map_injective (algebraMap (ZMod 5) (GaloisField 5 6))
      (algebraMap (ZMod 5) (GaloisField 5 6)).injective
    have hmaps := section42_rootSet_mapsTo_pow (q := 5) (m := 6) (n := 3906)
      (by decide) (by decide) (by decide) (by decide) (by decide) hπ_prim
    obtain ⟨hdisj, _, hcardD⟩ := section42_disjoint_and_cards (q := 5) (m := 6) (n := 3906)
      (by decide) (by decide) (by decide) (by decide) (by decide) hπ_prim
    obtain ⟨hθ0, hα, _, _, _, _⟩ := section42_theta_alpha_identities (q := 5) (m := 6) (n := 3906)
      (by decide) (by decide) (by decide) (by decide) (by decide) hπ_prim
    have hprodL : ∏ a ∈ section42RootSetL 5 3906 π, (X - C a) =
        (X ^ 1302 - 3 : (ZMod 5)[X]).map (algebraMap (ZMod 5) (GaloisField 5 6)) := by
      rw [section42RootSetL_def, Finset.prod_image]
      · have h := prod_X_sub_C_mul_pow_primitiveRoot (n := 3906) (ℓ := 1302) (r := 2)
          (by decide) (by decide) hα (section42Theta 5 π)
        simp only [show 3906 / 3 = 1302 by decide, show 2 + 1 = 3 by decide, mul_comm _ 3] at h ⊢
        rw [h, hθ_1302, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X,
          Polynomial.map_ofNat, map_ofNat, map_ofNat]
      · intro i hi j hj hEq
        exact Nat.eq_of_mul_eq_mul_left (by decide) (pow_inj_of_isPrimitiveRoot hα
          (by have := Finset.mem_range.mp hi; omega)
          (by have := Finset.mem_range.mp hj; omega) (mul_left_cancel₀ hθ0 hEq))
    have hprodD : ∏ a ∈ section42RootSetD 5 6 π, (X - C a) =
        example5MinPoly.map (algebraMap (ZMod 5) (GaloisField 5 6)) := by
      let P := ∏ a ∈ section42RootSetD 5 6 π, (X - C a)
      let Q := example5MinPoly.map (algebraMap (ZMod 5) (GaloisField 5 6))
      have hP_mon : P.Monic := monic_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a
      have hQ_mon : Q.Monic := hf_mon.map _
      obtain ⟨R, hR⟩ : P ∣ Q := Finset.prod_dvd_of_coprime (fun _ _ _ _ hxy ↦
        pairwise_coprime_X_sub_C Function.injective_id hxy) fun z hz ↦ by
        rw [section42RootSetD_def] at hz; rcases Finset.mem_image.mp hz with ⟨j, _, rfl⟩
        rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
        have h := aeval_pow_card_pow (F := ZMod 5) (K := GaloisField 5 6) example5MinPoly π j
        rwa [ZMod.card 5, hπ_root, zero_pow (pow_ne_zero j (by decide))] at h
      have hR_deg : R.natDegree = 0 := by
        have hm := natDegree_mul hP_mon.ne_zero (right_ne_zero_of_mul (hR ▸ hQ_mon.ne_zero))
        rw [← hR, show P.natDegree = 6 by
          dsimp only [P]; rw [natDegree_prod_of_monic _ _ fun a _ ↦ monic_X_sub_C a]; simp [hcardD],
          show Q.natDegree = 6 by
            rw [natDegree_map_eq_of_injective (algebraMap (ZMod 5) _).injective, hf_deg]] at hm
        omega
      rw [eq_C_of_natDegree_eq_zero hR_deg] at hR; have hlead := congrArg leadingCoeff hR
      rw [hQ_mon.leadingCoeff, leadingCoeff_mul, hP_mon.leadingCoeff, one_mul,
        leadingCoeff_C] at hlead
      change P = Q; rw [hR, ← hlead, map_one, mul_one]
    rw [section42GenPoly_def, map_genPolyOfRoots_of_mapsTo_pow (by rw [ZMod.card 5]; exact hmaps),
      ZMod.card 5, Finset.prod_union hdisj, hprodL, hprodD, ← Polynomial.map_mul,
      example5ExplicitGenPoly_eq_mul]
  obtain ⟨hconst, hperf⟩ := constacyclic_perfectLRC (q := 5) (m := 6) (n := 3906)
    (ZMod.card 5).symm (by decide) (by decide) (by decide) (by decide) (by decide) hπ_prim
    (show ((Units.mk0 (2 : ZMod 5) hz5.1 : (ZMod 5)ˣ) : ZMod 5) = _ from hlam.symm)
  exact ⟨π, hπ_root, hπ_prim, hlam, hgen_eq, hconst,
    by simpa only [show 2 * 3906 / 3 - 6 = 2598 by decide] using hperf⟩

/-- **Example 5 erratum 5a (unexpanded product)**: for any primitive element
$\pi \in \mathbb{F}_{5^6}$ (`IsPrimitiveRoot π 15624`), `example5UnexpandedPoly π` has
`natDegree = 1307 ≠ 1308`, its first factor and the full product do not lie in `(ZMod 5)[X]`, and
it does not equal `example5ExplicitGenPoly.map (algebraMap (ZMod 5) _)`. -/
theorem example5_unexpanded_product_erratum :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    ∀ π : GaloisField 5 6, IsPrimitiveRoot π 15624 →
      (example5UnexpandedPoly π).natDegree = 1307 ∧
        (X ^ 1302 - C (section42Theta 5 π * π ^ 4) : (GaloisField 5 6)[X]) ∉
          Set.range (Polynomial.mapRingHom (algebraMap (ZMod 5) (GaloisField 5 6))) ∧
        example5UnexpandedPoly π ∉
          Set.range (Polynomial.mapRingHom (algebraMap (ZMod 5) (GaloisField 5 6))) ∧
        example5UnexpandedPoly π ≠
          example5ExplicitGenPoly.map (algebraMap (ZMod 5) (GaloisField 5 6)) := by
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; dsimp only; intro π hπ
  have hπ0 : π ≠ 0 := hπ.ne_zero (by decide)
  have hθα : section42Theta 5 π * π ^ 4 = π := by
    rw [section42Theta_def, show (5 - 2 : ℕ) = 3 by decide, show (4 : ℕ) = 3 + 1 by decide,
      pow_succ π 3, ← mul_assoc, inv_mul_cancel₀ (pow_ne_zero 3 hπ0), one_mul]
  have hdeg : (example5UnexpandedPoly π).natDegree = 1307 := by
    rw [example5UnexpandedPoly_def]; dsimp only; rw [hθα]
    have h0 := monic_X_pow_sub_C π (by decide : 1302 ≠ 0)
    have h1 := monic_X_sub_C π; have h2 := monic_X_sub_C (π ^ 5)
    have h3 := monic_X_sub_C (π ^ 25); have h4 := monic_X_sub_C (π ^ 125)
    rw [(h0.mul h1 |>.mul h2 |>.mul h3 |>.mul h4).natDegree_mul (monic_X_sub_C (π ^ 625)),
      (h0.mul h1 |>.mul h2 |>.mul h3).natDegree_mul h4, (h0.mul h1 |>.mul h2).natDegree_mul h3,
      (h0.mul h1).natDegree_mul h2, h0.natDegree_mul h1, natDegree_X_pow_sub_C, natDegree_X_sub_C,
      natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C, natDegree_X_sub_C]
  have hfac_not_in : (X ^ 1302 - C (section42Theta 5 π * π ^ 4) : (GaloisField 5 6)[X]) ∉
      Set.range (Polynomial.mapRingHom (algebraMap (ZMod 5) (GaloisField 5 6))) := by
    rintro ⟨p, hp⟩; have hc0 := congrArg (fun q ↦ q.coeff 0) hp
    simp only [Polynomial.coe_mapRingHom, coeff_map, coeff_sub, coeff_X_pow,
      show (0 : ℕ) ≠ 1302 by decide, ↓reduceIte, coeff_C_zero, zero_sub, hθα] at hc0
    have hπ5 : π ^ 5 = π := by simpa only [ZMod.card 5] using
      (mem_range_algebraMap_iff_pow_card_eq_self π).mp ⟨-(p.coeff 0), by rw [map_neg, hc0, neg_neg]⟩
    exact absurd (hπ.dvd_of_pow_eq_one 4 (mul_right_cancel₀ hπ0
      (by rw [← pow_succ, hπ5, one_mul]))) (by decide)
  have hprod_not_in : example5UnexpandedPoly π ∉
      Set.range (Polynomial.mapRingHom (algebraMap (ZMod 5) (GaloisField 5 6))) := by
    rintro ⟨p, hp⟩
    have h3125 : eval (π ^ 3125) (example5UnexpandedPoly π) = 0 := by
      have h := aeval_pow_card_pow (F := ZMod 5) (K := GaloisField 5 6) p (π ^ 625) 1
      rw [ZMod.card 5, pow_one, ← pow_mul] at h
      have h625' : aeval (π ^ 625) p = 0 := by
        rw [aeval_def, ← eval_map, show p.map _ = _ from hp, example5UnexpandedPoly_def]
        dsimp only; rw [hθα]; simp
      rw [← show p.map _ = _ from hp, eval_map, ← aeval_def, h, h625', zero_pow (by decide)]
    rw [example5UnexpandedPoly_def] at h3125; dsimp only at h3125; rw [hθα] at h3125
    simp only [eval_mul, eval_sub, eval_pow, eval_X, eval_C] at h3125
    have hne_pow : ∀ e ∈ ({1, 5, 25, 125, 625} : Finset ℕ), π ^ 3125 - π ^ e ≠ 0 := by
      intro e he h0; simp only [Finset.mem_insert, Finset.mem_singleton] at he
      rcases he with rfl | rfl | rfl | rfl | rfl <;>
        exact absurd (pow_inj_of_isPrimitiveRoot hπ (by decide) (by decide) (sub_eq_zero.mp h0))
          (by decide)
    have h1302_ne : (π ^ 3125) ^ 1302 - π ≠ 0 := by
      rw [sub_ne_zero, ← pow_mul]; intro hEq
      rw [show π ^ (3125 * 1302) = π ^ 6510 by
        rw [show 3125 * 1302 = 6510 + 15624 * 260 by decide, pow_add, pow_mul, hπ.pow_eq_one,
          one_pow, mul_one]] at hEq
      exact absurd (pow_inj_of_isPrimitiveRoot hπ (i := 6510) (j := 1) (by decide) (by decide)
        (by simpa using hEq)) (by decide)
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero h1302_ne
      (by simpa using hne_pow 1 (by simp))) (hne_pow 5 (by simp)))
      (hne_pow 25 (by simp))) (hne_pow 125 (by simp))) (hne_pow 625 (by simp)) h3125
  exact ⟨hdeg, hfac_not_in, hprod_not_in, fun hEq ↦ by
    have hdeg_eq := congrArg natDegree hEq
    rw [hdeg, natDegree_map_eq_of_injective (algebraMap (ZMod 5) (GaloisField 5 6)).injective,
      example5ExplicitGenPoly_natDegree] at hdeg_eq; omega⟩

/-- **Example 5 erratum 5b (explicit polynomial is $2$-constacyclic, not $3$-constacyclic)**:
`example5ExplicitGenPoly ∣ X ^ 3906 - 2`, `¬ (example5ExplicitGenPoly ∣ X ^ 3906 - 3)`, and for
any primitive element $\pi \in \mathbb{F}_{5^6}$ with `section42Lambda (ZMod 5) 3906 π = 3`,
`example5ExplicitGenPoly ≠ section42GenPoly (ZMod 5) 3906 6 π` and
`(section42Theta 5 π) ^ 1302 = algebraMap (ZMod 5) (GaloisField 5 6) 2`. -/
theorem example5_explicit_poly_not_three_constacyclic :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := Classical.decEq (GaloisField 5 6)
    (example5ExplicitGenPoly ∣ X ^ 3906 - 2) ∧
      ¬ (example5ExplicitGenPoly ∣ X ^ 3906 - 3) ∧
      ∀ π : GaloisField 5 6, IsPrimitiveRoot π 15624 →
        section42Lambda (ZMod 5) 3906 π = 3 →
        example5ExplicitGenPoly ≠ section42GenPoly (ZMod 5) 3906 6 π ∧
          (section42Theta 5 π) ^ 1302 = algebraMap (ZMod 5) (GaloisField 5 6) 2 := by
  have hc_cube : ∀ c : ZMod 5, c ^ 3 = 3 → c = 2 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; classical
  obtain ⟨π₂, _, hπ₂_prim, hlam₂, hgen₂, _, _⟩ := example5_q_five_m_six_lambda_two
  obtain ⟨μ₂, hμ₂, hdvd₂, _, _, _, _⟩ :=
    section42_genPoly_props (F := ZMod 5) (K := GaloisField 5 6) (q := 5) (m := 6) (n := 3906)
      (ZMod.card 5).symm (by decide) (by decide) (by decide) (by decide) (by decide) hπ₂_prim
  have hdvd_two : example5ExplicitGenPoly ∣ X ^ 3906 - 2 := by
    rw [← hgen₂]; simpa only [hμ₂, hlam₂, map_ofNat] using hdvd₂
  have hnot_dvd_three : ¬ (example5ExplicitGenPoly ∣ X ^ 3906 - 3) := fun hdvd_three ↦ by
    have hdeg0 := natDegree_eq_zero_of_isUnit (isUnit_of_dvd_one (by
      have hsub := dvd_sub hdvd_two hdvd_three
      rwa [show (X ^ 3906 - 2) - (X ^ 3906 - 3 : (ZMod 5)[X]) = 1 by ring] at hsub))
    rw [example5ExplicitGenPoly_natDegree] at hdeg0; omega
  refine ⟨hdvd_two, hnot_dvd_three, fun π hπ hlam3 ↦ ?_⟩
  obtain ⟨μ₃, hμ₃, hdvd₃, _, _, _, _⟩ :=
    section42_genPoly_props (F := ZMod 5) (K := GaloisField 5 6) (q := 5) (m := 6) (n := 3906)
      (ZMod.card 5).symm (by decide) (by decide) (by decide) (by decide) (by decide) hπ
  obtain ⟨_, _, _, _, hθℓ_q, _⟩ := section42_theta_alpha_identities (q := 5) (m := 6) (n := 3906)
    (by decide) (by decide) (by decide) (by decide) (by decide) hπ
  obtain ⟨c, hc⟩ : (section42Theta 5 π) ^ 1302 ∈
      (algebraMap (ZMod 5) (GaloisField 5 6)).range := by
    rw [mem_range_algebraMap_iff_pow_card_eq_self, ZMod.card 5]; exact hθℓ_q
  have hc3 : c ^ 3 = 3 := (algebraMap (ZMod 5) (GaloisField 5 6)).injective <| by
    rw [map_pow, hc, ← pow_mul, show 1302 * 3 = 3906 by decide]
    exact example5_theta_pow_3906_of_lambda hπ hlam3
  exact ⟨fun hEq ↦ by rw [← hEq, hμ₃, hlam3, map_ofNat] at hdvd₃; exact hnot_dvd_three hdvd₃,
    hc.symm.trans (by rw [hc_cube c hc3])⟩

/-- **Example 5 (`λ = 3` existence)**: for $q = 5$ (`F = ZMod 5`), $m = 6$, and $n = 3906$, there
exists a primitive element $\pi \in \mathbb{F}_{5^6}$ (`IsPrimitiveRoot π 15624`) such that
$\lambda = \theta^n = 3 \in \mathbb{F}_5$ (`section42Lambda (ZMod 5) 3906 π = 3`) and
`section42Code (ZMod 5) 3906 6 π` is a $5$-ary $3$-constacyclic $(3906, 2598, 5; 2)$-perfect
LRC. -/
theorem example5_q_five_m_six :
    let _ : Fact (Nat.Prime 5) := ⟨by decide⟩
    let _ := Classical.decEq (GaloisField 5 6)
    ∃ π : GaloisField 5 6,
      IsPrimitiveRoot π 15624 ∧
        section42Lambda (ZMod 5) 3906 π = 3 ∧
        IsConstacyclicCode (Units.mk0 (3 : ZMod 5) (by decide))
          (section42Code (ZMod 5) 3906 6 π) ∧
        IsPerfectLRCAt (section42Code (ZMod 5) 3906 6 π) 2598 5 2 := by
  have hz5 : (3 : ZMod 5) ≠ 0 ∧ (2 : ZMod 5) ^ 11 = 3 := by decide
  have : Fact (Nat.Prime 5) := ⟨by decide⟩; classical
  obtain ⟨π₂, _, hπ₂, hlam₂, _, _, _⟩ := example5_q_five_m_six_lambda_two
  let π : GaloisField 5 6 := π₂ ^ 11
  have hπ : IsPrimitiveRoot π 15624 := hπ₂.pow_of_coprime 11 (by decide)
  have hθ3 : (section42Theta 5 π) ^ 3906 = algebraMap (ZMod 5) (GaloisField 5 6) 3 := by
    rw [section42Theta_def, show π = π₂ ^ 11 from rfl, ← pow_mul, mul_comm 11, pow_mul, inv_pow,
      ← pow_mul, mul_comm 11 3906, pow_mul, ← inv_pow, ← inv_pow, ← section42Theta_def,
      example5_theta_pow_3906_of_lambda hπ₂ hlam₂, ← map_pow, hz5.2]
  have hlam : section42Lambda (ZMod 5) 3906 π = 3 :=
    (algebraMap (ZMod 5) (GaloisField 5 6)).injective <| by
      rw [section42Lambda_def, algebraMap_descendToBase ⟨3, by rw [ZMod.card 5, hθ3]⟩,
        ZMod.card 5, hθ3]
  obtain ⟨hconst, hperf⟩ := constacyclic_perfectLRC (q := 5) (m := 6) (n := 3906)
    (ZMod.card 5).symm (by decide) (by decide) (by decide) (by decide) (by decide) hπ
    (show ((Units.mk0 (3 : ZMod 5) hz5.1 : (ZMod 5)ˣ) : ZMod 5) = _ from hlam.symm)
  exact ⟨π, hπ, hlam, hconst, by simpa only [show 2 * 3906 / 3 - 6 = 2598 by decide] using hperf⟩

end Section42

end Papers.arxiv_2303_06287
