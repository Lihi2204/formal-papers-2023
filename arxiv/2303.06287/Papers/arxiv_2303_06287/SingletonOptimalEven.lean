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
public import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Cyclic Singleton-Optimal LRCs for Even `q` (`arXiv:2303.06287v1`, Section 3.1)

This module formalizes Section 3.1 of Weijun Fang, Fang-Wei Fu, Bin Chen, and Shu-Tao Xia,
*Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes* (`arXiv:2303.06287v1`),
under standard Lean axioms on canonical `TauCeti` and `PaperLib` coding-theory carriers.

## Main declarations

* `Papers.arxiv_2303_06287.section3RootSetL`,
  `Papers.arxiv_2303_06287.section3RootSetD`,
  `Papers.arxiv_2303_06287.section3GenPoly`,
  `Papers.arxiv_2303_06287.section3Code`
* `Papers.arxiv_2303_06287.map_section3GenPoly`,
  `Papers.arxiv_2303_06287.section3GenPoly_dvd_X_pow_sub_one`,
  `Papers.arxiv_2303_06287.isCyclicCode_section3Code`,
  `Papers.arxiv_2303_06287.finrank_section3Code`,
  `Papers.arxiv_2303_06287.hasDisjointRepairGroups_section3Code`,
  `Papers.arxiv_2303_06287.five_le_hammingMinDist_section3Code`
* `Papers.arxiv_2303_06287.even_q_cyclic_singletonOptimalLRC`,
  `Papers.arxiv_2303_06287.exists_even_q_cyclic_singletonOptimalLRC`,
  `Papers.arxiv_2303_06287.example1_q_four_n_fifteen`
* `Papers.arxiv_2303_06287.odd_q_section3Code_hammingMinDist_eq_five`,
  `Papers.arxiv_2303_06287.example2_q_seven_n_twentyfour`

## Source correspondence

* Section 3.1, Theorem 1 (`\label{even}`, lines 225–299): `section3RootSetL`, `section3RootSetD`,
  `section3GenPoly`, `section3Code`, `even_q_cyclic_singletonOptimalLRC`,
  `exists_even_q_cyclic_singletonOptimalLRC`.
* Section 3.1, Example 1 (lines 305–312): `example1_q_four_n_fifteen`.
* Section 3.1, Proposition 3 (`\label{prop3}`, lines 316–342):
  `odd_q_section3Code_hammingMinDist_eq_five`.
* Section 3.1, Example 2 (lines 344–347): `example2_q_seven_n_twentyfour`.
-/

public section

namespace Papers.arxiv_2303_06287

open Finset Polynomial TauCeti
open PaperLib.InformationTheory.Coding (wordSupport mem_wordSupport card_wordSupport)

/-! ### Private Arithmetic, Primitive-Root, and Finite-Field Helpers -/

section Helpers

private lemma eq_of_pow_eq_of_isPrimitiveRoot {K : Type*} [Field K] {ℓ : ℕ} {ζ : K}
    (hζ : IsPrimitiveRoot ζ ℓ) {i j : ℕ} (hi : i < ℓ) (hj : j < ℓ) (hpow : ζ ^ i = ζ ^ j) :
    i = j := by
  wlog hlt : i ≤ j generalizing i j
  · exact (this hj hi hpow.symm (Nat.le_of_not_le hlt)).symm
  have h1 : ζ ^ (j - i) = 1 := mul_right_cancel₀ (pow_ne_zero _ (hζ.ne_zero (by omega)))
    ((by rw [← pow_add, Nat.sub_add_cancel hlt] : ζ ^ j = ζ ^ (j - i) * ζ ^ i).symm.trans
      (hpow.symm.trans (one_mul _).symm))
  have := Nat.eq_zero_of_dvd_of_lt (hζ.dvd_of_pow_eq_one _ h1) (by omega)
  omega

private lemma pow_ne_one_of_pos_of_lt {K : Type*} [Field K] {n : ℕ} {α : K}
    (hα : IsPrimitiveRoot α n) {k : ℕ} (hk0 : 0 < k) (hkn : k < n) : α ^ k ≠ 1 := fun h1 ↦ by
  have := Nat.le_of_dvd hk0 (hα.dvd_of_pow_eq_one k h1)
  omega

private lemma one_sub_mul_geom_sum {K : Type*} [Ring K] (z : K) (m : ℕ) :
    (1 - z) * ∑ i ∈ Finset.range m, z ^ i = 1 - z ^ m := by
  induction m with
  | zero => simp
  | succ d ih =>
    rw [Finset.sum_range_succ, mul_add, ih, sub_mul, one_mul, sub_add_sub_cancel, ← pow_succ']

private lemma sum_pow_mul_three_eq {K : Type*} [Field K] {m : ℕ} (hm : 0 < m) {α : K}
    (hα : IsPrimitiveRoot α (3 * m)) (e : ℕ) :
    ∑ i ∈ Finset.range m, (α ^ (3 * i)) ^ e = if m ∣ e then (m : K) else 0 := by
  have hζ : IsPrimitiveRoot (α ^ 3) m := hα.pow (by omega : 0 < 3 * m) rfl
  have hterm : ∀ i : ℕ, (α ^ (3 * i)) ^ e = ((α ^ 3) ^ e) ^ i := fun i ↦ by
    rw [← pow_mul, ← pow_mul, ← pow_mul]
    congr 1
    ring
  simp_rw [hterm]
  split_ifs with hdvd
  · rcases hdvd with ⟨k, rfl⟩
    have h1 : (α ^ 3) ^ (m * k) = 1 := by rw [pow_mul, hζ.pow_eq_one, one_pow]
    simp [h1]
  · have hne : (α ^ 3) ^ e ≠ 1 := fun h1 ↦ hdvd (hζ.dvd_of_pow_eq_one e h1)
    have hgeom := one_sub_mul_geom_sum ((α ^ 3) ^ e) m
    have hm1 : ((α ^ 3) ^ e) ^ m = 1 := by
      rw [← pow_mul, mul_comm e m, pow_mul, hζ.pow_eq_one, one_pow]
    rw [hm1, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_left (sub_ne_zero.mpr hne.symm)

private lemma natCast_ne_zero_of_dvd_card_add_one {F : Type*} [Field F] [Fintype F]
    {m : ℕ} (hm : m ∣ Fintype.card F + 1) : (m : F) ≠ 0 := by
  intro h0
  rcases CharP.exists F with ⟨p, _⟩
  have hp : Nat.Prime p := CharP.char_is_prime F p
  have : Fact p.Prime := ⟨hp⟩
  obtain ⟨s, _, hcard⟩ := FiniteField.card F p
  have h1 : p ∣ Fintype.card F + 1 := ((CharP.cast_eq_zero_iff F p m).mp h0).trans hm
  have h2 : p ∣ Fintype.card F := hcard ▸ dvd_pow_self p s.pos.ne'
  exact hp.not_dvd_one (by simpa using Nat.dvd_sub h1 h2)

private lemma zpow_mem_range_of_dvd {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    {m : ℕ} (hm : 0 < m) {α : K} (hα : IsPrimitiveRoot α (3 * m))
    (h3 : 3 ∣ Fintype.card F - 1) {e : ℤ} (he : (m : ℤ) ∣ e) :
    α ^ e ∈ (algebraMap F K).range := by
  rw [mem_range_algebraMap_iff_pow_card_eq_self]
  rcases he with ⟨k, rfl⟩
  rcases h3 with ⟨r, hr⟩
  have hq1 : 1 ≤ Fintype.card F := Nat.le_of_lt Fintype.one_lt_card
  have hsub_z : (Fintype.card F : ℤ) - 1 = 3 * (r : ℤ) := by omega
  have hexp : ((m : ℤ) * k) * ((Fintype.card F : ℤ) - 1) =
      ((3 * m : ℕ) : ℤ) * (k * (r : ℤ)) := by
    rw [hsub_z]
    push_cast
    ring
  have hpow1 : α ^ (((m : ℤ) * k) * ((Fintype.card F : ℤ) - 1)) = 1 := by
    rw [hexp, zpow_mul, zpow_natCast, hα.pow_eq_one, one_zpow]
  have hsplit : α ^ (((m : ℤ) * k) * (Fintype.card F : ℤ)) =
      α ^ (((m : ℤ) * k) * ((Fintype.card F : ℤ) - 1)) * α ^ ((m : ℤ) * k) := by
    rw [← zpow_add₀ (hα.ne_zero (by omega))]
    congr 1
    ring
  rw [← zpow_natCast, ← zpow_mul, hsplit, hpow1, one_mul]

private lemma pow_card_eq_of_eq_zero {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    (p : F[X]) (z : K) (hz : aeval z p = 0) : aeval (z ^ Fintype.card F) p = 0 := by
  rcases CharP.exists F with ⟨char_p, _⟩
  have hp : Nat.Prime char_p := CharP.char_is_prime F char_p
  have : Fact char_p.Prime := ⟨hp⟩
  obtain ⟨s, _, hcard⟩ := FiniteField.card F char_p
  have : CharP K char_p := charP_of_injective_algebraMap (algebraMap F K).injective char_p
  have hpow : aeval (z ^ Fintype.card F) p = (aeval z p) ^ Fintype.card F := by
    rw [aeval_def, aeval_def, eval₂_eq_sum_range, eval₂_eq_sum_range, hcard, sum_pow_char_pow]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_pow, ← map_pow, ← hcard, FiniteField.pow_card, ← pow_mul,
      mul_comm (Fintype.card F) i, pow_mul]
  rw [hpow, hz, zero_pow Fintype.card_pos.ne']

private lemma exists_galoisField_extension_and_primitiveRoot (F : Type*) [Field F] [Fintype F]
    (p s : ℕ) [Fact p.Prime] (hs : 0 < s) (hcard : Fintype.card F = p ^ s)
    {n : ℕ} (_hn0 : 0 < n) (hdvd : n ∣ (Fintype.card F) ^ 2 - 1) :
    ∃ (_ : Algebra F (GaloisField p (2 * s))) (_ : DecidableEq (GaloisField p (2 * s)))
      (α : GaloisField p (2 * s)), IsPrimitiveRoot α n := by
  classical
  have hcharF : CharP F p := by
    rcases CharP.exists F with ⟨p', _⟩
    have hp' : Nat.Prime p' := CharP.char_is_prime F p'
    have : Fact p'.Prime := ⟨hp'⟩
    obtain ⟨s', _, hs'⟩ := FiniteField.card F p'
    rw [hcard] at hs'
    have hp'_eq : p' = p := (Nat.prime_dvd_prime_iff_eq hp' Fact.out).mp
      (hp'.dvd_of_dvd_pow (hs' ▸ dvd_pow_self p' s'.pos.ne'))
    rwa [← hp'_eq]
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let K := GaloisField p (2 * s)
  let _ : Fintype K := Fintype.ofFinite K
  have h2s : 2 * s ≠ 0 := by omega
  have hps1 : 1 ≤ p ^ s := Nat.one_le_pow s p (Fact.out : Nat.Prime p).pos
  have hp2s1 : 1 ≤ p ^ (2 * s) := Nat.one_le_pow (2 * s) p (Fact.out : Nat.Prime p).pos
  have hdvd_poly : (X ^ p ^ s - X : (ZMod p)[X]) ∣ X ^ p ^ (2 * s) - X := by
    have hfac1 : (X ^ p ^ s - X : (ZMod p)[X]) = X * (X ^ (p ^ s - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hps1]
    have hfac2 : (X ^ p ^ (2 * s) - X : (ZMod p)[X]) = X * (X ^ (p ^ (2 * s) - 1) - 1) := by
      rw [mul_sub, mul_one, ← pow_succ', Nat.sub_add_cancel hp2s1]
    rw [hfac1, hfac2]
    refine mul_dvd_mul_left X ?_
    have hexp : p ^ (2 * s) - 1 = (p ^ s - 1) * (p ^ s + 1) := by
      zify [hps1, hp2s1]
      rw [pow_mul]
      ring
    rw [hexp, pow_mul]
    exact sub_one_dvd_pow_sub_one _ _
  have _ : IsSplittingField (ZMod p) F (X ^ p ^ s - X) :=
    FiniteField.isSplittingField_of_card_eq p s hcard
  have hsplits : Splits (map (algebraMap (ZMod p) (GaloisField p (2 * s))) (X ^ p ^ s - X)) :=
    Splits.of_dvd (SplittingField.splits (X ^ p ^ (2 * s) - X : (ZMod p)[X]))
      (Polynomial.map_ne_zero (X_pow_sub_X_ne_zero
        (Nat.one_lt_pow h2s (Fact.out : Nat.Prime p).one_lt)))
      (Polynomial.map_dvd _ hdvd_poly)
  let φ : F →ₐ[ZMod p] GaloisField p (2 * s) :=
    IsSplittingField.lift F (X ^ p ^ s - X) hsplits
  let _ : Algebra F K := RingHom.toAlgebra φ.toRingHom
  have hcardK : Fintype.card K = (Fintype.card F) ^ 2 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card p (2 * s) h2s, hcard, ← pow_mul]
    ring_nf
  obtain ⟨g, hg⟩ := IsCyclic.exists_generator (α := Kˣ)
  have hord_g : orderOf g = (Fintype.card F) ^ 2 - 1 := by
    rw [orderOf_eq_card_of_forall_mem_zpowers hg, Nat.card_eq_fintype_card, Fintype.card_units,
      hcardK]
  obtain ⟨m, hm⟩ := hdvd
  have hord_u : orderOf (g ^ m) = n := by
    rw [orderOf_pow, hord_g, hm]
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [mul_zero] at hm
      have hq1 : 1 < Fintype.card F := Fintype.one_lt_card
      have hq2 : 1 < (Fintype.card F) ^ 2 := one_lt_pow₀ hq1 (by decide)
      omega
    rw [Nat.gcd_eq_right (dvd_mul_left m n), Nat.mul_div_cancel n (Nat.pos_of_ne_zero hm0)]
  exact ⟨inferInstance, inferInstance, ((g ^ m : Kˣ) : K),
    IsPrimitiveRoot.coe_units_iff.mpr (hord_u ▸ IsPrimitiveRoot.orderOf (g ^ m))⟩

private lemma range_mul_three_root_props {K : Type*} [Field K] [DecidableEq K] {m : ℕ}
    (hm : 0 < m) {α : K} (hα : IsPrimitiveRoot α (3 * m)) :
    let L := (Finset.range m).image (fun i ↦ α ^ (3 * i))
    (∀ e : ℕ, ¬ 3 ∣ e → α ^ e ∉ L) ∧
    Set.InjOn (fun i : ℕ ↦ α ^ (3 * i)) (Finset.range m : Set ℕ) ∧
    L.card = m ∧
    (∏ a ∈ L, (X - C a)) = X ^ m - 1 ∧
    (∀ q : ℕ, m ∣ q + 1 → ∀ a ∈ L, a ^ q ∈ L) := by
  intro L
  have hn_pos : 0 < 3 * m := by omega
  have hnotL : ∀ e : ℕ, ¬ 3 ∣ e → α ^ e ∉ L := by
    intro e he3 hmem
    rcases Finset.mem_image.mp hmem with ⟨i, hi, heq⟩
    have hilt : i < m := Finset.mem_range.mp hi
    have hmod : α ^ e = α ^ (e % (3 * m)) := by
      conv_lhs =>
        rw [← Nat.div_add_mod e (3 * m), pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
    have h3i_eq : 3 * i = e % (3 * m) := eq_of_pow_eq_of_isPrimitiveRoot hα (by omega)
      (Nat.mod_lt e hn_pos) (heq.trans hmod)
    have hdiv_mod := Nat.div_add_mod e (3 * m)
    exact he3 ⟨m * (e / (3 * m)) + i, by linarith⟩
  have hinj : Set.InjOn (fun i : ℕ ↦ α ^ (3 * i)) (Finset.range m : Set ℕ) := by
    intro i hi j hj heq
    have := Finset.mem_range.mp hi
    have := Finset.mem_range.mp hj
    have := eq_of_pow_eq_of_isPrimitiveRoot hα (by omega) (by omega) heq
    omega
  have hcard : L.card = m := by rw [Finset.card_image_of_injOn hinj, Finset.card_range]
  have hζ : IsPrimitiveRoot (α ^ 3) m := hα.pow hn_pos rfl
  have hprod : (∏ a ∈ L, (X - C a)) = X ^ m - 1 := by
    rw [Finset.prod_image (fun i hi j hj h ↦ hinj hi hj h)]
    have hpow : ∀ i : ℕ, α ^ (3 * i) = 1 * (α ^ 3) ^ i := fun i ↦ by rw [one_mul, ← pow_mul]
    simp_rw [hpow]
    simpa [one_pow] using prod_X_sub_C_mul_primitiveRoot hm hζ (1 : K)
  have hpowq : ∀ q : ℕ, m ∣ q + 1 → ∀ a ∈ L, a ^ q ∈ L := by
    intro q ⟨u, hu⟩ a ha
    rcases Finset.mem_image.mp ha with ⟨i, hi, rfl⟩
    have hilt : i < m := Finset.mem_range.mp hi
    refine Finset.mem_image.mpr ⟨(i * q) % m, Finset.mem_range.mpr (Nat.mod_lt _ hm), ?_⟩
    have hdiv_mod := Nat.div_add_mod (i * q) m
    have hexp : 3 * i * q = 3 * m * ((i * q) / m) + 3 * ((i * q) % m) := by linarith
    have h1 : α ^ (3 * m * ((i * q) / m)) = 1 := by rw [pow_mul, hα.pow_eq_one, one_pow]
    rw [← pow_mul, hexp, pow_add, h1, one_mul]
  exact ⟨hnotL, hinj, hcard, hprod, hpowq⟩

end Helpers

/-! ### Private Weight-5 Contradiction Engine -/

section WeightFiveContradiction

private lemma exists_inj_fin_five_of_card_eq_five {n : ℕ} [NeZero n] {S : Finset (Fin n)}
    (h0 : (0 : Fin n) ∈ S) (hcard : S.card = 5) :
    ∃ k : Fin 5 → Fin n, Function.Injective k ∧ k 0 = 0 ∧ Finset.univ.image k = S := by
  classical
  let e : Fin 5 ≃ S := (Finset.equivFinOfCardEq hcard).symm
  let i₀ : Fin 5 := e.symm ⟨0, h0⟩
  let f : Fin 5 → Fin n := fun i ↦ (e (Equiv.swap 0 i₀ i) : Fin n)
  have hfinj : Function.Injective f :=
    Subtype.val_injective.comp (e.injective.comp (Equiv.swap 0 i₀).injective)
  refine ⟨f, hfinj, ?_, Finset.eq_of_subset_of_card_le (fun x hx ↦ ?_) ?_⟩
  · simp [f, i₀]
  · rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact (e _).2
  · rw [Finset.card_image_of_injective _ hfinj, Finset.card_univ, Fintype.card_fin, hcard]

private lemma no_weight_five_codeword_of_roots {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] [DecidableEq F] {m n : ℕ} (hm1 : 1 < m) (hm_dvd : m ∣ Fintype.card F + 1)
    (h3 : 3 ∣ Fintype.card F - 1) (hcop : Nat.Coprime m (Fintype.card F - 1))
    (hn : n = 3 * m) {α : K} (hα : IsPrimitiveRoot α n) {g : F[X]} (hg_dvd : g ∣ X ^ n - 1)
    (hrootsL : ∀ i < m, aeval (α ^ (3 * i)) g = 0) (hrootα : aeval α g = 0)
    {c : Fin n → F} (hc : c ∈ cyclicCodeOfGenPoly n g) :
    hammingNorm c ≠ 5 := by
  classical
  intro hwt
  have hn_pos : 0 < n := by omega
  have : NeZero n := ⟨hn_pos.ne'⟩
  have hα3m : IsPrimitiveRoot α (3 * m) := hn ▸ hα
  have hα0 : α ≠ 0 := hα.ne_zero hn_pos.ne'
  have hq_gt1 : 1 < Fintype.card F := Fintype.one_lt_card
  have hm_cast_ne : (m : K) ≠ 0 := by
    simpa only [map_natCast] using (map_ne_zero_iff (algebraMap F K)
      (algebraMap F K).injective).mpr (natCast_ne_zero_of_dvd_card_add_one hm_dvd)
  obtain ⟨j₀, hj₀⟩ := Finset.card_pos.mp (by rw [card_wordSupport, hwt]; omega :
    0 < (wordSupport c).card)
  have hcyc : IsCyclicCode (cyclicCodeOfGenPoly n g) :=
    isConstacyclicCode_one_iff_isCyclicCode.mp
      (isConstacyclicCode_cyclicCodeOfGenPoly (by simpa using hg_dvd))
  have hshift_mem : ∀ s : ℕ, ((cyclicShiftEquiv F n) ^ s) c ∈ cyclicCodeOfGenPoly n g :=
    fun s ↦ by
      induction s with
      | zero => simpa using hc
      | succ s ih => rw [pow_succ', mul_apply_eq_comp]; exact hcyc _ ih
  let s₀ : ℕ := n - (j₀ : ℕ)
  let c' : Fin n → F := ((cyclicShiftEquiv F n) ^ s₀) c
  have hshift_val : ∀ i : Fin n, c' (((cyclicShiftPerm n) ^ s₀) i) = c i := fun i ↦ by
    have hsh := constacyclicShiftEquiv_pow_apply_shift (1 : Fˣ) s₀ c i
    rw [constacyclicShiftEquiv_one] at hsh
    simpa [c'] using hsh
  have hc'_wt : hammingNorm c' = 5 := by
    rw [← card_wordSupport, ← hwt, ← card_wordSupport]
    refine Finset.card_bij (fun (i : Fin n) _ ↦ ((cyclicShiftPerm n) ^ s₀).symm i)
      (fun i hi ↦ by
        have h := hshift_val (((cyclicShiftPerm n) ^ s₀).symm i)
        rw [Equiv.apply_symm_apply] at h
        rw [mem_wordSupport, ← h]
        exact mem_wordSupport.mp hi)
      (fun _ _ _ _ h ↦ ((cyclicShiftPerm n) ^ s₀).symm.injective h)
      (fun y hy ↦ ⟨((cyclicShiftPerm n) ^ s₀) y,
        mem_wordSupport.mpr (by rw [hshift_val]; exact mem_wordSupport.mp hy),
        Equiv.symm_apply_apply _ y⟩)
  have hc'0 : c' 0 ≠ 0 := by
    have hperm_val : ∀ (s : ℕ) (x : Fin n),
        (((cyclicShiftPerm n) ^ s) x : ℕ) = ((x : ℕ) + s) % n := by
      intro s x
      induction s with
      | zero => simp [Nat.mod_eq_of_lt x.2]
      | succ s ih =>
        rw [pow_succ', Equiv.Perm.mul_apply, cyclicShiftPerm_apply_val, ih, ← Nat.add_assoc]
        simp
    have hperm0 : ((cyclicShiftPerm n) ^ s₀) j₀ = 0 := by
      ext
      rw [hperm_val]
      have hadd : (j₀ : ℕ) + s₀ = n := by have := j₀.2; omega
      simp [hadd]
    rw [← hperm0, hshift_val]
    exact mem_wordSupport.mp hj₀
  obtain ⟨k, hkinj, hk0, hk_img⟩ := exists_inj_fin_five_of_card_eq_five
    (mem_wordSupport.mpr hc'0) (by rw [card_wordSupport, hc'_wt])
  let coeff : Fin 5 → F := fun ℓ ↦ c' (k ℓ)
  have hcoeff_ne : ∀ ℓ : Fin 5, coeff ℓ ≠ 0 := fun ℓ ↦ by
    have hmem : k ℓ ∈ wordSupport c' := by
      rw [← hk_img]
      exact Finset.mem_image_of_mem k (Finset.mem_univ ℓ)
    dsimp only [coeff]
    exact mem_wordSupport.mp hmem
  have heval_c' : ∀ z : K, aeval z g = 0 →
      ∑ ℓ : Fin 5, algebraMap F K (coeff ℓ) * z ^ (k ℓ : ℕ) = 0 := by
    intro z hz
    obtain ⟨qpoly, hqpoly⟩ := mem_cyclicCodeOfGenPoly.mp (hshift_mem s₀)
    have hzero : aeval z (codewordToPoly c') = 0 := by rw [hqpoly, map_mul, hz, zero_mul]
    rw [aeval_def, eval₂_eq_sum_range' (algebraMap F K) (natDegree_codewordToPoly_lt c'),
      ← Fin.sum_univ_eq_sum_range] at hzero
    simp_rw [coeff_codewordToPoly] at hzero
    have hsupp : ∑ i : Fin n, algebraMap F K (c' i) * z ^ (i : ℕ) =
        ∑ i ∈ wordSupport c', algebraMap F K (c' i) * z ^ (i : ℕ) :=
      (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ by
        have h0 : c' i = 0 := by by_contra hne; exact hi (mem_wordSupport.mpr hne)
        rw [h0, map_zero, zero_mul]).symm
    rwa [hsupp, ← hk_img, Finset.sum_image (fun a _ b _ h ↦ hkinj h)] at hzero
  let I : Finset (Fin 5) := Finset.univ.filter (fun ℓ : Fin 5 ↦ m ∣ (k ℓ : ℕ))
  let J : Finset (Fin 5) := Finset.univ \ I
  have h0I : (0 : Fin 5) ∈ I := by simp [I, hk0]
  have hI_pos : 1 ≤ I.card := Finset.one_le_card.mpr ⟨0, h0I⟩
  have hI_le3 : I.card ≤ 3 := by
    have hinj : Set.InjOn (fun ℓ : Fin 5 ↦ (k ℓ : ℕ) / m) (I : Set (Fin 5)) :=
      fun a ha b hb hab ↦
        hkinj (Fin.ext (by
          dsimp only at hab
          rw [← Nat.mul_div_cancel' (Finset.mem_filter.mp ha).2,
            ← Nat.mul_div_cancel' (Finset.mem_filter.mp hb).2, hab]))
    calc I.card = (I.image (fun ℓ : Fin 5 ↦ (k ℓ : ℕ) / m)).card :=
          (Finset.card_image_of_injOn hinj).symm
      _ ≤ (Finset.range 3).card := Finset.card_le_card (Finset.image_subset_iff.mpr fun ℓ _ ↦
          Finset.mem_range.mpr (Nat.div_lt_of_lt_mul (by have := (k ℓ).2; omega)))
      _ = 3 := Finset.card_range 3
  have hsum_I_zero : ∑ ℓ ∈ I, coeff ℓ = 0 := by
    have hLsum : ∑ i ∈ Finset.range m,
        ∑ ℓ : Fin 5, algebraMap F K (coeff ℓ) * (α ^ (3 * i)) ^ (k ℓ : ℕ) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ heval_c' (α ^ (3 * i)) (hrootsL i (Finset.mem_range.mp hi))
    rw [Finset.sum_comm] at hLsum
    have hinner : ∀ ℓ : Fin 5,
        ∑ i ∈ Finset.range m, algebraMap F K (coeff ℓ) * (α ^ (3 * i)) ^ (k ℓ : ℕ) =
          if ℓ ∈ I then (m : K) * algebraMap F K (coeff ℓ) else 0 := fun ℓ ↦ by
      rw [← Finset.mul_sum, sum_pow_mul_three_eq (by omega) hα3m (k ℓ : ℕ)]
      simp only [I, Finset.mem_filter, Finset.mem_univ, true_and]
      split_ifs <;> ring
    simp_rw [hinner, Finset.sum_ite_mem, Finset.univ_inter, ← Finset.mul_sum] at hLsum
    have hsumK := (mul_eq_zero.mp hLsum).resolve_left hm_cast_ne
    rw [← map_sum] at hsumK
    exact (algebraMap F K).injective (hsumK.trans (map_zero _).symm)
  have hI_ne1 : I.card ≠ 1 := fun h1 ↦ by
    obtain ⟨x, hx⟩ := Finset.card_eq_one.mp h1
    have hx0 : x = 0 := (Finset.mem_singleton.mp (by rwa [← hx] : (0 : Fin 5) ∈ {x})).symm
    rw [hx, hx0, Finset.sum_singleton] at hsum_I_zero
    exact hcoeff_ne 0 hsum_I_zero
  have hc'_one : ∑ ℓ : Fin 5, coeff ℓ = 0 := by
    have h1 := heval_c' 1 (by simpa using hrootsL 0 (by omega))
    simp only [one_pow, mul_one, ← map_sum] at h1
    exact (algebraMap F K).injective (h1.trans (map_zero _).symm)
  have hζ : IsPrimitiveRoot (α ^ 3) m := hα3m.pow (by omega : 0 < 3 * m) rfl
  have hI_pow3 : ∀ ℓ ∈ I, (α ^ 3) ^ (k ℓ : ℕ) = 1 := fun ℓ hℓ ↦ by
    rcases (Finset.mem_filter.mp hℓ).2 with ⟨r, hr⟩
    rw [hr, pow_mul, hζ.pow_eq_one, one_pow]
  have hIJ_card : I.card + J.card = 5 := by
    rw [← Finset.card_union_of_disjoint disjoint_sdiff,
      Finset.union_sdiff_of_subset (Finset.subset_univ I), Finset.card_univ, Fintype.card_fin]
  have hJ_one : ∑ ℓ ∈ J, coeff ℓ = 0 := by
    have hsp := Finset.sum_union (s₁ := I) (s₂ := J) disjoint_sdiff (f := coeff)
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ I), hsum_I_zero, hc'_one, zero_add] at hsp
    exact hsp.symm
  have hJ_a3 : ∑ ℓ ∈ J, algebraMap F K (coeff ℓ) * (α ^ 3) ^ (k ℓ : ℕ) = 0 := by
    have hsp := Finset.sum_union (s₁ := I) (s₂ := J) disjoint_sdiff
      (f := fun ℓ ↦ algebraMap F K (coeff ℓ) * (α ^ 3) ^ (k ℓ : ℕ))
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ I),
      heval_c' (α ^ 3) (by simpa using hrootsL 1 hm1),
      Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [hI_pow3 ℓ hℓ, mul_one], ← map_sum,
      hsum_I_zero, map_zero, zero_add] at hsp
    exact hsp.symm
  have hSI_range : ∑ ℓ ∈ I, algebraMap F K (coeff ℓ) * α ^ (k ℓ : ℕ) ∈ (algebraMap F K).range :=
    Subring.sum_mem _ fun ℓ hℓ ↦ Subring.mul_mem _ ⟨coeff ℓ, rfl⟩ <| by
      simpa using zpow_mem_range_of_dvd (by omega) hα3m h3
        (Int.ofNat_dvd.mpr (Finset.mem_filter.mp hℓ).2)
  have hJ_a_range :
      ∑ ℓ ∈ J, algebraMap F K (coeff ℓ) * α ^ (k ℓ : ℕ) ∈ (algebraMap F K).range := by
    have hsp := Finset.sum_union (s₁ := I) (s₂ := J) disjoint_sdiff
      (f := fun ℓ ↦ algebraMap F K (coeff ℓ) * α ^ (k ℓ : ℕ))
    rw [Finset.union_sdiff_of_subset (Finset.subset_univ I), heval_c' α hrootα] at hsp
    rw [eq_neg_of_add_eq_zero_right hsp.symm]
    exact Subring.neg_mem _ hSI_range
  have hdvd_contra : ∀ w ∈ J, (m : ℤ) ∣ (k w : ℤ) → False := fun w hw hmw ↦
    (Finset.mem_sdiff.mp hw).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ w, Int.ofNat_dvd.mp hmw⟩)
  have hrange_contra : ∀ w ∈ J, α ^ (k w : ℕ) ∈ (algebraMap F K).range → False := fun w hw hwr ↦ by
    have hpow_q := (mem_range_algebraMap_iff_pow_card_eq_self _).mp hwr
    have hpow_sub1 : α ^ ((k w : ℕ) * (Fintype.card F - 1)) = 1 := mul_right_cancel₀
      (pow_ne_zero _ hα0) (((by rw [← pow_mul, ← pow_add, ← Nat.mul_add_one,
        Nat.sub_add_cancel (Nat.le_of_lt hq_gt1)] : (α ^ (k w : ℕ)) ^ Fintype.card F =
        α ^ ((k w : ℕ) * (Fintype.card F - 1)) * α ^ (k w : ℕ))).symm.trans
        (hpow_q.trans (one_mul _).symm))
    exact hdvd_contra w hw (Int.ofNat_dvd.mpr (hcop.dvd_of_dvd_mul_right
      ((dvd_mul_left m 3).trans (hα3m.dvd_of_pow_eq_one _ hpow_sub1))))
  have hcase : I.card = 3 ∨ I.card = 2 := by omega
  rcases hcase with hI3 | hI2
  · obtain ⟨a, b, hab, hJeq⟩ := Finset.card_eq_two.mp (by omega : J.card = 2)
    have hcb : coeff b = -coeff a := by
      rw [hJeq, Finset.sum_pair hab] at hJ_one
      exact eq_neg_of_add_eq_zero_right hJ_one
    have hp3 : (α ^ 3) ^ (k a : ℕ) = (α ^ 3) ^ (k b : ℕ) := by
      rw [hJeq, Finset.sum_pair hab, hcb, map_neg] at hJ_a3
      have hcaK := (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (hcoeff_ne a)
      exact sub_eq_zero.mp ((mul_eq_zero.mp (by linear_combination hJ_a3 :
        algebraMap F K (coeff a) * ((α ^ 3) ^ (k a : ℕ) - (α ^ 3) ^ (k b : ℕ)) = 0)).resolve_left
        hcaK)
    have hmdvd_diff : (m : ℤ) ∣ (k b : ℤ) - (k a : ℤ) :=
      hζ.zpow_eq_one_iff_dvd _ |>.mp <| by
        rw [zpow_sub₀ (pow_ne_zero 3 hα0), zpow_natCast, zpow_natCast, ← hp3,
          div_self (pow_ne_zero _ (pow_ne_zero 3 hα0))]
    have hdiff_ne1 : α ^ ((k b : ℤ) - (k a : ℤ)) ≠ 1 := fun h1 ↦ by
      rcases ((hn ▸ hα3m).zpow_eq_one_iff_dvd _ |>.mp h1) with ⟨qz, hqz⟩
      have hkab : (k a : ℕ) ≠ (k b : ℕ) := fun h ↦ hab (hkinj (Fin.ext h))
      have hka_lt : (k a : ℕ) < n := (k a).2
      have hkb_lt : (k b : ℕ) < n := (k b).2
      have : qz = 0 := by nlinarith
      subst this
      omega
    have hprod_range : algebraMap F K (coeff a) *
        (1 - α ^ ((k b : ℤ) - (k a : ℤ))) * α ^ (k a : ℕ) ∈ (algebraMap F K).range := by
      rw [hJeq, Finset.sum_pair hab, hcb, map_neg] at hJ_a_range
      have hfac : algebraMap F K (coeff a) * (1 - α ^ ((k b : ℤ) - (k a : ℤ))) * α ^ (k a : ℕ) =
          algebraMap F K (coeff a) * α ^ (k a : ℕ) +
            -algebraMap F K (coeff a) * α ^ (k b : ℕ) := by
        rw [zpow_sub₀ hα0, zpow_natCast, zpow_natCast]
        field_simp [pow_ne_zero _ hα0]
        ring
      rwa [hfac]
    have hpref_ne0 : algebraMap F K (coeff a) * (1 - α ^ ((k b : ℤ) - (k a : ℤ))) ≠ 0 :=
      mul_ne_zero ((map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (hcoeff_ne a))
        (sub_ne_zero.mpr hdiff_ne1.symm)
    obtain ⟨u, hu⟩ := Subring.mul_mem _
      (⟨coeff a, rfl⟩ : algebraMap F K (coeff a) ∈ (algebraMap F K).range)
      (Subring.sub_mem _ (Subring.one_mem _) (zpow_mem_range_of_dvd (by omega) hα3m h3 hmdvd_diff))
    obtain ⟨v, hv⟩ := hprod_range
    exact hrange_contra a (by rw [hJeq]; simp) ⟨u⁻¹ * v, by
      rw [map_mul, map_inv₀, hu, hv, ← mul_assoc, inv_mul_cancel₀ hpref_ne0, one_mul]⟩
  · obtain ⟨a, b, d, hab, had, hbd, hJeq⟩ := Finset.card_eq_three.mp (by omega : J.card = 3)
    have haJ : a ∈ J := by rw [hJeq]; simp
    have hbJ : b ∈ J := by rw [hJeq]; simp
    have hdJ : d ∈ J := by rw [hJeq]; simp
    have hc'_a6 : ∑ ℓ : Fin 5, algebraMap F K (coeff ℓ) * (α ^ 6) ^ (k ℓ : ℕ) = 0 := by
      by_cases hm2 : 2 < m
      · exact heval_c' (α ^ 6) (by simpa using hrootsL 2 hm2)
      · have h6 : α ^ 6 = 1 := by
          have : 3 * m = 6 := by omega
          rw [← this]
          exact hα3m.pow_eq_one
        rw [h6]
        simp only [one_pow, mul_one, ← map_sum, hc'_one, map_zero]
    have h6_eq : ∀ y : ℕ, (α ^ 6) ^ y = ((α ^ 3) ^ y) ^ 2 := fun y ↦ by
      rw [← pow_mul, ← pow_mul, ← pow_mul]
      congr 1
      ring
    have hJ_a6 : ∑ ℓ ∈ J, algebraMap F K (coeff ℓ) * (α ^ 6) ^ (k ℓ : ℕ) = 0 := by
      have hsp := Finset.sum_union (s₁ := I) (s₂ := J) disjoint_sdiff
        (f := fun ℓ ↦ algebraMap F K (coeff ℓ) * (α ^ 6) ^ (k ℓ : ℕ))
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ I), hc'_a6,
        Finset.sum_congr rfl fun ℓ hℓ ↦ by rw [h6_eq, hI_pow3 ℓ hℓ, one_pow, mul_one],
        ← map_sum, hsum_I_zero, map_zero, zero_add] at hsp
      exact hsp.symm
    have hcd : coeff d = -(coeff a + coeff b) := by
      rw [hJeq, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd] at hJ_one
      exact eq_neg_of_add_eq_zero_right (by linear_combination hJ_one)
    rw [hJeq, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd, hcd, map_neg, map_add]
      at hJ_a3 hJ_a6
    set xa := (α ^ 3) ^ (k a : ℕ)
    set xb := (α ^ 3) ^ (k b : ℕ)
    set xd := (α ^ 3) ^ (k d : ℕ)
    rw [h6_eq, h6_eq, h6_eq] at hJ_a6
    change algebraMap F K (coeff a) * xa + (algebraMap F K (coeff b) * xb +
      -(algebraMap F K (coeff a) + algebraMap F K (coeff b)) * xd) = 0 at hJ_a3
    change algebraMap F K (coeff a) * xa ^ 2 + (algebraMap F K (coeff b) * xb ^ 2 +
      -(algebraMap F K (coeff a) + algebraMap F K (coeff b)) * xd ^ 2) = 0 at hJ_a6
    have hcaK := (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (hcoeff_ne a)
    have htwo_eq : xa = xd ∨ xb = xa := by
      rcases mul_eq_zero.mp (by linear_combination (xb + xd) * hJ_a3 - hJ_a6 :
          algebraMap F K (coeff a) * (xa - xd) * (xb - xa) = 0) with h1 | h2
      · exact .inl (sub_eq_zero.mp ((mul_eq_zero.mp h1).resolve_left hcaK))
      · exact .inr (sub_eq_zero.mp h2)
    have hall_three_eq : xa = xd ∧ xb = xd := by
      by_contra hnot
      have hex_w : ∃ w ∈ J, ∀ ℓ : Fin 5, ℓ ≠ w → (α ^ 3) ^ (k ℓ : ℕ) ≠ (α ^ 3) ^ (k w : ℕ) := by
        rcases htwo_eq with haxd | hbxa
        · refine ⟨b, hbJ, fun ℓ hℓb ↦ ?_⟩
          have hxb_ne_xd : xb ≠ xd := fun h ↦ hnot ⟨haxd, h⟩
          by_cases hℓI : ℓ ∈ I
          · rw [hI_pow3 ℓ hℓI]
            intro h1
            exact hdvd_contra b hbJ (Int.ofNat_dvd.mpr (hζ.dvd_of_pow_eq_one _ h1.symm))
          · have hℓJ : ℓ ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ ℓ, hℓI⟩
            rw [hJeq] at hℓJ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hℓJ
            rcases hℓJ with rfl | rfl | rfl
            · change xa ≠ xb; rw [haxd]; exact hxb_ne_xd.symm
            · exact absurd rfl hℓb
            · exact hxb_ne_xd.symm
        · refine ⟨d, hdJ, fun ℓ hℓd ↦ ?_⟩
          have haxd_ne : xa ≠ xd := fun h ↦ hnot ⟨h, hbxa.trans h⟩
          by_cases hℓI : ℓ ∈ I
          · rw [hI_pow3 ℓ hℓI]
            intro h1
            exact hdvd_contra d hdJ (Int.ofNat_dvd.mpr (hζ.dvd_of_pow_eq_one _ h1.symm))
          · have hℓJ : ℓ ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ ℓ, hℓI⟩
            rw [hJeq] at hℓJ
            simp only [Finset.mem_insert, Finset.mem_singleton] at hℓJ
            rcases hℓJ with rfl | rfl | rfl
            · exact haxd_ne
            · change xb ≠ xd; rw [hbxa]; exact haxd_ne
            · exact absurd rfl hℓd
      obtain ⟨w, _, hw_uniq⟩ := hex_w
      have horth : ∑ i ∈ Finset.range m, α ^ (3 * i * (n - (k w : ℕ))) *
          ∑ ℓ : Fin 5, algebraMap F K (coeff ℓ) * (α ^ (3 * i)) ^ (k ℓ : ℕ) = 0 :=
        Finset.sum_eq_zero fun i hi ↦ by
          rw [heval_c' (α ^ (3 * i)) (hrootsL i (Finset.mem_range.mp hi)), mul_zero]
      simp_rw [Finset.mul_sum] at horth
      rw [Finset.sum_comm] at horth
      have hterm_w : ∀ ℓ : Fin 5,
          ∑ i ∈ Finset.range m, α ^ (3 * i * (n - (k w : ℕ))) *
              (algebraMap F K (coeff ℓ) * (α ^ (3 * i)) ^ (k ℓ : ℕ)) =
            if ℓ = w then (m : K) * algebraMap F K (coeff w) else 0 := fun ℓ ↦ by
        have hrew : ∀ i : ℕ, α ^ (3 * i * (n - (k w : ℕ))) *
              (algebraMap F K (coeff ℓ) * (α ^ (3 * i)) ^ (k ℓ : ℕ)) =
              algebraMap F K (coeff ℓ) * (α ^ (3 * i)) ^ (n - (k w : ℕ) + (k ℓ : ℕ)) :=
          fun i ↦ by rw [pow_add, ← pow_mul, ← pow_mul]; ring
        simp_rw [hrew, ← Finset.mul_sum, sum_pow_mul_three_eq (by omega) hα3m]
        split_ifs with hdvd hℓw hℓw
        · rw [hℓw, mul_comm]
        · exfalso
          rcases hdvd with ⟨r, hr⟩
          have hpow1 : (α ^ 3) ^ (n - (k w : ℕ) + (k ℓ : ℕ)) = 1 := by
            rw [hr, pow_mul, hζ.pow_eq_one, one_pow]
          have := (k w).2
          have hexp : (n - (k w : ℕ) + (k ℓ : ℕ)) + (k w : ℕ) = 3 * m + (k ℓ : ℕ) := by omega
          have h1 : (α ^ 3) ^ (3 * m + (k ℓ : ℕ)) = (α ^ 3) ^ (k w : ℕ) := by
            rw [← hexp, pow_add, hpow1, one_mul]
          rw [pow_add, mul_comm 3 m, pow_mul, hζ.pow_eq_one, one_pow, one_mul] at h1
          exact hw_uniq ℓ hℓw h1
        · exfalso
          apply hdvd
          have := (k w).2
          have heq : (k ℓ : ℕ) = (k w : ℕ) := congrArg (fun x ↦ (k x : ℕ)) hℓw
          rw [show n - (k w : ℕ) + (k ℓ : ℕ) = 3 * m by omega]
          exact dvd_mul_left m 3
        · rw [mul_zero]
      simp only [hterm_w, sum_ite_eq', mem_univ, ↓reduceIte, mul_eq_zero, map_eq_zero] at horth
      rcases horth with hm0 | hcw0
      · exact hm_cast_ne hm0
      · exact hcoeff_ne w hcw0
    have hmdvd_ad : (m : ℤ) ∣ (k a : ℤ) - (k d : ℤ) :=
      hζ.zpow_eq_one_iff_dvd _ |>.mp <| by
        rw [zpow_sub₀ (pow_ne_zero 3 hα0), zpow_natCast, zpow_natCast]
        exact div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero 3 hα0)) |>.mpr hall_three_eq.1
    have hmdvd_bd : (m : ℤ) ∣ (k b : ℤ) - (k d : ℤ) :=
      hζ.zpow_eq_one_iff_dvd _ |>.mp <| by
        rw [zpow_sub₀ (pow_ne_zero 3 hα0), zpow_natCast, zpow_natCast]
        exact div_eq_one_iff_eq (pow_ne_zero _ (pow_ne_zero 3 hα0)) |>.mpr hall_three_eq.2
    have hSI_ne0 : ∑ ℓ ∈ I, algebraMap F K (coeff ℓ) * α ^ (k ℓ : ℕ) ≠ 0 := by
      obtain ⟨u, v, huv, hIeq⟩ := Finset.card_eq_two.mp hI2
      have h0uv : (0 : Fin 5) = u ∨ (0 : Fin 5) = v := by simpa [hIeq] using h0I
      wlog h0u : (0 : Fin 5) = u generalizing u v
      · have h0v : (0 : Fin 5) = v := h0uv.resolve_left h0u
        exact this v u huv.symm (by rw [hIeq, Finset.pair_comm]) (.inl h0v) h0v
      subst h0u
      rw [hIeq, Finset.sum_pair huv] at hsum_I_zero ⊢
      have hcv : coeff v = -coeff 0 := eq_neg_of_add_eq_zero_right hsum_I_zero
      rw [hcv, hk0, Fin.val_zero, pow_zero, mul_one, map_neg]
      have hkv_pos : 0 < (k v : ℕ) := by
        have : (k v : ℕ) ≠ 0 := fun h ↦ huv (hkinj (Fin.ext (by rw [hk0, Fin.val_zero, h])))
        omega
      have hfac : algebraMap F K (coeff 0) + -algebraMap F K (coeff 0) * α ^ (k v : ℕ) =
          algebraMap F K (coeff 0) * (1 - α ^ (k v : ℕ)) := by ring
      rw [hfac]
      exact mul_ne_zero
        ((map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr (hcoeff_ne 0))
        (sub_ne_zero.mpr (pow_ne_one_of_pos_of_lt hα hkv_pos (k v).2).symm)
    let W : K := algebraMap F K (coeff a) * α ^ ((k a : ℤ) - (k d : ℤ)) +
      algebraMap F K (coeff b) * α ^ ((k b : ℤ) - (k d : ℤ)) + algebraMap F K (coeff d)
    have hW_mul : W * α ^ (k d : ℕ) = ∑ ℓ ∈ J, algebraMap F K (coeff ℓ) * α ^ (k ℓ : ℕ) := by
      rw [hJeq, Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]
      dsimp only [W]
      rw [zpow_sub₀ hα0, zpow_sub₀ hα0, zpow_natCast, zpow_natCast, zpow_natCast]
      field_simp [pow_ne_zero _ hα0]
      ring
    have hJ_a_ne0 : ∑ ℓ ∈ J, algebraMap F K (coeff ℓ) * α ^ (k ℓ : ℕ) ≠ 0 := fun h0 ↦ by
      have hsp := Finset.sum_union (s₁ := I) (s₂ := J) disjoint_sdiff
        (f := fun ℓ ↦ algebraMap F K (coeff ℓ) * α ^ (k ℓ : ℕ))
      rw [Finset.union_sdiff_of_subset (Finset.subset_univ I), heval_c' α hrootα, h0, add_zero]
        at hsp
      exact hSI_ne0 hsp.symm
    have hW_ne0 : W ≠ 0 := fun h0 ↦ hJ_a_ne0 (by rw [← hW_mul, h0, zero_mul])
    obtain ⟨u, hu⟩ := Subring.add_mem (algebraMap F K).range
      (Subring.add_mem (algebraMap F K).range
        (Subring.mul_mem (algebraMap F K).range ⟨coeff a, rfl⟩
          (zpow_mem_range_of_dvd (by omega) hα3m h3 hmdvd_ad))
        (Subring.mul_mem (algebraMap F K).range ⟨coeff b, rfl⟩
          (zpow_mem_range_of_dvd (by omega) hα3m h3 hmdvd_bd)))
      ⟨coeff d, rfl⟩
    obtain ⟨v, hv⟩ := hJ_a_range
    exact hrange_contra d hdJ ⟨u⁻¹ * v, by
      rw [map_mul, map_inv₀, hu, hv, ← hW_mul, ← mul_assoc, inv_mul_cancel₀ hW_ne0, one_mul]⟩

end WeightFiveContradiction

/-! ### Section 3.1: Construction, Theorem 1 (`\label{even}`), Example 1, Proposition 3
(`\label{prop3}`), and Example 2 -/

section Section31

/-- The root subset $L = \{1, \alpha^3, \alpha^6, \dots, \alpha^{3q}\}$ from Section 3.1
(`main.tex`, line 227). -/
def section3RootSetL {K : Type*} [CommRing K] [DecidableEq K] (q : ℕ) (α : K) : Finset K :=
  (Finset.range (q + 1)).image (fun i ↦ α ^ (3 * i))

/-- Definitional equation for `section3RootSetL`. -/
theorem section3RootSetL_def {K : Type*} [CommRing K] [DecidableEq K] (q : ℕ) (α : K) :
    section3RootSetL q α = (Finset.range (q + 1)).image (fun i ↦ α ^ (3 * i)) := by
  rfl

/-- The root subset $D = \{\alpha, \alpha^{q-1}, \alpha^q, \alpha^{q+1}, \alpha^{q+2}\}$ from
Section 3.1 (`main.tex`, line 229). -/
def section3RootSetD {K : Type*} [CommRing K] [DecidableEq K] (q : ℕ) (α : K) : Finset K :=
  {α, α ^ (q - 1), α ^ q, α ^ (q + 1), α ^ (q + 2)}

/-- Definitional equation for `section3RootSetD`. -/
theorem section3RootSetD_def {K : Type*} [CommRing K] [DecidableEq K] (q : ℕ) (α : K) :
    section3RootSetD q α = {α, α ^ (q - 1), α ^ q, α ^ (q + 1), α ^ (q + 2)} := by
  rfl

/-- The generator polynomial $g(x) = \prod_{a \in L \cup D} (x - a) \in F[X]$ from Section 3.1
(`main.tex`, line 231). -/
noncomputable def section3GenPoly (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (α : K) : F[X] :=
  genPolyOfRoots F (section3RootSetL (Fintype.card F) α ∪ section3RootSetD (Fintype.card F) α)

/-- Definitional equation for `section3GenPoly`. -/
theorem section3GenPoly_def (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (α : K) :
    section3GenPoly F α =
      genPolyOfRoots F
        (section3RootSetL (Fintype.card F) α ∪ section3RootSetD (Fintype.card F) α) := by
  rfl

/-- The $q$-ary cyclic code $C = \langle g(x) \rangle$ of length $n$ from Section 3.1
(`main.tex`, line 232). -/
noncomputable def section3Code (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n : ℕ) (α : K) :
    LinearCode F (Fin n) :=
  cyclicCodeOfGenPoly n (section3GenPoly F α)

/-- Definitional equation for `section3Code`. -/
theorem section3Code_def (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n : ℕ) (α : K) :
    section3Code F n α = cyclicCodeOfGenPoly n (section3GenPoly F α) := by
  rfl

private lemma section3_card_ge_four {F : Type*} [Field F] [Fintype F]
    (h3 : 3 ∣ Fintype.card F - 1) : 4 ≤ Fintype.card F := by
  have := Fintype.one_lt_card (α := F)
  rcases h3 with ⟨m, hm⟩
  rcases m with _ | m <;> omega

private lemma section3_rootSet_props {F K : Type*} [Field F] [Fintype F] [Field K]
    [DecidableEq K] {α : K} (h3 : 3 ∣ Fintype.card F - 1)
    (hα : IsPrimitiveRoot α (3 * (Fintype.card F + 1))) :
    let q := Fintype.card F
    let S := section3RootSetL q α ∪ section3RootSetD q α
    (∀ a ∈ S, a ^ q ∈ S) ∧ S.card = q + 4 ∧
    (∏ a ∈ S, (X - C a)) =
      (X ^ (q + 1) - 1) * (X - C α) * (X - C (α ^ q)) * (X - C (α ^ (q + 1))) := by
  intro q S
  have hq4 : 4 ≤ q := section3_card_ge_four h3
  have hn_pos : 0 < 3 * (q + 1) := by omega
  obtain ⟨hnotL, _, hL_card, hL_prod, hL_powq⟩ :=
    range_mul_three_root_props (by omega : 0 < q + 1) hα
  rcases h3 with ⟨r, hr⟩
  have hqm1_mem : α ^ (q - 1) ∈ section3RootSetL q α :=
    Finset.mem_image.mpr ⟨r, Finset.mem_range.mpr (by omega), by rw [← hr]⟩
  have hqp2_mem : α ^ (q + 2) ∈ section3RootSetL q α :=
    Finset.mem_image.mpr ⟨r + 1, Finset.mem_range.mpr (by omega), by congr 1; omega⟩
  have hα_notL : α ∉ section3RootSetL q α := by
    rw [section3RootSetL_def]
    simpa only [pow_one] using hnotL 1 (by omega)
  have hαq_notL : α ^ q ∉ section3RootSetL q α := by
    rw [section3RootSetL_def]
    exact hnotL q (by omega)
  have hαq1_notL : α ^ (q + 1) ∉ section3RootSetL q α := by
    rw [section3RootSetL_def]
    exact hnotL (q + 1) (by omega)
  have hne_1_q : α ≠ α ^ q := fun h ↦ by
    have h1 : α ^ 1 = α ^ q := by rw [pow_one]; exact h
    have := eq_of_pow_eq_of_isPrimitiveRoot hα (by omega) (by omega) h1
    omega
  have hne_1_q1 : α ≠ α ^ (q + 1) := fun h ↦ by
    have h1 : α ^ 1 = α ^ (q + 1) := by rw [pow_one]; exact h
    have := eq_of_pow_eq_of_isPrimitiveRoot hα (by omega) (by omega) h1
    omega
  have hne_q_q1 : α ^ q ≠ α ^ (q + 1) := fun h ↦ by
    have := eq_of_pow_eq_of_isPrimitiveRoot hα (by omega) (by omega) h
    omega
  have hSeq : S = insert α (insert (α ^ q) (insert (α ^ (q + 1)) (section3RootSetL q α))) := by
    ext x
    simp only [S, section3RootSetD_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    exact ⟨by rintro (h | rfl | rfl | rfl | rfl | rfl) <;> tauto,
      by rintro (rfl | rfl | rfl | h) <;> tauto⟩
  have hq_eq : q = 3 * r + 1 := by omega
  refine ⟨fun a ha ↦ ?_, ?_, ?_⟩
  · rw [hSeq] at ha ⊢
    simp only [Finset.mem_insert] at ha ⊢
    rcases ha with rfl | rfl | rfl | haL
    · exact .inr (.inl rfl)
    · left
      have hexp : q * q = 3 * (q + 1) * r + 1 := by nlinarith
      rw [← pow_mul, hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul, pow_one]
    · right; right; left
      have hexp : (q + 1) * q = 3 * (q + 1) * r + (q + 1) := by nlinarith
      rw [← pow_mul, hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
    · rw [section3RootSetL_def] at haL ⊢
      exact .inr (.inr (.inr (hL_powq q (dvd_refl _) a haL)))
  · rw [hSeq, Finset.card_insert_of_notMem (by simp [hne_1_q, hne_1_q1, hα_notL]),
      Finset.card_insert_of_notMem (by simp [hne_q_q1, hαq_notL]),
      Finset.card_insert_of_notMem hαq1_notL, section3RootSetL_def, hL_card]
  · rw [hSeq, Finset.prod_insert (by simp [hne_1_q, hne_1_q1, hα_notL]),
      Finset.prod_insert (by simp [hne_q_q1, hαq_notL]), Finset.prod_insert hαq1_notL,
      section3RootSetL_def, hL_prod]
    ring

/-- Factorization of `section3GenPoly F α` over an extension field `K` (`main.tex`, line 238):
$g(x) = (x^{q+1} - 1)(x - \alpha)(x - \alpha^q)(x - \alpha^{q+1})$. -/
theorem map_section3GenPoly {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [DecidableEq K] {α : K} (h3 : 3 ∣ Fintype.card F - 1)
    (hα : IsPrimitiveRoot α (3 * (Fintype.card F + 1))) :
    (section3GenPoly F α).map (algebraMap F K) =
      (X ^ (Fintype.card F + 1) - 1) * (X - C α) *
        (X - C (α ^ Fintype.card F)) * (X - C (α ^ (Fintype.card F + 1))) := by
  obtain ⟨hclosed, _, hprod⟩ := section3_rootSet_props h3 hα
  rw [section3GenPoly_def, map_genPolyOfRoots_of_mapsTo_pow hclosed, hprod]

/-- `section3GenPoly F α` divides $X^{3(q+1)} - 1$ in $F[X]$. -/
theorem section3GenPoly_dvd_X_pow_sub_one {F K : Type*} [Field F] [Fintype F] [Field K]
    [Algebra F K] [DecidableEq K] {α : K} (h3 : 3 ∣ Fintype.card F - 1)
    (hα : IsPrimitiveRoot α (3 * (Fintype.card F + 1))) :
    section3GenPoly F α ∣ X ^ (3 * (Fintype.card F + 1)) - 1 := by
  obtain ⟨hclosed, _, _⟩ := section3_rootSet_props h3 hα
  rw [section3GenPoly_def]
  have hdvd := genPolyOfRoots_dvd_X_pow_sub_C hclosed (n := 3 * (Fintype.card F + 1)) (μ := 1)
    (fun a ha ↦ by
      rw [map_one]
      simp only [section3RootSetL_def, section3RootSetD_def, Finset.mem_union,
        Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ha
      rcases ha with ⟨i, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl <;>
        first | exact hα.pow_eq_one |
          (rw [← pow_mul, mul_comm _ (3 * (Fintype.card F + 1)), pow_mul, hα.pow_eq_one,
            one_pow]))
  rwa [map_one] at hdvd

/-- `section3Code F (3 * (q + 1)) α` is a cyclic code (`main.tex`, line 232). -/
theorem isCyclicCode_section3Code {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [DecidableEq K] {α : K} (h3 : 3 ∣ Fintype.card F - 1)
    (hα : IsPrimitiveRoot α (3 * (Fintype.card F + 1))) :
    IsCyclicCode (section3Code F (3 * (Fintype.card F + 1)) α) := by
  have hq4 : 4 ≤ Fintype.card F := section3_card_ge_four h3
  have : NeZero (3 * (Fintype.card F + 1)) := ⟨by omega⟩
  exact isConstacyclicCode_one_iff_isCyclicCode.mp (isConstacyclicCode_cyclicCodeOfGenPoly
    (by simpa using section3GenPoly_dvd_X_pow_sub_one h3 hα))

/-- Dimension of `section3Code F (3 * (q + 1)) α` is $2q - 1$ (`main.tex`, line 240). -/
theorem finrank_section3Code {F K : Type*} [Field F] [Fintype F]
    [Field K] [Algebra F K] [DecidableEq K] {α : K} (h3 : 3 ∣ Fintype.card F - 1)
    (hα : IsPrimitiveRoot α (3 * (Fintype.card F + 1))) :
    Module.finrank F (section3Code F (3 * (Fintype.card F + 1)) α) = 2 * Fintype.card F - 1 := by
  have hq4 : 4 ≤ Fintype.card F := section3_card_ge_four h3
  have : NeZero (3 * (Fintype.card F + 1)) := ⟨by omega⟩
  obtain ⟨hclosed, hcard, _⟩ := section3_rootSet_props h3 hα
  rw [section3Code_def, finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C
    (section3GenPoly_dvd_X_pow_sub_one h3 hα), section3GenPoly_def,
    natDegree_genPolyOfRoots hclosed, hcard]
  omega

/-- `section3Code F (3 * (q + 1)) α` has disjoint local repair groups of locality $r = 2$
(`main.tex`, line 240). -/
theorem hasDisjointRepairGroups_section3Code {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] {α : K} (h3 : 3 ∣ Fintype.card F - 1)
    (hα : IsPrimitiveRoot α (3 * (Fintype.card F + 1))) :
    HasDisjointRepairGroups (section3Code F (3 * (Fintype.card F + 1)) α) 2 := by
  have hq4 : 4 ≤ Fintype.card F := section3_card_ge_four h3
  obtain ⟨hclosed, _, _⟩ := section3_rootSet_props h3 hα
  refine hasDisjointRepairGroups_constacyclic_of_roots (ℓ := Fintype.card F + 1) (r := 2)
    (by omega) (by ring) hα (ξ := 1) (μ := 1) (c := 1) (by simp) (by simp)
    (by simpa using section3GenPoly_dvd_X_pow_sub_one h3 hα) fun i hi ↦ ?_
  rw [one_mul, mul_comm i 3, section3GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
  exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩)

/-- BCH lower bound $d(C) \ge 5$ on `section3Code F (3 * (q + 1)) α` (`main.tex`, line 240). -/
theorem five_le_hammingMinDist_section3Code {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] {α : K} (h3 : 3 ∣ Fintype.card F - 1)
    (hα : IsPrimitiveRoot α (3 * (Fintype.card F + 1))) :
    5 ≤ (section3Code F (3 * (Fintype.card F + 1)) α :
      Set (Fin (3 * (Fintype.card F + 1)) → F)).hammingMinDist := by
  have hq4 : 4 ≤ Fintype.card F := section3_card_ge_four h3
  have : NeZero (3 * (Fintype.card F + 1)) := ⟨by omega⟩
  obtain ⟨hclosed, _, _⟩ := section3_rootSet_props h3 hα
  have hne_bot : section3Code F (3 * (Fintype.card F + 1)) α ≠ ⊥ := fun hbot ↦ by
    have hfr := finrank_section3Code (F := F) h3 hα
    rw [hbot, finrank_bot] at hfr
    omega
  refine bch_bound_constacyclic_nat (θ := (1 : K)) one_ne_zero hα (Fintype.card F - 1) 1
    (Nat.coprime_one_left _) (by omega : 2 ≤ 5) (fun i hi ↦ ?_) hne_bot
  rw [one_mul, mul_one, section3GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
  refine Finset.mem_union_right _ ?_
  simp only [section3RootSetD_def, Finset.mem_insert, Finset.mem_singleton]
  have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
  rcases hi4 with rfl | rfl | rfl | rfl
  · exact .inr (.inl (by simp))
  · exact .inr (.inr (.inl (by congr 1; omega)))
  · exact .inr (.inr (.inr (.inl (by congr 1; omega))))
  · exact .inr (.inr (.inr (.inr (by congr 1; omega))))

/-- **Theorem 1 (`\label{even}`, Section 3.1, lines 225–299)**:
when $q = |F|$ is even with $3 \mid (q - 1)$, $n = 3(q + 1)$, and $\alpha \in K$ is a primitive
$n$-th root of unity in an extension field $K$ of $F$, `section3Code F n α` is a $q$-ary cyclic
Singleton-optimal $(n, 2q - 1, 6; 2)$-LRC with disjoint local repair groups. -/
theorem even_q_cyclic_singletonOptimalLRC {F K : Type*} [Field F] [Fintype F] [DecidableEq F]
    [Field K] [Algebra F K] [DecidableEq K] {n : ℕ} {α : K}
    (heven : Even (Fintype.card F)) (h3 : 3 ∣ Fintype.card F - 1)
    (hn : n = 3 * (Fintype.card F + 1)) (hα : IsPrimitiveRoot α n) :
    IsCyclicCode (section3Code F n α) ∧
      HasDisjointRepairGroups (section3Code F n α) 2 ∧
      IsSingletonOptimalLRCAt (section3Code F n α) (2 * Fintype.card F - 1) 6 2 := by
  subst hn
  have hq4 : 4 ≤ Fintype.card F := section3_card_ge_four h3
  obtain ⟨hclosed, _, _⟩ := section3_rootSet_props h3 hα
  have hdisj := hasDisjointRepairGroups_section3Code (F := F) h3 hα
  have hfr := finrank_section3Code (F := F) h3 hα
  have hge5 := five_le_hammingMinDist_section3Code (F := F) h3 hα
  have hle6 : (section3Code F (3 * (Fintype.card F + 1)) α :
      Set (Fin (3 * (Fintype.card F + 1)) → F)).hammingMinDist ≤ 6 := by
    have hbnd := singleton_type_bound (by omega) (by omega)
      hdisj.isLocallyRepairable.hasBoundedLocality
    rw [hfr] at hbnd
    omega
  have hcop : Nat.Coprime (Fintype.card F + 1) (Fintype.card F - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd2 : Nat.gcd (Fintype.card F + 1) (Fintype.card F - 1) ∣ 2 := by
      have hsub : (Fintype.card F + 1) - (Fintype.card F - 1) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_right _ _)
    have hodd_g : Odd (Nat.gcd (Fintype.card F + 1) (Fintype.card F - 1)) :=
      heven.add_one.of_dvd_nat (Nat.gcd_dvd_left _ _)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact h1
    · exfalso
      rw [h2] at hodd_g
      exact (Nat.not_even_iff_odd.mpr hodd_g) ⟨1, rfl⟩
  have hne5 : (section3Code F (3 * (Fintype.card F + 1)) α :
      Set (Fin (3 * (Fintype.card F + 1)) → F)).hammingMinDist ≠ 5 := fun hd5 ↦ by
    obtain ⟨x, hx, y, hy, _, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist
      (Set.hammingMinDist_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 5) hge5))
    exact no_weight_five_codeword_of_roots (by omega) (dvd_refl _) h3 hcop rfl hα
      (section3GenPoly_dvd_X_pow_sub_one h3 hα)
      (fun i hi ↦ by
        rw [section3GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
        exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr hi, rfl⟩))
      (by
        rw [section3GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
        exact Finset.mem_union_right _ (by simp [section3RootSetD_def]))
      (Submodule.sub_mem _ hx hy)
      (by rw [← hammingDist_eq_hammingNorm_sub, hdist]; exact hd5)
  refine ⟨isCyclicCode_section3Code (F := F) h3 hα, hdisj,
    isSingletonOptimalLRCAt_iff_eq.mpr ⟨hfr, by omega, by omega, by omega,
      hdisj.isLocallyRepairable.hasBoundedLocality, by omega⟩⟩

/-- Existential non-vacuity of Theorem 1 over `GaloisField p (2 * s)` when
`Fintype.card F = p ^ s`. -/
theorem exists_even_q_cyclic_singletonOptimalLRC (F : Type*) [Field F] [Fintype F] [DecidableEq F]
    (p s : ℕ) [Fact p.Prime] (hs : 0 < s) (hcard : Fintype.card F = p ^ s)
    (heven : Even (Fintype.card F)) (h3 : 3 ∣ Fintype.card F - 1) :
    ∃ (_ : Algebra F (GaloisField p (2 * s))) (_ : DecidableEq (GaloisField p (2 * s)))
      (α : GaloisField p (2 * s)),
      IsPrimitiveRoot α (3 * (Fintype.card F + 1)) ∧
      IsCyclicCode (section3Code F (3 * (Fintype.card F + 1)) α) ∧
      HasDisjointRepairGroups (section3Code F (3 * (Fintype.card F + 1)) α) 2 ∧
      IsSingletonOptimalLRCAt (section3Code F (3 * (Fintype.card F + 1)) α)
        (2 * Fintype.card F - 1) 6 2 := by
  have hq4 : 4 ≤ Fintype.card F := section3_card_ge_four h3
  have hdvd : 3 * (Fintype.card F + 1) ∣ (Fintype.card F) ^ 2 - 1 := by
    rcases h3 with ⟨m, hm⟩
    refine ⟨m, ?_⟩
    zify [Nat.one_le_iff_ne_zero.mpr (by omega : Fintype.card F ≠ 0),
      show 1 ≤ (Fintype.card F) ^ 2 by nlinarith] at hm ⊢
    linear_combination (Fintype.card F + 1 : ℤ) * hm
  obtain ⟨hAlg, hDec, α, hα⟩ :=
    exists_galoisField_extension_and_primitiveRoot F p s hs hcard (by omega) hdvd
  let _ : Algebra F (GaloisField p (2 * s)) := hAlg
  let _ : DecidableEq (GaloisField p (2 * s)) := hDec
  exact ⟨hAlg, hDec, α, hα, even_q_cyclic_singletonOptimalLRC heven h3 rfl hα⟩

/-- Local primality instance for `2`, equipping `GaloisField 2 2` with its field structure. -/
local instance instFactPrimeTwo : Fact (Nat.Prime 2) := ⟨by decide⟩

/-- Local `Fintype` instance on `GaloisField 2 2` for Example 1. -/
noncomputable local instance instFintypeGF22 : Fintype (GaloisField 2 2) := Fintype.ofFinite _

/-- Local `DecidableEq` instance on `GaloisField 2 2` for Example 1. -/
noncomputable local instance instDecEqGF22 : DecidableEq (GaloisField 2 2) := Classical.decEq _

/-- **Example 1 (Section 3.1, lines 305–312)**:
over $\mathbb{F}_4 = \text{GaloisField } 2\, 2$ and $\mathbb{F}_{16} = \text{GaloisField } 2\, 4$,
there exist $\omega_0 \in \mathbb{F}_4$ ($\omega_0^2 + \omega_0 + 1 = 0$) and
$\alpha \in \mathbb{F}_{16}$ with $\omega = \alpha^5 = \omega_0$, $\alpha^2 + \alpha + \omega = 0$,
$\alpha + \alpha^4 = 1$, $g(x) = (x^5 - 1)(x^2 - x + \omega)(x - \omega)$, and
`section3Code (GaloisField 2 2) 15 α` a cyclic Singleton-optimal $(15, 7, 6; 2)$-LRC. -/
theorem example1_q_four_n_fifteen :
    ∃ (_ : Algebra (GaloisField 2 2) (GaloisField 2 4))
      (_ : DecidableEq (GaloisField 2 4))
      (ω₀ : GaloisField 2 2) (α : GaloisField 2 4),
      IsPrimitiveRoot ω₀ 3 ∧
      ω₀ ^ 2 + ω₀ + 1 = 0 ∧
      IsPrimitiveRoot α 15 ∧
      α ^ 5 = algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀ ∧
      α ^ 2 + α + algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀ = 0 ∧
      α + α ^ 4 = 1 ∧
      (section3GenPoly (GaloisField 2 2) α).map
          (algebraMap (GaloisField 2 2) (GaloisField 2 4)) =
        (X ^ 5 - 1) *
          (X ^ 2 - X + C (algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀)) *
          (X - C (algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀)) ∧
      IsCyclicCode (section3Code (GaloisField 2 2) 15 α) ∧
      HasDisjointRepairGroups (section3Code (GaloisField 2 2) 15 α) 2 ∧
      IsSingletonOptimalLRCAt (section3Code (GaloisField 2 2) 15 α) 7 6 2 := by
  classical
  have hcardF : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 (n := 2) (by decide)]
    norm_num
  obtain ⟨hAlg, hDec, α₀, hα₀⟩ :=
    exists_galoisField_extension_and_primitiveRoot (GaloisField 2 2) 2 2 (by decide) hcardF
      (n := 15) (by decide) (by rw [hcardF]; decide)
  let _ : Algebra (GaloisField 2 2) (GaloisField 2 4) := hAlg
  let _ : DecidableEq (GaloisField 2 4) := hDec
  have htwoK : (2 : GaloisField 2 4) = 0 := CharP.cast_eq_zero _ 2
  have hfac15 : (α₀ ^ 5 - 1) * (α₀ ^ 2 + α₀ + 1) *
      (α₀ ^ 4 + α₀ + 1) * (α₀ ^ 4 + α₀ ^ 3 + 1) = 0 := by
    have hpoly : (α₀ ^ 5 - 1) * (α₀ ^ 2 + α₀ + 1) *
        (α₀ ^ 4 + α₀ + 1) * (α₀ ^ 4 + α₀ ^ 3 + 1) =
        (α₀ ^ 15 - 1) + (2 : GaloisField 2 4) *
          (-α₀ - α₀ ^ 2 - α₀ ^ 3 - 2 * α₀ ^ 4 - 2 * α₀ ^ 5 - α₀ ^ 6 +
            α₀ ^ 9 + 2 * α₀ ^ 10 + 2 * α₀ ^ 11 + α₀ ^ 12 + α₀ ^ 13 + α₀ ^ 14) := by ring
    rw [hpoly, sub_eq_zero.mpr hα₀.pow_eq_one, htwoK, zero_mul, add_zero]
  have h5_ne0 : α₀ ^ 5 - 1 ≠ 0 :=
    sub_ne_zero.mpr (pow_ne_one_of_pos_of_lt hα₀ (by decide) (by decide))
  have h3_ne0 : α₀ ^ 2 + α₀ + 1 ≠ 0 := fun h0 ↦
    pow_ne_one_of_pos_of_lt hα₀ (by decide) (by decide)
      (sub_eq_zero.mp (by linear_combination (α₀ - 1) * h0 : α₀ ^ 3 - 1 = 0))
  have hex_α : ∃ α : GaloisField 2 4, IsPrimitiveRoot α 15 ∧ α ^ 4 + α + 1 = 0 := by
    rcases mul_eq_zero.mp hfac15 with h123 | h2
    · rcases mul_eq_zero.mp h123 with h12 | h1
      · exact absurd h12 (mul_ne_zero h5_ne0 h3_ne0)
      · exact ⟨α₀, hα₀, h1⟩
    · refine ⟨α₀ ^ 14, hα₀.pow_of_coprime 14 (by decide), ?_⟩
      have hmul : ((α₀ ^ 14) ^ 4 + α₀ ^ 14 + 1) * α₀ ^ 4 =
          (α₀ ^ 4 + α₀ ^ 3 + 1) + (α₀ ^ 15 - 1) * (α₀ ^ 45 + α₀ ^ 30 + α₀ ^ 15 + 1) +
            α₀ ^ 3 * (α₀ ^ 15 - 1) := by ring
      rw [h2, hα₀.pow_eq_one, sub_self] at hmul
      exact (mul_eq_zero.mp (by linear_combination hmul :
        ((α₀ ^ 14) ^ 4 + α₀ ^ 14 + 1) * α₀ ^ 4 = 0)).resolve_right
        (pow_ne_zero 4 (hα₀.ne_zero (by decide)))
  obtain ⟨α, hα, hα_min⟩ := hex_α
  have hω_pow4 : (α ^ 5) ^ Fintype.card (GaloisField 2 2) = α ^ 5 := by
    rw [hcardF, ← pow_mul, show 5 * 4 = 15 + 5 by rfl, pow_add, hα.pow_eq_one, one_mul]
  let ω₀ : GaloisField 2 2 := descendToBase (GaloisField 2 2) (α ^ 5)
  have hω₀_map : algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀ = α ^ 5 :=
    algebraMap_descendToBase_of_pow_card_eq hω_pow4
  have hω_prim : IsPrimitiveRoot (α ^ 5) 3 := hα.pow (by decide) rfl
  have hω₀_prim : IsPrimitiveRoot ω₀ 3 := by
    rw [IsPrimitiveRoot.iff_def] at hω_prim ⊢
    exact ⟨(algebraMap (GaloisField 2 2) (GaloisField 2 4)).injective
        (by rw [map_pow, hω₀_map, map_one, hω_prim.1]),
      fun l hl ↦ hω_prim.2 l (by rw [← hω₀_map, ← map_pow, hl, map_one])⟩
  have hω₀_quad : ω₀ ^ 2 + ω₀ + 1 = 0 :=
    (mul_eq_zero.mp (by linear_combination sub_eq_zero.mpr hω₀_prim.pow_eq_one :
      (ω₀ - 1) * (ω₀ ^ 2 + ω₀ + 1) = 0)).resolve_left
      (sub_ne_zero.mpr (by
        simpa using pow_ne_one_of_pos_of_lt hω₀_prim (k := 1) (by decide) (by decide)))
  have hα_quad : α ^ 2 + α + algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀ = 0 := by
    rw [hω₀_map]
    linear_combination α * hα_min
  have hα_trace : α + α ^ 4 = 1 := by linear_combination hα_min - htwoK
  have hgen :
      (section3GenPoly (GaloisField 2 2) α).map
          (algebraMap (GaloisField 2 2) (GaloisField 2 4)) =
        (X ^ 5 - 1) *
          (X ^ 2 - X + C (algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀)) *
          (X - C (algebraMap (GaloisField 2 2) (GaloisField 2 4) ω₀)) := by
    rw [map_section3GenPoly (by rw [hcardF]) (by rw [hcardF]; exact hα), hcardF, hω₀_map]
    have hquad_poly : (X - C α) * (X - C (α ^ 4)) = X ^ 2 - X + C (α ^ 5) := by
      calc (X - C α) * (X - C (α ^ 4))
          = X ^ 2 - C (α + α ^ 4) * X + C (α * α ^ 4) := by rw [map_add, map_mul]; ring
        _ = X ^ 2 - X + C (α ^ 5) := by rw [hα_trace, map_one, one_mul, ← pow_succ']
    calc (X ^ (4 + 1) - 1) * (X - C α) * (X - C (α ^ 4)) * (X - C (α ^ (4 + 1)))
        = (X ^ 5 - 1) * ((X - C α) * (X - C (α ^ 4))) * (X - C (α ^ 5)) := by ring
      _ = (X ^ 5 - 1) * (X ^ 2 - X + C (α ^ 5)) * (X - C (α ^ 5)) := by rw [hquad_poly]
  obtain ⟨hcyc, hdisj, hopt⟩ :=
    even_q_cyclic_singletonOptimalLRC (by rw [hcardF]; decide) (by rw [hcardF])
      (by rw [hcardF]) hα
  rw [hcardF] at hopt
  exact ⟨hAlg, inferInstance, ω₀, α, hω₀_prim, hω₀_quad, hα, hω₀_map.symm, hα_quad, hα_trace,
    hgen, hcyc, hdisj, hopt⟩

/-- **Proposition 3 (`\label{prop3}`, Section 3.1, lines 316–342)**:
when $q = |F|$ is odd and $3 \mid (q - 1)$, `section3Code F (3 * (q + 1)) α` has minimum Hamming
distance equal to $5$. -/
theorem odd_q_section3Code_hammingMinDist_eq_five {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] [DecidableEq K] {n : ℕ} {α : K}
    (hodd : Odd (Fintype.card F)) (h3 : 3 ∣ Fintype.card F - 1)
    (hn : n = 3 * (Fintype.card F + 1)) (hα : IsPrimitiveRoot α n) :
    (section3Code F n α : Set (Fin n → F)).hammingMinDist = 5 := by
  subst hn
  have hq4 : 4 ≤ Fintype.card F := section3_card_ge_four h3
  have : NeZero (3 * (Fintype.card F + 1)) := ⟨by omega⟩
  have hge5 := five_le_hammingMinDist_section3Code (F := F) h3 hα
  obtain ⟨h, hh⟩ := even_iff_two_dvd.mp hodd.add_one
  have hq_ge7 : 7 ≤ Fintype.card F := by rcases h3 with ⟨m, hm⟩; omega
  have hπ3 : (α ^ h) ^ 3 = -1 := by
    have hsq1 : ((α ^ h) ^ 3) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_mul, show h * (3 * 2) = 3 * (Fintype.card F + 1) by omega]
      exact hα.pow_eq_one
    exact (sq_eq_one_iff.mp hsq1).resolve_left (by
      rw [← pow_mul]; exact pow_ne_one_of_pos_of_lt hα (by omega) (by omega))
  have hπ_quad : (α ^ h) ^ 2 - α ^ h + 1 = 0 := by
    have hfac : (α ^ h + 1) * ((α ^ h) ^ 2 - α ^ h + 1) = 0 := by
      calc (α ^ h + 1) * ((α ^ h) ^ 2 - α ^ h + 1) = (α ^ h) ^ 3 + 1 := by ring
        _ = 0 := by rw [hπ3]; ring
    refine (mul_eq_zero.mp hfac).resolve_left fun h0 ↦ ?_
    have hsq : (α ^ h) ^ 2 = 1 := by linear_combination (α ^ h - 1) * h0
    rw [← pow_mul] at hsq
    exact pow_ne_one_of_pos_of_lt hα (by omega) (by omega) hsq
  have hπ_range : α ^ h ∈ (algebraMap F K).range := by
    rw [mem_range_algebraMap_iff_pow_card_eq_self]
    rcases h3 with ⟨m, hm⟩
    have hm_even : Even m := by
      have hqm1 : Even (Fintype.card F - 1) := by
        rcases hodd with ⟨t, ht⟩
        exact ⟨t, by omega⟩
      rw [hm] at hqm1
      exact (Nat.even_mul.mp hqm1).resolve_left (by decide)
    rcases hm_even with ⟨r, hr⟩
    have hq_eq : Fintype.card F = 6 * r + 1 := by omega
    have hexp : h * Fintype.card F = 3 * (Fintype.card F + 1) * r + h := by nlinarith
    rw [← pow_mul, hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
  let π₀ : F := descendToBase F (α ^ h)
  have hπ₀_map : algebraMap F K π₀ = α ^ h := algebraMap_descendToBase hπ_range
  have hπ₀_quad : π₀ ^ 2 - π₀ + 1 = 0 := (algebraMap F K).injective <| by
    rw [map_add, map_sub, map_pow, map_one, map_zero, hπ₀_map]
    exact hπ_quad
  have h3F : (3 : F) ≠ 0 := by
    have hdvd3 : 3 ∣ Fintype.card F + 2 := by
      rcases h3 with ⟨m, hm⟩
      exact ⟨m + 1, by omega⟩
    rcases CharP.exists F with ⟨p, _⟩
    have hp : Nat.Prime p := CharP.char_is_prime F p
    have : Fact p.Prime := ⟨hp⟩
    obtain ⟨s, _, hcard⟩ := FiniteField.card F p
    intro h0
    have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp
      ((CharP.cast_eq_zero_iff F p 3).mp h0)
    have h3q : 3 ∣ Fintype.card F := by rw [hcard, hp3]; exact dvd_pow_self 3 s.pos.ne'
    have := Nat.dvd_sub hdvd3 h3q
    omega
  have h2F : (2 : F) ≠ 0 := natCast_ne_zero_of_dvd_card_add_one ⟨h, by omega⟩
  have hdenom_ne0 : 2 * π₀ - 1 ≠ 0 := fun h0 ↦ h3F <| by
    calc (3 : F) = 4 * (π₀ ^ 2 - π₀ + 1) - (2 * π₀ - 1) ^ 2 := by ring
      _ = 0 := by rw [hπ₀_quad, h0]; ring
  let γ : F := 3 / (2 * π₀ - 1)
  have hγ_ne0 : γ ≠ 0 := div_ne_zero h3F hdenom_ne0
  let cpoly : F[X] :=
    1 - C (2 : F) * X ^ (2 * h) + X ^ (4 * h) - C γ * X ^ h + C γ * X ^ (3 * h)
  have hcoeff_cpoly : ∀ m : ℕ, cpoly.coeff m =
      (if m = 0 then (1 : F) else 0) + (if m = h then -γ else 0) +
      (if m = 2 * h then -(2 : F) else 0) + (if m = 3 * h then γ else 0) +
      (if m = 4 * h then (1 : F) else 0) := fun m ↦ by
    dsimp only [cpoly]
    simp only [coeff_add, coeff_sub, coeff_one, coeff_C_mul, coeff_X_pow]
    split_ifs <;> ring
  have hdeg_le : cpoly.natDegree ≤ 4 * h := by
    have h1 : (1 - C (2 : F) * X ^ (2 * h) + X ^ (4 * h)).natDegree ≤ 4 * h :=
      (natDegree_add_le _ _).trans (max_le
        ((natDegree_sub_le _ _).trans (max_le (by simp)
          ((natDegree_C_mul_X_pow_le _ _).trans (by omega))))
        ((natDegree_X_pow_le _).trans (by omega)))
    exact (natDegree_add_le _ _).trans (max_le
      ((natDegree_sub_le _ _).trans (max_le h1
        ((natDegree_C_mul_X_pow_le _ _).trans (by omega))))
      ((natDegree_C_mul_X_pow_le _ _).trans (by omega)))
  have hdeg_lt : cpoly.natDegree < 3 * (Fintype.card F + 1) := lt_of_le_of_lt hdeg_le (by omega)
  let c : Fin (3 * (Fintype.card F + 1)) → F := polyToCodeword (3 * (Fintype.card F + 1)) cpoly
  have hc_wt : hammingNorm c = 5 := by
    rw [← card_wordSupport]
    let S : Finset (Fin (3 * (Fintype.card F + 1))) :=
      {⟨0, by omega⟩, ⟨h, by omega⟩, ⟨2 * h, by omega⟩,
        ⟨3 * h, by omega⟩, ⟨4 * h, by omega⟩}
    have hsupp_eq : wordSupport c = S := by
      ext i
      rw [mem_wordSupport]
      change cpoly.coeff (i : ℕ) ≠ 0 ↔ i ∈ S
      rw [hcoeff_cpoly (i : ℕ)]
      simp only [S, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff]
      refine ⟨fun hne ↦ by by_contra hnot; push Not at hnot; simp [hnot] at hne, ?_⟩
      rintro (h0 | h1 | h2 | h3' | h4)
      · simp [h0, show (0 : ℕ) ≠ h by omega, show (0 : ℕ) ≠ 2 * h by omega,
          show (0 : ℕ) ≠ 3 * h by omega, show (0 : ℕ) ≠ 4 * h by omega]
      · simp [h1, show h ≠ 0 by omega, show h ≠ 2 * h by omega,
          show h ≠ 3 * h by omega, show h ≠ 4 * h by omega, hγ_ne0]
      · simp [h2, show 2 * h ≠ 0 by omega, show 2 * h ≠ h by omega,
          show 2 * h ≠ 3 * h by omega, show 2 * h ≠ 4 * h by omega, h2F]
      · simp [h3', show 3 * h ≠ 0 by omega, show 3 * h ≠ h by omega,
          show 3 * h ≠ 2 * h by omega, show 3 * h ≠ 4 * h by omega, hγ_ne0]
      · simp [h4, show 4 * h ≠ 0 by omega, show 4 * h ≠ h by omega,
          show 4 * h ≠ 2 * h by omega, show 4 * h ≠ 3 * h by omega]
    rw [hsupp_eq, Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega),
      Finset.card_insert_of_notMem (by simp; omega), Finset.card_singleton]
  have hc_ne : c ≠ 0 := fun h0 ↦ by rw [h0, hammingNorm_zero] at hc_wt; omega
  let γK : K := 3 / (2 * α ^ h - 1)
  have hγK : algebraMap F K γ = γK := by
    dsimp only [γ, γK]
    rw [map_div₀, map_sub, map_mul, map_ofNat, map_ofNat, map_one, hπ₀_map]
  have h2π_ne0 : (2 : K) * α ^ h - 1 ≠ 0 := by
    rw [← hπ₀_map, ← map_ofNat (algebraMap F K) 2, ← map_mul, ← map_one (algebraMap F K),
      ← map_sub]
    exact (map_ne_zero_iff (algebraMap F K) (algebraMap F K).injective).mpr hdenom_ne0
  have haeval_formula : ∀ z : K, aeval z cpoly =
      1 - 2 * z ^ (2 * h) + z ^ (4 * h) - γK * z ^ h + γK * z ^ (3 * h) := fun z ↦ by
    dsimp only [cpoly]
    simp only [map_add, map_sub, map_one, map_mul, map_pow, aeval_C, aeval_X, map_ofNat, hγK]
  have haeval_L : ∀ i : ℕ, aeval (α ^ (3 * i)) cpoly = 0 := fun i ↦ by
    rw [haeval_formula]
    have h2h : (α ^ (3 * i)) ^ (2 * h) = 1 := by
      have hexp : 3 * i * (2 * h) = 3 * (Fintype.card F + 1) * i := by
        calc 3 * i * (2 * h) = 3 * (2 * h) * i := by ring
          _ = 3 * (Fintype.card F + 1) * i := by rw [hh]
      rw [← pow_mul, hexp, pow_mul, hα.pow_eq_one, one_pow]
    have h4h : (α ^ (3 * i)) ^ (4 * h) = 1 := by
      have hexp : 3 * i * (4 * h) = 3 * (Fintype.card F + 1) * (2 * i) := by
        calc 3 * i * (4 * h) = 3 * (2 * h) * (2 * i) := by ring
          _ = 3 * (Fintype.card F + 1) * (2 * i) := by rw [hh]
      rw [← pow_mul, hexp, pow_mul, hα.pow_eq_one, one_pow]
    have hh_pow : (α ^ (3 * i)) ^ h = (-1 : K) ^ i := by
      rw [← pow_mul, show 3 * i * h = h * 3 * i by ring, pow_mul, pow_mul]
      exact congrArg (· ^ i) hπ3
    have h3h_pow : (α ^ (3 * i)) ^ (3 * h) = (-1 : K) ^ i := by
      have h1 : α ^ (h * 3) = -1 := by rw [pow_mul, hπ3]
      rw [← pow_mul, show 3 * i * (3 * h) = h * 3 * (3 * i) by ring, pow_mul, h1,
        show 3 * i = 2 * i + i by ring, pow_add, pow_mul]
      norm_num
    rw [h2h, h4h, hh_pow, h3h_pow]
    ring
  have haeval_α : aeval α cpoly = 0 := by
    rw [haeval_formula]
    have h2h : α ^ (2 * h) = α ^ h - 1 := by
      rw [mul_comm 2 h, pow_mul]
      linear_combination hπ_quad
    have h3h : α ^ (3 * h) = -1 := by rw [mul_comm 3 h, pow_mul, hπ3]
    have h4h : α ^ (4 * h) = -(α ^ h) := by
      rw [show 4 * h = h * 3 + h by ring, pow_add, pow_mul, hπ3]
      ring
    rw [h2h, h3h, h4h]
    dsimp only [γK]
    generalize hπ_def : α ^ h = π at hπ_quad h2π_ne0 ⊢
    field_simp [h2π_ne0]
    linear_combination -6 * hπ_quad
  have haeval_αq1 : aeval (α ^ (Fintype.card F + 1)) cpoly = 0 := by
    rw [haeval_formula]
    obtain ⟨r, hr⟩ : ∃ r : ℕ, h = 3 * r + 1 := by
      rcases h3 with ⟨m, hm⟩
      have hm_even : Even m := by
        have hqm1 : Even (Fintype.card F - 1) := by
          rcases hodd with ⟨t, ht⟩
          exact ⟨t, by omega⟩
        rw [hm] at hqm1
        exact (Nat.even_mul.mp hqm1).resolve_left (by decide)
      rcases hm_even with ⟨r, hr⟩
      exact ⟨r, by omega⟩
    have h1 : α ^ (h * 3) = -1 := by rw [pow_mul, hπ3]
    have hh_pow : (α ^ (Fintype.card F + 1)) ^ h = (α ^ h) ^ 2 := by
      have hexp : (Fintype.card F + 1) * h = h * 3 * (2 * r) + h * 2 := by rw [hh, hr]; ring
      rw [← pow_mul, hexp, pow_add, pow_mul, h1, pow_mul, pow_mul]
      norm_num
    have h2h : (α ^ (Fintype.card F + 1)) ^ (2 * h) = -(α ^ h) := by
      have hexp : (Fintype.card F + 1) * (2 * h) = h * 3 * (4 * r + 1) + h := by
        rw [hh, hr]
        ring
      rw [← pow_mul, hexp, pow_add, pow_mul, h1,
        show 4 * r + 1 = 2 * (2 * r) + 1 by ring, pow_add, pow_mul]
      norm_num
    have h3h : (α ^ (Fintype.card F + 1)) ^ (3 * h) = 1 := by
      rw [← pow_mul, show (Fintype.card F + 1) * (3 * h) = 3 * (Fintype.card F + 1) * h by ring,
        pow_mul, hα.pow_eq_one, one_pow]
    have h4h : (α ^ (Fintype.card F + 1)) ^ (4 * h) = (α ^ h) ^ 2 := by
      have hexp : (Fintype.card F + 1) * (4 * h) =
          3 * (Fintype.card F + 1) * h + (Fintype.card F + 1) * h := by
        rw [hh]
        ring
      rw [← pow_mul, hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul, pow_mul, hh_pow]
    rw [hh_pow, h2h, h3h, h4h]
    dsimp only [γK]
    generalize hπ_def : α ^ h = π at hπ_quad h2π_ne0 ⊢
    field_simp [h2π_ne0]
    linear_combination 2 * (π + 1) * hπ_quad
  have hdvd_cpoly : section3GenPoly F α ∣ cpoly := by
    obtain ⟨hclosed, _, _⟩ := section3_rootSet_props h3 hα
    rw [← map_dvd_map' (algebraMap F K), section3GenPoly_def,
      map_genPolyOfRoots_of_mapsTo_pow hclosed]
    refine Finset.prod_dvd_of_coprime
      (fun a _ b _ hab ↦ pairwise_coprime_X_sub_C Function.injective_id hab) (fun a ha ↦ ?_)
    rw [dvd_iff_isRoot, IsRoot.def, eval_map, ← aeval_def]
    simp only [section3RootSetL_def, section3RootSetD_def, Finset.mem_union,
      Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at ha
    rcases ha with ⟨i, _, rfl⟩ | rfl | rfl | rfl | rfl | rfl
    · exact haeval_L i
    · exact haeval_α
    · rcases h3 with ⟨m, hm⟩; rw [hm]; exact haeval_L m
    · exact pow_card_eq_of_eq_zero cpoly α haeval_α
    · exact haeval_αq1
    · rcases h3 with ⟨m, hm⟩
      rw [show Fintype.card F + 2 = 3 * (m + 1) by omega]
      exact haeval_L (m + 1)
  have hc_mem : c ∈ section3Code F (3 * (Fintype.card F + 1)) α := by
    rw [section3Code_def, mem_cyclicCodeOfGenPoly]
    dsimp only [c]
    rw [codewordToPoly_polyToCodeword_of_degree_lt
      ((natDegree_lt_iff_degree_lt (fun h0 ↦ hc_ne (by dsimp only [c]; rw [h0, map_zero]))).mp
        hdeg_lt)]
    exact hdvd_cpoly
  have hle5 : (section3Code F (3 * (Fintype.card F + 1)) α :
      Set (Fin (3 * (Fintype.card F + 1)) → F)).hammingMinDist ≤ 5 :=
    hc_wt ▸ Set.hammingMinDist_le_hammingNorm (Submodule.zero_mem _) hc_mem hc_ne
  omega

/-- Local primality instance for `7`, equipping `ZMod 7` with its field structure in Example 2. -/
local instance instFactPrimeSeven : Fact (Nat.Prime 7) := ⟨by decide⟩

/-- **Example 2 (Section 3.1, lines 344–347)**:
over $\mathbb{F}_7 = \text{ZMod } 7$ ($q = 7$, $n = 24$) and
$\mathbb{F}_{49} = \text{GaloisField } 7\, 2$, there exists a primitive $24$-th root of unity
$\alpha$ such that
$g(x) = (x^8 - 1)(x - \alpha)(x - \alpha^7)(x - \alpha^8) =
  x^{11} + 3x^{10} + 6x^9 + 3x^8 + 6x^3 + 4x^2 + x + 4 \in \mathbb{F}_7[x]$
and `section3Code (ZMod 7) 24 α` is a cyclic $(24, 13, 5; 2)$-LRC with disjoint repair groups
and minimum Hamming distance $5$. -/
theorem example2_q_seven_n_twentyfour :
    ∃ (_ : Algebra (ZMod 7) (GaloisField 7 2)) (_ : DecidableEq (GaloisField 7 2))
      (α : GaloisField 7 2),
      IsPrimitiveRoot α 24 ∧
      (section3GenPoly (ZMod 7) α).map (algebraMap (ZMod 7) (GaloisField 7 2)) =
        (X ^ 8 - 1) * (X - C α) * (X - C (α ^ 7)) * (X - C (α ^ 8)) ∧
      section3GenPoly (ZMod 7) α =
        X ^ 11 + 3 * X ^ 10 + 6 * X ^ 9 + 3 * X ^ 8 + 6 * X ^ 3 + 4 * X ^ 2 + X + 4 ∧
      IsCyclicCode (section3Code (ZMod 7) 24 α) ∧
      HasDisjointRepairGroups (section3Code (ZMod 7) 24 α) 2 ∧
      Module.finrank (ZMod 7) (section3Code (ZMod 7) 24 α) = 13 ∧
      (section3Code (ZMod 7) 24 α : Set (Fin 24 → ZMod 7)).hammingMinDist = 5 := by
  have hcard : Fintype.card (ZMod 7) = 7 ^ 1 := by rw [ZMod.card]; ring
  obtain ⟨hAlg, hDec, α₀, hα₀⟩ :=
    exists_galoisField_extension_and_primitiveRoot (ZMod 7) 7 1 (by decide) hcard
      (n := 24) (by decide) (by rw [ZMod.card]; decide)
  let _ : Algebra (ZMod 7) (GaloisField 7 2) := hAlg
  let _ : DecidableEq (GaloisField 7 2) := hDec
  let K := GaloisField 7 2
  have h7P : (7 : (ZMod 7)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg C (by decide : (7 : ZMod 7) = 0)
  have h7K : (7 : K) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 7) K) (by decide : (7 : ZMod 7) = 0)
  have hprod24 : (∏ i ∈ Finset.range 24, (X - C (α₀ ^ i))) = X ^ 24 - 1 := by
    simpa using prod_X_sub_C_mul_primitiveRoot (by decide : 0 < 24) hα₀ (1 : K)
  have hsplits24 : Splits ((X ^ 24 - 1 : (ZMod 7)[X]).map (algebraMap (ZMod 7) K)) := by
    have hmap : ((X ^ 24 - 1 : (ZMod 7)[X]).map (algebraMap (ZMod 7) K)) =
        ∏ i ∈ Finset.range 24, (X - C (α₀ ^ i)) := by
      rw [hprod24]
      simp
    rw [hmap]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C (α₀ ^ i)
  have hdvd_f : (X ^ 2 + 5 * X + 2 : (ZMod 7)[X]) ∣ X ^ 24 - 1 := by
    refine ⟨(X ^ 2 + 2 * X + 2) *
      (X ^ 20 + 3 * X ^ 16 + 2 * X ^ 12 + 6 * X ^ 8 + 4 * X ^ 4 + 5), ?_⟩
    calc (X ^ 24 - 1 : (ZMod 7)[X])
        = (X ^ 4 - 3) * (X ^ 20 + 3 * X ^ 16 + 2 * X ^ 12 + 6 * X ^ 8 + 4 * X ^ 4 + 5) +
            7 * (X ^ 16 + 2 * X ^ 8 + X ^ 4 + 2) := by ring
      _ = ((X ^ 2 + 5 * X + 2) * (X ^ 2 + 2 * X + 2) - 7 * (X ^ 3 + 2 * X ^ 2 + 2 * X + 1)) *
            (X ^ 20 + 3 * X ^ 16 + 2 * X ^ 12 + 6 * X ^ 8 + 4 * X ^ 4 + 5) +
            7 * (X ^ 16 + 2 * X ^ 8 + X ^ 4 + 2) := by ring
      _ = (X ^ 2 + 5 * X + 2) * ((X ^ 2 + 2 * X + 2) *
            (X ^ 20 + 3 * X ^ 16 + 2 * X ^ 12 + 6 * X ^ 8 + 4 * X ^ 4 + 5)) := by
          rw [h7P]; ring
  have hsplits_f :
      Splits ((X ^ 2 + 5 * X + 2 : (ZMod 7)[X]).map (algebraMap (ZMod 7) K)) := by
    refine Splits.of_dvd hsplits24 ?_ (Polynomial.map_dvd _ hdvd_f)
    simpa using (monic_X_pow_sub_C (1 : K) (by decide : 24 ≠ 0)).ne_zero
  have hf_deg : (X ^ 2 + 5 * X + 2 : (ZMod 7)[X]).natDegree = 2 := by
    have hlin : (C (5 : ZMod 7) * X + C 2).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
    have hrew : (X ^ 2 + 5 * X + 2 : (ZMod 7)[X]) = X ^ 2 + (C (5 : ZMod 7) * X + C 2) := by
      simp only [map_ofNat]
      ring
    rw [hrew, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      natDegree_X_pow]
  have hf_map_deg :
      ((X ^ 2 + 5 * X + 2 : (ZMod 7)[X]).map (algebraMap (ZMod 7) K)).degree ≠ 0 := by
    have hnat2 :
        ((X ^ 2 + 5 * X + 2 : (ZMod 7)[X]).map (algebraMap (ZMod 7) K)).natDegree = 2 := by
      rw [natDegree_map_eq_of_injective (algebraMap (ZMod 7) K).injective, hf_deg]
    have hne0 : ((X ^ 2 + 5 * X + 2 : (ZMod 7)[X]).map (algebraMap (ZMod 7) K)) ≠ 0 :=
      fun h0 ↦ by simp [h0] at hnat2
    rw [degree_eq_natDegree hne0, hnat2]
    decide
  obtain ⟨α, hα_root⟩ := hsplits_f.exists_eval_eq_zero hf_map_deg
  have hα_eq : α ^ 2 + 5 * α + 2 = 0 := by
    simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_ofNat, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat] using hα_root
  have hα2 : α ^ 2 = 2 * α + 5 := by linear_combination hα_eq - (α + 1) * h7K
  have hα3 : α ^ 3 = 2 * α + 3 := by linear_combination (α + 2) * hα2 + (α + 1) * h7K
  have hα4 : α ^ 4 = 3 := by linear_combination (α ^ 2 + 2 * α + 9) * hα2 + (4 * α + 6) * h7K
  have hα8 : α ^ 8 = 2 := by linear_combination (α ^ 4 + 3) * hα4 + h7K
  have hα12 : α ^ 12 = 6 := by linear_combination (α ^ 8 + 3 * α ^ 4 + 9) * hα4 + 3 * h7K
  have hα24 : α ^ 24 = 1 := by linear_combination (α ^ 12 + 6) * hα12 + 5 * h7K
  have hα8_ne1 : α ^ 8 ≠ 1 := fun h1 ↦ one_ne_zero (α := K) (by linear_combination h1 - hα8)
  have hα12_ne1 : α ^ 12 ≠ 1 :=
    fun h1 ↦ one_ne_zero (α := K) (by linear_combination 3 * h1 - 3 * hα12 - 2 * h7K)
  have hα_prim : IsPrimitiveRoot α 24 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hdvd : orderOf α ∣ 24 := orderOf_dvd_of_pow_eq_one hα24
    have hnot8 : ¬ orderOf α ∣ 8 := fun h ↦ hα8_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnot12 : ¬ orderOf α ∣ 12 := fun h ↦ hα12_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf α ≤ 24 := Nat.le_of_dvd (by decide) hdvd
    interval_cases orderOf α <;> simp_all
  have hα7 : α ^ 7 = 6 * α + 2 := by linear_combination α ^ 3 * hα4 + 3 * hα3 + h7K
  have hα_add7 : α + α ^ 7 = -5 := by linear_combination hα7 + (α + 1) * h7K
  have hα_mul7 : α * α ^ 7 = 2 := by rw [show α * α ^ 7 = α ^ 8 by ring, hα8]
  have hmap_gen :
      (section3GenPoly (ZMod 7) α).map (algebraMap (ZMod 7) K) =
        (X ^ 8 - 1) * (X - C α) * (X - C (α ^ 7)) * (X - C (α ^ 8)) := by
    have hraw := map_section3GenPoly (F := ZMod 7) (by rw [ZMod.card]; decide)
      (by rw [ZMod.card]; exact hα_prim)
    rw [ZMod.card] at hraw
    exact hraw
  have hgen_eq : section3GenPoly (ZMod 7) α =
      X ^ 11 + 3 * X ^ 10 + 6 * X ^ 9 + 3 * X ^ 8 + 6 * X ^ 3 + 4 * X ^ 2 + X + 4 := by
    apply Polynomial.map_injective (algebraMap (ZMod 7) K) (algebraMap (ZMod 7) K).injective
    rw [hmap_gen]
    have hquad_K : (X - C α) * (X - C (α ^ 7)) = (X ^ 2 + 5 * X + 2 : K[X]) := by
      calc (X - C α) * (X - C (α ^ 7))
          = X ^ 2 - C (α + α ^ 7) * X + C (α * α ^ 7) := by rw [map_add, map_mul]; ring
        _ = X ^ 2 - C (-5 : K) * X + C (2 : K) := by rw [hα_add7, hα_mul7]
        _ = X ^ 2 + 5 * X + 2 := by
            simp only [map_neg, map_ofNat]
            ring
    have hlin_K : (X - C (α ^ 8)) = (X - 2 : K[X]) := by
      rw [hα8, map_ofNat]
    have hpoly_Z7 : ((X ^ 8 - 1) * (X ^ 2 + 5 * X + 2) * (X - 2) : (ZMod 7)[X]) =
        X ^ 11 + 3 * X ^ 10 + 6 * X ^ 9 + 3 * X ^ 8 + 6 * X ^ 3 + 4 * X ^ 2 + X + 4 := by
      calc ((X ^ 8 - 1) * (X ^ 2 + 5 * X + 2) * (X - 2) : (ZMod 7)[X])
          = (X ^ 11 + 3 * X ^ 10 + 6 * X ^ 9 + 3 * X ^ 8 + 6 * X ^ 3 + 4 * X ^ 2 + X + 4) -
              7 * (2 * X ^ 9 + X ^ 8 + X ^ 3 + X ^ 2 - X) := by ring
        _ = X ^ 11 + 3 * X ^ 10 + 6 * X ^ 9 + 3 * X ^ 8 + 6 * X ^ 3 + 4 * X ^ 2 + X + 4 := by
            rw [h7P]; ring
    rw [mul_assoc (X ^ 8 - 1 : K[X]), hquad_K, hlin_K]
    simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat] using
        congrArg (Polynomial.map (algebraMap (ZMod 7) K)) hpoly_Z7
  have hcyc : IsCyclicCode (section3Code (ZMod 7) 24 α) := by
    have hraw := isCyclicCode_section3Code (F := ZMod 7) (by rw [ZMod.card]; decide)
      (by rw [ZMod.card]; exact hα_prim)
    rw [ZMod.card] at hraw
    exact hraw
  have hdisj : HasDisjointRepairGroups (section3Code (ZMod 7) 24 α) 2 := by
    have hraw := hasDisjointRepairGroups_section3Code (F := ZMod 7)
      (by rw [ZMod.card]; decide) (by rw [ZMod.card]; exact hα_prim)
    rw [ZMod.card] at hraw
    exact hraw
  have hfin : Module.finrank (ZMod 7) (section3Code (ZMod 7) 24 α) = 13 := by
    have hraw := finrank_section3Code (F := ZMod 7) (by rw [ZMod.card]; decide)
      (by rw [ZMod.card]; exact hα_prim)
    rw [ZMod.card] at hraw
    exact hraw
  have hdist : (section3Code (ZMod 7) 24 α : Set (Fin 24 → ZMod 7)).hammingMinDist = 5 :=
    odd_q_section3Code_hammingMinDist_eq_five (by rw [ZMod.card]; decide)
      (by rw [ZMod.card]; decide) (by rw [ZMod.card]) hα_prim
  exact ⟨hAlg, hDec, α, hα_prim, hmap_gen, hgen_eq, hcyc, hdisj, hfin, hdist⟩

end Section31

end Papers.arxiv_2303_06287
