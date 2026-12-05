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
# Cyclic Singleton-Optimal LRCs for `q ≡ 1 (mod 4)` (`arXiv:2303.06287v1`, Section 3.2)

This module formalizes Section 3.2 of Weijun Fang, Fang-Wei Fu, Bin Chen, and Shu-Tao Xia,
*Singleton-Optimal LRCs and Perfect LRCs via Cyclic and Constacyclic Codes* (`arXiv:2303.06287v1`),
under standard Lean axioms on canonical `TauCeti` and `PaperLib` coding-theory carriers.

## Main declarations

* `Papers.arxiv_2303_06287.section32RootSetL`,
  `Papers.arxiv_2303_06287.section32RootSetD`,
  `Papers.arxiv_2303_06287.section32GenPoly`,
  `Papers.arxiv_2303_06287.section32Code`
* `Papers.arxiv_2303_06287.map_section32GenPoly`,
  `Papers.arxiv_2303_06287.odd_q_two_pow_mul_cyclic_singletonOptimalLRC`,
  `Papers.arxiv_2303_06287.exists_odd_q_two_pow_mul_cyclic_singletonOptimalLRC`,
  `Papers.arxiv_2303_06287.remark2_b_eq_one_erratum`,
  `Papers.arxiv_2303_06287.odd_q_mod_four_cyclic_singletonOptimalLRC`,
  `Papers.arxiv_2303_06287.exists_odd_q_mod_four_cyclic_singletonOptimalLRC`,
  `Papers.arxiv_2303_06287.example3_q_thirteen_n_twentyone`

## Source correspondence

* Section 3.2, Theorem 2 (`\label{odd}`, lines 353–383): `section32RootSetL`, `section32RootSetD`,
  `section32GenPoly`, `section32Code`, `map_section32GenPoly`,
  `odd_q_mod_four_cyclic_singletonOptimalLRC`, `exists_odd_q_mod_four_cyclic_singletonOptimalLRC`.
* Section 3.2, Remark 2 (lines 384–388): `odd_q_two_pow_mul_cyclic_singletonOptimalLRC`,
  `exists_odd_q_two_pow_mul_cyclic_singletonOptimalLRC`, `remark2_b_eq_one_erratum`.
* Section 3.2, Example 3 (lines 389–392): `example3_q_thirteen_n_twentyone`.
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

/-! ### Section 3.2: Construction, Remark 2, Theorem 2 (`\label{odd}`), and Example 3 -/

section Section32

/-- The root subset $\{1, \alpha^3, \alpha^6, \dots, \alpha^{n - 3}\}$ of $x^{n/3} - 1$ from
Section 3.2 (`main.tex`, lines 355, 359, 386). -/
def section32RootSetL {K : Type*} [CommRing K] [DecidableEq K] (n : ℕ) (α : K) : Finset K :=
  (Finset.range (n / 3)).image (fun i ↦ α ^ (3 * i))

/-- Definitional equation for `section32RootSetL`. -/
theorem section32RootSetL_def {K : Type*} [CommRing K] [DecidableEq K] (n : ℕ) (α : K) :
    section32RootSetL n α = (Finset.range (n / 3)).image (fun i ↦ α ^ (3 * i)) := by
  rfl

/-- The additional root subset $\{\alpha, \alpha^q, \alpha^{q+1}\}$ from Section 3.2
(`main.tex`, lines 355, 386). -/
def section32RootSetD {K : Type*} [CommRing K] [DecidableEq K] (q : ℕ) (α : K) : Finset K :=
  {α, α ^ q, α ^ (q + 1)}

/-- Definitional equation for `section32RootSetD`. -/
theorem section32RootSetD_def {K : Type*} [CommRing K] [DecidableEq K] (q : ℕ) (α : K) :
    section32RootSetD q α = {α, α ^ q, α ^ (q + 1)} := by
  rfl

/-- The generator polynomial $g(x) = (x^{n/3} - 1)(x - \alpha)(x - \alpha^q)(x - \alpha^{q+1})
\in F[X]$ from Section 3.2 (`main.tex`, lines 355, 386). -/
noncomputable def section32GenPoly (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n : ℕ) (α : K) : F[X] :=
  genPolyOfRoots F (section32RootSetL n α ∪ section32RootSetD (Fintype.card F) α)

/-- Definitional equation for `section32GenPoly`. -/
theorem section32GenPoly_def (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n : ℕ) (α : K) :
    section32GenPoly F n α =
      genPolyOfRoots F (section32RootSetL n α ∪ section32RootSetD (Fintype.card F) α) := by
  rfl

/-- The $q$-ary cyclic code $C = \langle g(x) \rangle$ of length $n$ from Section 3.2
(`main.tex`, lines 355, 387). -/
noncomputable def section32Code (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n : ℕ) (α : K) :
    LinearCode F (Fin n) :=
  cyclicCodeOfGenPoly n (section32GenPoly F n α)

/-- Definitional equation for `section32Code`. -/
theorem section32Code_def (F : Type*) [Field F] [Fintype F]
    {K : Type*} [Field K] [Algebra F K] [DecidableEq K] (n : ℕ) (α : K) :
    section32Code F n α = cyclicCodeOfGenPoly n (section32GenPoly F n α) := by
  rfl

private lemma section32_card_ge_four {F : Type*} [Field F] [Fintype F]
    (h3 : 3 ∣ Fintype.card F - 1) : 4 ≤ Fintype.card F := by
  have := Fintype.one_lt_card (α := F)
  rcases h3 with ⟨m, hm⟩
  rcases m with _ | m <;> omega

private lemma section32_rootSet_props {F K : Type*} [Field F] [Fintype F] [Field K]
    [DecidableEq K] {b : ℕ} (hb1 : 1 < b) (hb_dvd : b ∣ Fintype.card F + 1)
    (hcop : Nat.Coprime b (Fintype.card F - 1)) (h3 : 3 ∣ Fintype.card F - 1)
    {α : K} (hα : IsPrimitiveRoot α (3 * b)) :
    let q := Fintype.card F
    let S := section32RootSetL (3 * b) α ∪ section32RootSetD q α
    (∀ a ∈ S, a ^ q ∈ S) ∧ S.card = b + 3 ∧
    (∏ a ∈ S, (X - C a)) =
      (X ^ b - 1) * (X - C α) * (X - C (α ^ q)) * (X - C (α ^ (q + 1))) := by
  intro q S
  have hq4 : 4 ≤ q := section32_card_ge_four h3
  have hn_pos : 0 < 3 * b := by omega
  have hdiv3 : 3 * b / 3 = b := Nat.mul_div_right b (by omega)
  obtain ⟨hnotL, _, hL_card, hL_prod, hL_powq⟩ := range_mul_three_root_props (by omega : 0 < b) hα
  have hL_eq : section32RootSetL (3 * b) α = (Finset.range b).image (fun i ↦ α ^ (3 * i)) := by
    rw [section32RootSetL_def, hdiv3]
  have hα_notL : α ∉ section32RootSetL (3 * b) α := by
    rw [hL_eq]
    simpa only [pow_one] using hnotL 1 (by omega)
  have hαq_notL : α ^ q ∉ section32RootSetL (3 * b) α := by rw [hL_eq]; exact hnotL q (by omega)
  have hαq1_notL : α ^ (q + 1) ∉ section32RootSetL (3 * b) α := by
    rw [hL_eq]
    exact hnotL (q + 1) (by omega)
  have hne_1_q : α ≠ α ^ q := fun h ↦ by
    have h1 : α ^ (q - 1) = 1 := mul_right_cancel₀ (hα.ne_zero hn_pos.ne')
      ((pow_succ α (q - 1)).symm.trans (by
        rw [Nat.sub_add_cancel (by omega)]
        exact h.symm.trans (one_mul α).symm))
    have : b = 1 := Nat.eq_one_of_dvd_one (hcop.gcd_eq_one ▸
      Nat.dvd_gcd (dvd_refl b) ((dvd_mul_left b 3).trans (hα.dvd_of_pow_eq_one _ h1)))
    omega
  have hne_1_q1 : α ≠ α ^ (q + 1) := fun h ↦ by
    have h1 : α ^ q = 1 := mul_right_cancel₀ (hα.ne_zero hn_pos.ne')
      ((pow_succ α q).symm.trans (h.symm.trans (one_mul α).symm))
    have : 3 ∣ q := (dvd_mul_right 3 b).trans (hα.dvd_of_pow_eq_one _ h1)
    omega
  have hne_q_q1 : α ^ q ≠ α ^ (q + 1) := fun h ↦ by
    have hα1 : α = 1 := mul_right_cancel₀ (pow_ne_zero _ (hα.ne_zero hn_pos.ne'))
      ((pow_succ' α q).symm.trans (h.symm.trans (one_mul (α ^ q)).symm))
    exact pow_ne_one_of_pos_of_lt hα (k := 1) (by omega) (by omega) (by simpa using hα1)
  have hSeq : S =
      insert α (insert (α ^ q) (insert (α ^ (q + 1)) (section32RootSetL (3 * b) α))) := by
    ext x
    simp only [S, section32RootSetD_def, Finset.mem_union, Finset.mem_insert,
      Finset.mem_singleton]
    tauto
  rcases h3 with ⟨r, hr⟩
  rcases hb_dvd with ⟨u, hu⟩
  have hq_eq : q = 3 * r + 1 := by omega
  have hq_eq2 : q + 1 = b * u := hu
  refine ⟨fun a ha ↦ ?_, ?_, ?_⟩
  · rw [hSeq] at ha ⊢
    simp only [Finset.mem_insert] at ha ⊢
    rcases ha with rfl | rfl | rfl | haL
    · exact .inr (.inl rfl)
    · left
      have hexp : q * q = 3 * b * (r * u) + 1 := by nlinarith
      rw [← pow_mul, hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul, pow_one]
    · right; right; left
      have hexp : (q + 1) * q = 3 * b * (r * u) + (q + 1) := by nlinarith
      rw [← pow_mul, hexp, pow_add, pow_mul, hα.pow_eq_one, one_pow, one_mul]
    · rw [hL_eq] at haL ⊢
      exact .inr (.inr (.inr (hL_powq q ⟨u, hu⟩ a haL)))
  · rw [hSeq, Finset.card_insert_of_notMem (by simp [hne_1_q, hne_1_q1, hα_notL]),
      Finset.card_insert_of_notMem (by simp [hne_q_q1, hαq_notL]),
      Finset.card_insert_of_notMem hαq1_notL, hL_eq, hL_card]
  · rw [hSeq, Finset.prod_insert (by simp [hne_1_q, hne_1_q1, hα_notL]),
      Finset.prod_insert (by simp [hne_q_q1, hαq_notL]), Finset.prod_insert hαq1_notL,
      hL_eq, hL_prod]
    ring

/-- Factorization of `section32GenPoly F (3 * b) α` over an extension field `K` (`main.tex`,
lines 355, 386):
$g(x) = (x^b - 1)(x - \alpha)(x - \alpha^q)(x - \alpha^{q+1})$. -/
theorem map_section32GenPoly {F K : Type*} [Field F] [Fintype F] [Field K] [Algebra F K]
    [DecidableEq K] {b : ℕ} (hb1 : 1 < b) (hb_dvd : b ∣ Fintype.card F + 1)
    (hcop : Nat.Coprime b (Fintype.card F - 1)) (h3 : 3 ∣ Fintype.card F - 1)
    {α : K} (hα : IsPrimitiveRoot α (3 * b)) :
    (section32GenPoly F (3 * b) α).map (algebraMap F K) =
      (X ^ b - 1) * (X - C α) *
        (X - C (α ^ Fintype.card F)) * (X - C (α ^ (Fintype.card F + 1))) := by
  obtain ⟨hclosed, _, hprod⟩ := section32_rootSet_props hb1 hb_dvd hcop h3 hα
  rw [section32GenPoly_def, map_genPolyOfRoots_of_mapsTo_pow hclosed, hprod]

/-- **Remark 2 (Section 3.2, lines 384–388, sharp repair with $1 < b$)**:
for $q = |F|$ with $3 \mid (q - 1)$ and $q + 1 = 2^a \cdot b$ where $b$ is odd and $b > 1$,
setting $n = 3b$ and choosing a primitive $n$-th root of unity $\alpha \in K$,
`section32Code F n α` is a $q$-ary cyclic Singleton-optimal $(3b, 2b - 3, 6; 2)$-LRC.
(The sharp lower bound $1 < b$ is required because Remark 2 fails at $b = 1$, e.g. for Mersenne
prime powers $q = 2^a - 1$ such as $q = 7, a = 3, b = 1$; see `remark2_b_eq_one_erratum`.) -/
theorem odd_q_two_pow_mul_cyclic_singletonOptimalLRC {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] [DecidableEq K] {a b n : ℕ} {α : K}
    (h3 : 3 ∣ Fintype.card F - 1)
    (hq1 : Fintype.card F + 1 = 2 ^ a * b) (hodd_b : Odd b) (hb1 : 1 < b)
    (hn : n = 3 * b) (hα : IsPrimitiveRoot α n) :
    IsCyclicCode (section32Code F n α) ∧
      HasDisjointRepairGroups (section32Code F n α) 2 ∧
      IsSingletonOptimalLRCAt (section32Code F n α) (2 * b - 3) 6 2 := by
  subst hn
  have hq4 : 4 ≤ Fintype.card F := section32_card_ge_four h3
  have : NeZero (3 * b) := ⟨by omega⟩
  have hb_dvd : b ∣ Fintype.card F + 1 := ⟨2 ^ a, by rw [hq1, mul_comm]⟩
  have hcop : Nat.Coprime b (Fintype.card F - 1) := by
    rw [Nat.coprime_iff_gcd_eq_one]
    have hdvd2 : Nat.gcd b (Fintype.card F - 1) ∣ 2 := by
      have hsub : (Fintype.card F + 1) - (Fintype.card F - 1) = 2 := by omega
      rw [← hsub]
      exact Nat.dvd_sub ((Nat.gcd_dvd_left _ _).trans hb_dvd) (Nat.gcd_dvd_right _ _)
    have hodd_g : Odd (Nat.gcd b (Fintype.card F - 1)) := hodd_b.of_dvd_nat (Nat.gcd_dvd_left _ _)
    rcases (Nat.dvd_prime Nat.prime_two).mp hdvd2 with h1 | h2
    · exact h1
    · exfalso
      rw [h2] at hodd_g
      exact (Nat.not_even_iff_odd.mpr hodd_g) ⟨1, rfl⟩
  obtain ⟨hclosed, hcard, _⟩ := section32_rootSet_props hb1 hb_dvd hcop h3 hα
  have hdiv3 : 3 * b / 3 = b := Nat.mul_div_right b (by omega)
  have hg_dvd : section32GenPoly F (3 * b) α ∣ X ^ (3 * b) - 1 := by
    rw [section32GenPoly_def]
    have h := genPolyOfRoots_dvd_X_pow_sub_C hclosed (n := 3 * b) (μ := 1) fun z hz ↦ by
      rw [map_one]
      simp only [section32RootSetL_def, section32RootSetD_def, Finset.mem_union,
        Finset.mem_image, Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with ⟨i, _, rfl⟩ | rfl | rfl | rfl <;>
        first | exact hα.pow_eq_one |
          (rw [← pow_mul, mul_comm _ (3 * b), pow_mul, hα.pow_eq_one, one_pow])
    rwa [map_one] at h
  have hfr : Module.finrank F (section32Code F (3 * b) α) = 2 * b - 3 := by
    rw [section32Code_def, finrank_cyclicCodeOfGenPoly_of_dvd_X_pow_sub_C hg_dvd,
      section32GenPoly_def, natDegree_genPolyOfRoots hclosed, hcard]
    omega
  have hdisj : HasDisjointRepairGroups (section32Code F (3 * b) α) 2 := by
    refine hasDisjointRepairGroups_constacyclic_of_roots (ℓ := b) (r := 2)
      (by omega) (by ring) hα (ξ := 1) (μ := 1) (c := 1) (by simp) (by simp)
      (by simpa using hg_dvd) fun i hi ↦ ?_
    rw [one_mul, mul_comm i 3, section32GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
    exact Finset.mem_union_left _
      (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by rw [hdiv3]; exact hi), rfl⟩)
  have hroot_mul3 : ∀ e : ℕ, 3 ∣ e → aeval (α ^ e) (section32GenPoly F (3 * b) α) = 0 := by
    intro e ⟨r, hr⟩
    rw [section32GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
    refine Finset.mem_union_left _ (Finset.mem_image.mpr ⟨r % b,
      Finset.mem_range.mpr (by rw [hdiv3]; exact Nat.mod_lt _ (by omega)), ?_⟩)
    have hdiv_mod := Nat.div_add_mod r b
    have hexp : e = 3 * b * (r / b) + 3 * (r % b) := by linarith
    have h1 : α ^ (3 * b * (r / b)) = 1 := by rw [pow_mul, hα.pow_eq_one, one_pow]
    rw [hexp, pow_add, h1, one_mul]
  have hne_bot : section32Code F (3 * b) α ≠ ⊥ := fun hbot ↦ by
    rw [hbot, finrank_bot] at hfr
    omega
  have hge5 : 5 ≤ (section32Code F (3 * b) α : Set (Fin (3 * b) → F)).hammingMinDist := by
    refine bch_bound_constacyclic_nat (θ := (1 : K)) one_ne_zero hα (Fintype.card F - 1) 1
      (Nat.coprime_one_left _) (by omega : 2 ≤ 5) (fun i hi ↦ ?_) hne_bot
    rw [one_mul, mul_one]
    have hi4 : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 := by omega
    rcases hi4 with rfl | rfl | rfl | rfl
    · rw [add_zero]; exact hroot_mul3 (Fintype.card F - 1) h3
    · rw [show Fintype.card F - 1 + 1 = Fintype.card F by omega, section32GenPoly_def,
        aeval_genPolyOfRoots_eq_zero_iff hclosed]
      exact Finset.mem_union_right _ (by simp [section32RootSetD_def])
    · rw [show Fintype.card F - 1 + 2 = Fintype.card F + 1 by omega, section32GenPoly_def,
        aeval_genPolyOfRoots_eq_zero_iff hclosed]
      exact Finset.mem_union_right _ (by simp [section32RootSetD_def])
    · rw [show Fintype.card F - 1 + 3 = Fintype.card F + 2 by omega]
      rcases h3 with ⟨m, hm⟩
      exact hroot_mul3 (Fintype.card F + 2) ⟨m + 1, by omega⟩
  have hle6 : (section32Code F (3 * b) α : Set (Fin (3 * b) → F)).hammingMinDist ≤ 6 := by
    have hbnd := singleton_type_bound (by omega) (by omega)
      hdisj.isLocallyRepairable.hasBoundedLocality
    rw [hfr] at hbnd
    omega
  have hne5 : (section32Code F (3 * b) α : Set (Fin (3 * b) → F)).hammingMinDist ≠ 5 := fun hd5 ↦ by
    obtain ⟨x, hx, y, hy, _, hdist⟩ := Set.exists_hammingDist_eq_hammingMinDist
      (Set.hammingMinDist_pos_iff.mp (lt_of_lt_of_le (by decide : 0 < 5) hge5))
    exact no_weight_five_codeword_of_roots hb1 hb_dvd h3 hcop rfl hα hg_dvd
      (fun i hi ↦ by
        rw [section32GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
        exact Finset.mem_union_left _
          (Finset.mem_image.mpr ⟨i, Finset.mem_range.mpr (by rw [hdiv3]; exact hi), rfl⟩))
      (by
        rw [section32GenPoly_def, aeval_genPolyOfRoots_eq_zero_iff hclosed]
        exact Finset.mem_union_right _ (by simp [section32RootSetD_def]))
      (Submodule.sub_mem _ hx hy)
      (by rw [← hammingDist_eq_hammingNorm_sub, hdist]; exact hd5)
  refine ⟨isConstacyclicCode_one_iff_isCyclicCode.mp
      (isConstacyclicCode_cyclicCodeOfGenPoly (by simpa using hg_dvd)), hdisj,
    isSingletonOptimalLRCAt_iff_eq.mpr ⟨hfr, by omega, by omega, by omega,
      hdisj.isLocallyRepairable.hasBoundedLocality, by omega⟩⟩

/-- Existential non-vacuity of Remark 2 over `GaloisField p (2 * s)` when `Fintype.card F = p ^ s`,
$3 \mid (q - 1)$, $q + 1 = 2^a \cdot b$, $b$ is odd, and $1 < b$. -/
theorem exists_odd_q_two_pow_mul_cyclic_singletonOptimalLRC (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (p s a b : ℕ) [Fact p.Prime] (hs : 0 < s) (hcard : Fintype.card F = p ^ s)
    (h3 : 3 ∣ Fintype.card F - 1) (hq1 : Fintype.card F + 1 = 2 ^ a * b) (hodd_b : Odd b)
    (hb1 : 1 < b) :
    ∃ (_ : Algebra F (GaloisField p (2 * s))) (_ : DecidableEq (GaloisField p (2 * s)))
      (α : GaloisField p (2 * s)),
      IsPrimitiveRoot α (3 * b) ∧
      IsCyclicCode (section32Code F (3 * b) α) ∧
      HasDisjointRepairGroups (section32Code F (3 * b) α) 2 ∧
      IsSingletonOptimalLRCAt (section32Code F (3 * b) α) (2 * b - 3) 6 2 := by
  have hq4 : 4 ≤ Fintype.card F := section32_card_ge_four h3
  have hdvd : 3 * b ∣ (Fintype.card F) ^ 2 - 1 := by
    have hmul : 3 * b ∣ (Fintype.card F - 1) * (Fintype.card F + 1) :=
      mul_dvd_mul h3 ⟨2 ^ a, by rw [hq1, mul_comm]⟩
    rwa [show (Fintype.card F - 1) * (Fintype.card F + 1) = (Fintype.card F) ^ 2 - 1 by
      zify [Nat.one_le_iff_ne_zero.mpr (by omega : Fintype.card F ≠ 0),
        show 1 ≤ (Fintype.card F) ^ 2 by nlinarith]; ring] at hmul
  obtain ⟨hAlg, hDec, α, hα⟩ :=
    exists_galoisField_extension_and_primitiveRoot F p s hs hcard (by omega) hdvd
  let _ : Algebra F (GaloisField p (2 * s)) := hAlg
  let _ : DecidableEq (GaloisField p (2 * s)) := hDec
  exact ⟨hAlg, hDec, α, hα, odd_q_two_pow_mul_cyclic_singletonOptimalLRC h3 hq1 hodd_b hb1 rfl hα⟩

/-- **Remark 2 erratum ($b = 1$, Section 3.2, lines 384–388)**:
Remark 2 omits the necessary lower bound $1 < b$. For $q = 7$, $a = 3$, $b = 1$, and $n = 3b = 3$,
every literal hypothesis of Remark 2 holds (`Odd 7`, `3 ∣ 7 - 1`, `7 + 1 = 2^3 * 1`, `Odd 1`, and
$\alpha = 2 \in \mathbb{F}_7 \hookrightarrow \mathbb{F}_{7^2}$ is a primitive $3$-rd root of unity
in $\mathbb{F}_{7^2}$), yet:
1. the literal product $g_{\mathrm{lit}}(x) = (x^1 - 1)(x - \alpha)(x - \alpha^7)(x - \alpha^8)$
   has degree $4 > 3$ and does not divide $x^3 - 1$;
2. the deduplicated generator polynomial `section32GenPoly (ZMod 7) 3 α` equals $x^3 - 1$, so
   `section32Code (ZMod 7) 3 α = ⊥` (dimension $0$);
3. no linear code of length $3$ over $\mathbb{F}_7$ is a Singleton-optimal $(3, k, 6; 2)$-LRC. -/
theorem remark2_b_eq_one_erratum :
    let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
    let K := GaloisField 7 2
    let _ := Classical.decEq K
    let α : K := algebraMap (ZMod 7) K 2
    let g_lit : K[X] := (X ^ 1 - 1) * (X - C α) * (X - C (α ^ 7)) * (X - C (α ^ 8))
    Odd (Fintype.card (ZMod 7)) ∧
      3 ∣ Fintype.card (ZMod 7) - 1 ∧
      Fintype.card (ZMod 7) + 1 = 2 ^ 3 * 1 ∧
      Odd 1 ∧
      Nat.card K = (Fintype.card (ZMod 7)) ^ 2 ∧
      IsPrimitiveRoot α (3 * 1) ∧
      g_lit.natDegree = 4 ∧
      ¬ (g_lit ∣ X ^ 3 - 1) ∧
      section32GenPoly (ZMod 7) 3 α = X ^ 3 - 1 ∧
      section32Code (ZMod 7) 3 α = ⊥ ∧
      ∀ (C : LinearCode (ZMod 7) (Fin 3)) (k : ℕ), ¬ IsSingletonOptimalLRCAt C k 6 2 := by
  let _ : Fact (Nat.Prime 7) := ⟨by decide⟩
  let K := GaloisField 7 2
  classical
  let α : K := algebraMap (ZMod 7) K 2
  let g_lit : K[X] := (X ^ 1 - 1) * (X - C α) * (X - C (α ^ 7)) * (X - C (α ^ 8))
  have h2_prim : IsPrimitiveRoot (2 : ZMod 7) 3 := by
    rw [IsPrimitiveRoot.iff_def]
    refine ⟨by decide, fun l hl ↦ ?_⟩
    have hl' : (2 : ZMod 7) ^ (l % 3) = 1 := by
      have hdiv := Nat.div_add_mod l 3
      rw [← hdiv, pow_add, pow_mul, show (2 : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul] at hl
      exact hl
    have hlt : l % 3 < 3 := Nat.mod_lt l (by decide)
    have hmod0 : l % 3 = 0 := by
      interval_cases l % 3
      · rfl
      · exact absurd hl' (by decide)
      · exact absurd hl' (by decide)
    exact Nat.dvd_of_mod_eq_zero hmod0
  have hα_prim : IsPrimitiveRoot α 3 :=
    h2_prim.map_of_injective (algebraMap (ZMod 7) K).injective
  have hdeg_glit : g_lit.natDegree = 4 := by
    dsimp only [g_lit]
    have h1 : (X ^ 1 - 1 : K[X]) = X - C (1 : K) := by simp
    rw [h1]
    have hmon : ∀ a : K, (X - C a).Monic := Polynomial.monic_X_sub_C
    rw [(hmon 1 |>.mul (hmon α) |>.mul (hmon (α ^ 7))).natDegree_mul (hmon (α ^ 8)),
      (hmon 1 |>.mul (hmon α)).natDegree_mul (hmon (α ^ 7)),
      (hmon 1).natDegree_mul (hmon α),
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C,
      Polynomial.natDegree_X_sub_C, Polynomial.natDegree_X_sub_C]
  have hnot_dvd : ¬ (g_lit ∣ X ^ 3 - 1) := by
    intro hdvd
    have hdeg3 : (X ^ 3 - 1 : K[X]).natDegree = 3 := by
      rw [← map_one C, Polynomial.natDegree_X_pow_sub_C]
    have hne : (X ^ 3 - 1 : K[X]) ≠ 0 := by
      intro h0
      have h3 := congrArg Polynomial.natDegree h0
      rw [hdeg3, Polynomial.natDegree_zero] at h3
      omega
    have hle := Polynomial.natDegree_le_of_dvd hdvd hne
    rw [hdeg_glit, hdeg3] at hle
    omega
  have hgen_eq : section32GenPoly (ZMod 7) 3 α = X ^ 3 - 1 := by
    have h7 : α ^ 7 = α := by
      have : (2 : ZMod 7) ^ 7 = 2 := by decide
      simpa only [α, ← map_pow] using congrArg (algebraMap (ZMod 7) K) this
    have h8 : α ^ 8 = α ^ 2 := by
      have : (2 : ZMod 7) ^ 8 = (2 : ZMod 7) ^ 2 := by decide
      simpa only [α, ← map_pow] using congrArg (algebraMap (ZMod 7) K) this
    have hS : section32RootSetL 3 α ∪ section32RootSetD (Fintype.card (ZMod 7)) α =
        ({1, α, α ^ 2} : Finset K) := by
      ext x
      simp only [section32RootSetL_def, section32RootSetD_def, ZMod.card, h7, h8,
        show 3 / 3 = 1 by decide, Finset.range_one, Finset.image_singleton, mul_zero, pow_zero,
        Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]
      tauto
    have hclosed : ∀ a ∈ section32RootSetL 3 α ∪ section32RootSetD (Fintype.card (ZMod 7)) α,
        a ^ Fintype.card (ZMod 7) ∈
          section32RootSetL 3 α ∪ section32RootSetD (Fintype.card (ZMod 7)) α := by
      intro a ha
      rw [hS] at ha ⊢
      rw [ZMod.card]
      have h14 : (α ^ 2) ^ 7 = α ^ 2 := by
        rw [← pow_mul, show 2 * 7 = 7 * 2 by ring, pow_mul, h7]
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha ⊢
      rcases ha with rfl | rfl | rfl
      · left; exact one_pow 7
      · right; left; exact h7
      · right; right; exact h14
    apply Polynomial.map_injective (algebraMap (ZMod 7) K) (algebraMap (ZMod 7) K).injective
    rw [section32GenPoly_def, map_genPolyOfRoots_of_mapsTo_pow hclosed, hS]
    have hne1 : (1 : K) ≠ α := fun h ↦ by
      have := hα_prim.ne_one (by decide : 1 < 3); exact this h.symm
    have hne2 : (1 : K) ≠ α ^ 2 := fun h ↦ by
      have h1 : (2 : ZMod 7) ^ 2 = 1 :=
        (algebraMap (ZMod 7) K).injective (by simpa [α] using h.symm)
      exact absurd h1 (by decide)
    have hne12 : α ≠ α ^ 2 := fun h ↦ by
      have h1 : (2 : ZMod 7) = (2 : ZMod 7) ^ 2 :=
        (algebraMap (ZMod 7) K).injective (by simpa [α] using h)
      exact absurd h1 (by decide)
    rw [Finset.prod_insert (by simp [hne1, hne2]), Finset.prod_insert (by simp [hne12]),
      Finset.prod_singleton]
    have hcube : α ^ 3 = 1 := hα_prim.pow_eq_one
    have hsum : (1 : K) + α + α ^ 2 = 0 := by
      have hfac : (1 - α) * (1 + α + α ^ 2) = 1 - α ^ 3 := by ring
      rw [hcube, sub_self] at hfac
      exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne1)
    simp only [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
    calc (X - C (1 : K)) * ((X - C α) * (X - C (α ^ 2)))
        = X ^ 3 - C (1 + α + α ^ 2) * X ^ 2 + C (α + α ^ 2 + α ^ 3) * X - C (α ^ 3) := by
            simp only [map_add, map_pow, map_one]; ring
      _ = X ^ 3 - 1 := by
            rw [hsum, hcube, show α + α ^ 2 + 1 = 1 + α + α ^ 2 by ring, hsum, map_zero,
              map_one]; ring
  have hcode_bot : section32Code (ZMod 7) 3 α = ⊥ := by
    rw [section32Code_def, hgen_eq]
    ext v
    simp only [mem_cyclicCodeOfGenPoly, Submodule.mem_bot]
    refine ⟨fun hdvd ↦ ?_, fun hv ↦ by subst hv; simp⟩
    by_contra hv0
    have hpoly_ne : codewordToPoly v ≠ 0 := by
      intro h0
      exact hv0 (by simpa [polyToCodeword_codewordToPoly] using congrArg (polyToCodeword 3) h0)
    have hlt := degree_codewordToPoly_lt v
    have hle := Polynomial.natDegree_le_of_dvd hdvd hpoly_ne
    rw [← map_one C, Polynomial.natDegree_X_pow_sub_C] at hle
    have hnat_lt : (codewordToPoly v).natDegree < 3 := by
      rw [Polynomial.degree_eq_natDegree hpoly_ne] at hlt
      exact WithBot.coe_lt_coe.mp hlt
    omega
  have hno_opt :
      ∀ (C : LinearCode (ZMod 7) (Fin 3)) (k : ℕ), ¬ IsSingletonOptimalLRCAt C k 6 2 := by
    intro C k hopt
    have h := (isSingletonOptimalLRCAt_iff_eq.mp hopt).2.2.2.2.2
    omega
  refine ⟨by rw [ZMod.card]; exact ⟨3, rfl⟩, by rw [ZMod.card]; decide,
    by rw [ZMod.card]; decide, ⟨0, rfl⟩, by rw [GaloisField.card 7 2 (by decide), ZMod.card],
    hα_prim, hdeg_glit, hnot_dvd, hgen_eq, hcode_bot, hno_opt⟩

/-- **Theorem 2 (`\label{odd}`, Section 3.2, lines 353–383)**:
when $q = |F| \equiv 1 \pmod 4$ and $3 \mid (q - 1)$, $n = \frac{3(q + 1)}{2}$, and $\alpha \in K$
is a primitive $n$-th root of unity in an extension field $K$ of $F$, `section32Code F n α` is a
$q$-ary cyclic Singleton-optimal $(n, q - 2, 6; 2)$-LRC. -/
theorem odd_q_mod_four_cyclic_singletonOptimalLRC {F K : Type*} [Field F] [Fintype F]
    [DecidableEq F] [Field K] [Algebra F K] [DecidableEq K] {n : ℕ} {α : K}
    (hmod4 : Fintype.card F % 4 = 1) (h3 : 3 ∣ Fintype.card F - 1)
    (hn : n = 3 * (Fintype.card F + 1) / 2) (hα : IsPrimitiveRoot α n) :
    IsCyclicCode (section32Code F n α) ∧
      HasDisjointRepairGroups (section32Code F n α) 2 ∧
      IsSingletonOptimalLRCAt (section32Code F n α) (Fintype.card F - 2) 6 2 := by
  have hq4 : 4 ≤ Fintype.card F := section32_card_ge_four h3
  have hq13 : 13 ≤ Fintype.card F := by rcases h3 with ⟨m, hm⟩; omega
  let b : ℕ := (Fintype.card F + 1) / 2
  rw [show Fintype.card F - 2 = 2 * b - 3 by dsimp only [b]; omega]
  exact odd_q_two_pow_mul_cyclic_singletonOptimalLRC h3
    (show Fintype.card F + 1 = 2 ^ 1 * b by dsimp only [b]; omega)
    ⟨(Fintype.card F - 1) / 4, by dsimp only [b]; omega⟩ (by dsimp only [b]; omega)
    (by dsimp only [b]; omega) hα

/-- Existential non-vacuity of Theorem 2 over `GaloisField p (2 * s)` when
`Fintype.card F = p ^ s`. -/
theorem exists_odd_q_mod_four_cyclic_singletonOptimalLRC (F : Type*) [Field F] [Fintype F]
    [DecidableEq F] (p s : ℕ) [Fact p.Prime] (hs : 0 < s) (hcard : Fintype.card F = p ^ s)
    (hmod4 : Fintype.card F % 4 = 1) (h3 : 3 ∣ Fintype.card F - 1) :
    ∃ (_ : Algebra F (GaloisField p (2 * s))) (_ : DecidableEq (GaloisField p (2 * s)))
      (α : GaloisField p (2 * s)),
      IsPrimitiveRoot α (3 * (Fintype.card F + 1) / 2) ∧
      IsCyclicCode (section32Code F (3 * (Fintype.card F + 1) / 2) α) ∧
      HasDisjointRepairGroups (section32Code F (3 * (Fintype.card F + 1) / 2) α) 2 ∧
      IsSingletonOptimalLRCAt (section32Code F (3 * (Fintype.card F + 1) / 2) α)
        (Fintype.card F - 2) 6 2 := by
  have hq4 : 4 ≤ Fintype.card F := section32_card_ge_four h3
  have hdvd : 3 * (Fintype.card F + 1) / 2 ∣ (Fintype.card F) ^ 2 - 1 := by
    rcases h3 with ⟨m, hm⟩
    set b : ℕ := (Fintype.card F + 1) / 2
    have hn_eq : 3 * (Fintype.card F + 1) / 2 = 3 * b := by dsimp only [b]; omega
    have hq1_eq : Fintype.card F + 1 = 2 * b := by dsimp only [b]; omega
    rw [hn_eq]
    refine ⟨2 * m, ?_⟩
    zify [Nat.one_le_iff_ne_zero.mpr (by omega : Fintype.card F ≠ 0),
      show 1 ≤ (Fintype.card F) ^ 2 by nlinarith] at hm hq1_eq ⊢
    linear_combination (Fintype.card F + 1 : ℤ) * hm + 3 * (m : ℤ) * hq1_eq
  obtain ⟨hAlg, hDec, α, hα⟩ :=
    exists_galoisField_extension_and_primitiveRoot F p s hs hcard (by omega) hdvd
  let _ : Algebra F (GaloisField p (2 * s)) := hAlg
  let _ : DecidableEq (GaloisField p (2 * s)) := hDec
  exact ⟨hAlg, hDec, α, hα, odd_q_mod_four_cyclic_singletonOptimalLRC hmod4 h3 rfl hα⟩

/-- Local primality instance for `13`, equipping `ZMod 13` with its field structure in Example 3. -/
local instance instFactPrimeThirteen : Fact (Nat.Prime 13) := ⟨by decide⟩

/-- **Example 3 (Section 3.2, lines 389–392)**:
over $\mathbb{F}_{13} = \text{ZMod } 13$ ($q = 13$, $n = 21$) and
$\mathbb{F}_{169} = \text{GaloisField } 13\, 2$, there exists a primitive $21$-st root of unity
$\alpha$ such that
$g(x) = (x^7 - 1)(x - \alpha)(x - \alpha^{13})(x - \alpha^{14}) =
  x^{10} + 9x^9 + 3x^8 + 10x^7 + 12x^3 + 4x^2 + 10x + 3 \in \mathbb{F}_{13}[x]$
and `section32Code (ZMod 13) 21 α` is a cyclic Singleton-optimal $(21, 11, 6; 2)$-LRC. -/
theorem example3_q_thirteen_n_twentyone :
    ∃ (_ : Algebra (ZMod 13) (GaloisField 13 2)) (_ : DecidableEq (GaloisField 13 2))
      (α : GaloisField 13 2),
      IsPrimitiveRoot α 21 ∧
      (section32GenPoly (ZMod 13) 21 α).map (algebraMap (ZMod 13) (GaloisField 13 2)) =
        (X ^ 7 - 1) * (X - C α) * (X - C (α ^ 13)) * (X - C (α ^ 14)) ∧
      section32GenPoly (ZMod 13) 21 α =
        X ^ 10 + 9 * X ^ 9 + 3 * X ^ 8 + 10 * X ^ 7 + 12 * X ^ 3 + 4 * X ^ 2 + 10 * X + 3 ∧
      IsCyclicCode (section32Code (ZMod 13) 21 α) ∧
      HasDisjointRepairGroups (section32Code (ZMod 13) 21 α) 2 ∧
      IsSingletonOptimalLRCAt (section32Code (ZMod 13) 21 α) 11 6 2 := by
  have hcard : Fintype.card (ZMod 13) = 13 ^ 1 := by rw [ZMod.card]; ring
  obtain ⟨hAlg, hDec, α₀, hα₀⟩ :=
    exists_galoisField_extension_and_primitiveRoot (ZMod 13) 13 1 (by decide) hcard
      (n := 21) (by decide) (by rw [ZMod.card]; decide)
  let _ : Algebra (ZMod 13) (GaloisField 13 2) := hAlg
  let _ : DecidableEq (GaloisField 13 2) := hDec
  let K := GaloisField 13 2
  have h13P : (13 : (ZMod 13)[X]) = 0 := by
    simpa only [map_ofNat, map_zero] using congrArg C (by decide : (13 : ZMod 13) = 0)
  have h13K : (13 : K) = 0 := by
    simpa only [map_ofNat, map_zero] using
      congrArg (algebraMap (ZMod 13) K) (by decide : (13 : ZMod 13) = 0)
  have hprod21 : (∏ i ∈ Finset.range 21, (X - C (α₀ ^ i))) = X ^ 21 - 1 := by
    simpa using prod_X_sub_C_mul_primitiveRoot (by decide : 0 < 21) hα₀ (1 : K)
  have hsplits21 : Splits ((X ^ 21 - 1 : (ZMod 13)[X]).map (algebraMap (ZMod 13) K)) := by
    have hmap : ((X ^ 21 - 1 : (ZMod 13)[X]).map (algebraMap (ZMod 13) K)) =
        ∏ i ∈ Finset.range 21, (X - C (α₀ ^ i)) := by
      rw [hprod21]
      simp
    rw [hmap]
    exact Splits.prod fun i _ ↦ Splits.X_sub_C (α₀ ^ i)
  have hdvd_f : (X ^ 2 + 5 * X + 9 : (ZMod 13)[X]) ∣ X ^ 21 - 1 := by
    refine ⟨(X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 4 * X ^ 2 + 5 * X + 4) *
      (X ^ 14 + 3 * X ^ 7 + 9), ?_⟩
    calc (X ^ 21 - 1 : (ZMod 13)[X])
        = (X ^ 7 - 3) * (X ^ 14 + 3 * X ^ 7 + 9) + 13 * 2 := by ring
      _ = ((X ^ 2 + 5 * X + 9) * (X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 4 * X ^ 2 + 5 * X + 4) -
            13 * (X ^ 6 + 4 * X ^ 5 + 7 * X ^ 4 + 4 * X ^ 3 + 5 * X ^ 2 + 5 * X + 3)) *
            (X ^ 14 + 3 * X ^ 7 + 9) + 13 * 2 := by ring
      _ = (X ^ 2 + 5 * X + 9) * ((X ^ 5 + 8 * X ^ 4 + 3 * X ^ 3 + 4 * X ^ 2 + 5 * X + 4) *
            (X ^ 14 + 3 * X ^ 7 + 9)) := by
          rw [h13P]; ring
  have hsplits_f :
      Splits ((X ^ 2 + 5 * X + 9 : (ZMod 13)[X]).map (algebraMap (ZMod 13) K)) := by
    refine Splits.of_dvd hsplits21 ?_ (Polynomial.map_dvd _ hdvd_f)
    simpa using (monic_X_pow_sub_C (1 : K) (by decide : 21 ≠ 0)).ne_zero
  have hf_deg : (X ^ 2 + 5 * X + 9 : (ZMod 13)[X]).natDegree = 2 := by
    have hlin : (C (5 : ZMod 13) * X + C 9).natDegree ≤ 1 :=
      (natDegree_add_le _ _).trans (max_le ((natDegree_mul_le).trans (by simp)) (by simp))
    have hrew : (X ^ 2 + 5 * X + 9 : (ZMod 13)[X]) = X ^ 2 + (C (5 : ZMod 13) * X + C 9) := by
      simp only [map_ofNat]
      ring
    rw [hrew, natDegree_add_eq_left_of_natDegree_lt (by rw [natDegree_X_pow]; omega),
      natDegree_X_pow]
  have hf_map_deg :
      ((X ^ 2 + 5 * X + 9 : (ZMod 13)[X]).map (algebraMap (ZMod 13) K)).degree ≠ 0 := by
    have hnat2 :
        ((X ^ 2 + 5 * X + 9 : (ZMod 13)[X]).map (algebraMap (ZMod 13) K)).natDegree = 2 := by
      rw [natDegree_map_eq_of_injective (algebraMap (ZMod 13) K).injective, hf_deg]
    have hne0 :
        ((X ^ 2 + 5 * X + 9 : (ZMod 13)[X]).map (algebraMap (ZMod 13) K)) ≠ 0 := by
      intro h0
      simp [h0] at hnat2
    rw [degree_eq_natDegree hne0, hnat2]
    decide
  obtain ⟨α, hα_root⟩ := hsplits_f.exists_eval_eq_zero hf_map_deg
  have hα_eq : α ^ 2 + 5 * α + 9 = 0 := by
    simpa only [Polynomial.map_add, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_mul,
      Polynomial.map_ofNat, eval_add, eval_pow, eval_X, eval_mul, eval_ofNat] using hα_root
  have hα2 : α ^ 2 = 8 * α + 4 := by
    calc α ^ 2 = -(5 * α + 9) + (α ^ 2 + 5 * α + 9) := by ring
      _ = (8 * α + 4) - 13 * (α + 1) := by rw [hα_eq]; ring
      _ = 8 * α + 4 := by rw [h13K]; ring
  have hα3 : α ^ 3 = 3 * α + 6 := by
    calc α ^ 3 = α * α ^ 2 := by ring
      _ = α * (8 * α + 4) := by rw [hα2]
      _ = 8 * α ^ 2 + 4 * α := by ring
      _ = 8 * (8 * α + 4) + 4 * α := by rw [hα2]
      _ = (3 * α + 6) + 13 * (5 * α + 2) := by ring
      _ = 3 * α + 6 := by rw [h13K]; ring
  have hα4 : α ^ 4 = 4 * α + 12 := by
    calc α ^ 4 = α * α ^ 3 := by ring
      _ = α * (3 * α + 6) := by rw [hα3]
      _ = 3 * α ^ 2 + 6 * α := by ring
      _ = 3 * (8 * α + 4) + 6 * α := by rw [hα2]
      _ = (4 * α + 12) + 13 * (2 * α) := by ring
      _ = 4 * α + 12 := by rw [h13K]; ring
  have hα7 : α ^ 7 = 3 := by
    calc α ^ 7 = α ^ 3 * α ^ 4 := by ring
      _ = (3 * α + 6) * (4 * α + 12) := by rw [hα3, hα4]
      _ = 12 * α ^ 2 + 60 * α + 72 := by ring
      _ = 12 * (8 * α + 4) + 60 * α + 72 := by rw [hα2]
      _ = 3 + 13 * (12 * α + 9) := by ring
      _ = 3 := by rw [h13K]; ring
  have hα14 : α ^ 14 = 9 := by
    calc α ^ 14 = (α ^ 7) ^ 2 := by ring
      _ = 3 ^ 2 := by rw [hα7]
      _ = 9 := by norm_num
  have hα21 : α ^ 21 = 1 := by
    calc α ^ 21 = (α ^ 7) ^ 3 := by ring
      _ = 3 ^ 3 := by rw [hα7]
      _ = 1 + 13 * 2 := by ring
      _ = 1 := by rw [h13K]; ring
  have h2K_ne0 : (2 : K) ≠ 0 := by
    have h2Z : (2 : ZMod 13) ≠ 0 := by decide
    simpa only [map_ofNat] using
      (map_ne_zero_iff (algebraMap (ZMod 13) K) (algebraMap (ZMod 13) K).injective).mpr h2Z
  have hα3_ne1 : α ^ 3 ≠ 1 := by
    rw [hα3]
    intro h1
    have hα7_eq : α = 7 := by
      calc α = 7 + 9 * (3 * α + 6 - 1) - 13 * (2 * α + 4) := by ring
        _ = 7 + 9 * (1 - 1) - 13 * (2 * α + 4) := by rw [h1]
        _ = 7 := by rw [h13K]; ring
    have h93 : (93 : K) = 0 := by
      calc (93 : K) = 7 ^ 2 + 5 * 7 + 9 := by norm_num
        _ = α ^ 2 + 5 * α + 9 := by rw [← hα7_eq]
        _ = 0 := hα_eq
    have h2 : (2 : K) = 0 := by
      calc (2 : K) = 93 - 13 * 7 := by ring
        _ = 0 := by rw [h93, h13K]; ring
    exact h2K_ne0 h2
  have hα7_ne1 : α ^ 7 ≠ 1 := by
    rw [hα7]
    intro h1
    exact h2K_ne0 (by linear_combination h1)
  have hα_prim : IsPrimitiveRoot α 21 := by
    rw [IsPrimitiveRoot.iff_orderOf]
    have hdvd : orderOf α ∣ 21 := orderOf_dvd_of_pow_eq_one hα21
    have hnot3 : ¬ orderOf α ∣ 3 := fun h ↦ hα3_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hnot7 : ¬ orderOf α ∣ 7 := fun h ↦ hα7_ne1 (orderOf_dvd_iff_pow_eq_one.mp h)
    have hle : orderOf α ≤ 21 := Nat.le_of_dvd (by decide) hdvd
    interval_cases orderOf α <;> simp_all
  have hα0 : α ≠ 0 := hα_prim.ne_zero (by decide)
  have hα_add13 : α + α ^ 13 = -5 := by
    have hmul : α * (α + α ^ 13) = α * (-5) := by
      calc α * (α + α ^ 13) = α ^ 2 + α ^ 14 := by ring
        _ = (8 * α + 4) + 9 := by rw [hα2, hα14]
        _ = α * (-5) + 13 * (α + 1) := by ring
        _ = α * (-5) := by rw [h13K]; ring
    exact mul_left_cancel₀ hα0 hmul
  have hα_mul13 : α * α ^ 13 = 9 := by
    calc α * α ^ 13 = α ^ 14 := by ring
      _ = 9 := hα14
  have hmap_gen :
      (section32GenPoly (ZMod 13) 21 α).map (algebraMap (ZMod 13) K) =
        (X ^ 7 - 1) * (X - C α) * (X - C (α ^ 13)) * (X - C (α ^ 14)) := by
    have hraw := map_section32GenPoly (F := ZMod 13) (b := 7) (by decide)
      (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide) (by rw [ZMod.card]; decide)
      hα_prim
    rw [ZMod.card] at hraw
    exact hraw
  have hgen_eq : section32GenPoly (ZMod 13) 21 α =
      X ^ 10 + 9 * X ^ 9 + 3 * X ^ 8 + 10 * X ^ 7 + 12 * X ^ 3 + 4 * X ^ 2 + 10 * X + 3 := by
    apply Polynomial.map_injective (algebraMap (ZMod 13) K) (algebraMap (ZMod 13) K).injective
    rw [hmap_gen]
    have hquad_K : (X - C α) * (X - C (α ^ 13)) = (X ^ 2 + 5 * X + 9 : K[X]) := by
      calc (X - C α) * (X - C (α ^ 13))
          = X ^ 2 - C (α + α ^ 13) * X + C (α * α ^ 13) := by rw [map_add, map_mul]; ring
        _ = X ^ 2 - C (-5 : K) * X + C (9 : K) := by rw [hα_add13, hα_mul13]
        _ = X ^ 2 + 5 * X + 9 := by
            simp only [map_neg, map_ofNat]
            ring
    have hlin_K : (X - C (α ^ 14)) = (X - 9 : K[X]) := by
      rw [hα14, map_ofNat]
    have hpoly_Z13 : ((X ^ 7 - 1) * (X ^ 2 + 5 * X + 9) * (X - 9) : (ZMod 13)[X]) =
        X ^ 10 + 9 * X ^ 9 + 3 * X ^ 8 + 10 * X ^ 7 + 12 * X ^ 3 + 4 * X ^ 2 + 10 * X + 3 := by
      calc ((X ^ 7 - 1) * (X ^ 2 + 5 * X + 9) * (X - 9) : (ZMod 13)[X])
          = (X ^ 10 + 9 * X ^ 9 + 3 * X ^ 8 + 10 * X ^ 7 +
              12 * X ^ 3 + 4 * X ^ 2 + 10 * X + 3) -
              13 * (X ^ 9 + 3 * X ^ 8 + 7 * X ^ 7 + X ^ 3 - 2 * X - 6) := by ring
        _ = X ^ 10 + 9 * X ^ 9 + 3 * X ^ 8 + 10 * X ^ 7 +
              12 * X ^ 3 + 4 * X ^ 2 + 10 * X + 3 := by
            rw [h13P]; ring
    rw [mul_assoc (X ^ 7 - 1 : K[X]), hquad_K, hlin_K]
    simpa only [Polynomial.map_add, Polynomial.map_sub, Polynomial.map_mul, Polynomial.map_pow,
      Polynomial.map_X, Polynomial.map_one, Polynomial.map_ofNat] using
        congrArg (Polynomial.map (algebraMap (ZMod 13) K)) hpoly_Z13
  obtain ⟨hcyc, hdisj, hopt⟩ := odd_q_mod_four_cyclic_singletonOptimalLRC (F := ZMod 13)
    (by rw [ZMod.card]) (by rw [ZMod.card]; decide) (by rw [ZMod.card]) hα_prim
  rw [ZMod.card] at hopt
  exact ⟨hAlg, hDec, α, hα_prim, hmap_gen, hgen_eq, hcyc, hdisj, hopt⟩

end Section32

end Papers.arxiv_2303_06287
