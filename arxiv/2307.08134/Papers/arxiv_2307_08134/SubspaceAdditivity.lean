module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Marco Buratti, Anamari Nakic, "Additivity
   of symmetric and subspace designs", arXiv:2307.08134, https://arxiv.org/abs/2307.08134.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2307_08134.Defs
public import Mathlib.RingTheory.AdjoinRoot

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/-!
# Additivity of Subspace Designs (`arxiv-2307.08134`, Section 5)

Formalization of Section 5 of Marco Buratti and Anamari Nakic, *Additivity of symmetric and
subspace designs* (`arXiv:2307.08134`), establishing `EA(q^n)`-additivity of `2-(n, k, l)_q`
subspace designs and `PG_d(n, q)` via the `(q - 1)`-st power map on `GF(q^n)* / GF(q)*`, together
with the strong `EA(2^3)`-embedding of `PG_1(2, 2)` and the explicit `PG_1(3, 3)` example.

## Main declarations

- `theorem_subspaceDesign_additive_extension`, `theorem_subspaceDesign_additive`,
  `theorem_subspaceDesign_additive_of_isElementaryAbelian`: every `2-(n, k, l)_q` subspace design
  is `EA(q^n)`-additive (Theorem 5.1).
- `corollary_pg_additive`: `PG_d(n, q)` is `EA(q^{n+1})`-additive for `1 ≤ d ≤ n`
  (Corollary 5.2).
- `pgTwoTwoEmbedding`, `pg_two_two_isStrongEmbedding_ea8`: `PG_1(2, 2)` admits a strong
  embedding into `Fin 3 → ZMod 2` (`EA(2^3)`).
- `pg133Poly`, `pg133Poly_irreducible`, `pg133Gen_orderOf`, `pg133BaseBlock₁`–`pg133BaseBlock₄`,
  `pgBlocks_pg133_eq_orbits`, `example_pg_one_three_three`: complete verification of Example 5.3
  for `PG_1(3, 3)` in `AdjoinRoot (X ^ 4 + X + 2 : (ZMod 3)[X])`.

## Source correspondence

- `main.tex` (`arXiv:2307.08134`):
  - Section 1 (L163): `pg_two_two_isStrongEmbedding_ea8`.
  - Section 5, Theorem 5.1 (L537–L584): `theorem_subspaceDesign_additive`.
  - Section 5, Corollary 5.2 (L588–L590): `corollary_pg_additive`.
  - Section 5, Example 5.3 (L592–L612): `example_pg_one_three_three`.
-/

namespace Papers.arxiv_2307_08134

open scoped LinearAlgebra.Projectivization

public section

section FieldPowerEmbedding

private noncomputable def projPowEmbed (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] : ℙ K L → L :=
  Projectivization.lift (fun v : {x : L // x ≠ 0} ↦ v.1 ^ (Fintype.card K - 1)) <| by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t h; dsimp only at h ⊢
    have ht : t ≠ 0 := by rintro rfl; rw [zero_smul] at h; exact ha h
    rw [h, Algebra.smul_def, mul_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one t ht,
      map_one, one_mul]

private lemma projPowEmbed_mk (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    (x : L) (hx : x ≠ 0) :
    projPowEmbed K L (Projectivization.mk K x hx) = x ^ (Fintype.card K - 1) := by rfl

private lemma projPowEmbed_injective (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L] :
    Function.Injective (projPowEmbed K L) := by
  classical
  intro u v huv
  induction u using Projectivization.ind with | h x hx =>
  induction v using Projectivization.ind with | h y hy =>
  simp only [projPowEmbed_mk] at huv
  let q := Fintype.card K; have hq : 1 < q := Fintype.one_lt_card
  have hz : (x / y) ^ (q - 1) = 1 := by rw [div_pow, huv, div_self (pow_ne_zero _ hy)]
  let P : Polynomial L := Polynomial.X ^ (q - 1) - 1
  have hP_ne : P ≠ 0 :=
    (Polynomial.monic_X_pow_sub_C (1 : L) (Nat.sub_ne_zero_of_lt hq)).ne_zero
  let S : Finset L := Finset.univ.image (fun c : Kˣ ↦ algebraMap K L (c : K))
  have hScard : S.card = q - 1 := by
    rw [Finset.card_image_of_injective _
        (fun a b hab ↦ Units.ext ((algebraMap K L).injective hab)),
      Finset.card_univ, Fintype.card_units]
  have hSsub : S ⊆ P.roots.toFinset := fun z hzS ↦ by
    rcases Finset.mem_image.mp hzS with ⟨c, -, rfl⟩
    rw [Multiset.mem_toFinset, Polynomial.mem_roots hP_ne, Polynomial.IsRoot, Polynomial.eval_sub,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, ← map_pow,
      FiniteField.pow_card_sub_one_eq_one c.1 c.ne_zero, map_one, sub_self]
  have hzmem : x / y ∈ S := by
    rw [Finset.eq_of_subset_of_card_le hSsub ((Multiset.toFinset_card_le _).trans <|
      (Polynomial.card_roots' P).trans <| by
        dsimp [P]; rw [← Polynomial.C_1, Polynomial.natDegree_X_pow_sub_C, hScard]),
      Multiset.mem_toFinset, Polynomial.mem_roots hP_ne]
    simp [P, hz]
  rcases Finset.mem_image.mp hzmem with ⟨c, -, hc⟩
  exact (Projectivization.mk_eq_mk_iff' K x y hx hy).mpr
    ⟨(c : K), by rw [Algebra.smul_def, (div_eq_iff hy).mp hc.symm]⟩

private lemma sum_projPowEmbed_line (K L : Type*) [Field K] [Fintype K] [Field L] [Algebra K L]
    [FiniteDimensional K L] (U : Projectivization.Subspace K L)
    (hU : Module.finrank K U.submodule = 2) :
    ∑ z ∈ subspaceFinset U, projPowEmbed K L z = 0 := by
  classical
  let b := (Module.finBasis K U.submodule).reindex (finCongr hU)
  let x : L := (b 0 : L); let y : L := (b 1 : L)
  have hx : x ≠ 0 := Subtype.coe_injective.ne (b.ne_zero 0)
  have hlin : ∀ c₁ c₂ : K, c₁ • x + c₂ • y = 0 → c₁ = 0 ∧ c₂ = 0 := fun c₁ c₂ h ↦ by
    have hl := Fintype.linearIndependent_iff.mp b.linearIndependent ![c₁, c₂]
      (by simpa [Fin.sum_univ_two, x, y] using Subtype.ext h)
    exact ⟨hl 0, hl 1⟩
  have hc_ne : ∀ c : K, c • x + y ≠ 0 := fun c hc ↦ one_ne_zero (hlin c 1 (by simpa using hc)).2
  have hc_ne_x : ∀ c : K,
      Projectivization.mk K (c • x + y) (hc_ne c) ≠ Projectivization.mk K x hx := fun c hc ↦ by
    rcases (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hc with ⟨a, ha⟩
    exact one_ne_zero (hlin (c - a) 1 (by rw [sub_smul, one_smul, ha]; abel)).2
  have hc_inj : Function.Injective (fun c : K ↦ Projectivization.mk K (c • x + y) (hc_ne c)) :=
      fun c₁ c₂ hc ↦ by
    rcases (Projectivization.mk_eq_mk_iff' K _ _ _ _).mp hc with ⟨a, ha⟩
    obtain ⟨hxc, hyc⟩ := hlin (a * c₂ - c₁) (a - 1) <| by
      calc (a * c₂ - c₁) • x + (a - 1 : K) • y
          = a • (c₂ • x + y) - (c₁ • x + y) := by
            rw [sub_smul, sub_smul, one_smul, mul_smul, smul_add]; abel
        _ = 0 := sub_eq_zero.mpr ha
    rw [sub_eq_zero.mp hyc, one_mul, sub_eq_zero] at hxc; exact hxc.symm
  let pts : Finset (ℙ K L) := insert (Projectivization.mk K x hx)
    ((Finset.univ : Finset K).image fun c ↦ Projectivization.mk K (c • x + y) (hc_ne c))
  have hpts_sub : pts ⊆ subspaceFinset U := fun z hz ↦ by
    rw [mem_subspaceFinset_iff, Finset.mem_insert, Finset.mem_image] at *
    rcases hz with rfl | ⟨c, -, rfl⟩
    · exact (Projectivization.Subspace.mem_submodule_iff U hx).mp (b 0).2
    · exact (Projectivization.Subspace.mem_submodule_iff U (hc_ne c)).mp
        (U.submodule.add_mem (U.submodule.smul_mem c (b 0).2) (b 1).2)
  have hnot : Projectivization.mk K x hx ∉
      (Finset.univ : Finset K).image (fun c ↦ Projectivization.mk K (c • x + y) (hc_ne c)) := by
    rintro hm; rcases Finset.mem_image.mp hm with ⟨c, -, hc⟩; exact hc_ne_x c hc
  have hpts_card : pts.card = (subspaceFinset U).card := by
    rw [Finset.card_insert_of_notMem hnot, Finset.card_image_of_injective _ hc_inj,
      Finset.card_univ, card_subspaceFinset, hU, qBinom_one_right, Finset.sum_range_succ,
      Finset.sum_range_one, pow_zero, pow_one, add_comm]
  rw [← Finset.eq_of_subset_of_card_le hpts_sub hpts_card.ge, Finset.sum_insert hnot,
    Finset.sum_image (fun a _ b _ h ↦ hc_inj h)]
  simp only [projPowEmbed_mk, Algebra.smul_def]
  let q := Fintype.card K; have hq : 1 < q := Fintype.one_lt_card; set m := q - 1
  have hpow : ∑ c : K, c ^ m = (-1 : K) := by
    rw [← Finset.add_sum_erase Finset.univ (fun c : K ↦ c ^ m) (Finset.mem_univ (0 : K)),
      zero_pow (Nat.sub_ne_zero_of_lt hq), zero_add,
      Finset.sum_congr rfl fun c hc ↦
        FiniteField.pow_card_sub_one_eq_one c (Finset.mem_erase.mp hc).1,
      Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ (0 : K)), Finset.card_univ,
      nsmul_eq_mul, mul_one, show (q - 1 : ℕ) = q - 1 from rfl, Nat.cast_sub hq.le,
      FiniteField.cast_card_eq_zero, Nat.cast_one, zero_sub]
  have hsum_c : ∑ c : K, (algebraMap K L c * x + y) ^ m = -(x ^ m) := by
    have hterm : ∀ c : K, (algebraMap K L c * x + y) ^ m = ∑ i ∈ Finset.range (m + 1),
        x ^ i * y ^ (m - i) * (m.choose i : L) * algebraMap K L (c ^ i) := fun c ↦ by
      rw [add_pow]; refine Finset.sum_congr rfl fun i _ ↦ ?_; rw [mul_pow, ← map_pow]; ring
    simp_rw [hterm]; rw [Finset.sum_comm]; simp_rw [← Finset.mul_sum, ← map_sum]
    rw [Finset.sum_range_succ, Finset.sum_eq_zero (fun i hi ↦ by
      rw [FiniteField.sum_pow_lt_card_sub_one K i (Finset.mem_range.mp hi), map_zero, mul_zero]),
      zero_add, Nat.sub_self, pow_zero, mul_one, Nat.choose_self, Nat.cast_one, mul_one, hpow,
      map_neg, map_one, mul_neg, mul_one]
  change x ^ m + ∑ c : K, (algebraMap K L c * x + y) ^ m = 0; rw [hsum_c, add_neg_cancel]

private lemma sum_projPowEmbed_subspace (K L : Type*) [Field K] [Fintype K] [Field L]
    [Algebra K L] [FiniteDimensional K L] {p : ℕ} [CharP L p] (hp_dvd : p ∣ Fintype.card K)
    (S : Projectivization.Subspace K L) (hS : 2 ≤ Module.finrank K S.submodule) :
    ∑ z ∈ subspaceFinset S, projPowEmbed K L z = 0 := by
  classical
  let _ : Finite L := Module.finite_of_finite K; let _ : Fintype L := Fintype.ofFinite L
  have _ : Nontrivial S.submodule := Module.finrank_pos_iff.mp (lt_of_lt_of_le (by decide) hS)
  obtain ⟨v, hv0⟩ := exists_ne (0 : S.submodule)
  let x₀ : ℙ K L := Projectivization.mk K v.1 (Subtype.coe_injective.ne hv0)
  have hx₀S : x₀ ∈ S := (Projectivization.Subspace.mem_submodule_iff S _).mp v.2
  have hx₀Sub : x₀.submodule ≤ S.submodule := by
    rw [← Submodule.mem_projectivization_iff_submodule_le,
      Projectivization.Subspace.submodule.symm_apply_apply]
    exact hx₀S
  let lines : Finset (Submodule K L) := (Finset.univ : Finset (Submodule K L)).filter
    (fun U ↦ x₀.submodule ≤ U ∧ U ≤ S.submodule ∧ Module.finrank K U = 2)
  have hdouble_zero :
      ∑ U ∈ lines, ∑ z ∈ subspaceFinset U.projectivization, projPowEmbed K L z = 0 :=
    Finset.sum_eq_zero fun U hU ↦ sum_projPowEmbed_line K L U.projectivization (by
      rw [Projectivization.Subspace.submodule.apply_symm_apply]
      exact (Finset.mem_filter.mp hU).2.2.2)
  have hterm : ∀ U ∈ lines, ∑ z ∈ subspaceFinset U.projectivization, projPowEmbed K L z =
      ∑ z ∈ subspaceFinset S,
        if z ∈ subspaceFinset U.projectivization then projPowEmbed K L z else 0 := fun U hU ↦ by
    rw [← Finset.sum_filter]; refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext z; rw [Finset.mem_filter]; refine ⟨fun hz ↦ ⟨?_, hz⟩, fun hz ↦ hz.2⟩
    rw [mem_subspaceFinset_iff] at hz ⊢
    rw [← Projectivization.Subspace.submodule.symm_apply_apply S]
    exact (Submodule.mem_projectivization_iff_submodule_le S.submodule z).mpr
      (((Submodule.mem_projectivization_iff_submodule_le U z).mp hz).trans
        (Finset.mem_filter.mp hU).2.2.1)
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm] at hdouble_zero
  have hx₀_mem : x₀ ∈ subspaceFinset S := mem_subspaceFinset_iff.mpr hx₀S
  rw [← Finset.add_sum_erase (subspaceFinset S) _ hx₀_mem] at hdouble_zero
  have h_x₀_inner :
      (∑ U ∈ lines, if x₀ ∈ subspaceFinset U.projectivization then projPowEmbed K L x₀ else 0) =
        lines.card • projPowEmbed K L x₀ := by
    rw [Finset.sum_congr rfl fun U hU ↦ ite_eq_left_iff.mpr (fun h ↦ absurd (by
      rw [mem_subspaceFinset_iff, Submodule.mem_projectivization_iff_submodule_le]
      exact (Finset.mem_filter.mp hU).2.1) h), Finset.sum_const]
  have h_other_inner :
      ∑ z ∈ (subspaceFinset S).erase x₀, (∑ U ∈ lines,
          if z ∈ subspaceFinset U.projectivization then projPowEmbed K L z else 0) =
        ∑ z ∈ (subspaceFinset S).erase x₀, projPowEmbed K L z := by
    refine Finset.sum_congr rfl fun z hz ↦ ?_
    obtain ⟨hz_ne, hzS⟩ := Finset.mem_erase.mp hz
    have hzSub : z.submodule ≤ S.submodule := by
      rw [← Submodule.mem_projectivization_iff_submodule_le,
        Projectivization.Subspace.submodule.symm_apply_apply]
      exact mem_subspaceFinset_iff.mp hzS
    let U₀ : Submodule K L := x₀.submodule ⊔ z.submodule
    have hU₀ : U₀ ∈ lines := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, le_sup_left, sup_le hx₀Sub hzSub,
        (congrArg (fun M : Submodule K L ↦ Module.finrank K M)
          (Projectivization.submodule_joinLine x₀ z).symm).trans
          (Projectivization.finrank_submodule_joinLine_eq_two_iff.mpr hz_ne.symm)⟩
    rw [← Finset.sum_filter, show lines.filter (fun U ↦ z ∈ subspaceFinset U.projectivization) =
        {U₀} by
      ext U; simp only [Finset.mem_filter, Finset.mem_singleton]; constructor
      · rintro ⟨hU, hzU⟩
        rw [mem_subspaceFinset_iff, Submodule.mem_projectivization_iff_submodule_le] at hzU
        exact (Submodule.eq_of_le_of_finrank_eq (sup_le (Finset.mem_filter.mp hU).2.1 hzU)
          ((Finset.mem_filter.mp hU₀).2.2.2.trans (Finset.mem_filter.mp hU).2.2.2.symm)).symm
      · rintro rfl; exact ⟨hU₀, (mem_subspaceFinset_iff.trans
          (Submodule.mem_projectivization_iff_submodule_le U₀ z)).mpr le_sup_right⟩,
      Finset.sum_singleton]
  have hlines_card :
      lines.card = qBinom (Fintype.card K) (Module.finrank K S.submodule - 1) 1 := by
    have hdim_x₀ : Module.finrank K x₀.submodule = 1 := x₀.finrank_submodule
    rw [show lines = (Finset.univ : Finset (Submodule K L)).filter
        (fun U ↦ x₀.submodule ≤ U ∧ U ≤ S.submodule ∧
          Module.finrank K U = Module.finrank K x₀.submodule + 1) by ext U; simp [lines, hdim_x₀],
      Submodule.card_le_and_le_and_finrank_eq hx₀Sub 1, hdim_x₀]
  have hdvd_sub : p ∣ lines.card - 1 := by
    rw [hlines_card, qBinom_one_right,
      show Module.finrank K S.submodule - 1 = (Module.finrank K S.submodule - 2) + 1 by omega,
      Finset.sum_range_succ', pow_zero, Nat.add_sub_cancel]
    have hmul : ∑ i ∈ Finset.range (Module.finrank K S.submodule - 2), Fintype.card K ^ (i + 1) =
        Fintype.card K * ∑ i ∈ Finset.range (Module.finrank K S.submodule - 2),
          Fintype.card K ^ i := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ ↦ pow_succ' _ _
    exact hmul ▸ dvd_mul_of_dvd_left hp_dvd _
  have hsplit : lines.card • projPowEmbed K L x₀ = projPowEmbed K L x₀ := by
    conv_lhs => rw [← Nat.sub_add_cancel
      (hlines_card ▸ Nat.qBinom_pos (Fintype.card K) (by omega) : 1 ≤ lines.card),
      add_nsmul, one_nsmul, nsmul_eq_mul,
      (CharP.cast_eq_zero_iff L p (lines.card - 1)).mpr hdvd_sub, zero_mul, zero_add]
  rw [h_x₀_inner, h_other_inner, hsplit,
    Finset.add_sum_erase (subspaceFinset S) (projPowEmbed K L) hx₀_mem] at hdouble_zero
  exact hdouble_zero

end FieldPowerEmbedding

section MainTheorems

/-- Every `2-(n, k, l)_q` subspace design on `ℙ K W` (`n ≥ 1`) admits an additive embedding into
`FiniteField.Extension K p n`. -/
theorem theorem_subspaceDesign_additive_extension {K W : Type*} [Field K] [Fintype K]
    [AddCommGroup W] [Module K W] [FiniteDimensional K W] {p α n k l : ℕ}
    [Fact p.Prime] [CharP K p] [NeZero n] (hK : Fintype.card K = p ^ α)
    (hW : Module.finrank K W = n) {B : Finset (Finset (ℙ K W))}
    (hB : IsSubspaceDesign K W k l B) :
    IsAdditiveUnder (FiniteField.Extension K p n) B := by
  by_cases hn : n ≤ 1
  · have _ : Subsingleton (ℙ K W) := Projectivization.subsingleton_of_rank_le_one
      (by rw [← Module.finrank_eq_rank, hW]; exact Nat.cast_le.mpr hn)
    rw [isAdditiveUnder_iff]
    exact ⟨fun _ ↦ 0, Function.injective_of_subsingleton _, fun β _ ↦ by simp⟩
  · classical
    have hk := hB.two_le_and_le_finrank (hW ▸ (by omega : 2 ≤ n))
    let L := FiniteField.Extension K p n
    have _ : Finite L := inferInstance
    have _ : CharP L p := charP_of_injective_algebraMap (algebraMap K L).injective p
    have hα : 1 ≤ α := Nat.pos_of_ne_zero fun h0 ↦ lt_irrefl 1
      (by have h1 : 1 < Fintype.card K := Fintype.one_lt_card; rwa [hK, h0, pow_zero] at h1)
    have hp_dvd : p ∣ Fintype.card K := by
      rw [hK, ← Nat.sub_add_cancel hα, pow_succ']; exact dvd_mul_right p _
    let e := LinearEquiv.ofFinrankEq W L (hW.trans (FiniteField.finrank_extension K p n).symm)
    rw [isAdditiveUnder_iff]
    refine ⟨projPowEmbed K L ∘ Projectivization.map e.toLinearMap e.injective,
      (projPowEmbed_injective K L).comp
        (Projectivization.map_injective e.toLinearMap e.injective),
      fun β hβ ↦ ?_⟩
    obtain ⟨S₀, hS₀_dim, rfl⟩ := (isSubspaceDesign_iff.mp hB).2 β hβ
    let S := Projectivization.Subspace.map e.toLinearMap e.injective S₀
    have hmap : (subspaceFinset S₀).image (Projectivization.map e.toLinearMap e.injective) =
        subspaceFinset S := by
      ext z; rw [Finset.mem_image, mem_subspaceFinset_iff, Projectivization.Subspace.mem_map_iff]
      simp only [mem_subspaceFinset_iff]
    simp only [Function.comp_apply]
    rw [← Finset.sum_image (f := projPowEmbed K L)
      (fun a _ b _ h ↦ Projectivization.map_injective e.toLinearMap e.injective h), hmap]
    exact sum_projPowEmbed_subspace K L hp_dvd S
      (by rw [Projectivization.Subspace.submodule_map, e.finrank_map_eq, hS₀_dim]; exact hk.1)

/-- Every `2-(n, k, l)_q` subspace design on `ℙ K W` is `EA(q^n)`-additive. -/
theorem theorem_subspaceDesign_additive {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {p α n k l : ℕ}
    [Fact p.Prime] [CharP K p] (hK : Fintype.card K = p ^ α)
    (hW : Module.finrank K W = n) {B : Finset (Finset (ℙ K W))}
    (hB : IsSubspaceDesign K W k l B) :
    IsAdditiveUnder (Fin (α * n) → ZMod p) B := by
  by_cases hn : n = 0
  · have _ : Subsingleton (ℙ K W) := Projectivization.subsingleton_of_rank_le_one
      (by rw [← Module.finrank_eq_rank, hW, hn]; simp)
    rw [isAdditiveUnder_iff]
    exact ⟨fun _ ↦ 0, Function.injective_of_subsingleton _, fun β _ ↦ by simp⟩
  · have _ : NeZero n := ⟨hn⟩
    have _ : Algebra (ZMod p) K := ZMod.algebra K p
    exact (theorem_subspaceDesign_additive_extension hK hW hB).of_addEquiv
      (extensionAddEquivPiZMod K p α n hK)

/-- Every `2-(n, k, l)_q` subspace design is `G`-additive for any elementary abelian group `G` of
order `q^n = p^(α * n)`. -/
theorem theorem_subspaceDesign_additive_of_isElementaryAbelian {K W G : Type*} [Field K]
    [Fintype K] [AddCommGroup W] [Module K W] [FiniteDimensional K W]
    [AddCommGroup G] [Finite G] {p α n k l : ℕ} [Fact p.Prime] [CharP K p]
    (hK : Fintype.card K = p ^ α) (hW : Module.finrank K W = n)
    {B : Finset (Finset (ℙ K W))} (hB : IsSubspaceDesign K W k l B)
    (hG : IsElementaryAbelianAddGroup p (α * n) G) :
    IsAdditiveUnder G B := by
  obtain ⟨e⟩ := nonempty_addEquiv_pi_zmod_of_isElementaryAbelian G hG
  exact (theorem_subspaceDesign_additive hK hW hB).of_addEquiv e.symm

/-- The projective subspace design `PG_d(n, q)` (`1 ≤ d ≤ n`) is `EA(q^(n+1))`-additive. -/
theorem corollary_pg_additive {K W : Type*} [Field K] [Fintype K] [AddCommGroup W]
    [Module K W] [FiniteDimensional K W] {p α n d : ℕ}
    [Fact p.Prime] [CharP K p] (hK : Fintype.card K = p ^ α)
    (hW : Module.finrank K W = n + 1) (hd : 1 ≤ d) (hdn : d ≤ n) :
    IsAdditiveUnder (Fin (α * (n + 1)) → ZMod p) (pgBlocks K W d) :=
  theorem_subspaceDesign_additive hK hW (pgBlocks_isSubspaceDesign hW hd hdn)

end MainTheorems

section PgTwoTwoStrong

private lemma zmod2_eq_zero_or_one (t : ZMod 2) : t = 0 ∨ t = 1 := by revert t; decide

/-- Canonical embedding of `ℙ (ZMod 2) (Fin 3 → ZMod 2)` into `Fin 3 → ZMod 2`, sending each
projective point to its unique nonzero representative. -/
def pgTwoTwoEmbedding : ℙ (ZMod 2) (Fin 3 → ZMod 2) → Fin 3 → ZMod 2 :=
  Projectivization.lift (fun v : {v : Fin 3 → ZMod 2 // v ≠ 0} ↦ v.1) <| by
    rintro ⟨a, ha⟩ ⟨b, hb⟩ t h; rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp_all

/-- Definitional unfolding of `pgTwoTwoEmbedding`. -/
lemma pgTwoTwoEmbedding_def :
    pgTwoTwoEmbedding =
      Projectivization.lift (fun v : {v : Fin 3 → ZMod 2 // v ≠ 0} ↦ v.1) (by
        rintro ⟨a, ha⟩ ⟨b, hb⟩ t h
        rcases zmod2_eq_zero_or_one t with rfl | rfl <;> simp_all) := by rfl

/-- Characterization of `pgTwoTwoEmbedding` on `Projectivization.mk`. -/
@[simp]
lemma pgTwoTwoEmbedding_mk (v : Fin 3 → ZMod 2) (hv : v ≠ 0) :
    pgTwoTwoEmbedding (Projectivization.mk (ZMod 2) v hv) = v := by rfl

private lemma pgTwoTwoEmbedding_ne_zero (x : ℙ (ZMod 2) (Fin 3 → ZMod 2)) :
    pgTwoTwoEmbedding x ≠ 0 := by
  induction x using Projectivization.ind with | h v hv => simpa using hv

private lemma pgTwoTwoEmbedding_injective : Function.Injective pgTwoTwoEmbedding := by
  intro x y h
  induction x using Projectivization.ind with | h v hv =>
  induction y using Projectivization.ind with | h w hw =>
  simp only [pgTwoTwoEmbedding_mk] at h; subst h; rfl

/-- `PG_1(2, 2)` admits a strong embedding into `Fin 3 → ZMod 2` (`EA(2^3)`), showing that
`EA(q^n)`-additive embeddings of subspace designs need not be smooth. -/
theorem pg_two_two_isStrongEmbedding_ea8 :
    let _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    IsStrongEmbedding (Fin 3 → ZMod 2) 3 (pgBlocks (ZMod 2) (Fin 3 → ZMod 2) 1)
      pgTwoTwoEmbedding := by
  classical
  let _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  rw [isStrongEmbedding_iff]
  refine ⟨pgTwoTwoEmbedding_injective, fun β ↦ ⟨fun hβ ↦ ?_, fun ⟨hcard, hsum⟩ ↦ ?_⟩⟩
  · rcases mem_pgBlocks_iff.mp hβ with ⟨L, hdim, rfl⟩
    refine ⟨by rw [card_subspaceFinset, hdim, ZMod.card, qBinom_one_right, Finset.sum_range_succ,
        Finset.sum_range_one]; norm_num, ?_⟩
    have hbij : ∑ x ∈ subspaceFinset L, pgTwoTwoEmbedding x =
        ∑ u ∈ (Finset.univ : Finset L.submodule).erase 0, (u : Fin 3 → ZMod 2) := by
      refine Finset.sum_bij (fun x hx ↦ ⟨pgTwoTwoEmbedding x, by
        induction x using Projectivization.ind with | h v hv =>
        rw [mem_subspaceFinset_iff, ← Projectivization.Subspace.mem_submodule_iff L hv] at hx
        simpa using hx⟩)
        (fun x _ ↦ Finset.mem_erase.mpr
          ⟨fun h0 ↦ pgTwoTwoEmbedding_ne_zero x (congrArg Subtype.val h0), Finset.mem_univ _⟩)
        (fun _ _ _ _ heq ↦ pgTwoTwoEmbedding_injective (congrArg Subtype.val heq))
        (fun ⟨v, hv⟩ hm ↦ have hv0 : v ≠ 0 := fun h0 ↦ (Finset.mem_erase.mp hm).1 (Subtype.ext h0)
          ⟨Projectivization.mk (ZMod 2) v hv0, (mem_subspaceFinset_iff.trans
            (Projectivization.Subspace.mem_submodule_iff L hv0).symm).mpr hv, by simp⟩)
        (fun _ _ ↦ rfl)
    have htot : ∑ u : L.submodule, (u : Fin 3 → ZMod 2) = 0 := by
      let e : L.submodule ≃ₗ[ZMod 2] (Fin 2 → ZMod 2) :=
        LinearEquiv.ofFinrankEq L.submodule (Fin 2 → ZMod 2) (by simp [hdim])
      have hsum_L : ∑ u : L.submodule, u = 0 := e.injective (by
        rw [map_sum, map_zero, Fintype.sum_equiv e.toEquiv (fun x ↦ e x) (fun w ↦ w) fun _ ↦ rfl]
        decide)
      rw [← L.submodule.coe_subtype, ← map_sum L.submodule.subtype, hsum_L, map_zero]
    rw [hbij, ← Finset.add_sum_erase Finset.univ (fun u : L.submodule ↦ (u : Fin 3 → ZMod 2))
      (Finset.mem_univ 0)] at *
    simpa using htot
  · obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hcard
    have hneg : ∀ a : Fin 3 → ZMod 2, -a = a :=
      fun a ↦ funext fun i ↦ (by decide : ∀ t : ZMod 2, -t = t) (a i)
    have hzx : pgTwoTwoEmbedding z = pgTwoTwoEmbedding x + pgTwoTwoEmbedding y := by
      rw [Finset.sum_insert (by simp [hxy, hxz]), Finset.sum_pair hyz, ← add_assoc] at hsum
      have := add_eq_zero_iff_eq_neg.mp (add_comm _ (pgTwoTwoEmbedding z) ▸ hsum)
      rwa [hneg] at this
    let U : Submodule (ZMod 2) (Fin 3 → ZMod 2) :=
      Submodule.span (ZMod 2) {pgTwoTwoEmbedding x, pgTwoTwoEmbedding y}
    have hlin : LinearIndependent (ZMod 2) ![pgTwoTwoEmbedding x, pgTwoTwoEmbedding y] := by
      rw [Fintype.linearIndependent_iff]; intro c hc; rw [Fin.sum_univ_two] at hc
      rcases zmod2_eq_zero_or_one (c 0) with h0 | h0 <;>
        rcases zmod2_eq_zero_or_one (c 1) with h1 | h1 <;>
        simp only [h0, h1, zero_smul, one_smul, zero_add, add_zero] at hc
      · intro i; fin_cases i <;> simp [h0, h1]
      · exact absurd hc (pgTwoTwoEmbedding_ne_zero y)
      · exact absurd hc (pgTwoTwoEmbedding_ne_zero x)
      · exact absurd (pgTwoTwoEmbedding_injective (by rwa [add_eq_zero_iff_eq_neg, hneg] at hc))
          hxy
    have hU_dim : Module.finrank (ZMod 2) U = 2 := by
      rw [← show Submodule.span (ZMod 2) (Set.range ![pgTwoTwoEmbedding x, pgTwoTwoEmbedding y]) =
          U by congr 1; ext w; simp [or_comm], finrank_span_eq_card hlin, Fintype.card_fin]
    have hsub : ({x, y, z} : Finset (ℙ (ZMod 2) (Fin 3 → ZMod 2))) ⊆
        subspaceFinset U.projectivization := by
      have hmemU : ∀ p : ℙ (ZMod 2) (Fin 3 → ZMod 2),
          pgTwoTwoEmbedding p ∈ U → p ∈ subspaceFinset U.projectivization := fun p hp ↦ by
        induction p using Projectivization.ind with | h v hv =>
        rw [mem_subspaceFinset_iff, Submodule.mk_mem_projectivization_iff]; simpa using hp
      intro p hp; simp only [Finset.mem_insert, Finset.mem_singleton] at hp
      rcases hp with rfl | rfl | rfl
      · exact hmemU _ (Submodule.subset_span (Set.mem_insert _ _))
      · exact hmemU _ (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _)))
      · exact hmemU _ (hzx ▸ U.add_mem (Submodule.subset_span (Set.mem_insert _ _))
          (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
    have hUcard : (subspaceFinset U.projectivization).card = 3 := by
      rw [card_subspaceFinset, Projectivization.Subspace.submodule.apply_symm_apply, hU_dim,
        ZMod.card, qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
    rw [Finset.eq_of_subset_of_card_le hsub (by
      rw [hUcard, Finset.card_insert_of_notMem (by simp [hxy, hxz]), Finset.card_pair hyz])]
    exact mem_pgBlocks_iff.mpr ⟨U.projectivization, by
      rw [Projectivization.Subspace.submodule.apply_symm_apply, hU_dim], rfl⟩

/-- Corollary of `pg_two_two_isStrongEmbedding_ea8`: `PG_1(2, 2)` is strongly
`EA(2^3)`-additive. -/
theorem pg_two_two_isStronglyAdditiveUnder_ea8 :
    let _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
    IsStronglyAdditiveUnder (Fin 3 → ZMod 2) 3 (pgBlocks (ZMod 2) (Fin 3 → ZMod 2) 1) := by
  let _ : Fintype (ℙ (ZMod 2) (Fin 3 → ZMod 2)) := Fintype.ofFinite _
  rw [isStronglyAdditiveUnder_def]
  exact ⟨pgTwoTwoEmbedding, pg_two_two_isStrongEmbedding_ea8⟩

end PgTwoTwoStrong

section ExamplePgOneThreeThree

open Polynomial

/-- Primitive polynomial `X ^ 4 + X + 2` over `GF(3)`. -/
noncomputable def pg133Poly : (ZMod 3)[X] := X ^ 4 + X + 2

/-- Definitional unfolding of `pg133Poly`. -/
lemma pg133Poly_def : pg133Poly = (X ^ 4 + X + 2 : (ZMod 3)[X]) := by rfl

/-- `pg133Poly` is monic. -/
lemma pg133Poly_monic : pg133Poly.Monic := by rw [pg133Poly_def]; monicity!

/-- `pg133Poly` has degree `4`. -/
lemma pg133Poly_natDegree : pg133Poly.natDegree = 4 := by rw [pg133Poly_def]; compute_degree!

/-- `pg133Poly` is irreducible over `ZMod 3`. -/
theorem pg133Poly_irreducible : Irreducible pg133Poly := by
  have hne0 : pg133Poly ≠ 0 := pg133Poly_monic.ne_zero
  rw [Polynomial.irreducible_iff_lt_natDegree_lt hne0 (fun hu ↦ by
    have := Polynomial.natDegree_eq_zero_of_isUnit hu; rw [pg133Poly_natDegree] at this; omega)]
  intro q hq hqdeg ⟨r, hr⟩; rw [pg133Poly_natDegree] at hqdeg
  rcases Finset.mem_Ioc.mp hqdeg with ⟨hq0, hq2⟩
  rcases (by omega : q.natDegree = 1 ∨ q.natDegree = 2) with h1 | h2
  · have hqX : q = X + C (q.coeff 0) := by
      rw [q.as_sum_range_C_mul_X_pow, h1, Finset.sum_range_succ, Finset.sum_range_one]
      simp [h1 ▸ hq.coeff_natDegree, add_comm]
    let c := q.coeff 0
    have heval : pg133Poly.eval (-c) = 0 := by rw [hr, eval_mul, hqX]; simp [c]
    rw [pg133Poly_def] at heval; simp only [eval_add, eval_pow, eval_X, eval_ofNat] at heval
    exact (by decide : ∀ x : ZMod 3, (-x) ^ 4 + (-x) + 2 ≠ 0) c heval
  · have hr0 : r ≠ 0 := fun h0 ↦ hne0 (by rwa [h0, mul_zero] at hr)
    have hdeg_r : r.natDegree = 2 := by
      have := Polynomial.natDegree_mul hq.ne_zero hr0; rw [← hr, pg133Poly_natDegree, h2] at this
      omega
    have hr_monic : r.Monic := by
      have hlead := congrArg Polynomial.leadingCoeff hr
      rw [Polynomial.leadingCoeff_mul, hq.leadingCoeff, one_mul,
        pg133Poly_monic.leadingCoeff] at hlead
      exact hlead.symm
    have quad_form : ∀ (p : (ZMod 3)[X]), p.Monic → p.natDegree = 2 →
        p = X ^ 2 + C (p.coeff 1) * X + C (p.coeff 0) := fun p hp hpd ↦ by
      rw [p.as_sum_range_C_mul_X_pow, hpd, Finset.sum_range_succ, Finset.sum_range_succ,
        Finset.sum_range_one]
      simp [hpd ▸ hp.coeff_natDegree]; ring
    set a := q.coeff 1; set b := q.coeff 0; set c := r.coeff 1; set d := r.coeff 0
    have hpeq : X ^ 4 + X + C (2 : ZMod 3) = X ^ 4 + C (a + c) * X ^ 3 +
        C (d + a * c + b) * X ^ 2 + C (a * d + b * c) * X + C (b * d) := by
      have h2C : (2 : (ZMod 3)[X]) = C (2 : ZMod 3) := map_ofNat C 2
      rw [← h2C, ← pg133Poly_def, hr, quad_form q hq h2, quad_form r hr_monic hdeg_r]
      simp only [map_add, map_mul]; ring
    have hc := fun k : ℕ ↦ congrArg (fun p : (ZMod 3)[X] ↦ p.coeff k) hpeq
    have hc3 := hc 3; have hc2 := hc 2; have hc1 := hc 1; have hc0 := hc 0
    simp only [coeff_add, coeff_X_pow, coeff_C_mul_X_pow, coeff_C_mul_X, coeff_X,
      coeff_C] at hc3 hc2 hc1 hc0
    norm_num at hc3 hc2 hc1 hc0
    exact (by decide : ∀ a b c d : ZMod 3,
      ¬(a + c = 0 ∧ d + a * c + b = 0 ∧ a * d + b * c = 1 ∧ b * d = 2)) a b c d
      ⟨hc3.symm, hc2.symm, hc1.symm, hc0.symm⟩

/-- Field instance witness for `AdjoinRoot pg133Poly`. -/
instance instFactIrreduciblePg133Poly : Fact (Irreducible pg133Poly) := ⟨pg133Poly_irreducible⟩

/-- Finite-dimensionality witness for `AdjoinRoot pg133Poly` over `ZMod 3`. -/
instance instModuleFinitePg133 : Module.Finite (ZMod 3) (AdjoinRoot pg133Poly) :=
  pg133Poly_monic.finite_adjoinRoot

/-- Generator `g` (`AdjoinRoot.root pg133Poly`) of `GF(3^4)`. -/
noncomputable def pg133Gen : AdjoinRoot pg133Poly := AdjoinRoot.root pg133Poly

/-- Definitional unfolding of `pg133Gen`. -/
lemma pg133Gen_def : pg133Gen = AdjoinRoot.root pg133Poly := by rfl

private lemma pg133Gen_pow_four : pg133Gen ^ 4 = 2 * pg133Gen + 1 := by
  have h0 : AdjoinRoot.mk pg133Poly (X ^ 4 + X + 2) = 0 := AdjoinRoot.mk_self
  rw [map_add, map_add, map_pow, AdjoinRoot.mk_X, map_ofNat, ← pg133Gen_def] at h0
  have h3 : (3 : AdjoinRoot pg133Poly) = 0 := by
    rw [← map_ofNat (algebraMap (ZMod 3) (AdjoinRoot pg133Poly)) 3,
      (by decide : (3 : ZMod 3) = 0), map_zero]
  linear_combination h0 - h3 * pg133Gen - h3

private abbrev PgTuple3 := ZMod 3 × ZMod 3 × ZMod 3 × ZMod 3
private def pg133StepT (s : PgTuple3) : PgTuple3 := (s.2.1, s.2.2.1, s.2.2.2 + 2 * s.1, s.1)
private def pg133TupleToVec (s : PgTuple3) : Fin 4 → ZMod 3 := ![s.1, s.2.1, s.2.2.1, s.2.2.2]
private def pg133StepVec (v : Fin 4 → ZMod 3) : Fin 4 → ZMod 3 := ![v 1, v 2, v 3 + 2 * v 0, v 0]

private lemma pg133StepVec_iter (k : ℕ) :
    pg133StepVec^[k] ![0, 0, 0, 1] = pg133TupleToVec (pg133StepT^[k] (0, 0, 0, 1)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Function.iterate_succ_apply', Function.iterate_succ_apply', ih]
    ext i; fin_cases i <;> rfl

/-- Linear equivalence mapping `AdjoinRoot pg133Poly` to descending-power tuples
`(c₃, c₂, c₁, c₀) : Fin 4 → ZMod 3`. -/
noncomputable def pg133ToVec : AdjoinRoot pg133Poly ≃ₗ[ZMod 3] (Fin 4 → ZMod 3) :=
  ((AdjoinRoot.powerBasis' pg133Poly_monic).basis.reindex
    ((finCongr ((AdjoinRoot.powerBasis'_dim pg133Poly_monic).trans
      pg133Poly_natDegree)).trans Fin.revPerm)).equivFun

/-- Definitional unfolding of `pg133ToVec`. -/
lemma pg133ToVec_def :
    pg133ToVec =
      ((AdjoinRoot.powerBasis' pg133Poly_monic).basis.reindex
        ((finCongr ((AdjoinRoot.powerBasis'_dim pg133Poly_monic).trans
          pg133Poly_natDegree)).trans Fin.revPerm)).equivFun := by rfl

private lemma pg133ToVec_symm_apply (v : Fin 4 → ZMod 3) :
    pg133ToVec.symm v =
      v 0 • pg133Gen ^ 3 + v 1 • pg133Gen ^ 2 + v 2 • pg133Gen + v 3 • 1 := by
  rw [pg133ToVec_def, Module.Basis.equivFun_symm_apply, Fin.sum_univ_four]
  have hb : ∀ i : Fin 4,
      ((AdjoinRoot.powerBasis' pg133Poly_monic).basis.reindex
        ((finCongr ((AdjoinRoot.powerBasis'_dim pg133Poly_monic).trans
          pg133Poly_natDegree)).trans Fin.revPerm)) i = pg133Gen ^ (Fin.rev i).1 := fun i ↦ by
    rw [Module.Basis.reindex_apply, (AdjoinRoot.powerBasis' pg133Poly_monic).basis_eq_pow]; rfl
  simp [hb, Fin.rev]

private lemma pg133ToVec_one : pg133ToVec 1 = ![0, 0, 0, 1] := by
  apply pg133ToVec.symm.injective; rw [pg133ToVec.symm_apply_apply, pg133ToVec_symm_apply]; simp

private lemma pg133ToVec_mul_gen (x : AdjoinRoot pg133Poly) :
    pg133ToVec (pg133Gen * x) = pg133StepVec (pg133ToVec x) := by
  apply pg133ToVec.symm.injective
  rw [pg133ToVec.symm_apply_apply, pg133ToVec_symm_apply]
  conv_lhs => rw [← pg133ToVec.symm_apply_apply x, pg133ToVec_symm_apply]
  set v := pg133ToVec x
  rw [show pg133Gen * (v 0 • pg133Gen ^ 3 + v 1 • pg133Gen ^ 2 + v 2 • pg133Gen + v 3 • 1) =
      v 0 • pg133Gen ^ 4 + v 1 • pg133Gen ^ 3 + v 2 • pg133Gen ^ 2 + v 3 • pg133Gen by
      simp only [Algebra.smul_def, mul_add, mul_one]; ring,
    pg133Gen_pow_four]
  simp only [pg133StepVec, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    Algebra.smul_def, map_add, map_mul, map_ofNat]; ring

private lemma pg133ToVec_pow_gen (k : ℕ) :
    pg133ToVec (pg133Gen ^ k) = pg133TupleToVec (pg133StepT^[k] (0, 0, 0, 1)) := by
  rw [← pg133StepVec_iter]; induction k with
  | zero => simp [pg133ToVec_one]
  | succ k ih => rw [pow_succ', pg133ToVec_mul_gen, ih, Function.iterate_succ_apply']

private lemma pg133ToVec_two : pg133ToVec (2 : AdjoinRoot pg133Poly) = ![0, 0, 0, 2] := by
  rw [show (2 : AdjoinRoot pg133Poly) = (2 : ZMod 3) • (1 : AdjoinRoot pg133Poly) by
    rw [Algebra.smul_def, mul_one, map_ofNat], map_smul, pg133ToVec_one]; decide

/-- `pg133Gen` is nonzero. -/
theorem pg133Gen_ne_zero : pg133Gen ≠ 0 := fun h ↦ by
  have := congrArg pg133ToVec h
  rw [← pow_one pg133Gen, pg133ToVec_pow_gen, map_zero] at this; exact absurd this (by decide)

private lemma pg133Gen_pow_80 : pg133Gen ^ 80 = 1 := by
  apply pg133ToVec.injective; rw [pg133ToVec_pow_gen, pg133ToVec_one]
  rw [(by decide : pg133StepT^[80] (0, 0, 0, 1) = (0, 0, 0, 1))]; rfl

private lemma pg133Gen_pow_40 : pg133Gen ^ 40 = 2 := by
  apply pg133ToVec.injective; rw [pg133ToVec_pow_gen, pg133ToVec_two]
  rw [(by decide : pg133StepT^[40] (0, 0, 0, 1) = (0, 0, 0, 2))]; rfl

/-- The element `pg133Gen` is a primitive element of `GF(3^4)^*` (multiplicative order `80`). -/
theorem pg133Gen_orderOf : orderOf (Units.mk0 pg133Gen pg133Gen_ne_zero) = 80 := by
  let u := Units.mk0 pg133Gen pg133Gen_ne_zero
  have hdvd : orderOf u ∣ 80 := orderOf_dvd_iff_pow_eq_one.mpr (Units.ext pg133Gen_pow_80)
  by_contra hne
  rcases (by decide : ∀ d : ℕ, d < 80 → d ∣ 80 → d ∣ 40 ∨ d ∣ 16) (orderOf u)
      (lt_of_le_of_ne (Nat.le_of_dvd (by decide) hdvd) hne) hdvd with h40 | h16
  · have hv := congrArg (pg133ToVec ∘ Units.val) (orderOf_dvd_iff_pow_eq_one.mp h40)
    rw [Function.comp_apply, Function.comp_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
      Units.val_one, pg133Gen_pow_40, pg133ToVec_two, pg133ToVec_one] at hv
    exact absurd hv (by decide)
  · have hv := congrArg (pg133ToVec ∘ Units.val) (orderOf_dvd_iff_pow_eq_one.mp h16)
    rw [Function.comp_apply, Function.comp_apply, Units.val_pow_eq_pow_val, Units.val_mk0,
      Units.val_one, pg133ToVec_pow_gen, pg133ToVec_one] at hv
    exact absurd hv (by decide)

/-- Point parameterization `i ↦ [pg133Gen ^ i]` from `Fin 40` to
`ℙ (ZMod 3) (AdjoinRoot pg133Poly)`. -/
noncomputable def pg133Point (i : Fin 40) : ℙ (ZMod 3) (AdjoinRoot pg133Poly) :=
  Projectivization.mk (ZMod 3) (pg133Gen ^ i.1) (pow_ne_zero i.1 pg133Gen_ne_zero)

/-- Definitional unfolding of `pg133Point`. -/
lemma pg133Point_def (i : Fin 40) :
    pg133Point i =
      Projectivization.mk (ZMod 3) (pg133Gen ^ i.1) (pow_ne_zero i.1 pg133Gen_ne_zero) := by rfl

private lemma pg133Point_injective : Function.Injective pg133Point := by
  intro i j hij
  rw [pg133Point_def, pg133Point_def, Projectivization.mk_eq_mk_iff'] at hij
  rcases hij with ⟨a, ha⟩
  let u := Units.mk0 pg133Gen pg133Gen_ne_zero
  rcases (by decide : ∀ x : ZMod 3, x = 0 ∨ x = 1 ∨ x = 2) a with rfl | rfl | rfl
  · rw [zero_smul] at ha; exact absurd ha.symm (pow_ne_zero i.1 pg133Gen_ne_zero)
  · have hmod : j.1 ≡ i.1 [MOD 80] :=
      pg133Gen_orderOf ▸ pow_eq_pow_iff_modEq.mp (Units.ext (by simpa [u] using ha))
    exact (Fin.ext (by
      simpa [Nat.ModEq, Nat.mod_eq_of_lt (by omega : i.1 < 80),
        Nat.mod_eq_of_lt (by omega : j.1 < 80)] using hmod)).symm
  · have hmod : j.1 + 40 ≡ i.1 [MOD 80] :=
      pg133Gen_orderOf ▸ pow_eq_pow_iff_modEq.mp (Units.ext (by
        rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val, Units.val_mk0, pow_add, mul_comm]
        exact (show (2 : ZMod 3) • pg133Gen ^ j.1 = pg133Gen ^ 40 * pg133Gen ^ j.1 by
          rw [Algebra.smul_def, map_ofNat, pg133Gen_pow_40]).symm.trans ha))
    rw [Nat.ModEq, Nat.mod_eq_of_lt (by omega : j.1 + 40 < 80),
      Nat.mod_eq_of_lt (by omega : i.1 < 80)] at hmod; omega

/-- First base line `B₁ = {g^0, g^1, g^4, g^{13}}` of `PG_1(3, 3)`. -/
noncomputable def pg133BaseBlock₁ : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly)) := by
  classical exact ({0, 1, 4, 13} : Finset (Fin 40)).image pg133Point

/-- Definitional unfolding of `pg133BaseBlock₁`. -/
lemma pg133BaseBlock₁_def : pg133BaseBlock₁ =
    by classical exact ({0, 1, 4, 13} : Finset (Fin 40)).image pg133Point := by rfl

/-- Second base line `B₂ = {g^0, g^2, g^{17}, g^{24}}` of `PG_1(3, 3)`. -/
noncomputable def pg133BaseBlock₂ : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly)) := by
  classical exact ({0, 2, 17, 24} : Finset (Fin 40)).image pg133Point

/-- Definitional unfolding of `pg133BaseBlock₂`. -/
lemma pg133BaseBlock₂_def : pg133BaseBlock₂ =
    by classical exact ({0, 2, 17, 24} : Finset (Fin 40)).image pg133Point := by rfl

/-- Third base line `B₃ = {g^0, g^5, g^{26}, g^{34}}` of `PG_1(3, 3)`. -/
noncomputable def pg133BaseBlock₃ : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly)) := by
  classical exact ({0, 5, 26, 34} : Finset (Fin 40)).image pg133Point

/-- Definitional unfolding of `pg133BaseBlock₃`. -/
lemma pg133BaseBlock₃_def : pg133BaseBlock₃ =
    by classical exact ({0, 5, 26, 34} : Finset (Fin 40)).image pg133Point := by rfl

/-- Fourth base line `B₄ = {g^0, g^{10}, g^{20}, g^{30}}` of `PG_1(3, 3)`. -/
noncomputable def pg133BaseBlock₄ : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly)) := by
  classical exact ({0, 10, 20, 30} : Finset (Fin 40)).image pg133Point

/-- Definitional unfolding of `pg133BaseBlock₄`. -/
lemma pg133BaseBlock₄_def : pg133BaseBlock₄ =
    by classical exact ({0, 10, 20, 30} : Finset (Fin 40)).image pg133Point := by rfl

private abbrev mod40 (j : ℕ) : Fin 40 := ⟨j % 40, Nat.mod_lt j (by decide)⟩

/-- Multiplication action of `pg133Gen ^ j` on `ℙ (ZMod 3) (AdjoinRoot pg133Poly)`. -/
noncomputable def pg133MulPoint (j : ℕ) :
    ℙ (ZMod 3) (AdjoinRoot pg133Poly) → ℙ (ZMod 3) (AdjoinRoot pg133Poly) :=
  Projectivization.map (LinearMap.mulLeft (ZMod 3) (pg133Gen ^ j))
    (show Function.Injective (LinearMap.mulLeft (ZMod 3) (pg133Gen ^ j)) from
      mul_right_injective₀ (pow_ne_zero j pg133Gen_ne_zero))

/-- Definitional unfolding of `pg133MulPoint`. -/
lemma pg133MulPoint_def (j : ℕ) :
    pg133MulPoint j = Projectivization.map (LinearMap.mulLeft (ZMod 3) (pg133Gen ^ j))
      (show Function.Injective (LinearMap.mulLeft (ZMod 3) (pg133Gen ^ j)) from
        mul_right_injective₀ (pow_ne_zero j pg133Gen_ne_zero)) := by rfl

/-- Characterization of `pg133MulPoint` on `Projectivization.mk`. -/
@[simp]
lemma pg133MulPoint_mk (j : ℕ) (x : AdjoinRoot pg133Poly) (hx : x ≠ 0) :
    pg133MulPoint j (Projectivization.mk (ZMod 3) x hx) =
      Projectivization.mk (ZMod 3) (pg133Gen ^ j * x)
        (mul_ne_zero (pow_ne_zero j pg133Gen_ne_zero) hx) := by
  rw [pg133MulPoint_def, Projectivization.map_mk]; rfl

private lemma pg133MulPoint_point (j : ℕ) (i : Fin 40) :
    pg133MulPoint j (pg133Point i) = pg133Point (i + mod40 j) := by
  rw [pg133Point_def, pg133Point_def, pg133MulPoint_mk, Projectivization.mk_eq_mk_iff']
  have hmod : (i + mod40 j).1 = (i.1 + j) % 40 := by simp [mod40, Fin.val_add, Nat.add_mod_mod]
  obtain ⟨k, hk⟩ : ∃ k : ℕ, j + i.1 = 40 * k + (i + mod40 j).1 :=
    ⟨(j + i.1) / 40, by rw [hmod, add_comm j i.1, Nat.div_add_mod]⟩
  refine ⟨(2 : ZMod 3) ^ k, ?_⟩
  rw [Algebra.smul_def, map_pow, map_ofNat, ← pg133Gen_pow_40, ← pow_mul, ← pow_add, ← hk,
    pow_add]

private lemma pg133BaseBlock_mem_iff (s : Finset (Fin 40))
    {b : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly))}
    (hb : b = by classical exact s.image pg133Point) :
    ∀ z, z ∈ b ↔ ∃ i ∈ s, pg133Point i = z := fun _ ↦ by rw [hb]; simp [eq_comm]

private lemma pg133BaseBlock_mem_pgBlocks
    (blk : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly))) (S : Finset (Fin 40)) (hS4 : S.card = 4)
    (hb : ∀ z, z ∈ blk ↔ ∃ c ∈ S, pg133Point c = z) (a b : Fin 40) (hab : a ≠ b)
    (hspan : ∀ c ∈ S, ∃ s t : ZMod 3,
      pg133TupleToVec (pg133StepT^[c.1] (0, 0, 0, 1)) =
        s • pg133TupleToVec (pg133StepT^[a.1] (0, 0, 0, 1)) +
          t • pg133TupleToVec (pg133StepT^[b.1] (0, 0, 0, 1))) :
    blk ∈ pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1 := by
  classical
  let U := Submodule.span (ZMod 3) {pg133Gen ^ a.1, pg133Gen ^ b.1}
  have hlin : LinearIndependent (ZMod 3) ![pg133Gen ^ a.1, pg133Gen ^ b.1] := by
    rw [Fintype.linearIndependent_iff]; intro f hf; rw [Fin.sum_univ_two] at hf
    have hf0 : f 0 = 0 := by
      by_contra hs; refine hab (pg133Point_injective ?_)
      rw [pg133Point_def, pg133Point_def, Projectivization.mk_eq_mk_iff']
      have h1 := congrArg ((f 0)⁻¹ • ·) hf
      rw [smul_add, smul_smul, smul_smul, inv_mul_cancel₀ hs, one_smul, smul_zero,
        add_eq_zero_iff_eq_neg, ← neg_smul] at h1
      exact ⟨-(f 0)⁻¹ * f 1, by simpa [mul_assoc] using h1.symm⟩
    have hf1 : f 1 = 0 := by
      rw [hf0, zero_smul, zero_add] at hf
      exact (smul_eq_zero.mp hf).resolve_right (pow_ne_zero _ pg133Gen_ne_zero)
    intro i; fin_cases i <;> simp [hf0, hf1]
  have hU_dim : Module.finrank (ZMod 3) U = 2 := by
    rw [← show Submodule.span (ZMod 3) (Set.range ![pg133Gen ^ a.1, pg133Gen ^ b.1]) = U by
        congr 1; ext w; simp [or_comm], finrank_span_eq_card hlin, Fintype.card_fin]
  have hsub : blk ⊆ subspaceFinset U.projectivization := fun z hz ↦ by
    rcases (hb z).mp hz with ⟨c, hc, rfl⟩; rcases hspan c hc with ⟨s, t, hst⟩
    rw [mem_subspaceFinset_iff, pg133Point_def, Submodule.mk_mem_projectivization_iff,
      show pg133Gen ^ c.1 = s • pg133Gen ^ a.1 + t • pg133Gen ^ b.1 from
        pg133ToVec.injective (by simp only [pg133ToVec_pow_gen, map_add, map_smul, hst])]
    exact U.add_mem (U.smul_mem s (Submodule.subset_span (Set.mem_insert _ _)))
      (U.smul_mem t (Submodule.subset_span (Set.mem_insert_of_mem _ (Set.mem_singleton _))))
  have hcard : (subspaceFinset U.projectivization).card = 4 := by
    rw [card_subspaceFinset, Projectivization.Subspace.submodule.apply_symm_apply, hU_dim,
      ZMod.card, qBinom_one_right, Finset.sum_range_succ, Finset.sum_range_one]; norm_num
  rw [Finset.eq_of_subset_of_card_le hsub (by
    rw [hcard, show blk = S.image pg133Point by ext z; simp [hb],
      Finset.card_image_of_injective _ pg133Point_injective, hS4])]
  exact mem_pgBlocks_iff.mpr ⟨U.projectivization, by
    rw [Projectivization.Subspace.submodule.apply_symm_apply, hU_dim], rfl⟩

private def diffSet40 (s : Finset (Fin 40)) : Finset (Fin 40) :=
  ((s ×ˢ s).filter (fun p ↦ p.1 ≠ p.2)).image (fun p ↦ p.1 - p.2)

private lemma diffSet40_shift (s : Finset (Fin 40)) (j : Fin 40) :
    diffSet40 (s.image (· + j)) = diffSet40 s := by
  ext d; simp only [diffSet40, Finset.mem_image, Finset.mem_filter, Finset.mem_product]
  exact ⟨fun ⟨⟨_, _⟩, ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, hne⟩, h⟩ ↦
      ⟨(a, b), ⟨⟨ha, hb⟩, fun e ↦ hne (congrArg (· + j) e)⟩,
        h ▸ (add_sub_add_right_eq_sub a b j).symm⟩,
    fun ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hne⟩, h⟩ ↦
      ⟨(a + j, b + j), ⟨⟨⟨a, ha, rfl⟩, ⟨b, hb, rfl⟩⟩, fun e ↦ hne (add_right_cancel e)⟩,
        h ▸ add_sub_add_right_eq_sub a b j⟩⟩

private lemma orbit_disjoint_witness {n₁ n₂ : ℕ} (a b : Finset (Fin 40)) (d : Fin 40)
    (hda : d ∈ diffSet40 a) (hdb : d ∉ diffSet40 b) :
    Disjoint ((Finset.range n₁).image (fun j ↦ a.image (· + mod40 j)))
      ((Finset.range n₂).image (fun j ↦ b.image (· + mod40 j))) := by
  rw [Finset.disjoint_left]; rintro u hu₁ hu₂
  rcases Finset.mem_image.mp hu₁ with ⟨j₁, -, rfl⟩
  rcases Finset.mem_image.mp hu₂ with ⟨j₂, -, hju⟩
  have heq := congrArg diffSet40 hju; rw [diffSet40_shift, diffSet40_shift] at heq
  exact hdb (heq ▸ hda)

private lemma orbit_card_40 {s : Finset (Fin 40)}
    (hst : ∀ d : Fin 40, d ≠ 0 → ∃ x ∈ s, x + d ∉ s) :
    ((Finset.range 40).image (fun j ↦ s.image (· + mod40 j))).card = 40 := by
  conv_rhs => rw [← Finset.card_range 40]
  refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
  rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
  let d : Fin 40 := mod40 (j₁ + (40 - j₂))
  have hd : d = 0 := by
    by_contra hne; obtain ⟨x, hx, hnot⟩ := hst d hne
    rcases Finset.mem_image.mp (heq ▸ Finset.mem_image_of_mem _ hx) with ⟨y, hy, hyx⟩
    have h40 : mod40 j₂ + d = mod40 j₁ := by ext; simp [d, mod40, Fin.val_add]; omega
    exact hnot ((by rw [← add_sub_cancel_right y (mod40 j₂), hyx, ← h40]; abel : y = x + d) ▸ hy)
  have hval := congrArg Fin.val hd; simp only [d, Fin.val_zero] at hval; omega

/-- The `pg133MulPoint` orbits of `pg133BaseBlock₁`–`pg133BaseBlock₄` equal all `130` lines of
`PG_1(3, 3)` (`pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1`). -/
theorem pgBlocks_pg133_eq_orbits :
    pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1 =
      (by
        classical
        exact ((Finset.range 40).image fun j ↦ pg133BaseBlock₁.image (pg133MulPoint j)) ∪
          ((Finset.range 40).image fun j ↦ pg133BaseBlock₂.image (pg133MulPoint j)) ∪
          ((Finset.range 40).image fun j ↦ pg133BaseBlock₃.image (pg133MulPoint j)) ∪
          ((Finset.range 10).image fun j ↦ pg133BaseBlock₄.image (pg133MulPoint j))) := by
  classical
  let s₁ : Finset (Fin 40) := {0, 1, 4, 13}; let s₂ : Finset (Fin 40) := {0, 2, 17, 24}
  let s₃ : Finset (Fin 40) := {0, 5, 26, 34}; let s₄ : Finset (Fin 40) := {0, 10, 20, 30}
  have hb₁ := pg133BaseBlock_mem_iff s₁ pg133BaseBlock₁_def
  have hb₂ := pg133BaseBlock_mem_iff s₂ pg133BaseBlock₂_def
  have hb₃ := pg133BaseBlock_mem_iff s₃ pg133BaseBlock₃_def
  have hb₄ := pg133BaseBlock_mem_iff s₄ pg133BaseBlock₄_def
  have hm₁ := pg133BaseBlock_mem_pgBlocks pg133BaseBlock₁ s₁ (by decide) hb₁ 0 1 (by decide)
    (by decide)
  have hm₂ := pg133BaseBlock_mem_pgBlocks pg133BaseBlock₂ s₂ (by decide) hb₂ 0 2 (by decide)
    (by decide)
  have hm₃ := pg133BaseBlock_mem_pgBlocks pg133BaseBlock₃ s₃ (by decide) hb₃ 0 5 (by decide)
    (by decide)
  have hm₄ := pg133BaseBlock_mem_pgBlocks pg133BaseBlock₄ s₄ (by decide) hb₄ 0 10 (by decide)
    (by decide)
  have hmul_pres : ∀ {β : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly))} (j : ℕ),
      β ∈ pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1 →
      β.image (pg133MulPoint j) ∈ pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1 := by
    intro β j hβ; rcases mem_pgBlocks_iff.mp hβ with ⟨L, hdim, rfl⟩
    let φ := LinearMap.mulLeft (ZMod 3) (pg133Gen ^ j)
    have hinj : Function.Injective φ := mul_right_injective₀ (pow_ne_zero j pg133Gen_ne_zero)
    let _ : Finite (AdjoinRoot pg133Poly) := Module.finite_of_finite (ZMod 3)
    let _ : Fintype (AdjoinRoot pg133Poly) := Fintype.ofFinite _
    let e := LinearEquiv.ofBijective φ
      ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hinj, rfl⟩)
    let L' := Projectivization.Subspace.map φ hinj L
    rw [show (subspaceFinset L).image (pg133MulPoint j) = subspaceFinset L' by
      ext z; rw [Finset.mem_image, mem_subspaceFinset_iff, Projectivization.Subspace.mem_map_iff]
      simp [pg133MulPoint_def, mem_subspaceFinset_iff, φ]]
    exact mem_pgBlocks_iff.mpr ⟨L', by
      rw [Projectivization.Subspace.submodule_map,
        show Submodule.map φ L.submodule = Submodule.map e.toLinearMap L.submodule from rfl,
        e.finrank_map_eq, hdim], rfl⟩
  let rhs := ((Finset.range 40).image fun j ↦ pg133BaseBlock₁.image (pg133MulPoint j)) ∪
    ((Finset.range 40).image fun j ↦ pg133BaseBlock₂.image (pg133MulPoint j)) ∪
    ((Finset.range 40).image fun j ↦ pg133BaseBlock₃.image (pg133MulPoint j)) ∪
    ((Finset.range 10).image fun j ↦ pg133BaseBlock₄.image (pg133MulPoint j))
  have hrhs_sub : rhs ⊆ pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1 := fun β hβ ↦ by
    simp only [rhs, Finset.mem_union, Finset.mem_image, Finset.mem_range] at hβ
    rcases hβ with (((⟨j, -, rfl⟩ | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) | ⟨j, -, rfl⟩) <;>
      exact hmul_pres _ (by assumption)
  have hcard130 : rhs.card = 130 := by
    let o₁ := (Finset.range 40).image (fun j ↦ s₁.image (· + mod40 j))
    let o₂ := (Finset.range 40).image (fun j ↦ s₂.image (· + mod40 j))
    let o₃ := (Finset.range 40).image (fun j ↦ s₃.image (· + mod40 j))
    let o₄ := (Finset.range 10).image (fun j ↦ s₄.image (· + mod40 j))
    have himg : ∀ (n : ℕ) (s : Finset (Fin 40)) (b : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly))),
        (∀ z, z ∈ b ↔ ∃ i ∈ s, pg133Point i = z) →
        (Finset.range n).image (fun j ↦ b.image (pg133MulPoint j)) =
          ((Finset.range n).image (fun j ↦ s.image (· + mod40 j))).image
            (Finset.image pg133Point) := fun n s b hb ↦ by
      rw [Finset.image_image]; refine Finset.image_congr fun j _ ↦ ?_
      rw [show b = s.image pg133Point by ext z; simp [hb], Finset.image_image]
      dsimp only [Function.comp_apply]; rw [Finset.image_image]
      exact Finset.image_congr fun i _ ↦ pg133MulPoint_point j i
    rw [show rhs = (o₁ ∪ o₂ ∪ o₃ ∪ o₄).image (Finset.image pg133Point) by
        simp only [rhs, o₁, o₂, o₃, o₄, Finset.image_union, himg 40 s₁ pg133BaseBlock₁ hb₁,
          himg 40 s₂ pg133BaseBlock₂ hb₂, himg 40 s₃ pg133BaseBlock₃ hb₃,
          himg 10 s₄ pg133BaseBlock₄ hb₄],
      Finset.card_image_of_injective _ (Finset.image_injective pg133Point_injective)]
    have ho4_card : o₄.card = 10 := by
      rw [← Finset.card_range 10]
      refine Finset.card_image_of_injOn fun j₁ hj₁ j₂ hj₂ heq ↦ ?_
      rw [Finset.coe_range, Set.mem_Iio] at hj₁ hj₂
      have h0 : mod40 j₁ ∈ s₄.image (· + mod40 j₂) :=
        heq ▸ Finset.mem_image.mpr ⟨0, by decide, zero_add _⟩
      rcases Finset.mem_image.mp h0 with ⟨x, hx, hxj⟩
      simp only [s₄, Finset.mem_insert, Finset.mem_singleton] at hx
      have hval := congrArg Fin.val hxj; simp only [Fin.val_add, mod40] at hval
      rcases hx with rfl | rfl | rfl | rfl <;> omega
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨Finset.disjoint_union_left.mpr ⟨orbit_disjoint_witness s₁ s₄ 1 (by decide) (by decide),
          orbit_disjoint_witness s₂ s₄ 2 (by decide) (by decide)⟩,
          orbit_disjoint_witness s₃ s₄ 5 (by decide) (by decide)⟩),
      Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr
        ⟨orbit_disjoint_witness s₁ s₃ 1 (by decide) (by decide),
          orbit_disjoint_witness s₂ s₃ 2 (by decide) (by decide)⟩),
      Finset.card_union_of_disjoint (orbit_disjoint_witness s₁ s₂ 1 (by decide) (by decide)),
      orbit_card_40 (by decide), orbit_card_40 (by decide), orbit_card_40 (by decide), ho4_card]
  have hpg_card : (pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1).card = 130 := by
    rw [card_pgBlocks, show Module.finrank (ZMod 3) (AdjoinRoot pg133Poly) = 4 by
      rw [Module.finrank_eq_card_basis (AdjoinRoot.powerBasis' pg133Poly_monic).basis,
        Fintype.card_fin, AdjoinRoot.powerBasis'_dim, pg133Poly_natDegree], ZMod.card]; decide
  exact (Finset.eq_of_subset_of_card_le hrhs_sub (hpg_card.trans hcard130.symm).le).symm

/-- Additive embedding `f([x]) = x^2` on `ℙ (ZMod 3) (AdjoinRoot pg133Poly)`. -/
noncomputable def pg133FieldEmbed :
    ℙ (ZMod 3) (AdjoinRoot pg133Poly) → AdjoinRoot pg133Poly :=
  projPowEmbed (ZMod 3) (AdjoinRoot pg133Poly)

/-- Characterization of `pg133FieldEmbed` on `Projectivization.mk`. -/
@[simp]
lemma pg133FieldEmbed_mk (x : AdjoinRoot pg133Poly) (hx : x ≠ 0) :
    pg133FieldEmbed (Projectivization.mk (ZMod 3) x hx) = x ^ 2 := by
  rw [pg133FieldEmbed, projPowEmbed_mk, ZMod.card]

/-- Additive embedding `f([x]) = toVec (x^2)` of `ℙ (ZMod 3) (AdjoinRoot pg133Poly)` into
`Fin 4 → ZMod 3`. -/
noncomputable def pg133VecEmbed : ℙ (ZMod 3) (AdjoinRoot pg133Poly) → (Fin 4 → ZMod 3) :=
  pg133ToVec ∘ pg133FieldEmbed

/-- Definitional unfolding of `pg133VecEmbed`. -/
lemma pg133VecEmbed_def : pg133VecEmbed = pg133ToVec ∘ pg133FieldEmbed := by rfl

private lemma pg133_image_eq (b : Finset (ℙ (ZMod 3) (AdjoinRoot pg133Poly)))
    (s : Finset (Fin 40)) (hb : ∀ z, z ∈ b ↔ ∃ i ∈ s, pg133Point i = z) :
    b.image pg133VecEmbed =
      s.image (fun i ↦ pg133TupleToVec (pg133StepT^[2 * i.1] (0, 0, 0, 1))) := by
  have hpt : ∀ i : Fin 40, pg133VecEmbed (pg133Point i) =
      pg133TupleToVec (pg133StepT^[2 * i.1] (0, 0, 0, 1)) := fun i ↦ by
    rw [pg133VecEmbed_def, Function.comp_apply, pg133Point_def, pg133FieldEmbed_mk,
      ← pow_mul, mul_comm i.1 2, pg133ToVec_pow_gen]
  ext v; simp only [Finset.mem_image]
  exact ⟨fun ⟨z, hz, hv⟩ ↦ let ⟨i, hi, hz'⟩ := (hb z).mp hz
      ⟨i, hi, by rw [← hv, ← hz', hpt i]⟩,
    fun ⟨i, hi, hv⟩ ↦ ⟨pg133Point i, (hb _).mpr ⟨i, hi, rfl⟩, by rw [← hv, hpt i]⟩⟩

/-- Explicit additive representation of `PG_1(3, 3)` via
`AdjoinRoot (X ^ 4 + X + 2 : (ZMod 3)[X])`, verifying the embedding property and the four
explicit zero-sum image blocks `f(B₁), f(B₂), f(B₃), f(B₄)`. -/
theorem example_pg_one_three_three :
    IsEmbedding (AdjoinRoot pg133Poly) (pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1)
        pg133FieldEmbed ∧
      IsEmbedding (Fin 4 → ZMod 3) (pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1)
        pg133VecEmbed ∧
      pg133BaseBlock₁.image pg133VecEmbed =
        {![0, 0, 0, 1], ![0, 1, 0, 0], ![0, 1, 1, 1], ![0, 1, 2, 1]} ∧
      pg133BaseBlock₂.image pg133VecEmbed =
        {![0, 0, 0, 1], ![0, 0, 2, 1], ![0, 1, 2, 2], ![0, 2, 2, 2]} ∧
      pg133BaseBlock₃.image pg133VecEmbed =
        {![0, 0, 0, 1], ![1, 1, 2, 1], ![1, 0, 0, 2], ![1, 2, 1, 2]} ∧
      pg133BaseBlock₄.image pg133VecEmbed =
        {![0, 0, 0, 1], ![2, 2, 1, 0], ![0, 0, 0, 2], ![1, 1, 2, 0]} := by
  classical
  have hfield : IsEmbedding (AdjoinRoot pg133Poly)
      (pgBlocks (ZMod 3) (AdjoinRoot pg133Poly) 1) pg133FieldEmbed := by
    rw [isEmbedding_iff]
    refine ⟨by simpa [pg133FieldEmbed] using
        projPowEmbed_injective (ZMod 3) (AdjoinRoot pg133Poly),
      fun β hβ ↦ ?_⟩
    rcases mem_pgBlocks_iff.mp hβ with ⟨L, hdim, rfl⟩
    let _ : Finite (AdjoinRoot pg133Poly) := Module.finite_of_finite (ZMod 3)
    have _ : CharP (AdjoinRoot pg133Poly) 3 :=
      charP_of_injective_algebraMap (algebraMap (ZMod 3) (AdjoinRoot pg133Poly)).injective 3
    exact sum_projPowEmbed_subspace (ZMod 3) (AdjoinRoot pg133Poly) (by simp) L (by omega)
  refine ⟨hfield, by rw [pg133VecEmbed_def]; exact hfield.comp_addEquiv pg133ToVec.toAddEquiv,
    ?_, ?_, ?_, ?_⟩
  · rw [pg133_image_eq pg133BaseBlock₁ {0, 1, 4, 13}
      (pg133BaseBlock_mem_iff _ pg133BaseBlock₁_def)]; decide
  · rw [pg133_image_eq pg133BaseBlock₂ {0, 2, 17, 24}
      (pg133BaseBlock_mem_iff _ pg133BaseBlock₂_def)]; decide
  · rw [pg133_image_eq pg133BaseBlock₃ {0, 5, 26, 34}
      (pg133BaseBlock_mem_iff _ pg133BaseBlock₃_def)]; decide
  · rw [pg133_image_eq pg133BaseBlock₄ {0, 10, 20, 30}
      (pg133BaseBlock_mem_iff _ pg133BaseBlock₄_def)]; decide

end ExamplePgOneThreeThree

end

end Papers.arxiv_2307_08134
