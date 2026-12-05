module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hang Cai, Houshan Fu, Suijie Wang,
   "One-element Extensions of Hyperplane Arrangements", arXiv:2308.09885,
   https://arxiv.org/abs/2308.09885. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_09885.StratumBaseChange

import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.FieldTheory.Finite.GaloisField

/-!
# Convolution Formula for One-Element Extensions

Formalization of Theorem 2.3 of Hang Cai, Houshan Fu, and
Suijie Wang, *"One-element Extensions of Hyperplane Arrangements"* (`arXiv:2308.09885`), building
on `StratumBaseChange`:

- `convolution_formula_finiteField` (Theorem 2.3 (a)): for any essential arrangement `A` over a
  finite field `F`,
  `∑ X : AffineFlat (inducedAdjointArr A), χ(Ã / X, t) * χ(X, t) = t^d * (t - 1) * χ(A, t)`.
- `convolution_formula_rational` (Theorem 2.3 (b)): the same convolution identity holds for any
  essential rational hyperplane arrangement `A` in `ℝ^d`, proved via prime reduction
  (`modPrimeArr`) and the finite-field convolution formula.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2308_09885

open scoped Finset
open HyperplaneArrangement Module Polynomial

/-! ### Theorem 2.3: Convolution formula -/

section Theorem23

private lemma not_hasAmbientHyperplane_arrRestrict {K W κ : Type*} [Field K]
    [AddCommGroup W] [Module K W] [Fintype κ]
    (C : κ → (W →ₗ[K] K) × K) (Z : AffineFlat C) :
    ¬ hasAmbientHyperplane (arrRestrict C Z) := by
  rw [hasAmbientHyperplane_def]; rintro ⟨k, hk⟩; apply k.2; intro x hxZ
  obtain ⟨v, rfl⟩ := (mem_affineFlat_set_iff_add_dirSubspace Z).mp hxZ
  rw [← mem_affineHyperplaneSet_arrRestrict, hk]; simp

private lemma charPolyExt_arrRestrict_eq_of_orderIso {F₁ V₁ ι₁ F₂ V₂ ι₂ : Type*}
    [Field F₁] [AddCommGroup V₁] [Module F₁ V₁] [Module.Finite F₁ V₁] [Fintype ι₁]
    [Field F₂] [AddCommGroup V₂] [Module F₂ V₂] [Module.Finite F₂ V₂] [Fintype ι₂]
    {A : ι₁ → (V₁ →ₗ[F₁] F₁) × F₁} {B : ι₂ → (V₂ →ₗ[F₂] F₂) × F₂}
    (hdim : finrank F₁ V₁ = finrank F₂ V₂)
    (e : AffineFlat A ≃o AffineFlat B) (X : AffineFlat A)
    [Fintype {i : ι₁ // ¬ X.set ⊆ affineHyperplaneSet (A i)}]
    [Fintype {i : ι₂ // ¬ (e X).set ⊆ affineHyperplaneSet (B i)}] :
    charPolyExt (arrRestrict A X) = charPolyExt (arrRestrict B (e X)) := by
  classical
  rw [charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict A X),
    charPolyExt_of_not_hasAmbientHyperplane (not_hasAmbientHyperplane_arrRestrict B (e X)),
    charPolyAffine_def, charPolyAffine_def]
  let eIci : Set.Ici X ≃o Set.Ici (e X) :=
    { toFun := fun Y ↦ ⟨e Y.1, e.map_rel_iff.mpr Y.2⟩
      invFun := fun Z ↦ ⟨e.symm Z.1, e.map_rel_iff.mp ((e.apply_symm_apply Z.1).symm ▸ Z.2)⟩
      left_inv := fun Y ↦ Subtype.ext (e.symm_apply_apply Y.1)
      right_inv := fun Z ↦ Subtype.ext (e.apply_symm_apply Z.1)
      map_rel_iff' := e.map_rel_iff }
  let eX : AffineFlat (arrRestrict A X) ≃o AffineFlat (arrRestrict B (e X)) :=
    (affineFlatRestrictOrderIso A X).trans (eIci.trans (affineFlatRestrictOrderIso B (e X)).symm)
  refine Fintype.sum_equiv eX.toEquiv _ _ fun Y ↦ ?_
  have hmu := affineMobius_congr_orderIso eX ⊥ Y; rw [map_bot eX] at hmu
  have hdimX : finrank F₁ ↥(dirSubspace X) = finrank F₂ ↥(dirSubspace (e X)) := by
    rw [finrank_dirSubspace_eq_dim, finrank_dirSubspace_eq_dim]
    exact (affineFlatDim_orderIso_eq hdim e X).symm
  dsimp only [OrderIso.coe_toEquiv]
  rw [hmu, affineFlatDim_orderIso_eq hdimX eX Y]

private lemma convolution_eval_finiteField {E : Type*} [Field E] [Fintype E] {d m : ℕ}
    (B : Fin m → ((Fin d → E) →ₗ[E] E) × E) (hB : IsEssentialArr B)
    [∀ Y : AffineFlat (inducedAdjointArr B),
      Fintype {i : zeroFlats B ⊕ oneFlats B //
        ¬ Y.set ⊆ affineHyperplaneSet (inducedAdjointArr B i)}] :
    (∑ Y : AffineFlat (inducedAdjointArr B),
        charPolyExt (arrRestrict (inducedAdjointArr B) Y) * stratumCharPoly B Y).eval
      (Fintype.card E : ℤ) =
    (Polynomial.X ^ d * (Polynomial.X - 1) * charPolyExt B).eval (Fintype.card E : ℤ) := by
  classical
  let q : ℤ := Fintype.card E
  let Ω : Finset (((Fin d → E) × E) × (Fin d → E)) :=
    Finset.univ.filter fun p ↦ p.2 ∈ arrComplement (extendArr B p.1.1 p.1.2)
  have hcard_comp : ∀ {κ : Type} [Fintype κ] (C : κ → ((Fin d → E) →ₗ[E] E) × E),
      ((Finset.univ.filter fun x : Fin d → E ↦ x ∈ arrComplement C).card : ℤ) =
        (charPolyExt C).eval q := by
    intro κ _ C
    rw [charPolyExt_eval_card_eq_card_complement C, Nat.card_eq_fintype_card,
      Fintype.card_subtype]
  have hway1 : (Ω.card : ℤ) =
      ∑ Y : AffineFlat (inducedAdjointArr B),
        (charPolyExt (arrRestrict (inducedAdjointArr B) Y)).eval q *
          (stratumCharPoly B Y).eval q := by
    have hsum1 : Ω.card = ∑ u : (Fin d → E) × E,
        (Finset.univ.filter fun x : Fin d → E ↦
          x ∈ arrComplement (extendArr B u.1 u.2)).card := by
      simp only [Ω, Finset.card_filter, Fintype.sum_prod_type]
    have hsum1_z : (Ω.card : ℤ) =
        ∑ u : (Fin d → E) × E, (charPolyExt (extendArr B u.1 u.2)).eval q := by
      rw [hsum1, Nat.cast_sum]; exact Finset.sum_congr rfl fun u _ ↦ hcard_comp _
    let eSnoc : (Fin d → E) × E ≃ (Fin (d + 1) → E) :=
      { toFun := fun u ↦ Fin.snoc u.1 u.2
        invFun := fun w ↦ (Fin.init w, w (Fin.last d))
        left_inv := fun ⟨α, a⟩ ↦ by simp only [Fin.init_snoc, Fin.snoc_last]
        right_inv := fun w ↦ Fin.snoc_init_self w }
    rw [hsum1_z, Fintype.sum_equiv eSnoc
      (fun u ↦ (charPolyExt (extendArr B u.1 u.2)).eval q)
      (fun w ↦ (charPolyExt (extendArr B (Fin.init w) (w (Fin.last d)))).eval q)
      (fun ⟨α, a⟩ ↦ by simp [eSnoc])]
    have hpart : ∀ g : (Fin (d + 1) → E) → ℤ,
        ∑ w : Fin (d + 1) → E, g w =
          ∑ Y : AffineFlat (inducedAdjointArr B),
            ∑ w ∈ Finset.univ.filter (fun w ↦ w ∈ arrStratum (inducedAdjointArr B) Y), g w := by
      intro g; rw [← Finset.sum_biUnion]
      · congr 1; ext w
        simp only [Finset.mem_univ, Finset.mem_biUnion, Finset.mem_filter, true_and]
        exact ⟨fun _ ↦ ⟨stratumFlat (inducedAdjointArr B) w, mem_arrStratum_self _ w⟩,
          fun _ ↦ trivial⟩
      · intro Y₁ _ Y₂ _ hne
        exact Finset.disjoint_left.mpr fun w hw₁ hw₂ ↦ Set.disjoint_left.mp
          (pairwiseDisjoint_arrStratum (inducedAdjointArr B)
            (Set.mem_univ Y₁) (Set.mem_univ Y₂) hne)
          (Finset.mem_filter.mp hw₁).2 (Finset.mem_filter.mp hw₂).2
    rw [hpart]; refine Finset.sum_congr rfl fun Y _ ↦ ?_
    have hconst : ∑ w ∈ Finset.univ.filter (fun w ↦ w ∈ arrStratum (inducedAdjointArr B) Y),
        (charPolyExt (extendArr B (Fin.init w) (w (Fin.last d)))).eval q =
        ∑ _w ∈ Finset.univ.filter (fun w ↦ w ∈ arrStratum (inducedAdjointArr B) Y),
          (stratumCharPoly B Y).eval q := by
      refine Finset.sum_congr rfl fun w hw ↦ ?_
      have hwY : Fin.snoc (Fin.init w) (w (Fin.last d)) ∈ arrStratum (inducedAdjointArr B) Y := by
        rw [Fin.snoc_init_self]; exact (Finset.mem_filter.mp hw).2
      rw [stratumCharPoly_eq_charPolyExt_extendArr hB hwY]
    rw [hconst, Finset.sum_const, nsmul_eq_mul]; congr 1
    rw [charPolyExt_eval_card_eq_card_complement,
      ← Nat.card_congr (arrStratumEquivComplementRestrict (inducedAdjointArr B) Y),
      Nat.card_eq_fintype_card, Fintype.card_subtype]
  have hway2 : (Ω.card : ℤ) = q ^ d * (q - 1) * (charPolyExt B).eval q := by
    have hsum2 : Ω.card = ∑ x : Fin d → E,
        (Finset.univ.filter fun u : (Fin d → E) × E ↦
          x ∈ arrComplement (extendArr B u.1 u.2)).card := by
      simp only [Ω, Finset.card_filter]; conv_lhs => rw [Fintype.sum_prod_type]
      exact Finset.sum_comm
    have hfib : ∀ x : Fin d → E,
        ((Finset.univ.filter fun u : (Fin d → E) × E ↦
          x ∈ arrComplement (extendArr B u.1 u.2)).card : ℤ) =
        if x ∈ arrComplement B then q ^ d * (q - 1) else 0 := by
      intro x
      have hmem_iff : ∀ u : (Fin d → E) × E,
          x ∈ arrComplement (extendArr B u.1 u.2) ↔
            x ∈ arrComplement B ∧ ∑ j : Fin d, u.1 j * x j ≠ u.2 := by
        rintro ⟨α, a⟩; simp only [mem_arrComplement_iff]
        refine ⟨fun h ↦ ⟨fun j ↦ by simpa using h j.castSucc, ?_⟩, fun ⟨h1, h2⟩ i ↦ ?_⟩
        · have hl := h (Fin.last m); rwa [extendArr_last, mem_affineHyperplaneSet_hypPair] at hl
        · refine Fin.lastCases ?_ ?_ i
          · rw [extendArr_last, mem_affineHyperplaneSet_hypPair]; exact h2
          · intro j; rw [extendArr_castSucc]; exact h1 j
      split_ifs with hx
      · let bad : Finset ((Fin d → E) × E) :=
          Finset.univ.image fun α : Fin d → E ↦ (α, ∑ j : Fin d, α j * x j)
        have hbad_card : bad.card = Fintype.card E ^ d := by
          rw [Finset.card_image_of_injective _ fun α₁ α₂ h ↦ congrArg Prod.fst h,
            Finset.card_univ, Fintype.card_fun, Fintype.card_fin]
        have hfilt_eq : (Finset.univ.filter fun u : (Fin d → E) × E ↦
            x ∈ arrComplement (extendArr B u.1 u.2)) = Finset.univ \ bad := by
          ext ⟨α, a⟩; simp [hmem_iff, hx, bad]
        rw [hfilt_eq, Finset.card_sdiff, Finset.inter_eq_left.mpr (Finset.subset_univ _),
          Finset.card_univ, Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hbad_card]
        have hle : Fintype.card E ^ d ≤ Fintype.card E ^ d * Fintype.card E :=
          Nat.le_mul_of_pos_right _ Fintype.card_pos
        rw [Nat.cast_sub hle]; push_cast [q]; ring
      · have hemp : (Finset.univ.filter fun u : (Fin d → E) × E ↦
            x ∈ arrComplement (extendArr B u.1 u.2)) = ∅ := by
          rw [Finset.eq_empty_iff_forall_notMem]; intro u hu
          exact hx ((hmem_iff u).mp (Finset.mem_filter.mp hu).2).1
        rw [hemp]; simp
    rw [hsum2, Nat.cast_sum]
    simp_rw [hfib, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul,
      mul_comm _ (q ^ d * (q - 1))]
    congr 1; exact hcard_comp B
  have h_lhs : Polynomial.eval₂ (RingHom.id ℤ) q
      (∑ Y : AffineFlat (inducedAdjointArr B),
        charPolyExt (arrRestrict (inducedAdjointArr B) Y) * stratumCharPoly B Y) =
      ∑ Y : AffineFlat (inducedAdjointArr B),
        (charPolyExt (arrRestrict (inducedAdjointArr B) Y)).eval q *
          (stratumCharPoly B Y).eval q := by
    rw [Polynomial.eval₂_finsetSum]
    exact Finset.sum_congr rfl fun Y _ ↦ by simp
  change Polynomial.eval₂ (RingHom.id ℤ) q _ = _
  rw [h_lhs, ← hway1]
  simp [hway2, q]

/-- **Theorem 2.3 (a) (`\label{Convolution-Formula}`, finite-field case)**: for any essential
hyperplane arrangement `A` over a finite field `F`,
`∑ X : AffineFlat (inducedAdjointArr A), χ(Ã / X, t) * χ(X, t) = t^d * (t - 1) * χ(A, t)`. -/
theorem convolution_formula_finiteField {F : Type*} [Field F] [Finite F] {d m : ℕ}
    (A : Fin m → ((Fin d → F) →ₗ[F] F) × F) (hA : IsEssentialArr A)
    [∀ X : AffineFlat (inducedAdjointArr A),
      Fintype {i : zeroFlats A ⊕ oneFlats A //
        ¬ X.set ⊆ affineHyperplaneSet (inducedAdjointArr A i)}] :
    ∑ X : AffineFlat (inducedAdjointArr A),
        charPolyExt (arrRestrict (inducedAdjointArr A) X) * stratumCharPoly A X =
      Polynomial.X ^ d * (Polynomial.X - 1) * charPolyExt A := by
  classical
  let _ : Fintype F := Fintype.ofFinite F
  let LHS := ∑ X : AffineFlat (inducedAdjointArr A),
    charPolyExt (arrRestrict (inducedAdjointArr A) X) * stratumCharPoly A X
  let RHS := Polynomial.X ^ d * (Polynomial.X - 1) * charPolyExt A
  refine Polynomial.eq_of_infinite_eval_eq LHS RHS ?_
  let p := ringChar F
  have hp : Fact (Nat.Prime p) := ⟨CharP.prime_ringChar (R := F)⟩
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  let r := finrank (ZMod p) F
  have hr : 0 < r := finrank_pos
  let N₀ := Fintype.card (zeroFlats A ⊕ oneFlats A) + 1
  let f : ℕ → ℤ := fun k ↦ ((p ^ ((k + N₀) * r) : ℕ) : ℤ)
  have hf_inj : Function.Injective f := by
    intro a b hab
    have hnat : p ^ ((a + N₀) * r) = p ^ ((b + N₀) * r) := Int.ofNat.inj hab
    have hmul := Nat.pow_right_injective hp.out.one_lt hnat
    have heq := Nat.eq_of_mul_eq_mul_right hr hmul
    omega
  refine (Set.infinite_range_of_injective hf_inj).mono ?_
  rintro _ ⟨k, rfl⟩
  dsimp only [Set.mem_ofPred_eq]
  let n := (k + N₀) * r
  have hn : n ≠ 0 := Nat.mul_ne_zero (by omega) (by omega)
  let _ : Fintype (GaloisField p n) := Fintype.ofFinite _
  have hfrE : finrank (ZMod p) (GaloisField p n) = n := GaloisField.finrank p hn
  have hdvd : finrank (ZMod p) F ∣ finrank (ZMod p) (GaloisField p n) := by
    rw [hfrE]; exact dvd_mul_left r (k + N₀)
  let φ : F →+* GaloisField p n := (FiniteField.nonempty_algHom_of_finrank_dvd
    (F := ZMod p) (K := F) (L := GaloisField p n) hdvd).some.toRingHom
  let B := mapRingHomArr φ A
  have hB : IsEssentialArr B := isEssentialArr_mapRingHomArr φ hA
  have hcardE : (Fintype.card (GaloisField p n) : ℤ) = f k := by
    dsimp only [f, n]; rw [← Nat.card_eq_fintype_card, GaloisField.card p ((k + N₀) * r) hn]
  let e_adj : AffineFlat (inducedAdjointArr A) ≃o AffineFlat (inducedAdjointArr B) :=
    (affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A)).trans (adjBaseChangeIso φ A)
  have hcard_lt : Fintype.card (zeroFlats A ⊕ oneFlats A) < Fintype.card (GaloisField p n) := by
    rw [← Nat.card_eq_fintype_card (α := GaloisField p n), GaloisField.card p n hn]
    calc Fintype.card (zeroFlats A ⊕ oneFlats A) < k + N₀ := by omega
      _ = (k + N₀) * 1 := (mul_one _).symm
      _ ≤ n := Nat.mul_le_mul_left _ hr
      _ < 2 ^ n := Nat.lt_two_pow_self
      _ ≤ p ^ n := Nat.pow_le_pow_left hp.out.two_le n
  have hpoly_eq : LHS =
      ∑ Y : AffineFlat (inducedAdjointArr B),
        charPolyExt (arrRestrict (inducedAdjointArr B) Y) * stratumCharPoly B Y := by
    refine Fintype.sum_equiv e_adj.toEquiv _ _ fun X ↦ ?_
    dsimp only [OrderIso.coe_toEquiv]
    congr 1
    · exact charPolyExt_arrRestrict_eq_of_orderIso (by simp) e_adj X
    · obtain ⟨u, hu⟩ := nonempty_arrStratum_of_card_lt (mapRingHomArr φ (inducedAdjointArr A))
        (affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A) X) hcard_lt
      have hu' : Fin.snoc (Fin.init u) (u (Fin.last d)) ∈
          arrStratum (mapRingHomArr φ (inducedAdjointArr A))
            (affineFlatOrderIso_mapRingHomArr φ (inducedAdjointArr A) X) := by
        rw [Fin.snoc_init_self]; exact hu
      have hu'' : Fin.snoc (Fin.init u) (u (Fin.last d)) ∈
          arrStratum (inducedAdjointArr B) (e_adj X) :=
        mem_arrStratum_adjBaseChangeIso φ A _ hu'
      rw [stratumCharPoly_eq_charPolyExt_mapRingHomArr φ hA hu',
        stratumCharPoly_eq_charPolyExt_extendArr hB hu'']
  rw [hpoly_eq, ← hcardE, convolution_eval_finiteField B hB]
  simp [RHS, B, charPolyExt_mapRingHomArr φ A]

private lemma abs_int_poly_tail_lt {r : ℕ} (c : Fin r → ℤ) {C : ℤ} (hCpos : 0 < C)
    (hC : ∀ s : Fin r, |c s| < C) :
    |∑ j : Fin r, c j * C ^ (j : ℕ)| < C ^ r := by
  induction r with
  | zero => simp
  | succ r' ihr' =>
    rw [Fin.sum_univ_castSucc]
    have h1 : |∑ j : Fin r', c j.castSucc * C ^ (j : ℕ)| < C ^ r' :=
      ihr' (fun j ↦ c j.castSucc) (fun j ↦ hC j.castSucc)
    have h2 : |c (Fin.last r') * C ^ r'| ≤ (C - 1) * C ^ r' := by
      rw [abs_mul, abs_of_pos (pow_pos hCpos r')]
      have hle : |c (Fin.last r')| ≤ C - 1 := by have := hC (Fin.last r'); omega
      exact mul_le_mul_of_nonneg_right hle (pow_nonneg hCpos.le r')
    calc |∑ j : Fin r', c j.castSucc * C ^ (j : ℕ) + c (Fin.last r') * C ^ r'|
        ≤ |∑ j : Fin r', c j.castSucc * C ^ (j : ℕ)| +
            |c (Fin.last r') * C ^ r'| := abs_add_le _ _
      _ < C ^ r' + (C - 1) * C ^ r' := by linarith
      _ = C ^ (r' + 1) := by ring

private lemma int_poly_eval_ne_zero {r : ℕ} (c : Fin r → ℤ) (hc : ∃ s : Fin r, c s ≠ 0)
    (C : ℤ) (hC : ∀ s : Fin r, |c s| < C) :
    ∑ s : Fin r, c s * C ^ (s : ℕ) ≠ 0 := by
  induction r with
  | zero => obtain ⟨s, _⟩ := hc; exact Fin.elim0 s
  | succ r ih =>
    rw [Fin.sum_univ_castSucc]
    by_cases hlast : c (Fin.last r) = 0
    · simp only [hlast, zero_mul, add_zero]
      obtain ⟨s, hs⟩ := hc
      refine ih (fun j ↦ c j.castSucc) ⟨⟨s.1, Nat.lt_of_le_of_ne (Nat.lt_succ_iff.mp s.2)
        (fun h ↦ hs (by convert hlast using 2; exact Fin.ext h))⟩, hs⟩ (fun j ↦ hC j.castSucc)
    · have hCpos : 0 < C := lt_of_le_of_lt (abs_nonneg _) (hC (Fin.last r))
      have htail : |∑ j : Fin r, c j.castSucc * C ^ (j : ℕ)| < C ^ r :=
        abs_int_poly_tail_lt (fun j ↦ c j.castSucc) hCpos (fun j ↦ hC j.castSucc)
      have hlead : C ^ r ≤ |c (Fin.last r) * C ^ r| := by
        rw [abs_mul, abs_of_pos (pow_pos hCpos r)]
        have hge : 1 ≤ |c (Fin.last r)| := Int.one_le_abs hlast
        nlinarith [pow_pos hCpos r]
      intro h0; simp only [Fin.val_castSucc, Fin.val_last] at h0
      have heq : |∑ j : Fin r, c j.castSucc * C ^ (j : ℕ)| = |c (Fin.last r) * C ^ r| := by
        have hsub : ∑ j : Fin r, c j.castSucc * C ^ (j : ℕ) = -(c (Fin.last r) * C ^ r) := by
          linarith
        rw [hsub, abs_neg]
      linarith

private lemma exists_int_mem_arrStratum_rat {d m : ℕ} (B : Fin m → (Fin d → ℤ) × ℤ)
    (X : AffineFlat (inducedAdjointArr (intHypArr ℝ B))) :
    ∃ w : Fin (d + 1) → ℤ,
      (fun t : Fin (d + 1) ↦ (w t : ℝ)) ∈ arrStratum (inducedAdjointArr (intHypArr ℝ B)) X := by
  classical
  let A := intHypArr ℝ B
  let Badj := inducedAdjointRat B
  let S : Finset (zeroFlats A ⊕ oneFlats A) :=
    Finset.univ.filter fun k ↦ X.set ⊆ affineHyperplaneSet (intHypArr ℝ Badj k)
  let J : Finset (zeroFlats A ⊕ oneFlats A) := Finset.univ \ S
  let M : Matrix S (Fin (d + 1)) ℤ := fun k t ↦ (Badj k.1).1 t
  have hker_eq : (LinearMap.ker (M.map (Int.cast : ℤ → ℝ)).mulVecLin : Set (Fin (d + 1) → ℝ)) =
      X.set := by
    obtain ⟨_, S₀, _, hSX₀⟩ := mem_affineFlatFinset_iff.mp X.2
    have hSX₀' : (⋂ k ∈ S₀, affineHyperplaneSet (intHypArr ℝ Badj k)) = X.set := by
      dsimp only [Badj]; simp_rw [affineHyperplaneSet_intHypArr_inducedAdjointRat B]; exact hSX₀
    have hS₀_sub : S₀ ⊆ S := fun k hk ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ k, by
      rw [← hSX₀']; exact Set.iInter₂_subset k hk⟩
    ext y; simp only [SetLike.mem_coe, LinearMap.mem_ker, funext_iff, Pi.zero_apply,
      Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Subtype.forall, M]
    refine ⟨fun hall ↦ ?_, fun hy k hk ↦ ?_⟩
    · rw [← hSX₀']; refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
      rw [intHypArr_apply, mem_affineHyperplaneSet_hypPair]
      have h0 : (Badj k).2 = 0 := by rcases k with v | L <;> rfl
      rw [h0, Int.cast_zero]; exact hall k (hS₀_sub hk)
    · have hk_sub : X.set ⊆ affineHyperplaneSet (intHypArr ℝ Badj k) :=
        (Finset.mem_filter.mp hk).2
      have hmem := mem_affineHyperplaneSet_iff.mp (hk_sub hy)
      rw [intHypArr_apply, hypPair_def, dotForm_apply] at hmem
      have h0 : (Badj k).2 = 0 := by rcases k with v | L <;> rfl
      simp only [h0, Int.cast_zero] at *; exact hmem
  obtain ⟨u, hsp, hu_ker⟩ := exists_int_ker_basis M
  let r := Fintype.card (Fin (d + 1)) - (M.map (Int.cast : ℤ → ℝ)).rank
  have hex_s : ∀ k ∈ J, ∃ s : Fin r, ∑ t : Fin (d + 1), (Badj k).1 t * u s t ≠ 0 := by
    intro k hk
    have hnot : ¬ X.set ⊆ affineHyperplaneSet (intHypArr ℝ Badj k) := by
      rw [Finset.mem_sdiff, Finset.mem_filter] at hk; exact fun h ↦ hk.2 ⟨Finset.mem_univ k, h⟩
    by_contra hall; push Not at hall
    apply hnot; intro y hy
    rw [← hker_eq, ← hsp] at hy
    rw [intHypArr_apply, mem_affineHyperplaneSet_hypPair]
    have h0 : (Badj k).2 = 0 := by rcases k with v | L <;> rfl
    rw [h0, Int.cast_zero]
    induction hy using Submodule.span_induction with
    | mem _ h => obtain ⟨s, rfl⟩ := h
                 simpa using congrArg (Int.cast : ℤ → ℝ) (hall s)
    | zero => simp
    | add a b _ _ iha ihb => simp [mul_add, Finset.sum_add_distrib, iha, ihb]
    | smul c a _ iha => simp [mul_left_comm, ← Finset.mul_sum, iha]
  let C : ℤ := 1 + ∑ k ∈ J, ∑ s : Fin r, |∑ t : Fin (d + 1), (Badj k).1 t * u s t|
  let w : Fin (d + 1) → ℤ := fun t ↦ ∑ s : Fin r, C ^ (s : ℕ) * u s t
  refine ⟨w, mem_arrStratum_iff.mpr ⟨?_, ?_⟩⟩
  · rw [← hker_eq]; ext ⟨k, hk⟩
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Pi.zero_apply, M, w,
      Int.cast_sum, Int.cast_mul, Int.cast_pow]
    have hsum : ∑ t : Fin (d + 1), ((Badj k).1 t : ℝ) *
          ∑ s : Fin r, (C : ℝ) ^ (s : ℕ) * (u s t : ℝ) =
        ∑ s : Fin r, (C : ℝ) ^ (s : ℕ) * ∑ t : Fin (d + 1), ((Badj k).1 t : ℝ) * (u s t : ℝ) := by
      simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ ↦ Finset.sum_congr rfl fun t _ ↦ by ring
    exact hsum.trans (Finset.sum_eq_zero fun s _ ↦ by
      have h0 := congrArg (Int.cast : ℤ → ℝ) (congrFun (hu_ker s) ⟨k, hk⟩)
      simp only [Matrix.mulVec, dotProduct, Pi.zero_apply, Int.cast_zero, M] at h0
      push_cast at h0; rw [h0, mul_zero])
  · intro k hnot
    have hkJ : k ∈ J := Finset.mem_sdiff.mpr ⟨Finset.mem_univ k, fun hS ↦
      hnot (affineHyperplaneSet_intHypArr_inducedAdjointRat B k ▸ (Finset.mem_filter.mp hS).2)⟩
    have hne_z : ∑ t : Fin (d + 1), (Badj k).1 t * w t ≠ 0 := by
      have hrew : ∑ t : Fin (d + 1), (Badj k).1 t * w t =
          ∑ s : Fin r, (∑ t : Fin (d + 1), (Badj k).1 t * u s t) * C ^ (s : ℕ) := by
        simp only [w, Finset.mul_sum]; rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun s _ ↦ ?_
        rw [Finset.sum_mul]; exact Finset.sum_congr rfl fun t _ ↦ by ring
      rw [hrew]; refine int_poly_eval_ne_zero _ (hex_s k hkJ) C fun s ↦ ?_
      have hle1 : |∑ t : Fin (d + 1), (Badj k).1 t * u s t| ≤
          ∑ s' : Fin r, |∑ t : Fin (d + 1), (Badj k).1 t * u s' t| :=
        Finset.single_le_sum (f := fun s' : Fin r ↦ |∑ t : Fin (d + 1), (Badj k).1 t * u s' t|)
          (fun _ _ ↦ abs_nonneg _) (Finset.mem_univ s)
      have hle2 : ∑ s' : Fin r, |∑ t : Fin (d + 1), (Badj k).1 t * u s' t| ≤
          ∑ k' ∈ J, ∑ s' : Fin r, |∑ t : Fin (d + 1), (Badj k').1 t * u s' t| :=
        Finset.single_le_sum
          (f := fun k' ↦ ∑ s' : Fin r, |∑ t : Fin (d + 1), (Badj k').1 t * u s' t|)
          (fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) hkJ
      dsimp only [C]; omega
    rw [← affineHyperplaneSet_intHypArr_inducedAdjointRat B k,
      intHypArr_apply, mem_affineHyperplaneSet_hypPair]
    have h0 : (Badj k).2 = 0 := by rcases k with v | L <;> rfl
    rw [h0, Int.cast_zero]; exact_mod_cast hne_z

private lemma convolution_formula_rational_aux {d m : ℕ}
    (A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hA : IsEssentialArr A)
    (hA_rat : IsRationalArr A) (hA_amb : ¬ hasAmbientHyperplane A)
    [∀ X : AffineFlat (inducedAdjointArr A),
      Fintype {i : zeroFlats A ⊕ oneFlats A //
        ¬ X.set ⊆ affineHyperplaneSet (inducedAdjointArr A i)}] :
    ∑ X : AffineFlat (inducedAdjointArr A),
        charPolyExt (arrRestrict (inducedAdjointArr A) X) * stratumCharPoly A X =
      Polynomial.X ^ d * (Polynomial.X - 1) * charPolyExt A := by
  classical
  obtain ⟨B, rfl⟩ := hA_rat
  let AR := intHypArr ℝ B
  let Badj := inducedAdjointRat B
  let M : Matrix (Fin m) (Fin d) ℤ := Matrix.of fun i j ↦ (B i).1 j
  choose w hw using fun X : AffineFlat (inducedAdjointArr AR) ↦ exists_int_mem_arrStratum_rat B X
  choose N_cong hN_cong using fun X : AffineFlat (inducedAdjointArr AR) ↦
    exists_nat_bound_modPrime_congr B (Fin.init (w X)) ((w X) (Fin.last d))
  obtain ⟨N_ess, hN_ess⟩ := exists_nat_bound_rank_map_intCast_eq M
  choose N₁ hN₁ using fun S : Finset (Fin m) ↦
    exists_nat_bound_rank_map_intCast_eq (Matrix.of fun (i : S) (j : Fin d) ↦ (B i.1).1 j)
  choose N₂ hN₂ using fun S : Finset (Fin m) ↦ exists_nat_bound_rank_map_intCast_eq
    (Matrix.of fun (i : S) (k : Fin (d + 1)) ↦ (Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k)
  let N_rk : ℕ := max N_ess (Finset.univ.sup fun S : Finset (Fin m) ↦ max (N₁ S) (N₂ S))
  let N_amb : ℕ := max
    (Finset.univ.sup fun i : Fin m ↦
      max ((B i).2.natAbs) (Finset.univ.sup fun j : Fin d ↦ ((B i).1 j).natAbs))
    (Finset.univ.sup fun X : AffineFlat (inducedAdjointArr AR) ↦
      Finset.univ.sup fun t : Fin (d + 1) ↦ (w X t).natAbs)
  let N_wit : ℕ := Finset.univ.sup fun k : zeroFlats AR ⊕ oneFlats AR ↦
    Finset.univ.sup fun t : Fin (d + 1) ↦ ((Badj k).1 t).natAbs
  let N_str : ℕ := Finset.univ.sup fun X : AffineFlat (inducedAdjointArr AR) ↦
    Finset.univ.sup fun k : zeroFlats AR ⊕ oneFlats AR ↦
      (∑ t : Fin (d + 1), (Badj k).1 t * w X t).natAbs
  choose N_adj_rk hN_adj_rk using fun T : Finset (zeroFlats AR ⊕ oneFlats AR) ↦
    exists_nat_bound_rank_map_intCast_eq
      (Matrix.of fun (i : T) (t : Fin (d + 1)) ↦ (Badj i.1).1 t)
  let N := max (max N_rk (Finset.univ.sup N_adj_rk))
    (max (max N_amb N_wit) (max N_str (Finset.univ.sup N_cong)))
  have hN_rk_le : N_rk ≤ N := le_trans (le_max_left _ _) (le_max_left _ _)
  have hN_amb_le : N_amb ≤ N :=
    le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) (le_max_right _ _)
  obtain ⟨p, hp_gt, hp_prime⟩ := Nat.exists_infinite_primes (N + 1)
  have _ : Fact (Nat.Prime p) := ⟨hp_prime⟩
  have hNp : N < p := by omega
  let Ap := modPrimeArr B p
  have h_not_dvd : ∀ z : ℤ, z.natAbs ≤ N → z ≠ 0 → (z : ZMod p) ≠ 0 := by
    intro z hle hne hz
    have hdvd := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hple := Nat.le_of_dvd (Int.natAbs_pos.mpr hne) (Int.ofNat_dvd_left.mp hdvd)
    omega
  have hAp_ess : IsEssentialArr Ap := by
    rw [isEssentialArr_def] at hA ⊢
    have hrkR : (M.map (Int.cast : ℤ → ℝ)).rank = d := by
      have hcol : (M.transpose.map (Int.cast : ℤ → ℝ)).col = normalVec AR := by
        ext i j; simp [Matrix.col, M, AR, normalVec_intHypArr]
      rw [← Matrix.rank_transpose, ← Matrix.transpose_map, Matrix.rank, Matrix.range_mulVecLin,
        hcol, hA, finrank_top, finrank_pi, Fintype.card_fin]
    have hrkp := hN_ess p (lt_of_le_of_lt (le_trans (le_max_left _ _) hN_rk_le) hNp)
    rw [hrkR] at hrkp
    have hcol : (M.transpose.map (Int.cast : ℤ → ZMod p)).col = normalVec Ap := by
      ext i j; simp [Matrix.col, Ap, modPrimeArr_apply, normalVec_apply_eq, M, hypPair_def,
        dotForm_apply, Pi.single_apply]
    rw [← Matrix.rank_transpose, ← Matrix.transpose_map, Matrix.rank, Matrix.range_mulVecLin,
      hcol] at hrkp
    exact Submodule.eq_top_of_finrank_eq (by simpa using hrkp)
  have hB_le : ∀ (i : Fin m) (j : Fin d), ((B i).1 j).natAbs ≤ N := fun i j ↦
    le_trans (le_trans (le_trans
      (Finset.le_sup (f := fun j : Fin d ↦ ((B i).1 j).natAbs) (Finset.mem_univ j))
      (le_max_right _ _))
      (Finset.le_sup (f := fun i : Fin m ↦ max ((B i).2.natAbs)
        (Finset.univ.sup fun j : Fin d ↦ ((B i).1 j).natAbs)) (Finset.mem_univ i)))
      (le_trans (le_max_left _ _) hN_amb_le)
  have hAp_amb : ¬ hasAmbientHyperplane Ap := by
    rw [hasAmbientHyperplane_def]; rintro ⟨i, hi⟩; apply hA_amb
    refine (hasAmbientHyperplane_def AR).mpr ⟨i, ?_⟩
    have hBi : B i = 0 := by
      refine Prod.ext (funext fun j ↦ ?_) ?_
      · by_cases h0j : (B i).1 j = 0
        · exact h0j
        · exfalso
          have hj := LinearMap.congr_fun (congrArg Prod.fst hi) (Pi.single j 1)
          dsimp only [Ap] at hj; rw [modPrimeArr_apply, hypPair_def] at hj
          simp only [dotForm_apply, Pi.single_apply, mul_ite, mul_one, mul_zero,
            Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, Prod.fst_zero,
            LinearMap.zero_apply] at hj
          exact h_not_dvd _ (hB_le i j) h0j hj
      · by_cases h0b : (B i).2 = 0
        · exact h0b
        · exfalso
          have hb := congrArg Prod.snd hi
          dsimp only [Ap] at hb; rw [modPrimeArr_apply, hypPair_def] at hb
          have hle : (B i).2.natAbs ≤ N := le_trans (le_trans (le_max_left _ _)
            (Finset.le_sup (f := fun i : Fin m ↦ max ((B i).2.natAbs)
              (Finset.univ.sup fun j : Fin d ↦ ((B i).1 j).natAbs)) (Finset.mem_univ i)))
            (le_trans (le_max_left _ _) hN_amb_le)
          exact h_not_dvd _ hle h0b hb
    dsimp only [AR]; rw [intHypArr_apply, hBi, hypPair_def]; simp; rfl
  have h_nz_iff : ∀ i : Fin m, (AR i).1 ≠ 0 ↔ (Ap i).1 ≠ 0 := by
    intro i; dsimp only [AR, Ap]
    rw [intHypArr_apply, modPrimeArr_apply, hypPair_def, hypPair_def]
    simp only [ne_eq, dotForm_eq_zero_iff]
    refine ⟨fun h h0 ↦ h (funext fun j ↦ ?_),
      fun h h0 ↦ h (by ext j; simp [(Int.cast_eq_zero (α := ℝ)).mp (congrFun h0 j)])⟩
    by_cases h0j : (B i).1 j = 0
    · simp [h0j]
    · exact absurd (by simpa using congrFun h0 j) (h_not_dvd _ (hB_le i j) h0j)
  have h_coeff_rk : ∀ S : Finset (Fin m), (coeffMat AR S).rank = (coeffMat Ap S).rank := by
    intro S
    have hlt : N₁ S < p := lt_of_le_of_lt (le_trans (le_max_left _ _)
      (le_trans (Finset.le_sup (f := fun T : Finset (Fin m) ↦ max (N₁ T) (N₂ T))
        (Finset.mem_univ S)) (le_trans (le_max_right _ _) hN_rk_le))) hNp
    have hm1 : coeffMat AR S =
        (Matrix.of fun (i : S) (j : Fin d) ↦ (B i.1).1 j).map (Int.cast : ℤ → ℝ) := by
      ext i j; simp [coeffMat_apply, AR, normalVec_intHypArr]
    have hm2 : coeffMat Ap S =
        (Matrix.of fun (i : S) (j : Fin d) ↦ (B i.1).1 j).map (Int.cast : ℤ → ZMod p) := by
      ext i j; simp [coeffMat_apply, Ap, modPrimeArr_apply, normalVec_apply_eq, hypPair_def,
        dotForm_apply, Pi.single_apply]
    rw [hm1, hm2]; exact (hN₁ S p hlt).symm
  have h_aug_rk : ∀ S : Finset (Fin m), (augMat AR S).rank = (augMat Ap S).rank := by
    intro S
    have hlt : N₂ S < p := lt_of_le_of_lt (le_trans (le_max_right _ _)
      (le_trans (Finset.le_sup (f := fun T : Finset (Fin m) ↦ max (N₁ T) (N₂ T))
        (Finset.mem_univ S)) (le_trans (le_max_right _ _) hN_rk_le))) hNp
    have hm1 : augMat AR S =
        (Matrix.of fun (i : S) (k : Fin (d + 1)) ↦
          (Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k).map (Int.cast : ℤ → ℝ) := by
      ext i k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [augMat_apply, AR, intHypArr_apply, hypPair_def]
      · simp [augMat_apply, AR, normalVec_intHypArr]
    have hm2 : augMat Ap S =
        (Matrix.of fun (i : S) (k : Fin (d + 1)) ↦
          (Fin.snoc (B i.1).1 (B i.1).2 : Fin (d + 1) → ℤ) k).map (Int.cast : ℤ → ZMod p) := by
      ext i k; refine Fin.lastCases ?_ (fun j ↦ ?_) k
      · simp [augMat_apply, Ap, modPrimeArr_apply, hypPair_def]
      · simp [augMat_apply, Ap, modPrimeArr_apply, normalVec_apply_eq, hypPair_def,
          dotForm_apply, Pi.single_apply]
    rw [hm1, hm2]; exact (hN₂ S p hlt).symm
  let e₁ : AffineFlat AR ≃o AffineFlat Ap :=
    affineFlatOrderIsoOfRankEq AR Ap h_nz_iff h_coeff_rk h_aug_rk
  have hcharA : charPolyExt AR = charPolyExt Ap := by
    rw [charPolyExt_of_not_hasAmbientHyperplane hA_amb,
      charPolyExt_of_not_hasAmbientHyperplane hAp_amb]
    exact charPolyAffine_eq_of_orderIso e₁
  have h_aug_lin : ∀ {F : Type} [Field F] {n : ℕ} {κ : Type} [Fintype κ]
      (A₀ : κ → ((Fin n → F) →ₗ[F] F) × F) (h0 : ∀ i, (A₀ i).2 = 0) (S : Finset κ),
      (augMat A₀ S).rank = (coeffMat A₀ S).rank := by
    intro F _ n κ _ A₀ h0 S
    rw [Matrix.rank, Matrix.rank, Matrix.range_mulVecLin, Matrix.range_mulVecLin]
    have hsp : Submodule.span F (Set.range (augMat A₀ S).col) =
        Submodule.span F (Set.range (coeffMat A₀ S).col) := by
      refine le_antisymm (Submodule.span_le.mpr ?_) (Submodule.span_mono ?_)
      · rintro _ ⟨k, rfl⟩
        refine Fin.lastCases ?_
          (fun j ↦ Submodule.subset_span
            ⟨j, by ext i; simp [Matrix.col, coeffMat_apply, augMat_apply]⟩) k
        have hcol0 : (augMat A₀ S).col (Fin.last n) = 0 := by
          ext i; dsimp only [Matrix.col]; simp [augMat_apply, h0]
        rw [hcol0]; exact Submodule.zero_mem _
      · rintro _ ⟨j, rfl⟩
        exact ⟨Fin.castSucc j, by ext i; simp [Matrix.col, coeffMat_apply, augMat_apply]⟩
    rw [hsp]
  have hcoeff_lin_R : ∀ S : Finset (Fin m), coeffMat (linearizeArr AR) S = coeffMat AR S := by
    intro S; ext i j; simp [coeffMat_apply, normalVec_apply_eq, linearizeArr_apply]
  have hcoeff_lin_P : ∀ S : Finset (Fin m), coeffMat (linearizeArr Ap) S = coeffMat Ap S := by
    intro S; ext i j; simp [coeffMat_apply, normalVec_apply_eq, linearizeArr_apply]
  let e_lin : AffineFlat (linearizeArr AR) ≃o AffineFlat (linearizeArr Ap) :=
    affineFlatOrderIsoOfRankEq (linearizeArr AR) (linearizeArr Ap)
      (fun i ↦ by rw [linearizeArr_apply, linearizeArr_apply]; exact h_nz_iff i)
      (fun S ↦ by rw [hcoeff_lin_R, hcoeff_lin_P]; exact h_coeff_rk S)
      (fun S ↦ by
        rw [h_aug_lin _ (fun i ↦ by rw [linearizeArr_apply]),
          h_aug_lin _ (fun i ↦ by rw [linearizeArr_apply]), hcoeff_lin_R, hcoeff_lin_P]
        exact h_coeff_rk S)
  have h_wit_le : ∀ (k : zeroFlats AR ⊕ oneFlats AR) (t : Fin (d + 1)),
      ((Badj k).1 t).natAbs ≤ N := fun k t ↦ le_trans
    (le_trans
      (Finset.le_sup (f := fun l : Fin (d + 1) ↦ ((Badj k).1 l).natAbs) (Finset.mem_univ t))
      (Finset.le_sup (f := fun r ↦ Finset.sup Finset.univ fun l ↦ ((Badj r).1 l).natAbs)
        (Finset.mem_univ k)))
    (le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) (le_max_right _ _))
  have h_zero_pair : ∀ (v : zeroFlats AR) (vp : zeroFlats Ap),
      e₁ ⟨OrderDual.toDual ({v.1} : Set (Fin d → ℝ)), mem_zeroFlats_iff.mp v.2⟩ =
        ⟨OrderDual.toDual ({vp.1} : Set (Fin d → ZMod p)), mem_zeroFlats_iff.mp vp.2⟩ →
      (inducedAdjointArr Ap (Sum.inl vp)).1 ≠ 0 ∧
        affineHyperplaneSet (inducedAdjointArr Ap (Sum.inl vp)) =
          affineHyperplaneSet (modPrimeArr Badj p (Sum.inl v)) := by
    intro v vp hev
    obtain ⟨c, hc, hceq⟩ := (exists_zeroFlatRatWitness B v).choose_spec
    have hwd_ne : zeroFlatRatWitness B v (Fin.last d) ≠ 0 := fun h0 ↦ by
      have := congrArg (Int.cast : ℤ → ℝ) h0; have hc_eq := congrFun hceq (Fin.last d)
      rw [zeroFlatRatWitness_def] at this; rw [this] at hc_eq; simp [hc] at hc_eq
    let d_p : ZMod p := ((zeroFlatRatWitness B v (Fin.last d) : ℤ) : ZMod p)
    have hwd_p : d_p ≠ 0 := by
      have hwd_badj : (Badj (Sum.inl v)).1 (Fin.last d) ≠ 0 := by
        change (inducedAdjointRat B (Sum.inl v)).1 (Fin.last d) ≠ 0
        rw [inducedAdjointRat_inl]; simpa using hwd_ne
      exact h_not_dvd _ (h_wit_le (Sum.inl v) (Fin.last d)) hwd_badj
    have hneg : -d_p ≠ 0 := neg_ne_zero.mpr hwd_p
    let u_p : Fin d → ZMod p :=
      fun j ↦ (-d_p)⁻¹ * ((zeroFlatRatWitness B v (Fin.castSucc j) : ℤ) : ZMod p)
    have hup_mem : u_p ∈ (e₁ ⟨OrderDual.toDual ({v.1} : Set (Fin d → ℝ)),
        mem_zeroFlats_iff.mp v.2⟩).set := by
      let S := (mem_affineFlatFinset_iff.mp (mem_zeroFlats_iff.mp v.2)).2.choose
      have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (AR i)) = {v.1} :=
        (mem_affineFlatFinset_iff.mp (mem_zeroFlats_iff.mp v.2)).2.choose_spec.2
      have hset := set_affineFlatOrderIsoOfRankEq AR Ap h_nz_iff h_coeff_rk h_aug_rk
        ⟨OrderDual.toDual ({v.1} : Set (Fin d → ℝ)), mem_zeroFlats_iff.mp v.2⟩
      refine hset.symm ▸ Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have hvi : v.1 ∈ affineHyperplaneSet (intHypArr ℝ B i) :=
        Set.mem_iInter₂.mp (hS_eq.symm ▸ Set.mem_singleton v.1) i hi
      rw [intHypArr_apply, mem_affineHyperplaneSet_hypPair] at hvi
      have hsum_z : ∑ j : Fin d, (B i).1 j * zeroFlatRatWitness B v (Fin.castSucc j) +
          (B i).2 * zeroFlatRatWitness B v (Fin.last d) = 0 := by
        rw [← Int.cast_inj (α := ℝ)]; push_cast
        have hceq' : ∀ t, ((zeroFlatRatWitness B v t : ℤ) : ℝ) =
            c * (Fin.snoc v.1 (-1 : ℝ) : Fin (d + 1) → ℝ) t := by
          intro t; rw [zeroFlatRatWitness_def]
          simpa [Pi.smul_apply, smul_eq_mul] using congrFun hceq t
        simp_rw [hceq']; simp only [Fin.snoc_castSucc, Fin.snoc_last]
        calc ∑ j : Fin d, ((B i).1 j : ℝ) * (c * v.1 j) + ((B i).2 : ℝ) * (c * -1)
            = c * (∑ j : Fin d, ((B i).1 j : ℝ) * v.1 j - ((B i).2 : ℝ)) := by
              rw [mul_sub, Finset.mul_sum, sub_eq_add_neg]; congr 1
              · refine Finset.sum_congr rfl fun j _ ↦ by ring
              · ring
          _ = 0 := by rw [hvi, sub_self, mul_zero]
      have hsum_p := congrArg (Int.cast : ℤ → ZMod p) hsum_z; push_cast at hsum_p
      dsimp only [Ap]; rw [modPrimeArr_apply, mem_affineHyperplaneSet_hypPair]
      simp only [u_p]
      calc ∑ j : Fin d, ((B i).1 j : ZMod p) *
            ((-d_p)⁻¹ * ((zeroFlatRatWitness B v (Fin.castSucc j) : ℤ) : ZMod p))
          = (-d_p)⁻¹ * ∑ j : Fin d, ((B i).1 j : ZMod p) *
              ((zeroFlatRatWitness B v (Fin.castSucc j) : ℤ) : ZMod p) := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = (-d_p)⁻¹ * (((B i).2 : ZMod p) * (-d_p)) := by
            congr 1; dsimp only [d_p]; linear_combination hsum_p
        _ = ((B i).2 : ZMod p) := by field_simp [hneg]
    rw [hev] at hup_mem
    have hup_eq : u_p = vp.1 := Set.mem_singleton_iff.mp hup_mem
    have hscale : (fun t : Fin (d + 1) ↦ ((zeroFlatRatWitness B v t : ℤ) : ZMod p)) =
        (-d_p) • Fin.snoc vp.1 (-1) := by
      rw [← hup_eq]; ext t; refine Fin.lastCases (by simp [d_p]) (fun j ↦ ?_) t
      simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul, u_p]; field_simp [hneg]
    refine ⟨inducedAdjointArr_inl_lin_ne_zero Ap vp, ?_⟩
    rw [inducedAdjointArr_inl, inducedAdjointZero_apply, modPrimeArr_apply]
    have h1 : (fun j : Fin (d + 1) ↦ ((Badj (Sum.inl v)).1 j : ZMod p)) =
        fun t ↦ ((zeroFlatRatWitness B v t : ℤ) : ZMod p) := by
      ext t; change ((inducedAdjointRat B (Sum.inl v)).1 t : ZMod p) = _
      rw [inducedAdjointRat_inl]
    have h2 : ((Badj (Sum.inl v)).2 : ZMod p) = 0 := by
      change ((inducedAdjointRat B (Sum.inl v)).2 : ZMod p) = 0; rw [inducedAdjointRat_inl]; simp
    rw [h1, h2, hscale]; exact (scale_hypPair_zero_eq _ hneg).symm
  have h_one_pair : ∀ (L : oneFlats AR) (Lp : oneFlats Ap)
      (XL : AffineFlat (linearizeArr AR)) (YLp : AffineFlat (linearizeArr Ap)),
      XL.set = (L.1 : Set (Fin d → ℝ)) → YLp.set = (Lp.1 : Set (Fin d → ZMod p)) →
      e_lin XL = YLp →
      (inducedAdjointArr Ap (Sum.inr Lp)).1 ≠ 0 ∧
        affineHyperplaneSet (inducedAdjointArr Ap (Sum.inr Lp)) =
          affineHyperplaneSet (modPrimeArr Badj p (Sum.inr L)) := by
    intro L Lp XL YLp hXL hYLp heL
    obtain ⟨c, hc, hceq⟩ := (exists_oneFlatRatWitness B L).choose_spec
    let S := (mem_affineFlatFinset_iff.mp XL.2).2.choose
    have hS_eq : (⋂ i ∈ S, affineHyperplaneSet (linearizeArr AR i)) = XL.set :=
      (mem_affineFlatFinset_iff.mp XL.2).2.choose_spec.2
    have hup_mem : (fun j : Fin d ↦ ((oneFlatRatWitness B L j : ℤ) : ZMod p)) ∈
        (e_lin XL).set := by
      change _ ∈ (affineFlatOrderIsoOfRankEq (linearizeArr AR) (linearizeArr Ap) _ _ _ _).set
      rw [set_affineFlatOrderIsoOfRankEq]; refine Set.mem_iInter₂.mpr fun i hi ↦ ?_
      have hmem_XL : oneFlatGen AR L ∈ XL.set := by rw [hXL]; exact oneFlatGen_mem AR L
      have hgi := mem_affineHyperplaneSet_iff.mp
        (Set.mem_iInter₂.mp (hS_eq.symm ▸ hmem_XL) i hi)
      rw [linearizeArr_apply] at hgi; dsimp only [AR] at hgi
      rw [intHypArr_apply, hypPair_def] at hgi; simp only [dotForm_apply] at hgi
      have hsum_z : ∑ j : Fin d, (B i).1 j * oneFlatRatWitness B L j = 0 := by
        rw [← Int.cast_inj (α := ℝ)]; push_cast
        have hceq' : ∀ j, ((oneFlatRatWitness B L j : ℤ) : ℝ) = c * oneFlatGen AR L j := by
          intro j; rw [oneFlatRatWitness_def]; exact congrFun hceq j
        simp_rw [hceq']
        calc ∑ j : Fin d, ((B i).1 j : ℝ) * (c * oneFlatGen AR L j)
            = c * ∑ j : Fin d, ((B i).1 j : ℝ) * oneFlatGen AR L j := by
              rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ ↦ by ring
          _ = 0 := by rw [hgi, mul_zero]
      have hsum_p := congrArg (Int.cast : ℤ → ZMod p) hsum_z; push_cast at hsum_p
      rw [linearizeArr_apply]; dsimp only [Ap]
      rw [modPrimeArr_apply, mem_affineHyperplaneSet_iff, hypPair_def]; simpa using hsum_p
    rw [heL, hYLp] at hup_mem
    change (fun j : Fin d ↦ ((oneFlatRatWitness B L j : ℤ) : ZMod p)) ∈ Lp.1 at hup_mem
    rw [← span_oneFlatGen_eq Ap Lp, Submodule.mem_span_singleton] at hup_mem
    obtain ⟨cp, hcpeq⟩ := hup_mem
    have hcp : cp ≠ 0 := by
      intro h0
      have hu_ne : oneFlatRatWitness B L ≠ 0 := fun hu0 ↦
        oneFlatGen_ne_zero AR L (funext fun j ↦ by
          have := congrFun hceq j; rw [oneFlatRatWitness_def] at hu0; rw [hu0] at this
          simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul, zero_eq_mul, hc,
            false_or] at this
          exact this)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne
      have hp0 := congrFun hcpeq j₀; simp [h0] at hp0
      have hbadj_ne : (Badj (Sum.inr L)).1 (Fin.castSucc j₀) ≠ 0 := by
        change (inducedAdjointRat B (Sum.inr L)).1 (Fin.castSucc j₀) ≠ 0
        rw [inducedAdjointRat_inr]; simpa using hj₀
      have h0_badj : ((Badj (Sum.inr L)).1 (Fin.castSucc j₀) : ZMod p) = 0 := by
        change ((inducedAdjointRat B (Sum.inr L)).1 (Fin.castSucc j₀) : ZMod p) = 0
        rw [inducedAdjointRat_inr]; simpa using hp0.symm
      exact h_not_dvd _ (h_wit_le (Sum.inr L) (Fin.castSucc j₀)) hbadj_ne h0_badj
    have hscale :
        (fun t : Fin (d + 1) ↦
          (((Fin.snoc (oneFlatRatWitness B L) (0 : ℤ) : Fin (d + 1) → ℤ) t : ℤ) : ZMod p)) =
          cp • Fin.snoc (oneFlatGen Ap Lp) 0 := by
      ext t; refine Fin.lastCases (by simp) (fun j ↦ ?_) t
      simp only [Fin.snoc_castSucc, Pi.smul_apply, smul_eq_mul]; exact (congrFun hcpeq j).symm
    refine ⟨inducedAdjointArr_inr_lin_ne_zero Ap Lp, ?_⟩
    rw [inducedAdjointArr_inr, inducedAdjointOne_apply, modPrimeArr_apply]
    have h1 : (fun j : Fin (d + 1) ↦ ((Badj (Sum.inr L)).1 j : ZMod p)) =
        fun t ↦
          (((Fin.snoc (oneFlatRatWitness B L) (0 : ℤ) : Fin (d + 1) → ℤ) t : ℤ) : ZMod p) := by
      ext t; change ((inducedAdjointRat B (Sum.inr L)).1 t : ZMod p) = _
      rw [inducedAdjointRat_inr]
    have h2 : ((Badj (Sum.inr L)).2 : ZMod p) = 0 := by
      change ((inducedAdjointRat B (Sum.inr L)).2 : ZMod p) = 0; rw [inducedAdjointRat_inr]; simp
    rw [h1, h2, hscale]; exact (scale_hypPair_zero_eq _ hcp).symm
  have h_adj_12 : ∀ k : zeroFlats AR ⊕ oneFlats AR, (modPrimeArr Badj p k).1 ≠ 0 →
      ∃ kp : zeroFlats Ap ⊕ oneFlats Ap, (inducedAdjointArr Ap kp).1 ≠ 0 ∧
        affineHyperplaneSet (inducedAdjointArr Ap kp) =
          affineHyperplaneSet (modPrimeArr Badj p k) := by
    rintro (v | L) _
    · let Xv : AffineFlat AR :=
        ⟨OrderDual.toDual ({v.1} : Set (Fin d → ℝ)), mem_zeroFlats_iff.mp v.2⟩
      have hd0 : affineFlatDim (e₁ Xv) = 0 := by
        have hXv : Xv.set = {v.1} := rfl
        rw [affineFlatDim_orderIso_eq (by simp) e₁ Xv, affineFlatDim_def, hXv]; simp
      obtain ⟨vp₀, hvp₀⟩ := (e₁ Xv).set_nonempty
      have hset : (e₁ Xv).set = {vp₀} := singleton_of_affineFlatDim_eq_zero _ hd0 hvp₀
      let vp : zeroFlats Ap := ⟨vp₀, mem_zeroFlats_iff.mpr (by
        have h2 := (e₁ Xv).2; rw [AffineFlat.set_def] at hset; rwa [← hset])⟩
      have hev : e₁ Xv = ⟨OrderDual.toDual ({vp.1} : Set (Fin d → ZMod p)),
          mem_zeroFlats_iff.mp vp.2⟩ :=
        AffineFlat.ext (by change (e₁ Xv).set = ({vp.1} : Set (Fin d → ZMod p)); exact hset)
      obtain ⟨h1, h2⟩ := h_zero_pair v vp hev; exact ⟨Sum.inl vp, h1, h2⟩
    · obtain ⟨hL1, XL, hXL⟩ := mem_oneFlats_iff.mp L.2
      let YLp : AffineFlat (linearizeArr Ap) := e_lin XL
      have hd1 : finrank (ZMod p) (vectorSpan (ZMod p) YLp.set) = 1 := by
        have := affineFlatDim_orderIso_eq (by simp) e_lin XL
        rw [affineFlatDim_def, affineFlatDim_def, hXL, hL1] at this; exact this
      let Lp : oneFlats Ap := ⟨vectorSpan (ZMod p) YLp.set, mem_oneFlats_iff.mpr ⟨hd1, YLp, rfl⟩⟩
      obtain ⟨h1, h2⟩ := h_one_pair L Lp XL YLp
        ((linearizeFlat_set_eq_vectorSpan XL).trans (congrArg SetLike.coe hXL))
        (linearizeFlat_set_eq_vectorSpan YLp) rfl
      exact ⟨Sum.inr Lp, h1, h2⟩
  have h_adj_21 : ∀ kp : zeroFlats Ap ⊕ oneFlats Ap, (inducedAdjointArr Ap kp).1 ≠ 0 →
      ∃ k : zeroFlats AR ⊕ oneFlats AR, (modPrimeArr Badj p k).1 ≠ 0 ∧
        affineHyperplaneSet (modPrimeArr Badj p k) =
          affineHyperplaneSet (inducedAdjointArr Ap kp) := by
    rintro (vp | Lp) _
    · let Xvp : AffineFlat Ap :=
        ⟨OrderDual.toDual ({vp.1} : Set (Fin d → ZMod p)), mem_zeroFlats_iff.mp vp.2⟩
      have hd0 : affineFlatDim (e₁.symm Xvp) = 0 := by
        have hXvp : Xvp.set = {vp.1} := rfl
        have := affineFlatDim_orderIso_eq (by simp) e₁ (e₁.symm Xvp)
        rw [e₁.apply_symm_apply] at this; rw [← this, affineFlatDim_def, hXvp]; simp
      obtain ⟨v₀, hv₀⟩ := (e₁.symm Xvp).set_nonempty
      have hset : (e₁.symm Xvp).set = {v₀} := singleton_of_affineFlatDim_eq_zero _ hd0 hv₀
      let v : zeroFlats AR := ⟨v₀, mem_zeroFlats_iff.mpr (by
        have h2 := (e₁.symm Xvp).2; rw [AffineFlat.set_def] at hset; rwa [← hset])⟩
      have hev : e₁ ⟨OrderDual.toDual ({v.1} : Set (Fin d → ℝ)), mem_zeroFlats_iff.mp v.2⟩ =
          Xvp := by
        have hXv_eq : (⟨OrderDual.toDual ({v.1} : Set (Fin d → ℝ)), mem_zeroFlats_iff.mp v.2⟩ :
            AffineFlat AR) = e₁.symm Xvp :=
          AffineFlat.ext
            (by change ({v.1} : Set (Fin d → ℝ)) = (e₁.symm Xvp).set; exact hset.symm)
        rw [hXv_eq, e₁.apply_symm_apply]
      obtain ⟨_, h2⟩ := h_zero_pair v vp hev
      refine ⟨Sum.inl v, ?_, h2.symm⟩
      rw [modPrimeArr_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
      intro h0
      have hwd_ne : zeroFlatRatWitness B v (Fin.last d) ≠ 0 := fun hz ↦ by
        obtain ⟨c, hc, hceq⟩ := (exists_zeroFlatRatWitness B v).choose_spec
        have h1' := congrArg (Int.cast : ℤ → ℝ) hz; have h2' := congrFun hceq (Fin.last d)
        rw [zeroFlatRatWitness_def] at h1'; rw [h1'] at h2'; simp [hc] at h2'
      dsimp only [Badj] at h0; rw [inducedAdjointRat_inl] at h0
      exact h_not_dvd _ (h_wit_le (Sum.inl v) (Fin.last d))
        (by dsimp only [Badj]; rw [inducedAdjointRat_inl]; simpa using hwd_ne)
        (congrFun h0 (Fin.last d))
    · obtain ⟨hLp1, YLp, hYLp⟩ := mem_oneFlats_iff.mp Lp.2
      let X0 := e_lin.symm YLp
      have hd1 : finrank ℝ (vectorSpan ℝ X0.set) = 1 := by
        have := affineFlatDim_orderIso_eq (by simp) e_lin X0
        rw [e_lin.apply_symm_apply, affineFlatDim_def, affineFlatDim_def,
          hYLp, hLp1] at this; exact this.symm
      let L : oneFlats AR := ⟨vectorSpan ℝ X0.set, mem_oneFlats_iff.mpr ⟨hd1, X0, rfl⟩⟩
      obtain ⟨_, h2⟩ := h_one_pair L Lp X0 YLp (linearizeFlat_set_eq_vectorSpan X0)
        ((linearizeFlat_set_eq_vectorSpan YLp).trans (congrArg SetLike.coe hYLp))
        (e_lin.apply_symm_apply YLp)
      refine ⟨Sum.inr L, ?_, h2.symm⟩
      rw [modPrimeArr_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
      intro h0
      obtain ⟨c, hc, hceq⟩ := (exists_oneFlatRatWitness B L).choose_spec
      have hu_ne : oneFlatRatWitness B L ≠ 0 := fun hu0 ↦ oneFlatGen_ne_zero (intHypArr ℝ B) L
        (funext fun j ↦ by
          have := congrFun hceq j; rw [oneFlatRatWitness_def] at hu0; rw [hu0] at this
          simp only [Pi.zero_apply, Int.cast_zero, Pi.smul_apply, smul_eq_mul, zero_eq_mul, hc,
            false_or] at this
          exact this)
      obtain ⟨j₀, hj₀⟩ := Function.ne_iff.mp hu_ne
      dsimp only [Badj] at h0; rw [inducedAdjointRat_inr] at h0
      exact h_not_dvd _ (h_wit_le (Sum.inr L) (Fin.castSucc j₀))
        (by dsimp only [Badj]; rw [inducedAdjointRat_inr]; simpa using hj₀)
        (congrFun h0 (Fin.castSucc j₀))
  let h_adj_same : AffineFlat (modPrimeArr Badj p) ≃o AffineFlat (inducedAdjointArr Ap) :=
    { toFun := fun Y ↦ ⟨Y.1, affineFlatFinset_subset_of_same_hyp _ _ h_adj_12 Y⟩
      invFun := fun Z ↦ ⟨Z.1, affineFlatFinset_subset_of_same_hyp _ _ h_adj_21 Z⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  have h_adj_rk : ∀ T : Finset (zeroFlats AR ⊕ oneFlats AR),
      (coeffMat (modPrimeArr Badj p) T).rank = (coeffMat (intHypArr ℝ Badj) T).rank ∧
      (augMat (modPrimeArr Badj p) T).rank = (augMat (intHypArr ℝ Badj) T).rank := by
    intro T
    have hltT : N_adj_rk T < p := lt_of_le_of_lt (le_trans
      (Finset.le_sup (f := N_adj_rk) (Finset.mem_univ T))
      (le_trans (le_max_right _ _) (le_max_left _ _))) hNp
    have hm1 : coeffMat (modPrimeArr Badj p) T =
        Matrix.map (fun (i : T) (t : Fin (d + 1)) ↦ (Badj i.1).1 t)
          (@Int.cast (ZMod p) (ZMod.commRing p).toAddGroupWithOne.toIntCast) := by
      ext i t; simp [coeffMat_apply, modPrimeArr_apply, normalVec_apply_eq, hypPair_def,
        dotForm_apply, Pi.single_apply]; rfl
    have hm2 : coeffMat (intHypArr ℝ Badj) T =
        Matrix.map (fun (i : T) (t : Fin (d + 1)) ↦ (Badj i.1).1 t)
          (@Int.cast ℝ Real.instIntCast) := by
      ext i t; simp [coeffMat_apply, normalVec_intHypArr]; rfl
    have hrk_eq :
        (coeffMat (modPrimeArr Badj p) T).rank = (coeffMat (intHypArr ℝ Badj) T).rank := by
      rw [hm1, hm2]; exact hN_adj_rk T p hltT
    have hBadj0 : ∀ k, (Badj k).2 = 0 := fun k ↦ by rcases k with v | L <;> rfl
    refine ⟨hrk_eq, ?_⟩
    rw [h_aug_lin (modPrimeArr Badj p)
        (fun k ↦ by rw [modPrimeArr_apply, hypPair_def]; simp [hBadj0 k]),
      h_aug_lin (intHypArr ℝ Badj)
        (fun k ↦ by rw [intHypArr_apply, hypPair_def]; simp [hBadj0 k])]
    exact hrk_eq
  let e_adj_0 : AffineFlat (intHypArr ℝ Badj) ≃o AffineFlat (modPrimeArr Badj p) :=
    affineFlatOrderIsoOfRankEq (intHypArr ℝ Badj) (modPrimeArr Badj p)
      (fun k ↦ by
        rw [intHypArr_apply, modPrimeArr_apply, hypPair_def, hypPair_def]
        simp only [ne_eq, dotForm_eq_zero_iff]
        refine ⟨fun h h0 ↦ h (funext fun t ↦ ?_),
          fun h h0 ↦ h (by ext t; simp [(Int.cast_eq_zero (α := ℝ)).mp (congrFun h0 t)])⟩
        by_cases h0t : (Badj k).1 t = 0
        · simp [h0t]
        · exact absurd (by simpa using congrFun h0 t) (h_not_dvd _ (h_wit_le k t) h0t))
      (fun T ↦ (h_adj_rk T).1.symm) (fun T ↦ (h_adj_rk T).2.symm)
  have h_flat_iff : ∀ X : AffineFlat (inducedAdjointArr AR),
      X.1 ∈ affineFlatFinset (intHypArr ℝ Badj) := by
    intro X
    obtain ⟨hne, S, hSnz, hSX⟩ := mem_affineFlatFinset_iff.mp X.2
    refine mem_affineFlatFinset_iff.mpr ⟨hne, S, fun k hk ↦ ?_, ?_⟩
    · rw [intHypArr_apply, hypPair_def, ne_eq, dotForm_eq_zero_iff]
      intro h0; apply hSnz k hk
      have hset_eq : affineHyperplaneSet (inducedAdjointArr AR k) = Set.univ := by
        rw [← affineHyperplaneSet_intHypArr_inducedAdjointRat B k]
        ext y; rw [intHypArr_apply, mem_affineHyperplaneSet_hypPair]
        have h0' : (Badj k).2 = 0 := by rcases k with v | L <;> rfl
        dsimp only [Badj] at h0 h0'; simp [h0', funext_iff.mp h0]
      ext t
      have hm := mem_affineHyperplaneSet_iff.mp (hset_eq ▸ Set.mem_univ (Pi.single t (1 : ℝ)))
      have h0m := mem_affineHyperplaneSet_iff.mp (hset_eq ▸ Set.mem_univ (0 : Fin (d + 1) → ℝ))
      rw [map_zero] at h0m; simpa [Pi.single_apply] using hm.trans h0m.symm
    · dsimp only [Badj]; simp_rw [affineHyperplaneSet_intHypArr_inducedAdjointRat]; exact hSX
  have h_flat_iff' : ∀ Y : AffineFlat (intHypArr ℝ Badj),
      Y.1 ∈ affineFlatFinset (inducedAdjointArr AR) := by
    intro Y; dsimp only [AR]
    obtain ⟨hne, S, _, hSY⟩ := mem_affineFlatFinset_iff.mp Y.2
    refine mem_affineFlatFinset_iff.mpr ⟨hne, S, fun k _ ↦ ?_, ?_⟩
    · rcases k with v | L
      · exact inducedAdjointArr_inl_lin_ne_zero _ v
      · exact inducedAdjointArr_inr_lin_ne_zero _ L
    · ext x; change x ∈ ⋂ k ∈ S, affineHyperplaneSet (inducedAdjointArr (intHypArr ℝ B) k) ↔
        x ∈ OrderDual.ofDual Y.1
      rw [← hSY]; simp [Badj, affineHyperplaneSet_intHypArr_inducedAdjointRat]
  let e_rat : AffineFlat (inducedAdjointArr AR) ≃o AffineFlat (intHypArr ℝ Badj) :=
    { toFun := fun X ↦ ⟨X.1, h_flat_iff X⟩, invFun := fun Y ↦ ⟨Y.1, h_flat_iff' Y⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl, map_rel_iff' := Iff.rfl }
  let e_adj : AffineFlat (inducedAdjointArr AR) ≃o AffineFlat (inducedAdjointArr Ap) :=
    (e_rat.trans e_adj_0).trans h_adj_same
  have h_sum_eq : ∑ X : AffineFlat (inducedAdjointArr AR),
      charPolyExt (arrRestrict (inducedAdjointArr AR) X) * stratumCharPoly AR X =
      ∑ Y : AffineFlat (inducedAdjointArr Ap),
        charPolyExt (arrRestrict (inducedAdjointArr Ap) Y) * stratumCharPoly Ap Y := by
    refine Fintype.sum_equiv e_adj.toEquiv _ _ fun X ↦ ?_
    dsimp only [OrderIso.coe_toEquiv]
    congr 1
    · exact charPolyExt_arrRestrict_eq_of_orderIso (by simp) e_adj X
    · let αX := Fin.init (w X)
      let aX := (w X) (Fin.last d)
      have hwR :
          Fin.snoc (fun j ↦ (αX j : ℝ)) (aX : ℝ) ∈ arrStratum (inducedAdjointArr AR) X := by
        have hsnoc : Fin.snoc (fun j ↦ (αX j : ℝ)) (aX : ℝ) = fun t ↦ (w X t : ℝ) := by
          ext t; refine Fin.lastCases (by simp [aX]) (fun j ↦ by simp [αX, Fin.init]) t
        rw [hsnoc]; exact hw X
      have hwP : Fin.snoc (fun j ↦ (αX j : ZMod p)) (aX : ZMod p) ∈
          arrStratum (inducedAdjointArr Ap) (e_adj X) := by
        let S_X := (mem_affineFlatFinset_iff.mp (e_rat X).2).2.choose
        have hSX : (⋂ k ∈ S_X, affineHyperplaneSet (intHypArr ℝ Badj k)) = X.set :=
          (mem_affineFlatFinset_iff.mp (e_rat X).2).2.choose_spec.2
        have hmem_p : Fin.snoc (fun j ↦ (αX j : ZMod p)) (aX : ZMod p) ∈
            ⋂ k ∈ S_X, affineHyperplaneSet (modPrimeArr Badj p k) := by
          refine Set.mem_iInter₂.mpr fun k hk ↦ ?_
          have hkR := mem_affineHyperplaneSet_iff.mp
            (Set.mem_iInter₂.mp (hSX.symm ▸ (mem_arrStratum_iff.mp hwR).1) k hk)
          rw [intHypArr_apply, hypPair_def, dotForm_apply] at hkR
          have h0 : (Badj k).2 = 0 := by rcases k with v | L <;> rfl
          have hsum_z : ∑ t : Fin (d + 1), (Badj k).1 t * w X t = 0 := by
            rw [← Int.cast_inj (α := ℝ)]; push_cast
            have hsnoc : ∀ t, (w X t : ℝ) =
                (Fin.snoc (fun j ↦ (αX j : ℝ)) (aX : ℝ) : Fin (d + 1) → ℝ) t := fun t ↦
              Fin.lastCases (by simp [aX]) (fun j ↦ by simp [αX, Fin.init]) t
            simp_rw [hsnoc]; rw [h0, Int.cast_zero] at hkR; exact hkR
          have hsum_p := congrArg (Int.cast : ℤ → ZMod p) hsum_z; push_cast at hsum_p
          rw [modPrimeArr_apply, mem_affineHyperplaneSet_hypPair, h0, Int.cast_zero]
          have hsnoc_p : ∀ t,
              (Fin.snoc (fun j ↦ (αX j : ZMod p)) (aX : ZMod p) : Fin (d + 1) → ZMod p) t =
                (w X t : ZMod p) :=
            fun t ↦ Fin.lastCases (by simp [aX]) (fun j ↦ by simp [αX, Fin.init]) t
          simp_rw [hsnoc_p]; exact hsum_p
        have he_adj_set :
            (e_adj X).set = ⋂ k ∈ S_X, affineHyperplaneSet (modPrimeArr Badj p k) :=
          set_affineFlatOrderIsoOfRankEq _ _ _ _ _ (e_rat X)
        refine mem_arrStratum_iff.mpr ⟨he_adj_set ▸ hmem_p, fun k hnot hmem ↦ ?_⟩
        have hnz : (inducedAdjointArr Ap k).1 ≠ 0 := by
          rcases k with vp | Lp
          · exact inducedAdjointArr_inl_lin_ne_zero Ap vp
          · exact inducedAdjointArr_inr_lin_ne_zero Ap Lp
        obtain ⟨k₀, _, hk₀_eq⟩ :=
          exists_hyperplaneSet_eq_of_orderIso h_adj_same (fun _ ↦ rfl) k hnz ⟨_, hmem⟩
        have hnotR : ¬ X.set ⊆ affineHyperplaneSet (inducedAdjointArr AR k₀) := by
          intro hsub; apply hnot
          have hsub_badj : (e_rat X).set ⊆ affineHyperplaneSet (intHypArr ℝ Badj k₀) := by
            rw [affineHyperplaneSet_intHypArr_inducedAdjointRat]; exact hsub
          have hsub_p := ((subset_hyperplane_iff_rank_eq (modPrimeArr Badj p)
            ⟨_, hmem_p⟩ k₀).mpr ?_)
          · rw [← hk₀_eq, he_adj_set]; exact hsub_p
          · obtain ⟨hneR, hrkR⟩ := (subset_hyperplane_iff_rank_eq (intHypArr ℝ Badj)
              (hSX.symm ▸ (e_rat X).set_nonempty) k₀).mp (hSX.symm ▸ hsub_badj)
            rw [nonempty_iInter_iff_rank_eq (S := insert k₀ S_X)] at hneR ⊢
            rw [(h_adj_rk (insert k₀ S_X)).1, (h_adj_rk (insert k₀ S_X)).2,
              (h_adj_rk S_X).1]
            exact ⟨hneR, hrkR⟩
        have hne_z : ∑ t : Fin (d + 1), (Badj k₀).1 t * w X t ≠ 0 := by
          have hnot_in := (mem_arrStratum_iff.mp (hw X)).2 k₀ hnotR
          intro hz0; apply hnot_in
          rw [← affineHyperplaneSet_intHypArr_inducedAdjointRat B k₀,
            intHypArr_apply, mem_affineHyperplaneSet_hypPair]
          have h0 : (Badj k₀).2 = 0 := by rcases k₀ with v | L <;> rfl
          rw [h0, Int.cast_zero]; exact_mod_cast hz0
        have hle_str : (∑ t : Fin (d + 1), (Badj k₀).1 t * w X t).natAbs ≤ N := le_trans
          (le_trans (Finset.le_sup (f := fun k ↦ (∑ t : Fin (d + 1), (Badj k).1 t * w X t).natAbs)
            (Finset.mem_univ k₀)) (Finset.le_sup (f := fun Y ↦ Finset.sup Finset.univ
            fun k ↦ (∑ t : Fin (d + 1), (Badj k).1 t * w Y t).natAbs) (Finset.mem_univ X)))
          (le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _))
        have hne_p := h_not_dvd _ hle_str hne_z
        rw [← hk₀_eq, modPrimeArr_apply, mem_affineHyperplaneSet_hypPair] at hmem
        have h0 : (Badj k₀).2 = 0 := by rcases k₀ with v | L <;> rfl
        rw [h0, Int.cast_zero] at hmem
        simp only [Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, αX, aX, Fin.init]
          at hmem
        apply hne_p; push_cast; simp only [Fin.sum_univ_castSucc]; exact hmem
      obtain ⟨e₃⟩ := (hN_cong X p (lt_of_le_of_lt
        (le_trans (Finset.le_sup (f := N_cong) (Finset.mem_univ X))
          (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))))
        hNp)).2.2
      rw [stratumCharPoly_eq_charPolyExt_extendArr hA hwR,
        stratumCharPoly_eq_charPolyExt_extendArr hAp_ess hwP]
      have hamb_ext : ∀ {K : Type} [Field K]
          (C : Fin m → ((Fin d → K) →ₗ[K] K) × K) (hCamb : ¬ hasAmbientHyperplane C)
          (β : Fin d → K) (b : K),
          hasAmbientHyperplane (extendArr C β b) ↔ hypPair β b = 0 := by
        intro K _ C hCamb β b; rw [hasAmbientHyperplane_def]
        refine ⟨?_, fun h ↦ ⟨Fin.last m, by simpa using h⟩⟩
        rintro ⟨i, hi⟩; refine Fin.lastCases (fun h ↦ by simpa using h) (fun j h ↦ ?_) i hi
        exfalso; exact hCamb ((hasAmbientHyperplane_def C).mpr ⟨j, by simpa using h⟩)
      by_cases hw0 : w X = 0
      · have hα0 : (fun j ↦ (αX j : ℝ)) = 0 ∧ (aX : ℝ) = 0 :=
          ⟨by ext j; simp [αX, Fin.init, hw0], by simp [aX, hw0]⟩
        have hα0p : (fun j ↦ (αX j : ZMod p)) = 0 ∧ (aX : ZMod p) = 0 :=
          ⟨by ext j; simp [αX, Fin.init, hw0], by simp [aX, hw0]⟩
        rw [charPolyExt_of_hasAmbientHyperplane
            ((hamb_ext AR hA_amb _ _).mpr (by rw [hypPair_def, hα0.1, hα0.2]; simp)),
          charPolyExt_of_hasAmbientHyperplane
            ((hamb_ext Ap hAp_amb _ _).mpr (by rw [hypPair_def, hα0p.1, hα0p.2]; simp))]
      · obtain ⟨t₀, ht₀⟩ := Function.ne_iff.mp hw0
        have hle_w : (w X t₀).natAbs ≤ N := le_trans (le_trans (le_trans
          (Finset.le_sup (f := fun t ↦ (w X t).natAbs) (Finset.mem_univ t₀))
          (Finset.le_sup (f := fun Y ↦ Finset.sup Finset.univ fun t ↦ (w Y t).natAbs)
            (Finset.mem_univ X)))
          (le_max_right _ _)) hN_amb_le
        have htp := h_not_dvd _ hle_w ht₀
        have hneR : hypPair (fun j ↦ (αX j : ℝ)) (aX : ℝ) ≠ 0 := by
          intro h0; rw [hypPair_def, Prod.mk_eq_zero, dotForm_eq_zero_iff] at h0
          apply ht₀; refine Fin.lastCases ?_ (fun j ↦ ?_) t₀
          · exact Int.cast_eq_zero.mp h0.2
          · exact Int.cast_eq_zero.mp (congrFun h0.1 j)
        have hneP : hypPair (fun j ↦ (αX j : ZMod p)) (aX : ZMod p) ≠ 0 := by
          intro h0; rw [hypPair_def, Prod.mk_eq_zero, dotForm_eq_zero_iff] at h0
          apply htp; refine Fin.lastCases ?_ (fun j ↦ ?_) t₀
          · exact h0.2
          · exact congrFun h0.1 j
        rw [charPolyExt_of_not_hasAmbientHyperplane
            (fun h ↦ hneR ((hamb_ext AR hA_amb _ _).mp h)),
          charPolyExt_of_not_hasAmbientHyperplane
            (fun h ↦ hneP ((hamb_ext Ap hAp_amb _ _).mp h))]
        exact charPolyAffine_eq_of_orderIso e₃
  rw [h_sum_eq, hcharA, convolution_formula_finiteField Ap hAp_ess]

/-- **Theorem 2.3 (b) (`\label{Convolution-Formula}`, rational case)**: for any essential
rational hyperplane arrangement `A` in `ℝ^d`,
`∑ X : AffineFlat (inducedAdjointArr A), χ(Ã / X, t) * χ(X, t) = t^d * (t - 1) * χ(A, t)`. -/
theorem convolution_formula_rational {d m : ℕ}
    (A : Fin m → ((Fin d → ℝ) →ₗ[ℝ] ℝ) × ℝ) (hA : IsEssentialArr A)
    (hA_rat : IsRationalArr A)
    [∀ X : AffineFlat (inducedAdjointArr A),
      Fintype {i : zeroFlats A ⊕ oneFlats A //
        ¬ X.set ⊆ affineHyperplaneSet (inducedAdjointArr A i)}] :
    ∑ X : AffineFlat (inducedAdjointArr A),
        charPolyExt (arrRestrict (inducedAdjointArr A) X) * stratumCharPoly A X =
      Polynomial.X ^ d * (Polynomial.X - 1) * charPolyExt A := by
  by_cases hA_amb : hasAmbientHyperplane A
  · simp_rw [stratumCharPoly_of_hasAmbientHyperplane hA_amb,
      charPolyExt_of_hasAmbientHyperplane hA_amb, mul_zero, Finset.sum_const_zero]
  · exact convolution_formula_rational_aux A hA hA_rat hA_amb

end Theorem23

end Papers.arxiv_2308_09885
