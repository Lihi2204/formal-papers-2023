module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zohreh Aliabadi, Tekgül Kalaycı, "A note on
   the hull and linear complementary pair of cyclic codes", arXiv:2304.12229 (v1),
   https://arxiv.org/abs/2304.12229. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2304_12229.LCDCyclic
public import Papers.arxiv_2304_12229.OneDimHull
public import Papers.arxiv_2304_12229.LCPCyclic

/-!
# Compiled-Source Counterexamples and Errata Witnesses (`arXiv:2304.12229v1`)

Formalizes explicit standard-Lean-axioms counterexamples under every §1/§2 standing and local
hypothesis for the five compiled-source discrepancies in `main.tex`
(`arXiv:2304.12229v1`):

1. `Papers.arxiv_2304_12229.erratum_eq_rewritten_counterexample`: Eq. (2)
   (`main.tex:122-125`) takes the product of `m * m^*` over all of `T₂ = T \ T₁`, yielding
   degree `5 ≠ 3` on `F = GaloisField 2 2`, `n = 3`.
2. `Papers.arxiv_2304_12229.erratum_thm_zerotrace_counterexample`: Theorem 1
   (`main.tex:145-150`) omits `λ_j ≠ 0` for the `|B_j| < m` implication, falsified on
   `F = ZMod 2`, `E = GaloisField 2 2` with a nonzero scalar vector `lam = ![0, lam₀]`.
3. `Papers.arxiv_2304_12229.erratum_thm_lcd_minimal_leaders_counterexample`: Theorem 2
   (`main.tex:154-156`) states `α^{-i_j} ∈ BZ(C^⊥)` literally; over `ZMod 2` at `n = 7` with the
   canonical minimal coset leaders `{0, 1, 3}`, `C = cyclicCodeOfGenPoly 7 (X - 1)` is LCD yet
   `α⁻¹ = α⁶ ∉ BZ(C^⊥)`.
4. `Papers.arxiv_2304_12229.erratum_ouronedimhull_clause_i_always_false`,
   `Papers.arxiv_2304_12229.erratum_ouronedimhull_nonempty_counterexample`,
   `Papers.arxiv_2304_12229.erratum_ouronedimhull_clause_ii_counterexample`: Theorem 4
   (`main.tex:283-290`) asserts global uniqueness over `1 ≤ j ≤ t` (always
   impossible by parity) and omits `α^{i_j} ∉ T₁` / `α^{-i_j} ∉ T₁` in clause (ii).
5. `Papers.arxiv_2304_12229.erratum_arbitrary_length_hull_counterexample`: Theorem 5
   (arbitrary-length hull theorem, `main.tex:342-350`) omits disjointness `Disjoint T₁ T₂`,
   falsified on `GaloisField 2 2` at length `3`.
-/

public section

namespace Papers.arxiv_2304_12229

open Finset Polynomial TauCeti InformationTheory PaperLib PaperLib.InformationTheory

section LocalWitnessHelpers

private lemma exists_omega_galoisField_two_two :
    ∃ ω : GaloisField 2 2, ω ≠ 0 ∧ ω ≠ 1 ∧ ω ^ 3 = 1 ∧ ω ^ 2 + ω + 1 = 0 := by
  classical
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let _ : Fintype (GaloisField 2 2) := Fintype.ofFinite (GaloisField 2 2)
  have hcard : Fintype.card (GaloisField 2 2) = 4 := by
    rw [← Nat.card_eq_fintype_card, GaloisField.card 2 2 (by decide)]; norm_num
  have hlt : ({0, 1} : Finset (GaloisField 2 2)).card <
      (Finset.univ : Finset (GaloisField 2 2)).card := by
    have hle : ({0, 1} : Finset (GaloisField 2 2)).card ≤ 2 := Finset.card_le_two
    rw [Finset.card_univ, hcard]; omega
  obtain ⟨ω, -, hω_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hω_not
  have hω3 : ω ^ 3 = 1 := by
    have hp := FiniteField.pow_card_sub_one_eq_one ω hω_not.1
    rwa [hcard] at hp
  have hfac : (ω - 1) * (ω ^ 2 + ω + 1) = 0 := by
    calc (ω - 1) * (ω ^ 2 + ω + 1) = ω ^ 3 - 1 := by ring
      _ = 0 := sub_eq_zero.mpr hω3
  exact ⟨ω, hω_not.1, hω_not.2, hω3, (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hω_not.2)⟩

private lemma isPrimitiveRoot_three_of_omega {ω : GaloisField 2 2} (hω1 : ω ≠ 1) (hω3 : ω ^ 3 = 1) :
    IsPrimitiveRoot ω 3 :=
  { pow_eq_one := hω3
    dvd_of_pow_eq_one := fun l hl ↦ by
      have hl_mod : ω ^ (l % 3) = 1 := by
        calc ω ^ (l % 3)
          _ = (ω ^ 3) ^ (l / 3) * ω ^ (l % 3) := by rw [hω3, one_pow, one_mul]
          _ = ω ^ l := by rw [← pow_mul, ← pow_add, Nat.div_add_mod l 3]
          _ = 1 := hl
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ (Nat.mod_lt l (by decide : 0 < 3))) with
        hlt2 | h2
      · rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hlt2) with hlt1 | h1
        · exact Nat.dvd_of_mod_eq_zero (Nat.lt_one_iff.mp hlt1)
        · rw [h1, pow_one] at hl_mod
          exact absurd hl_mod hω1
      · rw [h2] at hl_mod
        exact absurd (by
          calc ω = ω * 1 := (mul_one ω).symm
            _ = ω * ω ^ 2 := by rw [hl_mod]
            _ = ω ^ 3 := by ring
            _ = 1 := hω3) hω1 }

private lemma galoisField_two_two_card {inst : Fintype (GaloisField 2 2)} :
    Fintype.card (GaloisField 2 2) = 4 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  rw [Fintype.card_eq_nat_card, GaloisField.card 2 2 (by decide)]
  norm_num

private lemma isNormSelfReciprocal_X_sub_one (F : Type*) [Field F] :
    (X - 1 : F[X]).IsNormSelfReciprocal := by
  have h1 : (X - 1 : F[X]) = X - Polynomial.C (1 : F) := by simp only [C_1]
  have hc0 : (X - 1 : F[X]).coeff 0 ≠ 0 := by simp
  have hmon_rec : (X - 1 : F[X]).reciprocal.Monic := Polynomial.monic_reciprocal hc0
  have hdeg_rec : (X - 1 : F[X]).reciprocal.natDegree = 1 := by
    rw [Polynomial.natDegree_reciprocal hc0, h1, natDegree_X_sub_C]
  have haev : Polynomial.aeval (1 : F) (X - 1 : F[X]).reciprocal = 0 := by
    rw [Polynomial.aeval_reciprocal_eq_zero_iff hc0 one_ne_zero, inv_one]
    simp
  have hroot : (X - 1 : F[X]).reciprocal.IsRoot (1 : F) := by simpa [IsRoot.def] using haev
  have heq : (X - 1 : F[X]).reciprocal = X - Polynomial.C (1 : F) :=
    Polynomial.eq_of_monic_of_dvd_of_natDegree_le (monic_X_sub_C (1 : F)) hmon_rec
      (dvd_iff_isRoot.mpr hroot) (by rw [hdeg_rec, natDegree_X_sub_C])
  rw [Polynomial.isNormSelfReciprocal_iff]
  exact ⟨hc0, by rw [heq, h1]⟩

private lemma zmod_three_cases (x : ZMod 3) : x = 0 ∨ x = 1 ∨ x = 2 := by
  match x with
  | ⟨0, _⟩ => exact Or.inl rfl
  | ⟨1, _⟩ => exact Or.inr (Or.inl rfl)
  | ⟨2, _⟩ => exact Or.inr (Or.inr rfl)

private lemma cyclotomicCoset_three_four_eq (l : ZMod 3) :
    ZMod.cyclotomicCoset 3 4 l = {l} := by
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_singleton]
  have h4 : ((4 : ℕ) : ZMod 3) = 1 := by decide
  simp_rw [h4, one_pow, mul_one]
  exact ⟨fun ⟨_, hk⟩ ↦ hk, fun hx ↦ ⟨0, hx⟩⟩

private lemma cyclotomicCosetLeaders_three_four_eq :
    ZMod.cyclotomicCosetLeaders 3 4 = ({0, 1, 2} : Finset (ZMod 3)) := by
  have hL := ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders 3 4 (by decide)
  ext a
  have ha_mem : a ∈ ZMod.cyclotomicCosetLeaders 3 4 := by
    obtain ⟨l, ⟨hlL, hl_coset⟩, _⟩ :=
      (ZMod.isCyclotomicTransversal_iff 3 4 _).mp hL a
    rw [cyclotomicCoset_three_four_eq a, Finset.mem_singleton] at hl_coset
    exact hl_coset ▸ hlL
  have h012 : a ∈ ({0, 1, 2} : Finset (ZMod 3)) := by
    rcases zmod_three_cases a with rfl | rfl | rfl <;> decide
  exact ⟨fun _ ↦ h012, fun _ ↦ ha_mem⟩

private lemma cyclotomicCoset_three_two_one_eq :
    ZMod.cyclotomicCoset 3 2 1 = ({1, 2} : Finset (ZMod 3)) := by
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hpow : ((2 : ℕ) : ZMod 3) ^ k = ((2 : ℕ) : ZMod 3) ^ (k % 2) := by
      conv_lhs => rw [← Nat.div_add_mod k 2]
      rw [pow_add, pow_mul, show ((2 : ℕ) : ZMod 3) ^ 2 = 1 by decide, one_pow, one_mul]
    rw [one_mul, hpow]
    rcases Nat.mod_two_eq_zero_or_one k with hk0 | hk1
    · left; rw [hk0, pow_zero]
    · right; rw [hk1, pow_one]; decide
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by decide⟩

private lemma cyclotomicCoset_seven_two_one_eq :
    ZMod.cyclotomicCoset 7 2 1 = ({1, 2, 4} : Finset (ZMod 7)) := by
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hpow : ((2 : ℕ) : ZMod 7) ^ k = ((2 : ℕ) : ZMod 7) ^ (k % 3) := by
      conv_lhs => rw [← Nat.div_add_mod k 3]
      rw [pow_add, pow_mul, show ((2 : ℕ) : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
    rw [one_mul, hpow]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · left; rw [h0, pow_zero]
    · right; left; rw [h1, pow_one]; rfl
    · right; right; rw [h2]; decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

private lemma cyclotomicCoset_seven_two_neg_one_eq :
    ZMod.cyclotomicCoset 7 2 (-1) = ({6, 5, 3} : Finset (ZMod 7)) := by
  ext x
  rw [ZMod.mem_cyclotomicCoset, Finset.mem_insert, Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨k, rfl⟩
    have hpow : ((2 : ℕ) : ZMod 7) ^ k = ((2 : ℕ) : ZMod 7) ^ (k % 3) := by
      conv_lhs => rw [← Nat.div_add_mod k 3]
      rw [pow_add, pow_mul, show ((2 : ℕ) : ZMod 7) ^ 3 = 1 by decide, one_pow, one_mul]
    rw [hpow]
    have hmod : k % 3 = 0 ∨ k % 3 = 1 ∨ k % 3 = 2 := by omega
    rcases hmod with h0 | h1 | h2
    · left; rw [h0, pow_zero, mul_one]; decide
    · right; left; rw [h1, pow_one]; decide
    · right; right; rw [h2]; decide
  · rintro (rfl | rfl | rfl)
    · exact ⟨0, by decide⟩
    · exact ⟨1, by decide⟩
    · exact ⟨2, by decide⟩

private lemma one_mem_cyclotomicCosetLeaders_seven_two :
    (1 : ZMod 7) ∈ ZMod.cyclotomicCosetLeaders 7 2 := by
  rw [ZMod.mem_cyclotomicCosetLeaders_iff]
  refine ⟨1, ?_⟩
  have hmem := ZMod.cyclotomicCosetLeader_mem 7 2 1
  have hle := ZMod.cyclotomicCosetLeader_val_le 7 2 (ZMod.self_mem_cyclotomicCoset 7 2 1)
  rw [cyclotomicCoset_seven_two_one_eq, Finset.mem_insert, Finset.mem_insert,
    Finset.mem_singleton] at hmem
  rcases hmem with h1 | h2 | h4
  · exact h1
  · exfalso; rw [h2] at hle; exact absurd hle (by decide)
  · exfalso; rw [h4] at hle; exact absurd hle (by decide)

private lemma neg_one_not_mem_cyclotomicCosetLeaders_seven_two :
    (-1 : ZMod 7) ∉ ZMod.cyclotomicCosetLeaders 7 2 := by
  rw [ZMod.mem_cyclotomicCosetLeaders_iff]
  rintro ⟨a, ha⟩
  have hcoset : ZMod.cyclotomicCoset 7 2 (-1) = ZMod.cyclotomicCoset 7 2 a := by
    have hmem : (-1 : ZMod 7) ∈ ZMod.cyclotomicCoset 7 2 a :=
      ha ▸ ZMod.cyclotomicCosetLeader_mem 7 2 a
    exact ZMod.cyclotomicCoset_eq_of_mem (by decide : (2 : ℕ).Coprime 7) hmem
  have hlead_eq : ZMod.cyclotomicCosetLeader 7 2 (-1) = (-1 : ZMod 7) :=
    ((ZMod.cyclotomicCosetLeader_eq_iff (by decide : (2 : ℕ).Coprime 7)).mpr hcoset).trans ha
  have h3_mem : (3 : ZMod 7) ∈ ZMod.cyclotomicCoset 7 2 (-1) := by
    rw [cyclotomicCoset_seven_two_neg_one_eq]
    decide
  have hle := ZMod.cyclotomicCosetLeader_val_le 7 2 h3_mem
  rw [hlead_eq] at hle
  exact absurd hle (by decide)

private lemma galoisField_two_two_lcd_setup :
    let _ := Fintype.ofFinite (GaloisField 2 2)
    let _ := Classical.decEq (GaloisField 2 2)
    let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
    ∃ (ω : GaloisField 2 2) (C : LinearCode (GaloisField 2 2) (Fin 3)),
      IsPrimitiveRoot ω 3 ∧
      ZMod.IsCyclotomicTransversal 3 (Fintype.card (GaloisField 2 2)) L ∧
      IsCyclicCode C ∧ C.IsLCD ∧
      basicDualZero 3 ω L C = {ω, ω ^ 2} ∧
      ω ≠ ω ^ 2 ∧
      (1 : GaloisField 2 2) ∉ ({ω, ω ^ 2} : Finset (GaloisField 2 2)) := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  let _ := Classical.decEq (GaloisField 2 2)
  obtain ⟨ω, _, hω1, hω3, hω2⟩ := exists_omega_galoisField_two_two
  have hω := isPrimitiveRoot_three_of_omega hω1 hω3
  have hq : Fintype.card (GaloisField 2 2) = 4 := galoisField_two_two_card
  have hcop : (Fintype.card (GaloisField 2 2)).Coprime 3 := by rw [hq]; decide
  let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
  have hL : ZMod.IsCyclotomicTransversal 3 (Fintype.card (GaloisField 2 2)) L :=
    ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2)) hcop
  let g : (GaloisField 2 2)[X] := X - 1
  have hg_mon : g.Monic := by simpa only [g, C_1] using monic_X_sub_C (1 : GaloisField 2 2)
  have hg_dvd : g ∣ X ^ 3 - 1 := by
    simpa only [g, C_1] using
      dvd_iff_isRoot.mpr (by simp : (X ^ 3 - 1 : (GaloisField 2 2)[X]).IsRoot 1)
  let C : LinearCode (GaloisField 2 2) (Fin 3) := cyclicCodeOfGenPoly 3 g
  have hC : IsCyclicCode C := isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  have hg_eq : genPoly 3 C = g := genPoly_eq_of_monic_of_dvd hg_mon hg_dvd
  have hC_lcd : C.IsLCD := by
    refine (remark_lcd_self_reciprocal hcop hC).2.2.mpr ?_
    rw [hg_eq]
    exact isNormSelfReciprocal_X_sub_one (GaloisField 2 2)
  have hrec_par : (parityCheckPoly 3 C).reciprocal = parityCheckPoly 3 C :=
    reciprocal_parityCheckPoly_eq_of_isLCD hcop hC hC_lcd
  have hpar_eq : parityCheckPoly 3 C = (X - Polynomial.C ω) * (X - Polynomial.C (ω ^ 2)) := by
    have hmul : g * parityCheckPoly 3 C = X ^ 3 - 1 := by
      rw [← hg_eq]; exact genPoly_mul_parityCheckPoly hC
    have hmul2 : g * ((X - Polynomial.C ω) * (X - Polynomial.C (ω ^ 2))) = X ^ 3 - 1 := by
      have hsum3 : ω ^ 3 + ω ^ 2 + ω = 0 := by
        calc ω ^ 3 + ω ^ 2 + ω = (ω ^ 2 + ω + 1) * ω := by ring
          _ = 0 := by rw [hω2, zero_mul]
      calc g * ((X - Polynomial.C ω) * (X - Polynomial.C (ω ^ 2)))
        _ = (X - 1) * ((X - Polynomial.C ω) * (X - Polynomial.C (ω ^ 2))) := rfl
        _ = X ^ 3 - Polynomial.C (ω ^ 2 + ω + 1) * X ^ 2 +
            Polynomial.C (ω ^ 3 + ω ^ 2 + ω) * X - Polynomial.C (ω ^ 3) := by
          simp only [map_add, map_pow, map_one]; ring
        _ = X ^ 3 - 1 := by rw [hω2, hsum3, hω3, map_zero, map_one]; ring
    exact mul_left_cancel₀ hg_mon.ne_zero (hmul.trans hmul2.symm)
  have hL_eq : L = {0, 1, 2} := by
    dsimp only [L]; rw [hq, cyclotomicCosetLeaders_three_four_eq]
  have hleaders : basicDualZeroLeaders 3 ω L C = {1, 2} := by
    ext k
    rw [mem_basicDualZeroLeaders_iff, hrec_par, hpar_eq, hL_eq]
    rcases zmod_three_cases k with rfl | rfl | rfl
    · refine ⟨fun ⟨_, hdvd⟩ ↦ absurd hdvd ?_, fun h ↦ absurd h (by decide)⟩
      intro hdvd
      have hr : Polynomial.aeval (ω ^ (0 : ZMod 3).val)
          ((X - Polynomial.C ω) * (X - Polynomial.C (ω ^ 2))) = 0 :=
        Polynomial.aeval_eq_zero_of_dvd_aeval_eq_zero hdvd (minpoly.aeval _ _)
      rw [show (0 : ZMod 3).val = 0 by decide, pow_zero, map_mul, map_sub, map_sub, aeval_X,
        aeval_C, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, mul_eq_zero,
        sub_eq_zero, sub_eq_zero] at hr
      rcases hr with heq | heq
      · exact hω1 heq.symm
      · exact hω.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0) (by decide : 2 < 3) heq.symm
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, ?_⟩⟩
      have haev : Polynomial.aeval ω (X - Polynomial.C ω) = 0 := by
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have heq : minpoly (GaloisField 2 2) (ω ^ (1 : ZMod 3).val) = X - Polynomial.C ω := by
        rw [show (1 : ZMod 3).val = 1 by decide, pow_one]
        exact (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C ω) haev
          (monic_X_sub_C ω)).symm
      rw [heq]
      exact dvd_mul_right _ _
    · refine ⟨fun _ ↦ by decide, fun _ ↦ ⟨by decide, ?_⟩⟩
      have haev : Polynomial.aeval (ω ^ 2) (X - Polynomial.C (ω ^ 2)) = 0 := by
        rw [map_sub, aeval_X, aeval_C, Algebra.algebraMap_self, RingHom.id_apply, sub_self]
      have heq : minpoly (GaloisField 2 2) (ω ^ (2 : ZMod 3).val) = X - Polynomial.C (ω ^ 2) := by
        rw [show (2 : ZMod 3).val = 2 by decide]
        exact (minpoly.eq_of_irreducible_of_monic (irreducible_X_sub_C (ω ^ 2)) haev
          (monic_X_sub_C (ω ^ 2))).symm
      rw [heq]
      exact dvd_mul_left _ _
  have hbz : basicDualZero 3 ω L C = {ω, ω ^ 2} := by
    ext z
    rw [mem_basicDualZero_iff, hleaders]
    simp only [Finset.mem_insert, Finset.mem_singleton, exists_eq_or_imp, exists_eq_left,
      show (1 : ZMod 3).val = 1 by decide, pow_one, show (2 : ZMod 3).val = 2 by decide]
    tauto
  have hω_ne_2 : ω ≠ ω ^ 2 := fun heq ↦ by
    have h12 : (1 : ZMod 3) = (2 : ZMod 3) :=
      ZMod.val_injective 3 (hω.pow_inj (by decide : 1 < 3) (by decide : 2 < 3) (by
        rw [show (1 : ZMod 3).val = 1 by decide, show (2 : ZMod 3).val = 2 by decide, pow_one]
        exact heq))
    exact absurd h12 (by decide)
  have h1_not : (1 : GaloisField 2 2) ∉ ({ω, ω ^ 2} : Finset (GaloisField 2 2)) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
    exact ⟨hω1.symm, fun h ↦ hω.pow_ne_one_of_pos_of_lt (by decide : (2 : ℕ) ≠ 0)
      (by decide : 2 < 3) h.symm⟩
  exact ⟨ω, C, hω, hL, hC, hC_lcd, hbz, hω_ne_2, h1_not⟩

end LocalWitnessHelpers

section ErrataCounterexamples

/-- **Counterexample to literal Eq. (2) (`main.tex:122-125`)**: over
`F = GaloisField 2 2` at length `n = 3` (`q = 4`, `gcd(3, 4) = 1`), `L = {0, 1, 2}` splits into
`L₁ = {0}` and `L₂ = {1, 2}`, so taking the product `∏ l ∈ L₂, m_l * m_l^*` produces a
polynomial of degree `5 ≠ 3`. -/
theorem erratum_eq_rewritten_counterexample :
    ∃ (ω : GaloisField 2 2), IsPrimitiveRoot ω 3 ∧
      let _ := Fintype.ofFinite (GaloisField 2 2)
      let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
      let _ := Classical.decPred fun l : ZMod 3 ↦
        ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l =
          ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-l)
      let L₁ := L.filter fun l ↦
        ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l =
          ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-l)
      let L₂ := L \ L₁
      ZMod.IsCyclotomicTransversal 3 (Fintype.card (GaloisField 2 2)) L ∧
        (X ^ 3 - 1 : (GaloisField 2 2)[X]) ≠
          (∏ l ∈ L₁, minpoly (GaloisField 2 2) (ω ^ l.val)) *
            ∏ l ∈ L₂,
              minpoly (GaloisField 2 2) (ω ^ l.val) *
                (minpoly (GaloisField 2 2) (ω ^ l.val)).reciprocal := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  obtain ⟨ω, _, hω1, hω3, _⟩ := exists_omega_galoisField_two_two
  have hω := isPrimitiveRoot_three_of_omega hω1 hω3
  have hq : Fintype.card (GaloisField 2 2) = 4 := galoisField_two_two_card
  have hcop : (Fintype.card (GaloisField 2 2)).Coprime 3 := by rw [hq]; decide
  have hL : ZMod.IsCyclotomicTransversal 3 (Fintype.card (GaloisField 2 2))
      (ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))) :=
    ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2)) hcop
  refine ⟨ω, hω, hL, fun heq ↦ ?_⟩
  let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
  let _ := Classical.decPred fun l : ZMod 3 ↦
    ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l =
      ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-l)
  let L₁ := L.filter fun l ↦
    ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l =
      ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-l)
  let L₂ := L \ L₁
  have hmon : ∀ l : ZMod 3, (minpoly (GaloisField 2 2) (ω ^ l.val)).Monic := fun l ↦
    minpoly.monic (IsIntegral.pow (Algebra.IsIntegral.isIntegral _) _)
  have hc0 : ∀ l : ZMod 3, (minpoly (GaloisField 2 2) (ω ^ l.val)).coeff 0 ≠ 0 := fun l ↦ by
    have hdvd : minpoly (GaloisField 2 2) (ω ^ l.val) ∣ X ^ 3 - 1 := by
      refine minpoly.dvd _ _ ?_
      rw [map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, hω.pow_eq_one,
        one_pow, sub_self]
    exact Polynomial.coeff_zero_ne_zero_of_dvd_X_pow_sub_one hdvd
  have hmon_rec : ∀ l : ZMod 3, (minpoly (GaloisField 2 2) (ω ^ l.val)).reciprocal.Monic :=
    fun l ↦ Polynomial.monic_reciprocal (hc0 l)
  have hcoset_eq : ∀ l : ZMod 3,
      ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l = {l} := fun l ↦ by
    rw [hq]; exact cyclotomicCoset_three_four_eq l
  have hdeg_min : ∀ l : ZMod 3, (minpoly (GaloisField 2 2) (ω ^ l.val)).natDegree = 1 :=
    fun l ↦ by
      rw [FiniteField.natDegree_minpoly_pow_val hω l, hcoset_eq l, Finset.card_singleton]
  have hdeg_rec : ∀ l : ZMod 3,
      (minpoly (GaloisField 2 2) (ω ^ l.val)).reciprocal.natDegree = 1 := fun l ↦ by
    rw [Polynomial.natDegree_reciprocal (hc0 l), hdeg_min l]
  have hdeg_lhs : (X ^ 3 - 1 : (GaloisField 2 2)[X]).natDegree = 3 := by
    simpa only [C_1] using natDegree_X_pow_sub_C (n := 3) (1 : GaloisField 2 2)
  have hL_eq : L = {0, 1, 2} := by
    dsimp only [L]
    rw [hq, cyclotomicCosetLeaders_three_four_eq]
  have hL₁_eq : L₁ = {0} := by
    ext l
    simp only [L₁, Finset.mem_filter, hL_eq, hcoset_eq l, hcoset_eq (-l),
      Finset.singleton_inj, Finset.mem_singleton]
    rcases zmod_three_cases l with rfl | rfl | rfl <;> decide
  have hL₂_eq : L₂ = {1, 2} := by
    dsimp only [L₂]
    rw [hL_eq, hL₁_eq]
    decide
  have hcard1 : L₁.card = 1 := by rw [hL₁_eq, Finset.card_singleton]
  have hcard2 : L₂.card = 2 := by rw [hL₂_eq]; decide
  have hP1_mon : (∏ l ∈ L₁, minpoly (GaloisField 2 2) (ω ^ l.val)).Monic :=
    monic_prod_of_monic _ _ fun l _ ↦ hmon l
  have hP2_mon : (∏ l ∈ L₂, minpoly (GaloisField 2 2) (ω ^ l.val) *
      (minpoly (GaloisField 2 2) (ω ^ l.val)).reciprocal).Monic :=
    monic_prod_of_monic _ _ fun l _ ↦ (hmon l).mul (hmon_rec l)
  have hdeg_eq := congrArg natDegree heq
  rw [hdeg_lhs, natDegree_mul hP1_mon.ne_zero hP2_mon.ne_zero,
    natDegree_prod_of_monic _ _ (fun l _ ↦ hmon l),
    natDegree_prod_of_monic _ _ (fun l _ ↦ (hmon l).mul (hmon_rec l))] at hdeg_eq
  simp_rw [hdeg_min, natDegree_mul (hmon _).ne_zero (hmon_rec _).ne_zero, hdeg_min, hdeg_rec,
    Finset.sum_const, smul_eq_mul, hcard1, hcard2] at hdeg_eq
  omega

/-- **Counterexample to literal Theorem 1 (`main.tex:145-150`)**: over `ZMod 2`
in `GaloisField 2 2` (`q = 2, m = 2, n = 3`), choosing `t = 2`, exponents `k = ![1, 3]`, and
nonzero coefficient vector `lam = ![0, lam₀]` (with `lam₀ ≠ 0` satisfying `Tr(lam₀ * x^3) = 0`)
gives identically zero trace `Tr_{4/2}(lam₀ x^3 + 0 x^1) = 0` for all `x`, yet `|B_1| = 2` does not
satisfy `|B_1| < m = 2`. -/
theorem erratum_thm_zerotrace_counterexample :
    ∃ (k : Fin 2 → ℕ) (lam : Fin 2 → GaloisField 2 2),
      (∀ j, 0 < k j) ∧
      (Pairwise fun j₁ j₂ ↦
        Disjoint
          (ZMod.cyclotomicCoset (Fintype.card (ZMod 2) ^
            Module.finrank (ZMod 2) (GaloisField 2 2) - 1) (Fintype.card (ZMod 2)) (k j₁))
          (ZMod.cyclotomicCoset (Fintype.card (ZMod 2) ^
            Module.finrank (ZMod 2) (GaloisField 2 2) - 1) (Fintype.card (ZMod 2)) (k j₂))) ∧
      lam ≠ 0 ∧
      (∀ x : GaloisField 2 2,
        Algebra.trace (ZMod 2) (GaloisField 2 2) (∑ j : Fin 2, lam j * x ^ k j) = 0) ∧
      ¬ ∀ j : Fin 2,
        (ZMod.cyclotomicCoset (Fintype.card (ZMod 2) ^
          Module.finrank (ZMod 2) (GaloisField 2 2) - 1)
          (Fintype.card (ZMod 2)) (k j)).card < Module.finrank (ZMod 2) (GaloisField 2 2) := by
  obtain ⟨lam₀, hlam0_ne, htr⟩ :=
    FiniteField.exists_ne_zero_forall_trace_mul_pow_eq_zero_galoisField_two_two
  let k : Fin 2 → ℕ := ![1, 3]
  let lam : Fin 2 → GaloisField 2 2 := ![0, lam₀]
  have hq : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hm : Module.finrank (ZMod 2) (GaloisField 2 2) = 2 := GaloisField.finrank 2 two_ne_zero
  have hB1 : ZMod.cyclotomicCoset 3 2 1 = ({1, 2} : Finset (ZMod 3)) :=
    cyclotomicCoset_three_two_one_eq
  have hB3 : ZMod.cyclotomicCoset 3 2 3 = ({0} : Finset (ZMod 3)) := by
    rw [show (3 : ZMod 3) = 0 by decide, ZMod.cyclotomicCoset_zero 3 2]
  have hdisj13 : Disjoint (ZMod.cyclotomicCoset 3 2 1) (ZMod.cyclotomicCoset 3 2 3) := by
    rw [hB1, hB3]
    decide
  refine ⟨k, lam, fun j ↦ by fin_cases j <;> decide, ?_, ?_, ?_, ?_⟩
  · intro j₁ j₂ hne
    rw [hq, hm]
    fin_cases j₁ <;> fin_cases j₂
    · exact absurd rfl hne
    · exact hdisj13
    · exact hdisj13.symm
    · exact absurd rfl hne
  · intro h0
    exact hlam0_ne (congrFun h0 1)
  · intro x
    rw [Fin.sum_univ_two]
    dsimp only [k, lam, Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [zero_mul, zero_add]
    exact htr x
  · intro hlt
    have h0 := hlt 0
    rw [hq, hm] at h0
    dsimp only [k, Matrix.cons_val_zero] at h0
    change (ZMod.cyclotomicCoset 3 2 1).card < 2 at h0
    rw [hB1] at h0
    exact absurd h0 (by decide)

/-- **Counterexample to literal minimal-leader wording of Theorem 2
(`main.tex:154-156`)**:
for `F = ZMod 2`, `n = 7 = 2 ^ 3 - 1`, and canonical minimal coset leaders `B(7, 2) = {0, 1, 3}`,
the cyclic code `C = cyclicCodeOfGenPoly 7 (X - 1)` is LCD, yet `1 ∈ basicDualZeroLeaders 7 α L C`
satisfies `B_1 ≠ B_{-1}` and `α ^ (-1 : ZMod 7).val ∉ basicDualZero 7 α L C`. -/
theorem erratum_thm_lcd_minimal_leaders_counterexample :
    ∃ (E : Type) (_ : Field E) (_ : Fintype E) (_ : Algebra (ZMod 2) E) (α : E),
      Module.finrank (ZMod 2) E = 3 ∧
      7 = Fintype.card (ZMod 2) ^ Module.finrank (ZMod 2) E - 1 ∧
      IsPrimitiveRoot α 7 ∧
      let L := ZMod.cyclotomicCosetLeaders 7 (Fintype.card (ZMod 2))
      ZMod.IsCyclotomicTransversal 7 (Fintype.card (ZMod 2)) L ∧
      ∃ C : LinearCode (ZMod 2) (Fin 7),
        IsCyclicCode C ∧ C.IsLCD ∧
          ∃ l ∈ basicDualZeroLeaders 7 α L C,
            ZMod.cyclotomicCoset 7 (Fintype.card (ZMod 2)) l ≠
              ZMod.cyclotomicCoset 7 (Fintype.card (ZMod 2)) (-l) ∧
            α ^ (-l).val ∉ basicDualZero 7 α L C := by
  obtain ⟨E, _, _, _, α, hfin, hα⟩ := exists_extension_isPrimitiveRoot (ZMod 2) (by decide : 1 ≤ 3)
  have h2 : Fintype.card (ZMod 2) = 2 := ZMod.card 2
  have hn : Fintype.card (ZMod 2) ^ 3 - 1 = 7 := by rw [h2]; decide
  have hα7 : IsPrimitiveRoot α 7 := hn ▸ hα
  have hcop : (Fintype.card (ZMod 2)).Coprime 7 := by rw [h2]; decide
  let L := ZMod.cyclotomicCosetLeaders 7 (Fintype.card (ZMod 2))
  have hL : ZMod.IsCyclotomicTransversal 7 (Fintype.card (ZMod 2)) L :=
    ZMod.isCyclotomicTransversal_cyclotomicCosetLeaders 7 (Fintype.card (ZMod 2)) hcop
  let g : (ZMod 2)[X] := X - 1
  have hg_mon : g.Monic := by simpa only [g, C_1] using monic_X_sub_C (1 : ZMod 2)
  have hg_dvd : g ∣ X ^ 7 - 1 := by
    simpa only [g, C_1] using dvd_iff_isRoot.mpr (by simp : (X ^ 7 - 1 : (ZMod 2)[X]).IsRoot 1)
  let C : LinearCode (ZMod 2) (Fin 7) := cyclicCodeOfGenPoly 7 g
  have hC : IsCyclicCode C := isCyclicCode_cyclicCodeOfGenPoly hg_dvd
  have hg_eq : genPoly 7 C = g := genPoly_eq_of_monic_of_dvd hg_mon hg_dvd
  have hC_lcd : C.IsLCD := by
    refine (remark_lcd_self_reciprocal hcop hC).2.2.mpr ?_
    rw [hg_eq]
    exact isNormSelfReciprocal_X_sub_one (ZMod 2)
  have hrec_par : (parityCheckPoly 7 C).reciprocal = parityCheckPoly 7 C :=
    reciprocal_parityCheckPoly_eq_of_isLCD hcop hC hC_lcd
  have hpar_root : Polynomial.aeval (α ^ (1 : ZMod 7).val) (parityCheckPoly 7 C) = 0 := by
    have hmul : g * parityCheckPoly 7 C = X ^ 7 - 1 := by
      rw [← hg_eq]; exact genPoly_mul_parityCheckPoly hC
    have hmul0 : Polynomial.aeval (α ^ (1 : ZMod 7).val) (g * parityCheckPoly 7 C) = 0 := by
      rw [hmul, map_sub, map_pow, aeval_X, map_one, ← pow_mul, mul_comm, pow_mul, hα7.pow_eq_one,
        one_pow, sub_self]
    rw [map_mul, mul_eq_zero] at hmul0
    have hα1_ne : α ^ (1 : ZMod 7).val ≠ 1 := by
      rw [show (1 : ZMod 7).val = 1 by decide, pow_one]
      exact hα7.ne_one (by decide)
    refine hmul0.resolve_left fun hg0 ↦ hα1_ne ?_
    dsimp only [g] at hg0
    rw [map_sub, aeval_X, map_one] at hg0
    exact sub_eq_zero.mp hg0
  have h1L : (1 : ZMod 7) ∈ L := by
    dsimp only [L]; rw [h2]; exact one_mem_cyclotomicCosetLeaders_seven_two
  have h1B : (1 : ZMod 7) ∈ basicDualZeroLeaders 7 α L C := by
    rw [mem_basicDualZeroLeaders_iff, hrec_par]
    exact ⟨h1L, minpoly.dvd _ _ hpar_root⟩
  have hneq : ZMod.cyclotomicCoset 7 (Fintype.card (ZMod 2)) 1 ≠
      ZMod.cyclotomicCoset 7 (Fintype.card (ZMod 2)) (-1) := by
    rw [h2, cyclotomicCoset_seven_two_one_eq, cyclotomicCoset_seven_two_neg_one_eq]
    decide
  have hnot : α ^ (-(1 : ZMod 7)).val ∉ basicDualZero 7 α L C := by
    intro hmem
    obtain ⟨l', hl'B, heq⟩ := mem_basicDualZero_iff.mp hmem
    have hl'L : l' ∈ L := basicDualZeroLeaders_subset 7 α L C hl'B
    have hl'eq : l' = (-1 : ZMod 7) := ZMod.pow_val_injective hα7 heq
    have hnegL : (-1 : ZMod 7) ∈ L := hl'eq ▸ hl'L
    dsimp only [L] at hnegL
    rw [h2] at hnegL
    exact neg_one_not_mem_cyclotomicCosetLeaders_seven_two hnegL
  exact ⟨E, inferInstance, inferInstance, inferInstance, α, hfin,
    by rw [hfin, hn], hα7, hL, C, hC, hC_lcd, ⟨1, h1B, hneq, hnot⟩⟩

/-- **Refutation of Theorem 4 clause (i) (`main.tex:287`)**: in every
transversal `L` (`q.Coprime n`), the set of leaders with `|B_l| = 1` and `Disjoint B_l B_{-l}`
has even cardinality, so a unique such leader `1 ≤ j ≤ t` can never exist. -/
theorem erratum_ouronedimhull_clause_i_always_false {n q : ℕ} [NeZero n] (hcop : q.Coprime n)
    {L : Finset (ZMod n)} (hL : ZMod.IsCyclotomicTransversal n q L) :
    ¬ ∃! l, l ∈ L ∧ (ZMod.cyclotomicCoset n q l).card = 1 ∧
      Disjoint (ZMod.cyclotomicCoset n q l) (ZMod.cyclotomicCoset n q (-l)) := by
  rintro ⟨l, ⟨hlL, hcard1, hdisj⟩, huniq⟩
  let d_inst := Classical.decPred fun k : ZMod n ↦
    (ZMod.cyclotomicCoset n q k).card = 1 ∧
      Disjoint (ZMod.cyclotomicCoset n q k) (ZMod.cyclotomicCoset n q (-k))
  set S := @Finset.filter (ZMod n) _ d_inst L
  have hS : S = {l} := by
    ext k
    rw [@Finset.mem_filter _ _ d_inst, Finset.mem_singleton]
    exact ⟨fun hk ↦ huniq k hk, fun hk ↦ hk ▸ ⟨hlL, hcard1, hdisj⟩⟩
  have heven : Even S.card := by
    convert ZMod.even_card_filter_card_eq_one_and_disjoint hcop hL
  rw [hS, Finset.card_singleton] at heven
  exact absurd heven (by decide)

/-- **Non-vacuous counterexample to Theorem 4 clause (i) (`main.tex:283-290`)**:
over `F = GaloisField 2 2` (`m = 1`, `n = 4^1 - 1 = 3`), there exists a cyclic code `C` with
`C.IsOneDimHull` (`h(C) = 1`), yet clause (i) fails for every transversal `L`. -/
theorem erratum_ouronedimhull_nonempty_counterexample :
    ∃ C : LinearCode (GaloisField 2 2) (Fin (4 ^ 1 - 1)),
      IsCyclicCode C ∧ C.IsOneDimHull ∧
      ∀ L : Finset (ZMod 3), ZMod.IsCyclotomicTransversal 3 4 L →
        ¬ ∃! l, l ∈ L ∧ (ZMod.cyclotomicCoset 3 4 l).card = 1 ∧
          Disjoint (ZMod.cyclotomicCoset 3 4 l) (ZMod.cyclotomicCoset 3 4 (-l)) := by
  obtain ⟨C, hC, h1⟩ := exists_isOneDimHull_cyclicCode_galoisField_two_two
  exact ⟨C, hC, h1, fun L hL ↦ erratum_ouronedimhull_clause_i_always_false (by decide) hL⟩

/-- **Counterexample to Theorem 4 clause (ii) without `α^{i_j} ∉ T₁` /
`α^{-i_j} ∉ T₁` (`main.tex:288`)**: over `F = GaloisField 2 2` at `n = 3 = 4^1 - 1`, taking the
LCD code `C = cyclicCodeOfGenPoly 3 (X - 1)`, `j = 1`, and the strict subset `T₁ = {ω, ω^2} ⊂ T`
satisfies `|B_1| = 1`, `B_1 ∩ B_{-1} = ∅`, `BZ(C^⊥) = T₁ ∪ {ω}`, and `-`-closure of `T₁`,
yet `C.hullDim = 0` (`¬ C.IsOneDimHull`). -/
theorem erratum_ouronedimhull_clause_ii_counterexample :
    ∃ (ω : GaloisField 2 2), IsPrimitiveRoot ω 3 ∧
      let _ := Fintype.ofFinite (GaloisField 2 2)
      let _ := Classical.decEq (GaloisField 2 2)
      let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
      ZMod.IsCyclotomicTransversal 3 (Fintype.card (GaloisField 2 2)) L ∧
      ∃ (C : LinearCode (GaloisField 2 2) (Fin 3)) (T₁ : Finset (GaloisField 2 2)) (l : ZMod 3),
        IsCyclicCode C ∧
        T₁ ⊂ cosetLeaderRoots ω L ∧
        l ∈ L ∧
        (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l).card = 1 ∧
        Disjoint (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l)
          (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-l)) ∧
        basicDualZero 3 ω L C = insert (ω ^ l.val) T₁ ∧
        (∀ h ∈ L, ω ^ h.val ∈ T₁ →
          ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) h =
            ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-h) ∨
          ω ^ (-h).val ∈ T₁) ∧
        ¬ C.IsOneDimHull := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  let _ := Classical.decEq (GaloisField 2 2)
  let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
  obtain ⟨ω, C, hω, hL, hC, hC_lcd, hbz, _, h1_not⟩ := galoisField_two_two_lcd_setup
  have hq : Fintype.card (GaloisField 2 2) = 4 := galoisField_two_two_card
  have hL_eq : L = {0, 1, 2} := by
    dsimp only [L]; rw [hq, cyclotomicCosetLeaders_three_four_eq]
  have hnot1 : ¬ C.IsOneDimHull := by
    rw [Submodule.isOneDimHull_iff_hullDim_eq_one, hC_lcd.hullDim_eq_zero]
    omega
  let T₁ : Finset (GaloisField 2 2) := {ω, ω ^ 2}
  have hT₁_sub : T₁ ⊂ cosetLeaderRoots ω L := by
    refine Finset.ssubset_iff_subset_ne.mpr ⟨fun z hz ↦ ?_, fun heq ↦ ?_⟩
    · have hz' : z ∈ ({ω, ω ^ 2} : Finset (GaloisField 2 2)) := hz
      rw [← hbz] at hz'
      obtain ⟨k, hk, rfl⟩ := mem_basicDualZero_iff.mp hz'
      exact mem_cosetLeaderRoots_iff.mpr ⟨k, basicDualZeroLeaders_subset 3 ω L C hk, rfl⟩
    · have h1_mem : (1 : GaloisField 2 2) ∈ cosetLeaderRoots ω L :=
        mem_cosetLeaderRoots_iff.mpr ⟨0, by rw [hL_eq]; decide, by simp⟩
      exact h1_not (by rw [← heq] at h1_mem; exact h1_mem)
  have h1L : (1 : ZMod 3) ∈ L := by rw [hL_eq]; decide
  have hcard1 : (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) 1).card = 1 := by
    rw [hq, cyclotomicCoset_three_four_eq 1, Finset.card_singleton]
  have hdisj1 : Disjoint (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) 1)
      (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-1)) := by
    rw [hq, cyclotomicCoset_three_four_eq 1, cyclotomicCoset_three_four_eq (-1)]
    decide
  have hpart : basicDualZero 3 ω L C = insert (ω ^ (1 : ZMod 3).val) T₁ := by
    rw [hbz, show (1 : ZMod 3).val = 1 by decide, pow_one]
    exact (Finset.insert_eq_self.mpr (Finset.mem_insert_self ω {ω ^ 2})).symm
  have hclosed : ∀ h ∈ L, ω ^ h.val ∈ T₁ →
      ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) h =
        ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-h) ∨
      ω ^ (-h).val ∈ T₁ := by
    intro h _ hhT₁
    right
    rcases zmod_three_cases h with rfl | rfl | rfl
    · exfalso
      rw [show (0 : ZMod 3).val = 0 by decide, pow_zero] at hhT₁
      exact h1_not hhT₁
    · rw [show (-(1 : ZMod 3)).val = 2 by decide]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [show (-(2 : ZMod 3)).val = 1 by decide, pow_one]
      exact Finset.mem_insert_self _ _
  exact ⟨ω, hω, hL, C, T₁, 1, hC, hT₁_sub, h1L, hcard1, hdisj1, hpart, hclosed, hnot1⟩

/-- **Counterexample to literal Theorem 5 (arbitrary-length hull theorem, `main.tex:342-350`)
without `Disjoint T₁ T₂`**: on the same `GaloisField 2 2` length-`3` LCD code `C` with
`BZ(C^⊥) = {ω, ω^2}`, taking `T₁ = {ω, ω^2}` and `T₂ = {ω}` satisfies `BZ(C^⊥) = T₁ ∪ T₂`
and both conditions (i) and (ii), yet `BZ(Hull(C)^⊥) = ∅ ≠ T₂` and `h(C) = 0 ≠ 1`. -/
theorem erratum_arbitrary_length_hull_counterexample :
    ∃ (ω : GaloisField 2 2), IsPrimitiveRoot ω 3 ∧
      let _ := Fintype.ofFinite (GaloisField 2 2)
      let _ := Classical.decEq (GaloisField 2 2)
      let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
      ZMod.IsCyclotomicTransversal 3 (Fintype.card (GaloisField 2 2)) L ∧
      ∃ (C : LinearCode (GaloisField 2 2) (Fin 3)) (T₁ T₂ : Finset (GaloisField 2 2)),
        IsCyclicCode C ∧
        T₁ ⊆ cosetLeaderRoots ω L ∧
        T₂ ⊆ cosetLeaderRoots ω L ∧
        basicDualZero 3 ω L C = T₁ ∪ T₂ ∧
        (∀ h ∈ L, ω ^ h.val ∈ T₁ →
          ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) h =
            ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-h) ∨
          ω ^ (-h).val ∈ T₁) ∧
        (∀ h ∈ L, ω ^ h.val ∈ T₂ →
          Disjoint (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) h)
            (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-h)) ∧
          ω ^ (-h).val ∉ T₂) ∧
        basicDualZero 3 ω L C.euclideanHull ≠ T₂ ∧
        C.hullDim ≠
          ∑ l ∈ (let _ := Classical.decPred (fun l : ZMod 3 ↦ ω ^ l.val ∈ T₂);
            L.filter (fun l ↦ ω ^ l.val ∈ T₂)),
            (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l).card := by
  let _ := Fintype.ofFinite (GaloisField 2 2)
  let _ := Classical.decEq (GaloisField 2 2)
  let L := ZMod.cyclotomicCosetLeaders 3 (Fintype.card (GaloisField 2 2))
  obtain ⟨ω, C, hω, hL, hC, hC_lcd, hbz, hω_ne_2, h1_not⟩ := galoisField_two_two_lcd_setup
  have hq : Fintype.card (GaloisField 2 2) = 4 := galoisField_two_two_card
  have hL_eq : L = {0, 1, 2} := by
    dsimp only [L]; rw [hq, cyclotomicCosetLeaders_three_four_eq]
  let T₁ : Finset (GaloisField 2 2) := {ω, ω ^ 2}
  let T₂ : Finset (GaloisField 2 2) := {ω}
  have hT₁_sub : T₁ ⊆ cosetLeaderRoots ω L := fun z hz ↦ by
    have hz' : z ∈ ({ω, ω ^ 2} : Finset (GaloisField 2 2)) := hz
    rw [← hbz] at hz'
    obtain ⟨k, hk, rfl⟩ := mem_basicDualZero_iff.mp hz'
    exact mem_cosetLeaderRoots_iff.mpr ⟨k, basicDualZeroLeaders_subset 3 ω L C hk, rfl⟩
  have hT₂_sub : T₂ ⊆ cosetLeaderRoots ω L := fun z hz ↦
    hT₁_sub (Finset.mem_singleton.mp hz ▸ Finset.mem_insert_self ω {ω ^ 2})
  have hunion : basicDualZero 3 ω L C = T₁ ∪ T₂ := by
    rw [hbz, Finset.union_eq_left.mpr
      (Finset.singleton_subset_iff.mpr (Finset.mem_insert_self _ _))]
  have h1_cond : ∀ h ∈ L, ω ^ h.val ∈ T₁ →
      ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) h =
        ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-h) ∨
      ω ^ (-h).val ∈ T₁ := by
    intro h _ hhT₁
    right
    rcases zmod_three_cases h with rfl | rfl | rfl
    · exfalso
      rw [show (0 : ZMod 3).val = 0 by decide, pow_zero] at hhT₁
      exact h1_not hhT₁
    · rw [show (-(1 : ZMod 3)).val = 2 by decide]
      exact Finset.mem_insert_of_mem (Finset.mem_singleton_self _)
    · rw [show (-(2 : ZMod 3)).val = 1 by decide, pow_one]
      exact Finset.mem_insert_self _ _
  have h2_cond : ∀ h ∈ L, ω ^ h.val ∈ T₂ →
      Disjoint (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) h)
        (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) (-h)) ∧
      ω ^ (-h).val ∉ T₂ := by
    intro h _ hhT₂
    have heq_ω : ω ^ h.val = ω := Finset.mem_singleton.mp hhT₂
    have hh1 : h = 1 := ZMod.val_injective 3 (hω.pow_inj h.val_lt (by decide : 1 < 3)
      (by rw [show (1 : ZMod 3).val = 1 by decide, pow_one]; exact heq_ω))
    subst hh1
    refine ⟨?_, ?_⟩
    · rw [hq, cyclotomicCoset_three_four_eq 1, cyclotomicCoset_three_four_eq (-1)]
      decide
    · rw [Finset.mem_singleton, show (-(1 : ZMod 3)).val = 2 by decide]
      exact hω_ne_2.symm
  have hhull0 : C.hullDim = 0 := hC_lcd.hullDim_eq_zero
  have hhull_bot : C.euclideanHull = ⊥ := hC_lcd.euclideanHull_eq_bot
  have hbz_hull_ne : basicDualZero 3 ω L C.euclideanHull ≠ T₂ := by
    intro heq
    have hmem : ω ∈ basicDualZero 3 ω L C.euclideanHull := heq ▸ Finset.mem_singleton_self ω
    obtain ⟨k, hkB, _⟩ := mem_basicDualZero_iff.mp hmem
    have hk_dvd := (mem_basicDualZeroLeaders_iff.mp hkB).2
    have hpar_bot : parityCheckPoly 3 (⊥ : LinearCode (GaloisField 2 2) (Fin 3)) = 1 := by
      have hgen_bot : genPoly 3 (⊥ : LinearCode (GaloisField 2 2) (Fin 3)) = X ^ 3 - 1 := by
        rw [← cyclicCodeOfGenPoly_X_pow_sub_one (R := GaloisField 2 2) (n := 3)]
        exact genPoly_eq_of_monic_of_dvd
          (by simpa only [C_1] using monic_X_pow_sub_C (1 : GaloisField 2 2) (by decide)) dvd_rfl
      rw [parityCheckPoly_def, hgen_bot, EuclideanDomain.div_self
        (by simpa only [C_1] using (monic_X_pow_sub_C (1 : GaloisField 2 2) (by decide)).ne_zero)]
    rw [hhull_bot, hpar_bot, Polynomial.reciprocal_one] at hk_dvd
    have hirr : Irreducible (minpoly (GaloisField 2 2) (ω ^ k.val)) :=
      minpoly.irreducible (IsIntegral.pow (Algebra.IsIntegral.isIntegral _) _)
    exact hirr.not_isUnit (isUnit_of_dvd_one hk_dvd)
  have hdim_ne : C.hullDim ≠
      ∑ l ∈ (let _ := Classical.decPred (fun l : ZMod 3 ↦ ω ^ l.val ∈ T₂);
        L.filter (fun l ↦ ω ^ l.val ∈ T₂)),
        (ZMod.cyclotomicCoset 3 (Fintype.card (GaloisField 2 2)) l).card := by
    rw [hhull0]
    have hfilt : (let _ := Classical.decPred (fun l : ZMod 3 ↦ ω ^ l.val ∈ T₂);
        L.filter (fun l ↦ ω ^ l.val ∈ T₂)) = {1} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_singleton, hL_eq]
      rcases zmod_three_cases k with rfl | rfl | rfl
      · refine ⟨fun ⟨_, hk⟩ ↦ absurd hk ?_, fun h ↦ absurd h (by decide)⟩
        rw [show (0 : ZMod 3).val = 0 by decide, pow_zero, Finset.mem_singleton]
        exact (hω.ne_one (by decide)).symm
      · refine ⟨fun _ ↦ rfl, fun _ ↦ ⟨by decide, ?_⟩⟩
        rw [show (1 : ZMod 3).val = 1 by decide, pow_one]
        exact Finset.mem_singleton_self ω
      · refine ⟨fun ⟨_, hk⟩ ↦ absurd hk ?_, fun h ↦ absurd h (by decide)⟩
        rw [show (2 : ZMod 3).val = 2 by decide, Finset.mem_singleton]
        exact hω_ne_2.symm
    rw [hfilt, Finset.sum_singleton, hq, cyclotomicCoset_three_four_eq 1, Finset.card_singleton]
    decide
  exact ⟨ω, hω, hL, C, T₁, T₂, hC, hT₁_sub, hT₂_sub, hunion, h1_cond, h2_cond, hbz_hull_ne,
    hdim_ne⟩

end ErrataCounterexamples

end Papers.arxiv_2304_12229
