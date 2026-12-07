module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sudhir R. Ghorpade, Rati Ludhani, "On the
   Minimum Distance, Minimum Weight Codewords, and the Dimension of Projective Reed-Muller
   Codes", arXiv:2309.10196 (v2), https://arxiv.org/abs/2309.10196, DOI:
   https://doi.org/10.3934/amc.2023035. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2309_10196.MinimumDistance
public import PaperLib.InformationTheory.Coding.ReedMuller.DgmCharacterization

import Mathlib.FieldTheory.Finite.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Minimum Weight Codewords of Projective Reed-Muller Codes
Formalizes Section 4 of Ghorpade and Ludhani (`arXiv:2309.10196v2`) under standard Lean axioms. -/

public section

namespace Papers.arxiv_2309_10196

open Finset MvPolynomial ReedMuller TauCeti
open scoped BigOperators LinearAlgebra.Projectivization
open Projectivization (map_mk mk_eq_mk_iff' mk_mem_zeroLocus_iff)
private abbrev MvP (F : Type*) [CommSemiring F] (k : ℕ) := MvPolynomial (Fin k) F
private abbrev PP (F : Type*) [DivisionRing F] (m : ℕ) := ℙ F (Fin (m + 1) → F)

/-! ### 1. Minimum-weight codeword predicate and projective cardinality criterion -/

/-- Predicate expressing that `c` is a minimum-weight codeword of a linear code `C`: `c ∈ C`,
`c ≠ 0`, and `hammingNorm c` equals the minimum Hamming distance of `C`. -/
def IsMinWeightCodeword {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) (c : ι → F) : Prop :=
  c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = (C : Set (ι → F)).hammingMinDist

/-- Unfolding equation for `IsMinWeightCodeword`. -/
theorem isMinWeightCodeword_def {F ι : Type*} [Field F] [Fintype ι] [DecidableEq F]
    (C : LinearCode F ι) (c : ι → F) :
    IsMinWeightCodeword C c =
      (c ∈ C ∧ c ≠ 0 ∧ hammingNorm c = (C : Set (ι → F)).hammingMinDist) := by rfl

private lemma minDistFormula_le_pow {q m t s : ℕ} (hq : 1 ≤ q) (htm : t < m) :
    ReedMuller.minDistFormula q m t s ≤ q ^ m := by
  rw [minDistFormula_of_lt htm]
  calc (q - s) * q ^ (m - t - 1) ≤ q * q ^ (m - t - 1) := Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    _ = q ^ (m - t) := by rw [← pow_succ', show m - t - 1 + 1 = m - t by omega]
    _ ≤ q ^ m := Nat.pow_le_pow_right hq (Nat.sub_le m t)

private lemma minDistFormula_le_projCard {q m t s : ℕ} (hq : 1 ≤ q) :
    ReedMuller.minDistFormula q m t s ≤ projCard q (m : ℤ) := by
  rcases lt_or_ge t m with htm | hmt
  · exact (minDistFormula_le_pow hq htm).trans (by
      rw [projCard_natCast]
      exact single_le_sum (fun _ _ ↦ Nat.zero_le _) (mem_range.mpr (Nat.lt_succ_self m)))
  · rw [minDistFormula_of_le hmt]; exact projCard_pos q m

/-- A word `c` is a minimum-weight codeword of `projectiveReedMullerCode F d m` if and only if
it is `codeword F G` for some nonzero `G ∈ projReducedSubmodule F d m` attaining equality in (3.1).
-/
theorem isMinWeightCodeword_projectiveReedMullerCode_iff_card {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    (c : ℙ F (Fin (m + 1) → F) → F) :
    IsMinWeightCodeword (projectiveReedMullerCode F d m) c ↔
      ∃ G ∈ projReducedSubmodule F d m, G ≠ 0 ∧ codeword F G = c ∧
        #(projZeroFinset G) =
          projCard (Fintype.card F) (m : ℤ) - ReedMuller.minDistFormula (Fintype.card F) m t s := by
  have hmin := hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F hd hd_le hd_eq hs
  have hM_le : ReedMuller.minDistFormula (Fintype.card F) m t s ≤
      projCard (Fintype.card F) (m : ℤ) := minDistFormula_le_projCard Fintype.card_pos
  constructor
  · rintro ⟨hc, hc0, hwt⟩
    let G := ((projReducedEvalEquiv F d m).symm ⟨c, hc⟩).1
    have hGm := ((projReducedEvalEquiv F d m).symm ⟨c, hc⟩).2
    have hcw : codeword F G = c := codeword_projReducedEvalEquiv_symm F d m ⟨c, hc⟩
    have hG0 : G ≠ 0 := fun h0 ↦ hc0 (by rw [← hcw, h0, codeword_zero])
    have hsm := card_projZeroFinset_add_hammingNorm (mem_projReducedSubmodule_iff.mp hGm).1
    rw [hcw, hwt, hmin] at hsm
    exact ⟨G, hGm, hG0, hcw, Nat.eq_sub_of_add_eq hsm⟩
  · rintro ⟨G, hGm, hG0, rfl, hcard⟩
    have hcw0 : codeword F G ≠ 0 :=
      mt (codeword_eq_zero_iff_of_mem_projReducedSubmodule hGm).mp hG0
    have hsm := card_projZeroFinset_add_hammingNorm (mem_projReducedSubmodule_iff.mp hGm).1
    exact ⟨codeword_mem_projectiveReedMullerCode (mem_projReducedSubmodule_iff.mp hGm).1, hcw0,
      by rw [hmin]; omega⟩

/-! ### 2. Lemma 4.1 (explicit separating linear form) and Lemma 4.2 (support equivalence) -/

/-- **Lemma 4.1 (`lem:LineLem`)**: for distinct `A ≠ B` in `ℙ^m(F)`, the explicit form
`a_i X_j - a_j X_i` vanishes at `A` and is nonzero at `B`. -/
theorem exists_homog1_mem_notMem_explicit {F : Type*} [Field F] [Fintype F] {m : ℕ}
    {A B : ℙ F (Fin (m + 1) → F)} (hAB : A ≠ B) :
    ∃ L : MvPolynomial (Fin (m + 1)) F,
      L ≠ 0 ∧ L.IsHomogeneous 1 ∧ A ∈ projZeroFinset L ∧ B ∉ projZeroFinset L := by
  have hij : ∃ i j : Fin (m + 1), i < j ∧ A.rep i * B.rep j - A.rep j * B.rep i ≠ 0 := by
    by_contra hall; push Not at hall
    have heq : ∀ i j : Fin (m + 1), A.rep i * B.rep j = A.rep j * B.rep i := fun i j ↦ by
      rcases lt_trichotomy i j with h | rfl | h
      · exact sub_eq_zero.mp (hall i j h)
      · rfl
      · exact (sub_eq_zero.mp (hall j i h)).symm
    obtain ⟨k, hk⟩ := Function.ne_iff.mp A.rep_ne_zero
    have hBk : B.rep k ≠ 0 := fun h0 ↦ B.rep_ne_zero <| funext fun j ↦ by
      have hkj := heq k j; rw [h0, mul_zero, mul_eq_zero] at hkj; exact hkj.resolve_left hk
    let u : Fˣ := Units.mk0 (A.rep k * (B.rep k)⁻¹) (mul_ne_zero hk (inv_ne_zero hBk))
    refine hAB (by
      conv_lhs => rw [← A.mk_rep]
      conv_rhs => rw [← B.mk_rep]
      exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨u, funext fun j ↦ by
        change A.rep k * (B.rep k)⁻¹ * B.rep j = A.rep j
        rw [mul_assoc, mul_comm (B.rep k)⁻¹, ← mul_assoc, heq k j, mul_assoc,
          mul_inv_cancel₀ hBk, mul_one]⟩)
  obtain ⟨i, j, _, hdet⟩ := hij
  let L : MvP F (m + 1) := C (A.rep i) * X j - C (A.rep j) * X i
  have hL1 : L.IsHomogeneous 1 :=
    (isHomogeneous_C_mul_X _ _).sub (isHomogeneous_C_mul_X _ _)
  have hLB : eval B.rep L ≠ 0 := by simpa [L] using hdet
  refine ⟨L, fun h0 ↦ hLB (by rw [h0, map_zero]), hL1, ?_, fun hB ↦ hLB ?_⟩
  · rw [← A.mk_rep, mem_projZeroFinset_iff, mk_mem_zeroLocus_iff (fun _ ↦ hL1)]
    intro _; simp [L, mul_comm]
  · rw [← B.mk_rep, mem_projZeroFinset_iff, mk_mem_zeroLocus_iff (fun _ ↦ hL1)] at hB
    exact hB ()

/-- **Lemma 4.2 (zero-set vs support equivalence)**: for homogeneous `F_poly, G_poly`,
`V(F_poly) = V(G_poly) ↔ supp(c_{F_poly}) = supp(c_{G_poly})`. -/
theorem projZeroFinset_eq_iff_codewordSupport_eq {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {F_poly G_poly : MvPolynomial (Fin (m + 1)) F}
    (hF_hom : F_poly.IsHomogeneous d) (hG_hom : G_poly.IsHomogeneous d) :
    projZeroFinset F_poly = projZeroFinset G_poly ↔
      codewordSupport (codeword F F_poly) = codewordSupport (codeword F G_poly) := by
  classical
  rw [codewordSupport_codeword_eq_sdiff_projZeroFinset hF_hom,
    codewordSupport_codeword_eq_sdiff_projZeroFinset hG_hom]
  exact ⟨fun h ↦ by rw [h], fun h ↦ by
    have := congrArg (Finset.univ \ ·) h
    rwa [Finset.sdiff_sdiff_eq_self (subset_univ _),
      Finset.sdiff_sdiff_eq_self (subset_univ _)] at this⟩

/-- **Lemma 4.2 (support equality vs nonzero scalar multiple)** for a minimum-weight codeword of
`projectiveReedMullerCode F d m`. -/
theorem codewordSupport_eq_iff_exists_smul_of_isMinWeightCodeword {F : Type*} [Field F]
    [Fintype F] [DecidableEq F] {m d : ℕ} {F_poly G_poly : MvPolynomial (Fin (m + 1)) F}
    (hG_hom : G_poly.IsHomogeneous d)
    (hcF : IsMinWeightCodeword (projectiveReedMullerCode F d m) (codeword F F_poly)) :
    codewordSupport (codeword F F_poly) = codewordSupport (codeword F G_poly) ↔
      ∃ lam : F, lam ≠ 0 ∧ codeword F F_poly = codeword F (MvPolynomial.C lam * G_poly) := by
  constructor
  · intro hsupp
    have hcG_mem := codeword_mem_projectiveReedMullerCode hG_hom
    have hcG_ne : codeword F G_poly ≠ 0 := fun h0 ↦ hcF.2.1 <| by
      have he : codewordSupport (codeword F F_poly) = ∅ := by
        rw [hsupp, h0]; ext P; simp
      ext P; by_contra hP
      exact absurd (mem_codewordSupport_iff.mpr hP) (by rw [he]; exact notMem_empty P)
    refine (exists_smul_eq_of_hammingNorm_eq_hammingMinDist hcF.1 hcG_mem hcF.2.2 hcG_ne
      fun P hPG ↦ ?_).imp fun lam hlam ↦ ⟨hlam.1, by rw [codeword_C_mul]; exact hlam.2⟩
    have hP : P ∈ codewordSupport (codeword F G_poly) := mem_codewordSupport_iff.mpr hPG
    rw [← hsupp] at hP
    exact mem_codewordSupport_iff.mp hP
  · rintro ⟨lam, hlam, heq⟩
    rw [heq, codeword_C_mul, codewordSupport_smul hlam]

/-- **Lemma 4.2 (`lem:Lem-cFcG`)**: three-way equivalence between `V(F) = V(G)`,
`supp(c_F) = supp(c_G)`, and `c_F = c_{λ G}` for `λ ≠ 0`. -/
theorem projZeroFinset_eq_iff_codewordSupport_eq_and_exists_smul {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m d : ℕ} {F_poly G_poly : MvPolynomial (Fin (m + 1)) F}
    (hF_hom : F_poly.IsHomogeneous d) (hG_hom : G_poly.IsHomogeneous d)
    (hcF : IsMinWeightCodeword (projectiveReedMullerCode F d m) (codeword F F_poly)) :
    (projZeroFinset F_poly = projZeroFinset G_poly ↔
        codewordSupport (codeword F F_poly) = codewordSupport (codeword F G_poly)) ∧
      (codewordSupport (codeword F F_poly) = codewordSupport (codeword F G_poly) ↔
        ∃ lam : F, lam ≠ 0 ∧ codeword F F_poly = codeword F (MvPolynomial.C lam * G_poly)) :=
  ⟨projZeroFinset_eq_iff_codewordSupport_eq hF_hom hG_hom,
    codewordSupport_eq_iff_exists_smul_of_isMinWeightCodeword hG_hom hcF⟩

/-! ### 3. Canonical projective minimum-weight form `prmMinWeightPoly` and `IsPrmMinWeightPoly` -/

/-- Canonical projective minimum-weight polynomial form (Theorem 4.3, (4.1)):
$L_t \prod_{i=0}^{t-1} (L_t^{q-1} - L_i^{q-1}) \prod_{j=1}^s (L_{\mathrm{next}} - \omega_j L_t)$. -/
noncomputable def prmMinWeightPoly (F : Type*) [CommRing F] (q : ℕ) {m t s : ℕ}
    (L : Fin t → MvPolynomial (Fin (m + 1)) F)
    (Lt Lnext : MvPolynomial (Fin (m + 1)) F) (ω : Fin s → F) :
    MvPolynomial (Fin (m + 1)) F :=
  Lt * (∏ i : Fin t, (Lt ^ (q - 1) - L i ^ (q - 1))) *
    (∏ j : Fin s, (Lnext - MvPolynomial.C (ω j) * Lt))

/-- Unfolding equation for `prmMinWeightPoly`. -/
theorem prmMinWeightPoly_def (F : Type*) [CommRing F] (q : ℕ) {m t s : ℕ}
    (L : Fin t → MvPolynomial (Fin (m + 1)) F)
    (Lt Lnext : MvPolynomial (Fin (m + 1)) F) (ω : Fin s → F) :
    prmMinWeightPoly F q L Lt Lnext ω =
      Lt * (∏ i : Fin t, (Lt ^ (q - 1) - L i ^ (q - 1))) *
        (∏ j : Fin s, (Lnext - MvPolynomial.C (ω j) * Lt)) := by rfl

/-- `prmMinWeightPoly` is homogeneous of degree `t * (q - 1) + s + 1`. -/
theorem isHomogeneous_prmMinWeightPoly (F : Type*) [CommRing F] (q : ℕ) {m t s : ℕ}
    {L : Fin t → MvPolynomial (Fin (m + 1)) F} {Lt Lnext : MvPolynomial (Fin (m + 1)) F}
    (ω : Fin s → F) (hL : ∀ i, (L i).IsHomogeneous 1) (hLt : Lt.IsHomogeneous 1)
    (hLn : s = 0 ∨ Lnext.IsHomogeneous 1) :
    (prmMinWeightPoly F q L Lt Lnext ω).IsHomogeneous (t * (q - 1) + s + 1) := by
  have h2 : (∏ i : Fin t, (Lt ^ (q - 1) - L i ^ (q - 1))).IsHomogeneous (t * (q - 1)) := by
    simpa using IsHomogeneous.prod univ (fun i : Fin t ↦ Lt ^ (q - 1) - L i ^ (q - 1))
      (fun _ ↦ q - 1) fun i _ ↦ IsHomogeneous.sub
        (by simpa using hLt.pow (q - 1)) (by simpa using (hL i).pow (q - 1))
  have h3 : (∏ j : Fin s, (Lnext - MvPolynomial.C (ω j) * Lt)).IsHomogeneous s := by
    rcases hLn with rfl | hLn1
    · simp only [univ_eq_empty, prod_empty]; exact isHomogeneous_one _ _
    · simpa using IsHomogeneous.prod univ (fun j : Fin s ↦ Lnext - MvPolynomial.C (ω j) * Lt)
        (fun _ ↦ 1) fun j _ ↦ hLn1.sub (by simpa using hLt.C_mul (ω j))
  rw [prmMinWeightPoly_def, show t * (q - 1) + s + 1 = 1 + t * (q - 1) + s by ring]
  exact (hLt.mul h2).mul h3

/-- Explicit characterization of the codeword support of `prmMinWeightPoly`. -/
theorem codewordSupport_prmMinWeightPoly (F : Type*) [Field F] [Fintype F] {m t s : ℕ}
    {L : Fin t → MvPolynomial (Fin (m + 1)) F} {Lt Lnext : MvPolynomial (Fin (m + 1)) F}
    (ω : Fin s → F) (hL : ∀ i, (L i).IsHomogeneous 1) (hLt : Lt.IsHomogeneous 1)
    (hLn : s = 0 ∨ Lnext.IsHomogeneous 1) (P : ℙ F (Fin (m + 1) → F)) :
    P ∈ codewordSupport
        (codeword F (prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω)) ↔
      (∀ i, P ∈ projZeroFinset (L i)) ∧ P ∉ projZeroFinset Lt ∧
        ∀ j, P ∉ projZeroFinset (Lnext - MvPolynomial.C (ω j) * Lt) := by
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  rw [mem_codewordSupport_iff, codeword_apply, prmMinWeightPoly_def, map_mul, map_mul, map_prod,
    map_prod, mul_ne_zero_iff, mul_ne_zero_iff, prod_ne_zero_iff, prod_ne_zero_iff]
  simp only [mem_univ, true_implies, map_sub, map_pow, map_mul, eval_C,
    mem_projZeroFinset_iff_eval_normRep hLt]
  constructor
  · rintro ⟨⟨ht, hi⟩, hj⟩
    refine ⟨fun i ↦ (mem_projZeroFinset_iff_eval_normRep (hL i)).mpr ?_, ht, fun j ↦ ?_⟩
    · have h0 := hi i
      rw [FiniteField.pow_card_sub_one_eq_one _ ht] at h0
      by_contra hnz
      exact h0 (by rw [FiniteField.pow_card_sub_one_eq_one _ hnz, sub_self])
    · rcases hLn with hs0 | hLn1
      · exact False.elim (Nat.ne_of_gt j.pos hs0)
      · have hLj1 : (Lnext - C (ω j) * Lt).IsHomogeneous 1 :=
          hLn1.sub (by simpa using hLt.C_mul (ω j))
        simpa [mem_projZeroFinset_iff_eval_normRep hLj1] using hj j
  · rintro ⟨hi, ht, hj⟩
    refine ⟨⟨ht, fun i ↦ ?_⟩, fun j ↦ ?_⟩
    · have hi0 := (mem_projZeroFinset_iff_eval_normRep (hL i)).mp (hi i)
      rw [FiniteField.pow_card_sub_one_eq_one _ ht, hi0, zero_pow (by omega), sub_zero]
      exact one_ne_zero
    · rcases hLn with hs0 | hLn1
      · exact False.elim (Nat.ne_of_gt j.pos hs0)
      · have hLj1 : (Lnext - C (ω j) * Lt).IsHomogeneous 1 :=
          hLn1.sub (by simpa using hLt.C_mul (ω j))
        simpa [mem_projZeroFinset_iff_eval_normRep hLj1] using hj j

/-- Predicate characterizing polynomials of the canonical projective minimum-weight form (4.1). -/
def IsPrmMinWeightPoly (F : Type*) [Field F] [Fintype F] (m t s : ℕ)
    (Q : MvPolynomial (Fin (m + 1)) F) : Prop :=
  ∃ (L : Fin t → MvPolynomial (Fin (m + 1)) F) (Lt Lnext : MvPolynomial (Fin (m + 1)) F)
    (ω : Fin s → F),
    (∀ i, (L i).IsHomogeneous 1) ∧ Lt.IsHomogeneous 1 ∧
      (if s = 0 then LinearIndependent F (Fin.snoc L Lt)
       else Lnext.IsHomogeneous 1 ∧
         LinearIndependent F (Fin.snoc (Fin.snoc L Lt) Lnext)) ∧
      Function.Injective ω ∧
      Q = prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω

/-- Unfolding equation for `IsPrmMinWeightPoly`. -/
theorem isPrmMinWeightPoly_def (F : Type*) [Field F] [Fintype F] (m t s : ℕ)
    (Q : MvPolynomial (Fin (m + 1)) F) :
    IsPrmMinWeightPoly F m t s Q =
      ∃ (L : Fin t → MvPolynomial (Fin (m + 1)) F) (Lt Lnext : MvPolynomial (Fin (m + 1)) F)
        (ω : Fin s → F),
        (∀ i, (L i).IsHomogeneous 1) ∧ Lt.IsHomogeneous 1 ∧
          (if s = 0 then LinearIndependent F (Fin.snoc L Lt)
           else Lnext.IsHomogeneous 1 ∧
             LinearIndependent F (Fin.snoc (Fin.snoc L Lt) Lnext)) ∧
          Function.Injective ω ∧
          Q = prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω := by rfl

/-- Characterization of `IsPrmMinWeightPoly F m t 0 Q` when `s = 0`. -/
theorem isPrmMinWeightPoly_zero_iff (F : Type*) [Field F] [Fintype F] {m t : ℕ}
    {Q : MvPolynomial (Fin (m + 1)) F} :
    IsPrmMinWeightPoly F m t 0 Q ↔
      ∃ (L : Fin t → MvPolynomial (Fin (m + 1)) F) (Lt : MvPolynomial (Fin (m + 1)) F),
        (∀ i, (L i).IsHomogeneous 1) ∧ Lt.IsHomogeneous 1 ∧
          LinearIndependent F (Fin.snoc L Lt) ∧
          Q = Lt * (∏ i : Fin t, (Lt ^ (Fintype.card F - 1) - L i ^ (Fintype.card F - 1))) := by
  constructor
  · rintro ⟨L, Lt, _, _, hL, hLt, hlin, -, rfl⟩
    simp only [↓reduceIte] at hlin
    exact ⟨L, Lt, hL, hLt, hlin, by simp [prmMinWeightPoly]⟩
  · rintro ⟨L, Lt, hL, hLt, hlin, rfl⟩
    exact ⟨L, Lt, 0, Fin.elim0, hL, hLt, by simp [hlin], fun i ↦ Fin.elim0 i,
      by simp [prmMinWeightPoly]⟩

/-- Characterization of `IsPrmMinWeightPoly F m t s Q` when `0 < s`. -/
theorem isPrmMinWeightPoly_pos_iff (F : Type*) [Field F] [Fintype F] {m t s : ℕ} (hs : 0 < s)
    {Q : MvPolynomial (Fin (m + 1)) F} :
    IsPrmMinWeightPoly F m t s Q ↔
      ∃ (L : Fin t → MvPolynomial (Fin (m + 1)) F) (Lt Lnext : MvPolynomial (Fin (m + 1)) F)
        (ω : Fin s → F),
        (∀ i, (L i).IsHomogeneous 1) ∧ Lt.IsHomogeneous 1 ∧ Lnext.IsHomogeneous 1 ∧
          LinearIndependent F (Fin.snoc (Fin.snoc L Lt) Lnext) ∧
          Function.Injective ω ∧
          Q = prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω := by
  rw [isPrmMinWeightPoly_def]; simp only [Nat.ne_of_gt hs, ↓reduceIte]
  exact ⟨fun ⟨L, Lt, Ln, ω, hL, hLt, ⟨hLn, hlin⟩, hω, hQ⟩ ↦ ⟨L, Lt, Ln, ω, hL, hLt, hLn, hlin, hω,
    hQ⟩, fun ⟨L, Lt, Ln, ω, hL, hLt, hLn, hlin, hω, hQ⟩ ↦ ⟨L, Lt, Ln, ω, hL, hLt, ⟨hLn, hlin⟩,
    hω, hQ⟩⟩

/-- Every `IsPrmMinWeightPoly F m t s Q` is homogeneous of degree
`t * (Fintype.card F - 1) + s + 1`. -/
theorem isHomogeneous_of_isPrmMinWeightPoly {F : Type*} [Field F] [Fintype F] {m t s : ℕ}
    {Q : MvPolynomial (Fin (m + 1)) F} (hQ : IsPrmMinWeightPoly F m t s Q) :
    Q.IsHomogeneous (t * (Fintype.card F - 1) + s + 1) := by
  rcases hQ with ⟨L, Lt, Lnext, ω, hL, hLt, hlin, -, rfl⟩
  refine isHomogeneous_prmMinWeightPoly F (Fintype.card F) ω hL hLt ?_
  by_cases hs : s = 0
  · exact Or.inl hs
  · simp only [hs, ↓reduceIte] at hlin; exact Or.inr hlin.1

/-! ### 4. Theorem 4.3 (characterization of PRM minimum-weight codewords) -/

private lemma coeff0_hom1' {σ R : Type*} [CommSemiring R] {L : MvPolynomial σ R}
    (hL : L.IsHomogeneous 1) : L.coeff 0 = 0 := by_contra fun h0 ↦ absurd (hL h0) (by simp)

private lemma totDeg_le_hom1 {σ R : Type*} [CommSemiring R] {L : MvPolynomial σ R}
    (hL : L.IsHomogeneous 1) : L.totalDegree ≤ 1 := by
  classical
  refine Finset.sup_le fun _ ha ↦ le_of_eq ?_
  simpa [Finsupp.degree_eq_weight_one, Finsupp.weight_apply] using hL (mem_support_iff.mp ha)

private lemma eq_of_hom1' {F : Type*} [CommSemiring F] {m : ℕ} {L₁ L₂ : MvP F m}
    (h₁ : L₁.IsHomogeneous 1) (h₂ : L₂.IsHomogeneous 1) (h : linearPart L₁ = linearPart L₂) :
    L₁ = L₂ := by
  rw [eq_affinePoly_of_totalDegree_le_one (totDeg_le_hom1 h₁),
    eq_affinePoly_of_totalDegree_le_one (totDeg_le_hom1 h₂),
    coeff0_hom1' h₁, coeff0_hom1' h₂, h]

private lemma linearIndependent_linearPart_of_hom1 {F : Type*} [Field F] {m r : ℕ}
    {K : Fin r → MvP F m} (hK1 : ∀ i, (K i).IsHomogeneous 1) (hlin : LinearIndependent F K) :
    LinearIndependent F (fun i ↦ linearPart (K i)) := by
  rw [linearIndependent_iff'] at hlin ⊢
  intro s c hsum i hi
  have hsumK : ∑ j ∈ s, c j • K j = 0 := by
    have h1 : (∑ j ∈ s, c j • K j).IsHomogeneous 1 :=
      IsHomogeneous.sum s _ 1 fun j _ ↦ by
        rw [smul_eq_C_mul]; simpa using (hK1 j).C_mul (c j)
    refine eq_of_hom1' h1 (isHomogeneous_zero _ _ 1) ?_
    simpa using hsum
  exact hlin s c hsumK i hi

private noncomputable def homog1' {F : Type*} [CommSemiring F] {m : ℕ}
    (ℓ' : MvP F m) : MvP F (m + 1) :=
  (∑ k : Fin m, C (ℓ'.coeff (Finsupp.single k 1)) * X ((Fin.last m).succAbove k)) +
    C (ℓ'.coeff 0) * X (Fin.last m)

private lemma isHomogeneous_homog1' {F : Type*} [CommSemiring F] {m : ℕ} (ℓ' : MvP F m) :
    (homog1' ℓ').IsHomogeneous 1 :=
  (IsHomogeneous.sum univ _ 1 fun _ _ ↦ isHomogeneous_C_mul_X _ _).add
    (isHomogeneous_C_mul_X _ _)

private lemma eval_homog1'_insertNth {F : Type*} [CommSemiring F] {m : ℕ} (ℓ' : MvP F m)
    (u : F) (x : Fin m → F) :
    eval ((Fin.last m).insertNth u x) (homog1' ℓ') = linearPart ℓ' x + ℓ'.coeff 0 * u := by
  simp [homog1', linearPart_apply]

private lemma linearIndependent_mapAffinePoly {F : Type*} [CommRing F] {m r : ℕ}
    (A : (Fin m → F) ≃ₗ[F] (Fin m → F)) {f : Fin r → MvP F m} (hf : LinearIndependent F f) :
    LinearIndependent F (fun i ↦ mapAffinePoly A.symm.toLinearMap 0 (f i)) := by
  let φ : MvP F m →ₗ[F] MvP F m := (mapAffinePoly A.symm.toLinearMap 0).toLinearMap
  have hφ_inj : Function.Injective φ := fun p q hpq ↦ by
    have hc : (mapAffinePoly A.toLinearMap 0).comp (mapAffinePoly A.symm.toLinearMap 0) =
        AlgHom.id F (MvP F m) := algHom_ext fun j ↦ eq_of_hom1'
      (isHomogeneous_mapAffinePoly_zero _
        (isHomogeneous_mapAffinePoly_zero _ (isHomogeneous_X F j)))
      (isHomogeneous_X F j) (LinearMap.ext fun x ↦ by
        rw [AlgHom.comp_apply, linearPart_mapAffinePoly _ _ (totDeg_le_hom1
          (isHomogeneous_mapAffinePoly_zero _ (isHomogeneous_X F j))), linearPart_mapAffinePoly _ _
          (totDeg_le_hom1 (isHomogeneous_X F j))]; simp)
    simpa [φ] using (AlgHom.congr_fun hc p).symm.trans ((congrArg (mapAffinePoly A.toLinearMap 0)
      hpq).trans (AlgHom.congr_fun hc q))
  exact hf.map' φ (LinearMap.ker_eq_bot.mpr hφ_inj)

private lemma normRep_last_notMem_X_last' {F : Type*} [Field F] [Fintype F] {m : ℕ} {P : PP F m}
    (hPX : P ∉ projZeroFinset (X (Fin.last m) : MvP F (m + 1))) : normRep P (Fin.last m) = 1 := by
  have hne : normRep P (Fin.last m) ≠ 0 := fun h0 ↦ hPX <| by
    rw [mem_projZeroFinset_iff_eval_normRep (isHomogeneous_X F _)]; simpa using h0
  simpa [le_antisymm (Fin.le_last _) (le_lastNonzeroIdx_of_normRep_ne_zero P hne)] using
    normRep_lastNonzeroIdx P

private lemma exists_projReduce_X_last {F : Type*} [Field F] [Fintype F] {m d : ℕ}
    {G L : MvP F (m + 1)} (hG : G.IsHomogeneous d) (hL0 : L ≠ 0)
    (hL1 : L.IsHomogeneous 1) : ∃ (A : (Fin (m + 1) → F) ≃ₗ[F] (Fin (m + 1) → F))
      (G' : MvP F (m + 1)), G' ∈ projReducedSubmodule F d m ∧
      (∀ x, eval (A.symm x) G' = eval x G) ∧ #(projZeroFinset G) = #(projZeroFinset G') ∧
      (projZeroFinset L ⊆ projZeroFinset G ↔
        projZeroFinset (X (Fin.last m) : MvP F (m + 1)) ⊆ projZeroFinset G') := by
  classical
  obtain ⟨A, hLA⟩ := exists_linearEquiv_mapAffinePoly_eq_X_last hL0 hL1
  let G' := projReduce F m (mapAffinePoly A.toLinearMap 0 G)
  let e : PP F m ≃ PP F m := ⟨Projectivization.map A.symm.toLinearMap A.symm.injective,
    Projectivization.map A.toLinearMap A.injective,
    (fun P ↦ by induction P using Projectivization.ind with | h => simp [map_mk]),
    (fun P ↦ by induction P using Projectivization.ind with | h => simp [map_mk])⟩
  have he : ∀ {k} {H : MvP F (m + 1)}, H.IsHomogeneous k → ∀ P,
      e P ∈ projZeroFinset (mapAffinePoly A.toLinearMap 0 H) ↔ P ∈ projZeroFinset H :=
    fun hH P ↦ by induction P using Projectivization.ind with | h v hv =>
      simp [e, map_mk, mem_projZeroFinset_mk_iff (isHomogeneous_mapAffinePoly_zero _ hH) _,
        mem_projZeroFinset_mk_iff hH hv, eval_mapAffinePoly]
  have heL : ∀ P, e P ∈ projZeroFinset (X (Fin.last m) : MvP F (m + 1)) ↔ P ∈ projZeroFinset L :=
    fun P ↦ hLA ▸ he hL1 P
  have heG : ∀ P, e P ∈ projZeroFinset G' ↔ P ∈ projZeroFinset G :=
    fun P ↦ (projZeroFinset_projReduce (G := mapAffinePoly A.toLinearMap 0 G) (m := m)) ▸ he hG P
  have hcard : #(projZeroFinset G) = #(projZeroFinset G') := card_bij (fun a _ ↦ e a)
    (fun _ ha ↦ (heG _).mpr ha) (fun _ _ _ _ hj ↦ e.injective hj)
    fun b hb ↦ ⟨e.symm b, (heG _).mp (by simpa using hb), e.apply_symm_apply b⟩
  exact ⟨A, G', projReduce_mem_projReducedSubmodule (isHomogeneous_mapAffinePoly_zero _ hG),
    fun x ↦ by rw [eval_projReduce, eval_mapAffinePoly, add_zero, LinearEquiv.coe_coe,
      A.apply_symm_apply], hcard, ⟨fun hs ↦ e.surjective.forall.mpr fun P hP ↦ (heG P).mpr
      (hs ((heL P).mp hP)), fun hs P hP ↦ (heG P).mp (hs ((heL P).mpr hP))⟩⟩

private lemma card_split_X_last {F : Type*} [Field F] [Fintype F] [DecidableEq F] {m d : ℕ}
    (hm : 1 ≤ m) {G' : MvP F (m + 1)} (hG' : G'.IsHomogeneous d)
    (hsub : projZeroFinset (X (Fin.last m) : MvP F (m + 1)) ⊆ projZeroFinset G') :
    #(projZeroFinset G') + hammingNorm (evalFuncLinearMap F m (dehomogenize (Fin.last m) G')) =
      projCard (Fintype.card F) ((m - 1 : ℕ) : ℤ) + Fintype.card F ^ m := by
  classical
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := ⟨m - 1, (Nat.sub_add_cancel hm).symm⟩
  have hsplit := card_filter_add_card_filter_not (s := projZeroFinset G')
    (· ∈ projZeroFinset (X (Fin.last (n + 1)) : MvP F (n + 2)))
  have hc1 : #((projZeroFinset G').filter
      (· ∈ projZeroFinset (X (Fin.last (n + 1)) : MvP F (n + 2)))) =
      projCard (Fintype.card F) (n : ℤ) := by
    rw [filter_mem_eq_inter, inter_eq_right.mpr hsub, ← fintypeCard_projectivization F n,
      ← card_univ]
    symm
    refine card_bij (fun Q _ ↦ Projectivization.mk F ((Fin.last (n + 1)).insertNth 0 Q.rep)
        (fun h0 ↦ Q.rep_ne_zero <| funext fun i ↦ by
          simpa using congr_fun h0 ((Fin.last (n + 1)).succAbove i)))
      (fun Q _ ↦ by rw [mem_projZeroFinset_mk_iff (isHomogeneous_X F _) _]; simp)
      (fun Q₁ _ Q₂ _ h ↦ by
        obtain ⟨c, hc⟩ := (mk_eq_mk_iff' F _ _ _ _).mp h; rw [← Q₁.mk_rep, ← Q₂.mk_rep]
        exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, funext fun i ↦ by
          simpa [Units.smul_def, smul_eq_mul] using congr_fun hc ((Fin.last (n + 1)).succAbove i)⟩)
      fun P hP ↦ by
        have hpl : P.rep (Fin.last (n + 1)) = 0 := by
          have hp := (mem_projZeroFinset_iff.mp hP)
          rw [Projectivization.mem_zeroLocus_iff_eval_rep (fun _ ↦ isHomogeneous_X F _)] at hp
          simpa using hp ()
        have hne : (fun i : Fin (n + 1) ↦ P.rep i.castSucc) ≠ 0 :=
          fun h0 ↦ P.rep_ne_zero <| funext <| Fin.lastCases hpl (congr_fun h0)
        obtain ⟨c, hc⟩ := Projectivization.exists_smul_eq_mk_rep F
          (fun i : Fin (n + 1) ↦ P.rep i.castSucc) hne
        refine ⟨Projectivization.mk F _ hne, mem_univ _, ?_⟩
        conv_rhs => rw [← P.mk_rep]
        exact (mk_eq_mk_iff' F _ _ _ _).mpr ⟨c, funext (Fin.lastCases (by simp [hpl]) fun i ↦ by
          simpa [Fin.succAbove_last, Units.smul_def, smul_eq_mul] using congr_fun hc i)⟩
  have hc2 : #((projZeroFinset G').filter
      (· ∉ projZeroFinset (X (Fin.last (n + 1)) : MvP F (n + 2)))) =
      #(affZeroFinset (dehomogenize (Fin.last (n + 1)) G')) := by
    refine card_bij (fun P _ i ↦ normRep P i.castSucc) (fun P hP ↦ by
        obtain ⟨hPG, hPX⟩ := mem_filter.mp hP
        have hins : (Fin.last (n + 1)).insertNth 1 (fun i : Fin (n + 1) ↦ normRep P i.castSucc) =
            normRep P :=
          funext (Fin.lastCases (by simp [normRep_last_notMem_X_last' hPX]) fun _ ↦ by simp)
        rw [mem_affZeroFinset_iff, eval_dehomogenize, hins]
        exact (mem_projZeroFinset_iff_eval_normRep hG').mp hPG)
      (fun P₁ hP₁ P₂ hP₂ heq ↦ normRep_injective <| funext (Fin.lastCases
        ((normRep_last_notMem_X_last' (mem_filter.mp hP₁).2).trans
          (normRep_last_notMem_X_last' (mem_filter.mp hP₂).2).symm) (congr_fun heq)))
      fun x hx ↦ by
        let v : Fin (n + 2) → F := (Fin.last (n + 1)).insertNth 1 x
        have hv : v ≠ 0 := Fin.insertNth_one_ne_zero _ _
        refine ⟨Projectivization.mk F v hv, mem_filter.mpr ⟨(mem_projZeroFinset_mk_iff hG' hv).mpr
          ?_, (mem_projZeroFinset_mk_iff (isHomogeneous_X F _) hv).not.mpr (by simp [v])⟩,
          funext fun i ↦ ?_⟩
        · simpa [eval_dehomogenize, v] using mem_affZeroFinset_iff.mp hx
        · rw [normRep_mk_of_isNormalized hv (by simp [v]) fun k hk ↦ False.elim
            (not_lt_of_ge (Fin.le_last k) hk)]; simp [v]
  have haff := card_affZeroFinset_add_hammingNorm (dehomogenize (Fin.last (n + 1)) G')
  rw [hc1, hc2] at hsplit; rw [Nat.add_sub_cancel]; omega

/-- **Theorem 4.3 (`r = d` hyperplane-count lemma)**: when $1 \le d \le m(q - 1)$ and `F_poly`
yields a minimum-weight codeword, any representation $V(F_{\mathrm{poly}}) = \bigcup_{i < r} V(G_i)$
with $r \le d$ distinct hyperplanes must satisfy $r = d$. -/
theorem exists_d_hyperplanes_of_isMinWeightCodeword {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ}
    (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1))
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {F_poly : MvPolynomial (Fin (m + 1)) F} (hF_hom : F_poly.IsHomogeneous d)
    (hcF : IsMinWeightCodeword (projectiveReedMullerCode F d m) (codeword F F_poly)) :
    ∃ G : Fin d → MvPolynomial (Fin (m + 1)) F,
      (∀ i, (G i).IsHomogeneous 1 ∧ G i ≠ 0) ∧
        Function.Injective (fun i ↦ projZeroFinset (G i)) ∧
        projZeroFinset F_poly =
          by classical exact Finset.univ.biUnion (fun i ↦ projZeroFinset (G i)) := by
  classical
  let F_red := projReduce F m F_poly
  have hF_red : F_red ∈ projReducedSubmodule F d m := projReduce_mem_projReducedSubmodule hF_hom
  have hcw_eq : codeword F F_red = codeword F F_poly := codeword_projReduce F_poly
  have hc_red : IsMinWeightCodeword (projectiveReedMullerCode F d m) (codeword F F_red) := by
    rwa [hcw_eq]
  have hF_red0 : F_red ≠ 0 := fun h0 ↦ hcF.2.1 (by rw [← hcw_eq, h0, codeword_zero])
  have hF_card : #(projZeroFinset F_poly) =
      projCard (Fintype.card F) (m : ℤ) - ReedMuller.minDistFormula (Fintype.card F) m t s := by
    have hsm := card_projZeroFinset_add_hammingNorm hF_hom
    have hmin :=
      hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F (m := m) hd (by omega) hd_eq hs
    have hwt := hcF.2.2; rw [hmin] at hwt
    omega
  obtain ⟨r, G, _, hr_le, hG1, hG_inj, hF_eq⟩ :=
    exists_hyperplanes_of_card_projZeroFinset_eq hd hd_le hd_eq hs hF_red hF_red0
      (by rw [← projZeroFinset_projReduce F_poly] at hF_card; exact hF_card)
  have hF_eq' : projZeroFinset F_poly = Finset.univ.biUnion (fun i ↦ projZeroFinset (G i)) := by
    rwa [← projZeroFinset_projReduce F_poly]
  have hrd : r = d := by
    by_contra hne
    have hlt : r < d := lt_of_le_of_ne hr_le hne
    have htm : t < m := by
      by_contra hge; have := Nat.mul_le_mul_right (Fintype.card F - 1) (le_of_not_gt hge); omega
    have h2 : 2 ≤ #(codewordSupport (codeword F F_poly)) := by
      rw [card_codewordSupport_eq_hammingNorm, hcF.2.2,
        hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F (m := m) hd (by omega) hd_eq hs,
        minDistFormula_of_lt htm]
      have hq1 : 1 ≤ Fintype.card F ^ (m - t - 1) :=
        Nat.one_le_pow _ _ (lt_trans zero_lt_one Fintype.one_lt_card)
      have h2_sub : 2 ≤ Fintype.card F - s := by omega
      calc 2 = 2 * 1 := rfl
        _ ≤ (Fintype.card F - s) * Fintype.card F ^ (m - t - 1) := Nat.mul_le_mul h2_sub hq1
    obtain ⟨A, hA, B, hB, hAB⟩ := one_lt_card.mp (lt_of_lt_of_le one_lt_two h2)
    have hAn : A ∉ projZeroFinset F_poly := fun h ↦
      mem_codewordSupport_iff.mp hA ((mem_projZeroFinset_iff_codeword_eq_zero hF_hom).mp h)
    have hBn : B ∉ projZeroFinset F_poly := fun h ↦
      mem_codewordSupport_iff.mp hB ((mem_projZeroFinset_iff_codeword_eq_zero hF_hom).mp h)
    obtain ⟨L, -, hL1, hAL, hBL⟩ := exists_homog1_mem_notMem_explicit hAB
    let G_test : MvP F (m + 1) := L ^ (d - r) * ∏ i : Fin r, G i
    have hGt_hom : G_test.IsHomogeneous d := by
      have h1 : (L ^ (d - r)).IsHomogeneous (d - r) := by simpa using hL1.pow (d - r)
      have h2' : (∏ i : Fin r, G i).IsHomogeneous r := by
        simpa using IsHomogeneous.prod univ G (fun _ ↦ 1) fun i _ ↦ (hG1 i).1
      rw [show d = (d - r) + r by omega]; exact h1.mul h2'
    have hcGt_ne : codeword F G_test ≠ 0 := fun h0 ↦ by
      have hB0 : eval (normRep B) G_test = 0 := by
        have := congrFun h0 B; rwa [codeword_apply, Pi.zero_apply] at this
      simp only [G_test, map_mul, map_pow, map_prod, mul_eq_zero, pow_eq_zero_iff (by omega :
        d - r ≠ 0), prod_eq_zero_iff, mem_univ, true_and] at hB0
      rcases hB0 with h0' | ⟨i, hi0⟩
      · exact hBL ((mem_projZeroFinset_iff_eval_normRep hL1).mpr h0')
      · exact hBn (hF_eq'.symm ▸ mem_biUnion.mpr ⟨i, mem_univ i,
          (mem_projZeroFinset_iff_eval_normRep (hG1 i).1).mpr hi0⟩)
    have hssub : projZeroFinset F_poly ⊂ projZeroFinset G_test := by
      refine Finset.ssubset_iff_subset_ne.mpr ⟨fun P hP ↦ ?_, fun heq ↦ hAn ?_⟩
      · rw [hF_eq', mem_biUnion] at hP; obtain ⟨i, -, hPi⟩ := hP
        rw [mem_projZeroFinset_iff_eval_normRep hGt_hom]
        dsimp only [G_test]
        rw [map_mul, map_prod, mul_eq_zero, prod_eq_zero_iff]
        exact Or.inr ⟨i, mem_univ i, (mem_projZeroFinset_iff_eval_normRep (hG1 i).1).mp hPi⟩
      · rw [heq, mem_projZeroFinset_iff_eval_normRep hGt_hom]
        dsimp only [G_test]
        rw [map_mul, map_pow, mul_eq_zero]
        have hAL0 := (mem_projZeroFinset_iff_eval_normRep hL1).mp hAL
        exact Or.inl (by rw [hAL0, zero_pow (by omega)])
    have hcard_lt := card_lt_card hssub
    have hsm1 := card_projZeroFinset_add_hammingNorm hF_hom
    have hsm2 := card_projZeroFinset_add_hammingNorm hGt_hom
    have hmin_le := Set.hammingMinDist_le_hammingNorm (projectiveReedMullerCode F d m).zero_mem
      (codeword_mem_projectiveReedMullerCode hGt_hom) hcGt_ne
    have hwt := hcF.2.2; omega
  subst hrd; exact ⟨G, hG1, hG_inj, hF_eq'⟩

/-- **Theorem 4.3 forward direction**: every polynomial `Q` satisfying
`IsPrmMinWeightPoly F m t s Q` is homogeneous of degree `d` and evaluates to a minimum-weight
codeword of `projectiveReedMullerCode F d m`. -/
theorem isMinWeightCodeword_of_isPrmMinWeightPoly {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {Q : MvPolynomial (Fin (m + 1)) F} (hQ : IsPrmMinWeightPoly F m t s Q) :
    Q.IsHomogeneous d ∧ IsMinWeightCodeword (projectiveReedMullerCode F d m) (codeword F Q) := by
  have hd_val : d = t * (Fintype.card F - 1) + s + 1 := by omega
  have hQ_hom : Q.IsHomogeneous d := hd_val ▸ isHomogeneous_of_isPrmMinWeightPoly hQ
  refine ⟨hQ_hom, codeword_mem_projectiveReedMullerCode hQ_hom, ?_⟩
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  have ht : t ≤ m := by
    by_contra hgt; have := Nat.mul_le_mul_right (Fintype.card F - 1) (by omega : m + 1 ≤ t)
    rw [Nat.add_mul, one_mul] at this; omega
  rcases hQ with ⟨L, Lt, Lnext, ω, hL, hLt, hlin, hω, rfl⟩
  have hmin_wt := hammingNorm_codeword_projMinWeightPoly_eq_hammingMinDist
    F hd hd_le hd_eq hs ht hω
  let K : Fin (t + 1) → MvP F (m + 1) := Fin.snoc L Lt
  have hK1 : ∀ k : Fin (t + 1), (K k).IsHomogeneous 1 := fun k ↦
    Fin.lastCases (by simpa [K] using hLt) (fun i ↦ by simpa [K] using hL i) k
  have hcard_eq :
      #(projZeroFinset (prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω)) =
        #(projZeroFinset (projMinWeightPoly F t ht ω)) := by
    let r : ℕ := if s = 0 then t + 1 else t + 2
    have hr_le : r ≤ m + 1 := by
      by_cases hs0 : s = 0
      · dsimp [r]; simp only [hs0, ↓reduceIte]; omega
      · dsimp [r]; simp only [hs0, ↓reduceIte]
        by_contra hgt; have htm : m = t := by omega
        subst htm; omega
    let Kf : Fin r → MvP F (m + 1) := fun k ↦
      if hs0 : s = 0 then
        K ⟨k.1, by
          have hk := k.2; dsimp only [r] at hk; simp only [hs0, ↓reduceIte] at hk; exact hk⟩
      else
        Fin.snoc (α := fun _ ↦ MvP F (m + 1)) K Lnext
          ⟨k.1, by
            have hk := k.2; dsimp only [r] at hk; simp only [hs0, ↓reduceIte] at hk; exact hk⟩
    have hKf1 : ∀ k : Fin r, (Kf k).IsHomogeneous 1 := fun k ↦ by
      by_cases hs0 : s = 0
      · simp only [Kf, hs0, ↓reduceDIte]; exact hK1 _
      · simp only [Kf, hs0, ↓reduceDIte]
        simp only [hs0, ↓reduceIte] at hlin
        exact Fin.lastCases (motive := fun j ↦
          (Fin.snoc (α := fun _ ↦ MvP F (m + 1)) K Lnext j).IsHomogeneous 1)
          (by simpa using hlin.1) (fun i ↦ by simpa using hK1 i) _
    have hKf_lin : LinearIndependent F Kf := by
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte] at hlin
        let e : Fin r ≃ Fin (t + 1) := finCongr (by dsimp [r]; simp [hs0])
        rw [show Kf = K ∘ e from funext fun k ↦ by simp [Kf, hs0, e]; rfl]
        exact hlin.comp e e.injective
      · simp only [hs0, ↓reduceIte] at hlin
        let e : Fin r ≃ Fin (t + 2) := finCongr (by dsimp [r]; simp [hs0])
        rw [show Kf = (Fin.snoc K Lnext : Fin (t + 2) → MvP F (m + 1)) ∘ e from
          funext fun k ↦ by simp [Kf, hs0, e]; rfl]
        exact hlin.2.comp e e.injective
    obtain ⟨B, hB⟩ := exists_linearEquiv_comp_eq_proj_prefix hr_le
      (linearIndependent_linearPart_of_hom1 hKf1 hKf_lin)
    have hBx : ∀ (k : Fin r) (x : Fin (m + 1) → F),
        eval (B x) (Kf k) = x ⟨k.1, k.2.trans_le hr_le⟩ := fun k x ↦ by
      rw [eval_eq_linearPart_add_coeff_zero (totDeg_le_hom1 (hKf1 k)), coeff0_hom1' (hKf1 k),
        add_zero, hB k x]
    have hBx_t : ∀ x : Fin (m + 1) → F, eval (B x) Lt = x ⟨t, Nat.lt_succ_of_le ht⟩ := fun x ↦ by
      have h1 := hBx ⟨t, by dsimp [r]; split_ifs <;> omega⟩ x
      have hKe : Kf ⟨t, by dsimp [r]; split_ifs <;> omega⟩ = Lt := by
        by_cases hs0 : s = 0
        · simp [Kf, hs0, K, show (⟨t, by omega⟩ : Fin (t + 1)) = Fin.last t from rfl]
        · simp [Kf, hs0, K, show (⟨t, by omega⟩ : Fin (t + 2)) = (Fin.last t).castSucc from rfl]
      rwa [hKe] at h1
    have hBx_i : ∀ (i : Fin t) (x : Fin (m + 1) → F),
        eval (B x) (L i) = x ⟨i.1, Nat.lt_succ_of_le (i.2.le.trans ht)⟩ := fun i x ↦ by
      have h1 := hBx ⟨i.1, by dsimp [r]; split_ifs <;> omega⟩ x
      have hKe : Kf ⟨i.1, by dsimp [r]; split_ifs <;> omega⟩ = L i := by
        by_cases hs0 : s = 0
        · simp [Kf, hs0, K, show (⟨i.1, by omega⟩ : Fin (t + 1)) = i.castSucc from rfl]
        · simp [Kf, hs0, K, show (⟨i.1, by omega⟩ : Fin (t + 2)) = i.castSucc.castSucc from rfl]
      rwa [hKe] at h1
    have hev_iff : ∀ x : Fin (m + 1) → F,
        eval (B x) (prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω) = 0 ↔
          eval x (projMinWeightPoly F t ht ω) = 0 := fun x ↦ by
      rw [prmMinWeightPoly_def, projMinWeightPoly_def]
      simp only [map_mul, map_prod, map_sub, map_pow, eval_C, eval_X, mul_eq_zero,
        prod_eq_zero_iff, mem_univ, true_and, hBx_t, hBx_i]
      have h2 : (∃ i : Fin t, x ⟨t, Nat.lt_succ_of_le ht⟩ ^ (Fintype.card F - 1) -
            x ⟨i.1, Nat.lt_succ_of_le (i.2.le.trans ht)⟩ ^ (Fintype.card F - 1) = 0) ↔
          (∃ i : Fin t, x ⟨i.1, Nat.lt_succ_of_le (i.2.le.trans ht)⟩ ^ (Fintype.card F - 1) -
            x ⟨t, Nat.lt_succ_of_le ht⟩ ^ (Fintype.card F - 1) = 0) :=
        exists_congr fun i ↦ by rw [sub_eq_zero, sub_eq_zero, eq_comm]
      by_cases hs0 : s = 0
      · subst hs0; simp [h2]
      · have hBx_next : eval (B x) Lnext =
            x ⟨min (t + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ := by
          have h1 := hBx ⟨t + 1, by dsimp [r]; simp [hs0]⟩ x
          have hKe : Kf ⟨t + 1, by dsimp [r]; simp [hs0]⟩ = Lnext := by
            simp [Kf, hs0, show (⟨t + 1, by omega⟩ : Fin (t + 2)) = Fin.last (t + 1) from rfl]
          have htm : t < m := by
            by_contra hge; have := Nat.mul_le_mul_right (Fintype.card F - 1)
              (by omega : m ≤ t); omega
          rwa [hKe, show (⟨t + 1, by omega⟩ : Fin (m + 1)) =
            ⟨min (t + 1) m, Nat.lt_succ_of_le (min_le_right _ _)⟩ from
            Fin.ext (min_eq_left (by omega)).symm] at h1
        simp only [hBx_next, h2]
    let eP : PP F m ≃ PP F m := ⟨Projectivization.map B.toLinearMap B.injective,
      Projectivization.map B.symm.toLinearMap B.symm.injective,
      (fun P ↦ by induction P using Projectivization.ind with | h => simp [map_mk]),
      (fun P ↦ by induction P using Projectivization.ind with | h => simp [map_mk])⟩
    have hGm_hom := isHomogeneous_projMinWeightPoly F t ht ω
    symm; refine card_bij (fun P _ ↦ eP P) (fun P hP ↦ ?_) (fun _ _ _ _ h ↦ eP.injective h)
      fun P' hP' ↦ ⟨eP.symm P', ?_, eP.apply_symm_apply P'⟩
    · induction P using Projectivization.ind with | h x hx =>
      dsimp only [eP]
      rw [Equiv.coe_fn_mk, map_mk, mem_projZeroFinset_mk_iff hQ_hom _]
      exact (hev_iff x).mpr ((mem_projZeroFinset_mk_iff hGm_hom hx).mp hP)
    · induction P' using Projectivization.ind with | h y hy =>
      dsimp only [eP]
      rw [Equiv.coe_fn_symm_mk, map_mk, mem_projZeroFinset_mk_iff hGm_hom _, ← hev_iff,
        LinearEquiv.coe_coe, B.apply_symm_apply]
      exact (mem_projZeroFinset_mk_iff hQ_hom hy).mp hP'
  have hsmQ := card_projZeroFinset_add_hammingNorm hQ_hom
  have hsmG := card_projZeroFinset_add_hammingNorm (isHomogeneous_projMinWeightPoly F t ht ω)
  have hwtQ : hammingNorm (codeword F (prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω)) =
      (projectiveReedMullerCode F d m : Set (PP F m → F)).hammingMinDist := by
    rw [← hmin_wt.2.2]; omega
  refine ⟨hammingNorm_pos_iff.mp (hwtQ.symm ▸ ?_), hwtQ⟩
  rw [hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F hd hd_le hd_eq hs]
  exact minDistFormula_pos (by omega : s < Fintype.card F)

/-- **Theorem 4.3 converse direction**: every minimum-weight codeword of
`projectiveReedMullerCode F d m` (`1 ≤ d ≤ m(q - 1) + 1`) is `codeword F Q` for some homogeneous
degree-`d` polynomial `Q` satisfying `IsPrmMinWeightPoly F m t s Q`. -/
theorem exists_isPrmMinWeightPoly_of_isMinWeightCodeword {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    {c : ℙ F (Fin (m + 1) → F) → F}
    (hc : IsMinWeightCodeword (projectiveReedMullerCode F d m) c) :
    ∃ Q : MvPolynomial (Fin (m + 1)) F,
      Q.IsHomogeneous d ∧ IsPrmMinWeightPoly F m t s Q ∧ c = codeword F Q := by
  classical
  have hq : 2 ≤ Fintype.card F := Fintype.one_lt_card
  obtain ⟨F_poly, hF_mem, hF0, hcw, hF_card⟩ :=
    (isMinWeightCodeword_projectiveReedMullerCode_iff_card hd hd_le hd_eq hs c).mp hc
  rcases eq_or_lt_of_le hd_le with rfl | hd_lt
  · have htm : t = m := by
      by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
      · have := Nat.mul_le_mul_right (Fintype.card F - 1) (by omega : t + 1 ≤ m)
        rw [Nat.add_mul, one_mul] at this; omega
      · have := Nat.mul_le_mul_right (Fintype.card F - 1) (by omega : m + 1 ≤ t)
        rw [Nat.add_mul, one_mul] at this; omega
    subst htm; obtain rfl : s = 0 := by omega
    have hwt1 : #(codewordSupport c) = 1 := by
      rw [card_codewordSupport_eq_hammingNorm, hc.2.2,
        hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F hd hd_le hd_eq hs,
        minDistFormula_of_le le_rfl]
    obtain ⟨Pν, hPν⟩ := card_eq_one.mp hwt1
    let ω₀ : F := c Pν
    have hω₀ : ω₀ ≠ 0 := mem_codewordSupport_iff.mp (by rw [hPν]; exact mem_singleton_self Pν)
    let jν := lastNonzeroIdx Pν; let a := normRep Pν
    let Lt : MvP F (t + 1) := C ω₀ * X jν
    let L : Fin t → MvP F (t + 1) := fun i ↦
      if hi : i.1 < jν.1 then X ⟨i.1, by omega⟩ - C (a ⟨i.1, by omega⟩) * X jν else X i.succ
    have hLt1 : Lt.IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
    have hL1 : ∀ i : Fin t, (L i).IsHomogeneous 1 := fun i ↦ by
      dsimp only [L]; split_ifs
      · exact (isHomogeneous_X F _).sub (isHomogeneous_C_mul_X _ _)
      · exact isHomogeneous_X F _
    have hlin : LinearIndependent F (Fin.snoc L Lt) := by
      rw [Fintype.linearIndependent_iff]; intro α hsum
      have hzero : ∀ i : Fin t, α i.castSucc = 0 := fun i ↦ by
        have hi_lt : jν.succAbove i ≠ jν := Fin.succAbove_ne jν i
        have hev := congrArg (eval (Pi.single (jν.succAbove i) (1 : F))) hsum
        rw [map_zero, map_sum, Fin.sum_univ_castSucc] at hev
        have hlt_eval : eval (Pi.single (jν.succAbove i) 1) Lt = 0 := by
          simp [Lt]
        have hi_eval : ∀ i' : Fin t,
            eval (Pi.single (jν.succAbove i) 1) (L i') = if i' = i then 1 else 0 := fun i' ↦ by
          by_cases h1 : i'.1 < jν.1
          · have hsuc : jν.succAbove i' = ⟨i'.1, by omega⟩ := Fin.succAbove_of_castSucc_lt _ _
              (Fin.mk_lt_mk.mpr h1)
            simp only [L, h1, ↓reduceDIte, map_sub, map_mul, eval_X, eval_C,
              Pi.single_eq_of_ne hi_lt.symm, mul_zero, sub_zero, ← hsuc]
            by_cases hri : i' = i
            · subst hri; simp
            · simp [hri]
          · have hsuc : jν.succAbove i' = i'.succ := Fin.succAbove_of_le_castSucc _ _
              (Fin.mk_le_mk.mpr (le_of_not_gt h1))
            simp only [L, h1, ↓reduceDIte, eval_X, ← hsuc]
            by_cases hri : i' = i
            · subst hri; simp
            · simp [hri]
        simpa [hlt_eval, hi_eval] using hev
      have hlast : α (Fin.last t) = 0 := by
        have hev := congrArg (eval (Pi.single jν (1 : F))) hsum
        rw [map_zero, map_sum, Fin.sum_univ_castSucc] at hev
        simp only [Fin.snoc_castSucc, Fin.snoc_last, hzero, zero_smul, map_zero, sum_const_zero,
          zero_add, smul_eq_C_mul, Lt, map_mul, eval_C, eval_X, Pi.single_eq_same, mul_one,
          mul_eq_zero] at hev
        exact hev.resolve_right hω₀
      exact Fin.lastCases hlast hzero
    let Q := prmMinWeightPoly F (Fintype.card F) L Lt 0 Fin.elim0
    have hQ_prm : IsPrmMinWeightPoly F t t 0 Q :=
      (isPrmMinWeightPoly_zero_iff F).mpr
        ⟨L, Lt, hL1, hLt1, hlin, by simp [Q, prmMinWeightPoly_def]⟩
    have hQ_eq : Q = C ω₀ * lagrangeHomogPoly (t * (Fintype.card F - 1) + 1) Pν := by
      have hLt_pow : Lt ^ (Fintype.card F - 1) = X jν ^ (Fintype.card F - 1) := by
        simp [Lt, mul_pow, ← map_pow, FiniteField.pow_card_sub_one_eq_one ω₀ hω₀]
      have hprod_eq : (∏ i : Fin t, (Lt ^ (Fintype.card F - 1) - L i ^ (Fintype.card F - 1))) =
          (∏ i ∈ univ.filter (· < jν), (X jν ^ (Fintype.card F - 1) -
            (X i - C (a i) * X jν) ^ (Fintype.card F - 1))) *
          (∏ k ∈ univ.filter (jν < ·),
            (X jν ^ (Fintype.card F - 1) - X k ^ (Fintype.card F - 1))) := by
        rw [← prod_filter_mul_prod_filter_not (s := univ) (p := fun i : Fin t ↦ i.1 < jν.1)]
        congr 1
        · refine prod_bij (fun i _ ↦ ⟨i.1, by omega⟩) (fun _ hi ↦ mem_filter.mpr ⟨mem_univ _,
            (mem_filter.mp hi).2⟩) (fun _ _ _ _ h ↦ Fin.ext (Fin.mk.inj h))
            (fun k hk ↦ ⟨⟨k.1, by have := (mem_filter.mp hk).2; omega⟩, mem_filter.mpr ⟨mem_univ _,
              (mem_filter.mp hk).2⟩, rfl⟩) fun i hi ↦ by
            simp [L, (mem_filter.mp hi).2, hLt_pow, a, jν]
        · refine prod_bij (fun i _ ↦ i.succ) (fun i hi ↦ mem_filter.mpr ⟨mem_univ _, by
            have hni : ¬ i.1 < jν.1 := (mem_filter.mp hi).2
            exact Fin.lt_def.mpr (by simp only [Fin.val_succ]; omega)⟩)
            (fun _ _ _ _ h ↦ Fin.succ_injective _ h) (fun k hk ↦ ?_) fun i hi ↦ by
            simp [L, (mem_filter.mp hi).2, hLt_pow]
          have hlt := (mem_filter.mp hk).2
          have hlk : jν.1 < k.1 := Fin.lt_def.mp hlt
          exact ⟨⟨k.1 - 1, by omega⟩, mem_filter.mpr ⟨mem_univ _, by dsimp; omega⟩,
            Fin.ext (by dsimp; omega)⟩
      simp only [Q, prmMinWeightPoly_def, Fin.prod_univ_zero, mul_one, lagrangeHomogPoly_def,
        Nat.add_sub_cancel_left, pow_one, hprod_eq]; dsimp [Lt, jν, a]; ring
    have hcwQ : c = codeword F Q := by
      ext P
      by_cases hP : P = Pν
      · subst hP; rw [hQ_eq, codeword_C_mul, Pi.smul_apply, smul_eq_mul,
          codeword_lagrangeHomogPoly_self, mul_one]
      · have hPc : c P = 0 := by
          by_contra hnz
          have hmem : P ∈ codewordSupport c := mem_codewordSupport_iff.mpr hnz
          rw [hPν, mem_singleton] at hmem; exact hP hmem
        rw [hPc, hQ_eq, codeword_C_mul, Pi.smul_apply, smul_eq_mul,
          codeword_lagrangeHomogPoly_of_ne le_rfl hP, mul_zero]
    have hQ_hom : Q.IsHomogeneous (t * (Fintype.card F - 1) + 1) := by
      simpa using isHomogeneous_of_isPrmMinWeightPoly hQ_prm
    exact ⟨Q, hQ_hom, hQ_prm, hcwQ⟩
  · have hd_lt_le : d ≤ m * (Fintype.card F - 1) := by omega
    have hm : 1 ≤ m := by
      by_contra h0; rw [show m = 0 by omega, Nat.zero_mul] at hd_lt_le; omega
    have htm : t < m := by
      by_contra hge; have := Nat.mul_le_mul_right (Fintype.card F - 1) (le_of_not_gt hge); omega
    obtain ⟨G, hG1, _, hF_eq⟩ :=
      exists_d_hyperplanes_of_isMinWeightCodeword hd hd_lt_le hd_eq hs
        (mem_projReducedSubmodule_iff.mp hF_mem).1 (hcw.symm ▸ hc)
    have hL0_sub : projZeroFinset (G ⟨0, hd⟩) ⊆ projZeroFinset F_poly := fun P hP ↦
      hF_eq ▸ mem_biUnion.mpr ⟨⟨0, hd⟩, mem_univ _, hP⟩
    obtain ⟨A, G', hG'_mem, hevalG, hcard_G', hsub_iff⟩ :=
      exists_projReduce_X_last (mem_projReducedSubmodule_iff.mp hF_mem).1
        (hG1 ⟨0, hd⟩).2 (hG1 ⟨0, hd⟩).1
    have hG'_ne : G' ≠ 0 := fun h0 ↦ hF0 <|
      (codeword_eq_zero_iff_of_mem_projReducedSubmodule hF_mem).mp <| funext fun P ↦ by
        rw [Pi.zero_apply, codeword_apply, ← hevalG (normRep P), h0, map_zero]
    obtain ⟨-, -, -, -, -, _, hf_deg⟩ :=
      dvd_of_projZeroFinset_X_last_subset hd hG'_mem hG'_ne (hsub_iff.mp hL0_sub)
    let f := dehomogenize (Fin.last m) G'
    have hps : projCard (Fintype.card F) (m : ℤ) =
        projCard (Fintype.card F) ((m - 1 : ℕ) : ℤ) + Fintype.card F ^ m := by
      have h1 := projCard_succ (Fintype.card F) (m - 1); rwa [show m - 1 + 1 = m by omega] at h1
    have hf_wt : hammingNorm (evalFuncLinearMap F m f) =
        ReedMuller.minDistFormula (Fintype.card F) m t s := by
      have hsp := card_split_X_last hm (mem_projReducedSubmodule_iff.mp hG'_mem).1
        (hsub_iff.mp hL0_sub)
      have hM := minDistFormula_le_pow (q := Fintype.card F) (s := s)
        (by omega : 1 ≤ Fintype.card F) htm
      dsimp only [f]; omega
    have hf_ne : evalFuncLinearMap F m f ≠ 0 :=
      hammingNorm_pos_iff.mp (hf_wt.symm ▸ minDistFormula_pos (by omega : s < Fintype.card F))
    obtain ⟨g, hg_dgm, hg_eq⟩ := exists_isDgmMinWeightPoly_of_hammingNorm_eq (by omega) hd_eq hs
      (eval_mem_reedMullerCode_of_totalDegree_le F hf_deg) hf_ne hf_wt
    obtain ⟨ω₀, ℓ, ℓ_ex, ω', hω₀, hdeg, hω'_inj, hlin, rfl⟩ := isDgmMinWeightPoly_iff.mp hg_dgm
    let L' : Fin t → MvP F (m + 1) := fun i ↦ homog1' (ℓ i)
    let L'_t : MvP F (m + 1) := C ω₀ * X (Fin.last m)
    let L'_next : MvP F (m + 1) := homog1' ℓ_ex
    let ω_scaled : Fin s → F := fun j ↦ ω' j * ω₀⁻¹
    have hωs_inj : Function.Injective ω_scaled := fun j₁ j₂ h ↦
      hω'_inj (by simpa [ω_scaled, mul_left_inj' (inv_ne_zero hω₀)] using h)
    let Q' := prmMinWeightPoly F (Fintype.card F) L' L'_t L'_next ω_scaled
    have hL'1 : ∀ i : Fin t, (L' i).IsHomogeneous 1 := fun i ↦ isHomogeneous_homog1' _
    have hL't1 : L'_t.IsHomogeneous 1 := isHomogeneous_C_mul_X _ _
    have hL'n1 : s = 0 ∨ L'_next.IsHomogeneous 1 := Or.inr (isHomogeneous_homog1' _)
    have hQ'_hom : Q'.IsHomogeneous d := by
      rw [show d = t * (Fintype.card F - 1) + s + 1 by omega]
      exact isHomogeneous_prmMinWeightPoly F (Fintype.card F) ω_scaled hL'1 hL't1 hL'n1
    have hcw_Q'G' : codeword F Q' = codeword F G' := by
      ext P'
      by_cases hPX : P' ∈ projZeroFinset (X (Fin.last m) : MvP F (m + 1))
      · have hG'0 : codeword F G' P' = 0 := (mem_projZeroFinset_iff_codeword_eq_zero
          (mem_projReducedSubmodule_iff.mp hG'_mem).1).mp ((hsub_iff.mp hL0_sub) hPX)
        have hX0 : eval (normRep P') (X (Fin.last m) : MvP F (m + 1)) = 0 :=
          (mem_projZeroFinset_iff_eval_normRep (isHomogeneous_X F _)).mp hPX
        rw [hG'0]; simp [Q', prmMinWeightPoly, L'_t, hX0]
      · let y : Fin m → F := fun k ↦ normRep P' k.castSucc
        have hins : (Fin.last m).insertNth 1 y = normRep P' :=
          funext (Fin.lastCases (by simp [normRep_last_notMem_X_last' hPX]) fun _ ↦ by simp [y])
        have hG'ev : codeword F G' P' = eval y (dgmPoly (Fintype.card F) ω₀ ℓ ℓ_ex ω') := by
          rw [codeword_apply, ← hins, ← eval_dehomogenize, ← evalFuncLinearMap_apply, ← hg_eq,
            evalFuncLinearMap_apply]
        have hL't_ev : eval (normRep P') L'_t = ω₀ := by
          simp [L'_t, normRep_last_notMem_X_last' hPX]
        have hL'i_ev : ∀ i : Fin t, eval (normRep P') (L' i) = eval y (ℓ i) := fun i ↦ by
          rw [← hins, eval_homog1'_insertNth, mul_one,
            eval_eq_linearPart_add_coeff_zero (hdeg i)]
        rw [hG'ev, codeword_apply,
          show Q' = prmMinWeightPoly F (Fintype.card F) L' L'_t L'_next ω_scaled from rfl,
          prmMinWeightPoly_def, map_mul, map_mul, map_prod, map_prod, eval_dgmPoly]
        simp only [map_sub, map_pow, map_mul, eval_C, hL't_ev, hL'i_ev,
          FiniteField.pow_card_sub_one_eq_one ω₀ hω₀]
        congr 1
        by_cases hs0 : s = 0
        · subst hs0; simp
        · simp only [hs0, ↓reduceIte] at hlin
          refine prod_congr rfl fun j _ ↦ ?_
          rw [← hins, eval_homog1'_insertNth, mul_one,
            eval_eq_linearPart_add_coeff_zero hlin.1]
          simp [ω_scaled, mul_assoc, inv_mul_cancel₀ hω₀]
    have hlin' : if s = 0 then LinearIndependent F (Fin.snoc L' L'_t)
        else L'_next.IsHomogeneous 1 ∧
          LinearIndependent F (Fin.snoc (Fin.snoc L' L'_t) L'_next) := by
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte] at hlin ⊢
        rw [Fintype.linearIndependent_iff]; intro α hsum
        have hcQ'_ne : codeword F Q' ≠ 0 := by
          rw [hcw_Q'G']
          exact mt (codeword_eq_zero_iff_of_mem_projReducedSubmodule hG'_mem).mp hG'_ne
        obtain ⟨P₀, hP₀⟩ := Function.ne_iff.mp hcQ'_ne
        have hP₀_supp : P₀ ∈ codewordSupport (codeword F Q') := mem_codewordSupport_iff.mpr hP₀
        rw [codewordSupport_prmMinWeightPoly F ω_scaled hL'1 hL't1 hL'n1] at hP₀_supp
        have hP₀_t : eval (normRep P₀) L'_t ≠ 0 :=
          mt (mem_projZeroFinset_iff_eval_normRep hL't1).mpr hP₀_supp.2.1
        have hP₀_i : ∀ i : Fin t, eval (normRep P₀) (L' i) = 0 := fun i ↦
          (mem_projZeroFinset_iff_eval_normRep (hL'1 i)).mp (hP₀_supp.1 i)
        have hlast : α (Fin.last t) = 0 := by
          have hev := congrArg (eval (normRep P₀)) hsum
          rw [map_zero, map_sum, Fin.sum_univ_castSucc] at hev
          simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_eq_C_mul, map_mul, eval_C,
            hP₀_i, mul_zero, sum_const_zero, zero_add, mul_eq_zero] at hev
          exact hev.resolve_right hP₀_t
        have hrest : ∀ i : Fin t, α i.castSucc = 0 := fun i ↦ by
          refine Fintype.linearIndependent_iff.mp hlin (fun r ↦ α r.castSucc) ?_ i
          refine LinearMap.ext fun y ↦ ?_
          have hev := congrArg (eval ((Fin.last m).insertNth 0 y)) hsum
          rw [map_zero, map_sum, Fin.sum_univ_castSucc] at hev
          have hev_t : eval ((Fin.last m).insertNth 0 y) L'_t = 0 := by simp [L'_t]
          have hev_i : ∀ r : Fin t, eval ((Fin.last m).insertNth 0 y) (L' r) =
              linearPart (ℓ r) y := fun r ↦ by
            rw [eval_homog1'_insertNth, mul_zero, add_zero]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_eq_C_mul, map_mul, eval_C,
            hev_t, hev_i, mul_zero, add_zero] at hev
          simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.zero_apply, smul_eq_mul]
          exact hev
        exact Fin.lastCases hlast hrest
      · simp only [hs0, ↓reduceIte] at hlin ⊢
        refine ⟨isHomogeneous_homog1' _, ?_⟩
        rw [Fintype.linearIndependent_iff]; intro α hsum
        have hct : α (Fin.last t).castSucc = 0 := by
          by_contra hct
          have hwtQ' : #(codewordSupport (codeword F Q')) =
              (Fintype.card F - s) * Fintype.card F ^ (m - t - 1) := by
            have hsm1 := card_projZeroFinset_add_hammingNorm
              (mem_projReducedSubmodule_iff.mp hF_mem).1
            have hsm2 := card_projZeroFinset_add_hammingNorm
              (mem_projReducedSubmodule_iff.mp hG'_mem).1
            rw [← hcw_Q'G'] at hsm2
            rw [card_codewordSupport_eq_hammingNorm]
            rw [hcw] at hsm1
            have hmin := hammingMinDist_projectiveReedMullerCode_eq_minDistFormula F (m := m) hd
              (by omega) hd_eq hs
            rw [minDistFormula_of_lt htm] at hmin
            have hwt_c := hc.2.2; rw [hmin] at hwt_c; omega
          have hsupp_rel : ∀ P ∈ codewordSupport (codeword F Q'),
              (normRep P (Fin.last m) = 1 ∧
                (∀ i : Fin t, linearPart (ℓ i) (fun r ↦ normRep P r.castSucc) = -(ℓ i).coeff 0)) ∧
              α (Fin.last (t + 1)) ≠ 0 ∧
                linearPart ℓ_ex (fun r ↦ normRep P r.castSucc) =
                  -(α (Fin.last t).castSucc * ω₀) * (α (Fin.last (t + 1)))⁻¹ - ℓ_ex.coeff 0 := by
            intro P hP
            have hPs := hP
            rw [codewordSupport_prmMinWeightPoly F ω_scaled hL'1 hL't1 hL'n1] at hPs
            have hPX : P ∉ projZeroFinset (X (Fin.last m) : MvP F (m + 1)) := fun hX ↦
              hPs.2.1 ((mem_projZeroFinset_iff_eval_normRep hL't1).mpr <| by
                simp [L'_t, (mem_projZeroFinset_iff_eval_normRep (isHomogeneous_X F _)).mp hX])
            have hlast1 := normRep_last_notMem_X_last' hPX
            let y : Fin m → F := fun r ↦ normRep P r.castSucc
            have hins : (Fin.last m).insertNth 1 y = normRep P :=
              funext (Fin.lastCases (by simp [hlast1]) fun _ ↦ by simp [y])
            have hev_i : ∀ i : Fin t, linearPart (ℓ i) y = -(ℓ i).coeff 0 := fun i ↦ by
              have h0 := (mem_projZeroFinset_iff_eval_normRep (hL'1 i)).mp (hPs.1 i)
              rw [← hins, eval_homog1'_insertNth, mul_one, add_eq_zero_iff_eq_neg] at h0
              exact h0
            have hev_i0 : ∀ i : Fin t, eval (normRep P) (L' i) = 0 := fun i ↦
              (mem_projZeroFinset_iff_eval_normRep (hL'1 i)).mp (hPs.1 i)
            have hev_sum := congrArg (eval (normRep P)) hsum
            rw [map_zero, map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hev_sum
            simp only [Fin.snoc_last, Fin.snoc_castSucc, smul_eq_C_mul, map_mul, eval_C,
              hev_i0, mul_zero, sum_const_zero, zero_add] at hev_sum
            have hLt_ev : eval (normRep P) L'_t = ω₀ := by simp [L'_t, hlast1]
            rw [hLt_ev] at hev_sum
            have hcn : α (Fin.last (t + 1)) ≠ 0 := fun h0 ↦ by
              rw [h0, zero_mul, add_zero, mul_eq_zero] at hev_sum; exact hev_sum.elim hct hω₀
            refine ⟨⟨hlast1, hev_i⟩, hcn, ?_⟩
            have hLn_ev : eval (normRep P) L'_next = linearPart ℓ_ex y + ℓ_ex.coeff 0 := by
              rw [← hins, eval_homog1'_insertNth, mul_one]
            rw [hLn_ev] at hev_sum
            have hprod : α (Fin.last (t + 1)) * (linearPart ℓ_ex y + ℓ_ex.coeff 0) =
                -(α (Fin.last t).castSucc * ω₀) := eq_neg_of_add_eq_zero_right hev_sum
            have hsum_val : linearPart ℓ_ex y + ℓ_ex.coeff 0 =
                -(α (Fin.last t).castSucc * ω₀) * (α (Fin.last (t + 1)))⁻¹ := by
              rw [← hprod, mul_comm (α (Fin.last (t + 1))), mul_assoc, mul_inv_cancel₀ hcn, mul_one]
            exact eq_sub_of_add_eq hsum_val
          obtain ⟨B, hB⟩ :=
            exists_linearEquiv_comp_eq_proj_prefix (show t + 1 ≤ m by omega) hlin.2
          let φ : PP F m → Fin (m - (t + 1)) → F := fun P r ↦
            B.symm (fun k ↦ normRep P k.castSucc) ⟨t + 1 + r.1, by omega⟩
          have hφ_inj : Set.InjOn φ (codewordSupport (codeword F Q')) := by
            intro P₁ hP₁ P₂ hP₂ heq
            obtain ⟨⟨hl₁, hi₁⟩, -, hex₁⟩ := hsupp_rel P₁ hP₁
            obtain ⟨⟨hl₂, hi₂⟩, -, hex₂⟩ := hsupp_rel P₂ hP₂
            let y₁ : Fin m → F := fun k ↦ normRep P₁ k.castSucc
            let y₂ : Fin m → F := fun k ↦ normRep P₂ k.castSucc
            have hB_eq : B.symm y₁ = B.symm y₂ := by
              ext j
              by_cases hj : j.1 < t + 1
              · have hb := fun z : Fin m → F ↦
                  hB ⟨j.1, hj⟩ z
                have hb1 := hb (B.symm y₁); have hb2 := hb (B.symm y₂)
                rw [B.apply_symm_apply] at hb1 hb2
                rw [← hb1, ← hb2]
                by_cases hjt : j.1 < t
                · have hsn : (⟨j.1, hj⟩ : Fin (t + 1)) = (⟨j.1, hjt⟩ : Fin t).castSucc := rfl
                  simp only [hsn, Fin.snoc_castSucc]; rw [hi₁, hi₂]
                · have hjt_eq : (⟨j.1, hj⟩ : Fin (t + 1)) = Fin.last t := Fin.ext (by dsimp; omega)
                  simp only [hjt_eq, Fin.snoc_last]; rw [hex₁, hex₂]
              · have hr := congrFun heq ⟨j.1 - (t + 1), by omega⟩
                simpa [φ, y₁, y₂, show t + 1 + (j.1 - (t + 1)) = j.1 by omega] using hr
            have hy_eq : y₁ = y₂ := B.symm.injective hB_eq
            exact normRep_injective (funext (Fin.lastCases (hl₁.trans hl₂.symm)
              (congrFun hy_eq)))
          have hcard_le := card_le_card_of_injOn φ (fun _ _ ↦ mem_univ _) hφ_inj
          rw [card_univ, Fintype.card_fun, Fintype.card_fin, hwtQ',
            show m - (t + 1) = m - t - 1 by omega] at hcard_le
          have hpow : 0 < Fintype.card F ^ (m - t - 1) := pow_pos (by omega) _
          have hgt : Fintype.card F ^ (m - t - 1) <
              (Fintype.card F - s) * Fintype.card F ^ (m - t - 1) := by
            calc Fintype.card F ^ (m - t - 1)
                = 1 * Fintype.card F ^ (m - t - 1) := (one_mul _).symm
              _ < (Fintype.card F - s) * Fintype.card F ^ (m - t - 1) :=
                Nat.mul_lt_mul_of_pos_right (by omega) hpow
          omega
        have hrest : ∀ k : Fin (t + 1), Fin.lastCases (motive := fun _ ↦ F) (α (Fin.last (t + 1)))
            (fun i ↦ α i.castSucc.castSucc) k = (0 : F) := fun k ↦ by
          refine Fintype.linearIndependent_iff.mp hlin.2
            (Fin.lastCases (motive := fun _ ↦ F) (α (Fin.last (t + 1)))
              (fun i ↦ α i.castSucc.castSucc)) ?_ k
          refine LinearMap.ext fun y ↦ ?_
          have hev := congrArg (eval ((Fin.last m).insertNth 0 y)) hsum
          rw [map_zero, map_sum, Fin.sum_univ_castSucc, Fin.sum_univ_castSucc] at hev
          have hev_t : eval ((Fin.last m).insertNth 0 y) L'_t = 0 := by simp [L'_t]
          have hev_i : ∀ r : Fin t, eval ((Fin.last m).insertNth 0 y) (L' r) =
              linearPart (ℓ r) y := fun r ↦ by
            rw [eval_homog1'_insertNth, mul_zero, add_zero]
          have hev_n : eval ((Fin.last m).insertNth 0 y) L'_next = linearPart ℓ_ex y := by
            rw [eval_homog1'_insertNth, mul_zero, add_zero]
          simp only [Fin.snoc_castSucc, Fin.snoc_last, smul_eq_C_mul, map_mul, eval_C,
            hev_t, hev_i, hev_n, hct, zero_mul, add_zero] at hev
          simp only [LinearMap.sum_apply, LinearMap.add_apply, LinearMap.smul_apply,
            LinearMap.zero_apply, Fin.sum_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last,
            Fin.lastCases_castSucc, Fin.lastCases_last, smul_eq_mul]
          exact hev
        refine Fin.lastCases (motive := fun j ↦ α j = 0)
          (by simpa using hrest (Fin.last t))
          (Fin.lastCases (motive := fun j ↦ α j.castSucc = 0)
            hct fun i ↦ by simpa using hrest i.castSucc)
    let ψ : MvP F (m + 1) →ₐ[F] MvP F (m + 1) := mapAffinePoly A.symm.toLinearMap 0
    let L : Fin t → MvP F (m + 1) := fun i ↦ ψ (L' i)
    let Lt : MvP F (m + 1) := ψ L'_t
    let Lnext : MvP F (m + 1) := ψ L'_next
    let Q : MvP F (m + 1) := ψ Q'
    have hQ_eq : Q = prmMinWeightPoly F (Fintype.card F) L Lt Lnext ω_scaled := by
      simp [Q, Q', prmMinWeightPoly_def, L, Lt, Lnext, map_mul, map_prod, map_sub, map_pow]
    have hQ_hom : Q.IsHomogeneous d := isHomogeneous_mapAffinePoly_zero _ hQ'_hom
    have hQ_prm : IsPrmMinWeightPoly F m t s Q := by
      refine ⟨L, Lt, Lnext, ω_scaled, fun i ↦ isHomogeneous_mapAffinePoly_zero _ (hL'1 i),
        isHomogeneous_mapAffinePoly_zero _ hL't1, ?_, hωs_inj, hQ_eq⟩
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte] at hlin' ⊢
        have hsn : Fin.snoc L Lt =
            fun k ↦ mapAffinePoly A.symm.toLinearMap 0
              ((Fin.snoc L' L'_t : Fin (t + 1) → MvP F (m + 1)) k) := by
          ext k; refine Fin.lastCases ?_ (fun i ↦ ?_) k
          · simp [Lt, ψ]
          · simp [L, ψ]
        rw [hsn]
        exact linearIndependent_mapAffinePoly A hlin'
      · simp only [hs0, ↓reduceIte] at hlin' ⊢
        refine ⟨isHomogeneous_mapAffinePoly_zero _ hlin'.1, ?_⟩
        have hsn : Fin.snoc (Fin.snoc L Lt) Lnext = fun k ↦
            mapAffinePoly A.symm.toLinearMap 0
              ((Fin.snoc (Fin.snoc L' L'_t : Fin (t + 1) → MvP F (m + 1)) L'_next :
                Fin (t + 2) → MvP F (m + 1)) k) := by
          ext k; refine Fin.lastCases ?_ (Fin.lastCases ?_ fun i ↦ ?_) k
          · simp [Lnext, ψ]
          · simp [Lt, ψ]
          · simp [L, ψ]
        rw [hsn]
        exact linearIndependent_mapAffinePoly A hlin'.2
    have hcwQ : c = codeword F Q := by
      ext P; rw [← hcw, codeword_apply, codeword_apply, show Q = mapAffinePoly A.symm.toLinearMap
        0 Q' from rfl, eval_mapAffinePoly, add_zero, LinearEquiv.coe_coe]
      let w := A.symm (normRep P)
      have hw : w ≠ 0 := fun h0 ↦ normRep_ne_zero P (A.symm.injective (h0.trans (map_zero _).symm))
      obtain ⟨u, _, hu⟩ := exists_ne_zero_smul_normRep hw rfl
      have hG'_hom := (mem_projReducedSubmodule_iff.mp hG'_mem).1
      have hcw_pt := congrFun hcw_Q'G' (Projectivization.mk F w hw)
      simp only [codeword_apply] at hcw_pt
      rw [← hevalG (normRep P)]
      change eval w G' = eval w Q'
      rw [hu, hG'_hom.eval_smul, hQ'_hom.eval_smul, hcw_pt]
    exact ⟨Q, hQ_hom, hQ_prm, hcwQ⟩

/-- **Theorem 4.3 (`prm:charmin`, full bidirectional characterization)**: for
`1 ≤ d ≤ m(q - 1) + 1` and `d - 1 = t(q - 1) + s` (`0 ≤ s < q - 1`), `c` is a minimum-weight
codeword of `projectiveReedMullerCode F d m` if and only if `c = codeword F Q` for some homogeneous
degree-`d` polynomial `Q` satisfying `IsPrmMinWeightPoly F m t s Q`. -/
theorem isMinWeightCodeword_projectiveReedMullerCode_iff {F : Type*} [Field F] [Fintype F]
    [DecidableEq F] {m d t s : ℕ} (hd : 1 ≤ d) (hd_le : d ≤ m * (Fintype.card F - 1) + 1)
    (hd_eq : d - 1 = t * (Fintype.card F - 1) + s) (hs : s < Fintype.card F - 1)
    (c : ℙ F (Fin (m + 1) → F) → F) :
    IsMinWeightCodeword (projectiveReedMullerCode F d m) c ↔
      ∃ Q : MvPolynomial (Fin (m + 1)) F,
        Q.IsHomogeneous d ∧ IsPrmMinWeightPoly F m t s Q ∧ c = codeword F Q :=
  ⟨exists_isPrmMinWeightPoly_of_isMinWeightCodeword hd hd_le hd_eq hs,
    fun ⟨_, _, hQ_prm, heq⟩ ↦
      heq ▸ (isMinWeightCodeword_of_isPrmMinWeightPoly hd hd_le hd_eq hs hQ_prm).2⟩

end Papers.arxiv_2309_10196
