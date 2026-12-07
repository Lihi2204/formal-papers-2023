module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v3, https://arxiv.org/abs/2310.10361v3, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LangWeilHypersurface.ProjectiveHypersurface.Basic
public import Mathlib.FieldTheory.Finite.Extension

import Mathlib.Algebra.CharP.CharAndCard

/-!
# Exceptional Cases for Galois-Orbit Avoidance (`arXiv:2310.10361`, Section 6)

This module proves **Rabin's irreducibility criterion** over finite fields
(`Papers.«arxiv-2310.10361».irreducible_of_rabin`), base-change irreducibility of odd-degree binary
irreducibles over fields of order `4`
(`Papers.«arxiv-2310.10361».irreducible_map_of_odd_natDegree_of_card_four`), and the
six exceptional cases `(n, q, d) ∈ {(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5),
(2, 5, 5)}` completing the proof of `thm:main` in Asgarli--Ghioca--Reichstein (`arXiv:2310.10361`).

For each exceptional triple `(2, q, d)` with `m = (2 + d).choose 2`, we certify an explicit
degree-`m` polynomial `g` over `ZMod p` via a kernel-verified `List ℕ` mod-`p` Frobenius and
Bézout-witness verifier, deduce irreducibility of `g` over `F` (`|F| = q`), certify full rank of
the `m × m` degree-`d` monomial evaluation matrix at the Macaulay2 witness point in
`AdjoinRoot g_F` via a row-by-row inverse matrix `Minv`, and transport linear independence to any
extension `E / F` of degree `m` via `FiniteField.algEquivExtension`.

## Main declarations

* `Papers.«arxiv-2310.10361».irreducible_of_rabin`: Rabin's irreducibility criterion over finite
  fields.
* `Papers.«arxiv-2310.10361».irreducible_map_of_odd_natDegree_of_card_four`: an odd-degree
  irreducible polynomial over `ZMod 2` remains irreducible over any field of order `4`.
* `Papers.«arxiv-2310.10361».exceptional_2_3_3`,
  `Papers.«arxiv-2310.10361».exceptional_2_3_4`,
  `Papers.«arxiv-2310.10361».exceptional_2_3_5`,
  `Papers.«arxiv-2310.10361».exceptional_2_4_4`,
  `Papers.«arxiv-2310.10361».exceptional_2_4_5`,
  `Papers.«arxiv-2310.10361».exceptional_2_5_5`: existence of a point in
  `ℙ²(E)` avoiding all degree-`d` hypersurfaces over `F` for each of the six exceptional triples.
* `Papers.«arxiv-2310.10361».exists_point_not_mem_projectiveZeroSet_exceptional`: unified
  exceptional-case theorem for any `(n, q, d)` among the six exceptional triples.

## Source correspondence

`hypersurfaces-v8.tex` (Section 6, lines 737–753) and
`anc/macaulay2-code.txt`:
* `(2, 3, 3)`: `exceptional_2_3_3` (`g = a¹⁰ + a⁴ + a + 1`, `P = (a : a⁸ : 1)`).
* `(2, 3, 4)`: `exceptional_2_3_4` (`g = a¹⁵ + a² - 1`, `P = (a : a⁹ : 1)`).
* `(2, 3, 5)`: `exceptional_2_3_5` (`g = a²¹ + a¹⁶ - 1`, `P = (a : a¹⁸ : 1)`).
* `(2, 4, 4)`: `exceptional_2_4_4` (`g = a¹⁵ + a + 1`, `P = (a³ : a⁸ : 1)`).
* `(2, 4, 5)`: `exceptional_2_4_5` (`g = a²¹ + a² + 1`, `P = (a⁶ : a¹¹ : 1)`).
* `(2, 5, 5)`: `exceptional_2_5_5` (`g = a²¹ + a¹⁸ + a¹⁴ + 1`, `P = (a : a⁹ : 1)`).
-/

@[expose] public section

namespace Papers.arxiv_2310_10361

section RabinAndBaseChange

open Polynomial

/-! ### 1. Rabin Irreducibility and Odd-Degree Base Change to Order Four -/

/-- **Rabin's irreducibility criterion over finite fields.** Let `K` be a finite field of
cardinality `q`, and let `g : K[X]` have positive degree `m = g.natDegree`. If
`g ∣ X ^ q ^ m - X` and `IsCoprime g (X ^ q ^ (m / r) - X)` for every prime factor `r` of `m`,
then `g` is irreducible. -/
theorem irreducible_of_rabin {K : Type*} [Field K] [Finite K] {g : K[X]}
    (hd : 0 < g.natDegree) (hdvd : g ∣ X ^ Nat.card K ^ g.natDegree - X)
    (hcop : ∀ r : ℕ, r.Prime → r ∣ g.natDegree →
      IsCoprime g (X ^ Nat.card K ^ (g.natDegree / r) - X)) :
    Irreducible g := by
  refine (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hd).mpr ⟨hdvd, fun a ha hne ↦ ?_⟩
  have hpos_div : 0 < g.natDegree / a := by
    rcases Nat.eq_zero_or_pos a with rfl | ha_pos
    · exact absurd (zero_dvd_iff.mp ha) hd.ne'
    · exact Nat.div_pos (Nat.le_of_dvd hd ha) ha_pos
  have hne_one : g.natDegree / a ≠ 1 := fun h1 ↦
    hne (by rw [← Nat.mul_div_cancel' ha, h1, mul_one])
  have hgt : 1 < g.natDegree / a := lt_of_le_of_ne hpos_div hne_one.symm
  let r : ℕ := (g.natDegree / a).minFac
  have hr : r.Prime := Nat.minFac_prime hgt.ne'
  have hr_div : r ∣ g.natDegree / a := Nat.minFac_dvd _
  have hr_m : r ∣ g.natDegree := hr_div.trans (Nat.div_dvd_of_dvd ha)
  have ha_mr : a ∣ g.natDegree / r := by
    rw [Nat.dvd_div_iff_mul_dvd hr_m, mul_comm]
    have hmul : a * r ∣ a * (g.natDegree / a) := Nat.mul_dvd_mul_left a hr_div
    rwa [Nat.mul_div_cancel' ha] at hmul
  exact (hcop r hr hr_m).of_isCoprime_of_dvd_right (dvd_pow_pow_sub_self_of_dvd ha_mr)

/-- An irreducible polynomial of odd degree over `ZMod 2` remains irreducible over any field `F` of
cardinality `4`. -/
theorem irreducible_map_of_odd_natDegree_of_card_four {F : Type*} [Field F] [Fintype F]
    [Algebra (ZMod 2) F] (hF : Fintype.card F = 4) {g : (ZMod 2)[X]} (hg : Irreducible g)
    (hodd : Odd g.natDegree) :
    Irreducible (g.map (algebraMap (ZMod 2) F)) := by
  have hf_inj : Function.Injective (algebraMap (ZMod 2) F) := (algebraMap (ZMod 2) F).injective
  have hdF : 0 < (g.map (algebraMap (ZMod 2) F)).natDegree := by
    rw [natDegree_map_eq_of_injective hf_inj]
    exact hg.natDegree_pos
  have hcardF : Nat.card F = 4 := Nat.card_eq_fintype_card.trans hF
  have hcard2 : Nat.card (ZMod 2) = 2 := Nat.card_zmod 2
  have hg_dvd : g ∣ X ^ 2 ^ (2 * g.natDegree) - X := by
    have h := hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mp (dvd_mul_left g.natDegree 2)
    rwa [hcard2] at h
  have hgF_dvd : g.map (algebraMap (ZMod 2) F) ∣
      X ^ Nat.card F ^ (g.map (algebraMap (ZMod 2) F)).natDegree - X := by
    rw [natDegree_map_eq_of_injective hf_inj, hcardF]
    rw [show (4 : ℕ) ^ g.natDegree = 2 ^ (2 * g.natDegree) by
      rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]
    simpa [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] using
      map_dvd (algebraMap (ZMod 2) F) hg_dvd
  refine (irreducible_iff_dvd_X_pow_card_pow_sub_X_and_isCoprime hdF).mpr
    ⟨hgF_dvd, fun k hk hne ↦ ?_⟩
  rw [natDegree_map_eq_of_injective hf_inj] at hk hne
  have hk_lt : k < g.natDegree :=
    lt_of_le_of_ne (Nat.le_of_dvd hg.natDegree_pos hk) hne
  have hk_ne0 : k ≠ 0 := by
    rintro rfl
    exact hg.natDegree_pos.ne' (zero_dvd_iff.mp hk)
  have hndvd_k : ¬ g.natDegree ∣ k :=
    fun h ↦ absurd (Nat.le_of_dvd (Nat.pos_of_ne_zero hk_ne0) h) hk_lt.not_ge
  have hcop2 : Nat.Coprime g.natDegree 2 := by
    rwa [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd, ← even_iff_two_dvd,
      ← Nat.not_odd_iff_even, not_not]
  have hndvd_2k : ¬ g.natDegree ∣ 2 * k :=
    fun h ↦ hndvd_k (hcop2.dvd_of_dvd_mul_left h)
  have hndvd_poly : ¬ g ∣ X ^ 2 ^ (2 * k) - X := by
    intro h
    have h' : g ∣ X ^ Nat.card (ZMod 2) ^ (2 * k) - X := by rwa [hcard2]
    exact hndvd_2k (hg.natDegree_dvd_iff_dvd_X_pow_card_pow_sub_X.mpr h')
  have hcop_2 : IsCoprime g (X ^ 2 ^ (2 * k) - X) := hg.coprime_iff_not_dvd.mpr hndvd_poly
  have hcop_F := hcop_2.map (mapRingHom (algebraMap (ZMod 2) F))
  simp only [coe_mapRingHom, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X] at hcop_F
  rwa [hcardF, show (4 : ℕ) ^ k = 2 ^ (2 * k) by rw [show (4 : ℕ) = 2 ^ 2 by rfl, ← pow_mul]]

end RabinAndBaseChange

/-! ### 2. Kernel-Verified List Polynomial Mod-g and Inverse-Matrix Verifier -/

section ListPolyVerifier

private noncomputable def polyListEval {R : Type*} [Semiring R] : List R → Polynomial R
  | [] => 0
  | a :: as => Polynomial.C a + Polynomial.X * polyListEval as

private noncomputable def polyListEvalMod (p : ℕ) (as : List ℕ) : Polynomial (ZMod p) :=
  polyListEval (as.map Nat.cast)

private lemma polyListEvalMod_nil (p : ℕ) : polyListEvalMod p [] = 0 := rfl

private lemma polyListEvalMod_cons (p a : ℕ) (as : List ℕ) :
    polyListEvalMod p (a :: as) =
      Polynomial.C (a : ZMod p) + Polynomial.X * polyListEvalMod p as := rfl

private lemma polyListEvalMod_one (p : ℕ) : polyListEvalMod p [1] = 1 := by
  simp [polyListEvalMod, polyListEval]

private lemma polyListEvalMod_X (p : ℕ) : polyListEvalMod p [0, 1] = Polynomial.X := by
  simp [polyListEvalMod, polyListEval]

private lemma polyListEvalMod_append_singleton (p : ℕ) (as : List ℕ) (b : ℕ) :
    polyListEvalMod p (as ++ [b]) =
      polyListEvalMod p as + Polynomial.C (b : ZMod p) * Polynomial.X ^ as.length := by
  induction as with
  | nil => simp [polyListEvalMod, polyListEval]
  | cons a as ih =>
    simp only [List.cons_append, polyListEvalMod_cons, ih, List.length_cons, pow_succ']
    ring

private lemma degree_polyListEvalMod_lt (p : ℕ) [Fact p.Prime] (as : List ℕ) :
    (polyListEvalMod p as).degree < (as.length : WithBot ℕ) := by
  induction as with
  | nil => simp [polyListEvalMod, polyListEval]
  | cons a as ih =>
    simp only [polyListEvalMod_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
    refine lt_of_le_of_lt (Polynomial.degree_add_le _ _) (max_lt ?_ ?_)
    · exact lt_of_le_of_lt Polynomial.degree_C_le (WithBot.coe_lt_coe.mpr (Nat.succ_pos _))
    · refine lt_of_le_of_lt (Polynomial.degree_mul_le _ _) ?_
      rw [Polynomial.degree_X]
      have h1 : (1 : WithBot ℕ) ≠ ⊥ := by simp
      simpa [add_comm] using WithBot.add_lt_add_left h1 ih

private lemma monic_polyListEvalMod_append_one (p : ℕ) [Fact p.Prime] (gLo : List ℕ) :
    (polyListEvalMod p (gLo ++ [1])).Monic ∧
      (polyListEvalMod p (gLo ++ [1])).natDegree = gLo.length := by
  have heq : polyListEvalMod p (gLo ++ [1]) =
      Polynomial.X ^ gLo.length + polyListEvalMod p gLo := by
    rw [polyListEvalMod_append_singleton, Nat.cast_one, map_one, one_mul, add_comm]
  have hlt : (polyListEvalMod p gLo).degree <
      (Polynomial.X ^ gLo.length : Polynomial (ZMod p)).degree := by
    rw [Polynomial.degree_X_pow]
    exact degree_polyListEvalMod_lt p gLo
  rw [heq]
  exact ⟨(Polynomial.monic_X_pow gLo.length).add_of_left hlt,
    by rw [Polynomial.natDegree_add_eq_left_of_degree_lt hlt, Polynomial.natDegree_X_pow]⟩

private def listPolyTrimNat (p : ℕ) : List ℕ → List ℕ
  | [] => []
  | a :: as =>
    let r := a % p
    match listPolyTrimNat p as with
    | [] => if r == 0 then [] else [r]
    | bs => r :: bs

private lemma polyListEvalMod_listPolyTrimNat (p : ℕ) (as : List ℕ) :
    polyListEvalMod p (listPolyTrimNat p as) = polyListEvalMod p as := by
  induction as with
  | nil => rfl
  | cons a as ih =>
    simp only [listPolyTrimNat, polyListEvalMod_cons, ← ih]
    cases h : listPolyTrimNat p as with
    | nil =>
      by_cases ha : a % p = 0
      · have haz : (a : ZMod p) = 0 := by rw [← ZMod.natCast_mod, ha, Nat.cast_zero]
        simp [ha, haz, polyListEvalMod, polyListEval]
      · simp [ha, polyListEvalMod, polyListEval]
    | cons b bs =>
      simp [polyListEvalMod_cons]

private def listPolyAddNat (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], bs => bs.map (· % p)
  | as, [] => as.map (· % p)
  | a :: as, b :: bs => ((a + b) % p) :: listPolyAddNat p as bs

private lemma polyListEvalMod_map_mod (p : ℕ) (as : List ℕ) :
    polyListEvalMod p (as.map (· % p)) = polyListEvalMod p as := by
  induction as with
  | nil => rfl
  | cons a as ih => simp [polyListEvalMod_cons, ih]

private lemma polyListEvalMod_listPolyAddNat (p : ℕ) (as bs : List ℕ) :
    polyListEvalMod p (listPolyAddNat p as bs) =
      polyListEvalMod p as + polyListEvalMod p bs := by
  induction as generalizing bs with
  | nil => simp [listPolyAddNat, polyListEvalMod_nil, polyListEvalMod_map_mod]
  | cons a as ih =>
    cases bs with
    | nil =>
      simp only [listPolyAddNat, polyListEvalMod_map_mod, polyListEvalMod_cons]
      rw [polyListEvalMod_nil, add_zero]
    | cons b bs =>
      simp only [listPolyAddNat, polyListEvalMod_cons, ZMod.natCast_mod, Nat.cast_add, ih,
        map_add]
      ring

private lemma length_listPolyAddNat_le (p : ℕ) (as bs : List ℕ) :
    (listPolyAddNat p as bs).length ≤ max as.length bs.length := by
  induction as generalizing bs with
  | nil => simp [listPolyAddNat]
  | cons a as ih =>
    cases bs with
    | nil => simp [listPolyAddNat]
    | cons b bs =>
      simp only [listPolyAddNat, List.length_cons]
      have h := ih bs
      omega

private def listPolyNegNat (p : ℕ) (as : List ℕ) : List ℕ :=
  as.map fun a ↦ (p - a % p) % p

private lemma polyListEvalMod_listPolyNegNat (p : ℕ) (hp : 0 < p) (as : List ℕ) :
    polyListEvalMod p (listPolyNegNat p as) = -polyListEvalMod p as := by
  induction as with
  | nil => simp [listPolyNegNat, polyListEvalMod_nil]
  | cons a as ih =>
    simp only [listPolyNegNat, List.map_cons, polyListEvalMod_cons] at ih ⊢
    have hsub : (((p - a % p) % p : ℕ) : ZMod p) = -(a : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt a hp).le, ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod]
    rw [ih, hsub, map_neg]
    ring

private def listPolySubNat (p : ℕ) (as bs : List ℕ) : List ℕ :=
  listPolyAddNat p as (listPolyNegNat p bs)

private lemma polyListEvalMod_listPolySubNat (p : ℕ) (hp : 0 < p) (as bs : List ℕ) :
    polyListEvalMod p (listPolySubNat p as bs) =
      polyListEvalMod p as - polyListEvalMod p bs := by
  rw [listPolySubNat, polyListEvalMod_listPolyAddNat, polyListEvalMod_listPolyNegNat p hp,
    sub_eq_add_neg]

private def listPolyScaleNat (p c : ℕ) (as : List ℕ) : List ℕ :=
  as.map fun a ↦ (c * a) % p

private lemma polyListEvalMod_listPolyScaleNat (p c : ℕ) (as : List ℕ) :
    polyListEvalMod p (listPolyScaleNat p c as) =
      Polynomial.C (c : ZMod p) * polyListEvalMod p as := by
  induction as with
  | nil => simp [listPolyScaleNat, polyListEvalMod_nil]
  | cons a as ih =>
    simp only [listPolyScaleNat, List.map_cons, polyListEvalMod_cons, ZMod.natCast_mod,
      Nat.cast_mul] at ih ⊢
    rw [ih, map_mul]
    ring

private def listPolyMulNat (p : ℕ) : List ℕ → List ℕ → List ℕ
  | [], _ => []
  | a :: as, bs => listPolyAddNat p (listPolyScaleNat p a bs) (0 :: listPolyMulNat p as bs)

private lemma polyListEvalMod_listPolyMulNat (p : ℕ) (as bs : List ℕ) :
    polyListEvalMod p (listPolyMulNat p as bs) =
      polyListEvalMod p as * polyListEvalMod p bs := by
  induction as with
  | nil => simp [listPolyMulNat, polyListEvalMod_nil]
  | cons a as ih =>
    simp only [listPolyMulNat, polyListEvalMod_listPolyAddNat, polyListEvalMod_listPolyScaleNat,
      polyListEvalMod_cons, Nat.cast_zero, map_zero, zero_add, ih]
    ring

private def splitLastAux {R : Type*} : R → List R → List R × R
  | a, [] => ([], a)
  | a, b :: bs =>
    let res := splitLastAux b bs
    (a :: res.1, res.2)

private lemma splitLastAux_length {R : Type*} (a : R) (bs : List R) :
    (splitLastAux a bs).1.length = bs.length := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [splitLastAux, List.length_cons]
    exact congrArg Nat.succ (ih b)

private lemma splitLastAux_append {R : Type*} (a : R) (bs : List R) :
    (splitLastAux a bs).1 ++ [(splitLastAux a bs).2] = a :: bs := by
  induction bs generalizing a with
  | nil => rfl
  | cons b bs ih =>
    simp only [splitLastAux, List.cons_append]
    exact congrArg (a :: ·) (ih b)

private def listModStepNat (p m : ℕ) (gLo : List ℕ) (c : ℕ) (r : List ℕ) : List ℕ :=
  if r.length < m then (c % p) :: r
  else
    let sp := splitLastAux c r
    let negTop := (p - sp.2 % p) % p
    listPolyAddNat p sp.1 (listPolyScaleNat p negTop gLo)

private lemma length_listModStepNat_le (p : ℕ) {m : ℕ} {gLo : List ℕ}
    (hg : gLo.length = m) (c : ℕ) {r : List ℕ} (hr : r.length ≤ m) :
    (listModStepNat p m gLo c r).length ≤ m := by
  unfold listModStepNat
  split_ifs with h
  · exact Nat.succ_le_of_lt h
  · have hrm : r.length = m := le_antisymm hr (not_lt.mp h)
    refine (length_listPolyAddNat_le p _ _).trans ?_
    rw [splitLastAux_length, hrm, listPolyScaleNat, List.length_map, hg, max_self]

private lemma dvd_polyListEvalMod_listModStepNat_sub {p m : ℕ} (hp : 0 < p) {gLo : List ℕ}
    (hg : gLo.length = m) (c : ℕ) {r : List ℕ} (hr : r.length ≤ m) :
    polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (listModStepNat p m gLo c r) -
        (Polynomial.C (c : ZMod p) + Polynomial.X * polyListEvalMod p r) := by
  unfold listModStepNat
  split_ifs with h
  · simp [polyListEvalMod_cons]
  · have hrm : r.length = m := le_antisymm hr (not_lt.mp h)
    have hsp_len : (splitLastAux c r).1.length = m := (splitLastAux_length c r).trans hrm
    have hcr : polyListEvalMod p (splitLastAux c r).1 +
        Polynomial.C ((splitLastAux c r).2 : ZMod p) * Polynomial.X ^ m =
        Polynomial.C (c : ZMod p) + Polynomial.X * polyListEvalMod p r := by
      have happ := congrArg (polyListEvalMod p) (splitLastAux_append c r)
      rw [polyListEvalMod_append_singleton, hsp_len] at happ
      simpa [polyListEvalMod_cons] using happ
    have hneg : (((p - (splitLastAux c r).2 % p) % p : ℕ) : ZMod p) =
        -((splitLastAux c r).2 : ZMod p) := by
      rw [ZMod.natCast_mod, Nat.cast_sub (Nat.mod_lt _ hp).le, ZMod.natCast_self, zero_sub,
        ZMod.natCast_mod]
    refine ⟨-Polynomial.C ((splitLastAux c r).2 : ZMod p), ?_⟩
    rw [polyListEvalMod_listPolyAddNat, polyListEvalMod_listPolyScaleNat,
      polyListEvalMod_append_singleton, hg, hneg, ← hcr, map_neg, Nat.cast_one, map_one, one_mul]
    ring

private def listPolyModNat (p m : ℕ) (gLo as : List ℕ) : List ℕ :=
  as.foldr (listModStepNat p m gLo) []

private lemma length_listPolyModNat_le (p : ℕ) {m : ℕ} {gLo : List ℕ}
    (hg : gLo.length = m) (as : List ℕ) :
    (listPolyModNat p m gLo as).length ≤ m := by
  induction as with
  | nil => simp [listPolyModNat]
  | cons a as ih => exact length_listModStepNat_le p hg a ih

private lemma dvd_polyListEvalMod_listPolyModNat_sub {p m : ℕ} (hp : 0 < p) {gLo : List ℕ}
    (hg : gLo.length = m) (as : List ℕ) :
    polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (listPolyModNat p m gLo as) - polyListEvalMod p as := by
  induction as with
  | nil => simp [listPolyModNat, polyListEvalMod_nil]
  | cons a as ih =>
    have hstep := dvd_polyListEvalMod_listModStepNat_sub hp hg a (length_listPolyModNat_le p hg as)
    have hmul : polyListEvalMod p (gLo ++ [1]) ∣
        Polynomial.X * (polyListEvalMod p (listPolyModNat p m gLo as) - polyListEvalMod p as) :=
      dvd_mul_of_dvd_right ih _
    have hsum := dvd_add hstep hmul
    convert hsum using 1
    simp only [listPolyModNat, List.foldr_cons, polyListEvalMod_cons]
    ring

private def listPolyModTrimNat (p m : ℕ) (gLo as : List ℕ) : List ℕ :=
  listPolyTrimNat p (listPolyModNat p m gLo as)

private lemma dvd_polyListEvalMod_listPolyModTrimNat_sub {p m : ℕ} (hp : 0 < p) {gLo : List ℕ}
    (hg : gLo.length = m) (as : List ℕ) :
    polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (listPolyModTrimNat p m gLo as) - polyListEvalMod p as := by
  rw [listPolyModTrimNat, polyListEvalMod_listPolyTrimNat]
  exact dvd_polyListEvalMod_listPolyModNat_sub hp hg as

private def listPolyPowModAux (p m : ℕ) (gLo r : List ℕ) : ℕ → ℕ → List ℕ
  | 0, _ => listPolyModTrimNat p m gLo [1]
  | _ + 1, 0 => listPolyModTrimNat p m gLo [1]
  | fuel + 1, e + 1 =>
    let half := listPolyPowModAux p m gLo r fuel ((e + 1) / 2)
    let sq := listPolyModTrimNat p m gLo (listPolyMulNat p half half)
    if (e + 1) % 2 == 0 then sq
    else listPolyModTrimNat p m gLo (listPolyMulNat p r sq)

private def listPolyPowModNat (p m : ℕ) (gLo r : List ℕ) (e : ℕ) : List ℕ :=
  listPolyPowModAux p m gLo r e e

private lemma dvd_polyListEvalMod_listPolyPowModAux_sub {p m : ℕ} (hp : 0 < p) {gLo : List ℕ}
    (hg : gLo.length = m) (r : List ℕ) (fuel e : ℕ) (he : e ≤ fuel) :
    polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (listPolyPowModAux p m gLo r fuel e) - (polyListEvalMod p r) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := Nat.le_zero.mp he
    subst he0
    simpa [listPolyPowModAux, polyListEvalMod_one] using
      dvd_polyListEvalMod_listPolyModTrimNat_sub hp hg [1]
  | succ fuel ih =>
    cases e with
    | zero =>
      simpa [listPolyPowModAux, polyListEvalMod_one] using
        dvd_polyListEvalMod_listPolyModTrimNat_sub hp hg [1]
    | succ n =>
      have hhalf := ih ((n + 1) / 2) (by omega)
      let half := listPolyPowModAux p m gLo r fuel ((n + 1) / 2)
      let sq := listPolyModTrimNat p m gLo (listPolyMulNat p half half)
      have hsq_mod : polyListEvalMod p (gLo ++ [1]) ∣
          polyListEvalMod p sq - (polyListEvalMod p half) ^ 2 := by
        simpa [sq, pow_two, polyListEvalMod_listPolyMulNat] using
          dvd_polyListEvalMod_listPolyModTrimNat_sub hp hg (listPolyMulNat p half half)
      have hhalf_sq : polyListEvalMod p half - (polyListEvalMod p r) ^ ((n + 1) / 2) ∣
          (polyListEvalMod p half) ^ 2 - ((polyListEvalMod p r) ^ ((n + 1) / 2)) ^ 2 :=
        sub_dvd_pow_sub_pow _ _ 2
      have hsq : polyListEvalMod p (gLo ++ [1]) ∣
          polyListEvalMod p sq - (polyListEvalMod p r) ^ (2 * ((n + 1) / 2)) := by
        have hsum := dvd_add hsq_mod (hhalf.trans hhalf_sq)
        convert hsum using 1
        rw [← pow_mul, mul_comm]
        ring
      change polyListEvalMod p (gLo ++ [1]) ∣
        polyListEvalMod p (if (n + 1) % 2 == 0 then sq else
          listPolyModTrimNat p m gLo (listPolyMulNat p r sq)) - (polyListEvalMod p r) ^ (n + 1)
      by_cases heven : (n + 1) % 2 = 0
      · have hdiv2 : 2 * ((n + 1) / 2) = n + 1 := by omega
        simpa [heven, hdiv2] using hsq
      · have hdiv2 : 2 * ((n + 1) / 2) + 1 = n + 1 := by omega
        have hodd_b : ((n + 1) % 2 == 0) = false := beq_false_of_ne heven
        rw [hodd_b]
        simp only [Bool.false_eq_true, ↓reduceIte]
        have hmod2 := dvd_polyListEvalMod_listPolyModTrimNat_sub hp hg (listPolyMulNat p r sq)
        rw [polyListEvalMod_listPolyMulNat] at hmod2
        have hmul := dvd_mul_of_dvd_right hsq (polyListEvalMod p r)
        have hsum := dvd_add hmod2 hmul
        have hpow_eq : (polyListEvalMod p r) ^ (n + 1) =
            polyListEvalMod p r * (polyListEvalMod p r) ^ (2 * ((n + 1) / 2)) := by
          conv_lhs => rw [← hdiv2]
          rw [pow_succ']
        rw [hpow_eq]
        convert hsum using 1
        ring

private lemma dvd_polyListEvalMod_listPolyPowModNat_sub {p m : ℕ} (hp : 0 < p) {gLo : List ℕ}
    (hg : gLo.length = m) (r : List ℕ) (e : ℕ) :
    polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (listPolyPowModNat p m gLo r e) - (polyListEvalMod p r) ^ e :=
  dvd_polyListEvalMod_listPolyPowModAux_sub hp hg r e e le_rfl

private lemma dvd_polyListEvalMod_steps_getD {p m : ℕ} (hp : 0 < p) {gLo : List ℕ}
    (hg : gLo.length = m) (steps : List (List ℕ))
    (hchain : ∀ i : Fin m,
      steps.getD i.1 [] = listPolyPowModNat p m gLo (([0, 1] :: steps).getD i.1 []) p)
    (k : ℕ) (hk : k ≤ m) :
    polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (([0, 1] :: steps).getD k []) - Polynomial.X ^ (p ^ k) := by
  induction k with
  | zero => simp [polyListEvalMod_X]
  | succ k ih =>
    have hk_lt : k < m := hk
    have ih' := ih (Nat.le_of_lt hk_lt)
    have hpow := dvd_polyListEvalMod_listPolyPowModNat_sub hp hg
      (([0, 1] :: steps).getD k []) p
    rw [← hchain ⟨k, hk_lt⟩] at hpow
    have hdvd_p : polyListEvalMod p (([0, 1] :: steps).getD k []) - Polynomial.X ^ (p ^ k) ∣
        (polyListEvalMod p (([0, 1] :: steps).getD k [])) ^ p -
          (Polynomial.X ^ (p ^ k)) ^ p :=
      sub_dvd_pow_sub_pow _ _ p
    have hsum := dvd_add hpow (ih'.trans hdvd_p)
    convert hsum using 1
    simp only [List.getD_eq_getElem?_getD, List.getElem?_cons_succ, pow_succ, pow_mul]
    ring

private lemma irreducible_polyListEvalMod_of_chain {p m r₁ r₂ : ℕ} [Fact p.Prime]
    {gLo u₁ v₁ u₂ v₂ : List ℕ} {steps : List (List ℕ)}
    (hg_len : gLo.length = m) (hm : 0 < m)
    (hchain : ∀ i : Fin m,
      steps.getD i.1 [] = listPolyPowModNat p m gLo (([0, 1] :: steps).getD i.1 []) p)
    (hlast : ([0, 1] :: steps).getD m [] = [0, 1])
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ m → r = r₁ ∨ r = r₂)
    (hbez₁ : listPolyTrimNat p (listPolyAddNat p (listPolyMulNat p u₁ (gLo ++ [1]))
      (listPolyMulNat p v₁ (listPolySubNat p (([0, 1] :: steps).getD (m / r₁) []) [0, 1]))) = [1])
    (hbez₂ : listPolyTrimNat p (listPolyAddNat p (listPolyMulNat p u₂ (gLo ++ [1]))
      (listPolyMulNat p v₂ (listPolySubNat p (([0, 1] :: steps).getD (m / r₂) []) [0, 1]))) = [1]) :
    Irreducible (polyListEvalMod p (gLo ++ [1])) := by
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hdeg : (polyListEvalMod p (gLo ++ [1])).natDegree = m :=
    (monic_polyListEvalMod_append_one p gLo).2.trans hg_len
  have hdvd_k : ∀ k ≤ m, polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (([0, 1] :: steps).getD k []) - Polynomial.X ^ (p ^ k) :=
    dvd_polyListEvalMod_steps_getD hp hg_len steps hchain
  have hdvd_m : polyListEvalMod p (gLo ++ [1]) ∣
      Polynomial.X ^ Nat.card (ZMod p) ^ (polyListEvalMod p (gLo ++ [1])).natDegree -
        Polynomial.X := by
    rw [hdeg, Nat.card_zmod, ← dvd_neg, neg_sub]
    have hm_dvd := hdvd_k m le_rfl
    rwa [hlast, polyListEvalMod_X] at hm_dvd
  refine irreducible_of_rabin (hdeg ▸ hm) hdvd_m fun r hr hrdvd ↦ ?_
  rw [hdeg] at hrdvd ⊢
  rw [Nat.card_zmod]
  have hcop_of : ∀ {k : ℕ} (hk : k ≤ m) {u v : List ℕ},
      listPolyTrimNat p (listPolyAddNat p (listPolyMulNat p u (gLo ++ [1]))
        (listPolyMulNat p v (listPolySubNat p (([0, 1] :: steps).getD k []) [0, 1]))) = [1] →
      IsCoprime (polyListEvalMod p (gLo ++ [1])) (Polynomial.X ^ p ^ k - Polynomial.X) := by
    intro k hk u v hbez
    have hev := congrArg (polyListEvalMod p) hbez
    rw [polyListEvalMod_listPolyTrimNat, polyListEvalMod_listPolyAddNat,
      polyListEvalMod_listPolyMulNat, polyListEvalMod_listPolyMulNat,
      polyListEvalMod_listPolySubNat p hp, polyListEvalMod_X, polyListEvalMod_one] at hev
    obtain ⟨Q, hQ⟩ := hdvd_k k hk
    refine ⟨polyListEvalMod p u + polyListEvalMod p v * Q, polyListEvalMod p v, ?_⟩
    linear_combination hev - polyListEvalMod p v * hQ
  rcases hdiv r hr hrdvd with rfl | rfl
  · exact hcop_of (Nat.div_le_self m r) hbez₁
  · exact hcop_of (Nat.div_le_self m r) hbez₂

/-! ### 3. Monomial Evaluation, Row-by-Row Inverse Check, and Transport -/

private def xpowStepNat (p m : ℕ) (gLo : List ℕ) : ℕ → List ℕ → List (List ℕ)
  | 0, cur => [cur]
  | n + 1, cur => cur :: xpowStepNat p m gLo n (listModStepNat p m gLo 0 cur)

private lemma length_xpowStepNat_getD_le (p : ℕ) {m : ℕ} {gLo : List ℕ} (hg : gLo.length = m)
    (n : ℕ) (cur : List ℕ) (hcur : cur.length ≤ m) (k : ℕ) :
    ((xpowStepNat p m gLo n cur).getD k []).length ≤ m := by
  induction n generalizing cur k with
  | zero =>
    cases k with
    | zero => simpa [xpowStepNat] using hcur
    | succ k => simp [xpowStepNat]
  | succ n ih =>
    cases k with
    | zero => simpa [xpowStepNat] using hcur
    | succ k =>
      simpa [xpowStepNat] using ih _ (length_listModStepNat_le p hg 0 hcur) k

private lemma dvd_polyListEvalMod_xpowStepNat_getD {p m : ℕ} (hp : 0 < p) {gLo : List ℕ}
    (hg : gLo.length = m) (n start : ℕ) (cur : List ℕ) (hcur_len : cur.length ≤ m)
    (hcur : polyListEvalMod p (gLo ++ [1]) ∣ polyListEvalMod p cur - Polynomial.X ^ start)
    (k : ℕ) (hk : k ≤ n) :
    polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p ((xpowStepNat p m gLo n cur).getD k []) -
        Polynomial.X ^ (start + k) := by
  induction n generalizing start cur k with
  | zero =>
    have hk0 : k = 0 := Nat.le_zero.mp hk
    subst hk0
    simpa [xpowStepNat] using hcur
  | succ n ih =>
    cases k with
    | zero => simpa [xpowStepNat] using hcur
    | succ k =>
      have hstep := dvd_polyListEvalMod_listModStepNat_sub hp hg 0 hcur_len
      have hmul : polyListEvalMod p (gLo ++ [1]) ∣
          Polynomial.X * (polyListEvalMod p cur - Polynomial.X ^ start) :=
        dvd_mul_of_dvd_right hcur _
      have hnext : polyListEvalMod p (gLo ++ [1]) ∣
          polyListEvalMod p (listModStepNat p m gLo 0 cur) - Polynomial.X ^ (start + 1) := by
        have hsum := dvd_add hstep hmul
        convert hsum using 1
        simp only [Nat.cast_zero, map_zero, zero_add, pow_succ']
        ring
      have hrec := ih (start + 1) (listModStepNat p m gLo 0 cur)
        (length_listModStepNat_le p hg 0 hcur_len) hnext k (Nat.succ_le_succ_iff.mp hk)
      simpa [xpowStepNat, Nat.add_assoc, Nat.add_comm 1 k] using hrec

private def triPairs (d : ℕ) : List (ℕ × ℕ) :=
  (List.range (d + 1)).flatMap fun i ↦ (List.range (d - i + 1)).map fun j ↦ (i, j)

private lemma mem_triPairs_iff (d i j : ℕ) :
    (i, j) ∈ triPairs d ↔ i ≤ d ∧ j ≤ d - i := by
  simp [triPairs]

private lemma nodup_triPairs (d : ℕ) : (triPairs d).Nodup := by
  refine List.nodup_flatMap.mpr ⟨fun i _ ↦ ?_, ?_⟩
  · exact List.nodup_range.map fun j₁ j₂ h ↦ (Prod.ext_iff.mp h).2
  · exact List.nodup_range.pairwise_of_forall_ne fun i₁ _ i₂ _ hne p hp₁ hp₂ ↦ by
      simp only [List.mem_map, List.mem_range] at hp₁ hp₂
      rcases hp₁ with ⟨j₁, _, rfl⟩
      rcases hp₂ with ⟨j₂, _, h2⟩
      exact hne (Prod.ext_iff.mp h2).1.symm

private noncomputable def expVecOfPair (d : ℕ) (ij : ℕ × ℕ) : Fin 3 →₀ ℕ :=
  Finsupp.single 0 ij.1 + Finsupp.single 1 ij.2 + Finsupp.single 2 (d - ij.1 - ij.2)

private lemma expVecOfPair_apply_zero (d : ℕ) (ij : ℕ × ℕ) : expVecOfPair d ij 0 = ij.1 := by
  simp [expVecOfPair]

private lemma expVecOfPair_apply_one (d : ℕ) (ij : ℕ × ℕ) : expVecOfPair d ij 1 = ij.2 := by
  simp [expVecOfPair]

private lemma expVecOfPair_apply_two (d : ℕ) (ij : ℕ × ℕ) :
    expVecOfPair d ij 2 = d - ij.1 - ij.2 := by
  simp [expVecOfPair]

private lemma degree_expVecOfPair {d : ℕ} {ij : ℕ × ℕ} (hij : ij ∈ triPairs d) :
    (expVecOfPair d ij).degree = d := by
  have hle := (mem_triPairs_iff d ij.1 ij.2).mp hij
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_three, expVecOfPair_apply_zero,
    expVecOfPair_apply_one, expVecOfPair_apply_two]
  omega

private noncomputable def expEquivTriPairs (d : ℕ) :
    Fin (triPairs d).length ≃ {s : Fin 3 →₀ ℕ // s.degree = d} :=
  Equiv.ofBijective
    (fun idx ↦ ⟨expVecOfPair d (triPairs d)[idx.1], degree_expVecOfPair (List.getElem_mem idx.2)⟩)
    ⟨fun idx₁ idx₂ h ↦ by
      have hval := congrArg Subtype.val h
      have h0 := DFunLike.congr_fun hval 0
      have h1 := DFunLike.congr_fun hval 1
      rw [expVecOfPair_apply_zero, expVecOfPair_apply_zero] at h0
      rw [expVecOfPair_apply_one, expVecOfPair_apply_one] at h1
      have hp : (triPairs d)[idx₁.1] = (triPairs d)[idx₂.1] := Prod.ext h0 h1
      exact List.nodup_iff_injective_getElem.mp (nodup_triPairs d) hp,
    fun s ↦ by
      have hdeg : s.1 0 + s.1 1 + s.1 2 = d := by
        have hs := s.2
        rwa [Finsupp.degree_eq_sum, Fin.sum_univ_three] at hs
      have hmem : (s.1 0, s.1 1) ∈ triPairs d :=
        (mem_triPairs_iff d (s.1 0) (s.1 1)).mpr ⟨by omega, by omega⟩
      obtain ⟨k, hk, hget⟩ := List.mem_iff_getElem.mp hmem
      refine ⟨⟨k, hk⟩, Subtype.ext (Finsupp.ext fun t ↦ ?_)⟩
      fin_cases t
      · simp [expVecOfPair_apply_zero, hget]
      · simp [expVecOfPair_apply_one, hget]
      · simp only [Fin.reduceFinMk, expVecOfPair_apply_two, hget]
        omega⟩

private lemma expEquivTriPairs_apply (d : ℕ) (idx : Fin (triPairs d).length) :
    (expEquivTriPairs d idx).1 = expVecOfPair d (triPairs d)[idx.1] := rfl

private def listDotNat (p : ℕ) : List ℕ → List ℕ → ℕ
  | [], _ => 0
  | _, [] => 0
  | x :: xs, y :: ys => (x * y + listDotNat p xs ys) % p

private lemma listDotNat_cast_eq_sum (p m : ℕ) (xs ys : List ℕ) (hx : xs.length ≤ m) :
    (listDotNat p xs ys : ZMod p) =
      ∑ r : Fin m, (xs.getD r.1 0 : ZMod p) * (ys.getD r.1 0 : ZMod p) := by
  induction m generalizing xs ys with
  | zero =>
    have hx0 : xs = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hx)
    simp [hx0, listDotNat]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    cases xs with
    | nil => simp [listDotNat]
    | cons x xs =>
      cases ys with
      | nil => simp [listDotNat]
      | cons y ys =>
        simp only [listDotNat, ZMod.natCast_mod, Nat.cast_add, Nat.cast_mul, Fin.val_zero,
          List.getD_cons_zero, Fin.val_succ, List.getD_cons_succ]
        rw [ih xs ys (Nat.succ_le_succ_iff.mp hx)]

private def monModRowsNat (p m : ℕ) (gLo : List ℕ) (e₀ e₁ d : ℕ) : List (List ℕ) :=
  let tab := xpowStepNat p m gLo ((e₀ + e₁) * d) (listPolyModNat p m gLo [1])
  (triPairs d).map fun ij ↦ tab.getD (e₀ * ij.1 + e₁ * ij.2) []

private def checkRowAgainstMinvNat (p : ℕ) (minv : List (List ℕ)) (c : ℕ)
    (rowM : List ℕ) : Bool :=
  (minv.zipIdx).all fun (rowInv, j) ↦
    listDotNat p rowM rowInv == (if c == j then 1 % p else 0)

private def checkMatInvNat (p m : ℕ) (M minv : List (List ℕ)) : Bool :=
  M.length == m && minv.length == m &&
    (M.zipIdx).all fun (rowM, c) ↦ checkRowAgainstMinvNat p minv c rowM

private lemma listDotNat_eq_of_checkMatInvNat {p m : ℕ} {M minv : List (List ℕ)}
    (h : checkMatInvNat p m M minv = true) (c j : Fin m) :
    (listDotNat p
      (M[c.1]'(by
        simp only [checkMatInvNat, Bool.and_eq_true, beq_iff_eq] at h
        exact c.2.trans_eq h.1.1.symm))
      (minv[j.1]'(by
        simp only [checkMatInvNat, Bool.and_eq_true, beq_iff_eq] at h
        exact j.2.trans_eq h.1.2.symm)) : ZMod p) = if c = j then 1 else 0 := by
  simp only [checkMatInvNat, Bool.and_eq_true, beq_iff_eq, List.all_eq_true] at h
  rcases h with ⟨⟨hM, hminv⟩, hall⟩
  have hcM : c.1 < M.length := c.2.trans_eq hM.symm
  have hjminv : j.1 < minv.length := j.2.trans_eq hminv.symm
  have hmemM : (M[c.1]'hcM, c.1) ∈ M.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hcM]
  have hrow := hall _ hmemM
  simp only [checkRowAgainstMinvNat, List.all_eq_true, beq_iff_eq] at hrow
  have hmemMinv : (minv[j.1]'hjminv, j.1) ∈ minv.zipIdx := by
    rw [List.mem_zipIdx_iff_getElem?]
    simp [hjminv]
  have hcell := hrow _ hmemMinv
  have hcast := congrArg (Nat.cast (R := ZMod p)) hcell
  by_cases hcj : c = j
  · have hv : c.1 = j.1 := congrArg Fin.val hcj
    simpa [hcj, hv] using hcast
  · have hv : c.1 ≠ j.1 := fun heq ↦ hcj (Fin.ext heq)
    simpa [hcj, hv] using hcast

private lemma aeval_polyListEvalMod_map {p : ℕ} {F K : Type*} [Field F] [Field K]
    [Algebra (ZMod p) F] [Algebra F K] (α : K) (m : ℕ) (L : List ℕ) (hL : L.length ≤ m) :
    Polynomial.aeval α ((polyListEvalMod p L).map (algebraMap (ZMod p) F)) =
      ∑ r : Fin m, algebraMap F K (algebraMap (ZMod p) F (L.getD r.1 0 : ZMod p)) * α ^ r.1 := by
  induction m generalizing L with
  | zero =>
    have hL0 : L = [] := List.eq_nil_of_length_eq_zero (Nat.le_zero.mp hL)
    simp [hL0, polyListEvalMod_nil]
  | succ m ih =>
    rw [Fin.sum_univ_succ]
    cases L with
    | nil => simp [polyListEvalMod_nil]
    | cons a L =>
      simp only [polyListEvalMod_cons, Polynomial.map_add, Polynomial.map_C, Polynomial.map_mul,
        Polynomial.map_X, map_add, map_mul, Polynomial.aeval_C, Polynomial.aeval_X,
        Fin.val_zero, List.getD_cons_zero, pow_zero, mul_one, Fin.val_succ, List.getD_cons_succ]
      rw [ih L (Nat.succ_le_succ_iff.mp hL), Finset.mul_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [pow_succ']
      ring

private lemma linearIndependent_monomials_adjoinRoot {p m e₀ e₁ d : ℕ} [Fact p.Prime]
    {F : Type*} [Field F] [Algebra (ZMod p) F]
    {gLo : List ℕ} (hg_len : gLo.length = m) (hd_len : (triPairs d).length = m)
    {minv : List (List ℕ)} (hcheck : checkMatInvNat p m (monModRowsNat p m gLo e₀ e₁ d) minv = true)
    (hgF_irr : Irreducible ((polyListEvalMod p (gLo ++ [1])).map (algebraMap (ZMod p) F))) :
    let gF := (polyListEvalMod p (gLo ++ [1])).map (algebraMap (ZMod p) F)
    have _ : Fact (Irreducible gF) := ⟨hgF_irr⟩
    LinearIndependent F (fun s : {s : Fin 3 →₀ ℕ // s.degree = d} ↦
      ∏ i, (![AdjoinRoot.root gF ^ e₀, AdjoinRoot.root gF ^ e₁, 1] : Fin 3 → AdjoinRoot gF) i ^
        s.1 i) := by
  intro gF hfact
  let α : AdjoinRoot gF := AdjoinRoot.root gF
  let a : Fin 3 → AdjoinRoot gF := ![α ^ e₀, α ^ e₁, 1]
  have hp : 0 < p := (Fact.out : p.Prime).pos
  have hg_monic : (polyListEvalMod p (gLo ++ [1])).Monic :=
    (monic_polyListEvalMod_append_one p gLo).1
  have hgF_monic : gF.Monic := hg_monic.map (algebraMap (ZMod p) F)
  have hgF_deg : gF.natDegree = m := by
    rw [hg_monic.natDegree_map, (monic_polyListEvalMod_append_one p gLo).2, hg_len]
  let pb := AdjoinRoot.powerBasis' hgF_monic
  have hpb_dim : pb.dim = gF.natDegree := AdjoinRoot.powerBasis'_dim hgF_monic
  have hpb_basis : ∀ r : Fin pb.dim, pb.basis r = α ^ r.1 := fun r ↦ by
    rw [pb.basis_eq_pow]
    rfl
  let tab := xpowStepNat p m gLo ((e₀ + e₁) * d) (listPolyModNat p m gLo [1])
  let M := monModRowsNat p m gLo e₀ e₁ d
  have hM_len : M.length = m := by simp [M, monModRowsNat, hd_len]
  have hminv_len : minv.length = m := by
    simp only [checkMatInvNat, Bool.and_eq_true, beq_iff_eq] at hcheck
    exact hcheck.1.2
  have htab0_len : (listPolyModNat p m gLo [1]).length ≤ m := length_listPolyModNat_le p hg_len [1]
  have htab0_dvd : polyListEvalMod p (gLo ++ [1]) ∣
      polyListEvalMod p (listPolyModNat p m gLo [1]) - Polynomial.X ^ 0 := by
    simpa [polyListEvalMod_one] using dvd_polyListEvalMod_listPolyModNat_sub hp hg_len [1]
  have hmon_eq (idx : Fin m) :
      ∏ t : Fin 3, a t ^ (expEquivTriPairs d (Fin.cast hd_len.symm idx)).1 t =
        ∑ r : Fin m, algebraMap (ZMod p) F
          ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p) • α ^ r.1 := by
    have hprod : ∏ t : Fin 3, a t ^ (expEquivTriPairs d (Fin.cast hd_len.symm idx)).1 t =
        α ^ (e₀ * (triPairs d)[idx.1].1 + e₁ * (triPairs d)[idx.1].2) := by
      rw [expEquivTriPairs_apply]
      simp only [Fin.val_cast, Fin.prod_univ_three, expVecOfPair_apply_zero,
        expVecOfPair_apply_one, expVecOfPair_apply_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val, a, one_pow, mul_one, ← pow_mul, ← pow_add]
    rw [hprod]
    have hij_mem : (triPairs d)[idx.1]'(idx.2.trans_eq hd_len.symm) ∈ triPairs d :=
      List.getElem_mem _
    have hij_le := (mem_triPairs_iff d (triPairs d)[idx.1].1 (triPairs d)[idx.1].2).mp hij_mem
    have hexp_le : e₀ * (triPairs d)[idx.1].1 + e₁ * (triPairs d)[idx.1].2 ≤ (e₀ + e₁) * d := by
      have h1 : e₀ * (triPairs d)[idx.1].1 ≤ e₀ * d := Nat.mul_le_mul_left e₀ hij_le.1
      have h2 : e₁ * (triPairs d)[idx.1].2 ≤ e₁ * d :=
        Nat.mul_le_mul_left e₁ (hij_le.2.trans (Nat.sub_le d _))
      rw [Nat.add_mul]
      exact Nat.add_le_add h1 h2
    have hdvd_Z := dvd_polyListEvalMod_xpowStepNat_getD hp hg_len ((e₀ + e₁) * d) 0
      (listPolyModNat p m gLo [1]) htab0_len htab0_dvd
      (e₀ * (triPairs d)[idx.1].1 + e₁ * (triPairs d)[idx.1].2) hexp_le
    rw [zero_add] at hdvd_Z
    have hdvd_F := Polynomial.map_dvd (algebraMap (ZMod p) F) hdvd_Z
    obtain ⟨Q, hQ⟩ := hdvd_F
    have heval := congrArg (Polynomial.aeval α) hQ
    have hroot : Polynomial.aeval α gF = 0 := by
      rw [AdjoinRoot.aeval_eq, AdjoinRoot.mk_self]
    rw [Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, map_sub, map_pow,
      Polynomial.aeval_X, map_mul, hroot, zero_mul, sub_eq_zero] at heval
    rw [← heval]
    have hrow_eq : M[idx.1]'(idx.2.trans_eq hM_len.symm) =
        tab.getD (e₀ * (triPairs d)[idx.1].1 + e₁ * (triPairs d)[idx.1].2) [] := by
      simp [M, tab, monModRowsNat]
    rw [hrow_eq]
    have hlen_le : (tab.getD (e₀ * (triPairs d)[idx.1].1 + e₁ * (triPairs d)[idx.1].2) []).length ≤
        m :=
      length_xpowStepNat_getD_le p hg_len ((e₀ + e₁) * d) (listPolyModNat p m gLo [1]) htab0_len _
    simpa [Algebra.smul_def] using aeval_polyListEvalMod_map (p := p) (F := F) α m _ hlen_le
  have hlin_fin : LinearIndependent F
      (fun idx : Fin m ↦
        ∏ t : Fin 3, a t ^ (expEquivTriPairs d (Fin.cast hd_len.symm idx)).1 t) := by
    rw [Fintype.linearIndependent_iff]
    intro c hc j
    have hc' : ∑ r : Fin m, (∑ idx : Fin m,
        c idx * algebraMap (ZMod p) F
          ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p)) • α ^ r.1 = 0 := by
      calc ∑ r : Fin m, (∑ idx : Fin m, c idx * algebraMap (ZMod p) F
            ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p)) • α ^ r.1
          = ∑ r : Fin m, ∑ idx : Fin m, (c idx * algebraMap (ZMod p) F
              ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p)) • α ^ r.1 :=
            Finset.sum_congr rfl fun r _ ↦ Finset.sum_smul
        _ = ∑ idx : Fin m, ∑ r : Fin m, c idx • (algebraMap (ZMod p) F
              ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p) • α ^ r.1) := by
            rw [Finset.sum_comm]
            refine Finset.sum_congr rfl fun idx _ ↦ Finset.sum_congr rfl fun r _ ↦ ?_
            rw [smul_smul]
        _ = ∑ idx : Fin m, c idx • (∑ r : Fin m, algebraMap (ZMod p) F
              ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p) • α ^ r.1) :=
            Finset.sum_congr rfl fun idx _ ↦ Finset.smul_sum.symm
        _ = 0 := by simpa only [← hmon_eq] using hc
    have hc_pow : ∀ r : Fin m,
        ∑ idx : Fin m, c idx * algebraMap (ZMod p) F
          ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p) = 0 := by
      let eDim : Fin pb.dim ≃ Fin m := finCongr (hpb_dim.trans hgF_deg)
      have hpb_ind := (Fintype.linearIndependent_iff.mp pb.basis.linearIndependent)
        (fun r' : Fin pb.dim ↦ ∑ idx : Fin m, c idx * algebraMap (ZMod p) F
          ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r'.1 0 : ZMod p))
        (by
          have hs := Equiv.sum_comp eDim (fun r : Fin m ↦ (∑ idx : Fin m,
            c idx * algebraMap (ZMod p) F
              ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p)) • α ^ r.1)
          rw [hc'] at hs
          simpa [eDim, hpb_basis] using hs)
      intro r
      simpa [eDim] using hpb_ind (eDim.symm r)
    have hsum_j : ∑ r : Fin m,
        (∑ idx : Fin m, c idx * algebraMap (ZMod p) F
          ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p)) *
          algebraMap (ZMod p) F
            ((minv[j.1]'(j.2.trans_eq hminv_len.symm)).getD r.1 0 : ZMod p) = 0 :=
      Finset.sum_eq_zero fun r _ ↦ by rw [hc_pow r, zero_mul]
    have hid : ∑ idx : Fin m, c idx * algebraMap (ZMod p) F
        (∑ r : Fin m, ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p) *
          ((minv[j.1]'(j.2.trans_eq hminv_len.symm)).getD r.1 0 : ZMod p)) = 0 := by
      rw [← hsum_j]
      simp_rw [Finset.sum_mul, mul_assoc, map_sum, map_mul, Finset.mul_sum]
      exact Finset.sum_comm
    have hdot (idx : Fin m) :
        ∑ r : Fin m, ((M[idx.1]'(idx.2.trans_eq hM_len.symm)).getD r.1 0 : ZMod p) *
          ((minv[j.1]'(j.2.trans_eq hminv_len.symm)).getD r.1 0 : ZMod p) =
          if idx = j then 1 else 0 := by
      have hrow_len : (M[idx.1]'(idx.2.trans_eq hM_len.symm)).length ≤ m := by
        simp only [M, monModRowsNat, List.getElem_map]
        exact length_xpowStepNat_getD_le p hg_len ((e₀ + e₁) * d) (listPolyModNat p m gLo [1])
          htab0_len _
      rw [← listDotNat_cast_eq_sum p m _ _ hrow_len]
      exact listDotNat_eq_of_checkMatInvNat hcheck idx j
    simp_rw [hdot] at hid
    simpa [apply_ite (algebraMap (ZMod p) F)] using hid
  let hequiv : {s : Fin 3 →₀ ℕ // s.degree = d} ≃ Fin m :=
    (expEquivTriPairs d).symm.trans (finCongr hd_len)
  have hfun : (fun s : {s : Fin 3 →₀ ℕ // s.degree = d} ↦ ∏ i, a i ^ s.1 i) =
      (fun idx : Fin m ↦ ∏ t : Fin 3, a t ^ (expEquivTriPairs d (Fin.cast hd_len.symm idx)).1 t) ∘
        hequiv := by
    funext s
    simp [hequiv]
  rw [hfun]
  exact hlin_fin.comp hequiv hequiv.injective

end ListPolyVerifier

section CertificationBridge

open MvPolynomial

/-! ### 4. Shared Certification Bridge to Arbitrary Finite Field Extensions -/

private lemma not_mem_projectiveZeroSet_of_linearIndependent {F E : Type*} [Field F] [Field E]
    [Algebra F E] {n d : ℕ} (a : Fin (n + 1) → E) (ha : a ≠ 0)
    (hlin : LinearIndependent F
      (fun s : {s : Fin (n + 1) →₀ ℕ // s.degree = d} ↦ ∏ i, a i ^ s.1 i)) :
    ∃ P : Projectivization E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  classical
  refine ⟨Projectivization.mk E a ha, fun f hf hf0 hmem ↦ ?_⟩
  have haev : MvPolynomial.aeval a f = 0 :=
    (hf.mem_projectiveZeroSet_mk_iff ha).mp hmem
  rw [hf.aeval_eq_sum_finsuppAntidiag a] at haev
  let eSub : {s : Fin (n + 1) →₀ ℕ // s ∈ Finset.univ.finsuppAntidiag d} ≃
      {s : Fin (n + 1) →₀ ℕ // s.degree = d} :=
    Equiv.subtypeEquivRight fun s ↦ by
      rw [Finset.mem_finsuppAntidiag, Finsupp.degree_eq_sum]
      exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, Finset.subset_univ _⟩⟩
  have hlin' := hlin.comp eSub eSub.injective
  have hsum : ∑ s : {s : Fin (n + 1) →₀ ℕ // s ∈ Finset.univ.finsuppAntidiag d},
      f.coeff s.1 • ∏ i, a i ^ s.1 i = 0 := by
    rw [← haev, ← Finset.sum_coe_sort (Finset.univ.finsuppAntidiag d)]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    rw [Algebra.smul_def]
  have hcoeff := Fintype.linearIndependent_iff.mp hlin' (fun s ↦ f.coeff s.1) hsum
  apply hf0
  ext s
  by_cases hs : s.degree = d
  · exact hcoeff (eSub.symm ⟨s, hs⟩)
  · exact hf.coeff_eq_zero hs

private lemma exceptional_of_irreducible_and_cert {p m e₀ e₁ d : ℕ} [Fact p.Prime]
    {F E : Type*} [Field F] [CharP F p] [Algebra (ZMod p) F]
    [Field E] [Algebra F E] [Finite E]
    (hE : Module.finrank F E = m)
    {gLo : List ℕ} (hg_len : gLo.length = m) (hm : 0 < m)
    (hd_len : (triPairs d).length = m)
    {minv : List (List ℕ)}
    (hcheck : checkMatInvNat p m (monModRowsNat p m gLo e₀ e₁ d) minv = true)
    (hgF_irr : Irreducible ((polyListEvalMod p (gLo ++ [1])).map (algebraMap (ZMod p) F))) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  have _ : Finite F := Finite.of_injective _ (algebraMap F E).injective
  let gF := (polyListEvalMod p (gLo ++ [1])).map (algebraMap (ZMod p) F)
  have hfact : Fact (Irreducible gF) := ⟨hgF_irr⟩
  have hg_monic : (polyListEvalMod p (gLo ++ [1])).Monic :=
    (monic_polyListEvalMod_append_one p gLo).1
  have hgF_monic : gF.Monic := hg_monic.map (algebraMap (ZMod p) F)
  have hgF_deg : gF.natDegree = m := by
    rw [hg_monic.natDegree_map, (monic_polyListEvalMod_append_one p gLo).2, hg_len]
  have hfin_K : Module.finrank F (AdjoinRoot gF) = m := by
    rw [(AdjoinRoot.powerBasis hgF_irr.ne_zero).finrank, AdjoinRoot.powerBasis_dim, hgF_deg]
  have hm_nz : NeZero m := ⟨hm.ne'⟩
  let eK := FiniteField.algEquivExtension F p m (AdjoinRoot gF) hfin_K
  let eE := FiniteField.algEquivExtension F p m E hE
  let φ : AdjoinRoot gF ≃ₐ[F] E := eK.trans eE.symm
  let α : AdjoinRoot gF := AdjoinRoot.root gF
  let aK : Fin 3 → AdjoinRoot gF := ![α ^ e₀, α ^ e₁, 1]
  have hlinK := linearIndependent_monomials_adjoinRoot hg_len hd_len hcheck hgF_irr
  dsimp only at hlinK
  let aE : Fin 3 → E := φ ∘ aK
  have haE : aE ≠ 0 := by
    intro h0
    have h2 := congrFun h0 2
    simp [aE, aK] at h2
  have hlinE : LinearIndependent F
      (fun s : {s : Fin 3 →₀ ℕ // s.degree = d} ↦ ∏ i, aE i ^ s.1 i) := by
    have hmap := hlinK.map' φ.toLinearMap (LinearMap.ker_eq_bot.mpr φ.injective)
    convert hmap using 1
    ext s
    simp [aE, aK, α, gF, map_prod, map_pow]
  exact not_mem_projectiveZeroSet_of_linearIndependent aE haE hlinE

private lemma exceptional_prime_of_cert {p m e₀ e₁ d r₁ r₂ : ℕ} [Fact p.Prime]
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = p) (hE : Module.finrank F E = m)
    {gLo u₁ v₁ u₂ v₂ : List ℕ} {steps : List (List ℕ)}
    (hg_len : gLo.length = m) (hm : 0 < m) (hd_len : (triPairs d).length = m)
    (hchain : ∀ i : Fin m,
      steps.getD i.1 [] = listPolyPowModNat p m gLo (([0, 1] :: steps).getD i.1 []) p)
    (hlast : ([0, 1] :: steps).getD m [] = [0, 1])
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ m → r = r₁ ∨ r = r₂)
    (hbez₁ : listPolyTrimNat p (listPolyAddNat p (listPolyMulNat p u₁ (gLo ++ [1]))
      (listPolyMulNat p v₁ (listPolySubNat p (([0, 1] :: steps).getD (m / r₁) []) [0, 1]))) = [1])
    (hbez₂ : listPolyTrimNat p (listPolyAddNat p (listPolyMulNat p u₂ (gLo ++ [1]))
      (listPolyMulNat p v₂ (listPolySubNat p (([0, 1] :: steps).getD (m / r₂) []) [0, 1]))) = [1])
    {minv : List (List ℕ)}
    (hcheck : checkMatInvNat p m (monModRowsNat p m gLo e₀ e₁ d) minv = true) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  have hchar : CharP F p := by
    apply charP_of_card_eq_prime_pow (f := 1)
    rw [hF, pow_one]
  let _ : Algebra (ZMod p) F := ZMod.algebra F p
  have hg_irr := irreducible_polyListEvalMod_of_chain
    hg_len hm hchain hlast hdiv hbez₁ hbez₂
  let eF := FiniteField.algEquivOfCardEq p
    (by rw [ZMod.card, hF] : Fintype.card (ZMod p) = Fintype.card F)
  have heF_eq : eF.toRingHom = algebraMap (ZMod p) F := Subsingleton.elim _ _
  have hgF_irr : Irreducible ((polyListEvalMod p (gLo ++ [1])).map (algebraMap (ZMod p) F)) := by
    rw [← heF_eq]
    exact (MulEquiv.irreducible_iff (Polynomial.mapEquiv eF.toRingEquiv).toMulEquiv).mpr hg_irr
  exact exceptional_of_irreducible_and_cert hE hg_len hm hd_len hcheck hgF_irr

private lemma exceptional_four_of_cert {m e₀ e₁ d r₁ r₂ : ℕ}
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = 4) (hE : Module.finrank F E = m)
    (hodd : Odd m)
    {gLo u₁ v₁ u₂ v₂ : List ℕ} {steps : List (List ℕ)}
    (hg_len : gLo.length = m) (hm : 0 < m) (hd_len : (triPairs d).length = m)
    (hchain : ∀ i : Fin m,
      steps.getD i.1 [] = listPolyPowModNat 2 m gLo (([0, 1] :: steps).getD i.1 []) 2)
    (hlast : ([0, 1] :: steps).getD m [] = [0, 1])
    (hdiv : ∀ r : ℕ, r.Prime → r ∣ m → r = r₁ ∨ r = r₂)
    (hbez₁ : listPolyTrimNat 2 (listPolyAddNat 2 (listPolyMulNat 2 u₁ (gLo ++ [1]))
      (listPolyMulNat 2 v₁ (listPolySubNat 2 (([0, 1] :: steps).getD (m / r₁) []) [0, 1]))) = [1])
    (hbez₂ : listPolyTrimNat 2 (listPolyAddNat 2 (listPolyMulNat 2 u₂ (gLo ++ [1]))
      (listPolyMulNat 2 v₂ (listPolySubNat 2 (([0, 1] :: steps).getD (m / r₂) []) [0, 1]))) = [1])
    {minv : List (List ℕ)}
    (hcheck : checkMatInvNat 2 m (monModRowsNat 2 m gLo e₀ e₁ d) minv = true) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  have hchar : CharP F 2 := by
    apply charP_of_card_eq_prime_pow (f := 2)
    rw [hF]
    rfl
  let _ : Algebra (ZMod 2) F := ZMod.algebra F 2
  have hprime2 : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hg_irr := irreducible_polyListEvalMod_of_chain
    hg_len hm hchain hlast hdiv hbez₁ hbez₂
  have hg_deg : (polyListEvalMod 2 (gLo ++ [1])).natDegree = m := by
    rw [(monic_polyListEvalMod_append_one 2 gLo).2, hg_len]
  have hgF_irr := irreducible_map_of_odd_natDegree_of_card_four hF hg_irr (hg_deg ▸ hodd)
  exact exceptional_of_irreducible_and_cert hE hg_len hm hd_len hcheck hgF_irr

/-! ### 5. Certificates and Main Exceptional-Case Theorems -/

private lemma prime_dvd_10 (r : ℕ) (hr : r.Prime) (hd : r ∣ 10) : r = 2 ∨ r = 5 := by
  have hle : r < 11 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
  exact (by decide : ∀ x : Fin 11, x.1.Prime → x.1 ∣ 10 → x.1 = 2 ∨ x.1 = 5) ⟨r, hle⟩ hr hd

private lemma prime_dvd_15 (r : ℕ) (hr : r.Prime) (hd : r ∣ 15) : r = 3 ∨ r = 5 := by
  have hle : r < 16 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
  exact (by decide : ∀ x : Fin 16, x.1.Prime → x.1 ∣ 15 → x.1 = 3 ∨ x.1 = 5) ⟨r, hle⟩ hr hd

private lemma prime_dvd_21 (r : ℕ) (hr : r.Prime) (hd : r ∣ 21) : r = 3 ∨ r = 7 := by
  have hle : r < 22 := Nat.lt_succ_of_le (Nat.le_of_dvd (by decide) hd)
  exact (by decide : ∀ x : Fin 22, x.1.Prime → x.1 ∣ 21 → x.1 = 3 ∨ x.1 = 7) ⟨r, hle⟩ hr hd

private def gLo_2_3_3 : List ℕ := [1, 1, 0, 0, 1, 0, 0, 0, 0, 0]
private def u_2_3_3_2 : List ℕ := [1, 2, 2, 1, 1, 2, 2, 1, 1]
private def v_2_3_3_2 : List ℕ := [0, 1, 1, 0, 2, 2, 2, 1, 0, 2]
private def u_2_3_3_5 : List ℕ := [1, 0, 0, 2, 0, 1, 2, 1]
private def v_2_3_3_5 : List ℕ := [1, 0, 2, 0, 1, 0, 2, 1, 2]
private def frobSteps_2_3_3 : List (List ℕ) := [
  [0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 1, 2, 1, 0, 0, 0, 1, 2], [0, 1, 0, 0, 2, 0, 1, 0, 1],
  [0, 0, 1, 2, 1, 2, 2, 0, 1, 1], [0, 1, 2, 1, 1, 0, 0, 1, 2],
  [0, 1, 2, 2, 2, 0, 0, 0, 1], [0, 0, 0, 1, 1, 2, 0, 0, 2, 1],
  [0, 1, 2, 1, 2, 2, 0, 1], [0, 1]
]
private def minv_2_3_3 : List (List ℕ) := [
  [1, 0, 0, 0, 2, 2, 1, 2, 0, 0], [0, 0, 0, 0, 0, 2, 2, 1, 1, 0],
  [0, 0, 0, 0, 0, 0, 2, 0, 0, 0], [0, 0, 0, 0, 0, 2, 1, 2, 0, 0],
  [0, 1, 0, 0, 2, 2, 0, 0, 0, 0], [0, 0, 0, 0, 0, 2, 1, 2, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 2, 0, 0], [0, 0, 1, 0, 0, 2, 0, 0, 0, 0],
  [0, 0, 0, 0, 2, 2, 0, 2, 0, 0], [0, 0, 0, 1, 0, 2, 1, 2, 0, 0]
]

/-- Exceptional case `(n, q, d) = (2, 3, 3)`: for any field `F` of cardinality `3` and any
extension `E / F` of degree `10`, there exists a point in `ℙ²(E)` lying on no cubic plane curve
defined over `F`. -/
theorem exceptional_2_3_3 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = 3) (hE : Module.finrank F E = 10) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous 3 → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exceptional_prime_of_cert (e₀ := 1) (e₁ := 8) (r₁ := 2) (r₂ := 5) hF hE
    (gLo := gLo_2_3_3) (u₁ := u_2_3_3_2) (v₁ := v_2_3_3_2) (u₂ := u_2_3_3_5)
    (v₂ := v_2_3_3_5) (steps := frobSteps_2_3_3) (minv := minv_2_3_3)
    rfl (by decide) rfl (by intro i; fin_cases i <;> rfl) rfl prime_dvd_10 rfl rfl rfl

private def gLo_2_3_4 : List ℕ := [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u_2_3_4_3 : List ℕ := [2, 1, 0, 0, 0, 1, 1, 2, 1, 2, 1, 1, 0, 1]
private def v_2_3_4_3 : List ℕ := [0, 1, 0, 1, 1, 1, 2, 0, 0, 0, 1, 0, 0, 0, 1]
private def u_2_3_4_5 : List ℕ := [2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 1, 2]
private def v_2_3_4_5 : List ℕ := [2, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2, 2, 1, 1, 2]
private def frobSteps_2_3_4 : List (List ℕ) := [
  [0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 2],
  [0, 2, 0, 1, 0, 0, 1, 0, 1, 0, 1, 0, 2, 0, 2],
  [1, 2, 1, 1, 1, 2, 2, 0, 2, 2, 2, 2, 2, 0, 2],
  [2, 2, 0, 1, 2, 0, 0, 2, 2, 0, 2, 1, 2],
  [1, 0, 2, 0, 2, 1, 1, 1, 0, 0, 2, 1, 2],
  [1, 0, 1, 2, 2, 0, 2, 1, 1, 0, 2, 0, 2],
  [0, 0, 2, 2, 2, 1, 1, 0, 1, 0, 2, 2, 2],
  [0, 0, 1, 0, 2, 1, 1, 2, 2, 0, 2, 2, 2],
  [0, 0, 1, 0, 2, 1, 2, 2, 0, 2, 2, 1, 2],
  [0, 0, 1, 0, 2, 2, 2, 1, 0, 0, 2, 0, 1, 0, 1],
  [1, 1, 0, 1, 2, 1, 0, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 1]
]
private def minv_2_3_4 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 1, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0]
]

/-- Exceptional case `(n, q, d) = (2, 3, 4)`: for any field `F` of cardinality `3` and any
extension `E / F` of degree `15`, there exists a point in `ℙ²(E)` lying on no quartic plane curve
defined over `F`. -/
theorem exceptional_2_3_4 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = 3) (hE : Module.finrank F E = 15) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous 4 → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exceptional_prime_of_cert (e₀ := 1) (e₁ := 9) (r₁ := 3) (r₂ := 5) hF hE
    (gLo := gLo_2_3_4) (u₁ := u_2_3_4_3) (v₁ := v_2_3_4_3) (u₂ := u_2_3_4_5)
    (v₂ := v_2_3_4_5) (steps := frobSteps_2_3_4) (minv := minv_2_3_4)
    rfl (by decide) rfl (by intro i; fin_cases i <;> rfl) rfl prime_dvd_15 rfl rfl rfl

private def gLo_2_3_5 : List ℕ :=
  [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0]
private def u_2_3_5_3 : List ℕ :=
  [1, 0, 2, 1, 1, 0, 2, 0, 0, 0, 1, 1, 2, 2, 2, 2, 2, 1, 0, 2]
private def v_2_3_5_3 : List ℕ :=
  [2, 0, 0, 1, 2, 1, 2, 2, 0, 2, 0, 0, 1, 0, 2, 1, 2, 0, 1, 0, 2]
private def u_2_3_5_7 : List ℕ := [2, 1, 2, 2, 0, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 2, 1]
private def v_2_3_5_7 : List ℕ :=
  [1, 2, 2, 0, 2, 0, 2, 1, 1, 0, 1, 0, 1, 2, 2, 1, 1, 1, 0, 1, 2]
private def frobSteps_2_3_5 : List (List ℕ) := [
  [0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 0, 2, 1, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 2, 0, 1],
  [1, 1, 1, 0, 1, 0, 0, 0, 2, 1, 0, 0, 0, 1, 2, 2, 0, 1, 1, 1, 2],
  [0, 0, 0, 0, 1, 2, 1, 1, 0, 1, 2, 1, 2, 2, 0, 0, 0, 0, 2, 1],
  [1, 1, 1, 0, 1, 2, 2, 1, 0, 2, 2, 2, 1, 0, 0, 2, 0, 2, 0, 0, 2],
  [0, 1, 2, 1, 0, 2, 0, 1, 0, 1, 1, 0, 0, 2, 0, 1, 1, 2, 2, 0, 2],
  [0, 0, 2, 0, 0, 1, 1, 0, 0, 2, 2, 0, 1, 2, 2, 0, 0, 1, 0, 2, 2],
  [0, 1, 0, 2, 0, 0, 1, 0, 2, 2, 2, 0, 0, 0, 1, 0, 0, 2, 2, 0, 1],
  [0, 2, 0, 1, 2, 1, 1, 2, 1, 1, 2, 1, 2, 0, 2, 1, 2, 1, 0, 1],
  [2, 2, 2, 1, 0, 1, 2, 1, 0, 0, 0, 1, 1, 0, 1, 0, 0, 0, 2, 0, 1],
  [0, 1, 1, 0, 2, 1, 1, 1, 1, 2, 2, 1, 0, 0, 2, 2, 1, 2, 0, 0, 1],
  [2, 1, 0, 0, 1, 1, 2, 0, 0, 0, 2, 2, 2, 1, 1, 2, 2, 0, 2, 0, 1],
  [1, 0, 0, 0, 2, 2, 1, 2, 2, 1, 1, 1, 0, 2, 1, 0, 0, 2, 2, 0, 1],
  [0, 0, 1, 1, 0, 1, 0, 1, 0, 1, 2, 1, 2, 1, 2, 0, 0, 0, 1, 0, 2],
  [1, 1, 1, 1, 2, 2, 0, 0, 0, 2, 1, 2, 2, 2, 1, 0, 0, 2, 1, 1, 1],
  [1, 1, 2, 2, 0, 0, 0, 2, 1, 2, 1, 0, 2, 0, 2, 0, 0, 2, 0, 0, 2],
  [2, 0, 0, 0, 2, 0, 2, 0, 0, 1, 0, 2, 0, 2, 1, 0, 0, 0, 2],
  [0, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1], [0, 1]
]
private def minv_2_3_5 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 2, 1, 0, 1, 2, 2, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 1, 2, 1, 2, 2, 2, 0, 2, 2, 0, 0, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 2, 1, 1, 2, 2, 2, 1, 2, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 1, 2, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 2, 2, 1, 1, 0, 2, 1, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 2, 1, 1, 1, 2, 2, 2, 1, 2, 2, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 2, 2, 0, 2, 1, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 1, 2, 1, 1, 0, 1, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 0, 0, 2, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 1, 2, 2, 2, 1, 1, 1, 2, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 1, 2, 1, 1, 2, 1, 1, 1, 2, 2, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 0, 0, 2, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 2, 1, 2, 0, 2, 1, 2, 2, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 1, 2, 1, 1, 2, 0, 1, 1, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 2, 0, 0, 0, 1, 1, 0, 0, 0, 0, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 2, 2, 0, 0, 0, 2, 1, 2, 0, 0, 0, 0, 0]
]

/-- Exceptional case `(n, q, d) = (2, 3, 5)`: for any field `F` of cardinality `3` and any
extension `E / F` of degree `21`, there exists a point in `ℙ²(E)` lying on no quintic plane curve
defined over `F`. -/
theorem exceptional_2_3_5 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = 3) (hE : Module.finrank F E = 21) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous 5 → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  have hprime3 : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  exact exceptional_prime_of_cert (e₀ := 1) (e₁ := 18) (r₁ := 3) (r₂ := 7) hF hE
    (gLo := gLo_2_3_5) (u₁ := u_2_3_5_3) (v₁ := v_2_3_5_3) (u₂ := u_2_3_5_7)
    (v₂ := v_2_3_5_7) (steps := frobSteps_2_3_5) (minv := minv_2_3_5)
    rfl (by decide) rfl (by intro i; fin_cases i <;> rfl) rfl prime_dvd_21 rfl rfl rfl

private def gLo_2_4_4 : List ℕ := [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u_2_4_4_3 : List ℕ := [1]
private def v_2_4_4_3 : List ℕ := [1, 1, 1, 0, 1, 0, 0, 1, 1, 1, 0, 1]
private def u_2_4_4_5 : List ℕ := [1]
private def v_2_4_4_5 : List ℕ := [1, 0, 0, 0, 0, 0, 0, 1]
private def frobSteps_2_4_4 : List (List ℕ) := [
  [0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1], [0, 1, 1],
  [0, 0, 1, 0, 1], [0, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 1, 1, 0, 0, 0, 0, 0, 1], [0, 1, 0, 0, 1],
  [0, 0, 1, 0, 0, 0, 0, 0, 1], [0, 1, 1, 0, 1],
  [0, 0, 1, 0, 1, 0, 0, 0, 1], [0, 1, 1, 0, 1, 0, 0, 0, 1],
  [0, 1, 0, 0, 1, 0, 0, 0, 1], [0, 1, 0, 0, 0, 0, 0, 0, 1], [0, 1]
]
private def minv_2_4_4 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 0, 0],
  [0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0]
]

/-- Exceptional case `(n, q, d) = (2, 4, 4)`: for any field `F` of cardinality `4` and any
extension `E / F` of degree `15`, there exists a point in `ℙ²(E)` lying on no quartic plane curve
defined over `F`. -/
theorem exceptional_2_4_4 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = 4) (hE : Module.finrank F E = 15) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous 4 → f ≠ 0 →
        P ∉ f.projectiveZeroSet E :=
  exceptional_four_of_cert (e₀ := 3) (e₁ := 8) (d := 4) (r₁ := 3) (r₂ := 5) hF hE
    (by decide) (gLo := gLo_2_4_4) (u₁ := u_2_4_4_3) (v₁ := v_2_4_4_3)
    (u₂ := u_2_4_4_5) (v₂ := v_2_4_4_5) (steps := frobSteps_2_4_4) (minv := minv_2_4_4)
    rfl (by decide) rfl (by intro i; fin_cases i <;> rfl) rfl prime_dvd_15 rfl rfl rfl

private def gLo_2_4_5 : List ℕ :=
  [1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
private def u_2_4_5_3 : List ℕ := [1, 1, 0, 1, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1]
private def v_2_4_5_3 : List ℕ :=
  [1, 0, 0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 0, 1]
private def u_2_4_5_7 : List ℕ := [1, 0, 0, 0, 0, 1, 0, 1]
private def v_2_4_5_7 : List ℕ :=
  [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1]
private def frobSteps_2_4_5 : List (List ℕ) := [
  [0, 0, 1], [0, 0, 0, 0, 1], [0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1], [0, 1, 0, 1, 0, 1, 0, 1],
  [0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 0, 1],
  [0, 0, 0, 0, 1, 0, 0, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 0, 1, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 1],
  [1, 0, 0, 0, 1, 0, 1, 1, 0, 1, 1, 0, 0, 0, 0, 1, 1, 0, 0, 1],
  [1, 0, 0, 0, 0, 0, 0, 0, 1, 1, 0, 0, 1, 1, 1, 0, 0, 1, 1, 1, 1],
  [0, 0, 1, 1, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 1, 1, 1, 1, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 1],
  [0, 1, 0, 1, 0, 1, 0, 1, 1, 1, 1, 1, 1, 1, 1, 0, 0, 1],
  [0, 1, 1, 0, 0, 0, 1, 0, 0, 1, 1, 0, 0, 1, 1, 1, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 1, 1, 0, 0, 0, 0, 0, 0, 1, 1, 0, 1, 0, 1, 1, 1, 1],
  [0, 0, 1, 1, 0, 0, 0, 1, 1, 1, 1, 1, 0, 1],
  [0, 1, 0, 1, 1, 1, 1, 1, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1],
  [1, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1, 0, 1, 0, 1],
  [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 1, 1, 1, 1, 1, 1, 1, 1, 1], [0, 1]
]
private def minv_2_4_5 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0],
  [0, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 0, 0],
  [0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0],
  [0, 1, 0, 1, 0, 1, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0]
]

/-- Exceptional case `(n, q, d) = (2, 4, 5)`: for any field `F` of cardinality `4` and any
extension `E / F` of degree `21`, there exists a point in `ℙ²(E)` lying on no quintic plane curve
defined over `F`. -/
theorem exceptional_2_4_5 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = 4) (hE : Module.finrank F E = 21) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous 5 → f ≠ 0 →
        P ∉ f.projectiveZeroSet E :=
  exceptional_four_of_cert (e₀ := 6) (e₁ := 11) (d := 5) (r₁ := 3) (r₂ := 7) hF hE
    (by decide) (gLo := gLo_2_4_5) (u₁ := u_2_4_5_3) (v₁ := v_2_4_5_3)
    (u₂ := u_2_4_5_7) (v₂ := v_2_4_5_7) (steps := frobSteps_2_4_5) (minv := minv_2_4_5)
    rfl (by decide) rfl (by intro i; fin_cases i <;> rfl) rfl prime_dvd_21 rfl rfl rfl

private def gLo_2_5_5 : List ℕ :=
  [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 1, 0, 0]
private def u_2_5_5_3 : List ℕ :=
  [1, 1, 1, 1, 3, 0, 2, 3, 3, 1, 4, 0, 1, 2, 1, 1, 2, 0, 0, 2]
private def v_2_5_5_3 : List ℕ :=
  [3, 3, 1, 4, 4, 0, 1, 3, 3, 0, 0, 4, 0, 3, 1, 2, 1, 4, 1, 4, 1]
private def u_2_5_5_7 : List ℕ := [4, 1, 3, 1, 0, 4, 4, 1, 2, 2, 4, 3, 2, 4, 3, 3, 1]
private def v_2_5_5_7 : List ℕ := [4, 2, 2, 0, 1, 1, 2, 0, 2, 2, 2, 3, 0, 3, 3, 3, 0, 2, 1]
private def frobSteps_2_5_5 : List (List ℕ) := [
  [0, 0, 0, 0, 0, 1],
  [0, 1, 0, 0, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 4, 1],
  [3, 3, 3, 1, 1, 3, 3, 1, 4, 3, 2, 4, 1, 1, 1, 1, 0, 4, 4, 4],
  [1, 0, 2, 3, 0, 3, 1, 0, 2, 4, 0, 1, 3, 1, 4, 3, 2, 3, 2, 0, 2],
  [2, 4, 3, 2, 0, 2, 3, 4, 0, 2, 3, 1, 0, 1, 2, 0, 2, 0, 4, 4, 4],
  [4, 0, 1, 3, 0, 1, 1, 1, 3, 0, 2, 1, 1, 1, 4, 4, 2, 1, 1],
  [0, 4, 0, 2, 3, 4, 0, 0, 0, 4, 0, 4, 1, 1, 2, 4, 0, 1, 0, 3, 3],
  [0, 2, 4, 4, 0, 1, 3, 4, 4, 3, 2, 0, 2, 4, 3, 3, 2, 4, 1, 2, 2],
  [3, 0, 3, 2, 3, 0, 4, 0, 4, 0, 1, 1, 3, 3, 0, 2, 1, 2, 4, 3, 4],
  [1, 1, 0, 4, 1, 3, 0, 4, 0, 1, 1, 1, 2, 2, 3, 4, 4, 2, 2, 2],
  [2, 0, 3, 1, 3, 1, 0, 2, 3, 1, 2, 1, 1, 3, 1, 2, 4, 3, 1, 2, 2],
  [1, 0, 0, 3, 4, 3, 3, 2, 4, 4, 2, 4, 4, 0, 2, 0, 0, 2, 1],
  [3, 4, 0, 0, 4, 2, 3, 1, 0, 4, 0, 4, 4, 3, 4, 2, 2, 1, 0, 2, 4],
  [1, 4, 1, 1, 0, 0, 2, 2, 2, 1, 2, 0, 0, 0, 3, 1, 0, 4, 1, 0, 1],
  [2, 1, 4, 3, 2, 3, 2, 4, 1, 0, 1, 0, 1, 4, 2, 2, 3, 1, 1, 1, 1],
  [0, 2, 2, 0, 2, 0, 3, 3, 2, 3, 0, 2, 1, 2, 4, 1, 1, 1, 2, 4],
  [1, 4, 1, 4, 3, 4, 0, 1, 1, 4, 4, 2, 2, 0, 2, 2, 0, 0, 3, 2, 3],
  [1, 0, 3, 1, 3, 1, 4, 1, 4, 3, 1, 4, 1, 2, 1, 1, 1, 1, 2, 0, 1],
  [2, 4, 2, 2, 2, 2, 1, 1, 0, 2, 4, 0, 3, 3, 2, 0, 2, 0, 4, 1, 4],
  [3, 0, 3, 4, 0, 1, 2, 4, 1, 1, 3, 0, 0, 4, 0, 2, 4, 0, 3, 4, 4], [0, 1]
]
private def minv_2_5_5 : List (List ℕ) := [
  [1, 0, 0, 0, 0, 0, 3, 2, 4, 0, 0, 0, 0, 0, 4, 3, 4, 3, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 2, 1, 0, 0, 0, 0, 0, 0, 3, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 4, 1, 0, 0, 0, 0, 0, 4, 2, 1, 2, 1, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 1, 0, 0, 0, 0, 0, 0, 3, 2, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4, 2, 1, 0, 0, 0, 0, 0, 0, 3, 2, 4, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 4, 3, 0, 0, 0, 0, 0, 0, 1, 3, 1, 0, 0, 0],
  [0, 1, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 0, 0, 0, 2, 1, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 4, 2, 4, 0, 1, 0, 0, 0, 0, 3, 4, 4, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 1, 0],
  [0, 0, 0, 0, 0, 0, 1, 4, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 3, 3, 1, 0, 0, 0, 0, 0, 0, 2, 1, 3, 0, 0, 0],
  [0, 0, 1, 0, 0, 0, 2, 2, 4, 0, 0, 0, 0, 0, 0, 3, 3, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 3, 1, 0, 0, 1, 0, 0, 0, 2, 1, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 1, 2, 4, 0, 0, 0, 0, 0, 0, 3, 3, 2, 0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0, 0, 0, 4, 0, 0, 0, 0, 0],
  [0, 0, 0, 1, 0, 0, 1, 4, 3, 0, 0, 0, 0, 0, 0, 1, 3, 0, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 2, 2, 0, 0, 0, 1, 0, 0, 3, 1, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 3, 1, 4, 0, 0, 0, 0, 0, 4, 3, 4, 2, 0, 0, 0],
  [0, 0, 0, 0, 1, 0, 3, 3, 4, 0, 0, 0, 0, 0, 0, 3, 4, 3, 0, 0, 0],
  [0, 0, 0, 0, 0, 0, 2, 2, 4, 0, 0, 0, 0, 1, 0, 3, 4, 2, 0, 0, 0],
  [0, 0, 0, 0, 0, 1, 3, 3, 4, 0, 0, 0, 0, 0, 0, 2, 4, 3, 0, 0, 0]
]

private lemma listPolyPowModNat_five_eq {m : ℕ} {gLo r r2 : List ℕ}
    (hr2 : r2 = listPolyPowModAux 5 m gLo r 4 2) :
    listPolyPowModNat 5 m gLo r 5 =
      listPolyModTrimNat 5 m gLo (listPolyMulNat 5 r
        (listPolyModTrimNat 5 m gLo (listPolyMulNat 5 r2 r2))) := by
  rw [listPolyPowModNat, listPolyPowModAux, ← hr2]
  rfl

private def sq2_2_5_5 : List (List ℕ) := [
  [0, 0, 1],
  [0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1],
  [1, 4, 4, 0, 2, 3, 0, 4, 3, 4, 0, 4, 3, 1, 2, 3, 2, 4, 3],
  [3, 1, 4, 0, 4, 0, 3, 1, 3, 1, 0, 4, 3, 4, 1, 1, 4, 2, 4, 0, 3],
  [2, 4, 2, 3, 0, 3, 3, 1, 1, 1, 1, 2, 4, 3, 4, 3, 1, 2, 0, 4, 1],
  [4, 0, 4, 4, 3, 3, 3, 3, 4, 3, 1, 4, 1, 0, 1, 0, 2, 3, 0, 3, 2],
  [1, 3, 4, 4, 1, 0, 3, 4, 1, 3, 3, 0, 4, 0, 0, 2, 1, 3, 4, 1, 3],
  [1, 4, 3, 0, 0, 2, 3, 3, 3, 0, 3, 3, 2, 2, 2, 0, 4, 3, 2, 3, 1],
  [4, 0, 2, 2, 3, 3, 3, 3, 0, 2, 1, 0, 3, 3, 2, 2, 2, 3, 3, 2],
  [1, 0, 2, 4, 2, 4, 3, 0, 2, 2, 1, 2, 3, 3, 0, 1, 0, 1, 3, 4, 3],
  [3, 0, 2, 2, 1, 0, 1, 1, 1, 3, 2, 0, 1, 0, 4, 4, 3, 0, 0, 4, 1],
  [4, 3, 4, 0, 1, 4, 2, 1, 2, 4, 0, 2, 1, 2, 3, 2, 4, 3, 3, 0, 2],
  [0, 0, 1, 0, 3, 3, 2, 2, 4, 1, 0, 1, 1, 1, 1, 2, 1, 3, 4, 3],
  [4, 4, 3, 2, 2, 3, 0, 3, 1, 4, 4, 3, 0, 4, 0, 1, 4, 4, 2, 3, 4],
  [0, 2, 3, 2, 3, 2, 1, 3, 3, 3, 3, 1, 0, 2, 4, 1, 3, 3, 3, 3, 4],
  [2, 0, 0, 2, 4, 2, 0, 1, 2, 2, 2, 0, 0, 4, 2, 3, 0, 2, 0, 3, 1],
  [4, 0, 2, 1, 3, 1, 1, 1, 2, 4, 4, 0, 4, 0, 1, 0, 3, 2, 4, 0, 1],
  [2, 4, 2, 1, 1, 4, 0, 0, 0, 1, 0, 1, 0, 2, 2, 1, 3, 0, 3, 2],
  [1, 1, 4, 0, 3, 2, 2, 4, 1, 2, 3, 1, 3, 3, 4, 4, 3, 1, 3, 1, 2],
  [1, 3, 4, 0, 1, 4, 0, 4, 3, 0, 2, 2, 3, 2, 0, 3, 0, 4, 1, 3, 2],
  [2, 2, 4, 3, 3, 2, 0, 1, 4, 0, 4, 0, 4, 4, 2, 2, 0, 2, 3, 1]
]

/-- Exceptional case `(n, q, d) = (2, 5, 5)`: for any field `F` of cardinality `5` and any
extension `E / F` of degree `21`, there exists a point in `ℙ²(E)` lying on no quintic plane curve
defined over `F`. -/
theorem exceptional_2_5_5 {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    (hF : Fintype.card F = 5) (hE : Module.finrank F E = 21) :
    ∃ P : Projectivization E (Fin 3 → E),
      ∀ f : MvPolynomial (Fin 3) F, f.IsHomogeneous 5 → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  have hprime5 : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h2 : ∀ i : Fin 21,
      sq2_2_5_5.getD i.1 [] =
        listPolyPowModAux 5 21 gLo_2_5_5 (([0, 1] :: frobSteps_2_5_5).getD i.1 []) 4 2 := by
    intro i; fin_cases i <;> rfl
  have h5 : ∀ i : Fin 21,
      frobSteps_2_5_5.getD i.1 [] =
        listPolyModTrimNat 5 21 gLo_2_5_5 (listPolyMulNat 5
          (([0, 1] :: frobSteps_2_5_5).getD i.1 [])
          (listPolyModTrimNat 5 21 gLo_2_5_5
            (listPolyMulNat 5 (sq2_2_5_5.getD i.1 []) (sq2_2_5_5.getD i.1 [])))) := by
    intro i; fin_cases i <;> rfl
  have hchain : ∀ i : Fin 21,
      frobSteps_2_5_5.getD i.1 [] =
        listPolyPowModNat 5 21 gLo_2_5_5 (([0, 1] :: frobSteps_2_5_5).getD i.1 []) 5 :=
    fun i ↦ (h5 i).trans (listPolyPowModNat_five_eq (h2 i)).symm
  exact exceptional_prime_of_cert (e₀ := 1) (e₁ := 9) (r₁ := 3) (r₂ := 7) hF hE
    (gLo := gLo_2_5_5) (u₁ := u_2_5_5_3) (v₁ := v_2_5_5_3) (u₂ := u_2_5_5_7)
    (v₂ := v_2_5_5_7) (steps := frobSteps_2_5_5) (minv := minv_2_5_5)
    rfl (by decide) rfl hchain rfl prime_dvd_21 rfl rfl rfl

/-- Unified exceptional-case theorem: for any triple `(n, q, d)` among
`{(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5)}`, any finite field `F` of
cardinality `q`, and any extension `E / F` of degree `(n + d).choose n`, there exists a point in
`ℙⁿ(E)` lying on no degree-`d` hypersurface defined over `F`. -/
theorem exists_point_not_mem_projectiveZeroSet_exceptional
    {F E : Type*} [Field F] [Fintype F] [Field E] [Algebra F E] [Finite E]
    {n q d : ℕ}
    (htriple : (n, q, d) ∈ ({(2, 3, 3), (2, 3, 4), (2, 3, 5), (2, 4, 4), (2, 4, 5), (2, 5, 5)} :
      Set (ℕ × ℕ × ℕ)))
    (hF : Fintype.card F = q) (hE : Module.finrank F E = (n + d).choose n) :
    ∃ P : Projectivization E (Fin (n + 1) → E),
      ∀ f : MvPolynomial (Fin (n + 1)) F, f.IsHomogeneous d → f ≠ 0 →
        P ∉ f.projectiveZeroSet E := by
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Prod.mk.injEq] at htriple
  rcases htriple with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ |
    ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact exceptional_2_3_3 hF (by rw [hE]; decide)
  · exact exceptional_2_3_4 hF (by rw [hE]; decide)
  · exact exceptional_2_3_5 hF (by rw [hE]; decide)
  · exact exceptional_2_4_4 hF (by rw [hE]; decide)
  · exact exceptional_2_4_5 hF (by rw [hE]; decide)
  · exact exceptional_2_5_5 hF (by rw [hE]; decide)

end CertificationBridge

end Papers.arxiv_2310_10361
