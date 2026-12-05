module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Eshan Chattopadhyay, Jesse Goodman, Mohit
   Gurumukhani, "Extractors for Polynomial Sources over $\mathbb{F}_2$", arXiv:2309.11019,
   https://arxiv.org/abs/2309.11019. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2309_11019.Defs
import CslibFrontier.Foundations.Analysis.SpecialFunctions.Logb
import CslibFrontier.Foundations.Data.BitString.AffineSubspace
import CslibFrontier.Foundations.Data.BitString.Basic
import CslibFrontier.Foundations.Data.BitString.ZModSpace
import CslibFrontier.Foundations.Data.MvPolynomial.Degrees
import CslibFrontier.Foundations.Data.MvPolynomial.Substitution
import CslibFrontier.Probability.Extractor.LeftoverHash
import CslibFrontier.Probability.MinEntropy.ChainRule
import CslibFrontier.Probability.PMF.Bind
import CslibFrontier.Probability.PMF.Event
import CslibFrontier.Probability.PMF.Expect
import CslibFrontier.Probability.PMF.Map
import CslibFrontier.Probability.PMF.ToReal
import CslibFrontier.Probability.PMF.Uniform
import CslibFrontier.Probability.Uniform
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4.1: Input Reduction for Polynomial Sources over `𝔽₂`

This module formalizes Section 4.1 of arXiv:2309.11019 (`sections/constructions.tex:9-172`),
proving the main technical tool of the paper: every degree-`d` polynomial source over `𝔽₂ⁿ` with
min-entropy `k` (and arbitrarily many input variables) is `2⁻ᵏ`-close to a convex combination of
degree-`d` polynomial sources with min-entropy at least `k - 1` and at most `11 k` input bits.

## Main results

* `lem_new_version_affine_PRG` (`lem:new-version-affine-PRG`, `sections/constructions.tex:29`):
  existence of a full-rank linear map `L : 𝔽₂ᵐ → 𝔽₂ᵐ⁻ˡ` (`ℓ ≥ n + 3 log₂ (1 / ε)`) whose output is
  `2 ε`-close to independent uniform given `f(U_m)`.
* `cl_entropy_smoothing` (`cl:entropy-smoothing`, `sections/constructions.tex:56`):
  every distribution with min-entropy at least `k` maps to a `(k + 1)`-bit distribution with
  min-entropy at least `k`.
* `lem_new_version_affine_PEG` (`lem:new-version-affine-PEG`, `sections/constructions.tex:126`):
  existence of a full-rank linear map `L : 𝔽₂ᵐ → 𝔽₂ᵐ⁻¹¹ᵏ` preserving min-entropy `k - 1` of
  `f(U_m)` with probability at least `1 - 2⁻ᵏ`.
* `lem_new_input_reduction_lemma` (`lem:new-input-reduction-lemma`,
  `sections/constructions.tex:13`): the Input Reduction Theorem.
-/

public section

namespace Papers.arxiv_2309_11019

open Cslib Cslib.BitString Cslib.Probability Cslib.Probability.PMF Finset
open scoped BigOperators ENNReal NNReal

/-! ### Helper lemmas for statistical distance and linear hashing -/

/-- Any single-point probability difference is bounded by the statistical distance `dist p q`. -/
private theorem sub_toReal_le_dist {α : Type*} [Fintype α] (p q : PMF α) (a : α) :
    (p a).toReal - (q a).toReal ≤ dist p q := by
  classical
  have h1 : (p a).toReal - (q a).toReal =
      ∑ b ∈ Finset.univ.erase a, ((q b).toReal - (p b).toReal) := by
    have hp := sum_toReal p
    have hq := sum_toReal q
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ a)] at hp hq
    rw [Finset.sum_sub_distrib]
    linarith
  have h2 : (p a).toReal - (q a).toReal ≤
      ∑ b ∈ Finset.univ.erase a, |(p b).toReal - (q b).toReal| := by
    rw [h1]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    rw [abs_sub_comm]
    exact le_abs_self _
  have h3 : |(p a).toReal - (q a).toReal| +
      ∑ b ∈ Finset.univ.erase a, |(p b).toReal - (q b).toReal| =
      2 * dist p q := by
    rw [dist_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0),
      ← Finset.add_sum_erase _ _ (Finset.mem_univ a)]
  have h4 : (p a).toReal - (q a).toReal ≤ |(p a).toReal - (q a).toReal| := le_abs_self _
  linarith

/-- Event probability difference is bounded by statistical distance:
`Pr[q ∈ E] - Pr[p ∈ E] ≤ dist p q`. -/
private theorem toOuterMeasure_sub_le_dist {α : Type*} [Fintype α] (p q : PMF α) (E : Set α) :
    (q.toOuterMeasure E).toReal - (p.toOuterMeasure E).toReal ≤ dist p q := by
  classical
  rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
  have hsum : ∑ a : α, ((q a).toReal - (p a).toReal) = 0 := by
    rw [Finset.sum_sub_distrib, sum_toReal, sum_toReal, sub_self]
  let S : Finset α := Finset.univ.filter (· ∈ E)
  have hE : (∑ a : α, if a ∈ E then (q a).toReal else 0) -
      (∑ a : α, if a ∈ E then (p a).toReal else 0) =
      ∑ a ∈ S, ((q a).toReal - (p a).toReal) := by
    rw [← Finset.sum_sub_distrib, Finset.sum_filter]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    split_ifs <;> simp
  have hcompl : ∑ a ∈ S, ((q a).toReal - (p a).toReal) =
      ∑ a ∈ Sᶜ, ((p a).toReal - (q a).toReal) := by
    have hpart := Finset.sum_add_sum_compl S (fun a ↦ (q a).toReal - (p a).toReal)
    rw [hsum] at hpart
    have hneg : ∑ a ∈ Sᶜ, ((p a).toReal - (q a).toReal) =
        -(∑ a ∈ Sᶜ, ((q a).toReal - (p a).toReal)) := by
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun a _ ↦ by ring
    linarith
  have hle1 : ∑ a ∈ S, ((q a).toReal - (p a).toReal) ≤ ∑ a ∈ S, |(p a).toReal - (q a).toReal| :=
    Finset.sum_le_sum fun a _ ↦ by rw [abs_sub_comm]; exact le_abs_self _
  have hle2 : ∑ a ∈ Sᶜ, ((p a).toReal - (q a).toReal) ≤ ∑ a ∈ Sᶜ, |(p a).toReal - (q a).toReal| :=
    Finset.sum_le_sum fun a _ ↦ le_abs_self _
  have htot : (∑ a ∈ S, |(p a).toReal - (q a).toReal|) +
      (∑ a ∈ Sᶜ, |(p a).toReal - (q a).toReal|) = 2 * dist p q := by
    rw [Finset.sum_add_sum_compl, dist_eq, mul_div_cancel₀ _ (by norm_num : (2 : ℝ) ≠ 0)]
  rw [hE]
  linarith

/-- The map `LinearHash.hash rows` as an additive group homomorphism
`BitString m →+ BitString r`. -/
private def linearHashAddHom {m r : ℕ} (rows : Fin r → BitString m) :
    BitString m →+ BitString r where
  toFun := LinearHash.hash rows
  map_zero' := by
    funext i
    simp [LinearHash.hash]
  map_add' x y := by
    funext i
    simp [LinearHash.hash, dotProduct_add]

/-- The map `LinearHash.hash rows` as a `Bool`-linear map `BitString m →ₗ[Bool] BitString r`. -/
private def linearHashLinearMap {m r : ℕ} (rows : Fin r → BitString m) :
    BitString m →ₗ[Bool] BitString r where
  toFun := LinearHash.hash rows
  map_add' x y := (linearHashAddHom rows).map_add x y
  map_smul' c x := by
    cases c
    · change LinearHash.hash rows ((0 : Bool) • x) = (0 : Bool) • LinearHash.hash rows x
      rw [zero_smul, zero_smul]
      exact (linearHashAddHom rows).map_zero
    · change LinearHash.hash rows ((1 : Bool) • x) = (1 : Bool) • LinearHash.hash rows x
      rw [one_smul, one_smul]

/-- If an additive homomorphism `L : BitString m →+ BitString r` is not surjective, then
`dist (U_m.map L) U_r ≥ 1 / 2`. -/
private theorem half_le_dist_uniform_map_of_not_surjective {m r : ℕ}
    (L : BitString m →+ BitString r) (hns : ¬ Function.Surjective L) :
    (1 : ℝ) / 2 ≤ dist ((PMF.uniformOfFintype (BitString m)).map L)
      (PMF.uniformOfFintype (BitString r)) := by
  classical
  simp only [Function.Surjective, not_forall] at hns
  obtain ⟨y₀, hy₀⟩ := hns
  push Not at hy₀
  let R : Finset (BitString r) := Finset.univ.image L
  have hy₀R : y₀ ∉ R := by
    intro hmem
    obtain ⟨x, -, hx⟩ := Finset.mem_image.mp hmem
    exact hy₀ x hx
  have hdisj : Disjoint R (R.image (y₀ + ·)) := by
    rw [Finset.disjoint_left]
    intro z hzR hzT
    obtain ⟨x₁, -, rfl⟩ := Finset.mem_image.mp hzR
    obtain ⟨z', hz', hz'eq⟩ := Finset.mem_image.mp hzT
    obtain ⟨x₂, -, rfl⟩ := Finset.mem_image.mp hz'
    have h : y₀ = L (x₁ + x₂) := by
      rw [map_add]
      have h1 : y₀ + L x₂ = L x₁ := hz'eq
      have h2 := congrArg (· + L x₂) h1
      simp only [add_assoc, BitString.add_self, add_zero] at h2
      exact h2
    exact hy₀ (x₁ + x₂) h.symm
  have hcard_le : 2 * R.card ≤ Fintype.card (BitString r) := by
    have h1 : (R ∪ R.image (y₀ + ·)).card ≤ Fintype.card (BitString r) :=
      Finset.card_le_univ _
    rw [Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (add_right_injective y₀), ← two_mul] at h1
    exact h1
  have hRc : Fintype.card (BitString r) ≤ 2 * Rᶜ.card := by
    have := Finset.card_compl R
    omega
  have hcompl_prob :
      (1 : ℝ) / 2 ≤
        ((PMF.uniformOfFintype (BitString r)).toOuterMeasure (Set.range L)ᶜ).toReal := by
    rw [toOuterMeasure_apply_toReal]
    have hRc_eq : Finset.univ.filter (fun z : BitString r ↦ z ∈ (Set.range L)ᶜ) = Rᶜ := by
      ext z; simp [R, Set.mem_compl_iff, Set.mem_range]
    have hhalf_le : (1 : ℝ) / 2 ≤ (Rᶜ.card : ℝ) / (Fintype.card (BitString r) : ℝ) := by
      rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2)
        (by exact_mod_cast Fintype.card_pos : (0 : ℝ) < Fintype.card (BitString r))]
      have hRc' : (Fintype.card (BitString r) : ℝ) ≤ 2 * (Rᶜ.card : ℝ) := by exact_mod_cast hRc
      linarith
    refine hhalf_le.trans_eq ?_
    symm
    calc _ = ∑ z : BitString r,
            if z ∈ (Set.range L)ᶜ then ((PMF.uniformOfFintype (BitString r)) z).toReal else 0 :=
            Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ (Set.range L)ᶜ <;> simp [hz]
      _ = ∑ z ∈ Finset.univ.filter (fun z : BitString r ↦ z ∈ (Set.range L)ᶜ),
            ((PMF.uniformOfFintype (BitString r)) z).toReal := (Finset.sum_filter _ _).symm
      _ = ∑ z ∈ Rᶜ, ((PMF.uniformOfFintype (BitString r)) z).toReal := by rw [hRc_eq]
      _ = ∑ _z ∈ Rᶜ, ((Fintype.card (BitString r) : ℝ)⁻¹) :=
            Finset.sum_congr rfl fun z _ ↦ by simp [PMF.uniformOfFintype_apply]
      _ = (Rᶜ.card : ℝ) / (Fintype.card (BitString r) : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul, div_eq_mul_inv]
  have hzero : (((PMF.uniformOfFintype (BitString m)).map L).toOuterMeasure (Set.range L)ᶜ).toReal =
      0 := by
    rw [toOuterMeasure_apply_toReal]
    refine Finset.sum_eq_zero fun z _ ↦ ?_
    split_ifs with hz
    · have h0 : ((PMF.uniformOfFintype (BitString m)).map L) z = 0 := by
        rw [PMF.apply_eq_zero_iff, PMF.support_map]
        rintro ⟨x, -, rfl⟩
        exact hz ⟨x, rfl⟩
      simp [h0]
    · rfl
  have hdist := toOuterMeasure_sub_le_dist ((PMF.uniformOfFintype (BitString m)).map L)
    (PMF.uniformOfFintype (BitString r)) (Set.range L)ᶜ
  linarith

/-! ### Lemma 4.2: Existence of affine white-box PRGs -/

/-- **Lemma 4.2 (Existence of affine white-box PRGs)** (`lem:new-version-affine-PRG`,
`sections/constructions.tex:29-52`): for any function `f : 𝔽₂ᵐ → 𝔽₂ⁿ`, any `0 < ε < 1 / 4`, and
any `ℓ : ℕ` with `n + 3 log₂ (1 / ε) ≤ ℓ`, there exists a full-rank (surjective) linear map
`L : 𝔽₂ᵐ → 𝔽₂ᵐ⁻ˡ` such that `(f(U_m), L(U_m))` is `2 ε`-close to `(f(U_m), U_{m-ℓ})`. -/
theorem lem_new_version_affine_PRG {m n ℓ : ℕ} (f : BitString m → BitString n)
    {ε : ℝ} (hε0 : 0 < ε) (hε4 : ε < 1 / 4)
    (hℓ : (n : ℝ) + 3 * Real.logb 2 ε⁻¹ ≤ (ℓ : ℝ)) :
    ∃ rows : Fin (m - ℓ) → BitString m,
      Function.Surjective (LinearHash.hash rows) ∧
      dist ((PMF.uniformOfFintype (BitString m)).map fun u ↦ (f u, LinearHash.hash rows u))
        (((PMF.uniformOfFintype (BitString m)).map f).bind fun z ↦
          (PMF.uniformOfFintype (BitString (m - ℓ))).map (z, ·)) ≤ 2 * ε := by
  classical
  set r := m - ℓ
  set Um := PMF.uniformOfFintype (BitString m)
  set Ur := PMF.uniformOfFintype (BitString r)
  set Seed := Fin r → BitString m
  by_cases hmℓ : m ≤ ℓ
  · have hr0 : r = 0 := Nat.sub_eq_zero_of_le hmℓ
    let rows : Seed := fun i ↦ (hr0 ▸ i).elim0
    refine ⟨rows, ?_, ?_⟩
    · intro y
      refine ⟨0, funext fun i ↦ (hr0 ▸ i).elim0⟩
    · have hEq : Um.map (fun u ↦ (f u, LinearHash.hash rows u)) =
          (Um.map f).bind fun z ↦ Ur.map (z, ·) := by
        ext ⟨z, y⟩
        have hy_uniq : ∀ y' : BitString r, y' = y := fun y' ↦
          funext fun i ↦ (hr0 ▸ i).elim0
        rw [PMF.map_apply, PMF.bind_apply]
        have hUr_one : Ur y = 1 := by
          rw [PMF.uniformOfFintype_apply, BitString.card, hr0, pow_zero, Nat.cast_one, inv_one]
        have hbind : (∑' z' : BitString n, (Um.map f) z' * (Ur.map (z', ·)) (z, y)) =
            (Um.map f) z := by
          rw [tsum_eq_single z]
          · have hmap_zy : (Ur.map (z, ·)) (z, y) = 1 := by
              rw [PMF.map_apply, tsum_eq_single y]
              · simp [hUr_one]
              · intro y' hy'; exact absurd (hy_uniq y') hy'
            rw [hmap_zy, mul_one]
          · intro z' hz'
            have h0 : (Ur.map (z', ·)) (z, y) = 0 := by
              rw [PMF.map_apply, tsum_eq_zero_iff]
              intro y'
              exact ite_eq_right fun h ↦ hz' (congrArg Prod.fst h).symm
            rw [h0, mul_zero]
        rw [hbind, PMF.map_apply]
        refine tsum_congr fun u ↦ ?_
        have hiff : (z, y) = (f u, LinearHash.hash rows u) ↔ z = f u := by
          constructor
          · exact congrArg Prod.fst
          · intro hz; exact Prod.ext hz (hy_uniq _).symm
        by_cases hz : z = f u
        · rw [ite_eq_left (hiff.mpr hz), ite_eq_left hz]
        · rw [ite_eq_right (mt hiff.mp hz), ite_eq_right hz]
      rw [hEq, dist_self]
      linarith
  · push Not at hmℓ
    let J : PMF (BitString n × BitString m) := Um.map fun u ↦ (f u, u)
    have hJfst : J.map Prod.fst = Um.map f := by simp [J, PMF.map_comp, Function.comp_def]
    have hJsnd : J.map Prod.snd = Um := by
      rw [PMF.map_comp]
      change Um.map id = Um
      exact PMF.map_id Um
    let Q : PMF (BitString n × BitString r) := (Um.map f).bind fun z ↦ Ur.map (z, ·)
    let P : Seed → PMF (BitString n × BitString r) :=
      fun rows ↦ Um.map fun u ↦ (f u, LinearHash.hash rows u)
    have hP_eq (rows : Seed) :
        P rows = (J.map Prod.fst).bind fun z ↦
          ((conditionalSnd J z).map (LinearHash.hash rows)).map (z, ·) := by
      have hb := bind_conditionalSnd J
      have hmap : P rows = J.map (fun p ↦ (p.1, LinearHash.hash rows p.2)) := by
        simp [P, J, PMF.map_comp, Function.comp_def]
      conv_lhs => rw [hmap, ← hb, PMF.map_bind]
      refine congrArg ((J.map Prod.fst).bind ·) (funext fun z ↦ ?_)
      simp [PMF.map_comp, Function.comp_def]
    have hdist_rows (rows : Seed) :
        dist (P rows) Q = ∑ z : BitString n,
          ((J.map Prod.fst) z).toReal *
            dist ((conditionalSnd J z).map (LinearHash.hash rows)) Ur := by
      rw [hP_eq rows]
      simpa only [Q, hJfst] using dist_bind_pair (J.map Prod.fst)
        (fun z ↦ (conditionalSnd J z).map (LinearHash.hash rows)) (fun _ ↦ Ur)
    -- Average `dist (P rows) Q` over uniformly random `rows : Seed`.
    have hprod_unif : PMF.uniformOfFintype (Seed × BitString r) =
        (PMF.uniformOfFintype Seed).bind fun rows ↦ Ur.map (rows, ·) := by
      ext ⟨rows, y⟩
      rw [PMF.bind_apply, tsum_eq_single rows]
      · have hmap_ry : (Ur.map (rows, ·)) (rows, y) = Ur y := by
          rw [PMF.map_apply, tsum_eq_single y]
          · simp
          · intro y' hy'; exact ite_eq_right fun h ↦ hy' (congrArg Prod.snd h).symm
        rw [hmap_ry, PMF.uniformOfFintype_apply, PMF.uniformOfFintype_apply,
          PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, ENNReal.mul_inv
            (Or.inl (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
            (Or.inl (ENNReal.natCast_ne_top _))]
      · intro rows' hne
        have h0 : (Ur.map (rows', ·)) (rows, y) = 0 := by
          rw [PMF.map_apply, tsum_eq_zero_iff]
          intro y'
          exact ite_eq_right fun h ↦ hne (congrArg Prod.fst h).symm
        rw [h0, mul_zero]
    have hexpect_z (z : BitString n) :
        (𝔼 rows : Seed, dist ((conditionalSnd J z).map (LinearHash.hash rows)) Ur) =
          dist (seededHash (PMF.uniformOfFintype Seed) (conditionalSnd J z) LinearHash.hash)
            (PMF.uniformOfFintype (Seed × BitString r)) := by
      have hsh : seededHash (PMF.uniformOfFintype Seed) (conditionalSnd J z) LinearHash.hash =
          (PMF.uniformOfFintype Seed).bind fun rows ↦
            ((conditionalSnd J z).map (LinearHash.hash rows)).map (rows, ·) := by
        rw [seededHash_eq_bind]
        change ((conditionalSnd J z).bind fun x ↦ (PMF.uniformOfFintype Seed).bind fun s ↦
          PMF.pure (s, LinearHash.hash s x)) = _
        rw [PMF.bind_comm]
        refine congrArg ((PMF.uniformOfFintype Seed).bind ·) (funext fun rows ↦ ?_)
        simp [PMF.map_comp, Function.comp_def]
        rfl
      rw [hsh, hprod_unif, dist_bind_pair, Fintype.expect_eq_sum_div_card]
      simp only [PMF.uniformOfFintype_apply, ENNReal.toReal_inv, ENNReal.toReal_natCast,
        inv_mul_eq_div]
      rw [Finset.sum_div]
    -- Apply min-entropy chain rule and linear leftover hash lemma.
    let Good : Set (BitString n) :=
      {z | ε / (Fintype.card (BitString n) : ℝ) ≤ ((J.map Prod.fst) z).toReal}
    have hbad : ((J.map Prod.fst).toOuterMeasure Goodᶜ).toReal ≤ ε := by
      have hcompl : Goodᶜ = {z | ((J.map Prod.fst) z).toReal <
          ε / (Fintype.card (BitString n) : ℝ)} := by
        ext z; simp [Good]
      rw [hcompl]
      exact toOuterMeasure_badLeak_le (J.map Prod.fst) hε0.le
    have hgood_bound (z : BitString n) (hz : z ∈ Good) :
        dist (seededHash (PMF.uniformOfFintype Seed) (conditionalSnd J z) LinearHash.hash)
          (PMF.uniformOfFintype (Seed × BitString r)) ≤ ε := by
      have hmin_Um : (m : ℝ) ≤ minEntropy ((J.map Prod.snd).map id) := by
        rw [PMF.map_id, hJsnd, minEntropy_uniformOfFintype, BitString.logb_card]
      have hcond := minEntropy_map_conditionalSnd_ge_of_apply_ge J id hε0 hmin_Um hz
      rw [PMF.map_id, BitString.logb_card] at hcond
      have hkr : (r : ℝ) + 2 * Real.logb 2 ε⁻¹ ≤ (m : ℝ) - (n : ℝ) - Real.logb 2 ε⁻¹ := by
        have hr_cast : (r : ℝ) = (m : ℝ) - (ℓ : ℝ) := by
          exact_mod_cast Nat.cast_sub hmℓ.le
        linarith
      have hstr := LinearHash.isStrongExtractor m r hε0 hkr (conditionalSnd J z) hcond
      have hsh : ((conditionalSnd J z).bind fun x ↦
            (PMF.uniformOfFintype Seed).map fun rows ↦ (rows, LinearHash.hash rows x)) =
          seededHash (PMF.uniformOfFintype Seed) (conditionalSnd J z) LinearHash.hash :=
        (seededHash_eq_bind _ _ _).symm
      rw [hsh] at hstr
      linarith
    have havg : (𝔼 rows : Seed, dist (P rows) Q) ≤ 2 * ε := by
      simp_rw [hdist_rows]
      rw [Finset.expect_sum_comm]
      calc ∑ z : BitString n, (𝔼 rows : Seed,
              ((J.map Prod.fst) z).toReal *
                dist ((conditionalSnd J z).map (LinearHash.hash rows)) Ur)
          = ∑ z : BitString n, ((J.map Prod.fst) z).toReal *
              dist (seededHash (PMF.uniformOfFintype Seed) (conditionalSnd J z) LinearHash.hash)
                (PMF.uniformOfFintype (Seed × BitString r)) := by
              refine Finset.sum_congr rfl fun z _ ↦ ?_
              rw [← Finset.mul_expect, hexpect_z z]
        _ ≤ ∑ z : BitString n,
              ((if z ∈ Goodᶜ then ((J.map Prod.fst) z).toReal else 0) +
                ((J.map Prod.fst) z).toReal * ε) := by
              refine Finset.sum_le_sum fun z _ ↦ ?_
              have h0 : 0 ≤ ((J.map Prod.fst) z).toReal := ENNReal.toReal_nonneg
              by_cases hz : z ∈ Good
              · rw [ite_eq_right (Set.notMem_compl_iff.mpr hz), zero_add]
                exact mul_le_mul_of_nonneg_left (hgood_bound z hz) h0
              · rw [ite_eq_left (Set.mem_compl hz)]
                nlinarith [dist_le_one
                  (seededHash (PMF.uniformOfFintype Seed) (conditionalSnd J z) LinearHash.hash)
                  (PMF.uniformOfFintype (Seed × BitString r)), mul_nonneg h0 hε0.le]
        _ = ((J.map Prod.fst).toOuterMeasure Goodᶜ).toReal + ε := by
              rw [Finset.sum_add_distrib, ← Finset.sum_mul, sum_toReal, one_mul,
                toOuterMeasure_apply_toReal]
              congr 1
              exact Finset.sum_congr rfl fun z _ ↦ by by_cases hz : z ∈ Goodᶜ <;> simp [hz]
        _ ≤ 2 * ε := by linarith
    -- Pick a deterministic `rows : Seed` achieving at most the average.
    obtain ⟨rows, -, hrows⟩ := Finset.exists_le_of_sum_le (Finset.univ_nonempty (α := Seed))
      (show ∑ rows : Seed, dist (P rows) Q ≤ ∑ _rows : Seed, (2 * ε) by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
        have hpos : (0 : ℝ) < Fintype.card Seed := by exact_mod_cast Fintype.card_pos
        rw [Fintype.expect_eq_sum_div_card, div_le_iff₀ hpos] at havg
        linarith)
    refine ⟨rows, ?_, hrows⟩
    -- Full rank: if `LinearHash.hash rows` were not surjective, `dist ≥ 1/2 > 2 ε`.
    by_contra hns
    have hhalf : (1 : ℝ) / 2 ≤ dist (Um.map (LinearHash.hash rows)) Ur :=
      half_le_dist_uniform_map_of_not_surjective (linearHashAddHom rows) hns
    have hsnd : dist ((Um.map (LinearHash.hash rows))) Ur ≤ dist (P rows) Q := by
      have h1 : (P rows).map Prod.snd = Um.map (LinearHash.hash rows) := by
        simp [P, PMF.map_comp, Function.comp_def]
      have h2 : Q.map Prod.snd = Ur := by
        simp only [Q, PMF.map_bind, PMF.map_comp, Function.comp_def]
        have hid : Ur.map (fun x ↦ x) = Ur := PMF.map_id Ur
        simp only [hid, PMF.bind_const]
      rw [← h1, ← h2]
      exact dist_map_le (P rows) Q Prod.snd
    linarith

/-! ### Claim 4.3: Entropy smoothing -/

/-- General entropy smoothing on any finite type: every distribution `X : PMF α` with min-entropy
at least `k` maps into `BitString (k + 1)` with min-entropy at least `k`. -/
private theorem exists_map_minEntropy_ge_general {α : Type*} [Finite α]
    (k : ℕ) (X : PMF α) (hk : (k : ℝ) ≤ minEntropy X) :
    ∃ S : α → BitString (k + 1), (k : ℝ) ≤ minEntropy (X.map S) := by
  classical
  let _ := Fintype.ofFinite α
  -- Strong induction on the support cardinality of `X`.
  suffices h : ∀ N : ℕ, ∀ (Y : PMF α), (Set.toFinite Y.support).toFinset.card ≤ N →
      (k : ℝ) ≤ minEntropy Y → ∃ S : α → BitString (k + 1), (k : ℝ) ≤ minEntropy (Y.map S) by
    exact h (Set.toFinite X.support).toFinset.card X le_rfl hk
  intro N
  induction N with
  | zero =>
    intro Y hcard _
    obtain ⟨a, ha⟩ := Y.support_nonempty
    have hpos : 0 < (Set.toFinite Y.support).toFinset.card :=
      Finset.card_pos.mpr ⟨a, (Set.Finite.mem_toFinset _).mpr ha⟩
    omega
  | succ N ih =>
    intro Y hcard hY
    set Supp : Finset α := (Set.toFinite Y.support).toFinset
    by_cases hsmall : Supp.card ≤ 2 ^ (k + 1)
    · -- Inject `Supp` into `BitString (k + 1)` (which has cardinality `2 ^ (k + 1)`).
      have hcard_eq : Fintype.card (BitString (k + 1)) = 2 ^ (k + 1) := BitString.card
      let eS : Supp ≃ Fin Supp.card := Supp.equivFin
      let eB : BitString (k + 1) ≃ Fin (2 ^ (k + 1)) := BitString.equivFin (k + 1)
      let S : α → BitString (k + 1) := fun a ↦
        if ha : a ∈ Supp then eB.symm (Fin.castLE hsmall (eS ⟨a, ha⟩)) else 0
      refine ⟨S, le_minEntropy_map_of_injOn Y (fun a ha b hb hab ↦ ?_) hY⟩
      have ha' : a ∈ Supp := (Set.Finite.mem_toFinset _).mpr ha
      have hb' : b ∈ Supp := (Set.Finite.mem_toFinset _).mpr hb
      simp only [S, ha', hb', ↓reduceDIte] at hab
      have h1 := Fin.castLE_injective hsmall (eB.symm.injective hab)
      exact congrArg Subtype.val (eS.injective h1)
    · -- Support has more than `2 ^ (k + 1) ≥ 2` elements: merge the two least probable ones.
      push Not at hsmall
      have hSupp_ne : Supp.Nonempty :=
        Finset.card_pos.mp (by have := Nat.one_le_two_pow (n := k + 1); omega)
      obtain ⟨x₁, hx₁, hx₁_min⟩ := Supp.exists_min_image (fun a ↦ (Y a).toReal) hSupp_ne
      have hErase_ne : (Supp.erase x₁).Nonempty := by
        rw [← Finset.card_pos, Finset.card_erase_of_mem hx₁]
        have : 2 ≤ 2 ^ (k + 1) := by
          rw [pow_succ]
          have := Nat.one_le_two_pow (n := k)
          omega
        omega
      obtain ⟨x₂, hx₂_er, hx₂_min⟩ :=
        (Supp.erase x₁).exists_min_image (fun a ↦ (Y a).toReal) hErase_ne
      have hx₂_ne : x₂ ≠ x₁ := (Finset.mem_erase.mp hx₂_er).1
      have hx₂ : x₂ ∈ Supp := (Finset.mem_erase.mp hx₂_er).2
      have hp1_le_p2 : (Y x₁).toReal ≤ (Y x₂).toReal := hx₁_min x₂ hx₂
      -- Show `(Y x₁).toReal + (Y x₂).toReal ≤ 2 ^ (-k)`.
      have hsum_le : (Y x₁).toReal + (Y x₂).toReal ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
        by_contra hgt
        push Not at hgt
        have hp2_gt : (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) < (Y x₂).toReal := by
          have hpow : (2 : ℝ) ^ (-(k : ℝ)) = 2 * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
            rw [Nat.cast_add, Nat.cast_one, neg_add, Real.rpow_add two_pos,
              Real.rpow_neg_one]
            ring
          linarith
        have htot : ((Supp.erase x₁).card : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) < 1 := by
          calc ((Supp.erase x₁).card : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ))
              = ∑ _a ∈ Supp.erase x₁, (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
                  rw [Finset.sum_const, nsmul_eq_mul]
            _ < ∑ a ∈ Supp.erase x₁, (Y a).toReal :=
                  Finset.sum_lt_sum_of_nonempty hErase_ne fun a ha ↦
                    hp2_gt.trans_le (hx₂_min a ha)
            _ ≤ ∑ a : α, (Y a).toReal :=
                  Finset.sum_le_univ_sum_of_nonneg fun _ ↦ ENNReal.toReal_nonneg
            _ = 1 := sum_toReal Y
        have hge : (2 : ℝ) ^ (k + 1) ≤ ((Supp.erase x₁).card : ℝ) := by
          rw [Finset.card_erase_of_mem hx₁]
          exact_mod_cast Nat.le_sub_one_of_lt hsmall
        have hone : (1 : ℝ) ≤ ((Supp.erase x₁).card : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
          calc (1 : ℝ) = (2 : ℝ) ^ (k + 1) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by
                  rw [← Real.rpow_natCast, ← Real.rpow_add two_pos, add_neg_cancel, Real.rpow_zero]
            _ ≤ ((Supp.erase x₁).card : ℝ) * (2 : ℝ) ^ (-((k + 1 : ℕ) : ℝ)) := by gcongr
        linarith
      -- Merge `x₁` into `x₂`.
      let g : α → α := fun a ↦ if a = x₁ then x₂ else a
      let Y' : PMF α := Y.map g
      have hY'_min : (k : ℝ) ≤ minEntropy Y' := by
        rw [le_minEntropy_iff] at hY ⊢
        intro y
        rw [map_apply_toReal]
        by_cases hy1 : y = x₁
        · subst y
          have h0 : (∑ a : α, if x₁ = g a then (Y a).toReal else 0) = 0 := by
            refine Finset.sum_eq_zero fun a _ ↦ ?_
            split_ifs with h
            · exfalso
              dsimp only [g] at h
              split_ifs at h with ha1
              · exact hx₂_ne h.symm
              · exact ha1 h.symm
            · rfl
          rw [h0]
          positivity
        · by_cases hy2 : y = x₂
          · subst y
            have h2 : (∑ a : α, if x₂ = g a then (Y a).toReal else 0) =
                (Y x₁).toReal + (Y x₂).toReal := by
              rw [← Finset.add_sum_erase _ _ (Finset.mem_univ x₁),
                ← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hx₂_ne, Finset.mem_univ x₂⟩)]
              have hrest : ∑ a ∈ (Finset.univ.erase x₁).erase x₂,
                  (if x₂ = g a then (Y a).toReal else 0) = 0 := by
                refine Finset.sum_eq_zero fun a ha ↦ ?_
                have ha2 : a ≠ x₂ := (Finset.mem_erase.mp ha).1
                have ha1 : a ≠ x₁ := (Finset.mem_erase.mp (Finset.mem_erase.mp ha).2).1
                simp [g, ha1, ha2.symm]
              rw [hrest, add_zero]
              simp [g]
            rw [h2]
            exact hsum_le
          · have hother : (∑ a : α, if y = g a then (Y a).toReal else 0) = (Y y).toReal := by
              rw [Finset.sum_eq_single y]
              · simp [g, hy1]
              · intro a _ hay
                split_ifs with h
                · exfalso
                  dsimp only [g] at h
                  split_ifs at h with ha1
                  · exact hy2 h
                  · exact hay h.symm
                · rfl
              · intro hy_abs; exact absurd (Finset.mem_univ y) hy_abs
            rw [hother]
            exact hY y
      have hY'_supp : (Set.toFinite Y'.support).toFinset ⊆ Supp.erase x₁ := by
        intro y hy
        have hy_supp : y ∈ Y'.support := (Set.Finite.mem_toFinset _).mp hy
        rw [PMF.support_map] at hy_supp
        obtain ⟨a, ha, rfl⟩ := hy_supp
        have haS : a ∈ Supp := (Set.Finite.mem_toFinset _).mpr ha
        refine Finset.mem_erase.mpr ⟨?_, ?_⟩
        · dsimp only [g]
          split_ifs with ha1
          · exact hx₂_ne
          · exact ha1
        · dsimp only [g]
          split_ifs with ha1
          · exact hx₂
          · exact haS
      have hY'_card : (Set.toFinite Y'.support).toFinset.card ≤ N := by
        have h1 := Finset.card_le_card hY'_supp
        rw [Finset.card_erase_of_mem hx₁] at h1
        omega
      obtain ⟨S', hS'⟩ := ih Y' hY'_card hY'_min
      refine ⟨S' ∘ g, ?_⟩
      rwa [← PMF.map_comp]

/-- **Claim 4.3 (Entropy smoothing)** (`cl:entropy-smoothing`, `sections/constructions.tex:56-65`):
for every random variable `X ~ {0, 1}^n` with min-entropy at least `k`, there exists a function
`S : {0, 1}^n → {0, 1}^{k+1}` such that `S(X)` has min-entropy at least `k`. -/
theorem cl_entropy_smoothing {n k : ℕ} (X : PMF (BitString n)) (hk : (k : ℝ) ≤ minEntropy X) :
    ∃ S : BitString n → BitString (k + 1), (k : ℝ) ≤ minEntropy (X.map S) :=
  exists_map_minEntropy_ge_general k X hk

/-! ### Lemma 4.5: Existence of affine white-box PEGs -/

/-- **Lemma 4.5 (Existence of affine white-box PEGs)** (`lem:new-version-affine-PEG`,
`sections/constructions.tex:126-149`): for any `f : 𝔽₂ᵐ → 𝔽₂ⁿ` with `H_∞(f(U_m)) ≥ k` (`k ≥ 1`),
there exists a full-rank linear map `L : 𝔽₂ᵐ → 𝔽₂ᵐ⁻¹¹ᵏ` such that conditioning on `L(U_m) = b`
preserves min-entropy `k - 1` of `f(U_m)` with probability at least `1 - 2⁻ᵏ`. -/
theorem lem_new_version_affine_PEG {m n k : ℕ} (hk1 : 1 ≤ k)
    (f : BitString m → BitString n)
    (hmin : (k : ℝ) ≤ minEntropy ((PMF.uniformOfFintype (BitString m)).map f)) :
    ∃ rows : Fin (m - 11 * k) → BitString m,
      Function.Surjective (LinearHash.hash rows) ∧
      1 - (2 : ℝ) ^ (-(k : ℝ)) ≤
        (((PMF.uniformOfFintype (BitString m)).map (LinearHash.hash rows)).toOuterMeasure
          {b | (k : ℝ) - 1 ≤
            minEntropy ((conditionalSnd ((PMF.uniformOfFintype (BitString m)).map
              fun u ↦ (LinearHash.hash rows u, u)) b).map f)}).toReal := by
  classical
  set Um := PMF.uniformOfFintype (BitString m)
  set r := m - 11 * k
  -- Step 1: Smooth `f(U_m)` down to `k + 1` bits while keeping min-entropy `≥ k`.
  obtain ⟨S, hS⟩ := cl_entropy_smoothing (Um.map f) hmin
  rw [PMF.map_comp] at hS
  -- Step 2: Apply Lemma 4.2 to `S ∘ f` with `ε' = 2 ^ (-(2 * k + 1))` and `ℓ = 11 * k`.
  set ε : ℝ := (2 : ℝ) ^ (-(2 * (k : ℝ)))
  set ε' : ℝ := (2 : ℝ) ^ (-(2 * (k : ℝ) + 1))
  have hε'_pos : 0 < ε' := by positivity
  have hε'_lt : ε' < 1 / 4 := by
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    have hexp : -(2 * (k : ℝ) + 1) ≤ -3 := by linarith
    calc ε' ≤ (2 : ℝ) ^ (-3 : ℝ) := Real.rpow_le_rpow_of_exponent_le (by norm_num) hexp
      _ = 1 / 8 := by norm_num
      _ < 1 / 4 := by norm_num
  have h2ε' : 2 * ε' = ε := by
    dsimp only [ε, ε']
    rw [show -(2 * (k : ℝ) + 1) = -(2 * (k : ℝ)) + (-1) by ring,
      Real.rpow_add two_pos, Real.rpow_neg_one]
    ring
  have hlog : Real.logb 2 ε'⁻¹ = 2 * (k : ℝ) + 1 := by
    have hinv : ε'⁻¹ = (2 : ℝ) ^ (2 * (k : ℝ) + 1) := by
      dsimp only [ε']
      rw [Real.rpow_neg two_pos.le, inv_inv]
    rw [hinv, Real.logb_rpow (by norm_num) (by norm_num)]
  have hℓ : ((k + 1 : ℕ) : ℝ) + 3 * Real.logb 2 ε'⁻¹ ≤ ((11 * k : ℕ) : ℝ) := by
    rw [hlog]
    have hk_real : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk1
    push_cast
    linarith
  obtain ⟨rows, hsurj, hPRG⟩ := lem_new_version_affine_PRG (S ∘ f) hε'_pos hε'_lt hℓ
  rw [h2ε'] at hPRG
  refine ⟨rows, hsurj, ?_⟩
  -- Step 3: Since `L` is surjective linear, `L(U_m) = U_r`, so `dist_bind_pair` gives an
  -- expectation.
  let L : BitString m → BitString r := LinearHash.hash rows
  have hLU : Um.map L = PMF.uniformOfFintype (BitString r) :=
    uniformOfFintype_map_addHom (linearHashAddHom rows) hsurj
  let J_L : PMF (BitString r × BitString m) := Um.map fun u ↦ (L u, u)
  have hJ_L_fst : J_L.map Prod.fst = PMF.uniformOfFintype (BitString r) := by
    simpa [J_L, PMF.map_comp, Function.comp_def] using hLU
  have havg_dist : ∑ b : BitString r, ((Um.map L) b).toReal *
      dist ((conditionalSnd J_L b).map (S ∘ f)) (Um.map (S ∘ f)) ≤ ε := by
    -- Swap coordinates in `hPRG` so `b = L u` is the first coordinate.
    have hswap := dist_map_le (Um.map fun u ↦ ((S ∘ f) u, L u))
      ((Um.map (S ∘ f)).bind fun z ↦ (PMF.uniformOfFintype (BitString r)).map (z, ·))
      (Prod.swap : BitString (k + 1) × BitString r → _)
    have hswap_lhs : (Um.map fun u ↦ ((S ∘ f) u, L u)).map Prod.swap =
        (Um.map L).bind fun b ↦ ((conditionalSnd J_L b).map (S ∘ f)).map (b, ·) := by
      have hb := bind_conditionalSnd J_L
      have h1 : (Um.map fun u ↦ ((S ∘ f) u, L u)).map Prod.swap =
          J_L.map fun p ↦ (p.1, (S ∘ f) p.2) := by
        simp [J_L, PMF.map_comp, Function.comp_def]
      conv_lhs => rw [h1, ← hb, PMF.map_bind, hJ_L_fst]
      rw [hLU]
      refine congrArg ((PMF.uniformOfFintype (BitString r)).bind ·) (funext fun b ↦ ?_)
      simp [PMF.map_comp, Function.comp_def]
    have hswap_rhs : ((Um.map (S ∘ f)).bind fun z ↦
          (PMF.uniformOfFintype (BitString r)).map (z, ·)).map Prod.swap =
        (Um.map L).bind fun b ↦ (Um.map (S ∘ f)).map (b, ·) := by
      rw [hLU, PMF.map_bind]
      have hinner (a : BitString (k + 1)) :
          ((PMF.uniformOfFintype (BitString r)).map (a, ·)).map Prod.swap =
            (PMF.uniformOfFintype (BitString r)).bind fun b ↦ PMF.pure (b, a) := by
        rw [PMF.map_comp]
        rfl
      simp_rw [hinner]
      rw [PMF.bind_comm]
      rfl
    have hbound := (hswap.trans hPRG)
    rw [hswap_lhs, hswap_rhs, dist_bind_pair] at hbound
    exact hbound
  -- Step 4: Markov's inequality on `Bad = {b | 2 ^ (-k) < dist ...}`.
  set δ : ℝ := (2 : ℝ) ^ (-(k : ℝ))
  have hδ_pos : 0 < δ := by positivity
  have hδ_sq : δ * δ = ε := by
    dsimp only [δ, ε]
    rw [← Real.rpow_add two_pos]
    congr 1
    ring
  let Bad : Set (BitString r) :=
    {b | δ < dist ((conditionalSnd J_L b).map (S ∘ f)) (Um.map (S ∘ f))}
  have hBad_le : ((Um.map L).toOuterMeasure Bad).toReal ≤ δ := by
    have hmul : δ * ((Um.map L).toOuterMeasure Bad).toReal ≤ ε := by
      rw [toOuterMeasure_apply_toReal, Finset.mul_sum]
      calc ∑ b : BitString r, δ * (if b ∈ Bad then ((Um.map L) b).toReal else 0)
          ≤ ∑ b : BitString r, ((Um.map L) b).toReal *
              dist ((conditionalSnd J_L b).map (S ∘ f)) (Um.map (S ∘ f)) := by
            refine Finset.sum_le_sum fun b _ ↦ ?_
            split_ifs with hb
            · rw [mul_comm]
              exact mul_le_mul_of_nonneg_left (le_of_lt hb) ENNReal.toReal_nonneg
            · rw [mul_zero]
              exact mul_nonneg ENNReal.toReal_nonneg dist_nonneg
        _ ≤ ε := havg_dist
    nlinarith [hδ_sq, hδ_pos]
  -- Step 5: Every `b ∉ Bad` has `H_∞((cond b).map f) ≥ k - 1`.
  let Good : Set (BitString r) := {b | (k : ℝ) - 1 ≤ minEntropy ((conditionalSnd J_L b).map f)}
  have hsub : Badᶜ ⊆ Good := by
    intro b hb
    have hdist_le : dist ((conditionalSnd J_L b).map (S ∘ f)) (Um.map (S ∘ f)) ≤ δ :=
      not_lt.mp hb
    have hSf_min : (k : ℝ) - 1 ≤ minEntropy ((conditionalSnd J_L b).map (S ∘ f)) := by
      rw [le_minEntropy_iff]
      intro z
      have h1 := sub_toReal_le_dist ((conditionalSnd J_L b).map (S ∘ f)) (Um.map (S ∘ f)) z
      have h2 : ((Um.map (S ∘ f)) z).toReal ≤ δ :=
        (le_minEntropy_iff (Um.map (S ∘ f))).mp hS z
      have h3 : ((conditionalSnd J_L b).map (S ∘ f) z).toReal ≤ δ + δ := by linarith
      refine h3.trans_eq ?_
      dsimp only [δ]
      rw [show -((k : ℝ) - 1) = -(k : ℝ) + 1 by ring, Real.rpow_add two_pos, Real.rpow_one]
      ring
    have hdp : minEntropy ((conditionalSnd J_L b).map (S ∘ f)) ≤
        minEntropy ((conditionalSnd J_L b).map f) := by
      rw [← PMF.map_comp]
      exact cl_data_processing_entropy _ S
    exact hSf_min.trans hdp
  have hcomp_le : ((Um.map L).toOuterMeasure Goodᶜ).toReal ≤
      ((Um.map L).toOuterMeasure Bad).toReal := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal]
    refine Finset.sum_le_sum fun b _ ↦ ?_
    by_cases hb : b ∈ Goodᶜ
    · rw [ite_eq_left hb, ite_eq_left (Set.compl_subset_comm.mp hsub hb)]
    · rw [ite_eq_right hb]
      split_ifs
      · exact ENNReal.toReal_nonneg
      · exact le_rfl
  have hsum : ((Um.map L).toOuterMeasure Good).toReal +
      ((Um.map L).toOuterMeasure Goodᶜ).toReal = 1 := by
    rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
    calc _ = ∑ b : BitString r, ((Um.map L) b).toReal :=
          Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ Good <;> simp [hb]
      _ = 1 := sum_toReal (Um.map L)
  linarith

/-! ### Affine restriction of polynomial maps and Theorem 4.1 (Input Reduction) -/

/-- Any fiber `{u : BitString m | L u = b}` of a surjective linear map
`L : BitString m → BitString (m - ℓ)` (with `ℓ ≤ m`) is parameterized by an affine bijection
`φ : BitString ℓ ≃ {u // L u = b}`. -/
private theorem exists_affine_fiber_equiv {m ℓ : ℕ} (hℓm : ℓ ≤ m)
    (rows : Fin (m - ℓ) → BitString m) (hsurj : Function.Surjective (LinearHash.hash rows))
    (b : BitString (m - ℓ)) :
    ∃ φ : BitString ℓ ≃ {u : BitString m // LinearHash.hash rows u = b},
      IsAffine (fun v : BitString ℓ ↦ (φ v).1) := by
  classical
  let L : BitString m →ₗ[Bool] BitString (m - ℓ) := linearHashLinearMap rows
  obtain ⟨u₀, hu₀⟩ := hsurj b
  have hL_range : LinearMap.range L = ⊤ := LinearMap.range_eq_top.mpr hsurj
  have hrank : Module.finrank Bool (LinearMap.ker L) = ℓ := by
    have hrn := finrank_range_add_finrank_ker_bool L
    rw [hL_range, finrank_top, Module.finrank_fin_fun, Fintype.card_fin] at hrn
    exact Nat.add_left_cancel (hrn.trans (Nat.sub_add_cancel hℓm).symm)
  let hker_equiv : BitString ℓ ≃ₗ[Bool] LinearMap.ker L :=
    linearEquivSubmoduleBool (LinearMap.ker L) hrank
  let φ : BitString ℓ ≃ {u : BitString m // LinearHash.hash rows u = b} :=
    { toFun := fun v ↦ ⟨u₀ + (hker_equiv v).1, by
        change L (u₀ + (hker_equiv v).1) = b
        rw [map_add, (hker_equiv v).2, add_zero]
        exact hu₀⟩
      invFun := fun u ↦ hker_equiv.symm ⟨u.1 + u₀, by
        change L (u.1 + u₀) = 0
        rw [map_add]
        have hu1 : L u.1 = b := u.2
        have hu2 : L u₀ = b := hu₀
        rw [hu1, hu2, BitString.add_self]⟩
      left_inv := fun v ↦ by
        apply hker_equiv.injective
        apply Subtype.ext
        simp only [LinearEquiv.apply_symm_apply]
        calc u₀ + (hker_equiv v).1 + u₀
            = (u₀ + u₀) + (hker_equiv v).1 := by abel
          _ = (hker_equiv v).1 := by rw [BitString.add_self, zero_add]
      right_inv := fun u ↦ by
        apply Subtype.ext
        simp only [LinearEquiv.apply_symm_apply]
        calc u₀ + (u.1 + u₀) = (u₀ + u₀) + u.1 := by abel
          _ = u.1 := by rw [BitString.add_self, zero_add] }
  refine ⟨φ, fun x y z ↦ ?_⟩
  change u₀ + (hker_equiv (x + y + z)).1 =
    (u₀ + (hker_equiv x).1) + (u₀ + (hker_equiv y).1) + (u₀ + (hker_equiv z).1)
  have hadd : (hker_equiv (x + y + z)).1 =
      (hker_equiv x).1 + (hker_equiv y).1 + (hker_equiv z).1 := by
    simp [map_add]
  rw [hadd]
  have hu0_self : u₀ + u₀ = 0 := BitString.add_self u₀
  calc u₀ + ((hker_equiv x).1 + (hker_equiv y).1 + (hker_equiv z).1)
      = (u₀ + u₀) + u₀ + (hker_equiv x).1 + (hker_equiv y).1 + (hker_equiv z).1 := by
          rw [hu0_self, zero_add]; abel
    _ = (u₀ + (hker_equiv x).1) + (u₀ + (hker_equiv y).1) + (u₀ + (hker_equiv z).1) := by abel

/-- Every affine map `g : BitString ℓ → BitString m` has each coordinate representable by a
degree-`≤ 1` multivariate polynomial over `ZMod 2`. -/
private theorem exists_linear_mvPoly_of_isAffine {ℓ m : ℕ} {g : BitString ℓ → BitString m}
    (hg : IsAffine g) :
    ∃ A : Fin m → MvPolynomial (Fin ℓ) (ZMod 2),
      (∀ j, (A j).totalDegree ≤ 1) ∧
      ∀ v : BitString ℓ,
        evalPolyMap A ((zmod2EquivBitString ℓ).symm v) = (zmod2EquivBitString m).symm (g v) := by
  classical
  let c₀ : Fin m → ZMod 2 := fun j ↦ bitEquiv.symm (g 0 j)
  let c : Fin m → Fin ℓ → ZMod 2 := fun j i ↦
    bitEquiv.symm (g (Pi.single i true) j) + c₀ j
  let A : Fin m → MvPolynomial (Fin ℓ) (ZMod 2) := fun j ↦
    MvPolynomial.C (c₀ j) + ∑ i : Fin ℓ, MvPolynomial.C (c j i) * MvPolynomial.X i
  refine ⟨A, fun j ↦ ?_, fun v ↦ ?_⟩
  · refine (MvPolynomial.totalDegree_add _ _).trans (max_le (by simp) ?_)
    have hsum_deg : ∀ s : Finset (Fin ℓ),
        (∑ i ∈ s, MvPolynomial.C (c j i) * MvPolynomial.X i).totalDegree ≤ 1 := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.sum_insert ha]
        refine (MvPolynomial.totalDegree_add _ _).trans (max_le ?_ ih)
        exact (MvPolynomial.totalDegree_mul _ _).trans (by
          simp only [MvPolynomial.totalDegree_C, zero_add]
          exact MvPolynomial.totalDegree_X_le a)
    exact hsum_deg Finset.univ
  · -- Verify evaluation matches `g` by `IsAffine.ext_single`.
    let g' : BitString ℓ → BitString m := fun u ↦
      zmod2EquivBitString m (evalPolyMap A ((zmod2EquivBitString ℓ).symm u))
    have hg'_aff : IsAffine g' := by
      intro x y z
      funext j
      simp only [g', zmod2EquivBitString_apply, Pi.add_apply, ← map_add]
      congr 1
      simp only [evalPolyMap_apply, A, map_add, MvPolynomial.eval_C, map_sum, map_mul,
        MvPolynomial.eval_X, zmod2EquivBitString_symm_apply, Pi.add_apply, map_add]
      have hchar : ∀ a : ZMod 2, a + a = 0 := fun a ↦ by fin_cases a <;> decide
      have h3c : c₀ j + c₀ j + c₀ j = c₀ j := by rw [hchar, zero_add]
      have hterm : ∀ i : Fin ℓ,
          c j i * (bitEquiv.symm (x i) + bitEquiv.symm (y i) + bitEquiv.symm (z i)) =
          c j i * bitEquiv.symm (x i) + c j i * bitEquiv.symm (y i) +
            c j i * bitEquiv.symm (z i) := fun i ↦ by ring
      simp_rw [hterm]
      rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
      calc c₀ j + (∑ i, c j i * bitEquiv.symm (x i) + ∑ i, c j i * bitEquiv.symm (y i) +
            ∑ i, c j i * bitEquiv.symm (z i))
          = (c₀ j + c₀ j + c₀ j) + (∑ i, c j i * bitEquiv.symm (x i) +
            ∑ i, c j i * bitEquiv.symm (y i) + ∑ i, c j i * bitEquiv.symm (z i)) := by rw [h3c]
        _ = (c₀ j + ∑ i, c j i * bitEquiv.symm (x i)) +
            (c₀ j + ∑ i, c j i * bitEquiv.symm (y i)) +
            (c₀ j + ∑ i, c j i * bitEquiv.symm (z i)) := by ring
    have hg'_eq : g' = g := by
      refine hg'_aff.ext_single hg ?_ ?_
      · funext j
        simp [g', evalPolyMap_apply, A, c₀]
      · intro i
        funext j
        simp only [g', zmod2EquivBitString_apply, evalPolyMap_apply, A]
        rw [map_add, MvPolynomial.eval_C, map_sum, Finset.sum_eq_single i]
        · rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, zmod2EquivBitString_symm_apply,
            Pi.single_eq_same, bitEquiv_symm_true, mul_one]
          have hchar : c₀ j + c₀ j = 0 := by generalize c₀ j = a; fin_cases a <;> decide
          have hadd : c₀ j + c j i = bitEquiv.symm (g (Pi.single i true) j) := by
            dsimp only [c]
            calc c₀ j + (bitEquiv.symm (g (Pi.single i true) j) + c₀ j)
                = (c₀ j + c₀ j) + bitEquiv.symm (g (Pi.single i true) j) := by ring
              _ = bitEquiv.symm (g (Pi.single i true) j) := by rw [hchar, zero_add]
          rw [hadd, bitEquiv.apply_symm_apply]
        · intro i' _ hi'
          rw [map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X, zmod2EquivBitString_symm_apply,
            Pi.single_eq_of_ne hi', Bool.zero_eq_false, bitEquiv_symm_false, mul_zero]
        · intro hi_abs; exact absurd (Finset.mem_univ i) hi_abs
    have h := congrArg (zmod2EquivBitString m).symm (congrFun hg'_eq v)
    simpa only [g', AddEquiv.symm_apply_apply] using h

/-- Composing a degree-`≤ d` polynomial map with an affine map preserves degree `≤ d`. -/
private theorem isBinaryPolySourceWithInputs_comp_affine {n d m ℓ : ℕ}
    {P : Fin n → MvPolynomial (Fin m) (ZMod 2)} (hdeg : ∀ i, (P i).totalDegree ≤ d)
    {φ : BitString ℓ → BitString m} (hφ : IsAffine φ) :
    IsBinaryPolySourceWithInputs d ℓ
      ((PMF.uniformOfFintype (BitString ℓ)).map fun v ↦
        zmod2EquivBitString n (evalPolyMap P ((zmod2EquivBitString m).symm (φ v)))) := by
  obtain ⟨A, hA_deg, hA_eval⟩ := exists_linear_mvPoly_of_isAffine hφ
  let Q : Fin n → MvPolynomial (Fin ℓ) (ZMod 2) := fun i ↦ MvPolynomial.aeval A (P i)
  refine ⟨Q, fun i ↦ (MvPolynomial.totalDegree_aeval_le hA_deg (P i)).trans (hdeg i), ?_⟩
  rw [PMF.map_comp]
  have hunif : PMF.uniformOfFintype (BitString ℓ) =
      (PMF.uniformOfFintype (Fin ℓ → ZMod 2)).map (zmod2EquivBitString ℓ).toEquiv := by
    rw [PMF.uniformOfFintype_map_equiv]
  rw [hunif, PMF.map_comp]
  congr 1
  funext u
  funext i
  simp only [Function.comp_apply, AddEquiv.symm_apply_apply, Q, evalPolyMap_apply]
  have haeval : MvPolynomial.eval u (MvPolynomial.aeval A (P i)) =
      MvPolynomial.eval (evalPolyMap A u) (P i) := by
    induction P i using MvPolynomial.induction_on with
    | C a => simp
    | add p q hp hq => simp [hp, hq]
    | mul_X p j hp => simp [hp, evalPolyMap_apply]
  rw [haeval]
  have hu := hA_eval (zmod2EquivBitString ℓ u)
  simp only [AddEquiv.symm_apply_apply] at hu
  rw [hu]
  rfl

/-- **Theorem 4.1 (Input reduction)** (`lem:new-input-reduction-lemma`,
`sections/constructions.tex:13-15`, proof `155-172`): every degree-`d` polynomial source `X ~ 𝔽₂ⁿ`
with min-entropy at least `k` is `2⁻ᵏ`-close to a convex combination of degree-`d` polynomial
sources with min-entropy at least `k - 1` and input length at most `11 k`. -/
theorem lem_new_input_reduction_lemma {n d k : ℕ} {X : PMF (BitString n)}
    (hX_poly : IsBinaryPolySource d X) (hX_min : (k : ℝ) ≤ minEntropy X) :
    ∃ Z : PMF (BitString n),
      IsConvexCombination (BinaryPolySourcesBounded n d (11 * k) ((k : ℝ) - 1)) Z ∧
      dist X Z ≤ (2 : ℝ) ^ (-(k : ℝ)) := by
  classical
  -- Edge case `k = 0`: `2 ^ 0 = 1`, and any constant polynomial source on `0` inputs works.
  rcases Nat.eq_zero_or_pos k with rfl | hk_pos
  · let Z : PMF (BitString n) := (PMF.uniformOfFintype (BitString 0)).map (fun _ ↦ 0)
    have hZ_poly : IsBinaryPolySourceWithInputs d 0 Z := by
      refine ⟨fun _ ↦ 0, fun _ ↦ by simp, ?_⟩
      ext v
      have hv : (Z.map (zmod2EquivBitString n).symm) v = (PMF.pure (0 : Fin n → ZMod 2)) v := by
        simp [Z, PMF.map_comp, Function.comp_def]
      have h0 : ((PMF.uniformOfFintype (Fin 0 → ZMod 2)).map
          (evalPolyMap (fun _ : Fin n ↦ (0 : MvPolynomial (Fin 0) (ZMod 2))))) v =
          (PMF.pure (0 : Fin n → ZMod 2)) v := by
        have hconst : evalPolyMap (fun _ : Fin n ↦ (0 : MvPolynomial (Fin 0) (ZMod 2))) =
            Function.const _ 0 := by funext _ _; simp [evalPolyMap_apply]
        rw [hconst, PMF.map_const]
      rw [hv, h0]
    have hZ_mem : Z ∈ BinaryPolySourcesBounded n d (11 * 0) ((0 : ℕ) - 1 : ℝ) := by
      refine ⟨⟨0, le_rfl, hZ_poly⟩, ?_⟩
      simp only [Nat.cast_zero, zero_sub]
      linarith [minEntropy_nonneg Z]
    refine ⟨Z, isConvexCombination_of_mem hZ_mem, ?_⟩
    simpa using dist_le_one X Z
  -- Main case `k ≥ 1`.
  obtain ⟨m, P, hdeg, hX_map⟩ := hX_poly
  let f : BitString m → BitString n := fun u ↦
    zmod2EquivBitString n (evalPolyMap P ((zmod2EquivBitString m).symm u))
  have hX_eq : X = (PMF.uniformOfFintype (BitString m)).map f := by
    have h1 : X = (X.map (zmod2EquivBitString n).symm).map (zmod2EquivBitString n) := by
      rw [PMF.map_comp]
      have : (zmod2EquivBitString n ∘ (zmod2EquivBitString n).symm) = id := by funext x; simp
      rw [this, PMF.map_id]
    have hunif : PMF.uniformOfFintype (Fin m → ZMod 2) =
        (PMF.uniformOfFintype (BitString m)).map (zmod2EquivBitString m).symm.toEquiv := by
      rw [PMF.uniformOfFintype_map_equiv]
    rw [h1, hX_map, hunif, PMF.map_comp, PMF.map_comp]
    rfl
  -- If `m ≤ 11 * k`, `X` already has at most `11 * k` inputs!
  by_cases hm : m ≤ 11 * k
  · have hX_mem : X ∈ BinaryPolySourcesBounded n d (11 * k) ((k : ℝ) - 1) :=
      ⟨⟨m, hm, ⟨P, hdeg, hX_map⟩⟩, by linarith⟩
    refine ⟨X, isConvexCombination_of_mem hX_mem, ?_⟩
    rw [dist_self]
    positivity
  -- Otherwise `11 * k < m`: apply Lemma 4.5 (affine white-box PEG).
  push Not at hm
  set Um := PMF.uniformOfFintype (BitString m)
  set r := m - 11 * k
  obtain ⟨rows, hsurj, hPEG⟩ := lem_new_version_affine_PEG hk_pos f (hX_eq ▸ hX_min)
  let L : BitString m → BitString r := LinearHash.hash rows
  let J_L : PMF (BitString r × BitString m) := Um.map fun u ↦ (L u, u)
  have hLU : Um.map L = PMF.uniformOfFintype (BitString r) :=
    uniformOfFintype_map_addHom (linearHashAddHom rows) hsurj
  have hJ_L_fst : J_L.map Prod.fst = PMF.uniformOfFintype (BitString r) := by
    simpa [J_L, PMF.map_comp, Function.comp_def] using hLU
  -- For each `b : BitString r`, `(conditionalSnd J_L b).map f` is a degree-`d` polynomial source
  -- on `11 * k` inputs.
  let Yb : BitString r → PMF (BitString n) := fun b ↦ (conditionalSnd J_L b).map f
  have hYb_poly (b : BitString r) : IsBinaryPolySourceWithInputs d (11 * k) (Yb b) := by
    obtain ⟨φ, hφ_aff⟩ := exists_affine_fiber_equiv hm.le rows hsurj b
    have hne : Nonempty {u : BitString m // L u = b} := ⟨φ 0⟩
    have hcond : conditionalSnd J_L b =
        (PMF.uniformOfFintype (BitString (11 * k))).map (fun v ↦ (φ v).1) := by
      rw [conditionalSnd_uniform_map (α := BitString m) L b]
      ext x
      simp only [PMF.map_apply, PMF.uniformOfFintype_apply]
      trans (∑' u : {a : BitString m // L a = b},
        if x = u.1 then (Fintype.card (BitString (11 * k)) : ℝ≥0∞)⁻¹ else 0)
      · refine tsum_congr fun u ↦ ?_
        split_ifs
        · congr 2
          convert (Fintype.card_congr φ).symm
        · rfl
      · exact (Equiv.tsum_eq φ fun u ↦
          if x = u.1 then (Fintype.card (BitString (11 * k)) : ℝ≥0∞)⁻¹ else 0).symm
    have hYb_eq : Yb b = (PMF.uniformOfFintype (BitString (11 * k))).map (fun v ↦ f (φ v).1) := by
      simp [Yb, hcond, PMF.map_comp, Function.comp_def]
    rw [hYb_eq]
    exact isBinaryPolySourceWithInputs_comp_affine hdeg hφ_aff
  -- `X` is the uniform mixture of `Yb b` over `b : BitString r`.
  have hX_bind : X = (PMF.uniformOfFintype (BitString r)).bind Yb := by
    have hb := bind_conditionalSnd J_L
    have hX_J : X = J_L.map (fun p ↦ f p.2) := by
      rw [hX_eq]
      simp [J_L, PMF.map_comp, Function.comp_def]
    rw [hX_J, ← hb, PMF.map_bind, hJ_L_fst]
    refine congrArg ((PMF.uniformOfFintype (BitString r)).bind ·) (funext fun b ↦ ?_)
    simp [Yb, PMF.map_comp, Function.comp_def]
  -- Filter `U_r` to the good event `G = {b | k - 1 ≤ minEntropy (Yb b)}`.
  let G : Set (BitString r) := {b | (k : ℝ) - 1 ≤ minEntropy (Yb b)}
  have hG_prob : 1 - (2 : ℝ) ^ (-(k : ℝ)) ≤
      ((PMF.uniformOfFintype (BitString r)).toOuterMeasure G).toReal := by
    rw [← hLU]
    exact hPEG
  have hG_ne : ∃ b ∈ G, b ∈ (PMF.uniformOfFintype (BitString r)).support := by
    by_contra hno
    push Not at hno
    have h0 : ((PMF.uniformOfFintype (BitString r)).toOuterMeasure G).toReal = 0 := by
      rw [toOuterMeasure_apply_toReal]
      refine Finset.sum_eq_zero fun b _ ↦ ?_
      split_ifs with hb
      · exfalso
        exact hno b hb (by simp)
      · rfl
    have hpow_le : (2 : ℝ) ^ (-(k : ℝ)) ≤ 1 / 2 := by
      have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_pos
      calc (2 : ℝ) ^ (-(k : ℝ)) ≤ (2 : ℝ) ^ (-1 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        _ = 1 / 2 := by norm_num
    linarith
  let μG : PMF (BitString r) := (PMF.uniformOfFintype (BitString r)).filter G hG_ne
  let Z : PMF (BitString n) := μG.bind Yb
  refine ⟨Z, ?_, ?_⟩
  · refine ⟨BitString r, inferInstance, μG, Yb, fun b hb ↦ ?_, rfl⟩
    have hbG : b ∈ G := (PMF.mem_support_filter_iff hG_ne).mp hb |>.1
    exact ⟨⟨11 * k, le_rfl, hYb_poly b⟩, hbG⟩
  · have hcompl : ((PMF.uniformOfFintype (BitString r)).toOuterMeasure Gᶜ).toReal ≤
        (2 : ℝ) ^ (-(k : ℝ)) := by
      have hsum : ((PMF.uniformOfFintype (BitString r)).toOuterMeasure G).toReal +
          ((PMF.uniformOfFintype (BitString r)).toOuterMeasure Gᶜ).toReal = 1 := by
        rw [toOuterMeasure_apply_toReal, toOuterMeasure_apply_toReal, ← Finset.sum_add_distrib]
        calc _ = ∑ b : BitString r, ((PMF.uniformOfFintype (BitString r)) b).toReal :=
              Finset.sum_congr rfl fun b _ ↦ by by_cases hb : b ∈ G <;> simp [hb]
          _ = 1 := sum_toReal (PMF.uniformOfFintype (BitString r))
      linarith
    rw [hX_bind]
    calc dist ((PMF.uniformOfFintype (BitString r)).bind Yb) (μG.bind Yb)
        ≤ dist (PMF.uniformOfFintype (BitString r)) μG := dist_bind_le _ _ Yb
      _ = ((PMF.uniformOfFintype (BitString r)).toOuterMeasure Gᶜ).toReal :=
          dist_filter (PMF.uniformOfFintype (BitString r)) G hG_ne
      _ ≤ (2 : ℝ) ^ (-(k : ℝ)) := hcompl

end Papers.arxiv_2309_11019
