module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xin Lyu, "Improved Pseudorandom Generators
   for $\mathsf{AC}^0$ Circuits", arXiv:2301.10102, https://arxiv.org/abs/2301.10102. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2301_10102.Defs
public import Papers.arxiv_2301_10102.CanonicalDT
public import CslibFrontier.Probability.SmallBias.Powering
public import CslibFrontier.Probability.KWiseIndependent.Polynomial
import CslibFrontier.Foundations.FieldTheory.Finite.Subfield
import Mathlib.Data.Nat.Log
import Mathlib.FieldTheory.Finite.GaloisField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Small-Bias Generators, `k`-Wise Independent Hashing, and Kelley `k`-Wise `p`-Bounded Subsets

Constructs and verifies the pseudorandom primitives used in Lyu's $\mathsf{AC}^0$ PRG:
1. Fourier $L_1$ fooling bounds for small-bias generators (`smallBias_real_fourier_l1_bound`,
   `smallBias_bool_fourier_l1_bound`).
2. Explicit AGHP small-bias generator (`aghpSmallBiasPRG`), reusing
   `Cslib.BitString.exists_isSmallBias_uniformOfFintype_map` from
   `CslibFrontier.Probability.SmallBias.Powering`.
3. Small-bias fooling of depth-`1` `AC0Formula` and depth-`t` `DecisionTree`
   (`aghpSmallBiasPRG_fools_ac0_depth1`, `aghpSmallBiasPRG_fools_dtDepth`).
4. Explicit Reed-Solomon `k`-wise independent hash families (`rsKWiseHash`, `rsKWiseBits`,
   `rsKWiseBitStringHash`, Lemma in §3.3 of the paper), reusing
   `Cslib.Probability.isKWiseIndependentHash_polynomialHash`.
5. Bucket extraction (`rsHashBucket_isKWisePBounded`) and Kelley's small-bias `s`-wise
   `(2 * 2^{-a})`-bounded subsets (`kelleySmallBiasSubset_isKWisePBounded`).
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Fourier `L_1` Fooling Bounds for Small-Bias Generators -/

/-- Fourier `L_1` fooling bound for arbitrary real-valued functions `g : Assignment n → ℝ`
under any `delta`-biased generator `G`. -/
theorem smallBias_real_fourier_l1_bound {s n : ℕ} {G : Assignment s → Assignment n}
    {delta : ℝ} (hG : IsSmallBias G delta) (g : Assignment n → ℝ) :
    |((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, g (G z)) - fourierCoeff g ∅| ≤
      delta *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          |fourierCoeff g S| := by
  have hexp :
      ((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, g (G z)) - fourierCoeff g ∅ =
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          fourierCoeff g S * ((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z)) := by
    have hinv : ∀ z : Assignment s,
        g (G z) = ∑ S : Finset (Fin n), fourierCoeff g S * walshChar S (G z) :=
      fun z => (Cslib.BitString.sum_fourierCoeff_mul_chi g (G z)).symm
    simp_rw [hinv]
    rw [Finset.sum_comm, Finset.mul_sum]
    have hterm : ∀ S : Finset (Fin n),
        (1 / (2 ^ s : ℝ)) * (∑ x : Assignment s, fourierCoeff g S * walshChar S (G x)) =
          fourierCoeff g S * ((1 / (2 ^ s : ℝ)) * ∑ x : Assignment s, walshChar S (G x)) := by
      intro S
      rw [← Finset.mul_sum]
      ring
    simp_rw [hterm]
    have hpart : (Finset.univ : Finset (Finset (Fin n))) =
        insert ∅ (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
        Finset.nonempty_iff_ne_empty, true_and, true_iff]
      exact Classical.em (S = ∅)
    have hemp : (1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar ∅ (G z) = 1 := by
      simp only [Cslib.BitString.chi_empty, Finset.sum_const, Finset.card_univ,
        Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one,
        Nat.cast_pow, Nat.cast_ofNat]
      have h2s : (2 ^ s : ℝ) ≠ 0 := by positivity
      field_simp [h2s]
    have hsum_split :
        (∑ S : Finset (Fin n),
            fourierCoeff g S * ((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z))) =
          fourierCoeff g ∅ +
            ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
              fourierCoeff g S * ((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z)) := by
      conv_lhs => rw [hpart]
      rw [Finset.sum_insert (by simp), hemp, mul_one]
    linarith
  rw [hexp, Finset.mul_sum]
  calc
    |∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
        fourierCoeff g S * ((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z))|
      ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          |fourierCoeff g S * ((1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          |fourierCoeff g S| * |(1 / (2 ^ s : ℝ)) * ∑ z : Assignment s, walshChar S (G z)| := by
        refine Finset.sum_congr rfl fun S _ => abs_mul _ _
    _ ≤ ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          delta * |fourierCoeff g S| := by
        refine Finset.sum_le_sum fun S hS => ?_
        have hne : S.Nonempty := (Finset.mem_filter.mp hS).2
        rw [mul_comm delta]
        exact mul_le_mul_of_nonneg_left (hG S hne) (abs_nonneg _)

/-- Boolean `{0, 1}` fooling error of a `delta`-biased generator is bounded by `(delta / 2)` times
the non-principal Fourier `L_1` norm of `boolToSign ∘ f`. -/
theorem smallBias_bool_fourier_l1_bound {s n : ℕ} {G : Assignment s → Assignment n}
    {delta : ℝ} (hG : IsSmallBias G delta) (f : BoolFunc n) :
    |prgBitExp G f - unifBitExp f| ≤
      (delta / 2) *
        ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          |fourierCoeff (boolToSign ∘ f) S| := by
  rw [abs_prgBitExp_sub_unifBitExp_eq_sign]
  have hreal := smallBias_real_fourier_l1_bound hG (boolToSign ∘ f)
  have hmul := mul_le_mul_of_nonneg_left hreal (by norm_num : (0 : ℝ) ≤ 1 / 2)
  dsimp only [Function.comp_apply] at hmul
  linarith

/-! ### AGHP Small-Bias Generator (Reusing `CslibFrontier.Probability.SmallBias.Powering`) -/

/-- Explicit Alon-Goldreich-Håstad-Peralta (AGHP) small-bias generator of seed length `2 * r`,
reusing `Cslib.BitString.exists_isSmallBias_uniformOfFintype_map`. -/
noncomputable def aghpSmallBiasPRG (r n : ℕ) : Assignment (2 * r) → Assignment n :=
  if hr : r ≠ 0 then
    Classical.choose (Cslib.BitString.exists_isSmallBias_uniformOfFintype_map n hr)
  else
    fun _ _ => false

/-- **AGHP Small-Bias Theorem**: `aghpSmallBiasPRG r n` has bias at most `n / 2 ^ r`
for every nonempty character `S ⊆ Fin n`. -/
theorem aghpSmallBiasPRG_isSmallBias (r n : ℕ) :
    IsSmallBias (aghpSmallBiasPRG r n) ((n : ℝ) / (2 ^ r : ℝ)) := by
  by_cases hr : r ≠ 0
  · rw [isSmallBias_iff_cslib]
    have hfn : aghpSmallBiasPRG r n =
        Classical.choose (Cslib.BitString.exists_isSmallBias_uniformOfFintype_map n hr) := by
      dsimp only [aghpSmallBiasPRG]
      split_ifs
      rfl
    rw [hfn]
    have hsb := Classical.choose_spec
      (Cslib.BitString.exists_isSmallBias_uniformOfFintype_map n hr)
    refine hsb.mono ?_
    exact div_le_div_of_nonneg_right (by exact_mod_cast Nat.sub_le n 1) (by positivity)
  · have hr0 : r = 0 := not_ne_iff.mp hr
    subst hr0
    intro S hS
    rcases hS with ⟨i₀, _⟩
    have hn1 : 1 ≤ n := Nat.pos_of_ne_zero fun h0 => by subst h0; exact i₀.elim0
    unfold aghpSmallBiasPRG
    simp only [hr, ↓reduceDIte]
    have h1 : walshChar S (fun _ : Fin n => false) = 1 := by
      rw [walshChar_eq_chi, Cslib.BitString.chi_eq_prod_signVal]
      exact Finset.prod_eq_one fun _ _ => Cslib.BitString.signVal_false
    rw [Finset.sum_congr rfl fun _ _ => h1, Finset.sum_const, Finset.card_univ,
      Fintype.card_fun, Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul]
    norm_num
    exact_mod_cast hn1

/-! ### Small-Bias Fooling of Depth-`1` `AC0Formula` and Depth-`t` `DecisionTree` -/

/-- Conjunction indicator `⋀_{i ∈ U} (x_i = target_i)` on a subset `U ⊆ Fin n`. -/
@[expose] def subcubeConj {n : ℕ} (U : Finset (Fin n)) (target : Assignment n) : BoolFunc n :=
  fun x => decide (∀ i ∈ U, x i = target i)

/-- Pointwise evaluation of `subcubeConj U target`. -/
theorem subcubeConj_eval {n : ℕ} (U : Finset (Fin n)) (target x : Assignment n) :
    subcubeConj U target x = decide (∀ i ∈ U, x i = target i) := rfl

/-- Exact Fourier coefficients of the `{0, 1}` indicator of `subcubeConj U target`. -/
theorem fourierCoeff_subcubeConj_ind {n : ℕ} (U : Finset (Fin n)) (target : Assignment n)
    (S : Finset (Fin n)) :
    fourierCoeff (fun x => if subcubeConj U target x then (1 : ℝ) else 0) S =
      if S ⊆ U then
        (1 / (2 ^ U.card : ℝ)) * ∏ i ∈ S, boolToSign (target i)
      else 0 := by
  have hexp : ∀ x : Assignment n,
      (if subcubeConj U target x then (1 : ℝ) else 0) =
        ∑ T : Finset (Fin n),
          (if T ⊆ U then (1 / (2 ^ U.card : ℝ)) * ∏ i ∈ T, boolToSign (target i) else 0) *
            walshChar T x := by
    intro x
    have hprod_ind :
        (if subcubeConj U target x then (1 : ℝ) else 0) =
          ∏ i ∈ U, ((1 + boolToSign (target i) * boolToSign (x i)) / 2) := by
      by_cases hall : ∀ i ∈ U, x i = target i
      · have htrue : subcubeConj U target x = true := decide_eq_true hall
        simp only [htrue, ↓reduceIte]
        symm
        refine Finset.prod_eq_one fun i hi => ?_
        rw [hall i hi, Cslib.BitString.signVal_mul_self]
        norm_num
      · have hfalse : subcubeConj U target x = false := decide_eq_false hall
        simp only [hfalse, Bool.false_eq_true, ↓reduceIte]
        push Not at hall
        rcases hall with ⟨i, hi, hne⟩
        symm
        refine Finset.prod_eq_zero hi ?_
        cases hx : x i <;> cases ht : target i
        · exact absurd (hx.trans ht.symm) hne
        · norm_num [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
        · norm_num [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
        · exact absurd (hx.trans ht.symm) hne
    rw [hprod_ind]
    have hfactor :
        (∏ i ∈ U, ((1 + boolToSign (target i) * boolToSign (x i)) / 2)) =
          (1 / (2 ^ U.card : ℝ)) * ∏ i ∈ U, (1 + boolToSign (target i) * boolToSign (x i)) := by
      have hdiv : ∀ i : Fin n,
          (1 + boolToSign (target i) * boolToSign (x i)) / 2 =
            (1 / 2 : ℝ) * (1 + boolToSign (target i) * boolToSign (x i)) := fun _ => by ring
      simp_rw [hdiv, Finset.prod_mul_distrib, Finset.prod_const, one_div_pow]
    rw [hfactor, Finset.prod_one_add, Finset.mul_sum]
    simp_rw [ite_mul, zero_mul, ← Finset.sum_filter]
    have hpow : Finset.univ.filter (fun T : Finset (Fin n) => T ⊆ U) = U.powerset := by
      ext T; simp
    rw [hpow]
    refine Finset.sum_congr rfl fun T _ => ?_
    rw [walshChar_eq_chi, Cslib.BitString.chi_eq_prod_signVal, Finset.prod_mul_distrib]
    ring
  rw [show (fun x => if subcubeConj U target x then (1 : ℝ) else 0) = _ from funext hexp]
  exact Cslib.BitString.fourierCoeff_sum_mul_chi _ S

/-- Non-principal Fourier `L_1` norm of the `{0, 1}` indicator of `subcubeConj` is at most `1`. -/
theorem subcubeConj_ind_nonempty_fourier_l1_le_one {n : ℕ} (U : Finset (Fin n))
    (target : Assignment n) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      |fourierCoeff (fun x => if subcubeConj U target x then (1 : ℝ) else 0) S|) ≤ 1 := by
  simp_rw [fourierCoeff_subcubeConj_ind]
  have hprod_abs : ∀ S : Finset (Fin n), |∏ i ∈ S, boolToSign (target i)| = 1 := by
    intro S
    rw [Finset.abs_prod]
    refine Finset.prod_eq_one fun i _ => Cslib.BitString.abs_signVal _
  have hterm : ∀ S : Finset (Fin n),
      |if S ⊆ U then (1 / (2 ^ U.card : ℝ)) * ∏ i ∈ S, boolToSign (target i) else 0| =
        if S ⊆ U then (1 / (2 ^ U.card : ℝ)) else 0 := by
    intro S
    split_ifs
    · rw [abs_mul, hprod_abs, mul_one, abs_of_nonneg (by positivity)]
    · simp
  simp_rw [hterm]
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hsub : (Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty)).filter (· ⊆ U) ⊆
      U.powerset.erase ∅ := by
    intro S hS
    rcases Finset.mem_filter.mp hS with ⟨hne, hSU⟩
    exact Finset.mem_erase.mpr ⟨(Finset.mem_filter.mp hne).2.ne_empty, Finset.mem_powerset.mpr hSU⟩
  have hcard_le :
      ((Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty)).filter (· ⊆ U)).card ≤
        2 ^ U.card - 1 := by
    calc
      _ ≤ (U.powerset.erase ∅).card := Finset.card_le_card hsub
      _ = 2 ^ U.card - 1 := by
        rw [Finset.card_erase_of_mem (Finset.empty_mem_powerset U), Finset.card_powerset]
  have h2U : (0 : ℝ) < (2 ^ U.card : ℝ) := by positivity
  rw [mul_one_div, div_le_one h2U]
  have h1 :
      (((Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty)).filter (· ⊆ U)).card : ℝ) ≤
        ((2 ^ U.card - 1 : ℕ) : ℝ) := by exact_mod_cast hcard_le
  have h2 : ((2 ^ U.card - 1 : ℕ) : ℝ) ≤ (2 ^ U.card : ℝ) := by
    exact_mod_cast Nat.sub_le (2 ^ U.card) 1
  exact le_trans h1 h2

/-- Non-principal Fourier `L_1` norm of `boolToSign ∘ subcubeConj U target` is at most `2`. -/
theorem subcubeConj_sign_nonempty_fourier_l1_le_two {n : ℕ} (U : Finset (Fin n))
    (target : Assignment n) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      |fourierCoeff (boolToSign ∘ subcubeConj U target) S|) ≤ 2 := by
  have hcoeff : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      |fourierCoeff (boolToSign ∘ subcubeConj U target) S| =
        2 * |fourierCoeff (fun x => if subcubeConj U target x then (1 : ℝ) else 0) S| := by
    intro S hS
    have hne : S ≠ ∅ := (Finset.mem_filter.mp hS).2.ne_empty
    have hrel : (boolToSign ∘ subcubeConj U target) =
        fun x => (1 : ℝ) - 2 * (if subcubeConj U target x then (1 : ℝ) else 0) := by
      funext x
      dsimp only [Function.comp_apply]
      cases subcubeConj U target x <;>
        norm_num [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false]
    rw [hrel, fourierCoeff_eq_cslib, fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_sub,
      Cslib.BitString.fourierCoeff_const]
    simp only [hne, ↓reduceIte, zero_sub, Cslib.BitString.fourierCoeff_const_mul, abs_neg, abs_mul,
      show |(2 : ℝ)| = 2 by norm_num]
  rw [Finset.sum_congr rfl hcoeff, ← Finset.mul_sum]
  linarith [subcubeConj_ind_nonempty_fourier_l1_le_one U target]

/-- Extract non-constant literals from a list of `AC0Base n` leaves. -/
@[expose] def baseListToTerm {n : ℕ} (bs : List (AC0Base n)) : Term n :=
  bs.filterMap fun b =>
    match b with
    | .const _ => none
    | .lit l => some l

/-- Every depth-`1` `AC0Formula n 1` is either constant, a `subcubeConj`, or its negation. -/
theorem ac0Formula_depth1_decomp {n : ℕ} (F : AC0Formula n 1) :
    (∃ b : Bool, F.eval = fun _ => b) ∨
    (∃ (U : Finset (Fin n)) (target : Assignment n),
      F.eval = subcubeConj U target ∨ F.eval = fun x => !(subcubeConj U target x)) := by
  have heval_baseList : ∀ (bs : List (AC0Base n)) (x : Assignment n),
      AC0Base.const false ∉ bs →
      bs.all (fun c => c.eval x) = Cslib.Logic.PL.Term.eval x (baseListToTerm bs) := by
    intro bs x
    induction bs with
    | nil => intro _; rfl
    | cons b tl ih =>
      intro hnf
      have hb_ne : b ≠ AC0Base.const false := fun h => hnf (h ▸ List.mem_cons_self)
      have htl_nf : AC0Base.const false ∉ tl := fun hm => hnf (List.mem_cons_of_mem b hm)
      cases b with
      | const c =>
        cases c
        · exact absurd rfl hb_ne
        · change (true && tl.all fun c => c.eval x) =
            Cslib.Logic.PL.Term.eval x (baseListToTerm tl)
          rw [Bool.true_and]
          exact ih htl_nf
      | lit l =>
        change (Cslib.Logic.PL.Literal.eval x l && tl.all fun c => c.eval x) =
          (Cslib.Logic.PL.Literal.eval x l && Cslib.Logic.PL.Term.eval x (baseListToTerm tl))
        rw [ih htl_nf]
  have hconj_list : ∀ bs : List (AC0Base n),
      (∃ b : Bool, (fun x : Assignment n => bs.all (fun c => c.eval x)) = fun _ => b) ∨
      (∃ (U : Finset (Fin n)) (target : Assignment n),
        (fun x : Assignment n => bs.all (fun c => c.eval x)) = subcubeConj U target) := by
    intro bs
    by_cases hcf : AC0Base.const false ∈ bs
    · refine Or.inl ⟨false, funext fun x => ?_⟩
      rw [Bool.eq_false_iff]
      intro hall
      exact Bool.noConfusion (List.all_eq_true.mp hall _ hcf)
    · let lits : Term n := baseListToTerm bs
      by_cases hcons : termConsistent lits = true
      · let dlits := dedupTermVars lits
        have hnodup := dedupTermVars_nodup lits
        let U : Finset (Fin n) := (dlits.map litVar).toFinset
        let target : Assignment n := termSatAssign dlits
        refine Or.inr ⟨U, target, funext fun x => ?_⟩
        rw [heval_baseList bs x hcf, ← eval_dedupTermVars_of_consistent hcons x]
        by_cases hxU : ∀ i ∈ U, x i = target i
        · rw [subcubeConj, decide_eq_true hxU, Cslib.Logic.PL.Term.eval_eq_true_iff]
          intro l hl
          have hlU : l.1 ∈ U := List.mem_toFinset.mpr (List.mem_map_of_mem hl)
          exact (hxU l.1 hlU).trans (termSatAssign_eq_of_nodup hnodup hl)
        · rw [subcubeConj, decide_eq_false hxU, Bool.eq_false_iff]
          intro hall
          rw [Cslib.Logic.PL.Term.eval_eq_true_iff] at hall
          apply hxU
          intro i hiU
          rcases List.mem_map.mp (List.mem_toFinset.mp hiU) with ⟨l, hl, rfl⟩
          exact (hall l hl).trans (termSatAssign_eq_of_nodup hnodup hl).symm
      · have hcf_t : termConsistent lits = false := by
          cases h : termConsistent lits <;> simp_all
        refine Or.inl ⟨false, funext fun x => ?_⟩
        rw [heval_baseList bs x hcf, eval_false_of_not_termConsistent hcf_t x]
  cases F with
  | base b =>
    cases b with
    | const c => exact Or.inl ⟨c, rfl⟩
    | lit l =>
      refine Or.inr ⟨{l.1}, fun _ => l.2, Or.inl (funext fun x => ?_)⟩
      simp only [AC0Formula.eval_base, AC0Base.eval_lit, Cslib.Logic.PL.Literal.eval, subcubeConj,
        Finset.mem_singleton, forall_eq]
      cases l.2 <;> cases x l.1 <;> rfl
  | bigAnd cs =>
    rcases hconj_list cs with ⟨b, hb⟩ | ⟨U, target, hU⟩
    · exact Or.inl ⟨b, hb⟩
    · exact Or.inr ⟨U, target, Or.inl hU⟩
  | bigOr cs =>
    have hdm_or : ∀ x : Assignment n,
        AC0Formula.eval (d := 1) (AC0Layer.bigOr cs) x =
          !((cs.map negAC0Base).all (fun c => c.eval x)) := by
      intro x
      have he := eval_negAC0Formula (d := 1) (AC0Layer.bigOr cs) x
      change (cs.map negAC0Base).all (fun c => c.eval x) =
        !(AC0Formula.eval (d := 1) (AC0Layer.bigOr cs) x) at he
      rw [he, Bool.not_not]
    rcases hconj_list (cs.map negAC0Base) with ⟨b, hb⟩ | ⟨U, target, hU⟩
    · refine Or.inl ⟨!b, funext fun x => ?_⟩
      rw [hdm_or x, congrFun hb x]
    · refine Or.inr ⟨U, target, Or.inr (funext fun x => ?_)⟩
      rw [hdm_or x, congrFun hU x]

/-- Non-principal Fourier `L_1` norm of any depth-`1` `AC0Formula n 1` is at most `2`. -/
theorem ac0Formula_depth1_nonempty_fourier_l1_le_two {n : ℕ} (F : AC0Formula n 1) :
    (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
      |fourierCoeff (boolToSign ∘ F.eval) S|) ≤ 2 := by
  rcases ac0Formula_depth1_decomp F with ⟨b, hb⟩ | ⟨U, target, hU | hU⟩
  · rw [hb]
    have hz : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
        |fourierCoeff (boolToSign ∘ fun _ : Assignment n => b) S| = 0 := by
      intro S hS
      have hne : S ≠ ∅ := (Finset.mem_filter.mp hS).2.ne_empty
      change |Cslib.BitString.fourierCoeff (fun _ : Assignment n => boolToSign b) S| = 0
      simp [Cslib.BitString.fourierCoeff_const, hne]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero]
    norm_num
  · rw [hU]
    exact subcubeConj_sign_nonempty_fourier_l1_le_two U target
  · rw [hU]
    have hneg : ∀ S : Finset (Fin n),
        |fourierCoeff (boolToSign ∘ fun x => !(subcubeConj U target x)) S| =
          |fourierCoeff (boolToSign ∘ subcubeConj U target) S| := by
      intro S
      have hfn : (boolToSign ∘ fun x => !(subcubeConj U target x)) =
          fun x => (-1 : ℝ) * (boolToSign ∘ subcubeConj U target) x := by
        funext x
        simp [Cslib.BitString.signVal_not]
      rw [hfn, fourierCoeff_eq_cslib, fourierCoeff_eq_cslib,
        Cslib.BitString.fourierCoeff_const_mul, abs_mul]
      norm_num
    simp_rw [hneg]
    exact subcubeConj_sign_nonempty_fourier_l1_le_two U target

/-- Explicit AGHP small-bias fooling of all depth-`1` `AC0Formula n 1` with seed `2 * r`. -/
theorem aghpSmallBiasPRG_fools_ac0_depth1 {r n : ℕ} {eps : ℝ}
    (hr : (n : ℝ) ≤ eps * (2 ^ r : ℝ)) :
    EpsFools (aghpSmallBiasPRG r n)
      {f : BoolFunc n | ∃ F : AC0Formula n 1, F.eval = f} eps := by
  rintro f ⟨F, rfl⟩
  have hsb := smallBias_bool_fourier_l1_bound (aghpSmallBiasPRG_isSmallBias r n) F.eval
  have hl1 := ac0Formula_depth1_nonempty_fourier_l1_le_two F
  have h2r : (0 : ℝ) < (2 ^ r : ℝ) := by positivity
  have hdelta_le : (n : ℝ) / (2 ^ r : ℝ) ≤ eps := (div_le_iff₀ h2r).mpr hr
  calc
    |prgBitExp (aghpSmallBiasPRG r n) F.eval - unifBitExp F.eval|
      ≤ ((n : ℝ) / (2 ^ r : ℝ) / 2) *
          ∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
            |fourierCoeff (boolToSign ∘ F.eval) S| := hsb
    _ ≤ ((n : ℝ) / (2 ^ r : ℝ) / 2) * 2 :=
        mul_le_mul_of_nonneg_left hl1 (by positivity)
    _ = (n : ℝ) / (2 ^ r : ℝ) := by ring
    _ ≤ eps := hdelta_le

/-- Total Fourier `L_1` norm of any `DecisionTree n` is at most `2 ^ T.depth`. -/
theorem dt_total_fourier_l1_le_two_pow {n : ℕ} (T : DecisionTree n) :
    (∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ T.eval) S|) ≤ (2 : ℝ) ^ T.depth := by
  induction T with
  | leaf b =>
    simp only [Cslib.DecisionTree.depth_leaf, pow_zero]
    have hpart : (Finset.univ : Finset (Finset (Fin n))) =
        insert ∅ (Finset.univ.filter fun S : Finset (Fin n) => S.Nonempty) := by
      ext S
      simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_filter,
        Finset.nonempty_iff_ne_empty, true_and, true_iff]
      exact Classical.em (S = ∅)
    rw [hpart, Finset.sum_insert (by simp)]
    have hz : ∀ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
        |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.leaf b : DecisionTree n).eval) S| = 0 := by
      intro S hS
      have hne : S ≠ ∅ := (Finset.mem_filter.mp hS).2.ne_empty
      change |Cslib.BitString.fourierCoeff (fun _ : Assignment n => boolToSign b) S| = 0
      simp [Cslib.BitString.fourierCoeff_const, hne]
    rw [Finset.sum_congr rfl hz, Finset.sum_const_zero, add_zero]
    change |Cslib.BitString.fourierCoeff (fun _ : Assignment n => boolToSign b) ∅| ≤ 1
    simp [Cslib.BitString.abs_signVal]
  | node i lo hi ihlo ihhi =>
    have hexp : ∀ S : Finset (Fin n),
        fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo hi).eval) S =
          (1 / 2 : ℝ) * (fourierCoeff (boolToSign ∘ lo.eval) S +
            fourierCoeff (boolToSign ∘ hi.eval) S +
            fourierCoeff (boolToSign ∘ lo.eval) (symmDiff ({i} : Finset (Fin n)) S) -
            fourierCoeff (boolToSign ∘ hi.eval) (symmDiff ({i} : Finset (Fin n)) S)) := by
      intro S
      have hpt : ∀ x : Assignment n,
          (boolToSign ((Cslib.DecisionTree.node i lo hi).eval x)) * walshChar S x =
            (1 / 2 : ℝ) * (boolToSign (lo.eval x) * walshChar S x +
              boolToSign (hi.eval x) * walshChar S x +
              boolToSign (lo.eval x) * walshChar (symmDiff ({i} : Finset (Fin n)) S) x -
              boolToSign (hi.eval x) * walshChar (symmDiff ({i} : Finset (Fin n)) S) x) := by
        intro x
        simp_rw [walshChar_eq_chi]
        rw [← Cslib.BitString.chi_mul_chi ({i} : Finset (Fin n)) S x,
          Cslib.BitString.chi_singleton]
        simp only [Cslib.DecisionTree.eval_node]
        cases x i <;> simp [Cslib.BitString.signVal_true, Cslib.BitString.signVal_false] <;> ring
      simp only [Cslib.BitString.fourierCoeff_eq_sum, Function.comp_apply]
      change (∑ x : Assignment n,
          boolToSign ((Cslib.DecisionTree.node i lo hi).eval x) * walshChar S x) / _ = _
      simp_rw [hpt, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib]
      ring
    let sdEquiv : Finset (Fin n) ≃ Finset (Fin n) :=
      { toFun := fun S => symmDiff ({i} : Finset (Fin n)) S
        invFun := fun S => symmDiff ({i} : Finset (Fin n)) S
        left_inv := fun S => by dsimp only; rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff]
        right_inv := fun S => by dsimp only; rw [← symmDiff_assoc, symmDiff_self, bot_symmDiff] }
    have hbij_lo :
        (∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ lo.eval) (sdEquiv S)|) =
          ∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ lo.eval) S| :=
      Equiv.sum_comp sdEquiv (fun S => |fourierCoeff (boolToSign ∘ lo.eval) S|)
    have hbij_hi :
        (∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ hi.eval) (sdEquiv S)|) =
          ∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ hi.eval) S| :=
      Equiv.sum_comp sdEquiv (fun S => |fourierCoeff (boolToSign ∘ hi.eval) S|)
    have hpt_abs : ∀ S : Finset (Fin n),
        |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo hi).eval) S| ≤
          (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo.eval) S| +
          (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi.eval) S| +
          (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo.eval) (sdEquiv S)| +
          (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi.eval) (sdEquiv S)| := by
      intro S
      rw [hexp S]
      set a := fourierCoeff (boolToSign ∘ lo.eval) S
      set b := fourierCoeff (boolToSign ∘ hi.eval) S
      set c := fourierCoeff (boolToSign ∘ lo.eval) (sdEquiv S)
      set d := fourierCoeff (boolToSign ∘ hi.eval) (sdEquiv S)
      have hsub_eq : a + b + c - d = (a + b) + (c - d) := by ring
      change |(1 / 2 : ℝ) * (a + b + c - d)| ≤ _
      rw [hsub_eq, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 2)]
      have h1 := abs_add_le (a + b) (c - d)
      have h2 := abs_add_le a b
      have h3 := abs_sub c d
      linarith
    have hlo_le : (2 : ℝ) ^ lo.depth ≤ (2 : ℝ) ^ max lo.depth hi.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_left _ _)
    have hhi_le : (2 : ℝ) ^ hi.depth ≤ (2 : ℝ) ^ max lo.depth hi.depth :=
      pow_le_pow_right₀ (by norm_num) (le_max_right _ _)
    simp only [Cslib.DecisionTree.depth_node, pow_succ]
    calc
      (∑ S : Finset (Fin n),
          |fourierCoeff (boolToSign ∘ (Cslib.DecisionTree.node i lo hi).eval) S|)
        ≤ ∑ S : Finset (Fin n),
            ((1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo.eval) S| +
             (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi.eval) S| +
             (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ lo.eval) (sdEquiv S)| +
             (1 / 2 : ℝ) * |fourierCoeff (boolToSign ∘ hi.eval) (sdEquiv S)|) :=
          Finset.sum_le_sum fun S _ => hpt_abs S
      _ = (∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ lo.eval) S|) +
            (∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ hi.eval) S|) := by
          simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum, hbij_lo, hbij_hi]
          ring
      _ ≤ (2 : ℝ) ^ lo.depth + (2 : ℝ) ^ hi.depth := add_le_add ihlo ihhi
      _ ≤ (2 : ℝ) ^ max lo.depth hi.depth * 2 := by linarith

/-- Explicit AGHP small-bias fooling of all functions of `dtDepth f ≤ t`. -/
theorem aghpSmallBiasPRG_fools_dtDepth {r n t : ℕ} {eps : ℝ}
    (hr : (n : ℝ) * (2 ^ t : ℝ) ≤ 2 * eps * (2 ^ r : ℝ)) :
    EpsFools (aghpSmallBiasPRG r n) {f : BoolFunc n | dtDepth f ≤ t} eps := by
  intro f hf
  obtain ⟨T, hT, hdepth⟩ := Cslib.DecisionTree.complexity_le_iff.mp hf
  rw [Cslib.DecisionTree.computes_iff] at hT
  rw [← hT]
  have hsb := smallBias_bool_fourier_l1_bound (aghpSmallBiasPRG_isSmallBias r n) T.eval
  have hl1 :
      (∑ S ∈ Finset.univ.filter (fun S : Finset (Fin n) => S.Nonempty),
          |fourierCoeff (boolToSign ∘ T.eval) S|) ≤ (2 : ℝ) ^ t := by
    calc
      _ ≤ ∑ S : Finset (Fin n), |fourierCoeff (boolToSign ∘ T.eval) S| :=
          Finset.sum_le_univ_sum_of_nonneg fun _ => abs_nonneg _
      _ ≤ (2 : ℝ) ^ T.depth := dt_total_fourier_l1_le_two_pow T
      _ ≤ (2 : ℝ) ^ t := pow_le_pow_right₀ (by norm_num) hdepth
  calc
    |prgBitExp (aghpSmallBiasPRG r n) T.eval - unifBitExp T.eval|
      ≤ ((n : ℝ) / (2 ^ r : ℝ) / 2) * (2 : ℝ) ^ t :=
        le_trans hsb (mul_le_mul_of_nonneg_left hl1 (by positivity))
    _ = ((n : ℝ) * (2 ^ t : ℝ)) / (2 * (2 ^ r : ℝ)) := by ring
    _ ≤ eps := by rw [div_le_iff₀ (by positivity)]; linarith

/-! ### Reed-Solomon `k`-Wise Independent Hashing (Reusing `CslibFrontier`) & Kelley Subsets -/

/-- Field extension dimension `r ≥ 1` for Reed-Solomon `k`-wise hashing of `n` inputs into
`Fin (2 ^ b)`. -/
@[expose] def rsFieldDim (b n : ℕ) : ℕ :=
  max 1 (max b (Nat.clog 2 (n + 1)))

/-- Key inequalities for `rsFieldDim b n`. -/
theorem rsFieldDim_spec (b n : ℕ) :
    1 ≤ rsFieldDim b n ∧ b ≤ rsFieldDim b n ∧ n ≤ 2 ^ rsFieldDim b n := by
  unfold rsFieldDim
  have h1 : 1 ≤ max 1 (max b (Nat.clog 2 (n + 1))) := le_max_left _ _
  have hb : b ≤ max 1 (max b (Nat.clog 2 (n + 1))) :=
    le_trans (le_max_left _ _) (le_max_right _ _)
  have hc : Nat.clog 2 (n + 1) ≤ max 1 (max b (Nat.clog 2 (n + 1))) :=
    le_trans (le_max_right _ _) (le_max_right _ _)
  have hpow : n + 1 ≤ 2 ^ Nat.clog 2 (n + 1) := Nat.le_pow_clog (by decide : 1 < 2) (n + 1)
  have hpow2 : 2 ^ Nat.clog 2 (n + 1) ≤ 2 ^ max 1 (max b (Nat.clog 2 (n + 1))) :=
    Nat.pow_le_pow_right (by decide) hc
  exact ⟨h1, hb, by omega⟩

/-- Upper bound `rsFieldDim b n ≤ Nat.clog 2 (max n (2 ^ b) + 2) + 1`. -/
theorem rsFieldDim_le (b n : ℕ) :
    rsFieldDim b n ≤ Nat.clog 2 (max n (2 ^ b) + 2) + 1 := by
  unfold rsFieldDim
  have hb_le : b ≤ Nat.clog 2 (max n (2 ^ b) + 2) := by
    have hpow_le : 2 ^ b ≤ 2 ^ Nat.clog 2 (max n (2 ^ b) + 2) := by
      calc
        2 ^ b ≤ max n (2 ^ b) := le_max_right n (2 ^ b)
        _ ≤ max n (2 ^ b) + 2 := Nat.le_add_right _ 2
        _ ≤ 2 ^ Nat.clog 2 (max n (2 ^ b) + 2) := Nat.le_pow_clog (by decide : 1 < 2) _
    exact (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hpow_le
  have hc_le : Nat.clog 2 (n + 1) ≤ Nat.clog 2 (max n (2 ^ b) + 2) :=
    Nat.clog_mono_right 2 (by have := le_max_left n (2 ^ b); omega)
  omega

/-- Chosen additive bijection `GaloisField 2 r ≃+ Assignment r` for `1 ≤ r`. -/
private noncomputable def gf2AddEquivBits (r : ℕ) (hr : 1 ≤ r) :
    GaloisField 2 r ≃+ Assignment r := by
  classical
  let : Fintype (GaloisField 2 r) := Fintype.ofFinite (GaloisField 2 r)
  have hcard : Fintype.card (GaloisField 2 r) = 2 ^ r := by
    rw [Fintype.card_eq_nat_card, GaloisField.card 2 r (by omega)]
  exact Classical.choice (Cslib.nonempty_addEquiv_bitString hcard)

/-- Truncating prefix projection `Assignment r →+ Assignment b` for `b ≤ r`. -/
private def truncateBitsHom {b r : ℕ} (hbr : b ≤ r) : Assignment r →+ Assignment b where
  toFun v u := v ⟨u.val, lt_of_lt_of_le u.isLt hbr⟩
  map_zero' := rfl
  map_add' _ _ := rfl

private theorem truncateBitsHom_surjective {b r : ℕ} (hbr : b ≤ r) :
    Function.Surjective (truncateBitsHom hbr) := by
  intro w
  refine ⟨fun idx => if h : idx.val < b then w ⟨idx.val, h⟩ else false, ?_⟩
  funext u
  simp [truncateBitsHom, u.isLt]

/-- Explicit Reed-Solomon `k`-wise independent hash
`Assignment (k * rsFieldDim b n) → Fin n → Fin (2 ^ b)`, built directly on
`Cslib.Probability.polynomialHash`. -/
noncomputable def rsKWiseHash (b k n : ℕ) :
    Assignment (k * rsFieldDim b n) → Fin n → Fin (2 ^ b) :=
  let r := rsFieldDim b n
  let hr := (rsFieldDim_spec b n).1
  let hbr := (rsFieldDim_spec b n).2.1
  let hnr := (rsFieldDim_spec b n).2.2
  let bits := gf2AddEquivBits r hr
  fun z i =>
    let coeffs : Fin k → GaloisField 2 r := fun j => bits.symm (splitBlocksSeed k r z j)
    let x_i : GaloisField 2 r :=
      bits.symm (finTwoPowEquivAssign r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩)
    let evalVal : GaloisField 2 r := Cslib.Probability.polynomialHash coeffs x_i
    (finTwoPowEquivAssign b).symm (truncateBitsHom hbr (bits evalVal))

/-- **Reed-Solomon Exact `k`-Wise Independence Theorem** (in `Cslib.Probability` form). -/
theorem rsKWiseHash_isKWiseIndependentHash (b k n : ℕ) :
    Cslib.Probability.IsKWiseIndependentHash k (rsKWiseHash b k n) := by
  classical
  let r := rsFieldDim b n
  let hr := (rsFieldDim_spec b n).1
  let hbr := (rsFieldDim_spec b n).2.1
  let hnr := (rsFieldDim_spec b n).2.2
  let K := GaloisField 2 r
  let : Fintype K := Fintype.ofFinite K
  let bits := gf2AddEquivBits r hr
  have hpoly : Cslib.Probability.IsKWiseIndependentHash k
      (Cslib.Probability.polynomialHash : (Fin k → K) → K → K) :=
    Cslib.Probability.isKWiseIndependentHash_polynomialHash k
  let proj : K →+ Assignment b := (truncateBitsHom hbr).comp bits.toAddMonoidHom
  have hproj_surj : Function.Surjective proj :=
    (truncateBitsHom_surjective hbr).comp bits.surjective
  have h1 := hpoly.comp_surjective_addMonoidHom proj hproj_surj
  let pt : Fin n → K := fun i =>
    bits.symm (finTwoPowEquivAssign r ⟨i.val, Nat.lt_of_lt_of_le i.isLt hnr⟩)
  have hpt_inj : Function.Injective pt := fun i₁ i₂ heq =>
    Fin.ext (Fin.mk.inj ((finTwoPowEquivAssign r).injective (bits.symm.injective heq)))
  have h2 := h1.comp hpt_inj
  let seedEq : Assignment (k * r) ≃ (Fin k → K) :=
    (splitBlocksSeed k r).trans (Equiv.piCongrRight fun _ => bits.toEquiv.symm)
  have h3 := h2.comp_seedEquiv seedEq
  exact h3.map_equiv (finTwoPowEquivAssign b).symm

/-- **Reed-Solomon Exact `k`-Wise Independence Theorem**:
`rsKWiseHash b k n` is an explicit `k`-wise independent hash family from `Fin n` to `Fin (2 ^ b)`
with binary seed length `k * rsFieldDim b n = O(k * log(max n (2^b) + 2))`. -/
theorem rsKWiseHash_isKWiseIndependent (b k n : ℕ) :
    IsKWiseIndependent k (rsKWiseHash b k n) :=
  isKWiseIndependent_of_cslib (rsKWiseHash_isKWiseIndependentHash b k n)

/-- Explicit `k`-wise independent hash family `BitString n → BitString m` with seed length
`k * max 1 (max n m) ≤ k * (n + m)` (Lemma in §3.3 of the paper; Vadhan §3.5.5). -/
noncomputable def rsKWiseBitStringHash (k n m : ℕ) :
    Assignment (k * max 1 (max n m)) → Assignment n → Assignment m :=
  let r := max 1 (max n m)
  let hr : 1 ≤ r := le_max_left 1 _
  let hmr : m ≤ r := le_trans (le_max_right n m) (le_max_right 1 _)
  let bits := gf2AddEquivBits r hr
  fun z x =>
    let coeffs : Fin k → GaloisField 2 r := fun j => bits.symm (splitBlocksSeed k r z j)
    let x_pad : Assignment r := fun idx => if h : idx.val < n then x ⟨idx.val, h⟩ else false
    truncateBitsHom hmr (bits (Cslib.Probability.polynomialHash coeffs (bits.symm x_pad)))

/-- **Exact `k`-Wise Independent Hash Family `{0,1}^n → {0,1}^m`** (Lemma in §3.3 of the paper):
`rsKWiseBitStringHash k n m` is `k`-wise independent with seed length `k * max 1 (max n m)`. -/
theorem rsKWiseBitStringHash_isKWiseIndependentHash (k n m : ℕ) :
    Cslib.Probability.IsKWiseIndependentHash k (rsKWiseBitStringHash k n m) := by
  classical
  let r := max 1 (max n m)
  let hr : 1 ≤ r := le_max_left 1 _
  let hnr : n ≤ r := le_trans (le_max_left n m) (le_max_right 1 _)
  let hmr : m ≤ r := le_trans (le_max_right n m) (le_max_right 1 _)
  let K := GaloisField 2 r
  let : Fintype K := Fintype.ofFinite K
  let bits := gf2AddEquivBits r hr
  have hpoly : Cslib.Probability.IsKWiseIndependentHash k
      (Cslib.Probability.polynomialHash : (Fin k → K) → K → K) :=
    Cslib.Probability.isKWiseIndependentHash_polynomialHash k
  let proj : K →+ Assignment m := (truncateBitsHom hmr).comp bits.toAddMonoidHom
  have h1 := hpoly.comp_surjective_addMonoidHom proj
    ((truncateBitsHom_surjective hmr).comp bits.surjective)
  let emb : Assignment n → K := fun x =>
    bits.symm (fun idx : Fin r => if h : idx.val < n then x ⟨idx.val, h⟩ else false)
  have hemb_inj : Function.Injective emb := fun x₁ x₂ heq => by
    have hpad := bits.symm.injective heq
    funext i
    have hi := congrFun hpad ⟨i.val, lt_of_lt_of_le i.isLt hnr⟩
    simpa [i.isLt] using hi
  have h2 := h1.comp hemb_inj
  let seedEq : Assignment (k * r) ≃ (Fin k → K) :=
    (splitBlocksSeed k r).trans (Equiv.piCongrRight fun _ => bits.toEquiv.symm)
  exact h2.comp_seedEquiv seedEq

/-- Explicit Reed-Solomon `k`-wise independent bit generator (`b = 1`). -/
noncomputable def rsKWiseBits (k n : ℕ) :
    Assignment (k * rsFieldDim 1 n) → Assignment n :=
  fun z i => decide ((rsKWiseHash 1 k n z i).val = 1)

/-- `rsKWiseBits k n` is `k`-wise independent over `Bool`. -/
theorem rsKWiseBits_isKWiseIndependent (k n : ℕ) :
    IsKWiseIndependent k (rsKWiseBits k n) := by
  intro B target hBk
  let targetFin : Fin n → Fin (2 ^ 1) :=
    fun i => if target i then ⟨1, by decide⟩ else ⟨0, by decide⟩
  have hiff : ∀ z : Assignment (k * rsFieldDim 1 n),
      (∀ i ∈ B, rsKWiseBits k n z i = target i) ↔
        (∀ i ∈ B, rsKWiseHash 1 k n z i = targetFin i) := by
    intro z
    refine forall₂_congr fun i _ => ?_
    unfold rsKWiseBits targetFin
    rcases rsKWiseHash 1 k n z i with ⟨v, hv⟩
    have hv01 : v = 0 ∨ v = 1 := by omega
    rcases hv01 with rfl | rfl <;> cases target i <;> simp
  have hfilt :
      (Finset.univ.filter fun z : Assignment (k * rsFieldDim 1 n) =>
          ∀ i ∈ B, rsKWiseBits k n z i = target i) =
        (Finset.univ.filter fun z => ∀ i ∈ B, rsKWiseHash 1 k n z i = targetFin i) := by
    ext z; simp [hiff z]
  rw [hfilt]
  have h := rsKWiseHash_isKWiseIndependent 1 k n B targetFin hBk
  simpa using h

/-- Bucket preimage `H_u = {i | rsKWiseHash b k n z i = u}` of `rsKWiseHash`. -/
noncomputable def rsHashBucket (b k n : ℕ) (u : Fin (2 ^ b))
    (z : Assignment (k * rsFieldDim b n)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => rsKWiseHash b k n z i = u

/-- Every bucket `rsHashBucket b k n u` is `k`-wise `(1 / 2 ^ b)`-bounded. -/
theorem rsHashBucket_isKWisePBounded (b k n : ℕ) (u : Fin (2 ^ b)) :
    IsKWisePBounded k (1 / (2 ^ b : ℝ)) (rsHashBucket b k n u) := by
  intro B hBk
  have hind := rsKWiseHash_isKWiseIndependent b k n B (fun _ => u) hBk
  have hfilt :
      (Finset.univ.filter fun z : Assignment (k * rsFieldDim b n) => B ⊆ rsHashBucket b k n u z) =
        (Finset.univ.filter fun z => ∀ i ∈ B, rsKWiseHash b k n z i = u) := by
    ext z
    simp [Finset.subset_iff, rsHashBucket]
  rw [hfilt]
  have hc : (Fintype.card (Fin (2 ^ b)) : ℝ) = (2 ^ b : ℝ) := by simp
  rw [hc] at hind
  exact le_of_eq hind

/-- Field dimension for Kelley's small-bias construction of `s`-wise `(2 * 2^{-a})`-bounded
subsets. -/
@[expose] def kelleyDim (n s a : ℕ) : ℕ :=
  Nat.clog 2 (n * a + 1) + a * s

/-- Kelley's small-bias random subset `Λ(z) ⊆ Fin n` with seed `2 * kelleyDim n s a`:
coordinate `i` is included iff all `a` bits `(i, 0), ..., (i, a - 1)` of `aghpSmallBiasPRG` are
`true`. -/
noncomputable def kelleySmallBiasSubset (n s a : ℕ)
    (z : Assignment (2 * kelleyDim n s a)) : Finset (Fin n) :=
  let y := aghpSmallBiasPRG (kelleyDim n s a) (n * a) z
  Finset.univ.filter fun i : Fin n =>
    ∀ j : Fin a, y (finProdFinEquiv (i, j)) = true

/-- **Kelley's Small-Bias `s`-Wise `(2p)`-Bounded Subset Theorem**:
`kelleySmallBiasSubset n s a` satisfies `IsKWisePBounded s (2 * (1 / 2 ^ a))` using seed length
`2 * (Nat.clog 2 (n * a + 1) + a * s) = O(log n + s * a)`. -/
theorem kelleySmallBiasSubset_isKWisePBounded (n s a : ℕ) :
    IsKWisePBounded s (2 * (1 / (2 ^ a : ℝ))) (kelleySmallBiasSubset n s a) := by
  intro B hBs
  by_cases hBne : B.Nonempty
  · have hBpos : 1 ≤ B.card := hBne.card_pos
    let r := kelleyDim n s a
    let U_B : Finset (Fin (n * a)) :=
      (B ×ˢ (Finset.univ : Finset (Fin a))).image finProdFinEquiv
    have hUB_card : U_B.card = B.card * a := by
      dsimp only [U_B]
      rw [Finset.card_image_of_injective _ finProdFinEquiv.injective,
        Finset.card_product, Finset.card_univ, Fintype.card_fin]
    let indFunc : BoolFunc (n * a) := subcubeConj U_B (fun _ => true)
    have hev_eq : ∀ z : Assignment (2 * r),
        (if B ⊆ kelleySmallBiasSubset n s a z then (1 : ℝ) else 0) =
          if indFunc (aghpSmallBiasPRG r (n * a) z) then (1 : ℝ) else 0 := by
      intro z
      have hiff : B ⊆ kelleySmallBiasSubset n s a z ↔
          indFunc (aghpSmallBiasPRG r (n * a) z) = true := by
        constructor
        · intro h
          unfold indFunc subcubeConj
          rw [decide_eq_true_eq]
          intro u hu
          rcases Finset.mem_image.mp hu with ⟨⟨i, j⟩, hij, rfl⟩
          have hiB : i ∈ B := (Finset.mem_product.mp hij).1
          exact (Finset.mem_filter.mp (h hiB)).2 j
        · intro h i hiB
          unfold indFunc subcubeConj at h
          rw [decide_eq_true_eq] at h
          refine Finset.mem_filter.mpr ⟨Finset.mem_univ i, fun j => ?_⟩
          exact h (finProdFinEquiv (i, j))
            (Finset.mem_image.mpr ⟨(i, j), Finset.mem_product.mpr ⟨hiB, Finset.mem_univ j⟩, rfl⟩)
      by_cases hsub : B ⊆ kelleySmallBiasSubset n s a z
      · simp only [hsub, hiff.mp hsub, ↓reduceIte]
      · have hnot : indFunc (aghpSmallBiasPRG r (n * a) z) = false := by
          cases h : indFunc (aghpSmallBiasPRG r (n * a) z)
          · rfl
          · exact False.elim (hsub (hiff.mpr h))
        simp only [hsub, hnot, Bool.false_eq_true, ↓reduceIte]
    have hprob_eq :
        ((Finset.univ.filter fun z : Assignment (2 * r) =>
            B ⊆ kelleySmallBiasSubset n s a z).card : ℝ) / (2 ^ (2 * r) : ℝ) =
          prgBitExp (aghpSmallBiasPRG r (n * a)) indFunc := by
      rw [prgBitExp_eq_avg]
      have hcard_sum :
          ((Finset.univ.filter fun z : Assignment (2 * r) =>
              B ⊆ kelleySmallBiasSubset n s a z).card : ℝ) =
            ∑ z : Assignment (2 * r),
              if indFunc (aghpSmallBiasPRG r (n * a) z) then (1 : ℝ) else 0 := by
        rw [← Finset.sum_congr rfl fun z _ => hev_eq z, ← Finset.sum_filter,
          Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hcard_sum, div_eq_inv_mul, one_div]
    have hunif_eq : unifBitExp indFunc = (1 / (2 ^ a : ℝ)) ^ B.card := by
      have hfc0 := fourierCoeff_subcubeConj_ind U_B (fun _ => true) ∅
      simp only [Finset.empty_subset, ↓reduceIte, Finset.prod_empty, mul_one, hUB_card] at hfc0
      have hfc_unif :
          fourierCoeff (fun x => if indFunc x then (1 : ℝ) else 0) ∅ = unifBitExp indFunc := by
        rw [unifBitExp_eq_avg, fourierCoeff_eq_cslib, Cslib.BitString.fourierCoeff_eq_sum,
          Fintype.card_fin, one_div_mul_eq_div]
        simp [Cslib.BitString.chi_empty]
      rw [← hfc_unif, hfc0, mul_comm B.card a, pow_mul, one_div_pow]
    have hsb := smallBias_bool_fourier_l1_bound (aghpSmallBiasPRG_isSmallBias r (n * a)) indFunc
    have hl1_conj := subcubeConj_sign_nonempty_fourier_l1_le_two U_B (fun _ => true)
    have herr : |prgBitExp (aghpSmallBiasPRG r (n * a)) indFunc - unifBitExp indFunc| ≤
        ((n * a : ℕ) : ℝ) / (2 ^ r : ℝ) := by
      calc
        |prgBitExp (aghpSmallBiasPRG r (n * a)) indFunc - unifBitExp indFunc|
          ≤ (((n * a : ℕ) : ℝ) / (2 ^ r : ℝ) / 2) * 2 :=
            le_trans hsb (mul_le_mul_of_nonneg_left hl1_conj (by positivity))
        _ = ((n * a : ℕ) : ℝ) / (2 ^ r : ℝ) := by ring
    have hpow_r : (n * a) * 2 ^ (a * s) ≤ 2 ^ r := by
      dsimp only [r, kelleyDim]
      rw [pow_add]
      have hc : n * a ≤ 2 ^ Nat.clog 2 (n * a + 1) :=
        le_trans (Nat.le_succ _) (Nat.le_pow_clog (by decide : 1 < 2) (n * a + 1))
      exact Nat.mul_le_mul_right _ hc
    have hdelta_le : ((n * a : ℕ) : ℝ) / (2 ^ r : ℝ) ≤ (1 / (2 ^ a : ℝ)) ^ B.card := by
      have h1 : ((n * a : ℕ) : ℝ) / (2 ^ r : ℝ) ≤ (1 / (2 ^ a : ℝ)) ^ s := by
        rw [one_div_pow, div_le_div_iff₀ (by positivity) (by positivity), one_mul, ← pow_mul]
        exact_mod_cast hpow_r
      refine le_trans h1 ?_
      exact pow_le_pow_of_le_one (by positivity)
        (div_le_one_of_le₀ (by exact_mod_cast Nat.one_le_two_pow) (by positivity)) hBs
    have h2pow_ge : 2 * (1 / (2 ^ a : ℝ)) ^ B.card ≤ (2 * (1 / (2 ^ a : ℝ))) ^ B.card := by
      rw [mul_pow]
      have h2B : (2 : ℝ) ≤ (2 : ℝ) ^ B.card := by
        have : 2 ^ 1 ≤ 2 ^ B.card := Nat.pow_le_pow_right (by omega) hBpos
        exact_mod_cast this
      exact mul_le_mul_of_nonneg_right h2B (by positivity)
    rw [hprob_eq]
    have hle_abs := (abs_le.mp herr).2
    rw [hunif_eq] at hle_abs
    linarith
  · rw [Finset.not_nonempty_iff_eq_empty] at hBne
    subst hBne
    simp only [Finset.empty_subset, Finset.filter_true_of_mem (fun _ _ => trivial),
      Finset.card_univ, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool,
      Nat.cast_pow, Nat.cast_ofNat, Finset.card_empty, pow_zero]
    have h2r : (2 ^ (2 * kelleyDim n s a) : ℝ) ≠ 0 := by positivity
    rw [div_self h2r]

end Papers.arxiv_2301_10102
