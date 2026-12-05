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

public import Papers.arxiv_2301_10102.MultiSwitching
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Random-Restriction Composition, Exact Dyadic Switching, and Depth-2 DNF Normalization

Helper theorems for the self-contained depth-2 half-point criticality proof under standard Lean
axioms:
- Composition law `rpWeight_compRestr` for product random restrictions
  `R_{p₁} ∘ R_{p₂} = R_{p₁ p₂}`.
- Exact dyadic random subsets `dyadicSubset` matching `R_{2^{-a}}`, giving unconditional single-
  and multi-switching bounds directly from `lyu_derandomized_switching_lemma_ge` and
  `lyu_derandomized_multi_switching_lemma`.
- Exact survival probability `rp_not_termKilled_nodup_eq`, negated nodup-term depth lower bound
  `length_le_dtDepth_neg_nodup_term`, tree composition under restrictions `dtComposeUnderRestr`,
  and depth-2 `AC0Formula n 2` normalization `ac0Formula_depth2_to_normDNF`.
-/

public section

namespace Papers.arxiv_2301_10102

open scoped BigOperators

/-! ### Random-Restriction Composition and Exact Dyadic Subsets -/

/-- Exact composition identity for product random restrictions `R_{p₁} ∘ R_{p₂} = R_{p₁ * p₂}`. -/
theorem rpWeight_compRestr {n : ℕ} (p₁ p₂ : ℝ) (g : Restriction n → ℝ) :
    (∑ ρ₁ : Restriction n, rpWeight p₁ ρ₁ *
      ∑ ρ₂ : Restriction n, rpWeight p₂ ρ₂ * g (compRestr ρ₁ ρ₂)) =
    ∑ ρ : Restriction n, rpWeight (p₁ * p₂) ρ * g ρ := by
  have h1 : ∀ ρ₁ ρ₂ : Restriction n,
      rpWeight p₁ ρ₁ * (rpWeight p₂ ρ₂ * g (compRestr ρ₁ ρ₂)) =
        ∑ ρ : Restriction n,
          (if compRestr ρ₁ ρ₂ = ρ then rpWeight p₁ ρ₁ * rpWeight p₂ ρ₂ else 0) * g ρ := by
    intro ρ₁ ρ₂
    have hpt : ∀ ρ : Restriction n,
        (if compRestr ρ₁ ρ₂ = ρ then rpWeight p₁ ρ₁ * rpWeight p₂ ρ₂ else 0) * g ρ =
        if compRestr ρ₁ ρ₂ = ρ then rpWeight p₁ ρ₁ * (rpWeight p₂ ρ₂ * g ρ) else 0 := by
      intro ρ; split_ifs <;> ring
    simp_rw [hpt]
    simp [Finset.sum_ite_eq]
  simp_rw [Finset.mul_sum, h1]
  conv_lhs =>
    arg 2; ext ρ₁
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  simp_rw [← Finset.sum_mul]
  congr 1
  have hsum_inner :
      (∑ ρ₁ : Restriction n, ∑ ρ₂ : Restriction n,
        if compRestr ρ₁ ρ₂ = ρ then rpWeight p₁ ρ₁ * rpWeight p₂ ρ₂ else 0) =
      rpWeight (p₁ * p₂) ρ := by
    let e : (Restriction n × Restriction n) ≃ (Fin n → Option Bool × Option Bool) :=
      { toFun := fun p i => (p.1 i, p.2 i)
        invFun := fun f => (fun i => (f i).1, fun i => (f i).2)
        left_inv := fun ⟨_, _⟩ => rfl
        right_inv := fun _ => rfl }
    rw [← Fintype.sum_prod_type']
    rw [← Equiv.sum_comp e.symm]
    have hprod_pt : ∀ f : Fin n → Option Bool × Option Bool,
        (if compRestr (e.symm f).1 (e.symm f).2 = ρ then
          rpWeight p₁ (e.symm f).1 * rpWeight p₂ (e.symm f).2
        else 0) =
        ∏ i : Fin n,
          if (match (f i).1 with | none => (f i).2 | some b => some b) = ρ i then
            rpCoordWeight p₁ (f i).1 * rpCoordWeight p₂ (f i).2
          else 0 := by
      intro f
      have hcond : compRestr (e.symm f).1 (e.symm f).2 = ρ ↔
          ∀ i : Fin n, (match (f i).1 with | none => (f i).2 | some b => some b) = ρ i := by
        constructor
        · intro h i
          have hi := congrFun h i
          cases hf : (f i).1 <;> simpa [compRestr_eval, e, hf] using hi
        · intro h
          funext i
          have hi := h i
          cases hf : (f i).1 <;> simpa [compRestr_eval, e, hf] using hi
      by_cases hc : compRestr (e.symm f).1 (e.symm f).2 = ρ
      · have hall := hcond.mp hc
        simp only [hc, ↓reduceIte, rpWeight_eq_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun i _ => ?_
        simp only [hall i, ↓reduceIte]
        rfl
      · simp only [hc, ↓reduceIte]
        have hnot : ¬∀ i : Fin n,
            (match (f i).1 with | none => (f i).2 | some b => some b) = ρ i :=
          fun h => hc (hcond.mpr h)
        push Not at hnot
        rcases hnot with ⟨i₀, hi₀⟩
        symm
        exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
    simp_rw [hprod_pt]
    rw [(Fintype.prod_sum (fun (i : Fin n) (ab : Option Bool × Option Bool) =>
      if (match ab.1 with | none => ab.2 | some b => some b) = ρ i then
        rpCoordWeight p₁ ab.1 * rpCoordWeight p₂ ab.2
      else 0)).symm]
    rw [rpWeight_eq_prod]
    refine Finset.prod_congr rfl fun i _ => ?_
    have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
      ext o; cases o with | none => simp | some b => cases b <;> simp
    have hsum3 : ∀ h : Option Bool → ℝ,
        ∑ o : Option Bool, h o = h none + h (some false) + h (some true) := by
      intro h
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      ring
    rw [Fintype.sum_prod_type, hsum3]
    simp_rw [hsum3]
    cases ρ i with
    | none => simp
    | some b => cases b <;> simp <;> ring
  exact hsum_inner

/-- Exact dyadic random subset: coordinate `i` lies in `dyadicSubset a n z` iff all `a` bits of
block `i` in `z : Assignment (n * a)` are `true`. -/
@[expose] def dyadicSubset (a n : ℕ) (z : Assignment (n * a)) : Finset (Fin n) :=
  Finset.univ.filter fun i : Fin n => ∀ j : Fin a, splitBlocksSeed n a z i j = true

/-- `dyadicSubset a n` is `k`-wise `(1 / 2) ^ a`-bounded for every `k : ℕ`. -/
theorem dyadicSubset_isKWisePBounded (a n k : ℕ) :
    IsKWisePBounded k ((1 / 2 : ℝ) ^ a) (dyadicSubset a n) := by
  intro B _
  have hcard :
      ((Finset.univ.filter fun z : Assignment (n * a) => B ⊆ dyadicSubset a n z).card : ℝ) =
        ∑ f : Fin n → Assignment a,
          ∏ i : Fin n,
            if i ∈ B then (if f i = fun _ => true then (1 : ℝ) else 0) else 1 := by
    have hlhs :
        ((Finset.univ.filter fun z : Assignment (n * a) => B ⊆ dyadicSubset a n z).card : ℝ) =
          ∑ z : Assignment (n * a), if B ⊆ dyadicSubset a n z then (1 : ℝ) else 0 := by
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    rw [hlhs, ← Equiv.sum_comp (splitBlocksSeed n a).symm]
    refine Finset.sum_congr rfl fun f _ => ?_
    have hiff : B ⊆ dyadicSubset a n ((splitBlocksSeed n a).symm f) ↔
        ∀ i ∈ B, f i = fun _ => true := by
      simp only [Finset.subset_iff, dyadicSubset, Finset.mem_filter, Finset.mem_univ, true_and,
        Equiv.apply_symm_apply, funext_iff]
    by_cases h : ∀ i ∈ B, f i = fun _ => true
    · simp only [hiff.mpr h, ↓reduceIte]
      symm
      refine Finset.prod_eq_one fun i _ => ?_
      by_cases hi : i ∈ B
      · simp only [hi, h i hi, ↓reduceIte]
      · simp only [hi, ↓reduceIte]
    · simp only [hiff, h, ↓reduceIte]
      push Not at h
      rcases h with ⟨i₀, hi₀B, hi₀ne⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀B, hi₀ne, ↓reduceIte])
  rw [hcard, (Fintype.prod_sum (fun (i : Fin n) (x : Assignment a) =>
    if i ∈ B then (if x = fun _ => true then (1 : ℝ) else 0) else 1)).symm]
  have hcoord : ∀ i : Fin n,
      (∑ x : Assignment a,
        if i ∈ B then (if x = fun _ => true then (1 : ℝ) else 0) else 1) =
      if i ∈ B then (1 : ℝ) else (2 ^ a : ℝ) := by
    intro i
    by_cases hi : i ∈ B
    · simp only [hi, ↓reduceIte, Finset.sum_ite_eq', Finset.mem_univ]
    · simp only [hi, ↓reduceIte, Finset.sum_const, Finset.card_univ, Fintype.card_fun,
        Fintype.card_fin, Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat]
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const_one, one_mul, Finset.prod_const]
  have hcompl : (Finset.univ.filter (fun i : Fin n => i ∉ B)).card = n - B.card := by
    have h1 : Finset.univ.filter (fun i : Fin n => i ∉ B) = Finset.univ \ B := by
      ext i; simp
    rw [h1, Finset.card_sdiff_of_subset (Finset.subset_univ B), Finset.card_univ, Fintype.card_fin]
  rw [hcompl]
  have hBle : B.card ≤ n := by simpa using B.card_le_univ
  have hpow_eq : ((2 : ℝ) ^ (n * a)) =
      ((2 : ℝ) ^ a) ^ (n - B.card) * ((2 : ℝ) ^ a) ^ B.card := by
    rw [← pow_add, show n - B.card + B.card = n by omega, ← pow_mul, mul_comm]
  rw [hpow_eq, one_div_pow]
  have hne1 : ((2 : ℝ) ^ a) ^ (n - B.card) ≠ 0 := by positivity
  have hne2 : ((2 : ℝ) ^ a) ^ B.card ≠ 0 := by positivity
  have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
  exact le_of_eq (by
    field_simp [hne1, hne2]
    rw [← mul_pow, mul_one_div_cancel h2a_ne, one_pow])

/-- Exact distribution match: uniform `(u₁, u₂) ∈ Assignment (n * a) × Assignment n` mapped via
`setStrRestr (dyadicSubset a n u₁) u₂` has law `rpWeight ((1 / 2 : ℝ) ^ a)`. -/
theorem sum_dyadic_setStrRestr_eq_rpWeight (a n : ℕ) (Φ : Restriction n → ℝ) :
    (1 / (2 ^ (n * a + n) : ℝ)) *
      ∑ u : Assignment (n * a) × Assignment n,
        Φ (setStrRestr (dyadicSubset a n u.1) u.2) =
    ∑ ρ : Restriction n, rpWeight ((1 / 2 : ℝ) ^ a) ρ * Φ ρ := by
  have h1 : ∀ u : Assignment (n * a) × Assignment n,
      Φ (setStrRestr (dyadicSubset a n u.1) u.2) =
        ∑ ρ : Restriction n,
          (if setStrRestr (dyadicSubset a n u.1) u.2 = ρ then (1 : ℝ) else 0) * Φ ρ := by
    intro u
    simp [Finset.sum_ite_eq]
  simp_rw [h1]
  rw [Finset.sum_comm, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ρ _ => ?_
  rw [← Finset.sum_mul, ← mul_assoc]
  congr 1
  let e : (Assignment (n * a) × Assignment n) ≃ (Fin n → Assignment a × Bool) :=
    { toFun := fun u i => (splitBlocksSeed n a u.1 i, u.2 i)
      invFun := fun f => ((splitBlocksSeed n a).symm (fun i => (f i).1), fun i => (f i).2)
      left_inv := fun ⟨u₁, u₂⟩ => by simp
      right_inv := fun f => by funext i; simp }
  rw [← Equiv.sum_comp e.symm]
  have hpt : ∀ f : Fin n → Assignment a × Bool,
      (if setStrRestr (dyadicSubset a n (e.symm f).1) (e.symm f).2 = ρ then (1 : ℝ) else 0) =
      ∏ i : Fin n,
        if (if (f i).1 = fun _ => true then none else some (f i).2) = ρ i then (1 : ℝ) else 0 := by
    intro f
    have hiff : setStrRestr (dyadicSubset a n (e.symm f).1) (e.symm f).2 = ρ ↔
        ∀ i : Fin n, (if (f i).1 = fun _ => true then none else some (f i).2) = ρ i := by
      constructor
      · intro h i
        have hi := congrFun h i
        simpa [setStrRestr_eq_outside, Cslib.BitString.PartialAssignment.outside, dyadicSubset, e,
          funext_iff] using hi
      · intro h
        funext i
        simpa [setStrRestr_eq_outside, Cslib.BitString.PartialAssignment.outside, dyadicSubset, e,
          funext_iff] using h i
    by_cases hc : setStrRestr (dyadicSubset a n (e.symm f).1) (e.symm f).2 = ρ
    · have hall := hiff.mp hc
      simp only [hc, ↓reduceIte]
      symm
      exact Finset.prod_eq_one fun i _ => by simp only [hall i, ↓reduceIte]
    · simp only [hc, ↓reduceIte]
      have hnot : ¬∀ i : Fin n,
          (if (f i).1 = fun _ => true then none else some (f i).2) = ρ i :=
        fun h => hc (hiff.mpr h)
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀⟩
      symm
      exact Finset.prod_eq_zero (Finset.mem_univ i₀) (by simp only [hi₀, ↓reduceIte])
  simp_rw [hpt]
  rw [(Fintype.prod_sum (fun (i : Fin n) (xb : Assignment a × Bool) =>
    if (if xb.1 = fun _ => true then none else some xb.2) = ρ i then (1 : ℝ) else 0)).symm]
  have hpow : (1 / (2 ^ (n * a + n) : ℝ)) = ∏ _i : Fin n, (1 / (2 ^ (a + 1) : ℝ)) := by
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, one_div_pow, ← pow_mul]
    congr 2
    ring
  rw [hpow, ← Finset.prod_mul_distrib, rpWeight_eq_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fintype.sum_prod_type]
  have hunivB : (Finset.univ : Finset Bool) = {false, true} := by ext b; cases b <;> simp
  have h2a_ne : (2 : ℝ) ^ a ≠ 0 := by positivity
  cases hρ : ρ i with
  | none =>
    have hsum : (∑ x : Assignment a, ∑ b : Bool,
        if (if x = fun _ => true then none else some b) = (none : Option Bool)
        then (1 : ℝ) else 0) =
        2 := by
      have hinner : ∀ x : Assignment a,
          (∑ b : Bool, if (if x = fun _ => true then none else some b) = (none : Option Bool)
            then (1 : ℝ) else 0) =
          if x = fun _ => true then (2 : ℝ) else 0 := by
        intro x
        by_cases hx : x = fun _ => true
        · simp only [hx, ↓reduceIte]
          rw [hunivB, Finset.sum_pair (by decide : false ≠ true)]
          norm_num
        · simp only [hx, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero]
      simp_rw [hinner]
      rw [Finset.sum_ite_eq']
      simp
    rw [hsum, rpCoordWeight_none]
    rw [pow_succ, one_div_pow]
    field_simp [h2a_ne]
  | some b =>
    have hsum : (∑ x : Assignment a, ∑ b' : Bool,
        if (if x = fun _ => true then none else some b') = some b then (1 : ℝ) else 0) =
        (2 : ℝ) ^ a - 1 := by
      have hinner : ∀ x : Assignment a,
          (∑ b' : Bool, if (if x = fun _ => true then none else some b') = some b
            then (1 : ℝ) else 0) =
          if x = fun _ => true then (0 : ℝ) else 1 := by
        intro x
        by_cases hx : x = fun _ => true
        · simp only [hx, ↓reduceIte, reduceCtorEq, Finset.sum_const_zero]
        · simp only [hx, ↓reduceIte, Option.some.injEq, Finset.sum_ite_eq', Finset.mem_univ]
      simp_rw [hinner]
      have hsplit : (∑ x : Assignment a, (if x = fun _ => true then (0 : ℝ) else 1)) =
          (∑ _x : Assignment a, (1 : ℝ)) -
          (∑ x : Assignment a, if x = fun _ => true then (1 : ℝ) else 0) := by
        rw [← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun x _ => by split_ifs <;> ring
      rw [hsplit, Finset.sum_const, Finset.card_univ, Fintype.card_fun, Fintype.card_fin,
        Fintype.card_bool, nsmul_eq_mul, mul_one, Nat.cast_pow, Nat.cast_ofNat,
        Finset.sum_ite_eq']
      simp
    rw [hsum, rpCoordWeight_some]
    rw [pow_succ, one_div_pow]
    field_simp [h2a_ne]

/-- The identity generator `fun x => x` `0`-fools every family of Boolean functions. -/
theorem epsFools_id_zero {n : ℕ} (C : Set (BoolFunc n)) :
    EpsFools (fun x : Assignment n => x) C 0 := by
  intro f _
  rw [prgBitExp_eq_avg, unifBitExp_eq_avg, sub_self, abs_zero]

/-- Unconditional single-switching tail bound under exact dyadic random restriction `R_{2^{-a}}`,
derived directly from `lyu_derandomized_switching_lemma_ge` with `eps = 0`. -/
theorem rpDtTail_dyadic_le_single_switching {n k t a : ℕ}
    (hk1 : 1 ≤ k) (ht1 : 1 ≤ t) {F : DNF n} (hwidth : F.WidthAtMost k) :
    rpDtTail ((1 / 2 : ℝ) ^ a) (fun x => Cslib.Logic.PL.DNF.eval x F) t ≤
      (10 * (k : ℝ) * (1 / 2 : ℝ) ^ a) ^ t := by
  let m := max 1 (dnfLeafCount F)
  have hm1 : 1 ≤ m := le_max_left 1 _
  have hleaf : dnfLeafCount F ≤ m := le_max_right 1 _
  have hsw := lyu_derandomized_switching_lemma_ge (s₁ := n * a) (s₂ := n)
    hk1 hm1 ht1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a) le_rfl hwidth hleaf
    (dyadicSubset_isKWisePBounded a n (t + k))
    (fun _ => epsFools_id_zero _)
  rw [mul_zero, add_zero] at hsw
  have hlhs :
      rpDtTail ((1 / 2 : ℝ) ^ a) (fun x => Cslib.Logic.PL.DNF.eval x F) t =
        ((Finset.univ.filter fun u : Assignment (n * a) × Assignment n =>
            t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
              (setStrRestr (dyadicSubset a n u.1) u.2))).card : ℝ) /
          (2 ^ (n * a + n) : ℝ) := by
    let Φ (ρ : Restriction n) : ℝ :=
      if t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F) ρ) then 1 else 0
    have hmatch := sum_dyadic_setStrRestr_eq_rpWeight a n Φ
    have h1 : (∑ ρ : Restriction n, rpWeight ((1 / 2 : ℝ) ^ a) ρ * Φ ρ) =
        rpDtTail ((1 / 2 : ℝ) ^ a) (fun x => Cslib.Logic.PL.DNF.eval x F) t := by
      rw [rpDtTail_eq_sum]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun ρ _ => ?_
      dsimp only [Φ]
      split_ifs <;> ring
    have h2 : (1 / (2 ^ (n * a + n) : ℝ)) *
        (∑ u : Assignment (n * a) × Assignment n,
          Φ (setStrRestr (dyadicSubset a n u.1) u.2)) =
        ((Finset.univ.filter fun u : Assignment (n * a) × Assignment n =>
            t ≤ dtDepth (restrictFunc (fun x => Cslib.Logic.PL.DNF.eval x F)
              (setStrRestr (dyadicSubset a n u.1) u.2))).card : ℝ) /
          (2 ^ (n * a + n) : ℝ) := by
      dsimp only [Φ]
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
    rw [← h1, ← hmatch, h2]
  rw [hlhs]
  exact hsw

/-- Unconditional multi-switching failure bound under exact dyadic random restriction `R_{2^{-a}}`,
derived directly from `lyu_derandomized_multi_switching_lemma` with `eps = 0`. -/
theorem rp_not_hasPartialDT_dyadic_le_multi_switching {n m k w t a : ℕ}
    (hk1 : 1 ≤ k) (hm1 : 1 ≤ m) (hw1 : 1 ≤ w) (ht1 : 1 ≤ t)
    {Fs : List (DNF n)} (hlen : Fs.length ≤ m)
    (hwidth : ∀ F ∈ Fs, F.WidthAtMost k) (hleaf : ∀ F ∈ Fs, dnfLeafCount F ≤ m) :
    (∑ ρ : Restriction n,
      Set.indicator {ρ : Restriction n | ¬HasPartialDT w t (Fs.map (restrictDNF ρ))}
        (rpWeight ((1 / 2 : ℝ) ^ a)) ρ) ≤
      4 * (m : ℝ) ^ (ceilDiv t w) * (24 * (k : ℝ) * (1 / 2 : ℝ) ^ a) ^ t := by
  classical
  have hms := lyu_derandomized_multi_switching_lemma (s₁ := n * a) (s₂ := n)
    hk1 hm1 hw1 ht1 (by positivity : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ a) le_rfl hlen hwidth hleaf
    (dyadicSubset_isKWisePBounded a n (t + k))
    (fun _ => epsFools_id_zero _)
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, mul_zero, add_zero] at hms
  let Φ (ρ : Restriction n) : ℝ :=
    if ¬HasPartialDT w t (Fs.map (restrictDNF ρ)) then 1 else 0
  have hmatch := sum_dyadic_setStrRestr_eq_rpWeight a n Φ
  have h1 : (∑ ρ : Restriction n, rpWeight ((1 / 2 : ℝ) ^ a) ρ * Φ ρ) =
      ∑ ρ : Restriction n,
        Set.indicator {ρ : Restriction n | ¬HasPartialDT w t (Fs.map (restrictDNF ρ))}
          (rpWeight ((1 / 2 : ℝ) ^ a)) ρ := by
    refine Finset.sum_congr rfl fun ρ _ => ?_
    dsimp only [Φ]
    by_cases h : HasPartialDT w t (Fs.map (restrictDNF ρ)) <;>
      simp [Set.indicator, h]
  have h2 : (1 / (2 ^ (n * a + n) : ℝ)) *
      (∑ u : Assignment (n * a) × Assignment n,
        Φ (setStrRestr (dyadicSubset a n u.1) u.2)) =
      ((Finset.univ.filter fun u : Assignment (n * a) × Assignment n =>
          ¬HasPartialDT w t (Fs.map (restrictDNF (setStrRestr (dyadicSubset a n u.1) u.2)))).card :
          ℝ) / (2 ^ (n * a + n) : ℝ) := by
    dsimp only [Φ]
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one, one_div_mul_eq_div]
  rw [← h1, ← hmatch, h2]
  exact hms

/-! ### Exact Term Survival, Negated Term Depth, and Tree Composition Under Restrictions -/

/-- Exact probability that a variable-nodup term `T` survives `R_p` is `((1 + p) / 2)^|T|`. -/
theorem rp_not_termKilled_nodup_eq {n : ℕ} (p : ℝ) {T : Term n}
    (hnd : (T.map litVar).Nodup) :
    (∑ ρ ∈ Finset.univ.filter (fun ρ : Restriction n => termKilled ρ T = false),
      rpWeight p ρ) = ((1 + p) / 2) ^ T.length := by
  have hpt : ∀ ρ : Restriction n,
      (if termKilled ρ T = false then rpWeight p ρ else 0) =
      ∏ i : Fin n,
        (if ∀ l ∈ T, l.1 = i → ρ i ≠ some (!l.2) then rpCoordWeight p (ρ i) else 0) := by
    intro ρ
    have hiff : termKilled ρ T = false ↔ ∀ i : Fin n, ∀ l ∈ T, l.1 = i → ρ i ≠ some (!l.2) := by
      rw [termKilled_eq_any, List.any_eq_false]
      constructor
      · intro h i l hl hi
        subst hi
        have hlk := h l hl
        cases hρ : ρ l.1 with
        | none => simp
        | some b =>
          simp only [litKilled_of_some hρ] at hlk
          intro heq
          have hb : b = !l.2 := Option.some.inj heq
          rw [hb] at hlk
          cases l.2 <;> simp at hlk
      · intro h l hl
        have hne := h l.1 l hl rfl
        cases hρ : ρ l.1 with
        | none => simp [hρ]
        | some b =>
          simp only [litKilled_of_some hρ]
          have hbb : b ≠ !l.2 := fun hb => hne (by rw [hρ, hb])
          cases b <;> cases h2 : l.2 <;> simp_all
    by_cases hk : termKilled ρ T = false
    · have hall := hiff.mp hk
      simp only [hk, ↓reduceIte, rpWeight_eq_prod]
      refine Finset.prod_congr rfl fun i _ => ?_
      split_ifs with h
      · rfl
      · exact absurd (hall i) h
    · simp only [hk]
      have hnot : ¬∀ i : Fin n, ∀ l ∈ T, l.1 = i → ρ i ≠ some (!l.2) :=
        fun h => hk (hiff.mpr h)
      push Not at hnot
      rcases hnot with ⟨i₀, hi₀⟩
      symm
      refine Finset.prod_eq_zero (Finset.mem_univ i₀) ?_
      split_ifs with h
      · rcases hi₀ with ⟨l, hl, hli, hρi⟩
        exact absurd hρi (h l hl hli)
      · rfl
  rw [Finset.sum_filter]
  simp_rw [hpt]
  rw [(Fintype.prod_sum (fun (i : Fin n) (o : Option Bool) =>
    if ∀ l ∈ T, l.1 = i → o ≠ some (!l.2) then rpCoordWeight p o else 0)).symm]
  have huniv : (Finset.univ : Finset (Option Bool)) = {none, some false, some true} := by
    ext o; cases o with | none => simp | some b => cases b <;> simp
  have hcoord : ∀ i : Fin n,
      (∑ o : Option Bool,
        if ∀ l ∈ T, l.1 = i → o ≠ some (!l.2) then rpCoordWeight p o else 0) =
      if i ∈ (T.map litVar).toFinset then (1 + p) / 2 else 1 := by
    intro i
    by_cases hi : i ∈ (T.map litVar).toFinset
    · simp only [hi, ↓reduceIte]
      have hmem : i ∈ T.map litVar := List.mem_toFinset.mp hi
      rcases List.mem_map.mp hmem with ⟨l₀, hl₀T, hl₀i⟩
      have huniq : ∀ l ∈ T, l.1 = i → l = l₀ := by
        intro l hl hli
        have h1 : ∃ idx₁ : Fin T.length, T.get idx₁ = l := List.mem_iff_get.mp hl
        have h2 : ∃ idx₂ : Fin T.length, T.get idx₂ = l₀ := List.mem_iff_get.mp hl₀T
        rcases h1 with ⟨idx₁, rfl⟩
        rcases h2 with ⟨idx₂, rfl⟩
        have hidx : idx₁ = idx₂ := by
          have heq : (T.map litVar)[idx₁.val]'(by simp) = (T.map litVar)[idx₂.val]'(by simp) := by
            simp only [List.getElem_map]
            exact hli.trans hl₀i.symm
          have hfin := List.nodup_iff_injective_getElem.mp hnd
            (a₁ := ⟨idx₁.val, by simp⟩) (a₂ := ⟨idx₂.val, by simp⟩) heq
          exact Fin.ext (congrArg (Fin.val : Fin (T.map litVar).length → ℕ) hfin)
        rw [hidx]
      have hcond : ∀ o : Option Bool,
          (∀ l ∈ T, l.1 = i → o ≠ some (!l.2)) ↔ o ≠ some (!l₀.2) := by
        intro o
        constructor
        · intro h; exact h l₀ hl₀T hl₀i
        · intro h l hl hli; rw [huniq l hl hli]; exact h
      simp_rw [hcond]
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      cases l₀.2 <;> simp <;> ring
    · simp only [hi, ↓reduceIte]
      have hcond : ∀ o : Option Bool, (∀ l ∈ T, l.1 = i → o ≠ some (!l.2)) := by
        intro o l hl hli
        exfalso
        exact hi (List.mem_toFinset.mpr (List.mem_map.mpr ⟨l, hl, hli⟩))
      have htrue : ∀ o : Option Bool,
          (if ∀ l ∈ T, l.1 = i → o ≠ some (!l.2) then rpCoordWeight p o else 0) =
            rpCoordWeight p o := fun o => by
        split_ifs with h
        · rfl
        · exact absurd (hcond o) h
      simp_rw [htrue]
      rw [huniv, Finset.sum_insert (by simp), Finset.sum_insert (by simp), Finset.sum_singleton]
      simp only [rpCoordWeight_none, rpCoordWeight_some]
      ring
  simp_rw [hcoord]
  rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
  have hfilter : Finset.univ.filter (fun i : Fin n => i ∈ (T.map litVar).toFinset) =
      (T.map litVar).toFinset := by
    ext i; simp
  rw [hfilter, List.toFinset_card_of_nodup hnd, List.length_map]

/-- Negating a Boolean function preserves its decision-tree depth complexity. -/
theorem dtDepth_not_eq {n : ℕ} (f : BoolFunc n) :
    dtDepth (fun x => !(f x)) = dtDepth f := by
  have hle : ∀ g : BoolFunc n, dtDepth (fun x => !(g x)) ≤ dtDepth g := by
    intro g
    obtain ⟨T, hT, hd⟩ := Cslib.DecisionTree.exists_computes_depth_eq_complexity g
    have hcomp : (dtNeg T).Computes (fun x => !(g x)) := fun x => by
      rw [eval_dtNeg, hT x]
    exact le_trans (Cslib.DecisionTree.complexity_le_depth hcomp) (by rw [depth_dtNeg, hd])
  have h1 := hle f
  have h2 := hle (fun x => !(f x))
  have hinv : (fun x => !(!(f x))) = f := funext fun x => Bool.not_not (f x)
  rw [hinv] at h2
  exact le_antisymm h1 h2

/-- A variable-nodup term `T` has negated decision-tree depth at least `T.length`. -/
theorem length_le_dtDepth_neg_nodup_term {n : ℕ} {T : Term n}
    (hnd : (T.map litVar).Nodup) :
    T.length ≤ dtDepth (fun x => !(Cslib.Logic.PL.Term.eval x T)) := by
  rw [Cslib.DecisionTree.le_complexity_iff]
  intro tr htr
  let x₀ := termSatAssign T
  have hx₀ : Cslib.Logic.PL.Term.eval x₀ T = true := by
    rw [Cslib.Logic.PL.Term.eval_eq_true_iff]
    intro l hl
    exact termSatAssign_eq_of_nodup hnd hl
  have hsub : (T.map litVar).toFinset ⊆ tr.queries x₀ := by
    intro v hv
    rcases List.mem_map.mp (List.mem_toFinset.mp hv) with ⟨l, hlT, rfl⟩
    by_contra hnot
    change l.1 ∉ tr.queries x₀ at hnot
    let x₁ := flipBit x₀ l.1
    have hagree : ∀ j ∈ tr.queries x₀, x₁ j = x₀ j := by
      intro j hj
      exact flipBit_ne x₀ (fun heq => hnot (by rwa [← heq]))
    have heq := Cslib.DecisionTree.eval_eq_of_forall_mem_queries tr hagree
    rw [htr x₁, htr x₀] at heq
    dsimp only at heq
    rw [hx₀] at heq
    have hx₁_f : Cslib.Logic.PL.Term.eval x₁ T = false := by
      by_contra hne
      have ht : Cslib.Logic.PL.Term.eval x₁ T = true := by
        cases h : Cslib.Logic.PL.Term.eval x₁ T <;> simp_all
      have hl_eval := (Cslib.Logic.PL.Term.eval_eq_true_iff x₁ T).mp ht l hlT
      dsimp only [x₁, x₀] at hl_eval
      rw [flipBit_same, termSatAssign_eq_of_nodup hnd hlT] at hl_eval
      cases l.2 <;> simp at hl_eval
    rw [hx₁_f] at heq
    simp at heq
  calc
    T.length = (T.map litVar).length := (List.length_map _).symm
    _ = (T.map litVar).toFinset.card := (List.toFinset_card_of_nodup hnd).symm
    _ ≤ (tr.queries x₀).card := Finset.card_le_card hsub
    _ ≤ tr.depth := Cslib.DecisionTree.card_queries_le_depth tr x₀

/-- Compose a top decision tree `T` with leaf-indexed subtrees `cont` under a background
restriction `ρ₂`, short-circuiting queries already fixed by `ρ_path` or `ρ₂`. -/
@[expose] def dtComposeUnderRestr {n : ℕ} (ρ₂ : Restriction n) (ρ_path : Restriction n)
    (cont : Restriction n → DecisionTree n) : DecisionTree n → DecisionTree n
  | .leaf _ => cont ρ_path
  | .node i lo hi =>
    match ρ_path i with
    | some false => dtComposeUnderRestr ρ₂ ρ_path cont lo
    | some true => dtComposeUnderRestr ρ₂ ρ_path cont hi
    | none =>
      match ρ₂ i with
      | some false => dtComposeUnderRestr ρ₂ (Function.update ρ_path i (some false)) cont lo
      | some true => dtComposeUnderRestr ρ₂ (Function.update ρ_path i (some true)) cont hi
      | none =>
        .node i
          (dtComposeUnderRestr ρ₂ (Function.update ρ_path i (some false)) cont lo)
          (dtComposeUnderRestr ρ₂ (Function.update ρ_path i (some true)) cont hi)

/-- Depth bound for `dtComposeUnderRestr` in terms of `T.depth` and leaf depths. -/
theorem dtComposeUnderRestr_depth_le {n : ℕ} (ρ₂ : Restriction n)
    (cont : Restriction n → DecisionTree n) (d : ℕ) :
    ∀ (T : DecisionTree n) (ρ_path : Restriction n) (pl : List (Literal n)),
      (∀ leaf ∈ dtLeavesAux T ρ_path pl, (cont leaf.1).depth ≤ d) →
      (dtComposeUnderRestr ρ₂ ρ_path cont T).depth ≤ T.depth + d := by
  intro T
  induction T with
  | leaf b =>
    intro ρ_path pl hcont
    dsimp only [dtComposeUnderRestr, Cslib.DecisionTree.depth]
    have hmem : (ρ_path, pl) ∈ dtLeavesAux (.leaf b) ρ_path pl := by simp
    simpa using hcont (ρ_path, pl) hmem
  | node i lo hi ihlo ihhi =>
    intro ρ_path pl hcont
    dsimp only [dtComposeUnderRestr] at hcont ⊢
    rw [dtLeavesAux_node] at hcont
    cases hρ : ρ_path i with
    | some b =>
      rw [hρ] at hcont
      cases b
      · have h := ihlo ρ_path pl hcont
        simp only [Cslib.DecisionTree.depth_node]; omega
      · have h := ihhi ρ_path pl hcont
        simp only [Cslib.DecisionTree.depth_node]; omega
    | none =>
      rw [hρ] at hcont
      have hlo : ∀ leaf ∈ dtLeavesAux lo (Function.update ρ_path i (some false)) ((i, false) :: pl),
          (cont leaf.1).depth ≤ d :=
        fun leaf hl => hcont leaf (List.mem_append_left _ hl)
      have hhi : ∀ leaf ∈ dtLeavesAux hi (Function.update ρ_path i (some true)) ((i, true) :: pl),
          (cont leaf.1).depth ≤ d :=
        fun leaf hl => hcont leaf (List.mem_append_right _ hl)
      cases ρ₂ i with
      | some b =>
        cases b
        · have h := ihlo (Function.update ρ_path i (some false)) ((i, false) :: pl) hlo
          simp only [Cslib.DecisionTree.depth_node]; omega
        · have h := ihhi (Function.update ρ_path i (some true)) ((i, true) :: pl) hhi
          simp only [Cslib.DecisionTree.depth_node]; omega
      | none =>
        have h1 := ihlo (Function.update ρ_path i (some false)) ((i, false) :: pl) hlo
        have h2 := ihhi (Function.update ρ_path i (some true)) ((i, true) :: pl) hhi
        simp only [Cslib.DecisionTree.depth_node]; omega

/-- Evaluation correctness of `dtComposeUnderRestr`: if `cont leaf.1` computes
`restrictFunc (restrictFunc f (compRestr ρ₁ leaf.1)) ρ₂` at every leaf, then
`dtComposeUnderRestr ρ₂ (fun _ => none) cont T` computes `restrictFunc f (compRestr ρ₁ ρ₂)`. -/
theorem dtComposeUnderRestr_eval_eq {n : ℕ} (ρ₁ ρ₂ : Restriction n) (f : BoolFunc n)
    (cont : Restriction n → DecisionTree n) :
    ∀ (T : DecisionTree n) (ρ_path : Restriction n) (pl : List (Literal n)),
      (∀ leaf ∈ dtLeavesAux T ρ_path pl,
        (cont leaf.1).Computes (restrictFunc (restrictFunc f (compRestr ρ₁ leaf.1)) ρ₂)) →
      ∀ x : Assignment n,
        (∀ i : Fin n, ∀ b : Bool, ρ_path i = some b → ρ₂.fill x i = b) →
        (dtComposeUnderRestr ρ₂ ρ_path cont T).eval x = restrictFunc f (compRestr ρ₁ ρ₂) x := by
  intro T
  induction T with
  | leaf b =>
    intro ρ_path pl hcont x hagree
    dsimp only [dtComposeUnderRestr]
    have hmem : (ρ_path, pl) ∈ dtLeavesAux (.leaf b) ρ_path pl := by simp
    rw [hcont (ρ_path, pl) hmem x]
    simp only [restrictFunc_eval]
    rw [← fill_compRestr, compRestr_assoc, fill_compRestr]
    have hfill : (compRestr ρ_path ρ₂).fill x = ρ₂.fill x := by
      funext i
      simp only [Cslib.BitString.PartialAssignment.fill, compRestr_eval]
      cases hρ : ρ_path i with
      | none => rfl
      | some c => exact (hagree i c hρ).symm
    rw [hfill, ← fill_compRestr]
  | node i lo hi ihlo ihhi =>
    intro ρ_path pl hcont x hagree
    dsimp only [dtComposeUnderRestr] at hcont ⊢
    rw [dtLeavesAux_node] at hcont
    cases hρ : ρ_path i with
    | some b =>
      rw [hρ] at hcont
      cases b
      · exact ihlo ρ_path pl hcont x hagree
      · exact ihhi ρ_path pl hcont x hagree
    | none =>
      rw [hρ] at hcont
      have hlo : ∀ leaf ∈ dtLeavesAux lo (Function.update ρ_path i (some false)) ((i, false) :: pl),
          (cont leaf.1).Computes (restrictFunc (restrictFunc f (compRestr ρ₁ leaf.1)) ρ₂) :=
        fun leaf hl => hcont leaf (List.mem_append_left _ hl)
      have hhi : ∀ leaf ∈ dtLeavesAux hi (Function.update ρ_path i (some true)) ((i, true) :: pl),
          (cont leaf.1).Computes (restrictFunc (restrictFunc f (compRestr ρ₁ leaf.1)) ρ₂) :=
        fun leaf hl => hcont leaf (List.mem_append_right _ hl)
      cases hρ₂ : ρ₂ i with
      | some b =>
        cases b
        · refine ihlo (Function.update ρ_path i (some false)) ((i, false) :: pl) hlo x ?_
          intro j c hj
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Option.some.injEq] at hj
            subst hj
            simp [Cslib.BitString.PartialAssignment.fill, hρ₂]
          · rw [Function.update_of_ne hji] at hj
            exact hagree j c hj
        · refine ihhi (Function.update ρ_path i (some true)) ((i, true) :: pl) hhi x ?_
          intro j c hj
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Option.some.injEq] at hj
            subst hj
            simp [Cslib.BitString.PartialAssignment.fill, hρ₂]
          · rw [Function.update_of_ne hji] at hj
            exact hagree j c hj
      | none =>
        simp only [Cslib.DecisionTree.eval_node]
        cases hxi : x i
        · simp only [Bool.cond_false]
          refine ihlo (Function.update ρ_path i (some false)) ((i, false) :: pl) hlo x ?_
          intro j c hj
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Option.some.injEq] at hj
            subst hj
            simp [Cslib.BitString.PartialAssignment.fill, hρ₂, hxi]
          · rw [Function.update_of_ne hji] at hj
            exact hagree j c hj
        · simp only [Bool.cond_true]
          refine ihhi (Function.update ρ_path i (some true)) ((i, true) :: pl) hhi x ?_
          intro j c hj
          by_cases hji : j = i
          · subst hji
            simp only [Function.update_self, Option.some.injEq] at hj
            subst hj
            simp [Cslib.BitString.PartialAssignment.fill, hρ₂, hxi]
          · rw [Function.update_of_ne hji] at hj
            exact hagree j c hj

/-! ### Converting Depth-2 `AC0Formula n 2` to a Normalized DNF up to Global Negation -/

/-- Convert a depth-1 `AC0Formula n 1` into a `DNF n` of size and term width bounded by its size. -/
private def depth1ToDNF {n : ℕ} : AC0Formula n 1 → DNF n
  | .base (.const false) => []
  | .base (.const true) => [[]]
  | .base (.lit l) => [[l]]
  | .bigAnd bs =>
    if bs.any (fun b => match b with | .const false => true | _ => false) then
      []
    else
      [bs.filterMap fun b => match b with | .lit l => some l | .const _ => none]
  | .bigOr bs =>
    if bs.any (fun b => match b with | .const true => true | _ => false) then
      [[]]
    else
      bs.filterMap fun b => match b with | .lit l => some [l] | .const _ => none

private theorem depth1ToDNF_spec {n : ℕ} (c : AC0Formula n 1) :
    (depth1ToDNF c).length ≤ c.size ∧
    (∀ T ∈ depth1ToDNF c, T.length ≤ c.size) ∧
    ∀ x : Assignment n, Cslib.Logic.PL.DNF.eval x (depth1ToDNF c) = c.eval x := by
  have hsum_base : ∀ bs : List (AC0Formula n 0),
      (bs.map (@AC0Formula.size n 0)).sum = bs.length := by
    intro bs
    induction bs with
    | nil => rfl
    | cons _ tl ih =>
      change 1 + (tl.map (@AC0Formula.size n 0)).sum = tl.length + 1
      omega
  cases c with
  | base b =>
    cases b with
    | const v =>
      cases v
      · exact ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
      · refine ⟨le_rfl, ?_, fun _ => rfl⟩
        intro T hT; simp only [depth1ToDNF, List.mem_singleton] at hT; subst hT; exact Nat.zero_le _
    | lit l =>
      refine ⟨le_rfl, ?_, fun x => ?_⟩
      · intro T hT; simp only [depth1ToDNF, List.mem_singleton] at hT; subst hT; exact le_rfl
      · simp [depth1ToDNF, Cslib.Logic.PL.DNF.eval, Cslib.Logic.PL.Term.eval]
  | bigAnd bs =>
    have hsize : (@AC0Formula.size n 1 (AC0Layer.bigAnd bs)) = 1 + bs.length := by
      change 1 + (bs.map (@AC0Formula.size n 0)).sum = 1 + bs.length
      rw [hsum_base]
    dsimp only [depth1ToDNF]
    cases hf : bs.any (fun b => match b with | .const false => true | _ => false)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨by rw [hsize]; simp, ?_, fun x => ?_⟩
      · intro T hT
        simp only [List.mem_singleton] at hT
        subst hT
        rw [hsize]
        have hl := List.length_filterMap_le
          (fun b : AC0Base n => match b with | .lit l => some l | .const _ => none) bs
        exact le_trans hl (Nat.le_add_left _ 1)
      · apply Bool.eq_iff_iff.mpr
        rw [Cslib.Logic.PL.DNF.eval_eq_true_iff]
        change (∃ T ∈ [_], Cslib.Logic.PL.Term.eval x T = true) ↔
          bs.all (fun b => AC0Base.eval b x) = true
        simp only [List.mem_singleton, exists_eq_left, Cslib.Logic.PL.Term.eval_eq_true_iff,
          List.mem_filterMap, List.all_eq_true]
        constructor
        · intro h b hb
          cases b with
          | lit l =>
            have hl := h l ⟨.lit l, hb, rfl⟩
            simpa [Cslib.Logic.PL.Literal.eval] using hl
          | const v =>
            cases v
            · exfalso
              have htrue : bs.any (fun b =>
                  match b with | .const false => true | _ => false) = true :=
                List.any_eq_true.mpr ⟨.const false, hb, rfl⟩
              rw [htrue] at hf
              cases hf
            · rfl
        · intro h l hl
          rcases hl with ⟨b, hb, hopt⟩
          cases b with
          | lit l' =>
            simp only [Option.some.injEq] at hopt
            subst hopt
            have hl' := h (.lit l') hb
            simpa [Cslib.Logic.PL.Literal.eval] using hl'
          | const _ => cases hopt
    · simp only [↓reduceIte]
      refine ⟨Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h), fun x => ?_⟩
      change false = bs.all (fun b => AC0Base.eval b x)
      symm
      rw [List.all_eq_false]
      rcases List.any_eq_true.mp hf with ⟨b, hb, hmatch⟩
      cases b with
      | lit _ => cases hmatch
      | const v =>
        cases v
        · exact ⟨.const false, hb, by simp⟩
        · cases hmatch
  | bigOr bs =>
    have hsize : (@AC0Formula.size n 1 (AC0Layer.bigOr bs)) = 1 + bs.length := by
      change 1 + (bs.map (@AC0Formula.size n 0)).sum = 1 + bs.length
      rw [hsum_base]
    dsimp only [depth1ToDNF]
    cases ht : bs.any (fun b => match b with | .const true => true | _ => false)
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨?_, ?_, fun x => ?_⟩
      · rw [hsize]
        have hl := List.length_filterMap_le
          (fun b : AC0Base n => match b with | .lit l => some [l] | .const _ => none) bs
        exact le_trans hl (Nat.le_add_left _ 1)
      · intro T hT
        rcases List.mem_filterMap.mp hT with ⟨b, _, hopt⟩
        cases b with
        | lit l =>
          simp only [Option.some.injEq] at hopt
          subst hopt
          simp [hsize]
        | const _ => cases hopt
      · apply Bool.eq_iff_iff.mpr
        rw [Cslib.Logic.PL.DNF.eval_eq_true_iff]
        change (∃ T ∈ bs.filterMap _, Cslib.Logic.PL.Term.eval x T = true) ↔
          bs.any (fun b => AC0Base.eval b x) = true
        simp only [List.mem_filterMap, List.any_eq_true]
        constructor
        · rintro ⟨T, ⟨b, hb, hopt⟩, hTev⟩
          cases b with
          | lit l =>
            simp only [Option.some.injEq] at hopt
            subst hopt
            refine ⟨.lit l, hb, ?_⟩
            simpa [Cslib.Logic.PL.Term.eval] using hTev
          | const _ => cases hopt
        · rintro ⟨b, hb, hbev⟩
          cases b with
          | lit l =>
            exact ⟨[l], ⟨.lit l, hb, rfl⟩,
              by simpa [Cslib.Logic.PL.Term.eval] using hbev⟩
          | const v =>
            cases v
            · cases hbev
            · exfalso
              have htrue : bs.any (fun b =>
                  match b with | .const true => true | _ => false) = true :=
                List.any_eq_true.mpr ⟨.const true, hb, rfl⟩
              rw [htrue] at ht
              cases ht
    · simp only [↓reduceIte]
      refine ⟨by rw [hsize]; simp, ?_, fun x => ?_⟩
      · intro T hT
        simp only [List.mem_singleton] at hT
        subst hT
        exact Nat.zero_le _
      · change true = bs.any (fun b => AC0Base.eval b x)
        symm
        rcases List.any_eq_true.mp ht with ⟨b, hb, hmatch⟩
        cases b with
        | lit _ => cases hmatch
        | const v =>
          cases v
          · cases hmatch
          · exact List.any_eq_true.mpr ⟨.const true, hb, rfl⟩

private theorem size_negAC0Formula {n : ℕ} :
    ∀ {d : ℕ} (F : AC0Formula n d), (negAC0Formula F).size = F.size
  | 0, _ => rfl
  | _ + 1, .base _ => rfl
  | _ + 1, .bigOr cs => by
    change 1 + ((cs.map negAC0Formula).map AC0Formula.size).sum = 1 + (cs.map AC0Formula.size).sum
    rw [List.map_map]
    congr 2
    refine List.map_congr_left fun c _ => size_negAC0Formula c
  | _ + 1, .bigAnd cs => by
    change 1 + ((cs.map negAC0Formula).map AC0Formula.size).sum = 1 + (cs.map AC0Formula.size).sum
    rw [List.map_map]
    congr 2
    refine List.map_congr_left fun c _ => size_negAC0Formula c

/-- Every depth-2 `AC0Formula n 2` equals (up to global negation) a normalized variable-nodup
`G : DNF n` with `G.length ≤ F.size` and `∀ T ∈ G, T.length ≤ F.size`. -/
theorem ac0Formula_depth2_to_normDNF {n : ℕ} (F : AC0Formula n 2) :
    ∃ (neg : Bool) (G : DNF n),
      G.length ≤ F.size ∧
      (∀ T ∈ G, T.length ≤ F.size) ∧
      (∀ T ∈ G, (T.map litVar).Nodup) ∧
      ∀ x : Assignment n, F.eval x = xor neg (Cslib.Logic.PL.DNF.eval x G) := by
  have hbigOr : ∀ cs : List (AC0Formula n 1),
      let G := normDNF (cs.flatMap depth1ToDNF)
      G.length ≤ (@AC0Formula.size n 2 (AC0Layer.bigOr cs)) ∧
      (∀ T ∈ G, T.length ≤ (@AC0Formula.size n 2 (AC0Layer.bigOr cs))) ∧
      (∀ T ∈ G, (T.map litVar).Nodup) ∧
      ∀ x : Assignment n,
        (@AC0Formula.eval n 2 (AC0Layer.bigOr cs) x) = Cslib.Logic.PL.DNF.eval x G := by
    intro cs G
    have hflat_len : (cs.flatMap depth1ToDNF).length ≤ (cs.map (@AC0Formula.size n 1)).sum := by
      rw [List.length_flatMap]
      induction cs with
      | nil => simp
      | cons c tl ih =>
        simp only [List.map_cons, List.sum_cons]
        exact Nat.add_le_add (depth1ToDNF_spec c).1 ih
    have hsize_eq : (@AC0Formula.size n 2 (AC0Layer.bigOr cs)) =
        1 + (cs.map (@AC0Formula.size n 1)).sum := rfl
    refine ⟨?_, ?_, fun _ hT => nodup_of_mem_normDNF hT, fun x => ?_⟩
    · exact le_trans (length_normDNF_le _) (by omega)
    · intro T hT
      have hmem_raw : ∃ T₀ ∈ cs.flatMap depth1ToDNF, T = dedupTermVars T₀ := by
        dsimp only [G] at hT
        rw [normDNF_eq_map_filter] at hT
        rcases List.mem_map.mp hT with ⟨T₀, hT₀f, rfl⟩
        exact ⟨T₀, (List.mem_filter.mp hT₀f).1, rfl⟩
      rcases hmem_raw with ⟨T₀, hT₀, rfl⟩
      rcases List.mem_flatMap.mp hT₀ with ⟨c, hc, hT₀c⟩
      have hc_le : c.size ≤ (cs.map (@AC0Formula.size n 1)).sum :=
        List.le_sum_of_mem (List.mem_map_of_mem hc)
      exact le_trans (dedupTermVars_length_le T₀)
        (le_trans ((depth1ToDNF_spec c).2.1 T₀ hT₀c) (by omega))
    · have heval_norm := congrFun (eval_normDNF (cs.flatMap depth1ToDNF)) x
      change (@AC0Formula.eval n 2 (AC0Layer.bigOr cs) x) = Cslib.Logic.PL.DNF.eval x G
      rw [show Cslib.Logic.PL.DNF.eval x G =
        Cslib.Logic.PL.DNF.eval x (cs.flatMap depth1ToDNF) from heval_norm]
      apply Bool.eq_iff_iff.mpr
      change cs.any (fun c => c.eval x) = true ↔
        Cslib.Logic.PL.DNF.eval x (cs.flatMap depth1ToDNF) = true
      rw [List.any_eq_true, Cslib.Logic.PL.DNF.eval_eq_true_iff]
      constructor
      · rintro ⟨c, hc, hce⟩
        rw [← (depth1ToDNF_spec c).2.2 x, Cslib.Logic.PL.DNF.eval_eq_true_iff] at hce
        rcases hce with ⟨T, hT, hTe⟩
        exact ⟨T, List.mem_flatMap.mpr ⟨c, hc, hT⟩, hTe⟩
      · rintro ⟨T, hT, hTe⟩
        rcases List.mem_flatMap.mp hT with ⟨c, hc, hTc⟩
        refine ⟨c, hc, ?_⟩
        rw [← (depth1ToDNF_spec c).2.2 x, Cslib.Logic.PL.DNF.eval_eq_true_iff]
        exact ⟨T, hTc, hTe⟩
  cases F with
  | base b =>
    cases b with
    | const v =>
      cases v
      · exact ⟨false, [], Nat.zero_le _, fun _ h => False.elim (List.not_mem_nil h),
          fun _ h => False.elim (List.not_mem_nil h), fun _ => rfl⟩
      · refine ⟨false, [[]], le_rfl, ?_, ?_, fun _ => rfl⟩
        · intro T hT; simp only [List.mem_singleton] at hT; subst hT; exact Nat.zero_le _
        · intro T hT; simp only [List.mem_singleton] at hT; subst hT; simp
    | lit l =>
      refine ⟨false, [[l]], le_rfl, ?_, ?_, fun x => ?_⟩
      · intro T hT; simp only [List.mem_singleton] at hT; subst hT; exact le_rfl
      · intro T hT; simp only [List.mem_singleton] at hT; subst hT; simp
      · simp [Cslib.Logic.PL.DNF.eval, Cslib.Logic.PL.Term.eval]
  | bigOr cs =>
    obtain ⟨hl, hw, hnd, hev⟩ := hbigOr cs
    exact ⟨false, normDNF (cs.flatMap depth1ToDNF), hl, hw, hnd, fun x => by
      rw [hev x]; simp⟩
  | bigAnd cs =>
    let cs' := cs.map negAC0Formula
    let F_and : AC0Formula n 2 := AC0Layer.bigAnd cs
    obtain ⟨hl, hw, hnd, hev⟩ := hbigOr cs'
    have hsize_neg : (@AC0Formula.size n 2 (AC0Layer.bigOr cs')) =
        (@AC0Formula.size n 2 (AC0Layer.bigAnd cs)) := by
      have h := size_negAC0Formula F_and
      simpa [F_and, cs'] using h
    refine ⟨true, normDNF (cs'.flatMap depth1ToDNF), by rwa [← hsize_neg],
      fun T hT => by rw [← hsize_neg]; exact hw T hT, hnd, fun x => ?_⟩
    have hneg := eval_negAC0Formula F_and x
    have hneg' : (@AC0Formula.eval n 2 (AC0Layer.bigOr cs') x) =
        !(@AC0Formula.eval n 2 (AC0Layer.bigAnd cs) x) := by
      simpa [F_and, cs'] using hneg
    rw [hev x] at hneg'
    rw [Bool.true_xor, hneg', Bool.not_not]


end Papers.arxiv_2301_10102
