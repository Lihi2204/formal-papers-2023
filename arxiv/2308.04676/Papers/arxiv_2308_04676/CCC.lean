module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hongyang Xiao, Xiwang Cao, "New
   Constructions of Mutually Orthogonal Complementary Sets and Z-Complementary Code Sets Based
   on Extended Boolean Functions", arXiv:2308.04676 (v1), https://arxiv.org/abs/2308.04676v1.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2308_04676.CCCDiff

/-!
# Direct Construction of Complete Complementary Codes (`arXiv:2308.04676v1`, Theorem 4.1)

This module proves the $q$-ary Complete Complementary Code (CCC) construction from Section 4 of
Hongyang Xiao and Xiwang Cao, *"New Constructions of Mutually Orthogonal Complementary Sets and
Z-Complementary Code Sets Based on Extended Boolean Functions"* (`arXiv:2308.04676v1`).

## Main declarations

* `Papers.arxiv_2308_04676.ccc_aux`: general $q$-ary $(q^d, q^d, q^m)$-CCC property for
  `cccMemberEBFWithScale` under unit quadratic path coefficients
  $a_{\alpha,\beta} \in (\mathbb{Z}/q\mathbb{Z})^\times$ and unit terminal-vertex multiplier
  $b \in (\mathbb{Z}/q\mathbb{Z})^\times$.
* `Papers.arxiv_2308_04676.theorem_4_1_ccc`: the sequence-set family `cccCodeSet` forms a $q$-ary
  $(q^d, q^d, q^m)$-CCC.

## Source correspondence

* `cc.tex` (`arXiv:2308.04676v1`, Section 4):
  - Theorem 4.1 (`\label{8}`, lines 319–362): `ccc_aux`, `theorem_4_1_ccc`.

## Formalization Notes

None.
-/

public section

open scoped BigOperators

namespace Papers.arxiv_2308_04676

section Section4CCC

/-- General $(q^d, q^d, q^m)$-CCC property for `cccMemberEBFWithScale` with unit terminal-vertex
multiplier $b \in (\mathbb{Z}/q\mathbb{Z})^\times$. -/
theorem ccc_aux {q m d : ℕ} [NeZero q] (hq : 2 ≤ q)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (ha : ∀ α β, IsUnit (a α β))
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ b : ZMod q) (hb : IsUnit b) :
    IsCCC q (q ^ d) (q ^ m)
      (fun p n ↦ ebfSeq q m (q ^ m)
        (cccMemberEBFWithScale q m d len hlen π a h h₀ b p n)) := by
  classical
  let F : Fin (q ^ d) → Fin (q ^ d) → Fin (q ^ m) → ZMod q := fun p n ↦
    ebfSeq q m (q ^ m) (cccMemberEBFWithScale q m d len hlen π a h h₀ b p n)
  change IsCCC q (q ^ d) (q ^ m) F
  rw [isCCC_iff]
  refine IsMOCS.of_pos ?_ ?_
  · intro p p' hpp'
    rw [setCrossCorr_zero]
    have hex_α : ∃ α₀ : Fin d,
        qDigits q d p.val α₀ ≠
          qDigits q d p'.val α₀ := by
      by_contra hall
      push Not at hall
      have hp_eq : p = p' := by
        apply Fin.ext
        apply eq_of_qDigit_eq (q := q) (by omega)
        intro k
        by_cases hkd : k < d
        · have hk' := hall ⟨k, hkd⟩
          simpa only [qDigits_apply] using hk'
        · have hpow : q ^ d ≤ q ^ k := Nat.pow_le_pow_right (by omega) (by omega)
          rw [qDigit_eq_zero_of_lt (lt_of_lt_of_le p.isLt hpow),
            qDigit_eq_zero_of_lt (lt_of_lt_of_le p'.isLt hpow)]
      exact hpp' hp_eq
    rcases hex_α with ⟨α₀, hα₀⟩
    refine Finset.sum_eq_zero fun n _ ↦ ?_
    let s₀ := π ⟨α₀, ⟨len α₀ - 1, by have := hlen α₀; omega⟩⟩
    have hdvd_L : q ^ (s₀.val + 1) ∣ q ^ m := Nat.pow_dvd_pow q s₀.isLt
    let g : ExtendedBooleanFun q m := fun x ↦
      b * (∑ α : Fin d, if α = α₀ then 0 else
        qDigits q d p.val α *
          x (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) -
      b * (∑ α : Fin d, if α = α₀ then 0 else
        qDigits q d p'.val α *
          x (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩))
    have hg : ∀ x y : Fin m → ZMod q, (∀ s' : Fin m, s' ≠ s₀ → x s' = y s') → g x = g y := by
      intro x y hxy
      dsimp only [g]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        split_ifs with hα
        · rfl
        · have hne : π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩ ≠ s₀ := by
            intro heq
            exact hα (Sigma.ext_iff.mp (π.injective heq)).1
          rw [hxy _ hne]
      · congr 1
        refine Finset.sum_congr rfl fun α _ ↦ ?_
        split_ifs with hα
        · rfl
        · have hne : π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩ ≠ s₀ := by
            intro heq
            exact hα (Sigma.ext_iff.mp (π.injective heq)).1
          rw [hxy _ hne]
    let coeff := b * (qDigits q d p.val α₀ -
      qDigits q d p'.val α₀)
    have hcoeff : coeff ≠ 0 := by
      dsimp only [coeff]
      exact hb.mul_right_eq_zero.not.mpr (sub_ne_zero.mpr hα₀)
    have hseq_eq : ∀ i : Fin (q ^ m),
        F p n i - F p' n i =
        ebfSeq q m (q ^ m) (fun x ↦ coeff * x s₀ + g x) i := by
      intro i
      dsimp only [F]
      rw [ebfSeq_apply, ebfSeq_apply,
        ebfSeq_apply, cccMemberEBFWithScale_apply,
        cccMemberEBFWithScale_apply]
      dsimp only [coeff, g, s₀]
      have hsplit_sum : ∀ q₀ : Fin (q ^ d),
          (∑ α : Fin d, qDigits q d q₀.val α *
            qDigits q m i.val
              (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) =
          qDigits q d q₀.val α₀ *
            qDigits q m i.val
              (π ⟨α₀, ⟨len α₀ - 1, by have := hlen α₀; omega⟩⟩) +
          ∑ α : Fin d, if α = α₀ then 0 else
            qDigits q d q₀.val α *
              qDigits q m i.val
                (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩) := by
        intro q₀
        have h1 : (∑ α : Fin d, qDigits q d q₀.val α *
            qDigits q m i.val
              (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) =
            (∑ α : Fin d, if α = α₀ then
              qDigits q d q₀.val α *
                qDigits q m i.val
                  (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩) else 0) +
            (∑ α : Fin d, if α = α₀ then 0 else
              qDigits q d q₀.val α *
                qDigits q m i.val
                  (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun α _ ↦ ?_
          split_ifs <;> simp
        rw [h1]
        simp [Finset.sum_ite_eq']
      rw [hsplit_sum p, hsplit_sum p']
      ring
    simp_rw [hseq_eq]
    exact sum_phaseChar_ebfSeq_eq_zero (by omega) (le_refl _) s₀ hdvd_L
      coeff hcoeff g hg
  · intro p p' τ hτ0 hτL
    rw [setCrossCorr_def]
    let τ' := τ.toNat
    have hτeq : τ = (τ' : ℤ) := by omega
    have hτ'0 : 0 < τ' := by omega
    have hτ'L : τ' < q ^ m := by omega
    rw [hτeq]
    let eval : Fin (q ^ d) → Fin (q ^ d) → ℕ → ZMod q := fun p₀ n₀ i ↦
      cccMemberEBFWithScale q m d len hlen π a h h₀ b p₀ n₀ (qDigits q m i)
    have hterm_n : ∀ n : Fin (q ^ d),
        aperiodicCrossCorr q (q ^ m) (F p n) (F p' n) (τ' : ℤ) =
        ∑ i ∈ Finset.range (q ^ m - τ'),
          if i + τ' < q ^ m then
            phaseChar q (eval p n i - eval p' n (i + τ'))
          else 0 := by
      intro n
      rw [aperiodicCrossCorr_of_nonneg _ _ (Int.natCast_nonneg τ')]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      by_cases hi : i + τ' < q ^ m
      · have hi' : i + (τ' : ℤ).toNat < q ^ m := hi
        rw [dite_eq_left hi', ite_eq_left hi]
        dsimp only [F, eval]
        rw [ebfSeq_apply, ebfSeq_apply]
        rfl
      · have hi' : ¬ (i + (τ' : ℤ).toNat < q ^ m) := hi
        rw [dite_eq_right hi', ite_eq_right hi]
    simp_rw [hterm_n]
    let P : ℕ → Prop := fun i ↦
      ∀ α : Fin d, qDigit q i (π ⟨α, ⟨0, hlen α⟩⟩).val =
        qDigit q (i + τ') (π ⟨α, ⟨0, hlen α⟩⟩).val
    let S₁ := (Finset.range (q ^ m - τ')).filter (fun i ↦ ¬ P i)
    let S₂ := (Finset.range (q ^ m - τ')).filter P
    have hsplit_i : ∀ n : Fin (q ^ d),
        (∑ i ∈ Finset.range (q ^ m - τ'),
          if i + τ' < q ^ m then
            phaseChar q (eval p n i - eval p' n (i + τ'))
          else 0) =
        (∑ i ∈ S₁, phaseChar q (eval p n i - eval p' n (i + τ'))) +
        (∑ i ∈ S₂, phaseChar q (eval p n i - eval p' n (i + τ'))) := by
      intro n
      rw [← Finset.sum_filter_not_add_sum_filter (Finset.range (q ^ m - τ')) P]
      congr 1
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [ite_eq_left (by omega)]
      · refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rw [ite_eq_left (by omega)]
    simp_rw [hsplit_i, Finset.sum_add_distrib]
    have hsum1 : (∑ n : Fin (q ^ d), ∑ i ∈ S₁,
        phaseChar q (eval p n i - eval p' n (i + τ'))) = 0 := by
      rw [Finset.sum_comm]
      refine Finset.sum_eq_zero fun i hi ↦ ?_
      rw [Finset.mem_filter, Finset.mem_range] at hi
      let j := i + τ'
      have hnot : ¬ P i := hi.2
      dsimp only [P] at hnot
      push Not at hnot
      rcases hnot with ⟨α₀, hne⟩
      let diff := qDigit q i (π ⟨α₀, ⟨0, hlen α₀⟩⟩).val -
        qDigit q j (π ⟨α₀, ⟨0, hlen α₀⟩⟩).val
      have hdiff : diff ≠ 0 := sub_ne_zero.mpr hne
      have hstep : ∀ (n : Fin (q ^ d)) (t : ZMod q),
          (eval p ⟨qShiftDigit q d n.val α₀ t,
            qShiftDigit_lt (by omega) α₀ t⟩ i -
           eval p' ⟨qShiftDigit q d n.val α₀ t,
            qShiftDigit_lt (by omega) α₀ t⟩ j) =
          (eval p n i - eval p' n j) + diff * t := by
        intro n t
        dsimp only [eval]
        rw [cccMemberEBFWithScale_apply, cccMemberEBFWithScale_apply,
          cccMemberEBFWithScale_apply, cccMemberEBFWithScale_apply]
        dsimp only
        have h1 : (∑ α : Fin d,
            qDigits q d
              (qShiftDigit q d n.val α₀ t) α *
              qDigits q m i (π ⟨α, ⟨0, hlen α⟩⟩)) -
            (∑ α : Fin d,
            qDigits q d
              (qShiftDigit q d n.val α₀ t) α *
              qDigits q m j (π ⟨α, ⟨0, hlen α⟩⟩)) =
            ((∑ α : Fin d,
              qDigits q d n.val α *
                qDigits q m i (π ⟨α, ⟨0, hlen α⟩⟩)) -
             (∑ α : Fin d,
              qDigits q d n.val α *
                qDigits q m j (π ⟨α, ⟨0, hlen α⟩⟩))) +
            diff * t := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          have hterm : ∀ α : Fin d,
              (qDigits q d
                (qShiftDigit q d n.val α₀ t) α *
                  qDigits q m i (π ⟨α, ⟨0, hlen α⟩⟩) -
               qDigits q d
                (qShiftDigit q d n.val α₀ t) α *
                  qDigits q m j (π ⟨α, ⟨0, hlen α⟩⟩)) =
              (qDigits q d n.val α *
                qDigits q m i (π ⟨α, ⟨0, hlen α⟩⟩) -
               qDigits q d n.val α *
                qDigits q m j (π ⟨α, ⟨0, hlen α⟩⟩)) +
              if α = α₀ then diff * t else 0 := by
            intro α
            by_cases hα : α = α₀
            · subst hα
              simp only [qDigits_apply,
                qDigit_qShiftDigit_self (by omega) α t, ite_true]
              dsimp only [diff]
              ring
            · simp only [qDigits_apply,
                qDigit_qShiftDigit_ne (by omega) hα t, ite_eq_right hα,
                add_zero]
          simp_rw [hterm, Finset.sum_add_distrib]
          simp [Finset.sum_ite_eq']
        calc
          _ = (cccBaseEBF q m d len π a h h₀ (qDigits q m i) -
               cccBaseEBF q m d len π a h h₀ (qDigits q m j)) +
              ((∑ α : Fin d,
                qDigits q d
                  (qShiftDigit q d n.val α₀ t) α *
                  qDigits q m i (π ⟨α, ⟨0, hlen α⟩⟩)) -
               (∑ α : Fin d,
                qDigits q d
                  (qShiftDigit q d n.val α₀ t) α *
                  qDigits q m j (π ⟨α, ⟨0, hlen α⟩⟩))) +
              b * ((∑ α : Fin d, qDigits q d p.val α *
                qDigits q m i
                  (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩)) -
               (∑ α : Fin d, qDigits q d p'.val α *
                qDigits q m j
                  (π ⟨α, ⟨len α - 1, by have := hlen α; omega⟩⟩))) := by ring
          _ = _ := by
            rw [h1]
            ring
      set S_n := ∑ n : Fin (q ^ d),
        phaseChar q (eval p n i - eval p' n j)
      have hmul : ∀ t : ZMod q, phaseChar q (diff * t) * S_n = S_n := by
        intro t
        rw [Finset.mul_sum]
        refine Finset.sum_bij'
          (fun n _ ↦ ⟨qShiftDigit q d n.val α₀ t,
            qShiftDigit_lt (by omega) α₀ t⟩)
          (fun n _ ↦ ⟨qShiftDigit q d n.val α₀ (-t),
            qShiftDigit_lt (by omega) α₀ (-t)⟩)
          (fun _ _ ↦ Finset.mem_univ _) (fun _ _ ↦ Finset.mem_univ _)
          (fun n _ ↦ Fin.ext (by
            dsimp
            rw [qShiftDigit_add (by omega), add_neg_cancel,
              qShiftDigit_zero n.isLt]))
          (fun n _ ↦ Fin.ext (by
            dsimp
            rw [qShiftDigit_add (by omega), neg_add_cancel,
              qShiftDigit_zero n.isLt]))
          (fun n _ ↦ by
            rw [hstep n t, ← phaseChar_add, add_comm])
      have hsum_q : (∑ t : ZMod q, phaseChar q (diff * t)) * S_n =
          (q : ℂ) * S_n := by
        rw [Finset.sum_mul]
        have hconst : (∑ x : ZMod q, S_n) = (q : ℂ) * S_n := by
          simp [Finset.card_univ, ZMod.card]
        rw [← hconst]
        exact Finset.sum_congr rfl fun t _ ↦ hmul t
      rw [sum_phaseChar_mul_eq_zero hdiff, zero_mul] at hsum_q
      have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne q)
      exact (mul_eq_zero.mp hsum_q.symm).resolve_left hq0
    have hsum2 : (∑ n : Fin (q ^ d), ∑ i ∈ S₂,
        phaseChar q (eval p n i - eval p' n (i + τ'))) = 0 := by
      refine Finset.sum_eq_zero fun n _ ↦ ?_
      let hfd_of : ∀ i ∈ S₂, Σ' p₀ : (Σ α : Fin d, Fin (len α)),
          0 < p₀.2.val ∧
          (∀ α : Fin d, α < p₀.1 → ∀ β : Fin (len α),
            qDigit q i (π ⟨α, β⟩).val =
              qDigit q (i + τ') (π ⟨α, β⟩).val) ∧
          (∀ β : Fin (len p₀.1), β < p₀.2 →
            qDigit q i (π ⟨p₀.1, β⟩).val =
              qDigit q (i + τ') (π ⟨p₀.1, β⟩).val) ∧
          qDigit q i (π p₀).val ≠
            qDigit q (i + τ') (π p₀).val := by
        intro i hi
        rw [Finset.mem_filter, Finset.mem_range] at hi
        exact cccFirstDiff hq len hlen π i (i + τ') (by omega)
          (by omega) (by omega) hi.2
      let base : ℕ → ℕ := fun i ↦
        if hi : i ∈ S₂ then
          let fd := hfd_of i hi
          let s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
          qShiftDigit q m i s_star (-(qDigit q i s_star.val))
        else 0
      let S₂_base := S₂.filter (fun i ↦ base i = i)
      have hshift_mem : ∀ (i : ℕ) (hi : i ∈ S₂) (t : ZMod q),
          let fd := hfd_of i hi
          let s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
          qShiftDigit q m i s_star t ∈ S₂ := by
        intro i hi t fd s_star
        rw [Finset.mem_filter, Finset.mem_range] at hi
        rcases hi with ⟨hiL, hagree_lo⟩
        let j := i + τ'
        have hi_m : i < q ^ m := by omega
        have hj_m : j < q ^ m := by omega
        have hagree_star : qDigit q i s_star.val =
            qDigit q j s_star.val :=
          fd.2.2.2.1 ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩
            (Fin.mk_lt_mk.mpr (Nat.sub_lt fd.2.1 Nat.one_pos))
        have hj'_eq : qShiftDigit q m j s_star t =
            qShiftDigit q m i s_star t + τ' := by
          have hint := qShiftDigit_sub_eq_of_qDigit_eq
            hi_m hj_m s_star hagree_star t
          omega
        have hj'_lt : qShiftDigit q m j s_star t < q ^ m :=
          qShiftDigit_lt (by omega) s_star t
        rw [Finset.mem_filter, Finset.mem_range]
        refine ⟨by omega, fun α ↦ ?_⟩
        rw [← hj'_eq]
        by_cases hα : π ⟨α, ⟨0, hlen α⟩⟩ = s_star
        · rw [hα, qDigit_qShiftDigit_self (by omega),
            qDigit_qShiftDigit_self (by omega), hagree_star]
        · rw [qDigit_qShiftDigit_ne (by omega) hα,
            qDigit_qShiftDigit_ne (by omega) hα]
          exact hagree_lo α
      have hshift_fd : ∀ (i : ℕ) (hi : i ∈ S₂) (t : ZMod q),
          let fd := hfd_of i hi
          let s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
          (hfd_of (qShiftDigit q m i s_star t)
            (hshift_mem i hi t)).1 = fd.1 := by
        intro i hi t fd s_star
        have hi_mem := hi
        rw [Finset.mem_filter, Finset.mem_range] at hi_mem
        have hi'_mem := hshift_mem i hi t
        rw [Finset.mem_filter, Finset.mem_range] at hi'_mem
        have hagree_star : qDigit q i s_star.val =
            qDigit q (i + τ') s_star.val :=
          fd.2.2.2.1 ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩
            (Fin.mk_lt_mk.mpr (Nat.sub_lt fd.2.1 Nat.one_pos))
        have hj'_eq : qShiftDigit q m (i + τ') s_star t =
            qShiftDigit q m i s_star t + τ' := by
          have hint := qShiftDigit_sub_eq_of_qDigit_eq
            (by omega) (by omega) s_star hagree_star t
          omega
        have hinv := ccc_firstDiff_shift_invariant hq len hlen π i (i + τ')
          (by omega) (by omega) (by omega) hi_mem.2 t
        dsimp only at hinv
        refine Eq.trans ?_ hinv
        exact cccFirstDiff_fst_congr hq len hlen π rfl hj'_eq.symm _ _ _ _ _ _ _ _
      have hfd_congr : ∀ {x₁ x₂ : ℕ} (hx₁ : x₁ ∈ S₂) (hx₂ : x₂ ∈ S₂),
          x₁ = x₂ → (hfd_of x₁ hx₁).1 = (hfd_of x₂ hx₂).1 := by
        rintro x₁ x₂ hx₁ hx₂ rfl
        rfl
      have pred_coord_congr : ∀ {p₁ p₂ : Σ α : Fin d, Fin (len α)}
          (h₁ : p₁.2.val - 1 < len p₁.1) (h₂ : p₂.2.val - 1 < len p₂.1),
          p₁ = p₂ → π ⟨p₁.1, ⟨p₁.2.val - 1, h₁⟩⟩ = π ⟨p₂.1, ⟨p₂.2.val - 1, h₂⟩⟩ := by
        rintro p₁ p₂ h₁ h₂ rfl
        rfl
      have hcoord_base : ∀ (i : ℕ) (hi : i ∈ S₂) (hbS2 : base i ∈ S₂),
          π ⟨(hfd_of (base i) hbS2).1.1,
            ⟨(hfd_of (base i) hbS2).1.2.val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of (base i) hbS2).1.2.isLt⟩⟩ =
          π ⟨(hfd_of i hi).1.1,
            ⟨(hfd_of i hi).1.2.val - 1,
              Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of i hi).1.2.isLt⟩⟩ := by
        intro i hi hbS2
        set fd := hfd_of i hi
        set s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
        have hbi_eq : base i = qShiftDigit q m i s_star
            (-(qDigit q i s_star.val)) := by
          dsimp only [base]
          rw [dite_eq_left hi]
        have hfd' : (hfd_of (base i) hbS2).1 = fd.1 :=
          (hfd_congr hbS2 (hshift_mem i hi (-(qDigit q i s_star.val)))
            hbi_eq).trans (hshift_fd i hi (-(qDigit q i s_star.val)))
        exact pred_coord_congr _ _ hfd'
      have hbase_mem : ∀ i ∈ S₂, base i ∈ S₂_base := by
        intro i hi
        dsimp only [S₂_base]
        rw [Finset.mem_filter]
        set fd := hfd_of i hi
        set s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
          Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
        have hbase_eq : base i = qShiftDigit q m i s_star
            (-(qDigit q i s_star.val)) := by
          dsimp only [base]
          rw [dite_eq_left hi]
        have hbS2 : base i ∈ S₂ := by
          rw [hbase_eq]
          exact hshift_mem i hi _
        refine ⟨hbS2, ?_⟩
        dsimp only [base]
        rw [dite_eq_left hbS2, hcoord_base i hi hbS2]
        change qShiftDigit q m (base i) s_star
          (-(qDigit q (base i) s_star.val)) = base i
        have hdig_b : qDigit q (base i) s_star.val = 0 := by
          rw [hbase_eq, qDigit_qShiftDigit_self (by omega), add_neg_cancel]
        have hb_m : base i < q ^ m := by
          rw [Finset.mem_filter, Finset.mem_range] at hbS2
          exact Nat.lt_of_lt_of_le hbS2.1 (Nat.sub_le _ _)
        rw [hdig_b, neg_zero, qShiftDigit_zero hb_m]
      have hbij : ∑ i ∈ S₂,
          phaseChar q (eval p n i - eval p' n (i + τ')) =
          ∑ x ∈ S₂_base ×ˢ (Finset.univ : Finset (ZMod q)),
            phaseChar q
              (eval p n (if hx : x.1 ∈ S₂ then
                qShiftDigit q m x.1
                  (π ⟨(hfd_of x.1 hx).1.1,
                    ⟨(hfd_of x.1 hx).1.2.val - 1,
                      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of x.1 hx).1.2.isLt⟩⟩)
                  x.2
                else 0) -
               eval p' n ((if hx : x.1 ∈ S₂ then
                qShiftDigit q m x.1
                  (π ⟨(hfd_of x.1 hx).1.1,
                    ⟨(hfd_of x.1 hx).1.2.val - 1,
                      Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of x.1 hx).1.2.isLt⟩⟩)
                  x.2
                else 0) + τ')) := by
        refine Finset.sum_bij'
          (fun i _ ↦ (base i,
            if hi : i ∈ S₂ then
              qDigit q i
                (π ⟨(hfd_of i hi).1.1,
                  ⟨(hfd_of i hi).1.2.val - 1,
                    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of i hi).1.2.isLt⟩⟩).val
            else 0))
          (fun x _ ↦ if hx : x.1 ∈ S₂ then
            qShiftDigit q m x.1
              (π ⟨(hfd_of x.1 hx).1.1,
                ⟨(hfd_of x.1 hx).1.2.val - 1,
                  Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of x.1 hx).1.2.isLt⟩⟩)
              x.2
            else 0)
          ?_ ?_ ?_ ?_ ?_
        · intro i hi
          exact Finset.mem_product.mpr ⟨hbase_mem i hi, Finset.mem_univ _⟩
        · intro x hx
          rw [Finset.mem_product, Finset.mem_filter] at hx
          rw [dite_eq_left hx.1.1]
          exact hshift_mem x.1 hx.1.1 x.2
        · intro i hi
          have hbS2 : base i ∈ S₂ := (Finset.mem_filter.mp (hbase_mem i hi)).1
          rw [dite_eq_left hbS2, dite_eq_left hi, hcoord_base i hi hbS2]
          set fd := hfd_of i hi
          set s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
          have hbi_eq : base i = qShiftDigit q m i s_star
              (-(qDigit q i s_star.val)) := by
            dsimp only [base]
            rw [dite_eq_left hi]
          rw [hbi_eq, qShiftDigit_add (by omega), neg_add_cancel]
          have hi_m : i < q ^ m := by
            rw [Finset.mem_filter, Finset.mem_range] at hi
            exact Nat.lt_of_lt_of_le hi.1 (Nat.sub_le _ _)
          exact qShiftDigit_zero hi_m s_star
        · intro x hx
          rw [Finset.mem_product, Finset.mem_filter] at hx
          rcases hx with ⟨⟨hxS2, hx_base⟩, _⟩
          rw [dite_eq_left hxS2]
          set fd := hfd_of x.1 hxS2
          set s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
          set y := qShiftDigit q m x.1 s_star x.2
          have hyS2 : y ∈ S₂ := hshift_mem x.1 hxS2 x.2
          rw [dite_eq_left hyS2]
          have hfd' : (hfd_of y hyS2).1 = fd.1 := hshift_fd x.1 hxS2 x.2
          have hcoord : π ⟨(hfd_of y hyS2).1.1,
              ⟨(hfd_of y hyS2).1.2.val - 1,
                Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of y hyS2).1.2.isLt⟩⟩ = s_star :=
            pred_coord_congr _ _ hfd'
          have hy_dig : qDigit q y s_star.val = x.2 := by
            dsimp only [y]
            rw [qDigit_qShiftDigit_self (by omega)]
            have hx_dig0 : qDigit q x.1 s_star.val = 0 := by
              have h1 := congrArg (fun z ↦ qDigit q z s_star.val) hx_base
              have hxb : base x.1 = qShiftDigit q m x.1 s_star
                  (-(qDigit q x.1 s_star.val)) := by
                dsimp only [base]
                rw [dite_eq_left hxS2]
              rw [hxb, qDigit_qShiftDigit_self (by omega), add_neg_cancel] at h1
              exact h1.symm
            rw [hx_dig0, zero_add]
          have hbase_y : base y = x.1 := by
            dsimp only [base]
            rw [dite_eq_left hyS2, hcoord, hy_dig]
            dsimp only [y]
            rw [qShiftDigit_add (by omega), add_neg_cancel]
            have hx_m : x.1 < q ^ m := by
              rw [Finset.mem_filter, Finset.mem_range] at hxS2
              exact Nat.lt_of_lt_of_le hxS2.1 (Nat.sub_le _ _)
            exact qShiftDigit_zero hx_m s_star
          ext
          · exact hbase_y
          · rw [hcoord, hy_dig]
        · intro i hi
          have hbS2 : base i ∈ S₂ := (Finset.mem_filter.mp (hbase_mem i hi)).1
          rw [dite_eq_left hbS2, dite_eq_left hi, hcoord_base i hi hbS2]
          set fd := hfd_of i hi
          set s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1,
            Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
          have hbi_eq : base i = qShiftDigit q m i s_star
              (-(qDigit q i s_star.val)) := by
            dsimp only [base]
            rw [dite_eq_left hi]
          rw [hbi_eq, qShiftDigit_add (by omega), neg_add_cancel]
          have hi_m : i < q ^ m := by
            rw [Finset.mem_filter, Finset.mem_range] at hi
            exact Nat.lt_of_lt_of_le hi.1 (Nat.sub_le _ _)
          rw [qShiftDigit_zero hi_m s_star]
      rw [hbij, Finset.sum_product]
      refine Finset.sum_eq_zero fun i₀ hi₀ ↦ ?_
      rw [Finset.mem_filter] at hi₀
      rcases hi₀ with ⟨hi₀S2, _⟩
      set fd := hfd_of i₀ hi₀S2
      set s_star := π ⟨fd.1.1, ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩⟩
      have hi₀_mem := hi₀S2
      rw [Finset.mem_filter, Finset.mem_range] at hi₀_mem
      have hi₀_m : i₀ < q ^ m := Nat.lt_of_lt_of_le hi₀_mem.1 (Nat.sub_le _ _)
      have hj₀_m : i₀ + τ' < q ^ m := Nat.add_lt_of_lt_sub hi₀_mem.1
      have hagree_star : qDigit q i₀ s_star.val =
          qDigit q (i₀ + τ') s_star.val :=
        fd.2.2.2.1 ⟨fd.1.2.val - 1, Nat.lt_of_le_of_lt (Nat.sub_le _ _) fd.1.2.isLt⟩
          (Fin.mk_lt_mk.mpr (Nat.sub_lt fd.2.1 Nat.one_pos))
      let coeff := a fd.1.1 ⟨fd.1.2.val - 1, Nat.sub_lt_sub_right fd.2.1 fd.1.2.isLt⟩ *
        (qDigit q i₀ (π fd.1).val -
         qDigit q (i₀ + τ') (π fd.1).val)
      have hcoeff : coeff ≠ 0 := by
        dsimp only [coeff]
        exact (ha fd.1.1 ⟨fd.1.2.val - 1,
          Nat.sub_lt_sub_right fd.2.1 fd.1.2.isLt⟩).mul_right_eq_zero.not.mpr
          (sub_ne_zero.mpr fd.2.2.2.2)
      have hterm_t : ∀ t : ZMod q,
          phaseChar q
            (eval p n (if hx : i₀ ∈ S₂ then
              qShiftDigit q m i₀
                (π ⟨(hfd_of i₀ hx).1.1,
                  ⟨(hfd_of i₀ hx).1.2.val - 1,
                    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of i₀ hx).1.2.isLt⟩⟩)
                t
              else 0) -
             eval p' n ((if hx : i₀ ∈ S₂ then
              qShiftDigit q m i₀
                (π ⟨(hfd_of i₀ hx).1.1,
                  ⟨(hfd_of i₀ hx).1.2.val - 1,
                    Nat.lt_of_le_of_lt (Nat.sub_le _ _) (hfd_of i₀ hx).1.2.isLt⟩⟩)
                t
              else 0) + τ')) =
          phaseChar q (eval p n i₀ - eval p' n (i₀ + τ')) *
            phaseChar q (coeff * t) := by
        intro t
        rw [dite_eq_left hi₀S2]
        have hj'_eq : qShiftDigit q m (i₀ + τ') s_star t =
            qShiftDigit q m i₀ s_star t + τ' := by
          have hint := qShiftDigit_sub_eq_of_qDigit_eq
            hi₀_m hj₀_m s_star hagree_star t
          omega
        rw [← hj'_eq]
        dsimp only [eval]
        have hdiff := ccc_case2_diff hq len hlen π a h h₀ b p p' n
          i₀ (i₀ + τ') fd.1.1 fd.1.2 fd.2.1 fd.2.2.2.1 t
        change cccMemberEBFWithScale q m d len hlen π a h h₀ b p n
            (qDigits q m (qShiftDigit q m i₀ s_star t)) -
           cccMemberEBFWithScale q m d len hlen π a h h₀ b p' n
            (qDigits q m
              (qShiftDigit q m (i₀ + τ') s_star t)) =
          (cccMemberEBFWithScale q m d len hlen π a h h₀ b p n
            (qDigits q m i₀) -
           cccMemberEBFWithScale q m d len hlen π a h h₀ b p' n
            (qDigits q m (i₀ + τ'))) + t * coeff at hdiff
        rw [hdiff, phaseChar_add, mul_comm t coeff]
      simp_rw [hterm_t, ← Finset.mul_sum]
      rw [sum_phaseChar_mul_eq_zero hcoeff, mul_zero]
    rw [hsum1, hsum2, add_zero]

/-- For $q \ge 2$, a partition $\{I_1, \dots, I_d\}$ of $\{0, \dots, m - 1\}$ with bijections
$\pi_\alpha \colon \mathrm{Fin}\,m_\alpha \to I_\alpha$ ($m_\alpha \ge 1$), units
$a_{\alpha,\beta} \in (\mathbb{Z}/q\mathbb{Z})^\times$, and coefficients
$h_{u,l}, h_0 \in \mathbb{Z}/q\mathbb{Z}$, the sequence-set family `cccCodeSet` forms a $q$-ary
$(q^d, q^d, q^m)$-CCC. -/
theorem theorem_4_1_ccc {q m d : ℕ} [NeZero q] (hq : 2 ≤ q)
    (len : Fin d → ℕ) (hlen : ∀ α : Fin d, 1 ≤ len α)
    (π : (Σ α : Fin d, Fin (len α)) ≃ Fin m)
    (a : (α : Fin d) → Fin (len α - 1) → ZMod q) (ha : ∀ α β, IsUnit (a α β))
    (h : Fin m → Fin (q - 1) → ZMod q) (h₀ : ZMod q) :
    IsCCC q (q ^ d) (q ^ m)
      (cccCodeSet q m d len hlen π a h h₀) := by
  have hccc := ccc_aux hq len hlen π a ha h h₀ 1 isUnit_one
  simpa only [cccCodeSet_def, cccMemberEBF_def] using hccc

end Section4CCC

end Papers.arxiv_2308_04676
