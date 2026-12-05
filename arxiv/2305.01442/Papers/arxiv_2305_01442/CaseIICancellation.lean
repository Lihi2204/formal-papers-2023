module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Praveen Kumar, Sudhan Majhi, Subhabrata
   Paul, "A Direct Construction of Optimal Symmetrical Z-Complementary Code Sets of Prime Power
   Lengths", arXiv:2305.01442 (v1), https://arxiv.org/abs/2305.01442v1. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2305_01442.Construction

/-!
# Case II Pivot Orbit and Total Lag-Sum Cancellation

This module proves the Case II cancellation lemmas of Theorem 1 (`\label{thm5.1}`, Eqs. (17)–(19)
and (23), lines 310–362) of Kumar, Majhi, and Paul (`arXiv:2305.01442v1`, `accepted_isit_v1.tex`):

1. **`caseII_pair_sum_eq_zero` (Eqs. (17)–(19) & (23))**: when $r, s \in \{0, \dots, p^m - 1\}$
   agree at all positions `< γ₀` on path `β₀` (`1 ≤ γ₀ < P.len β₀`) and differ at `(β₀, γ₀)`,
   pairing $(r, s)$ with cyclic shifts $(r^{(j)}, s^{(j)})$ at coordinate
   $i_0 = \pi_{\beta_0}(\gamma_0 - 1)$ annihilates the $p$-element character sum.
2. **`caseII_total_sum_eq_zero`**: summing over all $r \in \{0, \dots, p^m - 1\}$ satisfying
   $r + d < p^m$ and $r_{\pi_\beta(1)} = (r + d)_{\pi_\beta(1)}$ for every $\beta \in
   \{0, \dots, k - 1\}$ yields $0$ for every lag $d \in \mathcal{T}(p^m, p^{m-\delta}-1)$.

## Main declarations

* `Papers.arxiv_2305_01442.caseII_pair_sum_eq_zero`: Case II $p$-element orbit cancellation.
* `Papers.arxiv_2305_01442.caseII_total_sum_eq_zero`: Case II full lag-sum cancellation.

## Source correspondence

* `accepted_isit_v1.tex` (`arXiv:2305.01442v1`):
  - Proof Case II (Eqs. (17)–(19), (23), lines 324–342, 359–362):
    `caseII_pair_sum_eq_zero`, `caseII_total_sum_eq_zero`.
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2305_01442

section CaseIIProof

/-- **Equations (17)–(19) and (23)**: Suppose $r, s \in \{0, \dots, p^m - 1\}$ agree at all
positions `< γ₀` on path `β₀` (`1 ≤ γ₀ < P.len β₀`) and differ at `(β₀, γ₀)`. Shifting
coordinate $i_0 = \pi_{\beta_0}(\gamma_0 - 1)$ by $-j \pmod p$ produces a $p$-term geometric sum
that vanishes identically. -/
theorem caseII_pair_sum_eq_zero {p q m δ k : ℕ} [NeZero p] (hp : p.Prime) (hq : 0 < q)
    (hpq : p ∣ q) (hδm : δ ≤ m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (t₁ t₂ : Fin (p ^ (k + δ))) (σ : Fin (p ^ k)) {r s : Fin (p ^ m)}
    {β₀ : Fin k} {γ₀ : ℕ} (hγ₀_pos : 1 ≤ γ₀) (hγ₀_lt : γ₀ < P.len β₀)
    (hinit : ∀ (γ : ℕ) (hγ : γ < γ₀),
      InformationTheory.littleEndianDigit p m hp.pos r
          (P.embed β₀ ⟨γ, Nat.lt_trans hγ hγ₀_lt⟩) =
        InformationTheory.littleEndianDigit p m hp.pos s
          (P.embed β₀ ⟨γ, Nat.lt_trans hγ hγ₀_lt⟩))
    (hne : InformationTheory.littleEndianDigit p m hp.pos r (P.embed β₀ ⟨γ₀, hγ₀_lt⟩) ≠
      InformationTheory.littleEndianDigit p m hp.pos s (P.embed β₀ ⟨γ₀, hγ₀_lt⟩)) :
    let i₀ : Fin m := P.embed β₀ ⟨γ₀ - 1, by omega⟩
    ∑ j : ZMod p,
      InformationTheory.rootOfUnity q hq
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ
            (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ
            (shiftLittleEndianDigit p m hp.pos s i₀ (-j))) = 0 := by
  intro i₀
  have hprev : InformationTheory.littleEndianDigit p m hp.pos r i₀ =
      InformationTheory.littleEndianDigit p m hp.pos s i₀ :=
    hinit (γ₀ - 1) (by omega)
  let c : ZMod p :=
    ((InformationTheory.littleEndianDigit p m hp.pos s (P.embed β₀ ⟨γ₀, hγ₀_lt⟩)).1 : ZMod p) -
      ((InformationTheory.littleEndianDigit p m hp.pos r (P.embed β₀ ⟨γ₀, hγ₀_lt⟩)).1 : ZMod p)
  have hc : c ≠ 0 := by
    intro hc0
    have heq_cast :
        ((InformationTheory.littleEndianDigit p m hp.pos s
            (P.embed β₀ ⟨γ₀, hγ₀_lt⟩)).1 : ZMod p) =
          ((InformationTheory.littleEndianDigit p m hp.pos r
            (P.embed β₀ ⟨γ₀, hγ₀_lt⟩)).1 : ZMod p) :=
      sub_eq_zero.mp hc0
    have heq_val := congrArg ZMod.val heq_cast
    rw [ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp.pos s _).2,
      ZMod.val_natCast_of_lt (InformationTheory.littleEndianDigit p m hp.pos r _).2] at heq_val
    exact hne (Fin.ext heq_val.symm)
  have hnot_last : ∀ β : Fin k, i₀ ≠ P.last β := by
    intro β h
    rw [PathPartition.last_def] at h
    have ⟨hβ, hγ⟩ := P.embed_injective h
    subst hβ
    have hv := Fin.ext_iff.mp hγ
    dsimp only at hv
    omega
  have hnot_tail : ∀ β : Fin δ, i₀ ≠ tailCoord hδm β := by
    intro β h
    rw [tailCoord_def] at h
    have hv := Fin.ext_iff.mp h
    have hlt := P.embed_val_lt β₀ ⟨γ₀ - 1, by omega⟩
    dsimp only at hv
    change i₀.1 < m - δ at hlt
    omega
  have hterm : ∀ j : ZMod p,
      InformationTheory.rootOfUnity q hq
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ
            (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ
            (shiftLittleEndianDigit p m hp.pos s i₀ (-j))) =
      InformationTheory.rootOfUnity q hq
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) *
      InformationTheory.rootOfUnity p hp.pos (c * j + 0) := by
    intro j
    let rj := shiftLittleEndianDigit p m hp.pos r i₀ (-j)
    let sj := shiftLittleEndianDigit p m hp.pos s i₀ (-j)
    let dr' : Fin p :=
      ⟨(((InformationTheory.littleEndianDigit p m hp.pos r i₀).1 : ZMod p) - j).val,
        ZMod.val_lt _⟩
    let ds' : Fin p :=
      ⟨(((InformationTheory.littleEndianDigit p m hp.pos s i₀).1 : ZMod p) - j).val,
        ZMod.val_lt _⟩
    have hrj_dig : InformationTheory.littleEndianDigit p m hp.pos rj =
        Function.update (InformationTheory.littleEndianDigit p m hp.pos r) i₀ dr' := by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · dsimp only [rj, dr']
        rw [shiftLittleEndianDigit_def, littleEndianDigit_updateLittleEndianDigit_self,
          Function.update_self, sub_eq_add_neg]
      · dsimp only [rj]
        rw [littleEndianDigit_shiftLittleEndianDigit_of_ne _ _ _ _ _ _ hi,
          Function.update_of_ne hi]
    have hsj_dig : InformationTheory.littleEndianDigit p m hp.pos sj =
        Function.update (InformationTheory.littleEndianDigit p m hp.pos s) i₀ ds' := by
      ext i
      rcases eq_or_ne i i₀ with rfl | hi
      · dsimp only [sj, ds']
        rw [shiftLittleEndianDigit_def, littleEndianDigit_updateLittleEndianDigit_self,
          Function.update_self, sub_eq_add_neg]
      · dsimp only [sj]
        rw [littleEndianDigit_shiftLittleEndianDigit_of_ne _ _ _ _ _ _ hi,
          Function.update_of_ne hi]
    have hd'_eq : dr' = ds' := by
      dsimp only [dr', ds']
      rw [hprev]
    have hr_base := baseMVF_sub_shift_eq hp.pos hpq P lam lam0 β₀ (γ₀ - 1)
      (by omega) j (InformationTheory.littleEndianDigit p m hp.pos r)
    have hs_base := baseMVF_sub_shift_eq hp.pos hpq P lam lam0 β₀ (γ₀ - 1)
      (by omega) j (InformationTheory.littleEndianDigit p m hp.pos s)
    dsimp only at hr_base hs_base
    rw [← hrj_dig] at hr_base
    rw [← hsj_dig] at hs_base
    have hfirst_diff_eq : ∀ β : Fin k,
        ((InformationTheory.littleEndianDigit p m hp.pos rj (P.first β)).1 : ZMod q) -
          ((InformationTheory.littleEndianDigit p m hp.pos sj (P.first β)).1 : ZMod q) =
        ((InformationTheory.littleEndianDigit p m hp.pos r (P.first β)).1 : ZMod q) -
          ((InformationTheory.littleEndianDigit p m hp.pos s (P.first β)).1 : ZMod q) := by
      intro β
      by_cases hβ : P.first β = i₀
      · rw [hβ, hrj_dig, hsj_dig, Function.update_self, Function.update_self, hd'_eq, hprev,
          sub_self, sub_self]
      · rw [hrj_dig, hsj_dig, Function.update_of_ne hβ, Function.update_of_ne hβ]
    have hcode_sub_diff :
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ rj -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ sj) -
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) =
        (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos s) -
          baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos sj)) -
        (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos r) -
          baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos rj)) := by
      simp only [constructedCodeSet_apply, codeMVF_def]
      have hlast_r : ∀ β : Fin k,
          InformationTheory.littleEndianDigit p m hp.pos rj (P.last β) =
            InformationTheory.littleEndianDigit p m hp.pos r (P.last β) := fun β ↦ by
        rw [hrj_dig, Function.update_of_ne (hnot_last β).symm]
      have hlast_s : ∀ β : Fin k,
          InformationTheory.littleEndianDigit p m hp.pos sj (P.last β) =
            InformationTheory.littleEndianDigit p m hp.pos s (P.last β) := fun β ↦ by
        rw [hsj_dig, Function.update_of_ne (hnot_last β).symm]
      have htail_r : ∀ β : Fin δ,
          InformationTheory.littleEndianDigit p m hp.pos rj (tailCoord hδm β) =
            InformationTheory.littleEndianDigit p m hp.pos r (tailCoord hδm β) := fun β ↦ by
        rw [hrj_dig, Function.update_of_ne (hnot_tail β).symm]
      have htail_s : ∀ β : Fin δ,
          InformationTheory.littleEndianDigit p m hp.pos sj (tailCoord hδm β) =
            InformationTheory.littleEndianDigit p m hp.pos s (tailCoord hδm β) := fun β ↦ by
        rw [hsj_dig, Function.update_of_ne (hnot_tail β).symm]
      simp_rw [hlast_r, hlast_s, htail_r, htail_s]
      have hfirst_sum :
          (∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                ((InformationTheory.littleEndianDigit p m hp.pos rj (P.first β)).1 : ZMod q)) -
            (∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                ((InformationTheory.littleEndianDigit p m hp.pos sj (P.first β)).1 : ZMod q)) =
          (∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                ((InformationTheory.littleEndianDigit p m hp.pos r (P.first β)).1 : ZMod q)) -
            (∑ β : Fin k,
              ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                ((InformationTheory.littleEndianDigit p m hp.pos s (P.first β)).1 : ZMod q)) := by
        rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun β _ ↦ ?_
        rw [← mul_sub, ← mul_sub, hfirst_diff_eq β]
      calc (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos rj) +
              ((q / p : ℕ) : ZMod q) *
                ((∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos rj
                          (P.first β)).1 : ZMod q)) +
                 (∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                        ⟨β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos r (P.last β)).1 : ZMod q)) +
                 (∑ β : Fin δ,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                        ⟨k + β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos r
                          (tailCoord hδm β)).1 : ZMod q))) -
            (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos sj) +
              ((q / p : ℕ) : ZMod q) *
                ((∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos sj
                          (P.first β)).1 : ZMod q)) +
                 (∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                        ⟨β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos s (P.last β)).1 : ZMod q)) +
                 (∑ β : Fin δ,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                        ⟨k + β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos s
                          (tailCoord hδm β)).1 : ZMod q))))) -
          ((baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos r) +
              ((q / p : ℕ) : ZMod q) *
                ((∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos r (P.first β)).1 : ZMod q)) +
                 (∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                        ⟨β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos r (P.last β)).1 : ZMod q)) +
                 (∑ β : Fin δ,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₁
                        ⟨k + β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos r
                          (tailCoord hδm β)).1 : ZMod q)))) -
            (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos s) +
              ((q / p : ℕ) : ZMod q) *
                ((∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos s (P.first β)).1 : ZMod q)) +
                 (∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                        ⟨β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos s (P.last β)).1 : ZMod q)) +
                 (∑ β : Fin δ,
                    ((InformationTheory.littleEndianDigit p (k + δ) hp.pos t₂
                        ⟨k + β.1, by omega⟩).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos s
                          (tailCoord hδm β)).1 : ZMod q)))))
          = (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos s) -
              baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos sj)) -
            (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos r) -
              baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos rj)) +
            ((q / p : ℕ) : ZMod q) *
              (((∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos rj
                          (P.first β)).1 : ZMod q)) -
                  (∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos sj
                          (P.first β)).1 : ZMod q))) -
               ((∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos r (P.first β)).1 : ZMod q)) -
                  (∑ β : Fin k,
                    ((InformationTheory.littleEndianDigit p k hp.pos σ β).1 : ZMod q) *
                      ((InformationTheory.littleEndianDigit p m hp.pos s
                          (P.first β)).1 : ZMod q)))) := by
                ring
        _ = _ := by rw [hfirst_sum, sub_self, mul_zero, add_zero]
    have hlam_eq :
        lam i₀ * (((InformationTheory.littleEndianDigit p m hp.pos r i₀).1 : ZMod q) -
          (dr'.1 : ZMod q)) =
        lam i₀ * (((InformationTheory.littleEndianDigit p m hp.pos s i₀).1 : ZMod q) -
          (ds'.1 : ZMod q)) := by
      rw [hd'_eq, hprev]
    have hnext_lt : (γ₀ - 1) + 1 < P.len β₀ := by omega
    have hidx_next : (⟨(γ₀ - 1) + 1, hnext_lt⟩ : Fin (P.len β₀)) = ⟨γ₀, hγ₀_lt⟩ := by
      ext; dsimp; omega
    let nbr_r : ZMod p :=
      (if hprev' : 1 ≤ γ₀ - 1 then
        ((InformationTheory.littleEndianDigit p m hp.pos r
          (P.embed β₀ ⟨(γ₀ - 1) - 1, by omega⟩)).1 : ZMod p)
      else 0) +
      ((InformationTheory.littleEndianDigit p m hp.pos r (P.embed β₀ ⟨γ₀, hγ₀_lt⟩)).1 : ZMod p)
    let nbr_s : ZMod p :=
      (if hprev' : 1 ≤ γ₀ - 1 then
        ((InformationTheory.littleEndianDigit p m hp.pos s
          (P.embed β₀ ⟨(γ₀ - 1) - 1, by omega⟩)).1 : ZMod p)
      else 0) +
      ((InformationTheory.littleEndianDigit p m hp.pos s (P.embed β₀ ⟨γ₀, hγ₀_lt⟩)).1 : ZMod p)
    have hdiff_mod : ((j * nbr_s).val : ZMod p) - ((j * nbr_r).val : ZMod p) = c * j + 0 := by
      rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      dsimp only [c, nbr_s, nbr_r]
      by_cases hprev' : 1 ≤ γ₀ - 1
      · simp only [dite_eq_left hprev']
        rw [hinit ((γ₀ - 1) - 1) (by omega)]
        ring
      · simp only [dite_eq_right hprev']
        ring
    have hscale := mul_div_mul_sub_eq hp.pos hpq
      (j * nbr_s).val (j * nbr_r).val (c * j + 0) hdiff_mod
    have hbase_sub :
        (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos s) -
          baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos sj)) -
        (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos r) -
          baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos rj)) =
        ((q / p : ℕ) : ZMod q) * ((c * j + 0).val : ZMod q) := by
      rw [hr_base, hs_base]
      simp only [dite_eq_left hnext_lt, hidx_next]
      change (((q / p : ℕ) : ZMod q) * ((j * nbr_s).val : ZMod q) +
          lam i₀ * (((InformationTheory.littleEndianDigit p m hp.pos s i₀).1 : ZMod q) -
            (ds'.1 : ZMod q))) -
        (((q / p : ℕ) : ZMod q) * ((j * nbr_r).val : ZMod q) +
          lam i₀ * (((InformationTheory.littleEndianDigit p m hp.pos r i₀).1 : ZMod q) -
            (dr'.1 : ZMod q))) =
        ((q / p : ℕ) : ZMod q) * ((c * j + 0).val : ZMod q)
      rw [hlam_eq]
      calc (((q / p : ℕ) : ZMod q) * ((j * nbr_s).val : ZMod q) +
              lam i₀ * (((InformationTheory.littleEndianDigit p m hp.pos s i₀).1 : ZMod q) -
                (ds'.1 : ZMod q))) -
            (((q / p : ℕ) : ZMod q) * ((j * nbr_r).val : ZMod q) +
              lam i₀ * (((InformationTheory.littleEndianDigit p m hp.pos s i₀).1 : ZMod q) -
                (ds'.1 : ZMod q)))
          = ((q / p : ℕ) : ZMod q) *
              (((j * nbr_s).val : ZMod q) - ((j * nbr_r).val : ZMod q)) := by ring
        _ = ((q / p : ℕ) : ZMod q) * ((c * j + 0).val : ZMod q) := hscale
    have hexp :
        constructedCodeSet hp.pos hδm P lam lam0 t₁ σ rj -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ sj =
        (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
          constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) +
        ((q / p : ℕ) : ZMod q) * ((c * j + 0).val : ZMod q) := by
      calc constructedCodeSet hp.pos hδm P lam lam0 t₁ σ rj -
            constructedCodeSet hp.pos hδm P lam lam0 t₂ σ sj
          = (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) +
            ((constructedCodeSet hp.pos hδm P lam lam0 t₁ σ rj -
                constructedCodeSet hp.pos hδm P lam lam0 t₂ σ sj) -
              (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
                constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s)) := by ring
        _ = (constructedCodeSet hp.pos hδm P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm P lam lam0 t₂ σ s) +
            ((baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos s) -
                baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos sj)) -
              (baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos r) -
                baseMVF P lam lam0 (InformationTheory.littleEndianDigit p m hp.pos rj))) := by
              rw [hcode_sub_diff]
        _ = _ := by rw [hbase_sub]
    dsimp only [rj, sj] at hexp
    rw [hexp, InformationTheory.rootOfUnity_add hq, rootOfUnity_mul_div_val hp.pos hq hpq]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [sum_rootOfUnity_zmod_eq_zero_of_prime hp hc 0, mul_zero]

private abbrev PathPivot {m δ k : ℕ} (P : PathPartition m δ k) :=
  Σ β : Fin k, Fin (P.len β)

private noncomputable def findPivot {p m δ k : ℕ} (hp : 0 < p) (P : PathPartition m δ k)
    (r s : Fin (p ^ m))
    (hex : ∃ (β : Fin k) (γ : Fin (P.len β)),
      InformationTheory.littleEndianDigit p m hp r (P.embed β γ) ≠
        InformationTheory.littleEndianDigit p m hp s (P.embed β γ)) :
    PathPivot P := by
  classical
  have hex_b : ∃ b : ℕ, ∃ (hb : b < k) (γ : Fin (P.len ⟨b, hb⟩)),
      InformationTheory.littleEndianDigit p m hp r (P.embed ⟨b, hb⟩ γ) ≠
        InformationTheory.littleEndianDigit p m hp s (P.embed ⟨b, hb⟩ γ) :=
    let ⟨β, γ, hne⟩ := hex; ⟨β.1, β.2, γ, hne⟩
  let b₀ := Nat.find hex_b
  have hb₀ : b₀ < k := (Nat.find_spec hex_b).1
  let β₀ : Fin k := ⟨b₀, hb₀⟩
  have hex_g : ∃ g : ℕ, ∃ (hg : g < P.len β₀),
      InformationTheory.littleEndianDigit p m hp r (P.embed β₀ ⟨g, hg⟩) ≠
        InformationTheory.littleEndianDigit p m hp s (P.embed β₀ ⟨g, hg⟩) :=
    let ⟨γ, hne⟩ := (Nat.find_spec hex_b).2; ⟨γ.1, γ.2, hne⟩
  let g₀ := Nat.find hex_g
  have hg₀ : g₀ < P.len β₀ := (Nat.find_spec hex_g).1
  exact ⟨β₀, ⟨g₀, hg₀⟩⟩

private lemma findPivot_spec {p m δ k : ℕ} (hp : 0 < p) (P : PathPartition m δ k)
    (r s : Fin (p ^ m))
    (hex : ∃ (β : Fin k) (γ : Fin (P.len β)),
      InformationTheory.littleEndianDigit p m hp r (P.embed β γ) ≠
        InformationTheory.littleEndianDigit p m hp s (P.embed β γ)) :
    let piv := findPivot hp P r s hex
    (∀ (β : Fin k), β.1 < piv.1.1 → ∀ (γ : Fin (P.len β)),
      InformationTheory.littleEndianDigit p m hp r (P.embed β γ) =
        InformationTheory.littleEndianDigit p m hp s (P.embed β γ)) ∧
    (∀ (γ : ℕ) (hγ : γ < piv.2.1),
      InformationTheory.littleEndianDigit p m hp r
          (P.embed piv.1 ⟨γ, Nat.lt_trans hγ piv.2.2⟩) =
        InformationTheory.littleEndianDigit p m hp s
          (P.embed piv.1 ⟨γ, Nat.lt_trans hγ piv.2.2⟩)) ∧
    (InformationTheory.littleEndianDigit p m hp r (P.embed piv.1 piv.2) ≠
      InformationTheory.littleEndianDigit p m hp s (P.embed piv.1 piv.2)) := by
  classical
  dsimp only [findPivot]
  generalize_proofs hex_b hb₀ hex_g
  obtain ⟨_, hex_g0⟩ := Nat.find_spec hex_b
  obtain ⟨hg₀, hne⟩ := Nat.find_spec hex_g
  refine ⟨fun β hβ γ ↦ ?_, fun γ hγ ↦ ?_, hne⟩
  · by_contra hne_β
    have hlt : Nat.find hex_b ≤ β.1 :=
      Nat.find_min' hex_b ⟨β.2, γ, hne_β⟩
    exact Nat.not_le_of_gt hβ hlt
  · by_contra hne_γ
    have hlt : Nat.find hex_g ≤ γ :=
      Nat.find_min' hex_g ⟨Nat.lt_trans hγ hg₀, hne_γ⟩
    omega

private lemma findPivot_congr {p m δ k : ℕ} (hp : 0 < p) (P : PathPartition m δ k)
    (r₁ s₁ r₂ s₂ : Fin (p ^ m))
    (hiff : ∀ i : Fin m,
      (InformationTheory.littleEndianDigit p m hp r₁ i ≠
        InformationTheory.littleEndianDigit p m hp s₁ i) ↔
      (InformationTheory.littleEndianDigit p m hp r₂ i ≠
        InformationTheory.littleEndianDigit p m hp s₂ i))
    (hex₁ : ∃ (β : Fin k) (γ : Fin (P.len β)),
      InformationTheory.littleEndianDigit p m hp r₁ (P.embed β γ) ≠
        InformationTheory.littleEndianDigit p m hp s₁ (P.embed β γ))
    (hex₂ : ∃ (β : Fin k) (γ : Fin (P.len β)),
      InformationTheory.littleEndianDigit p m hp r₂ (P.embed β γ) ≠
        InformationTheory.littleEndianDigit p m hp s₂ (P.embed β γ)) :
    findPivot hp P r₁ s₁ hex₁ = findPivot hp P r₂ s₂ hex₂ := by
  obtain ⟨hβ₁, hγ₁, hne₁⟩ := findPivot_spec hp P r₁ s₁ hex₁
  obtain ⟨hβ₂, hγ₂, hne₂⟩ := findPivot_spec hp P r₂ s₂ hex₂
  set piv₁ := findPivot hp P r₁ s₁ hex₁
  set piv₂ := findPivot hp P r₂ s₂ hex₂
  have hb_eq : piv₁.1 = piv₂.1 := by
    apply Fin.ext
    by_contra hne_b
    rcases lt_or_gt_of_ne hne_b with hlt | hgt
    · exact ((hiff _).mp hne₁) (hβ₂ piv₁.1 hlt piv₁.2)
    · exact ((hiff _).mpr hne₂) (hβ₁ piv₂.1 hgt piv₂.2)
  rcases piv₁ with ⟨β₁, γ₁⟩
  rcases piv₂ with ⟨β₂, γ₂⟩
  dsimp only at hb_eq hβ₁ hβ₂ hγ₁ hγ₂ hne₁ hne₂
  subst hb_eq
  refine Sigma.ext rfl (heq_of_eq (Fin.ext ?_))
  by_contra hne_g
  rcases lt_or_gt_of_ne hne_g with hlt | hgt
  · exact ((hiff _).mp hne₁) (hγ₂ γ₁.1 hlt)
  · exact ((hiff _).mpr hne₂) (hγ₁ γ₂.1 hgt)

/-- **Case II total lag sum (Eqs. (19) and (23))**: For any lag $1 \le d < p^m$ with
$d \in \mathcal{T}(p^m, p^{m-\delta}-1)$ and any row $\sigma$, summing over all
$r \in \{0, \dots, p^m - 1\}$ such that $r + d < p^m$ and $r_{\pi_\beta(1)} =
(r + d)_{\pi_\beta(1)}$ for every $\beta \in \{0, \dots, k - 1\}$ yields $0$. -/
theorem caseII_total_sum_eq_zero {p q m δ k : ℕ} [NeZero p] (hp : p.Prime) (hq : 0 < q)
    (hpq : p ∣ q) (hδm : δ < m) (P : PathPartition m δ k) (lam : Fin m → ZMod q) (lam0 : ZMod q)
    (t₁ t₂ : Fin (p ^ (k + δ))) (σ : Fin (p ^ k)) {d : ℕ} (hd_pos : 0 < d)
    (hd_mem : d ∈ InformationTheory.symmZCZSet (p ^ m) (p ^ (m - δ) - 1)) :
    ∑ r : Fin (p ^ m),
      (if h : r.1 + d < p ^ m then
        if ∀ β : Fin k,
            InformationTheory.littleEndianDigit p m hp.pos r (P.first β) =
              InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β) then
          InformationTheory.rootOfUnity q hq
            (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
              constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
        else 0
      else 0) = 0 := by
  classical
  let term : Fin (p ^ m) → ℂ := fun r ↦
    if h : r.1 + d < p ^ m then
      if ∀ β : Fin k,
          InformationTheory.littleEndianDigit p m hp.pos r (P.first β) =
            InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β) then
        InformationTheory.rootOfUnity q hq
          (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ r -
            constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ ⟨r.1 + d, h⟩)
      else 0
    else 0
  have hex_of_lt : ∀ (r : Fin (p ^ m)) (h : r.1 + d < p ^ m),
      ∃ (β : Fin k) (γ : Fin (P.len β)),
        InformationTheory.littleEndianDigit p m hp.pos r (P.embed β γ) ≠
          InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.embed β γ) := by
    intro r h
    refine exists_path_digit_ne_of_mem_symmZCZSet hp.two_le hδm P (by dsimp; omega) ?_
    simpa [Nat.add_sub_cancel_left] using hd_mem
  let inFiber : PathPivot P → Fin (p ^ m) → Prop := fun piv r ↦
    ∃ (h : r.1 + d < p ^ m),
      (∀ β : Fin k,
        InformationTheory.littleEndianDigit p m hp.pos r (P.first β) =
          InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β)) ∧
      findPivot hp.pos P r ⟨r.1 + d, h⟩ (hex_of_lt r h) = piv
  have hpart : ∀ r : Fin (p ^ m),
      term r = ∑ piv : PathPivot P, if inFiber piv r then term r else 0 := by
    intro r
    by_cases h : r.1 + d < p ^ m
    · by_cases hfirst : ∀ β : Fin k,
          InformationTheory.littleEndianDigit p m hp.pos r (P.first β) =
            InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ (P.first β)
      · let piv₀ := findPivot hp.pos P r ⟨r.1 + d, h⟩ (hex_of_lt r h)
        have hmem₀ : inFiber piv₀ r := ⟨h, hfirst, rfl⟩
        rw [Finset.sum_eq_single piv₀]
        · exact (ite_eq_left hmem₀).symm
        · intro piv _ hpiv
          exact ite_eq_right fun (h' : inFiber piv r) ↦ hpiv h'.2.2.symm
        · intro hmem; exact absurd (Finset.mem_univ piv₀) hmem
      · dsimp only [term]
        rw [dite_eq_left h, ite_eq_right hfirst]
        symm
        exact Finset.sum_eq_zero fun piv _ ↦
          ite_eq_right fun ⟨h', hfirst', _⟩ ↦ hfirst hfirst'
    · dsimp only [term]
      rw [dite_eq_right h]
      symm
      exact Finset.sum_eq_zero fun piv _ ↦ ite_eq_right fun ⟨h', _⟩ ↦ h h'
  calc ∑ r : Fin (p ^ m), term r
      = ∑ r : Fin (p ^ m), ∑ piv : PathPivot P, if inFiber piv r then term r else 0 :=
          Finset.sum_congr rfl fun r _ ↦ hpart r
    _ = ∑ piv : PathPivot P, ∑ r : Fin (p ^ m), if inFiber piv r then term r else 0 :=
          Finset.sum_comm
    _ = 0 := ?_
  refine Finset.sum_eq_zero fun piv _ ↦ ?_
  rcases piv with ⟨β₀, γ₀_fin⟩
  by_cases hγ₀_zero : γ₀_fin.1 = 0
  · refine Finset.sum_eq_zero fun r _ ↦ ite_eq_right fun ⟨h, hfirst, hpiv⟩ ↦ ?_
    have ⟨_, _, hne⟩ := findPivot_spec hp.pos P r ⟨r.1 + d, h⟩ (hex_of_lt r h)
    rw [hpiv] at hne
    have hγ_eq : γ₀_fin = ⟨0, P.len_pos β₀⟩ := Fin.ext hγ₀_zero
    rw [hγ_eq] at hne
    dsimp only at hne
    rw [← PathPartition.first_def] at hne
    exact hne (hfirst β₀)
  · have hγ₀_pos : 1 ≤ γ₀_fin.1 := by omega
    let i₀ : Fin m := P.embed β₀ ⟨γ₀_fin.1 - 1, by omega⟩
    let F_piv : Fin (p ^ m) → ℂ := fun r ↦ if inFiber ⟨β₀, γ₀_fin⟩ r then term r else 0
    change ∑ r : Fin (p ^ m), F_piv r = 0
    have hshift_invar : ∀ (r : Fin (p ^ m)) (j : ZMod p),
        inFiber ⟨β₀, γ₀_fin⟩ r →
        inFiber ⟨β₀, γ₀_fin⟩ (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) := by
      intro r j ⟨h, hfirst, hpiv⟩
      have ⟨_, hinit, hne⟩ := findPivot_spec hp.pos P r ⟨r.1 + d, h⟩ (hex_of_lt r h)
      rw [hpiv] at hinit hne
      dsimp only at hinit
      have hprev : InformationTheory.littleEndianDigit p m hp.pos r i₀ =
          InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ i₀ :=
        hinit (γ₀_fin.1 - 1) (by omega)
      let r' := shiftLittleEndianDigit p m hp.pos r i₀ (-j)
      let s' := shiftLittleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ i₀ (-j)
      have hsub := int_val_shiftLittleEndianDigit_sub_eq p m hp.pos hprev (-j)
      have hlt' : r'.1 + d < p ^ m := by
        have hs_val : (((⟨r.1 + d, h⟩ : Fin (p ^ m)).1 : ℤ) - (r.1 : ℤ)) = (d : ℤ) := by
          dsimp; ring
        have h1 : (s'.1 : ℤ) - (r'.1 : ℤ) = (d : ℤ) := hsub.trans hs_val
        have h2 : r'.1 + d = s'.1 := by omega
        rw [h2]; exact s'.2
      have hs'_eq : (⟨r'.1 + d, hlt'⟩ : Fin (p ^ m)) = s' := by
        ext
        have hs_val : (((⟨r.1 + d, h⟩ : Fin (p ^ m)).1 : ℤ) - (r.1 : ℤ)) = (d : ℤ) := by
          dsimp; ring
        have h1 : (s'.1 : ℤ) - (r'.1 : ℤ) = (d : ℤ) := hsub.trans hs_val
        dsimp; omega
      have heq_rs : InformationTheory.littleEndianDigit p m hp.pos r' i₀ =
          InformationTheory.littleEndianDigit p m hp.pos s' i₀ := by
        dsimp only [r', s']
        rw [shiftLittleEndianDigit_def, shiftLittleEndianDigit_def,
          littleEndianDigit_updateLittleEndianDigit_self,
          littleEndianDigit_updateLittleEndianDigit_self, hprev]
      have hfirst' : ∀ β : Fin k,
          InformationTheory.littleEndianDigit p m hp.pos r' (P.first β) =
            InformationTheory.littleEndianDigit p m hp.pos ⟨r'.1 + d, hlt'⟩ (P.first β) := by
        intro β
        rw [hs'_eq]
        by_cases hβ_eq : P.first β = i₀
        · rw [hβ_eq]; exact heq_rs
        · dsimp only [r', s']
          rw [littleEndianDigit_shiftLittleEndianDigit_of_ne _ _ _ _ _ _ hβ_eq,
            littleEndianDigit_shiftLittleEndianDigit_of_ne _ _ _ _ _ _ hβ_eq]
          exact hfirst β
      refine ⟨hlt', hfirst', ?_⟩
      rw [← hpiv]
      refine findPivot_congr hp.pos P r' ⟨r'.1 + d, hlt'⟩ r ⟨r.1 + d, h⟩ (fun i ↦ ?_)
        (hex_of_lt r' hlt') (hex_of_lt r h)
      rw [hs'_eq]
      rcases eq_or_ne i i₀ with rfl | hi
      · simp [heq_rs, hprev]
      · dsimp only [r', s']
        rw [littleEndianDigit_shiftLittleEndianDigit_of_ne _ _ _ _ _ _ hi,
          littleEndianDigit_shiftLittleEndianDigit_of_ne _ _ _ _ _ _ hi]
    have hshift_iff : ∀ (r : Fin (p ^ m)) (j : ZMod p),
        inFiber ⟨β₀, γ₀_fin⟩ r ↔
        inFiber ⟨β₀, γ₀_fin⟩ (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) := by
      intro r j
      refine ⟨hshift_invar r j, fun h' ↦ ?_⟩
      have hback := hshift_invar (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) (-j) h'
      rwa [neg_neg, shiftLittleEndianDigit_add, neg_add_cancel,
        shiftLittleEndianDigit_zero] at hback
    have hshift_sum : ∀ j : ZMod p, ∑ r : Fin (p ^ m), F_piv r =
        ∑ r : Fin (p ^ m), F_piv (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) := fun j ↦
      (Fintype.sum_equiv (shiftLittleEndianDigitEquiv p m hp.pos i₀ (-j))
        (fun r ↦ F_piv (shiftLittleEndianDigit p m hp.pos r i₀ (-j))) F_piv
        (fun _ ↦ by simp only [shiftLittleEndianDigitEquiv_apply])).symm
    have hmul : (p : ℂ) * ∑ r : Fin (p ^ m), F_piv r =
        ∑ r : Fin (p ^ m), ∑ j : ZMod p, F_piv (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) := by
      calc (p : ℂ) * ∑ r : Fin (p ^ m), F_piv r
          = ∑ _j : ZMod p, ∑ r : Fin (p ^ m), F_piv r := by simp
        _ = ∑ j : ZMod p, ∑ r : Fin (p ^ m), F_piv (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) :=
            Finset.sum_congr rfl fun j _ ↦ hshift_sum j
        _ = ∑ r : Fin (p ^ m), ∑ j : ZMod p, F_piv (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) :=
            Finset.sum_comm
    have hinner : ∀ r : Fin (p ^ m),
        ∑ j : ZMod p, F_piv (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) = 0 := by
      intro r
      by_cases hmem : inFiber ⟨β₀, γ₀_fin⟩ r
      · obtain ⟨h, hfirst, hpiv⟩ := hmem
        have ⟨_, hinit, hne⟩ := findPivot_spec hp.pos P r ⟨r.1 + d, h⟩ (hex_of_lt r h)
        rw [hpiv] at hinit hne
        dsimp only at hinit hne
        have hprev : InformationTheory.littleEndianDigit p m hp.pos r i₀ =
            InformationTheory.littleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ i₀ :=
          hinit (γ₀_fin.1 - 1) (by omega)
        have hj_term : ∀ j : ZMod p,
            F_piv (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) =
              InformationTheory.rootOfUnity q hq
                (constructedCodeSet hp.pos hδm.le P lam lam0 t₁ σ
                    (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) -
                  constructedCodeSet hp.pos hδm.le P lam lam0 t₂ σ
                    (shiftLittleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ i₀ (-j))) := by
          intro j
          have hmem_j : inFiber ⟨β₀, γ₀_fin⟩ (shiftLittleEndianDigit p m hp.pos r i₀ (-j)) :=
            (hshift_iff r j).mp ⟨h, hfirst, hpiv⟩
          dsimp only [F_piv, term]
          rw [ite_eq_left hmem_j]
          dsimp only [inFiber] at hmem_j
          obtain ⟨hlt_j, hfirst_j, _⟩ := hmem_j
          rw [dite_eq_left hlt_j, ite_eq_left hfirst_j]
          have hs'_eq :
              (⟨(shiftLittleEndianDigit p m hp.pos r i₀ (-j)).1 + d, hlt_j⟩ : Fin (p ^ m)) =
                shiftLittleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ i₀ (-j) := by
            ext
            have hsub := int_val_shiftLittleEndianDigit_sub_eq p m hp.pos hprev (-j)
            have hs_val : (((⟨r.1 + d, h⟩ : Fin (p ^ m)).1 : ℤ) - (r.1 : ℤ)) = (d : ℤ) := by
              dsimp; ring
            have h1 : ((shiftLittleEndianDigit p m hp.pos ⟨r.1 + d, h⟩ i₀ (-j)).1 : ℤ) -
                ((shiftLittleEndianDigit p m hp.pos r i₀ (-j)).1 : ℤ) = (d : ℤ) :=
              hsub.trans hs_val
            dsimp; omega
          rw [hs'_eq]
        simp_rw [hj_term]
        exact caseII_pair_sum_eq_zero hp hq hpq hδm.le P lam lam0 t₁ t₂ σ
          hγ₀_pos γ₀_fin.2 hinit hne
      · refine Finset.sum_eq_zero fun j _ ↦ ?_
        dsimp only [F_piv]
        exact ite_eq_right fun h' ↦ hmem ((hshift_iff r j).mpr h')
    have hp_ne : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
    apply mul_left_cancel₀ hp_ne
    rw [hmul, Finset.sum_eq_zero (fun r _ ↦ hinner r), mul_zero]

end CaseIIProof

end Papers.arxiv_2305_01442
