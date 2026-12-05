module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gobinda Ghosh, Sudhan Majhi, Shubhabrata
   Paul, "A Direct Construction of Optimal 2D-ZCACS with Flexible Array Size and Large Set
   Size", arXiv:2301.02400 (v1), https://arxiv.org/abs/2301.02400. Original paper copyright (c)
   2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2301_02400.DigitActions
import Mathlib.Tactic.Linarith

/-!
# Phase Difference Identities for `mvfF` (`arXiv:2301.02400v1`)

This module collects root-of-unity orbit sum vanishing lemmas, permutation-prefix disagreement
extraction (`exists_perm_edge_of_root_eq_and_ne`), and exact difference formulas for `mvfF`
under single-coordinate row and column digit shifts (`setRowDigit`, `setColDigit`).

## Main declarations

* `omegaRoot_zpow_sub_eq`, `sum_rootOfUnity_div_shift_zero`: phase cancellation helpers.
* `not_dvd_fin_sub`, `two_le_of_fin_ne`, `exists_perm_edge_of_root_eq_and_ne`: distinct
  `Fin`-coordinate divisibility and earliest permutation-edge disagreement.
* `mvfF_row_sub_setRowDigit`, `mvfF_col_sub_setColDigit`: exact phase-difference change of
  `mvfF` under simultaneous digit shifts sharing a prefix along $\pi_{i_0}$ or $\sigma_{j_0}$.

## Source correspondence

* `sn-article.tex`:
  - Proof infrastructure for Section 2, Lemma 3 (`\label{KB}`, `sn-article.tex:336-342`).

## Formalization Notes

None (auxiliary phase-difference lemmas for off-zero-lag vanishing).
-/

public section

open PaperLib
open scoped BigOperators

namespace Papers.arxiv_2301_02400

section PhaseDifferenceHelpers

/-- Quotient of powers of `omegaRoot` expressed as `InformationTheory.rootOfUnity` at `x - y`. -/
theorem omegaRoot_zpow_sub_eq {lam : ℕ} (hlam : 0 < lam) (x y : ℤ) :
    omegaRoot lam hlam ^ x * star (omegaRoot lam hlam ^ y) =
      InformationTheory.rootOfUnity lam hlam ((x - y : ℤ) : ZMod lam) := by
  rw [omegaRoot_zpow_eq_rootOfUnity, omegaRoot_zpow_eq_rootOfUnity,
    InformationTheory.rootOfUnity_mul_star hlam]
  push_cast
  rfl

/-- Character-sum vanishing along a coset `u₀ + v` in `ZMod p` embedded into `ZMod lam` when
`p ∣ lam` and `p ∤ diff`. -/
theorem sum_rootOfUnity_div_shift_zero {p lam : ℕ} (hp : 0 < p) (hp2 : 2 ≤ p)
    (hplam : p ∣ lam) (hlam : 0 < lam) (base : ZMod lam) {diff : ℤ}
    (hdiff : ¬ ((p : ℤ) ∣ diff)) (f : Fin p → ℕ) (u₀ : ZMod p)
    (hf : ∀ v : Fin p, ((f v : ℕ) : ZMod p) = u₀ + (v.val : ZMod p)) :
    (∑ v : Fin p, InformationTheory.rootOfUnity lam hlam
      (base + ((lam / p : ℕ) : ZMod lam) * (diff : ZMod lam) *
        ((f v : ℕ) : ZMod lam))) = 0 := by
  have hterm : ∀ v : Fin p,
      InformationTheory.rootOfUnity lam hlam
        (base + ((lam / p : ℕ) : ZMod lam) * (diff : ZMod lam) * ((f v : ℕ) : ZMod lam)) =
      InformationTheory.rootOfUnity lam hlam base *
        (InformationTheory.rootOfUnity p hp ((diff : ZMod p) * u₀) *
          InformationTheory.rootOfUnity p hp ((diff : ZMod p) * (v.val : ZMod p))) := by
    intro v
    rw [InformationTheory.rootOfUnity_add hlam]
    congr 1
    have hmul : ((lam / p : ℕ) : ZMod lam) * (diff : ZMod lam) * ((f v : ℕ) : ZMod lam) =
        ((lam / p : ℕ) : ZMod lam) * (((diff * (f v : ℤ) : ℤ) : ZMod lam)) := by
      push_cast; ring
    rw [hmul, InformationTheory.rootOfUnity_mul_div hp hlam hplam]
    push_cast
    rw [hf v, mul_add, InformationTheory.rootOfUnity_add hp]
  simp_rw [hterm, ← Finset.mul_sum]
  rw [InformationTheory.sum_rootOfUnity_eq_zero hp2 hdiff, mul_zero, mul_zero]

/-- Two distinct elements of `Fin p` have difference not divisible by `p`. -/
theorem not_dvd_fin_sub {p : ℕ} {a b : Fin p} (hab : a ≠ b) :
    ¬ ((p : ℤ) ∣ ((a.val : ℤ) - (b.val : ℤ))) := by
  rintro ⟨k, hk⟩
  have ha := a.isLt; have hb := b.isLt
  have hk0 : k = 0 := by nlinarith
  subst hk0
  exact hab (Fin.ext (by omega))

/-- Existence of two distinct elements in `Fin p` implies `2 ≤ p`. -/
theorem two_le_of_fin_ne {p : ℕ} {a b : Fin p} (hab : a ≠ b) : 2 ≤ p := by
  have ha := a.isLt; have hb := b.isLt
  have hne : a.val ≠ b.val := fun h ↦ hab (Fin.ext h)
  omega

/-- If two functions `u, v : Fin m → Fin p` agree at `π 0` and differ somewhere, there is an
earliest edge `e` along `π` where `u` and `v` agree up to `π e` and differ at `π (e + 1)`. -/
theorem exists_perm_edge_of_root_eq_and_ne {p m : ℕ} (hm : 1 ≤ m)
    (π : Equiv.Perm (Fin m)) (u v : Fin m → Fin p)
    (hroot : u (π ⟨0, hm⟩) = v (π ⟨0, hm⟩)) (hne : u ≠ v) :
    ∃ e : Fin (m - 1),
      (∀ e' : Fin (m - 1), e'.val ≤ e.val →
        u (π ⟨e'.val, Nat.lt_of_lt_pred e'.isLt⟩) =
          v (π ⟨e'.val, Nat.lt_of_lt_pred e'.isLt⟩)) ∧
      u (π ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) ≠
        v (π ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) := by
  have hex : ∃ k : ℕ, ∃ hk : k < m, u (π ⟨k, hk⟩) ≠ v (π ⟨k, hk⟩) := by
    by_contra hall
    push Not at hall
    apply hne
    funext pos
    have hpos := hall (π.symm pos).val (π.symm pos).isLt
    simpa using hpos
  let S : Finset ℕ := (Finset.range m).filter (fun k ↦ ∃ hk : k < m, u (π ⟨k, hk⟩) ≠ v (π ⟨k, hk⟩))
  have hSne : S.Nonempty := by
    rcases hex with ⟨k, hk, hkn⟩
    exact ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hk, hk, hkn⟩⟩
  let k₀ : ℕ := S.min' hSne
  have hk₀_mem := S.min'_mem hSne
  have hk₀_lt : k₀ < m := Finset.mem_range.mp (Finset.mem_filter.mp hk₀_mem).1
  have hk₀_ne : u (π ⟨k₀, hk₀_lt⟩) ≠ v (π ⟨k₀, hk₀_lt⟩) :=
    (Finset.mem_filter.mp hk₀_mem).2.2
  have hk₀_pos : 0 < k₀ := by
    by_contra h0
    have hz : k₀ = 0 := by omega
    have hfin : (⟨k₀, hk₀_lt⟩ : Fin m) = ⟨0, hm⟩ := Fin.ext hz
    rw [hfin] at hk₀_ne
    exact hk₀_ne hroot
  refine ⟨⟨k₀ - 1, by omega⟩, fun e' he' ↦ ?_, ?_⟩
  · by_contra hdiff
    have he'_lt : e'.val < m := Nat.lt_of_lt_pred e'.isLt
    have hmem : e'.val ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr he'_lt, he'_lt, hdiff⟩
    have hle := S.min'_le e'.val hmem
    change k₀ ≤ e'.val at hle
    dsimp only at he'
    omega
  · have hidx : (⟨(⟨k₀ - 1, by omega⟩ : Fin (m - 1)).val + 1,
        Nat.add_lt_of_lt_sub (by dsimp only; omega)⟩ : Fin m) = ⟨k₀, hk₀_lt⟩ :=
      Fin.ext (by dsimp only; omega)
    rwa [hidx]

/-- Variation of `mvfF γ₁ μ₁ - mvfF γ₂ μ₂` under simultaneous row-digit shift `setRowDigit` at
an earliest disagreement edge `(i₀, e₀)`. -/
theorem mvfF_row_sub_setRowDigit {a b : ℕ} (p m : Fin a → ℕ) (q n : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (_hm : ∀ i, 1 ≤ m i)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i))) (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ) (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (i₀ : Fin a) (e₀ : Fin (m i₀ - 1))
    {γ₁ γ₂ : Fin (innerRowLen p m)} (μ₁ μ₂ : Fin (innerColLen q n))
    (hpref : ∀ e' : Fin (m i₀ - 1), e'.val ≤ e₀.val →
      innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨e'.val, Nat.lt_of_lt_pred e'.isLt⟩) =
        innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨e'.val, Nat.lt_of_lt_pred e'.isLt⟩))
    (v : Fin (p i₀)) :
    let pos₀ := π i₀ ⟨e₀.val, Nat.lt_of_lt_pred e₀.isLt⟩
    let pos₁ := π i₀ ⟨e₀.val + 1, Nat.add_lt_of_lt_sub e₀.isLt⟩
    let γ₁' := setRowDigit p m hp γ₁ i₀ pos₀ v
    let γ₂' := setRowDigit p m hp γ₂ i₀ pos₀ v
    mvfF p m q n hp hq π σ d c γ₁' μ₁ - mvfF p m q n hp hq π σ d c γ₂' μ₂ =
      (mvfF p m q n hp hq π σ d c γ₁ μ₁ - mvfF p m q n hp hq π σ d c γ₂ μ₂) -
        ((lambdaVal p q / p i₀ : ℕ) : ℤ) *
          ((innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) - (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ)) *
          (innerRowCoord p m hp γ₁ i₀ pos₀ : ℤ) +
        ((lambdaVal p q / p i₀ : ℕ) : ℤ) *
          ((innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) - (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ)) *
          (innerRowCoord p m hp γ₁' i₀ pos₀ : ℤ) := by
  intro pos₀ pos₁ γ₁' γ₂'
  have hpos₀ : innerRowCoord p m hp γ₁ i₀ pos₀ = innerRowCoord p m hp γ₂ i₀ pos₀ :=
    hpref e₀ (le_refl _)
  have hpos₀' : innerRowCoord p m hp γ₁' i₀ pos₀ = innerRowCoord p m hp γ₂' i₀ pos₀ := by
    simp only [γ₁', γ₂', innerRowCoord_setRowDigit_self, hpos₀]
  have hne_pos : pos₁ ≠ pos₀ := by
    intro heq
    have hinj := (π i₀).injective heq
    have hval := congrArg Fin.val hinj
    dsimp only at hval
    omega
  rw [mvfF_def, mvfF_def, mvfF_def, mvfF_def]
  have hlin :
      (∑ i : Fin a, ∑ e : Fin (m i), d i e * (innerRowCoord p m hp γ₁' i e : ℤ)) -
      (∑ i : Fin a, ∑ e : Fin (m i), d i e * (innerRowCoord p m hp γ₂' i e : ℤ)) =
      (∑ i : Fin a, ∑ e : Fin (m i), d i e * (innerRowCoord p m hp γ₁ i e : ℤ)) -
      (∑ i : Fin a, ∑ e : Fin (m i), d i e * (innerRowCoord p m hp γ₂ i e : ℤ)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun e _ ↦ ?_
    by_cases hi : i = i₀
    · subst hi
      by_cases he : e = pos₀
      · subst he; rw [hpos₀, hpos₀', sub_self, sub_self]
      · simp only [γ₁', γ₂', innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ he]
    · simp only [γ₁', γ₂', innerRowCoord_setRowDigit_ne_block _ _ _ _ hi]
  have hquad_other : ∀ i ≠ i₀,
      ((∑ e : Fin (m i - 1),
          (innerRowCoord p m hp γ₁' i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
          (innerRowCoord p m hp γ₁' i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) -
       (∑ e : Fin (m i - 1),
          (innerRowCoord p m hp γ₂' i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
          (innerRowCoord p m hp γ₂' i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) =
      ((∑ e : Fin (m i - 1),
          (innerRowCoord p m hp γ₁ i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
          (innerRowCoord p m hp γ₁ i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) -
       (∑ e : Fin (m i - 1),
          (innerRowCoord p m hp γ₂ i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
          (innerRowCoord p m hp γ₂ i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) := by
    intro i hi
    simp only [γ₁', γ₂', innerRowCoord_setRowDigit_ne_block _ _ _ _ hi]
  have hquad_i₀ :
      (∑ e : Fin (m i₀ - 1),
        ((innerRowCoord p m hp γ₁' i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
         (innerRowCoord p m hp γ₁' i₀ (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
         (innerRowCoord p m hp γ₂' i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
         (innerRowCoord p m hp γ₂' i₀ (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) -
      (∑ e : Fin (m i₀ - 1),
        ((innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
         (innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
         (innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
         (innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) =
      ((innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) - (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ)) *
        ((innerRowCoord p m hp γ₁' i₀ pos₀ : ℤ) - (innerRowCoord p m hp γ₁ i₀ pos₀ : ℤ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
    conv_lhs =>
      arg 2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ e₀)]
    have herase :
        (∑ e ∈ Finset.univ.erase e₀,
          ((innerRowCoord p m hp γ₁' i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
           (innerRowCoord p m hp γ₁' i₀
             (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
           (innerRowCoord p m hp γ₂' i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
           (innerRowCoord p m hp γ₂' i₀
             (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) =
        ∑ e ∈ Finset.univ.erase e₀,
          ((innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
           (innerRowCoord p m hp γ₁ i₀
             (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
           (innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
           (innerRowCoord p m hp γ₂ i₀
             (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) := by
      refine Finset.sum_congr rfl fun e he ↦ ?_
      have hne_e : e ≠ e₀ := Finset.ne_of_mem_erase he
      have hne_e_val : e.val ≠ e₀.val := fun h ↦ hne_e (Fin.ext h)
      have hne_l : π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩ ≠ pos₀ := by
        intro heq
        have hv := congrArg Fin.val ((π i₀).injective heq)
        dsimp only at hv
        exact hne_e_val hv
      rw [innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hne_l,
        innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hne_l]
      by_cases hpred : e.val + 1 = e₀.val
      · have he_le : e.val ≤ e₀.val := by omega
        have heq_l := hpref e he_le
        have hr_eq : (⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩ : Fin (m i₀)) =
            ⟨e₀.val, Nat.lt_of_lt_pred e₀.isLt⟩ := Fin.ext hpred
        have hrg1 : innerRowCoord p m hp γ₁' i₀
            (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) =
            innerRowCoord p m hp γ₂' i₀
            (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) := by
          rw [hr_eq]; exact hpos₀'
        have hrg2 : innerRowCoord p m hp γ₁ i₀
            (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) =
            innerRowCoord p m hp γ₂ i₀
            (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) := by
          rw [hr_eq]; exact hpos₀
        rw [heq_l, hrg1, hrg2, sub_self, sub_self]
      · have hne_r : π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩ ≠ pos₀ := by
          intro heq
          have hv := congrArg Fin.val ((π i₀).injective heq)
          dsimp only at hv
          exact hpred hv
        rw [innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hne_r,
          innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hne_r]
    rw [herase]
    have hterm_e0 :
        (innerRowCoord p m hp γ₁' i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₁' i₀ pos₁ : ℤ) -
          (innerRowCoord p m hp γ₂' i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₂' i₀ pos₁ : ℤ) -
        ((innerRowCoord p m hp γ₁ i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) -
          (innerRowCoord p m hp γ₂ i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ)) =
        ((innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) - (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ)) *
          ((innerRowCoord p m hp γ₁' i₀ pos₀ : ℤ) - (innerRowCoord p m hp γ₁ i₀ pos₀ : ℤ)) := by
      rw [innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hne_pos,
        innerRowCoord_setRowDigit_ne_pos _ _ _ _ _ hne_pos, hpos₀, hpos₀']
      ring
    calc ((innerRowCoord p m hp γ₁' i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₁' i₀ pos₁ : ℤ) -
            (innerRowCoord p m hp γ₂' i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₂' i₀ pos₁ : ℤ) +
            ∑ e ∈ Finset.univ.erase e₀, _) -
          ((innerRowCoord p m hp γ₁ i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) -
            (innerRowCoord p m hp γ₂ i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ) +
            ∑ e ∈ Finset.univ.erase e₀, _)
        = ((innerRowCoord p m hp γ₁' i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₁' i₀ pos₁ : ℤ) -
            (innerRowCoord p m hp γ₂' i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₂' i₀ pos₁ : ℤ)) -
          ((innerRowCoord p m hp γ₁ i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) -
            (innerRowCoord p m hp γ₂ i₀ pos₀ : ℤ) * (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ)) := by
          ring
      _ = _ := hterm_e0
  have hquad_all :
      ((∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          ∑ e : Fin (m i - 1),
            (innerRowCoord p m hp γ₁' i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
            (innerRowCoord p m hp γ₁' i
              (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) -
       (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          ∑ e : Fin (m i - 1),
            (innerRowCoord p m hp γ₂' i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
            (innerRowCoord p m hp γ₂' i
              (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) -
      ((∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          ∑ e : Fin (m i - 1),
            (innerRowCoord p m hp γ₁ i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
            (innerRowCoord p m hp γ₁ i
              (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) -
       (∑ i : Fin a, ((lambdaVal p q / p i : ℕ) : ℤ) *
          ∑ e : Fin (m i - 1),
            (innerRowCoord p m hp γ₂ i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
            (innerRowCoord p m hp γ₂ i
              (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) =
      ((lambdaVal p q / p i₀ : ℕ) : ℤ) *
        ((innerRowCoord p m hp γ₁ i₀ pos₁ : ℤ) - (innerRowCoord p m hp γ₂ i₀ pos₁ : ℤ)) *
        ((innerRowCoord p m hp γ₁' i₀ pos₀ : ℤ) - (innerRowCoord p m hp γ₁ i₀ pos₀ : ℤ)) := by
    have hsub1 : ∀ A B : Fin a → ℤ, (∑ i : Fin a, A i) - (∑ i : Fin a, B i) =
        ∑ i : Fin a, (A i - B i) := fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
    rw [hsub1, hsub1, hsub1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ i₀)]
    have hrest :
        (∑ i ∈ Finset.univ.erase i₀,
          ((((lambdaVal p q / p i : ℕ) : ℤ) * ∑ e : Fin (m i - 1),
              (innerRowCoord p m hp γ₁' i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
              (innerRowCoord p m hp γ₁' i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
            ((lambdaVal p q / p i : ℕ) : ℤ) * ∑ e : Fin (m i - 1),
              (innerRowCoord p m hp γ₂' i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
              (innerRowCoord p m hp γ₂' i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)) -
           (((lambdaVal p q / p i : ℕ) : ℤ) * ∑ e : Fin (m i - 1),
              (innerRowCoord p m hp γ₁ i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
              (innerRowCoord p m hp γ₁ i (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
            ((lambdaVal p q / p i : ℕ) : ℤ) * ∑ e : Fin (m i - 1),
              (innerRowCoord p m hp γ₂ i (π i ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
              (innerRowCoord p m hp γ₂ i
                (π i ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)))) =
        0 := Finset.sum_eq_zero fun i hi ↦ by
      have hi_ne : i ≠ i₀ := Finset.ne_of_mem_erase hi
      have hqo := hquad_other i hi_ne
      rw [← mul_sub, ← mul_sub, hqo, sub_self]
    rw [hrest, add_zero]
    calc _ = ((lambdaVal p q / p i₀ : ℕ) : ℤ) *
            ((∑ e : Fin (m i₀ - 1),
              ((innerRowCoord p m hp γ₁' i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
               (innerRowCoord p m hp γ₁' i₀
                 (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
               (innerRowCoord p m hp γ₂' i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
               (innerRowCoord p m hp γ₂' i₀
                 (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ))) -
            (∑ e : Fin (m i₀ - 1),
              ((innerRowCoord p m hp γ₁ i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
               (innerRowCoord p m hp γ₁ i₀
                 (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ) -
               (innerRowCoord p m hp γ₂ i₀ (π i₀ ⟨e.val, Nat.lt_of_lt_pred e.isLt⟩) : ℤ) *
               (innerRowCoord p m hp γ₂ i₀
                 (π i₀ ⟨e.val + 1, Nat.add_lt_of_lt_sub e.isLt⟩) : ℤ)))) := by
          simp only [← mul_sub, Finset.sum_sub_distrib]
      _ = _ := by rw [hquad_i₀]; ring
  linarith

/-- Variation of `mvfF γ₁ μ₁ - mvfF γ₂ μ₂` under simultaneous column-digit shift `setColDigit`
at an earliest disagreement edge `(j₀, o₀)`. -/
theorem mvfF_col_sub_setColDigit {a b : ℕ} (p m : Fin a → ℕ) (q n : Fin b → ℕ)
    (hp : ∀ i, 0 < p i) (hq : ∀ j, 0 < q j) (_hn : ∀ j, 1 ≤ n j)
    (π : ∀ i : Fin a, Equiv.Perm (Fin (m i))) (σ : ∀ j : Fin b, Equiv.Perm (Fin (n j)))
    (d : ∀ i : Fin a, Fin (m i) → ℤ) (c : ∀ j : Fin b, Fin (n j) → ℤ)
    (j₀ : Fin b) (o₀ : Fin (n j₀ - 1))
    (γ₁ γ₂ : Fin (innerRowLen p m)) {μ₁ μ₂ : Fin (innerColLen q n)}
    (hpref : ∀ o' : Fin (n j₀ - 1), o'.val ≤ o₀.val →
      innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨o'.val, Nat.lt_of_lt_pred o'.isLt⟩) =
        innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨o'.val, Nat.lt_of_lt_pred o'.isLt⟩))
    (v : Fin (q j₀)) :
    let pos₀ := σ j₀ ⟨o₀.val, Nat.lt_of_lt_pred o₀.isLt⟩
    let pos₁ := σ j₀ ⟨o₀.val + 1, Nat.add_lt_of_lt_sub o₀.isLt⟩
    let μ₁' := setColDigit q n hq μ₁ j₀ pos₀ v
    let μ₂' := setColDigit q n hq μ₂ j₀ pos₀ v
    mvfF p m q n hp hq π σ d c γ₁ μ₁' - mvfF p m q n hp hq π σ d c γ₂ μ₂' =
      (mvfF p m q n hp hq π σ d c γ₁ μ₁ - mvfF p m q n hp hq π σ d c γ₂ μ₂) -
        ((lambdaVal p q / q j₀ : ℕ) : ℤ) *
          ((innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) - (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ)) *
          (innerColCoord q n hq μ₁ j₀ pos₀ : ℤ) +
        ((lambdaVal p q / q j₀ : ℕ) : ℤ) *
          ((innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) - (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ)) *
          (innerColCoord q n hq μ₁' j₀ pos₀ : ℤ) := by
  intro pos₀ pos₁ μ₁' μ₂'
  have hpos₀ : innerColCoord q n hq μ₁ j₀ pos₀ = innerColCoord q n hq μ₂ j₀ pos₀ :=
    hpref o₀ (le_refl _)
  have hpos₀' : innerColCoord q n hq μ₁' j₀ pos₀ = innerColCoord q n hq μ₂' j₀ pos₀ := by
    simp only [μ₁', μ₂', innerColCoord_setColDigit_self, hpos₀]
  have hne_pos : pos₁ ≠ pos₀ := by
    intro heq
    have hinj := (σ j₀).injective heq
    have hval := congrArg Fin.val hinj
    dsimp only at hval
    omega
  rw [mvfF_def, mvfF_def, mvfF_def, mvfF_def]
  have hlin :
      (∑ j : Fin b, ∑ o : Fin (n j), c j o * (innerColCoord q n hq μ₁' j o : ℤ)) -
      (∑ j : Fin b, ∑ o : Fin (n j), c j o * (innerColCoord q n hq μ₂' j o : ℤ)) =
      (∑ j : Fin b, ∑ o : Fin (n j), c j o * (innerColCoord q n hq μ₁ j o : ℤ)) -
      (∑ j : Fin b, ∑ o : Fin (n j), c j o * (innerColCoord q n hq μ₂ j o : ℤ)) := by
    simp only [← Finset.sum_sub_distrib, ← mul_sub]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun o _ ↦ ?_
    by_cases hj : j = j₀
    · subst hj
      by_cases ho : o = pos₀
      · subst ho; rw [hpos₀, hpos₀', sub_self, sub_self]
      · simp only [μ₁', μ₂', innerColCoord_setColDigit_ne_pos _ _ _ _ _ ho]
    · simp only [μ₁', μ₂', innerColCoord_setColDigit_ne_block _ _ _ _ hj]
  have hquad_other : ∀ j ≠ j₀,
      ((∑ o : Fin (n j - 1),
          (innerColCoord q n hq μ₁' j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
          (innerColCoord q n hq μ₁' j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) -
       (∑ o : Fin (n j - 1),
          (innerColCoord q n hq μ₂' j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
          (innerColCoord q n hq μ₂' j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) =
      ((∑ o : Fin (n j - 1),
          (innerColCoord q n hq μ₁ j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
          (innerColCoord q n hq μ₁ j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) -
       (∑ o : Fin (n j - 1),
          (innerColCoord q n hq μ₂ j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
          (innerColCoord q n hq μ₂ j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) := by
    intro j hj
    simp only [μ₁', μ₂', innerColCoord_setColDigit_ne_block _ _ _ _ hj]
  have hquad_j₀ :
      (∑ o : Fin (n j₀ - 1),
        ((innerColCoord q n hq μ₁' j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
         (innerColCoord q n hq μ₁' j₀ (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
         (innerColCoord q n hq μ₂' j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
         (innerColCoord q n hq μ₂' j₀ (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) -
      (∑ o : Fin (n j₀ - 1),
        ((innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
         (innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
         (innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
         (innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) =
      ((innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) - (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ)) *
        ((innerColCoord q n hq μ₁' j₀ pos₀ : ℤ) - (innerColCoord q n hq μ₁ j₀ pos₀ : ℤ)) := by
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o₀)]
    conv_lhs =>
      arg 2
      rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ o₀)]
    have herase :
        (∑ o ∈ Finset.univ.erase o₀,
          ((innerColCoord q n hq μ₁' j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
           (innerColCoord q n hq μ₁' j₀
             (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
           (innerColCoord q n hq μ₂' j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
           (innerColCoord q n hq μ₂' j₀
             (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) =
        ∑ o ∈ Finset.univ.erase o₀,
          ((innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
           (innerColCoord q n hq μ₁ j₀
             (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
           (innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
           (innerColCoord q n hq μ₂ j₀
             (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) := by
      refine Finset.sum_congr rfl fun o ho ↦ ?_
      have hne_o : o ≠ o₀ := Finset.ne_of_mem_erase ho
      have hne_o_val : o.val ≠ o₀.val := fun h ↦ hne_o (Fin.ext h)
      have hne_l : σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩ ≠ pos₀ := by
        intro heq
        have hv := congrArg Fin.val ((σ j₀).injective heq)
        dsimp only at hv
        exact hne_o_val hv
      rw [innerColCoord_setColDigit_ne_pos _ _ _ _ _ hne_l,
        innerColCoord_setColDigit_ne_pos _ _ _ _ _ hne_l]
      by_cases hpred : o.val + 1 = o₀.val
      · have ho_le : o.val ≤ o₀.val := by omega
        have heq_l := hpref o ho_le
        have hr_eq : (⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩ : Fin (n j₀)) =
            ⟨o₀.val, Nat.lt_of_lt_pred o₀.isLt⟩ := Fin.ext hpred
        have hrg1 : innerColCoord q n hq μ₁' j₀
            (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) =
            innerColCoord q n hq μ₂' j₀
            (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) := by
          rw [hr_eq]; exact hpos₀'
        have hrg2 : innerColCoord q n hq μ₁ j₀
            (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) =
            innerColCoord q n hq μ₂ j₀
            (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) := by
          rw [hr_eq]; exact hpos₀
        rw [heq_l, hrg1, hrg2, sub_self, sub_self]
      · have hne_r : σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩ ≠ pos₀ := by
          intro heq
          have hv := congrArg Fin.val ((σ j₀).injective heq)
          dsimp only at hv
          exact hpred hv
        rw [innerColCoord_setColDigit_ne_pos _ _ _ _ _ hne_r,
          innerColCoord_setColDigit_ne_pos _ _ _ _ _ hne_r]
    rw [herase]
    have hterm_o0 :
        (innerColCoord q n hq μ₁' j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₁' j₀ pos₁ : ℤ) -
          (innerColCoord q n hq μ₂' j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₂' j₀ pos₁ : ℤ) -
        ((innerColCoord q n hq μ₁ j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) -
          (innerColCoord q n hq μ₂ j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ)) =
        ((innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) - (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ)) *
          ((innerColCoord q n hq μ₁' j₀ pos₀ : ℤ) - (innerColCoord q n hq μ₁ j₀ pos₀ : ℤ)) := by
      rw [innerColCoord_setColDigit_ne_pos _ _ _ _ _ hne_pos,
        innerColCoord_setColDigit_ne_pos _ _ _ _ _ hne_pos, hpos₀, hpos₀']
      ring
    calc ((innerColCoord q n hq μ₁' j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₁' j₀ pos₁ : ℤ) -
            (innerColCoord q n hq μ₂' j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₂' j₀ pos₁ : ℤ) +
            ∑ o ∈ Finset.univ.erase o₀, _) -
          ((innerColCoord q n hq μ₁ j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) -
            (innerColCoord q n hq μ₂ j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ) +
            ∑ o ∈ Finset.univ.erase o₀, _)
        = ((innerColCoord q n hq μ₁' j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₁' j₀ pos₁ : ℤ) -
            (innerColCoord q n hq μ₂' j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₂' j₀ pos₁ : ℤ)) -
          ((innerColCoord q n hq μ₁ j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) -
            (innerColCoord q n hq μ₂ j₀ pos₀ : ℤ) * (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ)) := by
          ring
      _ = _ := hterm_o0
  have hquad_all :
      ((∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          ∑ o : Fin (n j - 1),
            (innerColCoord q n hq μ₁' j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
            (innerColCoord q n hq μ₁' j
              (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) -
       (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          ∑ o : Fin (n j - 1),
            (innerColCoord q n hq μ₂' j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
            (innerColCoord q n hq μ₂' j
              (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) -
      ((∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          ∑ o : Fin (n j - 1),
            (innerColCoord q n hq μ₁ j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
            (innerColCoord q n hq μ₁ j
              (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) -
       (∑ j : Fin b, ((lambdaVal p q / q j : ℕ) : ℤ) *
          ∑ o : Fin (n j - 1),
            (innerColCoord q n hq μ₂ j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
            (innerColCoord q n hq μ₂ j
              (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) =
      ((lambdaVal p q / q j₀ : ℕ) : ℤ) *
        ((innerColCoord q n hq μ₁ j₀ pos₁ : ℤ) - (innerColCoord q n hq μ₂ j₀ pos₁ : ℤ)) *
        ((innerColCoord q n hq μ₁' j₀ pos₀ : ℤ) - (innerColCoord q n hq μ₁ j₀ pos₀ : ℤ)) := by
    have hsub1 : ∀ A B : Fin b → ℤ, (∑ j : Fin b, A j) - (∑ j : Fin b, B j) =
        ∑ j : Fin b, (A j - B j) := fun _ _ ↦ (Finset.sum_sub_distrib _ _).symm
    rw [hsub1, hsub1, hsub1]
    rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ j₀)]
    have hrest :
        (∑ j ∈ Finset.univ.erase j₀,
          ((((lambdaVal p q / q j : ℕ) : ℤ) * ∑ o : Fin (n j - 1),
              (innerColCoord q n hq μ₁' j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
              (innerColCoord q n hq μ₁' j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
            ((lambdaVal p q / q j : ℕ) : ℤ) * ∑ o : Fin (n j - 1),
              (innerColCoord q n hq μ₂' j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
              (innerColCoord q n hq μ₂' j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)) -
           (((lambdaVal p q / q j : ℕ) : ℤ) * ∑ o : Fin (n j - 1),
              (innerColCoord q n hq μ₁ j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
              (innerColCoord q n hq μ₁ j (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
            ((lambdaVal p q / q j : ℕ) : ℤ) * ∑ o : Fin (n j - 1),
              (innerColCoord q n hq μ₂ j (σ j ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
              (innerColCoord q n hq μ₂ j
                (σ j ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)))) =
        0 := Finset.sum_eq_zero fun j hj ↦ by
      have hj_ne : j ≠ j₀ := Finset.ne_of_mem_erase hj
      have hqo := hquad_other j hj_ne
      rw [← mul_sub, ← mul_sub, hqo, sub_self]
    rw [hrest, add_zero]
    calc _ = ((lambdaVal p q / q j₀ : ℕ) : ℤ) *
            ((∑ o : Fin (n j₀ - 1),
              ((innerColCoord q n hq μ₁' j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
               (innerColCoord q n hq μ₁' j₀
                 (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
               (innerColCoord q n hq μ₂' j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
               (innerColCoord q n hq μ₂' j₀
                 (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ))) -
            (∑ o : Fin (n j₀ - 1),
              ((innerColCoord q n hq μ₁ j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
               (innerColCoord q n hq μ₁ j₀
                 (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ) -
               (innerColCoord q n hq μ₂ j₀ (σ j₀ ⟨o.val, Nat.lt_of_lt_pred o.isLt⟩) : ℤ) *
               (innerColCoord q n hq μ₂ j₀
                 (σ j₀ ⟨o.val + 1, Nat.add_lt_of_lt_sub o.isLt⟩) : ℤ)))) := by
          simp only [← mul_sub, Finset.sum_sub_distrib]
      _ = _ := by rw [hquad_j₀]; ring
  linarith

end PhaseDifferenceHelpers

end Papers.arxiv_2301_02400
