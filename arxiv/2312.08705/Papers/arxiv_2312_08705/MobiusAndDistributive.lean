module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alex Bouquet, Andrés R. Vindas-Meléndez,
   "Combinatorial Results on Barcode Lattices", arXiv:2312.08705,
   https://arxiv.org/abs/2312.08705, DOI: https://doi.org/10.1007/s11083-024-09670-0. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.CoxeterPoset.WeakMobius
public import PaperLib.Combinatorics.PermutationPattern.SmallPatterns
public import Papers.arxiv_2312_08705.Basic

import PaperLib.Order.MobiusInversion.Inversion

/-!
# Möbius Function and Distributivity of Combinatorial Barcode Lattices

This module formalizes the Möbius-function formula and distributivity characterization for the
combinatorial barcode lattice `BL(m) = Barcode m hm`:

1. **Möbius function (`prop:mobius`, repaired)**: transport `IncidenceAlgebra.mu 𝕜 s t` along
   `barcodeOrderIsoPermIic` to the right weak order on `Equiv.Perm (Fin (∑ i, m i))`, and deduce
   Björner's weak-order formula: `IncidenceAlgebra.mu 𝕜 s t = (-1 : 𝕜) ^ J.card` when `s ≤ t` and
   `t.toPerm = s.toPerm * w₀(J)` for a subset `J` of simple reflections, and `0` when `¬ s ≤ t` or
   no such `J` exists.
2. **Distributivity of `321`-avoiding right-weak intervals**: for any permutation
   `w : Equiv.Perm (Fin M)` avoiding `321`, `u ↦ (TauCeti.permCoxeterSystem M).leftInversions u`
   induces an injective lattice homomorphism from `Set.Iic (RightWeak.ofElem w)` into
   `Set (Equiv.Perm (Fin M))`, proving `a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)`.
3. **Distributivity characterization of `BL(m)` (repaired)**: `betaPerm m hm` avoids `321` iff
   `(Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ 2 ≤ m i).card ≤ 1`. When at least two
   indices `i` satisfy `i + 1 < n ∧ 2 ≤ m i`, an explicit `S₃`-hexagon interval embedded in
   `BL(m)` yields a triple violating distributivity, establishing `isDistrib_barcode_iff`.

## Main declarations

* `Papers.arxiv_2312_08705.mu_barcode_eq_rightWeak`,
  `Papers.arxiv_2312_08705.mu_barcode_eq_neg_one_pow`,
  `Papers.arxiv_2312_08705.mu_barcode_eq_zero_of_not_le`,
  `Papers.arxiv_2312_08705.mu_barcode_eq_zero_of_forall_ne`: repaired Möbius formula on
  `Barcode m hm`.
* `Papers.arxiv_2312_08705.erratum_mobius_not_le_counterexample`,
  `Papers.arxiv_2312_08705.erratum_mobius_non_simple_counterexample`: counterexamples in
  `BL(2, 1)` and `BL(2, 2, 2)` showing the necessity of `s ≤ t` and restricting `J` to simple
  reflections.
* `Papers.arxiv_2312_08705.leftInversions_sup_Iic_of_avoids321`,
  `Papers.arxiv_2312_08705.leftInversions_inf_Iic_of_avoids321`,
  `Papers.arxiv_2312_08705.leftInversionsLatticeHomIicOfAvoids321`,
  `Papers.arxiv_2312_08705.inf_sup_left_Iic_of_avoids321`: `321`-avoidance and
  distributivity of `[1, w]_R`.
* `Papers.arxiv_2312_08705.betaPerm_avoids_321_iff`,
  `Papers.arxiv_2312_08705.exists_not_inf_sup_left_barcode_of_two_le`,
  `Papers.arxiv_2312_08705.isDistrib_barcode_iff`: repaired distributivity criterion for
  `Barcode m hm`.
* `Papers.arxiv_2312_08705.erratum_distributive_counterexample`,
  `Papers.arxiv_2312_08705.distributive_barcode_two_two`,
  `Papers.arxiv_2312_08705.distributive_barcode_one_two_two`: `BL(2, 2, 1)` non-distributivity
  counterexample and `BL(2, 2)` / `BL(1, 2, 2)` positive witnesses.

## Source correspondence

`main.tex` (Section 3, lines 311–348):

* Proposition `\label{prop:mobius}` (`lines 313–325`): `mu_barcode_eq_rightWeak`,
  `mu_barcode_eq_neg_one_pow`, `mu_barcode_eq_zero_of_not_le`, `mu_barcode_eq_zero_of_forall_ne`,
  `erratum_mobius_not_le_counterexample`, `erratum_mobius_non_simple_counterexample`.
* Distributive Corollary (`lines 327–347`): `inf_sup_left_Iic_of_avoids321`,
  `betaPerm_avoids_321_iff`, `exists_not_inf_sup_left_barcode_of_two_le`,
  `isDistrib_barcode_iff`, `erratum_distributive_counterexample`,
  `distributive_barcode_two_two`, `distributive_barcode_one_two_two`.

## Formalization Notes

* `main.tex` (`\label{prop:mobius}`, lines 313–321): the stated
  piecewise formula for `μ(s, t)` omits the order condition `s ≤ t` (`s = 121`, `t = 112` in
  `BL(2, 1)` satisfy `t.toPerm = s.toPerm * w₀({1})` yet `¬ s ≤ t` and `μ(s, t) = 0`) and
  quantifies over arbitrary subsets `J ⊆ S_M` rather than subsets of simple reflections
  (`s = 121233`, `t = 123213` in `BL(2, 2, 2)` satisfy `s ≤ t` and
  `t.toPerm = s.toPerm * Equiv.swap 2 4` yet `μ(s, t) = 1 ≠ (-1)^1`).
* `main.tex` (Distributive Corollary, lines 327–347): the stated
  characterization `#{i | m_i ≥ 2} ≤ 2` overlooks that the first occurrence `n_1` precedes
  `(n-1)_2, …, 1_2` in `β`. The sharp condition is `#{i | i + 1 < n ∧ 2 ≤ m_i} ≤ 1`; in
  particular, `BL(2, 2, 1)` has `#{i | m_i ≥ 2} = 2 ≤ 2` yet is not distributive.
-/

@[expose] public section

namespace Papers.arxiv_2312_08705

/-! ### 1. Möbius function of `BL(m)` (repaired `prop:mobius` and Erratum #1) -/

section MobiusFunction

open TauCeti TauCeti.BraidGroup

/-- Transport of the Möbius function on `Barcode m hm` to the right weak order on `S_M` via
`barcodeOrderIsoPermIic`. -/
theorem mu_barcode_eq_rightWeak {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜]
    {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i} (s t : Barcode m hm) :
    IncidenceAlgebra.mu 𝕜 s t =
      IncidenceAlgebra.mu 𝕜
        (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem (∑ i, m i)) s.toPerm)
        (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem (∑ i, m i)) t.toPerm) := by
  have hs : (barcodeOrderIsoPermIic m hm s).1 =
      CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem (∑ i, m i)) s.toPerm :=
    CoxeterSystem.RightWeak.ext (barcodeOrderIsoPermIic_apply_elem s)
  have ht : (barcodeOrderIsoPermIic m hm t).1 =
      CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem (∑ i, m i)) t.toPerm :=
    CoxeterSystem.RightWeak.ext (barcodeOrderIsoPermIic_apply_elem t)
  rw [← OrderIso.mu_map (barcodeOrderIsoPermIic m hm) s t, IncidenceAlgebra.mu_subtype_Iic, hs, ht]

/-- **Repaired Möbius formula on `BL(m)` (non-vanishing case)**: if `s ≤ t` in `Barcode m hm`
and `t.toPerm = s.toPerm * w₀(J)` for a subset `J` of simple reflections of
`TauCeti.permCoxeterSystem (∑ i, m i)`, then `IncidenceAlgebra.mu 𝕜 s t = (-1 : 𝕜) ^ J.card`. -/
theorem mu_barcode_eq_neg_one_pow {𝕜 : Type*} [Ring 𝕜]
    {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i} {s t : Barcode m hm}
    (hst : s ≤ t) {J : Finset (Fin ((∑ i, m i) - 1))}
    (ht : t.toPerm = s.toPerm *
      (((permCoxeterSystem (∑ i, m i)).parabolicSystem (J : Set _)).longestElement :
        Equiv.Perm (Fin (∑ i, m i)))) :
    IncidenceAlgebra.mu 𝕜 s t = (-1 : 𝕜) ^ J.card := by
  rw [mu_barcode_eq_rightWeak]
  exact (permCoxeterSystem (∑ i, m i)).mu_rightWeak_eq_neg_one_pow
    (Barcode.le_iff_rightWeakLE.mp hst) ht

/-- Vanishing of the Möbius function on `Barcode m hm` when `¬ s ≤ t`. -/
theorem mu_barcode_eq_zero_of_not_le {𝕜 : Type*} [AddCommGroup 𝕜] [One 𝕜]
    {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i} {s t : Barcode m hm} (hst : ¬ s ≤ t) :
    IncidenceAlgebra.mu 𝕜 s t = 0 :=
  IncidenceAlgebra.apply_eq_zero_of_not_le hst _

/-- **Repaired Möbius formula on `BL(m)` (vanishing case)**: if `t.toPerm` is not of the form
`s.toPerm * w₀(J)` for any subset `J` of simple reflections of
`TauCeti.permCoxeterSystem (∑ i, m i)`, then `IncidenceAlgebra.mu 𝕜 s t = 0`. -/
theorem mu_barcode_eq_zero_of_forall_ne {𝕜 : Type*} [Ring 𝕜]
    {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i} {s t : Barcode m hm}
    (ht : ∀ J : Finset (Fin ((∑ i, m i) - 1)), t.toPerm ≠ s.toPerm *
      (((permCoxeterSystem (∑ i, m i)).parabolicSystem (J : Set _)).longestElement :
        Equiv.Perm (Fin (∑ i, m i)))) :
    IncidenceAlgebra.mu 𝕜 s t = 0 := by
  rw [mu_barcode_eq_rightWeak]
  exact (permCoxeterSystem (∑ i, m i)).mu_rightWeak_eq_zero_of_forall_ne ht

private def barcodeOfVec {n L : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (hsum : ∑ i, m i = L) (w : Fin L → Fin n)
    (hc : ∀ i : Fin n, (Finset.univ.filter fun p : Fin L ↦ w p = i).card = m i)
    (hf : ∀ i₁ i₂ : Fin n, i₁ < i₂ → ∀ q : Fin L, w q = i₂ → ∃ r < q, w r = i₁) :
    Barcode m hm where
  word := w ∘ finCongr hsum
  count_eq' i := by rw [← hc i]; exact Finset.card_equiv (finCongr hsum) fun p ↦ by simp
  firstOcc_strictMono' i₁ i₂ hi := by
    rw [wordFirstOcc_lt_iff]
    intro p hp
    obtain ⟨r, hr, hrw⟩ := hf i₁ i₂ hi (finCongr hsum p) hp
    exact ⟨(finCongr hsum).symm r, by
      simpa [Fin.lt_def, finCongr_symm, finCongr_apply, Fin.val_cast] using hr,
      by simpa using hrw⟩

private lemma toPerm_eq_of_vec {n L : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {hsum : ∑ i, m i = L} (s : Barcode m hm) (w : Fin L → Fin n)
    (hw : s.word = w ∘ finCongr hsum) (σ : Equiv.Perm (Fin L))
    (hσ : ∀ k : Fin L,
      ∑ r ∈ Finset.Iio (w k), m r +
        (Finset.univ.filter fun p : Fin L ↦ p < k ∧ w p = w k).card =
      (σ k).1) :
    s.toPerm = (finCongr hsum).trans (σ.trans (finCongr hsum).symm) := by
  ext p
  rw [Barcode.toPerm_apply, val_finSigmaFinEquiv_eq_sum_Iio]
  dsimp only
  have hrank : s.rankAt p =
      (Finset.univ.filter fun q : Fin L ↦
        q < finCongr hsum p ∧ w q = w (finCongr hsum p)).card := by
    rw [Barcode.rankAt_def, hw]
    exact Finset.card_equiv (finCongr hsum) fun q ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Function.comp_apply,
        finCongr_apply, Fin.lt_def, Fin.val_cast]
  have hwp : s.word p = w (finCongr hsum p) := by rw [hw]; rfl
  rw [hwp, hrank]
  dsimp only [Equiv.trans_apply, finCongr_symm, finCongr_apply, Fin.val_cast]
  exact hσ (finCongr hsum p)

private lemma finCongr_lt_iff {a b : ℕ} (h : a = b) (x y : Fin a) :
    finCongr h x < finCongr h y ↔ x < y := by
  simp only [Fin.lt_def, finCongr_apply, Fin.val_cast]

private lemma finCongr_symm_lt_iff {a b : ℕ} (h : a = b) (x y : Fin b) :
    (finCongr h).symm x < (finCongr h).symm y ↔ x < y := by
  simp only [Fin.lt_def, finCongr_symm, finCongr_apply, Fin.val_cast]

private lemma swap_finCongr_symm {a b : ℕ} (h : a = b) (x y : Fin b) :
    Equiv.swap ((finCongr h).symm x) ((finCongr h).symm y) =
      (finCongr h).trans ((Equiv.swap x y).trans (finCongr h).symm) := by
  ext p
  simp only [Equiv.trans_apply, Equiv.swap_apply_def,
    Fin.ext_iff, finCongr_symm, finCongr_apply, Fin.val_cast]
  split_ifs <;> rfl

private lemma le_iff_perm_inversion_finCongr {n L : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (hsum : ∑ i, m i = L) {s t : Barcode m hm} {σ τ : Equiv.Perm (Fin L)}
    (hs : s.toPerm = (finCongr hsum).trans (σ.trans (finCongr hsum).symm))
    (ht : t.toPerm = (finCongr hsum).trans (τ.trans (finCongr hsum).symm)) :
    s ≤ t ↔ ∀ x y : Fin L, x < y → σ.symm y < σ.symm x → τ.symm y < τ.symm x := by
  have hsymm_s : ∀ z : Fin (∑ i, m i),
      s.toPerm.symm z = (finCongr hsum).symm (σ.symm (finCongr hsum z)) := fun z ↦ by
    rw [Equiv.symm_apply_eq, hs]; simp
  have hsymm_t : ∀ z : Fin (∑ i, m i),
      t.toPerm.symm z = (finCongr hsum).symm (τ.symm (finCongr hsum z)) := fun z ↦ by
    rw [Equiv.symm_apply_eq, ht]; simp
  rw [Barcode.le_iff_perm_inversion]
  refine ⟨fun h x y hxy hσ ↦ ?_, fun h x y hxy hσ ↦ ?_⟩
  · have h' := h (x := (finCongr hsum).symm x) (y := (finCongr hsum).symm y)
      ((finCongr_symm_lt_iff hsum x y).mpr hxy)
      (by rw [hsymm_s, hsymm_s, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
        finCongr_symm_lt_iff]; exact hσ)
    rwa [hsymm_t, hsymm_t, Equiv.apply_symm_apply, Equiv.apply_symm_apply,
      finCongr_symm_lt_iff] at h'
  · have h' := h (finCongr hsum x) (finCongr hsum y)
      ((finCongr_lt_iff hsum x y).mpr hxy)
      (by rw [hsymm_s, hsymm_s] at hσ; exact (finCongr_symm_lt_iff hsum _ _).mp hσ)
    rw [hsymm_t, hsymm_t, finCongr_symm_lt_iff]; exact h'

private lemma conj_finCongr_mul {a b : ℕ} (h : a = b) (σ τ : Equiv.Perm (Fin b)) :
    (finCongr h).trans (σ.trans (finCongr h).symm) *
      (finCongr h).trans (τ.trans (finCongr h).symm) =
      (finCongr h).trans ((σ * τ).trans (finCongr h).symm) := by
  ext p; simp [Equiv.Perm.mul_apply]

private lemma eq_parabolic_longestElement_of_forall_isRightDescent
    {B W : Type*} [Group W] {M : CoxeterMatrix B} (cs : CoxeterSystem M W)
    {J : Set B} [Finite (cs.parabolic J)] {w : W} (hw : w ∈ cs.parabolic J)
    (hdesc : ∀ i ∈ J, cs.IsRightDescent w i) :
    ((cs.parabolicSystem J).longestElement : W) = w := by
  let csJ := cs.parabolicSystem J
  symm; by_contra hne
  have hne1 : (⟨w, hw⟩ : cs.parabolic J)⁻¹ * csJ.longestElement ≠ 1 := fun h ↦
    hne (congrArg (Subtype.val : cs.parabolic J → W) (inv_mul_eq_one.mp h))
  obtain ⟨i, hi⟩ := csJ.exists_leftDescent_of_ne_one hne1
  have hm := csJ.mem_leftInversions.mpr ((csJ.isLeftInversion_simple_iff_isLeftDescent _ _).mpr hi)
  rw [csJ.leftInversions_mul_longestElement] at hm
  have hld : csJ.IsLeftDescent (⟨w, hw⟩ : cs.parabolic J)⁻¹ i := by
    rw [csJ.isLeftDescent_inv_iff, csJ.isRightDescent_iff, cs.parabolicSystem_length,
      Subgroup.coe_mul, cs.parabolicSystem_simple, cs.parabolicSystem_length]
    exact cs.isRightDescent_iff.mp (hdesc i.1 i.2)
  exact hm.2 (csJ.mem_leftInversions.mpr
    ((csJ.isLeftInversion_simple_iff_isLeftDescent _ _).mpr hld))

/-- **Erratum #1 (omitted `s ≤ t` condition)**: in `BL(2, 1)`, `s = 121` and `t = 112` satisfy
`t.toPerm = s.toPerm * w₀({1})`, yet `¬ s ≤ t` and `IncidenceAlgebra.mu ℤ s t = 0 ≠ (-1) ^ 1`. -/
theorem erratum_mobius_not_le_counterexample :
    let cs := permCoxeterSystem (∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i)
    let j1 : Fin ((∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i) - 1) := ⟨1, by decide⟩
    ∃ s t : Barcode (![2, 1] : Fin 2 → ℕ) (by decide),
      s.word = ![0, 1, 0] ∘ finCongr (by decide : ∑ i : Fin 2, ![2, 1] i = 3) ∧
      t.word = ![0, 0, 1] ∘ finCongr (by decide : ∑ i : Fin 2, ![2, 1] i = 3) ∧
      t.toPerm = s.toPerm *
        ((cs.parabolicSystem {j1}).longestElement :
          Equiv.Perm (Fin (∑ i : Fin 2, (![2, 1] : Fin 2 → ℕ) i))) ∧
      ¬ s ≤ t ∧
      IncidenceAlgebra.mu ℤ s t = 0 ∧
      IncidenceAlgebra.mu ℤ s t ≠ (-1 : ℤ) ^ ({j1} : Finset _).card := by
  let m : Fin 2 → ℕ := ![2, 1]
  let hm : ∀ i, 0 < m i := by decide
  have hsum : ∑ i, m i = 3 := by decide
  let s : Barcode m hm := barcodeOfVec m hm hsum ![0, 1, 0] (by decide) (by decide)
  let t : Barcode m hm := barcodeOfVec m hm hsum ![0, 0, 1] (by decide) (by decide)
  let σ : Equiv.Perm (Fin 3) := Equiv.swap 1 2
  have hs_perm : s.toPerm = (finCongr hsum).trans (σ.trans (finCongr hsum).symm) :=
    toPerm_eq_of_vec s ![0, 1, 0] rfl σ fun k ↦ by
      fin_cases k <;> (dsimp only [m, σ]; decide)
  have ht_perm : t.toPerm =
      (finCongr hsum).trans ((1 : Equiv.Perm (Fin 3)).trans (finCongr hsum).symm) :=
    toPerm_eq_of_vec t ![0, 0, 1] rfl 1 fun k ↦ by
      fin_cases k <;> (dsimp only [m]; decide)
  let cs := permCoxeterSystem (∑ i, m i)
  let j1 : Fin ((∑ i, m i) - 1) := ⟨1, by decide⟩
  have hstr1 : strand j1 = (finCongr hsum).symm 1 := by
    apply Fin.ext; rw [val_strand]; simp [j1, finCongr_symm, finCongr_apply]
  have hstrS1 : strandSucc j1 = (finCongr hsum).symm 2 := by
    apply Fin.ext; rw [val_strandSucc]; simp [j1, finCongr_symm, finCongr_apply]
  have hsimple1 : cs.simple j1 = (finCongr hsum).trans (σ.trans (finCongr hsum).symm) := by
    rw [permCoxeterSystem_simple, transposition_eq_swap, hstr1, hstrS1]
    exact swap_finCongr_symm hsum 1 2
  have hw0 : ((cs.parabolicSystem {j1}).longestElement : Equiv.Perm (Fin (∑ i, m i))) =
      cs.simple j1 := by
    refine eq_parabolic_longestElement_of_forall_isRightDescent cs
      (cs.simple_mem_parabolic (Set.mem_singleton j1)) fun i hi ↦ ?_
    rcases Set.mem_singleton_iff.mp hi with rfl
    rw [cs.isRightDescent_iff, cs.simple_mul_simple_self, cs.length_one, cs.length_simple]
  have hmul : t.toPerm = s.toPerm *
      ((cs.parabolicSystem {j1}).longestElement : Equiv.Perm (Fin (∑ i, m i))) := by
    rw [hw0, hsimple1, hs_perm, ht_perm, conj_finCongr_mul]
    simp [σ]
  have hnot_le : ¬ s ≤ t := by
    rw [le_iff_perm_inversion_finCongr hsum hs_perm ht_perm]
    decide
  have hmu : IncidenceAlgebra.mu ℤ s t = 0 := mu_barcode_eq_zero_of_not_le hnot_le
  refine ⟨s, t, rfl, rfl, hmul, hnot_le, hmu, ?_⟩
  rw [hmu]; decide

/-- **Erratum #1 (arbitrary `J ⊆ S_M` vs. simple reflections)**: in `BL(2, 2, 2)`,
`s = 121233` (`exampleTwoTwoTwoStep`) and `t = 123213` satisfy `s ≤ t` and
`t.toPerm = s.toPerm * Equiv.swap 2 4`, where `Equiv.swap 2 4` is a non-simple transposition
generating a `2`-element subgroup with top element `Equiv.swap 2 4`, yet
`IncidenceAlgebra.mu ℤ s t = 1 ≠ (-1 : ℤ) ^ 1`. -/
theorem erratum_mobius_non_simple_counterexample :
    let s : Barcode (![2, 2, 2] : Fin 3 → ℕ) (by decide) := exampleTwoTwoTwoStep
    let g : Equiv.Perm (Fin (∑ i : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) i)) :=
      Equiv.swap ⟨2, by decide⟩ ⟨4, by decide⟩
    let cs := permCoxeterSystem (∑ i : Fin 3, (![2, 2, 2] : Fin 3 → ℕ) i)
    ∃ t : Barcode (![2, 2, 2] : Fin 3 → ℕ) (by decide),
      t.word = ![0, 1, 2, 1, 0, 2] ∘ finCongr (by decide : ∑ i : Fin 3, ![2, 2, 2] i = 6) ∧
      s ≤ t ∧
      t.toPerm = s.toPerm * g ∧
      g ∉ Set.range cs.simple ∧
      Nat.card (Subgroup.closure {g}) = 2 ∧
      (∀ x ∈ Subgroup.closure {g}, cs.RightWeakLE x g) ∧
      IncidenceAlgebra.mu ℤ s t = 1 ∧
      IncidenceAlgebra.mu ℤ s t ≠ (-1 : ℤ) ^ ({g} : Finset _).card := by
  let m : Fin 3 → ℕ := ![2, 2, 2]
  let hm : ∀ i, 0 < m i := by decide
  have hsum : ∑ i, m i = 6 := by decide
  let s : Barcode m hm := exampleTwoTwoTwoStep
  let t : Barcode m hm := barcodeOfVec m hm hsum ![0, 1, 2, 1, 0, 2] (by decide) (by decide)
  let σ : Equiv.Perm (Fin 6) := Equiv.swap 1 2
  let g0 : Equiv.Perm (Fin 6) := Equiv.swap 2 4
  let τ : Equiv.Perm (Fin 6) := σ * g0
  have hs_perm : s.toPerm = (finCongr hsum).trans (σ.trans (finCongr hsum).symm) :=
    toPerm_eq_of_vec s ![0, 1, 0, 1, 2, 2] rfl σ fun k ↦ by
      fin_cases k <;> (dsimp only [m, σ]; decide)
  have ht_perm : t.toPerm = (finCongr hsum).trans (τ.trans (finCongr hsum).symm) :=
    toPerm_eq_of_vec t ![0, 1, 2, 1, 0, 2] rfl τ fun k ↦ by
      fin_cases k <;> (dsimp only [m, τ, σ, g0]; decide)
  let g : Equiv.Perm (Fin (∑ i, m i)) := Equiv.swap ⟨2, by decide⟩ ⟨4, by decide⟩
  let cs := permCoxeterSystem (∑ i, m i)
  have hst : s ≤ t := by
    rw [le_iff_perm_inversion_finCongr hsum hs_perm ht_perm]
    decide
  have hg_conj : g = (finCongr hsum).trans (g0.trans (finCongr hsum).symm) :=
    swap_finCongr_symm hsum 2 4
  have htg : t.toPerm = s.toPerm * g := by
    rw [ht_perm, hs_perm, hg_conj, conj_finCongr_mul]
  have hg_nonsimple : g ∉ Set.range cs.simple := by
    rintro ⟨i, hi⟩
    have h2 := congrArg (fun π : Equiv.Perm (Fin (∑ i, m i)) ↦ (π ⟨2, by decide⟩).1) hi
    have hg2 : (g ⟨2, by decide⟩).1 = 4 := by simp [g]
    rw [hg2, permCoxeterSystem_simple, transposition_eq_swap, Equiv.swap_apply_def] at h2
    split_ifs at h2 with hc1 hc2
    · have hc1' : 2 = i.1 := by simpa [Fin.ext_iff, val_strand] using hc1
      have h2' : i.1 + 1 = 4 := by simpa [val_strandSucc] using h2
      omega
    · have hc2' : 2 = i.1 + 1 := by simpa [Fin.ext_iff, val_strandSucc] using hc2
      have h2' : i.1 = 4 := by simpa [val_strand] using h2
      omega
    · exact absurd h2 (by decide)
  have hg_sq : g * g = 1 := Equiv.swap_mul_self _ _
  have hg_ne1 : g ≠ 1 := by
    intro h
    have h2 := congrArg (fun π : Equiv.Perm (Fin (∑ i, m i)) ↦ (π ⟨2, by decide⟩).1) h
    simp [g] at h2
  have hmem_cl : ∀ x, x ∈ Subgroup.closure {g} ↔ x = 1 ∨ x = g := fun x ↦ by
    refine ⟨fun hx ↦ ?_, ?_⟩
    · refine Subgroup.closure_induction (fun y hy ↦ Or.inr (Set.mem_singleton_iff.mp hy))
        (Or.inl rfl) (fun _ _ _ _ ha hb ↦ ?_) (fun _ _ ha ↦ ?_) hx
      · rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simp [hg_sq]
      · rcases ha with rfl | rfl
        · exact Or.inl inv_one
        · exact Or.inr (inv_eq_of_mul_eq_one_right hg_sq)
    · rintro (rfl | rfl)
      · exact one_mem _
      · exact Subgroup.subset_closure (Set.mem_singleton g)
  have hcard_cl : Nat.card (Subgroup.closure {g}) = 2 := by
    classical
    let eBool : Subgroup.closure {g} ≃ Bool :=
      { toFun := fun x ↦ decide (x.1 = g)
        invFun := fun b ↦ if b then ⟨g, (hmem_cl g).mpr (Or.inr rfl)⟩ else 1
        left_inv := fun ⟨x, hx⟩ ↦ by
          rcases (hmem_cl x).mp hx with rfl | rfl
          · simp [hg_ne1.symm]; rfl
          · simp
        right_inv := fun b ↦ by cases b <;> simp [hg_ne1.symm] }
    rw [Nat.card_congr eBool, Nat.card_eq_fintype_card, Fintype.card_bool]
  have htop_cl : ∀ x ∈ Subgroup.closure {g}, cs.RightWeakLE x g := fun x hx ↦ by
    rcases (hmem_cl x).mp hx with rfl | rfl
    · exact cs.one_rightWeakLE g
    · exact cs.rightWeakLE_refl g
  let j2 : Fin ((∑ i, m i) - 1) := ⟨2, by decide⟩
  let j3 : Fin ((∑ i, m i) - 1) := ⟨3, by decide⟩
  let J : Finset (Fin ((∑ i, m i) - 1)) := {j2, j3}
  have hg_word : g = cs.simple j2 * cs.simple j3 * cs.simple j2 := by
    rw [permCoxeterSystem_simple, permCoxeterSystem_simple,
      transposition_eq_swap, transposition_eq_swap, hg_conj]
    have hstr2 : strand j2 = (finCongr hsum).symm 2 := Fin.ext (by simp [j2, val_strand])
    have hstrS2 : strandSucc j2 = (finCongr hsum).symm 3 := Fin.ext (by simp [j2, val_strandSucc])
    have hstr3 : strand j3 = (finCongr hsum).symm 3 := Fin.ext (by simp [j3, val_strand])
    have hstrS3 : strandSucc j3 = (finCongr hsum).symm 4 := Fin.ext (by simp [j3, val_strandSucc])
    rw [hstr2, hstrS2, hstr3, hstrS3, swap_finCongr_symm hsum 2 3,
      swap_finCongr_symm hsum 3 4, conj_finCongr_mul, conj_finCongr_mul]
    congr 2
    exact Equiv.Perm.ext fun p ↦ by fin_cases p <;> (dsimp only [g0]; decide)
  have hg_mem : g ∈ cs.parabolic (J : Set _) := by
    rw [hg_word]
    exact mul_mem (mul_mem (cs.simple_mem_parabolic (by simp [J]))
      (cs.simple_mem_parabolic (by simp [J]))) (cs.simple_mem_parabolic (by simp [J]))
  have hg_desc : ∀ i ∈ (J : Set _), cs.IsRightDescent g i := fun i hi ↦ by
    rw [isRightDescent_permCoxeterSystem_iff]
    simp only [Finset.mem_coe, Finset.mem_insert, Finset.mem_singleton, J] at hi
    rcases hi with rfl | rfl
    · have h1 : strandSucc j2 = ⟨3, by decide⟩ := Fin.ext (by simp [j2, val_strandSucc])
      have h2 : strand j2 = ⟨2, by decide⟩ := Fin.ext (by simp [j2, val_strand])
      rw [h1, h2, Fin.lt_def]
      simp only [g, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs with ha hb <;> dsimp only at * <;> omega
    · have h1 : strandSucc j3 = ⟨4, by decide⟩ := Fin.ext (by simp [j3, val_strandSucc])
      have h2 : strand j3 = ⟨3, by decide⟩ := Fin.ext (by simp [j3, val_strand])
      rw [h1, h2, Fin.lt_def]
      simp only [g, Equiv.swap_apply_def, Fin.ext_iff]
      split_ifs with ha hb <;> dsimp only at * <;> omega
  have hw0 : ((cs.parabolicSystem (J : Set _)).longestElement : Equiv.Perm (Fin (∑ i, m i))) = g :=
    eq_parabolic_longestElement_of_forall_isRightDescent cs hg_mem hg_desc
  have hmu : IncidenceAlgebra.mu ℤ s t = 1 := by
    have hval := mu_barcode_eq_neg_one_pow (𝕜 := ℤ) hst (J := J) (htg.trans (by rw [hw0]))
    have hne23 : j2 ≠ j3 := fun h ↦ by
      have h1 := congrArg Fin.val h; simp [j2, j3] at h1
    have hcardJ : J.card = 2 := Finset.card_pair hne23
    rw [hcardJ] at hval
    norm_num at hval
    exact hval
  refine ⟨t, rfl, hst, htg, hg_nonsimple, hcard_cl, htop_cl, hmu, ?_⟩
  rw [hmu]; decide

end MobiusFunction

/-! ### 2. `321`-avoiding permutations and distributivity of `[1, w]_R` -/

section Avoids321Section

open TauCeti

private lemma avoidsPattern_perm321_symm_iff {M : ℕ} {w : Equiv.Perm (Fin M)} :
    Equiv.Perm.AvoidsPattern w.symm PatternPerm.perm321 ↔
      w.AvoidsPattern PatternPerm.perm321 := by
  have himp : ∀ u : Equiv.Perm (Fin M),
      u.AvoidsPattern PatternPerm.perm321 →
        Equiv.Perm.AvoidsPattern u.symm PatternPerm.perm321 := by
    intro u hu
    rw [Equiv.Perm.avoidsPattern_perm321_iff] at hu ⊢
    intro x y z hxy hyz h
    exact hu (u.symm z) (u.symm y) (u.symm x) h.1 h.2 (by simpa using ⟨hxy, hyz⟩)
  exact ⟨fun h ↦ by simpa using himp w.symm h, himp w⟩

private lemma not_mem_leftInversions_pair_of_avoids321 {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321) {x y z : Fin M} (hxy : x < y) (hyz : y < z) :
    ¬ (Equiv.swap x y ∈ (permCoxeterSystem M).leftInversions w ∧
       Equiv.swap y z ∈ (permCoxeterSystem M).leftInversions w) := by
  rw [mem_leftInversions_permCoxeterSystem_iff w hxy,
    mem_leftInversions_permCoxeterSystem_iff w hyz]
  intro h
  exact (Equiv.Perm.avoidsPattern_perm321_iff _).mp
    (avoidsPattern_perm321_symm_iff.mpr hw) x y z hxy hyz ⟨h.2, h.1⟩

private lemma leftInversions_coclosed {M : ℕ} (v : Equiv.Perm (Fin M)) {x y z : Fin M}
    (hxy : x < y) (hyz : y < z)
    (hxz : Equiv.swap x z ∈ (permCoxeterSystem M).leftInversions v) :
    Equiv.swap x y ∈ (permCoxeterSystem M).leftInversions v ∨
      Equiv.swap y z ∈ (permCoxeterSystem M).leftInversions v := by
  rw [mem_leftInversions_permCoxeterSystem_iff v (hxy.trans hyz)] at hxz
  rw [mem_leftInversions_permCoxeterSystem_iff v hxy,
    mem_leftInversions_permCoxeterSystem_iff v hyz]
  by_contra hnot
  push Not at hnot
  exact hxz.not_ge (hnot.1.trans hnot.2)

private lemma permOfStrictTotalOrder {M : ℕ} (r : Fin M → Fin M → Prop) [DecidableRel r]
    (hirr : ∀ a : Fin M, ¬ r a a) (htrans : ∀ a b c : Fin M, r a b → r b c → r a c)
    (htrich : ∀ a b : Fin M, r a b ∨ a = b ∨ r b a) :
    ∃ u : Equiv.Perm (Fin M),
      (∀ x y : Fin M, u.symm x < u.symm y ↔ r x y) ∧
      (∀ x : Fin M, (u.symm x).1 = (Finset.univ.filter fun y : Fin M ↦ r y x).card) := by
  classical
  let posFun (x : Fin M) : ℕ := (Finset.univ.filter fun y : Fin M ↦ r y x).card
  have hlt_M (x : Fin M) : posFun x < M := by
    rw [← Fintype.card_fin M]
    exact Finset.card_lt_card (Finset.ssubset_univ_iff.mpr fun h ↦ by
      have hx : x ∈ Finset.univ.filter fun y : Fin M ↦ r y x := by
        rw [h]; exact Finset.mem_univ x
      exact hirr x (Finset.mem_filter.mp hx).2)
  have hmono {x z : Fin M} (hxz : r x z) : posFun x < posFun z := by
    refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun y hy ↦ ?_, fun heq ↦ ?_⟩)
    · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢; exact htrans y x z hy hxz
    · have hx : x ∈ Finset.univ.filter fun y : Fin M ↦ r y z :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ x, hxz⟩
      rw [← heq] at hx; exact hirr x (Finset.mem_filter.mp hx).2
  let f : Fin M → Fin M := fun x ↦ ⟨posFun x, hlt_M x⟩
  have hinj : Function.Injective f := fun x z hxz ↦ by
    rcases htrich x z with h | rfl | h
    · exact False.elim ((hmono h).ne (congrArg Fin.val hxz))
    · rfl
    · exact False.elim ((hmono h).ne' (congrArg Fin.val hxz))
  let σ : Equiv.Perm (Fin M) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hinj, rfl⟩)
  refine ⟨σ.symm, fun x y ↦ ?_, fun _ ↦ rfl⟩
  rw [Equiv.symm_symm]
  refine ⟨fun hlt ↦ ?_, fun hxy ↦ Fin.lt_def.mpr (hmono hxy)⟩
  rcases htrich x y with h | rfl | h
  · exact h
  · exact False.elim (hlt.false)
  · exact False.elim (lt_asymm hlt (Fin.lt_def.mpr (hmono h)))

private def invOrderRel {M : ℕ} (S : Set (Equiv.Perm (Fin M))) (a b : Fin M) : Prop :=
  (a < b ∧ Equiv.swap a b ∉ S) ∨ (b < a ∧ Equiv.swap b a ∈ S)

private lemma exists_perm_leftInversions_eq_of_subset_avoids321 {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321) {S : Set (Equiv.Perm (Fin M))}
    (hsub : S ⊆ (permCoxeterSystem M).leftInversions w)
    (hcoclosed : ∀ ⦃x y z : Fin M⦄, x < y → y < z →
      Equiv.swap x z ∈ S → Equiv.swap x y ∈ S ∨ Equiv.swap y z ∈ S) :
    ∃ u : Equiv.Perm (Fin M), (permCoxeterSystem M).leftInversions u = S := by
  classical
  have hclosed : ∀ ⦃x y z : Fin M⦄, x < y → y < z →
      Equiv.swap x y ∈ S → Equiv.swap y z ∈ S → False := fun _ _ _ hxy hyz h1 h2 ↦
    not_mem_leftInversions_pair_of_avoids321 hw hxy hyz ⟨hsub h1, hsub h2⟩
  have hirr : ∀ a : Fin M, ¬ invOrderRel S a a := fun a h ↦ by
    rcases h with ⟨h, -⟩ | ⟨h, -⟩ <;> exact lt_irrefl a h
  have htrans : ∀ a b c : Fin M, invOrderRel S a b → invOrderRel S b c → invOrderRel S a c := by
    intro a b c hab hbc
    rcases hab with ⟨hab, hnab⟩ | ⟨hba, hba_mem⟩
    · rcases hbc with ⟨hbc, hnbc⟩ | ⟨hcb, hcb_mem⟩
      · refine Or.inl ⟨hab.trans hbc, fun hac ↦ ?_⟩
        rcases hcoclosed hab hbc hac with h | h
        · exact hnab h
        · exact hnbc h
      · rcases lt_trichotomy a c with hac | rfl | hca
        · exact Or.inl ⟨hac, fun hac_mem ↦ hclosed hac hcb hac_mem hcb_mem⟩
        · exact False.elim (hnab hcb_mem)
        · refine Or.inr ⟨hca, ?_⟩
          rcases hcoclosed hca hab hcb_mem with h | h
          · exact h
          · exact False.elim (hnab h)
    · rcases hbc with ⟨hbc, hnbc⟩ | ⟨hcb, hcb_mem⟩
      · rcases lt_trichotomy a c with hac | rfl | hca
        · exact Or.inl ⟨hac, fun hac_mem ↦ hclosed hba hac hba_mem hac_mem⟩
        · exact False.elim (hnbc hba_mem)
        · refine Or.inr ⟨hca, ?_⟩
          rcases hcoclosed hbc hca hba_mem with h | h
          · exact False.elim (hnbc h)
          · exact h
      · exact False.elim (hclosed hcb hba hcb_mem hba_mem)
  have htrich : ∀ a b : Fin M, invOrderRel S a b ∨ a = b ∨ invOrderRel S b a := by
    intro a b
    rcases lt_trichotomy a b with hab | rfl | hba
    · by_cases hmem : Equiv.swap a b ∈ S
      · exact Or.inr (Or.inr (Or.inr ⟨hab, hmem⟩))
      · exact Or.inl (Or.inl ⟨hab, hmem⟩)
    · exact Or.inr (Or.inl rfl)
    · by_cases hmem : Equiv.swap b a ∈ S
      · exact Or.inl (Or.inr ⟨hba, hmem⟩)
      · exact Or.inr (Or.inr (Or.inl ⟨hba, hmem⟩))
  obtain ⟨u, hu, -⟩ := permOfStrictTotalOrder (invOrderRel S) hirr htrans htrich
  refine ⟨u, ?_⟩
  ext t
  rw [mem_leftInversions_permCoxeterSystem_exists_iff]
  refine ⟨?_, fun ht ↦ ?_⟩
  · rintro ⟨x, y, hxy, hlt, rfl⟩
    rcases (hu y x).mp hlt with ⟨hyx, -⟩ | ⟨-, hmem⟩
    · exact False.elim (lt_asymm hxy hyx)
    · exact hmem
  · obtain ⟨x, y, hxy, -, rfl⟩ :=
      (mem_leftInversions_permCoxeterSystem_exists_iff w t).mp (hsub ht)
    exact ⟨x, y, hxy, (hu y x).mpr (Or.inr ⟨hxy, ht⟩), rfl⟩

/-- On a principal right-weak ideal `[1, w]_R` below a `321`-avoiding permutation `w`,
`leftInversions` maps joins `⊔` to set unions `∪`. -/
theorem leftInversions_sup_Iic_of_avoids321 {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321)
    (a b : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem M) w)) :
    (permCoxeterSystem M).leftInversions (a ⊔ b).1.elem =
      (permCoxeterSystem M).leftInversions a.1.elem ∪
        (permCoxeterSystem M).leftInversions b.1.elem := by
  let cs := permCoxeterSystem M
  let S := cs.leftInversions a.1.elem ∪ cs.leftInversions b.1.elem
  have ha_sub := cs.rightWeakLE_iff_leftInversions_subset.mp a.2
  have hb_sub := cs.rightWeakLE_iff_leftInversions_subset.mp b.2
  have hS_sub : S ⊆ cs.leftInversions w := Set.union_subset ha_sub hb_sub
  have hS_co : ∀ ⦃x y z : Fin M⦄, x < y → y < z →
      Equiv.swap x z ∈ S → Equiv.swap x y ∈ S ∨ Equiv.swap y z ∈ S := by
    rintro x y z hxy hyz (hA | hB)
    · exact (leftInversions_coclosed a.1.elem hxy hyz hA).imp Or.inl Or.inl
    · exact (leftInversions_coclosed b.1.elem hxy hyz hB).imp Or.inr Or.inr
  obtain ⟨u, hu⟩ := exists_perm_leftInversions_eq_of_subset_avoids321 hw hS_sub hS_co
  let u' : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := cs) w) :=
    ⟨CoxeterSystem.RightWeak.ofElem u, cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ hS_sub)⟩
  have hle_a : a ≤ u' := cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ Set.subset_union_left)
  have hle_b : b ≤ u' := cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ Set.subset_union_right)
  have hu'_le : u' ≤ a ⊔ b := cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ Set.union_subset
    (cs.rightWeakLE_iff_leftInversions_subset.mp (le_sup_left : a ≤ a ⊔ b))
    (cs.rightWeakLE_iff_leftInversions_subset.mp (le_sup_right : b ≤ a ⊔ b)))
  rw [(sup_le hle_a hle_b).antisymm hu'_le]; exact hu

/-- On a principal right-weak ideal `[1, w]_R` below a `321`-avoiding permutation `w`,
`leftInversions` maps meets `⊓` to set intersections `∩`. -/
theorem leftInversions_inf_Iic_of_avoids321 {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321)
    (a b : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem M) w)) :
    (permCoxeterSystem M).leftInversions (a ⊓ b).1.elem =
      (permCoxeterSystem M).leftInversions a.1.elem ∩
        (permCoxeterSystem M).leftInversions b.1.elem := by
  let cs := permCoxeterSystem M
  let S := cs.leftInversions a.1.elem ∩ cs.leftInversions b.1.elem
  have ha_sub := cs.rightWeakLE_iff_leftInversions_subset.mp a.2
  have hb_sub := cs.rightWeakLE_iff_leftInversions_subset.mp b.2
  have hS_sub : S ⊆ cs.leftInversions w := Set.inter_subset_left.trans ha_sub
  have hS_co : ∀ ⦃x y z : Fin M⦄, x < y → y < z →
      Equiv.swap x z ∈ S → Equiv.swap x y ∈ S ∨ Equiv.swap y z ∈ S := by
    rintro x y z hxy hyz ⟨hA, hB⟩
    rcases leftInversions_coclosed a.1.elem hxy hyz hA with hAx | hAy <;>
      rcases leftInversions_coclosed b.1.elem hxy hyz hB with hBx | hBy
    · exact Or.inl ⟨hAx, hBx⟩
    · exact False.elim
        (not_mem_leftInversions_pair_of_avoids321 hw hxy hyz ⟨ha_sub hAx, hb_sub hBy⟩)
    · exact False.elim
        (not_mem_leftInversions_pair_of_avoids321 hw hxy hyz ⟨hb_sub hBx, ha_sub hAy⟩)
    · exact Or.inr ⟨hAy, hBy⟩
  obtain ⟨u, hu⟩ := exists_perm_leftInversions_eq_of_subset_avoids321 hw hS_sub hS_co
  let u' : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := cs) w) :=
    ⟨CoxeterSystem.RightWeak.ofElem u, cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ hS_sub)⟩
  have hle_a : u' ≤ a := cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ Set.inter_subset_left)
  have hle_b : u' ≤ b := cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ Set.inter_subset_right)
  have hle_u' : a ⊓ b ≤ u' := cs.rightWeakLE_iff_leftInversions_subset.mpr (hu ▸ Set.subset_inter
    (cs.rightWeakLE_iff_leftInversions_subset.mp (inf_le_left : a ⊓ b ≤ a))
    (cs.rightWeakLE_iff_leftInversions_subset.mp (inf_le_right : a ⊓ b ≤ b)))
  rw [hle_u'.antisymm (le_inf hle_a hle_b)]; exact hu

/-- Lattice homomorphism embedding the principal right-weak order ideal `[1, w]_R` into
`Set (Equiv.Perm (Fin M))` via `leftInversions` whenever `w` avoids `321`. -/
noncomputable def leftInversionsLatticeHomIicOfAvoids321 {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321) :
    LatticeHom (Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem M) w))
      (Set (Equiv.Perm (Fin M))) where
  toFun a := (permCoxeterSystem M).leftInversions a.1.elem
  map_sup' a b := leftInversions_sup_Iic_of_avoids321 hw a b
  map_inf' a b := leftInversions_inf_Iic_of_avoids321 hw a b

/-- Evaluation of `leftInversionsLatticeHomIicOfAvoids321`. -/
@[simp, grind =]
theorem leftInversionsLatticeHomIicOfAvoids321_apply {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321)
    (a : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem M) w)) :
    leftInversionsLatticeHomIicOfAvoids321 hw a =
      (permCoxeterSystem M).leftInversions a.1.elem := (rfl)

/-- `leftInversionsLatticeHomIicOfAvoids321` is injective. -/
theorem leftInversionsLatticeHomIicOfAvoids321_injective {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321) :
    Function.Injective (leftInversionsLatticeHomIicOfAvoids321 hw) := fun _ _ h ↦
  Subtype.ext (CoxeterSystem.RightWeak.ext ((permCoxeterSystem M).leftInversions_injective h))

/-- Any principal right-weak order ideal `[1, w]_R` below a `321`-avoiding permutation `w` is a
distributive lattice. -/
theorem inf_sup_left_Iic_of_avoids321 {M : ℕ} {w : Equiv.Perm (Fin M)}
    (hw : w.AvoidsPattern PatternPerm.perm321)
    (a b c : Set.Iic (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem M) w)) :
    a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) := by
  apply leftInversionsLatticeHomIicOfAvoids321_injective hw
  simp only [map_inf, map_sup]
  exact Set.inter_union_distrib_left _ _ _

end Avoids321Section

/-! ### 3. Repaired distributivity characterization for `BL(m)` and Erratum #2 -/

section BarcodeDistributive

open TauCeti

private lemma exists_triple_of_two_le {n : ℕ} (m : Fin n → ℕ)
    (h2 : 2 ≤ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ 2 ≤ m i).card) :
    ∃ i₁ i₂ i₃ : Fin n, i₁ < i₂ ∧ i₂ < i₃ ∧ 2 ≤ m i₁ ∧ 2 ≤ m i₂ := by
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp (Nat.lt_of_le_of_lt (by decide) h2)
  simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
  have hi₁ : (min a b : ℕ) + 1 < n ∧ 2 ≤ m (min a b) := by
    rcases le_total a b with h | h <;> simp [h, ha, hb]
  have hi₂ : (max a b : ℕ) + 1 < n ∧ 2 ≤ m (max a b) := by
    rcases le_total a b with h | h <;> simp [h, ha, hb]
  exact ⟨min a b, max a b, ⟨(max a b).1 + 1, hi₂.1⟩, min_lt_max.mpr hab,
    Fin.lt_def.mpr (Nat.lt_succ_self _), hi₁.2, hi₂.2⟩

/-- The top permutation `betaPerm m hm` avoids `321` if and only if at most one index `i : Fin n`
satisfies `(i : ℕ) + 1 < n ∧ 2 ≤ m i`. -/
theorem betaPerm_avoids_321_iff {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (betaPerm m hm).AvoidsPattern PatternPerm.perm321 ↔
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ 2 ≤ m i).card ≤ 1 := by
  rw [← avoidsPattern_perm321_symm_iff, Equiv.Perm.avoidsPattern_perm321_iff]
  let S := Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ 2 ≤ m i
  refine ⟨fun h ↦ ?_, fun hle x y z hxy hyz ⟨hzy, hyx⟩ ↦ ?_⟩
  · by_contra hnot
    obtain ⟨i₁, i₂, i₃, hi12, hi23, hm1, hm2⟩ := exists_triple_of_two_le m (Nat.lt_of_not_ge hnot)
    let x := finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩
    let y := finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩
    let z := finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩
    have hxy : x < y := finSigmaFinEquiv_mk_lt_mk_of_lt hi12 _ _
    have hyz : y < z := finSigmaFinEquiv_mk_lt_mk_of_lt hi23 _ _
    have h1 : (betaPerm m hm).symm y < (betaPerm m hm).symm x := by
      rw [betaPerm_symm_lt_iff m hm hxy]
      exact ⟨by simpa [x, y] using hi12,
        by rw [val_snd_finSigmaFinEquiv_symm]; exact Nat.zero_lt_one⟩
    have h2 : (betaPerm m hm).symm z < (betaPerm m hm).symm y := by
      rw [betaPerm_symm_lt_iff m hm hyz]
      exact ⟨by simpa [y, z] using hi23,
        by rw [val_snd_finSigmaFinEquiv_symm]; exact Nat.zero_lt_one⟩
    exact h x y z hxy hyz ⟨h2, h1⟩
  · have h1 := (betaPerm_symm_lt_iff m hm hxy).mp hyx
    have h2 := (betaPerm_symm_lt_iff m hm hyz).mp hzy
    have hix_lt := (finSigmaFinEquiv.symm x).2.2; have hiy_lt := (finSigmaFinEquiv.symm y).2.2
    have hix_pos := h1.2; have hiy_pos := h2.2
    have hxy_blk : (finSigmaFinEquiv.symm x).1.1 < (finSigmaFinEquiv.symm y).1.1 := h1.1
    have hyz_blk : (finSigmaFinEquiv.symm y).1.1 < (finSigmaFinEquiv.symm z).1.1 := h2.1
    have hiz_lt := (finSigmaFinEquiv.symm z).1.2
    have hpair : {(finSigmaFinEquiv.symm x).1, (finSigmaFinEquiv.symm y).1} ⊆ S := by
      intro i hi
      rcases Finset.mem_insert.mp hi with rfl | hi'
      · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
      · rw [Finset.mem_singleton.mp hi']
        exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, by omega, by omega⟩
    have hcard := (Finset.card_pair h1.1.ne).symm.trans_le (Finset.card_le_card hpair)
    dsimp only [S] at hcard; omega

private lemma perm_mul_symm {α : Type*} (a b : Equiv.Perm α) :
    (a * b).symm = b.symm * a.symm := mul_inv_rev a b

private lemma hex_swap_fix {M k : ℕ} {a b : Fin M}
    (ha : k ≤ a.1 ∧ a.1 ≤ k + 2) (hb : k ≤ b.1 ∧ b.1 ≤ k + 2)
    (r : Fin M) (h0 : r.1 ≠ k) (h1 : r.1 ≠ k + 1) (h2 : r.1 ≠ k + 2) :
    Equiv.swap a b r = r :=
  Equiv.swap_apply_of_ne_of_ne (fun h ↦ by subst h; omega) (fun h ↦ by subst h; omega)

private lemma hex_perm_symm_bounds {M : ℕ} {k : ℕ} (π : Equiv.Perm (Fin M))
    (hπ : ∀ r : Fin M, r.1 ≠ k → r.1 ≠ k + 1 → r.1 ≠ k + 2 → π r = r) (r : Fin M) :
    (r.1 < k → π.symm r = r) ∧ (k + 2 < r.1 → π.symm r = r) ∧
      (k ≤ r.1 ∧ r.1 ≤ k + 2 → k ≤ (π.symm r).1 ∧ (π.symm r).1 ≤ k + 2) := by
  have hfix_out : ∀ q : Fin M, q.1 ≠ k → q.1 ≠ k + 1 → q.1 ≠ k + 2 → π.symm q = q :=
    fun q h0 h1 h2 ↦ (Equiv.symm_apply_eq π).mpr (hπ q h0 h1 h2).symm
  refine ⟨fun hr ↦ hfix_out r (by omega) (by omega) (by omega),
    fun hr ↦ hfix_out r (by omega) (by omega) (by omega), fun hr ↦ ?_⟩
  by_contra hbad
  have hq := hπ (π.symm r) (by omega) (by omega) (by omega)
  rw [Equiv.apply_symm_apply] at hq
  omega

private def hexTag {n : ℕ} (m : Fin n → ℕ) (i₁ i₂ i₃ : Fin n)
    (p : Σ i : Fin n, Fin (m i)) : Fin 3 :=
  if p.2.1 = 0 ∧ p.1 < i₃ then 0
  else if (p.1 = i₁ ∧ p.2.1 = 1) ∨ (p.1 = i₂ ∧ p.2.1 = 1) ∨ (p.1 = i₃ ∧ p.2.1 = 0) then 1
  else 2

private lemma hexTag_eq_zero_iff {n : ℕ} {m : Fin n → ℕ} {i₁ i₂ i₃ : Fin n}
    (u : Σ i : Fin n, Fin (m i)) :
    hexTag m i₁ i₂ i₃ u = 0 ↔ u.2.1 = 0 ∧ u.1 < i₃ := by
  dsimp only [hexTag]; split_ifs with h0 h1
  · exact ⟨fun _ ↦ h0, fun _ ↦ rfl⟩
  · exact ⟨fun h ↦ False.elim (by simp at h), fun h ↦ False.elim (h0 h)⟩
  · exact ⟨fun h ↦ False.elim (by simp at h), fun h ↦ False.elim (h0 h)⟩

private lemma hexTag_eq_one_iff {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {i₁ i₂ i₃ : Fin n} (hi13 : i₁ < i₃) (hi23 : i₂ < i₃)
    (hm1 : 2 ≤ m i₁) (hm2 : 2 ≤ m i₂) (u : Fin (∑ i, m i)) :
    hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) = 1 ↔
      u = finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩ ∨
      u = finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩ ∨
      u = finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩ := by
  rcases hp : finSigmaFinEquiv.symm u with ⟨i, j⟩
  have hue : u = finSigmaFinEquiv ⟨i, j⟩ := by
    simpa [hp] using (finSigmaFinEquiv.apply_symm_apply u).symm
  dsimp only [hexTag]; split_ifs with h0 h1
  · refine ⟨fun h ↦ False.elim (by simp at h), ?_⟩
    rintro (rfl | rfl | rfl)
    · have hj1 : j.1 = 1 := (congrArg (fun p : Σ r, Fin (m r) ↦ p.2.1) hp).symm.trans (by simp)
      omega
    · have hj1 : j.1 = 1 := (congrArg (fun p : Σ r, Fin (m r) ↦ p.2.1) hp).symm.trans (by simp)
      omega
    · have hi3 : i = i₃ := (congrArg Sigma.fst hp).symm.trans (by simp)
      exact False.elim (lt_irrefl _ (hi3 ▸ h0.2))
  · refine ⟨fun _ ↦ ?_, fun _ ↦ rfl⟩
    rcases h1 with ⟨rfl, hj1⟩ | ⟨rfl, hj1⟩ | ⟨rfl, hj0⟩
    · left; rw [hue]; congr 1; exact Sigma.ext rfl (by simp [Fin.ext_iff, hj1])
    · right; left; rw [hue]; congr 1; exact Sigma.ext rfl (by simp [Fin.ext_iff, hj1])
    · right; right; rw [hue]; congr 1; exact Sigma.ext rfl (by simp [Fin.ext_iff, hj0])
  · refine ⟨fun h ↦ False.elim (by simp at h), ?_⟩
    rintro (rfl | rfl | rfl) <;> exfalso <;> apply h1
    · exact Or.inl ⟨(congrArg Sigma.fst hp).symm.trans (by simp),
        (congrArg (fun p : Σ r, Fin (m r) ↦ p.2.1) hp).symm.trans (by simp)⟩
    · exact Or.inr (Or.inl ⟨(congrArg Sigma.fst hp).symm.trans (by simp),
        (congrArg (fun p : Σ r, Fin (m r) ↦ p.2.1) hp).symm.trans (by simp)⟩)
    · exact Or.inr (Or.inr ⟨(congrArg Sigma.fst hp).symm.trans (by simp),
        (congrArg (fun p : Σ r, Fin (m r) ↦ p.2.1) hp).symm.trans (by simp)⟩)

private structure HexFrame {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i)
    (i₁ i₂ i₃ : Fin n) (hm1 : 2 ≤ m i₁) (hm2 : 2 ≤ m i₂) where
  basePerm : Equiv.Perm (Fin (∑ i, m i))
  hk2 : i₃.1 + 2 < ∑ i, m i
  hpos1 : basePerm.symm (finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩) =
    ⟨i₃.1, by omega⟩
  hpos2 : basePerm.symm (finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩) =
    ⟨i₃.1 + 1, by omega⟩
  hpos3 : basePerm.symm (finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩) = ⟨i₃.1 + 2, hk2⟩
  hsymm_lt : ∀ u v : Fin (∑ i, m i), basePerm.symm u < basePerm.symm v ↔
    hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) < hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm v) ∨
    (hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) =
      hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm v) ∧ u < v)

private lemma hex_mem_iff {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {i₁ i₂ i₃ : Fin n} {hm1 : 2 ≤ m i₁} {hm2 : 2 ≤ m i₂}
    (F : HexFrame m hm i₁ i₂ i₃ hm1 hm2) (z : Fin (∑ i, m i)) :
    (i₃.1 ≤ (F.basePerm.symm z).1 ∧ (F.basePerm.symm z).1 ≤ i₃.1 + 2) ↔
      (z = finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩ ∨
       z = finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩ ∨
       z = finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩) := by
  constructor
  · intro hz
    have hcases : (F.basePerm.symm z).1 = i₃.1 ∨ (F.basePerm.symm z).1 = i₃.1 + 1 ∨
        (F.basePerm.symm z).1 = i₃.1 + 2 := by omega
    rcases hcases with h0 | h1 | h2
    · left; exact F.basePerm.symm.injective (F.hpos1 ▸ Fin.ext h0)
    · right; left; exact F.basePerm.symm.injective (F.hpos2 ▸ Fin.ext h1)
    · right; right; exact F.basePerm.symm.injective (F.hpos3 ▸ Fin.ext h2)
  · rintro (rfl | rfl | rfl)
    · rw [F.hpos1]; exact ⟨le_rfl, Nat.le_add_right i₃.1 2⟩
    · rw [F.hpos2]; exact ⟨Nat.le_succ i₃.1, Nat.succ_le_succ (Nat.le_succ i₃.1)⟩
    · rw [F.hpos3]; exact ⟨Nat.le_add_right i₃.1 2, le_rfl⟩

private lemma hex_lt_iff_of_not_both {M k : ℕ} (basePerm π : Equiv.Perm (Fin M))
    (hπ : ∀ r : Fin M, r.1 ≠ k → r.1 ≠ k + 1 → r.1 ≠ k + 2 → π r = r) {u v : Fin M}
    (hnot : ¬ ((k ≤ (basePerm.symm u).1 ∧ (basePerm.symm u).1 ≤ k + 2) ∧
      (k ≤ (basePerm.symm v).1 ∧ (basePerm.symm v).1 ≤ k + 2))) :
    (basePerm * π).symm v < (basePerm * π).symm u ↔ basePerm.symm v < basePerm.symm u := by
  have hfix := hex_perm_symm_bounds π hπ
  rw [perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
  by_cases hu : k ≤ (basePerm.symm u).1 ∧ (basePerm.symm u).1 ≤ k + 2
  · have hv : (basePerm.symm v).1 < k ∨ k + 2 < (basePerm.symm v).1 := by
      have : ¬ (k ≤ (basePerm.symm v).1 ∧ (basePerm.symm v).1 ≤ k + 2) := fun hv' ↦ hnot ⟨hu, hv'⟩
      omega
    have hu1 := (hfix (basePerm.symm u)).2.2 hu
    rcases hv with hv0 | hv2
    · rw [(hfix (basePerm.symm v)).1 hv0]
      simp [Fin.lt_def, show (basePerm.symm v).1 < (basePerm.symm u).1 by omega,
        show (basePerm.symm v).1 < (π.symm (basePerm.symm u)).1 by omega]
    · rw [(hfix (basePerm.symm v)).2.1 hv2]
      simp [Fin.lt_def, show ¬ (basePerm.symm v).1 < (basePerm.symm u).1 by omega,
        show ¬ (basePerm.symm v).1 < (π.symm (basePerm.symm u)).1 by omega]
  · by_cases hv : k ≤ (basePerm.symm v).1 ∧ (basePerm.symm v).1 ≤ k + 2
    · have hu' : (basePerm.symm u).1 < k ∨ k + 2 < (basePerm.symm u).1 := by omega
      have hv1 := (hfix (basePerm.symm v)).2.2 hv
      rcases hu' with hu0 | hu2
      · rw [(hfix (basePerm.symm u)).1 hu0]
        simp [Fin.lt_def, show ¬ (basePerm.symm v).1 < (basePerm.symm u).1 by omega,
          show ¬ (π.symm (basePerm.symm v)).1 < (basePerm.symm u).1 by omega]
      · rw [(hfix (basePerm.symm u)).2.1 hu2]
        simp [Fin.lt_def, show (basePerm.symm v).1 < (basePerm.symm u).1 by omega,
          show (π.symm (basePerm.symm v)).1 < (basePerm.symm u).1 by omega]
    · have hfix_single : ∀ q : Fin M, ¬ (k ≤ q.1 ∧ q.1 ≤ k + 2) → π.symm q = q := fun q hq ↦ by
        rcases (show q.1 < k ∨ k + 2 < q.1 by omega) with h | h
        · exact (hfix q).1 h
        · exact (hfix q).2.1 h
      rw [hfix_single _ hu, hfix_single _ hv]

private lemma hex_le_of_perm {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {i₁ i₂ i₃ : Fin n} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) {hm1 : 2 ≤ m i₁} {hm2 : 2 ≤ m i₂}
    (F : HexFrame m hm i₁ i₂ i₃ hm1 hm2)
    (s1 s2 : Barcode m hm) (π₁ π₂ : Equiv.Perm (Fin (∑ i, m i)))
    (hs1 : s1.toPerm = F.basePerm * π₁) (hs2 : s2.toPerm = F.basePerm * π₂)
    (hπ1 : ∀ r : Fin (∑ i, m i), r.1 ≠ i₃.1 → r.1 ≠ i₃.1 + 1 → r.1 ≠ i₃.1 + 2 → π₁ r = r)
    (hπ2 : ∀ r : Fin (∑ i, m i), r.1 ≠ i₃.1 → r.1 ≠ i₃.1 + 1 → r.1 ≠ i₃.1 + 2 → π₂ r = r)
    (h12 : π₁.symm ⟨i₃.1 + 1, by have := F.hk2; omega⟩ < π₁.symm ⟨i₃.1, by have := F.hk2; omega⟩ →
      π₂.symm ⟨i₃.1 + 1, by have := F.hk2; omega⟩ < π₂.symm ⟨i₃.1, by have := F.hk2; omega⟩)
    (h23 : π₁.symm ⟨i₃.1 + 2, F.hk2⟩ < π₁.symm ⟨i₃.1 + 1, by have := F.hk2; omega⟩ →
      π₂.symm ⟨i₃.1 + 2, F.hk2⟩ < π₂.symm ⟨i₃.1 + 1, by have := F.hk2; omega⟩)
    (h13 : π₁.symm ⟨i₃.1 + 2, F.hk2⟩ < π₁.symm ⟨i₃.1, by have := F.hk2; omega⟩ →
      π₂.symm ⟨i₃.1 + 2, F.hk2⟩ < π₂.symm ⟨i₃.1, by have := F.hk2; omega⟩) :
    s1 ≤ s2 := by
  have hmem := hex_mem_iff F
  have ha12 : finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩ <
      finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩ :=
    finSigmaFinEquiv_mk_lt_mk_of_lt hi12 _ _
  have ha23 : finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩ <
      finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩ :=
    finSigmaFinEquiv_mk_lt_mk_of_lt hi23 _ _
  rw [Barcode.le_iff_perm_inversion]
  intro u v huv hlt
  rw [hs1] at hlt; rw [hs2]
  by_cases hboth : (i₃.1 ≤ (F.basePerm.symm u).1 ∧ (F.basePerm.symm u).1 ≤ i₃.1 + 2) ∧
      (i₃.1 ≤ (F.basePerm.symm v).1 ∧ (F.basePerm.symm v).1 ≤ i₃.1 + 2)
  · rw [perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hlt ⊢
    rcases (hmem u).mp hboth.1 with rfl | rfl | rfl <;>
      rcases (hmem v).mp hboth.2 with rfl | rfl | rfl
    · exact False.elim (lt_irrefl _ huv)
    · rw [F.hpos1, F.hpos2] at hlt ⊢; exact h12 hlt
    · rw [F.hpos1, F.hpos3] at hlt ⊢; exact h13 hlt
    · exact False.elim (lt_asymm huv ha12)
    · exact False.elim (lt_irrefl _ huv)
    · rw [F.hpos2, F.hpos3] at hlt ⊢; exact h23 hlt
    · exact False.elim (lt_asymm huv (ha12.trans ha23))
    · exact False.elim (lt_asymm huv ha23)
    · exact False.elim (lt_irrefl _ huv)
  · rw [hex_lt_iff_of_not_both F.basePerm π₁ hπ1 hboth] at hlt
    exact (hex_lt_iff_of_not_both F.basePerm π₂ hπ2 hboth).mpr hlt

private lemma hexBasePerm_pos {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {i₁ i₂ i₃ : Fin n} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) (hm1 : 2 ≤ m i₁) (hm2 : 2 ≤ m i₂) :
    Nonempty (HexFrame m hm i₁ i₂ i₃ hm1 hm2) := by
  classical
  let M := ∑ i, m i
  let a₁ : Fin M := finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩
  let a₂ : Fin M := finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩
  let a₃ : Fin M := finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩
  have hi13 : i₁ < i₃ := hi12.trans hi23
  have ha12 : a₁ < a₂ := finSigmaFinEquiv_mk_lt_mk_of_lt hi12 _ _
  have ha23 : a₂ < a₃ := finSigmaFinEquiv_mk_lt_mk_of_lt hi23 _ _
  let tag := hexTag m i₁ i₂ i₃
  let baseRel (u v : Fin M) : Prop :=
    tag (finSigmaFinEquiv.symm u) < tag (finSigmaFinEquiv.symm v) ∨
      (tag (finSigmaFinEquiv.symm u) = tag (finSigmaFinEquiv.symm v) ∧ u < v)
  have hirr : ∀ u : Fin M, ¬ baseRel u u := fun u h ↦ by
    rcases h with h | ⟨-, h⟩ <;> exact lt_irrefl _ h
  have htrans : ∀ u v w : Fin M, baseRel u v → baseRel v w → baseRel u w := fun u v w huv hvw ↦ by
    rcases huv with h1 | ⟨e1, h1⟩ <;> rcases hvw with h2 | ⟨e2, h2⟩
    · exact Or.inl (h1.trans h2)
    · exact Or.inl (e2 ▸ h1)
    · exact Or.inl (e1.symm ▸ h2)
    · exact Or.inr ⟨e1.trans e2, h1.trans h2⟩
  have htrich : ∀ u v : Fin M, baseRel u v ∨ u = v ∨ baseRel v u := fun u v ↦ by
    rcases lt_trichotomy (tag (finSigmaFinEquiv.symm u)) (tag (finSigmaFinEquiv.symm v)) with
      h | he | h
    · exact Or.inl (Or.inl h)
    · rcases lt_trichotomy u v with h' | rfl | h'
      · exact Or.inl (Or.inr ⟨he, h'⟩)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inr ⟨he.symm, h'⟩))
    · exact Or.inr (Or.inr (Or.inl h))
  obtain ⟨basePerm, hsymm_lt, hsymm_val⟩ := permOfStrictTotalOrder baseRel hirr htrans htrich
  have htag1 : tag (finSigmaFinEquiv.symm a₁) = 1 ∧
      tag (finSigmaFinEquiv.symm a₂) = 1 ∧ tag (finSigmaFinEquiv.symm a₃) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [tag, hexTag, a₁, a₂, a₃]
  have htag1_iff := hexTag_eq_one_iff hm hi13 hi23 hm1 hm2
  have htag0_iff (u : Fin M) := hexTag_eq_zero_iff (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃)
    (finSigmaFinEquiv.symm u)
  let k := i₃.1
  have hcard0 :
      (Finset.univ.filter fun u : Fin M ↦ tag (finSigmaFinEquiv.symm u) = 0).card = k := by
    rw [← Fintype.card_fin k]
    refine Finset.card_bij (fun u hu ↦ ⟨(finSigmaFinEquiv.symm u).1.1,
        Fin.lt_def.mp ((htag0_iff u).mp (Finset.mem_filter.mp hu).2).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun u₁ hu₁ u₂ hu₂ h ↦ ?_) (fun j _ ↦ ?_)
    · have h1 := (htag0_iff u₁).mp (Finset.mem_filter.mp hu₁).2
      have h2 := (htag0_iff u₂).mp (Finset.mem_filter.mp hu₂).2
      apply finSigmaFinEquiv.symm.injective
      have hfst : (finSigmaFinEquiv.symm u₁).1 = (finSigmaFinEquiv.symm u₂).1 :=
        Fin.ext (by simpa using congrArg Fin.val h)
      exact Sigma.ext hfst ((Fin.heq_ext_iff (by rw [hfst])).mpr (h1.1.trans h2.1.symm))
    · let i : Fin n := ⟨j.1, by have := j.2; omega⟩
      refine ⟨finSigmaFinEquiv ⟨i, ⟨0, hm i⟩⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        (htag0_iff _).mpr ⟨by simp, by simpa [i] using Fin.lt_def.mpr j.isLt⟩⟩, by simp [i]⟩
  have hlt1 : ∀ {z : Fin M}, tag (finSigmaFinEquiv.symm z) < 1 →
      tag (finSigmaFinEquiv.symm z) = 0 := fun {z} h ↦ Fin.ext (by
    have hlt' : (tag (finSigmaFinEquiv.symm z)).1 < 1 := Fin.lt_def.mp h
    dsimp only [Fin.val_zero]; omega)
  have hf1 : (Finset.univ.filter fun v : Fin M ↦ baseRel v a₁) =
      Finset.univ.filter fun v : Fin M ↦ tag (finSigmaFinEquiv.symm v) = 0 := by
    ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, baseRel, htag1.1]
    refine ⟨fun h ↦ ?_, fun h0 ↦ Or.inl (by rw [h0]; decide)⟩
    rcases h with h | ⟨he, hlt⟩
    · exact hlt1 h
    · rcases (htag1_iff v).mp he with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ hlt)
      · exact False.elim (lt_asymm hlt ha12)
      · exact False.elim (lt_asymm hlt (ha12.trans ha23))
  have hf2 : (Finset.univ.filter fun v : Fin M ↦ baseRel v a₂) =
      insert a₁ (Finset.univ.filter fun v : Fin M ↦ baseRel v a₁) := by
    ext v; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hf1,
      baseRel, htag1.2.1]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases h with h | ⟨he, hlt⟩
      · exact Or.inr (hlt1 h)
      · rcases (htag1_iff v).mp he with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact False.elim (lt_irrefl _ hlt)
        · exact False.elim (lt_asymm hlt ha23)
    · rintro (rfl | h0)
      · exact Or.inr ⟨htag1.1, ha12⟩
      · exact Or.inl (by rw [h0]; decide)
  have hf3 : (Finset.univ.filter fun v : Fin M ↦ baseRel v a₃) =
      insert a₂ (Finset.univ.filter fun v : Fin M ↦ baseRel v a₂) := by
    ext v; simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and, hf2, hf1,
      baseRel, htag1.2.2]
    refine ⟨fun h ↦ ?_, ?_⟩
    · rcases h with h | ⟨he, hlt⟩
      · exact Or.inr (Or.inr (hlt1 h))
      · rcases (htag1_iff v).mp he with rfl | rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inl rfl
        · exact False.elim (lt_irrefl _ hlt)
    · rintro (rfl | rfl | h0)
      · exact Or.inr ⟨htag1.2.1, ha23⟩
      · exact Or.inr ⟨htag1.1, ha12.trans ha23⟩
      · exact Or.inl (by rw [h0]; decide)
  have ha1_notMem : a₁ ∉ Finset.univ.filter fun v : Fin M ↦ baseRel v a₁ := fun hmem ↦
    hirr a₁ (Finset.mem_filter.mp hmem).2
  have ha2_notMem : a₂ ∉ Finset.univ.filter fun v : Fin M ↦ baseRel v a₂ := fun hmem ↦
    hirr a₂ (Finset.mem_filter.mp hmem).2
  have hpos1_val : (basePerm.symm a₁).1 = k := by rw [hsymm_val, hf1, hcard0]
  have hpos2_val : (basePerm.symm a₂).1 = k + 1 := by
    rw [hsymm_val, hf2, Finset.card_insert_of_notMem ha1_notMem, hf1, hcard0]
  have hpos3_val : (basePerm.symm a₃).1 = k + 2 := by
    rw [hsymm_val, hf3, Finset.card_insert_of_notMem ha2_notMem, hf2,
      Finset.card_insert_of_notMem ha1_notMem, hf1, hcard0]
  have hk2 : k + 2 < M := hpos3_val ▸ (basePerm.symm a₃).2
  exact ⟨⟨basePerm, hk2, Fin.ext hpos1_val, Fin.ext hpos2_val, Fin.ext hpos3_val, hsymm_lt⟩⟩

private lemma hexBasePerm_rel {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {i₁ i₂ i₃ : Fin n} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) {hm1 : 2 ≤ m i₁} {hm2 : 2 ≤ m i₂}
    (F : HexFrame m hm i₁ i₂ i₃ hm1 hm2) (π : Equiv.Perm (Fin (∑ i, m i)))
    (hπ : ∀ r : Fin (∑ i, m i), r.1 ≠ i₃.1 → r.1 ≠ i₃.1 + 1 → r.1 ≠ i₃.1 + 2 → π r = r) :
    (∀ u v : Fin (∑ i, m i),
      hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) < hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm v) →
      (F.basePerm * π).symm u < (F.basePerm * π).symm v) ∧
    (∀ u v : Fin (∑ i, m i), u < v →
      hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) = hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm v) →
      hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) ≠ 1 →
      (F.basePerm * π).symm u < (F.basePerm * π).symm v) := by
  let M := ∑ i, m i
  let k := i₃.1
  let a₁ : Fin M := finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩
  let a₂ : Fin M := finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩
  let a₃ : Fin M := finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩
  have hi13 : i₁ < i₃ := hi12.trans hi23
  let tag := hexTag m i₁ i₂ i₃
  have htag1 : tag (finSigmaFinEquiv.symm a₁) = 1 ∧
      tag (finSigmaFinEquiv.symm a₂) = 1 ∧ tag (finSigmaFinEquiv.symm a₃) = 1 := by
    refine ⟨?_, ?_, ?_⟩ <;> simp [tag, hexTag, a₁, a₂, a₃]
  have htag1_iff := hexTag_eq_one_iff hm hi13 hi23 hm1 hm2
  have hfix := hex_perm_symm_bounds π hπ
  have hfix_z : ∀ z, tag (finSigmaFinEquiv.symm z) ≠ 1 →
      π.symm (F.basePerm.symm z) = F.basePerm.symm z := fun z hz1 ↦ by
    rcases lt_trichotomy (tag (finSigmaFinEquiv.symm z)) 1 with hz0 | hz | hz2
    · have hz0' : tag (finSigmaFinEquiv.symm z) = 0 := Fin.ext (by
        have := Fin.lt_def.mp hz0; omega)
      have hlt_a1 := (F.hsymm_lt z a₁).mpr (Or.inl (by
        change tag (finSigmaFinEquiv.symm z) < tag (finSigmaFinEquiv.symm a₁)
        rw [hz0', htag1.1]; decide))
      rw [F.hpos1, Fin.lt_def] at hlt_a1; dsimp only at hlt_a1
      exact (hfix _).1 hlt_a1
    · exact False.elim (hz1 hz)
    · have hz2' : tag (finSigmaFinEquiv.symm z) = 2 := Fin.ext (by
        have h1 := Fin.lt_def.mp hz2; have h3 := (tag (finSigmaFinEquiv.symm z)).2
        dsimp only [Fin.val_two]; omega)
      have hlt_a3 := (F.hsymm_lt a₃ z).mpr (Or.inl (by
        change tag (finSigmaFinEquiv.symm a₃) < tag (finSigmaFinEquiv.symm z)
        rw [hz2', htag1.2.2]; decide))
      rw [F.hpos3, Fin.lt_def] at hlt_a3; dsimp only at hlt_a3
      exact (hfix _).2.1 hlt_a3
  refine ⟨fun u v huv ↦ ?_, fun u v huv heq hne1 ↦ ?_⟩
  · rw [perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply]
    have hbound : ∀ z : Fin M,
        (tag (finSigmaFinEquiv.symm z) = 0 → (π.symm (F.basePerm.symm z)).1 < k) ∧
        (tag (finSigmaFinEquiv.symm z) = 1 →
          k ≤ (π.symm (F.basePerm.symm z)).1 ∧ (π.symm (F.basePerm.symm z)).1 ≤ k + 2) ∧
        (tag (finSigmaFinEquiv.symm z) = 2 → k + 2 < (π.symm (F.basePerm.symm z)).1) := fun z ↦
      ⟨fun hz0 ↦ by
          rw [hfix_z z (by rw [hz0]; decide)]
          have hlt := (F.hsymm_lt z a₁).mpr (Or.inl (by
            change tag (finSigmaFinEquiv.symm z) < tag (finSigmaFinEquiv.symm a₁)
            rw [hz0, htag1.1]; decide))
          rw [F.hpos1, Fin.lt_def] at hlt; exact hlt,
       fun hz1 ↦ by
          rcases (htag1_iff z).mp hz1 with rfl | rfl | rfl
          · rw [F.hpos1]; exact (hfix _).2.2 ⟨le_rfl, Nat.le_add_right k 2⟩
          · rw [F.hpos2]; exact (hfix _).2.2 ⟨Nat.le_succ k, Nat.succ_le_succ (Nat.le_succ k)⟩
          · rw [F.hpos3]; exact (hfix _).2.2 ⟨Nat.le_add_right k 2, le_rfl⟩,
       fun hz2 ↦ by
          rw [hfix_z z (by rw [hz2]; decide)]
          have hlt := (F.hsymm_lt a₃ z).mpr (Or.inl (by
            change tag (finSigmaFinEquiv.symm a₃) < tag (finSigmaFinEquiv.symm z)
            rw [hz2, htag1.2.2]; decide))
          rw [F.hpos3, Fin.lt_def] at hlt; exact hlt⟩
    obtain ⟨tu, htu⟩ : ∃ tu : Fin 3, tag (finSigmaFinEquiv.symm u) = tu := ⟨_, rfl⟩
    obtain ⟨tv, htv⟩ : ∃ tv : Fin 3, tag (finSigmaFinEquiv.symm v) = tv := ⟨_, rfl⟩
    change tag (finSigmaFinEquiv.symm u) < tag (finSigmaFinEquiv.symm v) at huv
    rw [htu, htv] at huv
    fin_cases tu <;> fin_cases tv <;> try exact absurd huv (by decide)
    · exact Fin.lt_def.mpr (lt_of_lt_of_le ((hbound u).1 htu) ((hbound v).2.1 htv).1)
    · exact Fin.lt_def.mpr (((hbound u).1 htu).trans
        (lt_trans (Nat.lt_add_of_pos_right (by decide)) ((hbound v).2.2 htv)))
    · exact Fin.lt_def.mpr (lt_of_le_of_lt ((hbound u).2.1 htu).2 ((hbound v).2.2 htv))
  · rw [perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
      hfix_z u hne1, hfix_z v (show tag (finSigmaFinEquiv.symm v) ≠ 1 from by
        change hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm v) ≠ 1
        rw [← heq]; exact hne1)]
    exact (F.hsymm_lt u v).mpr (Or.inr ⟨heq, huv⟩)

private lemma hexBasePerm_barcode {n : ℕ} {m : Fin n → ℕ} (hm : ∀ i, 0 < m i)
    {i₁ i₂ i₃ : Fin n} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) {hm1 : 2 ≤ m i₁} {hm2 : 2 ≤ m i₂}
    (F : HexFrame m hm i₁ i₂ i₃ hm1 hm2) (π : Equiv.Perm (Fin (∑ i, m i)))
    (hπ : ∀ r : Fin (∑ i, m i), r.1 ≠ i₃.1 → r.1 ≠ i₃.1 + 1 → r.1 ≠ i₃.1 + 2 → π r = r) :
    BlockMono m (F.basePerm * π) ∧ FirstOccMono m hm (F.basePerm * π) := by
  let M := ∑ i, m i
  let a₁ : Fin M := finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩
  let a₂ : Fin M := finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩
  have hi13 : i₁ < i₃ := hi12.trans hi23
  let tag := hexTag m i₁ i₂ i₃
  have htag1_iff := hexTag_eq_one_iff hm hi13 hi23 hm1 hm2
  have htag0_iff (u : Fin M) := hexTag_eq_zero_iff (m := m) (i₁ := i₁) (i₂ := i₂) (i₃ := i₃)
    (finSigmaFinEquiv.symm u)
  obtain ⟨hrel_tag, htag_eq_ne1⟩ := hexBasePerm_rel hm hi12 hi23 F π hπ
  refine ⟨fun i j₁ j₂ hj ↦ ?_, fun j₁ j₂ hj ↦ ?_⟩
  · let u := finSigmaFinEquiv ⟨i, j₁⟩
    let v := finSigmaFinEquiv ⟨i, j₂⟩
    have huv : u < v := (finSigmaFinEquiv_mk_lt_mk_same i).mpr hj
    have hle_tag : tag (finSigmaFinEquiv.symm u) ≤ tag (finSigmaFinEquiv.symm v) := by
      rcases lt_trichotomy (tag (finSigmaFinEquiv.symm v)) 1 with hv0 | hv1 | hv2
      · have hv0' : tag (finSigmaFinEquiv.symm v) = 0 := Fin.ext (by
          have := Fin.lt_def.mp hv0; omega)
        have hj2 : j₂.1 = 0 := by simpa [v] using ((htag0_iff v).mp hv0').1
        have hj12 : j₁.1 < j₂.1 := hj
        omega
      · rcases (htag1_iff v).mp hv1 with hv | hv | hv
        · have hi1 : i = i₁ := by
            have h := congrArg (fun z ↦ (finSigmaFinEquiv.symm z).1) hv; simpa [v] using h
          have hj2 : j₂.1 = 1 := by
            have h := congrArg (fun z ↦ (finSigmaFinEquiv.symm z).2.1) hv; simpa [v] using h
          have hj12 : j₁.1 < j₂.1 := hj
          have hu0 : tag (finSigmaFinEquiv.symm u) = 0 := (htag0_iff u).mpr
            ⟨by simp [u]; omega, by simp [u, hi1, hi13]⟩
          rw [hu0, hv1]; decide
        · have hi2 : i = i₂ := by
            have h := congrArg (fun z ↦ (finSigmaFinEquiv.symm z).1) hv; simpa [v] using h
          have hj2 : j₂.1 = 1 := by
            have h := congrArg (fun z ↦ (finSigmaFinEquiv.symm z).2.1) hv; simpa [v] using h
          have hj12 : j₁.1 < j₂.1 := hj
          have hu0 : tag (finSigmaFinEquiv.symm u) = 0 := (htag0_iff u).mpr
            ⟨by simp [u]; omega, by simp [u, hi2, hi23]⟩
          rw [hu0, hv1]; decide
        · have hj2 : j₂.1 = 0 := by
            have h := congrArg (fun z ↦ (finSigmaFinEquiv.symm z).2.1) hv; simpa [v] using h
          have hj12 : j₁.1 < j₂.1 := hj
          omega
      · exact Fin.le_iff_val_le_val.mpr (by
          have h1 := (tag (finSigmaFinEquiv.symm u)).2
          have h2 := Fin.lt_def.mp hv2
          dsimp only [Fin.val_one] at h2; omega)
    rcases lt_or_eq_of_le hle_tag with hlt | heq
    · exact hrel_tag u v hlt
    · refine htag_eq_ne1 u v huv heq fun h1 ↦ ?_
      have hu_eq : hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) = 1 := h1
      have hv_eq : hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm v) = 1 :=
        (show tag (finSigmaFinEquiv.symm v) = 1 from heq ▸ h1)
      have hi_eq : ∀ {c₁ c₂ : Fin M}, u = c₁ → v = c₂ →
          (finSigmaFinEquiv.symm c₁).1 = (finSigmaFinEquiv.symm c₂).1 := fun hc₁ hc₂ ↦
        (congrArg (fun z ↦ (finSigmaFinEquiv.symm z).1) hc₁).symm.trans
          ((by simp [u, v] : (finSigmaFinEquiv.symm u).1 = (finSigmaFinEquiv.symm v).1).trans
            (congrArg (fun z ↦ (finSigmaFinEquiv.symm z).1) hc₂))
      rcases (htag1_iff u).mp hu_eq with hu | hu | hu <;>
        rcases (htag1_iff v).mp hv_eq with hv | hv | hv
      · exact huv.ne (hu.trans hv.symm)
      · exact hi12.ne (by simpa using hi_eq hu hv)
      · exact hi13.ne (by simpa using hi_eq hu hv)
      · exact hi12.ne' (by simpa using hi_eq hu hv)
      · exact huv.ne (hu.trans hv.symm)
      · exact hi23.ne (by simpa using hi_eq hu hv)
      · exact hi13.ne' (by simpa using hi_eq hu hv)
      · exact hi23.ne' (by simpa using hi_eq hu hv)
      · exact huv.ne (hu.trans hv.symm)
  · let u := finSigmaFinEquiv ⟨j₁, ⟨0, hm j₁⟩⟩
    let v := finSigmaFinEquiv ⟨j₂, ⟨0, hm j₂⟩⟩
    have huv : u < v := finSigmaFinEquiv_mk_lt_mk_of_lt hj _ _
    have hle_tag : tag (finSigmaFinEquiv.symm u) ≤ tag (finSigmaFinEquiv.symm v) := by
      rcases lt_trichotomy (tag (finSigmaFinEquiv.symm v)) 1 with hv0 | hv1 | hv2
      · have hv0' : tag (finSigmaFinEquiv.symm v) = 0 := Fin.ext (by
          have := Fin.lt_def.mp hv0; omega)
        have hu0 : tag (finSigmaFinEquiv.symm u) = 0 := (htag0_iff u).mpr
          ⟨by simp [u], by
            simpa [u] using lt_trans hj (by simpa [v] using ((htag0_iff v).mp hv0').2)⟩
        rw [hu0, hv0']
      · rcases (htag1_iff v).mp hv1 with hv | hv | hv
        · exact absurd (congrArg (fun z ↦ (finSigmaFinEquiv.symm z).2.1) hv) (by simp [v])
        · exact absurd (congrArg (fun z ↦ (finSigmaFinEquiv.symm z).2.1) hv) (by simp [v])
        · have hi3 : j₂ = i₃ := by
            have h := congrArg (fun z ↦ (finSigmaFinEquiv.symm z).1) hv; simpa [v] using h
          have hu0 : tag (finSigmaFinEquiv.symm u) = 0 := (htag0_iff u).mpr
            ⟨by simp [u], by simpa [u, hi3] using hj⟩
          rw [hu0, hv1]; decide
      · exact Fin.le_iff_val_le_val.mpr (by
          have h1 := (tag (finSigmaFinEquiv.symm u)).2
          have h2 := Fin.lt_def.mp hv2
          dsimp only [Fin.val_one] at h2; omega)
    rcases lt_or_eq_of_le hle_tag with hlt | heq
    · exact hrel_tag u v hlt
    · refine htag_eq_ne1 u v huv heq fun h1 ↦ ?_
      have hu_eq : hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm u) = 1 := h1
      have hv_eq : hexTag m i₁ i₂ i₃ (finSigmaFinEquiv.symm v) = 1 :=
        (show tag (finSigmaFinEquiv.symm v) = 1 from heq ▸ h1)
      have hnot1 : ∀ {z c : Fin M}, (finSigmaFinEquiv.symm z).2.1 = 0 →
          (c = a₁ ∨ c = a₂) → z ≠ c := fun h0 hc hzc ↦ by
        have h := (congrArg (fun q ↦ (finSigmaFinEquiv.symm q).2.1) hzc).symm.trans h0
        rcases hc with rfl | rfl <;> simp [a₁, a₂] at h
      rcases (htag1_iff u).mp hu_eq with hu | hu | hu
      · exact absurd hu (hnot1 (by simp [u]) (Or.inl rfl))
      · exact absurd hu (hnot1 (by simp [u]) (Or.inr rfl))
      · rcases (htag1_iff v).mp hv_eq with hv | hv | hv
        · exact absurd hv (hnot1 (by simp [v]) (Or.inl rfl))
        · exact absurd hv (hnot1 (by simp [v]) (Or.inr rfl))
        · exact huv.ne (hu.trans hv.symm)

private def hexS0 {M k : ℕ} (hk2 : k + 2 < M) : Equiv.Perm (Fin M) :=
  Equiv.swap ⟨k, by omega⟩ ⟨k + 1, by omega⟩

private def hexS1 {M k : ℕ} (hk2 : k + 2 < M) : Equiv.Perm (Fin M) :=
  Equiv.swap ⟨k + 1, by omega⟩ ⟨k + 2, hk2⟩

private lemma hexS0_fix {M k : ℕ} (hk2 : k + 2 < M) :
    ∀ r : Fin M, r.1 ≠ k → r.1 ≠ k + 1 → r.1 ≠ k + 2 → hexS0 hk2 r = r :=
  hex_swap_fix ⟨le_rfl, Nat.le_add_right k 2⟩ ⟨Nat.le_succ k, Nat.succ_le_succ (Nat.le_succ k)⟩

private lemma hexS1_fix {M k : ℕ} (hk2 : k + 2 < M) :
    ∀ r : Fin M, r.1 ≠ k → r.1 ≠ k + 1 → r.1 ≠ k + 2 → hexS1 hk2 r = r :=
  hex_swap_fix ⟨Nat.le_succ k, Nat.succ_le_succ (Nat.le_succ k)⟩ ⟨Nat.le_add_right k 2, le_rfl⟩

private lemma hexS01_fix {M k : ℕ} (hk2 : k + 2 < M) :
    ∀ r : Fin M, r.1 ≠ k → r.1 ≠ k + 1 → r.1 ≠ k + 2 → (hexS0 hk2 * hexS1 hk2) r = r :=
  fun r h0 h1 h2 ↦ by
    rw [Equiv.Perm.mul_apply, hexS1_fix hk2 r h0 h1 h2, hexS0_fix hk2 r h0 h1 h2]

private lemma hexS010_fix {M k : ℕ} (hk2 : k + 2 < M) :
    ∀ r : Fin M, r.1 ≠ k → r.1 ≠ k + 1 → r.1 ≠ k + 2 →
      (hexS0 hk2 * hexS1 hk2 * hexS0 hk2) r = r :=
  fun r h0 h1 h2 ↦ by
    rw [Equiv.Perm.mul_apply, hexS0_fix hk2 r h0 h1 h2, hexS01_fix hk2 r h0 h1 h2]

private lemma hex_symm_eval {M k : ℕ} (hk2 : k + 2 < M) :
    ((hexS0 hk2).symm ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ ∧
     (hexS0 hk2).symm ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ ∧
     (hexS0 hk2).symm ⟨k + 2, hk2⟩ = ⟨k + 2, hk2⟩) ∧
    ((hexS1 hk2).symm ⟨k, by omega⟩ = ⟨k, by omega⟩ ∧
     (hexS1 hk2).symm ⟨k + 1, by omega⟩ = ⟨k + 2, hk2⟩ ∧
     (hexS1 hk2).symm ⟨k + 2, hk2⟩ = ⟨k + 1, by omega⟩) ∧
    ((hexS0 hk2 * hexS1 hk2).symm ⟨k, by omega⟩ = ⟨k + 2, hk2⟩ ∧
     (hexS0 hk2 * hexS1 hk2).symm ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ ∧
     (hexS0 hk2 * hexS1 hk2).symm ⟨k + 2, hk2⟩ = ⟨k + 1, by omega⟩) ∧
    ((hexS0 hk2 * hexS1 hk2 * hexS0 hk2).symm ⟨k, by omega⟩ = ⟨k + 2, hk2⟩ ∧
     (hexS0 hk2 * hexS1 hk2 * hexS0 hk2).symm ⟨k + 1, by omega⟩ = ⟨k + 1, by omega⟩ ∧
     (hexS0 hk2 * hexS1 hk2 * hexS0 hk2).symm ⟨k + 2, hk2⟩ = ⟨k, by omega⟩) := by
  have hs00 : (hexS0 hk2).symm ⟨k, by omega⟩ = ⟨k + 1, by omega⟩ := by simp [hexS0]
  have hs01 : (hexS0 hk2).symm ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ := by simp [hexS0]
  have hs02 : (hexS0 hk2).symm ⟨k + 2, hk2⟩ = ⟨k + 2, hk2⟩ := by
    simp [hexS0, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
  have hs10 : (hexS1 hk2).symm ⟨k, by omega⟩ = ⟨k, by omega⟩ := by
    simp [hexS1, Equiv.swap_apply_of_ne_of_ne, Fin.ext_iff]
  have hs11 : (hexS1 hk2).symm ⟨k + 1, by omega⟩ = ⟨k + 2, hk2⟩ := by simp [hexS1]
  have hs12 : (hexS1 hk2).symm ⟨k + 2, hk2⟩ = ⟨k + 1, by omega⟩ := by simp [hexS1]
  have hs010 : (hexS0 hk2 * hexS1 hk2).symm ⟨k, by omega⟩ = ⟨k + 2, hk2⟩ := by
    rw [perm_mul_symm, Equiv.Perm.mul_apply, hs00, hs11]
  have hs011 : (hexS0 hk2 * hexS1 hk2).symm ⟨k + 1, by omega⟩ = ⟨k, by omega⟩ := by
    rw [perm_mul_symm, Equiv.Perm.mul_apply, hs01, hs10]
  have hs012 : (hexS0 hk2 * hexS1 hk2).symm ⟨k + 2, hk2⟩ = ⟨k + 1, by omega⟩ := by
    rw [perm_mul_symm, Equiv.Perm.mul_apply, hs02, hs12]
  refine ⟨⟨hs00, hs01, hs02⟩, ⟨hs10, hs11, hs12⟩, ⟨hs010, hs011, hs012⟩, ?_⟩
  refine ⟨?_, ?_, ?_⟩ <;> rw [perm_mul_symm, Equiv.Perm.mul_apply]
  · rw [hs010, hs02]
  · rw [hs011, hs00]
  · rw [hs012, hs01]

private lemma hex_meet_join {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    {i₁ i₂ i₃ : Fin n} (hi12 : i₁ < i₂) (hi23 : i₂ < i₃) {hm1 : 2 ≤ m i₁} {hm2 : 2 ≤ m i₂}
    (F : HexFrame m hm i₁ i₂ i₃ hm1 hm2) (bb bz by_ bx bw : Barcode m hm)
    (hb_perm : bb.toPerm = F.basePerm * 1)
    (hz_perm : bz.toPerm = F.basePerm * hexS0 F.hk2)
    (hy_perm : by_.toPerm = F.basePerm * hexS1 F.hk2)
    (hx_perm : bx.toPerm = F.basePerm * (hexS0 F.hk2 * hexS1 F.hk2))
    (hw_perm : bw.toPerm = F.basePerm * (hexS0 F.hk2 * hexS1 F.hk2 * hexS0 F.hk2))
    (hbx : bb ≤ bx) (hby : bb ≤ by_) (hyw : by_ ≤ bw) (hzw : bz ≤ bw) :
    bx ⊓ by_ = bb ∧ by_ ⊔ bz = bw := by
  let k := i₃.1
  let a₁ : Fin (∑ i, m i) := finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩
  let a₂ : Fin (∑ i, m i) := finSigmaFinEquiv ⟨i₂, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm2⟩⟩
  let a₃ : Fin (∑ i, m i) := finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩
  have ha12 : a₁ < a₂ := finSigmaFinEquiv_mk_lt_mk_of_lt hi12 _ _
  have ha23 : a₂ < a₃ := finSigmaFinEquiv_mk_lt_mk_of_lt hi23 _ _
  obtain ⟨⟨hs0_k, hs0_k1, -⟩, ⟨hs1_k, hs1_k1, hs1_k2⟩, ⟨-, hs01_k1, hs01_k2⟩, -⟩ :=
    hex_symm_eval F.hk2
  have hmem := hex_mem_iff F
  refine ⟨le_antisymm ?_ (le_inf hbx hby), le_antisymm (sup_le hyw hzw) ?_⟩
  · rw [Barcode.le_iff_perm_inversion]
    intro u v huv hlt
    have hx_inv := Barcode.le_iff_perm_inversion.mp (inf_le_left : bx ⊓ by_ ≤ bx) huv hlt
    have hy_inv := Barcode.le_iff_perm_inversion.mp (inf_le_right : bx ⊓ by_ ≤ by_) huv hlt
    rw [hx_perm] at hx_inv; rw [hy_perm] at hy_inv; rw [hb_perm]
    by_cases hboth : (k ≤ (F.basePerm.symm u).1 ∧ (F.basePerm.symm u).1 ≤ k + 2) ∧
        (k ≤ (F.basePerm.symm v).1 ∧ (F.basePerm.symm v).1 ≤ k + 2)
    · rw [perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply] at hx_inv hy_inv
      exfalso
      rcases (hmem u).mp hboth.1 with rfl | rfl | rfl <;>
        rcases (hmem v).mp hboth.2 with rfl | rfl | rfl
      · exact lt_irrefl _ huv
      · rw [F.hpos1, F.hpos2, hs1_k, hs1_k1, Fin.mk_lt_mk] at hy_inv; omega
      · rw [F.hpos1, F.hpos3, hs1_k, hs1_k2, Fin.mk_lt_mk] at hy_inv; omega
      · exact lt_asymm huv ha12
      · exact lt_irrefl _ huv
      · rw [F.hpos2, F.hpos3, hs01_k1, hs01_k2, Fin.mk_lt_mk] at hx_inv; omega
      · exact lt_asymm huv (ha12.trans ha23)
      · exact lt_asymm huv ha23
      · exact lt_irrefl _ huv
    · rw [hex_lt_iff_of_not_both F.basePerm _ (hexS01_fix F.hk2) hboth] at hx_inv
      exact (hex_lt_iff_of_not_both F.basePerm 1 (fun _ _ _ _ ↦ rfl) hboth).mpr hx_inv
  · rw [Barcode.le_iff_perm_inversion]
    intro u v huv hlt
    have hle_y := Barcode.le_iff_perm_inversion.mp (le_sup_left : by_ ≤ by_ ⊔ bz)
    have hle_z := Barcode.le_iff_perm_inversion.mp (le_sup_right : bz ≤ by_ ⊔ bz)
    have ha12_q : (by_ ⊔ bz).toPerm.symm a₂ < (by_ ⊔ bz).toPerm.symm a₁ := by
      refine hle_z ha12 ?_
      rw [hz_perm, perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        F.hpos1, F.hpos2, hs0_k, hs0_k1]
      exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k)
    have ha23_q : (by_ ⊔ bz).toPerm.symm a₃ < (by_ ⊔ bz).toPerm.symm a₂ := by
      refine hle_y ha23 ?_
      rw [hy_perm, perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        F.hpos2, F.hpos3, hs1_k1, hs1_k2]
      exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1))
    by_cases hboth : (k ≤ (F.basePerm.symm u).1 ∧ (F.basePerm.symm u).1 ≤ k + 2) ∧
        (k ≤ (F.basePerm.symm v).1 ∧ (F.basePerm.symm v).1 ≤ k + 2)
    · rcases (hmem u).mp hboth.1 with rfl | rfl | rfl <;>
        rcases (hmem v).mp hboth.2 with rfl | rfl | rfl
      · exact False.elim (lt_irrefl _ huv)
      · exact ha12_q
      · exact ha23_q.trans ha12_q
      · exact False.elim (lt_asymm huv ha12)
      · exact False.elim (lt_irrefl _ huv)
      · exact ha23_q
      · exact False.elim (lt_asymm huv (ha12.trans ha23))
      · exact False.elim (lt_asymm huv ha23)
      · exact False.elim (lt_irrefl _ huv)
    · rw [hw_perm, hex_lt_iff_of_not_both F.basePerm _ (hexS010_fix F.hk2) hboth] at hlt
      exact hle_y huv (by
        rw [hy_perm, hex_lt_iff_of_not_both F.basePerm _ (hexS1_fix F.hk2) hboth]
        exact hlt)

/-- Whenever at least two indices `i : Fin n` satisfy `(i : ℕ) + 1 < n ∧ 2 ≤ m i`, an explicit
`S₃`-hexagon interval embedded in `Barcode m hm` provides a triple violating distributivity. -/
theorem exists_not_inf_sup_left_barcode_of_two_le {n : ℕ} {m : Fin n → ℕ} {hm : ∀ i, 0 < m i}
    (h2 : 2 ≤ (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ 2 ≤ m i).card) :
    ∃ x y z : Barcode m hm, x ⊓ (y ⊔ z) ≠ (x ⊓ y) ⊔ (x ⊓ z) := by
  classical
  obtain ⟨i₁, i₂, i₃, hi12, hi23, hm1, hm2⟩ := exists_triple_of_two_le m h2
  let k := i₃.1
  let a₁ : Fin (∑ i, m i) := finSigmaFinEquiv ⟨i₁, ⟨1, Nat.lt_of_lt_of_le Nat.one_lt_two hm1⟩⟩
  let a₃ : Fin (∑ i, m i) := finSigmaFinEquiv ⟨i₃, ⟨0, hm i₃⟩⟩
  obtain ⟨F⟩ := hexBasePerm_pos hm hi12 hi23 hm1 hm2
  have hmk := hexBasePerm_barcode hm hi12 hi23 F
  let s0 := hexS0 F.hk2; let s1 := hexS1 F.hk2
  have h1_fix : ∀ r : Fin (∑ i, m i), r.1 ≠ k → r.1 ≠ k + 1 → r.1 ≠ k + 2 →
      (1 : Equiv.Perm (Fin (∑ i, m i))) r = r := fun _ _ _ _ ↦ rfl
  let bb := Barcode.ofPerm m hm (F.basePerm * 1) (hmk 1 h1_fix).1 (hmk 1 h1_fix).2
  let bz := Barcode.ofPerm m hm (F.basePerm * s0)
    (hmk s0 (hexS0_fix F.hk2)).1 (hmk s0 (hexS0_fix F.hk2)).2
  let by_ := Barcode.ofPerm m hm (F.basePerm * s1)
    (hmk s1 (hexS1_fix F.hk2)).1 (hmk s1 (hexS1_fix F.hk2)).2
  let bx := Barcode.ofPerm m hm (F.basePerm * (s0 * s1))
    (hmk _ (hexS01_fix F.hk2)).1 (hmk _ (hexS01_fix F.hk2)).2
  let bw := Barcode.ofPerm m hm (F.basePerm * (s0 * s1 * s0))
    (hmk _ (hexS010_fix F.hk2)).1 (hmk _ (hexS010_fix F.hk2)).2
  obtain ⟨⟨hs0_k, hs0_k1, hs0_k2⟩, ⟨hs1_k, hs1_k1, hs1_k2⟩,
    ⟨hs01_k, hs01_k1, hs01_k2⟩, ⟨hs010_k, hs010_k1, hs010_k2⟩⟩ := hex_symm_eval F.hk2
  have hbz : bb ≤ bz := hex_le_of_perm hi12 hi23 F bb bz 1 s0
    (Barcode.toPerm_ofPerm _ _ _ _ _) (Barcode.toPerm_ofPerm _ _ _ _ _) h1_fix (hexS0_fix F.hk2)
    (fun h ↦ by change (⟨k + 1, _⟩ : Fin (∑ i, m i)) < ⟨k, _⟩ at h; rw [Fin.mk_lt_mk] at h; omega)
    (fun h ↦ by
      change (⟨k + 2, _⟩ : Fin (∑ i, m i)) < ⟨k + 1, _⟩ at h; rw [Fin.mk_lt_mk] at h; omega)
    (fun h ↦ by change (⟨k + 2, _⟩ : Fin (∑ i, m i)) < ⟨k, _⟩ at h; rw [Fin.mk_lt_mk] at h; omega)
  have hby : bb ≤ by_ := hex_le_of_perm hi12 hi23 F bb by_ 1 s1
    (Barcode.toPerm_ofPerm _ _ _ _ _) (Barcode.toPerm_ofPerm _ _ _ _ _) h1_fix (hexS1_fix F.hk2)
    (fun h ↦ by change (⟨k + 1, _⟩ : Fin (∑ i, m i)) < ⟨k, _⟩ at h; rw [Fin.mk_lt_mk] at h; omega)
    (fun h ↦ by
      change (⟨k + 2, _⟩ : Fin (∑ i, m i)) < ⟨k + 1, _⟩ at h; rw [Fin.mk_lt_mk] at h; omega)
    (fun h ↦ by change (⟨k + 2, _⟩ : Fin (∑ i, m i)) < ⟨k, _⟩ at h; rw [Fin.mk_lt_mk] at h; omega)
  have hzx : bz ≤ bx := hex_le_of_perm hi12 hi23 F bz bx s0 (s0 * s1)
    (Barcode.toPerm_ofPerm _ _ _ _ _) (Barcode.toPerm_ofPerm _ _ _ _ _)
    (hexS0_fix F.hk2) (hexS01_fix F.hk2)
    (fun _ ↦ by
      rw [hs01_k, hs01_k1]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))
    (fun h ↦ by rw [hs0_k2, hs0_k1, Fin.mk_lt_mk] at h; exact absurd h (by omega))
    (fun h ↦ by rw [hs0_k2, hs0_k, Fin.mk_lt_mk] at h; exact absurd h (by omega))
  have hbx : bb ≤ bx := hbz.trans hzx
  have hxw : bx ≤ bw := hex_le_of_perm hi12 hi23 F bx bw (s0 * s1) (s0 * s1 * s0)
    (Barcode.toPerm_ofPerm _ _ _ _ _) (Barcode.toPerm_ofPerm _ _ _ _ _)
    (hexS01_fix F.hk2) (hexS010_fix F.hk2)
    (fun _ ↦ by rw [hs010_k1, hs010_k]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1)))
    (fun h ↦ by rw [hs01_k2, hs01_k1, Fin.mk_lt_mk] at h; exact absurd h (by omega))
    (fun _ ↦ by
      rw [hs010_k2, hs010_k]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))
  have hyw : by_ ≤ bw := hex_le_of_perm hi12 hi23 F by_ bw s1 (s0 * s1 * s0)
    (Barcode.toPerm_ofPerm _ _ _ _ _) (Barcode.toPerm_ofPerm _ _ _ _ _)
    (hexS1_fix F.hk2) (hexS010_fix F.hk2)
    (fun h ↦ by rw [hs1_k1, hs1_k, Fin.mk_lt_mk] at h; exact absurd h (by omega))
    (fun _ ↦ by rw [hs010_k2, hs010_k1]; exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self k))
    (fun h ↦ by rw [hs1_k2, hs1_k, Fin.mk_lt_mk] at h; exact absurd h (by omega))
  obtain ⟨hxy_meet, hyz_join⟩ := hex_meet_join hi12 hi23 F bb bz by_ bx bw
    (Barcode.toPerm_ofPerm _ _ _ _ _) (Barcode.toPerm_ofPerm _ _ _ _ _)
    (Barcode.toPerm_ofPerm _ _ _ _ _) (Barcode.toPerm_ofPerm _ _ _ _ _)
    (Barcode.toPerm_ofPerm _ _ _ _ _) hbx hby hyw (hzx.trans hxw)
  have hne : bx ≠ bz := fun heq ↦ by
    have h1 := congrArg (fun q : Barcode m hm ↦ q.toPerm.symm a₃ < q.toPerm.symm a₁) heq
    have hx_lt : bx.toPerm.symm a₃ < bx.toPerm.symm a₁ := by
      rw [Barcode.toPerm_ofPerm, perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        F.hpos1, F.hpos3, hs01_k, hs01_k2]
      exact Fin.mk_lt_mk.mpr (Nat.lt_succ_self (k + 1))
    have hz_nlt : ¬ bz.toPerm.symm a₃ < bz.toPerm.symm a₁ := by
      rw [Barcode.toPerm_ofPerm, perm_mul_symm, Equiv.Perm.mul_apply, Equiv.Perm.mul_apply,
        F.hpos1, F.hpos3, hs0_k, hs0_k2, Fin.mk_lt_mk]
      omega
    exact hz_nlt (h1.mp hx_lt)
  refine ⟨bx, by_, bz, ?_⟩
  rw [hyz_join, inf_eq_left.mpr hxw, hxy_meet, inf_eq_right.mpr hzx, sup_eq_right.mpr hbz]
  exact hne

/-- **Repaired Distributive Corollary**: `BL(m) = Barcode m hm` is a distributive lattice if and
only if at most one index `i : Fin n` satisfies `(i : ℕ) + 1 < n ∧ 2 ≤ m i`. -/
theorem isDistrib_barcode_iff {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (∀ a b c : Barcode m hm, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c)) ↔
      (Finset.univ.filter fun i : Fin n ↦ (i : ℕ) + 1 < n ∧ 2 ≤ m i).card ≤ 1 := by
  refine ⟨fun hdist ↦ ?_, fun hle a b c ↦ ?_⟩
  · by_contra hnot
    obtain ⟨x, y, z, hne⟩ := exists_not_inf_sup_left_barcode_of_two_le (Nat.lt_of_not_ge hnot)
    exact hne (hdist x y z)
  · have hw : (betaPerm m hm).AvoidsPattern PatternPerm.perm321 :=
      (betaPerm_avoids_321_iff m hm).mpr hle
    apply (barcodeOrderIsoPermIic m hm).injective
    simp only [map_inf, map_sup]
    exact inf_sup_left_Iic_of_avoids321 hw _ _ _

/-- **Erratum #2 (omitted `i + 1 < n` condition in Distributive Corollary)**: `BL(2, 2, 1)` has
`#{i | 2 ≤ m_i} = 2 ≤ 2`, yet `BL(2, 2, 1)` is not distributive. -/
theorem erratum_distributive_counterexample :
    let m : Fin 3 → ℕ := ![2, 2, 1]
    let hm : ∀ i, 0 < m i := by decide
    (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ m i).card = 2 ∧
    (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ m i).card ≤ 2 ∧
    ∃ a b c : Barcode m hm, a ⊓ (b ⊔ c) ≠ (a ⊓ b) ⊔ (a ⊓ c) := by
  let m : Fin 3 → ℕ := ![2, 2, 1]
  let hm : ∀ i, 0 < m i := by decide
  refine ⟨by decide, by decide, exists_not_inf_sup_left_barcode_of_two_le (hm := hm) (by decide)⟩

/-- Positive distributivity witness: `BL(2, 2)` is distributive (`#{i | i + 1 < 2 ∧ 2 ≤ m_i} = 1`),
even though `#{i | 2 ≤ m_i} = 2`. -/
theorem distributive_barcode_two_two :
    let m : Fin 2 → ℕ := ![2, 2]
    let hm : ∀ i, 0 < m i := by decide
    (Finset.univ.filter fun i : Fin 2 ↦ 2 ≤ m i).card = 2 ∧
    ∀ a b c : Barcode m hm, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
  ⟨by decide, (isDistrib_barcode_iff ![2, 2] (by decide)).mpr (by decide)⟩

/-- Positive distributivity witness: `BL(1, 2, 2)` is distributive
(`#{i | i + 1 < 3 ∧ 2 ≤ m_i} = 1`), even though `#{i | 2 ≤ m_i} = 2`. -/
theorem distributive_barcode_one_two_two :
    let m : Fin 3 → ℕ := ![1, 2, 2]
    let hm : ∀ i, 0 < m i := by decide
    (Finset.univ.filter fun i : Fin 3 ↦ 2 ≤ m i).card = 2 ∧
    ∀ a b c : Barcode m hm, a ⊓ (b ⊔ c) = (a ⊓ b) ⊔ (a ⊓ c) :=
  ⟨by decide, (isDistrib_barcode_iff ![1, 2, 2] (by decide)).mpr (by decide)⟩

end BarcodeDistributive

end Papers.arxiv_2312_08705
