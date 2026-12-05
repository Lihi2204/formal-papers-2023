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
public import PaperLib.Combinatorics.Young.EdelmanGreene.Dominant
public import Papers.arxiv_2312_08705.Basic

/-!
# Maximal Chains in Combinatorial Barcode Lattices

This module formalizes Section 5 (`sec:max_chains`) of Bouquet and Vindas-Meléndez, enumerating
maximal chains in `BL(m) = Barcode m hm` and specializing to uniform multiplicities `BL(k^n)` and
`BL(2^n)`:

1. **Vexillarity of `β`**: `betaPerm m hm` avoids the pattern `213`
   (`betaPerm_avoidsPattern_perm213`), hence avoids `2143` (`betaPerm_avoidsPattern_perm2143`) and
   satisfies
   `leftInversionDiagram (betaPerm m hm) = (rightInversionDiagram (betaPerm m hm)).transpose`
   (`leftInversionDiagram_betaPerm_eq_transpose`).
2. **Hook-length formula for maximal chains (`thm:max_chains`)**: composing
   `barcodeOrderIsoPermIic` with `CoxeterSystem.flagIicRightWeakEquivIsReduced` yields an explicit
   bijection `flagBarcodeEquivIsReduced` between maximal chains `Flag (Barcode m hm)` and reduced
   words of `betaPerm m hm`. Applying Stanley's reduced-word theorem and the hook-length formula
   yields `card_flag_barcode_mul_prod_hookLength` and `card_flag_barcode`.
3. **Uniform multiplicity specialization `BL(k^n)` (Corollary 5.2, repaired)**: identifies
   `leftInversionDiagram (betaPerm (uniformMult n k) hk')` with the staircase-rectangle diagram
   `staircaseRectDiagram n k` of shape `((k(n-1))^{k-1}, ..., k^{k-1})`, decomposes its cells
   into `n.choose 2` rectangles of size `(k - 1) × k`, evaluates every cell's hook length as
   `(2k - 1)(n - i - 1) + j` with diagonal multiplicity `min j (2k - 1 - j)`, and proves the
   repaired hook-length product and maximal-chain formulas (`card_flag_barcode_uniformMult`).
4. **Specialization to `BL(2^n)` and witnesses**: simplifies the `k = 2` product to
   `(n(n - 1))! * ∏_{i=1}^{n-1} 3^i i! / (3i)!` (`cast_card_flag_barcode_uniformTwo`), verifies
   `Fintype.card (Flag (Barcode ![2, 2, 2] _)) = 9` on Figure 1, and records the Corollary 5.2
   erratum witness.

## Main declarations

* `Papers.arxiv_2312_08705.betaPerm_avoidsPattern_perm213`,
  `Papers.arxiv_2312_08705.betaPerm_avoidsPattern_perm2143`,
  `Papers.arxiv_2312_08705.leftInversionDiagram_betaPerm_eq_transpose`: `213`- and
  `2143`-avoidance of `β`.
* `Papers.arxiv_2312_08705.flagBarcodeEquivIsReduced`,
  `Papers.arxiv_2312_08705.card_flag_barcode_mul_prod_hookLength`,
  `Papers.arxiv_2312_08705.card_flag_barcode`,
  `Papers.arxiv_2312_08705.cast_card_flag_barcode`: Theorem `\label{thm:max_chains}` for maximal
  chains in `BL(m)`.
* `Papers.arxiv_2312_08705.uniformMult`, `Papers.arxiv_2312_08705.staircaseRectDiagram`,
  `Papers.arxiv_2312_08705.leftInversionDiagram_betaPerm_uniformMult`,
  `Papers.arxiv_2312_08705.prod_hookLength_staircaseRectDiagram`,
  `Papers.arxiv_2312_08705.card_flag_barcode_uniformMult`,
  `Papers.arxiv_2312_08705.cast_card_flag_barcode_uniformTwo`: uniform multiplicity `BL(k^n)`
  and `BL(2^n)` maximal-chain formulas.
* `Papers.arxiv_2312_08705.card_flag_barcode_two_two_two`,
  `Papers.arxiv_2312_08705.erratum_maxChains_uniform_counterexample`: `BL(2, 2, 2)` witness and
  Corollary 5.2 erratum check.

## Source correspondence

`main.tex` (Section 5, lines 680–785):

* `213`- and `2143`-avoidance of `β` (`lines 701–707`): `betaPerm_avoidsPattern_perm213`,
  `betaPerm_avoidsPattern_perm2143`, `leftInversionDiagram_betaPerm_eq_transpose`.
* Theorem `\label{thm:max_chains}` (`lines 712–716`): `flagBarcodeEquivIsReduced`,
  `card_flag_barcode_mul_prod_hookLength`, `card_flag_barcode`, `cast_card_flag_barcode`.
* Corollary (`lines 720–784`): `staircaseRectDiagram`,
  `leftInversionDiagram_betaPerm_uniformMult`, `prod_hookLength_staircaseRectDiagram`,
  `card_flag_barcode_uniformMult`, `cast_card_flag_barcode_uniformTwo`,
  `card_flag_barcode_two_two_two`, `erratum_maxChains_uniform_counterexample`.

## Formalization Notes

* `main.tex` (Section 5, Corollary, lines 722, 731, and 782): the
  general formula for the number of maximal chains in `BL(k^n)` prints `n!` in the numerator
  instead of `|λ|! = (k(k - 1) \binom{n}{2})!`, and prints `((2k - 1)(n - i)) + j` instead of
  `((2k - 1)(n - i - 1)) + j` inside the hook-length product (at `i = n - 1`, the bottom-right
  corner hook length of the last rectangle is `R_{n-1}(k - 1, k) = 1`, giving `1 + j` rather than
  `2k - 1 + j`). At `n = 3, k = 2` (`BL(2, 2, 2)`), the printed expression evaluates to
  `6 / 22400`, whereas `BL(2, 2, 2)` has `9 = 720 / 80` maximal chains
  (`erratum_maxChains_uniform_counterexample`), and the repaired formula specializes at `k = 2`
  to the exact formula printed on line 724 (`cast_card_flag_barcode_uniformTwo`).
-/

@[expose] public section

namespace Papers.arxiv_2312_08705

open Finset EdelmanGreene TauCeti

/-! ### `213`- and `2143`-avoidance of the generating permutation `β` -/

section VexillaryBeta

/-- The top permutation `betaPerm m hm` generating `BL(m)` avoids the pattern `213`. -/
theorem betaPerm_avoidsPattern_perm213 {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (betaPerm m hm).AvoidsPattern PatternPerm.perm213 := by
  rw [Equiv.Perm.avoidsPattern_perm213_iff]
  intro i j k hij hjk ⟨hji, hik⟩
  let β := betaPerm m hm
  set x := β i
  set y := β j
  set z := β k
  have hβx : β.symm x = i := β.symm_apply_apply i
  have hβy : β.symm y = j := β.symm_apply_apply j
  have hβz : β.symm z = k := β.symm_apply_apply k
  have hyx : y < x := hji
  have hxz : x < z := hik
  have hyz : y < z := hyx.trans hxz
  have hy_pos : 0 < (finSigmaFinEquiv.symm y).2.1 := by
    by_contra hy0
    have hy0' : (finSigmaFinEquiv.symm y).2.1 = 0 := Nat.eq_zero_of_not_pos hy0
    have hy_val : (i : ℕ) < (j : ℕ) := Fin.lt_def.mp hij
    rw [← hβy, ← finSigmaFinEquiv.apply_symm_apply y, betaPerm_symm_finSigmaFinEquiv,
      betaPos_val] at hy_val
    simp only [hy0', ↓reduceIte] at hy_val
    rcases Nat.eq_zero_or_pos (finSigmaFinEquiv.symm x).2.1 with hx0 | hxpos
    · have hxi : (finSigmaFinEquiv.symm x).1 < (finSigmaFinEquiv.symm y).1 := by
        rw [← hβx, ← finSigmaFinEquiv.apply_symm_apply x, betaPerm_symm_finSigmaFinEquiv,
          betaPos_val] at hy_val
        simp only [hx0, ↓reduceIte] at hy_val
        exact Fin.lt_def.mpr hy_val
      have hxy' : x < y := by
        rw [← finSigmaFinEquiv.apply_symm_apply x, ← finSigmaFinEquiv.apply_symm_apply y]
        exact finSigmaFinEquiv_mk_lt_mk_of_lt hxi _ _
      exact lt_asymm hyx hxy'
    · rw [← hβx, ← finSigmaFinEquiv.apply_symm_apply x, betaPerm_symm_finSigmaFinEquiv,
        betaPos_val] at hy_val
      simp only [hxpos.ne', ↓reduceIte] at hy_val
      have hyn : (finSigmaFinEquiv.symm y).1.1 < n := (finSigmaFinEquiv.symm y).1.2
      omega
  have hy_lt_x : (finSigmaFinEquiv.symm y).1 < (finSigmaFinEquiv.symm x).1 := by
    by_contra hle
    rcases lt_or_eq_of_le (not_lt.mp hle) with hgt | heq
    · have hxy' : x < y := by
        rw [← finSigmaFinEquiv.apply_symm_apply x, ← finSigmaFinEquiv.apply_symm_apply y]
        exact finSigmaFinEquiv_mk_lt_mk_of_lt hgt _ _
      exact lt_asymm hyx hxy'
    · rcases hx_pair : finSigmaFinEquiv.symm x with ⟨ix, jx⟩
      rcases hy_pair : finSigmaFinEquiv.symm y with ⟨iy, jy⟩
      rw [hx_pair, hy_pair] at heq
      dsimp only at heq
      subst heq
      have hxeq : finSigmaFinEquiv ⟨ix, jx⟩ = x := by
        simpa [hx_pair] using finSigmaFinEquiv.apply_symm_apply x
      have hyeq : finSigmaFinEquiv ⟨ix, jy⟩ = y := by
        simpa [hy_pair] using finSigmaFinEquiv.apply_symm_apply y
      have hyx' : finSigmaFinEquiv ⟨ix, jy⟩ < finSigmaFinEquiv ⟨ix, jx⟩ := by
        rwa [hyeq, hxeq]
      have hjlt : jy < jx := (finSigmaFinEquiv_mk_lt_mk_same ix).mp hyx'
      have hbm := betaPerm_blockMono m hm hjlt
      rw [hyeq, hxeq, hβy, hβx] at hbm
      exact lt_asymm hij hbm
  have hx_le_z : (finSigmaFinEquiv.symm x).1 ≤ (finSigmaFinEquiv.symm z).1 := by
    by_contra hgt
    have hzx' : z < x := by
      rw [← finSigmaFinEquiv.apply_symm_apply z, ← finSigmaFinEquiv.apply_symm_apply x]
      exact finSigmaFinEquiv_mk_lt_mk_of_lt (not_le.mp hgt) _ _
    exact lt_asymm hxz hzx'
  have hkj : β.symm z < β.symm y :=
    (betaPerm_symm_lt_iff m hm hyz).mpr ⟨lt_of_lt_of_le hy_lt_x hx_le_z, hy_pos⟩
  rw [hβz, hβy] at hkj
  exact lt_asymm hjk hkj

/-- `betaPerm m hm` avoids `2143` (is vexillary). -/
theorem betaPerm_avoidsPattern_perm2143 {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (betaPerm m hm).AvoidsPattern PatternPerm.perm2143 :=
  avoidsPattern_perm2143_of_avoidsPattern_perm213 (betaPerm_avoidsPattern_perm213 m hm)

/-- The left inversion diagram `λ(β)` equals the transpose of the right inversion diagram
`μ(β)` (`[Lascoux--Schützenberger, Lemma 2.3]`). -/
theorem leftInversionDiagram_betaPerm_eq_transpose {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    leftInversionDiagram (betaPerm m hm) = (rightInversionDiagram (betaPerm m hm)).transpose :=
  (leftInversionDiagram_eq_transpose_rightInversionDiagram_iff (betaPerm m hm)).mpr
    (betaPerm_avoidsPattern_perm2143 m hm)

end VexillaryBeta

/-! ### Maximal chains in `BL(m)` (`thm:max_chains`) -/

section MaxChainsGeneral

/-- Order isomorphism between maximal chains (`Flag`) of two order-isomorphic posets. -/
def flagOrderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) :
    Flag α ≃o Flag β where
  toFun s := s.map e
  invFun s := s.map e.symm
  left_inv s := by
    ext x
    simp
  right_inv s := by
    ext x
    simp
  map_rel_iff' {s₁ s₂} := by
    change (s₁.map e : Set β) ⊆ (s₂.map e : Set β) ↔ (s₁ : Set α) ⊆ (s₂ : Set α)
    rw [Flag.coe_map, Flag.coe_map]
    exact Set.image_subset_image_iff e.injective

/-- Canonical bijection between maximal chains (`Flag`) in `BL(m)` and reduced decompositions of
`betaPerm m hm`. -/
noncomputable def flagBarcodeEquivIsReduced {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Flag (Barcode m hm) ≃
      {ω : List (Fin (∑ i, m i - 1)) //
        (permCoxeterSystem (∑ i, m i)).IsReduced ω ∧
          (permCoxeterSystem (∑ i, m i)).wordProd ω = betaPerm m hm} :=
  (flagOrderIso (barcodeOrderIsoPermIic m hm)).toEquiv.trans
    ((permCoxeterSystem (∑ i, m i)).flagIicRightWeakEquivIsReduced (w := betaPerm m hm))

noncomputable instance instFintypeFlagBarcode {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Fintype (Flag (Barcode m hm)) :=
  Fintype.ofEquiv _ (flagBarcodeEquivIsReduced m hm).symm

/-- The number of maximal chains in `BL(m)` equals the number of standard Young tableaux of shape
`leftInversionDiagram (betaPerm m hm)`. -/
theorem card_flag_barcode_eq_standardCount {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Fintype.card (Flag (Barcode m hm)) =
      standardCount (leftInversionDiagram (betaPerm m hm)) := by
  classical
  rw [Fintype.card_congr (flagBarcodeEquivIsReduced m hm)]
  exact card_reducedWords_eq_standardCount_of_avoids_perm2143
    (betaPerm_avoidsPattern_perm2143 m hm)

/-- **Theorem `\label{thm:max_chains}` (product form)**: the number of maximal chains in `BL(m)`
multiplied by the hook-length product of `λ = leftInversionDiagram (betaPerm m hm)` equals
`|λ|!`. -/
theorem card_flag_barcode_mul_prod_hookLength {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Fintype.card (Flag (Barcode m hm)) *
        ∏ c ∈ (leftInversionDiagram (betaPerm m hm)).cells,
          (leftInversionDiagram (betaPerm m hm)).hookLength c =
      (leftInversionDiagram (betaPerm m hm)).card.factorial := by
  classical
  rw [Fintype.card_congr (flagBarcodeEquivIsReduced m hm),
    card_reducedWords_mul_prod_hookLength_of_avoids_perm2143
      (betaPerm_avoidsPattern_perm2143 m hm),
    card_leftInversionDiagram]

/-- **Theorem `\label{thm:max_chains}` (exact integer quotient form)**: the number of maximal
chains in `BL(m)` equals `|λ|! / ∏_{(i, j) ∈ λ} h_{i, j}`. -/
theorem card_flag_barcode {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    Fintype.card (Flag (Barcode m hm)) =
      (leftInversionDiagram (betaPerm m hm)).card.factorial /
        ∏ c ∈ (leftInversionDiagram (betaPerm m hm)).cells,
          (leftInversionDiagram (betaPerm m hm)).hookLength c := by
  have hpos := YoungDiagram.prod_hookLength_pos (leftInversionDiagram (betaPerm m hm))
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (card_flag_barcode_mul_prod_hookLength m hm)

/-- **Theorem `\label{thm:max_chains}` (rational form)**: in `ℚ`, the number of maximal chains in
`BL(m)` equals `|λ|! / ∏_{(i, j) ∈ λ} h_{i, j}`. -/
theorem cast_card_flag_barcode {n : ℕ} (m : Fin n → ℕ) (hm : ∀ i, 0 < m i) :
    (Fintype.card (Flag (Barcode m hm)) : ℚ) =
      ((leftInversionDiagram (betaPerm m hm)).card.factorial : ℚ) /
        ∏ c ∈ (leftInversionDiagram (betaPerm m hm)).cells,
          ((leftInversionDiagram (betaPerm m hm)).hookLength c : ℚ) := by
  have hpos : (0 : ℚ) <
      ∏ c ∈ (leftInversionDiagram (betaPerm m hm)).cells,
        ((leftInversionDiagram (betaPerm m hm)).hookLength c : ℚ) := by
    exact_mod_cast YoungDiagram.prod_hookLength_pos (leftInversionDiagram (betaPerm m hm))
  rw [eq_div_iff hpos.ne']
  exact_mod_cast card_flag_barcode_mul_prod_hookLength m hm

end MaxChainsGeneral

/-! ### Uniform multiplicity specialization `BL(k^n)` -/

section UniformMultiplicities

/-- The uniform multiplicity vector `(k, …, k)` of length `n`. -/
def uniformMult (n k : ℕ) : Fin n → ℕ := fun _ ↦ k

/-- Positivity witness for `uniformMult n k` when `0 < k`. -/
theorem uniformMult_pos {n k : ℕ} (hk : 0 < k) : ∀ i : Fin n, 0 < uniformMult n k i :=
  fun _ ↦ hk

/-- Left inversion code of `(betaPerm (uniformMult n k) hk').symm` at `finSigmaFinEquiv ⟨i, j⟩`
equals `(k - 1) * i`. -/
theorem leftInvCode_betaPerm_symm_uniformMult {n k : ℕ}
    (hk' : ∀ i : Fin n, 0 < uniformMult n k i) (i : Fin n) (j : Fin (uniformMult n k i)) :
    leftInvCode (betaPerm (uniformMult n k) hk').symm (finSigmaFinEquiv ⟨i, j⟩) =
      (k - 1) * i.1 := by
  rw [leftInvCode_def]
  have hset :
      (Finset.univ.filter fun y : Fin (∑ a : Fin n, uniformMult n k a) ↦
        y < finSigmaFinEquiv ⟨i, j⟩ ∧
          (betaPerm (uniformMult n k) hk').symm (finSigmaFinEquiv ⟨i, j⟩) <
            (betaPerm (uniformMult n k) hk').symm y) =
      (Finset.Iio i ×ˢ (Finset.Ico 1 k)).attach.image
        fun p ↦ finSigmaFinEquiv ⟨p.1.1, ⟨p.1.2,
          (Finset.mem_Ico.mp (Finset.mem_product.mp p.2).2).2⟩⟩ := by
    ext y
    rcases hy : finSigmaFinEquiv.symm y with ⟨a, b⟩
    have hy' : y = finSigmaFinEquiv ⟨a, b⟩ := by
      simpa [hy] using (finSigmaFinEquiv.apply_symm_apply y).symm
    subst hy'
    have hb_lt : b.1 < k := b.2
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image,
      Finset.mem_attach, Finset.mem_product, Finset.mem_Iio, Finset.mem_Ico,
      Subtype.exists, Prod.exists]
    constructor
    · intro ⟨hlt, hβ⟩
      have hlt' := (betaPerm_symm_lt_iff (uniformMult n k) hk' hlt).mp hβ
      simp only [finSigmaFinEquiv.symm_apply_apply, val_snd_finSigmaFinEquiv_symm] at hlt'
      exact ⟨a, b.1, ⟨hlt'.1, ⟨Nat.succ_le_of_lt hlt'.2, hb_lt⟩⟩, rfl⟩
    · rintro ⟨a', b', ⟨ha', ⟨hb1, _⟩⟩, heq⟩
      have hab : (⟨a', ⟨b', _⟩⟩ : Σ x : Fin n, Fin (uniformMult n k x)) = ⟨a, b⟩ :=
        finSigmaFinEquiv.injective heq
      have ha_eq : a' = a := congrArg Sigma.fst hab
      subst ha_eq
      have hb_eq : b' = b.1 := congrArg Fin.val (eq_of_heq (Sigma.mk.inj_iff.mp hab).2)
      subst hb_eq
      refine ⟨finSigmaFinEquiv_mk_lt_mk_of_lt ha' _ _, ?_⟩
      rw [betaPerm_symm_lt_iff (uniformMult n k) hk' (finSigmaFinEquiv_mk_lt_mk_of_lt ha' _ _)]
      simp only [finSigmaFinEquiv.symm_apply_apply, val_snd_finSigmaFinEquiv_symm]
      exact ⟨ha', by omega⟩
  rw [hset, Finset.card_image_of_injective]
  · rw [Finset.card_attach, Finset.card_product, Fin.card_Iio, Nat.card_Ico, mul_comm]
  · intro p₁ p₂ hp
    have h1 := finSigmaFinEquiv.injective hp
    have hf : p₁.1.1 = p₂.1.1 := congrArg Sigma.fst h1
    rcases p₁ with ⟨⟨a₁, b₁⟩, hp₁⟩; rcases p₂ with ⟨⟨a₂, b₂⟩, hp₂⟩
    dsimp only at hf; subst hf
    have hs : (⟨b₁, _⟩ : Fin (uniformMult n k a₁)) = ⟨b₂, _⟩ :=
      eq_of_heq (Sigma.mk.inj_iff.mp h1).2
    exact Subtype.ext (Prod.ext rfl (congrArg Fin.val hs))

/-- Row-length function `r ↦ k * (n - 1 - r / (k - 1))` for `staircaseRectDiagram n k`. -/
def staircaseRowLen (n k : ℕ) (r : Fin ((n - 1) * (k - 1))) : ℕ :=
  k * (n - 1 - r.1 / (k - 1))

/-- Antitonicity of `staircaseRowLen n k`. -/
theorem staircaseRowLen_antitone (n k : ℕ) : Antitone (staircaseRowLen n k) := by
  intro r₁ r₂ hr
  unfold staircaseRowLen
  exact Nat.mul_le_mul_left k (Nat.sub_le_sub_left (Nat.div_le_div_right hr) _)

/-- The staircase-rectangle Young diagram `((k(n-1))^{k-1}, (k(n-2))^{k-1}, ..., k^{k-1})`
having `(n - 1)(k - 1)` rows where block `i` of `k - 1` rows has length `k(n - 1 - i)`. -/
def staircaseRectDiagram (n k : ℕ) : YoungDiagram :=
  YoungDiagram.ofRowLensFin (staircaseRowLen n k) (staircaseRowLen_antitone n k)

/-- Row length of `staircaseRectDiagram n k` at row `r`. -/
theorem rowLen_staircaseRectDiagram (n k r : ℕ) :
    (staircaseRectDiagram n k).rowLen r =
      if r < (n - 1) * (k - 1) then k * (n - 1 - r / (k - 1)) else 0 := by
  split_ifs with hr
  · exact YoungDiagram.rowLen_ofRowLensFin (staircaseRowLen n k)
      (staircaseRowLen_antitone n k) ⟨r, hr⟩
  · exact YoungDiagram.rowLen_ofRowLensFin_eq_zero_of_le (staircaseRowLen n k)
      (staircaseRowLen_antitone n k) (not_lt.mp hr)

/-- Column length of `staircaseRectDiagram n k` at column `c`. -/
theorem colLen_staircaseRectDiagram (n k c : ℕ) :
    (staircaseRectDiagram n k).colLen c =
      if k = 0 then 0 else (k - 1) * (n - 1 - c / k) := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [↓reduceIte]
    by_contra hpos
    have hmem : (0, c) ∈ staircaseRectDiagram n 0 :=
      YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hpos)
    have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
    rw [rowLen_staircaseRectDiagram] at hlt
    split_ifs at hlt <;> omega
  · rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
    · have hk_eq : k = 1 := by omega
      subst hk_eq
      simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.sub_self, zero_mul]
      by_contra hpos
      have hmem : (0, c) ∈ staircaseRectDiagram n 1 :=
        YoungDiagram.mem_iff_lt_colLen.mpr (Nat.pos_of_ne_zero hpos)
      have hlt := YoungDiagram.mem_iff_lt_rowLen.mp hmem
      rw [rowLen_staircaseRectDiagram] at hlt
      split_ifs at hlt <;> omega
    · have htarget :
          ∀ r : ℕ, c < (staircaseRectDiagram n k).rowLen r ↔
            r < (k - 1) * (n - 1 - c / k) := by
        intro r
        rw [rowLen_staircaseRectDiagram]
        split_ifs with hr
        · constructor
          · intro hc
            have hc' : c < (n - 1 - r / (k - 1)) * k := mul_comm k _ ▸ hc
            have hdiv : c / k < n - 1 - r / (k - 1) := (Nat.div_lt_iff_lt_mul hk).mpr hc'
            rw [Nat.lt_sub_iff_add_lt] at hdiv
            have hlt_step : r < (k - 1) * (r / (k - 1) + 1) := Nat.lt_mul_div_succ r hk1
            have hrdiv : r / (k - 1) + 1 ≤ n - 1 - c / k :=
              (Nat.le_sub_iff_add_le (le_trans (Nat.le_add_right _ _) (le_of_lt hdiv))).mpr
                (by rw [add_comm (r / (k - 1) + 1)]; exact Nat.succ_le_of_lt hdiv)
            exact lt_of_lt_of_le hlt_step (Nat.mul_le_mul_left _ hrdiv)
          · intro hrlt
            have hrlt' : r < (n - 1 - c / k) * (k - 1) := mul_comm (k - 1) _ ▸ hrlt
            have hrdiv : r / (k - 1) < n - 1 - c / k := (Nat.div_lt_iff_lt_mul hk1).mpr hrlt'
            rw [Nat.lt_sub_iff_add_lt] at hrdiv
            have hlt_step : c < k * (c / k + 1) := Nat.lt_mul_div_succ c hk
            have hdiv : c / k + 1 ≤ n - 1 - r / (k - 1) :=
              (Nat.le_sub_iff_add_le (le_trans (Nat.le_add_right _ _) (le_of_lt hrdiv))).mpr
                (by rw [add_comm (c / k + 1)]; exact Nat.succ_le_of_lt hrdiv)
            exact lt_of_lt_of_le hlt_step (Nat.mul_le_mul_left _ hdiv)
        · constructor
          · intro hc; omega
          · intro hrlt
            exfalso
            have hle : (k - 1) * (n - 1 - c / k) ≤ (n - 1) * (k - 1) := by
              rw [mul_comm]; exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
            omega
      simp only [hk.ne', ↓reduceIte]
      refine le_antisymm ?_ ?_
      · by_contra hgt
        have hlt : (k - 1) * (n - 1 - c / k) < (staircaseRectDiagram n k).colLen c :=
          not_le.mp hgt
        have hmem : ((k - 1) * (n - 1 - c / k), c) ∈ staircaseRectDiagram n k :=
          YoungDiagram.mem_iff_lt_colLen.mpr hlt
        exact (lt_irrefl _) ((htarget _).mp (YoungDiagram.mem_iff_lt_rowLen.mp hmem))
      · rcases Nat.eq_zero_or_pos ((k - 1) * (n - 1 - c / k)) with hz | hpos
        · exact hz ▸ Nat.zero_le _
        · have hmem : ((k - 1) * (n - 1 - c / k) - 1, c) ∈ staircaseRectDiagram n k :=
            YoungDiagram.mem_iff_lt_rowLen.mpr ((htarget _).mpr (by omega))
          have hlt := YoungDiagram.mem_iff_lt_colLen.mp hmem
          omega

private lemma leftInversionDiagram_betaPerm_symm_uniformMult {n k : ℕ}
    (hk' : ∀ i : Fin n, 0 < uniformMult n k i) :
    leftInversionDiagram (betaPerm (uniformMult n k) hk').symm =
      (staircaseRectDiagram n k).transpose := by
  ext ⟨r, c⟩
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells, YoungDiagram.mem_transpose,
    YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_rowLen,
    leftInversionDiagram_def, colLen_sortedDiagram, rowLen_staircaseRectDiagram]
  simp only [Prod.fst_swap, Prod.snd_swap]
  have hcard :
      (Finset.univ.filter fun v : Fin (∑ a : Fin n, uniformMult n k a) ↦
        c < leftInvCode (betaPerm (uniformMult n k) hk').symm v).card =
      if c < (n - 1) * (k - 1) then k * (n - 1 - c / (k - 1)) else 0 := by
    rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
    · simp only [hk1, mul_zero, Nat.not_lt_zero, ↓reduceIte, Finset.card_eq_zero,
        Finset.filter_eq_empty_iff]
      intro v _
      rcases hv : finSigmaFinEquiv.symm v with ⟨i, j⟩
      have hv' : v = finSigmaFinEquiv ⟨i, j⟩ := by
        simpa [hv] using (finSigmaFinEquiv.apply_symm_apply v).symm
      subst hv'
      rw [leftInvCode_betaPerm_symm_uniformMult, hk1]
      simp
    · split_ifs with hc
      · have hset :
            (Finset.univ.filter fun v : Fin (∑ a : Fin n, uniformMult n k a) ↦
              c < leftInvCode (betaPerm (uniformMult n k) hk').symm v) =
            ((Finset.univ.filter fun i : Fin n ↦ c / (k - 1) < i.1) ×ˢ
              (Finset.univ : Finset (Fin k))).image
              fun p : Fin n × Fin k ↦ finSigmaFinEquiv ⟨p.1, ⟨p.2.1, p.2.2⟩⟩ := by
          ext v
          rcases hv : finSigmaFinEquiv.symm v with ⟨i, j⟩
          have hv' : v = finSigmaFinEquiv ⟨i, j⟩ := by
            simpa [hv] using (finSigmaFinEquiv.apply_symm_apply v).symm
          subst hv'
          have hj_lt : j.1 < k := j.2
          simp only [Finset.mem_filter, Finset.mem_univ, true_and,
            leftInvCode_betaPerm_symm_uniformMult, Finset.mem_image, Finset.mem_product,
            and_true, Prod.exists]
          constructor
          · intro hlt
            have hlt' : c < i.1 * (k - 1) := mul_comm (k - 1) _ ▸ hlt
            exact ⟨i, ⟨j.1, hj_lt⟩, (Nat.div_lt_iff_lt_mul hk1).mpr hlt', by ext; simp⟩
          · rintro ⟨a, b, ha, heq⟩
            have hab : (⟨a, ⟨b.1, b.2⟩⟩ : Σ x : Fin n, Fin (uniformMult n k x)) = ⟨i, j⟩ :=
              finSigmaFinEquiv.injective heq
            have ha_eq : a = i := congrArg Sigma.fst hab
            subst ha_eq
            have hlt_step : c < (k - 1) * (c / (k - 1) + 1) := Nat.lt_mul_div_succ c hk1
            exact lt_of_lt_of_le hlt_step (Nat.mul_le_mul_left _ ha)
        rw [hset, Finset.card_image_of_injective]
        · rw [Finset.card_product, Finset.card_univ, Fintype.card_fin, mul_comm]
          congr 1
          have hdiv : c / (k - 1) < n - 1 := (Nat.div_lt_iff_lt_mul hk1).mpr hc
          have hbij_i :
              (Finset.univ.filter fun i : Fin n ↦ c / (k - 1) < i.1).card =
              (Finset.range (n - 1 - c / (k - 1))).card := by
            refine Finset.card_bij (fun i _ ↦ i.1 - (c / (k - 1) + 1)) ?_ ?_ ?_
            · intro i hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi
              have hin : i.1 < n := i.2
              simp only [Finset.mem_range]; omega
            · intro a ha b hb hab
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ha hb
              ext; omega
            · intro u hu
              simp only [Finset.mem_range] at hu
              refine ⟨⟨u + (c / (k - 1) + 1), by omega⟩, ?_, by dsimp only; omega⟩
              simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
          rw [hbij_i, Finset.card_range]
        · intro p₁ p₂ hp
          have h1 := finSigmaFinEquiv.injective hp
          have hf : p₁.1 = p₂.1 := congrArg Sigma.fst h1
          rcases p₁ with ⟨a₁, b₁⟩; rcases p₂ with ⟨a₂, b₂⟩
          dsimp only at hf; subst hf
          have hs : (⟨b₁.1, b₁.2⟩ : Fin (uniformMult n k a₁)) = ⟨b₂.1, b₂.2⟩ :=
            eq_of_heq (Sigma.mk.inj_iff.mp h1).2
          exact Prod.ext rfl (Fin.ext (congrArg Fin.val hs))
      · rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro v _
        rcases hv : finSigmaFinEquiv.symm v with ⟨i, j⟩
        have hv' : v = finSigmaFinEquiv ⟨i, j⟩ := by
          simpa [hv] using (finSigmaFinEquiv.apply_symm_apply v).symm
        subst hv'
        rw [leftInvCode_betaPerm_symm_uniformMult]
        have hi : i.1 + 1 ≤ n := i.2
        have hle : (k - 1) * i.1 ≤ (n - 1) * (k - 1) := by
          rw [mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
        omega
  rw [hcard]

/-- **Diagram identification**: `leftInversionDiagram (betaPerm (uniformMult n k) hk')` equals
`staircaseRectDiagram n k`. -/
theorem leftInversionDiagram_betaPerm_uniformMult {n k : ℕ}
    (hk' : ∀ i : Fin n, 0 < uniformMult n k i) :
    leftInversionDiagram (betaPerm (uniformMult n k) hk') = staircaseRectDiagram n k := by
  have hrig :
      rightInversionDiagram (betaPerm (uniformMult n k) hk') =
      leftInversionDiagram (betaPerm (uniformMult n k) hk').symm := by
    ext ⟨r, c⟩
    rw [YoungDiagram.mem_cells, YoungDiagram.mem_cells,
      YoungDiagram.mem_iff_lt_colLen, YoungDiagram.mem_iff_lt_colLen,
      rightInversionDiagram_def, leftInversionDiagram_def,
      colLen_sortedDiagram, colLen_sortedDiagram]
    have hbij :
        (Finset.univ.filter fun v ↦
          c < Equiv.Perm.lehmerCode (betaPerm (uniformMult n k) hk') v).card =
        (Finset.univ.filter fun v ↦
          c < leftInvCode (betaPerm (uniformMult n k) hk').symm v).card := by
      refine Finset.card_bij (fun v _ ↦ (betaPerm (uniformMult n k) hk') v) ?_ ?_ ?_
      · intro v hv
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv ⊢
        change c < leftInvCode (betaPerm (uniformMult n k) hk')⁻¹
          ((betaPerm (uniformMult n k) hk') v)
        rw [leftInvCode_inv]
        simpa using hv
      · intro a _ b _ hab
        exact (betaPerm (uniformMult n k) hk').injective hab
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hu ⊢
        change c < leftInvCode (betaPerm (uniformMult n k) hk')⁻¹ u at hu
        rw [leftInvCode_inv] at hu
        exact ⟨(betaPerm (uniformMult n k) hk').symm u, hu, by simp⟩
    rw [hbij]
  rw [leftInversionDiagram_betaPerm_eq_transpose, hrig,
    leftInversionDiagram_betaPerm_symm_uniformMult hk', YoungDiagram.transpose_transpose]

/-- Total number of cells `|λ| = k(k - 1) \binom{n}{2}` of `staircaseRectDiagram n k`. -/
theorem card_staircaseRectDiagram (n k : ℕ) :
    (staircaseRectDiagram n k).card = k * (k - 1) * n.choose 2 := by
  rw [staircaseRectDiagram, YoungDiagram.card_ofRowLensFin]
  unfold staircaseRowLen
  rw [← Finset.mul_sum]
  have hsum :
      (∑ r : Fin ((n - 1) * (k - 1)), (n - 1 - r.1 / (k - 1))) =
      (k - 1) * n.choose 2 := by
    rcases Nat.eq_zero_or_pos (k - 1) with hk1 | hk1
    · simp [hk1]
    · let e : Fin ((n - 1) * (k - 1)) ≃ Fin (n - 1) × Fin (k - 1) :=
        { toFun := fun r ↦
            (⟨r.1 / (k - 1), (Nat.div_lt_iff_lt_mul hk1).mpr r.2⟩,
             ⟨r.1 % (k - 1), Nat.mod_lt r.1 hk1⟩)
          invFun := fun p ↦ ⟨(k - 1) * p.1.1 + p.2.1, by
            have h1 : p.1.1 + 1 ≤ n - 1 := p.1.2
            calc (k - 1) * p.1.1 + p.2.1 < (k - 1) * p.1.1 + (k - 1) :=
                  Nat.add_lt_add_left p.2.2 _
              _ = (p.1.1 + 1) * (k - 1) := by ring
              _ ≤ (n - 1) * (k - 1) := Nat.mul_le_mul_right _ h1⟩
          left_inv := fun r ↦ by
            ext; dsimp only; exact Nat.div_add_mod r.1 (k - 1)
          right_inv := fun p ↦ by
            ext
            · dsimp only; rw [Nat.mul_add_div hk1, Nat.div_eq_of_lt p.2.2, add_zero]
            · dsimp only; rw [Nat.mul_add_mod, Nat.mod_eq_of_lt p.2.2] }
      have hbij :
          (∑ r : Fin ((n - 1) * (k - 1)), (n - 1 - r.1 / (k - 1))) =
          ∑ p : Fin (n - 1) × Fin (k - 1), (n - 1 - p.1.1) :=
        Fintype.sum_equiv e _ _ fun _ ↦ rfl
      rw [hbij, Fintype.sum_prod_type, Finset.sum_comm]
      dsimp only
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
      congr 1
      clear hbij e
      have htri : 2 * ∑ i : Fin (n - 1), (n - 1 - i.1) = n * (n - 1) := by
        induction n with
        | zero => simp
        | succ m ih =>
          cases m with
          | zero => simp
          | succ m =>
            have hsub1 : m + 1 + 1 - 1 = m + 1 := rfl
            have hsub2 : m + 1 - 1 = m := rfl
            simp only [hsub1, hsub2, Fin.sum_univ_eq_sum_range] at ih ⊢
            rw [Finset.sum_range_succ']
            simp only [tsub_zero, Nat.succ_sub_succ_eq_sub]
            linarith [show (m + 1 + 1) * (m + 1) = (m + 1) * m + 2 * (m + 1) by ring]
      rw [Nat.choose_two_right]
      omega
  rw [hsum]
  ring

/-! ### Rectangular decomposition and hook-length product of `staircaseRectDiagram n k` -/

/-- Index type for cells of `staircaseRectDiagram n k` decomposed into `(k - 1) × k` rectangles
at positions `(i, j)` with `i + j < n - 1`. -/
abbrev RectIdx (n k : ℕ) :=
  {q : (Fin (n - 1) × Fin (n - 1)) × (Fin (k - 1) × Fin k) // q.1.1.1 + q.1.2.1 < n - 1}

/-- Coordinates `(i(k - 1) + a, j k + b)` of a rectangle cell in `staircaseRectDiagram n k`. -/
def rectCell (k : ℕ) {n : ℕ} (q : RectIdx n k) : ℕ × ℕ :=
  ((k - 1) * q.1.1.1.1 + q.1.2.1.1, k * q.1.1.2.1 + q.1.2.2.1)

private lemma rectCell_mem_staircaseRectDiagram {n k : ℕ} (q : RectIdx n k) :
    rectCell k q ∈ (staircaseRectDiagram n k).cells := by
  rw [YoungDiagram.mem_cells, YoungDiagram.mem_iff_lt_rowLen, rowLen_staircaseRectDiagram]
  have hk1 : 0 < k - 1 := pos_of_gt q.1.2.1.2
  have hk : 0 < k := pos_of_gt q.1.2.2.2
  have hr_lt : (k - 1) * q.1.1.1.1 + q.1.2.1.1 < (n - 1) * (k - 1) := by
    have h1 : q.1.1.1.1 + 1 ≤ n - 1 := q.1.1.1.2
    calc (k - 1) * q.1.1.1.1 + q.1.2.1.1 < (k - 1) * q.1.1.1.1 + (k - 1) :=
          Nat.add_lt_add_left q.1.2.1.2 _
      _ = (q.1.1.1.1 + 1) * (k - 1) := by ring
      _ ≤ (n - 1) * (k - 1) := Nat.mul_le_mul_right _ h1
  dsimp only [rectCell]
  simp only [hr_lt, ↓reduceIte]
  rw [Nat.mul_add_div hk1, Nat.div_eq_of_lt q.1.2.1.2, add_zero]
  have hij : q.1.1.2.1 + 1 ≤ n - 1 - q.1.1.1.1 := by have := q.2; omega
  calc k * q.1.1.2.1 + q.1.2.2.1 < k * q.1.1.2.1 + k :=
        Nat.add_lt_add_left q.1.2.2.2 _
    _ = k * (q.1.1.2.1 + 1) := by ring
    _ ≤ k * (n - 1 - q.1.1.1.1) := Nat.mul_le_mul_left _ hij

private def staircaseRectCellEquiv (n k : ℕ) :
    RectIdx n k ≃ (staircaseRectDiagram n k).cells where
  toFun q := ⟨rectCell k q, rectCell_mem_staircaseRectDiagram q⟩
  invFun c :=
    have hc : c.1.2 < (staircaseRectDiagram n k).rowLen c.1.1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells (c := c.1)).mp c.2)
    have hr_lt : c.1.1 < (n - 1) * (k - 1) := by
      by_contra hnot
      rw [rowLen_staircaseRectDiagram] at hc
      split_ifs at hc; omega
    have hk1 : 0 < k - 1 := by
      by_contra hnot
      have hk1_eq : k - 1 = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hk1_eq, mul_zero] at hr_lt
      omega
    have hk : 0 < k := by omega
    have hrow : c.1.2 < k * (n - 1 - c.1.1 / (k - 1)) := by
      rw [rowLen_staircaseRectDiagram] at hc
      simpa only [hr_lt, ↓reduceIte] using hc
    have hdiv_sum : c.1.1 / (k - 1) + c.1.2 / k < n - 1 := by
      have hrow' : c.1.2 < (n - 1 - c.1.1 / (k - 1)) * k := mul_comm k _ ▸ hrow
      have hcdiv : c.1.2 / k < n - 1 - c.1.1 / (k - 1) := (Nat.div_lt_iff_lt_mul hk).mpr hrow'
      rw [Nat.lt_sub_iff_add_lt] at hcdiv
      omega
    have hc_lt : c.1.2 / k < n - 1 := lt_of_le_of_lt (Nat.le_add_left _ _) hdiv_sum
    ⟨((⟨c.1.1 / (k - 1), (Nat.div_lt_iff_lt_mul hk1).mpr hr_lt⟩,
       ⟨c.1.2 / k, hc_lt⟩),
      (⟨c.1.1 % (k - 1), Nat.mod_lt c.1.1 hk1⟩,
       ⟨c.1.2 % k, Nat.mod_lt c.1.2 hk⟩)), hdiv_sum⟩
  left_inv q := by
    have hk1 : 0 < k - 1 := pos_of_gt q.1.2.1.2
    have hk : 0 < k := pos_of_gt q.1.2.2.2
    ext <;> dsimp [rectCell]
    · rw [Nat.mul_add_div hk1, Nat.div_eq_of_lt q.1.2.1.2, add_zero]
    · rw [Nat.mul_add_div hk, Nat.div_eq_of_lt q.1.2.2.2, add_zero]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.1.2.1.2]
    · rw [Nat.mul_add_mod, Nat.mod_eq_of_lt q.1.2.2.2]
  right_inv c := by
    have hc : c.1.2 < (staircaseRectDiagram n k).rowLen c.1.1 :=
      YoungDiagram.mem_iff_lt_rowLen.mp ((YoungDiagram.mem_cells (c := c.1)).mp c.2)
    have hr_lt : c.1.1 < (n - 1) * (k - 1) := by
      by_contra hnot
      rw [rowLen_staircaseRectDiagram] at hc
      split_ifs at hc; omega
    have hk1 : 0 < k - 1 := by
      by_contra hnot
      have hk1_eq : k - 1 = 0 := Nat.eq_zero_of_not_pos hnot
      rw [hk1_eq, mul_zero] at hr_lt
      omega
    have hk : 0 < k := by omega
    ext <;> dsimp [rectCell]
    · exact Nat.div_add_mod c.1.1 (k - 1)
    · exact Nat.div_add_mod c.1.2 k

/-- Exact hook length of every cell `(i(k - 1) + a, j k + b)` in `staircaseRectDiagram n k`. -/
theorem hookLength_staircaseRectDiagram {n k : ℕ} (q : RectIdx n k) :
    (staircaseRectDiagram n k).hookLength (rectCell k q) =
      (2 * k - 1) * (n - 2 - (q.1.1.1.1 + q.1.1.2.1)) +
        ((k - 1 - q.1.2.1.1) + (k - q.1.2.2.1) - 1) := by
  have hk1 : 0 < k - 1 := pos_of_gt q.1.2.1.2
  have hk : 0 < k := pos_of_gt q.1.2.2.2
  rw [YoungDiagram.hookLength_def, YoungDiagram.armLength_def, YoungDiagram.legLength_def,
    rowLen_staircaseRectDiagram, colLen_staircaseRectDiagram]
  simp only [hk.ne', ↓reduceIte]
  have hr_lt : (k - 1) * q.1.1.1.1 + q.1.2.1.1 < (n - 1) * (k - 1) := by
    have h1 : q.1.1.1.1 + 1 ≤ n - 1 := q.1.1.1.2
    calc (k - 1) * q.1.1.1.1 + q.1.2.1.1 < (k - 1) * q.1.1.1.1 + (k - 1) :=
          Nat.add_lt_add_left q.1.2.1.2 _
      _ = (q.1.1.1.1 + 1) * (k - 1) := by ring
      _ ≤ (n - 1) * (k - 1) := Nat.mul_le_mul_right _ h1
  dsimp only [rectCell]
  simp only [hr_lt, ↓reduceIte]
  rw [Nat.mul_add_div hk1, Nat.div_eq_of_lt q.1.2.1.2, add_zero,
    Nat.mul_add_div hk, Nat.div_eq_of_lt q.1.2.2.2, add_zero]
  have hij : q.1.1.1.1 + q.1.1.2.1 < n - 1 := q.2
  have ha : q.1.2.1.1 < k - 1 := q.1.2.1.2
  have hb : q.1.2.2.1 < k := q.1.2.2.2
  have harm_le : k * q.1.1.2.1 + q.1.2.2.1 + 1 ≤ k * (n - 1 - q.1.1.1.1) := by
    have h1 : q.1.1.2.1 + 1 ≤ n - 1 - q.1.1.1.1 := by omega
    calc k * q.1.1.2.1 + q.1.2.2.1 + 1 ≤ k * q.1.1.2.1 + k := by omega
      _ = k * (q.1.1.2.1 + 1) := by ring
      _ ≤ k * (n - 1 - q.1.1.1.1) := Nat.mul_le_mul_left _ h1
  have hleg_le : (k - 1) * q.1.1.1.1 + q.1.2.1.1 + 1 ≤ (k - 1) * (n - 1 - q.1.1.2.1) := by
    have h1 : q.1.1.1.1 + 1 ≤ n - 1 - q.1.1.2.1 := by omega
    calc (k - 1) * q.1.1.1.1 + q.1.2.1.1 + 1 ≤ (k - 1) * q.1.1.1.1 + (k - 1) := by omega
      _ = (k - 1) * (q.1.1.1.1 + 1) := by ring
      _ ≤ (k - 1) * (n - 1 - q.1.1.2.1) := Nat.mul_le_mul_left _ h1
  zify [show 1 ≤ n by omega, show 2 ≤ n by omega,
    show q.1.1.1.1 ≤ n - 1 by omega, show q.1.1.2.1 ≤ n - 1 by omega,
    show q.1.1.1.1 + q.1.1.2.1 ≤ n - 2 by omega, show 1 ≤ k by omega,
    show 1 ≤ 2 * k by omega, show q.1.2.1.1 ≤ k - 1 by omega,
    show q.1.2.2.1 ≤ k by omega,
    show 1 ≤ (k - 1 - q.1.2.1.1) + (k - q.1.2.2.1) by omega,
    show 1 ≤ k * (n - 1 - q.1.1.1.1) - (k * q.1.1.2.1 + q.1.2.2.1) by omega,
    show k * q.1.1.2.1 + q.1.2.2.1 ≤ k * (n - 1 - q.1.1.1.1) by omega,
    show 1 ≤ (k - 1) * (n - 1 - q.1.1.2.1) - ((k - 1) * q.1.1.1.1 + q.1.2.1.1) by omega,
    show (k - 1) * q.1.1.1.1 + q.1.2.1.1 ≤ (k - 1) * (n - 1 - q.1.1.2.1) by omega]
  ring

private lemma card_rectDiagonal (k j : ℕ) (hj1 : 1 ≤ j) (hj2 : j ≤ 2 * k - 2) :
    ((Finset.univ : Finset (Fin (k - 1) × Fin k)).filter
      fun ab ↦ (k - 1 - ab.1.1) + (k - ab.2.1) - 1 = j).card = min j (2 * k - 1 - j) := by
  have hk : 2 ≤ k := by omega
  have hbij :
      ((Finset.univ : Finset (Fin (k - 1) × Fin k)).filter
        fun ab ↦ (k - 1 - ab.1.1) + (k - ab.2.1) - 1 = j).card =
      (Finset.Icc (if j ≤ k then 0 else j - k) (min (j - 1) (k - 2))).card := by
    refine Finset.card_bij (fun ab _ ↦ k - 2 - ab.1.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_Icc]
      have ha : a.1 < k - 1 := a.2
      have hb : b.1 < k := b.2
      split_ifs <;> omega
    · intro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab₁ hab₂
      have ha₁ : a₁.1 < k - 1 := a₁.2
      have ha₂ : a₂.1 < k - 1 := a₂.2
      have hb₁ : b₁.1 < k := b₁.2
      have hb₂ : b₂.1 < k := b₂.2
      ext <;> dsimp only at * <;> omega
    · intro u hu
      simp only [Finset.mem_Icc] at hu
      have hu1 : u ≤ j - 1 := le_trans hu.2 (Nat.min_le_left _ _)
      have hu2 : u ≤ k - 2 := le_trans hu.2 (Nat.min_le_right _ _)
      have hb_lt : k - (j - u) < k := by split_ifs at hu <;> omega
      refine ⟨(⟨k - 2 - u, by omega⟩, ⟨k - (j - u), hb_lt⟩), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have h1 : k - 1 - (k - 2 - u) = u + 1 := by omega
        have h2 : k - (k - (j - u)) = j - u := by split_ifs at hu <;> omega
        rw [h1, h2]; omega
      · dsimp only; omega
  rw [hbij, Nat.card_Icc]
  split_ifs <;> omega

private lemma card_antiDiagPairs (n i : ℕ) (hi1 : 1 ≤ i) (hi2 : i ≤ n - 1) :
    ((Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
      fun ij ↦ ij.1.1 + ij.2.1 = i - 1).card = i := by
  have hbij :
      ((Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
        fun ij ↦ ij.1.1 + ij.2.1 = i - 1).card =
      (Finset.range i).card := by
    refine Finset.card_bij (fun ij _ ↦ ij.1.1) ?_ ?_ ?_
    · intro ⟨a, b⟩ hab
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab
      simp only [Finset.mem_range]; omega
    · intro ⟨a₁, b₁⟩ hab₁ ⟨a₂, b₂⟩ hab₂ heq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hab₁ hab₂
      ext <;> dsimp only at * <;> omega
    · intro u hu
      simp only [Finset.mem_range] at hu
      refine ⟨(⟨u, by omega⟩, ⟨i - 1 - u, by omega⟩), ?_, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      omega
  rw [hbij, Finset.card_range]

/-- **Hook-length product of `staircaseRectDiagram n k`**: equals
`∏_{i=1}^{n-1} (∏_{j=1}^{2k-2} ((2k - 1)(n - i - 1) + j)^{min(j, 2k - 1 - j)})^i`. -/
theorem prod_hookLength_staircaseRectDiagram (n k : ℕ) :
    ∏ c ∈ (staircaseRectDiagram n k).cells, (staircaseRectDiagram n k).hookLength c =
      ∏ i ∈ Finset.Icc 1 (n - 1),
        (∏ j ∈ Finset.Icc 1 (2 * k - 2),
          ((2 * k - 1) * (n - i - 1) + j) ^ min j (2 * k - 1 - j)) ^ i := by
  have hconv :
      (∏ c ∈ (staircaseRectDiagram n k).cells, (staircaseRectDiagram n k).hookLength c) =
      ∏ c : (staircaseRectDiagram n k).cells, (staircaseRectDiagram n k).hookLength c.1 :=
    (Finset.prod_coe_sort (staircaseRectDiagram n k).cells
      (fun c ↦ (staircaseRectDiagram n k).hookLength c)).symm
  rw [hconv, ← Equiv.prod_comp (staircaseRectCellEquiv n k)]
  simp only [staircaseRectCellEquiv, Equiv.coe_fn_mk, hookLength_staircaseRectDiagram]
  rw [← Finset.prod_subtype
    (Finset.univ.filter fun q : (Fin (n - 1) × Fin (n - 1)) × (Fin (k - 1) × Fin k) ↦
      q.1.1.1 + q.1.2.1 < n - 1)
    (fun _ ↦ by simp)
    (fun q ↦ (2 * k - 1) * (n - 2 - (q.1.1.1 + q.1.2.1)) +
      ((k - 1 - q.2.1.1) + (k - q.2.2.1) - 1))]
  rw [← Finset.prod_fiberwise_of_maps_to
    (g := fun q : (Fin (n - 1) × Fin (n - 1)) × (Fin (k - 1) × Fin k) ↦ q.1.1.1 + q.1.2.1 + 1)
    (t := Finset.Icc 1 (n - 1))
    (fun q hq ↦ by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq
      simp only [Finset.mem_Icc]; omega)]
  refine Finset.prod_congr rfl fun i hi ↦ ?_
  simp only [Finset.mem_Icc] at hi
  have hfiber :
      ((Finset.univ.filter fun q : (Fin (n - 1) × Fin (n - 1)) × (Fin (k - 1) × Fin k) ↦
        q.1.1.1 + q.1.2.1 < n - 1).filter
        fun q ↦ q.1.1.1 + q.1.2.1 + 1 = i) =
      ((Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
        fun ij ↦ ij.1.1 + ij.2.1 = i - 1) ×ˢ
        (Finset.univ : Finset (Fin (k - 1) × Fin k)) := by
    ext ⟨ij, ab⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product, and_true]
    omega
  rw [hfiber, Finset.prod_product]
  have hinner :
      ∀ ij ∈ (Finset.univ : Finset (Fin (n - 1) × Fin (n - 1))).filter
        (fun ij ↦ ij.1.1 + ij.2.1 = i - 1),
      ∏ ab : Fin (k - 1) × Fin k,
        ((2 * k - 1) * (n - 2 - (ij.1.1 + ij.2.1)) +
          ((k - 1 - ab.1.1) + (k - ab.2.1) - 1)) =
      ∏ j ∈ Finset.Icc 1 (2 * k - 2),
        ((2 * k - 1) * (n - i - 1) + j) ^ min j (2 * k - 1 - j) := by
    intro ij hij
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hij
    have hsub : n - 2 - (ij.1.1 + ij.2.1) = n - i - 1 := by omega
    simp_rw [hsub]
    rw [← Finset.prod_fiberwise_of_maps_to
      (g := fun ab : Fin (k - 1) × Fin k ↦ (k - 1 - ab.1.1) + (k - ab.2.1) - 1)
      (t := Finset.Icc 1 (2 * k - 2))
      (fun ab _ ↦ by
        have ha : ab.1.1 < k - 1 := ab.1.2
        have hb : ab.2.1 < k := ab.2.2
        simp only [Finset.mem_Icc]; omega)]
    refine Finset.prod_congr rfl fun j hj ↦ ?_
    simp only [Finset.mem_Icc] at hj
    have hconst :
        (∏ ab ∈ (Finset.univ : Finset (Fin (k - 1) × Fin k)).filter
          (fun ab ↦ (k - 1 - ab.1.1) + (k - ab.2.1) - 1 = j),
          ((2 * k - 1) * (n - i - 1) + ((k - 1 - ab.1.1) + (k - ab.2.1) - 1))) =
        ∏ _ab ∈ (Finset.univ : Finset (Fin (k - 1) × Fin k)).filter
          (fun ab ↦ (k - 1 - ab.1.1) + (k - ab.2.1) - 1 = j),
          ((2 * k - 1) * (n - i - 1) + j) :=
      Finset.prod_congr rfl fun ab hab ↦ by rw [(Finset.mem_filter.mp hab).2]
    rw [hconst, Finset.prod_const, card_rectDiagonal k j hj.1 hj.2]
  rw [Finset.prod_congr rfl hinner, Finset.prod_const, card_antiDiagPairs n i hi.1 hi.2]

/-- **Corollary 5.2 (repaired, product form)**: for `n : ℕ` and `k ≥ 1`, the number of maximal
chains in `BL(k^n)` times the hook-length product equals `(k(k - 1) \binom{n}{2})!`. -/
theorem card_flag_barcode_uniformMult_mul_prod {n k : ℕ}
    (hk' : ∀ i : Fin n, 0 < uniformMult n k i) :
    Fintype.card (Flag (Barcode (uniformMult n k) hk')) *
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (∏ j ∈ Finset.Icc 1 (2 * k - 2),
            ((2 * k - 1) * (n - i - 1) + j) ^ min j (2 * k - 1 - j)) ^ i =
      (k * (k - 1) * n.choose 2).factorial := by
  have h := card_flag_barcode_mul_prod_hookLength (uniformMult n k) hk'
  rwa [leftInversionDiagram_betaPerm_uniformMult hk', card_staircaseRectDiagram,
    prod_hookLength_staircaseRectDiagram] at h

/-- **Corollary 5.2 (repaired, exact integer quotient form)**: for `n : ℕ` and `k ≥ 1`, the number
of maximal chains in `BL(k^n)` equals `(k(k - 1) \binom{n}{2})!` divided by the hook-length
product. -/
theorem card_flag_barcode_uniformMult {n k : ℕ}
    (hk' : ∀ i : Fin n, 0 < uniformMult n k i) :
    Fintype.card (Flag (Barcode (uniformMult n k) hk')) =
      (k * (k - 1) * n.choose 2).factorial /
        ∏ i ∈ Finset.Icc 1 (n - 1),
          (∏ j ∈ Finset.Icc 1 (2 * k - 2),
            ((2 * k - 1) * (n - i - 1) + j) ^ min j (2 * k - 1 - j)) ^ i := by
  have hpos :
      0 < ∏ i ∈ Finset.Icc 1 (n - 1),
        (∏ j ∈ Finset.Icc 1 (2 * k - 2),
          ((2 * k - 1) * (n - i - 1) + j) ^ min j (2 * k - 1 - j)) ^ i := by
    rw [← prod_hookLength_staircaseRectDiagram]
    exact YoungDiagram.prod_hookLength_pos _
  exact Nat.eq_div_of_mul_eq_left hpos.ne' (card_flag_barcode_uniformMult_mul_prod hk')

end UniformMultiplicities

/-! ### Specialization to `BL(2^n)` and concrete witnesses -/

section UniformTwoAndWitnesses

private lemma factorial_three_mul_step (m : ℕ) :
    (3 * (m + 1)).factorial = (3 * (m + 1)) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by
  have h1 : 3 * (m + 1) = (3 * m + 2) + 1 := by omega
  have h2 : 3 * m + 2 = (3 * m + 1) + 1 := by omega
  have h3 : 3 * m + 1 = (3 * m) + 1 := by omega
  rw [h1, Nat.factorial_succ, h2, Nat.factorial_succ, h3, Nat.factorial_succ]
  ring

private lemma prod_Icc_three_pow_mul_factorial (t : ℕ) :
    (3 ^ t * t.factorial) * ∏ m ∈ Finset.Icc 1 t, ((3 * m - 2) * (3 * m - 1)) =
      (3 * t).factorial := by
  induction t with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
    have hm1 : 3 * (m + 1) - 2 = 3 * m + 1 := by omega
    have hm2 : 3 * (m + 1) - 1 = 3 * m + 2 := by omega
    rw [hm1, hm2, pow_succ, Nat.factorial_succ, factorial_three_mul_step]
    calc (3 ^ m * 3 * ((m + 1) * m.factorial)) *
          ((∏ x ∈ Finset.Icc 1 m, (3 * x - 2) * (3 * x - 1)) * ((3 * m + 1) * (3 * m + 2)))
        = 3 * (m + 1) * (3 * m + 2) * (3 * m + 1) *
            ((3 ^ m * m.factorial) * ∏ x ∈ Finset.Icc 1 m, (3 * x - 2) * (3 * x - 1)) := by ring
      _ = 3 * (m + 1) * (3 * m + 2) * (3 * m + 1) * (3 * m).factorial := by rw [ih]

private lemma prod_hookLength_uniformTwo_aux (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 (n - 1), (3 ^ i * i.factorial)) *
        (∏ i ∈ Finset.Icc 1 (n - 1), ((3 * (n - i) - 2) * (3 * (n - i) - 1)) ^ i) =
      ∏ i ∈ Finset.Icc 1 (n - 1), (3 * i).factorial := by
  induction n with
  | zero => simp
  | succ m ih =>
    cases m with
    | zero => simp
    | succ m =>
      have hsub1 : m + 1 + 1 - 1 = m + 1 := rfl
      have hsub2 : m + 1 - 1 = m := rfl
      simp only [hsub1, hsub2] at ih ⊢
      have hbot :
          (∏ i ∈ Finset.Icc 1 (m + 1),
            ((3 * (m + 1 + 1 - i) - 2) * (3 * (m + 1 + 1 - i) - 1)) ^ i) =
          (((3 * (m + 1) - 2) * (3 * (m + 1) - 1) : ℕ) ^ 1) *
            ∏ i ∈ Finset.Icc 2 (m + 1),
              ((3 * (m + 1 + 1 - i) - 2) * (3 * (m + 1 + 1 - i) - 1)) ^ i := by
        have hmul := Finset.mul_prod_erase (Finset.Icc 1 (m + 1))
          (fun i ↦ (((3 * (m + 1 + 1 - i) - 2) * (3 * (m + 1 + 1 - i) - 1) : ℕ) ^ i))
          (Finset.left_mem_Icc.mpr (by omega : 1 ≤ m + 1))
        rw [← hmul]
        congr 1
      rw [hbot, Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1),
        Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
      have hshift :
          (∏ i ∈ Finset.Icc 2 (m + 1),
            ((3 * (m + 1 + 1 - i) - 2) * (3 * (m + 1 + 1 - i) - 1)) ^ i) =
          (∏ i ∈ Finset.Icc 1 m, ((3 * (m + 1 - i) - 2) * (3 * (m + 1 - i) - 1)) ^ i) *
            ∏ t ∈ Finset.Icc 1 m, ((3 * t - 2) * (3 * t - 1)) := by
        have hstep1 :
            (∏ i ∈ Finset.Icc 2 (m + 1),
              ((3 * (m + 1 + 1 - i) - 2) * (3 * (m + 1 + 1 - i) - 1)) ^ i) =
            ∏ t ∈ Finset.Icc 1 m,
              (((3 * (m + 1 - t) - 2) * (3 * (m + 1 - t) - 1)) ^ t *
                ((3 * (m + 1 - t) - 2) * (3 * (m + 1 - t) - 1))) := by
          refine Finset.prod_bij (fun i _ ↦ i - 1)
            (fun i hi ↦ by simp only [Finset.mem_Icc] at hi ⊢; omega)
            (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun t ht ↦ ⟨t + 1, by simp only [Finset.mem_Icc] at ht ⊢; omega, by simp⟩)
            (fun x hx ↦ ?_)
          simp only [Finset.mem_Icc] at hx
          have hsub : m + 1 + 1 - x = m + 1 - (x - 1) := by omega
          have hexp : x = (x - 1) + 1 := by omega
          rw [hsub]
          nth_rw 3 [hexp]
          rw [pow_succ]
        have hrev :
            (∏ t ∈ Finset.Icc 1 m, ((3 * (m + 1 - t) - 2) * (3 * (m + 1 - t) - 1))) =
            ∏ t ∈ Finset.Icc 1 m, ((3 * t - 2) * (3 * t - 1)) := by
          refine Finset.prod_bij (fun t _ ↦ m + 1 - t)
            (fun t ht ↦ by simp only [Finset.mem_Icc] at ht ⊢; omega)
            (fun a ha b hb hab ↦ by simp only [Finset.mem_Icc] at ha hb; omega)
            (fun u hu ↦ ⟨m + 1 - u, by simp only [Finset.mem_Icc] at hu ⊢; omega,
              by simp only [Finset.mem_Icc] at hu; omega⟩)
            (fun _ _ ↦ rfl)
        rw [hstep1, Finset.prod_mul_distrib, hrev]
      rw [hshift, pow_one]
      calc ((∏ x ∈ Finset.Icc 1 m, 3 ^ x * x.factorial) * (3 ^ (m + 1) * (m + 1).factorial)) *
            (((3 * (m + 1) - 2) * (3 * (m + 1) - 1)) *
              ((∏ i ∈ Finset.Icc 1 m, ((3 * (m + 1 - i) - 2) * (3 * (m + 1 - i) - 1)) ^ i) *
                ∏ t ∈ Finset.Icc 1 m, (3 * t - 2) * (3 * t - 1)))
          = ((∏ x ∈ Finset.Icc 1 m, 3 ^ x * x.factorial) *
              ∏ i ∈ Finset.Icc 1 m, ((3 * (m + 1 - i) - 2) * (3 * (m + 1 - i) - 1)) ^ i) *
            ((3 ^ (m + 1) * (m + 1).factorial) *
              ∏ t ∈ Finset.Icc 1 (m + 1), (3 * t - 2) * (3 * t - 1)) := by
            rw [Finset.prod_Icc_succ_top (by omega : 1 ≤ m + 1)]
            ring
        _ = (∏ x ∈ Finset.Icc 1 m, (3 * x).factorial) * (3 * (m + 1)).factorial := by
          rw [ih, prod_Icc_three_pow_mul_factorial (m + 1)]

private lemma prod_hookLength_uniformTwo_identity (n : ℕ) :
    (∏ i ∈ Finset.Icc 1 (n - 1), (3 ^ i * i.factorial)) *
        (∏ i ∈ Finset.Icc 1 (n - 1),
          (∏ j ∈ Finset.Icc 1 2, (3 * (n - i - 1) + j) ^ min j (3 - j)) ^ i) =
      ∏ i ∈ Finset.Icc 1 (n - 1), (3 * i).factorial := by
  have hinner :
      ∀ m : ℕ, ∀ i ∈ Finset.Icc 1 m,
        (∏ j ∈ Finset.Icc 1 2, (3 * (m - i) + j) ^ min j (3 - j)) ^ i =
        ((3 * (m + 1 - i) - 2) * (3 * (m + 1 - i) - 1)) ^ i := by
    intro m i hi
    simp only [Finset.mem_Icc] at hi
    rw [show Finset.Icc 1 2 = insert 1 {2} by decide,
      Finset.prod_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.prod_singleton]
    have h1 : 3 * (m - i) + 1 = 3 * (m + 1 - i) - 2 := by omega
    have h2 : 3 * (m - i) + 2 = 3 * (m + 1 - i) - 1 := by omega
    rw [h1, h2]
    simp
  have hsimp :
      (∏ i ∈ Finset.Icc 1 (n - 1),
        (∏ j ∈ Finset.Icc 1 2, (3 * (n - i - 1) + j) ^ min j (3 - j)) ^ i) =
      ∏ i ∈ Finset.Icc 1 (n - 1), ((3 * (n - i) - 2) * (3 * (n - i) - 1)) ^ i := by
    refine Finset.prod_congr rfl fun i hi ↦ ?_
    have hsub : n - i - 1 = (n - 1) - i := by omega
    simp_rw [hsub]
    have h := hinner (n - 1) i hi
    have hsub2 : n - 1 + 1 - i = n - i := by
      simp only [Finset.mem_Icc] at hi; omega
    rwa [hsub2] at h
  rw [hsimp]
  exact prod_hookLength_uniformTwo_aux n

/-- **Corollary 5.2 (`k = 2`, integer identity)**: for `BL(2^n)`,
`|Flag(BL(2^n))| * ∏_{i=1}^{n-1} (3i)! = (n(n - 1))! * ∏_{i=1}^{n-1} 3^i i!`. -/
theorem card_flag_barcode_uniformTwo_mul_prod {n : ℕ}
    (h2 : ∀ i : Fin n, 0 < uniformMult n 2 i) :
    Fintype.card (Flag (Barcode (uniformMult n 2) h2)) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (3 * i).factorial =
      (n * (n - 1)).factorial *
        ∏ i ∈ Finset.Icc 1 (n - 1), (3 ^ i * i.factorial) := by
  have h := card_flag_barcode_uniformMult_mul_prod h2
  have hcard2 : 2 * (2 - 1) * n.choose 2 = n * (n - 1) := by
    rw [Nat.choose_two_right]
    have hdvd : 2 ∣ n * (n - 1) := Even.two_dvd (Nat.even_mul_pred_self n)
    omega
  rw [hcard2] at h
  have hsimp :
      ∏ i ∈ Finset.Icc 1 (n - 1),
        (∏ j ∈ Finset.Icc 1 (2 * 2 - 2),
          ((2 * 2 - 1) * (n - i - 1) + j) ^ min j (2 * 2 - 1 - j)) ^ i =
      ∏ i ∈ Finset.Icc 1 (n - 1),
        (∏ j ∈ Finset.Icc 1 2, (3 * (n - i - 1) + j) ^ min j (3 - j)) ^ i := by
    refine Finset.prod_congr rfl fun i _ ↦ ?_
    congr 1
  rw [hsimp] at h
  calc Fintype.card (Flag (Barcode (uniformMult n 2) h2)) *
        ∏ i ∈ Finset.Icc 1 (n - 1), (3 * i).factorial
      = (Fintype.card (Flag (Barcode (uniformMult n 2) h2)) *
          ∏ i ∈ Finset.Icc 1 (n - 1),
            (∏ j ∈ Finset.Icc 1 2, (3 * (n - i - 1) + j) ^ min j (3 - j)) ^ i) *
          ∏ i ∈ Finset.Icc 1 (n - 1), (3 ^ i * i.factorial) := by
        rw [← prod_hookLength_uniformTwo_identity n]; ring
    _ = (n * (n - 1)).factorial * ∏ i ∈ Finset.Icc 1 (n - 1), (3 ^ i * i.factorial) := by
        rw [h]

/-- **Corollary 5.2 (`k = 2`, rational formula)**: the number of maximal chains in `BL(2^n)`
equals `(n(n - 1))! * ∏_{i=1}^{n-1} (3^i i! / (3i)!)`. -/
theorem cast_card_flag_barcode_uniformTwo {n : ℕ}
    (h2 : ∀ i : Fin n, 0 < uniformMult n 2 i) :
    (Fintype.card (Flag (Barcode (uniformMult n 2) h2)) : ℚ) =
      ((n * (n - 1)).factorial : ℚ) *
        ∏ i ∈ Finset.Icc 1 (n - 1),
          ((3 : ℚ) ^ i * (i.factorial : ℚ)) / ((3 * i).factorial : ℚ) := by
  have hden :
      (∏ i ∈ Finset.Icc 1 (n - 1), ((3 * i).factorial : ℚ)) ≠ 0 := by
    exact_mod_cast (Finset.prod_pos fun i _ ↦ Nat.factorial_pos (3 * i)).ne'
  rw [Finset.prod_div_distrib, mul_div_assoc', eq_div_iff hden]
  exact_mod_cast card_flag_barcode_uniformTwo_mul_prod h2

private lemma card_flag_barcode_congr {n : ℕ} {m₁ m₂ : Fin n → ℕ} (hm : m₁ = m₂)
    (h₁ : ∀ i, 0 < m₁ i) (h₂ : ∀ i, 0 < m₂ i) :
    Fintype.card (Flag (Barcode m₁ h₁)) = Fintype.card (Flag (Barcode m₂ h₂)) := by
  subst hm
  rfl

/-- Concrete witness on Figure 1: `BL(2, 2, 2)` has `9` maximal chains. -/
theorem card_flag_barcode_two_two_two :
    Fintype.card (Flag (Barcode ![2, 2, 2] (by decide))) = 9 := by
  have hm : (![2, 2, 2] : Fin 3 → ℕ) = uniformMult 3 2 := by
    ext i; fin_cases i <;> rfl
  rw [card_flag_barcode_congr hm (by decide) (uniformMult_pos (by decide)),
    card_flag_barcode_uniformMult (uniformMult_pos (by decide))]
  decide

/-- Erratum witness for Corollary 5.2 (lines 722, 731, and 782 of `main.tex`): at `n = 3, k = 2`
(`BL(2, 2, 2)`), the printed numerator `n! = 6` and shifted hook base `(2k - 1)(n - i) + j`
yield `6 / 22400 ≠ 9`, whereas the repaired formula yields `720 / 80 = 9`. -/
theorem erratum_maxChains_uniform_counterexample :
    let n := 3
    let k := 2
    let printedNumerator : ℕ := n.factorial
    let printedDenom : ℕ :=
      ∏ i ∈ Finset.Icc 1 (n - 1),
        (∏ j ∈ Finset.Icc 1 (2 * k - 2),
          ((2 * k - 1) * (n - i) + j) ^ min j (2 * k - 1 - j)) ^ i
    let repairedNumerator : ℕ := (k * (k - 1) * n.choose 2).factorial
    let repairedDenom : ℕ :=
      ∏ i ∈ Finset.Icc 1 (n - 1),
        (∏ j ∈ Finset.Icc 1 (2 * k - 2),
          ((2 * k - 1) * (n - i - 1) + j) ^ min j (2 * k - 1 - j)) ^ i
    (printedNumerator : ℚ) / (printedDenom : ℚ) ≠
      (Fintype.card (Flag (Barcode ![2, 2, 2] (by decide))) : ℚ) ∧
    (repairedNumerator : ℚ) / (repairedDenom : ℚ) =
      (Fintype.card (Flag (Barcode ![2, 2, 2] (by decide))) : ℚ) := by
  rw [card_flag_barcode_two_two_two]
  dsimp only
  rw [show Finset.Icc 1 (3 - 1) = {1, 2} by decide]
  norm_num

end UniformTwoAndWitnesses

end Papers.arxiv_2312_08705
