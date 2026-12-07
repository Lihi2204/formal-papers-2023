module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leilei Yu, Yunghsiang S. Han, Jiasheng
   Yuan, Zhongpei Zhang, "Variant Codes Based on A Special Polynomial Ring and Their Fast
   Computations", arXiv:2310.08271 (v2), https://arxiv.org/abs/2310.08271v2, DOI:
   https://doi.org/10.1109/TCOMM.2024.3383849. Original paper copyright (c) 2023 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2310_08271.Defs
public import Papers.arxiv_2310_08271.FastSyndrome
public import Papers.arxiv_2310_08271.MinIrredFactors

import Mathlib.Data.Finset.Sort
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Vandermonde
import Papers.arxiv_2310_08271.CauchyConstruction
import Papers.arxiv_2310_08271.MDSConditions

/-!
# Explicit Vandermonde Constructions 2 and 3 (`cons:2`, `cons:3`) and Systematicity

This module formalizes the Vandermonde-based constructions of Section V-A (`\label{sec:V.1}`,
`main_arxiv.tex:908-1018`) of Yu, Han, Yuan, and Zhang (`arXiv:2310.08271v2`) under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

* **Construction 2**: Vandermonde-based `V-ETBR(2^{n₀}, r, m = pτ, H)` binary
  MDS array codes (`isMDSRingCode_vandermondeETBR`, `isMDSArrayCode_vetbrCode_vandermonde`) and the
  `r = 3` `V-ESIP` MDS array codes (`isMDSRingCode_vandermondeESIP3`,
  `isMDSArrayCode_vesipCode_vandermonde_three`, `main_arxiv.tex:945`).
* **Construction 3**: systematic `r = 4` `V-ESIP(2^{n₁} + 1, 4, m = pτ, H')`
  binary MDS array codes (`isMDSRingCode_vandermondeESIP4`,
  `isMDSArrayCode_vesipCode_vandermonde_four`, `esipMatrix_vandermondeESIP4_right_eq_one`,
  `mem_vesipCode_vandermondeESIP4_iff`, `vesipCode_vandermondeESIP4_systematic_equiv`).

## Main declarations

* `Papers.arxiv_2310_08271.isMDSRingCode_vandermondeETBR`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_vetbrCode_vandermonde`,
  `Papers.arxiv_2310_08271.isMDSRingCode_vandermondeESIP3`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_vesipCode_vandermonde_three`
* `Papers.arxiv_2310_08271.isMDSRingCode_vandermondeESIP4`,
  `Papers.arxiv_2310_08271.isMDSArrayCode_vesipCode_vandermonde_four`,
  `Papers.arxiv_2310_08271.esipMatrix_vandermondeESIP4_right_eq_one`,
  `Papers.arxiv_2310_08271.mem_vesipCode_vandermondeESIP4_iff`,
  `Papers.arxiv_2310_08271.vesipCode_vandermondeESIP4_systematic_equiv`

## Source correspondence

* `main_arxiv.tex` (`arXiv:2310.08271v2`, lines 908–1018):
  `\label{cons:2}`, and `r = 3` V-ESIP.

## Formalization Notes

* `main_arxiv.tex:933` (Construction 2 proof) and `main_arxiv.tex:989-1000` (Construction 3 proof):
  both displayed proof claims are false at $j = 0$ (respectively $j = n - 1$ or $k = n - 1$), while
  the theorem statements themselves remain true and are proved cleanly here via the sharp cases.
  See `Papers/arxiv_2310_08271/ExamplesAndErrata.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2310_08271

open Finset Polynomial
open scoped Matrix

/-! ### Construction 2: Vandermonde V-ETBR MDS and `r = 3` V-ESIP MDS -/

private theorem isUnit_basePolyMk_vandermondeETBRNode_diff {p s n₀ j k : ℕ}
    (hn₀ : n₀ ≤ minIrredDeg p) (hp_odd : Odd p)
    (hj : j < 2 ^ n₀) (hk : k < 2 ^ n₀) (hjk : j ≠ k) :
    IsUnit (modBaseRingHom p (2 ^ s) (vandermondeETBRNode (p * 2 ^ s) (2 ^ s) j) -
      modBaseRingHom p (2 ^ s) (vandermondeETBRNode (p * 2 ^ s) (2 ^ s) k)) := by
  rw [sub_eq_add_neg, basePolyRing_neg_eq, vandermondeETBRNode_def, vandermondeETBRNode_def,
    modBaseRingHom_mk, modBaseRingHom_mk, ← map_add, ← mul_add]
  rw [map_mul, add_comm 1 (X ^ (2 ^ s))]
  refine (isUnit_basePolyMk_X_pow_add_one hp_odd (2 ^ s)).mul ?_
  have hnz : binarySubsetPoly j + binarySubsetPoly k ≠ 0 := by
    intro h0
    have heq : binarySubsetPoly j = binarySubsetPoly k :=
      eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, CharTwo.neg_eq] using h0)
    exact hjk (binarySubsetPoly_injective heq)
  have hdeg : (binarySubsetPoly j + binarySubsetPoly k).degree < (minIrredDeg p : WithBot ℕ) :=
    lt_of_le_of_lt (degree_add_le _ _)
      (lt_of_lt_of_le (max_lt (degree_binarySubsetPoly_lt hj) (degree_binarySubsetPoly_lt hk))
        (WithBot.coe_le_coe.mpr hn₀))
  exact isUnit_basePolyMk_of_degree_lt_minIrredDeg hnz hdeg

/-- **Construction 2** over $\mathbb{R}_{p,\tau}$ (`main_arxiv.tex:934`): when $n = 2^{n_0}$ with
$n_0 \le \lambda$ and $r < n$, `etbrCode p τ r (2 ^ n₀) (vandermondeETBRMatrix ...)` is a
$(2^{n_0}, 2^{n_0} - r)$ MDS code over $\mathbb{R}_{p,\tau}$. -/
theorem isMDSRingCode_vandermondeETBR {p τ s r n₀ : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hrn : r < 2 ^ n₀)
    (hn₀ : n₀ ≤ minIrredDeg p) :
    IsMDSRingCode
      (etbrCode p τ r (2 ^ n₀) (vandermondeETBRMatrix (p * τ) τ r n₀)) (2 ^ n₀ - r) := by
  subst hτ
  rw [etbrCode_def, isMDSRingCode_ringCheckedCode_iff_isUnit_det (by omega) (Nat.two_pow_pos s)
    (Nat.le_of_lt hrn)]
  intro f
  have hsub_eq :
      ((vandermondeETBRMatrix (p * 2 ^ s) (2 ^ s) r n₀).map (modBaseRingHom p (2 ^ s))).submatrix
          id f =
        (Matrix.vandermonde fun j : Fin r ↦
          modBaseRingHom p (2 ^ s) (vandermondeETBRNode (p * 2 ^ s) (2 ^ s) (f j).1))ᵀ := by
    ext i j
    simp [vandermondeETBRMatrix_apply]
  rw [hsub_eq, Matrix.det_transpose, Matrix.det_vandermonde, IsUnit.prod_univ_iff]
  intro i
  rw [IsUnit.prod_iff]
  intro j hj
  have hij : i < j := Finset.mem_Ioi.mp hj
  exact isUnit_basePolyMk_vandermondeETBRNode_diff hn₀ hp_odd (f j).2 (f i).2
    (fun h ↦ hij.ne' (f.injective (Fin.ext h)))

/-- **Construction 2** (`\label{cons:2}`, `main_arxiv.tex:922-937`): for $m = p\tau$, $\tau = 2^s$,
$n = 2^{n_0}$, $n_0 \le \lambda$, and $2 \le r < n$,
`V-ETBR(n, r, m = pτ, H)` with $h_j = (1 + x^\tau) h'_j$ is a binary $(n, n - r)$ MDS array
code. -/
theorem isMDSArrayCode_vetbrCode_vandermonde {p τ s r n₀ : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hr : 2 ≤ r) (hrn : r < 2 ^ n₀)
    (hn₀ : n₀ ≤ minIrredDeg p) :
    TauCeti.IsMDSArrayCode
      (vetbrCode (p * τ) τ r (2 ^ n₀) (vandermondeETBRMatrix (p * τ) τ r n₀))
      (2 ^ n₀ - r) := by
  subst hτ
  have hτ_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  let _ : NeZero (p * 2 ^ s) := ⟨Nat.mul_ne_zero (by omega) hτ_pos.ne'⟩
  refine isMDSArrayCode_vetbrCode_of_row_zero_one (by omega) hτ_pos hr hrn _
    (fun j ↦ by simp [vandermondeETBRMatrix_apply])
    (isMDSRingCode_vandermondeETBR hp1 hp_odd rfl hrn hn₀) ?_
  have hcol_gcd : ∀ (i : Fin r) (hi : 1 ≤ i.1) (j : Fin (2 ^ n₀)), j.1 ≠ 0 →
      gcd (@auxToPoly (p * 2 ^ s) ⟨Nat.mul_ne_zero (by omega) hτ_pos.ne'⟩
          (vandermondeETBRMatrix (p * 2 ^ s) (2 ^ s) r n₀ i j))
        (X ^ (p * 2 ^ s) + 1) = X ^ (2 ^ s) + 1 := by
    intro i hi j hj0
    rw [vandermondeETBRMatrix_apply, vandermondeETBRNode_def, ← map_pow, mul_pow, map_mul]
    refine gcd_auxToPoly_mul_one_add_X_pow_eq hp_odd hτ_pos hi ?_
    rw [modBaseRingHom_mk, map_pow]
    refine IsUnit.pow i.1 (isUnit_basePolyMk_of_degree_lt_minIrredDeg ?_ ?_)
    · intro h0
      exact hj0 (binarySubsetPoly_injective (h0.trans binarySubsetPoly_zero.symm))
    · exact lt_of_lt_of_le (degree_binarySubsetPoly_lt j.2) (WithBot.coe_le_coe.mpr hn₀)
  intro i hi j k hjk
  by_cases hj0 : j.1 = 0
  · right
    have hk0 : k.1 ≠ 0 := fun h ↦ hjk (Fin.ext (hj0.trans h.symm))
    have hij0 : vandermondeETBRMatrix (p * 2 ^ s) (2 ^ s) r n₀ i j = 0 := by
      simp [vandermondeETBRMatrix_apply, vandermondeETBRNode_def, hj0,
        zero_pow (by omega : i.1 ≠ 0)]
    rw [hij0, zero_add]
    exact hcol_gcd i hi k hk0
  · left
    exact hcol_gcd i hi j hj0

/-- `r = 3` **V-ESIP MDS over $\mathbb{R}_{p,\tau}$** (`main_arxiv.tex:945`): taking $H$ from
Construction 2 with $r = 3$, $1 \le n_0 \le \lambda$, `esipCode p τ 3 (2 ^ n₀) H` is a
$(2^{n_0} + 2, 2^{n_0} - 1)$ MDS code over $\mathbb{R}_{p,\tau}$. -/
theorem isMDSRingCode_vandermondeESIP3 {p τ s n₀ : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hn₀1 : 1 ≤ n₀)
    (hn₀ : n₀ ≤ minIrredDeg p) :
    IsMDSRingCode
      (esipCode p τ 3 (2 ^ n₀) (vandermondeETBRMatrix (p * τ) τ 3 n₀)) (2 ^ n₀ - 1) := by
  subst hτ
  have hn2 : 2 ≤ 2 ^ n₀ := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn₀1; simpa using this
  have hsub : 2 ^ n₀ + 3 - 1 - 3 = 2 ^ n₀ - 1 := by omega
  rw [esipCode_def, ← hsub, isMDSRingCode_ringCheckedCode_iff_isUnit_det (by omega)
    (Nat.two_pow_pos s) (by omega)]
  intro f
  rw [map_modBaseRingHom_esipMatrix]
  refine isUnit_det_appendTailIdentity_submatrix (by omega) (by omega) _ ?_ f
  intro ℓ hℓ1 hℓ3 rowEmb colEmb hrow0
  let x : Fin ℓ → BasePolyRing p (2 ^ s) := fun b ↦
    modBaseRingHom p (2 ^ s) (vandermondeETBRNode (p * 2 ^ s) (2 ^ s) (colEmb b).1)
  have hx_diff : ∀ a b : Fin ℓ, a ≠ b → IsUnit (x a - x b) := fun a b hab ↦
    isUnit_basePolyMk_vandermondeETBRNode_diff hn₀ hp_odd (colEmb a).2 (colEmb b).2
      (fun h ↦ hab (colEmb.injective (Fin.ext h)))
  have hmat : (Matrix.of fun a b ↦
      ((vandermondeETBRMatrix (p * 2 ^ s) (2 ^ s) 3 n₀).map (modBaseRingHom p (2 ^ s)))
        (rowEmb a) (colEmb b)) =
      Matrix.of fun a b ↦ x b ^ (rowEmb a).1 := by
    ext a b; simp [x, vandermondeETBRMatrix_apply]
  rw [hmat]
  interval_cases ℓ
  · have h1 : (Matrix.of fun a b : Fin 1 ↦ x b ^ (rowEmb a).1).det = 1 := by
      have hr0 : (rowEmb 0).1 = 0 := congrArg Fin.val hrow0
      simp [hr0]
    rw [h1]; exact isUnit_one
  · have hr0 : (rowEmb 0).1 = 0 := congrArg Fin.val hrow0
    have hlt01 : (rowEmb 0).1 < (rowEmb 1).1 := rowEmb.strictMono (by decide : (0 : Fin 2) < 1)
    have hr1_lt : (rowEmb 1).1 < 3 := (rowEmb 1).2
    have hr1_cases : (rowEmb 1).1 = 1 ∨ (rowEmb 1).1 = 2 := by omega
    rcases hr1_cases with hr1 | hr1
    · have hdet : (Matrix.of fun a b : Fin 2 ↦ x b ^ (rowEmb a).1).det = x 1 - x 0 := by
        rw [Matrix.det_fin_two]; simp [hr0, hr1]
      rw [hdet]; exact hx_diff 1 0 (by decide)
    · have hdet : (Matrix.of fun a b : Fin 2 ↦ x b ^ (rowEmb a).1).det =
          (x 1 - x 0) * (x 1 - x 0) := by
        rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Fin.isValue, hr0, pow_zero, hr1,
          one_mul]
        have h2 : (2 : BasePolyRing p (2 ^ s)) = 0 :=
          one_add_one_eq_two.symm.trans (basePolyRing_add_self 1)
        linear_combination (x 1 * x 0 - x 0 ^ 2) * h2
      rw [hdet]; exact (hx_diff 1 0 (by decide)).mul (hx_diff 1 0 (by decide))
  · have hr0 : (rowEmb 0).1 = 0 := congrArg Fin.val hrow0
    have hlt01 : (rowEmb 0).1 < (rowEmb 1).1 := rowEmb.strictMono (by decide : (0 : Fin 3) < 1)
    have hlt12 : (rowEmb 1).1 < (rowEmb 2).1 := rowEmb.strictMono (by decide : (1 : Fin 3) < 2)
    have hr2_lt : (rowEmb 2).1 < 3 := (rowEmb 2).2
    have hr1 : (rowEmb 1).1 = 1 := by omega
    have hr2 : (rowEmb 2).1 = 2 := by omega
    have hdet : (Matrix.of fun a b : Fin 3 ↦ x b ^ (rowEmb a).1).det =
        (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) := by
      rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Fin.isValue, hr0, pow_zero, hr1,
        pow_one, hr2]
      ring
    rw [hdet]
    exact ((hx_diff 1 0 (by decide)).mul (hx_diff 2 0 (by decide))).mul (hx_diff 2 1 (by decide))

/-- **`r = 3` V-ESIP MDS array code** (`main_arxiv.tex:945`): taking $H$ from Construction 2 with
$r = 3$ and $1 \le n_0 \le \lambda$, `V-ESIP(2^{n_0}, 3, m = pτ, H')` is a binary
$(2^{n_0} + 2, 2^{n_0} - 1)$ MDS array code. -/
theorem isMDSArrayCode_vesipCode_vandermonde_three {p τ s n₀ : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hn₀1 : 1 ≤ n₀)
    (hn₀ : n₀ ≤ minIrredDeg p) :
    TauCeti.IsMDSArrayCode
      (vesipCode (p * τ) τ 3 (2 ^ n₀) (vandermondeETBRMatrix (p * τ) τ 3 n₀)) (2 ^ n₀ - 1) := by
  subst hτ
  have hτ_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  have hn2 : 2 ≤ 2 ^ n₀ := by
    have := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hn₀1; simpa using this
  let _ : NeZero (p * 2 ^ s) := ⟨Nat.mul_ne_zero (by omega) hτ_pos.ne'⟩
  refine isMDSArrayCode_vesipCode_of_row_zero_one (by omega) hτ_pos (by omega) hn2 _
    (fun j ↦ by simp [vandermondeETBRMatrix_apply])
    (isMDSRingCode_vandermondeESIP3 hp1 hp_odd rfl hn₀1 hn₀) ?_
  intro i hi j k _
  have hdvd : ∀ t : Fin (2 ^ n₀), (X ^ (2 ^ s) + 1 : (ZMod 2)[X]) ∣
      @auxToPoly (p * 2 ^ s) ⟨Nat.mul_ne_zero (by omega) hτ_pos.ne'⟩
        (vandermondeETBRMatrix (p * 2 ^ s) (2 ^ s) 3 n₀ i t) := by
    intro t
    rw [vandermondeETBRMatrix_apply, vandermondeETBRNode_def, ← map_pow, mul_pow]
    obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
    rw [hm]
    have hfac : ((1 + X ^ (2 ^ s)) ^ (m + 1) * binarySubsetPoly t.1 ^ (m + 1) : (ZMod 2)[X]) =
        (X ^ (2 ^ s) + 1) * ((1 + X ^ (2 ^ s)) ^ m * binarySubsetPoly t.1 ^ (m + 1)) := by
      rw [pow_succ', add_comm 1 (X ^ (2 ^ s))]; ring
    exact (div_X_pow_add_one_auxToPoly_iff (dvd_mul_left (2 ^ s) p) _ rfl).mpr
      ⟨_, by rw [hfac]⟩
  change (X ^ (2 ^ s) + 1 : (ZMod 2)[X]) ∣
    auxToPoly (p * 2 ^ s) (vandermondeETBRMatrix (p * 2 ^ s) (2 ^ s) 3 n₀ i j +
      vandermondeETBRMatrix (p * 2 ^ s) (2 ^ s) 3 n₀ i k)
  rw [map_add]
  exact dvd_add (hdvd j) (hdvd k)

/-! ### Construction 3: Systematic `r = 4` V-ESIP MDS and systematicity -/

private noncomputable def esip4ShiftPoly (n₁ w : ℕ) (t : Fin (2 ^ n₁ + 1)) : (ZMod 2)[X] :=
  if t.1 < 2 ^ n₁ then binarySubsetPoly t.1 + X ^ w else 0

private lemma degree_mul_lt_two_mul_of_lt {w : ℕ} {f g : (ZMod 2)[X]}
    (hf : f.degree < (w : WithBot ℕ)) (hg : g.degree < (w : WithBot ℕ)) :
    (f * g).degree < ((2 * w : ℕ) : WithBot ℕ) := by
  by_cases hf0 : f = 0
  · simp only [hf0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
  · by_cases hg0 : g = 0
    · simp only [hg0, mul_zero, degree_zero]; exact WithBot.bot_lt_coe _
    · have hf' : f.natDegree < w := (natDegree_lt_iff_degree_lt hf0).mpr hf
      have hg' : g.natDegree < w := (natDegree_lt_iff_degree_lt hg0).mpr hg
      exact lt_of_le_of_lt (degree_mul_le f g) (by
        rw [degree_eq_natDegree hf0, degree_eq_natDegree hg0, ← Nat.cast_add, Nat.cast_lt]
        omega)

private lemma modBaseRingHom_vandermondeESIP4Node_eq {p s n₁ w : ℕ} (t : Fin (2 ^ n₁ + 1)) :
    modBaseRingHom p (2 ^ s) (vandermondeESIP4Node (p * 2 ^ s) (2 ^ s) n₁ w t) =
      basePolyMk p (2 ^ s) (X ^ (2 ^ s) + 1) * basePolyMk p (2 ^ s) (esip4ShiftPoly n₁ w t) := by
  by_cases ht : t.1 < 2 ^ n₁
  · rw [vandermondeESIP4Node_of_lt _ _ _ _ ht, modBaseRingHom_mk]
    simp only [esip4ShiftPoly, ht, ↓reduceIte, map_mul]
    rw [mul_comm, add_comm 1 (X ^ (2 ^ s))]
  · rw [vandermondeESIP4Node_of_ge _ _ _ _ ht, map_zero]
    simp only [esip4ShiftPoly, ht, ↓reduceIte, map_zero, mul_zero]

private lemma isUnit_esip4ShiftPoly_diff {p s n₁ w : ℕ}
    (hn₁ : n₁ ≤ w) (hw_lt : 2 * w < minIrredDeg p)
    {a b : Fin (2 ^ n₁ + 1)} (hab : a ≠ b) :
    IsUnit (basePolyMk p (2 ^ s) (esip4ShiftPoly n₁ w a + esip4ShiftPoly n₁ w b)) := by
  have hw_min : w < minIrredDeg p := by omega
  by_cases ha : a.1 < 2 ^ n₁ <;> by_cases hb : b.1 < 2 ^ n₁
  · have hsum : esip4ShiftPoly n₁ w a + esip4ShiftPoly n₁ w b =
        binarySubsetPoly a.1 + binarySubsetPoly b.1 := by
      simp only [esip4ShiftPoly, ha, hb, ↓reduceIte]
      calc (binarySubsetPoly a.1 + X ^ w) + (binarySubsetPoly b.1 + X ^ w)
          = (binarySubsetPoly a.1 + binarySubsetPoly b.1) + (X ^ w + X ^ w) := by ring
        _ = binarySubsetPoly a.1 + binarySubsetPoly b.1 := by
            rw [CharTwo.add_self_eq_zero, add_zero]
    rw [hsum]
    refine isUnit_basePolyMk_of_degree_lt_minIrredDeg ?_ ?_
    · intro h0
      have heq : binarySubsetPoly a.1 = binarySubsetPoly b.1 :=
        eq_of_sub_eq_zero (by simpa [sub_eq_add_neg, CharTwo.neg_eq] using h0)
      exact hab (Fin.ext (binarySubsetPoly_injective heq))
    · exact lt_of_le_of_lt (degree_add_le _ _)
        (lt_of_lt_of_le (max_lt (degree_binarySubsetPoly_lt ha) (degree_binarySubsetPoly_lt hb))
          (WithBot.coe_le_coe.mpr (hn₁.trans hw_min.le)))
  · have hsum : esip4ShiftPoly n₁ w a + esip4ShiftPoly n₁ w b =
        binarySubsetPoly a.1 + X ^ w := by
      simp [esip4ShiftPoly, ha, hb]
    rw [hsum]
    have hdeg_a : (binarySubsetPoly a.1).degree < (w : WithBot ℕ) :=
      lt_of_lt_of_le (degree_binarySubsetPoly_lt ha) (WithBot.coe_le_coe.mpr hn₁)
    have hnz : binarySubsetPoly a.1 + X ^ w ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff w) h0
      rw [coeff_add, coeff_eq_zero_of_degree_lt hdeg_a, zero_add, coeff_X_pow_self, coeff_zero]
        at hc
      exact one_ne_zero hc
    have hdeg : (binarySubsetPoly a.1 + X ^ w).degree < (minIrredDeg p : WithBot ℕ) :=
      lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_lt_of_le hdeg_a (WithBot.coe_le_coe.mpr
        hw_min.le)) (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hw_min))
    exact isUnit_basePolyMk_of_degree_lt_minIrredDeg hnz hdeg
  · have hsum : esip4ShiftPoly n₁ w a + esip4ShiftPoly n₁ w b =
        binarySubsetPoly b.1 + X ^ w := by
      simp [esip4ShiftPoly, ha, hb]
    rw [hsum]
    have hdeg_b : (binarySubsetPoly b.1).degree < (w : WithBot ℕ) :=
      lt_of_lt_of_le (degree_binarySubsetPoly_lt hb) (WithBot.coe_le_coe.mpr hn₁)
    have hnz : binarySubsetPoly b.1 + X ^ w ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff w) h0
      rw [coeff_add, coeff_eq_zero_of_degree_lt hdeg_b, zero_add, coeff_X_pow_self, coeff_zero]
        at hc
      exact one_ne_zero hc
    have hdeg : (binarySubsetPoly b.1 + X ^ w).degree < (minIrredDeg p : WithBot ℕ) :=
      lt_of_le_of_lt (degree_add_le _ _) (max_lt (lt_of_lt_of_le hdeg_b (WithBot.coe_le_coe.mpr
        hw_min.le)) (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hw_min))
    exact isUnit_basePolyMk_of_degree_lt_minIrredDeg hnz hdeg
  · exfalso; exact hab (Fin.ext (by omega))

private lemma isUnit_esip4ShiftPoly_of_lt {p s n₁ w : ℕ}
    (hn₁ : n₁ ≤ w) (hw_lt : 2 * w < minIrredDeg p)
    {a : Fin (2 ^ n₁ + 1)} (ha : a.1 < 2 ^ n₁) :
    IsUnit (basePolyMk p (2 ^ s) (esip4ShiftPoly n₁ w a)) := by
  have hlt := isUnit_esip4ShiftPoly_diff (s := s) hn₁ hw_lt (a := a)
    (b := ⟨2 ^ n₁, Nat.lt_succ_self _⟩) (Fin.ne_of_lt ha)
  simpa [esip4ShiftPoly] using hlt

private lemma isUnit_esip4_quad_sum {p s n₁ w : ℕ}
    (hp_odd : Odd p) (hn₁ : n₁ ≤ w) (hw_lt : 2 * w < minIrredDeg p)
    {a b : Fin (2 ^ n₁ + 1)} (hab : a ≠ b) :
    let x := fun t : Fin (2 ^ n₁ + 1) ↦
      modBaseRingHom p (2 ^ s) (vandermondeESIP4Node (p * 2 ^ s) (2 ^ s) n₁ w t)
    IsUnit (x a ^ 2 + x a * x b + x b ^ 2) := by
  intro x
  let σ : BasePolyRing p (2 ^ s) := basePolyMk p (2 ^ s) (X ^ (2 ^ s) + 1)
  have hσ : IsUnit σ := isUnit_basePolyMk_X_pow_add_one hp_odd (2 ^ s)
  have hx_eq : ∀ t, x t = σ * basePolyMk p (2 ^ s) (esip4ShiftPoly n₁ w t) := fun t ↦
    modBaseRingHom_vandermondeESIP4Node_eq t
  by_cases ha : a.1 < 2 ^ n₁ <;> by_cases hb : b.1 < 2 ^ n₁
  · have hw_pos : 1 ≤ w := by
      by_contra hw0
      have hwz : w = 0 := by omega
      have hn1z : n₁ = 0 := by omega
      subst hn1z
      omega
    have hda : (binarySubsetPoly a.1).degree < (w : WithBot ℕ) :=
      lt_of_lt_of_le (degree_binarySubsetPoly_lt ha) (WithBot.coe_le_coe.mpr hn₁)
    have hdb : (binarySubsetPoly b.1).degree < (w : WithBot ℕ) :=
      lt_of_lt_of_le (degree_binarySubsetPoly_lt hb) (WithBot.coe_le_coe.mpr hn₁)
    let P : (ZMod 2)[X] :=
      binarySubsetPoly a.1 ^ 2 + binarySubsetPoly a.1 * binarySubsetPoly b.1 +
        binarySubsetPoly b.1 ^ 2 + (binarySubsetPoly a.1 + binarySubsetPoly b.1) * X ^ w +
        X ^ (2 * w)
    have hP_eq : esip4ShiftPoly n₁ w a ^ 2 + esip4ShiftPoly n₁ w a * esip4ShiftPoly n₁ w b +
        esip4ShiftPoly n₁ w b ^ 2 = P := by
      simp only [esip4ShiftPoly, ha, hb, ↓reduceIte, P]
      have hsq : ∀ f : (ZMod 2)[X], (f + X ^ w) ^ 2 = f ^ 2 + X ^ (2 * w) := fun f ↦ by
        rw [add_pow_char _ _ 2, ← pow_mul, mul_comm w 2]
      have h2x : (X ^ (2 * w) : (ZMod 2)[X]) + X ^ (2 * w) = 0 := CharTwo.add_self_eq_zero _
      rw [hsq, hsq]
      linear_combination h2x
    have hfactor : x a ^ 2 + x a * x b + x b ^ 2 = σ ^ 2 * basePolyMk p (2 ^ s) P := by
      rw [hx_eq a, hx_eq b, ← hP_eq, map_add, map_add, map_pow, map_mul, map_pow]
      ring
    have hdeg_front : (binarySubsetPoly a.1 ^ 2 + binarySubsetPoly a.1 * binarySubsetPoly b.1 +
        binarySubsetPoly b.1 ^ 2 +
        (binarySubsetPoly a.1 + binarySubsetPoly b.1) * X ^ w).degree <
        ((2 * w : ℕ) : WithBot ℕ) := by
      refine lt_of_le_of_lt (degree_add_le _ _) (max_lt
        (lt_of_le_of_lt (degree_add_le _ _) (max_lt
          (lt_of_le_of_lt (degree_add_le _ _) (max_lt
            (by rw [sq]; exact degree_mul_lt_two_mul_of_lt hda hda)
            (degree_mul_lt_two_mul_of_lt hda hdb)))
          (by rw [sq]; exact degree_mul_lt_two_mul_of_lt hdb hdb))) ?_)
      have hsum_deg := lt_of_le_of_lt (degree_add_le _ _) (max_lt hda hdb)
      by_cases hs0 : binarySubsetPoly a.1 + binarySubsetPoly b.1 = 0
      · simp only [hs0, zero_mul, degree_zero]; exact WithBot.bot_lt_coe _
      · have hs' : (binarySubsetPoly a.1 + binarySubsetPoly b.1).natDegree < w :=
          (natDegree_lt_iff_degree_lt hs0).mpr hsum_deg
        refine lt_of_le_of_lt (degree_mul_le _ _) ?_
        rw [degree_eq_natDegree hs0, degree_X_pow, ← Nat.cast_add, Nat.cast_lt]
        omega
    have hP_nz : P ≠ 0 := by
      intro h0
      have hc := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff (2 * w)) h0
      dsimp only [P] at hc
      rw [coeff_add, coeff_eq_zero_of_degree_lt hdeg_front, zero_add, coeff_X_pow_self,
        coeff_zero] at hc
      exact one_ne_zero hc
    have hP_deg : P.degree < (minIrredDeg p : WithBot ℕ) :=
      lt_of_le_of_lt (degree_add_le _ _) (max_lt
        (lt_of_lt_of_le hdeg_front (WithBot.coe_le_coe.mpr hw_lt.le))
        (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hw_lt))
    rw [hfactor]
    exact (hσ.pow 2).mul (isUnit_basePolyMk_of_degree_lt_minIrredDeg hP_nz hP_deg)
  · have hb_zero : x b = 0 := by simp [hx_eq b, esip4ShiftPoly, hb]
    rw [hb_zero, mul_zero, add_zero, zero_pow (by decide), add_zero, hx_eq a]
    exact (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt ha)).pow 2
  · have ha_zero : x a = 0 := by simp [hx_eq a, esip4ShiftPoly, ha]
    rw [ha_zero, zero_pow (by decide), zero_mul, zero_add, zero_add, hx_eq b]
    exact (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt hb)).pow 2
  · exfalso; exact hab (Fin.ext (by omega))

private lemma isUnit_esip4_triple_sum {p s n₁ w : ℕ}
    (hp_odd : Odd p) (hn₁ : n₁ ≤ w) (hw_lt : 2 * w < minIrredDeg p)
    {a b c : Fin (2 ^ n₁ + 1)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let x := fun t : Fin (2 ^ n₁ + 1) ↦
      modBaseRingHom p (2 ^ s) (vandermondeESIP4Node (p * 2 ^ s) (2 ^ s) n₁ w t)
    IsUnit (x a + x b + x c) := by
  intro x
  let σ : BasePolyRing p (2 ^ s) := basePolyMk p (2 ^ s) (X ^ (2 ^ s) + 1)
  have hσ : IsUnit σ := isUnit_basePolyMk_X_pow_add_one hp_odd (2 ^ s)
  have hx_eq : ∀ t, x t = σ * basePolyMk p (2 ^ s) (esip4ShiftPoly n₁ w t) := fun t ↦
    modBaseRingHom_vandermondeESIP4Node_eq t
  have hpair : ∀ u v : Fin (2 ^ n₁ + 1), u ≠ v → IsUnit (x u + x v) := fun u v huv ↦ by
    rw [hx_eq u, hx_eq v, ← mul_add, ← map_add]
    exact hσ.mul (isUnit_esip4ShiftPoly_diff hn₁ hw_lt huv)
  by_cases ha : a.1 < 2 ^ n₁
  · by_cases hb : b.1 < 2 ^ n₁
    · by_cases hc : c.1 < 2 ^ n₁
      · have hda : (binarySubsetPoly a.1).degree < (w : WithBot ℕ) :=
          lt_of_lt_of_le (degree_binarySubsetPoly_lt ha) (WithBot.coe_le_coe.mpr hn₁)
        have hdb : (binarySubsetPoly b.1).degree < (w : WithBot ℕ) :=
          lt_of_lt_of_le (degree_binarySubsetPoly_lt hb) (WithBot.coe_le_coe.mpr hn₁)
        have hdc : (binarySubsetPoly c.1).degree < (w : WithBot ℕ) :=
          lt_of_lt_of_le (degree_binarySubsetPoly_lt hc) (WithBot.coe_le_coe.mpr hn₁)
        let Q : (ZMod 2)[X] :=
          (binarySubsetPoly a.1 + binarySubsetPoly b.1 + binarySubsetPoly c.1) + X ^ w
        have hsum_eq : x a + x b + x c = σ * basePolyMk p (2 ^ s) Q := by
          rw [hx_eq a, hx_eq b, hx_eq c]
          have h2xw : (X ^ w : (ZMod 2)[X]) + X ^ w = 0 := CharTwo.add_self_eq_zero _
          have hpoly : esip4ShiftPoly n₁ w a + esip4ShiftPoly n₁ w b + esip4ShiftPoly n₁ w c = Q :=
            by simp only [esip4ShiftPoly, ha, hb, hc, ↓reduceIte, Q]; linear_combination h2xw
          rw [← hpoly, map_add, map_add]; ring
        have hd_front : (binarySubsetPoly a.1 + binarySubsetPoly b.1 +
            binarySubsetPoly c.1).degree < (w : WithBot ℕ) :=
          lt_of_le_of_lt (degree_add_le _ _)
            (max_lt (lt_of_le_of_lt (degree_add_le _ _) (max_lt hda hdb)) hdc)
        have hQ_nz : Q ≠ 0 := by
          intro h0
          have hc0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff w) h0
          dsimp only [Q] at hc0
          rw [coeff_add, coeff_eq_zero_of_degree_lt hd_front, zero_add, coeff_X_pow_self,
            coeff_zero] at hc0
          exact one_ne_zero hc0
        have hw_min : w < minIrredDeg p := by omega
        have hQ_deg : Q.degree < (minIrredDeg p : WithBot ℕ) :=
          lt_of_le_of_lt (degree_add_le _ _) (max_lt
            (lt_of_lt_of_le hd_front (WithBot.coe_le_coe.mpr hw_min.le))
            (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hw_min))
        rw [hsum_eq]
        exact hσ.mul (isUnit_basePolyMk_of_degree_lt_minIrredDeg hQ_nz hQ_deg)
      · have hc0 : x c = 0 := by simp [hx_eq c, esip4ShiftPoly, hc]
        rw [hc0, add_zero]; exact hpair a b hab
    · have hb0 : x b = 0 := by simp [hx_eq b, esip4ShiftPoly, hb]
      rw [hb0, add_zero]; exact hpair a c hac
  · have ha0 : x a = 0 := by simp [hx_eq a, esip4ShiftPoly, ha]
    rw [ha0, zero_add]; exact hpair b c hbc

private lemma isUnit_esip4_pair_prod_sum {p s n₁ w : ℕ}
    (hp_odd : Odd p) (hn₁ : n₁ ≤ w) (hw_lt : 2 * w < minIrredDeg p)
    {a b c : Fin (2 ^ n₁ + 1)} (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    let x := fun t : Fin (2 ^ n₁ + 1) ↦
      modBaseRingHom p (2 ^ s) (vandermondeESIP4Node (p * 2 ^ s) (2 ^ s) n₁ w t)
    IsUnit (x a * x b + x a * x c + x b * x c) := by
  intro x
  let σ : BasePolyRing p (2 ^ s) := basePolyMk p (2 ^ s) (X ^ (2 ^ s) + 1)
  have hσ : IsUnit σ := isUnit_basePolyMk_X_pow_add_one hp_odd (2 ^ s)
  have hx_eq : ∀ t, x t = σ * basePolyMk p (2 ^ s) (esip4ShiftPoly n₁ w t) := fun t ↦
    modBaseRingHom_vandermondeESIP4Node_eq t
  by_cases ha : a.1 < 2 ^ n₁ <;> by_cases hb : b.1 < 2 ^ n₁ <;> by_cases hc : c.1 < 2 ^ n₁
  · have hda : (binarySubsetPoly a.1).degree < (w : WithBot ℕ) :=
      lt_of_lt_of_le (degree_binarySubsetPoly_lt ha) (WithBot.coe_le_coe.mpr hn₁)
    have hdb : (binarySubsetPoly b.1).degree < (w : WithBot ℕ) :=
      lt_of_lt_of_le (degree_binarySubsetPoly_lt hb) (WithBot.coe_le_coe.mpr hn₁)
    have hdc : (binarySubsetPoly c.1).degree < (w : WithBot ℕ) :=
      lt_of_lt_of_le (degree_binarySubsetPoly_lt hc) (WithBot.coe_le_coe.mpr hn₁)
    let Q : (ZMod 2)[X] :=
      (binarySubsetPoly a.1 * binarySubsetPoly b.1 +
        binarySubsetPoly a.1 * binarySubsetPoly c.1 +
        binarySubsetPoly b.1 * binarySubsetPoly c.1) + X ^ (2 * w)
    have hsum_eq : x a * x b + x a * x c + x b * x c = σ ^ 2 * basePolyMk p (2 ^ s) Q := by
      have hpoly : esip4ShiftPoly n₁ w a * esip4ShiftPoly n₁ w b +
          esip4ShiftPoly n₁ w a * esip4ShiftPoly n₁ w c +
          esip4ShiftPoly n₁ w b * esip4ShiftPoly n₁ w c = Q := by
        simp only [esip4ShiftPoly, ha, hb, hc, ↓reduceIte, Q]
        have h2a : (binarySubsetPoly a.1 + binarySubsetPoly b.1 + binarySubsetPoly c.1) * X ^ w +
            (binarySubsetPoly a.1 + binarySubsetPoly b.1 + binarySubsetPoly c.1) * X ^ w = 0 :=
          CharTwo.add_self_eq_zero _
        have h2w : (X ^ (2 * w) : (ZMod 2)[X]) + X ^ (2 * w) = 0 := CharTwo.add_self_eq_zero _
        have hx2 : (X ^ w : (ZMod 2)[X]) * X ^ w = X ^ (2 * w) := by
          rw [← pow_add, two_mul]
        linear_combination h2a + h2w - 3 * hx2
      rw [hx_eq a, hx_eq b, hx_eq c, ← hpoly, map_add, map_add, map_mul, map_mul, map_mul]
      ring
    have hd_front : (binarySubsetPoly a.1 * binarySubsetPoly b.1 +
        binarySubsetPoly a.1 * binarySubsetPoly c.1 +
        binarySubsetPoly b.1 * binarySubsetPoly c.1).degree < ((2 * w : ℕ) : WithBot ℕ) :=
      lt_of_le_of_lt (degree_add_le _ _) (max_lt
        (lt_of_le_of_lt (degree_add_le _ _) (max_lt
          (degree_mul_lt_two_mul_of_lt hda hdb)
          (degree_mul_lt_two_mul_of_lt hda hdc)))
        (degree_mul_lt_two_mul_of_lt hdb hdc))
    have hQ_nz : Q ≠ 0 := by
      intro h0
      have hc0 := congrArg (fun f : (ZMod 2)[X] ↦ f.coeff (2 * w)) h0
      dsimp only [Q] at hc0
      rw [coeff_add, coeff_eq_zero_of_degree_lt hd_front, zero_add, coeff_X_pow_self,
        coeff_zero] at hc0
      exact one_ne_zero hc0
    have hQ_deg : Q.degree < (minIrredDeg p : WithBot ℕ) :=
      lt_of_le_of_lt (degree_add_le _ _) (max_lt
        (lt_of_lt_of_le hd_front (WithBot.coe_le_coe.mpr hw_lt.le))
        (by rw [degree_X_pow]; exact WithBot.coe_lt_coe.mpr hw_lt))
    rw [hsum_eq]
    exact (hσ.pow 2).mul (isUnit_basePolyMk_of_degree_lt_minIrredDeg hQ_nz hQ_deg)
  · have hc0 : x c = 0 := by simp [hx_eq c, esip4ShiftPoly, hc]
    rw [hc0, mul_zero, mul_zero, add_zero, add_zero, hx_eq a, hx_eq b]
    exact (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt ha)).mul
      (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt hb))
  · have hb0 : x b = 0 := by simp [hx_eq b, esip4ShiftPoly, hb]
    rw [hb0, mul_zero, zero_mul, add_zero, zero_add, hx_eq a, hx_eq c]
    exact (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt ha)).mul
      (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt hc))
  · exfalso; exact hbc (Fin.ext (by omega))
  · have ha0 : x a = 0 := by simp [hx_eq a, esip4ShiftPoly, ha]
    rw [ha0, zero_mul, zero_mul, zero_add, zero_add, hx_eq b, hx_eq c]
    exact (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt hb)).mul
      (hσ.mul (isUnit_esip4ShiftPoly_of_lt hn₁ hw_lt hc))
  · exfalso; exact hac (Fin.ext (by omega))
  · exfalso; exact hab (Fin.ext (by omega))
  · exfalso; exact hab (Fin.ext (by omega))

/-- **Construction 3** over $\mathbb{R}_{p,\tau}$: for odd $p > 1$,
$\tau = 2^s$, $w = \lfloor (\lambda - 1)/2 \rfloor$, and $n_1 \le w$, `esipCode p τ 4 (2 ^ n₁ + 1)
(vandermondeESIP4Matrix (p * τ) τ n₁ w)` is a $(2^{n_1} + 4, 2^{n_1})$ MDS code over
$\mathbb{R}_{p,\tau}$. -/
theorem isMDSRingCode_vandermondeESIP4 {p τ s n₁ w : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hw : w = (minIrredDeg p - 1) / 2)
    (hn₁ : n₁ ≤ w) :
    IsMDSRingCode
      (esipCode p τ 4 (2 ^ n₁ + 1) (vandermondeESIP4Matrix (p * τ) τ n₁ w)) (2 ^ n₁) := by
  subst hτ
  have h_min : 2 ≤ minIrredDeg p := two_le_minIrredDeg hp1 hp_odd
  have hw_lt : 2 * w < minIrredDeg p := by omega
  have hsub4 : (2 ^ n₁ + 1) + 4 - 1 = 2 ^ n₁ + 4 := by
    rw [Nat.add_assoc, Nat.add_sub_assoc (by decide : 1 ≤ 1 + 4)]
  have h4le : 4 ≤ (2 ^ n₁ + 1) + 4 - 1 := hsub4 ▸ Nat.le_add_left 4 (2 ^ n₁)
  have hring : IsMDSRingCode
      (esipCode p (2 ^ s) 4 (2 ^ n₁ + 1) (vandermondeESIP4Matrix (p * 2 ^ s) (2 ^ s) n₁ w))
      ((2 ^ n₁ + 1) + 4 - 1 - 4) := by
    rw [esipCode_def, isMDSRingCode_ringCheckedCode_iff_isUnit_det (by omega)
      (Nat.two_pow_pos s) h4le]
    intro f
    rw [map_modBaseRingHom_esipMatrix]
    refine isUnit_det_appendTailIdentity_submatrix (by omega) (by omega) _ ?_ f
    intro ℓ hℓ1 hℓ4 rowEmb colEmb hrow0
    let x : Fin ℓ → BasePolyRing p (2 ^ s) := fun b ↦
      modBaseRingHom p (2 ^ s) (vandermondeESIP4Node (p * 2 ^ s) (2 ^ s) n₁ w (colEmb b))
    have hx_diff : ∀ a b : Fin ℓ, a ≠ b → IsUnit (x a - x b) := fun a b hab ↦ by
      rw [sub_eq_add_neg, basePolyRing_neg_eq]
      dsimp only [x]
      rw [modBaseRingHom_vandermondeESIP4Node_eq, modBaseRingHom_vandermondeESIP4Node_eq,
        ← mul_add, ← map_add]
      exact (isUnit_basePolyMk_X_pow_add_one hp_odd (2 ^ s)).mul
        (isUnit_esip4ShiftPoly_diff hn₁ hw_lt (fun h ↦ hab (colEmb.injective h)))
    have hmat : (Matrix.of fun a b ↦
        ((vandermondeESIP4Matrix (p * 2 ^ s) (2 ^ s) n₁ w).map (modBaseRingHom p (2 ^ s)))
          (rowEmb a) (colEmb b)) =
        Matrix.of fun a b ↦ x b ^ (rowEmb a).1 := by
      ext a b; simp [x, vandermondeESIP4Matrix_apply]
    rw [hmat]
    interval_cases ℓ
    · have h1 : (Matrix.of fun a b : Fin 1 ↦ x b ^ (rowEmb a).1).det = 1 := by
        have hr0 : (rowEmb 0).1 = 0 := congrArg Fin.val hrow0
        simp [hr0]
      rw [h1]; exact isUnit_one
    · have hr0 : (rowEmb 0).1 = 0 := congrArg Fin.val hrow0
      have hlt01 : (rowEmb 0).1 < (rowEmb 1).1 := rowEmb.strictMono (by decide : (0 : Fin 2) < 1)
      have hr1_lt : (rowEmb 1).1 < 4 := (rowEmb 1).2
      have hr1_cases : (rowEmb 1).1 = 1 ∨ (rowEmb 1).1 = 2 ∨ (rowEmb 1).1 = 3 := by omega
      rcases hr1_cases with hr1 | hr1 | hr1
      · have hdet : (Matrix.of fun a b : Fin 2 ↦ x b ^ (rowEmb a).1).det = x 1 - x 0 := by
          rw [Matrix.det_fin_two]; simp [hr0, hr1]
        rw [hdet]; exact hx_diff 1 0 (by decide)
      · have hdet : (Matrix.of fun a b : Fin 2 ↦ x b ^ (rowEmb a).1).det =
            (x 1 - x 0) * (x 1 - x 0) := by
          rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Fin.isValue, hr0, pow_zero, hr1,
            one_mul]
          have h2 : (2 : BasePolyRing p (2 ^ s)) = 0 :=
            one_add_one_eq_two.symm.trans (basePolyRing_add_self 1)
          linear_combination (x 1 * x 0 - x 0 ^ 2) * h2
        rw [hdet]; exact (hx_diff 1 0 (by decide)).mul (hx_diff 1 0 (by decide))
      · have hdet : (Matrix.of fun a b : Fin 2 ↦ x b ^ (rowEmb a).1).det =
            (x 1 - x 0) * (x 0 ^ 2 + x 0 * x 1 + x 1 ^ 2) := by
          rw [Matrix.det_fin_two]; simp only [Matrix.of_apply, Fin.isValue, hr0, pow_zero, hr1,
            one_mul]
          ring
        rw [hdet]
        exact (hx_diff 1 0 (by decide)).mul
          (isUnit_esip4_quad_sum hp_odd hn₁ hw_lt (fun h ↦ (by decide : (0 : Fin 2) ≠ 1)
            (colEmb.injective h)))
    · have hr0 : (rowEmb 0).1 = 0 := congrArg Fin.val hrow0
      have hlt01 : (rowEmb 0).1 < (rowEmb 1).1 := rowEmb.strictMono (by decide : (0 : Fin 3) < 1)
      have hlt12 : (rowEmb 1).1 < (rowEmb 2).1 := rowEmb.strictMono (by decide : (1 : Fin 3) < 2)
      have hr2_lt : (rowEmb 2).1 < 4 := (rowEmb 2).2
      have h3_cases : ((rowEmb 1).1 = 1 ∧ (rowEmb 2).1 = 2) ∨
          ((rowEmb 1).1 = 1 ∧ (rowEmb 2).1 = 3) ∨
          ((rowEmb 1).1 = 2 ∧ (rowEmb 2).1 = 3) := by omega
      have hvand_unit : IsUnit ((x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1)) :=
        ((hx_diff 1 0 (by decide)).mul (hx_diff 2 0 (by decide))).mul (hx_diff 2 1 (by decide))
      rcases h3_cases with ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩ | ⟨hr1, hr2⟩
      · have hdet : (Matrix.of fun a b : Fin 3 ↦ x b ^ (rowEmb a).1).det =
            (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) := by
          rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Fin.isValue, hr0, pow_zero, hr1,
            pow_one, hr2]
          ring
        rw [hdet]; exact hvand_unit
      · have hdet : (Matrix.of fun a b : Fin 3 ↦ x b ^ (rowEmb a).1).det =
            (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) * (x 0 + x 1 + x 2) := by
          rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Fin.isValue, hr0, pow_zero, hr1,
            pow_one, hr2]
          ring
        rw [hdet]
        exact hvand_unit.mul (isUnit_esip4_triple_sum hp_odd hn₁ hw_lt
          (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (colEmb.injective h))
          (fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (colEmb.injective h))
          (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (colEmb.injective h)))
      · have hdet : (Matrix.of fun a b : Fin 3 ↦ x b ^ (rowEmb a).1).det =
            (x 1 - x 0) * (x 2 - x 0) * (x 2 - x 1) * (x 0 * x 1 + x 0 * x 2 + x 1 * x 2) := by
          rw [Matrix.det_fin_three]; simp only [Matrix.of_apply, Fin.isValue, hr0, pow_zero, hr1,
            hr2]
          ring
        rw [hdet]
        exact hvand_unit.mul (isUnit_esip4_pair_prod_sum hp_odd hn₁ hw_lt
          (fun h ↦ (by decide : (0 : Fin 3) ≠ 1) (colEmb.injective h))
          (fun h ↦ (by decide : (0 : Fin 3) ≠ 2) (colEmb.injective h))
          (fun h ↦ (by decide : (1 : Fin 3) ≠ 2) (colEmb.injective h)))
    · have hrow_id : ∀ a : Fin 4, (rowEmb a).1 = a.1 := by
        have h01 := rowEmb.strictMono (by decide : (0 : Fin 4) < 1)
        have h12 := rowEmb.strictMono (by decide : (1 : Fin 4) < 2)
        have h23 := rowEmb.strictMono (by decide : (2 : Fin 4) < 3)
        have h3 : (rowEmb 3).1 < 4 := (rowEmb 3).2
        intro a; fin_cases a <;> simp <;> omega
      have hvand : (Matrix.of fun a b : Fin 4 ↦ x b ^ (rowEmb a).1) = (Matrix.vandermonde x)ᵀ := by
        ext a b; simp [Matrix.vandermonde_apply, hrow_id a]
      rw [hvand, Matrix.det_transpose, Matrix.det_vandermonde, IsUnit.prod_univ_iff]
      intro i; rw [IsUnit.prod_iff]; intro j hj
      exact hx_diff j i (Finset.mem_Ioi.mp hj).ne'
  simpa [show (2 ^ n₁ + 1) + 4 - 1 - 4 = 2 ^ n₁ by rw [hsub4, Nat.add_sub_cancel]] using hring

/-- **Construction 3** (`\label{cons:3}`, `main_arxiv.tex:950-1008`): for odd $p > 1$,
$\tau = 2^s$, $w = \lfloor (\lambda - 1)/2 \rfloor$, and $n_1 \le w$,
`V-ESIP(2^{n_1} + 1, 4, m = pτ, H')` is a binary $(2^{n_1} + 4, 2^{n_1})$ MDS array code. -/
theorem isMDSArrayCode_vesipCode_vandermonde_four {p τ s n₁ w : ℕ}
    (hp1 : 1 < p) (hp_odd : Odd p) (hτ : τ = 2 ^ s) (hw : w = (minIrredDeg p - 1) / 2)
    (hn₁ : n₁ ≤ w) :
    TauCeti.IsMDSArrayCode
      (vesipCode (p * τ) τ 4 (2 ^ n₁ + 1) (vandermondeESIP4Matrix (p * τ) τ n₁ w))
      (2 ^ n₁) := by
  subst hτ
  have hτ_pos : 0 < 2 ^ s := Nat.two_pow_pos s
  let _ : NeZero (p * 2 ^ s) := ⟨Nat.mul_ne_zero (by omega) hτ_pos.ne'⟩
  have hn2 : 2 ≤ 2 ^ n₁ + 1 := Nat.succ_le_succ Nat.one_le_two_pow
  have hmds : TauCeti.IsMDSArrayCode
      (vesipCode (p * 2 ^ s) (2 ^ s) 4 (2 ^ n₁ + 1)
        (vandermondeESIP4Matrix (p * 2 ^ s) (2 ^ s) n₁ w))
      ((2 ^ n₁ + 1) - 1) := by
    refine isMDSArrayCode_vesipCode_of_row_zero_one (by omega) hτ_pos (by omega) hn2 _
      (fun j ↦ by simp [vandermondeESIP4Matrix_apply])
      (by
        rw [Nat.add_sub_cancel]
        exact isMDSRingCode_vandermondeESIP4 hp1 hp_odd rfl hw hn₁) ?_
    intro i hi j k _
    have hdvd : ∀ t : Fin (2 ^ n₁ + 1), (X ^ (2 ^ s) + 1 : (ZMod 2)[X]) ∣
        @auxToPoly (p * 2 ^ s) ⟨Nat.mul_ne_zero (by omega) hτ_pos.ne'⟩
          (vandermondeESIP4Matrix (p * 2 ^ s) (2 ^ s) n₁ w i t) := by
      intro t
      rw [vandermondeESIP4Matrix_apply]
      by_cases ht : t.1 < 2 ^ n₁
      · rw [vandermondeESIP4Node_of_lt _ _ _ _ ht, ← map_pow, mul_pow]
        obtain ⟨m, hm⟩ := Nat.exists_eq_add_of_le' hi
        rw [hm]
        have hfac : ((binarySubsetPoly t.1 + X ^ w) ^ (m + 1) * (1 + X ^ (2 ^ s)) ^ (m + 1) :
              (ZMod 2)[X]) =
            (X ^ (2 ^ s) + 1) *
              ((binarySubsetPoly t.1 + X ^ w) ^ (m + 1) * (1 + X ^ (2 ^ s)) ^ m) := by
          rw [pow_succ', add_comm 1 (X ^ (2 ^ s))]; ring
        exact (div_X_pow_add_one_auxToPoly_iff (dvd_mul_left (2 ^ s) p) _ rfl).mpr
          ⟨_, by rw [hfac]⟩
      · rw [vandermondeESIP4Node_of_ge _ _ _ _ ht, zero_pow (by omega : i.1 ≠ 0), map_zero]
        exact dvd_zero _
    change (X ^ (2 ^ s) + 1 : (ZMod 2)[X]) ∣
      auxToPoly (p * 2 ^ s) (vandermondeESIP4Matrix (p * 2 ^ s) (2 ^ s) n₁ w i j +
        vandermondeESIP4Matrix (p * 2 ^ s) (2 ^ s) n₁ w i k)
    rw [map_add]
    exact dvd_add (hdvd j) (hdvd k)
  simpa [Nat.add_sub_cancel] using hmds

/-- The rightmost $4 \times 4$ block of `esipMatrix (vandermondeESIP4Matrix m τ n₁ w)` over
$\mathbb{R}$ is the identity matrix $I_4$ (`main_arxiv.tex:957, 1199`). -/
theorem esipMatrix_vandermondeESIP4_right_eq_one (m τ n₁ w : ℕ) (i k : Fin 4) :
    esipMatrix (vandermondeESIP4Matrix m τ n₁ w) i ⟨2 ^ n₁ + k.1, by omega⟩ =
      if i = k then 1 else 0 := by
  rw [esipMatrix_def]
  by_cases hk0 : k.1 = 0
  · have hk : k = 0 := Fin.ext hk0; subst hk
    rw [appendTailIdentity_apply_left _ _ (by omega : 2 ^ n₁ + 0 < 2 ^ n₁ + 1),
      vandermondeESIP4Matrix_apply,
      vandermondeESIP4Node_of_ge _ _ _ _ (by dsimp only; omega)]
    by_cases hi0 : i = 0
    · subst hi0; simp
    · have hi_ne : i.1 ≠ 0 := fun h ↦ hi0 (Fin.ext h)
      simp [hi0, zero_pow hi_ne]
  · rw [appendTailIdentity_apply_right _ _ (by omega : ¬ 2 ^ n₁ + k.1 < 2 ^ n₁ + 1)]
    have heq : i.1 = (2 ^ n₁ + k.1 - (2 ^ n₁ + 1)) + 1 ↔ i = k := by
      rw [Fin.ext_iff]; omega
    simp [heq]

/-- **Systematicity of Construction 3** (`main_arxiv.tex:957, 1199`): a binary array `x` lies in
`vesipCode m τ 4 (2 ^ n₁ + 1) (vandermondeESIP4Matrix m τ n₁ w)` if and only if each of its last
`4` parity columns (`2 ^ n₁ + i`) is explicitly determined by the `2 ^ n₁` information columns. -/
theorem mem_vesipCode_vandermondeESIP4_iff (m τ n₁ w : ℕ)
    {x : Fin (2 ^ n₁ + 1 + 4 - 1) → Fin (m - τ) → ZMod 2} :
    x ∈ vesipCode m τ 4 (2 ^ n₁ + 1) (vandermondeESIP4Matrix m τ n₁ w) ↔
      ∀ i : Fin 4,
        x ⟨2 ^ n₁ + i.1, by omega⟩ =
          ∑ j : Fin (2 ^ n₁),
            truncCirculant m τ τ (vandermondeESIP4Node m τ n₁ w ⟨j.1, by omega⟩ ^ i.1) *ᵥ
              x ⟨j.1, by omega⟩ := by
  have hmem : x ∈ vesipCode m τ 4 (2 ^ n₁ + 1) (vandermondeESIP4Matrix m τ n₁ w) ↔
      ∀ i : Fin 4, vesip4Syndrome m τ n₁ w x i = 0 := by
    rw [vesipCode_def, TauCeti.mem_arrayCheckedBy_iff]
    constructor
    · intro h i; ext t
      rw [vesip4Syndrome_apply, Pi.zero_apply]
      exact congrFun h (i, t)
    · intro h; ext ⟨i, t⟩
      have ht := congrFun (h i) t
      rw [vesip4Syndrome_apply, Pi.zero_apply] at ht
      exact ht
  rw [hmem]
  refine forall_congr' fun i ↦ ?_
  rw [vesip4Syndrome_eq_add_sum]
  constructor
  · intro h
    have h' := eq_neg_of_add_eq_zero_left h
    ext t; simpa [ZMod.neg_eq_self_mod_two] using congrFun h' t
  · intro h
    rw [h]
    ext t; simp [CharTwo.add_self_eq_zero]

/-- **Systematic encoding isomorphism** for Construction 3 (`main_arxiv.tex:957`): projection to the
first `2 ^ n₁` information columns gives a `ZMod 2`-linear isomorphism onto
`Fin (2 ^ n₁) → Fin (m - τ) → ZMod 2`. -/
noncomputable def vesipCode_vandermondeESIP4_systematic_equiv (m τ n₁ w : ℕ) :
    vesipCode m τ 4 (2 ^ n₁ + 1) (vandermondeESIP4Matrix m τ n₁ w) ≃ₗ[ZMod 2]
      (Fin (2 ^ n₁) → Fin (m - τ) → ZMod 2) where
  toFun c j := c.1 ⟨j.1, by omega⟩
  invFun u :=
    ⟨fun k ↦ if hk : k.1 < 2 ^ n₁ then u ⟨k.1, hk⟩
      else ∑ j : Fin (2 ^ n₁),
        truncCirculant m τ τ
          (vandermondeESIP4Node m τ n₁ w ⟨j.1, by omega⟩ ^ (k.1 - 2 ^ n₁)) *ᵥ u j,
    by
      rw [mem_vesipCode_vandermondeESIP4_iff]
      intro i
      have hnot : ¬ (2 ^ n₁ + i.1) < 2 ^ n₁ := by omega
      simp only [hnot, ↓reduceDIte, Nat.add_sub_cancel_left]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [j.2]⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv c := by
    ext k t
    by_cases hk : k.1 < 2 ^ n₁
    · simp [hk]
    · have hi : k.1 - 2 ^ n₁ < 4 := by omega
      let i : Fin 4 := ⟨k.1 - 2 ^ n₁, hi⟩
      have hk_eq : k = ⟨2 ^ n₁ + i.1, by omega⟩ := Fin.ext (by simp [i]; omega)
      have hmem := (mem_vesipCode_vandermondeESIP4_iff m τ n₁ w).mp c.2 i
      simp only [hk, ↓reduceDIte]
      rw [← hk_eq] at hmem
      rw [hmem]
  right_inv u := by
    ext j t
    simp [j.2]

end Papers.arxiv_2310_08271
