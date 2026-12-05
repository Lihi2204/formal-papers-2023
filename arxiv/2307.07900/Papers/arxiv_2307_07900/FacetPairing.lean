module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Joseph Doolittle, Alex McDonough,
   "Fragmenting any Parallelepiped into a Signed Tiling", arXiv:2307.07900,
   https://arxiv.org/abs/2307.07900, DOI: https://doi.org/10.1007/s00454-024-00664-8. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2307_07900.UpDownProjections

import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Dimension.FreeAndStrongRankCondition
import Papers.arxiv_2307_07900.AverageWeight

/-!
# Facet Pairing, Cramer Kernel Identities, and Single-Point Crossing Invariance

This module formalizes in Lean under standard Lean axioms the second half of Section 5.5 of Joseph
Doolittle and Alex McDonough, *Fragmenting any Parallelepiped into a Signed Tiling*
(`arXiv:2307.07900`):

1. **Augmented submatrices, Cramer formula, and kernel proportionality**: `augTopSubmatrix`
   ($[C_\tau(M) \mid \mathbf{w}']$), `augBotSubmatrix`
   ($[\overline{C}_{\widehat{\gamma}}(M) \mid \mathbf{w}'']$), Cramer formulas for
   $\lambda^{\tau \cup j}_j$ and $\lambda^{\gamma \setminus j}_j$, proportionality to
   `cramerKernelVec`, kernel membership, nonvanishing, and full row rank.
2. **Common projection zonotope covers and double-intersection pairing**: `sameproj_facetGroupTau`,
   `sameproj_facetGroupGamma`, `doubleIntersection_facetGroupTau`,
   `doubleIntersection_facetGroupGamma`, and cancellation of `wsgn * tsgn` over each nondegenerate
   facet group.
3. **Single-point facet crossing invariance (nondegenerate fragment case)**:
   `signedTileCount_add_smul_eq_of_single_facet_crossing_of_forall_isUnit_det`.

## Main declarations

* `Papers.arxiv_2307_07900.augTopSubmatrix`, `augBotSubmatrix`, `lambdaVec_insertTau_eq`,
  `tauKernelVec_eq_smul_cramerKernelVec`, `botSubmatrix_mulVec_tauKernelVec_eq_zero`,
  `tauKernelVec_ne_zero`, `rank_botSubmatrix_complTau_eq`, `lambdaVec_eraseGamma_eq`,
  `gammaKernelVec_eq_smul_cramerKernelVec`, `topSubmatrix_mulVec_gammaKernelVec_eq_zero`,
  `gammaKernelVec_ne_zero`, `rank_topSubmatrix_gamma_eq`
* `Papers.arxiv_2307_07900.sameproj_facetGroupTau`, `sameproj_facetGroupGamma`,
  `doubleIntersection_facetGroupTau`, `sum_wsgn_mul_tsgn_facetGroupTau_eq_zero`,
  `doubleIntersection_facetGroupGamma`, `sum_wsgn_mul_tsgn_facetGroupGamma_eq_zero`
* `Papers.arxiv_2307_07900.` +
  `signedTileCount_add_smul_eq_of_single_facet_crossing_of_forall_isUnit_det`

## Source correspondence

* Section 5.5 -> `augTopSubmatrix`, `augBotSubmatrix`,
  `lambdaVec_insertTau_eq`, `tauKernelVec_eq_smul_cramerKernelVec`,
  `botSubmatrix_mulVec_tauKernelVec_eq_zero`, `lambdaVec_eraseGamma_eq`,
  `gammaKernelVec_eq_smul_cramerKernelVec`, `topSubmatrix_mulVec_gammaKernelVec_eq_zero`
* Section 5.5 (`\label{thm:sameproj}`,
  `\label{thm:1pointconstant}` nondegenerate case) -> `sameproj_facetGroupTau`,
  `sameproj_facetGroupGamma`, `doubleIntersection_facetGroupTau`,
  `doubleIntersection_facetGroupGamma`,
  `signedTileCount_add_smul_eq_of_single_facet_crossing_of_forall_isUnit_det`

## Formalization Notes

* Section 5.5 introduces $\bm{\lambda}^\sigma = S_\sigma(M)^{-1}\mathbf{w}$ under the assumption
  that $S_\sigma(M)$ is invertible, and `\label{thm:sameproj}` and
  `\label{cor:DoubleIntersection}` for an individual group $\mathbf{F}(\mathbf{z}, \tau)$ require
  invertibility of the fragments $S_{\tau \cup \{j\}}(M)$ ($j \in \widehat{\tau}$) in that group:
  when a fragment in the group is singular (e.g. $r = k = 1$, $M = \begin{bmatrix} 1 & 0 \\
  1 & 1 \end{bmatrix}$), its facets are empty and the remaining facets in the single group need not
  cover $Z(\overline{C}_{\widehat{\tau}}(M)) + \widehat{p}_k(M\mathbf{z})$ or pair within that
  group. The general single-point crossing invariance theorem `\label{thm:1pointconstant}` for
  arbitrary invertible $M$ is established unconditionally in `MainTheorem.lean`.
-/

@[expose] public section

open Function Matrix Set

namespace Papers.arxiv_2307_07900

/-! ### 1. Augmented Submatrices, Cramer Formula, and Kernel Membership -/

/-- The `r × r` augmented matrix $[C_\tau(M) \mid \mathbf{w}']$. -/
noncomputable def augTopSubmatrix {r k : ℕ} (_hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) : Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun row (col : Fin r) ↦
    if h : (col : ℕ) < r - 1 then topSubmatrix M τ row ⟨col, h⟩ else wFirst w row
theorem augTopSubmatrix_def {r k : ℕ} (hr : 0 < r) (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (τ : Set.powersetCard (Fin (r + k)) (r - 1)) :
    augTopSubmatrix hr M w τ = Matrix.of fun row (col : Fin r) ↦
      if h : (col : ℕ) < r - 1 then topSubmatrix M τ row ⟨col, h⟩ else wFirst w row := rfl
@[simp, grind =] theorem augTopSubmatrix_apply {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (row col : Fin r) :
    augTopSubmatrix hr M w τ row col =
      if h : (col : ℕ) < r - 1 then topSubmatrix M τ row ⟨col, h⟩ else wFirst w row := rfl

/-- The `k × k` augmented matrix $[\overline{C}_{\widehat{\gamma}}(M) \mid \mathbf{w}'']$. -/
noncomputable def augBotSubmatrix {r k : ℕ} (_hk : 0 < k)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) : Matrix (Fin k) (Fin k) ℝ :=
  Matrix.of fun row (col : Fin k) ↦
    if h : (col : ℕ) < k - 1 then botSubmatrix M (complGamma _hk γ) row ⟨col, h⟩ else wLast w row
theorem augBotSubmatrix_def {r k : ℕ} (hk : 0 < k) (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ)
    (w : Fin (r + k) → ℝ) (γ : Set.powersetCard (Fin (r + k)) (r + 1)) :
    augBotSubmatrix hk M w γ = Matrix.of fun row (col : Fin k) ↦
      if h : (col : ℕ) < k - 1 then botSubmatrix M (complGamma hk γ) row ⟨col, h⟩
      else wLast w row := rfl
@[simp, grind =] theorem augBotSubmatrix_apply {r k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (row col : Fin k) :
    augBotSubmatrix hk M w γ row col =
      if h : (col : ℕ) < k - 1 then botSubmatrix M (complGamma hk γ) row ⟨col, h⟩
      else wLast w row := rfl

theorem disjoint_tau_singleton {r k : ℕ} (hr : 0 < r)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ) :
    Disjoint τ.val ({j} : Finset (Fin (r + k))) :=
  Finset.disjoint_singleton_right.mpr ((mem_complTau hr τ j).mp hj)
theorem disjoint_tau_eraseComplTau {r k : ℕ} (hr : 0 < r)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ) :
    Disjoint τ.val (eraseComplTau hr τ j hj).val :=
  Finset.disjoint_left.mpr fun x hx hxer ↦ by
    rw [val_eraseComplTau] at hxer; exact (mem_complTau hr τ x).mp (Finset.mem_of_mem_erase hxer) hx
theorem disjoint_singleton_eraseComplTau {r k : ℕ} (hr : 0 < r)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ) :
    Disjoint ({j} : Finset (Fin (r + k))) (eraseComplTau hr τ j hj).val :=
  Finset.disjoint_singleton_left.mpr (by rw [val_eraseComplTau]; exact Finset.notMem_erase j _)
theorem disjoint_eraseGamma_complGamma {r k : ℕ} (hk : 0 < k)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ) :
    Disjoint (eraseGamma γ j hj).val (complGamma hk γ).val :=
  Finset.disjoint_left.mpr fun x hxe hxc ↦
    (mem_complGamma hk γ x).mp hxc (Finset.mem_of_mem_erase hxe)
theorem disjoint_eraseGamma_singleton {r k : ℕ} (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (j : Fin (r + k)) (hj : j ∈ γ) :
    Disjoint (eraseGamma γ j hj).val ({j} : Finset (Fin (r + k))) :=
  Finset.disjoint_singleton_right.mpr (Finset.notMem_erase j γ.val)
theorem disjoint_complGamma_singleton {r k : ℕ} (hk : 0 < k)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ) :
    Disjoint (complGamma hk γ).val ({j} : Finset (Fin (r + k))) :=
  Finset.disjoint_singleton_right.mpr (Finset.notMem_compl.mpr hj)

private noncomputable def appendCol {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) (v : Fin n → ℝ) :
    Matrix (Fin n) (Fin (n + 1)) ℝ :=
  Matrix.of fun row (col : Fin (n + 1)) ↦ if h : (col : ℕ) < n then A row ⟨col, h⟩ else v row
private theorem appendCol_submatrix_castSucc {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : (appendCol A v).submatrix id Fin.castSucc = A := by
  ext row col; simp [appendCol, col.isLt]
private theorem appendCol_col_last {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (v : Fin n → ℝ) : (appendCol A v).col (Fin.last n) = v := by ext row; simp [appendCol]

private theorem appendCol_submatrix_castSucc_succAbove {m : ℕ}
    (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ) (B : Matrix (Fin (m + 1)) (Fin m) ℝ)
    (v : Fin (m + 1) → ℝ) (a₀ : Fin (m + 1)) (hAB : A.submatrix id a₀.succAbove = B) :
    (appendCol A v).submatrix id a₀.castSucc.succAbove = Matrix.of fun row (col : Fin (m + 1)) ↦
      if h : (col : ℕ) < m then B row ⟨col, h⟩ else v row := by
  ext row col; simp only [Matrix.submatrix_apply, id_eq, appendCol, Matrix.of_apply]
  by_cases hlt : (col : ℕ) < m
  · have hval : a₀.castSucc.succAbove col = (a₀.succAbove ⟨col, hlt⟩).castSucc := by
      apply Fin.ext; rcases lt_or_ge col a₀ with hc | hc
      · rw [Fin.succAbove_of_castSucc_lt _ _ (Fin.castSucc_lt_castSucc_iff.mpr hc),
          Fin.succAbove_of_castSucc_lt _ _ (hc : (⟨col, hlt⟩ : Fin m).castSucc < a₀)]; rfl
      · rw [Fin.succAbove_of_le_castSucc _ _ (Fin.castSucc_le_castSucc_iff.mpr hc),
          Fin.succAbove_of_le_castSucc _ _ (hc : a₀ ≤ (⟨col, hlt⟩ : Fin m).castSucc)]; rfl
    rw [dite_eq_left hlt, dite_eq_left (by rw [hval]; exact (a₀.succAbove ⟨col, hlt⟩).isLt)]
    have heq := congrFun (congrFun hAB row) ⟨col, hlt⟩
    simp only [Matrix.submatrix_apply, id_eq] at heq; rw [← heq]
    exact congrArg (A row) (Fin.ext (by simpa [Fin.val_castSucc] using congrArg Fin.val hval))
  · have hlast : col = Fin.last m := Fin.ext (by rw [Fin.val_last]; omega)
    subst hlast; rw [dite_eq_right hlt, Fin.succAbove_of_le_castSucc _ _
      (Fin.castSucc_le_castSucc_iff.mpr (Fin.le_last a₀)),
      show (Fin.last m).succ = Fin.last (m + 1) from Fin.ext (by simp), dite_eq_right (by simp)]

private theorem orderEmbOfFin_erase_eq {n m : ℕ} (s : Set.powersetCard (Fin n) (m + 1))
    (j : Fin n) (hj : j ∈ s) (s' : Set.powersetCard (Fin n) m) (hs' : s'.val = s.val.erase j)
    (c : Fin m) : let a₀ : Fin (m + 1) := (s.val.orderIsoOfFin s.prop).symm ⟨j, hj⟩
    s.val.orderEmbOfFin s.prop (a₀.succAbove c) = s'.val.orderEmbOfFin s'.prop c := by
  intro a₀
  have ha₀ : s.val.orderEmbOfFin s.prop a₀ = j :=
    congrArg Subtype.val ((s.val.orderIsoOfFin s.prop).apply_symm_apply ⟨j, hj⟩)
  let f : Fin m ↪o Fin n := OrderEmbedding.ofStrictMono
    (fun i ↦ s.val.orderEmbOfFin s.prop (a₀.succAbove i))
    ((s.val.orderEmbOfFin s.prop).strictMono.comp (Fin.strictMono_succAbove a₀))
  exact congrArg (fun (e : Fin m ↪o Fin n) ↦ e c) <|
    Finset.orderEmbOfFin_unique' (s := s'.val) s'.prop (f := f) fun i ↦ by
      rw [hs', Finset.mem_erase]
      exact ⟨fun h ↦ Fin.succAbove_ne a₀ i
          ((s.val.orderEmbOfFin s.prop).injective (h.trans ha₀.symm)),
        Finset.orderEmbOfFin_mem s.val s.prop (a₀.succAbove i)⟩

private theorem orderEmbOfFin_eq_of_eq {n m : ℕ} {t₁ t₂ : Set.powersetCard (Fin n) m}
    (h : t₁ = t₂) (y : Fin m) :
    t₁.val.orderEmbOfFin t₁.prop y = t₂.val.orderEmbOfFin t₂.prop y := by subst h; rfl

private theorem permOfDisjoint_eq_cycleIcc {n m : ℕ} (s : Set.powersetCard (Fin n) m)
    (j : Fin n) (hj : j ∉ s.val)
    (hd : Disjoint s.val (⟨{j}, Finset.card_singleton j⟩ : Set.powersetCard (Fin n) 1).val) :
    let s' : Set.powersetCard (Fin n) (m + 1) :=
      ⟨insert j s.val, by rw [Set.powersetCard.mem_iff, Finset.card_insert_of_notMem hj, s.prop]⟩
    let a₀ : Fin (m + 1) := (s'.val.orderIsoOfFin s'.prop).symm ⟨j, Finset.mem_insert_self j s.val⟩
    Set.powersetCard.permOfDisjoint hd = Fin.cycleIcc a₀ (Fin.last m) := by
  intro s' a₀; let sj : Set.powersetCard (Fin n) 1 := ⟨{j}, Finset.card_singleton j⟩
  have hdisj : Set.powersetCard.disjUnion hd = s' := Subtype.ext <| by
    ext x; change x ∈ s.val.disjUnion {j} hd ↔ x ∈ insert j s.val
    rw [Finset.disjUnion_eq_union, Finset.union_comm, Finset.singleton_union]
  have ha₀ : s'.val.orderEmbOfFin s'.prop a₀ = j := congrArg Subtype.val
    ((s'.val.orderIsoOfFin s'.prop).apply_symm_apply ⟨j, Finset.mem_insert_self j s.val⟩)
  apply Equiv.ext; intro x; apply (s'.val.orderEmbOfFin s'.prop).injective
  rw [← orderEmbOfFin_eq_of_eq hdisj, Set.powersetCard.orderEmbOfFin_permOfDisjoint s sj hd x]
  rcases lt_or_eq_of_le (Fin.le_last x) with hlt | rfl
  · have hxm : (x : ℕ) < m := Fin.val_lt_last (Fin.ne_of_lt hlt)
    rw [finSumFinEquiv.injective (Fin.ext (by simp) :
        finSumFinEquiv (finSumFinEquiv.symm x) = finSumFinEquiv (Sum.inl ⟨x, hxm⟩)),
      Sum.elim_inl, ← orderEmbOfFin_erase_eq s' j (Finset.mem_insert_self j s.val) s
        (Finset.erase_insert hj).symm ⟨x, hxm⟩]
    congr 1; rcases lt_or_ge x a₀ with hxlt | hxge
    · rw [Fin.succAbove_of_castSucc_lt _ _ (hxlt : (⟨x, hxm⟩ : Fin m).castSucc < a₀),
        Fin.cycleIcc_of_lt hxlt]; rfl
    · rw [Fin.succAbove_of_le_castSucc _ _ (hxge : a₀ ≤ (⟨x, hxm⟩ : Fin m).castSucc),
        Fin.cycleIcc_of_ge_of_lt hxge hlt]; exact Fin.ext (by simp [Fin.val_add_one_of_lt hlt])
  · rw [finSumFinEquiv.injective (Fin.ext (by simp) :
        finSumFinEquiv (finSumFinEquiv.symm (Fin.last m)) = finSumFinEquiv (Sum.inr 0)),
      Sum.elim_inr, Finset.orderEmbOfFin_singleton, Fin.cycleIcc_of_last (Fin.le_last a₀), ha₀]

private theorem sign_threePartPerm_tau {r k : ℕ} (hr : 0 < r)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ)
    (hd₁₂ : Disjoint τ.val ({j} : Finset (Fin (r + k))))
    (hd₁₃ : Disjoint τ.val (eraseComplTau hr τ j hj).val)
    (hd₂₃ : Disjoint ({j} : Finset (Fin (r + k))) (eraseComplTau hr τ j hj).val) :
    Equiv.Perm.sign (threePartPerm (by omega : (r - 1) + 1 + k = r + k)
      τ ⟨{j}, Finset.card_singleton j⟩ (eraseComplTau hr τ j hj) hd₁₂ hd₁₃ hd₂₃) =
      (-1 : ℤˣ) ^ (r - 1 - (((insertTau hr τ j hj).val.orderIsoOfFin
        (insertTau hr τ j hj).prop).symm ⟨j, Finset.mem_insert_self j τ.val⟩ : Fin r).val) *
        Set.powersetCard.sign (insertTau hr τ j hj) := by
  rcases r with _ | m
  · exact absurd hr (lt_irrefl 0)
  let sj : Set.powersetCard (Fin ((m + 1) + k)) 1 := ⟨{j}, Finset.card_singleton j⟩
  have hd₁₂' : Disjoint τ.val sj.val := hd₁₂; rw [sign_threePartPerm]
  have hdisj : Set.powersetCard.disjUnion hd₁₂' = insertTau hr τ j hj := Subtype.ext <| by
    ext x; change x ∈ τ.val.disjUnion {j} hd₁₂ ↔ x ∈ insert j τ.val
    rw [Finset.disjUnion_eq_union, Finset.union_comm, Finset.singleton_union]
  have hperm := permOfDisjoint_eq_cycleIcc τ j ((mem_complTau hr τ j).mp hj) hd₁₂'
  dsimp only at hperm; rw [hdisj, hperm, Fin.sign_cycleIcc_of_le (Fin.le_last _), Fin.val_last]; rfl

private theorem sign_threePartPerm_gamma {r k : ℕ} (hk : 0 < k)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ)
    (hd₁₂ : Disjoint (eraseGamma γ j hj).val (complGamma hk γ).val)
    (hd₁₃ : Disjoint (eraseGamma γ j hj).val ({j} : Finset (Fin (r + k))))
    (hd₂₃ : Disjoint (complGamma hk γ).val ({j} : Finset (Fin (r + k)))) :
    Equiv.Perm.sign (threePartPerm (by omega : r + (k - 1) + 1 = r + k)
      (eraseGamma γ j hj) (complGamma hk γ) ⟨{j}, Finset.card_singleton j⟩ hd₁₂ hd₁₃ hd₂₃) =
      (-1 : ℤˣ) ^ (k - 1 - (((complFragment (eraseGamma γ j hj)).val.orderIsoOfFin
        (complFragment (eraseGamma γ j hj)).prop).symm ⟨j, (mem_complFragment
          (eraseGamma γ j hj) j).mpr (Finset.notMem_erase j γ.val)⟩ : Fin k).val) *
        Set.powersetCard.sign (eraseGamma γ j hj) := by
  rcases k with _ | m
  · exact absurd hk (lt_irrefl 0)
  set σ := eraseGamma γ j hj; set cg := complGamma hk γ; set cs := complFragment σ
  have hmem_cs : j ∈ cs.val := (mem_complFragment σ j).mpr (Finset.notMem_erase j γ.val)
  set b₀ : Fin (m + 1) := (cs.val.orderIsoOfFin cs.prop).symm ⟨j, hmem_cs⟩
  have hb₀ : cs.val.orderEmbOfFin cs.prop b₀ = j :=
    congrArg Subtype.val ((cs.val.orderIsoOfFin cs.prop).apply_symm_apply ⟨j, hmem_cs⟩)
  have hcs_erase : cg.val = cs.val.erase j := by
    ext x; by_cases hxj : x = j <;> simp [cg, cs, σ, hxj, Finset.notMem_compl.mpr hj]
  let sj : Set.powersetCard (Fin (r + (m + 1))) 1 := ⟨{j}, Finset.card_singleton j⟩
  let ψ : Equiv.Perm (Fin (r + (m + 1))) :=
    finSumFinEquiv.permCongr (Equiv.Perm.sumCongr 1 (Fin.cycleIcc b₀ (Fin.last m)))
  have hh : r + ((m + 1) - 1) + 1 = r + (m + 1) := by omega
  have hmul : twoPartPerm rfl σ * ψ = threePartPerm hh σ cg sj hd₁₂ hd₁₃ hd₂₃ := by
    apply Equiv.ext; intro x; rcases hxs : finSumFinEquiv.symm x with a | b
    · have hxa : x = Fin.castAdd (m + 1) a := finSumFinEquiv.symm.injective (hxs.trans (by simp))
      subst hxa; have hψ : ψ (Fin.castAdd (m + 1) a) = Fin.castAdd (m + 1) a := by
        simp [ψ, Equiv.permCongr_apply]
      have hlhs : (twoPartPerm rfl σ * ψ) (Fin.castAdd (m + 1) a) =
          σ.val.orderEmbOfFin σ.prop a := by
        change twoPartPerm rfl σ (ψ (Fin.castAdd (m + 1) a)) = _
        rw [hψ]; exact twoPartPerm_cast_castAdd rfl σ a
      rw [hlhs, show (Fin.castAdd (m + 1) a : Fin (r + (m + 1))) =
        Fin.cast hh (Fin.castAdd 1 (Fin.castAdd ((m + 1) - 1) a)) from
          Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd]), threePartPerm_first]
    · have hxb : x = Fin.natAdd r b := finSumFinEquiv.symm.injective (hxs.trans (by simp))
      subst hxb; have hψ : ψ (Fin.natAdd r b) = Fin.natAdd r (Fin.cycleIcc b₀ (Fin.last m) b) := by
        simp [ψ, Equiv.permCongr_apply, finSumFinEquiv.injective (by simp :
          finSumFinEquiv (finSumFinEquiv.symm (Fin.natAdd r b)) = finSumFinEquiv (Sum.inr b))]
      have hlhs : (twoPartPerm rfl σ * ψ) (Fin.natAdd r b) =
          cs.val.orderEmbOfFin cs.prop (Fin.cycleIcc b₀ (Fin.last m) b) := by
        change twoPartPerm rfl σ (ψ (Fin.natAdd r b)) = _
        rw [hψ]; exact twoPartPerm_cast_natAdd rfl σ (Fin.cycleIcc b₀ (Fin.last m) b)
      rw [hlhs]; rcases lt_or_eq_of_le (Fin.le_last b) with hlt | rfl
      · have hbm : (b : ℕ) < m := Fin.val_lt_last (Fin.ne_of_lt hlt)
        rw [show Fin.natAdd r b = Fin.cast hh (Fin.castAdd 1 (Fin.natAdd r ⟨b, hbm⟩))
            from Fin.ext (by simp), threePartPerm_second,
          ← orderEmbOfFin_erase_eq cs j hmem_cs cg hcs_erase ⟨b, hbm⟩]
        congr 1; rcases lt_or_ge b b₀ with hblt | hbge
        · rw [Fin.succAbove_of_castSucc_lt _ _ (hblt : (⟨b, hbm⟩ : Fin m).castSucc < b₀),
            Fin.cycleIcc_of_lt hblt]; rfl
        · rw [Fin.succAbove_of_le_castSucc _ _ (hbge : b₀ ≤ (⟨b, hbm⟩ : Fin m).castSucc),
            Fin.cycleIcc_of_ge_of_lt hbge hlt]; exact Fin.ext (by simp [Fin.val_add_one_of_lt hlt])
      · rw [show Fin.natAdd r (Fin.last m) = Fin.cast hh (Fin.natAdd (r + ((m + 1) - 1)) 0)
            from Fin.ext (by simp only [Fin.val_cast, Fin.val_natAdd, Fin.val_last,
              Fin.val_zero]; omega), threePartPerm_third, Finset.orderEmbOfFin_singleton,
          Fin.cycleIcc_of_last (Fin.le_last b₀), hb₀]
  have hsign := congrArg Equiv.Perm.sign hmul; rw [Equiv.Perm.sign_mul, sign_twoPartPerm] at hsign
  have hψ_sign : Equiv.Perm.sign ψ = (-1 : ℤˣ) ^ (m - (b₀ : ℕ)) := by
    simp [ψ, Equiv.Perm.sign_permCongr, Equiv.Perm.sign_sumCongr,
      Fin.sign_cycleIcc_of_le (Fin.le_last b₀)]
  rw [hψ_sign, mul_comm] at hsign; exact hsign.symm

private theorem cramer_appendCol_eq {m : ℕ} (A : Matrix (Fin (m + 1)) (Fin (m + 1)) ℝ)
    (B : Matrix (Fin (m + 1)) (Fin m) ℝ) (v sol : Fin (m + 1) → ℝ) (a₀ : Fin (m + 1))
    (hA : IsUnit A.det) (hmul : A *ᵥ sol = v) (hAB : A.submatrix id a₀.succAbove = B) :
    sol a₀ = (-1 : ℝ) ^ (m - (a₀ : ℕ)) * (Matrix.of (fun row (col : Fin (m + 1)) ↦
      if h : (col : ℕ) < m then B row ⟨col, h⟩ else v row)).det / A.det := by
  let V := appendCol A v
  have hcram := cramer_submatrix_succAbove
    (by rw [appendCol_submatrix_castSucc]; exact hA : IsUnit (V.submatrix id Fin.castSucc).det)
    (by rw [appendCol_submatrix_castSucc, appendCol_col_last]; exact hmul) a₀
  rw [appendCol_submatrix_castSucc, appendCol_submatrix_castSucc_succAbove A B v a₀ hAB] at hcram
  simpa using hcram

/-- Cramer formula for $\lambda^{\tau \cup j}_j$. -/
theorem lambdaVec_insertTau_eq {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1)) (j : Fin (r + k)) (hj : j ∈ complTau hr τ)
    (hσ : IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    lambdaVec M w (insertTau hr τ j hj) j =
      ((augTopSubmatrix hr M w τ).det / (topSubmatrix M (insertTau hr τ j hj)).det) *
        (((Equiv.Perm.sign (threePartPerm (by omega : (r - 1) + 1 + k = r + k)
            τ ⟨{j}, Finset.card_singleton j⟩ (eraseComplTau hr τ j hj)
            (disjoint_tau_singleton hr τ j hj) (disjoint_tau_eraseComplTau hr τ j hj)
            (disjoint_singleton_eraseComplTau hr τ j hj)) : ℤ) : ℝ) /
          ((Set.powersetCard.sign (insertTau hr τ j hj) : ℤ) : ℝ)) := by
  rcases r with _ | m
  · exact absurd hr (lt_irrefl 0)
  set σ := insertTau hr τ j hj
  set a₀ : Fin (m + 1) := (σ.val.orderIsoOfFin σ.prop).symm ⟨j, Finset.mem_insert_self j τ.val⟩
  have ha₀ : σ.val.orderEmbOfFin σ.prop a₀ = j := congrArg Subtype.val
    ((σ.val.orderIsoOfFin σ.prop).apply_symm_apply ⟨j, Finset.mem_insert_self j τ.val⟩)
  have hsub : (topSubmatrix M σ).submatrix id a₀.succAbove = topSubmatrix M τ := by
    ext row c; simp only [Matrix.submatrix_apply, id_eq, topSubmatrix_apply]
    rw [orderEmbOfFin_erase_eq σ j (Finset.mem_insert_self j τ.val) τ
      (Finset.erase_insert ((mem_complTau hr τ j).mp hj)).symm c]
  have hcram := cramer_appendCol_eq (topSubmatrix M σ) (topSubmatrix M τ) (wFirst w)
    (lambdaTop M w σ) a₀ (isUnit_det_topSubmatrix_of_fragmentMatrix hσ)
    (topSubmatrix_mulVec_lambdaTop w hσ) hsub
  rw [lambdaTop_apply, ha₀] at hcram
  rw [hcram, sign_threePartPerm_tau hr τ j hj (disjoint_tau_singleton hr τ j hj)
    (disjoint_tau_eraseComplTau hr τ j hj) (disjoint_singleton_eraseComplTau hr τ j hj)]
  push_cast; rw [mul_div_cancel_right₀ _ (by exact_mod_cast (Set.powersetCard.sign σ).ne_zero)]
  change _ = (augTopSubmatrix hr M w τ).det / _ * _
  rw [show (Matrix.of fun row (col : Fin (m + 1)) ↦
      if h : (col : ℕ) < m then topSubmatrix M τ row ⟨col, h⟩ else wFirst w row) =
    augTopSubmatrix hr M w τ from rfl]; ring

/-- Symmetric Cramer formula for $\lambda^{\gamma \setminus j}_j$ (`0 < k`). -/
theorem lambdaVec_eraseGamma_eq {r k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1)) (j : Fin (r + k)) (hj : j ∈ γ)
    (hσ : IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    lambdaVec M w (eraseGamma γ j hj) j =
      ((augBotSubmatrix hk M w γ).det /
          (botSubmatrix M (complFragment (eraseGamma γ j hj))).det) *
        (((Equiv.Perm.sign (threePartPerm (by omega : r + (k - 1) + 1 = r + k)
            (eraseGamma γ j hj) (complGamma hk γ) ⟨{j}, Finset.card_singleton j⟩
            (disjoint_eraseGamma_complGamma hk γ j hj) (disjoint_eraseGamma_singleton γ j hj)
            (disjoint_complGamma_singleton hk γ j hj)) : ℤ) : ℝ) /
          ((Set.powersetCard.sign (eraseGamma γ j hj) : ℤ) : ℝ)) := by
  rcases k with _ | m
  · exact absurd hk (lt_irrefl 0)
  set σ := eraseGamma γ j hj; set cs := complFragment σ; set cg := complGamma hk γ
  have hmem_cs : j ∈ cs.val := (mem_complFragment σ j).mpr (Finset.notMem_erase j γ.val)
  set b₀ : Fin (m + 1) := (cs.val.orderIsoOfFin cs.prop).symm ⟨j, hmem_cs⟩
  have hb₀ : cs.val.orderEmbOfFin cs.prop b₀ = j :=
    congrArg Subtype.val ((cs.val.orderIsoOfFin cs.prop).apply_symm_apply ⟨j, hmem_cs⟩)
  have hcs_erase : cg.val = cs.val.erase j := by
    ext x; by_cases hxj : x = j <;> simp [cg, cs, σ, hxj, Finset.notMem_compl.mpr hj]
  have hsub : (botSubmatrix M cs).submatrix id b₀.succAbove = botSubmatrix M cg := by
    ext row c; simp only [Matrix.submatrix_apply, id_eq, botSubmatrix_apply]
    rw [orderEmbOfFin_erase_eq cs j hmem_cs cg hcs_erase c]
  have hcram := cramer_appendCol_eq (botSubmatrix M cs) (botSubmatrix M cg) (wLast w)
    (lambdaBot M w σ) b₀ (isUnit_det_botSubmatrix_of_fragmentMatrix hσ)
    (botSubmatrix_mulVec_lambdaBot w hσ) hsub
  rw [lambdaBot_apply, hb₀] at hcram
  rw [hcram, sign_threePartPerm_gamma hk γ j hj (disjoint_eraseGamma_complGamma hk γ j hj)
    (disjoint_eraseGamma_singleton γ j hj) (disjoint_complGamma_singleton hk γ j hj)]
  push_cast; rw [mul_div_cancel_right₀ _ (by exact_mod_cast (Set.powersetCard.sign σ).ne_zero)]
  change _ = (augBotSubmatrix hk M w γ).det / _ * _
  rw [show (Matrix.of fun row (col : Fin (m + 1)) ↦
      if h : (col : ℕ) < m then botSubmatrix M cg row ⟨col, h⟩ else wLast w row) =
    augBotSubmatrix hk M w γ from rfl]; ring

private theorem card_fin_filter_lt_eq {m : ℕ} (a : Fin m) :
    (Finset.univ.filter (· < a)).card = (a : ℕ) := by
  trans (Finset.range (a : ℕ)).card
  · exact Finset.card_bij (fun c _ ↦ (c : ℕ))
      (fun _ hc ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hc).2)
      (fun _ _ _ _ h ↦ Fin.ext h) (fun x hx ↦ ⟨⟨x, lt_trans (Finset.mem_range.mp hx) a.isLt⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, Finset.mem_range.mp hx⟩, rfl⟩)
  · exact Finset.card_range (a : ℕ)

private theorem val_orderIsoOfFin_symm_eq_card_filter_lt {n m : ℕ}
    (s : Set.powersetCard (Fin n) m) {j : Fin n} (hj : j ∈ s.val) :
    ((s.val.orderIsoOfFin s.prop).symm ⟨j, hj⟩ : ℕ) = (s.val.filter (· < j)).card := by
  set a := (s.val.orderIsoOfFin s.prop).symm ⟨j, hj⟩
  have ha : s.val.orderEmbOfFin s.prop a = j :=
    congrArg Subtype.val ((s.val.orderIsoOfFin s.prop).apply_symm_apply ⟨j, hj⟩)
  have heq : s.val.filter (· < j) =
      (Finset.univ.filter (· < a)).image (s.val.orderEmbOfFin s.prop) := by
    ext x; simp only [Finset.mem_filter, Finset.mem_image, Finset.mem_univ, true_and]; constructor
    · rintro ⟨hx, hxj⟩; obtain ⟨c, rfl⟩ := (Finset.range_orderEmbOfFin s.val s.prop).symm.subset hx
      exact ⟨c, by_contra fun hle ↦ not_lt_of_ge (ha ▸ (s.val.orderEmbOfFin s.prop).monotone
        (not_lt.mp hle)) hxj, rfl⟩
    · rintro ⟨c, hca, rfl⟩
      exact ⟨Finset.orderEmbOfFin_mem s.val s.prop c,
        ha ▸ (s.val.orderEmbOfFin s.prop).strictMono hca⟩
  rw [heq, Finset.card_image_of_injective _ (s.val.orderEmbOfFin s.prop).injective,
    card_fin_filter_lt_eq a]

private theorem orderIsoOfFin_insert_add_compl {n m l : ℕ}
    (s : Set.powersetCard (Fin n) m) (s' : Set.powersetCard (Fin n) (m + 1))
    (t : Set.powersetCard (Fin n) l) (j : Fin n)
    (hs' : s'.val = insert j s.val) (ht : t.val = s.valᶜ) (hj' : j ∈ s'.val) (hjt : j ∈ t.val) :
    ((s'.val.orderIsoOfFin s'.prop).symm ⟨j, hj'⟩ : ℕ) +
      ((t.val.orderIsoOfFin t.prop).symm ⟨j, hjt⟩ : ℕ) = (j : ℕ) := by
  rw [val_orderIsoOfFin_symm_eq_card_filter_lt s' hj',
    val_orderIsoOfFin_symm_eq_card_filter_lt t hjt, ht]
  have hfilt : s'.val.filter (· < j) = s.val.filter (· < j) := by
    ext x; simp only [hs', Finset.mem_filter, Finset.mem_insert]
    exact ⟨fun ⟨h, hx⟩ ↦ ⟨h.resolve_left (ne_of_lt hx), hx⟩, fun ⟨h, hx⟩ ↦ ⟨Or.inr h, hx⟩⟩
  have hdisj : Disjoint (s.val.filter (· < j)) (s.valᶜ.filter (· < j)) :=
    Finset.disjoint_left.mpr fun _ h1 h2 ↦
      Finset.mem_compl.mp (Finset.mem_filter.mp h2).1 (Finset.mem_filter.mp h1).1
  have hunion : s.val.filter (· < j) ∪ s.valᶜ.filter (· < j) = Finset.univ.filter (· < j) := by
    ext x; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_compl, Finset.mem_univ,
      true_and]
    exact ⟨fun h ↦ h.elim And.right And.right,
      fun hx ↦ (em (x ∈ s.val)).elim (fun hs ↦ Or.inl ⟨hs, hx⟩) (fun hs ↦ Or.inr ⟨hs, hx⟩)⟩
  rw [hfilt, ← Finset.card_union_of_disjoint hdisj, hunion, card_fin_filter_lt_eq j]

private theorem sign_insert_eq_mul_neg_one_pow {n m : ℕ} (s : Set.powersetCard (Fin n) m)
    (j : Fin n) (hj : j ∉ s.val) (s' : Set.powersetCard (Fin n) (m + 1))
    (hs' : s'.val = insert j s.val) :
    Set.powersetCard.sign s' = Set.powersetCard.sign s * (-1 : ℤˣ) ^ ((j : ℕ) + m) := by
  rw [Set.powersetCard.sign_eq_neg_one_pow_sum, Set.powersetCard.sign_eq_neg_one_pow_sum,
    hs', Finset.sum_insert hj, Fin.sum_univ_castSucc, Fin.val_last]
  simp only [Fin.val_castSucc, ← pow_add]; congr 1; ring

private theorem neg_one_pow_eq_of_mod_two {a b : ℕ} (h : a % 2 = b % 2) :
    (-1 : ℝ) ^ a = (-1 : ℝ) ^ b := by
  calc (-1 : ℝ) ^ a = (-1 : ℝ) ^ (2 * (a / 2) + a % 2) := by rw [Nat.div_add_mod]
    _ = ((-1 : ℝ) ^ 2) ^ (a / 2) * (-1 : ℝ) ^ (a % 2) := by rw [pow_add, pow_mul]
    _ = ((-1 : ℝ) ^ 2) ^ (b / 2) * (-1 : ℝ) ^ (b % 2) := by norm_num [h]
    _ = (-1 : ℝ) ^ b := by rw [← pow_mul, ← pow_add, Nat.div_add_mod]

private theorem cramer_kernel_entry_algebra {detA detM detN sgnS sgnT e₁ e₂ p : ℝ}
    (hM : detM ≠ 0) (hsgn : sgnS = sgnT * e₂) (hpow : e₁ * e₂ = p) :
    detA / detM * (e₁ * sgnS / sgnS) * (detM * detN * sgnS) = (detA * sgnT * p) * detN := by
  calc detA / detM * (e₁ * sgnS / sgnS) * (detM * detN * sgnS)
      = detA * detN * sgnT * (e₁ * e₂) := by rw [hsgn]; field_simp [hM]
    _ = (detA * sgnT * p) * detN := by rw [hpow]; ring

/-- Proportionality between `tauKernelVec` and `cramerKernelVec (botSubmatrix M (complTau hr τ))`.
-/
theorem tauKernelVec_eq_smul_cramerKernelVec {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    tauKernelVec hr M w τ =
      (-(augTopSubmatrix hr M w τ).det * ((Set.powersetCard.sign τ : ℤ) : ℝ)) •
        cramerKernelVec (botSubmatrix M (complTau hr τ)) := by
  rcases r with _ | m; · exact absurd hr (lt_irrefl 0)
  ext b; set j := (complTau hr τ).val.orderEmbOfFin (complTau hr τ).prop b
  set hj := Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop b
  set σ := insertTau hr τ j hj; have hσ := hdet j hj
  set a₀ : Fin (m + 1) := (σ.val.orderIsoOfFin σ.prop).symm ⟨j, Finset.mem_insert_self j τ.val⟩
  have hab_j : (a₀ : ℕ) + (b : ℕ) = (j : ℕ) := by
    rw [((complTau hr τ).val.orderIsoOfFin (complTau hr τ).prop).symm_apply_apply b |>.symm]
    exact orderIsoOfFin_insert_add_compl τ σ (complTau hr τ) j rfl rfl
      (Finset.mem_insert_self j τ.val) hj
  have hpow : (-1 : ℝ) ^ (m - (a₀ : ℕ)) * (-1 : ℝ) ^ ((j : ℕ) + m) =
      -((-1 : ℝ) ^ ((b : ℕ) + 1)) := by
    rw [← pow_add, pow_succ]
    linarith [neg_one_pow_eq_of_mod_two (a := m - (a₀ : ℕ) + ((j : ℕ) + m)) (b := (b : ℕ))
      (by have : (a₀ : ℕ) ≤ m := Nat.le_of_lt_succ a₀.isLt; omega)]
  have hsign_cast : ((Set.powersetCard.sign σ : ℤ) : ℝ) =
      ((Set.powersetCard.sign τ : ℤ) : ℝ) * (-1 : ℝ) ^ ((j : ℕ) + m) := by
    rw [sign_insert_eq_mul_neg_one_pow τ j ((mem_complTau hr τ j).mp hj) σ rfl]; push_cast; simp
  change lambdaVec M w σ j * (fragmentMatrix M σ).det = _
  rw [lambdaVec_insertTau_eq hr M w τ j hj hσ, sign_threePartPerm_tau hr τ j hj
    (disjoint_tau_singleton hr τ j hj) (disjoint_tau_eraseComplTau hr τ j hj)
    (disjoint_singleton_eraseComplTau hr τ j hj), det_fragmentMatrix M σ,
    ← eraseComplTau_eq_complFragment_insertTau hr τ j hj, Pi.smul_apply, smul_eq_mul,
    cramerKernelVec_apply, botSubmatrix_complTau_submatrix_succAbove]
  push_cast
  rw [cramer_kernel_entry_algebra (isUnit_det_topSubmatrix_of_fragmentMatrix hσ).ne_zero
    hsign_cast hpow]
  ring

/-- `tauKernelVec` lies in the right kernel of $\overline{C}_{\widehat{\tau}}(M)$. -/
theorem botSubmatrix_mulVec_tauKernelVec_eq_zero {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    botSubmatrix M (complTau hr τ) *ᵥ tauKernelVec hr M w τ = 0 := by
  rw [tauKernelVec_eq_smul_cramerKernelVec hr M w τ hdet, Matrix.mulVec_smul,
    mulVec_cramerKernelVec_eq_zero, smul_zero]

/-- Under generic `w` and nondegeneracy of the group, `tauKernelVec` is nonzero. -/
theorem tauKernelVec_ne_zero {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    tauKernelVec hr M w τ ≠ 0 := fun hzero ↦ by
  have h0 := congrFun hzero 0; rw [tauKernelVec_apply] at h0
  exact tauKernelEntry_ne_zero hr hw (hdet _ (Finset.orderEmbOfFin_mem _ _ 0)) h0

/-- Under generic `w` and nondegeneracy of the group, $\det([C_\tau(M) \mid \mathbf{w}']) \ne 0$.
-/
theorem augTopSubmatrix_det_ne_zero {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    (augTopSubmatrix hr M w τ).det ≠ 0 := fun h0 ↦
  tauKernelVec_ne_zero hr hw τ hdet
    (by rw [tauKernelVec_eq_smul_cramerKernelVec hr M w τ hdet, h0, neg_zero, zero_mul, zero_smul])

private theorem rank_eq_of_isUnit_det_submatrix_succAbove {d : ℕ}
    (V : Matrix (Fin d) (Fin (d + 1)) ℝ) (i : Fin (d + 1))
    (hdet : IsUnit (V.submatrix id i.succAbove).det) : V.rank = d := by
  let B := V.submatrix id i.succAbove
  have hinj : Function.Injective B.mulVecLin := fun x₁ x₂ hx ↦ by
    have heq := congrArg (B⁻¹ *ᵥ ·) hx; change B⁻¹ *ᵥ (B *ᵥ x₁) = B⁻¹ *ᵥ (B *ᵥ x₂) at heq
    rwa [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul B hdet,
      Matrix.one_mulVec, Matrix.one_mulVec] at heq
  have hrange_le : LinearMap.range B.mulVecLin ≤ LinearMap.range V.mulVecLin := by
    rintro _ ⟨x, rfl⟩; refine ⟨i.insertNth 0 x, ?_⟩; change V *ᵥ i.insertNth 0 x = B *ᵥ x
    rw [mulVec_eq_sum_col, Fin.sum_univ_succAbove _ i, Fin.insertNth_apply_same, zero_smul,
      zero_add, mulVec_eq_sum_col]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [Fin.insertNth_apply_succAbove]; rfl
  exact le_antisymm (le_trans (Submodule.finrank_le _) (Module.finrank_fin_fun ℝ).le) <| by
    calc d = Module.finrank ℝ (Fin d → ℝ) := (Module.finrank_fin_fun ℝ).symm
      _ = Module.finrank ℝ (LinearMap.range B.mulVecLin) :=
          (LinearMap.finrank_range_of_inj hinj).symm
      _ ≤ V.rank := Submodule.finrank_mono hrange_le

/-- Under nondegeneracy of the group, $\overline{C}_{\widehat{\tau}}(M)$ has full row rank `k`.
-/
theorem rank_botSubmatrix_complTau_eq {r k : ℕ} (hr : 0 < r)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    (botSubmatrix M (complTau hr τ)).rank = k := by
  refine rank_eq_of_isUnit_det_submatrix_succAbove (botSubmatrix M (complTau hr τ)) 0 ?_
  rw [botSubmatrix_complTau_submatrix_succAbove, eraseComplTau_eq_complFragment_insertTau]
  exact isUnit_det_botSubmatrix_of_fragmentMatrix
    (hdet _ (Finset.orderEmbOfFin_mem (complTau hr τ).val (complTau hr τ).prop 0))

/-- Proportionality between `gammaKernelVec` and `cramerKernelVec (topSubmatrix M γ)` (`0 < k`).
-/
theorem gammaKernelVec_eq_smul_cramerKernelVec {r k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    gammaKernelVec M w γ = (((augBotSubmatrix hk M w γ).det *
        ((Set.powersetCard.sign γ : ℤ) : ℝ)) * (-1 : ℝ) ^ (r + k)) •
      cramerKernelVec (topSubmatrix M γ) := by
  rcases k with _ | m; · exact absurd hk (lt_irrefl 0)
  ext a; set j := γ.val.orderEmbOfFin γ.prop a; set hj := Finset.orderEmbOfFin_mem γ.val γ.prop a
  set σ := eraseGamma γ j hj; set cs := complFragment σ; have hσ := hdet j hj
  have hmem_cs : j ∈ cs.val := (mem_complFragment σ j).mpr (Finset.notMem_erase j γ.val)
  set b₀ : Fin (m + 1) := (cs.val.orderIsoOfFin cs.prop).symm ⟨j, hmem_cs⟩
  have hab_j : (a : ℕ) + (b₀ : ℕ) = (j : ℕ) := by
    rw [(γ.val.orderIsoOfFin γ.prop).symm_apply_apply a |>.symm]
    exact orderIsoOfFin_insert_add_compl σ γ cs j (Finset.insert_erase hj).symm rfl hj hmem_cs
  have hpow : (-1 : ℝ) ^ (m - (b₀ : ℕ)) * (-1 : ℝ) ^ ((j : ℕ) + r) =
      (-1 : ℝ) ^ (r + (m + 1)) * (-1 : ℝ) ^ ((a : ℕ) + 1) := by
    rw [← pow_add, ← pow_add]
    exact neg_one_pow_eq_of_mod_two (by have : (b₀ : ℕ) ≤ m := Nat.le_of_lt_succ b₀.isLt; omega)
  have hsign_cast : ((Set.powersetCard.sign σ : ℤ) : ℝ) =
      ((Set.powersetCard.sign γ : ℤ) : ℝ) * (-1 : ℝ) ^ ((j : ℕ) + r) := by
    have hr' : Set.powersetCard.sign σ = Set.powersetCard.sign γ * (-1 : ℤˣ) ^ ((j : ℕ) + r) := by
      rw [sign_insert_eq_mul_neg_one_pow σ j (Finset.notMem_erase j γ.val) γ
        (Finset.insert_erase hj).symm, mul_assoc, ← pow_add, ← two_mul, pow_mul]; norm_num
    rw [hr']; push_cast; simp
  change lambdaVec M w σ j * (fragmentMatrix M σ).det = _
  rw [lambdaVec_eraseGamma_eq hk M w γ j hj hσ, sign_threePartPerm_gamma hk γ j hj
    (disjoint_eraseGamma_complGamma hk γ j hj) (disjoint_eraseGamma_singleton γ j hj)
    (disjoint_complGamma_singleton hk γ j hj), det_fragmentMatrix M σ, Pi.smul_apply, smul_eq_mul,
    cramerKernelVec_apply, topSubmatrix_gamma_submatrix_succAbove]
  push_cast
  rw [show (topSubmatrix M σ).det * (botSubmatrix M cs).det *
      ((Set.powersetCard.sign σ : ℤ) : ℝ) = (botSubmatrix M cs).det * (topSubmatrix M σ).det *
      ((Set.powersetCard.sign σ : ℤ) : ℝ) by ring,
    cramer_kernel_entry_algebra (isUnit_det_botSubmatrix_of_fragmentMatrix hσ).ne_zero
      hsign_cast hpow]
  ring

/-- Kernel membership in the $\gamma$ case: `gammaKernelVec` lies in the right kernel of
$C_\gamma(M)$ (`0 < k`). -/
theorem topSubmatrix_mulVec_gammaKernelVec_eq_zero {r k : ℕ} (hk : 0 < k)
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (w : Fin (r + k) → ℝ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    topSubmatrix M γ *ᵥ gammaKernelVec M w γ = 0 := by
  rw [gammaKernelVec_eq_smul_cramerKernelVec hk M w γ hdet, Matrix.mulVec_smul,
    mulVec_cramerKernelVec_eq_zero, smul_zero]

/-- Under generic `w` and nondegeneracy of the group, `gammaKernelVec` is nonzero. -/
theorem gammaKernelVec_ne_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    gammaKernelVec M w γ ≠ 0 := fun hzero ↦ by
  have h0 := congrFun hzero 0; rw [gammaKernelVec_apply] at h0
  exact gammaKernelEntry_ne_zero hw (hdet _ (Finset.orderEmbOfFin_mem _ _ 0)) h0

/-- Under generic `w` and nondegeneracy of the group (`0 < k`),
$\det([\overline{C}_{\widehat{\gamma}}(M) \mid \mathbf{w}'']) \ne 0$. -/
theorem augBotSubmatrix_det_ne_zero {r k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    (augBotSubmatrix hk M w γ).det ≠ 0 := fun h0 ↦
  gammaKernelVec_ne_zero hw γ hdet (by
    rw [gammaKernelVec_eq_smul_cramerKernelVec hk M w γ hdet, h0, zero_mul, zero_mul, zero_smul])

/-- Under nondegeneracy of the group, $C_\gamma(M)$ has full row rank `r`. -/
theorem rank_topSubmatrix_gamma_eq {r k : ℕ}
    (M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ) (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    (topSubmatrix M γ).rank = r := by
  refine rank_eq_of_isUnit_det_submatrix_succAbove (topSubmatrix M γ) 0 ?_
  rw [topSubmatrix_gamma_submatrix_succAbove]
  exact isUnit_det_topSubmatrix_of_fragmentMatrix (hdet _ (Finset.orderEmbOfFin_mem γ.val γ.prop 0))

/-! ### 4. Common Projection Zonotope Cover and Double Intersection -/

private theorem sameproj_fin_biUnion_helper {d : ℕ} {ι : Type*} [DecidableEq ι] (S : Finset ι)
    (g : Fin (d + 1) → ι) (hS : S = Finset.univ.image g)
    (proj : ι → Set (Fin d → ℝ)) (piece : Fin (d + 1) → Set (Fin d → ℝ)) (shift : Fin d → ℝ)
    (Z : Set (Fin d → ℝ)) (hpiece : ∀ b, proj (g b) = (· + shift) '' piece b)
    (hunion : (⋃ b, piece b) = Z) (hdisj : Pairwise (Disjoint on piece)) :
    (⋃ f ∈ S, proj f) = (· + shift) '' Z ∧ (S : Set ι).PairwiseDisjoint proj := by
  refine ⟨?_, fun f₁ hf₁ f₂ hf₂ hne ↦ ?_⟩
  · ext p; rw [hS]; simp only [Finset.mem_image, Finset.mem_univ, true_and, Set.mem_iUnion,
      exists_prop, Set.mem_image]; constructor
    · rintro ⟨_, ⟨b, rfl⟩, hp⟩; rw [hpiece b] at hp; obtain ⟨q, hq, rfl⟩ := hp
      exact ⟨q, hunion ▸ Set.mem_iUnion.mpr ⟨b, hq⟩, rfl⟩
    · rintro ⟨q, hqZ, rfl⟩; obtain ⟨b, hqb⟩ := Set.mem_iUnion.mp (hunion ▸ hqZ)
      exact ⟨g b, ⟨b, rfl⟩, by rw [hpiece b]; exact ⟨q, hqb, rfl⟩⟩
  · rw [hS, Finset.coe_image, Finset.coe_univ, Set.image_univ] at hf₁ hf₂
    obtain ⟨b₁, rfl⟩ := hf₁; obtain ⟨b₂, rfl⟩ := hf₂
    change Disjoint (proj (g b₁)) (proj (g b₂)); rw [hpiece b₁, hpiece b₂]
    refine Set.disjoint_left.mpr fun _ ⟨_, hx₁, h₁⟩ ⟨_, hx₂, h₂⟩ ↦ Set.disjoint_left.mp
      (hdisj fun h ↦ hne (congrArg g h)) hx₁ ((add_left_injective shift (h₁.trans h₂.symm)) ▸ hx₂)

private theorem sameproj_up_down_helper {d : ℕ} {ι : Type*} [DecidableEq ι]
    (SUp SDown : Finset ι) (gUp gDown : Fin (d + 1) → ι)
    (hUp_eq : SUp = Finset.univ.image gUp) (hDown_eq : SDown = Finset.univ.image gDown)
    (V : Matrix (Fin d) (Fin (d + 1)) ℝ) (w' : Fin d → ℝ) (h : Fin (d + 1) → ℝ)
    (hrank : V.rank = d) (hcol : IsColGeneric V w') (hne : h ≠ 0) (hker : V *ᵥ h = 0)
    (proj : ι → Set (Fin d → ℝ)) (shift : Fin d → ℝ)
    (hprojUp : ∀ b, proj (gUp b) = (· + shift) '' doubleCoverPiece V w' (-h) b)
    (hprojDown : ∀ b, proj (gDown b) = (· + shift) '' doubleCoverPiece V w' h b) :
    ((⋃ f ∈ SUp, proj f) = (· + shift) '' halfOpenZonotope V w' ∧
        (SUp : Set ι).PairwiseDisjoint proj) ∧
      ((⋃ f ∈ SDown, proj f) = (· + shift) '' halfOpenZonotope V w' ∧
        (SDown : Set ι).PairwiseDisjoint proj) :=
  have hc₁ := doubleCover_halfOpenZonotope hrank hcol hne hker
  have hc₂ := doubleCover_halfOpenZonotope hrank hcol (neg_ne_zero.mpr hne)
    (by rw [Matrix.mulVec_neg, hker, neg_zero])
  ⟨sameproj_fin_biUnion_helper _ _ hUp_eq proj _ shift _ hprojUp hc₂.1 hc₂.2,
    sameproj_fin_biUnion_helper _ _ hDown_eq proj _ shift _ hprojDown hc₁.1 hc₁.2⟩

/-- Common projection cover for $\mathbf{F}(\mathbf{z}, \tau)$: the last-$k$ projections of
$\mathbf{F}^\uparrow(\mathbf{z}, \tau)$ and $\mathbf{F}^\downarrow(\mathbf{z}, \tau)$ each
partition $Z(\overline{C}_{\widehat{\tau}}(M)) + \widehat{p}_k(M\mathbf{z})$ into pairwise
disjoint sets. -/
theorem sameproj_facetGroupTau {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det) :
    ((⋃ f ∈ facetGroupTauUp hr M w z τ, projLast '' facetSet M w f) =
        (· + projLast (M *ᵥ intVec z)) ''
          halfOpenZonotope (botSubmatrix M (complTau hr τ)) (wLast w) ∧
      (facetGroupTauUp hr M w z τ : Set (FacetIndex r k)).PairwiseDisjoint
        (fun f ↦ projLast '' facetSet M w f)) ∧
    ((⋃ f ∈ facetGroupTauDown hr M w z τ, projLast '' facetSet M w f) =
        (· + projLast (M *ᵥ intVec z)) ''
          halfOpenZonotope (botSubmatrix M (complTau hr τ)) (wLast w) ∧
      (facetGroupTauDown hr M w z τ : Set (FacetIndex r k)).PairwiseDisjoint
        (fun f ↦ projLast '' facetSet M w f)) :=
  sameproj_up_down_helper _ _ _ _ (facetGroupTauUp_eq_image_fin hr hw z τ hdet)
    (facetGroupTauDown_eq_image_fin hr hw z τ hdet) (botSubmatrix M (complTau hr τ)) (wLast w)
    (tauKernelVec hr M w τ) (rank_botSubmatrix_complTau_eq hr M τ hdet)
    (hw.botSubmatrix (complTau hr τ)) (tauKernelVec_ne_zero hr hw τ hdet)
    (botSubmatrix_mulVec_tauKernelVec_eq_zero hr M w τ hdet) (fun f ↦ projLast '' facetSet M w f)
    (projLast (M *ᵥ intVec z))
    (fun b ↦ projLast_facetSet_tauUp hr hw z τ b (hdet _ (Finset.orderEmbOfFin_mem _ _ b)))
    (fun b ↦ projLast_facetSet_tauDown hr hw z τ b (hdet _ (Finset.orderEmbOfFin_mem _ _ b)))

/-- Common projection cover for $\overline{\mathbf{F}}(\mathbf{z}, \gamma)$ (`0 < k`). -/
theorem sameproj_facetGroupGamma {r k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det) :
    ((⋃ f ∈ facetGroupGammaUp M w z γ, projFirst '' facetSet M w f) =
        (· + projFirst (M *ᵥ intVec z)) '' halfOpenZonotope (topSubmatrix M γ) (wFirst w) ∧
      (facetGroupGammaUp M w z γ : Set (FacetIndex r k)).PairwiseDisjoint
        (fun f ↦ projFirst '' facetSet M w f)) ∧
    ((⋃ f ∈ facetGroupGammaDown M w z γ, projFirst '' facetSet M w f) =
        (· + projFirst (M *ᵥ intVec z)) '' halfOpenZonotope (topSubmatrix M γ) (wFirst w) ∧
      (facetGroupGammaDown M w z γ : Set (FacetIndex r k)).PairwiseDisjoint
        (fun f ↦ projFirst '' facetSet M w f)) :=
  sameproj_up_down_helper _ _ _ _ (facetGroupGammaUp_eq_image_fin hw z γ hdet)
    (facetGroupGammaDown_eq_image_fin hw z γ hdet) (topSubmatrix M γ) (wFirst w)
    (gammaKernelVec M w γ) (rank_topSubmatrix_gamma_eq M γ hdet) (hw.topSubmatrix γ)
    (gammaKernelVec_ne_zero hw γ hdet) (topSubmatrix_mulVec_gammaKernelVec_eq_zero hk M w γ hdet)
    (fun f ↦ projFirst '' facetSet M w f) (projFirst (M *ᵥ intVec z))
    (fun a ↦ projFirst_facetSet_gammaUp hw z γ a (hdet _ (Finset.orderEmbOfFin_mem _ _ a)))
    (fun a ↦ projFirst_facetSet_gammaDown hw z γ a (hdet _ (Finset.orderEmbOfFin_mem _ _ a)))

private theorem isUnit_det_of_mem_facetGroupTau {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {z : Fin (r + k) → ℤ}
    {τ : Set.powersetCard (Fin (r + k)) (r - 1)}
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det)
    {f : FacetIndex r k} (hf : f ∈ facetGroupTau hr z τ) : IsUnit (fragmentMatrix M f.σ).det := by
  obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupTau_iff hr z τ f).mp hf; exact hdet j hj

private theorem isUnit_det_of_mem_facetGroupGamma {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {z : Fin (r + k) → ℤ}
    {γ : Set.powersetCard (Fin (r + k)) (r + 1)}
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det)
    {f : FacetIndex r k} (hf : f ∈ facetGroupGamma z γ) : IsUnit (fragmentMatrix M f.σ).det := by
  obtain ⟨j, hj, s, rfl⟩ := (mem_facetGroupGamma_iff z γ f).mp hf; exact hdet j hj

private theorem doubleIntersection_aux {r k d : ℕ} {S SUp SDown : Finset (FacetIndex r k)}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    {p : Fin (r + k) → ℝ} (proj : (Fin (r + k) → ℝ) → Fin d → ℝ) (Z : Set (Fin d → ℝ))
    (hun_eq : SUp ∪ SDown = S) (hcov_up : (⋃ f ∈ SUp, proj '' facetSet M w f) = Z)
    (hdisj_up : (SUp : Set (FacetIndex r k)).PairwiseDisjoint (fun f ↦ proj '' facetSet M w f))
    (hcov_dn : (⋃ f ∈ SDown, proj '' facetSet M w f) = Z)
    (hdisj_dn : (SDown : Set (FacetIndex r k)).PairwiseDisjoint (fun f ↦ proj '' facetSet M w f))
    (hbridge : ∀ f₀ ∈ S, p ∈ facetSet M w f₀ → ∀ f₁ ∈ S,
      proj p ∈ proj '' facetSet M w f₁ → p ∈ facetSet M w f₁)
    (hSUp_sub : SUp ⊆ S) (hSDown_sub : SDown ⊆ S) (hp : ∃ f ∈ S, p ∈ facetSet M w f) :
    (∃! f, f ∈ SUp ∧ p ∈ facetSet M w f) ∧ (∃! f, f ∈ SDown ∧ p ∈ facetSet M w f) := by
  have huniq : ∀ T : Finset (FacetIndex r k),
      (T : Set (FacetIndex r k)).PairwiseDisjoint (fun f ↦ proj '' facetSet M w f) →
      ∀ f₁ f₂, f₁ ∈ T → p ∈ facetSet M w f₁ → f₂ ∈ T → p ∈ facetSet M w f₂ → f₁ = f₂ :=
    fun T hT f₁ f₂ hf₁ hp₁ hf₂ hp₂ ↦ by_contra fun hne ↦ Set.disjoint_left.mp (hT hf₁ hf₂ hne)
      (Set.mem_image_of_mem _ hp₁) (Set.mem_image_of_mem _ hp₂)
  obtain ⟨f₀, hf₀, hp₀⟩ := hp; rcases Finset.mem_union.mp (hun_eq.symm ▸ hf₀) with hu | hd
  · obtain ⟨f₁, hf₁⟩ := Set.mem_iUnion.mp (hcov_dn ▸ hcov_up ▸
      Set.mem_iUnion.mpr ⟨f₀, Set.mem_iUnion.mpr ⟨hu, Set.mem_image_of_mem _ hp₀⟩⟩)
    obtain ⟨hf₁_dn, hp₁_proj⟩ := Set.mem_iUnion.mp hf₁
    have hp₁ := hbridge f₀ hf₀ hp₀ f₁ (hSDown_sub hf₁_dn) hp₁_proj
    exact ⟨⟨f₀, ⟨hu, hp₀⟩, fun f ⟨hf, hp⟩ ↦ huniq SUp hdisj_up f f₀ hf hp hu hp₀⟩,
      ⟨f₁, ⟨hf₁_dn, hp₁⟩, fun f ⟨hf, hp⟩ ↦ huniq SDown hdisj_dn f f₁ hf hp hf₁_dn hp₁⟩⟩
  · obtain ⟨f₁, hf₁⟩ := Set.mem_iUnion.mp (hcov_up ▸ hcov_dn ▸
      Set.mem_iUnion.mpr ⟨f₀, Set.mem_iUnion.mpr ⟨hd, Set.mem_image_of_mem _ hp₀⟩⟩)
    obtain ⟨hf₁_up, hp₁_proj⟩ := Set.mem_iUnion.mp hf₁
    have hp₁ := hbridge f₀ hf₀ hp₀ f₁ (hSUp_sub hf₁_up) hp₁_proj
    exact ⟨⟨f₁, ⟨hf₁_up, hp₁⟩, fun f ⟨hf, hp⟩ ↦ huniq SUp hdisj_up f f₁ hf hp hf₁_up hp₁⟩,
      ⟨f₀, ⟨hd, hp₀⟩, fun f ⟨hf, hp⟩ ↦ huniq SDown hdisj_dn f f₀ hf hp hd hp₀⟩⟩

/-- Double-intersection pairing for $\mathbf{F}(\mathbf{z}, \tau)$: any point avoiding the
relative boundaries of all facets in $\mathbf{F}(\mathbf{z}, \tau)$ and lying in at least one of
them lies in a unique facet in $\mathbf{F}^\uparrow(\mathbf{z}, \tau)$ and a unique facet in
$\mathbf{F}^\downarrow(\mathbf{z}, \tau)$. -/
theorem doubleIntersection_facetGroupTau {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det)
    {p : Fin (r + k) → ℝ}
    (hfront : ∀ f ∈ facetGroupTau hr z τ, p ∉ intrinsicFrontier ℝ (facetSet M w f))
    (hp : ∃ f ∈ facetGroupTau hr z τ, p ∈ facetSet M w f) :
    (∃! f, f ∈ facetGroupTauUp hr M w z τ ∧ p ∈ facetSet M w f) ∧
      (∃! f, f ∈ facetGroupTauDown hr M w z τ ∧ p ∈ facetSet M w f) := by
  obtain ⟨⟨hun_up, hdisj_up⟩, ⟨hun_dn, hdisj_dn⟩⟩ := sameproj_facetGroupTau hr hw z τ hdet
  refine doubleIntersection_aux projLast _ (facetGroupTauUp_union_facetGroupTauDown hr M w z τ)
    hun_up hdisj_up hun_dn hdisj_dn (fun f₀ hf₀ hp₀ f₁ hf₁ hp₁_L ↦ ?_)
    (fun f hf ↦ ((mem_facetGroupTauUp_iff hr M w z τ f).mp hf).1)
    (fun f hf ↦ ((mem_facetGroupTauDown_iff hr M w z τ f).mp hf).1) hp
  have hσ₁ := isUnit_det_of_mem_facetGroupTau hr hdet hf₁
  have hprojF := projFirst_mem_openParallelepiped_of_mem_intrinsicInterior_facetGroupTau hr hw hf₀
    (isUnit_det_of_mem_facetGroupTau hr hdet hf₀)
    ((mem_intrinsicInterior_facetSet_iff_notMem_intrinsicFrontier hp₀).mpr (hfront f₀ hf₀))
  rw [← intrinsicInterior_projFirst_facetSet_of_mem_facetGroupTau hr hw z τ hf₁ hσ₁] at hprojF
  exact (mem_facetSet_iff_projFirst_mem_and_projLast_mem w hσ₁ p).mpr
    ⟨intrinsicInterior_subset hprojF, hp₁_L⟩

/-- Symmetric double-intersection pairing for $\overline{\mathbf{F}}(\mathbf{z}, \gamma)$
(`0 < k`). -/
theorem doubleIntersection_facetGroupGamma {r k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det)
    {p : Fin (r + k) → ℝ}
    (hfront : ∀ f ∈ facetGroupGamma z γ, p ∉ intrinsicFrontier ℝ (facetSet M w f))
    (hp : ∃ f ∈ facetGroupGamma z γ, p ∈ facetSet M w f) :
    (∃! f, f ∈ facetGroupGammaUp M w z γ ∧ p ∈ facetSet M w f) ∧
      (∃! f, f ∈ facetGroupGammaDown M w z γ ∧ p ∈ facetSet M w f) := by
  obtain ⟨⟨hun_up, hdisj_up⟩, ⟨hun_dn, hdisj_dn⟩⟩ := sameproj_facetGroupGamma hk hw z γ hdet
  refine doubleIntersection_aux projFirst _ (facetGroupGammaUp_union_facetGroupGammaDown M w z γ)
    hun_up hdisj_up hun_dn hdisj_dn (fun f₀ hf₀ hp₀ f₁ hf₁ hp₁_F ↦ ?_)
    (fun f hf ↦ ((mem_facetGroupGammaUp_iff M w z γ f).mp hf).1)
    (fun f hf ↦ ((mem_facetGroupGammaDown_iff M w z γ f).mp hf).1) hp
  have hσ₁ := isUnit_det_of_mem_facetGroupGamma hdet hf₁
  have hprojL := projLast_mem_openParallelepiped_of_mem_intrinsicInterior_facetGroupGamma hk hw hf₀
    (isUnit_det_of_mem_facetGroupGamma hdet hf₀)
    ((mem_intrinsicInterior_facetSet_iff_notMem_intrinsicFrontier hp₀).mpr (hfront f₀ hf₀))
  rw [← intrinsicInterior_projLast_facetSet_of_mem_facetGroupGamma hk hw z γ hf₁ hσ₁] at hprojL
  exact (mem_facetSet_iff_projFirst_mem_and_projLast_mem w hσ₁ p).mpr
    ⟨hp₁_F, intrinsicInterior_subset hprojL⟩

private theorem sum_filter_up_down_eq_zero {r k : ℕ}
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    {p : Fin (r + k) → ℝ} [DecidablePred (fun f : FacetIndex r k ↦ p ∈ facetSet M w f)]
    (S SUp SDown : Finset (FacetIndex r k)) (hdisj : Disjoint SUp SDown) (hun : SUp ∪ SDown = S)
    (hUp_sub : ∀ f ∈ SUp, f ∈ S ∧ 0 < wsgn M w f * tsgn M f)
    (hDown_sub : ∀ f ∈ SDown, f ∈ S ∧ wsgn M w f * tsgn M f < 0)
    (hdouble : (∃ f ∈ S, p ∈ facetSet M w f) →
      (∃! f, f ∈ SUp ∧ p ∈ facetSet M w f) ∧ (∃! f, f ∈ SDown ∧ p ∈ facetSet M w f)) :
    ∑ f ∈ S.filter (fun f ↦ p ∈ facetSet M w f), wsgn M w f * tsgn M f = 0 := by
  by_cases hp : ∃ f ∈ S, p ∈ facetSet M w f
  · obtain ⟨⟨fU, ⟨hfU, hpU⟩, huU⟩, ⟨fD, ⟨hfD, hpD⟩, huD⟩⟩ := hdouble hp
    have hfilt : S.filter (fun f ↦ p ∈ facetSet M w f) = {fU, fD} := by
      ext f; simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
      exact ⟨fun ⟨hf, hpf⟩ ↦ (Finset.mem_union.mp (hun.symm ▸ hf)).elim
          (fun h ↦ Or.inl (huU f ⟨h, hpf⟩)) (fun h ↦ Or.inr (huD f ⟨h, hpf⟩)),
        fun h ↦ h.elim (fun heq ↦ heq ▸ ⟨(hUp_sub fU hfU).1, hpU⟩)
          (fun heq ↦ heq ▸ ⟨(hDown_sub fD hfD).1, hpD⟩)⟩
    rw [hfilt, Finset.sum_pair fun (heq : fU = fD) ↦ Finset.disjoint_left.mp hdisj hfU (heq ▸ hfD),
      (wsgn_mul_tsgn_eq_one_or_neg_one M w fU).resolve_right
        fun hn ↦ absurd (hUp_sub fU hfU).2 (by omega),
      (wsgn_mul_tsgn_eq_one_or_neg_one M w fD).resolve_left
        fun hp' ↦ absurd (hDown_sub fD hfD).2 (by omega)]; norm_num
  · rw [Finset.filter_eq_empty_iff.mpr fun f hf hpf ↦ hp ⟨f, hf, hpf⟩, Finset.sum_empty]

/-- Crossing-sign cancellation over $\mathbf{F}(\mathbf{z}, \tau)$ at any point avoiding the
relative boundaries of facets in the group. -/
theorem sum_wsgn_mul_tsgn_facetGroupTau_eq_zero {r k : ℕ} (hr : 0 < r)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (τ : Set.powersetCard (Fin (r + k)) (r - 1))
    (hdet : ∀ j (hj : j ∈ complTau hr τ), IsUnit (fragmentMatrix M (insertTau hr τ j hj)).det)
    {p : Fin (r + k) → ℝ} [DecidablePred (fun f : FacetIndex r k ↦ p ∈ facetSet M w f)]
    (hfront : ∀ f ∈ facetGroupTau hr z τ, p ∉ intrinsicFrontier ℝ (facetSet M w f)) :
    ∑ f ∈ (facetGroupTau hr z τ).filter (fun f ↦ p ∈ facetSet M w f),
      wsgn M w f * tsgn M f = 0 :=
  sum_filter_up_down_eq_zero _ _ _ (disjoint_facetGroupTauUp_facetGroupTauDown hr M w z τ)
    (facetGroupTauUp_union_facetGroupTauDown hr M w z τ)
    (fun f hf ↦ (mem_facetGroupTauUp_iff hr M w z τ f).mp hf)
    (fun f hf ↦ (mem_facetGroupTauDown_iff hr M w z τ f).mp hf)
    (doubleIntersection_facetGroupTau hr hw z τ hdet hfront)

/-- Crossing-sign cancellation over $\overline{\mathbf{F}}(\mathbf{z}, \gamma)$ at any point
avoiding the relative boundaries of facets in the group (`0 < k`). -/
theorem sum_wsgn_mul_tsgn_facetGroupGamma_eq_zero {r k : ℕ} (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hw : IsGenericDirection M w) (z : Fin (r + k) → ℤ)
    (γ : Set.powersetCard (Fin (r + k)) (r + 1))
    (hdet : ∀ j (hj : j ∈ γ), IsUnit (fragmentMatrix M (eraseGamma γ j hj)).det)
    {p : Fin (r + k) → ℝ} [DecidablePred (fun f : FacetIndex r k ↦ p ∈ facetSet M w f)]
    (hfront : ∀ f ∈ facetGroupGamma z γ, p ∉ intrinsicFrontier ℝ (facetSet M w f)) :
    ∑ f ∈ (facetGroupGamma z γ).filter (fun f ↦ p ∈ facetSet M w f),
      wsgn M w f * tsgn M f = 0 :=
  sum_filter_up_down_eq_zero _ _ _ (disjoint_facetGroupGammaUp_facetGroupGammaDown M w z γ)
    (facetGroupGammaUp_union_facetGroupGammaDown M w z γ)
    (fun f hf ↦ (mem_facetGroupGammaUp_iff M w z γ f).mp hf)
    (fun f hf ↦ (mem_facetGroupGammaDown_iff M w z γ f).mp hf)
    (doubleIntersection_facetGroupGamma hk hw z γ hdet hfront)

/-! ### 5. Single-Point Facet Crossing Invariance for Nondegenerate Fragments -/

/-- Single-point crossing invariance (nondegenerate fragment case): if `M` is invertible, `w` is
generic, every fragment matrix $S_\sigma(M)$ is invertible, and the closed line segment
$[\mathbf{p}, \mathbf{p} + \varepsilon \mathbf{w}]$ ($\varepsilon > 0$) meets the union of all
tile facets in a single interior point $\mathbf{q}$ avoiding every facet relative boundary, then
$f(\mathbf{p} + \varepsilon \mathbf{w}) = f(\mathbf{p})$. -/
theorem signedTileCount_add_smul_eq_of_single_facet_crossing_of_forall_isUnit_det
    {r k : ℕ} (hr : 0 < r) (hk : 0 < k)
    {M : Matrix (Fin (r + k)) (Fin (r + k)) ℝ} {w : Fin (r + k) → ℝ}
    (hM : IsUnit M.det) (hw : IsGenericDirection M w)
    (hfrag : ∀ σ : Set.powersetCard (Fin (r + k)) r, IsUnit (fragmentMatrix M σ).det)
    {p q : Fin (r + k) → ℝ} {ε : ℝ} (hε : 0 < ε) (hq_open : q ∈ openSegment ℝ p (p + ε • w))
    (hinter : segment ℝ p (p + ε • w) ∩ (⋃ f : FacetIndex r k, facetSet M w f) = {q})
    (hfront : ∀ f : FacetIndex r k,
      Disjoint (segment ℝ p (p + ε • w)) (intrinsicFrontier ℝ (facetSet M w f))) :
    signedTileCount M w (p + ε • w) = signedTileCount M w p := by
  classical
  have hjump := signedTileCount_add_smul_sub_eq_sum_wsgn_mul_tsgn hM hw hε hq_open hinter hfront
  suffices hsum : ∑ f ∈ (finite_facetSet_containing hM hw q).toFinset,
      wsgn M w f * tsgn M f = 0 by rw [hsum] at hjump; exact sub_eq_zero.mp hjump
  let F_q := (finite_facetSet_containing hM hw q).toFinset
  let keyOf : FacetIndex r k → FacetGroupKey r k := fun f ↦
    match (facetGroupsEquiv (k := k) hr).symm f with
    | .inl ⟨key, _⟩ => .inl key | .inr ⟨key, _⟩ => .inr key
  let slice : FacetGroupKey r k → Finset (FacetIndex r k) := fun key ↦ match key with
    | .inl (z, τ) => (facetGroupTau hr z τ).filter fun f ↦ q ∈ facetSet M w f
    | .inr (z, γ) => (facetGroupGamma z γ).filter fun f ↦ q ∈ facetSet M w f
  have hmem_keyOf : ∀ f : FacetIndex r k, f ∈ slice (keyOf f) ↔ q ∈ facetSet M w f := fun f ↦ by
    have heqv := (facetGroupsEquiv (k := k) hr).apply_symm_apply f; dsimp only [keyOf]
    rcases h : (facetGroupsEquiv (k := k) hr).symm f with ⟨⟨z, τ⟩, ⟨g, hg⟩⟩ |
        ⟨⟨z, γ⟩, ⟨g, hg⟩⟩ <;> [rw [h] at heqv; rw [h] at heqv] <;>
      · have hfg : g = f := heqv; subst hfg; simp [slice, hg]
  have hF_eq : F_q = (F_q.image keyOf).biUnion slice := by
    ext f; simp only [F_q, Set.Finite.mem_toFinset, Set.mem_ofPred_eq, Finset.mem_biUnion,
      Finset.mem_image]
    exact ⟨fun hq_f ↦ ⟨keyOf f, ⟨f, hq_f, rfl⟩, (hmem_keyOf f).mpr hq_f⟩, fun ⟨k, _, hs⟩ ↦ by
      rcases k with ⟨z, τ⟩ | ⟨z, γ⟩ <;> exact (Finset.mem_filter.mp hs).2⟩
  have hdisj : ((F_q.image keyOf : Finset _) : Set (FacetGroupKey r k)).PairwiseDisjoint slice := by
    intro k₁ _ k₂ _ hne; refine Finset.disjoint_left.mpr fun f hf₁ hf₂ ↦ ?_
    have hm₁ : f ∈ facetGroupFamily r k hr k₁ := by
      rcases k₁ with ⟨z₁, τ₁⟩ | ⟨z₁, γ₁⟩ <;> exact (Finset.mem_filter.mp hf₁).1
    have hm₂ : f ∈ facetGroupFamily r k hr k₂ := by
      rcases k₂ with ⟨z₂, τ₂⟩ | ⟨z₂, γ₂⟩ <;> exact (Finset.mem_filter.mp hf₂).1
    exact Set.disjoint_left.mp ((iUnion_facetGroups_eq_univ (r := r) (k := k) hr).2 hne) hm₁ hm₂
  have hq_not_fr : ∀ f : FacetIndex r k, q ∉ intrinsicFrontier ℝ (facetSet M w f) := fun f ↦
    Set.disjoint_left.mp (hfront f) (openSegment_subset_segment ℝ _ _ hq_open)
  change ∑ f ∈ F_q, wsgn M w f * tsgn M f = 0; rw [hF_eq, Finset.sum_biUnion hdisj]
  refine Finset.sum_eq_zero fun key _ ↦ ?_; rcases key with ⟨z, τ⟩ | ⟨z, γ⟩
  · exact sum_wsgn_mul_tsgn_facetGroupTau_eq_zero hr hw z τ (fun j _ ↦ hfrag _)
      fun _ _ ↦ hq_not_fr _
  · exact sum_wsgn_mul_tsgn_facetGroupGamma_eq_zero hk hw z γ (fun j _ ↦ hfrag _)
      fun _ _ ↦ hq_not_fr _

end Papers.arxiv_2307_07900
