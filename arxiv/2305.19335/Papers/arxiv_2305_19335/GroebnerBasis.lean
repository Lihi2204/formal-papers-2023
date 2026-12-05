/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Formal Papers contributors
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mike Cummings, Sergio Da Silva, Megumi
   Harada, Jenna Rajchgot, "Gröbner geometry for regular nilpotent Hessenberg Schubert cells",
   arXiv:2305.19335, https://arxiv.org/abs/2305.19335, DOI:
   https://doi.org/10.1016/j.jpaa.2024.107648. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.RingTheory.Nullstellensatz
public import Papers.arxiv_2305_19335.CellCoords
public import Papers.arxiv_2305_19335.TopPatchGroebner

/-!
# Gröbner Basis, Triangular Order, and Radicality for Hessenberg Schubert Cell Ideals

Section 4, Lemma 5.1, repaired Intro `theorem*`, and Errata 1–3 of `arXiv:2305.19335`.
Source correspondence: `\label{lem:nonzeroPsi}` (`w0Pivot_notMem_droppedVars`, `cellPivot`,
`psiMap_leadingTerm_patchPoly_ne_zero`, `psiMap_injOn_subalgebra_compl_droppedVars`);
`\label{lem:compatibleInit}` (`degree_cellPoly`, `leadingTerm_cellPoly`,
`leadingTerm_psiMap_patchPoly_eq`, `apply_cellPivot_eq_zero_of_after`); `\label{cor: init Jwh}`
(`hessCellIdeal_eq_span_nonzeroGenIdx`); `\label{lem:triangular_order}` (`cellGenEquiv`,
`isTriangularSeq_cellSeqPoly`); `\label{thm:subsetGB}` (`isGroebnerBasis_hessCellIdeal`,
`initialIdeal_hessCellIdeal`, `w0ElimMonomialOrder`); `\label{cor:radical cell ideal}`
(`isPrime_hessCellIdeal`, `isRadical_hessCellIdeal`, `vanishingIdeal_zeroLocus_hessCellIdeal`);
Intro `theorem*` (`cellIdealHeight_le_lambdaSize`, `intro_main_theorem`). Source discrepancies:
(1) Intro `theorem*` initial ideal has `cellIdealHeight w h ≤ lambdaSize h` indeterminates
(`erratum1_counterexample_n3`, `erratum1_counterexample_n4`); (2) `\label{lem:compatibleInit}`
needs `IsHessPerm h w` and `h l ≤ k` (`erratum2_compatibleInit_counterexample`);
(3) `\label{cor: init Jwh}` needs `IsHessPerm h w` and `NonzeroGenIdx w h` (`erratum3_init_*`).
-/

@[expose] public section

open AlgebraicGeometry Module.CompleteFlag
open scoped MonomialOrder

namespace Papers.arxiv_2305_19335

section Helpers
private lemma lex_single_lt_single_iff {σ : Type*} [LinearOrder σ] [WellFoundedGT σ]
    (x y : σ) : Finsupp.single x 1 ≺[MonomialOrder.lex] Finsupp.single y 1 ↔ y < x := by
  rw [MonomialOrder.lex_lt_iff, Finsupp.Lex.lt_iff]
  refine ⟨fun ⟨k, hk1, hk2⟩ ↦ ?_, fun hyx ↦ ⟨y, fun j hj ↦ ?_, ?_⟩⟩
  · have hky : k = y := by by_contra hne; simp [Finsupp.single_eq_of_ne hne] at hk2
    subst hky; rcases lt_or_gt_of_ne (fun h : x = k ↦ lt_irrefl _ (h ▸ hk2)) with hxk | hkx
    · exact absurd (hk1 x hxk) (by simp [Finsupp.single_eq_of_ne hxk.ne])
    · exact hkx
  · simp [Finsupp.single_eq_of_ne hj.ne, Finsupp.single_eq_of_ne (hj.trans hyx).ne]
  · simp [Finsupp.single_eq_of_ne hyx.ne]

private lemma mem_vars_psiMap {R : Type*} [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (g : MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) {q : CellIdx w}
    (hq : q ∈ (psiMap R w g).vars) : ∃ (p : PatchIdx (Fin.revPerm (n := n)))
      (hp : p ∉ droppedVars w), p ∈ g.vars ∧ q = psiVar w p hp := by
  classical
  have hsum : psiMap R w g = ∑ d ∈ g.support, MvPolynomial.C (g.coeff d) *
      ∏ p ∈ d.support, (psiMap R w (MvPolynomial.X p)) ^ d p := by
    conv_lhs => rw [g.as_sum, map_sum]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [psiMap_def, MvPolynomial.aeval_monomial, MvPolynomial.algebraMap_eq, Finsupp.prod]
    simp only [MvPolynomial.aeval_X]
  rw [hsum] at hq
  obtain ⟨d, hd, hqd⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_sum_subset _ _ hq)
  rcases Finset.mem_union.mp (MvPolynomial.vars_mul _ _ hqd) with hC | hprod
  · rw [MvPolynomial.vars_C] at hC; exact absurd hC (Finset.notMem_empty _)
  · obtain ⟨p, hp_supp, hqp⟩ := Finset.mem_biUnion.mp (MvPolynomial.vars_prod _ hprod)
    have hqp' := MvPolynomial.vars_pow (psiMap R w (MvPolynomial.X p)) (d p) hqp
    by_cases hp : p ∈ droppedVars w
    · rw [psiMap_X_of_mem R w hp, MvPolynomial.vars_0] at hqp'
      exact absurd hqp' (Finset.notMem_empty _)
    · rw [psiMap_X_of_notMem R w hp] at hqp'
      rcases subsingleton_or_nontrivial R with _ | _
      · exact absurd hqp' (by
          rw [Subsingleton.elim (MvPolynomial.X _ : MvPolynomial (CellIdx w) R) 0,
            MvPolynomial.vars_0]; exact Finset.notMem_empty _)
      · rw [MvPolynomial.vars_X, Finset.mem_singleton] at hqp'
        exact ⟨p, hp, (MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨d, hd, hp_supp⟩, hqp'⟩

private lemma comap_lex_lt_single_of_vars {σ τ R : Type*} [CommRing R]
    [LinearOrder τ] [WellFoundedGT τ] (key : σ → τ) (hkey : Function.Injective key)
    {q₀ : σ} (g : MvPolynomial σ R) (hvars : ∀ p ∈ g.vars, key q₀ < key p)
    {d : σ →₀ ℕ} (hd : d ∈ g.support) :
    d ≺[(MonomialOrder.lex (σ := τ)).comap key hkey] Finsupp.single q₀ 1 := by
  classical
  have hnot (j : τ) (hj : j ≤ key q₀) : (d.mapDomain key) j = 0 := by
    by_contra h0; obtain ⟨p, hp, rfl⟩ :=
      Finset.mem_image.mp (Finsupp.mapDomain_support (Finsupp.mem_support_iff.mpr h0))
    exact (hvars p ((MvPolynomial.mem_vars_iff_mem_support p).mpr ⟨d, hd, hp⟩)).not_ge hj
  rw [MonomialOrder.comap_lt_iff, Finsupp.mapDomain_single, MonomialOrder.lex_lt_iff,
    Finsupp.Lex.lt_iff]; simp only [ofLex_toLex]
  exact ⟨key q₀, fun j hj ↦ by rw [Finsupp.single_eq_of_ne hj.ne, hnot j hj.le],
    by rw [Finsupp.single_eq_same, hnot _ le_rfl]; exact Nat.zero_lt_one⟩

private lemma neg_X_add_tail_leading {σ R : Type*} [CommRing R] [Nontrivial R]
    (m : MonomialOrder σ) (p₀ : σ) (tail : MvPolynomial σ R)
    (htail : ∀ d ∈ tail.support, d ≺[m] Finsupp.single p₀ 1) :
    m.degree (-MvPolynomial.X p₀ + tail) = Finsupp.single p₀ 1 ∧
      m.leadingCoeff (-MvPolynomial.X p₀ + tail) = -1 ∧
      m.leadingTerm (-MvPolynomial.X p₀ + tail) = -MvPolynomial.X p₀ := by
  have hdegX : m.degree (-MvPolynomial.X p₀ : MvPolynomial σ R) = Finsupp.single p₀ 1 := by
    rw [m.degree_neg, m.degree_X]
  have hlcX : m.leadingCoeff (-MvPolynomial.X p₀ : MvPolynomial σ R) = -1 := by
    rw [m.leadingCoeff_neg, m.leadingCoeff_X]
  have hltX : m.leadingTerm (-MvPolynomial.X p₀ : MvPolynomial σ R) = -MvPolynomial.X p₀ := by
    rw [m.leadingTerm_neg, m.leadingTerm_X]
  by_cases ht : tail = 0
  · simp [ht, hdegX, hlcX, hltX]
  · have hlt : m.degree tail ≺[m] m.degree (-MvPolynomial.X p₀ : MvPolynomial σ R) :=
      hdegX.symm ▸ htail _ (m.degree_mem_support ht)
    exact ⟨by rw [m.degree_add_of_lt hlt, hdegX],
      by rw [m.leadingCoeff_add_of_lt hlt, hlcX], by rw [m.leadingTerm_add_of_lt hlt, hltX]⟩
end Helpers

/-! ### 1. Nonvanishing pivots and injectivity of `ψ_w` -/

section Lemma43
private lemma w_val_pos_of_vPerm_add_one_lt {n : ℕ} {w : Equiv.Perm (Fin n)} {k l : Fin n}
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) : 0 < (w l).val := by
  have := vPerm_apply_add_w_val w l; have := (vPerm w k).isLt; omega

private lemma rev_mk_vPerm_add_one {n : ℕ} (w : Equiv.Perm (Fin n)) {k l : Fin n}
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    (⟨(vPerm w l).val + 1, by have := (vPerm w k).isLt; omega⟩ : Fin n).rev =
      ⟨(w l).val - 1, by have := (w l).isLt; omega⟩ := by
  ext; have := vPerm_apply_add_w_val w l; have := (vPerm w k).isLt; simp [Fin.val_rev]; omega

/-- Under `IsHessPerm h w`, `h l ≤ k`, and `vPerm w l + 1 < vPerm w k`, the $w_0$-patch pivot of
$f^{w_0}_{v_w(k), v_w(\ell)}$ is not in $D_w$. -/
theorem w0Pivot_notMem_droppedVars {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)}
    (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    w0Pivot (vPerm w k) (vPerm w l) hv ∉ droppedVars w := by
  rw [mem_droppedVars_iff, not_lt, w0Pivot_val_fst, w0Pivot_val_snd, vPerm_symm_apply,
    rev_mk_vPerm_add_one w hv, vPerm_apply, Fin.rev_rev, Equiv.symm_apply_apply]
  exact (hw l (w_val_pos_of_vPerm_add_one_lt hv)).trans hkl

/-- Leading variable $z_{w(k), w^{-1}(w(\ell) - 1)}$ of $g^w_{k,\ell}$ in `CellIdx w`. -/
def cellPivot {n : ℕ} (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n} (hw : IsHessPerm h w)
    (k l : Fin n) (hkl : h l ≤ k) (hv : (vPerm w l).val + 1 < (vPerm w k).val) : CellIdx w :=
  psiVar w (w0Pivot (vPerm w k) (vPerm w l) hv) (w0Pivot_notMem_droppedVars hw hkl hv)
@[simp] theorem cellPivot_val_fst {n : ℕ} (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n}
    (hw : IsHessPerm h w) (k l : Fin n) (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) : (cellPivot w hw k l hkl hv).1.1 = w k := by
  change (psiVar w (w0Pivot (vPerm w k) (vPerm w l) hv) _).1.1 = _
  rw [psiVar_val_fst, w0Pivot_val_fst, vPerm_apply, Fin.rev_rev]
@[simp] theorem cellPivot_val_snd {n : ℕ} (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n}
    (hw : IsHessPerm h w) (k l : Fin n) (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) : (cellPivot w hw k l hkl hv).1.2 =
      w.symm ⟨(w l).val - 1, by have := (w l).isLt; omega⟩ := by
  change (psiVar w (w0Pivot (vPerm w k) (vPerm w l) hv) _).1.2 = _
  rw [psiVar_val_snd, w0Pivot_val_snd, vPerm_symm_apply, rev_mk_vPerm_add_one w hv]
@[simp] theorem cellOrderKey_cellPivot {n : ℕ} (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n}
    (hw : IsHessPerm h w) (k l : Fin n) (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) : cellOrderKey w (cellPivot w hw k l hkl hv) =
      toLex (w k, ⟨(vPerm w l).val + 1, by have := (vPerm w k).isLt; omega⟩) := by
  change cellOrderKey w (psiVar w (w0Pivot (vPerm w k) (vPerm w l) hv) _) = _
  rw [cellOrderKey_psiVar, w0OrderKey_def]; exact congrArg toLex (Prod.ext (by simp) (by simp))
@[simp] theorem cellWeight_cellPivot {n : ℕ} (w : Equiv.Perm (Fin n)) {h : Fin n → Fin n}
    (hw : IsHessPerm h w) (k l : Fin n) (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    cellWeight w (cellPivot w hw k l hkl hv) = (vPerm w k).val - (vPerm w l).val - 1 := by
  change cellWeight w (psiVar w (w0Pivot (vPerm w k) (vPerm w l) hv) _) = _
  rw [cellWeight_psiVar, w0Weight_w0Pivot]

/-- `cellPivot` is independent of `h` and proof witnesses. -/
theorem cellPivot_ext {n : ℕ} {w : Equiv.Perm (Fin n)} {h₁ h₂ : Fin n → Fin n}
    {hw₁ : IsHessPerm h₁ w} {hw₂ : IsHessPerm h₂ w} {k₁ l₁ k₂ l₂ : Fin n}
    (hk : k₁ = k₂) (hl : l₁ = l₂) {hkl₁ : h₁ l₁ ≤ k₁} {hkl₂ : h₂ l₂ ≤ k₂}
    (hv₁ : (vPerm w l₁).val + 1 < (vPerm w k₁).val)
    (hv₂ : (vPerm w l₂).val + 1 < (vPerm w k₂).val) :
    cellPivot w hw₁ k₁ l₁ hkl₁ hv₁ = cellPivot w hw₂ k₂ l₂ hkl₂ hv₂ := by
  subst hk; subst hl; exact Subtype.ext (Prod.ext (by simp) (by simp))

/-- Distinct pairs `(k, l)` produce distinct `cellPivot` variables (even across `h₁, h₂`). -/
theorem cellPivot_injective {n : ℕ} {w : Equiv.Perm (Fin n)} {h₁ h₂ : Fin n → Fin n}
    {hw₁ : IsHessPerm h₁ w} {hw₂ : IsHessPerm h₂ w} {k₁ l₁ k₂ l₂ : Fin n}
    {hkl₁ : h₁ l₁ ≤ k₁} {hkl₂ : h₂ l₂ ≤ k₂}
    (hv₁ : (vPerm w l₁).val + 1 < (vPerm w k₁).val)
    (hv₂ : (vPerm w l₂).val + 1 < (vPerm w k₂).val)
    (heq : cellPivot w hw₁ k₁ l₁ hkl₁ hv₁ = cellPivot w hw₂ k₂ l₂ hkl₂ hv₂) :
    k₁ = k₂ ∧ l₁ = l₂ := by
  have hk := w.injective (by simpa using congrArg (fun q : CellIdx w ↦ q.1.1) heq)
  have h1 := w_val_pos_of_vPerm_add_one_lt hv₁; have h2 := w_val_pos_of_vPerm_add_one_lt hv₂
  have hsnd : (⟨(w l₁).val - 1, by omega⟩ : Fin n) = ⟨(w l₂).val - 1, by omega⟩ := by
    simpa using congrArg (fun q : CellIdx w ↦ w q.1.2) heq
  exact ⟨hk, w.injective (Fin.ext (by have := congrArg Fin.val hsnd; dsimp at this; omega))⟩

/-- $\psi_w(\mathrm{in}_{<_n}(f^{w_0}_{v_w(k), v_w(\ell)})) = -z_{\mathrm{cellPivot}}$. -/
theorem psiMap_leadingTerm_patchPoly (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    psiMap R w ((w0MonomialOrder n).leadingTerm
      (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) =
      -MvPolynomial.X (cellPivot w hw k l hkl hv) := by
  rw [leadingTerm_patchPoly_revPerm R hv, map_neg,
    psiMap_X_of_notMem R w (w0Pivot_notMem_droppedVars hw hkl hv)]; rfl

/-- Over a nontrivial commutative ring, $\psi_w(\mathrm{in}_{<_n}(f^{w_0}_{v_w(k), v_w(\ell)}))$
equals $-z_{\mathrm{cellPivot}}$ and is nonzero. -/
theorem psiMap_leadingTerm_patchPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n}
    (hkl : h l ≤ k) (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    psiMap R w ((w0MonomialOrder n).leadingTerm
        (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) =
        -MvPolynomial.X (cellPivot w hw k l hkl hv) ∧
      psiMap R w ((w0MonomialOrder n).leadingTerm
        (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) ≠ 0 :=
  ⟨psiMap_leadingTerm_patchPoly R hw hkl hv, by
    rw [psiMap_leadingTerm_patchPoly R hw hkl hv]; exact neg_ne_zero.mpr (MvPolynomial.X_ne_zero _)⟩

/-- Distinct `(k', l') ≠ (k, l)` have distinct $\psi_w(\mathrm{in}_{<_n}(\cdot))$ images. -/
theorem psiMap_leadingTerm_patchPoly_injective (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l k' l' : Fin n}
    (hkl : h l ≤ k) (hkl' : h l' ≤ k') (hv : (vPerm w l).val + 1 < (vPerm w k).val)
    (hv' : (vPerm w l').val + 1 < (vPerm w k').val) (hne : (k', l') ≠ (k, l)) :
    psiMap R w ((w0MonomialOrder n).leadingTerm
        (patchPoly R Fin.revPerm (vPerm w k') (vPerm w l'))) ≠
      psiMap R w ((w0MonomialOrder n).leadingTerm
        (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) := by
  rw [psiMap_leadingTerm_patchPoly R hw hkl' hv', psiMap_leadingTerm_patchPoly R hw hkl hv]
  exact fun heq ↦ let h := cellPivot_injective hv' hv (MvPolynomial.X_injective (neg_inj.mp heq))
    hne (Prod.ext h.1 h.2)

/-- Restricting $\psi_w$ to $R[\mathbf{x}_{w_0} \setminus D_w]$ is injective. -/
theorem psiMap_injOn_subalgebra_compl_droppedVars (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) : Set.InjOn (psiMap R w)
      (Algebra.adjoin R (MvPolynomial.X (R := R) '' (droppedVars w)ᶜ) :
        Set (MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R)) := by
  let τ := {p : PatchIdx (Fin.revPerm (n := n)) // p ∉ droppedVars w}
  have hle : Algebra.adjoin R (MvPolynomial.X (R := R) '' (droppedVars w)ᶜ) ≤
      (MvPolynomial.rename (R := R) (Subtype.val : τ → _)).range :=
    Algebra.adjoin_le fun _ ⟨p, hp, hpx⟩ ↦ ⟨MvPolynomial.X ⟨p, hp⟩, by simp [← hpx]⟩
  have hcomp : (psiMap R w).comp (MvPolynomial.rename (R := R) (Subtype.val : τ → _)) =
      MvPolynomial.rename (R := R) fun p : τ ↦ psiVar w p.1 p.2 :=
    MvPolynomial.algHom_ext fun p ↦ by simp [psiMap_X_of_notMem R w p.2]
  have hinj : Function.Injective (MvPolynomial.rename (R := R) fun p : τ ↦ psiVar w p.1 p.2) :=
    MvPolynomial.rename_injective _ fun _ _ h ↦ Subtype.ext ((psiVar_inj w _ _).mp h)
  intro _ hx _ hy hxy; obtain ⟨x', rfl⟩ := hle hx; obtain ⟨y', rfl⟩ := hle hy
  exact congrArg _ (hinj (by simpa [← hcomp] using hxy))
end Lemma43

/-! ### 2. Compatibility of initial terms and leading-term formulas -/

section Lemma44
/-- Counterexample to unguarded initial-term compatibility when `h l ≤ k` is omitted: at `n = 3`,
`h = ![1, 2, 2]`, `w = Equiv.swap 1 2` (`132`), `(k, l) = (0, 1)` (`0 < h 1`). -/
theorem erratum2_compatibleInit_counterexample :
    let h : Fin 3 → Fin 3 := ![1, 2, 2]
    let w : Equiv.Perm (Fin 3) := Equiv.swap (1 : Fin 3) 2
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧
      (cellMonomialOrder w).leadingTerm
          (psiMap ℚ w (patchPoly ℚ Fin.revPerm (vPerm w 0) (vPerm w 1))) =
        MvPolynomial.X ⟨(1, 1), by decide⟩ ∧
      psiMap ℚ w ((w0MonomialOrder 3).leadingTerm
          (patchPoly ℚ Fin.revPerm (vPerm w 0) (vPerm w 1))) = 0 ∧
      (cellMonomialOrder w).leadingTerm
          (psiMap ℚ w (patchPoly ℚ Fin.revPerm (vPerm w 0) (vPerm w 1))) ≠
        psiMap ℚ w ((w0MonomialOrder 3).leadingTerm
          (patchPoly ℚ Fin.revPerm (vPerm w 0) (vPerm w 1))) := by
  intro h w; have hv0 : vPerm w 0 = 2 := by decide
  have hv1 : vPerm w 1 = 0 := by decide
  have hrec := patchPoly_revPerm_recursion ℚ (n := 3) 2 0
  have huniv : (Finset.univ : Finset {m : Fin 3 // m < 2}) = {⟨0, by decide⟩, ⟨1, by decide⟩} := by
    decide
  have hsum : ∑ m : {m : Fin 3 // m < 2}, MvPolynomial.X ⟨((2 : Fin 3).rev, m.1),
      by simpa using m.2⟩ * patchPoly ℚ Fin.revPerm m.1 0 = MvPolynomial.X ⟨(0, 1), by decide⟩ := by
    rw [huniv, Finset.sum_pair (by decide)]; dsimp only
    rw [patchPoly_revPerm_eq_zero_of_le ℚ (k := (0 : Fin 3)) le_rfl, mul_zero, zero_add,
      show patchPoly ℚ Fin.revPerm (1 : Fin 3) 0 = 1 from
        patchPoly_revPerm_succ_self ℚ (n := 3) (l := 0) (by decide), mul_one]
    exact congrArg MvPolynomial.X (Subtype.ext (Prod.ext (by decide) rfl))
  simp only [hsum, show (0 : ℕ) < (2 : Fin 3).val by decide, ↓reduceDIte] at hrec
  rw [coe_patchGenGL_apply_of_lt ℚ Fin.revPerm (by decide)] at hrec
  have hf20 : patchPoly ℚ Fin.revPerm (2 : Fin 3) 0 =
      -MvPolynomial.X ⟨(0, 1), by decide⟩ + MvPolynomial.X ⟨(1, 0), by decide⟩ := by
    have hX : (MvPolynomial.X ⟨(⟨(2 : Fin 3).rev.val + 1, by decide⟩, 0), by decide⟩ :
        MvPolynomial (PatchIdx (Fin.revPerm (n := 3))) ℚ) = MvPolynomial.X ⟨(1, 0), by decide⟩ :=
      congrArg MvPolynomial.X (Subtype.ext (Prod.ext (by decide) rfl))
    rw [eq_sub_of_add_eq hrec, hX]; ring
  have hlhs : (cellMonomialOrder w).leadingTerm
      (psiMap ℚ w (patchPoly ℚ Fin.revPerm (vPerm w 0) (vPerm w 1))) =
      MvPolynomial.X ⟨(1, 1), by decide⟩ := by
    rw [hv0, hv1, hf20, map_add, map_neg, psiMap_X_of_mem ℚ w (by decide),
      psiMap_X_of_notMem ℚ w (by decide), neg_zero, zero_add,
      show psiVar w ⟨(1, 0), by decide⟩ (by decide) = ⟨(1, 1), by decide⟩ by decide,
      MonomialOrder.leadingTerm_X]
  have hrhs : psiMap ℚ w ((w0MonomialOrder 3).leadingTerm
      (patchPoly ℚ Fin.revPerm (vPerm w 0) (vPerm w 1))) = 0 := by
    rw [hv0, hv1, leadingTerm_patchPoly_revPerm ℚ (k := (2 : Fin 3)) (l := 0) (by decide),
      map_neg, psiMap_X_of_mem ℚ w (by decide), neg_zero]
  exact ⟨by decide, by decide, hlhs, hrhs, by rw [hlhs, hrhs]; exact MvPolynomial.X_ne_zero _⟩

private lemma psiMap_patchPoly_eq_neg_X_add_tail (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n}
    (hkl : h l ≤ k) (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    cellPoly R w k l = -MvPolynomial.X (cellPivot w hw k l hkl hv) +
      psiMap R w (w0PatchTail R (vPerm w k) (vPerm w l) hv) := by
  rw [cellPoly_eq_psiMap_patchPoly, patchPoly_revPerm_eq_neg_X_add_tail R _ _ hv, map_add,
    map_neg, psiMap_X_of_notMem R w (w0Pivot_notMem_droppedVars hw hkl hv)]; rfl

private lemma psiMap_tail_support_lt (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) {d : CellIdx w →₀ ℕ}
    (hd : d ∈ (psiMap R w (w0PatchTail R (vPerm w k) (vPerm w l) hv)).support) :
    d ≺[cellMonomialOrder w] Finsupp.single (cellPivot w hw k l hkl hv) 1 := by
  rw [cellMonomialOrder_def]
  refine comap_lex_lt_single_of_vars (cellOrderKey w) (cellOrderKey_injective w) _ ?_ hd
  intro q hq; obtain ⟨p, hp, hp_vars, rfl⟩ := mem_vars_psiMap w _ hq
  have hlt := w0PatchTail_single_lt_w0Pivot R hv hp_vars
  rw [w0MonomialOrder_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    lex_single_lt_single_iff] at hlt
  change cellOrderKey w (psiVar w (w0Pivot (vPerm w k) (vPerm w l) hv) _) <
    cellOrderKey w (psiVar w p hp)
  rw [cellOrderKey_psiVar, cellOrderKey_psiVar]; exact hlt

/-- Leading exponent of $g^w_{k,\ell}$ with respect to $<_n^w$. -/
theorem degree_cellPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    (cellMonomialOrder w).degree (cellPoly R w k l) =
      Finsupp.single (cellPivot w hw k l hkl hv) 1 := by
  rw [psiMap_patchPoly_eq_neg_X_add_tail R hw hkl hv]
  exact (neg_X_add_tail_leading (cellMonomialOrder w) _ _
    (fun _ hd ↦ psiMap_tail_support_lt R hw hkl hv hd)).1
/-- Leading coefficient of $g^w_{k,\ell}$ with respect to $<_n^w$ is $-1$. -/
theorem leadingCoeff_cellPoly (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    (cellMonomialOrder w).leadingCoeff (cellPoly R w k l) = -1 := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [psiMap_patchPoly_eq_neg_X_add_tail R hw hkl hv]
    exact (neg_X_add_tail_leading (cellMonomialOrder w) _ _
      (fun _ hd ↦ psiMap_tail_support_lt R hw hkl hv hd)).2.1
/-- Initial term $\mathrm{in}_{<_n^w}(g^w_{k,\ell}) = -z_{\mathrm{cellPivot}}$. -/
theorem leadingTerm_cellPoly (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    (cellMonomialOrder w).leadingTerm (cellPoly R w k l) =
      -MvPolynomial.X (cellPivot w hw k l hkl hv) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [psiMap_patchPoly_eq_neg_X_add_tail R hw hkl hv]
    exact (neg_X_add_tail_leading (cellMonomialOrder w) _ _
      (fun _ hd ↦ psiMap_tail_support_lt R hw hkl hv hd)).2.2
/-- Over a nontrivial commutative ring, $g^w_{k,\ell} \neq 0$ under `IsHessPerm h w`,
`h l ≤ k`, and `vPerm w l + 1 < vPerm w k`. -/
theorem cellPoly_ne_zero (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) : cellPoly R w k l ≠ 0 := fun h0 ↦ by
  have hlc := leadingCoeff_cellPoly R hw hkl hv; rw [h0, MonomialOrder.leadingCoeff_zero] at hlc
  simp at hlc
/-- $\psi_w$ preserves initial terms between $<_n$ and $<_n^w$ under `IsHessPerm h w`,
`h l ≤ k`, and `vPerm w l + 1 < vPerm w k`. -/
theorem leadingTerm_psiMap_patchPoly_eq (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val) :
    (cellMonomialOrder w).leadingTerm
        (psiMap R w (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) =
      psiMap R w
        ((w0MonomialOrder n).leadingTerm (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) := by
  rw [← cellPoly_eq_psiMap_patchPoly, leadingTerm_cellPoly R hw hkl hv,
    psiMap_leadingTerm_patchPoly R hw hkl hv]
/-- Constant companion case (`vPerm w k ≤ vPerm w l + 1`) where $\psi_w$ preserves initial terms
of `patchPoly R Fin.revPerm (vPerm w k) (vPerm w l)`. -/
theorem leadingTerm_psiMap_patchPoly_eq_of_le_succ (R : Type*) [CommRing R] {n : ℕ}
    (w : Equiv.Perm (Fin n)) {k l : Fin n} (hle : (vPerm w k).val ≤ (vPerm w l).val + 1) :
    (cellMonomialOrder w).leadingTerm
        (psiMap R w (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) =
      psiMap R w
        ((w0MonomialOrder n).leadingTerm (patchPoly R Fin.revPerm (vPerm w k) (vPerm w l))) := by
  rcases eq_or_lt_of_le hle with heq | hlt
  · have hsucc : patchPoly R Fin.revPerm (vPerm w k) (vPerm w l) = 1 := by
      rw [show vPerm w k = ⟨(vPerm w l).val + 1, heq ▸ (vPerm w k).isLt⟩ from Fin.ext heq]
      exact patchPoly_revPerm_succ_self R (heq ▸ (vPerm w k).isLt)
    simp only [hsucc, map_one, MonomialOrder.leadingTerm_one]
  · have hz : patchPoly R Fin.revPerm (vPerm w k) (vPerm w l) = 0 :=
      patchPoly_revPerm_eq_zero_of_le R (Fin.le_def.mpr (by omega))
    simp only [hz, map_zero, MonomialOrder.leadingTerm_zero]
/-- Characterization of strict `cellOrderKey` comparison on `cellPivot`s. -/
theorem cellOrderKey_cellPivot_lt_iff {n : ℕ} {w : Equiv.Perm (Fin n)} {h₁ h₂ : Fin n → Fin n}
    {hw₁ : IsHessPerm h₁ w} {hw₂ : IsHessPerm h₂ w} {k₁ l₁ k₂ l₂ : Fin n}
    {hkl₁ : h₁ l₁ ≤ k₁} {hkl₂ : h₂ l₂ ≤ k₂}
    (hv₁ : (vPerm w l₁).val + 1 < (vPerm w k₁).val)
    (hv₂ : (vPerm w l₂).val + 1 < (vPerm w k₂).val) :
    cellOrderKey w (cellPivot w hw₁ k₁ l₁ hkl₁ hv₁) <
        cellOrderKey w (cellPivot w hw₂ k₂ l₂ hkl₂ hv₂) ↔
      vPerm w k₂ < vPerm w k₁ ∨ (vPerm w k₂ = vPerm w k₁ ∧ vPerm w l₁ < vPerm w l₂) := by
  rw [cellOrderKey_cellPivot, cellOrderKey_cellPivot, Prod.Lex.toLex_lt_toLex]
  have h1 : w k₁ < w k₂ ↔ vPerm w k₂ < vPerm w k₁ := by
    simp only [Fin.lt_def, vPerm_apply_val]; have := (w k₁).isLt; have := (w k₂).isLt; omega
  have h2 : w k₁ = w k₂ ↔ vPerm w k₂ = vPerm w k₁ :=
    ⟨fun heq ↦ by rw [w.injective heq], fun heq ↦ by rw [(vPerm w).injective heq]⟩
  have h3 : (⟨(vPerm w l₁).val + 1, by have := (vPerm w k₁).isLt; omega⟩ : Fin n) <
      ⟨(vPerm w l₂).val + 1, by have := (vPerm w k₂).isLt; omega⟩ ↔ vPerm w l₁ < vPerm w l₂ := by
    simp only [Fin.lt_def]; omega
  rw [h1, h2, h3]
/-- Triangular exclusion: `cellPivot ... k l` vanishes on `cellPoly R w k' l'` for later
`(k', l')`. -/
theorem apply_cellPivot_eq_zero_of_after (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l k' l' : Fin n} (hkl : h l ≤ k)
    (hv : (vPerm w l).val + 1 < (vPerm w k).val)
    (hafter : vPerm w k' < vPerm w k ∨ (vPerm w k' = vPerm w k ∧ vPerm w l < vPerm w l'))
    {d : CellIdx w →₀ ℕ} (hd : d ∈ (cellPoly R w k' l').support) :
    d (cellPivot w hw k l hkl hv) = 0 := by
  refine MvPolynomial.mem_support_notMem_vars_zero hd fun hmem ↦ ?_
  rw [cellPoly_eq_psiMap_patchPoly] at hmem; obtain ⟨p, hp, hpv, hpeq⟩ := mem_vars_psiMap w _ hmem
  exact w0Pivot_notMem_vars_patchPoly_revPerm_of_after R hv hafter
    ((psiVar_inj w hp (w0Pivot_notMem_droppedVars hw hkl hv)).mp hpeq.symm ▸ hpv)
end Lemma44

/-! ### 3. Initial terms of surviving generators of `J_{w, h}` -/

section Corollary45
/-- Counterexample 1 to unguarded initial-term claims for all `h l < k`: `n = 3, w = 213`
has a vanishing generator `cellPoly ℚ w 2 0 = 0`. -/
theorem erratum3_init_zero_generator_counterexample :
    let h : Fin 3 → Fin 3 := ![1, 2, 2]
    let w : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧ h 0 < 2 ∧
      cellPoly ℚ w 2 0 = 0 ∧ (cellMonomialOrder w).leadingTerm (cellPoly ℚ w 2 0) = 0 := by
  intro h w; have hz : cellPoly ℚ w 2 0 = 0 := cellPoly_eq_zero_of_vPerm_le ℚ w (by decide)
  exact ⟨by decide, by decide, by decide, hz, by rw [hz, MonomialOrder.leadingTerm_zero]⟩
/-- Counterexample 2 to unguarded initial-term claims: `n = 3, w = 231` (`¬ IsHessPerm`)
has constant unit generator `cellPoly ℚ w 2 0 = 1`. -/
theorem erratum3_init_not_hessPerm_counterexample :
    let h : Fin 3 → Fin 3 := ![1, 2, 2]
    let w : Equiv.Perm (Fin 3) := ⟨![1, 2, 0], ![2, 0, 1], by decide, by decide⟩
    IsIndecomposableHessenberg h ∧ ¬ IsHessPerm h w ∧ h 0 < 2 ∧
      cellPoly ℚ w 2 0 = 1 ∧ (cellMonomialOrder w).leadingTerm (cellPoly ℚ w 2 0) = 1 := by
  intro h w; have h1 : cellPoly ℚ w 2 0 = 1 := cellPoly_eq_one_of_vPerm_eq_succ ℚ w (by decide)
  exact ⟨by decide, by decide, by decide, h1, by rw [h1, MonomialOrder.leadingTerm_one]⟩
/-- Under `IsHessPerm h w`, every `cellPoly R w k l` with `h l < k` outside `NonzeroGenIdx w h`
vanishes identically. -/
theorem cellPoly_eq_zero_of_not_nonzeroGenIdx (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n}
    (hkl : h l < k) (hv : ¬ ((vPerm w l).val + 1 < (vPerm w k).val)) : cellPoly R w k l = 0 := by
  refine cellPoly_eq_zero_of_vPerm_le R w (by_contra fun hlt ↦ ?_)
  have hgt : (vPerm w l).val < (vPerm w k).val := not_le.mp hlt
  have h1 := vPerm_apply_add_w_val w l; have h2 := vPerm_apply_add_w_val w k
  have hpos : 0 < (w l).val := by have := (vPerm w k).isLt; omega
  have hk_eq : k = w.symm ⟨(w l).val - 1, by omega⟩ :=
    w.injective (Fin.ext (by simp only [Equiv.apply_symm_apply]; omega))
  exact not_le_of_gt hkl (hk_eq ▸ hw l hpos)
/-- Under `IsHessPerm h w`, `hessCellIdeal R w h` is spanned by `NonzeroGenIdx w h`. -/
theorem hessCellIdeal_eq_span_nonzeroGenIdx (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    hessCellIdeal R w h =
      Ideal.span (Set.range fun q : NonzeroGenIdx w h ↦ cellPoly R w q.1.1 q.1.2) := by
  rw [hessCellIdeal_def]; refine le_antisymm (Ideal.span_le.mpr ?_) (Ideal.span_le.mpr ?_)
  · rintro _ ⟨k, l, hkl, rfl⟩; by_cases hv : (vPerm w l).val + 1 < (vPerm w k).val
    · exact Ideal.subset_span ⟨⟨(k, l), hkl, hv⟩, rfl⟩
    · rw [cellPoly_eq_zero_of_not_nonzeroGenIdx R hw hkl hv]; exact Submodule.zero_mem _
  · rintro _ ⟨q, rfl⟩; exact Ideal.subset_span ⟨q.1.1, q.1.2, q.2.1, rfl⟩
/-- Under `IsHessPerm h w`, the `<_n^w`-initial term of each surviving generator
`q : NonzeroGenIdx w h` is `-MvPolynomial.X (cellPivot ...)`. -/
theorem leadingTerm_cellPoly_nonzeroGenIdx (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) (q : NonzeroGenIdx w h) :
    (cellMonomialOrder w).leadingTerm (cellPoly R w q.1.1 q.1.2) =
      -MvPolynomial.X (cellPivot w hw q.1.1 q.1.2 q.2.1.le q.2.2) :=
  leadingTerm_cellPoly R hw q.2.1.le q.2.2
/-- Distinct surviving generators in `NonzeroGenIdx w h` have distinct `cellPivot`s. -/
theorem cellPivot_nonzeroGenIdx_injective {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)}
    (hw : IsHessPerm h w) : Function.Injective
      (fun q : NonzeroGenIdx w h ↦ cellPivot w hw q.1.1 q.1.2 q.2.1.le q.2.2) := by
  intro q₁ q₂ heq; have hkl := cellPivot_injective q₁.2.2 q₂.2.2 heq
  exact Subtype.ext (Prod.ext hkl.1 hkl.2)
end Corollary45

/-! ### 4. Triangular ordering, Gröbner basis, elimination order, and radicality -/

section TriangularGroebnerAndRadical
/-- Ordering equivalence `Fin (cellIdealHeight w h) ≃ NonzeroGenIdx w h` sorted by decreasing
$<_n^w$-leading indeterminate. -/
noncomputable def cellGenEquiv {n : ℕ} (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    Fin (cellIdealHeight w h) ≃ NonzeroGenIdx w h :=
  let s : Finset (OrderDual (Fin n) ×ₗ Fin n) := Finset.univ.filter fun q ↦
    h ((vPerm w).symm (ofLex q).2) < (vPerm w).symm (OrderDual.ofDual (ofLex q).1) ∧
      (ofLex q).2.val + 1 < (OrderDual.ofDual (ofLex q).1).val
  let e : {q // q ∈ s} ≃ NonzeroGenIdx w h :=
    ⟨fun q ↦ ⟨((vPerm w).symm (OrderDual.ofDual (ofLex q.1).1), (vPerm w).symm (ofLex q.1).2),
        (Finset.mem_filter.mp q.2).2.1, by simpa using (Finset.mem_filter.mp q.2).2.2⟩,
     fun p ↦ ⟨toLex (OrderDual.toDual (vPerm w p.1.1), vPerm w p.1.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using p.2⟩⟩,
     fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (Prod.ext (by simp) (by simp))⟩
  (s.orderIsoOfFin (by
    rw [cellIdealHeight_def, ← Fintype.card_coe s]; exact Fintype.card_congr e)).toEquiv.trans e
/-- Characterization of `<` under `cellGenEquiv w h`. -/
theorem cellGenEquiv_lt_iff {n : ℕ} (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n)
    (i j : Fin (cellIdealHeight w h)) :
    i < j ↔ vPerm w (cellGenEquiv w h j).1.1 < vPerm w (cellGenEquiv w h i).1.1 ∨
      (vPerm w (cellGenEquiv w h j).1.1 = vPerm w (cellGenEquiv w h i).1.1 ∧
        vPerm w (cellGenEquiv w h i).1.2 < vPerm w (cellGenEquiv w h j).1.2) := by
  let s : Finset (OrderDual (Fin n) ×ₗ Fin n) := Finset.univ.filter fun q ↦
    h ((vPerm w).symm (ofLex q).2) < (vPerm w).symm (OrderDual.ofDual (ofLex q).1) ∧
      (ofLex q).2.val + 1 < (OrderDual.ofDual (ofLex q).1).val
  let e : {q // q ∈ s} ≃ NonzeroGenIdx w h :=
    ⟨fun q ↦ ⟨((vPerm w).symm (OrderDual.ofDual (ofLex q.1).1), (vPerm w).symm (ofLex q.1).2),
        (Finset.mem_filter.mp q.2).2.1, by simpa using (Finset.mem_filter.mp q.2).2.2⟩,
     fun p ↦ ⟨toLex (OrderDual.toDual (vPerm w p.1.1), vPerm w p.1.2),
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simpa using p.2⟩⟩,
     fun _ ↦ Subtype.ext (by simp), fun _ ↦ Subtype.ext (Prod.ext (by simp) (by simp))⟩
  let iso : Fin (cellIdealHeight w h) ≃o s := s.orderIsoOfFin (by
    rw [cellIdealHeight_def, ← Fintype.card_coe s]; exact Fintype.card_congr e)
  have heq : ∀ idx, (iso idx).1 = toLex (OrderDual.toDual (vPerm w (cellGenEquiv w h idx).1.1),
      vPerm w (cellGenEquiv w h idx).1.2) := fun idx ↦ by
    have h1 : (cellGenEquiv w h idx).1.1 =
        (vPerm w).symm (OrderDual.ofDual (ofLex (iso idx).1).1) := rfl
    have h2 : (cellGenEquiv w h idx).1.2 = (vPerm w).symm (ofLex (iso idx).1).2 := rfl
    rw [h1, h2, Equiv.apply_symm_apply, Equiv.apply_symm_apply]; rfl
  rw [show i < j ↔ (iso i).1 < (iso j).1 from iso.lt_iff_lt.symm, heq i, heq j]
  simp only [Prod.Lex.toLex_lt_toLex, OrderDual.toDual_lt_toDual,
    OrderDual.toDual.injective.eq_iff, eq_comm]
/-- Ordered sequence of surviving cell generators $g^w_{k_i, \ell_i}$ for $J_{w, h}$. -/
noncomputable def cellSeqPoly (R : Type*) [CommRing R] {n : ℕ} (w : Equiv.Perm (Fin n))
    (h : Fin n → Fin n) (i : Fin (cellIdealHeight w h)) : MvPolynomial (CellIdx w) R :=
  cellPoly R w (cellGenEquiv w h i).1.1 (cellGenEquiv w h i).1.2
/-- Pivot variable sequence matching `cellSeqPoly` under `IsHessPerm h w`. -/
noncomputable def cellSeqPivot {n : ℕ} (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n)
    (hw : IsHessPerm h w) (i : Fin (cellIdealHeight w h)) : CellIdx w :=
  cellPivot w hw (cellGenEquiv w h i).1.1 (cellGenEquiv w h i).1.2
    (cellGenEquiv w h i).2.1.le (cellGenEquiv w h i).2.2
/-- Under `cellGenEquiv w h`, the leading variables strictly decrease in `<_n^w`. -/
theorem cellSeqPivot_strictAnti {n : ℕ} {w : Equiv.Perm (Fin n)} {h : Fin n → Fin n}
    (hw : IsHessPerm h w) {i j : Fin (cellIdealHeight w h)} (hij : i < j) :
    Finsupp.single (cellSeqPivot w h hw j) 1 ≺[cellMonomialOrder w]
      Finsupp.single (cellSeqPivot w h hw i) 1 := by
  rw [cellMonomialOrder_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    lex_single_lt_single_iff]
  change cellOrderKey w (cellPivot w hw _ _ _ _) < cellOrderKey w (cellPivot w hw _ _ _ _)
  rw [cellOrderKey_cellPivot_lt_iff]; exact (cellGenEquiv_lt_iff w h i j).mp hij
/-- `cellSeqPoly R w h` forms a `<_n^w`-triangular sequence with pivots `cellSeqPivot w h hw`. -/
theorem isTriangularSeq_cellSeqPoly (R : Type*) [CommRing R] [Nontrivial R] {n : ℕ}
    {w : Equiv.Perm (Fin n)} {h : Fin n → Fin n} (hw : IsHessPerm h w) :
    (cellMonomialOrder w).IsTriangularSeq (cellSeqPoly R w h) (cellSeqPivot w h hw) where
  injective i j hij := by
    have hkl := cellPivot_injective (cellGenEquiv w h i).2.2 (cellGenEquiv w h j).2.2 hij
    exact (cellGenEquiv w h).injective (Subtype.ext (Prod.ext hkl.1 hkl.2))
  ne_zero i := cellPoly_ne_zero R hw (cellGenEquiv w h i).2.1.le (cellGenEquiv w h i).2.2
  degree_eq i := degree_cellPoly R hw (cellGenEquiv w h i).2.1.le (cellGenEquiv w h i).2.2
  isUnit_leadingCoeff i := by
    change IsUnit ((cellMonomialOrder w).leadingCoeff (cellPoly R w _ _))
    rw [leadingCoeff_cellPoly R hw (cellGenEquiv w h i).2.1.le (cellGenEquiv w h i).2.2]
    exact isUnit_one.neg
  apply_eq_zero_of_lt {i j} hij α hα := apply_cellPivot_eq_zero_of_after R hw
    (cellGenEquiv w h i).2.1.le (cellGenEquiv w h i).2.2 ((cellGenEquiv_lt_iff w h i j).mp hij) hα
/-- Under `IsHessPerm h w`, `cellSeqPoly R w h` spans `hessCellIdeal R w h`. -/
theorem span_range_cellSeqPoly (R : Type*) [CommRing R] {n : ℕ} {w : Equiv.Perm (Fin n)}
    {h : Fin n → Fin n} (hw : IsHessPerm h w) :
    Ideal.span (Set.range (cellSeqPoly R w h)) = hessCellIdeal R w h := by
  rw [hessCellIdeal_eq_span_nonzeroGenIdx R hw]; congr 1; ext p
  exact ⟨fun ⟨i, hi⟩ ↦ ⟨cellGenEquiv w h i, hi⟩,
    fun ⟨q, hq⟩ ↦ ⟨(cellGenEquiv w h).symm q, by simp [cellSeqPoly, hq]⟩⟩
/-- Under `IsHessPerm h w`, `{cellPoly R w k l | h l < k}` is a $<_n^w$-Gröbner basis for
`hessCellIdeal R w h`. -/
theorem isGroebnerBasis_hessCellIdeal (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (cellMonomialOrder w).IsGroebnerBasis
      {p | ∃ k l : Fin n, h l < k ∧ p = cellPoly R w k l} (hessCellIdeal R w h) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact MonomialOrder.IsGroebnerBasis.mk
      (hessCellIdeal_def R w h ▸ Ideal.subset_span) (Subsingleton.elim _ _)
  · refine (span_range_cellSeqPoly R hw ▸ (isTriangularSeq_cellSeqPoly R hw).isGroebnerBasis).mono
      ?_ (hessCellIdeal_def R w h ▸ Ideal.subset_span)
    rintro _ ⟨i, rfl⟩
    exact ⟨(cellGenEquiv w h i).1.1, (cellGenEquiv w h i).1.2, (cellGenEquiv w h i).2.1, rfl⟩
/-- Under `IsHessPerm h w`, `Set.range (cellSeqPoly R w h)` is a $<_n^w$-Gröbner basis for
`hessCellIdeal R w h`. -/
theorem isGroebnerBasis_hessCellIdeal_nonzero (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (cellMonomialOrder w).IsGroebnerBasis
      (Set.range (cellSeqPoly R w h)) (hessCellIdeal R w h) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact MonomialOrder.IsGroebnerBasis.mk
      (span_range_cellSeqPoly R hw ▸ Ideal.subset_span) (Subsingleton.elim _ _)
  · simpa only [span_range_cellSeqPoly R hw] using
      (isTriangularSeq_cellSeqPoly R hw).isGroebnerBasis
/-- Under `IsHessPerm h w`, `(cellMonomialOrder w).initialIdeal (hessCellIdeal R w h)` is
generated by the `cellIdealHeight w h` distinct indeterminates `cellSeqPivot w h hw`. -/
theorem initialIdeal_hessCellIdeal (R : Type*) [CommRing R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    (cellMonomialOrder w).initialIdeal (hessCellIdeal R w h) =
      Ideal.span (MvPolynomial.X '' Set.range (cellSeqPivot w h hw)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · simpa only [span_range_cellSeqPoly R hw] using
      (isTriangularSeq_cellSeqPoly R hw).initialIdeal_eq

/-- Lex key for $\prec_n^{w_0, w}$ placing `droppedVars w` (`true`) below `(droppedVars w)ᶜ`. -/
def w0ElimOrderKey {n : ℕ} (w : Equiv.Perm (Fin n)) (p : PatchIdx (Fin.revPerm (n := n))) :
    Bool ×ₗ (Fin n ×ₗ Fin n) := toLex (decide (p ∈ droppedVars w), w0OrderKey p)
theorem w0ElimOrderKey_def {n : ℕ} (w : Equiv.Perm (Fin n))
    (p : PatchIdx (Fin.revPerm (n := n))) :
    w0ElimOrderKey w p = toLex (decide (p ∈ droppedVars w), w0OrderKey p) := rfl
/-- `w0ElimOrderKey w` is injective. -/
theorem w0ElimOrderKey_injective {n : ℕ} (w : Equiv.Perm (Fin n)) :
    Function.Injective (w0ElimOrderKey w) := fun _ _ h ↦
  w0OrderKey_injective n (Prod.ext_iff.mp (toLex.injective h)).2
/-- Alternate-proof elimination monomial order $\prec_n^{w_0, w}$ on $R[\mathbf{x}_{w_0}]$. -/
noncomputable def w0ElimMonomialOrder {n : ℕ} (w : Equiv.Perm (Fin n)) :
    MonomialOrder (PatchIdx (Fin.revPerm (n := n))) :=
  (MonomialOrder.lex (σ := Bool ×ₗ (Fin n ×ₗ Fin n))).comap (w0ElimOrderKey w)
    (w0ElimOrderKey_injective w)
theorem w0ElimMonomialOrder_def {n : ℕ} (w : Equiv.Perm (Fin n)) : w0ElimMonomialOrder w =
    (MonomialOrder.lex (σ := Bool ×ₗ (Fin n ×ₗ Fin n))).comap (w0ElimOrderKey w)
      (w0ElimOrderKey_injective w) := rfl
/-- `w0ElimMonomialOrder w` is a lexicographic monomial order. -/
theorem isLexMonomialOrder_w0ElimMonomialOrder {n : ℕ} (w : Equiv.Perm (Fin n)) :
    (w0ElimMonomialOrder w).IsLexMonomialOrder :=
  (MonomialOrder.isLexMonomialOrder_lex (σ := Bool ×ₗ (Fin n ×ₗ Fin n))).comap
    (w0ElimOrderKey_injective w)
/-- Variable comparison in `w0ElimMonomialOrder w`. -/
theorem w0ElimMonomialOrder_single_lt_iff {n : ℕ} (w : Equiv.Perm (Fin n))
    (p q : PatchIdx (Fin.revPerm (n := n))) :
    Finsupp.single p 1 ≺[w0ElimMonomialOrder w] Finsupp.single q 1 ↔
      (p ∈ droppedVars w ∧ q ∉ droppedVars w) ∨ ((p ∈ droppedVars w ↔ q ∈ droppedVars w) ∧
        Finsupp.single p 1 ≺[w0MonomialOrder n] Finsupp.single q 1) := by
  rw [w0ElimMonomialOrder_def, MonomialOrder.comap_lt_iff, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, lex_single_lt_single_iff, w0ElimOrderKey_def, w0ElimOrderKey_def,
    Prod.Lex.toLex_lt_toLex, w0MonomialOrder_lt_iff, Finsupp.mapDomain_single,
    Finsupp.mapDomain_single, lex_single_lt_single_iff]
  by_cases hp : p ∈ droppedVars w <;> by_cases hq : q ∈ droppedVars w
  · rw [decide_eq_true hp, decide_eq_true hq]; simp [hp, hq]
  · rw [decide_eq_true hp, decide_eq_false hq]; simp [hp, hq, Bool.false_lt_true]
  · rw [decide_eq_false hp, decide_eq_true hq]; simp [hp, hq, show ¬ (true < false) by decide]
  · rw [decide_eq_false hp, decide_eq_false hq]; simp [hp, hq]
private lemma w0PatchTail_support_lt_w0Elim (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) {k l : Fin n}
    (hkl : h l ≤ k) (hv : (vPerm w l).val + 1 < (vPerm w k).val)
    {d : PatchIdx (Fin.revPerm (n := n)) →₀ ℕ}
    (hd : d ∈ (w0PatchTail R (vPerm w k) (vPerm w l) hv).support) :
    d ≺[w0ElimMonomialOrder w] Finsupp.single (w0Pivot (vPerm w k) (vPerm w l) hv) 1 := by
  rw [w0ElimMonomialOrder_def]
  refine comap_lex_lt_single_of_vars (w0ElimOrderKey w) (w0ElimOrderKey_injective w) _ ?_ hd
  intro p hp; have hlt := w0PatchTail_single_lt_w0Pivot R hv hp
  rw [w0MonomialOrder_lt_iff, Finsupp.mapDomain_single, Finsupp.mapDomain_single,
    lex_single_lt_single_iff] at hlt
  rw [w0ElimOrderKey_def, w0ElimOrderKey_def, Prod.Lex.toLex_lt_toLex]
  by_cases hpd : p ∈ droppedVars w
  · rw [decide_eq_false (w0Pivot_notMem_droppedVars hw hkl hv), decide_eq_true hpd]
    exact Or.inl Bool.false_lt_true
  · rw [decide_eq_false (w0Pivot_notMem_droppedVars hw hkl hv), decide_eq_false hpd]
    exact Or.inr ⟨rfl, hlt⟩
/-- Surviving patch polynomials keep the same leading exponent under `w0ElimMonomialOrder w`. -/
theorem degree_patchPoly_revPerm_w0ElimMonomialOrder (R : Type*) [CommRing R] [Nontrivial R]
    {n : ℕ} {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w)
    (q : NonzeroGenIdx w h) :
    (w0ElimMonomialOrder w).degree (patchPoly R Fin.revPerm (vPerm w q.1.1) (vPerm w q.1.2)) =
      Finsupp.single (w0Pivot (vPerm w q.1.1) (vPerm w q.1.2) q.2.2) 1 := by
  rw [patchPoly_revPerm_eq_neg_X_add_tail R _ _ q.2.2]
  exact (neg_X_add_tail_leading (w0ElimMonomialOrder w) _ _
    (fun _ hd ↦ w0PatchTail_support_lt_w0Elim R hw q.2.1.le q.2.2 hd)).1
/-- Surviving patch polynomials keep the same leading term under `w0ElimMonomialOrder w` as under
`w0MonomialOrder n`. -/
theorem leadingTerm_patchPoly_revPerm_w0ElimMonomialOrder (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) (q : NonzeroGenIdx w h) :
    (w0ElimMonomialOrder w).leadingTerm
        (patchPoly R Fin.revPerm (vPerm w q.1.1) (vPerm w q.1.2)) =
      (w0MonomialOrder n).leadingTerm
        (patchPoly R Fin.revPerm (vPerm w q.1.1) (vPerm w q.1.2)) := by
  rcases subsingleton_or_nontrivial R with _ | _
  · exact Subsingleton.elim _ _
  · rw [leadingTerm_patchPoly_revPerm R q.2.2, patchPoly_revPerm_eq_neg_X_add_tail R _ _ q.2.2]
    exact (neg_X_add_tail_leading (w0ElimMonomialOrder w) _ _
      (fun _ hd ↦ w0PatchTail_support_lt_w0Elim R hw q.2.1.le q.2.2 hd)).2.2
/-- Surviving patch polynomials form a `w0ElimMonomialOrder w`-Gröbner basis for their span. -/
theorem isGroebnerBasis_patchPoly_nonzero_w0ElimMonomialOrder (R : Type*) [CommRing R] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    let G : Set (MvPolynomial (PatchIdx (Fin.revPerm (n := n))) R) :=
      Set.range fun q : NonzeroGenIdx w h ↦ patchPoly R Fin.revPerm (vPerm w q.1.1) (vPerm w q.1.2)
    (w0ElimMonomialOrder w).IsGroebnerBasis G (Ideal.span G) := by
  intro G; rcases subsingleton_or_nontrivial R with _ | _
  · exact MonomialOrder.IsGroebnerBasis.mk Ideal.subset_span (Subsingleton.elim _ _)
  · refine MonomialOrder.isGroebnerBasis_span_of_pairwise_disjoint_support ?_ ?_
    · rintro _ ⟨q, rfl⟩ -; dsimp only
      rw [patchPoly_revPerm_eq_neg_X_add_tail R _ _ q.2.2,
        (neg_X_add_tail_leading (w0ElimMonomialOrder w) _ _
          (fun _ hd ↦ w0PatchTail_support_lt_w0Elim R hw q.2.1.le q.2.2 hd)).2.1]
      exact isUnit_one.neg
    · rintro _ ⟨q₁, rfl⟩ _ ⟨q₂, rfl⟩ hne
      rw [degree_patchPoly_revPerm_w0ElimMonomialOrder R hw q₁,
        degree_patchPoly_revPerm_w0ElimMonomialOrder R hw q₂,
        Finsupp.support_single _ one_ne_zero, Finsupp.support_single _ one_ne_zero,
        Finset.disjoint_singleton]
      intro hp; have hkl := w0Pivot_injective q₁.2.2 q₂.2.2 hp
      exact hne (congrArg (fun q : NonzeroGenIdx w h ↦
        patchPoly R Fin.revPerm (vPerm w q.1.1) (vPerm w q.1.2))
        (Subtype.ext (Prod.ext ((vPerm w).injective hkl.1) ((vPerm w).injective hkl.2))))

/-- Over any integral domain, `hessCellIdeal R w h` is prime whenever `IsHessPerm h w`. -/
theorem isPrime_hessCellIdeal (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) : (hessCellIdeal R w h).IsPrime :=
  span_range_cellSeqPoly R hw ▸ (isTriangularSeq_cellSeqPoly R hw).isPrime_of_isDomain
/-- Over any integral domain, `hessCellIdeal R w h` is radical whenever `IsHessPerm h w`. -/
theorem isRadical_hessCellIdeal (R : Type*) [CommRing R] [IsDomain R] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) : (hessCellIdeal R w h).IsRadical :=
  (isPrime_hessCellIdeal R hw).isRadical
/-- Over an algebraically closed field, `hessCellIdeal K w h` is the vanishing ideal of its zero
locus whenever `IsHessPerm h w`. -/
theorem vanishingIdeal_zeroLocus_hessCellIdeal (K : Type*) [Field K] [IsAlgClosed K] {n : ℕ}
    {h : Fin n → Fin n} {w : Equiv.Perm (Fin n)} (hw : IsHessPerm h w) :
    MvPolynomial.vanishingIdeal K (MvPolynomial.zeroLocus K (hessCellIdeal K w h)) =
      hessCellIdeal K w h := by
  let _ : (hessCellIdeal K w h).IsPrime := isPrime_hessCellIdeal K hw
  exact MvPolynomial.IsPrime.vanishingIdeal_zeroLocus _
end TriangularGroebnerAndRadical

/-! ### 5. Generator counts and repaired introduction main theorem -/

section Erratum1AndIntroMain
/-- Counterexample 1 to the unguarded $|\lambda_h|$ generator count: at `n = 3, h = ![1, 2, 2],
w = 213`, `cellIdealHeight w h = 0 ≠ 1 = lambdaSize h`. -/
theorem erratum1_counterexample_n3 :
    let h : Fin 3 → Fin 3 := ![1, 2, 2]
    let w : Equiv.Perm (Fin 3) := Equiv.swap (0 : Fin 3) 1
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧ cellIdealHeight w h = 0 ∧ lambdaSize h = 1 := by
  intro h w
  exact ⟨by decide, by decide, by rw [cellIdealHeight_def, Fintype.card_subtype]; decide, by decide⟩
/-- Counterexample 2 to the unguarded $|\lambda_h|$ generator count: at `n = 4, h = ![1, 2, 3, 3],
w = 3214`, `cellIdealHeight w h = 1 ≠ 3 = lambdaSize h`. -/
theorem erratum1_counterexample_n4 :
    let h : Fin 4 → Fin 4 := ![1, 2, 3, 3]
    let w : Equiv.Perm (Fin 4) := ⟨![2, 1, 0, 3], ![2, 1, 0, 3], by decide, by decide⟩
    IsIndecomposableHessenberg h ∧ IsHessPerm h w ∧ cellIdealHeight w h = 1 ∧ lambdaSize h = 3 := by
  intro h w
  exact ⟨by decide, by decide, by rw [cellIdealHeight_def, Fintype.card_subtype]; decide, by decide⟩
/-- The height $\Lambda_{w, h}$ of surviving generators is always at most $|\lambda_h|$. -/
theorem cellIdealHeight_le_lambdaSize {n : ℕ} (w : Equiv.Perm (Fin n)) (h : Fin n → Fin n) :
    cellIdealHeight w h ≤ lambdaSize h := by
  rw [cellIdealHeight_def, lambdaSize_eq_card]
  exact Fintype.card_le_of_injective (fun q : NonzeroGenIdx w h ↦ ⟨q.1, q.2.1⟩)
    (fun _ _ hq ↦ Subtype.ext (Subtype.mk.inj hq))
/-- At $w = w_0$ (`Fin.revPerm`) for indecomposable `h`, $\Lambda_{w_0, h} = |\lambda_h|$. -/
theorem cellIdealHeight_revPerm_eq_lambdaSize {n : ℕ} {h : Fin n → Fin n}
    (hh : IsIndecomposableHessenberg h) : cellIdealHeight Fin.revPerm h = lambdaSize h := by
  rw [cellIdealHeight_def, lambdaSize_eq_card]
  exact Fintype.card_congr ⟨fun q ↦ ⟨q.1, q.2.1⟩,
    fun p ↦ ⟨p.1, p.2, by simpa using hh.lt_of_apply_lt p.2⟩,
    fun _ ↦ Subtype.ext rfl, fun _ ↦ Subtype.ext rfl⟩
/-- **Repaired introduction main theorem:** for indecomposable `h` and `w` with
`regNilpotentHess K h ∩ bruhatCell K w` nonempty, `hessCellIdeal K w h` is radical and has a
lexicographic Gröbner basis of `{cellPoly K w k l | h l < k}` whose initial ideal is generated by
`cellIdealHeight w h` distinct indeterminates. -/
theorem intro_main_theorem (K : Type*) [Field K] {n : ℕ} {h : Fin n → Fin n}
    {w : Equiv.Perm (Fin n)} (hh : IsIndecomposableHessenberg h)
    (hne : (regNilpotentHess K h ∩ bruhatCell K w).Nonempty) :
    (hessCellIdeal K w h).IsRadical ∧
      ∃ m : MonomialOrder.{0, 0} (CellIdx w), m.IsLexMonomialOrder ∧
        (∃ v : Fin (cellIdealHeight w h) → CellIdx w, Function.Injective v ∧
          m.initialIdeal (hessCellIdeal K w h) = Ideal.span (MvPolynomial.X '' Set.range v)) ∧
        m.IsGroebnerBasis {p | ∃ k l : Fin n, h l < k ∧ p = cellPoly K w k l}
          (hessCellIdeal K w h) := by
  have hw := (nonempty_regNilpotentHess_inter_bruhatCell_iff_isHessPerm hh.mono w).mp hne
  refine ⟨isRadical_hessCellIdeal K hw, cellMonomialOrder w,
    isLexMonomialOrder_cellMonomialOrder w, ⟨cellSeqPivot w h hw,
      (isTriangularSeq_cellSeqPoly K hw).injective, initialIdeal_hessCellIdeal K hw⟩,
    isGroebnerBasis_hessCellIdeal K hw⟩
end Erratum1AndIntroMain

end Papers.arxiv_2305_19335
