module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Thomas Mordant, "A note on the
   semistability of singular projective hypersurfaces", arXiv:2312.09774,
   https://arxiv.org/abs/2312.09774, DOI: https://doi.org/10.1007/s00209-024-03472-1. Original
   paper copyright (c) 2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_09774.BenoistBound

/-!
# Formalization Notes: Counterexample and Repair for Proposition 3.1 (`main.tex:857`)

In `main.tex` (`arXiv:2312.09774`), Proposition 3.1
(`\label{alpha sing}`, line 857) states that when
$\deg_\alpha(F_H \circ g) < \alpha_u + (d-1)\alpha_v$ with $u + v + s = N$, the singular locus
$H_{\mathrm{sing}}$ satisfies
$$\dim(H_{\mathrm{sing}}) \ge
\dim\big(H_{\mathrm{sing}} \cap ((g \cdot X)_0 = \dots = (g \cdot X)_{v-1} = 0)\big) \ge s,$$
where $(g \cdot X)_i = \sum_{j=0}^N g_{ij} X_j$.

Under the paper's action convention $g^{-1}(H) = V(F_H \circ g)$ (`main.tex:792, 871`), transporting
the coordinate subspace $(X_0 = \dots = X_{v-1} = 0)$ from $g^{-1}(H)_{\mathrm{sing}}$ back to
$H_{\mathrm{sing}}$ via $g$ pulls back the linear forms $X_i$ by $g^{-1}$, yielding
$(g^{-1} \cdot X)_i = \sum_{j=0}^N (g^{-1})_{ij} X_j$ rather than $(g \cdot X)_i$.

This module provides:
1. `prop_3_1_literal_counterexample`: an explicit counterexample over any field $k$ of
   characteristic $\ne 2$ with $N = 2$, $d = 2$, $F_H = X_1^2$, a $3$-cycle
   $g \in \mathrm{GL}_3(k)$, $\alpha = (-1, 0, 1)$, and $(u, v, s) = (0, 2, 0)$, where every
   hypothesis of Proposition 3.1 holds while
   $H_{\mathrm{sing}} \cap ((g \cdot X)_0 = (g \cdot X)_1 = 0) = \emptyset$ has projective
   dimension $-1 < 0 = s$.
2. `prop_3_1_repaired`: the sharp repaired statement using $(g^{-1} \cdot X)_i$ (`invLinearForm`).

## Main declarations

* `Papers.arxiv_2312_09774.literalLinearForm`,
* `Papers.arxiv_2312_09774.prop_3_1_literal_counterexample`,
* `Papers.arxiv_2312_09774.prop_3_1_repaired`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Proposition 3.1
  (`\label{alpha sing}`, line 857).

## Formalization Notes

* `main.tex:857` (Proposition 3.1 `\label{alpha sing}`):
  $((g \cdot X)_0 = \dots = (g \cdot X)_{v-1} = 0)$ must be
  $((g^{-1} \cdot X)_0 = \dots = (g^{-1} \cdot X)_{v-1} = 0)$; see `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial
open scoped BigOperators Matrix

section Prop31Erratum

/-- The literal linear form $(g \cdot X)_i = \sum_{j=0}^N g_{ij} X_j$ written in
`main.tex:857, 859`. -/
noncomputable def literalLinearForm {N : ℕ} {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (i : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k :=
  ∑ j : Fin (N + 1), MvPolynomial.C (g.val i j) * MvPolynomial.X j

private theorem projDim_irrelevantIdeal {N : ℕ} {k : Type*} [Field k] :
    projDim (irrelevantIdeal (N := N) (k := k)) = -1 := by
  rw [projDim_eq_neg_one_iff]
  intro p _ hIp hIrr
  exact absurd hIp hIrr

/-- **Counterexample to the literal statement of Proposition 3.1 (`main.tex:857`)**:
over any field `k` with `(2 : k) ≠ 0`, for $N = 2$, $d = 2$, $F_H = X_1^2$, the $3$-cycle
$g \in \mathrm{GL}_3(k)$ with $(g \cdot X) = (X_2, X_0, X_1)$, weights $\alpha = (-1, 0, 1)$, and
$(u, v, s) = (0, 2, 0)$:
- `F_H` is nonzero and homogeneous of degree `2`;
- $\alpha \ne 0$, $\alpha_0 \le \alpha_1 \le \alpha_2$, and $\sum_{i=0}^2 \alpha_i = 0$;
- $u + v + s = 2 = N$;
- $\deg_\alpha(F_H \circ g) = -2 < 0 = \alpha_u + (d - 1)\alpha_v$;
- yet $\dim\big(H_{\mathrm{sing}} \cap ((g \cdot X)_0 = (g \cdot X)_1 = 0)\big) = -1 < 0 = s$. -/
theorem prop_3_1_literal_counterexample {k : Type*} [Field k]
    (h2 : (2 : k) ≠ 0) :
    ∃ (F : MvPolynomial (Fin 3) k) (_ : F.IsHomogeneous 2) (hF0 : F ≠ 0)
      (g : GL (Fin 3) k) (α : Fin 3 → ℤ) (u v s : ℕ) (huvs : u + v + s = 2),
      α ≠ 0 ∧ Monotone α ∧ ∑ i : Fin 3, α i = 0 ∧
      alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) <
        α ⟨u, by omega⟩ + ((2 : ℤ) - 1) * α ⟨v, by omega⟩ ∧
      projDim (singularIdeal F ⊔
        Ideal.span (Set.range fun j : Fin v ↦ literalLinearForm g ⟨j.1, by omega⟩)) < (s : ℤ) := by
  let F : MvPolynomial (Fin 3) k := MvPolynomial.X 1 ^ 2
  have hF : F.IsHomogeneous 2 := by
    simpa [F] using (MvPolynomial.isHomogeneous_X k (1 : Fin 3)).pow 2
  have hF0 : F ≠ 0 := pow_ne_zero 2 (MvPolynomial.X_ne_zero 1)
  let σ : Equiv.Perm (Fin 3) :=
    { toFun := ![2, 0, 1]
      invFun := ![1, 2, 0]
      left_inv := by intro i; fin_cases i <;> rfl
      right_inv := by intro i; fin_cases i <;> rfl }
  let g : GL (Fin 3) k := permGL k σ
  let α : Fin 3 → ℤ := ![-1, 0, 1]
  refine ⟨F, hF, hF0, g, α, 0, 2, 0, rfl, ?_, ?_, ?_, ?_, ?_⟩
  · intro h0
    have h := congrFun h0 0
    simp [α] at h
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [α]
  · simp [Fin.sum_univ_three, α]
  · have hgF : MvPolynomial.linearSubst g.val F = MvPolynomial.X 0 ^ 2 := by
      simp only [F, g, linearSubst_permGL, map_pow, MvPolynomial.rename_X, σ,
        Equiv.coe_fn_mk, Matrix.cons_val_one, Matrix.cons_val_zero]
    have hdeg_le : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ≤
        -2 := by
      rw [alphaDeg_le_iff]
      intro m hm
      rw [hgF, MvPolynomial.X_pow_eq_monomial, MvPolynomial.coeff_monomial] at hm
      split_ifs at hm with hmr
      · rw [← hmr, alphaMonomialDeg_single]
        simp [α]
      · exact absurd rfl hm
    have hrhs : α ⟨0, by omega⟩ + ((2 : ℤ) - 1) * α ⟨2, by omega⟩ = 0 := by simp [α]
    omega
  · let I_lit : Ideal (MvPolynomial (Fin 3) k) := singularIdeal F ⊔
      Ideal.span (Set.range fun j : Fin 2 ↦ literalLinearForm g ⟨j.1, by omega⟩)
    have hX0 : MvPolynomial.X (0 : Fin 3) ∈ I_lit := by
      have hform : literalLinearForm g 1 = MvPolynomial.X (0 : Fin 3) := by
        simp [literalLinearForm, Fin.sum_univ_three, g, permGL_val_apply, σ]
      rw [← hform]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨1, by omega⟩, rfl⟩)
    have hX2 : MvPolynomial.X (2 : Fin 3) ∈ I_lit := by
      have hform : literalLinearForm g 0 = MvPolynomial.X (2 : Fin 3) := by
        simp [literalLinearForm, Fin.sum_univ_three, g, permGL_val_apply, σ]
      rw [← hform]
      exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩)
    have hX1 : MvPolynomial.X (1 : Fin 3) ∈ I_lit := by
      have hp1 : MvPolynomial.pderiv (1 : Fin 3) F =
          MvPolynomial.C (2 : k) * MvPolynomial.X 1 := by
        simp only [F, sq, MvPolynomial.pderiv_mul, MvPolynomial.pderiv_X, Pi.single_eq_same,
          one_mul, mul_one]
        rw [← two_mul, ← map_ofNat MvPolynomial.C]
      have hmem2 : MvPolynomial.C (2 : k) * MvPolynomial.X (1 : Fin 3) ∈ I_lit := by
        rw [← hp1]
        exact Ideal.mem_sup_left (Ideal.subset_span (Set.mem_insert_of_mem _ ⟨1, rfl⟩))
      have hmul := I_lit.mul_mem_left (MvPolynomial.C (2 : k)⁻¹) hmem2
      rwa [← mul_assoc, ← map_mul, inv_mul_cancel₀ h2, map_one, one_mul] at hmul
    have hirr_le : irrelevantIdeal (N := 2) (k := k) ≤ I_lit := by
      rw [irrelevantIdeal_def, Ideal.span_le]
      rintro _ ⟨i, rfl⟩
      fin_cases i
      · exact hX0
      · exact hX1
      · exact hX2
    have hle_neg_one : projDim I_lit ≤ -1 := by
      calc projDim I_lit ≤ projDim (irrelevantIdeal (N := 2) (k := k)) := projDim_le_of_le hirr_le
        _ = -1 := projDim_irrelevantIdeal
    change projDim I_lit < (0 : ℤ)
    omega

/-- **Sharp repaired statement of Proposition 3.1**: replacing
$(g \cdot X)_i$ in `main.tex:857` by $(g^{-1} \cdot X)_i = \sum_{j=0}^N (g^{-1})_{ij} X_j$
(`invLinearForm`) yields $\dim(H_{\mathrm{sing}} \cap ((g^{-1} \cdot X)_0 = \dots =
(g^{-1} \cdot X)_{v-1} = 0)) \ge s$ for all $g \in \mathrm{GL}_{N+1}(k)$, monotone weights $\alpha$,
and $u + v + s = N$. -/
theorem prop_3_1_repaired {N d : ℕ} {k : Type*} [Field k] (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v s : ℕ} (huvs : u + v + s = N)
    (hlt : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) <
      α ⟨u, by omega⟩ + ((d : ℤ) - 1) * α ⟨v, by omega⟩) :
    (s : ℤ) ≤ projDim (singularIdeal F ⊔
      Ideal.span (Set.range fun j : Fin v ↦ invLinearForm g ⟨j.1, by omega⟩)) :=
  benoist_projDim_inter_ge hd hF hF0 g hα_mono huvs hlt

end Prop31Erratum

end Papers.arxiv_2312_09774
