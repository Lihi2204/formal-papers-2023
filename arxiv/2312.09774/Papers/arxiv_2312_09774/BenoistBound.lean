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

public import Papers.arxiv_2312_09774.AlphaDegree

import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import TauCeti.RingTheory.KrullDimension.FiniteType

/-!
# Benoist's Lower Bound on the $\alpha$-Degree via the Singular Locus

This module formalizes Section 3 of Thomas Mordant, *A note on the
semistability of singular projective hypersurfaces* (`arXiv:2312.09774`), relating the
$\alpha$-degree $\deg_\alpha(F_H \circ g)$ to the projective dimension of the singular locus
$H_{\mathrm{sing}}$:

1. **Irrelevant ideal, singular Jacobian ideal, and projective dimension**:
   `irrelevantIdeal`, `singularIdeal`, `projDim`, monotonicity (`projDim_le_of_le`),
   invariance under $\mathrm{GL}_{N+1}(k)$ (`projDim_map_linearSubst`), and the Krull height
   dimension lower bound `projDim_span_finset_ge`.
2. **Triangular decomposition (`main.tex:874-879`)**:
   `triangularPoly` decomposing $F = \sum_{i=0}^N X_i P_i$ with $P_i \in k[X_i, \dots, X_N]_{d-1}$.
3. **Benoist's lower bound and corollaries**:
   Lemma 3.2 (`exists_lt_dvd_of_alphaDeg_lt`), Lemma 3.3 (`singularIdeal_sup_span_X_le`),
   Proposition 3.1 (`benoist_projDim_inter_ge`, `benoist_projDim_ge`),
   Corollary 3.4 (`alphaDeg_ge_of_projDim`), and Corollary 3.5 (`sum_le_mul_alphaDeg_of_projDim`).

## Main declarations

* `Papers.arxiv_2312_09774.irrelevantIdeal`, `Papers.arxiv_2312_09774.singularIdeal`,
  `Papers.arxiv_2312_09774.projDim`, `Papers.arxiv_2312_09774.projDim_ge_neg_one`,
  `Papers.arxiv_2312_09774.projDim_le_of_le`, `Papers.arxiv_2312_09774.projDim_lt_of_ge_int`,
  `Papers.arxiv_2312_09774.projDim_eq_neg_one_iff`,
  `Papers.arxiv_2312_09774.projDim_map_linearSubst`,
  `Papers.arxiv_2312_09774.projDim_span_finset_ge`.
* `Papers.arxiv_2312_09774.triangularPoly`,
  `Papers.arxiv_2312_09774.sum_X_mul_triangularPoly`,
  `Papers.arxiv_2312_09774.triangularPoly_isHomogeneous`,
  `Papers.arxiv_2312_09774.triangularPoly_coeff_eq_zero_of_lt`.
* `Papers.arxiv_2312_09774.exists_lt_dvd_of_alphaDeg_lt`,
  `Papers.arxiv_2312_09774.singularIdeal_sup_span_X_le`,
  `Papers.arxiv_2312_09774.invLinearForm`,
  `Papers.arxiv_2312_09774.benoist_projDim_inter_ge`,
  `Papers.arxiv_2312_09774.benoist_projDim_ge`,
  `Papers.arxiv_2312_09774.alphaDeg_ge_of_projDim`,
  `Papers.arxiv_2312_09774.sum_le_mul_alphaDeg_of_projDim`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Section `\label{secBenoist}`:
  * `\label{alpha sing}` (Proposition 3.1): `benoist_projDim_inter_ge`, `benoist_projDim_ge`.
  * `\label{alpha sing pol depends}` (Lemma 3.2): `exists_lt_dvd_of_alphaDeg_lt`.
  * `\label{Z sing}` (Lemma 3.3): `singularIdeal_sup_span_X_le`.
  * `\label{alpha isol}` (Corollary 3.4): `alphaDeg_ge_of_projDim`.
  * `\label{alpha isol 2}` (Corollary 3.5): `sum_le_mul_alphaDeg_of_projDim`.

## Formalization Notes

* In `main.tex:857` (Proposition 3.1 `\label{alpha sing}`), the coordinate hyperplanes cut out
  on $H_{\mathrm{sing}}$ are written $((g \cdot X)_0 = \dots = (g \cdot X)_{v-1} = 0)$, whereas
  under the paper's convention $g^{-1}(H) = V(F_H \circ g)$ (`main.tex:792, 871`), transporting
  $(X_0 = \dots = X_{v-1} = 0)$ back by $g$ yields
  $H_{\mathrm{sing}} \cap ((g^{-1} \cdot X)_0 = \dots = (g^{-1} \cdot X)_{v-1} = 0)$
  (`invLinearForm`).
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial
open scoped BigOperators Matrix

/-! ### 1. Irrelevant Ideal, Singular Ideal, and Projective Dimension -/

section ProjectiveDimension

variable {N : ℕ}

/-- The irrelevant maximal ideal `(X₀, ..., X_N)` of `MvPolynomial (Fin (N + 1)) k`. -/
noncomputable def irrelevantIdeal {k : Type*} [CommRing k] :
    Ideal (MvPolynomial (Fin (N + 1)) k) :=
  Ideal.span (Set.range MvPolynomial.X)

/-- Definitional unfolding of `irrelevantIdeal`. -/
theorem irrelevantIdeal_def {k : Type*} [CommRing k] :
    (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k)) =
      Ideal.span (Set.range MvPolynomial.X) := rfl

/-- The Jacobian (singular) ideal `(F, ∂F/∂X₀, ..., ∂F/∂X_N)` defining the singular locus
`H_sing` of the hypersurface `V(F) ⊂ ℙ^N_k`. -/
noncomputable def singularIdeal {k : Type*} [CommRing k] (F : MvPolynomial (Fin (N + 1)) k) :
    Ideal (MvPolynomial (Fin (N + 1)) k) :=
  Ideal.span (insert F (Set.range fun i : Fin (N + 1) ↦ MvPolynomial.pderiv i F))

/-- Definitional unfolding of `singularIdeal`. -/
theorem singularIdeal_def {k : Type*} [CommRing k] (F : MvPolynomial (Fin (N + 1)) k) :
    singularIdeal F =
      Ideal.span (insert F (Set.range fun i : Fin (N + 1) ↦ MvPolynomial.pderiv i F)) := rfl

private theorem monomial_eq_X_mul_sub {k : Type*} [CommRing k]
    (m : Fin (N + 1) →₀ ℕ) (i : Fin (N + 1)) (hi : m i ≠ 0) (c : k) :
    MvPolynomial.monomial m c =
      MvPolynomial.X i * MvPolynomial.monomial (m - Finsupp.single i 1) c := by
  rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul]
  have hadd : Finsupp.single i 1 + (m - Finsupp.single i 1) = m :=
    add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hi))
  rw [hadd]

private theorem mem_irrelevantIdeal_iff_coeff_zero {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin (N + 1)) k) :
    f ∈ (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k)) ↔ f.coeff 0 = 0 := by
  classical
  constructor
  · intro hf
    refine Submodule.span_induction ?_ (by simp) (fun _ _ _ _ ha hb ↦ by simp [ha, hb])
      (fun a _ _ hb ↦ by simp [MvPolynomial.coeff_mul, hb]) hf
    rintro _ ⟨i, rfl⟩
    simp [MvPolynomial.coeff_X]
  · intro hf0
    rw [f.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hm0 : m ≠ 0 := fun h ↦ MvPolynomial.mem_support_iff.mp hm (h ▸ hf0)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    rw [Finsupp.coe_zero, Pi.zero_apply] at hi
    rw [monomial_eq_X_mul_sub m i hi (f.coeff m)]
    exact Ideal.mul_mem_right _ _ (Ideal.subset_span ⟨i, rfl⟩)

private theorem isHomogeneous_mem_irrelevantIdeal {k : Type*} [CommRing k] {d : ℕ} (hd : 1 ≤ d)
    {f : MvPolynomial (Fin (N + 1)) k} (hf : f.IsHomogeneous d) :
    f ∈ (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k)) := by
  rw [mem_irrelevantIdeal_iff_coeff_zero]
  exact hf.coeff_eq_zero (by simp; omega)

private theorem eval_zero_eq_coeff_zero {k : Type*} [CommRing k]
    (f : MvPolynomial (Fin (N + 1)) k) :
    MvPolynomial.eval (0 : Fin (N + 1) → k) f = f.coeff 0 := by
  classical
  rw [MvPolynomial.eval_eq']
  by_cases h0 : (0 : Fin (N + 1) →₀ ℕ) ∈ f.support
  · rw [Finset.sum_eq_single 0]
    · simp
    · intro m _ hm0
      obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
      rw [Finsupp.coe_zero, Pi.zero_apply] at hi
      rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]
    · intro h; exact absurd h0 h
  · rw [MvPolynomial.notMem_support_iff.mp h0]
    refine Finset.sum_eq_zero fun m hm ↦ ?_
    have hm0 : m ≠ 0 := fun h ↦ h0 (h ▸ hm)
    obtain ⟨i, hi⟩ := Finsupp.ne_iff.mp hm0
    rw [Finsupp.coe_zero, Pi.zero_apply] at hi
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi]), mul_zero]

private theorem ker_eval_zero_eq_irrelevantIdeal (k : Type*) [CommRing k] :
    RingHom.ker (MvPolynomial.eval (0 : Fin (N + 1) → k)) = irrelevantIdeal := by
  ext f
  rw [RingHom.mem_ker, eval_zero_eq_coeff_zero, mem_irrelevantIdeal_iff_coeff_zero]

private noncomputable def quotientIrrelevantRingEquiv (k : Type*) [CommRing k] :
    (MvPolynomial (Fin (N + 1)) k ⧸ (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k))) ≃+*
      k := by
  refine (Ideal.quotEquivOfEq (ker_eval_zero_eq_irrelevantIdeal k).symm).trans
    (RingHom.quotientKerEquivOfSurjective fun c ↦ ?_)
  exact ⟨MvPolynomial.C c, by simp⟩

private theorem irrelevantIdeal_isMaximal (k : Type*) [Field k] :
    (irrelevantIdeal (N := N) (k := k)).IsMaximal := by
  rw [← ker_eval_zero_eq_irrelevantIdeal k]
  exact RingHom.ker_isMaximal_of_surjective _ fun c ↦ ⟨MvPolynomial.C c, by simp⟩

private theorem ringKrullDim_quotient_irrelevantIdeal (k : Type*) [Field k] :
    ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸
      (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k))) = 0 := by
  rw [ringKrullDim_eq_of_ringEquiv (quotientIrrelevantRingEquiv k), ringKrullDim_eq_zero_of_field]

/-- The projective dimension `dim V_+(I) ∈ {-1, 0, ..., N}` of an ideal `I` in
`MvPolynomial (Fin (N + 1)) k`, equal to `-1` when no prime `p ⊇ I` avoiding `irrelevantIdeal`
has positive quotient Krull dimension, and otherwise the supremum of `dim(S ⧸ p) - 1`. -/
noncomputable def projDim {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin (N + 1)) k)) : ℤ := by
  classical
  let S := MvPolynomial (Fin (N + 1)) k
  let dims : Set ℤ :=
    { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal S, p.IsPrime ∧ I ≤ p ∧ ¬ irrelevantIdeal ≤ p ∧
      ringKrullDim (S ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) }
  exact if dims.Nonempty then sSup dims else -1

/-- Definitional unfolding of `projDim`. -/
theorem projDim_def {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    projDim I = by
      classical
      let S := MvPolynomial (Fin (N + 1)) k
      let dims : Set ℤ :=
        { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal S, p.IsPrime ∧ I ≤ p ∧ ¬ irrelevantIdeal ≤ p ∧
          ringKrullDim (S ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) }
      exact if dims.Nonempty then sSup dims else -1 := rfl

private theorem projDim_set_bddAbove {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    BddAbove { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal (MvPolynomial (Fin (N + 1)) k),
      p.IsPrime ∧ I ≤ p ∧ ¬ irrelevantIdeal ≤ p ∧
      ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) } := by
  refine ⟨(N : ℤ), ?_⟩
  rintro n ⟨hn0, p, _, _, _, hdim⟩
  have hle : ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) ≤
      ringKrullDim (MvPolynomial (Fin (N + 1)) k) :=
    ringKrullDim_quotient_le p
  rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
    ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at hle
  have hnat : (n + 1).toNat ≤ N + 1 := by exact_mod_cast hle
  omega

/-- The projective dimension of any ideal is at least `-1`. -/
theorem projDim_ge_neg_one {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin (N + 1)) k)) : -1 ≤ projDim I := by
  dsimp only [projDim]
  split_ifs with hne
  · obtain ⟨n, hn⟩ := hne
    have h0 : 0 ≤ n := hn.1
    exact (by omega : (-1 : ℤ) ≤ n).trans (le_csSup (projDim_set_bddAbove I) hn)
  · exact le_rfl

/-- Projective dimension is antitone with respect to ideal inclusion. -/
theorem projDim_le_of_le {k : Type*} [Field k]
    {I J : Ideal (MvPolynomial (Fin (N + 1)) k)} (hIJ : I ≤ J) :
    projDim J ≤ projDim I := by
  by_cases hJ :
      { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal (MvPolynomial (Fin (N + 1)) k),
        p.IsPrime ∧ J ≤ p ∧ ¬ irrelevantIdeal ≤ p ∧
        ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) }.Nonempty
  · have hI :
        { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal (MvPolynomial (Fin (N + 1)) k),
          p.IsPrime ∧ I ≤ p ∧ ¬ irrelevantIdeal ≤ p ∧
          ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) =
            ((n + 1).toNat : WithBot ℕ∞) }.Nonempty := by
      obtain ⟨n, hn0, p, hp, hJp, hIrr, hdim⟩ := hJ
      exact ⟨n, hn0, p, hp, hIJ.trans hJp, hIrr, hdim⟩
    dsimp only [projDim]
    simp only [hJ, hI, ↓reduceIte]
    refine csSup_le_csSup (projDim_set_bddAbove I) hJ ?_
    rintro n ⟨hn0, p, hp, hJp, hIrr, hdim⟩
    exact ⟨hn0, p, hp, hIJ.trans hJp, hIrr, hdim⟩
  · have hJ_eq : projDim J = -1 := by
      dsimp only [projDim]
      simp only [hJ, ↓reduceIte]
    rw [hJ_eq]
    exact projDim_ge_neg_one I

private theorem le_projDim_of_exists_prime {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin (N + 1)) k)} {s : ℤ} (hs : 0 ≤ s)
    {p : Ideal (MvPolynomial (Fin (N + 1)) k)} (hp : p.IsPrime)
    (hIp : I ≤ p) (hIrr : ¬ irrelevantIdeal ≤ p)
    (hdim : ((s + 1).toNat : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p)) :
    s ≤ projDim I := by
  have : IsDomain (MvPolynomial (Fin (N + 1)) k ⧸ p) := Ideal.Quotient.isDomain p
  let m : ℕ := (Algebra.trdeg k (MvPolynomial (Fin (N + 1)) k ⧸ p)).toNat
  have hm : ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) = (m : WithBot ℕ∞) :=
    TauCeti.ringKrullDim_eq_toNat_trdeg k _
  rw [hm] at hdim
  have hsm : (s + 1).toNat ≤ m := by exact_mod_cast hdim
  let n : ℤ := (m : ℤ) - 1
  have hn0 : 0 ≤ n := by omega
  have hmem : n ∈ { n : ℤ | 0 ≤ n ∧ ∃ q : Ideal (MvPolynomial (Fin (N + 1)) k),
      q.IsPrime ∧ I ≤ q ∧ ¬ irrelevantIdeal ≤ q ∧
      ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ q) = ((n + 1).toNat : WithBot ℕ∞) } := by
    refine ⟨hn0, p, hp, hIp, hIrr, ?_⟩
    rw [hm]
    congr 2
    omega
  dsimp only [projDim]
  split_ifs with hne
  · exact (by omega : s ≤ n).trans (le_csSup (projDim_set_bddAbove I) hmem)
  · exact absurd ⟨n, hmem⟩ hne

/-- If `projDim I < c` for `c ≥ 0`, then no prime `p ≥ I` avoiding `irrelevantIdeal` has quotient
Krull dimension at least `(c + 1).toNat`. -/
theorem projDim_lt_of_ge_int {k : Type*} [Field k]
    {I : Ideal (MvPolynomial (Fin (N + 1)) k)} {c : ℤ} (hc : 0 ≤ c) (hlt : projDim I < c)
    {p : Ideal (MvPolynomial (Fin (N + 1)) k)} (hp : p.IsPrime)
    (hIp : I ≤ p) (hIrr : ¬ irrelevantIdeal ≤ p) :
    ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) < ((c + 1).toNat : WithBot ℕ∞) := by
  by_contra hge
  push Not at hge
  exact not_lt_of_ge (le_projDim_of_exists_prime hc hp hIp hIrr hge) hlt

/-- `projDim I = -1` if and only if every prime `p ≥ I` avoiding `irrelevantIdeal` has zero
quotient Krull dimension. -/
theorem projDim_eq_neg_one_iff {k : Type*} [Field k]
    (I : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    projDim I = -1 ↔
      ∀ p : Ideal (MvPolynomial (Fin (N + 1)) k), p.IsPrime → I ≤ p → ¬ irrelevantIdeal ≤ p →
        ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) = 0 := by
  constructor
  · intro heq p hp hIp hIrr
    have hlt : ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) < ((1 : ℕ) : WithBot ℕ∞) :=
      projDim_lt_of_ge_int le_rfl (by omega) hp hIp hIrr
    have : Nontrivial (MvPolynomial (Fin (N + 1)) k ⧸ p) :=
      Ideal.Quotient.nontrivial_iff.mpr hp.ne_top
    have h0 : (0 : WithBot ℕ∞) ≤ ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) :=
      ringKrullDim_nonneg_of_nontrivial
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) = (m : WithBot ℕ∞) :=
      ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg k _⟩
    rw [hm] at hlt h0 ⊢
    have hm1 : m < 1 := by exact_mod_cast hlt
    have hm0 : m = 0 := by omega
    simp [hm0]
  · intro hall
    dsimp only [projDim]
    split_ifs with hne
    · exfalso
      obtain ⟨n, hn0, p, hp, hIp, hIrr, hdim⟩ := hne
      rw [hall p hp hIp hIrr] at hdim
      have h0 : (n + 1).toNat = 0 := by exact_mod_cast hdim.symm
      omega
    · rfl

private theorem linearSubst_inv_cancel {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (f : MvPolynomial (Fin (N + 1)) k) :
    MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.linearSubst g.val f) = f := by
  rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
  have hmul : g.val * g⁻¹.val = 1 := by
    rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel, Matrix.GeneralLinearGroup.coe_one]
  rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]

private noncomputable def linearSubstRingEquiv {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) :
    MvPolynomial (Fin (N + 1)) k ≃+* MvPolynomial (Fin (N + 1)) k where
  toFun := MvPolynomial.linearSubst g.val
  invFun := MvPolynomial.linearSubst g⁻¹.val
  left_inv := linearSubst_inv_cancel g
  right_inv := fun f ↦ by simpa using linearSubst_inv_cancel g⁻¹ f
  map_mul' := map_mul _
  map_add' := map_add _

private theorem ideal_map_linearSubst_inv {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (I : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    (I.map (MvPolynomial.linearSubst g.val).toRingHom).map
      (MvPolynomial.linearSubst g⁻¹.val).toRingHom = I := by
  rw [Ideal.map_map]
  have hcomp : (MvPolynomial.linearSubst g⁻¹.val).comp (MvPolynomial.linearSubst g.val) =
      AlgHom.id k (MvPolynomial (Fin (N + 1)) k) :=
    MvPolynomial.algHom_ext fun i ↦ linearSubst_inv_cancel g (MvPolynomial.X i)
  have hcomp_rh : (MvPolynomial.linearSubst g⁻¹.val).toRingHom.comp
      (MvPolynomial.linearSubst g.val).toRingHom = RingHom.id _ :=
    congrArg AlgHom.toRingHom hcomp
  rw [hcomp_rh, Ideal.map_id]

private theorem map_irrelevantIdeal_linearSubst {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) :
    (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k)).map
      (MvPolynomial.linearSubst g.val).toRingHom = irrelevantIdeal := by
  refine le_antisymm ?_ ?_
  · rw [irrelevantIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
    change MvPolynomial.linearSubst g.val (MvPolynomial.X i) ∈ irrelevantIdeal
    rw [MvPolynomial.linearSubst_X]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)
  · let J : Ideal (MvPolynomial (Fin (N + 1)) k) :=
      (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k)).map
        (MvPolynomial.linearSubst g.val).toRingHom
    change irrelevantIdeal ≤ J
    rw [irrelevantIdeal, Ideal.span_le]
    rintro _ ⟨i, rfl⟩
    rw [SetLike.mem_coe]
    have hinv : (MvPolynomial.linearSubst g.val).toRingHom
        (MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.X i)) = MvPolynomial.X i := by
      simpa using linearSubst_inv_cancel g⁻¹ (MvPolynomial.X i)
    rw [← hinv]
    refine Ideal.mem_map_of_mem _ ?_
    rw [MvPolynomial.linearSubst_X]
    exact Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ (Ideal.subset_span ⟨j, rfl⟩)

/-- Linear coordinate transformations in `GL_{N+1}(k)` preserve `projDim`. -/
theorem projDim_map_linearSubst {k : Type*} [Field k]
    (g : GL (Fin (N + 1)) k) (I : Ideal (MvPolynomial (Fin (N + 1)) k)) :
    projDim (I.map (MvPolynomial.linearSubst g.val).toRingHom) = projDim I := by
  let e := linearSubstRingEquiv g
  have he_coe : (e.toRingHom : MvPolynomial (Fin (N + 1)) k →+* _) =
      (MvPolynomial.linearSubst g.val).toRingHom := rfl
  have hes_coe : (e.symm.toRingHom : MvPolynomial (Fin (N + 1)) k →+* _) =
      (MvPolynomial.linearSubst g⁻¹.val).toRingHom := rfl
  have hIrr_map : (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k)).map e.toRingHom =
      irrelevantIdeal := by
    rw [he_coe]; exact map_irrelevantIdeal_linearSubst g
  have hIrr_symm : (irrelevantIdeal : Ideal (MvPolynomial (Fin (N + 1)) k)).map e.symm.toRingHom =
      irrelevantIdeal := by
    rw [hes_coe]; exact map_irrelevantIdeal_linearSubst g⁻¹
  suffices hsets :
      { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal (MvPolynomial (Fin (N + 1)) k),
        p.IsPrime ∧ I.map (MvPolynomial.linearSubst g.val).toRingHom ≤ p ∧
        ¬ irrelevantIdeal ≤ p ∧
        ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) } =
      { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal (MvPolynomial (Fin (N + 1)) k),
        p.IsPrime ∧ I ≤ p ∧ ¬ irrelevantIdeal ≤ p ∧
        ringKrullDim (MvPolynomial (Fin (N + 1)) k ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) } by
    dsimp only [projDim]
    rw [hsets]
  ext n
  refine ⟨?_, ?_⟩
  · rintro ⟨hn0, p, hp, hIp, hIrr, hdim⟩
    refine ⟨hn0, p.map e.symm.toRingHom, Ideal.map_isPrime_of_equiv e.symm, ?_, ?_, ?_⟩
    · rw [hes_coe]
      have h1 := Ideal.map_mono (f := (MvPolynomial.linearSubst g⁻¹.val).toRingHom) hIp
      rwa [ideal_map_linearSubst_inv g I] at h1
    · intro hle
      apply hIrr
      have h1 := Ideal.map_mono (f := e.toRingHom) hle
      rw [hIrr_map, he_coe, hes_coe] at h1
      simpa using (ideal_map_linearSubst_inv g⁻¹ p) ▸ h1
    · rw [ringKrullDim_eq_of_ringEquiv
        (Ideal.quotientEquiv p (p.map e.symm.toRingHom) e.symm rfl).symm, hdim]
  · rintro ⟨hn0, p, hp, hIp, hIrr, hdim⟩
    refine ⟨hn0, p.map e.toRingHom, Ideal.map_isPrime_of_equiv e, ?_, ?_, ?_⟩
    · rw [he_coe]; exact Ideal.map_mono hIp
    · intro hle
      apply hIrr
      have h1 := Ideal.map_mono (f := e.symm.toRingHom) hle
      rw [hIrr_symm, hes_coe, he_coe, ideal_map_linearSubst_inv g p] at h1
      exact h1
    · rw [ringKrullDim_eq_of_ringEquiv
        (Ideal.quotientEquiv p (p.map e.toRingHom) e rfl).symm, hdim]

/-- Krull's height bound in projective space: an ideal generated by `T.card ≤ r ≤ N` homogeneous
polynomials of positive degree has projective dimension at least `N - r`. -/
theorem projDim_span_finset_ge {k : Type*} [Field k]
    {T : Finset (MvPolynomial (Fin (N + 1)) k)} {r : ℕ}
    (hcard : T.card ≤ r) (hr : r ≤ N)
    (hhom : ∀ f ∈ T, ∃ d : ℕ, 1 ≤ d ∧ f.IsHomogeneous d) :
    (N : ℤ) - (r : ℤ) ≤ projDim (Ideal.span (T : Set (MvPolynomial (Fin (N + 1)) k))) := by
  let S := MvPolynomial (Fin (N + 1)) k
  let I : Ideal S := Ideal.span (T : Set S)
  have hI_le : I ≤ irrelevantIdeal := by
    rw [Ideal.span_le]
    intro f hf
    obtain ⟨d, hd, hfd⟩ := hhom f hf
    exact isHomogeneous_mem_irrelevantIdeal hd hfd
  have hIrrMax : (irrelevantIdeal (N := N) (k := k)).IsMaximal := irrelevantIdeal_isMaximal k
  obtain ⟨p, hp_min, _⟩ := Ideal.exists_minimalPrimes_le hI_le
  have hp_prime : p.IsPrime := hp_min.1.1
  have hht_le : p.height ≤ (r : ℕ∞) :=
    (Ideal.height_le_card_of_mem_minimalPrimes_span_finset hp_min).trans (by exact_mod_cast hcard)
  have hdim_sum : p.height + ringKrullDim (S ⧸ p) = ringKrullDim S :=
    Ideal.height_add_ringKrullDim_quotient_of_finiteType k p
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite, ringKrullDim_eq_zero_of_field,
    zero_add, Nat.card_fin] at hdim_sum
  have hdim_ge : (((N - r + 1 : ℕ) : ℕ∞) : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ p) := by
    obtain ⟨h_nat, hh⟩ : ∃ h_nat : ℕ, p.height = (h_nat : ℕ∞) :=
      ⟨p.height.toNat, (ENat.natCast_toNat (ne_top_of_le_ne_top (by simp) hht_le)).symm⟩
    have hh_le : h_nat ≤ r := by rw [hh] at hht_le; exact_mod_cast hht_le
    rw [hh] at hdim_sum
    have : IsDomain (S ⧸ p) := Ideal.Quotient.isDomain p
    obtain ⟨m, hm⟩ : ∃ m : ℕ, ringKrullDim (S ⧸ p) = (m : WithBot ℕ∞) :=
      ⟨_, TauCeti.ringKrullDim_eq_toNat_trdeg k _⟩
    rw [hm] at hdim_sum ⊢
    have heq : h_nat + m = N + 1 := by exact_mod_cast hdim_sum
    have : N - r + 1 ≤ m := by omega
    exact_mod_cast this
  have hnot_Irr : ¬ irrelevantIdeal ≤ p := by
    intro hle
    have heq_p : irrelevantIdeal = p := hIrrMax.eq_of_le hp_prime.ne_top hle
    have h0 := ringKrullDim_quotient_irrelevantIdeal (N := N) k
    rw [heq_p] at h0
    rw [h0] at hdim_ge
    have : N - r + 1 ≤ 0 := by exact_mod_cast hdim_ge
    omega
  have hs0 : (0 : ℤ) ≤ (N : ℤ) - (r : ℤ) := by omega
  have hcast : (((N : ℤ) - (r : ℤ) + 1).toNat : WithBot ℕ∞) ≤ ringKrullDim (S ⧸ p) := by
    have heq_nat : ((N : ℤ) - (r : ℤ) + 1).toNat = N - r + 1 := by omega
    rw [heq_nat]
    exact hdim_ge
  exact le_projDim_of_exists_prime hs0 hp_prime hp_min.1.2 hnot_Irr hcast

end ProjectiveDimension

/-! ### 2. Canonical Triangular Decomposition `F = ∑ i, X_i P_i` -/

section TriangularDecomposition

variable {N : ℕ}

/-- The `i`-th triangular quotient `P_i` in the canonical decomposition `F = ∑ i, X_i P_i`
(when `F.coeff 0 = 0`), collecting all monomials of `F` whose smallest-index variable is `X_i`
and dividing each such monomial by `X_i`. -/
noncomputable def triangularPoly {k : Type*} [CommSemiring k]
    (F : MvPolynomial (Fin (N + 1)) k) (i : Fin (N + 1)) :
    MvPolynomial (Fin (N + 1)) k := by
  classical
  exact ∑ m ∈ F.support.filter (fun m ↦ m i ≠ 0 ∧ ∀ j < i, m j = 0),
    MvPolynomial.monomial (m - Finsupp.single i 1) (F.coeff m)

/-- Coefficient formula for `triangularPoly F i`. -/
theorem triangularPoly_coeff {k : Type*} [CommSemiring k]
    (F : MvPolynomial (Fin (N + 1)) k) (i : Fin (N + 1)) (m : Fin (N + 1) →₀ ℕ) :
    (triangularPoly F i).coeff m =
      if ∀ j < i, m j = 0 then F.coeff (m + Finsupp.single i 1) else 0 := by
  classical
  dsimp only [triangularPoly]
  rw [MvPolynomial.coeff_sum]
  simp_rw [MvPolynomial.coeff_monomial]
  split_ifs with hlt
  · by_cases hsupp : m + Finsupp.single i 1 ∈ F.support
    · rw [Finset.sum_eq_single (m + Finsupp.single i 1)]
      · simp
      · intro b hb hne
        split_ifs with heq
        · exfalso
          apply hne
          have hbi : 1 ≤ b i := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hb).2.1
          rw [← heq, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hbi)]
        · rfl
      · intro hnot
        exfalso
        apply hnot
        refine Finset.mem_filter.mpr ⟨hsupp, ?_, ?_⟩
        · simp
        · intro j hj
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne (ne_of_lt hj),
            hlt j hj, add_zero]
    · rw [MvPolynomial.notMem_support_iff.mp hsupp]
      refine Finset.sum_eq_zero fun b hb ↦ ?_
      split_ifs with heq
      · exfalso
        apply hsupp
        have hbi : 1 ≤ b i := Nat.one_le_iff_ne_zero.mpr (Finset.mem_filter.mp hb).2.1
        rw [← heq, tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr hbi)]
        exact (Finset.mem_filter.mp hb).1
      · rfl
  · refine Finset.sum_eq_zero fun b hb ↦ ?_
    split_ifs with heq
    · exfalso
      apply hlt
      intro j hj
      rw [← heq, Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj), tsub_zero]
      exact (Finset.mem_filter.mp hb).2.2 j hj
    · rfl

/-- Every monomial appearing with nonzero coefficient in `triangularPoly F i` involves only
indeterminates `X_j` with `i ≤ j`. -/
theorem triangularPoly_coeff_eq_zero_of_lt {k : Type*} [CommSemiring k]
    (F : MvPolynomial (Fin (N + 1)) k) (i : Fin (N + 1)) (m : Fin (N + 1) →₀ ℕ)
    (hm : (triangularPoly F i).coeff m ≠ 0) :
    ∀ j < i, m j = 0 := by
  rw [triangularPoly_coeff] at hm
  split_ifs at hm with hlt
  · exact hlt
  · exact absurd rfl hm

/-- If `F` is homogeneous of degree `d ≥ 1`, then `triangularPoly F i` is homogeneous of degree
`d - 1`. -/
theorem triangularPoly_isHomogeneous {k : Type*} [CommSemiring k] {d : ℕ} (hd : 1 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (i : Fin (N + 1)) :
    (triangularPoly F i).IsHomogeneous (d - 1) := by
  intro m hm
  rw [triangularPoly_coeff] at hm
  split_ifs at hm with hlt
  · have hdeg := hF hm
    rw [Finsupp.weight_apply, Finsupp.sum_add_index' (fun _ ↦ rfl) (fun _ _ _ ↦ by simp),
      Finsupp.sum_single_index rfl, Pi.one_apply, smul_eq_mul, mul_one] at hdeg
    rw [Finsupp.weight_apply]
    omega
  · exact absurd rfl hm

/-- Every polynomial `F` with zero constant term decomposes as `∑ i, X_i * triangularPoly F i`. -/
theorem sum_X_mul_triangularPoly {k : Type*} [CommSemiring k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF0 : F.coeff 0 = 0) :
    ∑ i : Fin (N + 1), MvPolynomial.X i * triangularPoly F i = F := by
  classical
  ext m
  rw [MvPolynomial.coeff_sum]
  have hterm : ∀ i : Fin (N + 1),
      (MvPolynomial.X i * triangularPoly F i).coeff m =
        if m i ≠ 0 ∧ ∀ j < i, m j = 0 then F.coeff m else 0 := by
    intro i
    by_cases h1 : 1 ≤ m i
    · have hm_split : m = Finsupp.single i 1 + (m - Finsupp.single i 1) :=
        (add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr h1)).symm
      rw [MvPolynomial.X]
      conv_lhs => rw [hm_split]
      rw [MvPolynomial.coeff_monomial_mul, one_mul, triangularPoly_coeff]
      split_ifs with hlt hcond1 hcond2
      · rw [tsub_add_cancel_of_le (Finsupp.single_le_iff.mpr h1)]
      · exfalso
        exact hcond1 ⟨Nat.one_le_iff_ne_zero.mp h1, fun j hj ↦ by
          have := hlt j hj
          rwa [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj),
            tsub_zero] at this⟩
      · exfalso
        apply hlt
        intro j hj
        rw [Finsupp.coe_tsub, Pi.sub_apply, Finsupp.single_eq_of_ne (ne_of_lt hj), tsub_zero]
        exact hcond2.2 j hj
      · rfl
    · have hmi0 : m i = 0 := by omega
      simp only [hmi0, ne_eq, not_true_eq_false, false_and, ↓reduceIte]
      rw [MvPolynomial.X, MvPolynomial.coeff_mul]
      refine Finset.sum_eq_zero fun ab hab ↦ ?_
      rw [MvPolynomial.coeff_monomial]
      split_ifs with hsingle
      · exfalso
        have hsum := Finset.mem_antidiagonal.mp hab
        have hi := DFunLike.congr_fun hsum i
        rw [Finsupp.coe_add, Pi.add_apply, ← hsingle, Finsupp.single_eq_same, hmi0] at hi
        omega
      · ring
  simp_rw [hterm]
  by_cases hm0 : m = 0
  · subst hm0
    simp [hF0]
  · have hne : m.support.Nonempty := Finsupp.support_nonempty_iff.mpr hm0
    let i₀ := m.support.min' hne
    have hi₀_mem : i₀ ∈ m.support := Finset.min'_mem _ hne
    have hi₀_cond : m i₀ ≠ 0 ∧ ∀ j < i₀, m j = 0 :=
      ⟨Finsupp.mem_support_iff.mp hi₀_mem, fun j hj ↦ by
        by_contra hj0
        exact not_lt_of_ge (Finset.min'_le _ j (Finsupp.mem_support_iff.mpr hj0)) hj⟩
    rw [Finset.sum_eq_single i₀]
    · rw [ite_eq_left_iff]
      intro hnot
      exact absurd hi₀_cond hnot
    · intro i _ hne_i
      split_ifs with hcond
      · exfalso
        rcases lt_trichotomy i i₀ with hlt | rfl | hgt
        · exact hcond.1 (hi₀_cond.2 i hlt)
        · exact hne_i rfl
        · exact hi₀_cond.1 (hcond.2 i₀ hgt)
      · rfl
    · intro hnot
      exact absurd (Finset.mem_univ i₀) hnot

private theorem pderiv_triangularPoly_eq_zero_of_lt {k : Type*} [CommRing k]
    (F : MvPolynomial (Fin (N + 1)) k) {i₀ i : Fin (N + 1)} (hi : i₀ < i) :
    MvPolynomial.pderiv i₀ (triangularPoly F i) = 0 := by
  refine MvPolynomial.pderiv_eq_zero_of_notMem_vars fun hmem ↦ ?_
  rw [MvPolynomial.mem_vars_iff_degreeOf_ne_zero] at hmem
  apply hmem
  rw [MvPolynomial.degreeOf_eq_sup, Finset.sup_eq_zero]
  intro m hm
  exact triangularPoly_coeff_eq_zero_of_lt F i m (MvPolynomial.mem_support_iff.mp hm) i₀ hi

end TriangularDecomposition

/-! ### 3. Benoist's Lower Bound and Corollaries -/

section BenoistBounds

variable {N : ℕ}

/-- **Lemma 3.2**: if `deg_α F < α_u + (d - 1) α_v` for a
nonzero form `F` of degree `d ≥ 1` and monotone weights `α`, then for every `i ≥ u`, every
monomial appearing with nonzero coefficient in `triangularPoly F i` is divisible by some `X_j`
with `j < v` (equivalently, `m j ≠ 0`). -/
theorem exists_lt_dvd_of_alphaDeg_lt {k : Type*} [CommRing k]
    {d : ℕ} (hd : 1 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v : Fin (N + 1)}
    (hlt : alphaDeg α F hF0 < α u + ((d : ℤ) - 1) * α v)
    {i : Fin (N + 1)} (hi : u ≤ i)
    {m : Fin (N + 1) →₀ ℕ} (hm : (triangularPoly F i).coeff m ≠ 0) :
    ∃ j < v, m j ≠ 0 := by
  have hm_coeff : F.coeff (m + Finsupp.single i 1) ≠ 0 := by
    rw [triangularPoly_coeff] at hm
    split_ifs at hm with hlt'
    · exact hm
    · exact absurd rfl hm
  have hdeg_le := le_alphaDeg_of_coeff_ne_zero α hF0 hm_coeff
  rw [alphaMonomialDeg_add, alphaMonomialDeg_single, Nat.cast_one, one_mul] at hdeg_le
  have hα_ui : α u ≤ α i := hα_mono hi
  have hm_deg_lt : alphaMonomialDeg α m < ((d : ℤ) - 1) * α v := by linarith
  have hm_hom := triangularPoly_isHomogeneous hd hF i hm
  rw [Finsupp.weight_apply, Finsupp.sum_fintype _ _ (by simp)] at hm_hom
  simp only [Pi.one_apply, smul_eq_mul, mul_one] at hm_hom
  have hm_sum : (∑ j : Fin (N + 1), (m j : ℤ)) = (d : ℤ) - 1 := by
    have hcast : ((∑ j : Fin (N + 1), m j : ℕ) : ℤ) = ((d - 1 : ℕ) : ℤ) :=
      congrArg Nat.cast hm_hom
    rw [Nat.cast_sum] at hcast
    omega
  by_contra hnot
  push Not at hnot
  have hge : ((d : ℤ) - 1) * α v ≤ alphaMonomialDeg α m := by
    rw [← hm_sum, Finset.sum_mul, alphaMonomialDeg_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases lt_or_ge j v with hjv | hvj
    · simp [hnot j hjv]
    · exact mul_le_mul_of_nonneg_left (hα_mono hvj) (Nat.cast_nonneg _)
  exact not_lt_of_ge hge hm_deg_lt

/-- **Lemma 3.3**: when `u ≤ v` and `deg_α F < α_u + (d - 1) α_v`, the ideal
spanned by `X_0, ..., X_{v-1}` and `P_0, ..., P_{u-1}` contains `singularIdeal F` and
`X_0, ..., X_{v-1}`. -/
theorem singularIdeal_sup_span_X_le {k : Type*} [CommRing k]
    {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v : Fin (N + 1)} (huv : u ≤ v)
    (hlt : alphaDeg α F hF0 < α u + ((d : ℤ) - 1) * α v) :
    singularIdeal F ⊔
      Ideal.span (Set.range fun j : Fin v.1 ↦
        (MvPolynomial.X ⟨j.1, Nat.lt_trans j.2 v.2⟩ : MvPolynomial (Fin (N + 1)) k)) ≤
    Ideal.span
      (Set.range (fun j : Fin v.1 ↦
        (MvPolynomial.X ⟨j.1, Nat.lt_trans j.2 v.2⟩ : MvPolynomial (Fin (N + 1)) k)) ∪
       Set.range (fun i : Fin u.1 ↦
        triangularPoly F ⟨i.1, Nat.lt_trans i.2 u.2⟩)) := by
  classical
  let I_X : Ideal (MvPolynomial (Fin (N + 1)) k) :=
    Ideal.span (Set.range fun j : Fin v.1 ↦ MvPolynomial.X ⟨j.1, Nat.lt_trans j.2 v.2⟩)
  let I_P : Ideal (MvPolynomial (Fin (N + 1)) k) :=
    Ideal.span (Set.range fun i : Fin u.1 ↦ triangularPoly F ⟨i.1, Nat.lt_trans i.2 u.2⟩)
  change singularIdeal F ⊔ I_X ≤ Ideal.span _
  rw [Ideal.span_union]
  change singularIdeal F ⊔ I_X ≤ I_X ⊔ I_P
  have hP_all : ∀ i : Fin (N + 1), triangularPoly F i ∈ I_X ⊔ I_P := by
    intro i
    by_cases hiu : i.1 < u.1
    · exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨i.1, hiu⟩, rfl⟩)
    · have hui : u ≤ i := Fin.le_def.mpr (Nat.not_lt.mp hiu)
      rw [(triangularPoly F i).as_sum]
      refine Ideal.sum_mem _ fun m hm ↦ ?_
      obtain ⟨j, hjv, hmj⟩ := exists_lt_dvd_of_alphaDeg_lt (by omega) hF hF0 hα_mono hlt hui
        (MvPolynomial.mem_support_iff.mp hm)
      rw [monomial_eq_X_mul_sub m j hmj ((triangularPoly F i).coeff m)]
      refine Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ?_)
      exact Ideal.subset_span ⟨⟨j.1, Fin.lt_def.mp hjv⟩, rfl⟩
  have hF_eq : F = ∑ i : Fin (N + 1), MvPolynomial.X i * triangularPoly F i :=
    (sum_X_mul_triangularPoly (hF.coeff_eq_zero (by simp; omega))).symm
  have hF_mem : F ∈ I_X ⊔ I_P := by
    rw [hF_eq]
    exact Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ (hP_all i)
  refine sup_le ?_ le_sup_left
  rw [singularIdeal, Ideal.span_le]
  rintro _ (rfl | ⟨i₀, rfl⟩)
  · exact hF_mem
  · dsimp only
    rw [hF_eq, map_sum]
    refine Ideal.sum_mem _ fun i _ ↦ ?_
    rw [Derivation.leibniz, MvPolynomial.pderiv_X, Pi.single_apply, smul_eq_mul]
    refine Ideal.add_mem _ ?_ ?_
    · by_cases hiv : i.1 < v.1
      · exact Ideal.mem_sup_left (Ideal.mul_mem_right _ _
          (Ideal.subset_span ⟨⟨i.1, hiv⟩, rfl⟩))
      · have hvi : v ≤ i := Fin.le_def.mpr (Nat.not_lt.mp hiv)
        by_cases hi₀v : i₀.1 < v.1
        · have hi₀i : i₀ < i := lt_of_lt_of_le (Fin.lt_def.mpr hi₀v) hvi
          rw [pderiv_triangularPoly_eq_zero_of_lt F hi₀i, mul_zero]
          exact Submodule.zero_mem _
        · have hui : u ≤ i := huv.trans hvi
          refine Ideal.mul_mem_left _ _ ?_
          rw [(MvPolynomial.pderiv i₀ (triangularPoly F i)).as_sum]
          refine Ideal.sum_mem _ fun m hm ↦ ?_
          have hm_pd := MvPolynomial.mem_support_iff.mp hm
          rw [MvPolynomial.coeff_pderiv] at hm_pd
          obtain ⟨j, hjv, hmj⟩ := exists_lt_dvd_of_alphaDeg_lt (by omega) hF hF0 hα_mono hlt hui
            (left_ne_zero_of_mul hm_pd)
          have hji₀ : j ≠ i₀ := fun h ↦ hi₀v (h ▸ Fin.lt_def.mp hjv)
          rw [Finsupp.coe_add, Pi.add_apply, Finsupp.single_eq_of_ne hji₀, add_zero] at hmj
          rw [monomial_eq_X_mul_sub m j hmj
            ((MvPolynomial.pderiv i₀ (triangularPoly F i)).coeff m)]
          refine Ideal.mem_sup_left (Ideal.mul_mem_right _ _ ?_)
          exact Ideal.subset_span ⟨⟨j.1, Fin.lt_def.mp hjv⟩, rfl⟩
    · split_ifs with hi₀i
      · subst hi₀i
        simp only [smul_eq_mul, mul_one]
        exact hP_all i
      · simp only [smul_eq_mul, mul_zero]
        exact Submodule.zero_mem _

/-- The `j`-th linear form `(g⁻¹ · X)_j = ∑ l, (g⁻¹)_{j,l} X_l`, whose zero locus is the
image under `g` of the coordinate hyperplane `(X_j = 0)`. -/
noncomputable def invLinearForm {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (j : Fin (N + 1)) : MvPolynomial (Fin (N + 1)) k :=
  ∑ l : Fin (N + 1), MvPolynomial.C ((g⁻¹.val) j l) * MvPolynomial.X l

/-- Definitional unfolding lemma for `invLinearForm`. -/
theorem invLinearForm_def {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (j : Fin (N + 1)) :
    invLinearForm g j =
      ∑ l : Fin (N + 1), MvPolynomial.C ((g⁻¹.val) j l) * MvPolynomial.X l := rfl

@[simp]
theorem linearSubst_invLinearForm {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (j : Fin (N + 1)) :
    MvPolynomial.linearSubst g.val (invLinearForm g j) = MvPolynomial.X j := by
  simp only [invLinearForm, map_sum, map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq,
    MvPolynomial.linearSubst_X, Finset.mul_sum]
  rw [Finset.sum_comm]
  have hmul : ∀ m : Fin (N + 1),
      (∑ l : Fin (N + 1), MvPolynomial.C ((g⁻¹.val) j l) *
        (MvPolynomial.C ((g.val) l m) * MvPolynomial.X m)) =
      MvPolynomial.C ((1 : Matrix (Fin (N + 1)) (Fin (N + 1)) k) j m) * MvPolynomial.X m := by
    intro m
    have hentry : (1 : Matrix (Fin (N + 1)) (Fin (N + 1)) k) j m =
        ∑ l : Fin (N + 1), (g⁻¹.val) j l * (g.val) l m := by
      have h1 : g⁻¹.val * g.val = 1 := by
        rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
          Matrix.GeneralLinearGroup.coe_one]
      rw [← h1, Matrix.mul_apply]
    rw [hentry, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun l _ ↦ ?_
    rw [map_mul, mul_assoc]
  rw [Finset.sum_congr rfl fun m _ ↦ hmul m]
  rw [Finset.sum_eq_single j]
  · rw [Matrix.one_apply_eq, map_one, one_mul]
  · intro m _ hmj
    rw [Matrix.one_apply_ne (Ne.symm hmj), map_zero, zero_mul]
  · intro h; exact absurd (Finset.mem_univ _) h

private theorem singularIdeal_linearSubst {k : Type*} [CommRing k]
    (g : GL (Fin (N + 1)) k) (F : MvPolynomial (Fin (N + 1)) k) :
    singularIdeal (MvPolynomial.linearSubst g.val F) =
      (singularIdeal F).map (MvPolynomial.linearSubst g.val).toRingHom := by
  refine le_antisymm ?_ ?_
  · rw [singularIdeal, Ideal.span_le]
    rintro _ (rfl | ⟨j, rfl⟩)
    · exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inl rfl))
    · dsimp only
      rw [MvPolynomial.pderiv_linearSubst g.val j F]
      refine Ideal.sum_mem _ fun i _ ↦ Ideal.mul_mem_left _ _ ?_
      exact Ideal.mem_map_of_mem _ (Ideal.subset_span (Or.inr ⟨i, rfl⟩))
  · rw [singularIdeal, Ideal.map_span, Ideal.span_le]
    rintro _ ⟨_, (rfl | ⟨i, rfl⟩), rfl⟩
    · exact Ideal.subset_span (Or.inl rfl)
    · have hp : MvPolynomial.pderiv i F =
          ∑ j, MvPolynomial.C ((g⁻¹.val) j i) *
            MvPolynomial.linearSubst g⁻¹.val
              (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F)) := by
        nth_rw 1 [← linearSubst_inv_cancel g F]
        exact MvPolynomial.pderiv_linearSubst g⁻¹.val i (MvPolynomial.linearSubst g.val F)
      change MvPolynomial.linearSubst g.val (MvPolynomial.pderiv i F) ∈ _
      rw [hp, map_sum]
      refine Ideal.sum_mem _ fun j _ ↦ ?_
      rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
      have hrt : MvPolynomial.linearSubst g.val
          (MvPolynomial.linearSubst g⁻¹.val
            (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F))) =
          MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F) := by
        simpa using linearSubst_inv_cancel g⁻¹
          (MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F))
      rw [hrt]
      have hmem_gen : MvPolynomial.pderiv j (MvPolynomial.linearSubst g.val F) ∈
          insert (MvPolynomial.linearSubst g.val F)
            (Set.range fun l : Fin (N + 1) ↦
              MvPolynomial.pderiv l (MvPolynomial.linearSubst g.val F)) :=
        Set.mem_insert_of_mem _ ⟨j, rfl⟩
      exact Ideal.mul_mem_left _ _ (Ideal.subset_span hmem_gen)

private theorem benoist_projDim_id {k : Type*} [Field k]
    {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v s : ℕ} (huvs : u + v + s = N)
    (hlt : alphaDeg α F hF0 < α ⟨u, by omega⟩ + ((d : ℤ) - 1) * α ⟨v, by omega⟩) :
    (s : ℤ) ≤ projDim (singularIdeal F ⊔
      Ideal.span (Set.range fun j : Fin v ↦
        (MvPolynomial.X ⟨j.1, by omega⟩ : MvPolynomial (Fin (N + 1)) k))) := by
  classical
  have hle_case : ∀ {u₀ v₀ : ℕ} (huv₀ : u₀ + v₀ + s = N), u₀ ≤ v₀ →
      alphaDeg α F hF0 < α ⟨u₀, by omega⟩ + ((d : ℤ) - 1) * α ⟨v₀, by omega⟩ →
      (s : ℤ) ≤ projDim (singularIdeal F ⊔
        Ideal.span (Set.range fun j : Fin v₀ ↦
          (MvPolynomial.X ⟨j.1, by omega⟩ : MvPolynomial (Fin (N + 1)) k))) := by
    intro u₀ v₀ huv₀ hu₀v₀ hlt₀
    let gen : Fin v₀ ⊕ Fin u₀ → MvPolynomial (Fin (N + 1)) k :=
      Sum.elim (fun j : Fin v₀ ↦ MvPolynomial.X ⟨j.1, by omega⟩)
        (fun i : Fin u₀ ↦ triangularPoly F ⟨i.1, by omega⟩)
    let T : Finset (MvPolynomial (Fin (N + 1)) k) := Finset.univ.image gen
    have hcard : T.card ≤ u₀ + v₀ := by
      refine Finset.card_image_le.trans ?_
      simp [Fintype.card_sum, add_comm]
    have hhom : ∀ f ∈ T, ∃ deg : ℕ, 1 ≤ deg ∧ f.IsHomogeneous deg := by
      intro f hf
      obtain ⟨x, _, rfl⟩ := Finset.mem_image.mp hf
      rcases x with j | i
      · exact ⟨1, le_rfl, MvPolynomial.isHomogeneous_X _ _⟩
      · exact ⟨d - 1, by omega, triangularPoly_isHomogeneous (by omega) hF _⟩
    have hdim_T := projDim_span_finset_ge hcard (by omega) hhom
    have hT_set : (T : Set (MvPolynomial (Fin (N + 1)) k)) =
        Set.range (fun j : Fin v₀ ↦ MvPolynomial.X ⟨j.1, by omega⟩) ∪
        Set.range (fun i : Fin u₀ ↦ triangularPoly F ⟨i.1, by omega⟩) := by
      ext f
      simp only [T, Finset.coe_image, Finset.coe_univ, Set.image_univ, Set.mem_range,
        Sum.exists, gen, Sum.elim_inl, Sum.elim_inr, Set.mem_union]
    rw [hT_set] at hdim_T
    have hZ := singularIdeal_sup_span_X_le hd hF hF0 hα_mono
      (u := ⟨u₀, by omega⟩) (v := ⟨v₀, by omega⟩) (Fin.le_def.mpr hu₀v₀) hlt₀
    exact (by omega : (s : ℤ) ≤ (N : ℤ) - ((u₀ + v₀ : ℕ) : ℤ)).trans
      (hdim_T.trans (projDim_le_of_le hZ))
  rcases le_or_gt u v with huv | hvu
  · exact hle_case huvs huv hlt
  · have hlt' : alphaDeg α F hF0 < α ⟨v, by omega⟩ + ((d : ℤ) - 1) * α ⟨u, by omega⟩ := by
      have hα_vu : α ⟨v, by omega⟩ ≤ α ⟨u, by omega⟩ := hα_mono (Fin.le_def.mpr hvu.le)
      have hd1 : (1 : ℤ) ≤ (d : ℤ) - 1 := by omega
      nlinarith
    have hbound := hle_case (u₀ := v) (v₀ := u) (by omega) hvu.le hlt'
    refine hbound.trans (projDim_le_of_le (sup_le le_sup_left ?_))
    rw [Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_sup_right (Ideal.subset_span ⟨⟨j.1, Nat.lt_trans j.2 hvu⟩, rfl⟩)

/-- **Proposition 3.1 (`\label{alpha sing}`, Benoist's lower bound)**: if `u + v + s = N` and
`deg_α(F ∘ g) < α_u + (d - 1) α_v` for a nonzero form `F` of degree `d ≥ 2` and monotone
weights `α`, then `dim(H_sing ∩ ((g⁻¹ · X)_0 = ... = (g⁻¹ · X)_{v-1} = 0)) ≥ s`. -/
theorem benoist_projDim_inter_ge {k : Type*} [Field k]
    {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v s : ℕ} (huvs : u + v + s = N)
    (hlt : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) <
      α ⟨u, by omega⟩ + ((d : ℤ) - 1) * α ⟨v, by omega⟩) :
    (s : ℤ) ≤ projDim (singularIdeal F ⊔
      Ideal.span (Set.range fun j : Fin v ↦ invLinearForm g ⟨j.1, by omega⟩)) := by
  rw [← projDim_map_linearSubst g, Ideal.map_sup, ← singularIdeal_linearSubst g F, Ideal.map_span]
  have hrange : (MvPolynomial.linearSubst g.val).toRingHom ''
      Set.range (fun j : Fin v ↦ invLinearForm g ⟨j.1, by omega⟩) =
      Set.range (fun j : Fin v ↦ MvPolynomial.X ⟨j.1, by omega⟩) := by
    ext f
    simp only [Set.mem_image, Set.mem_range, exists_exists_eq_and, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, linearSubst_invLinearForm]
  rw [hrange]
  exact benoist_projDim_id hd (hF.linearSubst g.val) (linearSubst_ne_zero g hF0) hα_mono huvs hlt

/-- **Proposition 3.1 (`\label{alpha sing}`, singular locus bound)**: under the hypotheses of
`benoist_projDim_inter_ge`, `dim(H_sing) ≥ s`. -/
theorem benoist_projDim_ge {k : Type*} [Field k]
    {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v s : ℕ} (huvs : u + v + s = N)
    (hlt : alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) <
      α ⟨u, by omega⟩ + ((d : ℤ) - 1) * α ⟨v, by omega⟩) :
    (s : ℤ) ≤ projDim (singularIdeal F) :=
  (benoist_projDim_inter_ge hd hF hF0 g hα_mono huvs hlt).trans (projDim_le_of_le le_sup_left)

/-- **Corollary 3.4**: letting `s = projDim (singularIdeal F)`, if
`u + v = N - s - 1`, then `deg_α(F ∘ g) ≥ α_u + (d - 1) α_v`. -/
theorem alphaDeg_ge_of_projDim {k : Type*} [Field k]
    {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v : ℕ} (huv : (u : ℤ) + (v : ℤ) = (N : ℤ) - projDim (singularIdeal F) - 1) :
    α ⟨u, by have := projDim_ge_neg_one (N := N) (singularIdeal F); omega⟩ +
      ((d : ℤ) - 1) * α ⟨v, by have := projDim_ge_neg_one (N := N) (singularIdeal F); omega⟩ ≤
      alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  have hs_ge := projDim_ge_neg_one (N := N) (singularIdeal F)
  let s' : ℕ := (projDim (singularIdeal F) + 1).toNat
  have hs'_eq : (s' : ℤ) = projDim (singularIdeal F) + 1 := Int.toNat_of_nonneg (by omega)
  by_contra hlt
  push Not at hlt
  have hbound := benoist_projDim_ge hd hF hF0 g hα_mono (u := u) (v := v) (s := s')
    (by omega) hlt
  omega

/-- **Corollary 3.5**: when `s = projDim (singularIdeal F) ≤ N - 2`,
`((N : ℤ) - s - 2) * deg_α(F ∘ g) ≥ d * ∑ i = 1^{N - s - 2} α_i`. -/
theorem sum_le_mul_alphaDeg_of_projDim {k : Type*} [Field k]
    {d : ℕ} (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    (hs : projDim (singularIdeal F) ≤ (N : ℤ) - 2) :
    (d : ℤ) * ∑ i ∈ (Finset.Ico 1 (((N : ℤ) - projDim (singularIdeal F) - 1).toNat)).attach,
      α ⟨i.1, by
        have hge := projDim_ge_neg_one (N := N) (singularIdeal F)
        have hi := (Finset.mem_Ico.mp i.2).2
        omega⟩ ≤
      ((N : ℤ) - projDim (singularIdeal F) - 2) *
        alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  have hs_ge := projDim_ge_neg_one (N := N) (singularIdeal F)
  let K : ℕ := ((N : ℤ) - projDim (singularIdeal F) - 2).toNat
  have hK_eq : (K : ℤ) = (N : ℤ) - projDim (singularIdeal F) - 2 :=
    Int.toNat_of_nonneg (by omega)
  have hK1_eq : ((N : ℤ) - projDim (singularIdeal F) - 1).toNat = K + 1 := by omega
  have hsum_congr :
      (∑ i ∈ (Finset.Ico 1 (((N : ℤ) - projDim (singularIdeal F) - 1).toNat)).attach,
        α ⟨i.1, by
          have hge := projDim_ge_neg_one (N := N) (singularIdeal F)
          have hi := (Finset.mem_Ico.mp i.2).2
          omega⟩) =
      ∑ i ∈ (Finset.Ico 1 (K + 1)).attach,
        α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ := by
    refine Finset.sum_bij (fun i _ ↦ ⟨i.1, hK1_eq ▸ i.2⟩) ?_ ?_ ?_ ?_
    · intro i _; exact Finset.mem_attach _ _
    · intro i₁ _ i₂ _ heq
      exact Subtype.ext (congrArg (fun x : ↥(Finset.Ico 1 (K + 1)) ↦ x.1) heq)
    · intro j _; exact ⟨⟨j.1, hK1_eq.symm ▸ j.2⟩, Finset.mem_attach _ _, Subtype.ext rfl⟩
    · intro _ _; rfl
  rw [hsum_congr]
  have hterm : ∀ u ∈ (Finset.Ico 1 (K + 1)).attach,
      α ⟨u.1, by have := (Finset.mem_Ico.mp u.2).2; omega⟩ +
        ((d : ℤ) - 1) * α ⟨K + 1 - u.1, by have := (Finset.mem_Ico.mp u.2).1; omega⟩ ≤
      alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
    intro u _
    obtain ⟨hu1, huK⟩ := Finset.mem_Ico.mp u.2
    exact alphaDeg_ge_of_projDim hd hF hF0 g hα_mono (u := u.1) (v := K + 1 - u.1) (by omega)
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_attach,
    Nat.card_Ico, Nat.add_sub_cancel, nsmul_eq_mul, hK_eq] at hsum_le
  have hrev : (∑ u ∈ (Finset.Ico 1 (K + 1)).attach,
      α ⟨K + 1 - u.1, by have := (Finset.mem_Ico.mp u.2).1; omega⟩) =
      ∑ i ∈ (Finset.Ico 1 (K + 1)).attach,
        α ⟨i.1, by have := (Finset.mem_Ico.mp i.2).2; omega⟩ := by
    refine Finset.sum_bij (fun u _ ↦ ⟨K + 1 - u.1, by
      obtain ⟨hu1, huK⟩ := Finset.mem_Ico.mp u.2
      exact Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩) ?_ ?_ ?_ ?_
    · intro u _
      exact Finset.mem_attach _ _
    · intro u₁ _ u₂ _ heq
      obtain ⟨_, hu₁K⟩ := Finset.mem_Ico.mp u₁.2
      obtain ⟨_, hu₂K⟩ := Finset.mem_Ico.mp u₂.2
      have hval : K + 1 - u₁.1 = K + 1 - u₂.1 :=
        congrArg (fun x : ↥(Finset.Ico 1 (K + 1)) ↦ x.1) heq
      exact Subtype.ext (by omega)
    · intro i _
      obtain ⟨hi1, hiK⟩ := Finset.mem_Ico.mp i.2
      refine ⟨⟨K + 1 - i.1, Finset.mem_Ico.mpr ⟨by omega, by omega⟩⟩,
        Finset.mem_attach _ _, Subtype.ext (by dsimp only; omega)⟩
    · intro u _
      rfl
  rw [hrev] at hsum_le
  linarith

end BenoistBounds

end Papers.arxiv_2312_09774
