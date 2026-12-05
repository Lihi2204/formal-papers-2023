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

public import Papers.arxiv_2312_09774.MainTheorem
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial

/-!
# Variants of the Main Theorem (Section 4.2)

This module formalizes Section 4.2 of Thomas Mordant,
*A note on the semistability of singular projective hypersurfaces* (`arXiv:2312.09774`):

1. **Variant 4.2.1**:
   - `maxHyperplaneSectionProjDim`: the maximal projective dimension
     $s' = \max\{\dim(H_{\mathrm{sing}} \cap V) \mid V \subset \mathbb{P}^N_k \text{ hyperplane}\}$.
   - `alphaDeg_ge_of_maxHyperplaneSectionProjDim`,
     `sum_le_mul_alphaDeg_of_maxHyperplaneSectionProjDim`: Benoist's lower bound applied with
     $v \ge 1$ replaces $s = \dim(H_{\mathrm{sing}})$ by $s'$.
   - `variant_421_part1_semistable`, `variant_421_part1_stable`,
     `variant_421_part2_semistable`, `variant_421_part2_stable`, and
     `variant_421_part1_of_section_dim_lt_semistable` ($d \ge \delta \min(N + 1, s + 2)$ when no
     $s$-dimensional component of $H_{\mathrm{sing}}$ lies in a hyperplane).
2. **Theorem 4.2**:
   - `th_hm_mult_semistable`, `th_hm_mult_stable`: if at every point $P \in H(k)$ of maximal
     multiplicity $\delta$ the support of $\mathbb{P}(C_P H)$ is not a projective hyperplane in
     $\mathbb{P}(T_P \mathbb{P}^N_k) \simeq \mathbb{P}^{N-1}_k$, then
     $d \ge (N + 1)(\delta - 1)$ (resp. $>$) implies semistability (resp. stability).

## Main declarations

* `Papers.arxiv_2312_09774.maxHyperplaneSectionProjDim`
* `Papers.arxiv_2312_09774.variant_421_part1_semistable`,
  `Papers.arxiv_2312_09774.variant_421_part1_stable`,
  `Papers.arxiv_2312_09774.variant_421_part2_semistable`,
  `Papers.arxiv_2312_09774.variant_421_part2_stable`.
* `Papers.arxiv_2312_09774.th_hm_mult_semistable`,
  `Papers.arxiv_2312_09774.th_hm_mult_stable`.

## Source correspondence

* `main.tex` (`arXiv:2312.09774`), Section `\label{subsecVar}`:
  * Section 4.2.1: `maxHyperplaneSectionProjDim`, `variant_421_part1_semistable`,
    `variant_421_part1_stable`, `variant_421_part2_semistable`, `variant_421_part2_stable`,
    `variant_421_part1_of_section_dim_lt_semistable`,
    `variant_421_part1_of_section_dim_lt_stable`.
  * Theorem 4.2: `th_hm_mult_semistable`, `th_hm_mult_stable`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2312_09774

open MvPolynomial Polynomial
open scoped BigOperators Matrix

/-! ### 1. Section 4.2.1: Hyperplane-Section Dimension $s'$ -/

section Variant421

/-- The maximal projective dimension
$s' = \max\{\dim(H_{\mathrm{sing}} \cap V) \mid V \subset \mathbb{P}^N_k \text{ hyperplane}\}$
of the intersection of the singular locus of $H = V(F)$ with a projective hyperplane $V = V(L)$
(Section 4.2.1). -/
noncomputable def maxHyperplaneSectionProjDim {N : ℕ} {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) : ℤ :=
  sSup (Set.range fun L : {L : MvPolynomial (Fin (N + 1)) k // L.IsHomogeneous 1 ∧ L ≠ 0} ↦
    projDim (singularIdeal F ⊔ Ideal.span {L.1}))

/-- Definitional unfolding lemma for `maxHyperplaneSectionProjDim`. -/
theorem maxHyperplaneSectionProjDim_def {N : ℕ} {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) :
    maxHyperplaneSectionProjDim F =
      sSup (Set.range fun L : {L : MvPolynomial (Fin (N + 1)) k // L.IsHomogeneous 1 ∧ L ≠ 0} ↦
        projDim (singularIdeal F ⊔ Ideal.span {L.1})) := rfl

private lemma hyperplaneLinears_nonempty {N : ℕ} {k : Type*} [Field k] :
    Nonempty {L : MvPolynomial (Fin (N + 1)) k // L.IsHomogeneous 1 ∧ L ≠ 0} :=
  ⟨⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X k 0, MvPolynomial.X_ne_zero 0⟩⟩

private lemma hyperplaneSection_bddAbove {N : ℕ} {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) :
    BddAbove
      (Set.range fun L : {L : MvPolynomial (Fin (N + 1)) k // L.IsHomogeneous 1 ∧ L ≠ 0} ↦
        projDim (singularIdeal F ⊔ Ideal.span {L.1})) := by
  refine ⟨(N : ℤ), ?_⟩
  rintro _ ⟨L, rfl⟩
  exact projDim_le _

/-- For any nonzero linear form `L`, `projDim (singularIdeal F ⊔ Ideal.span {L}) ≤ s'`. -/
theorem projDim_inter_hyperplane_le_maxHyperplaneSectionProjDim {N : ℕ} {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) {L : MvPolynomial (Fin (N + 1)) k}
    (hL_hom : L.IsHomogeneous 1) (hL0 : L ≠ 0) :
    projDim (singularIdeal F ⊔ Ideal.span {L}) ≤ maxHyperplaneSectionProjDim F :=
  le_csSup (hyperplaneSection_bddAbove F) ⟨⟨L, hL_hom, hL0⟩, rfl⟩

/-- When $N \ge 1$, `-1 ≤ maxHyperplaneSectionProjDim F`. -/
theorem neg_one_le_maxHyperplaneSectionProjDim {N : ℕ} {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) :
    -1 ≤ maxHyperplaneSectionProjDim F := by
  obtain ⟨⟨L₀, hL₀_hom, hL₀0⟩⟩ := hyperplaneLinears_nonempty (N := N) (k := k)
  exact (projDim_ge_neg_one _).trans
    (projDim_inter_hyperplane_le_maxHyperplaneSectionProjDim F hL₀_hom hL₀0)

/-- `maxHyperplaneSectionProjDim F ≤ projDim (singularIdeal F)`. -/
theorem maxHyperplaneSectionProjDim_le_projDim {N : ℕ} {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) :
    maxHyperplaneSectionProjDim F ≤ projDim (singularIdeal F) := by
  have : Nonempty {L : MvPolynomial (Fin (N + 1)) k // L.IsHomogeneous 1 ∧ L ≠ 0} :=
    hyperplaneLinears_nonempty
  refine csSup_le (Set.range_nonempty _) ?_
  rintro _ ⟨L, rfl⟩
  exact projDim_le_of_le le_sup_left

/-- `maxHyperplaneSectionProjDim F ≤ N`. -/
theorem maxHyperplaneSectionProjDim_le {N : ℕ} {k : Type*} [Field k]
    (F : MvPolynomial (Fin (N + 1)) k) :
    maxHyperplaneSectionProjDim F ≤ (N : ℤ) :=
  (maxHyperplaneSectionProjDim_le_projDim F).trans (projDim_le _)

private lemma invLinearForm_isHomogeneous_and_ne_zero {N : ℕ} {k : Type*} [Field k]
    (g : GL (Fin (N + 1)) k) (j : Fin (N + 1)) :
    (invLinearForm g j).IsHomogeneous 1 ∧ invLinearForm g j ≠ 0 := by
  constructor
  · have heq : invLinearForm g j = MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.X j) := by
      simp [invLinearForm_def, MvPolynomial.linearSubst_X]
    rw [heq]
    exact (MvPolynomial.isHomogeneous_X k j).linearSubst g⁻¹.val
  · intro h0
    have hX := linearSubst_invLinearForm g j
    rw [h0, map_zero] at hX
    exact MvPolynomial.X_ne_zero j hX.symm

/-- If $N \ge 1$ and $H$ has a point $P$ of multiplicity $\ge 2$, then $s' \ge 0$ (any hyperplane
through $P$ meets $H_{\mathrm{sing}}$ at $P$). -/
theorem zero_le_maxHyperplaneSectionProjDim_of_two_le_multiplicityAt {N d : ℕ} {k : Type*}
    [Field k] (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d)
    {P : Projectivization k (Fin (N + 1) → k)} (hmult : 2 ≤ multiplicityAt F P) :
    0 ≤ maxHyperplaneSectionProjDim F := by
  classical
  obtain ⟨g, rfl⟩ := exists_gl_pointOfLastCoord_eq P
  obtain ⟨hL_hom, hL0⟩ := invLinearForm_isHomogeneous_and_ne_zero g 0
  refine le_trans ?_ (projDim_inter_hyperplane_le_maxHyperplaneSectionProjDim F hL_hom hL0)
  let G := MvPolynomial.linearSubst g.val F
  have hG : G.IsHomogeneous d := hF.linearSubst g.val
  -- Under `linearSubst g.val`, `singularIdeal F ⊔ Ideal.span {invLinearForm g 0}` maps to
  -- `singularIdeal G ⊔ Ideal.span {X 0}`; since `P = g([0:...:0:1])` lies in `H_sing`,
  -- any hyperplane through `P` contains `P`, so `0 ≤ projDim (singularIdeal G ⊔ Ideal.span {X 0})`.
  rw [multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl] at hmult
  obtain ⟨hc0, hc1⟩ :=
    coeff_single_last_eq_zero_of_two_le_polyOrderAtZero (by omega) hF g hmult
  let S := MvPolynomial (Fin (N + 1)) k
  let evalLast : S →+* Polynomial k :=
    MvPolynomial.eval₂Hom Polynomial.C fun i ↦ if i = Fin.last N then Polynomial.X else 0
  let p₀ : Ideal S := RingHom.ker evalLast
  have hp₀_prime : p₀.IsPrime := RingHom.ker_isPrime evalLast
  have hnot_irr : ¬ irrelevantIdeal (N := N) (k := k) ≤ p₀ := by
    intro hle
    have hmem : MvPolynomial.X (Fin.last N) ∈ p₀ := hle (Ideal.subset_span ⟨Fin.last N, rfl⟩)
    rw [RingHom.mem_ker] at hmem
    dsimp only [evalLast] at hmem
    rw [MvPolynomial.eval₂Hom_X'] at hmem
    simp only [↓reduceIte] at hmem
    exact Polynomial.X_ne_zero hmem
  have hXcast_mem : ∀ j : Fin N, MvPolynomial.X j.castSucc ∈ p₀ := by
    intro j
    rw [RingHom.mem_ker]
    dsimp only [evalLast]
    rw [MvPolynomial.eval₂Hom_X']
    simp only [(Fin.castSucc_lt_last j).ne, ↓reduceIte]
  have hhom_mem_p₀ : ∀ {e : ℕ} {Q : S}, 1 ≤ e → Q.IsHomogeneous e →
      Q.coeff (Finsupp.single (Fin.last N) e) = 0 → Q ∈ p₀ := by
    intro e Q he hQ hcoeff
    rw [Q.as_sum]
    refine Ideal.sum_mem _ fun m hm ↦ ?_
    have hm_ne : m ≠ Finsupp.single (Fin.last N) e := fun h ↦
      MvPolynomial.mem_support_iff.mp hm (h ▸ hcoeff)
    have hm_deg : m.degree = e := by
      rw [Finsupp.degree_eq_weight_one]
      exact hQ (MvPolynomial.mem_support_iff.mp hm)
    have hex : ∃ j : Fin N, m j.castSucc ≠ 0 := by
      by_contra hall
      push Not at hall
      apply hm_ne
      ext i
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hsum := hm_deg
        rw [Finsupp.degree_eq_sum, Fin.sum_univ_castSucc] at hsum
        simp only [hall, Finset.sum_const_zero, zero_add] at hsum
        simp [hsum]
      · simp [hall j, (Fin.castSucc_lt_last j).ne]
    obtain ⟨j, hj⟩ := hex
    have hmon_eq : MvPolynomial.monomial m (Q.coeff m) =
        MvPolynomial.X j.castSucc * MvPolynomial.monomial (m - Finsupp.single j.castSucc 1)
          (Q.coeff m) := by
      rw [MvPolynomial.X, MvPolynomial.monomial_mul_monomial, one_mul,
        add_tsub_cancel_of_le (Finsupp.single_le_iff.mpr (Nat.one_le_iff_ne_zero.mpr hj))]
    rw [hmon_eq]
    exact Ideal.mul_mem_right _ _ (hXcast_mem j)
  have hsing_le : singularIdeal G ≤ p₀ := by
    rw [singularIdeal_def, Ideal.span_le]
    rintro _ (rfl | ⟨i, rfl⟩)
    · exact hhom_mem_p₀ (by omega) hG hc0
    · have hd1 : 1 ≤ d - 1 := by omega
      refine hhom_mem_p₀ hd1 (hG.pderiv (i := i)) ?_
      rw [MvPolynomial.coeff_pderiv]
      refine Fin.lastCases ?_ (fun j ↦ ?_) i
      · have hadd : Finsupp.single (Fin.last N) (d - 1) + Finsupp.single (Fin.last N) 1 =
            Finsupp.single (Fin.last N) d := by
          rw [← Finsupp.single_add]; congr 1; omega
        rw [hadd, hc0, zero_mul]
      · rw [hc1 j, zero_mul]
  have hX0_mem : MvPolynomial.X (0 : Fin (N + 1)) ∈ p₀ := by
    have h0eq : (0 : Fin (N + 1)) = (⟨0, by omega⟩ : Fin N).castSucc := by ext; rfl
    rw [h0eq]; exact hXcast_mem ⟨0, by omega⟩
  have hsup_le : singularIdeal G ⊔ Ideal.span {MvPolynomial.X (0 : Fin (N + 1))} ≤ p₀ :=
    sup_le hsing_le (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hX0_mem))
  have hsurj : Function.Surjective evalLast := by
    intro q
    refine Polynomial.induction_on' q
      (fun p₁ p₂ ⟨a₁, ha₁⟩ ⟨a₂, ha₂⟩ ↦ ⟨a₁ + a₂, by simp [ha₁, ha₂]⟩)
      (fun n c ↦ ⟨MvPolynomial.C c * MvPolynomial.X (Fin.last N) ^ n, by
        dsimp only [evalLast]
        rw [map_mul, map_pow, MvPolynomial.eval₂Hom_C, MvPolynomial.eval₂Hom_X']
        simp only [↓reduceIte, Polynomial.C_mul_X_pow_eq_monomial]⟩)
  have hpolyEquiv : MvPolynomial (Fin 1) k ≃+* Polynomial k :=
    { toFun := MvPolynomial.eval₂Hom Polynomial.C fun _ ↦ Polynomial.X
      invFun := Polynomial.eval₂RingHom MvPolynomial.C (MvPolynomial.X 0)
      left_inv := fun P ↦ by
        induction P using MvPolynomial.induction_on with
        | C c => simp
        | add P₁ P₂ ih₁ ih₂ => rw [map_add, map_add, ih₁, ih₂]
        | mul_X P i ih =>
          fin_cases i
          simp only [Polynomial.coe_eval₂RingHom] at ih
          rw [map_mul, map_mul, MvPolynomial.eval₂Hom_X', Polynomial.coe_eval₂RingHom,
            Polynomial.eval₂_X, ih]
          rfl
      right_inv := fun p ↦ by
        refine Polynomial.induction_on' p
          (fun p₁ p₂ ih₁ ih₂ ↦ by rw [map_add, map_add, ih₁, ih₂])
          (fun n c ↦ by simp [Polynomial.C_mul_X_pow_eq_monomial])
      map_mul' := map_mul _
      map_add' := map_add _ }
  have hdim_eq : ringKrullDim (S ⧸ p₀) = 1 := by
    rw [ringKrullDim_eq_of_ringEquiv (RingHom.quotientKerEquivOfSurjective hsurj),
      ← ringKrullDim_eq_of_ringEquiv hpolyEquiv,
      MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
      ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin, Nat.cast_one]
  have hdim0 : 0 ≤ projDim (singularIdeal G ⊔ Ideal.span {MvPolynomial.X (0 : Fin (N + 1))}) := by
    rw [projDim_def]
    dsimp only
    have hmem0 : (0 : ℤ) ∈ { n : ℤ | 0 ≤ n ∧ ∃ p : Ideal S, p.IsPrime ∧
        singularIdeal G ⊔ Ideal.span {MvPolynomial.X (0 : Fin (N + 1))} ≤ p ∧
        ¬ irrelevantIdeal ≤ p ∧ ringKrullDim (S ⧸ p) = ((n + 1).toNat : WithBot ℕ∞) } :=
      ⟨le_rfl, p₀, hp₀_prime, hsup_le, hnot_irr, by simpa using hdim_eq⟩
    split_ifs with hne
    · refine le_csSup ⟨(N : ℤ), ?_⟩ hmem0
      rintro n ⟨hn0, p, _, _, _, hdim⟩
      have hle := ringKrullDim_quotient_le p
      rw [hdim, MvPolynomial.ringKrullDim_of_isNoetherianRing_of_finite,
        ringKrullDim_eq_zero_of_field, zero_add, Nat.card_fin] at hle
      have hnat : (n + 1).toNat ≤ N + 1 := by exact_mod_cast hle
      have hle_z : n + 1 ≤ (N : ℤ) + 1 := by
        have hcast : ((n + 1).toNat : ℤ) = n + 1 := Int.toNat_of_nonneg (by omega)
        linarith [show ((n + 1).toNat : ℤ) ≤ (N : ℤ) + 1 by exact_mod_cast hnat]
      linarith
    · exact absurd ⟨0, hmem0⟩ hne
  have hmap_eq : (singularIdeal F ⊔ Ideal.span {invLinearForm g 0}).map
      (MvPolynomial.linearSubst g.val).toRingHom =
      singularIdeal G ⊔ Ideal.span {MvPolynomial.X (0 : Fin (N + 1))} := by
    rw [Ideal.map_sup, Ideal.map_span, Set.image_singleton, AlgHom.toRingHom_eq_coe,
      AlgHom.coe_toRingHom, linearSubst_invLinearForm]
    congr 1
    refine le_antisymm ?_ ?_
    · rw [Ideal.map_le_iff_le_comap, singularIdeal_def, Ideal.span_le]
      rintro _ (rfl | ⟨j, rfl⟩)
      · exact Ideal.subset_span (Or.inl rfl)
      · dsimp only
        rw [SetLike.mem_coe, Ideal.mem_comap]
        have hp : MvPolynomial.pderiv j F =
            ∑ i, MvPolynomial.C ((g⁻¹.val) i j) *
              MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.pderiv i G) := by
          have hinvF : F = MvPolynomial.linearSubst g⁻¹.val G := by
            rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
            have hmul : g.val * g⁻¹.val = 1 := by
              rw [← Matrix.GeneralLinearGroup.coe_mul, mul_inv_cancel,
                Matrix.GeneralLinearGroup.coe_one]
            rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
          nth_rw 1 [hinvF]
          exact MvPolynomial.pderiv_linearSubst g⁻¹.val j G
        change MvPolynomial.linearSubst g.val (MvPolynomial.pderiv j F) ∈ singularIdeal G
        rw [hp, map_sum]
        refine Ideal.sum_mem _ fun i _ ↦ ?_
        rw [map_mul, MvPolynomial.algHom_C, MvPolynomial.algebraMap_eq]
        have hrt : MvPolynomial.linearSubst g.val
            (MvPolynomial.linearSubst g⁻¹.val (MvPolynomial.pderiv i G)) =
            MvPolynomial.pderiv i G := by
          rw [← AlgHom.comp_apply, ← MvPolynomial.linearSubst_mul]
          have hmul : g⁻¹.val * g.val = 1 := by
            rw [← Matrix.GeneralLinearGroup.coe_mul, inv_mul_cancel,
              Matrix.GeneralLinearGroup.coe_one]
          rw [hmul, MvPolynomial.linearSubst_one, AlgHom.id_apply]
        rw [hrt]
        refine Ideal.mul_mem_left _ _ ?_
        rw [singularIdeal_def]
        exact Ideal.subset_span (Or.inr ⟨i, rfl⟩)
    · rw [singularIdeal_def, Ideal.span_le]
      rintro _ (rfl | ⟨i, rfl⟩)
      · exact Ideal.mem_map_of_mem _
          (by rw [singularIdeal_def]; exact Ideal.subset_span (Or.inl rfl))
      · dsimp only [G]
        rw [SetLike.mem_coe, MvPolynomial.pderiv_linearSubst g.val i F]
        refine Ideal.sum_mem _ fun j _ ↦ Ideal.mul_mem_left _ _ ?_
        exact Ideal.mem_map_of_mem _
          (by rw [singularIdeal_def]; exact Ideal.subset_span (Or.inr ⟨j, rfl⟩))
  rw [← projDim_map_linearSubst g, hmap_eq]
  exact hdim0

/-- **Variant of Corollary 3.4**: letting
$s' = \mathrm{maxHyperplaneSectionProjDim}\ F$, if $u + v = N - s' - 1$ and $v \ge 1$, then
$\deg_\alpha(F \circ g) \ge \alpha_u + (d - 1)\alpha_v$. -/
theorem alphaDeg_ge_of_maxHyperplaneSectionProjDim {N d : ℕ} {k : Type*} [Field k]
    (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    {u v : ℕ} (hv1 : 1 ≤ v)
    (huv : (u : ℤ) + (v : ℤ) = (N : ℤ) - maxHyperplaneSectionProjDim F - 1) :
    α ⟨u, by have := neg_one_le_maxHyperplaneSectionProjDim F; omega⟩ +
      ((d : ℤ) - 1) *
        α ⟨v, by have := neg_one_le_maxHyperplaneSectionProjDim F; omega⟩ ≤
      alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  have hs'_ge := neg_one_le_maxHyperplaneSectionProjDim F
  let s₀ : ℕ := (maxHyperplaneSectionProjDim F + 1).toNat
  have hs₀_eq : (s₀ : ℤ) = maxHyperplaneSectionProjDim F + 1 :=
    Int.toNat_of_nonneg (by omega)
  by_contra hlt
  push Not at hlt
  have hbound := benoist_projDim_inter_ge hd hF hF0 g hα_mono (u := u) (v := v) (s := s₀)
    (by omega) hlt
  obtain ⟨hL_hom, hL0⟩ := invLinearForm_isHomogeneous_and_ne_zero g 0
  have hspan_le : Ideal.span ({invLinearForm g 0} : Set (MvPolynomial (Fin (N + 1)) k)) ≤
      Ideal.span (Set.range fun j : Fin v ↦ invLinearForm g ⟨j.1, by omega⟩) := by
    rw [Ideal.span_singleton_le_iff_mem]
    exact Ideal.subset_span ⟨⟨0, by omega⟩, rfl⟩
  have hle_s' : projDim (singularIdeal F ⊔
      Ideal.span (Set.range fun j : Fin v ↦ invLinearForm g ⟨j.1, by omega⟩)) ≤
      maxHyperplaneSectionProjDim F :=
    (projDim_le_of_le (sup_le le_sup_left (le_sup_of_le_right hspan_le))).trans
      (projDim_inter_hyperplane_le_maxHyperplaneSectionProjDim F hL_hom hL0)
  omega

/-- **Variant of Corollary 3.5**: when
$s' = \mathrm{maxHyperplaneSectionProjDim}\ F \le N - 2$,
$((N : \mathbb{Z}) - s' - 2)\deg_\alpha(F \circ g) \ge d \sum_{i=1}^{N - s' - 2} \alpha_i$. -/
theorem sum_le_mul_alphaDeg_of_maxHyperplaneSectionProjDim {N d : ℕ} {k : Type*} [Field k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) {α : Fin (N + 1) → ℤ} (hα_mono : Monotone α)
    (hs' : maxHyperplaneSectionProjDim F ≤ (N : ℤ) - 2) :
    (d : ℤ) *
        ∑ i ∈ (Finset.Ico 1 (((N : ℤ) - maxHyperplaneSectionProjDim F - 1).toNat)).attach,
          α ⟨i.1, by
            have hge := neg_one_le_maxHyperplaneSectionProjDim F
            have hi := (Finset.mem_Ico.mp i.2).2
            omega⟩ ≤
      ((N : ℤ) - maxHyperplaneSectionProjDim F - 2) *
        alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  have hs'_ge := neg_one_le_maxHyperplaneSectionProjDim F
  let K : ℕ := ((N : ℤ) - maxHyperplaneSectionProjDim F - 2).toNat
  have hK_eq : (K : ℤ) = (N : ℤ) - maxHyperplaneSectionProjDim F - 2 :=
    Int.toNat_of_nonneg (by omega)
  have hK1_eq : ((N : ℤ) - maxHyperplaneSectionProjDim F - 1).toNat = K + 1 := by omega
  have hsum_congr :
      (∑ i ∈ (Finset.Ico 1 (((N : ℤ) - maxHyperplaneSectionProjDim F - 1).toNat)).attach,
        α ⟨i.1, by
          have hge := neg_one_le_maxHyperplaneSectionProjDim F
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
    exact alphaDeg_ge_of_maxHyperplaneSectionProjDim hd hF hF0 g hα_mono
      (u := u.1) (v := K + 1 - u.1) (by omega) (by omega)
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
    · intro u _; exact Finset.mem_attach _ _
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
    · intro u _; rfl
  rw [hrev] at hsum_le
  linarith

/-- **Section 4.2.1 (`\label{421}`, Part 1 semistability)**: Theorem 1.1(1) with $s$ replaced by
$s' = \mathrm{maxHyperplaneSectionProjDim}\ F$. -/
theorem variant_421_part1_semistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hdeg : (maxMultiplicity F : ℤ) *
      min ((N : ℤ) + 1) (maxHyperplaneSectionProjDim F + 3) ≤ (d : ℤ)) :
    IsGITSemistable d F := by
  rw [isGITSemistable_iff_forall_monotone_alphaDeg_nonneg hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part1_of_cor35 hN (by omega) hF hF0 g α hα hmono hsum
    (neg_one_le_maxHyperplaneSectionProjDim F) (maxHyperplaneSectionProjDim_le F)
    (fun hs' ↦ sum_le_mul_alphaDeg_of_maxHyperplaneSectionProjDim hN hd hF hF0 g hmono hs') with
    hpos | hbound
  · exact hpos.le
  · exact (mul_nonneg (by omega) hlast_pos.le).trans hbound

/-- **Section 4.2.1 (`\label{421}`, Part 1 stability)**: Theorem 1.1(1) with $s$ replaced by
$s' = \mathrm{maxHyperplaneSectionProjDim}\ F$. -/
theorem variant_421_part1_stable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hdeg : (maxMultiplicity F : ℤ) *
      min ((N : ℤ) + 1) (maxHyperplaneSectionProjDim F + 3) < (d : ℤ)) :
    IsGITStable d F := by
  rw [isGITStable_iff_forall_monotone_alphaDeg_pos hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part1_of_cor35 hN (by omega) hF hF0 g α hα hmono hsum
    (neg_one_le_maxHyperplaneSectionProjDim F) (maxHyperplaneSectionProjDim_le F)
    (fun hs' ↦ sum_le_mul_alphaDeg_of_maxHyperplaneSectionProjDim hN hd hF hF0 g hmono hs') with
    hpos | hbound
  · exact hpos
  · exact (mul_pos (by omega) hlast_pos).trans_le hbound

/-- **Section 4.2.1 (`\label{421}`, Part 2 semistability)**: Theorem 1.1(2) with $s$ replaced by
$s' = \mathrm{maxHyperplaneSectionProjDim}\ F$. -/
theorem variant_421_part2_semistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hcone : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (hdeg : ((maxMultiplicity F : ℤ) - 1) *
      min ((N : ℤ) + 1) (maxHyperplaneSectionProjDim F + 3) ≤ (d : ℤ)) :
    IsGITSemistable d F := by
  rw [isGITSemistable_iff_forall_monotone_alphaDeg_nonneg hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part2_of_cor35 hN hd hF hF0 hcone g α hα hmono hsum
    (neg_one_le_maxHyperplaneSectionProjDim F)
    (maxHyperplaneSectionProjDim_le F)
    (zero_le_maxHyperplaneSectionProjDim_of_two_le_multiplicityAt (by omega) hd hF)
    (fun hs' ↦
      sum_le_mul_alphaDeg_of_maxHyperplaneSectionProjDim (by omega) hd hF hF0 g hmono hs') with
    hpos | hbound
  · exact hpos.le
  · exact (mul_nonneg (by omega) hlast_pos.le).trans hbound

/-- **Section 4.2.1 (`\label{421}`, Part 2 stability)**: Theorem 1.1(2) with $s$ replaced by
$s' = \mathrm{maxHyperplaneSectionProjDim}\ F$. -/
theorem variant_421_part2_stable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 2 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hcone : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsConeOverHyperplaneHypersurface
        (MvPolynomial.rename (finCongr (by omega : N = (N - 1) + 1)) (initialFormAt g F)))
    (hdeg : ((maxMultiplicity F : ℤ) - 1) *
      min ((N : ℤ) + 1) (maxHyperplaneSectionProjDim F + 3) < (d : ℤ)) :
    IsGITStable d F := by
  rw [isGITStable_iff_forall_monotone_alphaDeg_pos hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_part2_of_cor35 hN hd hF hF0 hcone g α hα hmono hsum
    (neg_one_le_maxHyperplaneSectionProjDim F)
    (maxHyperplaneSectionProjDim_le F)
    (zero_le_maxHyperplaneSectionProjDim_of_two_le_multiplicityAt (by omega) hd hF)
    (fun hs' ↦
      sum_le_mul_alphaDeg_of_maxHyperplaneSectionProjDim (by omega) hd hF hF0 g hmono hs') with
    hpos | hbound
  · exact hpos
  · exact (mul_pos (by omega) hlast_pos).trans_le hbound

/-- **Section 4.2.1 (`\label{421}`, `d ≥ δ min(N + 1, s + 2)`)**: when no $s$-dimensional
component of $H_{\mathrm{sing}}$ lies in a hyperplane ($s' \le s - 1$), $d \ge \delta \min(N + 1,
s + 2)$ implies semistability. -/
theorem variant_421_part1_of_section_dim_lt_semistable {N d : ℕ} {k : Type*}
    [Field k] [IsAlgClosed k] (hN : 1 ≤ N) (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs' : maxHyperplaneSectionProjDim F ≤ projDim (singularIdeal F) - 1)
    (hdeg : (maxMultiplicity F : ℤ) *
      min ((N : ℤ) + 1) (projDim (singularIdeal F) + 2) ≤ (d : ℤ)) :
    IsGITSemistable d F := by
  refine variant_421_part1_semistable hN hd hF hF0 ?_
  have hmin : min ((N : ℤ) + 1) (maxHyperplaneSectionProjDim F + 3) ≤
      min ((N : ℤ) + 1) (projDim (singularIdeal F) + 2) := by omega
  have hδ : (0 : ℤ) ≤ (maxMultiplicity F : ℤ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left hmin hδ).trans hdeg

/-- **Section 4.2.1 (`\label{421}`, `d > δ min(N + 1, s + 2)`)**: when no $s$-dimensional
component of $H_{\mathrm{sing}}$ lies in a hyperplane ($s' \le s - 1$), $d > \delta \min(N + 1,
s + 2)$ implies stability. -/
theorem variant_421_part1_of_section_dim_lt_stable {N d : ℕ} {k : Type*}
    [Field k] [IsAlgClosed k] (hN : 1 ≤ N) (hd : 2 ≤ d)
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hs' : maxHyperplaneSectionProjDim F ≤ projDim (singularIdeal F) - 1)
    (hdeg : (maxMultiplicity F : ℤ) *
      min ((N : ℤ) + 1) (projDim (singularIdeal F) + 2) < (d : ℤ)) :
    IsGITStable d F := by
  refine variant_421_part1_stable hN hd hF hF0 ?_
  have hmin : min ((N : ℤ) + 1) (maxHyperplaneSectionProjDim F + 3) ≤
      min ((N : ℤ) + 1) (projDim (singularIdeal F) + 2) := by omega
  have hδ : (0 : ℤ) ≤ (maxMultiplicity F : ℤ) := Nat.cast_nonneg _
  exact (mul_le_mul_of_nonneg_left hmin hδ).trans_lt hdeg

end Variant421

/-! ### 2. Section 4.2.2: Theorem 4.2 -/

section Theorem42

private lemma chartPolyAt_ne_zero_v {N d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) : chartPolyAt g F ≠ 0 := by
  intro h0; apply linearSubst_ne_zero g hF0
  exact TauCeti.dehomogenize_injOn (Fin.last N) d (hF.linearSubst g.val)
    (MvPolynomial.isHomogeneous_zero _ k d) (h0.trans (map_zero _).symm)

private lemma initialFormAt_ne_zero_v {N d : ℕ} {k : Type*} [Field k]
    {F : MvPolynomial (Fin (N + 1)) k} (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (g : GL (Fin (N + 1)) k) : initialFormAt g F ≠ 0 := by
  obtain ⟨m, hm, hdeg⟩ :=
    exists_coeff_ne_zero_degree_eq_polyOrderAtZero (chartPolyAt_ne_zero_v hF hF0 g)
  intro h0
  have hc := congrArg (fun p : MvPolynomial (Fin N) k ↦ p.coeff m) h0
  rw [initialFormAt_def, MvPolynomial.coeff_homogeneousComponent, ite_eq_left hdeg,
    AddMonoidAlgebra.coeff_zero] at hc
  exact hm hc

private lemma two_le_of_not_isHyperplaneSupport {N e : ℕ} {k : Type*} [Field k]
    (hN : 1 ≤ N) {Q : MvPolynomial (Fin N) k} (hQ : Q.IsHomogeneous e) (hQ0 : Q ≠ 0)
    (hplane : ¬ IsHyperplaneSupport Q) : 2 ≤ N := by
  by_contra hlt
  obtain rfl : N = 1 := by omega
  apply hplane
  refine ⟨MvPolynomial.X 0, MvPolynomial.isHomogeneous_X k 0, MvPolynomial.X_ne_zero 0, ?_⟩
  ext x
  have hx0 : x.rep 0 ≠ 0 := fun h0 ↦
    x.rep_ne_zero (_root_.funext fun i ↦ by fin_cases i; exact h0)
  rw [hQ.mem_projectiveZeroSet_iff_aeval_rep,
    (MvPolynomial.isHomogeneous_X k (0 : Fin 1)).mem_projectiveZeroSet_iff_aeval_rep,
    MvPolynomial.aeval_X]
  have hev : MvPolynomial.aeval x.rep Q = Q.coeff (Finsupp.single 0 e) * x.rep 0 ^ e := by
    rw [MvPolynomial.aeval_def, MvPolynomial.eval₂_eq']
    have hsupp : Q.support ⊆ {Finsupp.single (0 : Fin 1) e} := by
      intro m hm
      rw [Finset.mem_singleton]
      have hdeg : m.degree = e := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQ (MvPolynomial.mem_support_iff.mp hm)
      refine Finsupp.ext fun i ↦ ?_
      fin_cases i
      have hm0 : m.degree = m 0 := by simp [Finsupp.degree_eq_sum]
      simp [← hm0, hdeg]
    rw [Finset.sum_subset hsupp (fun m _ hm_not ↦ by
      rw [MvPolynomial.notMem_support_iff.mp hm_not, Algebra.algebraMap_self, RingHom.id_apply,
        zero_mul])]
    simp
  have hcoeff0 : Q.coeff (Finsupp.single 0 e) ≠ 0 := by
    intro hc0; apply hQ0; ext m
    have hm_eq : m = Finsupp.single (0 : Fin 1) (m 0) :=
      Finsupp.ext fun i ↦ by fin_cases i; simp
    by_cases hme : m 0 = e
    · rw [hm_eq, hme]; exact hc0
    · by_contra hmc
      have hdeg : m.degree = e := by
        rw [Finsupp.degree_eq_weight_one]
        exact hQ hmc
      have hm0 : m.degree = m 0 := by simp [Finsupp.degree_eq_sum]
      omega
  have hpow0 : x.rep 0 ^ e ≠ 0 := pow_ne_zero e hx0
  rw [hev, mul_eq_zero]
  simp [hcoeff0, hpow0, hx0]

private lemma sum_Ico_two_last_split {N : ℕ} (hN : 2 ≤ N) (α : Fin (N + 1) → ℤ) :
    ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i =
      α 1 + ∑ i ∈ Finset.Ico (2 : Fin (N + 1)) (Fin.last N), α i := by
  have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
  have h2 : ((2 : Fin (N + 1)) : ℕ) = 2 := by simp [Nat.mod_eq_of_lt (by omega : 2 < N + 1)]
  have hico : Finset.Ico (1 : Fin (N + 1)) (Fin.last N) =
      insert 1 (Finset.Ico (2 : Fin (N + 1)) (Fin.last N)) := by
    ext i; simp only [Finset.mem_Ico, Finset.mem_insert, Fin.le_def, Fin.lt_def,
      h1, h2, Fin.val_last, Fin.ext_iff]; omega
  rw [hico, Finset.sum_insert (by simp only [Finset.mem_Ico, Fin.le_def, h1, h2]; omega)]

private lemma alphaDeg_ge_th_hm_mult {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hplane : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsHyperplaneSupport (initialFormAt g F))
    (g : GL (Fin (N + 1)) k) (α : Fin (N + 1) → ℤ)
    (hα : α ≠ 0) (hmono : Monotone α) (hsum : ∑ i, α i = 0) :
    0 < alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) ∨
      ((d : ℤ) - ((maxMultiplicity F : ℤ) - 1) * ((N : ℤ) + 1)) * α (Fin.last N) ≤
        alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := by
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  by_cases hP : pointOfLastCoord g ∈ F.projectiveZeroSet k
  · by_cases hlt_max : multiplicityAt F (pointOfLastCoord g) < maxMultiplicity F
    · right
      have hloc := alphaDeg_ge_of_multiplicityAt hF hF0 g hP α hα hmono hsum
      set δP : ℤ := (multiplicityAt F (pointOfLastCoord g) : ℤ)
      set δ : ℤ := (maxMultiplicity F : ℤ)
      have hδP_nn : 0 ≤ δP := Nat.cast_nonneg _
      have hδP_le : δP ≤ δ - 1 := by omega
      have htail : ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i ≤
          ((N : ℤ) - 1) * α (Fin.last N) := by
        calc _ ≤ ∑ _i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α (Fin.last N) :=
                Finset.sum_le_sum fun i _ ↦ hmono (Fin.le_last _)
          _ = ((N : ℤ) - 1) * α (Fin.last N) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 1
              have hcard : (Finset.Ico (1 : Fin (N + 1)) (Fin.last N)).card = N - 1 := by
                have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by
                  simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
                have hbij : (Finset.Ico (1 : Fin (N + 1)) (Fin.last N)).map
                    ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico 1 N := by
                  ext x; simp only [Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk,
                    Fin.le_def, Fin.lt_def, h1, Fin.val_last]
                  refine ⟨?_, fun ⟨hx1, hxN⟩ ↦ ⟨⟨x, by omega⟩, ⟨hx1, hxN⟩, rfl⟩⟩
                  rintro ⟨i, ⟨hi1, hiN⟩, rfl⟩; exact ⟨hi1, hiN⟩
                rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hbij, Nat.card_Ico]
              rw [hcard, Nat.cast_sub hN, Nat.cast_one]
      calc ((d : ℤ) - (δ - 1) * ((N : ℤ) + 1)) * α (Fin.last N)
          ≤ ((d : ℤ) - δP * ((N : ℤ) + 1)) * α (Fin.last N) :=
            mul_le_mul_of_nonneg_right (by nlinarith) hlast_pos.le
        _ = ((d : ℤ) - 2 * δP) * α (Fin.last N) - δP * (((N : ℤ) - 1) * α (Fin.last N)) := by
            ring
        _ ≤ ((d : ℤ) - 2 * δP) * α (Fin.last N) -
              δP * ∑ i ∈ Finset.Ico (1 : Fin (N + 1)) (Fin.last N), α i := by nlinarith
        _ ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := hloc
    · right
      have heq_max : multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F :=
        le_antisymm (multiplicityAt_le_maxMultiplicity hF hF0 hP) (by omega)
      have hinit_hom : (initialFormAt g F).IsHomogeneous (maxMultiplicity F) := by
        rw [← heq_max, multiplicityAt_eq_polyOrderAtZero_chartPolyAt hF rfl]
        exact MvPolynomial.homogeneousComponent_isHomogeneous _ _
      have hN2 : 2 ≤ N :=
        two_le_of_not_isHyperplaneSupport hN hinit_hom (initialFormAt_ne_zero_v hF hF0 g)
          (hplane g hP heq_max)
      have hδ1 := one_le_maxMultiplicity hN (by omega) hF hF0
      have hδ2 : 2 ≤ maxMultiplicity F := by
        by_contra hlt2
        have hδeq1 : maxMultiplicity F = 1 := by omega
        apply hplane g hP heq_max
        refine ⟨initialFormAt g F, hδeq1 ▸ hinit_hom, initialFormAt_ne_zero_v hF hF0 g, rfl⟩
      have hloc := alphaDeg_ge_of_not_isHyperplaneSupport hN2 hF hF0 g hP
        (hplane g hP heq_max) α hmono hsum
      rw [heq_max] at hloc
      set δ : ℤ := (maxMultiplicity F : ℤ)
      have h1 : ((1 : Fin (N + 1)) : ℕ) = 1 := by simp [Nat.mod_eq_of_lt (by omega : 1 < N + 1)]
      have hα1_le : α 1 ≤ α (Fin.last N) := hmono (Fin.le_last _)
      have htail2 : ∑ i ∈ Finset.Ico (2 : Fin (N + 1)) (Fin.last N), α i ≤
          ((N : ℤ) - 2) * α (Fin.last N) := by
        calc _ ≤ ∑ _i ∈ Finset.Ico (2 : Fin (N + 1)) (Fin.last N), α (Fin.last N) :=
                Finset.sum_le_sum fun i _ ↦ hmono (Fin.le_last _)
          _ = ((N : ℤ) - 2) * α (Fin.last N) := by
              rw [Finset.sum_const, nsmul_eq_mul]
              congr 1
              have h2 : ((2 : Fin (N + 1)) : ℕ) = 2 := by
                simp [Nat.mod_eq_of_lt (by omega : 2 < N + 1)]
              have hbij : (Finset.Ico (2 : Fin (N + 1)) (Fin.last N)).map
                  ⟨Fin.val, Fin.val_injective⟩ = Finset.Ico 2 N := by
                ext x; simp only [Finset.mem_map, Finset.mem_Ico, Function.Embedding.coeFn_mk,
                  Fin.le_def, Fin.lt_def, h2, Fin.val_last]
                refine ⟨?_, fun ⟨hx2, hxN⟩ ↦ ⟨⟨x, by omega⟩, ⟨hx2, hxN⟩, rfl⟩⟩
                rintro ⟨i, ⟨hi2, hiN⟩, rfl⟩; exact ⟨hi2, hiN⟩
              rw [← Finset.card_map ⟨Fin.val, Fin.val_injective⟩, hbij, Nat.card_Ico]
              have : (2 : ℤ) = ((2 : ℕ) : ℤ) := rfl
              rw [Nat.cast_sub hN2, this]
      calc ((d : ℤ) - (δ - 1) * ((N : ℤ) + 1)) * α (Fin.last N)
          = ((d : ℤ) - 2 * δ + 1) * α (Fin.last N) - (δ - 2) * α (Fin.last N) -
              (δ - 1) * (((N : ℤ) - 2) * α (Fin.last N)) := by ring
        _ ≤ ((d : ℤ) - 2 * δ + 1) * α (Fin.last N) - (δ - 2) * α 1 -
              (δ - 1) * ∑ i ∈ Finset.Ico (2 : Fin (N + 1)) (Fin.last N), α i := by
            have hδ_s2 : 0 ≤ δ - 2 := by omega
            have hδ_s1 : 0 ≤ δ - 1 := by omega
            nlinarith
        _ ≤ alphaDeg α (MvPolynomial.linearSubst g.val F) (linearSubst_ne_zero g hF0) := hloc
  · left
    have hnot := alphaDeg_ge_of_notMem_projectiveZeroSet (by omega) hF hF0 g hP α hα hmono hsum
    exact lt_of_lt_of_le hnot.2 hnot.1

/-- **Theorem 4.2 (`\label{th HM mult}`, semistability)**: if at every point $P \in H(k)$ where $H$
has maximal multiplicity $\delta$, the support of the projective tangent cone $\mathbb{P}(C_P H)$
in $\mathbb{P}(T_P \mathbb{P}^N_k) \simeq \mathbb{P}^{N-1}_k$ is not a projective hyperplane, and
$d \ge (N + 1)(\delta - 1)$, then $H$ is GIT semistable. -/
theorem th_hm_mult_semistable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hplane : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsHyperplaneSupport (initialFormAt g F))
    (hdeg : ((maxMultiplicity F : ℤ) - 1) * ((N : ℤ) + 1) ≤ (d : ℤ)) :
    IsGITSemistable d F := by
  rw [isGITSemistable_iff_forall_monotone_alphaDeg_nonneg hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_th_hm_mult hN hd hF hF0 hplane g α hα hmono hsum with hpos | hbound
  · exact hpos.le
  · exact (mul_nonneg (by omega) hlast_pos.le).trans hbound

/-- **Theorem 4.2 (`\label{th HM mult}`, stability)**: if at every point $P \in H(k)$ where $H$
has maximal multiplicity $\delta$, the support of the projective tangent cone $\mathbb{P}(C_P H)$
in $\mathbb{P}(T_P \mathbb{P}^N_k) \simeq \mathbb{P}^{N-1}_k$ is not a projective hyperplane, and
$d > (N + 1)(\delta - 1)$, then $H$ is GIT stable. -/
theorem th_hm_mult_stable {N d : ℕ} {k : Type*} [Field k] [IsAlgClosed k]
    (hN : 1 ≤ N) (hd : 2 ≤ d) {F : MvPolynomial (Fin (N + 1)) k}
    (hF : F.IsHomogeneous d) (hF0 : F ≠ 0)
    (hplane : ∀ g : GL (Fin (N + 1)) k,
      pointOfLastCoord g ∈ F.projectiveZeroSet k →
      multiplicityAt F (pointOfLastCoord g) = maxMultiplicity F →
      ¬ IsHyperplaneSupport (initialFormAt g F))
    (hdeg : ((maxMultiplicity F : ℤ) - 1) * ((N : ℤ) + 1) < (d : ℤ)) :
    IsGITStable d F := by
  rw [isGITStable_iff_forall_monotone_alphaDeg_pos hF hF0]
  intro g α hmono hα hsum
  have hlast_pos := last_pos_of_monotone_ne_zero_sum_eq_zero hmono hα hsum
  rcases alphaDeg_ge_th_hm_mult hN hd hF hF0 hplane g α hα hmono hsum with hpos | hbound
  · exact hpos
  · exact (mul_pos (by omega) hlast_pos).trans_le hbound

end Theorem42

end Papers.arxiv_2312_09774
