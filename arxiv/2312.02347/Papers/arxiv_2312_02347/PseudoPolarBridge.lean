module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jian Cui, Peter Danchev, Yuedi Zeng, "Some
   New Results on Pseudo n-Strong Drazin Inverses in Rings", arXiv:2312.02347v1,
   https://arxiv.org/abs/2312.02347, DOI: https://doi.org/10.1142/s0219498826502725. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02347.SpectralEquality

import PaperLib.RingTheory.Jacobson.DeltaRadical.Matrix

/-!
# Bridge Between $pns$-Drazin and Pseudo Drazin Inverses

This module formalizes the second half of Section 2 of Jian Cui, Peter Danchev, and Yuedi Zeng's
*Some New Results on Pseudo $n$-Strong Drazin Inverses in Rings* (`arXiv:2312.02347v1`,
*J. Algebra Appl.*, 2025), strictly inside `namespace Papers.arxiv_2312_02347` and proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_02347.isPnsDrazinInvertible_tfae`,
  `Papers.arxiv_2312_02347.isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow`:
  four-way `List.TFAE` bridging $pns$-Drazin invertibility, unique commuting idempotent/inverse
  witnesses, and pseudo Drazin invertibility with $a - a^{n + 1} \in \sqrt{J(R)}$.
* `Papers.arxiv_2312_02347.exists_counterexample_pnsDrazin_fixed_y_cor`,
  `Papers.arxiv_2312_02347.isPnsDrazinInverseOf_iff_isPseudoDrazinInverseOf_and_sub_pow`,
  `Papers.arxiv_2312_02347.isPnsDrazinInverseOf_tfae_fixed_y`,
  `Papers.arxiv_2312_02347.isPnsDrazinInvertible_four_tfae`: fixed-$y$ counterexample on
  $\mathbb{Q} \times \mathbb{Q}$, unconditional fixed-$y$ equivalence, repaired fixed-$y$
  `List.TFAE`, and existentially quantified four-way `List.TFAE`.
* `Papers.arxiv_2312_02347.matrix_sqrtJacobson_eq_nilpotents_field`,
  `Papers.arxiv_2312_02347.matrix_isPseudoDrazinInvertible_field`,
  `Papers.arxiv_2312_02347.matrix_not_isPnsDrazinInvertible_of_not_isNilpotent_sub_pow`,
  `Papers.arxiv_2312_02347.matrix_exists_isPseudoDrazinInvertible_not_isPnsDrazinInvertible`:
  field matrix separation $\sqrt{J(M_k(F))} = M_k(F)^{\mathrm{nil}}$ and $2 I_k$ witness.
* `Papers.arxiv_2312_02347.isPnsDrazinInvertible_iff_exists_pseudoPolar_pow`: pseudo-polar power
  characterization via $p^2 = p \in \mathrm{comm}^2(a)$ with $a p, 1 - (a + p)^n \in \sqrt{J(R)}$.

## Source correspondence

* `main.tex` (`arXiv:2312.02347v1`, Section 2, lines 491–605):
  - Theorem (`\label{1-3}`, lines 493–500): `isPnsDrazinInvertible_tfae`,
    `isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow`.
  - Corollary (`\label{1-4}`, lines 562–574): `exists_counterexample_pnsDrazin_fixed_y_cor`,
    `isPnsDrazinInverseOf_iff_isPseudoDrazinInverseOf_and_sub_pow`,
    `isPnsDrazinInverseOf_tfae_fixed_y`, `isPnsDrazinInvertible_four_tfae`.
  - Unlabelled Example (lines 576–581): `matrix_sqrtJacobson_eq_nilpotents_field`,
    `matrix_isPseudoDrazinInvertible_field`,
    `matrix_not_isPnsDrazinInvertible_of_not_isNilpotent_sub_pow`,
    `matrix_exists_isPseudoDrazinInvertible_not_isPnsDrazinInvertible`.
  - Corollary (`\label{1-5}`, lines 583–587): `isPnsDrazinInvertible_iff_exists_pseudoPolar_pow`.

## Formalization notes

* In `main.tex`, Corollary `\label{1-4}` fixes $a, y \in R$ with
  $e = a y$, where items (2) and (4) constrain $y$ only via $e = a y$ while (1) and (3) require
  $y \in \mathrm{comm}^2(a)$ and $y a y = y$. Items (2) and (4) fail to imply (1) or (3) on
  $R = \mathbb{Q} \times \mathbb{Q}$ (`exists_counterexample_pnsDrazin_fixed_y_cor`,
  $a = (1, 0)$, $y = (1, 1)$). Items (1) and (3) remain equivalent unconditionally
  (`isPnsDrazinInverseOf_iff_isPseudoDrazinInverseOf_and_sub_pow`), while adjoining
  `Commute a y` and `y * a * y = y` to (2) and (4) repairs the fixed-$y$ four-way equivalence
  (`isPnsDrazinInverseOf_tfae_fixed_y`) and existential quantification yields
  `isPnsDrazinInvertible_four_tfae`.
-/

public section

namespace Papers.arxiv_2312_02347

/-! ### Private Algebraic Helpers -/

section Helpers
variable {R : Type*} [Ring R]

private lemma self_mem_bicommutant (a : R) :
    a ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
  Set.subset_centralizer_centralizer (Set.mem_singleton a)

private lemma commute_one_sub_right {a e : R} (h : Commute a e) : Commute a (1 - e) :=
  (Commute.one_right a).sub_right h

private lemma commute_one_sub_left {e a : R} (h : Commute e a) : Commute (1 - e) a :=
  (Commute.one_left a).sub_left h

private lemma one_add_pow_sub_mul_idem {a e : R} {n : ℕ} (he : IsIdempotentElem e) :
    (1 + a ^ n - e) * e = a ^ n * e := by
  rw [sub_mul, add_mul, one_mul, he.eq]; abel

private lemma commute_constructed_witness {n : ℕ} {a e : R} (hn : 1 ≤ n)
    (he : IsIdempotentElem e) (hae : Commute a e) (hsub : a ^ n - e ∈ Ring.sqrtJacobson R) :
    Commute a (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) ∧
      a * (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) = e ∧
      (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) * a *
        (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) =
          Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e := by
  have hu : IsUnit (1 + a ^ n - e) := isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson hsub
  have hc_inva : Commute (Ring.inverse (1 + a ^ n - e)) a :=
    commute_ringInverse_of_isUnit hu
      (((Commute.one_left a).add_left ((Commute.refl a).pow_left n)).sub_left hae.symm)
  have hc_inve : Commute (Ring.inverse (1 + a ^ n - e)) e :=
    commute_ringInverse_of_isUnit hu
      (((Commute.one_left e).add_left (hae.pow_left n)).sub_left (Commute.refl e))
  have hay : Commute a (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) :=
    (hc_inva.symm.mul_right ((Commute.refl a).pow_right (n - 1))).mul_right hae
  have hmul : a * (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) = e := by
    calc a * (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e)
      _ = (a * Ring.inverse (1 + a ^ n - e)) * a ^ (n - 1) * e := by simp only [mul_assoc]
      _ = Ring.inverse (1 + a ^ n - e) * (a * a ^ (n - 1)) * e := by
          rw [hc_inva.symm.eq]; simp only [mul_assoc]
      _ = Ring.inverse (1 + a ^ n - e) * ((1 + a ^ n - e) * e) := by
          rw [← pow_succ', Nat.sub_add_cancel hn, mul_assoc, one_add_pow_sub_mul_idem he]
      _ = e := Ring.inverse_mul_cancel_left (1 + a ^ n - e) e hu
  have hyay : (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) * a *
      (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) =
        Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e := by
    rw [hay.symm.eq, hmul, ← mul_assoc,
      (hc_inve.symm.mul_right (hae.symm.pow_right (n - 1))).eq, mul_assoc, he.eq]
  exact ⟨hay, hmul, hyay⟩

private lemma one_sub_mul_eq_zero_of_commute_idempotents {n : ℕ} {a e f : R}
    (he : IsIdempotentElem e) (hf : IsIdempotentElem f) (hae : Commute a e) (haf : Commute a f)
    (hef : Commute e f) (he_sub : a ^ n - e ∈ Ring.sqrtJacobson R)
    (hf_sub : a ^ n - f ∈ Ring.sqrtJacobson R) : (1 - e) * f = 0 := by
  have hu : IsUnit (1 + a ^ n - f) := isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson hf_sub
  have hf_eq : f = Ring.inverse (1 + a ^ n - f) * (a ^ n * f) := by
    rw [← one_add_pow_sub_mul_idem hf, Ring.inverse_mul_cancel_left _ f hu]
  have hidem : IsIdempotentElem ((1 - e) * f) :=
    he.one_sub.mul_of_commute (commute_one_sub_left hef) hf
  have hc_w_ane : Commute (1 + a ^ n - f) (a ^ n - e) :=
    ((Commute.one_left _).add_left ((Commute.refl (a ^ n)).sub_right (hae.pow_left n))).sub_left
      ((haf.symm.pow_right n).sub_right hef.symm)
  have hc_inv_ane : Commute (a ^ n - e) (Ring.inverse (1 + a ^ n - f)) :=
    (commute_ringInverse_of_isUnit hu hc_w_ane).symm
  have hc_ane_1e : Commute (a ^ n - e) (1 - e) :=
    (commute_one_sub_right (hae.pow_left n)).sub_left (commute_one_sub_right (Commute.refl e))
  have hc_prod : Commute (a ^ n - e) ((1 - e) * Ring.inverse (1 + a ^ n - f) * f) :=
    (hc_ane_1e.mul_right hc_inv_ane).mul_right ((haf.pow_left n).sub_left hef)
  have h1e_inv : Commute (1 - e) (Ring.inverse (1 + a ^ n - f)) :=
    commute_one_sub_left
      (commute_ringInverse_of_isUnit hu
        (((Commute.one_left e).add_left (hae.pow_left n)).sub_left hef.symm)).symm
  have hrew : (1 - e) * f = (a ^ n - e) * ((1 - e) * Ring.inverse (1 + a ^ n - f) * f) := by
    conv_lhs => rw [hf_eq, ← mul_assoc (1 - e), h1e_inv.eq]
    have h1ean : (1 - e) * a ^ n = (a ^ n - e) * (1 - e) := by
      rw [(commute_one_sub_left (hae.symm.pow_right n)).eq, sub_mul, he.mul_one_sub_self,
        sub_zero]
    calc Ring.inverse (1 + a ^ n - f) * (1 - e) * (a ^ n * f)
      _ = Ring.inverse (1 + a ^ n - f) * ((1 - e) * a ^ n) * f := by simp only [mul_assoc]
      _ = Ring.inverse (1 + a ^ n - f) * (a ^ n - e) * (1 - e) * f := by
          rw [h1ean]; simp only [mul_assoc]
      _ = (a ^ n - e) * (Ring.inverse (1 + a ^ n - f) * (1 - e)) * f := by
          rw [hc_inv_ane.symm.eq, mul_assoc (a ^ n - e)]
      _ = (a ^ n - e) * ((1 - e) * Ring.inverse (1 + a ^ n - f) * f) := by
          rw [h1e_inv.symm.eq, mul_assoc (a ^ n - e)]
  exact hidem.eq_zero_of_mem_sqrtJacobson (hrew ▸ hc_prod.mul_mem_sqrtJacobson_left he_sub)

private lemma corner_jacobson_of_commute_idempotent {n : ℕ} {a e x : R}
    (he : IsIdempotentElem e) (hae : Commute a e) (hax : Commute a x)
    (hsub : a ^ n - e ∈ Ring.sqrtJacobson R) :
    e * x * (1 - e) ∈ Ring.jacobson R ∧ (1 - e) * x * e ∈ Ring.jacobson R := by
  obtain ⟨k, hk, hmemJ⟩ := Ring.mem_sqrtJacobson_iff.mp hsub
  have ha1e : Commute a (1 - e) := commute_one_sub_right hae
  have hc_ae1 : Commute (a ^ n - e) (1 - e) :=
    (ha1e.pow_left n).sub_left (commute_one_sub_right (Commute.refl e))
  have hank_right : a ^ (n * k) * (1 - e) ∈ Ring.jacobson R := by
    have h1 := (Ring.jacobson R).mul_mem_right (1 - e) hmemJ
    have heq : (a ^ n - e) ^ k * (1 - e) = a ^ (n * k) * (1 - e) := by
      rw [← isIdempotentElem_pow_of_one_le he.one_sub hk, ← hc_ae1.mul_pow, sub_mul,
        he.mul_one_sub_self, sub_zero, (ha1e.pow_left n).mul_pow, ← pow_mul,
        isIdempotentElem_pow_of_one_le he.one_sub hk]
    exact heq ▸ h1
  obtain ⟨v, hv⟩ := isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson hsub
  have hc_va : Commute (v : R) a := by
    rw [hv]; exact ((Commute.one_left a).add_left ((Commute.refl a).pow_left n)).sub_left hae.symm
  have he_step : e = (↑v⁻¹ : R) * e * a ^ n := by
    have hve : (v : R) * e = a ^ n * e := hv ▸ one_add_pow_sub_mul_idem he
    calc e = (↑v⁻¹ : R) * ((v : R) * e) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (↑v⁻¹ : R) * e * a ^ n := by rw [hve, (hae.pow_left n).eq, mul_assoc]
  have he_iter : ∀ m : ℕ, e = (↑v⁻¹ : R) ^ m * e * a ^ (n * m) := by
    intro m; induction m with
    | zero => simp
    | succ m ih =>
      calc e = (↑v⁻¹ : R) ^ m * e * a ^ (n * m) := ih
        _ = (↑v⁻¹ : R) ^ m * ((↑v⁻¹ : R) * e * a ^ n) * a ^ (n * m) := by
            rw [mul_assoc ((↑v⁻¹ : R) ^ m) e, ← he_step, ← mul_assoc]
        _ = (↑v⁻¹ : R) ^ (m + 1) * e * a ^ (n * (m + 1)) := by
            rw [pow_succ (↑v⁻¹ : R) m, mul_add, mul_one, add_comm (n * m) n, pow_add a n (n * m)]
            simp only [mul_assoc]
  have hleft : e * x * (1 - e) ∈ Ring.jacobson R := by
    have hrew : e * x * (1 - e) = ((↑v⁻¹ : R) ^ k * e * x) * (a ^ (n * k) * (1 - e)) := by
      nth_rw 1 [he_iter k]
      rw [mul_assoc ((↑v⁻¹ : R) ^ k * e) (a ^ (n * k)) x, (hax.pow_left (n * k)).eq]
      simp only [mul_assoc]
    exact hrew ▸ (Ring.jacobson R).mul_mem_left _ hank_right
  have hright : (1 - e) * x * e ∈ Ring.jacobson R := by
    have hc_inv_an : Commute ((↑v⁻¹ : R) ^ k * e) (a ^ (n * k)) :=
      ((hc_va.units_inv_left.pow_left k).mul_left hae.symm).pow_right (n * k)
    have he_right : e = a ^ (n * k) * ((↑v⁻¹ : R) ^ k * e) := (he_iter k).trans hc_inv_an.eq
    have hank_left : (1 - e) * a ^ (n * k) ∈ Ring.jacobson R :=
      (ha1e.pow_left (n * k)).symm.eq ▸ hank_right
    have hrew : (1 - e) * x * e = ((1 - e) * a ^ (n * k)) * (x * ((↑v⁻¹ : R) ^ k * e)) := by
      rw [mul_assoc (1 - e) x e]; nth_rw 2 [he_right]
      rw [← mul_assoc x, (hax.pow_left (n * k)).symm.eq]; simp only [mul_assoc]
    exact hrew ▸ (Ring.jacobson R).mul_mem_right _ hank_left
  exact ⟨hleft, hright⟩

private lemma eq_zero_of_idem_jacobson_perturbation {n : ℕ} {a e r : R}
    (he : IsIdempotentElem e) (hae : Commute a e) (hsub : a ^ n - e ∈ Ring.sqrtJacobson R)
    (he_uniq : ∀ y : R,
      IsIdempotentElem y ∧ Commute a y ∧ a ^ n - y ∈ Ring.sqrtJacobson R → y = e)
    (hrr : r * r = 0) (her : e * r + r * e = r) (har : Commute a r)
    (hrJ : r ∈ Ring.jacobson R) : r = 0 := by
  have hp_idem : IsIdempotentElem (e + r) := by
    rw [IsIdempotentElem, add_mul, mul_add, mul_add, he.eq, add_assoc e (e * r),
      ← add_assoc (e * r), her, hrr, add_zero]
  have hp_sub : a ^ n - (e + r) ∈ Ring.sqrtJacobson R :=
    (show (a ^ n - e) - r = a ^ n - (e + r) by abel) ▸
      Ring.mem_sqrtJacobson_sub_of_mem_jacobson hsub hrJ
  have hpe : e + r = e := he_uniq (e + r) ⟨hp_idem, hae.add_right har, hp_sub⟩
  simpa only [add_sub_cancel_left, sub_self] using congrArg (fun z ↦ z - e) hpe

end Helpers

/-! ### Four-Way Characterization and Pseudo Drazin Bridge -/

section ConnectionToPseudoDrazin
variable {R : Type*} [Ring R]

/-- **Four-way characterization of $pns$-Drazin invertibility**: for $a \in R$ and $1 \le n$,
`IsPnsDrazinInvertible n a` is equivalent to the existence of a unique commuting idempotent $e$ with
$a^n - e \in \sqrt{J(R)}$, to the existence of a unique commuting generalized inverse $y$ with
$y a y = y$ and $a^n - a y \in \sqrt{J(R)}$, and to pseudo Drazin invertibility together with
$a - a^{n + 1} \in \sqrt{J(R)}$. -/
theorem isPnsDrazinInvertible_tfae {n : ℕ} (a : R) (hn : 1 ≤ n) :
    List.TFAE
      [IsPnsDrazinInvertible n a,
       ∃! e : R, IsIdempotentElem e ∧ Commute a e ∧ a ^ n - e ∈ Ring.sqrtJacobson R,
       ∃! y : R, Commute a y ∧ y * a * y = y ∧ a ^ n - a * y ∈ Ring.sqrtJacobson R,
       Ring.IsPseudoDrazinInvertible a ∧ a - a ^ (n + 1) ∈ Ring.sqrtJacobson R] := by
  tfae_have 1 → 4 := by
    intro ha
    refine ⟨ha.isPseudoDrazinInvertible, ?_⟩
    let e := pnsSpectralIdem n a
    have hae : Commute a e := commute_pnsSpectralIdem n a
    have ha1e : Commute a (1 - e) := commute_one_sub_right hae
    have hsub : a ^ n - e ∈ Ring.sqrtJacobson R := by
      dsimp only [e]; rw [pnsSpectralIdem_def n a]
      exact ha.isPnsDrazinInverseOf_pnsDrazinInverse.pow_sub_mul_mem_sqrtJacobson
    have h1 : a * (1 - e) ∈ Ring.sqrtJacobson R :=
      ((isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff
        (isIdempotentElem_pnsSpectralIdem n a) hn).mp ⟨ha, rfl⟩).2.1
    have h2 : a * (a ^ n - e) ∈ Ring.sqrtJacobson R :=
      (((Commute.refl a).pow_right n).sub_right hae).mul_mem_sqrtJacobson_right hsub
    have hc_a : Commute (a * (1 - e)) a := (Commute.refl a).mul_left ha1e.symm
    have hc_e : Commute (a * (1 - e)) e := hae.mul_left (commute_one_sub_left (Commute.refl e))
    have hc : Commute (a * (1 - e)) (a * (a ^ n - e)) :=
      hc_a.mul_right ((hc_a.pow_right n).sub_right hc_e)
    exact (show a * (1 - e) - a * (a ^ n - e) = a - a ^ (n + 1) by
      rw [mul_sub, mul_one, mul_sub, ← pow_succ']; abel) ▸ hc.sub_mem_sqrtJacobson h1 h2
  tfae_have 4 → 2 := by
    rintro ⟨hpd, hpow⟩
    obtain ⟨p, hp, hp_bic, hu, hap⟩ :=
      Ring.isPseudoPolarElem_iff.mp (Ring.isPseudoDrazinInvertible_iff_isPseudoPolarElem.mp hpd)
    let e : R := 1 - p
    have he : IsIdempotentElem e := hp.one_sub
    have he_bic : e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
      sub_mem_bicommutant Set.one_mem_centralizer hp_bic
    have hae : Commute a e := Ring.commute_of_mem_bicommutant he_bic
    have hap_comm : Commute a p := Ring.commute_of_mem_bicommutant hp_bic
    have hc_upe : Commute (a + p) e := hae.add_left (commute_one_sub_right (Commute.refl p))
    have hpow_ue : (a + p) ^ n * e = a ^ n * e := add_pow_mul_one_sub_idem hp hap_comm hn
    have hpow_ue1 : (a + p) ^ (n + 1) * e = a ^ (n + 1) * e :=
      add_pow_mul_one_sub_idem hp hap_comm (by omega)
    have h1un_e : (1 - (a + p) ^ n) * e ∈ Ring.sqrtJacobson R := by
      have hmul : (a - a ^ (n + 1)) * e ∈ Ring.sqrtJacobson R :=
        (hae.sub_left (hae.pow_left (n + 1))).mul_mem_sqrtJacobson_left hpow
      have hue1 : (a + p) * e = a * e := by
        simpa only [pow_one] using add_pow_mul_one_sub_idem hp hap_comm le_rfl
      have heq : (a - a ^ (n + 1)) * e = ((1 - (a + p) ^ n) * e) * (a + p) := by
        rw [sub_mul, ← hue1, ← hpow_ue1, mul_assoc, ← hc_upe.eq]; noncomm_ring
      have hc_u : Commute ((1 - (a + p) ^ n) * e) (a + p) :=
        ((Commute.one_left (a + p)).sub_left ((Commute.refl (a + p)).pow_left n)).mul_left
          hc_upe.symm
      exact (Ring.mem_sqrtJacobson_mul_unit_iff hu hc_u).mpr (heq ▸ hmul)
    have hsub_e : (a ^ n - e) * e ∈ Ring.sqrtJacobson R :=
      (show -((1 - (a + p) ^ n) * e) = (a ^ n - e) * e by
        rw [sub_mul, one_mul, hpow_ue, sub_mul, he.eq]; abel) ▸
          Ring.neg_mem_sqrtJacobson_iff.mpr h1un_e
    have hsub_p : (a ^ n - e) * p ∈ Ring.sqrtJacobson R :=
      (show (a * p) ^ n = (a ^ n - e) * p by
        dsimp only [e]; rw [hap_comm.mul_pow, isIdempotentElem_pow_of_one_le hp hn, sub_mul,
          hp.one_sub_mul_self, sub_zero]) ▸ (Ring.mem_sqrtJacobson_pow_iff hn).mp hap
    have hc_ep : Commute ((a ^ n - e) * e) ((a ^ n - e) * (1 - e)) :=
      commute_mul_idem_mul_one_sub he ((hae.pow_left n).sub_left (Commute.refl e))
        (((commute_one_sub_right hae).pow_left n).sub_left
          (commute_one_sub_right (Commute.refl e)))
    have hsub : a ^ n - e ∈ Ring.sqrtJacobson R := by
      have h1e : 1 - e = p := sub_sub_cancel 1 p
      have hc_ep' : Commute ((a ^ n - e) * e) ((a ^ n - e) * p) := h1e ▸ hc_ep
      exact (show (a ^ n - e) * e + (a ^ n - e) * p = a ^ n - e by dsimp only [e]; noncomm_ring) ▸
        hc_ep'.add_mem_sqrtJacobson hsub_e hsub_p
    refine ⟨e, ⟨he, hae, hsub⟩, fun f ⟨hf, haf, hf_sub⟩ ↦ ?_⟩
    have hef : Commute e f :=
      (he_bic f (fun m hm ↦ by rw [Set.mem_singleton_iff.mp hm]; exact haf.eq)).symm
    have h1ef := one_sub_mul_eq_zero_of_commute_idempotents he hf hae haf hef hsub hf_sub
    have h1fe := one_sub_mul_eq_zero_of_commute_idempotents hf he haf hae hef.symm hf_sub hsub
    have hf_eq : f = e * f := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h1ef)
    have he_eq : e = e * f :=
      (sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h1fe)).trans hef.symm.eq
    exact hf_eq.trans he_eq.symm
  tfae_have 2 → 3 := by
    rintro ⟨e, ⟨he, hae, hsub⟩, he_uniq⟩
    let y : R := Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e
    obtain ⟨hay, hay_eq, hyay⟩ := commute_constructed_witness hn he hae hsub
    change Commute a y at hay; change a * y = e at hay_eq; change y * a * y = y at hyay
    refine ⟨y, ⟨hay, hyay, hay_eq.symm ▸ hsub⟩, fun z ⟨haz, hzaz, hz_sub⟩ ↦ ?_⟩
    have hf_eq : a * z = e :=
      he_uniq (a * z) ⟨isIdempotentElem_mul_of_mul_self hzaz,
        (Commute.refl a).mul_right haz, hz_sub⟩
    calc z = (z * a) * z := hzaz.symm
      _ = (a * y) * z := by rw [haz.symm.eq, hf_eq, ← hay_eq]
      _ = y * (a * z) := by rw [hay.eq, mul_assoc]
      _ = y := by rw [hf_eq, ← hay_eq, ← mul_assoc, hyay]
  tfae_have 3 → 2 := by
    rintro ⟨y, ⟨hay, hyay, hy_sub⟩, hy_uniq⟩
    refine ⟨a * y, ⟨isIdempotentElem_mul_of_mul_self hyay, (Commute.refl a).mul_right hay, hy_sub⟩,
      fun f ⟨hf, haf, hf_sub⟩ ↦ ?_⟩
    obtain ⟨haz, haz_eq, hzaz⟩ := commute_constructed_witness hn hf haf hf_sub
    have hzy := hy_uniq (Ring.inverse (1 + a ^ n - f) * a ^ (n - 1) * f)
      ⟨haz, hzaz, haz_eq.symm ▸ hf_sub⟩
    rw [← haz_eq, hzy]
  tfae_have 2 → 1 := by
    rintro ⟨e, ⟨he, hae, hsub⟩, he_uniq⟩
    refine (isPnsDrazinInvertible_iff_exists_idempotent hn).mpr ⟨e, he, fun x hx ↦ ?_, hsub⟩
    have hax : Commute a x := hx a (Set.mem_singleton a)
    obtain ⟨hleftJ, hrightJ⟩ := corner_jacobson_of_commute_idempotent he hae hax hsub
    have hex1e : e * x * (1 - e) = 0 :=
      eq_zero_of_idem_jacobson_perturbation he hae hsub he_uniq
        (by calc e * x * (1 - e) * (e * x * (1 - e))
              _ = e * x * ((1 - e) * e) * (x * (1 - e)) := by simp only [mul_assoc]
              _ = 0 := by rw [he.one_sub_mul_self, mul_zero, zero_mul])
        (by have t1 : e * (e * x * (1 - e)) = e * x * (1 - e) := by simp only [← mul_assoc, he.eq]
            have t2 : e * x * (1 - e) * e = 0 := by
              rw [mul_assoc (e * x), he.one_sub_mul_self, mul_zero]
            rw [t1, t2, add_zero])
        ((hae.mul_right hax).mul_right (commute_one_sub_right hae)) hleftJ
    have h1exe : (1 - e) * x * e = 0 :=
      eq_zero_of_idem_jacobson_perturbation he hae hsub he_uniq
        (by calc (1 - e) * x * e * ((1 - e) * x * e)
              _ = (1 - e) * x * (e * (1 - e)) * (x * e) := by simp only [mul_assoc]
              _ = 0 := by rw [he.mul_one_sub_self, mul_zero, zero_mul])
        (by have t1 : e * ((1 - e) * x * e) = 0 := by
              simp only [← mul_assoc, he.mul_one_sub_self, zero_mul]
            have t2 : (1 - e) * x * e * e = (1 - e) * x * e := by
              rw [mul_assoc ((1 - e) * x), he.eq]
            rw [t1, t2, zero_add])
        (((commute_one_sub_right hae).mul_right hax).mul_right hae) hrightJ
    have hex : e * x = e * x * e := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using hex1e)
    have hxe : x * e = e * x * e :=
      sub_eq_zero.mp (by simpa only [sub_mul, one_mul, mul_assoc] using h1exe)
    exact hxe.trans hex.symm
  tfae_finish

/-- Direct equivalence between `IsPnsDrazinInvertible n a` and pseudo Drazin invertibility together
with $a - a^{n + 1} \in \sqrt{J(R)}$ ($1 \le n$). -/
theorem isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow {n : ℕ} {a : R}
    (hn : 1 ≤ n) :
    IsPnsDrazinInvertible n a ↔
      Ring.IsPseudoDrazinInvertible a ∧ a - a ^ (n + 1) ∈ Ring.sqrtJacobson R :=
  (isPnsDrazinInvertible_tfae a hn).out 1 4

/-! ### Fixed-$y$ Counterexample, Repaired Fixed-$y$ Equivalence, and Existential TFAE -/

/-- Counterexample on $R = \mathbb{Q} \times \mathbb{Q}$ showing that for fixed $a, y \in R$ and
$e = a y$, conditions (2) and (4) of the fixed-$y$ statement hold for $a = (1, 0) \ne 0$ and
$y = (1, 1)$ at every $n \ge 1$, while $y a y = y$ (hence conditions (1) and (3)) fails. -/
theorem exists_counterexample_pnsDrazin_fixed_y_cor :
    ∃ a y : ℚ × ℚ, a ≠ 0 ∧ ∀ n : ℕ, 1 ≤ n →
      let e := a * y
      (IsIdempotentElem e ∧ e ∈ Set.centralizer (Set.centralizer ({a} : Set (ℚ × ℚ))) ∧
        a ^ n - e ∈ Ring.sqrtJacobson (ℚ × ℚ)) ∧
      (IsIdempotentElem (1 - e) ∧
        1 - e ∈ Set.centralizer (Set.centralizer ({a} : Set (ℚ × ℚ))) ∧
        IsUnit (a + (1 - e)) ∧ a * (1 - e) ∈ Ring.sqrtJacobson (ℚ × ℚ) ∧
        a - a ^ (n + 1) ∈ Ring.sqrtJacobson (ℚ × ℚ)) ∧
      ¬ IsPnsDrazinInverseOf n a y ∧
      ¬ (y ∈ Set.centralizer (Set.centralizer ({a} : Set (ℚ × ℚ))) ∧
        y * a * y = y ∧ a - a ^ 2 * y ∈ Ring.sqrtJacobson (ℚ × ℚ) ∧
        a - a ^ (n + 1) ∈ Ring.sqrtJacobson (ℚ × ℚ)) := by
  refine ⟨(1, 0), (1, 1), by intro h; exact one_ne_zero (congrArg Prod.fst h), fun n hn ↦ ?_⟩
  have he_eq : ((1 : ℚ), (0 : ℚ)) * (1, 1) = (1, 0) := by ext <;> simp
  have he : IsIdempotentElem (((1 : ℚ), (0 : ℚ)) * (1, 1)) := by
    rw [he_eq, IsIdempotentElem]; ext <;> simp
  have hbic_all : ∀ z : ℚ × ℚ, z ∈ Set.centralizer (Set.centralizer ({(1, 0)} : Set (ℚ × ℚ))) :=
    fun z c _ ↦ mul_comm c z
  have han : ((1 : ℚ), (0 : ℚ)) ^ n = (1, 0) := by
    ext; · simp
    · exact zero_pow (Nat.one_le_iff_ne_zero.mp hn)
  have han1 : ((1 : ℚ), (0 : ℚ)) ^ (n + 1) = (1, 0) := by ext <;> simp
  have hyay : ¬ (((1 : ℚ), (1 : ℚ)) * (1, 0) * (1, 1) = (1, 1)) := by
    intro h; have h2 := congrArg Prod.snd h; norm_num at h2
  refine ⟨⟨he, hbic_all _, ?_⟩, ⟨he.one_sub, hbic_all _, ?_, ?_, ?_⟩,
    fun h ↦ hyay h.mul_self, fun h ↦ hyay h.2.1⟩
  · rw [han, he_eq, sub_self]; exact Ring.zero_mem_sqrtJacobson
  · rw [show ((1 : ℚ), (0 : ℚ)) + (1 - ((1 : ℚ), (0 : ℚ)) * (1, 1)) = 1 by
      rw [he_eq]; ext <;> simp]
    exact isUnit_one
  · rw [show ((1 : ℚ), (0 : ℚ)) * (1 - ((1 : ℚ), (0 : ℚ)) * (1, 1)) = 0 by
      rw [he_eq]; ext <;> simp]
    exact Ring.zero_mem_sqrtJacobson
  · rw [han1, sub_self]; exact Ring.zero_mem_sqrtJacobson

/-- Unconditional equivalence for arbitrary fixed $a, y \in R$ and $1 \le n$: $y$ is the
$pns$-Drazin inverse of $a$ if and only if $y$ is the pseudo Drazin inverse of $a$ and
$a - a^{n + 1} \in \sqrt{J(R)}$. -/
theorem isPnsDrazinInverseOf_iff_isPseudoDrazinInverseOf_and_sub_pow {n : ℕ} {a y : R}
    (hn : 1 ≤ n) :
    IsPnsDrazinInverseOf n a y ↔
      Ring.IsPseudoDrazinInverseOf a y ∧ a - a ^ (n + 1) ∈ Ring.sqrtJacobson R := by
  refine ⟨fun hy ↦ ⟨hy.isPseudoDrazinInverseOf,
      ((isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn).mp
        (isPnsDrazinInvertible_iff.mpr ⟨y, hy⟩)).2⟩,
    fun ⟨hy, hpow⟩ ↦ ?_⟩
  have ha : IsPnsDrazinInvertible n a :=
    (isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn).mpr
      ⟨Ring.isPseudoDrazinInvertible_iff.mpr ⟨y, hy⟩, hpow⟩
  have hy_eq : y = pnsDrazinInverse n a :=
    hy.eq_pseudoDrazinInverse.trans ha.pnsDrazinInverse_eq_pseudoDrazinInverse.symm
  exact hy_eq ▸ ha.isPnsDrazinInverseOf_pnsDrazinInverse

/-- Repaired four-way equivalence for fixed $a, y \in R$ and $1 \le n$ with $e = a y$, adjoining
`Commute a y` and `y * a * y = y` to the idempotent and pseudo-polar characterizations. -/
theorem isPnsDrazinInverseOf_tfae_fixed_y {n : ℕ} (a y : R) (hn : 1 ≤ n) :
    List.TFAE
      [y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧ y * a * y = y ∧
         a ^ n - a * y ∈ Ring.sqrtJacobson R,
       Commute a y ∧ y * a * y = y ∧ IsIdempotentElem (a * y) ∧
         a * y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
         a ^ n - a * y ∈ Ring.sqrtJacobson R,
       y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧ y * a * y = y ∧
         a - a ^ 2 * y ∈ Ring.sqrtJacobson R ∧ a - a ^ (n + 1) ∈ Ring.sqrtJacobson R,
       Commute a y ∧ y * a * y = y ∧ IsIdempotentElem (1 - a * y) ∧
         1 - a * y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
         IsUnit (a + (1 - a * y)) ∧ a * (1 - a * y) ∈ Ring.sqrtJacobson R ∧
         a - a ^ (n + 1) ∈ Ring.sqrtJacobson R] := by
  tfae_have 1 ↔ 3 := by
    simpa only [isPnsDrazinInverseOf_iff, Ring.isPseudoDrazinInverseOf_iff, and_assoc] using
      isPnsDrazinInverseOf_iff_isPseudoDrazinInverseOf_and_sub_pow (a := a) (y := y) hn
  tfae_have 1 → 2 := fun h ↦ by
    have hy : IsPnsDrazinInverseOf n a y := isPnsDrazinInverseOf_iff.mpr h
    exact ⟨hy.commute, hy.mul_self, isIdempotentElem_mul_of_mul_self hy.mul_self,
      Set.mul_mem_centralizer (self_mem_bicommutant a) hy.mem_bicommutant,
      hy.pow_sub_mul_mem_sqrtJacobson⟩
  tfae_have 2 → 1 := by
    rintro ⟨hay, hyay, he, he_bic, hsub⟩
    have ha : IsPnsDrazinInvertible n a :=
      (isPnsDrazinInvertible_iff_exists_idempotent hn).mpr ⟨a * y, he, he_bic, hsub⟩
    obtain ⟨z, _, hz_uniq⟩ := ((isPnsDrazinInvertible_tfae a hn).out 1 3).mp ha
    have hx := ha.isPnsDrazinInverseOf_pnsDrazinInverse
    have hyz : y = z := hz_uniq y ⟨hay, hyay, hsub⟩
    have hxz : pnsDrazinInverse n a = z :=
      hz_uniq (pnsDrazinInverse n a) ⟨hx.commute, hx.mul_self, hx.pow_sub_mul_mem_sqrtJacobson⟩
    exact isPnsDrazinInverseOf_iff.mp ((hyz.trans hxz.symm) ▸ hx)
  tfae_have 1 → 4 := fun h ↦ by
    have hy : IsPnsDrazinInverseOf n a y := isPnsDrazinInverseOf_iff.mpr h
    obtain ⟨hp, hp_bic, hu, hap⟩ := hy.isPseudoDrazinInverseOf.isPseudoPolarElem_one_sub
    have hpow := ((isPnsDrazinInverseOf_iff_isPseudoDrazinInverseOf_and_sub_pow hn).mp hy).2
    exact ⟨hy.commute, hy.mul_self, hp, hp_bic, hu, hap, hpow⟩
  tfae_have 4 → 1 := by
    rintro ⟨hay, hyay, hp, hp_bic, hu, hap, hpow⟩
    have hpd : Ring.IsPseudoDrazinInvertible a :=
      Ring.isPseudoDrazinInvertible_iff_isPseudoPolarElem.mpr
        (Ring.isPseudoPolarElem_iff.mpr ⟨1 - a * y, hp, hp_bic, hu, hap⟩)
    have ha : IsPnsDrazinInvertible n a :=
      (isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn).mpr ⟨hpd, hpow⟩
    have hp_eq := Ring.eq_one_sub_mul_pseudoDrazinInverse_of_isPseudoPolar_witness hp hp_bic hu hap
    have hay_eq : a * y = a * pnsDrazinInverse n a := by
      rw [ha.pnsDrazinInverse_eq_pseudoDrazinInverse]; exact sub_right_injective hp_eq
    have hx := ha.isPnsDrazinInverseOf_pnsDrazinInverse
    obtain ⟨z, _, hz_uniq⟩ := ((isPnsDrazinInvertible_tfae a hn).out 1 3).mp ha
    have hyz : y = z := hz_uniq y ⟨hay, hyay, hay_eq.symm ▸ hx.pow_sub_mul_mem_sqrtJacobson⟩
    have hxz : pnsDrazinInverse n a = z :=
      hz_uniq (pnsDrazinInverse n a) ⟨hx.commute, hx.mul_self, hx.pow_sub_mul_mem_sqrtJacobson⟩
    exact isPnsDrazinInverseOf_iff.mp ((hyz.trans hxz.symm) ▸ hx)
  tfae_finish

/-- Existentially quantified four-way characterization of $pns$-Drazin invertibility for $a \in R$
and $1 \le n$. -/
theorem isPnsDrazinInvertible_four_tfae {n : ℕ} (a : R) (hn : 1 ≤ n) :
    List.TFAE
      [∃ y : R, y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧ y * a * y = y ∧
         a ^ n - a * y ∈ Ring.sqrtJacobson R,
       ∃ e : R, IsIdempotentElem e ∧ e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
         a ^ n - e ∈ Ring.sqrtJacobson R,
       ∃ y : R, y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧ y * a * y = y ∧
         a - a ^ 2 * y ∈ Ring.sqrtJacobson R ∧ a - a ^ (n + 1) ∈ Ring.sqrtJacobson R,
       ∃ e : R, IsIdempotentElem (1 - e) ∧
         1 - e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
         IsUnit (a + (1 - e)) ∧ a * (1 - e) ∈ Ring.sqrtJacobson R ∧
         a - a ^ (n + 1) ∈ Ring.sqrtJacobson R] := by
  have h1_iff : (∃ y : R, y ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧ y * a * y = y ∧
      a ^ n - a * y ∈ Ring.sqrtJacobson R) ↔ IsPnsDrazinInvertible n a := by
    simp only [isPnsDrazinInvertible_iff, isPnsDrazinInverseOf_iff]
  tfae_have 1 ↔ 2 := h1_iff.trans (isPnsDrazinInvertible_iff_exists_idempotent hn)
  tfae_have 1 ↔ 3 := by
    refine (h1_iff.trans (isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn)).trans
      ?_
    rw [Ring.isPseudoDrazinInvertible_iff]
    refine ⟨fun ⟨⟨y, hy⟩, hpow⟩ ↦ ?_, fun ⟨y, hbic, hyay, hsq, hpow⟩ ↦ ?_⟩
    · obtain ⟨hbic, hyay, hsq⟩ := Ring.isPseudoDrazinInverseOf_iff.mp hy
      exact ⟨y, hbic, hyay, hsq, hpow⟩
    · exact ⟨⟨y, Ring.isPseudoDrazinInverseOf_iff.mpr ⟨hbic, hyay, hsq⟩⟩, hpow⟩
  tfae_have 1 ↔ 4 := by
    refine (h1_iff.trans (isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn)).trans
      ?_
    rw [Ring.isPseudoDrazinInvertible_iff_isPseudoPolarElem, Ring.isPseudoPolarElem_iff]
    refine ⟨fun ⟨⟨p, hp, hbic, hu, hap⟩, hpow⟩ ↦ ⟨1 - p, ?_⟩,
      fun ⟨e, hp, hbic, hu, hap, hpow⟩ ↦ ⟨⟨1 - e, hp, hbic, hu, hap⟩, hpow⟩⟩
    simpa only [sub_sub_cancel] using ⟨hp, hbic, hu, hap, hpow⟩
  tfae_finish

/-! ### Pseudo-Polar Power Characterization -/

private lemma one_sub_one_add_pow_mem_sqrtJacobson {q : R} (hq : q ∈ Ring.sqrtJacobson R)
    (k : ℕ) : 1 - (1 + q) ^ k ∈ Ring.sqrtJacobson R := by
  have hq1 : Commute q (1 + q) := (Commute.one_right q).add_right (Commute.refl q)
  induction k with
  | zero => rw [pow_zero, sub_self]; exact Ring.zero_mem_sqrtJacobson
  | succ k ih =>
    have hmul : q * (1 + q) ^ k ∈ Ring.sqrtJacobson R :=
      (hq1.pow_right k).mul_mem_sqrtJacobson_left hq
    have hc : Commute (1 - (1 + q) ^ k) (q * (1 + q) ^ k) :=
      commute_one_sub_left ((hq1.symm.pow_left k).mul_right (Commute.refl ((1 + q) ^ k)))
    exact (show (1 - (1 + q) ^ k) - q * (1 + q) ^ k = 1 - (1 + q) ^ (k + 1) by
      rw [pow_succ', add_mul, one_mul]; abel) ▸ hc.sub_mem_sqrtJacobson ih hmul

/-- **Pseudo-polar power characterization of $pns$-Drazin invertibility**: for $a \in R$ and
$1 \le n$, $a$ is $pns$-Drazin invertible if and only if there exists an idempotent
$p \in \mathrm{comm}^2(a)$ such that $a p \in \sqrt{J(R)}$ and
$1 - (a + p)^n \in \sqrt{J(R)}$. -/
theorem isPnsDrazinInvertible_iff_exists_pseudoPolar_pow {n : ℕ} {a : R} (hn : 1 ≤ n) :
    IsPnsDrazinInvertible n a ↔
      ∃ p : R, IsIdempotentElem p ∧ p ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        a * p ∈ Ring.sqrtJacobson R ∧ 1 - (a + p) ^ n ∈ Ring.sqrtJacobson R := by
  refine ⟨fun ha ↦ ?_, fun ⟨p, hp, hp_bic, hap, hu_pow⟩ ↦ ?_⟩
  · let e : R := pnsSpectralIdem n a
    let p : R := 1 - e
    have he : IsIdempotentElem e := isIdempotentElem_pnsSpectralIdem n a
    have hp : IsIdempotentElem p := he.one_sub
    have hp_bic : p ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
      sub_mem_bicommutant Set.one_mem_centralizer (mem_bicommutant_pnsSpectralIdem n a)
    obtain ⟨_, hap, h1an_e⟩ :=
      (isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff he hn).mp ⟨ha, rfl⟩
    have hae : Commute a e := commute_pnsSpectralIdem n a
    have hap_c : Commute a p := Ring.commute_of_mem_bicommutant hp_bic
    have hpow_ue : (a + p) ^ n * e = a ^ n * e := by
      have h1p : 1 - p = e := sub_sub_cancel 1 e
      exact h1p ▸ add_pow_mul_one_sub_idem hp hap_c hn
    have ht_e : (1 - (a + p) ^ n) * e ∈ Ring.sqrtJacobson R :=
      (show (1 - a ^ n) * e = (1 - (a + p) ^ n) * e by
        rw [sub_mul, one_mul, ← hpow_ue, sub_mul, one_mul]) ▸ h1an_e
    have hc_upp : Commute (a + p) p := hap_c.add_left (Commute.refl p)
    have hc_1app : Commute (1 + a * p) p :=
      (Commute.one_left p).add_left (hap_c.mul_left (Commute.refl p))
    have hpow_up : (a + p) ^ n * p = (1 + a * p) ^ n * p := by
      have hup : (a + p) * p = (1 + a * p) * p := by
        rw [add_mul, add_mul, one_mul, mul_assoc, hp.eq, add_comm]
      calc (a + p) ^ n * p = ((a + p) * p) ^ n := by
            rw [hc_upp.mul_pow, isIdempotentElem_pow_of_one_le hp hn]
        _ = ((1 + a * p) * p) ^ n := by rw [hup]
        _ = (1 + a * p) ^ n * p := by rw [hc_1app.mul_pow, isIdempotentElem_pow_of_one_le hp hn]
    have ht_p : (1 - (a + p) ^ n) * p ∈ Ring.sqrtJacobson R :=
      (show (1 - (1 + a * p) ^ n) * p = (1 - (a + p) ^ n) * p by
        rw [sub_mul, one_mul, ← hpow_up, sub_mul, one_mul]) ▸
        (commute_one_sub_left (hc_1app.pow_left n)).mul_mem_sqrtJacobson_left
          (one_sub_one_add_pow_mem_sqrtJacobson hap n)
    have hc_ep : Commute ((1 - (a + p) ^ n) * e) ((1 - (a + p) ^ n) * p) :=
      commute_mul_idem_mul_one_sub he
        (commute_one_sub_left ((hae.add_left (commute_one_sub_left (Commute.refl e))).pow_left n))
        (commute_one_sub_left (hc_upp.pow_left n))
    exact ⟨p, hp, hp_bic, hap,
      (show (1 - (a + p) ^ n) * e + (1 - (a + p) ^ n) * p = 1 - (a + p) ^ n by
        dsimp only [p]; noncomm_ring) ▸ hc_ep.add_mem_sqrtJacobson ht_e ht_p⟩
  · let e : R := 1 - p
    have he : IsIdempotentElem e := hp.one_sub
    have he_bic : e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
      sub_mem_bicommutant Set.one_mem_centralizer hp_bic
    have hap_c : Commute a p := Ring.commute_of_mem_bicommutant hp_bic
    have hpow_ue : (a + p) ^ n * e = a ^ n * e := add_pow_mul_one_sub_idem hp hap_c hn
    have hc_upe : Commute (a + p) e :=
      (Ring.commute_of_mem_bicommutant he_bic).add_left (commute_one_sub_right (Commute.refl p))
    have h1an_e : (1 - a ^ n) * e ∈ Ring.sqrtJacobson R :=
      (show (1 - (a + p) ^ n) * e = (1 - a ^ n) * e by
        rw [sub_mul, one_mul, hpow_ue, sub_mul, one_mul]) ▸
        (commute_one_sub_left (hc_upe.pow_left n)).mul_mem_sqrtJacobson_left hu_pow
    have ha1e : a * (1 - e) ∈ Ring.sqrtJacobson R := by dsimp only [e]; rwa [sub_sub_cancel]
    exact ((isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff he hn).mpr ⟨he_bic, ha1e, h1an_e⟩).1

end ConnectionToPseudoDrazin

/-! ### Matrix Separation Over Fields -/

section FieldMatrices

/-- Over a field $F$, `Ring.sqrtJacobson (Matrix (Fin k) (Fin k) F)` coincides with the nilpotent
matrices in $M_k(F)$. -/
theorem matrix_sqrtJacobson_eq_nilpotents_field {F : Type*} [Field F] {k : ℕ}
    {A : Matrix (Fin k) (Fin k) F} :
    A ∈ Ring.sqrtJacobson (Matrix (Fin k) (Fin k) F) ↔ IsNilpotent A := by
  refine Ring.sqrtJacobson_eq_nilpotents_of_forall_isNilpotent_jacobson fun M hM ↦ ?_
  rw [PaperLib.Ring.jacobson_matrix_eq_bot_of_divisionRing] at hM
  exact (Ideal.mem_bot.mp hM) ▸ IsNilpotent.zero

/-- Over a field $F$, every square matrix $A \in M_k(F)$ is pseudo Drazin invertible. -/
theorem matrix_isPseudoDrazinInvertible_field {F : Type*} [Field F] {k : ℕ}
    (A : Matrix (Fin k) (Fin k) F) : Ring.IsPseudoDrazinInvertible A := by
  have _ : IsStronglyPiRegular (Matrix (Fin k) (Fin k) F) :=
    CommRing.isStronglyPiRegular_matrix k
  exact Ring.isPseudoPolarRing_iff_forall_isPseudoDrazinInvertible.mp inferInstance A

/-- Over a field $F$ and $1 \le n$, any matrix $A \in M_k(F)$ such that $A - A^{n + 1}$ is not
nilpotent is not $pns$-Drazin invertible. -/
theorem matrix_not_isPnsDrazinInvertible_of_not_isNilpotent_sub_pow {F : Type*} [Field F]
    {k n : ℕ} {A : Matrix (Fin k) (Fin k) F} (hn : 1 ≤ n)
    (hA : ¬ IsNilpotent (A - A ^ (n + 1))) : ¬ IsPnsDrazinInvertible n A := fun ha ↦
  hA (matrix_sqrtJacobson_eq_nilpotents_field.mp
    ((isPnsDrazinInvertible_iff_isPseudoDrazinInvertible_and_sub_pow hn).mp ha).2)

/-- Concrete separation witness on $M_k(\mathbb{Q})$ for $k \ge 1$ and $n \ge 1$: the scalar matrix
$2 I_k$ is pseudo Drazin invertible but not $pns$-Drazin invertible. -/
theorem matrix_exists_isPseudoDrazinInvertible_not_isPnsDrazinInvertible {k n : ℕ} (hk : 1 ≤ k)
    (hn : 1 ≤ n) :
    let A : Matrix (Fin k) (Fin k) ℚ := (2 : ℚ) • 1
    Ring.IsPseudoDrazinInvertible A ∧ ¬ IsPnsDrazinInvertible n A := by
  let A : Matrix (Fin k) (Fin k) ℚ := (2 : ℚ) • 1
  refine ⟨matrix_isPseudoDrazinInvertible_field A,
    matrix_not_isPnsDrazinInvertible_of_not_isNilpotent_sub_pow hn ?_⟩
  rintro ⟨m, hm⟩
  have hA_alg : A = algebraMap ℚ (Matrix (Fin k) (Fin k) ℚ) 2 :=
    (Algebra.algebraMap_eq_smul_one (R := ℚ) (A := Matrix (Fin k) (Fin k) ℚ) 2).symm
  have hpow_alg : (A - A ^ (n + 1)) ^ m =
      algebraMap ℚ (Matrix (Fin k) (Fin k) ℚ) (((2 : ℚ) - 2 ^ (n + 1)) ^ m) := by
    rw [hA_alg, ← map_pow, ← map_sub, ← map_pow]
  rw [hpow_alg, Algebra.algebraMap_eq_smul_one] at hm
  let i₀ : Fin k := ⟨0, hk⟩
  have hentry : (((2 : ℚ) - 2 ^ (n + 1)) ^ m) = 0 := by
    simpa only [Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.zero_apply]
      using congrFun (congrFun hm i₀) i₀
  have hsub0 : (2 : ℚ) - 2 ^ (n + 1) = 0 := eq_zero_of_pow_eq_zero hentry
  have hgt : (2 : ℚ) ^ 1 < (2 : ℚ) ^ (n + 1) := pow_lt_pow_right₀ (by norm_num) (by omega)
  rw [pow_one] at hgt
  exact absurd (sub_eq_zero.mp hsub0) (ne_of_lt hgt)

end FieldMatrices

end Papers.arxiv_2312_02347
