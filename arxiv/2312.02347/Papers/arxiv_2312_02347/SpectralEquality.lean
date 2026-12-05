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

public import PaperLib.RingTheory.GeneralizedInverse.InnerInverse
public import Papers.arxiv_2312_02347.Defs

/-!
# Spectral Idempotent Equality and Mosić's Formula for $pns$-Drazin Inverses

This module formalizes the first half of Section 2 of Jian Cui, Peter Danchev, and Yuedi Zeng's
*Some New Results on Pseudo $n$-Strong Drazin Inverses in Rings* (`arXiv:2312.02347v1`,
*J. Algebra Appl.*, 2025), strictly inside `namespace Papers.arxiv_2312_02347` and proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2312_02347.mem_sqrtJacobson_tfae`: pointwise three-way equivalence
  characterizing $\sqrt{J(R)}$ via a commuting unit multiple $a u$ and power $a^k$ ($k > 1$).
* `Papers.arxiv_2312_02347.isPnsDrazinInvertible_iff_exists_idempotent`,
  `Papers.arxiv_2312_02347.eq_pnsSpectralIdem_of_isIdempotentElem_sub_mem_sqrtJacobson`,
  `Papers.arxiv_2312_02347.isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson`,
  `Papers.arxiv_2312_02347.pnsDrazinInverse_eq_ringInverse_mul_pow_mul`,
  `Papers.arxiv_2312_02347.IsPnsDrazinInvertible.pnsDrazinInverse_eq_ringInverse_mul`: Mosić's
  idempotent characterization of $pns$-Drazin invertibility and explicit inverse formula
  $(1 + a^n - e)^{-1} a^{n - 1} e$.
* `Papers.arxiv_2312_02347.pnsSpectralIdem_eq_tfae`,
  `Papers.arxiv_2312_02347.isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff`,
  `Papers.arxiv_2312_02347.isPnsDrazinInvertible_and_pnsSpectralIdem_eq_one_iff`,
  `Papers.arxiv_2312_02347.isPnsDrazinInvertible_and_pnsSpectralIdem_eq_zero_iff`: seven-way
  `List.TFAE` characterization of equal $pns$-spectral idempotents $a^\Pi = b^\Pi$ and its
  specializations to an idempotent $e$, to $1$, and to $0$.
* `Papers.arxiv_2312_02347.exists_joint_witness_pnsSpectralIdem_eq`: noncommutative matrix witness
  in $M_3(\mathbb{Q})$ exhibiting non-commuting non-idempotent elements with equal nontrivial
  $pns$-spectral idempotent at $n = 2$.

## Source correspondence

* `main.tex` (`arXiv:2312.02347v1`, Section 2, lines 270–485):
  - Lemma (`\label{1-2}`, lines 272–279): parts (1)–(3) are `Commute.mul_mem_sqrtJacobson_left`,
    `Commute.add_mem_sqrtJacobson`, and `Commute.isUnit_add_of_mem_sqrtJacobson`, and the
    pointwise equivalences of part (4) are `Ring.mem_sqrtJacobson_mul_unit_iff` and
    `Ring.mem_sqrtJacobson_pow_iff` from `PaperLib.RingTheory.Jacobson.SqrtJacobson`,
    combined in `mem_sqrtJacobson_tfae`.
  - Lemma (`\label{1-1}`, lines 283–290): `isPnsDrazinInvertible_iff_exists_idempotent`,
    `eq_pnsSpectralIdem_of_isIdempotentElem_sub_mem_sqrtJacobson`,
    `isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson`,
    `pnsDrazinInverse_eq_ringInverse_mul_pow_mul`,
    `IsPnsDrazinInvertible.pnsDrazinInverse_eq_ringInverse_mul`.
  - Theorem (`\label{1234}`, lines 301–318): `pnsSpectralIdem_eq_tfae`.
  - Corollary (`\label{1111}`, lines 442–446):
    `isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff`.
  - Unlabelled Corollary (lines 466–472):
    `isPnsDrazinInvertible_and_pnsSpectralIdem_eq_one_iff`,
    `isPnsDrazinInvertible_and_pnsSpectralIdem_eq_zero_iff`.
-/

public section

namespace Papers.arxiv_2312_02347

/-! ### Radical Calculus and Mosić's Idempotent Formula -/

section MosicFormula
variable {R : Type*} [Ring R]

private lemma one_add_pow_sub_mul_idem {a e : R} {n : ℕ} (he : IsIdempotentElem e) :
    (1 + a ^ n - e) * e = a ^ n * e := by
  rw [sub_mul, add_mul, one_mul, he.eq]; abel

/-- Pointwise three-way characterization of membership in `Ring.sqrtJacobson R`: for any
$a \in R$, commuting unit $u \in U(R) \cap \mathrm{comm}(a)$, and integer $k > 1$,
$a \in \sqrt{J(R)} \iff a u \in \sqrt{J(R)} \iff a^k \in \sqrt{J(R)}$. -/
theorem mem_sqrtJacobson_tfae {a u : R} (hu : IsUnit u) (hcomm : Commute a u) {k : ℕ}
    (hk : 1 < k) :
    List.TFAE
      [a ∈ Ring.sqrtJacobson R,
       a * u ∈ Ring.sqrtJacobson R,
       a ^ k ∈ Ring.sqrtJacobson R] := by
  tfae_have 1 ↔ 2 := Ring.mem_sqrtJacobson_mul_unit_iff hu hcomm
  tfae_have 1 ↔ 3 := Ring.mem_sqrtJacobson_pow_iff (by omega)
  tfae_finish

/-- Whenever $a^n - e \in \sqrt{J(R)}$, the element $1 + a^n - e$ is a two-sided unit in $R$. -/
theorem isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson {n : ℕ} {a e : R}
    (hsub : a ^ n - e ∈ Ring.sqrtJacobson R) : IsUnit (1 + a ^ n - e) :=
  (show 1 + (a ^ n - e) = 1 + a ^ n - e by abel) ▸ Ring.isUnit_one_add_of_mem_sqrtJacobson hsub

/-- When $a \in R$ is $pns$-Drazin invertible, $1 + a^n - a^\Pi$ is a unit in $R$. -/
theorem IsPnsDrazinInvertible.isUnit_one_add_pow_sub_pnsSpectralIdem {n : ℕ} {a : R}
    (ha : IsPnsDrazinInvertible n a) : IsUnit (1 + a ^ n - pnsSpectralIdem n a) :=
  isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson
    (pnsSpectralIdem_def n a ▸
      ha.isPnsDrazinInverseOf_pnsDrazinInverse.pow_sub_mul_mem_sqrtJacobson)

private lemma commute_constructed_witness {n : ℕ} {a e : R} (hn : 1 ≤ n) (he : IsIdempotentElem e)
    (hae : Commute a e) (hsub : a ^ n - e ∈ Ring.sqrtJacobson R) :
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

/-- Explicit construction of the $pns$-Drazin inverse from an idempotent $e \in \mathrm{comm}^2(a)$
with $a^n - e \in \sqrt{J(R)}$ ($1 \le n$). -/
theorem isPnsDrazinInverseOf_ringInverse_mul_pow_mul {n : ℕ} {a e : R} (hn : 1 ≤ n)
    (he : IsIdempotentElem e) (hbic : e ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hsub : a ^ n - e ∈ Ring.sqrtJacobson R) :
    IsPnsDrazinInverseOf n a (Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e) := by
  have hu : IsUnit (1 + a ^ n - e) := isUnit_one_add_pow_sub_of_sub_mem_sqrtJacobson hsub
  have hu_bic : 1 + a ^ n - e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) :=
    sub_mem_bicommutant (Set.add_mem_centralizer Set.one_mem_centralizer (pow_mem_bicommutant a n))
      hbic
  have hy_bic : Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e ∈
      Set.centralizer (Set.centralizer ({a} : Set R)) :=
    Set.mul_mem_centralizer
      (Set.mul_mem_centralizer (Ring.mem_bicommutant_ringInverse hu hu_bic)
        (pow_mem_bicommutant a (n - 1))) hbic
  obtain ⟨_, hay_eq, hyay⟩ :=
    commute_constructed_witness hn he (Ring.commute_of_mem_bicommutant hbic) hsub
  exact isPnsDrazinInverseOf_iff.mpr ⟨hy_bic, hyay, hay_eq.symm ▸ hsub⟩

/-- **Mosić's idempotent characterization**: for $1 \le n$, an element $a \in R$ is $pns$-Drazin
invertible if and only if there exists an idempotent $e \in \mathrm{comm}^2(a)$ such that
$a^n - e \in \sqrt{J(R)}$. -/
theorem isPnsDrazinInvertible_iff_exists_idempotent {n : ℕ} {a : R} (hn : 1 ≤ n) :
    IsPnsDrazinInvertible n a ↔
      ∃ e : R, IsIdempotentElem e ∧ e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        a ^ n - e ∈ Ring.sqrtJacobson R :=
  ⟨fun ha ↦ ⟨pnsSpectralIdem n a, isIdempotentElem_pnsSpectralIdem n a,
      mem_bicommutant_pnsSpectralIdem n a,
      pnsSpectralIdem_def n a ▸
        ha.isPnsDrazinInverseOf_pnsDrazinInverse.pow_sub_mul_mem_sqrtJacobson⟩,
    fun ⟨_, he, hbic, hsub⟩ ↦
      isPnsDrazinInvertible_iff.mpr
        ⟨_, isPnsDrazinInverseOf_ringInverse_mul_pow_mul hn he hbic hsub⟩⟩

/-- For $1 \le n$, any idempotent $e \in \mathrm{comm}^2(a)$ satisfying $a^n - e \in \sqrt{J(R)}$
equals the $pns$-spectral idempotent `pnsSpectralIdem n a`. -/
theorem eq_pnsSpectralIdem_of_isIdempotentElem_sub_mem_sqrtJacobson {n : ℕ} {a e : R} (hn : 1 ≤ n)
    (he : IsIdempotentElem e) (hbic : e ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hsub : a ^ n - e ∈ Ring.sqrtJacobson R) : e = pnsSpectralIdem n a := by
  have hx := isPnsDrazinInverseOf_ringInverse_mul_pow_mul hn he hbic hsub
  obtain ⟨_, hay_eq, _⟩ :=
    commute_constructed_witness hn he (Ring.commute_of_mem_bicommutant hbic) hsub
  rw [pnsSpectralIdem_eq_mul_of_isPnsDrazinInverseOf hx, hay_eq]

/-- Explicit formula for `pnsDrazinInverse n a` in terms of an idempotent $e \in \mathrm{comm}^2(a)$
satisfying $a^n - e \in \sqrt{J(R)}$ ($1 \le n$). -/
theorem pnsDrazinInverse_eq_ringInverse_mul_pow_mul {n : ℕ} {a e : R} (hn : 1 ≤ n)
    (he : IsIdempotentElem e) (hbic : e ∈ Set.centralizer (Set.centralizer ({a} : Set R)))
    (hsub : a ^ n - e ∈ Ring.sqrtJacobson R) :
    pnsDrazinInverse n a = Ring.inverse (1 + a ^ n - e) * a ^ (n - 1) * e :=
  (isPnsDrazinInverseOf_ringInverse_mul_pow_mul hn he hbic hsub).eq_pnsDrazinInverse.symm

/-- Explicit formula $a^{\textcircled{D}} = (1 + a^n - a^\Pi)^{-1} a^{n - 1} a^\Pi$ for a
$pns$-Drazin invertible element $a \in R$ ($1 \le n$). -/
theorem IsPnsDrazinInvertible.pnsDrazinInverse_eq_ringInverse_mul {n : ℕ} {a : R}
    (ha : IsPnsDrazinInvertible n a) (hn : 1 ≤ n) :
    pnsDrazinInverse n a =
      Ring.inverse (1 + a ^ n - pnsSpectralIdem n a) * a ^ (n - 1) * pnsSpectralIdem n a :=
  pnsDrazinInverse_eq_ringInverse_mul_pow_mul hn (isIdempotentElem_pnsSpectralIdem n a)
    (mem_bicommutant_pnsSpectralIdem n a)
    (pnsSpectralIdem_def n a ▸
      ha.isPnsDrazinInverseOf_pnsDrazinInverse.pow_sub_mul_mem_sqrtJacobson)

end MosicFormula

/-! ### Equal $pns$-Spectral Idempotents (Seven-Way Equivalence and Corollaries) -/

section EqualSpectralIdempotents
variable {R : Type*} [Ring R]

private lemma eq_of_commute_idempotent_isUnit_one_sub_sq {e f : R} (he : IsIdempotentElem e)
    (hf : IsIdempotentElem f) (hcomm : Commute e f) (hu : IsUnit (1 - (e - f) ^ 2)) : e = f := by
  have hefe : e * f * e = e * f := by rw [mul_assoc, ← hcomm.eq, ← mul_assoc, he.eq]
  have h0 : (1 - (e - f) ^ 2) * (e - f) = 0 := by
    calc (1 - (e - f) ^ 2) * (e - f)
      _ = (e - f) - (e * e - (e * f + f * e) + f * f) * (e - f) := by noncomm_ring
      _ = (e - f) - (e - 2 * (e * f) + f) * (e - f) := by rw [he.eq, hf.eq, ← hcomm.eq, two_mul]
      _ = (e - f) - (e * e - e * f - 2 * (e * f * e) + 2 * (e * (f * f)) + f * e - f * f) := by
          noncomm_ring
      _ = 0 := by rw [he.eq, hf.eq, hefe, ← hcomm.eq]; abel
  exact sub_eq_zero.mp (by rw [← Ring.inverse_mul_cancel_left _ (e - f) hu, h0, mul_zero])

private lemma unit_modification_of_pnsSpectralIdem_eq {n : ℕ} {a b : R}
    (heq : pnsSpectralIdem n a = pnsSpectralIdem n b) :
    IsUnit (1 - pnsSpectralIdem n a * (1 - pnsDrazinInverse n a * b)) ∧
      pnsDrazinInverse n b =
        Ring.inverse (1 - pnsSpectralIdem n a * (1 - pnsDrazinInverse n a * b)) *
          pnsDrazinInverse n a := by
  let ea := pnsSpectralIdem n a; let eb := pnsSpectralIdem n b
  let xa := pnsDrazinInverse n a; let xb := pnsDrazinInverse n b
  have hea : IsIdempotentElem ea := isIdempotentElem_pnsSpectralIdem n a
  have h1ea_xa : (1 - ea) * xa = 0 := by
    dsimp only [ea, xa]; rw [sub_mul, one_mul, pnsSpectralIdem_mul_pnsDrazinInverse, sub_self]
  have hxa_1ea : xa * (1 - ea) = 0 := by
    dsimp only [ea, xa]; rw [mul_sub, mul_one, pnsDrazinInverse_mul_pnsSpectralIdem, sub_self]
  have h1eb_xb : (1 - eb) * xb = 0 := by
    dsimp only [eb, xb]; rw [sub_mul, one_mul, pnsSpectralIdem_mul_pnsDrazinInverse, sub_self]
  have hxb_1eb : xb * (1 - eb) = 0 := by
    dsimp only [eb, xb]; rw [mul_sub, mul_one, pnsDrazinInverse_mul_pnsSpectralIdem, sub_self]
  let u : R := 1 - ea * (1 - xa * b)
  let v : R := (1 - ea) + xb * a
  have hu_simp : u = (1 - ea) + xa * b := by
    dsimp only [u, ea, xa]
    rw [mul_sub, mul_one, ← mul_assoc, pnsSpectralIdem_mul_pnsDrazinInverse]; abel
  have huv : u * v = 1 := by
    dsimp only [v]; rw [hu_simp, add_mul, mul_add, mul_add, hea.one_sub.eq]
    have t1 : (1 - ea) * (xb * a) = 0 := by
      dsimp only [ea]; rw [heq, ← mul_assoc]; exact (congrArg (· * a) h1eb_xb).trans (zero_mul a)
    have t2 : xa * b * (1 - ea) = 0 := by
      dsimp only [ea]
      rw [heq, mul_assoc xa b, ((Commute.one_right b).sub_right (commute_pnsSpectralIdem n b)).eq,
        ← mul_assoc, ← heq]
      exact (congrArg (· * b) hxa_1ea).trans (zero_mul b)
    have t3 : xa * b * (xb * a) = ea := by
      dsimp only [ea, xa, xb]
      rw [mul_assoc (pnsDrazinInverse n a) b, ← mul_assoc b, ← pnsSpectralIdem_def n b, ← heq,
        ← mul_assoc (pnsDrazinInverse n a), pnsDrazinInverse_mul_pnsSpectralIdem,
        (commute_pnsDrazinInverse n a).symm.eq, ← pnsSpectralIdem_def]
    rw [t1, t2, t3]; abel
  have hvu : v * u = 1 := by
    dsimp only [v]; rw [hu_simp, add_mul, mul_add, mul_add, hea.one_sub.eq]
    have t1 : (1 - ea) * (xa * b) = 0 := by rw [← mul_assoc, h1ea_xa, zero_mul]
    have t2 : xb * a * (1 - ea) = 0 := by
      dsimp only [ea]
      rw [mul_assoc xb a, ((Commute.one_right a).sub_right (commute_pnsSpectralIdem n a)).eq,
        ← mul_assoc, heq]
      exact (congrArg (· * a) hxb_1eb).trans (zero_mul a)
    have t3 : xb * a * (xa * b) = ea := by
      dsimp only [ea, xa, xb]
      rw [mul_assoc (pnsDrazinInverse n b) a, ← mul_assoc a, ← pnsSpectralIdem_def n a, heq,
        ← mul_assoc (pnsDrazinInverse n b), pnsDrazinInverse_mul_pnsSpectralIdem,
        (commute_pnsDrazinInverse n b).symm.eq, ← pnsSpectralIdem_def]
    rw [t1, t2, t3]; abel
  have hu_unit : IsUnit u := ⟨⟨u, v, huv, hvu⟩, rfl⟩
  have huxb : u * xb = xa := by
    rw [hu_simp, add_mul]
    have h0 : (1 - ea) * xb = 0 := by dsimp only [ea]; rw [heq]; exact h1eb_xb
    rw [h0, zero_add]
    dsimp only [xa, xb]
    rw [mul_assoc, ← pnsSpectralIdem_def n b, ← heq, pnsDrazinInverse_mul_pnsSpectralIdem]
  exact ⟨hu_unit, by
    change xb = Ring.inverse u * xa; rw [← huxb, Ring.inverse_mul_cancel_left _ _ hu_unit]⟩

/-- Seven-way characterization of when $b \in R$ is $pns$-Drazin invertible with the same
$pns$-spectral idempotent $a^\Pi = b^\Pi$ as a $pns$-Drazin invertible element $a \in R$
($1 \le n$). -/
theorem pnsSpectralIdem_eq_tfae {n : ℕ} {a : R} (ha : IsPnsDrazinInvertible n a) (b : R)
    (hn : 1 ≤ n) :
    List.TFAE
      [IsPnsDrazinInvertible n b ∧ pnsSpectralIdem n a = pnsSpectralIdem n b,
       pnsSpectralIdem n a ∈ Set.centralizer (Set.centralizer ({b} : Set R)) ∧
         b ^ n - pnsSpectralIdem n a ∈ Ring.sqrtJacobson R,
       pnsSpectralIdem n a ∈ Set.centralizer (Set.centralizer ({b} : Set R)) ∧
         b * (1 - pnsSpectralIdem n a) ∈ Ring.sqrtJacobson R ∧
         (1 - b ^ n) * pnsSpectralIdem n a ∈ Ring.sqrtJacobson R,
       IsPnsDrazinInvertible n b ∧
         IsUnit (1 - pnsSpectralIdem n a * (1 - pnsDrazinInverse n a * b)) ∧
         pnsDrazinInverse n b =
           Ring.inverse (1 - pnsSpectralIdem n a * (1 - pnsDrazinInverse n a * b)) *
             pnsDrazinInverse n a,
       IsPnsDrazinInvertible n b ∧
         pnsDrazinInverse n b - pnsDrazinInverse n a =
           pnsDrazinInverse n a * (a - b) * pnsDrazinInverse n b,
       IsPnsDrazinInvertible n b ∧ Commute (pnsSpectralIdem n a) (pnsSpectralIdem n b) ∧
         IsUnit (1 - (pnsSpectralIdem n a - pnsSpectralIdem n b) ^ 2),
       IsPnsDrazinInvertible n b ∧
         Submodule.span Rᵐᵒᵖ ({pnsDrazinInverse n b} : Set R) ≤
           Submodule.span Rᵐᵒᵖ ({pnsDrazinInverse n a} : Set R) ∧
         Ring.elemRightAnnihilator (pnsDrazinInverse n b) ≤
           Ring.elemRightAnnihilator (pnsDrazinInverse n a)] := by
  let ea := pnsSpectralIdem n a
  let xa := pnsDrazinInverse n a
  have hea : IsIdempotentElem ea := by
    rw [show ea = a * pnsDrazinInverse n a from pnsSpectralIdem_def n a]
    exact isIdempotentElem_mul_of_mul_self ha.isPnsDrazinInverseOf_pnsDrazinInverse.mul_self
  have h1ea_xa : (1 - ea) * xa = 0 := by
    dsimp only [ea, xa]; rw [sub_mul, one_mul, pnsSpectralIdem_mul_pnsDrazinInverse, sub_self]
  tfae_have 1 ↔ 2 := by
    refine ⟨fun ⟨hb, heq⟩ ↦ ?_, fun ⟨hbic, hsub⟩ ↦ ?_⟩
    · rw [heq]
      exact ⟨mem_bicommutant_pnsSpectralIdem n b,
        pnsSpectralIdem_def n b ▸
          hb.isPnsDrazinInverseOf_pnsDrazinInverse.pow_sub_mul_mem_sqrtJacobson⟩
    · exact ⟨(isPnsDrazinInvertible_iff_exists_idempotent hn).mpr ⟨ea, hea, hbic, hsub⟩,
        eq_pnsSpectralIdem_of_isIdempotentElem_sub_mem_sqrtJacobson hn hea hbic hsub⟩
  tfae_have 2 ↔ 3 := by
    refine and_congr_right fun hbic ↦ ?_
    have hbe : Commute b ea := Ring.commute_of_mem_bicommutant hbic
    have hb1e : Commute b (1 - ea) := (Commute.one_right b).sub_right hbe
    refine ⟨fun hsub ↦ ⟨?_, ?_⟩, fun ⟨h1, h2⟩ ↦ ?_⟩
    · have hc : Commute (b ^ n - ea) (1 - ea) :=
        (hb1e.pow_left n).sub_left ((Commute.one_right ea).sub_right (Commute.refl ea))
      have hpow : (b * (1 - ea)) ^ n = (b ^ n - ea) * (1 - ea) := by
        rw [hb1e.mul_pow, isIdempotentElem_pow_of_one_le hea.one_sub hn, sub_mul,
          hea.mul_one_sub_self, sub_zero]
      exact (Ring.mem_sqrtJacobson_pow_iff hn).mpr (hpow ▸ hc.mul_mem_sqrtJacobson_left hsub)
    · have hc : Commute (b ^ n - ea) ea := (hbe.pow_left n).sub_left (Commute.refl ea)
      have heq : -((b ^ n - ea) * ea) = (1 - b ^ n) * ea := by rw [sub_mul, hea.eq]; noncomm_ring
      exact heq ▸ Ring.neg_mem_sqrtJacobson_iff.mpr (hc.mul_mem_sqrtJacobson_left hsub)
    · have hp1 : b ^ n * (1 - ea) ∈ Ring.sqrtJacobson R := by
        have hpow : (b * (1 - ea)) ^ n = b ^ n * (1 - ea) := by
          rw [hb1e.mul_pow, isIdempotentElem_pow_of_one_le hea.one_sub hn]
        exact hpow ▸ (Ring.mem_sqrtJacobson_pow_iff hn).mp h1
      have hp2 : (b ^ n - 1) * ea ∈ Ring.sqrtJacobson R :=
        (show -((1 - b ^ n) * ea) = (b ^ n - 1) * ea by noncomm_ring) ▸
          Ring.neg_mem_sqrtJacobson_iff.mpr h2
      have hc12 : Commute ((b ^ n - 1) * ea) (b ^ n * (1 - ea)) :=
        commute_mul_idem_mul_one_sub hea
          ((hbe.pow_left n).sub_left (Commute.one_left ea)) (hb1e.pow_left n)
      exact (show (b ^ n - 1) * ea + b ^ n * (1 - ea) = b ^ n - ea by noncomm_ring) ▸
        hc12.add_mem_sqrtJacobson hp2 hp1
  tfae_have 1 → 4 := fun ⟨hb, heq⟩ ↦
    ⟨hb, (unit_modification_of_pnsSpectralIdem_eq heq).1,
      (unit_modification_of_pnsSpectralIdem_eq heq).2⟩
  tfae_have 4 → 5 := by
    rintro ⟨hb, hu, hxb⟩
    have huxb : (1 - pnsSpectralIdem n a * (1 - pnsDrazinInverse n a * b)) *
        pnsDrazinInverse n b = pnsDrazinInverse n a := by
      rw [hxb, ← mul_assoc, Ring.mul_inverse_cancel _ hu, one_mul]
    refine ⟨hb, ?_⟩
    calc pnsDrazinInverse n b - pnsDrazinInverse n a
      _ = pnsDrazinInverse n b -
            (1 - pnsSpectralIdem n a * (1 - pnsDrazinInverse n a * b)) *
              pnsDrazinInverse n b := by rw [huxb]
      _ = (pnsSpectralIdem n a - (pnsSpectralIdem n a * pnsDrazinInverse n a) * b) *
            pnsDrazinInverse n b := by noncomm_ring
      _ = pnsDrazinInverse n a * (a - b) * pnsDrazinInverse n b := by
          rw [pnsSpectralIdem_mul_pnsDrazinInverse, pnsSpectralIdem_def n a,
            (commute_pnsDrazinInverse n a).eq, mul_sub]
  tfae_have 5 → 1 := by
    rintro ⟨hb, hdiff⟩
    let eb := pnsSpectralIdem n b; let xb := pnsDrazinInverse n b
    have hxb_eq : xb = xa * (1 + (a - b) * xb) := by
      dsimp only [xa, xb]; rw [mul_add, mul_one, ← mul_assoc, ← hdiff, add_sub_cancel]
    have hxa_eq : xa = (1 - xa * (a - b)) * xb := by
      dsimp only [xa, xb]; rw [sub_mul, one_mul, ← hdiff, sub_sub_cancel]
    have h1 : (1 - ea) * eb = 0 := by
      calc (1 - ea) * eb = (1 - ea) * (xb * b) := by
            dsimp only [eb, xb]; rw [pnsSpectralIdem_def n b, (commute_pnsDrazinInverse n b).eq]
        _ = ((1 - ea) * xa) * ((1 + (a - b) * xb) * b) := by
            conv_lhs => rw [hxb_eq]
            simp only [mul_assoc]
        _ = 0 := by rw [h1ea_xa, zero_mul]
    have h2 : ea * (1 - eb) = 0 := by
      have hxb_1eb : xb * (1 - eb) = 0 := by
        dsimp only [eb, xb]; rw [mul_sub, mul_one, pnsDrazinInverse_mul_pnsSpectralIdem, sub_self]
      calc ea * (1 - eb) = a * (xa * (1 - eb)) := by
            dsimp only [ea, xa]; rw [pnsSpectralIdem_def, mul_assoc]
        _ = a * ((1 - xa * (a - b)) * (xb * (1 - eb))) := by
            conv_lhs => rw [hxa_eq]
            rw [mul_assoc (1 - xa * (a - b))]
        _ = 0 := by rw [hxb_1eb, mul_zero, mul_zero]
    have heb_eq : eb = ea * eb := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h1)
    have hea_eq : ea = ea * eb := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h2)
    exact ⟨hb, hea_eq.trans heb_eq.symm⟩
  tfae_have 1 → 6 := fun ⟨hb, heq⟩ ↦
    ⟨hb, heq ▸ Commute.refl _,
      by rw [heq, sub_self, zero_pow (by omega), sub_zero]; exact isUnit_one⟩
  tfae_have 6 → 1 := fun ⟨hb, hcomm, hu⟩ ↦
    ⟨hb, eq_of_commute_idempotent_isUnit_one_sub_sq hea (isIdempotentElem_pnsSpectralIdem n b)
      hcomm hu⟩
  tfae_have 1 → 7 := by
    rintro ⟨hb, heq⟩
    refine ⟨hb, span_singleton_right_le_iff.mpr ⟨a * pnsDrazinInverse n b, ?_⟩, fun r hr ↦ ?_⟩
    · calc pnsDrazinInverse n b
        _ = pnsSpectralIdem n b * pnsDrazinInverse n b :=
            (pnsSpectralIdem_mul_pnsDrazinInverse n b).symm
        _ = pnsDrazinInverse n a * (a * pnsDrazinInverse n b) := by
            rw [← heq, pnsSpectralIdem_def n a, (commute_pnsDrazinInverse n a).eq, mul_assoc]
    · rw [Ring.mem_rightAnnihilator_iff] at hr ⊢
      calc pnsDrazinInverse n a * r
        _ = (pnsDrazinInverse n a * pnsSpectralIdem n a) * r := by
            rw [pnsDrazinInverse_mul_pnsSpectralIdem]
        _ = (pnsDrazinInverse n a * b) * (pnsDrazinInverse n b * r) := by
            rw [heq, pnsSpectralIdem_def n b]; simp only [mul_assoc]
        _ = 0 := by rw [hr, mul_zero]
  tfae_have 7 → 1 := by
    rintro ⟨hb, hspan, hann⟩
    let eb := pnsSpectralIdem n b; let xb := pnsDrazinInverse n b
    obtain ⟨r, hxb_eq⟩ := span_singleton_right_le_iff.mp hspan
    have h1 : (1 - ea) * eb = 0 := by
      calc (1 - ea) * eb = (1 - ea) * (xb * b) := by
            dsimp only [eb, xb]; rw [pnsSpectralIdem_def n b, (commute_pnsDrazinInverse n b).eq]
        _ = ((1 - ea) * xa) * (r * b) := by dsimp only [xa, xb]; rw [hxb_eq]; simp only [mul_assoc]
        _ = 0 := by rw [h1ea_xa, zero_mul]
    have hmem : 1 - eb ∈ Ring.elemRightAnnihilator xb := by
      dsimp only [eb, xb]
      rw [Ring.mem_rightAnnihilator_iff, mul_sub, mul_one, pnsDrazinInverse_mul_pnsSpectralIdem,
        sub_self]
    have hxa_1eb : xa * (1 - eb) = 0 := Ring.mem_rightAnnihilator_iff.mp (hann hmem)
    have h2 : ea * (1 - eb) = 0 := by
      dsimp only [ea]; rw [pnsSpectralIdem_def n a, mul_assoc]
      exact (congrArg (a * ·) hxa_1eb).trans (mul_zero a)
    have heb_eq : eb = ea * eb := sub_eq_zero.mp (by simpa only [sub_mul, one_mul] using h1)
    have hea_eq : ea = ea * eb := sub_eq_zero.mp (by simpa only [mul_sub, mul_one] using h2)
    exact ⟨hb, hea_eq.trans heb_eq.symm⟩
  tfae_finish

/-- For an idempotent $e \in R$ and $1 \le n$, $a \in R$ is $pns$-Drazin invertible with
$a^\Pi = e$ if and only if $e \in \mathrm{comm}^2(a)$, $a (1 - e) \in \sqrt{J(R)}$, and
$(1 - a^n) e \in \sqrt{J(R)}$. -/
theorem isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff {n : ℕ} {a e : R}
    (he : IsIdempotentElem e) (hn : 1 ≤ n) :
    (IsPnsDrazinInvertible n a ∧ pnsSpectralIdem n a = e) ↔
      (e ∈ Set.centralizer (Set.centralizer ({a} : Set R)) ∧
        a * (1 - e) ∈ Ring.sqrtJacobson R ∧ (1 - a ^ n) * e ∈ Ring.sqrtJacobson R) := by
  have htfae := (pnsSpectralIdem_eq_tfae (isPnsDrazinInvertible_of_isIdempotentElem he hn) a hn).out
    1 3
  rw [pnsSpectralIdem_of_isIdempotentElem he hn] at htfae
  exact (and_congr_right fun _ ↦ eq_comm).trans htfae

/-- For $1 \le n$, $a \in R$ is $pns$-Drazin invertible with $a^\Pi = 1$ if and only if
$a^n - 1 \in \sqrt{J(R)}$. -/
theorem isPnsDrazinInvertible_and_pnsSpectralIdem_eq_one_iff {n : ℕ} {a : R} (hn : 1 ≤ n) :
    (IsPnsDrazinInvertible n a ∧ pnsSpectralIdem n a = 1) ↔ a ^ n - 1 ∈ Ring.sqrtJacobson R := by
  rw [isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff IsIdempotentElem.one hn]
  refine ⟨fun ⟨_, _, h⟩ ↦ ?_, fun h ↦ ⟨Set.one_mem_centralizer, ?_, ?_⟩⟩
  · exact (show -((1 - a ^ n) * 1) = a ^ n - 1 by noncomm_ring) ▸
      Ring.neg_mem_sqrtJacobson_iff.mpr h
  · rw [sub_self, mul_zero]; exact Ring.zero_mem_sqrtJacobson
  · rw [mul_one, ← neg_sub]; exact Ring.neg_mem_sqrtJacobson_iff.mpr h

/-- For $1 \le n$, $a \in R$ is $pns$-Drazin invertible with $a^\Pi = 0$ if and only if
$a \in \sqrt{J(R)}$. -/
theorem isPnsDrazinInvertible_and_pnsSpectralIdem_eq_zero_iff {n : ℕ} {a : R} (hn : 1 ≤ n) :
    (IsPnsDrazinInvertible n a ∧ pnsSpectralIdem n a = 0) ↔ a ∈ Ring.sqrtJacobson R := by
  rw [isPnsDrazinInvertible_and_pnsSpectralIdem_eq_iff IsIdempotentElem.zero hn]
  refine ⟨fun ⟨_, h, _⟩ ↦ by simpa only [sub_zero, mul_one] using h,
    fun ha ↦ ⟨Set.zero_mem_centralizer, by simpa only [sub_zero, mul_one] using ha,
      by rw [mul_zero]; exact Ring.zero_mem_sqrtJacobson⟩⟩

end EqualSpectralIdempotents

/-! ### Non-Vacuity Witness in $M_3(\mathbb{Q})$ -/

section NonVacuityWitness

/-- Joint non-vacuity witness for `pnsSpectralIdem_eq_tfae`: in the noncommutative matrix ring
$M_3(\mathbb{Q})$ at $n = 2$, the non-commuting, non-idempotent matrices
$A = E_{11} + E_{22} + E_{12}$ and $B = -E_{11} - E_{22} + 2 E_{21}$ are both $pns$-Drazin
invertible with equal nontrivial spectral idempotent $A^\Pi = B^\Pi = E_{11} + E_{22}$. -/
theorem exists_joint_witness_pnsSpectralIdem_eq :
    ∃ A B : Matrix (Fin 3) (Fin 3) ℚ,
      A * B ≠ B * A ∧ A ≠ B ∧ pnsSpectralIdem 2 A ≠ 0 ∧ pnsSpectralIdem 2 A ≠ 1 ∧
      IsPnsDrazinInvertible 2 A ∧ IsPnsDrazinInvertible 2 B ∧
      pnsSpectralIdem 2 A = pnsSpectralIdem 2 B := by
  let A : Matrix (Fin 3) (Fin 3) ℚ := !![1, 1, 0; 0, 1, 0; 0, 0, 0]
  let B : Matrix (Fin 3) (Fin 3) ℚ := !![-1, 0, 0; 2, -1, 0; 0, 0, 0]
  let E : Matrix (Fin 3) (Fin 3) ℚ := !![1, 0, 0; 0, 1, 0; 0, 0, 0]
  have hE_idem : IsIdempotentElem E := by
    rw [IsIdempotentElem]; ext i j; fin_cases i <;> fin_cases j <;>
      simp [E, Matrix.mul_apply, Fin.sum_univ_three]
  have hEA : (2 : ℚ) • A - A ^ 2 = E := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, E] <;> norm_num
  have hEB : (-2 : ℚ) • B - B ^ 2 = E := by
    rw [sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, E] <;> norm_num
  have hE_bicA : E ∈ Set.centralizer (Set.centralizer ({A} : Set (Matrix (Fin 3) (Fin 3) ℚ))) := by
    intro C hC
    have hCA : A * C = C * A := hC A (Set.mem_singleton A)
    have hCA2 : A ^ 2 * C = C * A ^ 2 := by rw [sq, mul_assoc, hCA, ← mul_assoc, hCA, mul_assoc]
    rw [← hEA, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hCA, hCA2]
  have hE_bicB : E ∈ Set.centralizer (Set.centralizer ({B} : Set (Matrix (Fin 3) (Fin 3) ℚ))) := by
    intro C hC
    have hCB : B * C = C * B := hC B (Set.mem_singleton B)
    have hCB2 : B ^ 2 * C = C * B ^ 2 := by rw [sq, mul_assoc, hCB, ← mul_assoc, hCB, mul_assoc]
    rw [← hEB, sub_mul, mul_sub, Matrix.smul_mul, Matrix.mul_smul, hCB, hCB2]
  have hA_sub : A ^ 2 - E ∈ Ring.sqrtJacobson (Matrix (Fin 3) (Fin 3) ℚ) := by
    refine IsNilpotent.mem_sqrtJacobson ⟨2, ?_⟩
    rw [sq, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [A, E]
  have hB_sub : B ^ 2 - E ∈ Ring.sqrtJacobson (Matrix (Fin 3) (Fin 3) ℚ) := by
    refine IsNilpotent.mem_sqrtJacobson ⟨2, ?_⟩
    rw [sq, sq]; ext i j; fin_cases i <;> fin_cases j <;> simp [B, E]
  have hA_inv : IsPnsDrazinInvertible 2 A :=
    (isPnsDrazinInvertible_iff_exists_idempotent (by decide : 1 ≤ 2)).mpr
      ⟨E, hE_idem, hE_bicA, hA_sub⟩
  have hB_inv : IsPnsDrazinInvertible 2 B :=
    (isPnsDrazinInvertible_iff_exists_idempotent (by decide : 1 ≤ 2)).mpr
      ⟨E, hE_idem, hE_bicB, hB_sub⟩
  have hpiA : pnsSpectralIdem 2 A = E :=
    (eq_pnsSpectralIdem_of_isIdempotentElem_sub_mem_sqrtJacobson (by decide : 1 ≤ 2) hE_idem
      hE_bicA hA_sub).symm
  have hpiB : pnsSpectralIdem 2 B = E :=
    (eq_pnsSpectralIdem_of_isIdempotentElem_sub_mem_sqrtJacobson (by decide : 1 ≤ 2) hE_idem
      hE_bicB hB_sub).symm
  refine ⟨A, B, ?_, ?_, ?_, ?_, hA_inv, hB_inv, hpiA.trans hpiB.symm⟩
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B, Matrix.mul_apply, Fin.sum_univ_three] at h00
  · intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [A, B] at h00
    norm_num at h00
  · rw [hpiA]; intro h
    have h00 := congrFun (congrFun h 0) 0
    simp [E] at h00
  · rw [hpiA]; intro h
    have h22 := congrFun (congrFun h 2) 2
    simp [E] at h22

end NonVacuityWitness

end Papers.arxiv_2312_02347
