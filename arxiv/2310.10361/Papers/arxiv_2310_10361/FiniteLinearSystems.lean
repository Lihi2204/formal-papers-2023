module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Dragos Ghioca, Zinovy
   Reichstein, "Linear system of hypersurfaces passing through a Galois orbit",
   arXiv:2310.10361v3, https://arxiv.org/abs/2310.10361v3, DOI:
   https://doi.org/10.1007/s40993-024-00573-y. Original paper copyright (c) 2024 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.AlgebraicGeometry.LinearSystem.Basic
public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.LinearAlgebra.Projectivization.Subspace

import PaperLib.FieldTheory.Finite.SubfieldLattice
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Papers.arxiv_2310_10361.MainTheorem
import TauCeti.FieldTheory.Finite.SepClosedSubfield
import TauCeti.RingTheory.MvPolynomial.Finrank

/-!
# Maximal Dimensions of Reducible and Irreducible Linear Systems (`arXiv:2310.10361`, §7)

Formalization of Section 7 (`\label{sect:irreducible-linear-systems}`) and `\label{thm:irreducible}`
of Shamil Asgarli, Dragos Ghioca, and Zinovy Reichstein, *Linear system of hypersurfaces passing
through a Galois orbit* (`arXiv:2310.10361`, `hypersurfaces-v8.tex`,
lines 107–125 and 754–782).

Let $d \ge 2$, $n \ge 1$, $m = \binom{n + d}{n}$, and $r = \binom{n + d - 1}{n}$. Representing an
$F$-linear system of degree-$d$ hypersurfaces in $\mathbb{P}^n$ of projective dimension $t$ as a
projective subspace
`L : Projectivization.Subspace F (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) F d)` whose
underlying vector space has `Module.finrank F L.submodule = t + 1`:

1. **Part (a) (`thm_irreducible_a`)**: over any field $F$ (in particular any finite field), the
   fixed-hyperplane system $\mathcal{L}_{\mathrm{red}} = \{X_0 G = 0\}$ has projective dimension
   $r - 1$ (`Module.finrank F L.submodule = r`) and every $F$-member is reducible over $F$.
2. **Part (c) (`thm_irreducible_c`)**: over any finite field $F$ with $|F| > 2$, applying
   `\label{thm:main}` at degree $d - 1$ to the degree-$r$ extension of $F$ inside
   `AlgebraicClosure F` produces a point $P \in \mathbb{P}^n(\mathbb{F}_{q^r})$ avoiding all
   nonzero forms of degree $\le d - 1$; choosing an $(m - r)$-dimensional subspace of its vanishing
   system $V_S$ yields an $(m - 1 - r)$-dimensional linear system $\mathcal{L}_{\mathrm{irr}}$
   whose every $F$-member is irreducible over $F$.
3. **Parts (b) and (d) (`thm_irreducible_b`, `thm_irreducible_d`)**: intersecting an arbitrary
   linear system $\mathcal{L}$ in $\mathbb{P}^{m - 1}$ with $\mathcal{L}_{\mathrm{irr}}$ (when
   $\dim \mathcal{L} \ge r$) or $\mathcal{L}_{\mathrm{red}}$ (when $\dim \mathcal{L} \ge m - r$)
   produces an irreducible or reducible $F$-member, respectively.
4. **Unified theorem & witness (`thm_irreducible`, `thm_irreducible_zmodThree_witness`)**:
   packages all four parts together with a concrete non-vacuity witness over `ZMod 3`.

## Main declarations

* `Papers.«arxiv-2310.10361».exists_submodule_le_finrank_eq`: existence of a sub-subspace of any
  prescribed dimension `k ≤ Module.finrank K W`.
* `Papers.«arxiv-2310.10361».thm_irreducible_a`: `\label{thm:irreducible}`(a) (over an arbitrary
  field `F`).
* `Papers.«arxiv-2310.10361».thm_irreducible_c`: `\label{thm:irreducible}`(c).
* `Papers.«arxiv-2310.10361».thm_irreducible_b`: `\label{thm:irreducible}`(b).
* `Papers.«arxiv-2310.10361».thm_irreducible_d`: `\label{thm:irreducible}`(d) (over an arbitrary
  field `F`).
* `Papers.«arxiv-2310.10361».thm_irreducible`: unified `\label{thm:irreducible}`.
* `Papers.«arxiv-2310.10361».thm_irreducible_zmodThree_witness`: concrete non-vacuity witness for
  `(n, d) = (2, 2)` over `ZMod 3`.

## Source correspondence

`hypersurfaces-v8.tex` (Section 1, lines 107–125; Section 7,
lines 754–782):
* `\label{thm:irreducible}`(a): `Papers.«arxiv-2310.10361».thm_irreducible_a`.
* `\label{thm:irreducible}`(b): `Papers.«arxiv-2310.10361».thm_irreducible_b`.
* `\label{thm:irreducible}`(c): `Papers.«arxiv-2310.10361».thm_irreducible_c`.
* `\label{thm:irreducible}`(d): `Papers.«arxiv-2310.10361».thm_irreducible_d`.
* `\label{thm:irreducible}` (unified): `Papers.«arxiv-2310.10361».thm_irreducible`.
-/

@[expose] public section

open scoped LinearAlgebra.Projectivization

namespace Papers.arxiv_2310_10361

open MvPolynomial

/-! ### 1. Auxiliary Subspace Selection and Binomial Identities -/

section Helpers

/-- Every finite-dimensional subspace `W` of a `K`-vector space contains a subspace `U ≤ W` of any
prescribed dimension `k ≤ Module.finrank K W`. -/
theorem exists_submodule_le_finrank_eq {K V : Type*} [DivisionRing K] [AddCommGroup V]
    [Module K V] {W : Submodule K V} [Module.Finite K W] {k : ℕ}
    (hk : k ≤ Module.finrank K W) :
    ∃ U : Submodule K V, U ≤ W ∧ Module.finrank K U = k := by
  let b := Module.finBasis K W
  let f : Fin k → V := fun j ↦ (b (Fin.castLE hk j) : V)
  have hf_lin : LinearIndependent K f :=
    (b.linearIndependent.map' W.subtype (Submodule.ker_subtype W)).comp
      (Fin.castLE hk) (Fin.castLE_injective hk)
  refine ⟨Submodule.span K (Set.range f), ?_, ?_⟩
  · rw [Submodule.span_le]
    rintro _ ⟨j, rfl⟩
    exact (b (Fin.castLE hk j)).2
  · rw [finrank_span_eq_card hf_lin, Fintype.card_fin]

private lemma choose_pred_lt_choose {n d : ℕ} (hn : 1 ≤ n) (hd : 1 ≤ d) :
    (n + d - 1).choose n < (n + d).choose n := by
  rcases n with _ | n'
  · omega
  rcases d with _ | d'
  · omega
  have h1 : n' + 1 + (d' + 1) - 1 = n' + 1 + d' := by omega
  have h2 : n' + 1 + (d' + 1) = (n' + 1 + d') + 1 := by omega
  rw [h1, h2, Nat.choose_succ_succ']
  have hpos : 0 < (n' + 1 + d').choose n' := Nat.choose_pos (by omega)
  omega

private lemma frobeniusPow_finrank_eq (F : Type*) [Field F] [Finite F] {s : ℕ} (hs : s ≠ 0) :
    Module.finrank F (IntermediateField.frobeniusPow F (AlgebraicClosure F) s) = s := by
  let _ := Fintype.ofFinite F
  have hEq : IntermediateField.frobeniusPow F (AlgebraicClosure F) s =
      IntermediateField.fixedField
        (Subgroup.zpowers
          (FiniteField.frobeniusAlgEquivOfAlgebraic F (AlgebraicClosure F) ^ s)) :=
    IntermediateField.ext fun _ ↦ by
      rw [IntermediateField.mem_frobeniusPow, IntermediateField.mem_fixedField_zpowers_iff,
        AlgEquiv.coe_pow, FiniteField.coe_frobeniusAlgEquivOfAlgebraic_iterate,
        Nat.card_eq_fintype_card]
  rw [hEq]
  exact TauCeti.finrank_fixedField_zpowers_frobeniusAlgEquivOfAlgebraic_pow F
    (AlgebraicClosure F) hs

end Helpers

/-! ### 2. Parts (a), (c), (b), and (d) of `\label{thm:irreducible}` -/

section IrreducibleLinearSystems

/-- **Part (a) of `\label{thm:irreducible}` (valid over any field `F`).** For `d ≥ 2`, there exists
an `(r - 1)`-dimensional projective `F`-linear system `L_red` (i.e. `finrank F L_red.submodule = r`,
where `r = (n + d - 1).choose n`) of degree-`d` hypersurfaces in `ℙⁿ(F)` whose every `F`-member is
reducible over `F`. -/
theorem thm_irreducible_a (F : Type*) [Field F] {d n : ℕ} (hd : 2 ≤ d) :
    ∃ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L.submodule = (n + d - 1).choose n ∧
      ∀ p ∈ L, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) := by
  rcases d with _ | d'
  · omega
  refine ⟨hyperplaneMultipleSubspace F n d', ?_, ?_⟩
  · rw [finrank_submodule_hyperplaneMultipleSubspace]
    rfl
  · intro p hp
    exact not_irreducible_rep_of_mem_hyperplaneMultipleSubspace (by omega) hp

/-- **Part (c) of `\label{thm:irreducible}`.** For `d ≥ 2`, `n ≥ 1`, and a finite field `F` with
`2 < Nat.card F`, letting `m = (n + d).choose n` and `r = (n + d - 1).choose n`, there exists an
`(m - 1 - r)`-dimensional projective `F`-linear system `L_irr`
(i.e. `finrank F L_irr.submodule = m - r`) of degree-`d` hypersurfaces in `ℙⁿ(F)` whose every
`F`-member is irreducible over `F`. -/
theorem thm_irreducible_c {F : Type*} [Field F] [Finite F] {d n : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hcard : 2 < Nat.card F) :
    ∃ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L.submodule = (n + d).choose n - (n + d - 1).choose n ∧
      ∀ p ∈ L, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) := by
  let r : ℕ := (n + d - 1).choose n
  let m : ℕ := (n + d).choose n
  have hr_pos : 0 < r := Nat.choose_pos (by omega)
  let E := IntermediateField.frobeniusPow F (AlgebraicClosure F) r
  have hfinE : Module.finrank F E = r := frobeniusPow_finrank_eq F hr_pos.ne'
  have hmodFinE : Module.Finite F E := Module.finite_of_finrank_pos (hfinE ▸ hr_pos)
  have hfinTypeE : Finite E := Module.finite_of_finite F
  have hcard_enat : 2 < ENat.card F := by
    rw [ENat.card_eq_coe_natCard]
    exact_mod_cast hcard
  have hfinE' : Module.finrank F E = (n + (d - 1)).choose n := by
    rw [hfinE]
    dsimp only [r]
    congr 1
    omega
  obtain ⟨P, hP⟩ := exists_point_not_mem_projectiveZeroSet (F := F) (E := E) hcard_enat hfinE'
  let VS := vanishingSubmodule F d P
  have hcodim := finrank_homogeneousSubmodule_le_add_vanishingSubmodule (K := F) (E := E) d P
  rw [finrank_homogeneousSubmodule_fin_succ, hfinE] at hcodim
  have hle_VS : m - r ≤ Module.finrank F VS := by
    dsimp only [m, r, VS] at hcodim ⊢
    omega
  obtain ⟨W, hW_le, hW_dim⟩ := exists_submodule_le_finrank_eq hle_VS
  refine ⟨W.projectivization, ?_, fun p hp ↦ ?_⟩
  · rw [Projectivization.Subspace.submodule.apply_symm_apply]
    exact hW_dim
  · have hpW : p.rep ∈ W := by
      have hp' := hp
      rw [← p.mk_rep, Submodule.mk_mem_projectivization_iff] at hp'
      exact hp'
    exact irreducible_of_mem_vanishingSubmodule_of_not_mem_projectiveZeroSet (by omega) hP
      (hW_le hpW) p.rep_ne_zero

/-- **Part (b) of `\label{thm:irreducible}`.** For `d ≥ 2`, `n ≥ 1`, and a finite field `F` with
`2 < Nat.card F`, every projective `F`-linear system `L` of degree-`d` hypersurfaces in `ℙⁿ(F)` of
projective dimension at least `r = (n + d - 1).choose n` (i.e. `r < finrank F L.submodule`)
contains an `F`-member that is irreducible over `F`. -/
theorem thm_irreducible_b {F : Type*} [Field F] [Finite F] {d n : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hcard : 2 < Nat.card F)
    (L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d))
    (hdim : (n + d - 1).choose n < Module.finrank F L.submodule) :
    ∃ p ∈ L, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) := by
  obtain ⟨L_irr, hL_irr_dim, hL_irr⟩ := thm_irreducible_c (F := F) hd hn hcard
  have hlt : (n + d - 1).choose n < (n + d).choose n := choose_pred_lt_choose hn (by omega)
  have hsum :
      (n + d).choose n < Module.finrank F L.submodule + Module.finrank F L_irr.submodule := by
    rw [hL_irr_dim]
    omega
  obtain ⟨p, hpL, hpIrr⟩ :=
    Projectivization.Subspace.nonempty_inter_homogeneous_of_add_finrank_gt hsum
  exact ⟨p, hpL, hL_irr p hpIrr⟩

/-- **Part (d) of `\label{thm:irreducible}` (valid over any field `F`).** For `d ≥ 2`, letting
`m = (n + d).choose n` and `r = (n + d - 1).choose n`, every projective `F`-linear system `L` of
degree-`d` hypersurfaces in `ℙⁿ(F)` of projective dimension at least `m - r`
(i.e. `m - r < finrank F L.submodule`) contains an `F`-member that is reducible over `F`. -/
theorem thm_irreducible_d {F : Type*} [Field F] {d n : ℕ} (hd : 2 ≤ d)
    (L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d))
    (hdim : (n + d).choose n - (n + d - 1).choose n < Module.finrank F L.submodule) :
    ∃ p ∈ L, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F) := by
  obtain ⟨L_red, hL_red_dim, hL_red⟩ := thm_irreducible_a F (n := n) hd
  have hle : (n + d - 1).choose n ≤ (n + d).choose n := Nat.choose_le_choose n (by omega)
  have hsum :
      (n + d).choose n < Module.finrank F L.submodule + Module.finrank F L_red.submodule := by
    rw [hL_red_dim]
    omega
  obtain ⟨p, hpL, hpRed⟩ :=
    Projectivization.Subspace.nonempty_inter_homogeneous_of_add_finrank_gt hsum
  exact ⟨p, hpL, hL_red p hpRed⟩

/-- **Unified `\label{thm:irreducible}`.** Let `d ≥ 2`, `n ≥ 1`, `m = (n + d).choose n`,
`r = (n + d - 1).choose n`, and `F` be a finite field with `2 < Nat.card F`. Then:
(a) there exists an `(r - 1)`-dimensional `F`-linear system whose every `F`-member is reducible;
(b) every `F`-linear system of projective dimension at least `r` has an irreducible `F`-member;
(c) there exists an `(m - 1 - r)`-dimensional `F`-linear system whose every `F`-member is
irreducible; and
(d) every `F`-linear system of projective dimension at least `m - r` has a reducible `F`-member. -/
theorem thm_irreducible {F : Type*} [Field F] [Finite F] {d n : ℕ}
    (hd : 2 ≤ d) (hn : 1 ≤ n) (hcard : 2 < Nat.card F) :
    let m : ℕ := (n + d).choose n
    let r : ℕ := (n + d - 1).choose n
    (∃ L_red : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L_red.submodule = r ∧
      ∀ p ∈ L_red, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) ∧
    (∀ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      r < Module.finrank F L.submodule →
      ∃ p ∈ L, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) ∧
    (∃ L_irr : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      Module.finrank F L_irr.submodule = m - r ∧
      ∀ p ∈ L_irr, Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) ∧
    (∀ L : Projectivization.Subspace F (homogeneousSubmodule (Fin (n + 1)) F d),
      m - r < Module.finrank F L.submodule →
      ∃ p ∈ L, ¬ Irreducible (p.rep : MvPolynomial (Fin (n + 1)) F)) :=
  ⟨thm_irreducible_a F hd, thm_irreducible_b hd hn hcard,
    thm_irreducible_c hd hn hcard, thm_irreducible_d hd⟩

end IrreducibleLinearSystems

/-! ### 3. Joint Intended-Domain Non-Vacuity Witness -/

section Witness

/-- Concrete intended-domain non-vacuity witness for `thm_irreducible`: for plane conics
`(n, d) = (2, 2)` over `ZMod 3` (`m = 6`, `r = 3`, `m - r = 3`), there exist both a `2`-dimensional
reducible linear system (`finrank = 3`) and a `2`-dimensional irreducible linear system
(`finrank = 3`). -/
theorem thm_irreducible_zmodThree_witness :
    (∃ L_red : Projectivization.Subspace (ZMod 3) (homogeneousSubmodule (Fin 3) (ZMod 3) 2),
      Module.finrank (ZMod 3) L_red.submodule = 3 ∧
      ∀ p ∈ L_red, ¬ Irreducible (p.rep : MvPolynomial (Fin 3) (ZMod 3))) ∧
    (∃ L_irr : Projectivization.Subspace (ZMod 3) (homogeneousSubmodule (Fin 3) (ZMod 3) 2),
      Module.finrank (ZMod 3) L_irr.submodule = 3 ∧
      ∀ p ∈ L_irr, Irreducible (p.rep : MvPolynomial (Fin 3) (ZMod 3))) := by
  have hcard : 2 < Nat.card (ZMod 3) := by
    rw [Nat.card_zmod]
    decide
  obtain ⟨ha, -, hc, -⟩ := thm_irreducible (F := ZMod 3) (d := 2) (n := 2) le_rfl (by decide) hcard
  have hr : (2 + 2 - 1).choose 2 = 3 := by decide
  have hsub : (2 + 2).choose 2 - (2 + 2 - 1).choose 2 = 3 := by decide
  rw [hr] at ha
  rw [hsub] at hc
  exact ⟨ha, hc⟩

end Witness

end Papers.arxiv_2310_10361
