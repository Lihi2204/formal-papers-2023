module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v2),
   https://arxiv.org/abs/2311.13072v2. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13072.CountingStrategy
public import Papers.arxiv_2311_13072.Grid
public import Papers.arxiv_2311_13072.OrbitClassification

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Ring

/-!
# Rectangular Grid Tiling Tables and Illustrations

Formalizes under standard Lean axioms the single-orbit-type lifting machinery, fixed-point linear
decompositions over subgroup-conjugacy representatives, and all $n \times m$ rectangular grid
tiling tables and illustration counts of Kagey and Keehn (`arXiv:2311.13072v2`).

## Main declarations

* `singleOrbit_tiling_eq_lift`: lifting single-orbit-type tile sets along subgroup homomorphisms
  preserves tiling orbit counts.
* `tileFixedCard_congr`, `singleOrbit_tileFixedCard_eq_canonical`,
  `tileFixedCard_canonicalOrbitTile`, `tileFixedCard_sum_orbits`: invariance, closed-form
  evaluation on `CanonicalOrbitTile`, and linear decomposition of `tileFixedCard` across a
  complete irredundant tuple of subgroup-conjugacy representatives.
* `tileFixedCard_zpowers_involution`, `tileFixedCard_klein_four`,
  `singleOrbit_klein_four_tileFixedCard`: general fixed-tile decompositions for order-$2$ cyclic
  groups and Klein four-groups.
* `zpowers_flipH_le_rectDihedral`, `zpowers_rot180_le_rectDihedral`: subgroup inclusions of
  $\langle f \rangle$ and $\langle r^2 \rangle$ into `rectDihedral`.
* `tileFixedCard_rectDihedral_eq`, `tileFixedCard_zpowers_flipH_eq`,
  `tileFixedCard_zpowers_rot180_eq`: linear decompositions of $t_g$ on rectangular grid symmetry
  groups.
* `rectD4Eval`, `rectFlipHEval`, `rectRot180Eval`: computable closed-form Burnside evaluators for
  $n \times m$ rectangular grid tilings modulo $D_4 = \langle r^2, f \rangle$,
  $\langle f \rangle$, and $\langle r^2 \rangle$.
* `prop_nXmGrid_rr_f_rr_f`, `prop_nXmGrid_rr_f_f`, `prop_nXmGrid_rr_f_rrf_transpose`,
  `prop_nXmGrid_rr_f_rr`, `prop_nXmGrid_rr_f_rr_symm`, `prop_nXmGrid_rr_f_id`,
  `prop_nXmGrid_f_f_repaired`, `counterexample_prop_nXmGrid_f_f`,
  `prop_nXmGrid_f_id`, `prop_nXmGrid_rr_rr`, `prop_nXmGrid_rr_id`: all-$n, m$ closed-form formulas,
  transpose/symmetry identities, and $6 \times 6$ (or $6 \times 5$) numerical tables for
  rectangular grids.
* `illustrations_B_1_counts`: verification of all eight small-grid illustration counts.

## Source correspondence

* `Subsections/Tables/nXmGrid.tex` (Appendix A.1, Table 5 `\label{tabl:nXmGridIndex}`):
  - Appendix A.1.1 linear decomposition (`nXmGrid.tex:22-32`) ↔ `tileFixedCard_rectDihedral_eq`.
  - Proposition A.1.1.1 (`\label{tabl:nXmGrid_rr_f__rr_f}`, OEIS A225910) ↔
    `prop_nXmGrid_rr_f_rr_f`.
  - Proposition A.1.1.2 (`\label{tabl:nXmGrid_rr_f__f}`, OEIS A368218) ↔ `prop_nXmGrid_rr_f_f`,
    `prop_nXmGrid_rr_f_rrf_transpose`.
  - Proposition A.1.1.3 (`\label{tabl:nXmGrid_rr_f__rr}`, OEIS A368219) ↔ `prop_nXmGrid_rr_f_rr`,
    `prop_nXmGrid_rr_f_rr_symm`.
  - Proposition A.1.1.4 (`\label{tabl:nXmGrid_rr_f__id}`, OEIS A368220) ↔ `prop_nXmGrid_rr_f_id`.
  - Appendix A.1.2 linear decomposition (`nXmGrid.tex:144-147`) ↔
    `tileFixedCard_zpowers_flipH_eq`.
  - Proposition A.1.2.1 (`\label{tabl:nXmGrid_f__f}`, OEIS A368221) ↔ `prop_nXmGrid_f_f_repaired`
    and `counterexample_prop_nXmGrid_f_f`.
  - Proposition A.1.2.2 (`\label{tabl:nXmGrid_f__id}`, OEIS A368222) ↔ `prop_nXmGrid_f_id`.
  - Appendix A.1.3 linear decomposition (`nXmGrid.tex:203-205`) ↔
    `tileFixedCard_zpowers_rot180_eq`.
  - Proposition A.1.3.1 (`\label{tabl:nXmGrid_rr__rr}`, OEIS A368223) ↔ `prop_nXmGrid_rr_rr`.
  - Proposition A.1.3.2 (`\label{tabl:nXmGrid_rr__id}`, OEIS A368224) ↔ `prop_nXmGrid_rr_id`.
* `Subsections/AppendixIllustrations/nXmGrid.tex` (Appendix B.1, Illustrations B.1.1.1–B.1.3.2,
  `nXmGrid.tex:1-62`):
  - Illustrations B.1.1.1 ($2 \times 3$, $24$), B.1.1.2 ($3 \times 2$, $24$),
    B.1.1.3 ($3 \times 2$, $20$), B.1.1.4 ($2 \times 2$, $76$), B.1.2.1 ($3 \times 2$, $40$),
    B.1.2.2 ($3 \times 2$, $32$), B.1.3.1 ($3 \times 2$, $36$), and B.1.3.2 ($2 \times 2$, $10$) ↔
    `illustrations_B_1_counts`.

## Formalization Notes

* In Proposition A.1.2.1 (`\label{tabl:nXmGrid_f__f}`, `Subsections/Tables/nXmGrid.tex:148-173`),
  the printed $6 \times 6$ array swaps the row count $n$ and column count $m$, recording the
  transpose of the horizontal-reflection count: for $(n, m) = (1, 2)$ and $(n, m) = (3, 2)$ the
  printed entries are $3$ and $36$, whereas horizontal reflection reverses the $n$ rows so the
  true orbit counts are $4$ and $40$ (matching Illustration B.1.2.1 in
  `Subsections/AppendixIllustrations/nXmGrid.tex:31-37`, which exhibits the $40$ tilings of the
  $3 \times 2$ grid). See `prop_nXmGrid_f_f_repaired`, `counterexample_prop_nXmGrid_f_f`, and
  `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

open scoped Pointwise

/-! ### 1. Single-Orbit-Type Lifting and Fixed-Point Linear Decompositions -/

private lemma isSingleOrbitType_restrict {R D : Type*} [Group R] [Group D]
    (ι : R →* D) (S₀ : Subgroup R) (S₁ : Subgroup D) (k : ℕ)
    (hmem : ∀ r : R, ι r ∈ S₁ ↔ r ∈ S₀) (hsurj : ∀ d : D, ∃ r : R, d * ι r ∈ S₁) :
    let _ : MulAction Rᵐᵒᵖ (CanonicalOrbitTile D S₁ k) := MulAction.compHom _ ι.op
    IsSingleOrbitType R (CanonicalOrbitTile D S₁ k) S₀ k := by
  let _ : MulAction Rᵐᵒᵖ (CanonicalOrbitTile D S₁ k) := MulAction.compHom _ ι.op
  let base (i : Fin k) : CanonicalOrbitTile D S₁ k := (i, ((1 : Dᵐᵒᵖ) : Dᵐᵒᵖ ⧸ S₁.op))
  have hbase : ∀ i : Fin k, rightStabilizer R (base i) = S₀ := fun i ↦ by
    ext g; rw [mem_rightStabilizer_iff, ← hmem g]
    change (i, MulOpposite.op (ι g) • ((1 : Dᵐᵒᵖ) : Dᵐᵒᵖ ⧸ S₁.op)) = (i, _) ↔ ι g ∈ S₁
    simp [QuotientGroup.eq, ← MulOpposite.op_inv, Subgroup.mem_op]
  let eOrb : MulAction.orbitRel.Quotient Rᵐᵒᵖ (CanonicalOrbitTile D S₁ k) ≃ Fin k :=
    { toFun := Quotient.lift Prod.fst fun _ _ ⟨_, hr⟩ ↦ (Prod.mk.inj hr).1.symm
      invFun := fun i ↦ Quotient.mk'' (base i)
      left_inv := fun q ↦ Quotient.inductionOn' q fun ⟨_, c⟩ ↦ Quotient.inductionOn' c fun a ↦ by
        rcases hsurj a.unop with ⟨r, hr⟩
        refine Quotient.sound ⟨MulOpposite.op r, Prod.ext rfl ?_⟩
        change MulOpposite.op (ι r) • QuotientGroup.mk a = ((1 : Dᵐᵒᵖ) : Dᵐᵒᵖ ⧸ S₁.op)
        rw [MulAction.Quotient.smul_coe, smul_eq_mul, ← MulOpposite.op_unop a,
          ← MulOpposite.op_mul, QuotientGroup.eq, mul_one, ← MulOpposite.op_inv, Subgroup.mem_op,
          MulOpposite.unop_op, inv_mem_iff]; exact hr
      right_inv := fun _ ↦ rfl }
  have hstab : ∀ ω, orbitStabClass ω = toSubgroupConjClass S₀ := fun ω ↦ by
    rw [← eOrb.symm_apply_apply ω]; exact congrArg toSubgroupConjClass (hbase (eOrb ω))
  refine ⟨by rw [orbitCountByStab_def, Nat.card_congr ((Equiv.subtypeUnivEquiv hstab).trans eOrb),
               Nat.card_eq_fintype_card, Fintype.card_fin], fun S hne ↦ by
    rw [orbitCountByStab_def]
    exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨ω, hω⟩ ↦ hne (hω.symm.trans (hstab ω))⟩)⟩

private lemma singleOrbit_orbitCountByStab_eq {R T T' : Type*} [Group R] [MulAction Rᵐᵒᵖ T]
    [MulAction Rᵐᵒᵖ T'] {S₀ : Subgroup R} {k : ℕ} (hT : IsSingleOrbitType R T S₀ k)
    (hT' : IsSingleOrbitType R T' S₀ k) (S : Subgroup R) :
    orbitCountByStab R T S = orbitCountByStab R T' S := by
  by_cases hC : toSubgroupConjClass S = toSubgroupConjClass S₀
  exacts [by rw [orbitCountByStab_congr hC, orbitCountByStab_congr hC, hT.1, hT'.1],
    by rw [hT.2 S hC, hT'.2 S hC]]

/-- If a finite right $R$-set $T$ has single orbit type $(S_0, k)$ and $S_1 \le D$ pulls back to
$S_0$ with $D = S_1 \cdot \iota(R)$, then $G$-orbits of $n \times m$ tilings by $T$ have the same
cardinality as tilings by `CanonicalOrbitTile D S₁ k`. -/
theorem singleOrbit_tiling_eq_lift {n m : ℕ} {G R D T : Type*} [Group G] [Group R] [Group D]
    [Finite D] [Finite T] [MulAction Gᵐᵒᵖ (Cell n m)] [MulAction Rᵐᵒᵖ T] (π : G →* R) (ι : R →* D)
    {S₀ : Subgroup R} (S₁ : Subgroup D) {k : ℕ} (hT : IsSingleOrbitType R T S₀ k)
    (hmem : ∀ r : R, ι r ∈ S₁ ↔ r ∈ S₀) (hsurj : ∀ d : D, ∃ r : R, d * ι r ∈ S₁) :
    let _ : MulAction Rᵐᵒᵖ (CanonicalOrbitTile D S₁ k) := MulAction.compHom _ ι.op
    let _ : MulAction Gᵐᵒᵖ (Tiling n m T) := mkTilingRightMulAction π
    let _ : MulAction Gᵐᵒᵖ (Tiling n m (CanonicalOrbitTile D S₁ k)) := mkTilingRightMulAction π
    Nat.card (MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m T)) =
      Nat.card (MulAction.orbitRel.Quotient Gᵐᵒᵖ (Tiling n m (CanonicalOrbitTile D S₁ k))) :=
  let _ : MulAction Rᵐᵒᵖ (CanonicalOrbitTile D S₁ k) := MulAction.compHom _ ι.op
  (tiling_orbit_count_depends_only_on_orbitCountByStab π
    (singleOrbit_orbitCountByStab_eq hT (isSingleOrbitType_restrict ι S₀ S₁ k hmem hsurj))).2

/-- An $R$-equivariant equivalence between tile sets preserves `tileFixedCard` at every $g$. -/
theorem tileFixedCard_congr {R T T' : Type*} [Group R]
    [MulAction Rᵐᵒᵖ T] [MulAction Rᵐᵒᵖ T'] (e : T ≃ T')
    (he : ∀ (r : Rᵐᵒᵖ) (t : T), e (r • t) = r • e t) (g : R) :
    tileFixedCard T g = tileFixedCard T' g := by
  rw [tileFixedCard_def, tileFixedCard_def]
  exact Nat.card_congr
    { toFun := fun ⟨t, ht⟩ ↦ ⟨e t, by rw [MulAction.mem_fixedBy, ← he, ht]⟩
      invFun := fun ⟨t', ht'⟩ ↦ ⟨e.symm t', by
        rw [MulAction.mem_fixedBy] at ht' ⊢; apply e.injective; rw [he, e.apply_symm_apply, ht']⟩
      left_inv := fun ⟨t, _⟩ ↦ Subtype.ext (e.symm_apply_apply t)
      right_inv := fun ⟨t', _⟩ ↦ Subtype.ext (e.apply_symm_apply t') }

/-- Any finite right $R$-set satisfying `IsSingleOrbitType R T S₀ k` has the same fixed-tile
counts `tileFixedCard` as `CanonicalOrbitTile R S₀ k`. -/
theorem singleOrbit_tileFixedCard_eq_canonical {R T : Type*} [Group R] [Finite R] [Finite T]
    [MulAction Rᵐᵒᵖ T] {S₀ : Subgroup R} {k : ℕ} (hT : IsSingleOrbitType R T S₀ k) (g : R) :
    tileFixedCard T g = tileFixedCard (CanonicalOrbitTile R S₀ k) g := by
  rcases exists_tileEquiv_of_orbitCountEq (orbitCountByStab_eq_canonicalOrbitTile hT) with ⟨e, he⟩
  exact tileFixedCard_congr e he g

/-- Explicit formula $t_g = k \cdot |\{a \in R \mid a g a^{-1} \in S_0\}| / |S_0|$ for the number
of tiles in `CanonicalOrbitTile R S₀ k` fixed by $g \in R$. -/
theorem tileFixedCard_canonicalOrbitTile {R : Type*} [Group R] [Finite R]
    (S₀ : Subgroup R) (k : ℕ) (g : R) :
    tileFixedCard (CanonicalOrbitTile R S₀ k) g =
      k * (Nat.card {a : R // a * g * a⁻¹ ∈ S₀} / Nat.card S₀) := by
  classical
  have hmem : ∀ a : R, MulOpposite.op g • ((MulOpposite.op a : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op) =
      ((MulOpposite.op a : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op) ↔ a * g * a⁻¹ ∈ S₀ := fun a ↦ by
    rw [MulAction.Quotient.smul_coe, smul_eq_mul, ← MulOpposite.op_mul, QuotientGroup.eq,
      ← MulOpposite.op_inv, ← MulOpposite.op_mul, Subgroup.mem_op, MulOpposite.unop_op,
      show a * (a * g)⁻¹ = (a * g * a⁻¹)⁻¹ by simp [mul_inv_rev, mul_assoc], inv_mem_iff]
  let rep (q : Rᵐᵒᵖ ⧸ S₀.op) : R := (Quotient.out q).unop
  have hrep : ∀ q, ((MulOpposite.op (rep q) : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op) = q := QuotientGroup.out_eq'
  let eC : {q : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • q = q} × S₀ ≃ {a : R // a * g * a⁻¹ ∈ S₀} :=
    { toFun := fun ⟨⟨q, hq⟩, s⟩ ↦ ⟨s.1 * rep q, by
        rw [show s.1 * rep q * g * (s.1 * rep q)⁻¹ = s.1 * (rep q * g * (rep q)⁻¹) * s.1⁻¹ by
          simp [mul_inv_rev, mul_assoc]]
        exact S₀.mul_mem (S₀.mul_mem s.2 ((hmem (rep q)).mp (by rwa [hrep]))) (S₀.inv_mem s.2)⟩
      invFun := fun ⟨a, ha⟩ ↦
        let q : Rᵐᵒᵖ ⧸ S₀.op := (MulOpposite.op a : Rᵐᵒᵖ)
        ⟨⟨q, (hmem a).mpr ha⟩, ⟨a * (rep q)⁻¹, by
          have hm := QuotientGroup.eq.mp (hrep q)
          rwa [← MulOpposite.op_inv, ← MulOpposite.op_mul, Subgroup.mem_op,
            MulOpposite.unop_op] at hm⟩⟩
      left_inv := fun ⟨⟨q, _⟩, s⟩ ↦ by
        have hq' : ((MulOpposite.op (s.1 * rep q) : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op) = q :=
          (QuotientGroup.eq.mpr (by
            rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, Subgroup.mem_op, MulOpposite.unop_op,
              show rep q * (s.1 * rep q)⁻¹ = s.1⁻¹ by simp [mul_inv_rev]]; exact S₀.inv_mem s.2)
          ).trans (hrep q)
        exact Prod.ext (Subtype.ext hq') (Subtype.ext (by
          dsimp only; rw [hq', mul_assoc, mul_inv_cancel, mul_one]))
      right_inv := fun _ ↦ Subtype.ext (by dsimp only; rw [mul_assoc, inv_mul_cancel, mul_one]) }
  let eP : MulAction.fixedBy (CanonicalOrbitTile R S₀ k) (MulOpposite.op g) ≃
      Fin k × {q : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • q = q} :=
    { toFun := fun ⟨⟨i, q⟩, h⟩ ↦ ⟨i, ⟨q, (Prod.mk.inj h).2⟩⟩
      invFun := fun ⟨i, ⟨q, hq⟩⟩ ↦ ⟨(i, q), Prod.ext rfl hq⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  have hdiv : Nat.card {q : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • q = q} =
      Nat.card {a : R // a * g * a⁻¹ ∈ S₀} / Nat.card S₀ :=
    Nat.eq_div_of_mul_eq_left (Nat.card_pos (α := S₀)).ne'
      (by rw [← Nat.card_prod, Nat.card_congr eC])
  rw [tileFixedCard_def, Nat.card_congr eP, Nat.card_prod,
    Nat.card_eq_fintype_card (α := Fin k), Fintype.card_fin, hdiv]

/-- Linear decomposition of `tileFixedCard T g` over a complete irredundant tuple `reps` of
subgroup-conjugacy representatives of a finite group $R$. -/
theorem tileFixedCard_sum_orbits {R T : Type*} [Group R] [Finite R] [Finite T]
    [MulAction Rᵐᵒᵖ T] {m : ℕ} (reps : Fin m → Subgroup R)
    (hfull : ∀ S : Subgroup R, ∃ i : Fin m, toSubgroupConjClass (reps i) = toSubgroupConjClass S)
    (hinj : Function.Injective fun i : Fin m ↦ toSubgroupConjClass (reps i)) (g : R) :
    tileFixedCard T g = ∑ i : Fin m,
      (Nat.card {a : R // a * g * a⁻¹ ∈ reps i} / Nat.card (reps i)) *
        orbitCountByStab R T (reps i) := by
  classical
  let X (i : Fin m) := CanonicalOrbitTile R (reps i) (orbitCountByStab R T (reps i))
  let SigmaX := Σ i : Fin m, X i
  let _ : MulAction Rᵐᵒᵖ SigmaX :=
    { smul := fun r ⟨i, x⟩ ↦ ⟨i, r • x⟩
      one_smul := fun ⟨_, x⟩ ↦ Sigma.ext rfl (heq_of_eq (one_smul _ x))
      mul_smul := fun r₁ r₂ ⟨_, x⟩ ↦ Sigma.ext rfl (heq_of_eq (mul_smul r₁ r₂ x)) }
  have hstabS : ∀ (i : Fin m) (x : X i), rightStabilizer R (⟨i, x⟩ : SigmaX) =
      rightStabilizer R x := fun _ _ ↦ by
    ext _; simp only [mem_rightStabilizer_iff]
    exact ⟨fun hh ↦ eq_of_heq (Sigma.mk.inj hh).2, fun hh ↦ Sigma.ext rfl (heq_of_eq hh)⟩
  let eOS : MulAction.orbitRel.Quotient Rᵐᵒᵖ SigmaX ≃
      Σ i : Fin m, MulAction.orbitRel.Quotient Rᵐᵒᵖ (X i) :=
    { toFun := Quotient.lift (fun p ↦ ⟨p.1, Quotient.mk'' p.2⟩) fun ⟨_, _⟩ ⟨_, _⟩ ⟨r, hr⟩ ↦ by
        have hi := (Sigma.mk.inj hr).1; subst hi
        exact Sigma.ext rfl (heq_of_eq (Quotient.sound ⟨r, eq_of_heq (Sigma.mk.inj hr).2⟩))
      invFun := fun ⟨i, q⟩ ↦ Quotient.liftOn' q (fun x ↦ Quotient.mk'' (⟨i, x⟩ : SigmaX))
        fun _ _ ⟨r, hr⟩ ↦ Quotient.sound ⟨r, Sigma.ext rfl (heq_of_eq hr)⟩
      left_inv := fun q ↦ Quotient.inductionOn' q fun ⟨_, _⟩ ↦ rfl
      right_inv := fun ⟨_, q⟩ ↦ Quotient.inductionOn' q fun _ ↦ rfl }
  have horbEq : ∀ S, orbitCountByStab R T S = orbitCountByStab R SigmaX S := fun S ↦ by
    rcases hfull S with ⟨i₀, hi₀⟩
    let eSub : {ω // orbitStabClass (R := R) (T := SigmaX) ω = toSubgroupConjClass S} ≃
        Σ i : Fin m, {ω // orbitStabClass (R := R) (T := X i) ω = toSubgroupConjClass S} :=
      { toFun := fun ⟨ω, hω⟩ ↦ ⟨(eOS ω).1, ⟨(eOS ω).2, by
          revert hω; refine Quotient.inductionOn' ω fun ⟨_, _⟩ hω ↦ ?_
          change toSubgroupConjClass (rightStabilizer R _) = _ at hω; rwa [hstabS] at hω⟩⟩
        invFun := fun ⟨i, ⟨q, hq⟩⟩ ↦ ⟨eOS.symm ⟨i, q⟩, by
          revert hq; refine Quotient.inductionOn' q fun _ hq ↦ ?_
          change toSubgroupConjClass (rightStabilizer R _) = _; rwa [hstabS]⟩
        left_inv := fun ⟨ω, _⟩ ↦ Subtype.ext (eOS.symm_apply_apply ω)
        right_inv := fun ⟨_, ⟨q, hq⟩⟩ ↦ by revert hq; exact Quotient.inductionOn' q fun _ _ ↦ rfl }
    let _ : ∀ i, Fintype {ω // orbitStabClass (R := R) (T := X i) ω = toSubgroupConjClass S} :=
      fun _ ↦ Fintype.ofFinite _
    rw [orbitCountByStab_def R SigmaX S, Nat.card_congr eSub,
      Nat.card_eq_fintype_card (α := Σ i, _), Fintype.card_sigma, Finset.sum_eq_single i₀]
    · rw [← Nat.card_eq_fintype_card, ← orbitCountByStab_def R (X i₀) S,
        orbitCountByStab_congr hi₀.symm, orbitCountByStab_congr hi₀.symm,
        (isSingleOrbitType_canonicalOrbitTile R (reps i₀) _).1]
    · intro i _ hne; rw [← Nat.card_eq_fintype_card, ← orbitCountByStab_def R (X i) S]
      exact (isSingleOrbitType_canonicalOrbitTile R (reps i) _).2 S
        fun hC ↦ hne (hinj (hi₀.trans hC).symm)
    · exact fun h ↦ absurd (Finset.mem_univ i₀) h
  rcases exists_tileEquiv_of_orbitCountEq horbEq with ⟨eT, heT⟩
  rw [tileFixedCard_congr eT heT g, tileFixedCard_def]
  let _ : ∀ i, Fintype (MulAction.fixedBy (X i) (MulOpposite.op g)) := fun _ ↦ Fintype.ofFinite _
  rw [Nat.card_congr (show MulAction.fixedBy SigmaX (MulOpposite.op g) ≃
      Σ i : Fin m, MulAction.fixedBy (X i) (MulOpposite.op g) from
      { toFun := fun ⟨⟨i, x⟩, h⟩ ↦ ⟨i, ⟨x, eq_of_heq (Sigma.mk.inj h).2⟩⟩
        invFun := fun ⟨i, ⟨x, hx⟩⟩ ↦ ⟨⟨i, x⟩, Sigma.ext rfl (heq_of_eq hx)⟩
        left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }),
    Nat.card_eq_fintype_card (α := Σ i, _), Fintype.card_sigma]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← Nat.card_eq_fintype_card, ← tileFixedCard_def (X i) g,
    tileFixedCard_canonicalOrbitTile, mul_comm]

/-- Membership in the cyclic subgroup generated by an element satisfying $g^2 = 1$. -/
theorem mem_zpowers_of_sq_eq_one {G : Type*} [Group G] {g x : G} (hg2 : g ^ 2 = 1) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ ?_⟩
  · dsimp only at hk; subst hk; rcases Int.even_or_odd k with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · left; rw [show m + m = 2 * m by omega, zpow_mul, zpow_ofNat, hg2, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, hg2, one_zpow, one_mul, zpow_one]
  · rcases h with rfl | rfl; exacts [Subgroup.one_mem _, Subgroup.mem_zpowers x]

/-- Equivalence between `Fin 2` and the order-$2$ cyclic subgroup generated by an involution. -/
noncomputable def fin2EquivZpowers {G : Type*} [Group G] (g : G) (hg1 : g ≠ 1)
    (hg2 : g ^ 2 = 1) : Fin 2 ≃ Subgroup.zpowers g := by
  classical
  exact { toFun := fun | 0 => 1 | 1 => ⟨g, Subgroup.mem_zpowers g⟩
          invFun := fun x ↦ if x.1 = 1 then 0 else 1
          left_inv := fun i ↦ by fin_cases i <;> simp [hg1]
          right_inv := fun ⟨x, hx⟩ ↦ by
            rcases (mem_zpowers_of_sq_eq_one hg2).mp hx with rfl | rfl <;> simp [hg1]; rfl }

/-- Evaluation of `fin2EquivZpowers` on `Fin 2`. -/
@[simp] theorem fin2EquivZpowers_apply {G : Type*} [Group G] (g : G) (hg1 : g ≠ 1)
    (hg2 : g ^ 2 = 1) (i : Fin 2) :
    fin2EquivZpowers g hg1 hg2 i = match i with | 0 => 1 | 1 => ⟨g, Subgroup.mem_zpowers g⟩ := rfl

/-- Equivalence between `Fin 4` and a four-element subgroup `{1, a, b, c}`. -/
noncomputable def fin4EquivOfCases {G : Type*} [Group G] {H : Subgroup G} (a b c : H)
    (hc : ∀ x : H, x = 1 ∨ x = a ∨ x = b ∨ x = c)
    (hn : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) : Fin 4 ≃ H := by
  classical
  exact { toFun := fun | 0 => 1 | 1 => a | 2 => b | 3 => c
          invFun := fun x ↦ if x = 1 then 0 else if x = a then 1 else if x = b then 2 else 3
          left_inv := fun i ↦ by
            fin_cases i <;> simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1.symm, hn.2.2.2.2.1.symm,
              hn.2.2.2.2.2.symm]
          right_inv := fun x ↦ by
            rcases hc x with rfl | rfl | rfl | rfl <;>
              simp [hn.1, hn.2.1, hn.2.2.1, hn.2.2.2.1.symm, hn.2.2.2.2.1.symm, hn.2.2.2.2.2.symm] }

/-- Evaluation of `fin4EquivOfCases` on `Fin 4`. -/
@[simp] theorem fin4EquivOfCases_apply {G : Type*} [Group G] {H : Subgroup G} (a b c : H)
    (hc : ∀ x : H, x = 1 ∨ x = a ∨ x = b ∨ x = c)
    (hn : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) (i : Fin 4) :
    fin4EquivOfCases a b c hc hn i = match i with | 0 => 1 | 1 => a | 2 => b | 3 => c := rfl

private lemma card_conj_of_comm {R : Type*} [Group R] (hcomm : ∀ a b : R, a * b = b * a)
    (S : Subgroup R) (g : R) :
    Nat.card {a : R // a * g * a⁻¹ ∈ S} / Nat.card S =
      by classical exact if g ∈ S then Nat.card R / Nat.card S else 0 := by
  classical
  have heq : ∀ a : R, a * g * a⁻¹ = g := fun a ↦ by
    rw [hcomm a g, mul_assoc, mul_inv_cancel, mul_one]
  split_ifs with hg
  · rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun a ↦ by rw [heq]; exact hg)]
  · rw [Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨a, ha⟩ ↦ hg (by rwa [heq] at ha)⟩), Nat.zero_div]

private lemma singleOrbit_comm_t {R T : Type*} [Group R] [Finite R] [Finite T]
    [MulAction Rᵐᵒᵖ T] (hcomm : ∀ a b : R, a * b = b * a)
    {S₀ : Subgroup R} {k : ℕ} (hT : IsSingleOrbitType R T S₀ k) (g : R) :
    tileFixedCard T g =
      by classical exact if g ∈ S₀ then k * (Nat.card R / Nat.card S₀) else 0 := by
  classical
  rw [singleOrbit_tileFixedCard_eq_canonical hT, tileFixedCard_canonicalOrbitTile,
    card_conj_of_comm hcomm]; split_ifs <;> simp

/-- In a commutative group, subgroup conjugacy classes coincide if and only if the subgroups are
equal. -/
theorem conj_class_eq_iff_of_comm {R : Type*} [Group R] (hcomm : ∀ a b : R, a * b = b * a)
    (S₁ S₂ : Subgroup R) : toSubgroupConjClass S₁ = toSubgroupConjClass S₂ ↔ S₁ = S₂ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  rcases Quotient.exact h with ⟨c, hc⟩; rw [← hc]; ext x
  change x ∈ ConjAct.toConjAct (ConjAct.ofConjAct c) • S₂ ↔ x ∈ S₂
  rw [mem_conjAct_smul_subgroup_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ by
    rw [hcomm (ConjAct.ofConjAct c) y, mul_assoc, mul_inv_cancel, mul_one] at hxy; rwa [← hxy],
    fun hx ↦ ⟨x, hx, by rw [hcomm _ x, mul_assoc, mul_inv_cancel, mul_one]⟩⟩

/-- Linear decomposition of `tileFixedCard` on the order-$2$ cyclic subgroup generated by any
involution $g \ne 1$ with $g^2 = 1$. -/
theorem tileFixedCard_zpowers_involution {G T : Type*} [Group G] [Finite T]
    (g : G) (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1) [MulAction (Subgroup.zpowers g)ᵐᵒᵖ T] :
    tileFixedCard T (1 : Subgroup.zpowers g) = orbitCountByStab (Subgroup.zpowers g) T ⊤ +
        2 * orbitCountByStab (Subgroup.zpowers g) T ⊥ ∧
      tileFixedCard T (⟨g, Subgroup.mem_zpowers g⟩ : Subgroup.zpowers g) =
        orbitCountByStab (Subgroup.zpowers g) T ⊤ := by
  let g' : Subgroup.zpowers g := ⟨g, Subgroup.mem_zpowers g⟩
  have _ : Finite (Subgroup.zpowers g) := Finite.of_equiv (Fin 2) (fin2EquivZpowers g hg1 hg2)
  have hcardC : Nat.card (Subgroup.zpowers g) = 2 :=
    (Nat.card_congr (fin2EquivZpowers g hg1 hg2)).symm.trans (by simp)
  have hcases : ∀ x : Subgroup.zpowers g, x = 1 ∨ x = g' := fun ⟨x, hx⟩ ↦ by
    rcases (mem_zpowers_of_sq_eq_one hg2).mp hx with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
  have hcomm : ∀ a b : Subgroup.zpowers g, a * b = b * a := fun a b ↦ by
    rcases hcases a with rfl | rfl <;> rcases hcases b with rfl | rfl <;> simp
  let reps : Fin 2 → Subgroup (Subgroup.zpowers g) | 0 => ⊤ | 1 => ⊥
  have hg'1 : g' ≠ 1 := fun h ↦ hg1 (congrArg Subtype.val h)
  have hfull : ∀ S, ∃ i, toSubgroupConjClass (reps i) = toSubgroupConjClass S := fun S ↦ by
    by_cases hgS : g' ∈ S
    · exact ⟨0, congrArg toSubgroupConjClass (by ext x; rcases hcases x with rfl | rfl <;>
        simp [reps, S.one_mem, hgS])⟩
    · exact ⟨1, congrArg toSubgroupConjClass (by ext x; rcases hcases x with rfl | rfl <;>
        simp [reps, S.one_mem, hgS, hg'1])⟩
  have hinj : Function.Injective fun i : Fin 2 ↦ toSubgroupConjClass (reps i) := fun i j hij ↦ by
    rw [conj_class_eq_iff_of_comm hcomm] at hij; fin_cases i <;> fin_cases j <;> try rfl
    · exact absurd (Subgroup.mem_bot.mp ((show (⊤ : Subgroup _) = ⊥ from hij) ▸ trivial)) hg'1
    · exact absurd (Subgroup.mem_bot.mp ((show (⊤ : Subgroup _) = ⊥ from hij.symm) ▸ trivial)) hg'1
  have htopC : Nat.card (⊤ : Subgroup (Subgroup.zpowers g)) = 2 := by
    rw [Nat.card_congr Subgroup.topEquiv.toEquiv, hcardC]
  refine ⟨by rw [tileFixedCard_sum_orbits reps hfull hinj 1, Fin.sum_univ_two]
             dsimp only [reps]; simp_rw [card_conj_of_comm hcomm]
             rw [hcardC, htopC, Nat.card_unique]; simp only [Subgroup.one_mem, ↓reduceIte]; omega,
          by rw [tileFixedCard_sum_orbits reps hfull hinj g', Fin.sum_univ_two]
             dsimp only [reps]; simp_rw [card_conj_of_comm hcomm]; rw [hcardC, htopC]
             simp only [Subgroup.mem_top, Subgroup.mem_bot, hg'1, ↓reduceIte]; omega⟩

/-- Linear decomposition of `tileFixedCard` over the five subgroups of any Klein four-group
$R = \{1, a, b, c\}$. -/
theorem tileFixedCard_klein_four {R T : Type*} [Group R] [Finite R] [Finite T]
    [MulAction Rᵐᵒᵖ T] (a b c : R) (hcases : ∀ x : R, x = 1 ∨ x = a ∨ x = b ∨ x = c)
    (hcard : Nat.card R = 4) (ha2 : a ^ 2 = 1) (hb2 : b ^ 2 = 1) (hc2 : c ^ 2 = 1)
    (hab : a * b = c) (hcomm : ∀ x y : R, x * y = y * x)
    (hne : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) :
    tileFixedCard T (1 : R) = orbitCountByStab R T ⊤ +
        2 * orbitCountByStab R T (Subgroup.zpowers a) +
        2 * orbitCountByStab R T (Subgroup.zpowers b) +
        2 * orbitCountByStab R T (Subgroup.zpowers c) + 4 * orbitCountByStab R T ⊥ ∧
      tileFixedCard T a = orbitCountByStab R T ⊤ + 2 * orbitCountByStab R T (Subgroup.zpowers a) ∧
      tileFixedCard T b = orbitCountByStab R T ⊤ + 2 * orbitCountByStab R T (Subgroup.zpowers b) ∧
      tileFixedCard T c = orbitCountByStab R T ⊤ +
        2 * orbitCountByStab R T (Subgroup.zpowers c) := by
  classical
  have hac : a * c = b := by rw [← hab, ← mul_assoc, ← sq, ha2, one_mul]
  have hbc : b * c = a := by rw [← hab, hcomm a b, ← mul_assoc, ← sq, hb2, one_mul]
  let reps : Fin 5 → Subgroup R
    | 0 => ⊤ | 1 => Subgroup.zpowers a | 2 => Subgroup.zpowers b | 3 => Subgroup.zpowers c | 4 => ⊥
  have hfull : ∀ S : Subgroup R, ∃ i, toSubgroupConjClass (reps i) = toSubgroupConjClass S := by
    intro S; have hmk (i : Fin 5) (h1 : (a ∈ reps i ↔ a ∈ S) ∧ (b ∈ reps i ↔ b ∈ S) ∧
        (c ∈ reps i ↔ c ∈ S)) : ∃ i, toSubgroupConjClass (reps i) = toSubgroupConjClass S :=
      ⟨i, congrArg toSubgroupConjClass (by
        ext x; rcases hcases x with rfl | rfl | rfl | rfl
        exacts [by simp, h1.1, h1.2.1, h1.2.2])⟩
    by_cases ha : a ∈ S <;> by_cases hb : b ∈ S <;> by_cases hc : c ∈ S
    · exact hmk 0 (by simp [reps, ha, hb, hc])
    · exact absurd (hab ▸ S.mul_mem ha hb) hc
    · exact absurd (hac ▸ S.mul_mem ha hc) hb
    · exact hmk 1 (by simp [reps, mem_zpowers_of_sq_eq_one ha2, ha, hb, hc, hne.2.1, hne.2.2.1,
        hne.2.2.2.1.symm, hne.2.2.2.2.1.symm])
    · exact absurd (hbc ▸ S.mul_mem hb hc) ha
    · exact hmk 2 (by simp [reps, mem_zpowers_of_sq_eq_one hb2, ha, hb, hc, hne.1, hne.2.2.1,
        hne.2.2.2.1, hne.2.2.2.2.2.symm])
    · exact hmk 3 (by simp [reps, mem_zpowers_of_sq_eq_one hc2, ha, hb, hc, hne.1, hne.2.1,
        hne.2.2.2.2.1, hne.2.2.2.2.2])
    · exact hmk 4 (by simp [reps, ha, hb, hc, hne.1, hne.2.1, hne.2.2.1])
  have hcardRep (i : Fin 5) : Nat.card (reps i) = match i with | 0 => 4 | 4 => 1 | _ => 2 := by
    fin_cases i
    · exact (Nat.card_congr Subgroup.topEquiv.toEquiv).trans hcard
    · exact (Nat.card_congr (fin2EquivZpowers a hne.1 ha2)).symm.trans (by simp)
    · exact (Nat.card_congr (fin2EquivZpowers b hne.2.1 hb2)).symm.trans (by simp)
    · exact (Nat.card_congr (fin2EquivZpowers c hne.2.2.1 hc2)).symm.trans (by simp)
    · exact Nat.card_unique
  have hneq (x y : R) (hx1 : x ≠ 1) (hy2 : y ^ 2 = 1) (hxy : x ≠ y) :
      Subgroup.zpowers x ≠ Subgroup.zpowers y := fun h ↦
    absurd (h ▸ Subgroup.mem_zpowers x) (by simp [mem_zpowers_of_sq_eq_one hy2, hx1, hxy])
  have hinj : Function.Injective fun i : Fin 5 ↦ toSubgroupConjClass (reps i) := fun i j hij ↦ by
    rw [conj_class_eq_iff_of_comm hcomm] at hij
    have hcardEq := congrArg (fun S : Subgroup R ↦ Nat.card S) hij
    rw [hcardRep, hcardRep] at hcardEq; fin_cases i <;> fin_cases j <;> try rfl
    all_goals try exact absurd hcardEq (by decide)
    all_goals dsimp only [reps] at hij
    exacts [absurd hij (hneq a b hne.1 hb2 hne.2.2.2.1),
      absurd hij (hneq a c hne.1 hc2 hne.2.2.2.2.1),
      absurd hij (hneq b a hne.2.1 ha2 hne.2.2.2.1.symm),
      absurd hij (hneq b c hne.2.1 hc2 hne.2.2.2.2.2),
      absurd hij (hneq c a hne.2.2.1 ha2 hne.2.2.2.2.1.symm),
      absurd hij (hneq c b hne.2.2.1 hb2 hne.2.2.2.2.2.symm)]
  have hev (g : R) : tileFixedCard T g =
      (if g ∈ (⊤ : Subgroup R) then 1 else 0) * orbitCountByStab R T ⊤ +
      (if g ∈ Subgroup.zpowers a then 2 else 0) * orbitCountByStab R T (Subgroup.zpowers a) +
      (if g ∈ Subgroup.zpowers b then 2 else 0) * orbitCountByStab R T (Subgroup.zpowers b) +
      (if g ∈ Subgroup.zpowers c then 2 else 0) * orbitCountByStab R T (Subgroup.zpowers c) +
      (if g ∈ (⊥ : Subgroup R) then 4 else 0) * orbitCountByStab R T ⊥ := by
    rw [tileFixedCard_sum_orbits reps hfull hinj g, Fin.sum_univ_five]
    simp_rw [card_conj_of_comm hcomm, hcardRep]; rw [hcard]
  refine ⟨by rw [hev 1]; simp only [Subgroup.one_mem, ↓reduceIte]; ring,
    by rw [hev a]; simp [mem_zpowers_of_sq_eq_one ha2, mem_zpowers_of_sq_eq_one hb2,
        mem_zpowers_of_sq_eq_one hc2, hne.1, hne.2.2.2.1, hne.2.2.2.2.1],
    by rw [hev b]; simp [mem_zpowers_of_sq_eq_one ha2, mem_zpowers_of_sq_eq_one hb2,
        mem_zpowers_of_sq_eq_one hc2, hne.2.1, hne.2.2.2.1.symm, hne.2.2.2.2.2],
    by rw [hev c]; simp [mem_zpowers_of_sq_eq_one ha2, mem_zpowers_of_sq_eq_one hb2,
        mem_zpowers_of_sq_eq_one hc2, hne.2.2.1, hne.2.2.2.2.1.symm, hne.2.2.2.2.2.symm]⟩

/-- Explicit tuple $(t_1, t_a, t_b, t_c)$ of fixed-tile counts for single-orbit-type tile sets
under a Klein four-group $R = \{1, a, b, c\}$. -/
theorem singleOrbit_klein_four_tileFixedCard {R T : Type*} [Group R] [Finite R] [Finite T]
    [MulAction Rᵐᵒᵖ T] (hcomm : ∀ x y : R, x * y = y * x) (hcard : Nat.card R = 4)
    {a b c : R} (ha2 : a ^ 2 = 1) (hb2 : b ^ 2 = 1)
    (hne : a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c) (i : Fin 4) (k : ℕ)
    (hT : IsSingleOrbitType R T
      (match i with | 0 => ⊤ | 1 => Subgroup.zpowers a | 2 => Subgroup.zpowers b | 3 => ⊥) k) :
    (tileFixedCard T (1 : R), tileFixedCard T a, tileFixedCard T b, tileFixedCard T c) =
      match i with | 0 => (k, k, k, k) | 1 => (2 * k, 2 * k, 0, 0)
                   | 2 => (2 * k, 0, 2 * k, 0) | 3 => (4 * k, 0, 0, 0) := by
  classical
  have ht := singleOrbit_comm_t hcomm hT; rw [ht 1, ht a, ht b, ht c, hcard]; fin_cases i
  · rw [show Nat.card (⊤ : Subgroup R) = 4 from (Nat.card_congr Subgroup.topEquiv.toEquiv).trans
      hcard]; simp
  · rw [show Nat.card (Subgroup.zpowers a) = 2 from
      (Nat.card_congr (fin2EquivZpowers a hne.1 ha2)).symm.trans (by simp)]
    simp [mem_zpowers_of_sq_eq_one ha2, hne.2.1, hne.2.2.1, hne.2.2.2.1.symm,
      hne.2.2.2.2.1.symm, mul_comm]
  · rw [show Nat.card (Subgroup.zpowers b) = 2 from
      (Nat.card_congr (fin2EquivZpowers b hne.2.1 hb2)).symm.trans (by simp)]
    simp [mem_zpowers_of_sq_eq_one hb2, hne.1, hne.2.2.1, hne.2.2.2.1,
      hne.2.2.2.2.2.symm, mul_comm]
  · rw [show Nat.card (⊥ : Subgroup R) = 1 from Nat.card_unique]
    simp [hne.1, hne.2.1, hne.2.2.1, mul_comm]

/-! ### 2. Rectangular Grid Subgroup Decompositions -/

private lemma sub_ne_one {H : Subgroup (DihedralGroup 4)} {x : H} (hx : x.1 ≠ 1) : x ≠ 1 :=
  fun h ↦ hx (congrArg Subtype.val h)

private lemma sub_ne_sub {H : Subgroup (DihedralGroup 4)} {x y : H} (hxy : x.1 ≠ y.1) : x ≠ y :=
  fun h ↦ hxy (congrArg Subtype.val h)

private lemma ne_one_d8 {g : DihedralGroup 4} (h : g ≠ .r 0) : g ≠ 1 := by
  rwa [DihedralGroup.one_def]

private lemma ne_d8_triple {H : Subgroup (DihedralGroup 4)} {a b c : H}
    (ha : a.1 ≠ .r 0) (hb : b.1 ≠ .r 0) (hc : c.1 ≠ .r 0)
    (hab : a.1 ≠ b.1) (hac : a.1 ≠ c.1) (hbc : b.1 ≠ c.1) :
    a ≠ 1 ∧ b ≠ 1 ∧ c ≠ 1 ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c :=
  ⟨sub_ne_one (ne_one_d8 ha), sub_ne_one (ne_one_d8 hb), sub_ne_one (ne_one_d8 hc),
   sub_ne_sub hab, sub_ne_sub hac, sub_ne_sub hbc⟩

private noncomputable def fin4EquivRect : Fin 4 ≃ rectDihedral :=
  fin4EquivOfCases rectRot180 rectFlipH rectFlipV
    (fun g ↦ by rcases rectDihedral_cases g with rfl | rfl | rfl | rfl <;> tauto)
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

private lemma rect_comm (x y : rectDihedral) : x * y = y * x := by
  rcases rectDihedral_cases x with rfl | rfl | rfl | rfl <;>
    rcases rectDihedral_cases y with rfl | rfl | rfl | rfl <;> simp

/-- The horizontal-reflection subgroup $\langle f \rangle$ is contained in `rectDihedral`. -/
theorem zpowers_flipH_le_rectDihedral : Subgroup.zpowers flipH ≤ rectDihedral :=
  Subgroup.zpowers_le.mpr flipH_mem_rectDihedral

/-- The $180^\circ$-rotation subgroup $\langle r^2 \rangle$ is contained in `rectDihedral`. -/
theorem zpowers_rot180_le_rectDihedral : Subgroup.zpowers rot180 ≤ rectDihedral :=
  Subgroup.zpowers_le.mpr rot180_mem_rectDihedral

/-- Linear decomposition of $t_{\mathrm{id}}, t_f, t_{r^2 f}, t_{r^2}$ in terms of stabilizer
orbit counts for any finite right `rectDihedral`-set $T$. -/
theorem tileFixedCard_rectDihedral_eq (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T] :
    tileFixedCard T (1 : rectDihedral) = orbitCountByStab rectDihedral T ⊤ +
        2 * orbitCountByStab rectDihedral T (Subgroup.zpowers rectFlipH) +
        2 * orbitCountByStab rectDihedral T (Subgroup.zpowers rectFlipV) +
        2 * orbitCountByStab rectDihedral T (Subgroup.zpowers rectRot180) +
        4 * orbitCountByStab rectDihedral T ⊥ ∧
      tileFixedCard T rectFlipH = orbitCountByStab rectDihedral T ⊤ +
        2 * orbitCountByStab rectDihedral T (Subgroup.zpowers rectFlipH) ∧
      tileFixedCard T rectFlipV = orbitCountByStab rectDihedral T ⊤ +
        2 * orbitCountByStab rectDihedral T (Subgroup.zpowers rectFlipV) ∧
      tileFixedCard T rectRot180 = orbitCountByStab rectDihedral T ⊤ +
        2 * orbitCountByStab rectDihedral T (Subgroup.zpowers rectRot180) :=
  tileFixedCard_klein_four rectFlipH rectFlipV rectRot180
    (fun g ↦ by rcases rectDihedral_cases g with rfl | rfl | rfl | rfl <;> tauto)
    (by rw [Nat.card_eq_fintype_card, card_rectDihedral]) (by rw [sq, rectFlipH_mul_self])
    (by rw [sq, rectFlipV_mul_self]) (by rw [sq, rectRot180_mul_self]) rectFlipH_mul_flipV rect_comm
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide))

/-- Linear decomposition of $t_{\mathrm{id}}$ and $t_f$ in terms of stabilizer orbit counts for
any finite right $\langle f \rangle$-set $T$. -/
theorem tileFixedCard_zpowers_flipH_eq (T : Type*) [Finite T]
    [MulAction (Subgroup.zpowers flipH)ᵐᵒᵖ T] :
    tileFixedCard T (1 : Subgroup.zpowers flipH) = orbitCountByStab (Subgroup.zpowers flipH) T ⊤ +
        2 * orbitCountByStab (Subgroup.zpowers flipH) T ⊥ ∧
      tileFixedCard T (⟨flipH, Subgroup.mem_zpowers flipH⟩ : Subgroup.zpowers flipH) =
        orbitCountByStab (Subgroup.zpowers flipH) T ⊤ :=
  tileFixedCard_zpowers_involution flipH (ne_one_d8 (by decide)) flipH_sq

/-- Linear decomposition of $t_{\mathrm{id}}$ and $t_{r^2}$ in terms of stabilizer orbit counts
for any finite right $\langle r^2 \rangle$-set $T$. -/
theorem tileFixedCard_zpowers_rot180_eq (T : Type*) [Finite T]
    [MulAction (Subgroup.zpowers rot180)ᵐᵒᵖ T] :
    tileFixedCard T (1 : Subgroup.zpowers rot180) =
        orbitCountByStab (Subgroup.zpowers rot180) T ⊤ +
        2 * orbitCountByStab (Subgroup.zpowers rot180) T ⊥ ∧
      tileFixedCard T (⟨rot180, Subgroup.mem_zpowers rot180⟩ : Subgroup.zpowers rot180) =
        orbitCountByStab (Subgroup.zpowers rot180) T ⊤ :=
  tileFixedCard_zpowers_involution rot180 (ne_one_d8 (by decide)) rot180_sq

/-! ### 3. Rectangular Grid Burnside Evaluators, Tables, and Illustrations -/

/-- Closed-form Burnside evaluator for $n \times m$ rectangular grid tilings modulo
$D_4 = \langle r^2, f \rangle$. -/
def rectD4Eval (t₁ tRR tF tFV n m : ℕ) : ℕ :=
  (t₁ ^ (n * m) +
    (if Even (n * m) then t₁ ^ (n * m / 2) else t₁ ^ ((n * m - 1) / 2) * tRR) +
    (if Even n then t₁ ^ (n * m / 2) else t₁ ^ (m * (n - 1) / 2) * tF ^ m) +
    (if Even m then t₁ ^ (n * m / 2) else t₁ ^ (n * (m - 1) / 2) * tFV ^ n)) / 4

/-- Closed-form Burnside evaluator for $n \times m$ rectangular grid tilings modulo horizontal
reflection $\langle f \rangle$. -/
def rectFlipHEval (t₁ tF n m : ℕ) : ℕ :=
  (t₁ ^ (n * m) + if Even n then t₁ ^ (n * m / 2) else t₁ ^ (m * (n - 1) / 2) * tF ^ m) / 2

/-- Closed-form Burnside evaluator for $n \times m$ rectangular grid tilings modulo $180^\circ$
rotation $\langle r^2 \rangle$. -/
def rectRot180Eval (t₁ tRR n m : ℕ) : ℕ :=
  (t₁ ^ (n * m) + if Even (n * m) then t₁ ^ (n * m / 2) else t₁ ^ ((n * m - 1) / 2) * tRR) / 2

private lemma singleOrbit_rectD4_eval (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] (i : Fin 4) (k : ℕ)
    (hT : IsSingleOrbitType rectDihedral T (match i with
      | 0 => ⊤ | 1 => Subgroup.zpowers rectFlipH | 2 => Subgroup.zpowers rectRot180 | 3 => ⊥) k) :
    Nat.card (MulAction.orbitRel.Quotient (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
      match i with
      | 0 => rectD4Eval k k k k n m | 1 => rectD4Eval (2 * k) 0 (2 * k) 0 n m
      | 2 => rectD4Eval (2 * k) (2 * k) 0 0 n m | 3 => rectD4Eval (4 * k) 0 0 0 n m := by
  classical
  have hm := rectGrid_orbit_count_mul n m T rectDihedral le_rfl; dsimp only at hm
  rw [Nat.card_eq_fintype_card (α := rectDihedral), card_rectDihedral,
    ← Equiv.sum_comp fin4EquivRect, Fin.sum_univ_four] at hm
  simp only [fin4EquivRect, fin4EquivOfCases, Equiv.coe_fn_mk] at hm
  change _ * 4 = fxptRG n m T 1 + fxptRG n m T rectRot180 +
    fxptRG n m T rectFlipH + fxptRG n m T rectFlipV at hm
  rw [fxptRG_one, fxptRG_rectRot180, fxptRG_rectFlipH, fxptRG_rectFlipV] at hm
  have hrect : Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
      rectD4Eval (tileFixedCard T (1 : rectDihedral)) (tileFixedCard T rectRot180)
        (tileFixedCard T rectFlipH) (tileFixedCard T rectFlipV) n m :=
    Nat.eq_div_of_mul_eq_left (by decide) hm
  have ht := singleOrbit_klein_four_tileFixedCard rect_comm
    (by rw [Nat.card_eq_fintype_card, card_rectDihedral])
    (a := rectFlipH) (b := rectRot180) (c := rectFlipV)
    (by rw [sq, rectFlipH_mul_self]) (by rw [sq, rectRot180_mul_self])
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) i k hT
  rw [hrect]; fin_cases i <;>
    (simp only [Prod.mk.injEq] at ht; rw [ht.1, ht.2.1, ht.2.2.1, ht.2.2.2])

private lemma singleOrbit_rectInv_eval (n m : ℕ) [NeZero n] [NeZero m]
    {g : DihedralGroup 4} (hg1 : g ≠ 1) (hg2 : g ^ 2 = 1)
    (hR : Subgroup.zpowers g ≤ rectDihedral) (u : rectDihedral) (hu1 : u ≠ 1) (hu2 : u ^ 2 = 1)
    (hgu : (⟨g, hR (Subgroup.mem_zpowers g)⟩ : rectDihedral) ≠ u)
    (hsurj0 : ∀ d : rectDihedral, d = 1 ∨ d = u ∨ d = ⟨g, hR (Subgroup.mem_zpowers g)⟩ ∨
      d = u * ⟨g, hR (Subgroup.mem_zpowers g)⟩)
    (T : Type*) [Finite T] [MulAction (Subgroup.zpowers g)ᵐᵒᵖ T] (b : Bool) (k : ℕ)
    (hT : IsSingleOrbitType (Subgroup.zpowers g) T (if b then ⊤ else ⊥) k) :
    let T' := CanonicalOrbitTile rectDihedral (if b then ⊤ else Subgroup.zpowers u) k
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers g) hR)ᵐᵒᵖ (Tiling n m T)) =
      (fxptRG n m T' 1 + fxptRG n m T' ⟨g, hR (Subgroup.mem_zpowers g)⟩) / 2 ∧
      tileFixedCard T' (1 : rectDihedral) = (if b then k else 2 * k) ∧
      tileFixedCard T' (⟨g, hR (Subgroup.mem_zpowers g)⟩ : rectDihedral) =
        (if b then k else 0) := by
  classical
  dsimp only
  let gR : rectDihedral := ⟨g, hR (Subgroup.mem_zpowers g)⟩
  let S₁ : Subgroup rectDihedral := if b then ⊤ else Subgroup.zpowers u
  let T' := CanonicalOrbitTile rectDihedral S₁ k
  have hgR1 : gR ≠ 1 := sub_ne_one hg1
  have hgR2 : gR * gR = 1 := Subtype.ext (by simpa [sq] using hg2)
  have hmem : ∀ r : Subgroup.zpowers g, Subgroup.inclusion hR r ∈ S₁ ↔
      r ∈ (if b then (⊤ : Subgroup (Subgroup.zpowers g)) else ⊥) := by
    rintro ⟨x, hx⟩; rcases (mem_zpowers_of_sq_eq_one hg2).mp hx with rfl | rfl
    · change (1 : rectDihedral) ∈ S₁ ↔ (1 : Subgroup.zpowers g) ∈ _
      simp only [Subgroup.one_mem]
    · change (⟨x, hR hx⟩ : rectDihedral) ∈ S₁ ↔ (⟨x, hx⟩ : Subgroup.zpowers x) ∈ _
      cases b <;> dsimp only [S₁]
      · simp only [Bool.false_eq_true, ↓reduceIte, mem_zpowers_of_sq_eq_one hu2, Subgroup.mem_bot]
        exact ⟨fun h ↦ absurd h (by rintro (h1 | h2); exacts [hgR1 h1, hgu h2]),
          fun h ↦ absurd h (sub_ne_one hg1)⟩
      · simp only [↓reduceIte, Subgroup.mem_top]
  have hsurj : ∀ d : rectDihedral, ∃ r : Subgroup.zpowers g, d * Subgroup.inclusion hR r ∈ S₁ := by
    intro d; rcases hsurj0 d with rfl | rfl | rfl | rfl
    · exact ⟨1, by simp⟩
    · exact ⟨1, by cases b <;> simp [S₁, Subgroup.mem_zpowers]⟩
    · exact ⟨⟨g, Subgroup.mem_zpowers _⟩, by change gR * gR ∈ S₁; rw [hgR2]; exact S₁.one_mem⟩
    · exact ⟨⟨g, Subgroup.mem_zpowers _⟩, by
        change (u * gR) * gR ∈ S₁; rw [mul_assoc, hgR2, mul_one]
        cases b <;> simp [S₁, Subgroup.mem_zpowers]⟩
  have heq := singleOrbit_tiling_eq_lift (n := n) (m := m)
    (G := RectGridGroup (Subgroup.zpowers g) hR) RectGridGroup.mulEquiv.toMonoidHom
    (Subgroup.inclusion hR) S₁ hT hmem hsurj
  let eG := fin2EquivZpowers g hg1 hg2
  let _ : Fintype (Subgroup.zpowers g) := Fintype.ofEquiv (Fin 2) eG
  have hm := rectGrid_orbit_count_mul n m T' (Subgroup.zpowers g) hR; dsimp only at heq hm
  rw [show Nat.card (Subgroup.zpowers g) = 2 from (Nat.card_congr eG).symm.trans (by simp),
    ← Equiv.sum_comp eG, Fin.sum_univ_two] at hm
  simp only [eG, fin2EquivZpowers, Equiv.coe_fn_mk] at hm
  have hc4 : Nat.card rectDihedral = 4 := by rw [Nat.card_eq_fintype_card, card_rectDihedral]
  have hcu : Nat.card (Subgroup.zpowers u) = 2 :=
    (Nat.card_congr (fin2EquivZpowers u hu1 hu2)).symm.trans (by simp)
  have hct : Nat.card (⊤ : Subgroup rectDihedral) = 4 :=
    (Nat.card_congr Subgroup.topEquiv.toEquiv).trans hc4
  have ht := singleOrbit_comm_t rect_comm (isSingleOrbitType_canonicalOrbitTile rectDihedral S₁ k)
  refine ⟨heq.trans (Nat.eq_div_of_mul_eq_left (by decide : 2 ≠ 0) hm), ?_, ?_⟩
  · change tileFixedCard T' (1 : rectDihedral) = _; rw [ht 1, hc4]; revert hT; cases b <;> intro _
    · have hS : S₁ = Subgroup.zpowers u := rfl
      rw [hS, ite_eq_left_iff.mpr fun h ↦ absurd (Subgroup.one_mem _) h, hcu]; simp; omega
    · have hS : S₁ = ⊤ := rfl
      rw [hS, ite_eq_left_iff.mpr fun h ↦ absurd (Subgroup.mem_top _) h, hct]; simp
  · change tileFixedCard T' gR = _; rw [ht gR, hc4]; revert hT; cases b <;> intro _
    · have hS : S₁ = Subgroup.zpowers u := rfl; rw [hS]; simp only [Bool.false_eq_true, ↓reduceIte]
      exact ite_eq_right_iff.mpr fun h ↦ by
        rcases (mem_zpowers_of_sq_eq_one hu2).mp h with h1 | h2
        exacts [absurd h1 hgR1, absurd h2 hgu]
    · have hS : S₁ = ⊤ := rfl
      rw [hS, ite_eq_left_iff.mpr fun h ↦ absurd (Subgroup.mem_top _) h, hct]; simp

private lemma singleOrbit_rectFlipH_eval (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction (Subgroup.zpowers flipH)ᵐᵒᵖ T] (b : Bool) (k : ℕ)
    (hT : IsSingleOrbitType (Subgroup.zpowers flipH) T (if b then ⊤ else ⊥) k) :
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling n m T)) =
      rectFlipHEval (if b then k else 2 * k) (if b then k else 0) n m := by
  have ⟨h1, h2, h3⟩ := singleOrbit_rectInv_eval n m (ne_one_d8 (by decide)) flipH_sq
    zpowers_flipH_le_rectDihedral rectRot180 (sub_ne_one (ne_one_d8 (by decide)))
    (by rw [sq, rectRot180_mul_self]) (sub_ne_sub (by decide)) (fun d ↦ by
      have hm : rectRot180 * (⟨flipH, zpowers_flipH_le_rectDihedral
          (Subgroup.mem_zpowers flipH)⟩ : rectDihedral) = rectFlipV := Subtype.ext (by decide)
      rcases rectDihedral_cases d with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inl rfl), Or.inr (Or.inr (Or.inl rfl)),
        Or.inr (Or.inr (Or.inr hm.symm))]) T b k hT
  change _ = (fxptRG n m _ 1 + fxptRG n m _ rectFlipH) / 2 at h1
  change tileFixedCard _ rectFlipH = _ at h3; rw [h1, fxptRG_one, fxptRG_rectFlipH, h2, h3]; rfl

private lemma singleOrbit_rectRot180_eval (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction (Subgroup.zpowers rot180)ᵐᵒᵖ T] (b : Bool) (k : ℕ)
    (hT : IsSingleOrbitType (Subgroup.zpowers rot180) T (if b then ⊤ else ⊥) k) :
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers rot180) zpowers_rot180_le_rectDihedral)ᵐᵒᵖ (Tiling n m T)) =
      rectRot180Eval (if b then k else 2 * k) (if b then k else 0) n m := by
  have ⟨h1, h2, h3⟩ := singleOrbit_rectInv_eval n m (ne_one_d8 (by decide)) rot180_sq
    zpowers_rot180_le_rectDihedral rectFlipH (sub_ne_one (ne_one_d8 (by decide)))
    (by rw [sq, rectFlipH_mul_self]) (sub_ne_sub (by decide)) (fun d ↦ by
      have hm : rectFlipH * (⟨rot180, zpowers_rot180_le_rectDihedral
          (Subgroup.mem_zpowers rot180)⟩ : rectDihedral) = rectFlipV := Subtype.ext (by decide)
      rcases rectDihedral_cases d with rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, Or.inr (Or.inr (Or.inl rfl)), Or.inr (Or.inl rfl),
        Or.inr (Or.inr (Or.inr hm.symm))]) T b k hT
  change _ = (fxptRG n m _ 1 + fxptRG n m _ rectRot180) / 2 at h1
  change tileFixedCard _ rectRot180 = _ at h3; rw [h1, fxptRG_one, fxptRG_rectRot180, h2, h3]; rfl

/-- Closed-form count and $6 \times 6$ table of $n \times m$ rectangular grid tilings modulo
`rectDihedral` by two fully symmetric tile orbits. -/
theorem prop_nXmGrid_rr_f_rr_f (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T ⊤ 2) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectD4Eval 2 2 2 2 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦ rectD4Eval 2 2 2 2 (i.1 + 1) (j.1 + 1)) =
      [[2, 3, 6, 10, 20, 36], [3, 7, 24, 76, 288, 1072], [6, 24, 168, 1120, 8640, 66816],
       [10, 76, 1120, 16576, 263680, 4197376], [20, 288, 8640, 263680, 8407040, 268517376],
       [36, 1072, 66816, 4197376, 268517376, 17180065792]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectD4_eval n m T 0 2 hT, by decide⟩

/-- Closed-form count and $6 \times 6$ table of $n \times m$ rectangular grid tilings modulo
`rectDihedral` by a single tile orbit with horizontal-reflection stabilizer $\langle f \rangle$. -/
theorem prop_nXmGrid_rr_f_f (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectFlipH) 1) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectD4Eval 2 0 2 0 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦ rectD4Eval 2 0 2 0 (i.1 + 1) (j.1 + 1)) =
      [[1, 3, 4, 10, 16, 36], [2, 7, 20, 76, 272, 1072], [3, 24, 144, 1120, 8448, 66816],
       [6, 76, 1056, 16576, 262656, 4197376], [10, 288, 8320, 263680, 8396800, 268517376],
       [20, 1072, 65792, 4197376, 268451840, 17180065792]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectD4_eval n m T 1 1 hT, by decide⟩

/-- For a single tile orbit with vertical-reflection stabilizer $\langle r^2 f \rangle \le D_4$,
the $n \times m$ rectangular grid tiling count modulo `rectDihedral` equals the $(m, n)$ transpose
`rectD4Eval 2 0 2 0 m n` of the $\langle f \rangle$-stabilizer count. -/
theorem prop_nXmGrid_rr_f_rrf_transpose (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectFlipV) 1)
    (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectD4Eval 2 0 2 0 m n := by
  classical
  have hm := rectGrid_orbit_count_mul n m T rectDihedral le_rfl; dsimp only at hm
  rw [Nat.card_eq_fintype_card (α := rectDihedral), card_rectDihedral,
    ← Equiv.sum_comp fin4EquivRect, Fin.sum_univ_four] at hm
  simp only [fin4EquivRect, fin4EquivOfCases, Equiv.coe_fn_mk] at hm
  change _ * 4 = fxptRG n m T 1 + fxptRG n m T rectRot180 +
    fxptRG n m T rectFlipH + fxptRG n m T rectFlipV at hm
  rw [fxptRG_one, fxptRG_rectRot180, fxptRG_rectFlipH, fxptRG_rectFlipV] at hm
  have hrect : Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
      rectD4Eval (tileFixedCard T (1 : rectDihedral)) (tileFixedCard T rectRot180)
        (tileFixedCard T rectFlipH) (tileFixedCard T rectFlipV) n m :=
    Nat.eq_div_of_mul_eq_left (by decide) hm
  have ht := singleOrbit_klein_four_tileFixedCard rect_comm
    (by rw [Nat.card_eq_fintype_card, card_rectDihedral])
    (a := rectFlipV) (b := rectRot180) (c := rectFlipH)
    (by rw [sq, rectFlipV_mul_self]) (by rw [sq, rectRot180_mul_self])
    (ne_d8_triple (by decide) (by decide) (by decide) (by decide) (by decide) (by decide)) 1 1 hT
  simp only [Prod.mk.injEq] at ht
  rw [hrect, ht.1, ht.2.2.1, ht.2.2.2, ht.2.1]
  unfold rectD4Eval
  rw [mul_comm n m]
  congr 1
  ring

/-- Closed-form count and $6 \times 6$ table of $n \times m$ rectangular grid tilings modulo
`rectDihedral` by a single tile orbit with $180^\circ$-rotation stabilizer
$\langle r^2 \rangle$. -/
theorem prop_nXmGrid_rr_f_rr (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectRot180) 1) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectD4Eval 2 2 0 0 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦ rectD4Eval 2 2 0 0 (i.1 + 1) (j.1 + 1)) =
      [[1, 2, 3, 6, 10, 20], [2, 7, 20, 76, 272, 1072], [3, 20, 136, 1056, 8256, 65792],
       [6, 76, 1056, 16576, 262656, 4197376], [10, 272, 8256, 262656, 8390656, 268451840],
       [20, 1072, 65792, 4197376, 268451840, 17180065792]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectD4_eval n m T 2 1 hT, by decide⟩

/-- Main-diagonal symmetry $(n, m) \leftrightarrow (m, n)$ for $n \times m$ rectangular grid
tilings modulo `rectDihedral` by a single $\langle r^2 \rangle$-stabilized tile orbit. -/
theorem prop_nXmGrid_rr_f_rr_symm (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectRot180) 1)
    (n m : ℕ) [NeZero n] [NeZero m] :
    rectD4Eval 2 2 0 0 n m = rectD4Eval 2 2 0 0 m n ∧
      Nat.card (MulAction.orbitRel.Quotient
        (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
      Nat.card (MulAction.orbitRel.Quotient
        (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling m n T)) := by
  have hsymm : rectD4Eval 2 2 0 0 n m = rectD4Eval 2 2 0 0 m n := by
    unfold rectD4Eval
    rw [mul_comm n m]
    congr 1
    ring
  refine ⟨hsymm, ?_⟩
  rw [(prop_nXmGrid_rr_f_rr T hT).1 n m, (prop_nXmGrid_rr_f_rr T hT).1 m n, hsymm]

/-- Closed-form count and $6 \times 5$ table of $n \times m$ rectangular grid tilings modulo
`rectDihedral` by a single free tile orbit. -/
theorem prop_nXmGrid_rr_f_id (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T ⊥ 1) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectD4Eval 4 0 0 0 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 5 ↦ rectD4Eval 4 0 0 0 (i.1 + 1) (j.1 + 1)) =
      [[1, 6, 16, 72, 256], [6, 76, 1056, 16576, 262656],
       [16, 1056, 65536, 4196352, 268435456], [72, 16576, 4196352, 1073790976, 274878431232],
       [256, 262656, 268435456, 274878431232, 281474976710656],
       [1056, 4197376, 17180000256, 70368756760576, 288230376688582656]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectD4_eval n m T 3 1 hT, by decide⟩

/-- Closed-form count and $6 \times 6$ table of $n \times m$ rectangular grid tilings modulo
horizontal reflection $\langle f \rangle$ by two horizontal-reflection-invariant tile orbits. -/
theorem prop_nXmGrid_f_f_repaired (T : Type*) [Finite T] [MulAction (Subgroup.zpowers flipH)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers flipH) T ⊤ 2) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling n m T)) =
        rectFlipHEval 2 2 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦ rectFlipHEval 2 2 (i.1 + 1) (j.1 + 1)) =
      [[2, 4, 8, 16, 32, 64], [3, 10, 36, 136, 528, 2080], [6, 40, 288, 2176, 16896, 133120],
       [10, 136, 2080, 32896, 524800, 8390656], [20, 544, 16640, 526336, 16793600, 537001984],
       [36, 2080, 131328, 8390656, 536887296, 34359869440]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectFlipH_eval n m T true 2 hT, by decide⟩

/-- On two horizontal-reflection-invariant tile orbits, the numbers of $1 \times 2$ and
$3 \times 2$ rectangular grid tilings modulo $\langle f \rangle$ are $4 \neq 3$ and
$40 \neq 36$. -/
theorem counterexample_prop_nXmGrid_f_f :
    let T := CanonicalOrbitTile (Subgroup.zpowers flipH) ⊤ 2
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling 1 2 T)) =
        4 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling 1 2 T)) ≠
        3 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling 3 2 T)) =
        40 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling 3 2 T)) ≠
        36 := by
  intro T; have h := (prop_nXmGrid_f_f_repaired T
    (isSingleOrbitType_canonicalOrbitTile (Subgroup.zpowers flipH) ⊤ 2)).1
  have h12 : Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling 1 2 T)) =
      4 := by rw [h 1 2]; decide
  have h32 : Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling 3 2 T)) =
      40 := by rw [h 3 2]; decide
  exact ⟨h12, by omega, h32, by omega⟩

/-- Closed-form count and $6 \times 6$ table of $n \times m$ rectangular grid tilings modulo
horizontal reflection $\langle f \rangle$ by a single free tile orbit. -/
theorem prop_nXmGrid_f_id (T : Type*) [Finite T] [MulAction (Subgroup.zpowers flipH)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers flipH) T ⊥ 1) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral)ᵐᵒᵖ (Tiling n m T)) =
        rectFlipHEval 2 0 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦ rectFlipHEval 2 0 (i.1 + 1) (j.1 + 1)) =
      [[1, 2, 4, 8, 16, 32], [3, 10, 36, 136, 528, 2080], [4, 32, 256, 2048, 16384, 131072],
       [10, 136, 2080, 32896, 524800, 8390656], [16, 512, 16384, 524288, 16777216, 536870912],
       [36, 2080, 131328, 8390656, 536887296, 34359869440]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectFlipH_eval n m T false 1 hT, by decide⟩

/-- Closed-form count and $6 \times 6$ table of $n \times m$ rectangular grid tilings modulo
$180^\circ$ rotation $\langle r^2 \rangle$ by two $180^\circ$-rotation-invariant tile orbits. -/
theorem prop_nXmGrid_rr_rr (T : Type*) [Finite T] [MulAction (Subgroup.zpowers rot180)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers rot180) T ⊤ 2) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers rot180) zpowers_rot180_le_rectDihedral)ᵐᵒᵖ (Tiling n m T)) =
        rectRot180Eval 2 2 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦ rectRot180Eval 2 2 (i.1 + 1) (j.1 + 1)) =
      [[2, 3, 6, 10, 20, 36], [3, 10, 36, 136, 528, 2080], [6, 36, 272, 2080, 16512, 131328],
       [10, 136, 2080, 32896, 524800, 8390656], [20, 528, 16512, 524800, 16781312, 536887296],
       [36, 2080, 131328, 8390656, 536887296, 34359869440]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectRot180_eval n m T true 2 hT, by decide⟩

/-- Closed-form count and $6 \times 6$ table of $n \times m$ rectangular grid tilings modulo
$180^\circ$ rotation $\langle r^2 \rangle$ by a single free tile orbit. -/
theorem prop_nXmGrid_rr_id (T : Type*) [Finite T] [MulAction (Subgroup.zpowers rot180)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers rot180) T ⊥ 1) :
    (∀ (n m : ℕ) [NeZero n] [NeZero m], Nat.card (MulAction.orbitRel.Quotient
      (RectGridGroup (Subgroup.zpowers rot180) zpowers_rot180_le_rectDihedral)ᵐᵒᵖ (Tiling n m T)) =
        rectRot180Eval 2 0 n m) ∧
    (List.ofFn fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦ rectRot180Eval 2 0 (i.1 + 1) (j.1 + 1)) =
      [[1, 3, 4, 10, 16, 36], [3, 10, 36, 136, 528, 2080], [4, 36, 256, 2080, 16384, 131328],
       [10, 136, 2080, 32896, 524800, 8390656], [16, 528, 16384, 524800, 16777216, 536887296],
       [36, 2080, 131328, 8390656, 536887296, 34359869440]] :=
  ⟨fun n m _ _ ↦ singleOrbit_rectRot180_eval n m T false 1 hT, by decide⟩

/-- Exact orbit counts for all eight small rectangular-grid tiling configurations on
$2 \times 3$, $3 \times 2$, and $2 \times 2$ grids across $D_4$, $\langle f \rangle$, and
$\langle r^2 \rangle$ for single-orbit-type canonical tile sets. -/
theorem illustrations_B_1_counts :
    let gc (n m : ℕ) (R : Subgroup (DihedralGroup 4)) (hR : R ≤ rectDihedral)
        (S₀ : Subgroup R) (k : ℕ) :=
      Nat.card (MulAction.orbitRel.Quotient (RectGridGroup R hR)ᵐᵒᵖ
        (Tiling n m (CanonicalOrbitTile R S₀ k)))
    gc 2 3 rectDihedral le_rfl ⊤ 2 = 24 ∧
    gc 3 2 rectDihedral le_rfl (Subgroup.zpowers rectFlipH) 1 = 24 ∧
    gc 3 2 rectDihedral le_rfl (Subgroup.zpowers rectRot180) 1 = 20 ∧
    gc 2 2 rectDihedral le_rfl ⊥ 1 = 76 ∧
    gc 3 2 (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral ⊤ 2 = 40 ∧
    gc 3 2 (Subgroup.zpowers flipH) zpowers_flipH_le_rectDihedral ⊥ 1 = 32 ∧
    gc 3 2 (Subgroup.zpowers rot180) zpowers_rot180_le_rectDihedral ⊤ 2 = 36 ∧
    gc 2 2 (Subgroup.zpowers rot180) zpowers_rot180_le_rectDihedral ⊥ 1 = 10 := by
  dsimp only; let w := isSingleOrbitType_canonicalOrbitTile
  exact ⟨((prop_nXmGrid_rr_f_rr_f _ (w _ _ _)).1 2 3).trans (by decide),
    ((prop_nXmGrid_rr_f_f _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmGrid_rr_f_rr _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmGrid_rr_f_id _ (w _ _ _)).1 2 2).trans (by decide),
    ((prop_nXmGrid_f_f_repaired _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmGrid_f_id _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmGrid_rr_rr _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmGrid_rr_id _ (w _ _ _)).1 2 2).trans (by decide)⟩

end Papers.arxiv_2311_13072
