module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Peter Kagey, William Keehn, "Counting
   tilings of the $n \times m$ grid, cylinder, and torus", arXiv:2311.13072 (v1),
   https://arxiv.org/abs/2311.13072v1. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2311_13072.Cylinder
public import Papers.arxiv_2311_13072.OrbitClassification

import Mathlib.GroupTheory.Index

/-!
# Cylinder Tiling Sequences and Illustrations (Appendices A.3 and B.3)

This module formalizes Appendices A.3 and B.3 of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v1`), under
standard Lean axioms:

1. **Closed-form fixed-point evaluators and canonical-witness reductions** (`cylFxptOne`,
   `cylFxptRot180`, `cylFxptFlipH`, `cylFxptFlipV`), reducing any finite right $R$-set $T$
   satisfying `IsSingleOrbitType R T S₀ k` to `CanonicalOrbitTile R S₀ k` via
   `card_tiling_quotient_eq_canonicalOrbitTile`.
2. **All 12 cylinder tiling sequence propositions** (`prop_nXmCyl_rr_f_rr_f` through
   `prop_nXmCyl_id_id`), proving both the closed-form $\mathbb{N}$ formula for all positive
   dimensions $n, m$ and exact agreement on every entry of the published tables.
3. **All 12 cylinder illustration counts and the $2 \times 2$ caption discrepancy**
   (`counterexample_illus_nXmCyl_rr_f_id_2x2`, `illustrations_B_3_counts`).

## Main declarations

- `Papers.arxiv_2311_13072.cylFxptOne`, `Papers.arxiv_2311_13072.cylFxptRot180`,
  `Papers.arxiv_2311_13072.cylFxptFlipH`, `Papers.arxiv_2311_13072.cylFxptFlipV`: closed-form
  arithmetic evaluators for $\mathrm{fxpt}^{\mathrm{C}}_g(n, m)$ ($g \in D_4$).
- `Papers.arxiv_2311_13072.cylCountD4D4`, `Papers.arxiv_2311_13072.cylCountD4FlipH`,
  `Papers.arxiv_2311_13072.cylCountD4FlipV`, `Papers.arxiv_2311_13072.cylCountD4Rot180`,
  `Papers.arxiv_2311_13072.cylCountD4Bot`, `Papers.arxiv_2311_13072.cylCountFlipHFlipH`,
  `Papers.arxiv_2311_13072.cylCountFlipHBot`, `Papers.arxiv_2311_13072.cylCountFlipVFlipV`,
  `Papers.arxiv_2311_13072.cylCountFlipVBot`, `Papers.arxiv_2311_13072.cylCountRot180Rot180`,
  `Papers.arxiv_2311_13072.cylCountRot180Bot`, `Papers.arxiv_2311_13072.cylCountBotBot`:
  closed-form cylinder tiling counts for each single-orbit symmetry regime.
- `Papers.arxiv_2311_13072.prop_nXmCyl_rr_f_rr_f`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rr_f_f`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rr_f_rrf`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rr_f_rr`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rr_f_id`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_f_f`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_f_id`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rrf_rrf`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rrf_id`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rr_rr`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_rr_id`,
  `Papers.arxiv_2311_13072.prop_nXmCyl_id_id`: all 12 cylinder tiling propositions and table
  verifications.
- `Papers.arxiv_2311_13072.counterexample_illus_nXmCyl_rr_f_id_2x2`,
  `Papers.arxiv_2311_13072.illustrations_B_3_counts`: cylinder illustration counts and the
  $2 \times 2$ caption counterexample.

## Source correspondence

- `Subsections/Tables/nXmCyl.tex` (`arXiv:2311.13072v1`):
  - Proposition A.3.1.1, OEIS A368253 (`nXmCyl.tex:21-48`):
    `cylCountD4D4`, `prop_nXmCyl_rr_f_rr_f`.
  - Proposition A.3.1.2, OEIS A368254 (`nXmCyl.tex:49-73`):
    `cylCountD4FlipH`, `prop_nXmCyl_rr_f_f`.
  - Proposition A.3.1.3, OEIS A368255 (`nXmCyl.tex:74-98`):
    `cylCountD4FlipV`, `prop_nXmCyl_rr_f_rrf`.
  - Proposition A.3.1.4, OEIS A368256 (`nXmCyl.tex:99-123`):
    `cylCountD4Rot180`, `prop_nXmCyl_rr_f_rr`.
  - Proposition A.3.1.5, OEIS A368257 (`nXmCyl.tex:124-147`):
    `cylCountD4Bot`, `prop_nXmCyl_rr_f_id`.
  - Proposition A.3.2.1, OEIS A368258 (`nXmCyl.tex:149-177`):
    `cylCountFlipHFlipH`, `prop_nXmCyl_f_f`.
  - Proposition A.3.2.2, OEIS A368259 (`nXmCyl.tex:178-206`):
    `cylCountFlipHBot`, `prop_nXmCyl_f_id`.
  - Proposition A.3.3.1, OEIS A368260 (`nXmCyl.tex:208-235`):
    `cylCountFlipVFlipV`, `prop_nXmCyl_rrf_rrf`.
  - Proposition A.3.3.2, OEIS A368261 (`nXmCyl.tex:236-263`):
    `cylCountFlipVBot`, `prop_nXmCyl_rrf_id`.
  - Proposition A.3.4.1, OEIS A368262 (`nXmCyl.tex:265-292`):
    `cylCountRot180Rot180`, `prop_nXmCyl_rr_rr`.
  - Proposition A.3.4.2, OEIS A368263 (`nXmCyl.tex:293-320`):
    `cylCountRot180Bot`, `prop_nXmCyl_rr_id`.
  - Proposition A.3.5.1, OEIS A368264 (`nXmCyl.tex:322-346`):
    `cylCountBotBot`, `prop_nXmCyl_id_id`.
- `Subsections/AppendixIllustrations/nXmCyl.tex`
  (`arXiv:2311.13072v1`, `nXmCyl.tex:1-94`, Illustrations B.3.1.1–B.3.5.1):
  `counterexample_illus_nXmCyl_rr_f_id_2x2`, `illustrations_B_3_counts`.

## Formalization Notes

In Appendix B.3, Illustration B.3.1.5 (`arXiv:2311.13072v1`,
`Subsections/AppendixIllustrations/nXmCyl.tex:35-41`), the caption
states that there are $20$ tilings of the $2 \times 2$ cylinder up to $D_4 = \langle r^2, f \rangle$
when $\mathcal{O}^{D_4}_{\mathbbm{1}} = 1$, whereas Proposition A.3.1.5 (row $2$, column $2$ of
OEIS A368257) gives $44$. We verify $44 \neq 20$ in `counterexample_illus_nXmCyl_rr_f_id_2x2` and
record the repaired count $44$ in `illustrations_B_3_counts`.
See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### Closed-Form Fixed-Point Arithmetic and Subgroup Retraction Reduction -/

private lemma card_cyl_quotient_eq_canonical {n m : ℕ} {R : Subgroup (DihedralGroup 4)}
    {hR : R ≤ rectDihedral} {T : Type*} [Finite T] [MulAction Rᵐᵒᵖ T]
    (S₀ : Subgroup R) (k : ℕ) (hT : IsSingleOrbitType R T S₀ k) :
    Nat.card (MulAction.orbitRel.Quotient (CylGroup n R hR)ᵐᵒᵖ (Tiling n m T)) =
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n R hR)ᵐᵒᵖ
        (Tiling n m (CanonicalOrbitTile R S₀ k))) :=
  card_tiling_quotient_eq_canonicalOrbitTile (G := CylGroup n R hR) SemidirectProduct.rightHom hT

/-- Closed-form arithmetic evaluator for $\mathrm{fxpt}^{\mathrm{C}}_{\mathrm{id}}(n, m) =
\sum_{d \mid n} \varphi(d) t_1^{nm/d}$. -/
def cylFxptOne (n m t₁ : ℕ) : ℕ := ∑ d ∈ n.divisors, Nat.totient d * t₁ ^ (n * m / d)

/-- Closed-form arithmetic evaluator for $\mathrm{fxpt}^{\mathrm{C}}_{r^2}(n, m)$ in terms of
$t_1 = t_{\mathrm{id}}$ and $t_{\mathrm{rot}} = t_{r^2}$. -/
def cylFxptRot180 (n m t₁ tRot : ℕ) : ℕ :=
  if m % 2 = 0 then n * t₁ ^ (n * m / 2)
  else if n % 2 = 0 then
    (n / 2) * t₁ ^ (n * m / 2) + (n / 2) * t₁ ^ ((n * m - 2) / 2) * tRot ^ 2
  else n * t₁ ^ ((n * m - 1) / 2) * tRot

/-- Closed-form arithmetic evaluator for $\mathrm{fxpt}^{\mathrm{C}}_f(n, m)$ in terms of
$t_1 = t_{\mathrm{id}}$ and $t_f$. -/
def cylFxptFlipH (n m t₁ tf : ℕ) : ℕ :=
  if n % 2 = 0 then
    (n / 2) * t₁ ^ (n * m / 2) + (n / 2) * t₁ ^ ((n * m - 2 * m) / 2) * tf ^ (2 * m)
  else n * t₁ ^ ((n * m - m) / 2) * tf ^ m

/-- Closed-form arithmetic evaluator for $\mathrm{fxpt}^{\mathrm{C}}_{r^2 f}(n, m)$ in terms of
$t_1 = t_{\mathrm{id}}$ and $t_{fv} = t_{r^2 f}$. -/
def cylFxptFlipV (n m t₁ tfv : ℕ) : ℕ :=
  if m % 2 = 0 then ∑ d ∈ n.divisors, Nat.totient d * t₁ ^ (n * m / Nat.lcm d 2)
  else ∑ d ∈ n.divisors,
    Nat.totient d * t₁ ^ ((n * m - n) / Nat.lcm d 2) * (if d % 2 = 0 then t₁ else tfv) ^ (n / d)

private lemma cylSeq_fxptCyl_one_eq (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptCyl n m T 1 = cylFxptOne n m (tileFixedCard T (1 : rectDihedral)) := fxptCyl_one n m T

private lemma cylSeq_fxptCyl_rot180_eq (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptCyl n m T rectRot180 =
      cylFxptRot180 n m (tileFixedCard T (1 : rectDihedral)) (tileFixedCard T rectRot180) := by
  unfold cylFxptRot180; split_ifs with hm hn
  · exact fxptCyl_rectRot180_even_m n m T (Nat.even_iff.mpr hm)
  · exact fxptCyl_rectRot180_odd_m_even_n n m T (Nat.odd_iff.mpr (by omega)) (Nat.even_iff.mpr hn)
  · exact fxptCyl_rectRot180_odd_m_odd_n n m T
      (Nat.odd_iff.mpr (by omega)) (Nat.odd_iff.mpr (by omega))

private lemma cylSeq_fxptCyl_flipH_eq (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptCyl n m T rectFlipH =
      cylFxptFlipH n m (tileFixedCard T (1 : rectDihedral)) (tileFixedCard T rectFlipH) := by
  unfold cylFxptFlipH; split_ifs with hn
  · exact fxptCyl_rectFlipH_even_n n m T (Nat.even_iff.mpr hn)
  · exact fxptCyl_rectFlipH_odd_n n m T (Nat.odd_iff.mpr (by omega))

private lemma cylSeq_fxptCyl_flipV_eq (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptCyl n m T rectFlipV =
      cylFxptFlipV n m (tileFixedCard T (1 : rectDihedral)) (tileFixedCard T rectFlipV) := by
  unfold cylFxptFlipV; split_ifs with hm
  · exact fxptCyl_rectFlipV_even_m n m T (Nat.even_iff.mpr hm)
  · rw [fxptCyl_rectFlipV_odd_m n m T (Nat.odd_iff.mpr (by omega))]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    congr 2; split_ifs with hd
    · rcases Nat.even_iff.mpr hd with ⟨q, rfl⟩
      rw [← two_mul, pow_mul, sq, rectFlipV_mul_self, one_pow]
    · rcases Nat.odd_iff.mpr (by omega : d % 2 = 1) with ⟨q, rfl⟩
      rw [pow_add, pow_mul, sq, rectFlipV_mul_self, one_pow, one_mul, pow_one]

private lemma cylSeq_fixed_iff_mem {R : Type*} [Group R] (hcomm : ∀ a b : R, a * b = b * a)
    (S₀ : Subgroup R) (k : ℕ) (r : R) (p : CanonicalOrbitTile R S₀ k) :
    MulOpposite.op r • p = p ↔ r ∈ S₀ := by
  rcases p with ⟨i, q⟩; refine QuotientGroup.induction_on q fun a ↦ ?_
  change (i, ((MulOpposite.op r * a : Rᵐᵒᵖ) : Rᵐᵒᵖ ⧸ S₀.op)) =
    (i, (a : Rᵐᵒᵖ ⧸ S₀.op)) ↔ r ∈ S₀
  rw [Prod.mk.injEq, and_iff_right rfl, QuotientGroup.eq]
  change ((MulOpposite.op r * a)⁻¹ * a).unop ∈ S₀ ↔ r ∈ S₀
  have heq : ((MulOpposite.op r * a)⁻¹ * a).unop = r⁻¹ := by
    rw [mul_inv_rev, mul_assoc, MulOpposite.unop_mul, MulOpposite.unop_mul,
      MulOpposite.unop_inv, MulOpposite.unop_inv, MulOpposite.unop_op,
      hcomm a.unop r⁻¹, mul_assoc, mul_inv_cancel, mul_one]
  rw [heq, inv_mem_iff]

private lemma cylSeq_tileFixedCard_of_mem {R : Type*} [Group R] [Finite R]
    (hcomm : ∀ a b : R, a * b = b * a) (S₀ : Subgroup R) (k : ℕ) {r : R} (hr : r ∈ S₀) :
    tileFixedCard (CanonicalOrbitTile R S₀ k) r = k * (Nat.card R / Nat.card S₀) := by
  rw [tileFixedCard_def]
  have hall (p : CanonicalOrbitTile R S₀ k) :
      p ∈ MulAction.fixedBy (CanonicalOrbitTile R S₀ k) (MulOpposite.op r) :=
    (cylSeq_fixed_iff_mem hcomm S₀ k r p).mpr hr
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv hall)]
  change Nat.card (Fin k × (Rᵐᵒᵖ ⧸ S₀.op)) = k * (Nat.card R / Nat.card S₀)
  rw [Nat.card_prod, Nat.card_fin]; congr 1
  have hidx : Nat.card (Rᵐᵒᵖ ⧸ S₀.op) * Nat.card S₀.op = Nat.card Rᵐᵒᵖ := S₀.op.index_mul_card
  have hScard : Nat.card S₀.op = Nat.card S₀ := Nat.card_congr
    { toFun := fun x ↦ ⟨x.1.unop, x.2⟩, invFun := fun y ↦ ⟨.op y.1, y.2⟩
      left_inv := fun _ ↦ rfl, right_inv := fun _ ↦ rfl }
  rw [Nat.card_congr MulOpposite.opEquiv.symm, hScard] at hidx
  exact Nat.eq_div_of_mul_eq_left (Nat.card_pos (α := S₀)).ne' hidx

private lemma cylSeq_tileFixedCard_of_not_mem {R : Type*} [Group R]
    (hcomm : ∀ a b : R, a * b = b * a) (S₀ : Subgroup R) (k : ℕ) {r : R} (hr : r ∉ S₀) :
    tileFixedCard (CanonicalOrbitTile R S₀ k) r = 0 := by
  rw [tileFixedCard_def]
  exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨p, hp⟩ ↦
    hr ((cylSeq_fixed_iff_mem hcomm S₀ k r p).mp hp)⟩)

private lemma cylSeq_mulAction_ext {G X : Type*} [Monoid G] {m₁ m₂ : MulAction G X}
    (h : ∀ (g : G) (x : X), @SMul.smul G X m₁.toSMul g x = @SMul.smul G X m₂.toSMul g x) :
    m₁ = m₂ := by cases m₁; cases m₂; congr 1; ext g x; exact h g x

private lemma cylSeq_card_cylGroup_of_retraction (n m : ℕ) [NeZero n] [NeZero m]
    (R : Subgroup (DihedralGroup 4)) [Fintype R] (hR : R ≤ rectDihedral)
    (ρ : rectDihedral →* R) (hρ : ∀ g : R, ρ ⟨g.1, hR g.2⟩ = g)
    (T : Type*) [Finite T] [instR : MulAction Rᵐᵒᵖ T] :
    Nat.card (MulAction.orbitRel.Quotient (CylGroup n R hR)ᵐᵒᵖ (Tiling n m T)) =
      (∑ g : R, @fxptCyl n m _ T (MulAction.compHom T ρ.op) ⟨g.1, hR g.2⟩) /
        (Nat.card R * n) := by
  let instD4 : MulAction rectDihedralᵐᵒᵖ T := MulAction.compHom T ρ.op
  let instRes : MulAction Rᵐᵒᵖ T := by
    let _ := instD4; exact MulAction.compHom T (Subgroup.inclusion hR).op
  have haux : (let _ : MulAction Rᵐᵒᵖ T := instRes
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n R hR)ᵐᵒᵖ (Tiling n m T))) =
      (∑ g : R, @fxptCyl n m _ T instD4 ⟨g.1, hR g.2⟩) / (Nat.card R * n) := by
    let _ : MulAction Rᵐᵒᵖ T := instRes
    have hmul := @cyl_orbit_count_mul n m _ _ T _ instD4 R _ hR; dsimp only at hmul ⊢
    rw [mul_comm n (Nat.card R)] at hmul
    exact Nat.eq_div_of_mul_eq_left (Nat.mul_pos Nat.card_pos (NeZero.pos n)).ne' hmul
  have hinst : instRes = instR := cylSeq_mulAction_ext fun x t ↦ by
    change @SMul.smul Rᵐᵒᵖ T instR.toSMul (MulOpposite.op (ρ ⟨x.unop.1, hR x.unop.2⟩)) t =
      @SMul.smul Rᵐᵒᵖ T instR.toSMul x t
    rw [hρ x.unop, MulOpposite.op_unop]
  rwa [hinst] at haux

private def boolEquivZpowers {G : Type*} [Group G] [DecidableEq G] {u : G}
    (hu2 : u * u = 1) (hu1 : (1 : G) ≠ u) : Bool ≃ Subgroup.zpowers u :=
  have hmem (x : G) : x ∈ Subgroup.zpowers u → x = 1 ∨ x = u := fun ⟨k, hk⟩ ↦ by
    subst hk; change u ^ k = 1 ∨ u ^ k = u
    have hsq : u ^ 2 = 1 := by rw [sq, hu2]
    rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · left; rw [show q + q = 2 * q by omega, zpow_mul, zpow_ofNat, hsq, one_zpow]
    · right; rw [zpow_add, zpow_mul, zpow_ofNat, hsq, one_zpow, one_mul, zpow_one]
  { toFun := fun b ↦ if b then ⟨u, Subgroup.mem_zpowers u⟩ else 1
    invFun := fun x ↦ decide (x.1 = u)
    left_inv := fun b ↦ by cases b <;> simp [hu1]
    right_inv := fun ⟨x, hx⟩ ↦ by
      rcases hmem x hx with rfl | hxu
      · exact Subtype.ext (by simp [hu1])
      · subst hxu; exact Subtype.ext (by simp) }

private lemma cylSeq_zpowers_order_two {G : Type*} [Group G] {u : G}
    (hu2 : u * u = 1) (hu1 : (1 : G) ≠ u) :
    (∀ x : G, x ∈ Subgroup.zpowers u ↔ x = 1 ∨ x = u) ∧ Nat.card (Subgroup.zpowers u) = 2 := by
  classical
  let e := boolEquivZpowers hu2 hu1
  refine ⟨fun x ↦ ⟨fun hx ↦ ?_, fun h ↦ h.elim (· ▸ Subgroup.one_mem _)
    (· ▸ Subgroup.mem_zpowers u)⟩, by rw [← Nat.card_congr e]; simp⟩
  have heq := congrArg Subtype.val (e.apply_symm_apply ⟨x, hx⟩)
  cases h : e.symm ⟨x, hx⟩ <;> rw [h] at heq <;> dsimp [e, boolEquivZpowers] at heq
  · exact Or.inl heq.symm
  · exact Or.inr heq.symm

private lemma cylSeq_card_rectDihedral : Nat.card rectDihedral = 4 := by
  rw [Nat.card_eq_fintype_card, card_rectDihedral]

private lemma cylSeq_eval_rectDihedral (n m : ℕ) [NeZero n] [NeZero m]
    (S₀ : Subgroup rectDihedral) (k t₁ tRot tFH tFV : ℕ)
    (ht₁ : tileFixedCard (CanonicalOrbitTile rectDihedral S₀ k) (1 : rectDihedral) = t₁)
    (htRot : tileFixedCard (CanonicalOrbitTile rectDihedral S₀ k) rectRot180 = tRot)
    (htFH : tileFixedCard (CanonicalOrbitTile rectDihedral S₀ k) rectFlipH = tFH)
    (htFV : tileFixedCard (CanonicalOrbitTile rectDihedral S₀ k) rectFlipV = tFV)
    (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T S₀ k) :
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup n rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
      (cylFxptOne n m t₁ + cylFxptRot180 n m t₁ tRot +
        cylFxptFlipH n m t₁ tFH + cylFxptFlipV n m t₁ tFV) / (4 * n) := by
  rw [card_cyl_quotient_eq_canonical S₀ k hT,
    cylSeq_card_cylGroup_of_retraction n m rectDihedral le_rfl
      (MonoidHom.id rectDihedral) (fun _ ↦ rfl)]
  have huniv : (Finset.univ : Finset rectDihedral) = {1, rectRot180, rectFlipH, rectFlipV} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact rectDihedral_cases g
  change (∑ g : rectDihedral, fxptCyl n m (CanonicalOrbitTile rectDihedral S₀ k) g) /
    (Nat.card rectDihedral * n) = _
  rw [cylSeq_card_rectDihedral, huniv, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
    Finset.sum_insert (by decide), Finset.sum_singleton, cylSeq_fxptCyl_one_eq,
    cylSeq_fxptCyl_rot180_eq, cylSeq_fxptCyl_flipH_eq, cylSeq_fxptCyl_flipV_eq, ht₁, htRot, htFH,
    htFV]
  congr 1; omega

private def retractFlipH : rectDihedral →* Subgroup.zpowers flipH :=
  { toFun := fun g ↦ if g = rectFlipH ∨ g = rectFlipV then ⟨flipH, Subgroup.mem_zpowers _⟩ else 1
    map_one' := by decide, map_mul' := by decide }

private def retractFlipV : rectDihedral →* Subgroup.zpowers flipV :=
  { toFun := fun g ↦ if g = rectFlipH ∨ g = rectFlipV then ⟨flipV, Subgroup.mem_zpowers _⟩ else 1
    map_one' := by decide, map_mul' := by decide }

private def retractRot180 : rectDihedral →* Subgroup.zpowers rot180 :=
  { toFun := fun g ↦ if g = rectRot180 ∨ g = rectFlipV then ⟨rot180, Subgroup.mem_zpowers _⟩ else 1
    map_one' := by decide, map_mul' := by decide }

private lemma cylSeq_zpowers_top_card {G : Type*} [Group G] {u : G}
    (hu2 : u * u = 1) (hu1 : (1 : G) ≠ u) :
    2 * (2 / Nat.card (⊤ : Subgroup (Subgroup.zpowers u))) = 2 := by
  rw [Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Subgroup.mem_top _),
    (cylSeq_zpowers_order_two hu2 hu1).2]

private lemma cylSeq_zpowers_not_mem_bot {G : Type*} [Group G] {u : G} (hu1 : (1 : G) ≠ u) :
    (⟨u, Subgroup.mem_zpowers u⟩ : Subgroup.zpowers u) ∉ (⊥ : Subgroup (Subgroup.zpowers u)) :=
  fun h ↦ hu1 (congrArg Subtype.val (Subgroup.mem_bot.mp h)).symm

private lemma cylSeq_eval_zpowers {n m : ℕ} [NeZero n] [NeZero m]
    {u : DihedralGroup 4} (hu : u ∈ rectDihedral)
    (hu2 : u * u = 1) (hu1 : (1 : DihedralGroup 4) ≠ u)
    (ρ : rectDihedral →* Subgroup.zpowers u) (hρ1 : ρ 1 = 1)
    (hρu : ρ ⟨u, hu⟩ = ⟨u, Subgroup.mem_zpowers u⟩)
    {S₀ : Subgroup (Subgroup.zpowers u)} {k tu : ℕ} (hcard_eq : k * (2 / Nat.card S₀) = 2)
    (htu_mem : (⟨u, Subgroup.mem_zpowers u⟩ ∈ S₀ ∧ tu = 2) ∨
      (⟨u, Subgroup.mem_zpowers u⟩ ∉ S₀ ∧ tu = 0))
    {F : ℕ → ℕ → ℕ → ℕ → ℕ}
    (hF : ∀ [MulAction rectDihedralᵐᵒᵖ (CanonicalOrbitTile (Subgroup.zpowers u) S₀ k)],
      fxptCyl n m (CanonicalOrbitTile (Subgroup.zpowers u) S₀ k) ⟨u, hu⟩ =
        F n m (tileFixedCard (CanonicalOrbitTile (Subgroup.zpowers u) S₀ k) (1 : rectDihedral))
        (tileFixedCard (CanonicalOrbitTile (Subgroup.zpowers u) S₀ k) (⟨u, hu⟩ : rectDihedral)))
    {T : Type*} [Finite T] [MulAction (Subgroup.zpowers u)ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (Subgroup.zpowers u) T S₀ k) :
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup n (Subgroup.zpowers u) (Subgroup.zpowers_le.mpr hu))ᵐᵒᵖ (Tiling n m T)) =
      (cylFxptOne n m 2 + F n m 2 tu) / (2 * n) := by
  classical
  let R := Subgroup.zpowers u
  let hR : R ≤ rectDihedral := Subgroup.zpowers_le.mpr hu
  let _ : Fintype R := Fintype.ofFinite R
  let T₀ := CanonicalOrbitTile R S₀ k
  let _ : MulAction rectDihedralᵐᵒᵖ T₀ := MulAction.compHom T₀ ρ.op
  have hz := cylSeq_zpowers_order_two hu2 hu1
  have hret_id : ∀ g : R, ρ ⟨g.1, hR g.2⟩ = g := fun ⟨x, hx⟩ ↦ by
    rcases (hz.1 x).mp hx with rfl | hxu
    · exact hρ1
    · subst hxu; exact hρu
  have hcomm : ∀ a b : R, a * b = b * a := fun a b ↦ Subtype.ext (by
    rcases (hz.1 a.1).mp a.2 with ha | ha <;> rcases (hz.1 b.1).mp b.2 with hb | hb <;>
      simp [ha, hb])
  have ht1 : tileFixedCard T₀ (1 : rectDihedral) = 2 := by
    change tileFixedCard T₀ (ρ 1) = 2
    rw [hρ1, cylSeq_tileFixedCard_of_mem hcomm S₀ k (Subgroup.one_mem _), hz.2, hcard_eq]
  have htu : tileFixedCard T₀ (⟨u, hu⟩ : rectDihedral) = tu := by
    change tileFixedCard T₀ (ρ ⟨u, hu⟩) = tu; rw [hρu]
    rcases htu_mem with ⟨hin, rfl⟩ | ⟨hout, rfl⟩
    · rw [cylSeq_tileFixedCard_of_mem hcomm S₀ k hin, hz.2, hcard_eq]
    · exact cylSeq_tileFixedCard_of_not_mem hcomm S₀ k hout
  rw [card_cyl_quotient_eq_canonical S₀ k hT,
    cylSeq_card_cylGroup_of_retraction n m R hR ρ hret_id, hz.2,
    ← Fintype.sum_equiv (boolEquivZpowers hu2 hu1) _
      (fun g : R ↦ fxptCyl n m T₀ ⟨g.1, hR g.2⟩) (fun _ ↦ rfl), Fintype.sum_bool, add_comm]
  change (fxptCyl n m T₀ 1 + fxptCyl n m T₀ ⟨u, hu⟩) / (2 * n) = _
  rw [cylSeq_fxptCyl_one_eq, hF, ht1, htu]

/-! ### Cylinder Tiling Sequences Under Subgroups of $D_4$ -/

/-! #### Full rectangular dihedral symmetry ($R = D_4 = \langle r^2, f \rangle$) -/

private lemma cylSeq_rectDihedral_comm (a b : rectDihedral) : a * b = b * a := by
  revert a b; decide

private lemma cylSeq_eval_rectDihedral_zpowers {n m : ℕ} [NeZero n] [NeZero m]
    {u : rectDihedral} (hu2 : u * u = 1) (hu1 : (1 : rectDihedral) ≠ u) {tRot tFH tFV : ℕ}
    (htRot : (rectRot180 = u ∧ tRot = 2) ∨ (rectRot180 ≠ u ∧ tRot = 0))
    (htFH : (rectFlipH = u ∧ tFH = 2) ∨ (rectFlipH ≠ u ∧ tFH = 0))
    (htFV : (rectFlipV = u ∧ tFV = 2) ∨ (rectFlipV ≠ u ∧ tFV = 0))
    {T : Type*} [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T (Subgroup.zpowers u) 1) :
    Nat.card (MulAction.orbitRel.Quotient (CylGroup n rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
      (cylFxptOne n m 2 + cylFxptRot180 n m 2 tRot +
        cylFxptFlipH n m 2 tFH + cylFxptFlipV n m 2 tFV) / (4 * n) := by
  have hz := cylSeq_zpowers_order_two hu2 hu1
  have ht_in {g : rectDihedral} (hg : g ∈ Subgroup.zpowers u) :
      tileFixedCard (CanonicalOrbitTile rectDihedral (Subgroup.zpowers u) 1) g = 2 := by
    rw [cylSeq_tileFixedCard_of_mem cylSeq_rectDihedral_comm _ 1 hg, cylSeq_card_rectDihedral, hz.2]
  have ht_step {g : rectDihedral} {tg : ℕ} (hg1 : g ≠ 1)
      (h : (g = u ∧ tg = 2) ∨ (g ≠ u ∧ tg = 0)) :
      tileFixedCard (CanonicalOrbitTile rectDihedral (Subgroup.zpowers u) 1) g = tg := by
    rcases h with ⟨hgu, rfl⟩ | ⟨hgu, rfl⟩
    · rw [hgu]; exact ht_in (Subgroup.mem_zpowers u)
    · exact cylSeq_tileFixedCard_of_not_mem cylSeq_rectDihedral_comm _ 1
        fun hm ↦ ((hz.1 g).mp hm).elim hg1 hgu
  exact cylSeq_eval_rectDihedral n m _ 1 2 tRot tFH tFV (ht_in (Subgroup.one_mem _))
    (ht_step (by decide) htRot) (ht_step (by decide) htFH) (ht_step (by decide) htFV) T hT

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ for two $D_4$-invariant tile designs
($\mathcal{O}^{D_4}_{D_4} = 2$). -/
def cylCountD4D4 (n m : ℕ) : ℕ :=
  (cylFxptOne n m 2 + cylFxptRot180 n m 2 2 +
    cylFxptFlipH n m 2 2 + cylFxptFlipV n m 2 2) / (4 * n)

/-- For $n, m > 0$ and any finite right $D_4$-set `T` with `IsSingleOrbitType rectDihedral T ⊤ 2`,
the number of cylinder tilings up to $\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ equals
`cylCountD4D4 n m`, matching the $7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rr_f_rr_f :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T],
      IsSingleOrbitType rectDihedral T ⊤ 2 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
        cylCountD4D4 n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountD4D4 (i + 1) (j + 1)) =
      [[2, 3, 6, 10, 20, 36, 72], [3, 7, 24, 76, 288, 1072, 4224],
       [4, 13, 74, 430, 3100, 23052, 179736], [6, 34, 378, 4756, 70536, 1083664, 17053728],
       [8, 78, 1884, 53764, 1689608, 53762472, 1718629200],
       [13, 237, 11912, 709316, 44900448, 2865540112, 183287416192],
       [18, 687, 77022, 9608050, 1227536100, 157077883188, 20105440563816]] := by
  have ht (g : rectDihedral) : tileFixedCard (CanonicalOrbitTile rectDihedral ⊤ 2) g = 2 := by
    rw [cylSeq_tileFixedCard_of_mem cylSeq_rectDihedral_comm ⊤ 2 (Subgroup.mem_top _),
      cylSeq_card_rectDihedral,
      Nat.card_congr (Equiv.subtypeUnivEquiv fun _ ↦ Subgroup.mem_top _), cylSeq_card_rectDihedral]
  exact ⟨fun n m _ _ T _ _ hT ↦
    cylSeq_eval_rectDihedral n m ⊤ 2 2 2 2 2 (ht _) (ht _) (ht _) (ht _) T hT, by decide⟩

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ for a single $D_4$-orbit with stabilizer $\langle f \rangle$
($\mathcal{O}^{D_4}_{\langle f \rangle} = 1$). -/
def cylCountD4FlipH (n m : ℕ) : ℕ :=
  (cylFxptOne n m 2 + cylFxptRot180 n m 2 0 +
    cylFxptFlipH n m 2 2 + cylFxptFlipV n m 2 0) / (4 * n)

/-- For $n, m > 0$ and any finite right $D_4$-set `T` with
`IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectFlipH) 1`, the number of cylinder tilings
up to $\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ equals `cylCountD4FlipH n m`, matching the $7 \times 7$
table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rr_f_f :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T],
      IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectFlipH) 1 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
        cylCountD4FlipH n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountD4FlipH (i + 1) (j + 1)) =
      [[1, 3, 4, 10, 16, 36, 64], [2, 7, 20, 76, 272, 1072, 4160],
       [2, 13, 60, 430, 2992, 23052, 178880], [4, 34, 346, 4756, 70024, 1083664, 17045536],
       [4, 78, 1768, 53764, 1685920, 53762472, 1718511232],
       [8, 237, 11612, 709316, 44881328, 2865540112, 183286192832],
       [9, 687, 75924, 9608050, 1227395664, 157077883188, 20105422588224]] :=
  ⟨fun _ _ _ _ _ _ _ ↦ cylSeq_eval_rectDihedral_zpowers rectFlipH_mul_self (by decide) (by decide)
    (by decide) (by decide), by decide⟩

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ for a single $D_4$-orbit with stabilizer
$\langle r^2 f \rangle$ ($\mathcal{O}^{D_4}_{\langle r^2 f \rangle} = 1$). -/
def cylCountD4FlipV (n m : ℕ) : ℕ :=
  (cylFxptOne n m 2 + cylFxptRot180 n m 2 0 +
    cylFxptFlipH n m 2 0 + cylFxptFlipV n m 2 2) / (4 * n)

/-- For $n, m > 0$ and any finite right $D_4$-set `T` with
`IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectFlipV) 1`, the number of cylinder tilings
up to $\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ equals `cylCountD4FlipV n m`, matching the $7 \times 7$
table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rr_f_rrf :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T],
      IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectFlipV) 1 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
        cylCountD4FlipV n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountD4FlipV (i + 1) (j + 1)) =
      [[1, 2, 3, 6, 10, 20, 36], [2, 5, 14, 44, 152, 560, 2144],
       [2, 9, 50, 366, 2780, 22028, 175128], [4, 26, 298, 4244, 66184, 1050896, 16787488],
       [4, 62, 1692, 52740, 1679368, 53696936, 1718039376],
       [9, 205, 11272, 701124, 44761184, 2863442960, 183253337472],
       [10, 623, 75486, 9591666, 1227208420, 157073688884, 20105365066344]] :=
  ⟨fun _ _ _ _ _ _ _ ↦ cylSeq_eval_rectDihedral_zpowers rectFlipV_mul_self (by decide) (by decide)
    (by decide) (by decide), by decide⟩

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ for a single $D_4$-orbit with stabilizer $\langle r^2 \rangle$
($\mathcal{O}^{D_4}_{\langle r^2 \rangle} = 1$). -/
def cylCountD4Rot180 (n m : ℕ) : ℕ :=
  (cylFxptOne n m 2 + cylFxptRot180 n m 2 2 +
    cylFxptFlipH n m 2 0 + cylFxptFlipV n m 2 0) / (4 * n)

/-- For $n, m > 0$ and any finite right $D_4$-set `T` with
`IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectRot180) 1`, the number of cylinder tilings
up to $\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ equals `cylCountD4Rot180 n m`, matching the $7 \times 7$
table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rr_f_rr :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T],
      IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectRot180) 1 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
        cylCountD4Rot180 n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountD4Rot180 (i + 1) (j + 1)) =
      [[1, 2, 3, 6, 10, 20, 36], [2, 5, 14, 44, 152, 560, 2144],
       [2, 9, 52, 366, 2800, 22028, 175296], [4, 26, 298, 4244, 66184, 1050896, 16787488],
       [4, 62, 1704, 52740, 1679776, 53696936, 1718052480],
       [8, 205, 11228, 701124, 44758448, 2863442960, 183253162688],
       [9, 623, 75412, 9591666, 1227199056, 157073688884, 20105363867968]] :=
  ⟨fun _ _ _ _ _ _ _ ↦ cylSeq_eval_rectDihedral_zpowers rectRot180_mul_self (by decide) (by decide)
    (by decide) (by decide), by decide⟩

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ for a single free $D_4$-orbit
($\mathcal{O}^{D_4}_{\mathbbm{1}} = 1$). -/
def cylCountD4Bot (n m : ℕ) : ℕ :=
  (cylFxptOne n m 4 + cylFxptRot180 n m 4 0 +
    cylFxptFlipH n m 4 0 + cylFxptFlipV n m 4 0) / (4 * n)

/-- For $n, m > 0$ and any finite right $D_4$-set `T` with `IsSingleOrbitType rectDihedral T ⊥ 1`,
the number of cylinder tilings up to $\mathbb{Z}/n\mathbb{Z} \rtimes D_4$ equals
`cylCountD4Bot n m`, matching the $6 \times 6$ table of values for $1 \le n, m \le 6$. -/
theorem prop_nXmCyl_rr_f_id :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T],
      IsSingleOrbitType rectDihedral T ⊥ 1 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
        cylCountD4Bot n m) ∧
    ((List.range 6).map fun i ↦ (List.range 6).map fun j ↦ cylCountD4Bot (i + 1) (j + 1)) =
      [[1, 6, 16, 72, 256, 1056], [4, 44, 544, 8384, 131584, 2100224],
       [6, 366, 21856, 1399512, 89478656, 5726711136],
       [23, 4244, 1050128, 268472384, 68719870208, 17592195482624],
       [52, 52740, 53687104, 54975896016, 56294995342336, 57646075552465728],
       [194, 701124, 2863399264, 11728132423744, 48038396383286784,
        196765270153929688064]] := by
  have ht1 : tileFixedCard (CanonicalOrbitTile rectDihedral ⊥ 1) (1 : rectDihedral) = 4 := by
    rw [cylSeq_tileFixedCard_of_mem cylSeq_rectDihedral_comm ⊥ 1 (Subgroup.one_mem _),
      cylSeq_card_rectDihedral, Nat.card_unique]
  have ht_out {g : rectDihedral} (hg : g ≠ 1) :
      tileFixedCard (CanonicalOrbitTile rectDihedral ⊥ 1) g = 0 :=
    cylSeq_tileFixedCard_of_not_mem cylSeq_rectDihedral_comm ⊥ 1 (mt Subgroup.mem_bot.mp hg)
  exact ⟨fun n m _ _ T _ _ hT ↦ cylSeq_eval_rectDihedral n m ⊥ 1 4 0 0 0
    ht1 (ht_out (by decide)) (ht_out (by decide)) (ht_out (by decide)) T hT, by decide⟩

/-! #### Horizontal reflection symmetry ($R = \langle f \rangle$) -/

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle f \rangle$ for two $\langle f \rangle$-fixed tile designs
($\mathcal{O}^{\langle f \rangle}_{\langle f \rangle} = 2$). -/
def cylCountFlipHFlipH (n m : ℕ) : ℕ := (cylFxptOne n m 2 + cylFxptFlipH n m 2 2) / (2 * n)

/-- For $n, m > 0$ and any finite right $\langle f \rangle$-set `T` with
`IsSingleOrbitType (Subgroup.zpowers flipH) T ⊤ 2`, the number of cylinder tilings up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle f \rangle$ equals `cylCountFlipHFlipH n m`, matching the
$7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_f_f :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
        [MulAction (Subgroup.zpowers flipH)ᵐᵒᵖ T],
      IsSingleOrbitType (Subgroup.zpowers flipH) T ⊤ 2 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n (Subgroup.zpowers flipH)
        (Subgroup.zpowers_le.mpr flipH_mem_rectDihedral))ᵐᵒᵖ (Tiling n m T)) =
        cylCountFlipHFlipH n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountFlipHFlipH (i + 1) (j + 1)) =
      [[2, 4, 8, 16, 32, 64, 128], [3, 10, 36, 136, 528, 2080, 8256],
       [4, 20, 120, 816, 5984, 45760, 357760], [6, 55, 666, 9316, 139656, 2164240, 34084896],
       [8, 136, 3536, 106912, 3371840, 107505280, 3437022464],
       [13, 430, 23052, 1415896, 89751728, 5730905440, 366571686592],
       [18, 1300, 151848, 19206736, 2454791328, 314154568000, 40210845176448]] :=
  ⟨fun n m _ _ _ _ _ ↦ cylSeq_eval_zpowers flipH_mem_rectDihedral flipH_mul_self (by decide)
    retractFlipH (by decide) (by decide)
    (cylSeq_zpowers_top_card flipH_mul_self (by decide))
    (Or.inl ⟨Subgroup.mem_top _, rfl⟩) (cylSeq_fxptCyl_flipH_eq n m _), by decide⟩

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle f \rangle$ for a single free $\langle f \rangle$-orbit
($\mathcal{O}^{\langle f \rangle}_{\mathbbm{1}} = 1$). -/
def cylCountFlipHBot (n m : ℕ) : ℕ := (cylFxptOne n m 2 + cylFxptFlipH n m 2 0) / (2 * n)

/-- For $n, m > 0$ and any finite right $\langle f \rangle$-set `T` with
`IsSingleOrbitType (Subgroup.zpowers flipH) T ⊥ 1`, the number of cylinder tilings up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle f \rangle$ equals `cylCountFlipHBot n m`, matching the
$7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_f_id :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
        [MulAction (Subgroup.zpowers flipH)ᵐᵒᵖ T],
      IsSingleOrbitType (Subgroup.zpowers flipH) T ⊥ 1 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n (Subgroup.zpowers flipH)
        (Subgroup.zpowers_le.mpr flipH_mem_rectDihedral))ᵐᵒᵖ (Tiling n m T)) =
        cylCountFlipHBot n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountFlipHBot (i + 1) (j + 1)) =
      [[1, 2, 4, 8, 16, 32, 64], [2, 6, 20, 72, 272, 1056, 4160],
       [2, 12, 88, 688, 5472, 43712, 349568], [4, 39, 538, 8292, 131464, 2098704, 33560608],
       [4, 104, 3280, 104864, 3355456, 107374208, 3435973888],
       [9, 366, 22028, 1399512, 89489584, 5726711136, 366504577728],
       [10, 1172, 149800, 19173968, 2454267040, 314146179392, 40210710958720]] :=
  ⟨fun n m _ _ _ _ _ ↦ cylSeq_eval_zpowers flipH_mem_rectDihedral flipH_mul_self (by decide)
    retractFlipH (by decide) (by decide) (by rw [Nat.card_unique])
    (Or.inr ⟨cylSeq_zpowers_not_mem_bot (by decide), rfl⟩)
    (cylSeq_fxptCyl_flipH_eq n m _), by decide⟩

/-! #### Vertical reflection symmetry ($R = \langle r^2 f \rangle$) -/

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 f \rangle$ for two $\langle r^2 f \rangle$-fixed tile
designs ($\mathcal{O}^{\langle r^2 f \rangle}_{\langle r^2 f \rangle} = 2$). -/
def cylCountFlipVFlipV (n m : ℕ) : ℕ := (cylFxptOne n m 2 + cylFxptFlipV n m 2 2) / (2 * n)

/-- For $n, m > 0$ and any finite right $\langle r^2 f \rangle$-set `T` with
`IsSingleOrbitType (Subgroup.zpowers flipV) T ⊤ 2`, the number of cylinder tilings up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 f \rangle$ equals `cylCountFlipVFlipV n m`, matching
the $7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rrf_rrf :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
        [MulAction (Subgroup.zpowers flipV)ᵐᵒᵖ T],
      IsSingleOrbitType (Subgroup.zpowers flipV) T ⊤ 2 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n (Subgroup.zpowers flipV)
        (Subgroup.zpowers_le.mpr flipV_mem_rectDihedral))ᵐᵒᵖ (Tiling n m T)) =
        cylCountFlipVFlipV n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountFlipVFlipV (i + 1) (j + 1)) =
      [[2, 3, 6, 10, 20, 36, 72], [3, 7, 24, 76, 288, 1072, 4224],
       [4, 14, 100, 700, 5560, 43800, 350256], [6, 40, 564, 8296, 131856, 2098720, 33566784],
       [8, 108, 3384, 104968, 3358736, 107377488, 3436078752],
       [14, 362, 22288, 1399176, 89505984, 5726689312, 366505626368],
       [20, 1182, 150972, 19175140, 2454416840, 314146329192, 40210730132688]] :=
  ⟨fun n m _ _ _ _ _ ↦ cylSeq_eval_zpowers flipV_mem_rectDihedral flipV_mul_self (by decide)
    retractFlipV (by decide) (by decide)
    (cylSeq_zpowers_top_card flipV_mul_self (by decide))
    (Or.inl ⟨Subgroup.mem_top _, rfl⟩) (cylSeq_fxptCyl_flipV_eq n m _), by decide⟩

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 f \rangle$ for a single free
$\langle r^2 f \rangle$-orbit ($\mathcal{O}^{\langle r^2 f \rangle}_{\mathbbm{1}} = 1$). -/
def cylCountFlipVBot (n m : ℕ) : ℕ := (cylFxptOne n m 2 + cylFxptFlipV n m 2 0) / (2 * n)

/-- For $n, m > 0$ and any finite right $\langle r^2 f \rangle$-set `T` with
`IsSingleOrbitType (Subgroup.zpowers flipV) T ⊥ 1`, the number of cylinder tilings up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 f \rangle$ equals `cylCountFlipVBot n m`, matching the
$7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rrf_id :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
        [MulAction (Subgroup.zpowers flipV)ᵐᵒᵖ T],
      IsSingleOrbitType (Subgroup.zpowers flipV) T ⊥ 1 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n (Subgroup.zpowers flipV)
        (Subgroup.zpowers_le.mpr flipV_mem_rectDihedral))ᵐᵒᵖ (Tiling n m T)) =
        cylCountFlipVBot n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountFlipVBot (i + 1) (j + 1)) =
      [[1, 3, 4, 10, 16, 36, 64], [2, 7, 20, 76, 272, 1072, 4160],
       [2, 14, 88, 700, 5472, 43800, 349568], [4, 40, 532, 8296, 131344, 2098720, 33558592],
       [4, 108, 3280, 104968, 3355456, 107377488, 3435973888],
       [8, 362, 21944, 1399176, 89484128, 5726689312, 366504228224],
       [10, 1182, 149800, 19175140, 2454267040, 314146329192, 40210710958720]] :=
  ⟨fun n m _ _ _ _ _ ↦ cylSeq_eval_zpowers flipV_mem_rectDihedral flipV_mul_self (by decide)
    retractFlipV (by decide) (by decide) (by rw [Nat.card_unique])
    (Or.inr ⟨cylSeq_zpowers_not_mem_bot (by decide), rfl⟩)
    (cylSeq_fxptCyl_flipV_eq n m _), by decide⟩

/-! #### Half-turn rotation symmetry ($R = \langle r^2 \rangle$) -/

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 \rangle$ for two $\langle r^2 \rangle$-fixed tile
designs ($\mathcal{O}^{\langle r^2 \rangle}_{\langle r^2 \rangle} = 2$). -/
def cylCountRot180Rot180 (n m : ℕ) : ℕ := (cylFxptOne n m 2 + cylFxptRot180 n m 2 2) / (2 * n)

/-- For $n, m > 0$ and any finite right $\langle r^2 \rangle$-set `T` with
`IsSingleOrbitType (Subgroup.zpowers rot180) T ⊤ 2`, the number of cylinder tilings up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 \rangle$ equals `cylCountRot180Rot180 n m`, matching
the $7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rr_rr :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
        [MulAction (Subgroup.zpowers rot180)ᵐᵒᵖ T],
      IsSingleOrbitType (Subgroup.zpowers rot180) T ⊤ 2 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n (Subgroup.zpowers rot180)
        (Subgroup.zpowers_le.mpr rot180_mem_rectDihedral))ᵐᵒᵖ (Tiling n m T)) =
        cylCountRot180Rot180 n m) ∧
    ((List.range 7).map fun i ↦
        (List.range 7).map fun j ↦ cylCountRot180Rot180 (i + 1) (j + 1)) =
      [[2, 3, 6, 10, 20, 36, 72], [3, 7, 24, 76, 288, 1072, 4224],
       [4, 16, 104, 720, 5600, 43968, 350592], [6, 43, 570, 8356, 131976, 2099728, 33568800],
       [8, 120, 3408, 105376, 3359552, 107390592, 3436104960],
       [13, 382, 22284, 1400536, 89505968, 5726776672, 366505626304],
       [18, 1236, 150824, 19182160, 2454398112, 314147227968, 40210727735936]] :=
  ⟨fun n m _ _ _ _ _ ↦ cylSeq_eval_zpowers rot180_mem_rectDihedral rot180_mul_self (by decide)
    retractRot180 (by decide) (by decide)
    (cylSeq_zpowers_top_card rot180_mul_self (by decide)) (Or.inl ⟨Subgroup.mem_top _, rfl⟩)
    (cylSeq_fxptCyl_rot180_eq n m _), by decide⟩

/-- Closed-form count of tilings of the $n \times m$ cylinder up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 \rangle$ for a single free $\langle r^2 \rangle$-orbit
($\mathcal{O}^{\langle r^2 \rangle}_{\mathbbm{1}} = 1$). -/
def cylCountRot180Bot (n m : ℕ) : ℕ := (cylFxptOne n m 2 + cylFxptRot180 n m 2 0) / (2 * n)

/-- For $n, m > 0$ and any finite right $\langle r^2 \rangle$-set `T` with
`IsSingleOrbitType (Subgroup.zpowers rot180) T ⊥ 1`, the number of cylinder tilings up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \langle r^2 \rangle$ equals `cylCountRot180Bot n m`, matching the
$7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_rr_id :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
        [MulAction (Subgroup.zpowers rot180)ᵐᵒᵖ T],
      IsSingleOrbitType (Subgroup.zpowers rot180) T ⊥ 1 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n (Subgroup.zpowers rot180)
        (Subgroup.zpowers_le.mpr rot180_mem_rectDihedral))ᵐᵒᵖ (Tiling n m T)) =
        cylCountRot180Bot n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountRot180Bot (i + 1) (j + 1)) =
      [[1, 3, 4, 10, 16, 36, 64], [2, 7, 20, 76, 272, 1072, 4160],
       [2, 16, 88, 720, 5472, 43968, 349568], [4, 43, 538, 8356, 131464, 2099728, 33560608],
       [4, 120, 3280, 105376, 3355456, 107390592, 3435973888],
       [9, 382, 22028, 1400536, 89489584, 5726776672, 366504577728],
       [10, 1236, 149800, 19182160, 2454267040, 314147227968, 40210710958720]] :=
  ⟨fun n m _ _ _ _ _ ↦ cylSeq_eval_zpowers rot180_mem_rectDihedral rot180_mul_self (by decide)
    retractRot180 (by decide) (by decide) (by rw [Nat.card_unique])
    (Or.inr ⟨cylSeq_zpowers_not_mem_bot (by decide), rfl⟩)
    (cylSeq_fxptCyl_rot180_eq n m _), by decide⟩

/-! #### Pure cylindrical shift symmetry ($R = \mathbbm{1}$) -/

/-- Closed-form count of tilings of the $n \times m$ cylinder up to cyclic column shifts
$\mathbb{Z}/n\mathbb{Z} \rtimes \mathbbm{1}$ for two tile designs
($\mathcal{O}^{\mathbbm{1}}_{\mathbbm{1}} = 2$). -/
def cylCountBotBot (n m : ℕ) : ℕ := cylFxptOne n m 2 / n

/-- For $n, m > 0$ and any finite right $\mathbbm{1}$-set `T` with
`IsSingleOrbitType (⊥ : Subgroup (DihedralGroup 4)) T ⊥ 2`, the number of cylinder tilings up to
$\mathbb{Z}/n\mathbb{Z} \rtimes \mathbbm{1}$ equals `cylCountBotBot n m`, matching the $7 \times 7$
table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmCyl_id_id :
    (∀ (n m : ℕ) [NeZero n] [NeZero m] (T : Type*) [Finite T]
        [MulAction (⊥ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T],
      IsSingleOrbitType (⊥ : Subgroup (DihedralGroup 4)) T ⊥ 2 →
      Nat.card (MulAction.orbitRel.Quotient (CylGroup n ⊥ bot_le)ᵐᵒᵖ (Tiling n m T)) =
        cylCountBotBot n m) ∧
    ((List.range 7).map fun i ↦ (List.range 7).map fun j ↦ cylCountBotBot (i + 1) (j + 1)) =
      [[2, 4, 8, 16, 32, 64, 128], [3, 10, 36, 136, 528, 2080, 8256],
       [4, 24, 176, 1376, 10944, 87424, 699136], [6, 70, 1044, 16456, 262416, 4195360, 67113024],
       [8, 208, 6560, 209728, 6710912, 214748416, 6871947776],
       [14, 700, 43800, 2796976, 178962784, 11453291200, 733008106880],
       [20, 2344, 299600, 38347936, 4908534080, 628292358784, 80421421917440]] := by
  refine ⟨fun n m _ _ T _ _ hT ↦ ?_, by decide⟩
  classical
  let R : Subgroup (DihedralGroup 4) := ⊥
  let _ : Fintype R := Fintype.ofFinite R
  let ρ : rectDihedral →* R := 1
  rw [card_cyl_quotient_eq_canonical ⊥ 2 hT,
    cylSeq_card_cylGroup_of_retraction n m R bot_le ρ (fun _ ↦ Subsingleton.elim _ _)]
  let T₀ := CanonicalOrbitTile R ⊥ 2
  let _ : MulAction rectDihedralᵐᵒᵖ T₀ := MulAction.compHom T₀ ρ.op
  have hcardR : Nat.card R = 1 := Nat.card_unique
  have hsum : (∑ g : R, fxptCyl n m T₀ ⟨g.1, (bot_le : R ≤ rectDihedral) g.2⟩) =
      fxptCyl n m T₀ 1 := by rw [Fintype.sum_unique]; rfl
  have ht1 : tileFixedCard T₀ (1 : rectDihedral) = 2 := by
    change tileFixedCard T₀ (ρ 1) = 2
    rw [map_one, cylSeq_tileFixedCard_of_mem (fun _ _ ↦ Subsingleton.elim _ _) ⊥ 2
      (Subgroup.one_mem _), hcardR, Nat.card_unique]
  rw [hsum, hcardR, one_mul, cylSeq_fxptCyl_one_eq, ht1]; rfl

/-! ### Cylinder Illustration Counts and $2 \times 2$ Free-Orbit Verification -/

/-- On the $2 \times 2$ cylinder under $R = D_4 = \langle r^2, f \rangle$ for any finite right
$D_4$-set `T` of tile designs consisting of a single free $D_4$-orbit
(`IsSingleOrbitType rectDihedral T ⊥ 1`, witnessed by `CanonicalOrbitTile rectDihedral ⊥ 1`), the
number of distinct cylinder tilings is $44$, and $44 \neq 20$. -/
theorem counterexample_illus_nXmCyl_rr_f_id_2x2 :
    Nat.card (MulAction.orbitRel.Quotient (CylGroup 2 rectDihedral le_rfl)ᵐᵒᵖ
      (Tiling 2 2 (CanonicalOrbitTile rectDihedral ⊥ 1))) = 44 ∧
    44 ≠ 20 ∧
    ∀ (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T],
      IsSingleOrbitType rectDihedral T ⊥ 1 →
      Nat.card (MulAction.orbitRel.Quotient
        (CylGroup 2 rectDihedral le_rfl)ᵐᵒᵖ (Tiling 2 2 T)) = 44 := by
  have heval : cylCountD4Bot 2 2 = 44 := by decide
  refine ⟨?_, by decide, fun T _ _ hT ↦ (prop_nXmCyl_rr_f_id.1 2 2 T hT).trans heval⟩
  exact (prop_nXmCyl_rr_f_id.1 2 2 _
    (isSingleOrbitType_canonicalOrbitTile rectDihedral ⊥ 1)).trans heval

/-- Exact counts of distinct tilings on the 12 small cylinders $(n, m)$ across all single-orbit
symmetry regimes $R \le D_4$ on `CanonicalOrbitTile R S₀ k`, with the $2 \times 2$ free-$D_4$
case equal to $44$. -/
theorem illustrations_B_3_counts :
    Nat.card (MulAction.orbitRel.Quotient (CylGroup 2 rectDihedral le_rfl)ᵐᵒᵖ
      (Tiling 2 3 (CanonicalOrbitTile rectDihedral ⊤ 2))) = 24 ∧
    Nat.card (MulAction.orbitRel.Quotient (CylGroup 2 rectDihedral le_rfl)ᵐᵒᵖ
      (Tiling 2 3 (CanonicalOrbitTile rectDihedral (Subgroup.zpowers rectFlipH) 1))) = 20 ∧
    Nat.card (MulAction.orbitRel.Quotient (CylGroup 4 rectDihedral le_rfl)ᵐᵒᵖ
      (Tiling 4 2 (CanonicalOrbitTile rectDihedral (Subgroup.zpowers rectFlipV) 1))) = 26 ∧
    Nat.card (MulAction.orbitRel.Quotient (CylGroup 3 rectDihedral le_rfl)ᵐᵒᵖ
      (Tiling 3 2 (CanonicalOrbitTile rectDihedral (Subgroup.zpowers rectRot180) 1))) = 9 ∧
    Nat.card (MulAction.orbitRel.Quotient (CylGroup 2 rectDihedral le_rfl)ᵐᵒᵖ
      (Tiling 2 2 (CanonicalOrbitTile rectDihedral ⊥ 1))) = 44 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup 3 (Subgroup.zpowers flipH) (Subgroup.zpowers_le.mpr flipH_mem_rectDihedral))ᵐᵒᵖ
      (Tiling 3 2 (CanonicalOrbitTile (Subgroup.zpowers flipH) ⊤ 2))) = 20 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup 2 (Subgroup.zpowers flipH) (Subgroup.zpowers_le.mpr flipH_mem_rectDihedral))ᵐᵒᵖ
      (Tiling 2 3 (CanonicalOrbitTile (Subgroup.zpowers flipH) ⊥ 1))) = 20 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup 2 (Subgroup.zpowers flipV) (Subgroup.zpowers_le.mpr flipV_mem_rectDihedral))ᵐᵒᵖ
      (Tiling 2 3 (CanonicalOrbitTile (Subgroup.zpowers flipV) ⊤ 2))) = 24 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup 2 (Subgroup.zpowers flipV) (Subgroup.zpowers_le.mpr flipV_mem_rectDihedral))ᵐᵒᵖ
      (Tiling 2 3 (CanonicalOrbitTile (Subgroup.zpowers flipV) ⊥ 1))) = 20 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup 3 (Subgroup.zpowers rot180) (Subgroup.zpowers_le.mpr rot180_mem_rectDihedral))ᵐᵒᵖ
      (Tiling 3 2 (CanonicalOrbitTile (Subgroup.zpowers rot180) ⊤ 2))) = 16 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (CylGroup 2 (Subgroup.zpowers rot180) (Subgroup.zpowers_le.mpr rot180_mem_rectDihedral))ᵐᵒᵖ
      (Tiling 2 3 (CanonicalOrbitTile (Subgroup.zpowers rot180) ⊥ 1))) = 20 ∧
    Nat.card (MulAction.orbitRel.Quotient (CylGroup 2 ⊥ bot_le)ᵐᵒᵖ
      (Tiling 2 2 (CanonicalOrbitTile (⊥ : Subgroup (DihedralGroup 4)) ⊥ 2))) = 10 := by
  let c := isSingleOrbitType_canonicalOrbitTile
  rw [prop_nXmCyl_rr_f_rr_f.1 2 3 _ (c _ _ _), prop_nXmCyl_rr_f_f.1 2 3 _ (c _ _ _),
    prop_nXmCyl_rr_f_rrf.1 4 2 _ (c _ _ _), prop_nXmCyl_rr_f_rr.1 3 2 _ (c _ _ _),
    prop_nXmCyl_rr_f_id.1 2 2 _ (c _ _ _), prop_nXmCyl_f_f.1 3 2 _ (c _ _ _),
    prop_nXmCyl_f_id.1 2 3 _ (c _ _ _), prop_nXmCyl_rrf_rrf.1 2 3 _ (c _ _ _),
    prop_nXmCyl_rrf_id.1 2 3 _ (c _ _ _), prop_nXmCyl_rr_rr.1 3 2 _ (c _ _ _),
    prop_nXmCyl_rr_id.1 2 3 _ (c _ _ _), prop_nXmCyl_id_id.1 2 2 _ (c _ _ _)]
  decide

end Papers.arxiv_2311_13072
