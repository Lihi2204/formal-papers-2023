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

public import Papers.arxiv_2311_13072.OrbitClassification
public import Papers.arxiv_2311_13072.RectTorus

import Mathlib.Tactic.Ring

/-!
# Rectangular Torus Tiling Tables and Illustrations

This module formalizes the rectangular-torus tiling evaluations of Peter Kagey and William Keehn,
*Counting tilings of the $n \times m$ grid, cylinder, and torus* (`arXiv:2311.13072v2`), under
standard Lean axioms:

1. **Closed-form fixed-point sums and Burnside evaluators** (`torusFxptId`, `torusFxptRot180`,
   `torusFxptFlipH`, `torusFxptFlipV`, `rectTorusD4Eval`, `rectTorusFEval`, `rectTorusRREval`,
   `rectTorusIdEval`) for single-orbit-type tile sets on the $n \times m$ rectangular torus.
2. **All 9 rectangular-torus table propositions** (`prop_nXmTorus_rr_f_rr_f` through
   `prop_nXmTorus_id_id`), proving both the closed-form Burnside count for all $n, m \ge 1$ and
   the tabulated $7 \times 7$ (or $6 \times 6$) initial arrays.
3. **All 9 rectangular-torus illustration counts** (`illustrations_B_4_counts`, together with
   `counterexample_illus_nXmTorus_id_id_3x2`).

## Main declarations

- `Papers.arxiv_2311_13072.flipHSubgroup`, `Papers.arxiv_2311_13072.flipVSubgroup`,
  `Papers.arxiv_2311_13072.rot180Subgroup`, `Papers.arxiv_2311_13072.torusSubIn`:
  rectangular dihedral subgroups $\langle f \rangle$, $\langle r^2 f \rangle$, and
  $\langle r^2 \rangle$, together with subgroup restriction.
- `Papers.arxiv_2311_13072.torusFxptId`, `Papers.arxiv_2311_13072.torusFxptRot180`,
  `Papers.arxiv_2311_13072.torusFxptFlipH`, `Papers.arxiv_2311_13072.torusFxptFlipV`:
  closed-form rectangular-torus fixed-point sums.
- `Papers.arxiv_2311_13072.rectTorusD4Eval`, `Papers.arxiv_2311_13072.rectTorusFEval`,
  `Papers.arxiv_2311_13072.rectTorusRREval`, `Papers.arxiv_2311_13072.rectTorusIdEval`,
  `Papers.arxiv_2311_13072.torusFixedCheck`: closed-form rectangular-torus Burnside evaluators
  and decidable stabilizer-fixed-point check.
- `Papers.arxiv_2311_13072.prop_nXmTorus_rr_f_rr_f`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_rr_f_f`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_rr_f_rr`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_rr_f_id`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_f_f`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_f_id`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_rr_rr`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_rr_id`,
  `Papers.arxiv_2311_13072.prop_nXmTorus_id_id`: closed-form and tabulated rectangular-torus
  orbit counts.
- `Papers.arxiv_2311_13072.counterexample_illus_nXmTorus_id_id_3x2`,
  `Papers.arxiv_2311_13072.illustrations_B_4_counts`: verification of the rectangular-torus
  illustration counts.

## Source correspondence

- `Subsections/Tables/nXmTorus.tex` (`arXiv:2311.13072v2`,
  Appendix A.4):
  - Proposition A.4.1.1 (`\label{tabl:nXmTorus_rr_f__rr_f}`, OEIS A222188):
    `prop_nXmTorus_rr_f_rr_f`.
  - Proposition A.4.1.2 (`\label{tabl:nXmTorus_rr_f__f}`, OEIS A368302):
    `prop_nXmTorus_rr_f_f`.
  - Proposition A.4.1.3 (`\label{tabl:nXmTorus_rr_f__rr}`, OEIS A368303):
    `prop_nXmTorus_rr_f_rr`.
  - Proposition A.4.1.4 (`\label{tabl:nXmTorus_rr_f__id}`, OEIS A368304):
    `prop_nXmTorus_rr_f_id`.
  - Proposition A.4.2.1 (`\label{tabl:nXmTorus_f__f}`, OEIS A368305): `prop_nXmTorus_f_f`.
  - Proposition A.4.2.2 (`\label{tabl:nXmTorus_f__id}`, OEIS A368306): `prop_nXmTorus_f_id`.
  - Proposition A.4.3.1 (`\label{tabl:nXmTorus_rr__rr}`, OEIS A368307): `prop_nXmTorus_rr_rr`.
  - Proposition A.4.3.2 (`\label{tabl:nXmTorus_rr__id}`, OEIS A368308): `prop_nXmTorus_rr_id`.
  - Proposition A.4.4.1 (`\label{tabl:nXmTorus_id__id}`, OEIS A184271): `prop_nXmTorus_id_id`.
- `Subsections/AppendixIllustrations/nXmTorus.tex`
  (`arXiv:2311.13072v2`, Appendix B.4):
  - Illustrations B.4.1.1–B.4.4.1 (`nXmTorus.tex:1-66`): `illustrations_B_4_counts`,
    `counterexample_illus_nXmTorus_id_id_3x2`.

## Formalization Notes

In Appendix B.4, Illustration B.4.4.1 (`Subsections/AppendixIllustrations/nXmTorus.tex:61-65`,
`arXiv:2311.13072v2`), the figure caption prints `15` tilings of the $3 \times 2$ torus up to
toroidal shifts when $\mathcal{O}^{\mathbbm{1}}_{\mathbbm{1}}(T) = 2$, whereas the true count is
`14` (matching Proposition A.4.4.1 and the 14 tilings depicted in the figure itself). This caption
discrepancy is verified and repaired in `counterexample_illus_nXmTorus_id_id_3x2` and
`illustrations_B_4_counts`. See `README.md#formalization-notes`.
-/

@[expose] public section

namespace Papers.arxiv_2311_13072

/-! ### Single-Orbit-Type Helpers and Rectangular Subgroups -/

/-- Establish `IsSingleOrbitType` from an explicit `Fin k` parametrization of $R$-orbits all
having stabilizer conjugacy class `[S₀]`. -/
theorem isSingleOrbitType_of_orbitEquiv {R T : Type*} [Group R] [MulAction Rᵐᵒᵖ T]
    {S₀ : Subgroup R} {k : ℕ} (eOrb : MulAction.orbitRel.Quotient Rᵐᵒᵖ T ≃ Fin k)
    (hclass : ∀ ω : MulAction.orbitRel.Quotient Rᵐᵒᵖ T,
      orbitStabClass ω = toSubgroupConjClass S₀) :
    IsSingleOrbitType R T S₀ k := by
  rw [isSingleOrbitType_def]
  exact ⟨by
      rw [orbitCountByStab_def, Nat.card_congr (Equiv.subtypeUnivEquiv hclass),
        Nat.card_congr eOrb, Nat.card_eq_fintype_card, Fintype.card_fin],
    fun S hne ↦ by
      rw [orbitCountByStab_def]
      exact Nat.card_eq_zero.mpr (Or.inl ⟨fun ⟨ω, hω⟩ ↦ hne (hω.symm.trans (hclass ω))⟩)⟩

/-- Any two single-orbit-type $R$-sets with the same `(S₀, k)` have equal stabilizer-conjugacy
orbit counts for every subgroup `S ≤ R`. -/
theorem orbitCountByStab_eq_of_isSingleOrbitType {R T T' : Type*} [Group R] [MulAction Rᵐᵒᵖ T]
    [MulAction Rᵐᵒᵖ T'] {S₀ : Subgroup R} {k : ℕ}
    (hT : IsSingleOrbitType R T S₀ k) (hT' : IsSingleOrbitType R T' S₀ k)
    (S : Subgroup R) : orbitCountByStab R T S = orbitCountByStab R T' S :=
  (orbitCountByStab_eq_canonicalOrbitTile hT S).trans
    (orbitCountByStab_eq_canonicalOrbitTile hT' S).symm

/-- Multiplicative formula for `tileFixedCard` on `CanonicalOrbitTile R S₀ k`:
`tileFixedCard (CanonicalOrbitTile R S₀ k) g * |S₀| = k * |{a : R | a * g * a⁻¹ ∈ S₀}|`. -/
theorem card_fixedBy_canonicalOrbitTile_mul {R : Type*} [Group R]
    (S₀ : Subgroup R) (k : ℕ) (g : R) :
    tileFixedCard (CanonicalOrbitTile R S₀ k) g * Nat.card S₀ =
      k * Nat.card {a : R // a * g * a⁻¹ ∈ S₀} := by
  classical
  have hcos : ∀ a : R, MulOpposite.op g • (QuotientGroup.mk (MulOpposite.op a) : Rᵐᵒᵖ ⧸ S₀.op) =
      QuotientGroup.mk (MulOpposite.op a) ↔ a * g * a⁻¹ ∈ S₀ := fun a ↦ by
    change (QuotientGroup.mk (MulOpposite.op g * MulOpposite.op a) : Rᵐᵒᵖ ⧸ S₀.op) =
      QuotientGroup.mk (MulOpposite.op a) ↔ _
    rw [QuotientGroup.eq, show (MulOpposite.op g * MulOpposite.op a)⁻¹ * MulOpposite.op a =
      MulOpposite.op (a * g⁻¹ * a⁻¹) by
        rw [mul_inv_rev, mul_assoc, ← MulOpposite.op_inv, ← MulOpposite.op_inv,
          ← MulOpposite.op_mul, ← MulOpposite.op_mul, mul_assoc], Subgroup.mem_op]
    exact ⟨fun hm ↦ by simpa [mul_assoc] using S₀.inv_mem hm,
      fun hm ↦ by simpa [mul_assoc] using S₀.inv_mem hm⟩
  let qmap : {a : R // a * g * a⁻¹ ∈ S₀} → {x : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • x = x} :=
    fun ⟨a, ha⟩ ↦ ⟨QuotientGroup.mk (MulOpposite.op a), (hcos a).mpr ha⟩
  let rep : {x : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • x = x} → R := fun x ↦ x.1.out.unop
  have hrep : ∀ x, (QuotientGroup.mk (MulOpposite.op (rep x)) : Rᵐᵒᵖ ⧸ S₀.op) = x.1 := fun x ↦ by
    simp [rep]
  let toF : {a : R // a * g * a⁻¹ ∈ S₀} →
      {x : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • x = x} × S₀ := fun ⟨a, ha⟩ ↦
    let x := qmap ⟨a, ha⟩
    (x, ⟨a * (rep x)⁻¹, by
      have h := QuotientGroup.eq.mp (hrep x)
      rw [← MulOpposite.op_inv, ← MulOpposite.op_mul, Subgroup.mem_op] at h; exact h⟩)
  let invF : {x : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • x = x} × S₀ →
      {a : R // a * g * a⁻¹ ∈ S₀} := fun ⟨x, s⟩ ↦ ⟨s.1 * rep x, by
    have hrg : rep x * g * (rep x)⁻¹ ∈ S₀ := (hcos (rep x)).mp (by rw [hrep x]; exact x.2)
    simpa [mul_assoc] using S₀.mul_mem (S₀.mul_mem s.2 hrg) (S₀.inv_mem s.2)⟩
  have hbij : {a : R // a * g * a⁻¹ ∈ S₀} ≃
      {x : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • x = x} × S₀ :=
    { toFun := toF, invFun := invF, left_inv := fun ⟨a, _⟩ ↦ Subtype.ext (by simp [toF, invF])
      right_inv := fun ⟨x, s⟩ ↦ by
        have hq : (QuotientGroup.mk (MulOpposite.op (s.1 * rep x)) : Rᵐᵒᵖ ⧸ S₀.op) = x.1 := by
          rw [← hrep x, QuotientGroup.eq, MulOpposite.op_mul, mul_inv_rev, mul_assoc,
            inv_mul_cancel, mul_one, ← MulOpposite.op_inv, Subgroup.mem_op]; exact S₀.inv_mem s.2
        have hqx : qmap (invF (x, s)) = x := Subtype.ext hq
        refine Prod.ext hqx (Subtype.ext ?_); dsimp only [toF, invF]; rw [hqx]; simp }
  have hprod : tileFixedCard (CanonicalOrbitTile R S₀ k) g =
      k * Nat.card {x : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • x = x} := by
    let e : MulAction.fixedBy (CanonicalOrbitTile R S₀ k) (MulOpposite.op g) ≃
        Fin k × {x : Rᵐᵒᵖ ⧸ S₀.op // MulOpposite.op g • x = x} :=
      ⟨fun ⟨⟨i, x⟩, hx⟩ ↦ (i, ⟨x, congrArg Prod.snd hx⟩),
       fun ⟨i, ⟨x, hx⟩⟩ ↦ ⟨(i, x), Prod.ext rfl hx⟩, fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, ⟨_, _⟩⟩ ↦ rfl⟩
    rw [tileFixedCard_def, Nat.card_congr e, Nat.card_prod, Nat.card_eq_fintype_card,
      Fintype.card_fin]
  rw [hprod, mul_assoc, ← Nat.card_prod, ← Nat.card_congr hbij]

/-- The horizontal-reflection subgroup $\langle f \rangle \le D_8$. -/
def flipHSubgroup : Subgroup (DihedralGroup 4) := Subgroup.zpowers flipH

/-- The vertical-reflection subgroup $\langle r^2 f \rangle \le D_8$. -/
def flipVSubgroup : Subgroup (DihedralGroup 4) := Subgroup.zpowers flipV

/-- Definitional characterization of `flipVSubgroup`. -/
theorem flipVSubgroup_def : flipVSubgroup = Subgroup.zpowers flipV := rfl

/-- The half-turn subgroup $\langle r^2 \rangle \le D_8$. -/
def rot180Subgroup : Subgroup (DihedralGroup 4) := Subgroup.zpowers rot180

/-- Inclusion $\langle f \rangle \le D_4$. -/
theorem flipHSubgroup_le_rectDihedral : flipHSubgroup ≤ rectDihedral := by
  rw [flipHSubgroup, Subgroup.zpowers_le]; exact flipH_mem_rectDihedral

/-- Inclusion $\langle r^2 \rangle \le D_4$. -/
theorem rot180Subgroup_le_rectDihedral : rot180Subgroup ≤ rectDihedral := by
  rw [rot180Subgroup, Subgroup.zpowers_le]; exact rot180_mem_rectDihedral

/-- Subgroup `S ≤ G` pulled back to a subgroup of `R` along `R.subtype`. -/
def torusSubIn (R S : Subgroup (DihedralGroup 4)) : Subgroup R := S.comap R.subtype

/-- Boolean membership test for $\langle f \rangle \le D_8$. -/
def isFlipHElem : DihedralGroup 4 → Bool | .r i | .sr i => i.1 == 0

/-- Boolean membership test for $\langle r^2 \rangle \le D_8$. -/
def isRot180Elem : DihedralGroup 4 → Bool | .r i => i.1 == 0 || i.1 == 2 | .sr _ => false

/-- Boolean membership test for $\mathbbm{1} \le D_8$. -/
def isOneElem : DihedralGroup 4 → Bool | .r i => i.1 == 0 | .sr _ => false

/-- Characterization of cyclic subgroups generated by involutions in `DihedralGroup 4`. -/
theorem mem_zpowers_inv_iff {g x : DihedralGroup 4} (hg : g ^ 2 = 1) :
    x ∈ Subgroup.zpowers g ↔ x = 1 ∨ x = g := by
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun h ↦ by
    rcases h with rfl | rfl; exacts [Subgroup.one_mem _, Subgroup.mem_zpowers _]⟩
  change g ^ k = x at hk; rw [← hk]
  rcases Int.even_or_odd k with ⟨q, rfl⟩ | ⟨q, rfl⟩
  · left; rw [show q + q = 2 * q by omega, zpow_mul, zpow_ofNat, hg, one_zpow]
  · right; rw [zpow_add, zpow_mul, zpow_ofNat, hg, one_zpow, one_mul, zpow_one]

/-- Boolean characterization of membership in `flipHSubgroup`. -/
theorem mem_flipHSubgroup_bool (g : DihedralGroup 4) :
    g ∈ flipHSubgroup ↔ isFlipHElem g = true := by
  rw [flipHSubgroup, mem_zpowers_inv_iff flipH_sq, DihedralGroup.one_def]
  revert g; decide

/-- Boolean characterization of membership in `rot180Subgroup`. -/
theorem mem_rot180Subgroup_bool (g : DihedralGroup 4) :
    g ∈ rot180Subgroup ↔ isRot180Elem g = true := by
  rw [rot180Subgroup, mem_zpowers_inv_iff rot180_sq, DihedralGroup.one_def]
  revert g; decide

/-- Boolean characterization of membership in `⊥ : Subgroup (DihedralGroup 4)`. -/
theorem mem_bot_dihedral_bool (g : DihedralGroup 4) :
    g ∈ (⊥ : Subgroup (DihedralGroup 4)) ↔ isOneElem g = true := by
  rw [Subgroup.mem_bot, DihedralGroup.one_def]; revert g; decide

/-- Boolean characterization of membership in `rectDihedral`. -/
theorem mem_rectDihedral_bool (g : DihedralGroup 4) :
    g ∈ rectDihedral ↔ isRectDihedralElem g = true := Iff.rfl

/-! ### Closed-Form Evaluators and Generic Subgroup Reductions -/

/-- Closed-form rectangular-torus identity fixed-point sum. -/
def torusFxptId (n m t₁ : ℕ) : ℕ :=
  ∑ c ∈ m.divisors, ∑ d ∈ n.divisors, Nat.totient c * Nat.totient d * t₁ ^ (m * n / Nat.lcm c d)

/-- Closed-form rectangular-torus $180^\circ$-rotation fixed-point sum. -/
def torusFxptRot180 (n m t₁ tRR : ℕ) : ℕ :=
  if Even n ∧ Even m then
    (3 * (n * m) / 4) * t₁ ^ (n * m / 2) + (n * m / 4) * t₁ ^ (n * m / 2 - 2) * tRR ^ 4
  else if Odd n ∧ Odd m then n * m * t₁ ^ ((n * m - 1) / 2) * tRR
  else (n * m / 2) * t₁ ^ (n * m / 2) + (n * m / 2) * t₁ ^ (n * m / 2 - 1) * tRR ^ 2

/-- Closed-form rectangular-torus horizontal-reflection fixed-point sum. -/
def torusFxptFlipH (n m t₁ tF : ℕ) : ℕ :=
  if Even n then
    ∑ c ∈ m.divisors, Nat.totient c *
      ((n / 2) * t₁ ^ (n * m / Nat.lcm 2 c) +
        (n / 2) * t₁ ^ ((n - 2) * m / Nat.lcm 2 c) * (if Even c then t₁ else tF) ^ (2 * m / c))
  else
    n * ∑ c ∈ m.divisors, Nat.totient c *
      t₁ ^ ((n - 1) * m / Nat.lcm 2 c) * (if Even c then t₁ else tF) ^ (m / c)

/-- Closed-form rectangular-torus vertical-reflection fixed-point sum. -/
def torusFxptFlipV (n m t₁ tFV : ℕ) : ℕ := torusFxptFlipH m n t₁ tFV

/-- Closed-form Burnside evaluator for the $n \times m$ rectangular torus under $D_4$. -/
def rectTorusD4Eval (n m t1 tRR tF tFV : ℕ) : ℕ :=
  (torusFxptId n m t1 + torusFxptRot180 n m t1 tRR +
   torusFxptFlipH n m t1 tF + torusFxptFlipV n m t1 tFV) / (n * m * 4)

/-- Closed-form Burnside evaluator for the $n \times m$ rectangular torus under
$\langle f \rangle$. -/
def rectTorusFEval (n m t1 tF : ℕ) : ℕ :=
  (torusFxptId n m t1 + torusFxptFlipH n m t1 tF) / (n * m * 2)

/-- Closed-form Burnside evaluator for the $n \times m$ rectangular torus under
$\langle r^2 \rangle$. -/
def rectTorusRREval (n m t1 tRR : ℕ) : ℕ :=
  (torusFxptId n m t1 + torusFxptRot180 n m t1 tRR) / (n * m * 2)

/-- Closed-form Burnside evaluator for the $n \times m$ rectangular torus under toroidal shifts
only. -/
def rectTorusIdEval (n m t1 : ℕ) : ℕ := torusFxptId n m t1 / (n * m)

/-- Reflection-parity retraction `DihedralGroup 4 →* R` onto an involution `g : R`. -/
def torusReflRetract {R : Subgroup (DihedralGroup 4)} (g : R) (hg : g ^ 2 = 1) :
    DihedralGroup 4 →* R where
  toFun | .r _ => 1 | .sr _ => g
  map_one' := by rw [DihedralGroup.one_def]
  map_mul' a b := by
    have hg2 : g * g = 1 := by rwa [sq] at hg
    rcases a with _ | _ <;> rcases b with _ | _ <;>
      simp only [DihedralGroup.r_mul_r, DihedralGroup.r_mul_sr, DihedralGroup.sr_mul_r,
        DihedralGroup.sr_mul_sr, mul_one, one_mul, hg2]

/-- Klein-four retraction `rectDihedral →* R` sending `rectRot180` and `rectFlipV` to `g`. -/
def torusRectRetractRR {R : Subgroup (DihedralGroup 4)} (g : R) (hg : g ^ 2 = 1) :
    rectDihedral →* R where
  toFun x := match x.1 with | .r i | .sr i => if i.1 = 2 then g else 1
  map_one' := by
    change (match (1 : DihedralGroup 4) with | .r i | .sr i => if i.1 = 2 then g else 1) = 1
    rw [DihedralGroup.one_def]; rfl
  map_mul' a b := by
    have hg2 : g * g = 1 := by rwa [sq] at hg
    have h1 : (match (1 : rectDihedral).1 with
        | .r i | .sr i => if i.1 = 2 then g else 1) = 1 := by
      change (match (1 : DihedralGroup 4) with | .r i | .sr i => if i.1 = 2 then g else 1) = 1
      rw [DihedralGroup.one_def]; rfl
    rcases rectDihedral_cases a with rfl | rfl | rfl | rfl <;>
      rcases rectDihedral_cases b with rfl | rfl | rfl | rfl <;>
      simp only [one_mul, mul_one, rectRot180_mul_self, rectRot180_mul_flipH,
        rectRot180_mul_flipV, rectFlipH_mul_rot180, rectFlipH_mul_self, rectFlipH_mul_flipV,
        rectFlipV_mul_rot180, rectFlipV_mul_flipH, rectFlipV_mul_self, h1] <;>
      first | rfl | exact (mul_one _).symm | exact (one_mul _).symm | exact hg2.symm

private lemma pow_inv_ite_tileFixedCard {G : Type*} [Group G] (T : Type*) [MulAction Gᵐᵒᵖ T]
    {g : G} (hg : g * g = 1) (c : ℕ) :
    tileFixedCard T (g ^ c) = if Even c then tileFixedCard T (1 : G) else tileFixedCard T g := by
  rcases Nat.even_or_odd c with ⟨k, rfl⟩ | ⟨k, rfl⟩
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨k, rfl⟩ h, show k + k = 2 * k by omega, pow_mul, sq,
      hg, one_pow]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr ⟨k, rfl⟩), pow_add,
      pow_mul, sq, hg, one_pow, one_mul, pow_one]

/-- Unified parity dispatch equating `fxptRT n m T rectRot180` with `torusFxptRot180`. -/
theorem fxptRT_rot180_eq_torusFxptRot180 {n m : ℕ} [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectRot180 =
      torusFxptRot180 n m (tileFixedCard T (1 : rectDihedral))
        (tileFixedCard T rectRot180) := by
  unfold torusFxptRot180
  rcases Nat.even_or_odd n with hn | hn <;> rcases Nat.even_or_odd m with hm | hm
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hm⟩ h]
    exact fxptRT_rectRot180_even_even n m hn hm T
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.2 (Nat.not_even_iff_odd.mpr hm),
      ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.not_odd_iff_even.mpr hn)]
    exact fxptRT_rectRot180_mixed n m (Or.inl ⟨hn, hm⟩) T
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.not_even_iff_odd.mpr hn),
      ite_eq_right_iff.mpr fun h ↦ absurd h.2 (Nat.not_odd_iff_even.mpr hm)]
    exact fxptRT_rectRot180_mixed n m (Or.inr ⟨hn, hm⟩) T
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h.1 (Nat.not_even_iff_odd.mpr hn),
      ite_eq_left_iff.mpr fun h ↦ absurd ⟨hn, hm⟩ h]
    exact fxptRT_rectRot180_odd_odd n m hn hm T

/-- Unified parity dispatch equating `fxptRT n m T rectFlipH` with `torusFxptFlipH`. -/
theorem fxptRT_flipH_eq_torusFxptFlipH {n m : ℕ} [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectFlipH =
      torusFxptFlipH n m (tileFixedCard T (1 : rectDihedral))
        (tileFixedCard T rectFlipH) := by
  unfold torusFxptFlipH
  rcases Nat.even_or_odd n with hn | hn
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hn h, fxptRT_rectFlipH_even n m hn T]
    exact Finset.sum_congr rfl fun c _ ↦ by rw [pow_inv_ite_tileFixedCard T rectFlipH_mul_self]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hn),
      fxptRT_rectFlipH_odd n m hn T]
    congr 1
    exact Finset.sum_congr rfl fun c _ ↦ by rw [pow_inv_ite_tileFixedCard T rectFlipH_mul_self]

/-- Unified parity dispatch equating `fxptRT n m T rectFlipV` with `torusFxptFlipV`. -/
theorem fxptRT_flipV_eq_torusFxptFlipV {n m : ℕ} [NeZero n] [NeZero m] (T : Type*) [Finite T]
    [MulAction rectDihedralᵐᵒᵖ T] :
    fxptRT n m T rectFlipV =
      torusFxptFlipV n m (tileFixedCard T (1 : rectDihedral))
        (tileFixedCard T rectFlipV) := by
  unfold torusFxptFlipV torusFxptFlipH
  rcases Nat.even_or_odd m with hm | hm
  · rw [ite_eq_left_iff.mpr fun h ↦ absurd hm h, fxptRT_rectFlipV_even n m hm T]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [pow_inv_ite_tileFixedCard T rectFlipV_mul_self, Nat.mul_comm n m, Nat.mul_comm n (m - 2),
      Nat.lcm_comm d 2]
  · rw [ite_eq_right_iff.mpr fun h ↦ absurd h (Nat.not_even_iff_odd.mpr hm),
      fxptRT_rectFlipV_odd n m hm T]
    congr 1; refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [pow_inv_ite_tileFixedCard T rectFlipV_mul_self, Nat.mul_comm n (m - 1), Nat.lcm_comm d 2]

private lemma tileFixedCard_compHom {R₁ R₂ T : Type*} [Group R₁] [Group R₂] [MulAction R₁ᵐᵒᵖ T]
    (φ : R₂ →* R₁) (g : R₂) :
    @tileFixedCard R₂ _ T (MulAction.compHom T φ.op) g = tileFixedCard T (φ g) := rfl

private lemma fixedBy_compHom_card {n m : ℕ} {G₁ G₂ R₁ R₂ T : Type*}
    [Group G₁] [Group G₂] [Group R₁] [Group R₂] [MulAction G₁ᵐᵒᵖ (Cell n m)]
    [MulAction G₂ᵐᵒᵖ (Cell n m)] [MulAction R₁ᵐᵒᵖ T] (π₁ : G₁ →* R₁) (π₂ : G₂ →* R₂)
    (φ : R₂ →* R₁) (s₁ : G₁) (s₂ : G₂)
    (hcell : ∀ c : Cell n m, MulOpposite.op s₁ • c = MulOpposite.op s₂ • c)
    (hrot : φ (π₂ s₂) = π₁ s₁) :
    Nat.card (@MulAction.fixedBy G₁ᵐᵒᵖ (Tiling n m T) _ (mkTilingRightMulAction π₁)
        (MulOpposite.op s₁)) =
      Nat.card (@MulAction.fixedBy G₂ᵐᵒᵖ (Tiling n m T) _
        (@mkTilingRightMulAction n m G₂ R₂ _ _ _ T (MulAction.compHom T φ.op) π₂)
        (MulOpposite.op s₂)) := by
  refine congrArg (fun S : Set (Tiling n m T) ↦ Nat.card S) (Set.ext fun F ↦ ?_)
  rw [mem_fixedBy_tiling_iff π₁ s₁ F,
    @mem_fixedBy_tiling_iff n m G₂ R₂ T _ _ _ (MulAction.compHom T φ.op) π₂ s₂ F]
  refine forall_congr' fun c ↦ ?_
  change (F (MulOpposite.op s₁ • c) = MulOpposite.op (π₁ s₁) • F c) ↔
    (F (MulOpposite.op s₂ • c) = MulOpposite.op (φ (π₂ s₂)) • F c)
  rw [hcell c, hrot]

/-- Transfer of a rectangular-torus shift sum along a retraction `φ : rectDihedral →* R`. -/
theorem torus_sum_fixedBy_eq_fxptRT {n m : ℕ} [NeZero n] [NeZero m]
    {R : Subgroup (DihedralGroup 4)} {T : Type*} [Finite T] [MulAction Rᵐᵒᵖ T]
    {ψ : R →* MulAut (Multiplicative (Cell n m))}
    [MulAction (Multiplicative (Cell n m) ⋊[ψ] R)ᵐᵒᵖ (Cell n m)]
    (φ : rectDihedral →* R) (g : R) (hg : g.1 ∈ rectDihedral) (hφ : φ ⟨g.1, hg⟩ = g)
    (hcell : ∀ (ab c : Cell n m),
      MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g :
        Multiplicative (Cell n m) ⋊[ψ] R) • c =
      MulOpposite.op (rectTorusElem (hR := le_rfl) ab ⟨g.1, hg⟩) • c) :
    (∑ ab : Cell n m, Nat.card (@MulAction.fixedBy
        (Multiplicative (Cell n m) ⋊[ψ] R)ᵐᵒᵖ (Tiling n m T) _
        (mkTilingRightMulAction SemidirectProduct.rightHom)
        (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g :
          Multiplicative (Cell n m) ⋊[ψ] R)))) =
      if ⟨g.1, hg⟩ = (1 : rectDihedral) then
        torusFxptId n m (tileFixedCard T (1 : R))
      else if ⟨g.1, hg⟩ = rectRot180 then
        torusFxptRot180 n m (tileFixedCard T (1 : R)) (tileFixedCard T g)
      else if ⟨g.1, hg⟩ = rectFlipH then
        torusFxptFlipH n m (tileFixedCard T (1 : R)) (tileFixedCard T g)
      else
        torusFxptFlipV n m (tileFixedCard T (1 : R)) (tileFixedCard T g) := by
  have hsum : (∑ ab : Cell n m, Nat.card
      (@MulAction.fixedBy (Multiplicative (Cell n m) ⋊[ψ] R)ᵐᵒᵖ (Tiling n m T) _
        (mkTilingRightMulAction SemidirectProduct.rightHom)
        (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g)))) =
      @fxptRT n m _ _ T (MulAction.compHom T φ.op) ⟨g.1, hg⟩ := by
    rw [@fxptRT_def n m _ _ T (MulAction.compHom T φ.op)]
    exact Finset.sum_congr rfl fun ab _ ↦
      fixedBy_compHom_card SemidirectProduct.rightHom SemidirectProduct.rightHom φ _ _
        (hcell ab) hφ
  have ht1 : @tileFixedCard rectDihedral _ T (MulAction.compHom T φ.op) 1 =
      tileFixedCard T (1 : R) := by
    rw [tileFixedCard_compHom, map_one]
  have htg : @tileFixedCard rectDihedral _ T (MulAction.compHom T φ.op) ⟨g.1, hg⟩ =
      tileFixedCard T g := by
    rw [tileFixedCard_compHom, hφ]
  rw [hsum]
  rcases rectDihedral_cases ⟨g.1, hg⟩ with h | h | h | h
  · rw [ite_eq_left_iff.mpr fun hc ↦ absurd h hc, h,
      @fxptRT_one n m _ _ T _ (MulAction.compHom T φ.op), ht1]
    rfl
  · have h1 : rectRot180 ≠ (1 : rectDihedral) := by
      intro heq; have hv := congrArg Subtype.val heq
      rw [Subgroup.coe_one, DihedralGroup.one_def] at hv; exact absurd hv (by decide)
    rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      @fxptRT_rot180_eq_torusFxptRot180 n m _ _ T _ (MulAction.compHom T φ.op), ht1, ← h, htg]
  · have h1 : rectFlipH ≠ (1 : rectDihedral) := by
      intro heq; have hv := congrArg Subtype.val heq
      rw [Subgroup.coe_one, DihedralGroup.one_def] at hv; exact absurd hv (by decide)
    have h2 : rectFlipH ≠ rectRot180 := by
      intro heq; exact absurd (congrArg Subtype.val heq) (by decide)
    rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
      ite_eq_left_iff.mpr fun hc ↦ absurd rfl hc,
      @fxptRT_flipH_eq_torusFxptFlipH n m _ _ T _ (MulAction.compHom T φ.op), ht1, ← h, htg]
  · have h1 : rectFlipV ≠ (1 : rectDihedral) := by
      intro heq; have hv := congrArg Subtype.val heq
      rw [Subgroup.coe_one, DihedralGroup.one_def] at hv; exact absurd hv (by decide)
    have h2 : rectFlipV ≠ rectRot180 := by
      intro heq; exact absurd (congrArg Subtype.val heq) (by decide)
    have h3 : rectFlipV ≠ rectFlipH := by
      intro heq; exact absurd (congrArg Subtype.val heq) (by decide)
    rw [h, ite_eq_right_iff.mpr fun hc ↦ absurd hc h1,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h2,
      ite_eq_right_iff.mpr fun hc ↦ absurd hc h3,
      @fxptRT_flipV_eq_torusFxptFlipV n m _ _ T _ (MulAction.compHom T φ.op), ht1, ← h, htg]

/-- Subgroup cardinality via Boolean filter on `DihedralGroup 4`. -/
theorem torus_card_subgroup_eq_filter {R : Subgroup (DihedralGroup 4)}
    {p : DihedralGroup 4 → Bool} (hp : ∀ g : DihedralGroup 4, g ∈ R ↔ p g = true) :
    Nat.card R = (Finset.univ.filter fun g : DihedralGroup 4 ↦ p g = true).card := by
  classical
  rw [Nat.card_eq_fintype_card, Fintype.card_of_subtype
    (Finset.univ.filter fun g : DihedralGroup 4 ↦ p g = true) (fun g ↦ by simp [hp g])]

/-- Decidable multiplicative identity verifying `tileFixedCard T g = v` on any single-orbit-type
configuration with orbit count `k` and stabilizer subgroup characterized by `pS`. -/
def torusFixedCheck (k : ℕ) (pR pS : DihedralGroup 4 → Bool)
    (g : DihedralGroup 4) (v : ℕ) : Prop :=
  k * (Finset.univ.filter fun a : DihedralGroup 4 ↦
      pR a = true ∧ pS (a * g * a⁻¹) = true).card =
    v * (Finset.univ.filter fun a : DihedralGroup 4 ↦ pR a = true ∧ pS a = true).card

/-- Unfolded characterization of `torusFixedCheck`. -/
theorem torusFixedCheck_def (k : ℕ) (pR pS : DihedralGroup 4 → Bool)
    (g : DihedralGroup 4) (v : ℕ) :
    torusFixedCheck k pR pS g v ↔
      k * (Finset.univ.filter fun a : DihedralGroup 4 ↦
          pR a = true ∧ pS (a * g * a⁻¹) = true).card =
        v * (Finset.univ.filter fun a : DihedralGroup 4 ↦ pR a = true ∧ pS a = true).card :=
  Iff.rfl

/-- Evaluate `tileFixedCard T g` on any single-orbit-type configuration from `torusFixedCheck`. -/
theorem torus_tileFixedCard_eq_of_check {R : Subgroup (DihedralGroup 4)}
    (S₀ : Subgroup R) (k : ℕ) {T : Type*} [Finite T] [MulAction Rᵐᵒᵖ T]
    (hT : IsSingleOrbitType R T S₀ k) (pR pS : DihedralGroup 4 → Bool)
    (hpR : ∀ x, x ∈ R ↔ pR x = true) (hpS : ∀ x : R, x ∈ S₀ ↔ pS x.1 = true) (g : R) (v : ℕ)
    (hv : torusFixedCheck k pR pS g.1 v) : tileFixedCard T g = v := by
  classical
  rcases exists_tileEquiv_of_orbitCountEq (orbitCountByStab_eq_canonicalOrbitTile hT) with ⟨e, he⟩
  have hteq : tileFixedCard T g = tileFixedCard (CanonicalOrbitTile R S₀ k) g := by
    rw [tileFixedCard_def, tileFixedCard_def]
    exact Nat.card_congr
      ⟨fun ⟨t, ht⟩ ↦ ⟨e t, by rw [MulAction.mem_fixedBy] at ht ⊢; rw [← he, ht]⟩,
       fun ⟨t', ht'⟩ ↦ ⟨e.symm t', by
         rw [MulAction.mem_fixedBy] at ht' ⊢
         apply e.injective; rw [he, e.apply_symm_apply, ht']⟩,
       fun ⟨t, _⟩ ↦ Subtype.ext (e.symm_apply_apply t),
       fun ⟨t', _⟩ ↦ Subtype.ext (e.apply_symm_apply t')⟩
  rw [hteq]
  have hmul := card_fixedBy_canonicalOrbitTile_mul S₀ k g
  have hcard : ∀ (Q : R → Prop) (q : DihedralGroup 4 → Bool),
      (∀ x : R, Q x ↔ q x.1 = true) →
      Nat.card {a : R // Q a} = (Finset.univ.filter fun a : DihedralGroup 4 ↦
        pR a = true ∧ q a = true).card := fun Q q hq ↦ by
    rw [Nat.card_eq_fintype_card]
    let eqv : {a : R // Q a} ≃ {a : DihedralGroup 4 // pR a = true ∧ q a = true} :=
      ⟨fun ⟨⟨a, ha⟩, hQ⟩ ↦ ⟨a, (hpR a).mp ha, (hq ⟨a, ha⟩).mp hQ⟩,
       fun ⟨a, ha, hQ⟩ ↦ ⟨⟨a, (hpR a).mpr ha⟩, (hq ⟨a, (hpR a).mpr ha⟩).mpr hQ⟩,
       fun ⟨⟨_, _⟩, _⟩ ↦ rfl, fun ⟨_, _, _⟩ ↦ rfl⟩
    rw [Fintype.card_congr eqv, Fintype.card_of_subtype
      (Finset.univ.filter fun a : DihedralGroup 4 ↦ pR a = true ∧ q a = true)
      (fun a ↦ by simp only [Finset.mem_filter, Finset.mem_univ, true_and])]
  have hS := hcard (fun a : R ↦ a ∈ S₀) pS hpS
  have hN := hcard (fun a : R ↦ a * g * a⁻¹ ∈ S₀) (fun a ↦ pS (a * g.1 * a⁻¹)) (fun a ↦ hpS _)
  have hpos : 0 < Nat.card S₀ := Nat.card_pos
  rw [hS, hN] at hmul; rw [hS] at hpos
  exact Nat.eq_of_mul_eq_mul_right hpos (hmul.trans hv)

/-- Burnside division helper for torus semidirect symmetry groups. -/
theorem torus_semidirect_orbit_card_eq_div {n m kR s : ℕ} [NeZero n] [NeZero m]
    {R : Subgroup (DihedralGroup 4)} [Fintype R]
    (φ : R →* MulAut (Multiplicative (Cell n m))) (T : Type*) [Finite T]
    [MulAction (Multiplicative (Cell n m) ⋊[φ] R)ᵐᵒᵖ (Tiling n m T)]
    (hkR : Nat.card R = kR) (hkpos : 0 < kR)
    (hsum : (∑ g : R, ∑ ab : Cell n m, Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g :
        Multiplicative (Cell n m) ⋊[φ] R)))) = s) :
    Nat.card (MulAction.orbitRel.Quotient
      (Multiplicative (Cell n m) ⋊[φ] R)ᵐᵒᵖ (Tiling n m T)) = s / (n * m * kR) := by
  classical
  let _ : Fintype T := Fintype.ofFinite T
  let _ : Fintype (Multiplicative (Cell n m)) := Fintype.ofEquiv (Cell n m) Multiplicative.ofAdd
  have hburn := burnside_nat (Multiplicative (Cell n m) ⋊[φ] R) (Tiling n m T)
  rw [show Fintype.card (Multiplicative (Cell n m) ⋊[φ] R) = n * m * kR by
    rw [card_semidirect, Fintype.card_congr Multiplicative.toAdd, card_cell,
      ← Nat.card_eq_fintype_card, hkR]] at hburn
  let eG : Cell n m × R ≃ Multiplicative (Cell n m) ⋊[φ] R :=
    ⟨fun p ↦ ⟨Multiplicative.ofAdd p.1, p.2⟩, fun x ↦ (Multiplicative.toAdd x.left, x.right),
     fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Fintype.sum_equiv eG _ (fun x ↦ Fintype.card (MulAction.fixedBy (Tiling n m T)
    (MulOpposite.op x))) (fun _ ↦ rfl), Fintype.sum_prod_type, Finset.sum_comm] at hburn
  rw [show (∑ g : R, ∑ ab : Cell n m, Fintype.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (eG (ab, g))))) = s by
    rw [← hsum]; exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦
      Nat.card_eq_fintype_card.symm] at hburn
  exact Nat.eq_div_of_mul_eq_left
    (Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) hkpos).ne' hburn

/-! ### Rectangular Torus Master Evaluators -/

private lemma rectTorusD4Eval_eq {T : Type*} [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    {S₀ : Subgroup rectDihedral} {k t1 tRR tF tFV : ℕ}
    (hT : IsSingleOrbitType rectDihedral T S₀ k)
    (pS : DihedralGroup 4 → Bool) (hpS : ∀ x : rectDihedral, x ∈ S₀ ↔ pS x.1 = true)
    (hchk : torusFixedCheck k isRectDihedralElem pS 1 t1 ∧
      torusFixedCheck k isRectDihedralElem pS rot180 tRR ∧
      torusFixedCheck k isRectDihedralElem pS flipH tF ∧
      torusFixedCheck k isRectDihedralElem pS flipV tFV) (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) =
      rectTorusD4Eval n m t1 tRR tF tFV := by
  have hburn := rectTorus_orbit_count_mul n m rectDihedral le_rfl T
  have hcard : Nat.card rectDihedral = 4 := by rw [Nat.card_eq_fintype_card, card_rectDihedral]
  have huniv : (Finset.univ : Finset rectDihedral) = {1, rectRot180, rectFlipH, rectFlipV} := by
    ext g; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    exact rectDihedral_cases g
  have hne : (1 : rectDihedral) ≠ rectRot180 ∧ (1 : rectDihedral) ≠ rectFlipH ∧
      (1 : rectDihedral) ≠ rectFlipV ∧ rectRot180 ≠ rectFlipH ∧ rectRot180 ≠ rectFlipV ∧
      rectFlipH ≠ rectFlipV := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> intro h <;> have hv := congrArg Subtype.val h <;>
      (try simp only [Subgroup.coe_one, DihedralGroup.one_def] at hv) <;>
      exact absurd hv (by decide)
  rw [hcard, huniv, Finset.sum_insert (by simp [hne.1, hne.2.1, hne.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.1, hne.2.2.2.2.1]),
    Finset.sum_insert (by simp [hne.2.2.2.2.2]), Finset.sum_singleton,
    fxptRT_one, fxptRT_rot180_eq_torusFxptRot180, fxptRT_flipH_eq_torusFxptFlipH,
    fxptRT_flipV_eq_torusFxptFlipV,
    torus_tileFixedCard_eq_of_check S₀ k hT isRectDihedralElem pS mem_rectDihedral_bool hpS 1 t1
      hchk.1,
    torus_tileFixedCard_eq_of_check S₀ k hT isRectDihedralElem pS mem_rectDihedral_bool hpS
      rectRot180 tRR hchk.2.1,
    torus_tileFixedCard_eq_of_check S₀ k hT isRectDihedralElem pS mem_rectDihedral_bool hpS
      rectFlipH tF hchk.2.2.1,
    torus_tileFixedCard_eq_of_check S₀ k hT isRectDihedralElem pS mem_rectDihedral_bool hpS
      rectFlipV tFV hchk.2.2.2] at hburn
  refine Nat.eq_div_of_mul_eq_left
    (Nat.mul_pos (Nat.mul_pos (NeZero.pos n) (NeZero.pos m)) (by decide)).ne' ?_
  rw [hburn]; unfold torusFxptId; ring

private lemma rectTorusOrder2_eval {R : Subgroup (DihedralGroup 4)} (hR : R ≤ rectDihedral)
    (g₀ : R) (hgne : (1 : DihedralGroup 4) ≠ g₀.1)
    (pR : DihedralGroup 4 → Bool) (hpR : ∀ x, x ∈ R ↔ pR x = true)
    (hgen : ∀ x : DihedralGroup 4, x ∈ R ↔ x = 1 ∨ x = g₀.1) (hcard : Nat.card R = 2)
    (φ : rectDihedral →* R) (hφ : φ ⟨g₀.1, hR g₀.2⟩ = g₀)
    {T : Type*} [Finite T] [MulAction Rᵐᵒᵖ T] {S₀ : Subgroup R} {k t1 tg : ℕ}
    (hT : IsSingleOrbitType R T S₀ k)
    (pS : DihedralGroup 4 → Bool) (hpS : ∀ x : R, x ∈ S₀ ↔ pS x.1 = true)
    (hchk : torusFixedCheck k pR pS 1 t1 ∧ torusFixedCheck k pR pS g₀.1 tg)
    (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (MulAction.orbitRel.Quotient (RectTorusGroup n m R hR)ᵐᵒᵖ (Tiling n m T)) =
      (torusFxptId n m t1 +
        @fxptRT n m _ _ T (MulAction.compHom T φ.op) ⟨g₀.1, hR g₀.2⟩) / (n * m * 2) := by
  let _ : Fintype R := Fintype.ofFinite _
  refine torus_semidirect_orbit_card_eq_div _ T hcard (by decide) ?_
  have huniv : (Finset.univ : Finset R) = {1, g₀} := by
    ext ⟨x, hx⟩; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
    rcases (hgen x).mp hx with rfl | rfl; exacts [Or.inl rfl, Or.inr rfl]
  rw [huniv, Finset.sum_pair (fun h ↦ hgne (congrArg Subtype.val h))]
  have h1 : (∑ ab : Cell n m, Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) (1 : R) :
        RectTorusGroup n m R hR)))) = @fxptRT n m _ _ T (MulAction.compHom T φ.op) 1 := by
    rw [@fxptRT_def n m _ _ T (MulAction.compHom T φ.op)]
    exact Finset.sum_congr rfl fun ab _ ↦
      fixedBy_compHom_card _ _ φ _ _ (fun _ ↦ rfl) (map_one φ)
  have hg : (∑ ab : Cell n m, Nat.card (MulAction.fixedBy (Tiling n m T)
      (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab) g₀ :
        RectTorusGroup n m R hR)))) =
      @fxptRT n m _ _ T (MulAction.compHom T φ.op) ⟨g₀.1, hR g₀.2⟩ := by
    rw [@fxptRT_def n m _ _ T (MulAction.compHom T φ.op)]
    exact Finset.sum_congr rfl fun ab _ ↦
      fixedBy_compHom_card _ _ φ _ _ (fun _ ↦ rfl) hφ
  rw [h1, hg, @fxptRT_one n m _ _ T _ (MulAction.compHom T φ.op), tileFixedCard_compHom, map_one,
    torus_tileFixedCard_eq_of_check S₀ k hT pR pS hpR hpS 1 t1 hchk.1]
  rfl

private lemma rectTorusFEval_eq {T : Type*} [Finite T] [MulAction flipHSubgroupᵐᵒᵖ T]
    {S₀ : Subgroup flipHSubgroup} {k t1 tF : ℕ}
    (hT : IsSingleOrbitType flipHSubgroup T S₀ k)
    (pS : DihedralGroup 4 → Bool) (hpS : ∀ x : flipHSubgroup, x ∈ S₀ ↔ pS x.1 = true)
    (hchk : torusFixedCheck k isFlipHElem pS 1 t1 ∧
      torusFixedCheck k isFlipHElem pS flipH tF) (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m flipHSubgroup flipHSubgroup_le_rectDihedral)ᵐᵒᵖ
        (Tiling n m T)) = rectTorusFEval n m t1 tF := by
  let f₀ : flipHSubgroup := ⟨flipH, Subgroup.mem_zpowers _⟩
  let φ := (torusReflRetract f₀ (Subtype.ext flipH_sq)).comp rectDihedral.subtype
  rw [rectTorusOrder2_eval flipHSubgroup_le_rectDihedral f₀
    (by rw [DihedralGroup.one_def]; decide) isFlipHElem mem_flipHSubgroup_bool
    (fun _ ↦ mem_zpowers_inv_iff flipH_sq)
    (by rw [torus_card_subgroup_eq_filter mem_flipHSubgroup_bool]; decide) φ rfl hT pS hpS hchk
      n m]
  change (_ + @fxptRT n m _ _ T (MulAction.compHom T φ.op) rectFlipH) / _ = _
  rw [@fxptRT_flipH_eq_torusFxptFlipH n m _ _ T _ (MulAction.compHom T φ.op),
    tileFixedCard_compHom, tileFixedCard_compHom, map_one, show φ rectFlipH = f₀ from rfl,
    torus_tileFixedCard_eq_of_check S₀ k hT isFlipHElem pS mem_flipHSubgroup_bool hpS 1 t1
      hchk.1,
    torus_tileFixedCard_eq_of_check S₀ k hT isFlipHElem pS mem_flipHSubgroup_bool hpS f₀ tF
      hchk.2]
  rfl

private lemma rectTorusRREval_eq {T : Type*} [Finite T] [MulAction rot180Subgroupᵐᵒᵖ T]
    {S₀ : Subgroup rot180Subgroup} {k t1 tRR : ℕ}
    (hT : IsSingleOrbitType rot180Subgroup T S₀ k)
    (pS : DihedralGroup 4 → Bool) (hpS : ∀ x : rot180Subgroup, x ∈ S₀ ↔ pS x.1 = true)
    (hchk : torusFixedCheck k isRot180Elem pS 1 t1 ∧
      torusFixedCheck k isRot180Elem pS rot180 tRR) (n m : ℕ) [NeZero n] [NeZero m] :
    Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rot180Subgroup rot180Subgroup_le_rectDihedral)ᵐᵒᵖ
        (Tiling n m T)) = rectTorusRREval n m t1 tRR := by
  let rr₀ : rot180Subgroup := ⟨rot180, Subgroup.mem_zpowers _⟩
  let φ := torusRectRetractRR rr₀ (Subtype.ext rot180_sq)
  rw [rectTorusOrder2_eval rot180Subgroup_le_rectDihedral rr₀
    (by rw [DihedralGroup.one_def]; decide) isRot180Elem mem_rot180Subgroup_bool
    (fun _ ↦ mem_zpowers_inv_iff rot180_sq)
    (by rw [torus_card_subgroup_eq_filter mem_rot180Subgroup_bool]; decide) φ rfl hT pS hpS hchk
      n m]
  change (_ + @fxptRT n m _ _ T (MulAction.compHom T φ.op) rectRot180) / _ = _
  rw [@fxptRT_rot180_eq_torusFxptRot180 n m _ _ T _ (MulAction.compHom T φ.op),
    tileFixedCard_compHom, tileFixedCard_compHom, map_one, show φ rectRot180 = rr₀ from rfl,
    torus_tileFixedCard_eq_of_check S₀ k hT isRot180Elem pS mem_rot180Subgroup_bool hpS 1 t1
      hchk.1,
    torus_tileFixedCard_eq_of_check S₀ k hT isRot180Elem pS mem_rot180Subgroup_bool hpS rr₀ tRR
      hchk.2]
  rfl

/-! ### Rectangular Torus Orbit-Count Tables and Illustration Counts -/

/-- Count of $n \times m$ rectangular-torus tilings up to $D_4 = \langle r^2, f \rangle$ for any
tile set $T$ consisting of two $D_4$-fixed orbits ($\mathcal{O}^{D_4}_{D_4}(T) = 2$), together
with the $7 \times 7$ table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_rr_f_rr_f (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T ⊤ 2) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectTorusD4Eval n m 2 2 2 2) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦
      rectTorusD4Eval (i.1 + 1) (j.1 + 1) 2 2 2 2) =
      [[2, 3, 4, 6, 8, 13, 18], [3, 7, 13, 34, 78, 237, 687], [4, 13, 36, 158, 708, 4236, 26412],
       [6, 34, 158, 1459, 14676, 184854, 2445918],
       [8, 78, 708, 14676, 340880, 8999762, 245619576],
       [13, 237, 4236, 184854, 8999762, 478070832, 26185264801],
       [18, 687, 26412, 2445918, 245619576, 26185264801, 2872221202512]] :=
  ⟨fun n m _ _ ↦ rectTorusD4Eval_eq hT (fun _ ↦ true) (fun _ ↦ by simp) ⟨rfl, rfl, rfl, rfl⟩ n m,
    by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to $D_4 = \langle r^2, f \rangle$ for any
tile set $T$ consisting of a single orbit with stabilizer $\langle f \rangle$
($\mathcal{O}^{D_4}_{\langle f \rangle}(T) = 1$), together with the $7 \times 7$ table of values
for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_rr_f_f (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectFlipH) 1) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectTorusD4Eval n m 2 0 2 0) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦
      rectTorusD4Eval (i.1 + 1) (j.1 + 1) 2 0 2 0) =
      [[1, 2, 2, 4, 4, 9, 10], [2, 5, 9, 26, 62, 205, 623], [2, 8, 22, 120, 600, 3936, 25556],
       [4, 22, 126, 1267, 14164, 181782, 2437726],
       [4, 44, 592, 13600, 337192, 8965354, 245501608],
       [8, 135, 3936, 178366, 8980642, 477655760, 26184041441],
       [9, 362, 25314, 2404372, 245479140, 26179947021, 2872203226920]] :=
  ⟨fun n m _ _ ↦ rectTorusD4Eval_eq hT isFlipHElem (fun _ ↦ by
    rw [← mem_flipHSubgroup_bool, flipHSubgroup]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩)
    (by unfold torusFixedCheck; rw [DihedralGroup.one_def]; decide) n m, by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to $D_4 = \langle r^2, f \rangle$ for any
tile set $T$ consisting of a single orbit with stabilizer $\langle r^2 \rangle$
($\mathcal{O}^{D_4}_{\langle r^2 \rangle}(T) = 1$), together with the $7 \times 7$ table of values
for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_rr_f_rr (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T (Subgroup.zpowers rectRot180) 1) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectTorusD4Eval n m 2 2 0 0) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦
      rectTorusD4Eval (i.1 + 1) (j.1 + 1) 2 2 0 0) =
      [[1, 2, 2, 4, 4, 8, 9], [2, 5, 8, 22, 44, 135, 362], [2, 8, 24, 120, 612, 3892, 25482],
       [4, 22, 120, 1203, 13600, 177342, 2404372],
       [4, 44, 612, 13600, 337600, 8962618, 245492244],
       [8, 135, 3892, 177342, 8962618, 477371760, 26179772237],
       [9, 362, 25482, 2404372, 245492244, 26179772237, 2872202028544]] :=
  ⟨fun n m _ _ ↦ rectTorusD4Eval_eq hT isRot180Elem (fun _ ↦ by
    rw [← mem_rot180Subgroup_bool, rot180Subgroup]
    exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, congrArg Subtype.val hk⟩, fun ⟨k, hk⟩ ↦ ⟨k, Subtype.ext hk⟩⟩)
    (by unfold torusFixedCheck; rw [DihedralGroup.one_def]; decide) n m, by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to $D_4 = \langle r^2, f \rangle$ for any
tile set $T$ consisting of a single free $D_4$-orbit ($\mathcal{O}^{D_4}_{\mathbbm{1}}(T) = 1$),
together with the $6 \times 6$ table of values for $1 \le n, m \le 6$. -/
theorem prop_nXmTorus_rr_f_id (T : Type*) [Finite T] [MulAction rectDihedralᵐᵒᵖ T]
    (hT : IsSingleOrbitType rectDihedral T ⊥ 1) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rectDihedral le_rfl)ᵐᵒᵖ (Tiling n m T)) = rectTorusD4Eval n m 4 0 0 0) ∧
    List.ofFn (fun i : Fin 6 ↦ List.ofFn fun j : Fin 6 ↦
      rectTorusD4Eval (i.1 + 1) (j.1 + 1) 4 0 0 0) =
      [[1, 4, 6, 23, 52, 194], [4, 28, 194, 2196, 26524, 351588],
       [6, 194, 7296, 350573, 17895736, 954495904],
       [23, 2196, 350573, 67136624, 13744131446, 2932037300956],
       [52, 26524, 17895736, 13744131446, 11258999068672, 9607679419823148],
       [194, 351588, 954495904, 2932037300956, 9607679419823148, 32794211709502184448]] :=
  ⟨fun n m _ _ ↦ rectTorusD4Eval_eq hT isOneElem (fun _ ↦ by
    rw [← mem_bot_dihedral_bool, Subgroup.mem_bot, Subgroup.mem_bot, Subtype.ext_iff]; rfl)
    (by unfold torusFixedCheck; rw [DihedralGroup.one_def]; decide) n m, by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to $\langle f \rangle$ for any tile set $T$
consisting of two $\langle f \rangle$-fixed orbits
($\mathcal{O}^{\langle f \rangle}_{\langle f \rangle}(T) = 2$), together with the $7 \times 7$
table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_f_f (T : Type*) [Finite T] [MulAction flipHSubgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType flipHSubgroup T ⊤ 2) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m flipHSubgroup flipHSubgroup_le_rectDihedral)ᵐᵒᵖ
        (Tiling n m T)) = rectTorusFEval n m 2 2) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦
      rectTorusFEval (i.1 + 1) (j.1 + 1) 2 2) =
      [[2, 3, 4, 6, 8, 14, 20], [3, 7, 14, 40, 108, 362, 1182],
       [4, 13, 44, 218, 1200, 7700, 51112], [6, 34, 226, 2386, 27936, 361244, 4869276],
       [8, 78, 1184, 26892, 674384, 17920876, 491003216],
       [13, 237, 7700, 354680, 17950356, 955180432, 52367383810],
       [18, 687, 50628, 4804062, 490958280, 52359294854, 5744406453840]] :=
  ⟨fun n m _ _ ↦ rectTorusFEval_eq hT (fun _ ↦ true) (fun _ ↦ by simp) ⟨rfl, rfl⟩ n m, by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to $\langle f \rangle$ for any tile set $T$
consisting of a single free $\langle f \rangle$-orbit
($\mathcal{O}^{\langle f \rangle}_{\mathbbm{1}}(T) = 1$), together with the $7 \times 7$ table of
values for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_f_id (T : Type*) [Finite T] [MulAction flipHSubgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType flipHSubgroup T ⊥ 1) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m flipHSubgroup flipHSubgroup_le_rectDihedral)ᵐᵒᵖ
        (Tiling n m T)) = rectTorusFEval n m 2 0) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦
      rectTorusFEval (i.1 + 1) (j.1 + 1) 2 0) =
      [[1, 2, 2, 4, 4, 8, 10], [2, 5, 8, 24, 56, 190, 596],
       [2, 9, 32, 186, 1096, 7356, 49940], [4, 26, 182, 2130, 26296, 350316, 4794376],
       [4, 62, 1096, 26380, 671104, 17899020, 490853416],
       [9, 205, 7356, 350584, 17897924, 954481360, 52357796826],
       [10, 623, 49940, 4795870, 490853416, 52357896710, 5744387279872]] :=
  ⟨fun n m _ _ ↦ rectTorusFEval_eq hT isOneElem (fun _ ↦ by
    rw [← mem_bot_dihedral_bool, Subgroup.mem_bot, Subgroup.mem_bot, Subtype.ext_iff]; rfl)
    (by unfold torusFixedCheck; rw [DihedralGroup.one_def]; decide) n m, by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to $\langle r^2 \rangle$ for any tile set
$T$ consisting of two $\langle r^2 \rangle$-fixed orbits
($\mathcal{O}^{\langle r^2 \rangle}_{\langle r^2 \rangle}(T) = 2$), together with the $7 \times 7$
table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_rr_rr (T : Type*) [Finite T] [MulAction rot180Subgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType rot180Subgroup T ⊤ 2) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rot180Subgroup rot180Subgroup_le_rectDihedral)ᵐᵒᵖ
        (Tiling n m T)) = rectTorusRREval n m 2 2) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦
      rectTorusRREval (i.1 + 1) (j.1 + 1) 2 2) =
      [[2, 3, 4, 6, 8, 13, 18], [3, 7, 13, 34, 78, 237, 687],
       [4, 13, 48, 224, 1224, 7696, 50964], [6, 34, 224, 2302, 27012, 353384, 4806078],
       [8, 78, 1224, 27012, 675200, 17920860, 490984488],
       [13, 237, 7696, 353384, 17920860, 954677952, 52359294790],
       [18, 687, 50964, 4806078, 490984488, 52359294790, 5744404057088]] :=
  ⟨fun n m _ _ ↦ rectTorusRREval_eq hT (fun _ ↦ true) (fun _ ↦ by simp) ⟨rfl, rfl⟩ n m, by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to $\langle r^2 \rangle$ for any tile set
$T$ consisting of a single free $\langle r^2 \rangle$-orbit
($\mathcal{O}^{\langle r^2 \rangle}_{\mathbbm{1}}(T) = 1$), together with the $7 \times 7$ table
of values for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_rr_id (T : Type*) [Finite T] [MulAction rot180Subgroupᵐᵒᵖ T]
    (hT : IsSingleOrbitType rot180Subgroup T ⊥ 1) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m rot180Subgroup rot180Subgroup_le_rectDihedral)ᵐᵒᵖ
        (Tiling n m T)) = rectTorusRREval n m 2 0) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦
      rectTorusRREval (i.1 + 1) (j.1 + 1) 2 0) =
      [[1, 2, 2, 4, 4, 9, 10], [2, 5, 9, 26, 62, 205, 623],
       [2, 9, 32, 192, 1096, 7440, 49940], [4, 26, 192, 2174, 26500, 351336, 4797886],
       [4, 62, 1096, 26500, 671104, 17904476, 490853416],
       [9, 205, 7440, 351336, 17904476, 954546880, 52358246214],
       [10, 623, 49940, 4797886, 490853416, 52358246214, 5744387279872]] :=
  ⟨fun n m _ _ ↦ rectTorusRREval_eq hT isOneElem (fun _ ↦ by
    rw [← mem_bot_dihedral_bool, Subgroup.mem_bot, Subgroup.mem_bot, Subtype.ext_iff]; rfl)
    (by unfold torusFixedCheck; rw [DihedralGroup.one_def]; decide) n m, by decide⟩

/-- Count of $n \times m$ rectangular-torus tilings up to toroidal shifts alone for any 2-element
tile set $T$ ($\mathcal{O}^{\mathbbm{1}}_{\mathbbm{1}}(T) = 2$), together with the $7 \times 7$
table of values for $1 \le n, m \le 7$. -/
theorem prop_nXmTorus_id_id (T : Type*) [Finite T]
    [MulAction (⊥ : Subgroup (DihedralGroup 4))ᵐᵒᵖ T]
    (hT : IsSingleOrbitType (⊥ : Subgroup (DihedralGroup 4)) T ⊤ 2) :
    (∀ n m : ℕ, [NeZero n] → [NeZero m] → Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup n m ⊥ bot_le)ᵐᵒᵖ (Tiling n m T)) = rectTorusIdEval n m 2) ∧
    List.ofFn (fun i : Fin 7 ↦ List.ofFn fun j : Fin 7 ↦ rectTorusIdEval (i.1 + 1) (j.1 + 1) 2) =
      [[2, 3, 4, 6, 8, 14, 20], [3, 7, 14, 40, 108, 362, 1182],
       [4, 14, 64, 352, 2192, 14624, 99880], [6, 40, 352, 4156, 52488, 699600, 9587580],
       [8, 108, 2192, 52488, 1342208, 35792568, 981706832],
       [14, 362, 14624, 699600, 35792568, 1908897152, 104715443852],
       [20, 1182, 99880, 9587580, 981706832, 104715443852, 11488774559744]] := by
  refine ⟨fun n m _ _ ↦ ?_, by decide⟩
  let _ : Fintype (⊥ : Subgroup (DihedralGroup 4)) := Fintype.ofFinite _
  have hcard : Nat.card (⊥ : Subgroup (DihedralGroup 4)) = 1 := by
    rw [torus_card_subgroup_eq_filter mem_bot_dihedral_bool]; decide
  simpa [rectTorusIdEval] using torus_semidirect_orbit_card_eq_div (n := n) (m := m) _ T hcard
    (by decide) (s := torusFxptId n m 2) (by
      have huniv : (Finset.univ : Finset (⊥ : Subgroup (DihedralGroup 4))) = {1} := by
        ext ⟨g, hg⟩; simp only [Finset.mem_univ, Finset.mem_singleton, true_iff]
        exact Subtype.ext (Subgroup.mem_bot.mp hg)
      rw [huniv, Finset.sum_singleton]
      let φ : rectDihedral →* (⊥ : Subgroup (DihedralGroup 4)) := 1
      have h1 : (∑ ab : Cell n m, Nat.card (MulAction.fixedBy (Tiling n m T)
          (MulOpposite.op (SemidirectProduct.mk (Multiplicative.ofAdd ab)
            (1 : (⊥ : Subgroup (DihedralGroup 4))) : RectTorusGroup n m ⊥ bot_le)))) =
          @fxptRT n m _ _ T (MulAction.compHom T φ.op) 1 := by
        rw [@fxptRT_def n m _ _ T (MulAction.compHom T φ.op)]
        exact Finset.sum_congr rfl fun ab _ ↦
          fixedBy_compHom_card _ _ φ _ _ (fun _ ↦ rfl) rfl
      rw [h1, @fxptRT_one n m _ _ T _ (MulAction.compHom T φ.op), tileFixedCard_compHom, map_one,
        torus_tileFixedCard_eq_of_check ⊤ 2 hT isOneElem (fun _ ↦ true) mem_bot_dihedral_bool
          (fun _ ↦ by simp) 1 2 rfl]
      rfl)

/-- On the $3 \times 2$ rectangular torus under toroidal shifts alone, the canonical 2-tile set
$T$ satisfying $\mathcal{O}^{\mathbbm{1}}_{\mathbbm{1}}(T) = 2$ yields $14$ distinct tilings (and
hence not $15$). -/
theorem counterexample_illus_nXmTorus_id_id_3x2 :
    let T := CanonicalOrbitTile (⊥ : Subgroup (DihedralGroup 4)) ⊤ 2
    IsSingleOrbitType (⊥ : Subgroup (DihedralGroup 4)) T ⊤ 2 ∧
    Nat.card (MulAction.orbitRel.Quotient (RectTorusGroup 3 2 ⊥ bot_le)ᵐᵒᵖ (Tiling 3 2 T)) = 14 ∧
    Nat.card (MulAction.orbitRel.Quotient
      (RectTorusGroup 3 2 ⊥ bot_le)ᵐᵒᵖ (Tiling 3 2 T)) ≠ 15 := by
  have hcfg := isSingleOrbitType_canonicalOrbitTile (⊥ : Subgroup (DihedralGroup 4)) ⊤ 2
  have h14 : Nat.card (MulAction.orbitRel.Quotient (RectTorusGroup 3 2 ⊥ bot_le)ᵐᵒᵖ
      (Tiling 3 2 (CanonicalOrbitTile (⊥ : Subgroup (DihedralGroup 4)) ⊤ 2))) = 14 := by
    rw [(prop_nXmTorus_id_id _ hcfg).1 3 2]; decide
  exact ⟨hcfg, h14, by omega⟩

/-- Exact orbit counts for the nine small rectangular-torus tiling configurations on $3 \times 2$
and $2 \times 2$ tori across all subgroups $R \le D_4$ and canonical single-orbit-type tile
sets. -/
theorem illustrations_B_4_counts :
    let rc (n m : ℕ) (R : Subgroup (DihedralGroup 4)) (hR : R ≤ rectDihedral)
        (S₀ : Subgroup R) (k : ℕ) :=
      Nat.card (MulAction.orbitRel.Quotient (RectTorusGroup n m R hR)ᵐᵒᵖ
        (Tiling n m (CanonicalOrbitTile R S₀ k)))
    rc 3 2 rectDihedral le_rfl ⊤ 2 = 13 ∧
    rc 3 2 rectDihedral le_rfl (Subgroup.zpowers rectFlipH) 1 = 8 ∧
    rc 3 2 rectDihedral le_rfl (Subgroup.zpowers rectRot180) 1 = 8 ∧
    rc 2 2 rectDihedral le_rfl ⊥ 1 = 28 ∧
    rc 2 2 flipHSubgroup flipHSubgroup_le_rectDihedral ⊤ 2 = 7 ∧
    rc 3 2 flipHSubgroup flipHSubgroup_le_rectDihedral ⊥ 1 = 9 ∧
    rc 3 2 rot180Subgroup rot180Subgroup_le_rectDihedral ⊤ 2 = 13 ∧
    rc 3 2 rot180Subgroup rot180Subgroup_le_rectDihedral ⊥ 1 = 9 ∧
    rc 3 2 ⊥ bot_le ⊤ 2 = 14 := by
  dsimp only; let w := isSingleOrbitType_canonicalOrbitTile
  exact ⟨((prop_nXmTorus_rr_f_rr_f _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmTorus_rr_f_f _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmTorus_rr_f_rr _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmTorus_rr_f_id _ (w _ _ _)).1 2 2).trans (by decide),
    ((prop_nXmTorus_f_f _ (w _ _ _)).1 2 2).trans (by decide),
    ((prop_nXmTorus_f_id _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmTorus_rr_rr _ (w _ _ _)).1 3 2).trans (by decide),
    ((prop_nXmTorus_rr_id _ (w _ _ _)).1 3 2).trans (by decide),
    counterexample_illus_nXmTorus_id_id_3x2.2.1⟩
end Papers.arxiv_2311_13072
