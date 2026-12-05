module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sándor Jenei, "Densification in classes of
   involutive commutative residuated lattices", arXiv:2312.05845,
   https://arxiv.org/abs/2312.05845. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv-2312.05845/README.md.
-/

public import Papers.arxiv_2312_05845.FLeAndBunch

import Mathlib.Algebra.Order.Group.Defs

/-!
# Group Representation of Odd or Even Involutive $\mathrm{FL}_e$-Chains

This module formalizes Theorem 3.1(A) (`BUNCH_X` item `(A)`, lines 574–683) of Sándor
Jenei, *"Densification in classes of involutive commutative residuated lattices"*
(`arXiv:2312.05845`): the construction of the bunch of layer groups `chainToBunch` from an odd or
even involutive $\mathrm{FL}_e$-chain $\mathbf{X} \in \mathfrak{I}^{\mathfrak{c}}_{\mathfrak{01}}$.

## Main declarations

- `skeletonPred`, `Skeleton`, `skeletonPred_iff_exists_himp_self`: the skeleton $\kappa$ of
  positive idempotents $\{u \ge 1 \mid u \cdot u = u\} = \{x \to x \mid x \in X\}$ with its
  induced linear order and bottom element $1$.
- `partOfSkeleton`: the three-way partition $\kappa_o, \kappa_J, \kappa_I$.
- `layerSet`, `invertibleSubPred`, `dotSet`: the layers $L_u$, invertible subgroups
  $H_u = \{x \in L_u \mid x u' < x\} = \{x \in L_u \mid \exists y \in L_u,\; x y = u\}$, and
  dotted sets $\accentset{\bullet}H_u = \{x u' \mid x \in H_u\}$.
- `LayerGroupCarrier`, `LayerGroupCarrier.commGroup`, `LayerGroupCarrier.instLinearOrder`,
  `LayerGroupCarrier.isOrderedMonoid`, `LayerGroupCarrier.invertibleSubgroup`: the ordered
  abelian layer groups $\bm{G}_u$ and subgroups $\bm{H}_u \le \bm{G}_u$.
- `chainToBunch`: the bunch of layer groups $\mathcal{X}_{\mathbf{X}}$ satisfying `(D1)`, `(D2)`,
  `(G1)`, `(G3)`, and `(G2)`, together with API lemmas `chainToBunch.tr_apply`,
  `chainToBunch.mul_of_mem`, `chainToBunch.inv_of_mem`, `chainToBunch.mem_kappaO`,
  `chainToBunch.mem_kappaJ`, `chainToBunch.mem_kappaI`, and `chainToBunch.kappaO_iff_isOddFLe`.

## Source correspondence

- `IULfp_SSC.tex` (Section 3, Theorem 3.1(A), lines 574–683):
  - Eq. `(4)` (`IGYleszSKELETON`): `Skeleton`, `skeletonPred_iff_exists_himp_self`.
  - Skeleton partition table: `partOfSkeleton`.
  - Eq. `(5)` (`XHiGYkESZUL`): `layerSet`, `invertibleSubPred`,
    `invertibleSubPred_iff_exists_mul_eq`, `dotSet`.
  - Eq. `(6)–(10)` (`DEFcsopi`–`MapAzSzorzas`): `LayerGroupCarrier`,
    `LayerGroupCarrier.commGroup`, `chainToBunch`.
-/

@[expose] public section

namespace Papers.arxiv_2312_05845

universe u

section ResiduationCalculus

private lemma himp_anti_left {X : Type*} [CommResiduatedLattice X]
    {x y : X} (h : x ≤ y) (z : X) : y ⇨ z ≤ x ⇨ z := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  exact (ResiduatedLattice.mul_mono h le_rfl).trans (CommResiduatedLattice.mul_himp_le y z)

private lemma himp_mono_right {X : Type*} [CommResiduatedLattice X]
    (x : X) {y z : X} (h : y ≤ z) : x ⇨ y ≤ x ⇨ z := by
  rw [← CommResiduatedLattice.mul_le_iff_le_himp]
  exact (CommResiduatedLattice.mul_himp_le x y).trans h

private lemma le_himp_himp {X : Type*} [CommResiduatedLattice X] (x v : X) :
    x ≤ (x ⇨ v) ⇨ v :=
  CommResiduatedLattice.mul_le_iff_le_himp.mp (CommResiduatedLattice.himp_mul_le x v)

private lemma himp_himp_himp {X : Type*} [CommResiduatedLattice X] (x v : X) :
    ((x ⇨ v) ⇨ v) ⇨ v = x ⇨ v :=
  le_antisymm (himp_anti_left (le_himp_himp x v) v) (le_himp_himp (x ⇨ v) v)

private lemma himp_eq_curry {X : Type*} [CommResiduatedLattice X] (x y z : X) :
    (x * y) ⇨ z = x ⇨ (y ⇨ z) := by
  apply le_antisymm
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← CommResiduatedLattice.mul_le_iff_le_himp,
      ← mul_assoc, mul_comm y x]
    exact CommResiduatedLattice.mul_himp_le (x * y) z
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_assoc, mul_left_comm x y]
    exact (ResiduatedLattice.mul_mono le_rfl (CommResiduatedLattice.mul_himp_le x (y ⇨ z))).trans
      (CommResiduatedLattice.mul_himp_le y z)

private lemma himp_mul_himp_himp {X : Type*} [CommResiduatedLattice X] (x y v : X) :
    (x * ((y ⇨ v) ⇨ v)) ⇨ v = (x * y) ⇨ v := by
  apply le_antisymm
  · exact himp_anti_left (ResiduatedLattice.mul_mono le_rfl (le_himp_himp y v)) v
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, himp_eq_curry,
      mul_assoc, mul_left_comm x ((y ⇨ v) ⇨ v)]
    exact (ResiduatedLattice.mul_mono le_rfl (CommResiduatedLattice.mul_himp_le x (y ⇨ v))).trans
      (CommResiduatedLattice.himp_mul_le (y ⇨ v) v)

section OddEvenCalculus
variable {X : Type*} [FLeAlgebra X]

/-- In an involutive $\mathrm{FL}_e$-algebra, $(x \to x)' = x \cdot x'$. -/
theorem resCompl_himp_self [IsInvolutiveFLe X] (x : X) :
    resCompl (x ⇨ x) = x * resCompl x := by
  rw [himp_eq_resCompl_mul_resCompl, resCompl_resCompl]

/-- In an involutive $\mathrm{FL}_e$-algebra, $x' \to x' = x \to x$. -/
theorem himp_self_resCompl [IsInvolutiveFLe X] (x : X) :
    resCompl x ⇨ resCompl x = x ⇨ x := by
  apply resCompl_injective
  rw [resCompl_himp_self, resCompl_himp_self, resCompl_resCompl, mul_comm]

/-- Self-residuum $x \to x$ is idempotent. -/
theorem himp_self_mul_self (x : X) : (x ⇨ x) * (x ⇨ x) = x ⇨ x := by
  apply le_antisymm
  · rw [← CommResiduatedLattice.mul_le_iff_le_himp, ← mul_assoc]
    exact (ResiduatedLattice.mul_mono (CommResiduatedLattice.mul_himp_le x x) le_rfl).trans
      (CommResiduatedLattice.mul_himp_le x x)
  · simpa only [mul_one] using
      ResiduatedLattice.mul_mono (le_refl (x ⇨ x)) (CommResiduatedLattice.himp_self_ge_one x)

/-- In an involutive $\mathrm{FL}_e$-algebra, $(x \cdot (x \to y))' = x \to (x \cdot y')$. -/
theorem resCompl_mul_himp [IsInvolutiveFLe X] (x y : X) :
    resCompl (x * (x ⇨ y)) = x ⇨ (x * resCompl y) := by
  rw [himp_eq_resCompl_mul_resCompl x y, ← himp_eq_resCompl_mul_resCompl x (x * resCompl y)]

/-- In an odd or even $\mathrm{FL}_e$-algebra, $f \le 1$. -/
theorem falsum_le_one_of_oddOrEven (hoe : IsOddOrEvenFLe X) : (FLeAlgebra.falsum : X) ≤ 1 := by
  rcases hoe with _ | _
  · exact le_of_eq falsum_eq_one
  · exact falsum_lt_one.le

/-- In an odd or even $\mathrm{FL}_e$-algebra, $x < 1 \implies x \le f$. -/
theorem lt_one_imp_le_falsum (hoe : IsOddOrEvenFLe X) {x : X} (hx : x < 1) :
    x ≤ FLeAlgebra.falsum := by
  rcases hoe with _ | heven
  · exact hx.le.trans (le_of_eq falsum_eq_one.symm)
  · exact (heven.lt_one_iff_le_falsum x).mp hx

/-- Equivalence $x \le f \iff 1 \le x'$ in any $\mathrm{FL}_e$-algebra. -/
theorem le_falsum_iff_one_le_resCompl {x : X} :
    x ≤ FLeAlgebra.falsum ↔ 1 ≤ resCompl x := by
  rw [← mul_le_falsum_iff, mul_one]

/-- In a linearly ordered odd or even $\mathrm{FL}_e$-algebra, either $1 \le x$ or $x \le f$. -/
theorem one_le_or_le_falsum [IsLinearFLe X] (hoe : IsOddOrEvenFLe X) (x : X) :
    1 ≤ x ∨ x ≤ FLeAlgebra.falsum := by
  rcases linearFLe_le_total (1 : X) x with hx | hx
  · exact Or.inl hx
  · rcases eq_or_lt_of_le hx with rfl | hlt
    · exact Or.inl le_rfl
    · exact Or.inr (lt_one_imp_le_falsum hoe hlt)

end OddEvenCalculus

end ResiduationCalculus

section SkeletonTheory

variable {X : Type*} [FLeAlgebra X]

/-- Predicate characterizing elements of the skeleton of positive idempotents:
$1 \le v$ and $v \cdot v = v$. -/
def skeletonPred (v : X) : Prop := 1 ≤ v ∧ v * v = v

@[simp, grind =]
theorem skeletonPred_iff {v : X} : skeletonPred v ↔ 1 ≤ v ∧ v * v = v := Iff.rfl

/-- The monoidal unit $1$ belongs to the skeleton. -/
theorem skeletonPred_one : skeletonPred (1 : X) := ⟨le_rfl, one_mul 1⟩

/-- For every $x \in X$, $x \to x$ is a positive idempotent. -/
theorem skeletonPred_himp_self (x : X) : skeletonPred (x ⇨ x) :=
  ⟨CommResiduatedLattice.himp_self_ge_one x, himp_self_mul_self x⟩

/-- Every positive idempotent fixes itself under residuation: $v \to v = v$. -/
theorem himp_self_eq_of_skeletonPred {v : X} (hv : skeletonPred v) : v ⇨ v = v := by
  refine le_antisymm ?_ (CommResiduatedLattice.mul_le_iff_le_himp.mp hv.2.le)
  calc v ⇨ v = 1 * (v ⇨ v) := (one_mul _).symm
    _ ≤ v * (v ⇨ v) := ResiduatedLattice.mul_mono hv.1 le_rfl
    _ ≤ v := CommResiduatedLattice.mul_himp_le v v

/-- Equational characterization of positive idempotents:
$1 \le v \land v \cdot v = v \iff \exists x,\; x \to x = v$. -/
theorem skeletonPred_iff_exists_himp_self {v : X} :
    skeletonPred v ↔ ∃ x : X, x ⇨ x = v :=
  ⟨fun hv ↦ ⟨v, himp_self_eq_of_skeletonPred hv⟩, fun ⟨x, hx⟩ ↦ hx ▸ skeletonPred_himp_self x⟩

/-- In a linearly ordered commutative residuated lattice, multiplication of positive idempotents
is their join: $a \cdot b = a \sqcup b$. -/
theorem mul_eq_sup_of_skeletonPred [IsLinearFLe X] {a b : X}
    (ha : skeletonPred a) (hb : skeletonPred b) : a * b = a ⊔ b := by
  apply le_antisymm
  · rcases linearFLe_le_total a b with hab | hba
    · exact (ResiduatedLattice.mul_mono hab le_rfl).trans_eq
        (hb.2.trans (sup_eq_right.mpr hab).symm)
    · exact (ResiduatedLattice.mul_mono le_rfl hba).trans_eq
        (ha.2.trans (sup_eq_left.mpr hba).symm)
  · exact sup_le
      (by simpa only [mul_one] using ResiduatedLattice.mul_mono (le_refl a) hb.1)
      (by simpa only [one_mul] using ResiduatedLattice.mul_mono ha.1 (le_refl b))

/-- For comparable positive idempotents $a \le b$, $a \cdot b = b$. -/
theorem mul_eq_right_of_skeletonPred_le {a b : X}
    (ha : skeletonPred a) (hb : skeletonPred b) (hab : a ≤ b) : a * b = b :=
  le_antisymm ((ResiduatedLattice.mul_mono hab le_rfl).trans_eq hb.2)
    (by simpa only [one_mul] using ResiduatedLattice.mul_mono ha.1 (le_refl b))

/-- For comparable positive idempotents $b \le a$, $a \cdot b = a$. -/
theorem mul_eq_left_of_skeletonPred_le {a b : X}
    (ha : skeletonPred a) (hb : skeletonPred b) (hba : b ≤ a) : a * b = a := by
  rw [mul_comm]; exact mul_eq_right_of_skeletonPred_le hb ha hba

/-- For any positive idempotent $v$, $v \cdot v' = v'$. -/
theorem mul_resCompl_self_of_skeletonPred [IsInvolutiveFLe X] {v : X}
    (hv : skeletonPred v) : v * resCompl v = resCompl v := by
  have h1 := resCompl_himp_self v
  rwa [himp_self_eq_of_skeletonPred hv, eq_comm] at h1

/-- If $a < b$ are positive idempotents in an odd or even chain, then $b \cdot a' = b$. -/
theorem mul_resCompl_eq_left_of_lt [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {a b : X}
    (ha : skeletonPred a) (hb : skeletonPred b) (hab : a < b) :
    b * resCompl a = b := by
  apply le_antisymm
  · have hresle : resCompl a ≤ 1 :=
      ((resCompl_antitone ha.1).trans_eq resCompl_one_eq_falsum).trans
        (falsum_le_one_of_oddOrEven hoe)
    simpa only [mul_one] using ResiduatedLattice.mul_mono (le_refl b) hresle
  · have hnot : ¬ (b * resCompl a ≤ FLeAlgebra.falsum) := by
      intro hle
      rw [mul_le_falsum_iff, resCompl_le_resCompl_iff] at hle
      exact not_lt_of_ge hle hab
    have hone : (1 : X) ≤ b * resCompl a := (one_le_or_le_falsum hoe _).resolve_right hnot
    calc b = b * 1 := (mul_one b).symm
      _ ≤ b * (b * resCompl a) := ResiduatedLattice.mul_mono le_rfl hone
      _ = (b * b) * resCompl a := (mul_assoc b b _).symm
      _ = b * resCompl a := by rw [hb.2]

/-- No-middle-element lemma: for a positive idempotent $v$, any $z$ with $v' \le z \le v$
and $v \cdot z = z$ satisfies $z = v$ or $z = v'$. -/
theorem eq_or_eq_resCompl_of_skeletonPred [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v z : X}
    (hv : skeletonPred v) (hvz : resCompl v ≤ z) (hzv : z ≤ v) (hfix : v * z = z) :
    z = v ∨ z = resCompl v := by
  rcases eq_or_lt_of_le hzv with rfl | hzlt
  · exact Or.inl rfl
  · refine Or.inr ?_
    have himp_lt : v ⇨ z < 1 := by
      apply linearFLe_lt_of_not_ge
      intro hle
      have h1 : v ≤ z := by
        calc v = v * 1 := (mul_one v).symm
          _ ≤ v * (v ⇨ z) := ResiduatedLattice.mul_mono le_rfl hle
          _ ≤ z := CommResiduatedLattice.mul_himp_le v z
      exact not_lt_of_ge h1 hzlt
    have hone_vz' : 1 ≤ v * resCompl z := by
      have hle_f := lt_one_imp_le_falsum hoe himp_lt
      rw [himp_eq_resCompl_mul_resCompl] at hle_f
      exact (le_falsum_iff_one_le_resCompl.mp hle_f).trans_eq (resCompl_resCompl _)
    set w : X := z ⇨ z
    have hw_skel : skeletonPred w := skeletonPred_himp_self z
    have hw' : resCompl w = z * resCompl z := resCompl_himp_self z
    have hz_le_vw' : z ≤ v * resCompl w := by
      calc z = z * 1 := (mul_one z).symm
        _ ≤ z * (v * resCompl z) := ResiduatedLattice.mul_mono le_rfl hone_vz'
        _ = v * (z * resCompl z) := mul_left_comm z v _
        _ = v * resCompl w := by rw [hw']
    rcases linearFLe_lt_trichotomy w v with hwv | heqw | hvw
    · have hvw'_eq : v * resCompl w = v := mul_resCompl_eq_left_of_lt hoe hw_skel hv hwv
      have hzw'_eq : v * resCompl w = resCompl w := by rw [hw', ← mul_assoc, hfix]
      have hw'_le_one : resCompl w ≤ 1 :=
        ((resCompl_antitone hw_skel.1).trans_eq resCompl_one_eq_falsum).trans
          (falsum_le_one_of_oddOrEven hoe)
      exact False.elim (lt_irrefl (1 : X)
        (hw_skel.1.trans_lt (hwv.trans_le ((hvw'_eq.symm.trans hzw'_eq).symm ▸ hw'_le_one))))
    · have hvv' : v * resCompl v = resCompl v := mul_resCompl_self_of_skeletonPred hv
      rw [heqw] at hz_le_vw'
      exact le_antisymm (hz_le_vw'.trans_eq hvv') hvz
    · have hvw'_le : v * resCompl w ≤ resCompl w := by
        rw [mul_le_iff_mul_resCompl_le, resCompl_resCompl]
        exact (ResiduatedLattice.mul_mono hvw.le le_rfl).trans_eq hw_skel.2
      exact False.elim (lt_irrefl _
        ((hvz.trans (hz_le_vw'.trans hvw'_le)).trans_lt (resCompl_lt_resCompl_iff.mpr hvw)))

end SkeletonTheory

/-- The skeleton $\kappa = \{v \in X \mid 1 \le v \land v \cdot v = v\}$ of positive idempotents
of an $\mathrm{FL}_e$-algebra. -/
structure Skeleton (X : Type u) [FLeAlgebra X] where
  /-- Underlying element of `X`. -/
  val : X
  /-- Positivity and idempotence witness. -/
  prop : skeletonPred val

section SkeletonStructure

variable {X : Type*} [FLeAlgebra X]

namespace Skeleton

@[ext] theorem ext {a b : Skeleton X} (h : a.val = b.val) : a = b := by
  cases a; cases b; cases h; rfl

@[simp] theorem val_mk (v : X) (hv : skeletonPred v) : (mk v hv).val = v := rfl

/-- Positivity $1 \le v$ for every $v \in \kappa$. -/
theorem one_le (v : Skeleton X) : (1 : X) ≤ v.val := v.prop.1

/-- Idempotence $v \cdot v = v$ for every $v \in \kappa$. -/
theorem mul_self (v : Skeleton X) : v.val * v.val = v.val := v.prop.2

/-- Total order on `Skeleton X` induced by the linear order of `X`. -/
noncomputable instance instLinearOrder [IsLinearFLe X] : LinearOrder (Skeleton X) where
  le a b := a.val ≤ b.val
  lt a b := a.val < b.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_total a b := linearFLe_le_total a.val b.val
  toDecidableLE _ _ := Classical.propDecidable _

@[simp] theorem le_iff [IsLinearFLe X] {a b : Skeleton X} : a ≤ b ↔ a.val ≤ b.val := Iff.rfl
@[simp] theorem lt_iff [IsLinearFLe X] {a b : Skeleton X} : a < b ↔ a.val < b.val := Iff.rfl

/-- Least element $1 = \bot$ of `Skeleton X`. -/
noncomputable instance instOrderBot [IsLinearFLe X] : OrderBot (Skeleton X) where
  bot := ⟨1, skeletonPred_one⟩
  bot_le v := v.one_le

@[simp] theorem bot_val [IsLinearFLe X] : (⊥ : Skeleton X).val = 1 := rfl

end Skeleton

/-- Partition assignment $\kappa = \kappa_o \sqcup \kappa_J \sqcup \kappa_I$ on `Skeleton X`. -/
noncomputable def partOfSkeleton (v : Skeleton X) : BunchPart := by
  classical
  exact if v.val = 1 ∧ (FLeAlgebra.falsum : X) = 1 then .o
  else if resCompl v.val * resCompl v.val = resCompl v.val then .I
  else .J

/-- Characterization of $\kappa_o$. -/
theorem partOfSkeleton_eq_o_iff {v : Skeleton X} :
    partOfSkeleton v = .o ↔ v.val = 1 ∧ IsOddFLe X := by
  classical
  simp only [partOfSkeleton, isOddFLe_iff_falsum_eq_one]
  split_ifs <;> simp_all

/-- Characterization of $\kappa_I$. -/
theorem partOfSkeleton_eq_I_iff {v : Skeleton X} :
    partOfSkeleton v = .I ↔
      ¬ (v.val = 1 ∧ IsOddFLe X) ∧ resCompl v.val * resCompl v.val = resCompl v.val := by
  classical
  simp only [partOfSkeleton, isOddFLe_iff_falsum_eq_one]
  split_ifs <;> simp_all

/-- Characterization of $\kappa_J$. -/
theorem partOfSkeleton_eq_J_iff {v : Skeleton X} :
    partOfSkeleton v = .J ↔
      ¬ (v.val = 1 ∧ IsOddFLe X) ∧ resCompl v.val * resCompl v.val ≠ resCompl v.val := by
  classical
  simp only [partOfSkeleton, isOddFLe_iff_falsum_eq_one]
  split_ifs <;> simp_all

/-- If $v \in \kappa_I$, then $v'$ is idempotent. -/
theorem resCompl_mul_resCompl_of_part_eq_I {v : Skeleton X} (hv : partOfSkeleton v = .I) :
    resCompl v.val * resCompl v.val = resCompl v.val :=
  (partOfSkeleton_eq_I_iff.mp hv).2

/-- If $v \in \kappa_J$, then $v'$ is not idempotent. -/
theorem resCompl_mul_resCompl_ne_of_part_eq_J {v : Skeleton X} (hv : partOfSkeleton v = .J) :
    resCompl v.val * resCompl v.val ≠ resCompl v.val :=
  (partOfSkeleton_eq_J_iff.mp hv).2

/-- If $v \notin \kappa_o$ in an odd or even involutive $\mathrm{FL}_e$-chain, then $v' < v$. -/
theorem resCompl_lt_of_part_ne_o (hoe : IsOddOrEvenFLe X) {v : Skeleton X}
    (hv : partOfSkeleton v ≠ .o) : resCompl v.val < v.val := by
  have hno : ¬ (v.val = 1 ∧ IsOddFLe X) := fun h ↦ hv (partOfSkeleton_eq_o_iff.mpr h)
  have hres_le : resCompl v.val ≤ FLeAlgebra.falsum :=
    (resCompl_antitone v.one_le).trans_eq resCompl_one_eq_falsum
  rcases eq_or_lt_of_le v.one_le with hv1 | hv1
  · rcases hoe with hodd | _
    · exact False.elim (hno ⟨hv1.symm, hodd⟩)
    · exact hres_le.trans_lt (hv1 ▸ falsum_lt_one)
  · exact hres_le.trans (falsum_le_one_of_oddOrEven hoe) |>.trans_lt hv1

end SkeletonStructure

section LayerSetsAndSubgroups

/-- The layer $L_v = \{x \in X \mid x \to x = v\}$ for $v \in \kappa$. -/
def layerSet (X : Type*) [FLeAlgebra X] (v : Skeleton X) : Set X :=
  {x : X | x ⇨ x = v.val}

/-- The subgroup predicate $H_v = \{x \in L_v \mid x \cdot v' < x\}$. -/
def invertibleSubPred (X : Type*) [FLeAlgebra X] (v : Skeleton X) (x : X) : Prop :=
  x ∈ layerSet X v ∧ x * resCompl v.val < x

/-- The dotted subset $\accentset{\bullet}H_v = \{a \cdot v' \mid a \in H_v\}$. -/
def dotSet (X : Type*) [FLeAlgebra X] (v : Skeleton X) : Set X :=
  {z : X | ∃ a : X, invertibleSubPred X v a ∧ a * resCompl v.val = z}

variable {X : Type*} [FLeAlgebra X]

@[simp] theorem mem_layerSet_iff {v : Skeleton X} {x : X} :
    x ∈ layerSet X v ↔ x ⇨ x = v.val := Iff.rfl

@[simp, grind =]
theorem invertibleSubPred_iff {v : Skeleton X} {x : X} :
    invertibleSubPred X v x ↔ x ∈ layerSet X v ∧ x * resCompl v.val < x := Iff.rfl

@[simp] theorem mem_dotSet_iff {v : Skeleton X} {z : X} :
    z ∈ dotSet X v ↔ ∃ a : X, invertibleSubPred X v a ∧ a * resCompl v.val = z := Iff.rfl

/-- Every skeleton element lies in its own layer. -/
theorem mem_layerSet_self (v : Skeleton X) : v.val ∈ layerSet X v :=
  himp_self_eq_of_skeletonPred v.prop

/-- Every layer $L_v$ is closed under residual complementation. -/
theorem resCompl_mem_layerSet [IsInvolutiveFLe X] {v : Skeleton X} {x : X}
    (hx : x ∈ layerSet X v) : resCompl x ∈ layerSet X v :=
  (himp_self_resCompl x).trans hx

/-- Elements $x \in L_v$ satisfy $v \cdot x = x$. -/
theorem mul_val_eq_of_mem_layerSet {v : Skeleton X} {x : X} (hx : x ∈ layerSet X v) :
    v.val * x = x :=
  le_antisymm
    (by rw [← hx, mul_comm]; exact CommResiduatedLattice.mul_himp_le x x)
    (by simpa only [one_mul] using ResiduatedLattice.mul_mono v.one_le (le_refl x))

/-- For $x \in L_v$ in an involutive $\mathrm{FL}_e$-algebra, $x \cdot x' = v'$. -/
theorem mul_resCompl_eq_of_mem_layerSet [IsInvolutiveFLe X] {v : Skeleton X} {x : X}
    (hx : x ∈ layerSet X v) : x * resCompl x = resCompl v.val := by
  rw [← resCompl_himp_self x, hx]

/-- For $x \in L_v$ in an odd or even involutive $\mathrm{FL}_e$-chain,
$x \cdot (x \to v) \in \{v, v'\}$. -/
theorem mul_himp_eq_or_eq_resCompl [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} {x : X} (hx : x ∈ layerSet X v) :
    x * (x ⇨ v.val) = v.val ∨ x * (x ⇨ v.val) = resCompl v.val := by
  have hfz : FLeAlgebra.falsum ≤ v.val := (falsum_le_one_of_oddOrEven hoe).trans v.one_le
  have hlow : resCompl v.val ≤ x * (x ⇨ v.val) :=
    (mul_resCompl_eq_of_mem_layerSet hx).symm.trans_le
      (ResiduatedLattice.mul_mono le_rfl (himp_mono_right x hfz))
  have hfix : v.val * (x * (x ⇨ v.val)) = x * (x ⇨ v.val) := by
    rw [← mul_assoc, mul_val_eq_of_mem_layerSet hx]
  exact eq_or_eq_resCompl_of_skeletonPred hoe v.prop hlow
    (CommResiduatedLattice.mul_himp_le x v.val) hfix

/-- For $x \in L_v$, $x \cdot (x \to v) = v'$ if and only if $x \cdot v' = x$. -/
theorem mul_himp_eq_resCompl_iff [IsInvolutiveFLe X] {v : Skeleton X} {x : X}
    (hx : x ∈ layerSet X v) :
    x * (x ⇨ v.val) = resCompl v.val ↔ x * resCompl v.val = x := by
  constructor
  · intro h
    have hle_v : resCompl v.val ≤ v.val := h ▸ CommResiduatedLattice.mul_himp_le x v.val
    have heq : x ⇨ (x * resCompl v.val) = v.val := by
      rw [← resCompl_mul_himp x v.val, h, resCompl_resCompl]
    have h1v : (1 : X) ≤ x ⇨ (x * resCompl v.val) := by rw [heq]; exact v.one_le
    have hle1 : x ≤ x * resCompl v.val := CommResiduatedLattice.one_le_himp_iff.mp h1v
    have hle2 : x * resCompl v.val ≤ x :=
      (ResiduatedLattice.mul_mono le_rfl hle_v).trans_eq
        (by rw [mul_comm, mul_val_eq_of_mem_layerSet hx])
    exact le_antisymm hle2 hle1
  · intro hfix
    apply resCompl_injective
    rw [resCompl_mul_himp, hfix, hx, resCompl_resCompl]

/-- For $x \in L_v$, if $x \cdot v' < x$ or $v \in \kappa_o$, then $x \cdot (x \to v) = v$. -/
theorem mul_himp_eq_self [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} {x : X} (hx : x ∈ layerSet X v)
    (hcond : x * resCompl v.val < x ∨ partOfSkeleton v = .o) :
    x * (x ⇨ v.val) = v.val := by
  rcases mul_himp_eq_or_eq_resCompl hoe hx with h | h
  · exact h
  · rcases hcond with hlt | ho
    · have heq := (mul_himp_eq_resCompl_iff hx).mp h
      rw [heq] at hlt
      exact False.elim (lt_irrefl x hlt)
    · obtain ⟨hv1, _⟩ := partOfSkeleton_eq_o_iff.mp ho
      rw [h, hv1, resCompl_one]

/-- If $x \in L_a$ and $a \le b$ in $\kappa$, then $b \cdot x \in L_b$. -/
theorem mul_mem_layerSet_of_le [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {a b : Skeleton X} (hab : a ≤ b) {x : X} (hx : x ∈ layerSet X a) :
    b.val * x ∈ layerSet X b := by
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simpa only [mul_val_eq_of_mem_layerSet hx] using hx
  · rw [mem_layerSet_iff]
    set y : X := b.val * x
    set w : X := y ⇨ y
    have hb_le_w : b.val ≤ w := by
      rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_comm y, ← mul_assoc, b.mul_self]
    have hyx' : y * resCompl x = b.val := by
      rw [mul_assoc, mul_resCompl_eq_of_mem_layerSet hx,
        mul_resCompl_eq_left_of_lt hoe a.prop b.prop hlt]
    have hw_le_b : w ≤ b.val := by
      have hw_y : w * y = y :=
        mul_val_eq_of_mem_layerSet (v := ⟨w, skeletonPred_himp_self y⟩) rfl
      have hwb : w * b.val = b.val := by rw [← hyx', ← mul_assoc, hw_y]
      calc w = w * 1 := (mul_one w).symm
        _ ≤ w * b.val := ResiduatedLattice.mul_mono le_rfl b.one_le
        _ = b.val := hwb
    exact le_antisymm hw_le_b hb_le_w

/-- For $a < b$ in $\kappa$ and $x \in L_a$, $(b \cdot x) \cdot (b \cdot x') = b$. -/
theorem mul_trans_mul_resCompl_of_lt [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {a b : Skeleton X} (hab : a < b) {x : X} (hx : x ∈ layerSet X a) :
    (b.val * x) * (b.val * resCompl x) = b.val := by
  rw [mul_mul_mul_comm, b.mul_self, mul_resCompl_eq_of_mem_layerSet hx]
  exact mul_resCompl_eq_left_of_lt hoe a.prop b.prop hab

/-- For any $v \in \kappa$ and $x \in X$, $x \cdot v' \le x$. -/
theorem mul_resCompl_le_self (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (x : X) :
    x * resCompl v.val ≤ x := by
  have hle1 : resCompl v.val ≤ 1 :=
    ((resCompl_antitone v.one_le).trans_eq resCompl_one_eq_falsum).trans
      (falsum_le_one_of_oddOrEven hoe)
  simpa only [mul_one] using ResiduatedLattice.mul_mono (le_refl x) hle1

/-- Closure of $L_v$ under $(· \to v)$ when $x \cdot (x \to v) = v$ or $v' \cdot v' = v'$. -/
theorem himp_mem_layerSet_of_mem_layerSet [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} {x : X} (hx : x ∈ layerSet X v)
    (hcond : x * (x ⇨ v.val) = v.val ∨ resCompl v.val * resCompl v.val = resCompl v.val) :
    (x ⇨ v.val) ∈ layerSet X v := by
  rw [mem_layerSet_iff]
  apply resCompl_injective
  have hy' : resCompl (x ⇨ v.val) = x * resCompl v.val := by
    rw [himp_eq_resCompl_mul_resCompl, resCompl_resCompl]
  rw [resCompl_himp_self, hy']
  have heq : (x ⇨ v.val) * (x * resCompl v.val) = (x * (x ⇨ v.val)) * resCompl v.val := by
    ac_rfl
  rw [heq]
  rcases hcond with h1 | h2
  · rw [h1, mul_resCompl_self_of_skeletonPred v.prop]
  · rcases mul_himp_eq_or_eq_resCompl hoe hx with h1 | h1
    · rw [h1, mul_resCompl_self_of_skeletonPred v.prop]
    · rw [h1, h2]

/-- If $v \in \kappa_J$, every $x \in L_v$ satisfies $x \cdot v' < x$. -/
theorem mul_resCompl_lt_of_part_eq_J [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .J)
    {x : X} (hx : x ∈ layerSet X v) :
    x * resCompl v.val < x := by
  refine lt_of_le_of_ne (mul_resCompl_le_self hoe x) fun heq ↦ ?_
  have hidem : resCompl v.val * resCompl v.val = resCompl v.val := by
    calc resCompl v.val * resCompl v.val = (x * resCompl x) * resCompl v.val := by
          rw [mul_resCompl_eq_of_mem_layerSet hx]
      _ = (x * resCompl v.val) * resCompl x := mul_right_comm x _ _
      _ = resCompl v.val := by rw [heq, mul_resCompl_eq_of_mem_layerSet hx]
  exact resCompl_mul_resCompl_ne_of_part_eq_J hv hidem

/-- Equivalence between the two characterizations of $H_v$ when $v \notin \kappa_o$:
$x \cdot v' < x \iff \exists y \in L_v,\; x \cdot y = v$. -/
theorem invertibleSubPred_iff_exists_mul_eq [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v ≠ .o) {x : X} :
    invertibleSubPred X v x ↔ x ∈ layerSet X v ∧ ∃ y ∈ layerSet X v, x * y = v.val := by
  constructor
  · rintro ⟨hx, hlt⟩
    have hmul := mul_himp_eq_self hoe hx (Or.inl hlt)
    exact ⟨hx, x ⇨ v.val, himp_mem_layerSet_of_mem_layerSet hoe hx (Or.inl hmul), hmul⟩
  · rintro ⟨hx, y, _, hxy⟩
    refine ⟨hx, lt_of_le_of_ne (mul_resCompl_le_self hoe x) fun heq ↦ ?_⟩
    have hv_eq : v.val = resCompl v.val := by
      calc v.val = (x * resCompl v.val) * y := by rw [heq, hxy]
        _ = (x * y) * resCompl v.val := mul_right_comm x _ y
        _ = resCompl v.val := by rw [hxy, mul_resCompl_self_of_skeletonPred v.prop]
    have hlt := resCompl_lt_of_part_ne_o hoe hv
    rw [← hv_eq] at hlt
    exact lt_irrefl _ hlt

/-- Every layer $L_v$ is closed under multiplication of $X$. -/
theorem mul_mem_layerSet [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} {x y : X}
    (hx : x ∈ layerSet X v) (hy : y ∈ layerSet X v) :
    x * y ∈ layerSet X v := by
  rw [mem_layerSet_iff]
  set z : X := x * y
  set w : X := z ⇨ z
  have hw_skel : skeletonPred w := skeletonPred_himp_self z
  have hv_le_w : v.val ≤ w := by
    rw [← CommResiduatedLattice.mul_le_iff_le_himp, mul_assoc, mul_comm y v.val,
      mul_val_eq_of_mem_layerSet hy]
  have hw_le_v : w ≤ v.val := by
    by_cases hJ : partOfSkeleton v = .J
    · obtain ⟨_, x1, _, hx1⟩ := (invertibleSubPred_iff_exists_mul_eq hoe (by simp [hJ])).mp
        ⟨hx, mul_resCompl_lt_of_part_eq_J hoe hJ hx⟩
      obtain ⟨_, y1, _, hy1⟩ := (invertibleSubPred_iff_exists_mul_eq hoe (by simp [hJ])).mp
        ⟨hy, mul_resCompl_lt_of_part_eq_J hoe hJ hy⟩
      have hinv : z * (x1 * y1) = v.val := by
        rw [mul_mul_mul_comm, hx1, hy1, v.mul_self]
      have hw_z : w * z = z := mul_val_eq_of_mem_layerSet (v := ⟨w, hw_skel⟩) rfl
      have hwv : w * v.val = v.val := by rw [← hinv, ← mul_assoc, hw_z]
      calc w = w * 1 := (mul_one w).symm
        _ ≤ w * v.val := ResiduatedLattice.mul_mono le_rfl v.one_le
        _ = v.val := hwv
    · have hidem : resCompl v.val * resCompl v.val = resCompl v.val := by
        rcases eq_or_ne (partOfSkeleton v) .I with hI | hneI
        · exact resCompl_mul_resCompl_of_part_eq_I hI
        · have ho : partOfSkeleton v = .o := by cases hp : partOfSkeleton v <;> simp_all
          obtain ⟨hv1, _⟩ := partOfSkeleton_eq_o_iff.mp ho
          rw [hv1, resCompl_one, one_mul]
      rcases eq_or_lt_of_le hv_le_w with hwv | hvlt
      · exact hwv.symm.le
      · have hwz : w * z = z := mul_val_eq_of_mem_layerSet (v := ⟨w, hw_skel⟩) rfl
        have hxy_res : (x * resCompl x) * (y * resCompl y) = resCompl v.val := by
          rw [mul_resCompl_eq_of_mem_layerSet hx, mul_resCompl_eq_of_mem_layerSet hy, hidem]
        have hwv' : w * resCompl v.val = resCompl v.val := by
          calc w * resCompl v.val = w * ((x * resCompl x) * (y * resCompl y)) := by rw [hxy_res]
            _ = (w * z) * (resCompl x * resCompl y) := by
              rw [mul_mul_mul_comm x (resCompl x) y, ← mul_assoc]
            _ = (x * resCompl x) * (y * resCompl y) := by rw [hwz, mul_mul_mul_comm]
            _ = resCompl v.val := hxy_res
        have hw_eq := mul_resCompl_eq_left_of_lt hoe v.prop hw_skel hvlt
        have hv'_le_one : resCompl v.val ≤ 1 :=
          ((resCompl_antitone v.one_le).trans_eq resCompl_one_eq_falsum).trans
            (falsum_le_one_of_oddOrEven hoe)
        exact False.elim (lt_irrefl (1 : X)
          (v.one_le.trans_lt (hvlt.trans_le ((hw_eq.symm.trans hwv').trans_le hv'_le_one))))
  exact le_antisymm hw_le_v hv_le_w

/-- For $v \in \kappa_I$, every element of $H_v$ satisfies $((x \to v) \to v) = x$. -/
theorem himp_himp_eq_of_invertible [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .I)
    {a : X} (ha : invertibleSubPred X v a) :
    (a ⇨ v.val) ⇨ v.val = a := by
  have hne : partOfSkeleton v ≠ .o := by simp [hv]
  obtain ⟨haL, b, hbL, hab⟩ := (invertibleSubPred_iff_exists_mul_eq hoe hne).mp ha
  have hbH : invertibleSubPred X v b :=
    (invertibleSubPred_iff_exists_mul_eq hoe hne).mpr ⟨hbL, a, haL, mul_comm a b ▸ hab⟩
  have hbmul : b * (b ⇨ v.val) = v.val := mul_himp_eq_self hoe hbL (Or.inl hbH.2)
  have hbu_eq : b ⇨ v.val = a := by
    calc b ⇨ v.val = v.val * (b ⇨ v.val) :=
        (mul_val_eq_of_mem_layerSet
          (himp_mem_layerSet_of_mem_layerSet hoe hbL
            (Or.inr (resCompl_mul_resCompl_of_part_eq_I hv)))).symm
      _ = (a * b) * (b ⇨ v.val) := by rw [hab]
      _ = a * v.val := by rw [mul_assoc, hbmul]
      _ = a := by rw [mul_comm, mul_val_eq_of_mem_layerSet haL]
  exact le_antisymm
    ((himp_anti_left (CommResiduatedLattice.mul_le_iff_le_himp.mp hab.le) v.val).trans_eq hbu_eq)
    (le_himp_himp a v.val)

/-- Fundamental retraction identity $((z \to v) \to v) \cdot v' = z \cdot v'$. -/
theorem himp_himp_mul_resCompl [IsInvolutiveFLe X] (v : Skeleton X) (z : X) :
    ((z ⇨ v.val) ⇨ v.val) * resCompl v.val = z * resCompl v.val := by
  apply resCompl_injective
  rw [← himp_eq_resCompl_mul_resCompl, ← himp_eq_resCompl_mul_resCompl, himp_himp_himp]

/-- For $v \in \kappa_I$ and $z \in L_v$,
$z \notin \accentset{\bullet}H_v \iff (z \to v) \to v = z$. -/
theorem not_mem_dotSet_iff_himp_himp_eq [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .I)
    {z : X} (hz : z ∈ layerSet X v) :
    z ∉ dotSet X v ↔ (z ⇨ v.val) ⇨ v.val = z := by
  set w : X := (z ⇨ v.val) ⇨ v.val
  have hwL : w ∈ layerSet X v :=
    himp_mem_layerSet_of_mem_layerSet hoe
      (himp_mem_layerSet_of_mem_layerSet hoe hz (Or.inr (resCompl_mul_resCompl_of_part_eq_I hv)))
      (Or.inr (resCompl_mul_resCompl_of_part_eq_I hv))
  have hwz' : w * resCompl v.val = z * resCompl v.val := himp_himp_mul_resCompl v z
  constructor
  · intro hnot
    rcases lt_or_eq_of_le (mul_resCompl_le_self hoe w) with hwlt | hweq
    · rcases lt_or_eq_of_le (mul_resCompl_le_self hoe z) with hzlt | hzeq
      · exact himp_himp_eq_of_invertible hoe hv ⟨hz, hzlt⟩
      · exact False.elim (hnot ⟨w, ⟨hwL, hwlt⟩, hwz'.trans hzeq⟩)
    · exact le_antisymm
        ((hweq.symm.trans hwz').trans_le (mul_resCompl_le_self hoe z)) (le_himp_himp z v.val)
  · rintro heq ⟨a, haH, haz⟩
    have hz_himp : z ⇨ v.val = a ⇨ v.val := by
      rw [himp_eq_resCompl_mul_resCompl, himp_eq_resCompl_mul_resCompl, ← haz,
        mul_assoc, resCompl_mul_resCompl_of_part_eq_I hv]
    have hw_eq_a : w = a := by
      change (z ⇨ v.val) ⇨ v.val = a
      rw [hz_himp, himp_himp_eq_of_invertible hoe hv haH]
    have ha_lt := haH.2
    rw [haz, ← heq, hw_eq_a] at ha_lt
    exact lt_irrefl a ha_lt

/-- For $v \in \kappa_I$ and $z \in L_v$,
$(z \to v) \to v \in L_v \setminus \accentset{\bullet}H_v$. -/
theorem himp_himp_mem_carrier_of_mem_layerSet [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .I)
    {z : X} (hz : z ∈ layerSet X v) :
    ((z ⇨ v.val) ⇨ v.val) ∈ layerSet X v ∧ ((z ⇨ v.val) ⇨ v.val) ∉ dotSet X v := by
  have hwL : ((z ⇨ v.val) ⇨ v.val) ∈ layerSet X v :=
    himp_mem_layerSet_of_mem_layerSet hoe
      (himp_mem_layerSet_of_mem_layerSet hoe hz (Or.inr (resCompl_mul_resCompl_of_part_eq_I hv)))
      (Or.inr (resCompl_mul_resCompl_of_part_eq_I hv))
  exact ⟨hwL, (not_mem_dotSet_iff_himp_himp_eq hoe hv hwL).mpr (by rw [himp_himp_himp])⟩

/-- The element $v$ itself does not lie in $\accentset{\bullet}H_v$. -/
theorem val_not_mem_dotSet [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .I) :
    v.val ∉ dotSet X v := by
  rw [not_mem_dotSet_iff_himp_himp_eq hoe hv (mem_layerSet_self v),
    himp_self_eq_of_skeletonPred v.prop, himp_self_eq_of_skeletonPred v.prop]

/-- If $v \in \kappa_I$ and $x \in L_v$, then $x \to v \notin \accentset{\bullet}H_v$. -/
theorem himp_not_mem_dotSet [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .I)
    {x : X} (hx : x ∈ layerSet X v) :
    (x ⇨ v.val) ∉ dotSet X v := by
  have hyL :=
    himp_mem_layerSet_of_mem_layerSet hoe hx (Or.inr (resCompl_mul_resCompl_of_part_eq_I hv))
  rw [not_mem_dotSet_iff_himp_himp_eq hoe hv hyL]
  exact himp_himp_himp x v.val

/-- If $v \in \kappa_I$ and $x \in H_v$, then $x \notin \accentset{\bullet}H_v$. -/
theorem not_mem_dotSet_of_invertible {v : Skeleton X} (hv : partOfSkeleton v = .I)
    {x : X} (hx : invertibleSubPred X v x) : x ∉ dotSet X v := by
  rintro ⟨a, _, haz⟩
  have hlt := hx.2
  have hfix : x * resCompl v.val = x := by
    rw [← haz, mul_assoc, resCompl_mul_resCompl_of_part_eq_I hv]
  rw [hfix] at hlt
  exact lt_irrefl x hlt

end LayerSetsAndSubgroups

section LayerGroup

/-- Carrier set $G_v$ of the layer group at $v \in \kappa$:
$G_v = L_v$ when $v \notin \kappa_I$, and $G_v = L_v \setminus \accentset{\bullet}H_v$
when $v \in \kappa_I$. -/
structure LayerGroupCarrier (X : Type u) [FLeAlgebra X] (v : Skeleton X) where
  /-- Underlying element in `X`. -/
  val : X
  /-- Layer membership and non-membership in $\accentset{\bullet}H_v$ when $v \in \kappa_I$. -/
  prop : val ∈ layerSet X v ∧ (partOfSkeleton v = .I → val ∉ dotSet X v)

namespace LayerGroupCarrier

variable {X : Type*} [FLeAlgebra X]

@[ext] theorem ext {v : Skeleton X} {x y : LayerGroupCarrier X v} (h : x.val = y.val) :
    x = y := by
  cases x; cases y; cases h; rfl

theorem mem_layerSet {v : Skeleton X} (x : LayerGroupCarrier X v) : x.val ∈ layerSet X v :=
  x.prop.1

theorem not_mem_dotSet {v : Skeleton X} (x : LayerGroupCarrier X v)
    (hv : partOfSkeleton v = .I) : x.val ∉ dotSet X v :=
  x.prop.2 hv

/-- Total order on `LayerGroupCarrier X v` induced by the linear order on `X`. -/
noncomputable instance instLinearOrder [IsLinearFLe X] (v : Skeleton X) :
    LinearOrder (LayerGroupCarrier X v) where
  le x y := x.val ≤ y.val
  lt x y := x.val < y.val
  le_refl _ := le_rfl
  le_trans _ _ _ := le_trans
  le_antisymm _ _ h₁ h₂ := ext (le_antisymm h₁ h₂)
  lt_iff_le_not_ge _ _ := lt_iff_le_not_ge
  le_total x y := linearFLe_le_total x.val y.val
  toDecidableLE _ _ := Classical.propDecidable _

@[simp] theorem le_iff [IsLinearFLe X] {v : Skeleton X} (x y : LayerGroupCarrier X v) :
    x ≤ y ↔ x.val ≤ y.val := Iff.rfl

@[simp] theorem lt_iff [IsLinearFLe X] {v : Skeleton X} (x y : LayerGroupCarrier X v) :
    x < y ↔ x.val < y.val := Iff.rfl

/-- Multiplication on `LayerGroupCarrier X v`. -/
noncomputable def mulCarrier [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) (v : Skeleton X)
    (x y : LayerGroupCarrier X v) : LayerGroupCarrier X v := by
  classical
  exact if hv : partOfSkeleton v = .I then
    ⟨((x.val * y.val) ⇨ v.val) ⇨ v.val,
      himp_himp_mem_carrier_of_mem_layerSet hoe hv
        (mul_mem_layerSet hoe x.mem_layerSet y.mem_layerSet) |>.1,
      fun _ ↦ himp_himp_mem_carrier_of_mem_layerSet hoe hv
        (mul_mem_layerSet hoe x.mem_layerSet y.mem_layerSet) |>.2⟩
  else
    ⟨x.val * y.val, mul_mem_layerSet hoe x.mem_layerSet y.mem_layerSet,
      fun hI ↦ False.elim (hv hI)⟩

/-- Identity element $v$ of `LayerGroupCarrier X v`. -/
noncomputable def oneCarrier [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) (v : Skeleton X) : LayerGroupCarrier X v :=
  ⟨v.val, mem_layerSet_self v, fun hv ↦ val_not_mem_dotSet hoe hv⟩

/-- Closure of the layer $L_v$ under $(· \to v)$ for elements of `LayerGroupCarrier X v`. -/
theorem himp_mem_layerSet_of_carrier [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) (v : Skeleton X) (x : LayerGroupCarrier X v) :
    (x.val ⇨ v.val) ∈ layerSet X v := by
  by_cases hI : partOfSkeleton v = .I
  · exact himp_mem_layerSet_of_mem_layerSet hoe x.mem_layerSet
      (Or.inr (resCompl_mul_resCompl_of_part_eq_I hI))
  · have hcond : x.val * resCompl v.val < x.val ∨ partOfSkeleton v = .o := by
      cases hp : partOfSkeleton v
      · exact Or.inr rfl
      · exact Or.inl (mul_resCompl_lt_of_part_eq_J hoe hp x.mem_layerSet)
      · exact False.elim (hI hp)
    exact himp_mem_layerSet_of_mem_layerSet hoe x.mem_layerSet
      (Or.inl (mul_himp_eq_self hoe x.mem_layerSet hcond))

/-- Inversion $x \mapsto x \to v$ on `LayerGroupCarrier X v`. -/
noncomputable def invCarrier [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) (v : Skeleton X)
    (x : LayerGroupCarrier X v) : LayerGroupCarrier X v :=
  ⟨x.val ⇨ v.val, himp_mem_layerSet_of_carrier hoe v x,
    fun hv ↦ himp_not_mem_dotSet hoe hv x.mem_layerSet⟩

theorem mulCarrier_val_of_I [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .I)
    (x y : LayerGroupCarrier X v) :
    (mulCarrier hoe v x y).val = ((x.val * y.val) ⇨ v.val) ⇨ v.val := by
  classical
  simp [mulCarrier, hv]

theorem mulCarrier_val_of_not_I [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v ≠ .I)
    (x y : LayerGroupCarrier X v) :
    (mulCarrier hoe v x y).val = x.val * y.val := by
  classical
  simp [mulCarrier, hv]

/-- Abelian group structure on `LayerGroupCarrier X v`. -/
@[instance_reducible]
noncomputable def commGroup [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) (v : Skeleton X) : CommGroup (LayerGroupCarrier X v) where
  mul := mulCarrier hoe v
  one := oneCarrier hoe v
  inv := invCarrier hoe v
  mul_assoc x y z := by
    apply ext
    change (mulCarrier hoe v (mulCarrier hoe v x y) z).val =
      (mulCarrier hoe v x (mulCarrier hoe v y z)).val
    by_cases hI : partOfSkeleton v = .I
    · simp only [mulCarrier_val_of_I hoe hI]
      rw [mul_comm (((x.val * y.val) ⇨ v.val) ⇨ v.val) z.val, himp_mul_himp_himp,
        himp_mul_himp_himp, mul_comm z.val (x.val * y.val), mul_assoc]
    · simp only [mulCarrier_val_of_not_I hoe hI, mul_assoc]
  one_mul x := by
    apply ext
    change (mulCarrier hoe v (oneCarrier hoe v) x).val = x.val
    by_cases hI : partOfSkeleton v = .I
    · rw [mulCarrier_val_of_I hoe hI]
      change ((v.val * x.val) ⇨ v.val) ⇨ v.val = x.val
      rw [mul_val_eq_of_mem_layerSet x.mem_layerSet]
      exact (not_mem_dotSet_iff_himp_himp_eq hoe hI x.mem_layerSet).mp (x.not_mem_dotSet hI)
    · rw [mulCarrier_val_of_not_I hoe hI]
      exact mul_val_eq_of_mem_layerSet x.mem_layerSet
  mul_one x := by
    apply ext
    change (mulCarrier hoe v x (oneCarrier hoe v)).val = x.val
    by_cases hI : partOfSkeleton v = .I
    · rw [mulCarrier_val_of_I hoe hI]
      change ((x.val * v.val) ⇨ v.val) ⇨ v.val = x.val
      rw [mul_comm, mul_val_eq_of_mem_layerSet x.mem_layerSet]
      exact (not_mem_dotSet_iff_himp_himp_eq hoe hI x.mem_layerSet).mp (x.not_mem_dotSet hI)
    · rw [mulCarrier_val_of_not_I hoe hI]
      rw [mul_comm]; exact mul_val_eq_of_mem_layerSet x.mem_layerSet
  inv_mul_cancel x := by
    apply ext
    change (mulCarrier hoe v (invCarrier hoe v x) x).val = v.val
    by_cases hI : partOfSkeleton v = .I
    · rw [mulCarrier_val_of_I hoe hI]
      change (((x.val ⇨ v.val) * x.val) ⇨ v.val) ⇨ v.val = v.val
      rw [mul_comm]
      rcases mul_himp_eq_or_eq_resCompl hoe x.mem_layerSet with h | h
      · rw [h, himp_self_eq_of_skeletonPred v.prop, himp_self_eq_of_skeletonPred v.prop]
      · have hv'_himp : resCompl v.val ⇨ v.val = v.val := by
          rw [himp_eq_resCompl_mul_resCompl, resCompl_mul_resCompl_of_part_eq_I hI,
            resCompl_resCompl]
        rw [h, hv'_himp, himp_self_eq_of_skeletonPred v.prop]
    · rw [mulCarrier_val_of_not_I hoe hI]
      change (x.val ⇨ v.val) * x.val = v.val
      rw [mul_comm]
      have hcond : x.val * resCompl v.val < x.val ∨ partOfSkeleton v = .o := by
        cases hp : partOfSkeleton v
        · exact Or.inr rfl
        · exact Or.inl (mul_resCompl_lt_of_part_eq_J hoe hp x.mem_layerSet)
        · exact False.elim (hI hp)
      exact mul_himp_eq_self hoe x.mem_layerSet hcond
  mul_comm x y := by
    apply ext
    change (mulCarrier hoe v x y).val = (mulCarrier hoe v y x).val
    by_cases hI : partOfSkeleton v = .I
    · simp only [mulCarrier_val_of_I hoe hI, mul_comm x.val y.val]
    · simp only [mulCarrier_val_of_not_I hoe hI, mul_comm x.val y.val]

/-- Ordered monoid structure on `LayerGroupCarrier X v`. -/
theorem isOrderedMonoid [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) (v : Skeleton X) :
    @IsOrderedMonoid (LayerGroupCarrier X v) (commGroup hoe v).toCommMonoid
      (instLinearOrder v).toPreorder := by
  refine @IsOrderedMonoid.mk (LayerGroupCarrier X v) (commGroup hoe v).toCommMonoid
    (instLinearOrder v).toPreorder ?_ ?_
  · intro x y hxy z
    change (mulCarrier hoe v x z).val ≤ (mulCarrier hoe v y z).val
    by_cases hI : partOfSkeleton v = .I
    · simp only [mulCarrier_val_of_I hoe hI]
      exact himp_anti_left (himp_anti_left (ResiduatedLattice.mul_mono hxy le_rfl) v.val) v.val
    · simp only [mulCarrier_val_of_not_I hoe hI]
      exact ResiduatedLattice.mul_mono hxy le_rfl
  · intro x y hxy z
    change (mulCarrier hoe v z x).val ≤ (mulCarrier hoe v z y).val
    by_cases hI : partOfSkeleton v = .I
    · simp only [mulCarrier_val_of_I hoe hI]
      exact himp_anti_left (himp_anti_left (ResiduatedLattice.mul_mono le_rfl hxy) v.val) v.val
    · simp only [mulCarrier_val_of_not_I hoe hI]
      exact ResiduatedLattice.mul_mono le_rfl hxy

/-- Typeclass wrapper for `commGroup` when `Fact (IsOddOrEvenFLe X)` is available. -/
noncomputable instance instCommGroup [IsLinearFLe X] [IsInvolutiveFLe X]
    [Fact (IsOddOrEvenFLe X)] (v : Skeleton X) : CommGroup (LayerGroupCarrier X v) :=
  commGroup Fact.out v

/-- Typeclass wrapper for `isOrderedMonoid` when `Fact (IsOddOrEvenFLe X)` is available. -/
noncomputable instance instIsOrderedMonoid [IsLinearFLe X] [IsInvolutiveFLe X]
    [Fact (IsOddOrEvenFLe X)] (v : Skeleton X) : IsOrderedMonoid (LayerGroupCarrier X v) :=
  isOrderedMonoid Fact.out v

/-- The invertible subgroup $\bm{H}_v \le \bm{G}_v$ for $v \in \kappa_I$. -/
noncomputable def invertibleSubgroup [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) (v : Skeleton X) (hv : partOfSkeleton v = .I) :
    @Subgroup (LayerGroupCarrier X v) (commGroup hoe v).toGroup := by
  let _ := commGroup hoe v
  exact {
    carrier := {x : LayerGroupCarrier X v | invertibleSubPred X v x.val}
    one_mem' := by
      refine ⟨mem_layerSet_self v, ?_⟩
      change v.val * resCompl v.val < v.val
      rw [mul_resCompl_self_of_skeletonPred v.prop]
      exact resCompl_lt_of_part_ne_o hoe (by simp [hv])
    mul_mem' := fun {x y} hx hy ↦ by
      change invertibleSubPred X v (mulCarrier hoe v x y).val
      have hne : partOfSkeleton v ≠ .o := by simp [hv]
      obtain ⟨hxL, x', hx'L, hxx'⟩ := (invertibleSubPred_iff_exists_mul_eq hoe hne).mp hx
      obtain ⟨hyL, y', hy'L, hyy'⟩ := (invertibleSubPred_iff_exists_mul_eq hoe hne).mp hy
      have hxyL := mul_mem_layerSet hoe hxL hyL
      have hxyH : invertibleSubPred X v (x.val * y.val) :=
        (invertibleSubPred_iff_exists_mul_eq hoe hne).mpr ⟨hxyL, x' * y',
          mul_mem_layerSet hoe hx'L hy'L, by rw [mul_mul_mul_comm, hxx', hyy', v.mul_self]⟩
      have hcl := (not_mem_dotSet_iff_himp_himp_eq hoe hv hxyL).mp
        (not_mem_dotSet_of_invertible hv hxyH)
      simpa only [mulCarrier_val_of_I hoe hv, hcl] using hxyH
    inv_mem' := fun {x} hx ↦ by
      change invertibleSubPred X v (x.val ⇨ v.val)
      have hne : partOfSkeleton v ≠ .o := by simp [hv]
      have hxmul := mul_himp_eq_self hoe hx.1 (Or.inl hx.2)
      exact (invertibleSubPred_iff_exists_mul_eq hoe hne).mpr
        ⟨himp_mem_layerSet_of_mem_layerSet hoe hx.1 (Or.inl hxmul),
         x.val, hx.1, (mul_comm _ _).trans hxmul⟩
  }

@[simp] theorem mem_invertibleSubgroup_iff [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (hv : partOfSkeleton v = .I)
    (x : LayerGroupCarrier X v) :
    @Membership.mem (LayerGroupCarrier X v)
      (@Subgroup (LayerGroupCarrier X v) (commGroup hoe v).toGroup)
      (@SetLike.instMembership _ _ (@Subgroup.instSetLike _ (commGroup hoe v).toGroup))
      (invertibleSubgroup hoe v hv) x ↔
      invertibleSubPred X v x.val := Iff.rfl

end LayerGroupCarrier

end LayerGroup

section ChainToBunchConstruction

variable {X : Type*} [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]

theorem tr_invertible_of_lt (hoe : IsOddOrEvenFLe X) {a b : Skeleton X} (hab : a < b)
    (hb : partOfSkeleton b ≠ .o) {x : X} (hx : x ∈ layerSet X a) :
    invertibleSubPred X b (b.val * x) :=
  (invertibleSubPred_iff_exists_mul_eq hoe hb).mpr
    ⟨mul_mem_layerSet_of_le hoe hab.le hx, b.val * resCompl x,
      mul_mem_layerSet_of_le hoe hab.le (resCompl_mem_layerSet hx),
      mul_trans_mul_resCompl_of_lt hoe hab hx⟩

theorem tr_mem_carrier (hoe : IsOddOrEvenFLe X) {a b : Skeleton X} (hab : a ≤ b)
    (x : LayerGroupCarrier X a) :
    b.val * x.val ∈ layerSet X b ∧ (partOfSkeleton b = .I → b.val * x.val ∉ dotSet X b) := by
  refine ⟨mul_mem_layerSet_of_le hoe hab x.mem_layerSet, fun hbI ↦ ?_⟩
  rcases eq_or_lt_of_le hab with rfl | hlt
  · rw [mul_val_eq_of_mem_layerSet x.mem_layerSet]; exact x.not_mem_dotSet hbI
  · exact not_mem_dotSet_of_invertible hbI
      (tr_invertible_of_lt hoe hlt (by simp [hbI]) x.mem_layerSet)

/-- Transition order-monoid homomorphism $\varsigma_{a \to b}(x) = b \cdot x$. -/
noncomputable def chainTr (hoe : IsOddOrEvenFLe X) {a b : Skeleton X} (hab : a ≤ b) :
    @OrderMonoidHom (LayerGroupCarrier X a) (LayerGroupCarrier X b)
      (LayerGroupCarrier.instLinearOrder a).toPreorder
      (LayerGroupCarrier.instLinearOrder b).toPreorder
      (LayerGroupCarrier.commGroup hoe a).toMonoid.toMulOneClass
      (LayerGroupCarrier.commGroup hoe b).toMonoid.toMulOneClass := by
  let _ := LayerGroupCarrier.commGroup hoe a
  let _ := LayerGroupCarrier.commGroup hoe b
  exact {
    toFun := fun x ↦ ⟨b.val * x.val, tr_mem_carrier hoe hab x⟩
    map_one' := LayerGroupCarrier.ext (mul_eq_left_of_skeletonPred_le b.prop a.prop hab)
    map_mul' := fun x y ↦ by
      apply LayerGroupCarrier.ext
      rcases eq_or_lt_of_le hab with rfl | hlt
      · have hx' : (⟨a.val * x.val, tr_mem_carrier hoe le_rfl x⟩ :
            LayerGroupCarrier X a) = x :=
          LayerGroupCarrier.ext (mul_val_eq_of_mem_layerSet x.mem_layerSet)
        have hy' : (⟨a.val * y.val, tr_mem_carrier hoe le_rfl y⟩ :
            LayerGroupCarrier X a) = y :=
          LayerGroupCarrier.ext (mul_val_eq_of_mem_layerSet y.mem_layerSet)
        change a.val * (LayerGroupCarrier.mulCarrier hoe a x y).val =
          (LayerGroupCarrier.mulCarrier hoe a _ _).val
        rw [hx', hy']
        exact mul_val_eq_of_mem_layerSet (LayerGroupCarrier.mulCarrier hoe a x y).mem_layerSet
      · have hlhs :
            b.val * (LayerGroupCarrier.mulCarrier hoe a x y).val = b.val * (x.val * y.val) := by
          by_cases haI : partOfSkeleton a = .I
          · rw [LayerGroupCarrier.mulCarrier_val_of_I hoe haI]
            have hxyL := mul_mem_layerSet hoe x.mem_layerSet y.mem_layerSet
            by_cases hdot : x.val * y.val ∈ dotSet X a
            · obtain ⟨c, hcH, hcz⟩ := hdot
              have hw : ((x.val * y.val) ⇨ a.val) ⇨ a.val = c := by
                have hz_himp : (x.val * y.val) ⇨ a.val = c ⇨ a.val := by
                  rw [himp_eq_resCompl_mul_resCompl, himp_eq_resCompl_mul_resCompl, ← hcz,
                    mul_assoc, resCompl_mul_resCompl_of_part_eq_I haI]
                rw [hz_himp, himp_himp_eq_of_invertible hoe haI hcH]
              rw [hw, ← hcz, mul_left_comm, mul_resCompl_eq_left_of_lt hoe a.prop b.prop hlt,
                mul_comm]
            · rw [(not_mem_dotSet_iff_himp_himp_eq hoe haI hxyL).mp hdot]
          · rw [LayerGroupCarrier.mulCarrier_val_of_not_I hoe haI]
        have hrhs : (LayerGroupCarrier.mulCarrier hoe b
            ⟨b.val * x.val, tr_mem_carrier hoe hlt.le x⟩
            ⟨b.val * y.val, tr_mem_carrier hoe hlt.le y⟩).val = b.val * (x.val * y.val) := by
          have hbprod : (b.val * x.val) * (b.val * y.val) = b.val * (x.val * y.val) := by
            rw [mul_mul_mul_comm, b.mul_self]
          by_cases hbI : partOfSkeleton b = .I
          · rw [LayerGroupCarrier.mulCarrier_val_of_I hoe hbI]
            have hbx := tr_invertible_of_lt hoe hlt (by simp [hbI]) x.mem_layerSet
            have hby := tr_invertible_of_lt hoe hlt (by simp [hbI]) y.mem_layerSet
            obtain ⟨_, x', hx'L, hxx'⟩ :=
              (invertibleSubPred_iff_exists_mul_eq hoe (by simp [hbI])).mp hbx
            obtain ⟨_, y', hy'L, hyy'⟩ :=
              (invertibleSubPred_iff_exists_mul_eq hoe (by simp [hbI])).mp hby
            have hprod_H : invertibleSubPred X b ((b.val * x.val) * (b.val * y.val)) :=
              (invertibleSubPred_iff_exists_mul_eq hoe (by simp [hbI])).mpr
                ⟨mul_mem_layerSet hoe hbx.1 hby.1, x' * y', mul_mem_layerSet hoe hx'L hy'L,
                  by rw [mul_mul_mul_comm, hxx', hyy', b.mul_self]⟩
            have hfix := (not_mem_dotSet_iff_himp_himp_eq hoe hbI hprod_H.1).mp
              (not_mem_dotSet_of_invertible hbI hprod_H)
            change (((b.val * x.val) * (b.val * y.val)) ⇨ b.val) ⇨ b.val = _
            rw [hfix, hbprod]
          · rw [LayerGroupCarrier.mulCarrier_val_of_not_I hoe hbI]; exact hbprod
        exact hlhs.trans hrhs.symm
    monotone' := fun _ _ hxy ↦ ResiduatedLattice.mul_mono le_rfl hxy
  }

theorem lowerNeighbor_one_of_kappaJ (hoe : IsOddOrEvenFLe X) {v : Skeleton X}
    (hv : partOfSkeleton v = .J) :
    @lowerNeighbor (LayerGroupCarrier X v)
        (LayerGroupCarrier.instLinearOrder v).toPartialOrder
        (LayerGroupCarrier.oneCarrier hoe v) =
      ⟨resCompl v.val, resCompl_mem_layerSet (mem_layerSet_self v),
        fun hI ↦ False.elim (by rw [hv] at hI; cases hI)⟩ := by
  have hcov : @CovBy (LayerGroupCarrier X v) (LayerGroupCarrier.instLinearOrder v).toLT
      ⟨resCompl v.val, resCompl_mem_layerSet (mem_layerSet_self v),
        fun hI ↦ False.elim (by rw [hv] at hI; cases hI)⟩
      (LayerGroupCarrier.oneCarrier hoe v) := by
    refine ⟨resCompl_lt_of_part_ne_o hoe (by simp [hv]), fun {z} hlt1 hlt2 ↦ ?_⟩
    rcases eq_or_eq_resCompl_of_skeletonPred hoe v.prop hlt1.le hlt2.le
      (mul_val_eq_of_mem_layerSet z.mem_layerSet) with heq | heq
    · exact hlt2.ne (LayerGroupCarrier.ext heq)
    · exact hlt1.ne' (LayerGroupCarrier.ext heq)
  exact @lowerNeighbor_eq_of_covBy (LayerGroupCarrier X v)
    (LayerGroupCarrier.instLinearOrder v) _ _ hcov

end ChainToBunchConstruction

/-- The bunch of layer groups $\mathcal{X}_{\mathbf{X}}$ associated to an odd or even
involutive $\mathrm{FL}_e$-chain $\mathbf{X}$. -/
noncomputable def chainToBunch (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) : BunchOfLayerGroups.{u, u} where
  κ := Skeleton X
  skOrder := Skeleton.instLinearOrder
  skBot := Skeleton.instOrderBot
  part := partOfSkeleton
  G := LayerGroupCarrier X
  grp := LayerGroupCarrier.commGroup hoe
  ord := LayerGroupCarrier.instLinearOrder
  mono := LayerGroupCarrier.isOrderedMonoid hoe
  H := LayerGroupCarrier.invertibleSubgroup hoe
  tr := chainTr hoe
  tr_self v := DFunLike.ext _ _ fun x ↦ LayerGroupCarrier.ext
    (mul_val_eq_of_mem_layerSet x.mem_layerSet)
  tr_comp {a b c} hab hbc := DFunLike.ext _ _ fun x ↦ by
    apply LayerGroupCarrier.ext
    change c.val * x.val = c.val * (b.val * x.val)
    rw [← mul_assoc, mul_eq_left_of_skeletonPred_le c.prop b.prop hbc]
  kappaO_sub_bot hv := Skeleton.ext (partOfSkeleton_eq_o_iff.mp hv).1
  tr_mem_H hab hb x := tr_invertible_of_lt hoe hab (by simp [hb]) x.mem_layerSet
  discrete_of_kappaJ {v} hv := by
    rw [@isDiscretelyOrdered_iff_lowerNeighbor_one_lt (LayerGroupCarrier X v)
      (LayerGroupCarrier.commGroup hoe v) (LayerGroupCarrier.instLinearOrder v)
      (LayerGroupCarrier.isOrderedMonoid hoe v)]
    change @LT.lt (LayerGroupCarrier X v) (LayerGroupCarrier.instLinearOrder v).toLT
      (@lowerNeighbor (LayerGroupCarrier X v)
        (LayerGroupCarrier.instLinearOrder v).toPartialOrder
        (LayerGroupCarrier.oneCarrier hoe v))
      (LayerGroupCarrier.oneCarrier hoe v)
    rw [lowerNeighbor_one_of_kappaJ hoe hv]
    exact resCompl_lt_of_part_ne_o hoe (by simp [hv])
  tr_lowerNeighbor_one {a b} ha hab := by
    apply LayerGroupCarrier.ext
    change b.val * (@lowerNeighbor (LayerGroupCarrier X a)
      (LayerGroupCarrier.instLinearOrder a).toPartialOrder
      (LayerGroupCarrier.oneCarrier hoe a)).val = b.val
    rw [lowerNeighbor_one_of_kappaJ hoe ha]
    exact mul_resCompl_eq_left_of_lt hoe a.prop b.prop hab

namespace chainToBunch

/-- Transition map evaluation: $\varsigma_{a \to b}(x) = b \cdot x$. -/
@[simp] theorem tr_apply (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {a b : Skeleton X} (hab : a ≤ b)
    (x : LayerGroupCarrier X a) :
    ((chainToBunch X hoe).tr hab x).val = b.val * x.val := rfl

/-- Layer group multiplication when $v \in \kappa_I$:
$x \cdot_v y = ((x \cdot y) \to v) \to v$. -/
theorem mul_of_mem (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X}
    (hv : v ∈ ((chainToBunch X hoe).kappaI : Set (Skeleton X)))
    (x y : LayerGroupCarrier X v) :
    (@HMul.hMul _ _ _ (@instHMul _ ((chainToBunch X hoe).grp v).toMul) x y).val =
      ((x.val * y.val) ⇨ v.val) ⇨ v.val := by
  change (LayerGroupCarrier.mulCarrier hoe v x y).val = _
  exact LayerGroupCarrier.mulCarrier_val_of_I hoe hv x y

/-- Layer group multiplication when $v \notin \kappa_I$: $x \cdot_v y = x \cdot y$. -/
theorem mul_of_not_mem (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X}
    (hv : v ∉ ((chainToBunch X hoe).kappaI : Set (Skeleton X)))
    (x y : LayerGroupCarrier X v) :
    (@HMul.hMul _ _ _ (@instHMul _ ((chainToBunch X hoe).grp v).toMul) x y).val =
      x.val * y.val := by
  change (LayerGroupCarrier.mulCarrier hoe v x y).val = _
  exact LayerGroupCarrier.mulCarrier_val_of_not_I hoe hv x y

/-- Layer group inversion: $x^{-1_v} = x \to v$. -/
@[simp] theorem inv_of_mem (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} (x : LayerGroupCarrier X v) :
    (@Inv.inv _ ((chainToBunch X hoe).grp v).toInv x).val = x.val ⇨ v.val := rfl

/-- Membership characterization for $\kappa_o$ in `chainToBunch`. -/
theorem mem_kappaO (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} :
    v ∈ ((chainToBunch X hoe).kappaO : Set (Skeleton X)) ↔ v.val = 1 ∧ IsOddFLe X :=
  partOfSkeleton_eq_o_iff

/-- Membership characterization for $\kappa_J$ in `chainToBunch`. -/
theorem mem_kappaJ (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} :
    v ∈ ((chainToBunch X hoe).kappaJ : Set (Skeleton X)) ↔
      ¬ (v.val = 1 ∧ IsOddFLe X) ∧ resCompl v.val * resCompl v.val ≠ resCompl v.val :=
  partOfSkeleton_eq_J_iff

/-- Membership characterization for $\kappa_I$ in `chainToBunch`. -/
theorem mem_kappaI (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) {v : Skeleton X} :
    v ∈ ((chainToBunch X hoe).kappaI : Set (Skeleton X)) ↔
      ¬ (v.val = 1 ∧ IsOddFLe X) ∧ resCompl v.val * resCompl v.val = resCompl v.val :=
  partOfSkeleton_eq_I_iff

/-- The $\kappa_o$ part of `chainToBunch` is nonempty if and only if $\mathbf{X}$ is odd. -/
theorem kappaO_iff_isOddFLe (X : Type u) [FLeAlgebra X] [IsLinearFLe X] [IsInvolutiveFLe X]
    (hoe : IsOddOrEvenFLe X) :
    ((chainToBunch X hoe).kappaO).Nonempty ↔ IsOddFLe X :=
  ⟨fun ⟨v, hv⟩ ↦ ((mem_kappaO X hoe (v := v)).mp hv).2,
   fun hodd ↦ ⟨(⊥ : Skeleton X), (mem_kappaO X hoe).mpr ⟨rfl, hodd⟩⟩⟩

end chainToBunch

end Papers.arxiv_2312_05845
