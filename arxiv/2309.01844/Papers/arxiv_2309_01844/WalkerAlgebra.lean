module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Layth Al-Hellawi, Rachael Alvir, Barbara F.
   Csima, Xinyue Xie, "Effectiveness of Walker's Cancellation Theorem", arXiv:2309.01844,
   https://arxiv.org/abs/2309.01844. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.Data.Fin.Tuple.Basic
public import Mathlib.Data.Matrix.Basic
public import Mathlib.GroupTheory.SpecificGroups.Cyclic
public import Mathlib.GroupTheory.Torsion
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.GroupTheory.FiniteAbelian.Basic
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dimension.Torsion.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Algebraic Foundations of Walker's Cancellation Theorem

Purely algebraic group-theoretic foundations for Layth Al-Hellawi, Rachael Alvir, Barbara F.
Csima, and Xinyue Xie, *"Effectiveness of Walker's Cancellation Theorem"* (`arXiv:2309.01844`,
`Draft2.tex`) under standard Lean axioms: a concrete counterexample on $\mathbb{Z}_2 \times
\mathbb{Z}$ to unguarded finite-cyclic intersection splitting, the sharp torsion-free cyclic
intersection decomposition $G = \langle u \rangle \oplus (G \cap H)$ and $H = \langle v \rangle
\oplus (G \cap H)$ with its coordinate isomorphism, Cohn's three-candidate prime-power cyclic
common-complement exchange, the classical Walker Cancellation Theorem, the determinant criterion
for non-generation modulo torsion, and internal direct-sum assembly of cyclic factors.

## Main declarations

- `Papers.arxiv_2309_01844.counterexampleA`, `Papers.arxiv_2309_01844.counterexampleB`,
  `Papers.arxiv_2309_01844.counterexampleG`, `Papers.arxiv_2309_01844.counterexampleH`,
  `Papers.arxiv_2309_01844.lemma_2_2_finite_cyclic_counterexample`: counterexample on
  $\mathbb{Z}_2 \times \mathbb{Z}$ refuting cyclic splitting over $G \cap H$ for finite cyclic $A$.
- `Papers.arxiv_2309_01844.addOrderOf_eq_of_cyclic_inter_split`,
  `Papers.arxiv_2309_01844.addEquivOfCyclicInterSplit`,
  `Papers.arxiv_2309_01844.coe_addEquivOfCyclicInterSplit_of_sub_mem`,
  `Papers.arxiv_2309_01844.torsionFree_cyclic_inter_decomposition`: generator-order equality,
  coordinate isomorphism $G \simeq_+ H$, and torsion-free cyclic intersection splitting.
- `Papers.arxiv_2309_01844.isCompl_iff_disjoint_of_natCard_eq`,
  `Papers.arxiv_2309_01844.diagSubgroup`,
  `Papers.arxiv_2309_01844.exists_common_complement_of_prime_pow_cyclic`,
  `Papers.arxiv_2309_01844.addEquivOfCommonComplement`,
  `Papers.arxiv_2309_01844.coe_addEquivOfCommonComplement_eq`: prime-power cyclic
  common-complement exchange and projection isomorphism.
- `Papers.arxiv_2309_01844.walker_cancellation_theorem`: classical Walker Cancellation Theorem.
- `Papers.arxiv_2309_01844.claim_2_5_1_not_generates_iff_det_ne_unit`,
  `Papers.arxiv_2309_01844.isInternal_of_generates_modulo_torsion`: determinant criterion for
  non-generation modulo torsion and internal direct-sum assembly of cyclic factors.

## Source correspondence

- Classical Walker Cancellation Theorem (Theorem 1.1) and finite common complements:
  `Draft2.tex`, lines 63–65 and 126 (`arXiv:2309.01844`).
- Cyclic intersection decomposition (, Lemma 2.2):
  `Draft2.tex`, lines 202–211 (`arXiv:2309.01844`).
- Invariant-factor and free-generator matrix criterion (Lemma 2.5 and Claim 2.5.1,
  , ):
  `Draft2.tex`, lines 303–398 (`arXiv:2309.01844`).

## Formalization Notes

- Lemma 2.2 (`Draft2.tex`, lines 202–204) asserts for arbitrary isomorphic cyclic summands
  $A \cong B$ in $E = A \oplus G = B \oplus H$ that $G = \langle u \rangle \oplus (G \cap H)$ and
  $H = \langle v \rangle \oplus (G \cap H)$. For finite cyclic $A \cong B$, $G \cap H$ need not
  admit a complement in $G$ or $H$, as witnessed on $E = \mathbb{Z}_2 \times \mathbb{Z}$
  (`lemma_2_2_finite_cyclic_counterexample`). The splitting holds for torsion-free cyclic $A$
  (`torsionFree_cyclic_inter_decomposition`), while prime-power cyclic summands admit a common
  complement in $\{A, B, \langle a_0 + b_0 \rangle\}$
  (`exists_common_complement_of_prime_pow_cyclic`). See `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2309_01844

open scoped DirectSum Matrix

/-! ### Counterexample to finite-cyclic intersection splitting -/

/-- First finite cyclic summand $\mathbb{Z}_2 \times \{0\} \le \mathbb{Z}_2 \times \mathbb{Z}$. -/
def counterexampleA : AddSubgroup (ZMod 2 × ℤ) :=
  AddSubgroup.zmultiples ((1 : ZMod 2), (0 : ℤ))

theorem counterexampleA_def :
    counterexampleA = AddSubgroup.zmultiples ((1 : ZMod 2), (0 : ℤ)) := by rfl

/-- Second finite cyclic summand $\mathbb{Z}_2 \times \{0\} \le \mathbb{Z}_2 \times \mathbb{Z}$. -/
def counterexampleB : AddSubgroup (ZMod 2 × ℤ) := counterexampleA

theorem counterexampleB_def : counterexampleB = counterexampleA := by rfl

/-- Infinite cyclic complement $\{0\} \times \mathbb{Z}$ of `counterexampleA`. -/
def counterexampleG : AddSubgroup (ZMod 2 × ℤ) :=
  AddSubgroup.zmultiples ((0 : ZMod 2), (1 : ℤ))

theorem counterexampleG_def :
    counterexampleG = AddSubgroup.zmultiples ((0 : ZMod 2), (1 : ℤ)) := by rfl

/-- Diagonal infinite cyclic complement $\langle (1, 1) \rangle$ of `counterexampleB`. -/
def counterexampleH : AddSubgroup (ZMod 2 × ℤ) :=
  AddSubgroup.zmultiples ((1 : ZMod 2), (1 : ℤ))

theorem counterexampleH_def :
    counterexampleH = AddSubgroup.zmultiples ((1 : ZMod 2), (1 : ℤ)) := by rfl

private theorem mem_counterexampleA_iff (x : ZMod 2 × ℤ) : x ∈ counterexampleA ↔ x.2 = 0 := by
  rw [counterexampleA_def, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨_, hk⟩ ↦ by simpa using congrArg Prod.snd hk.symm,
    fun hx2 ↦ ⟨(x.1.val : ℤ), Prod.ext (by simp) (by simp [hx2])⟩⟩

private theorem mem_counterexampleG_iff (x : ZMod 2 × ℤ) : x ∈ counterexampleG ↔ x.1 = 0 := by
  rw [counterexampleG_def, AddSubgroup.mem_zmultiples_iff]
  exact ⟨fun ⟨_, hk⟩ ↦ by simpa using congrArg Prod.fst hk.symm,
    fun hx1 ↦ ⟨x.2, Prod.ext (by simp [hx1]) (by simp)⟩⟩

private theorem mem_counterexampleH_iff (x : ZMod 2 × ℤ) :
    x ∈ counterexampleH ↔ x.1 = (x.2 : ZMod 2) := by
  rw [counterexampleH_def, AddSubgroup.mem_zmultiples_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ?_, fun hx ↦ ⟨x.2, Prod.ext (by simpa using hx.symm) (by simp)⟩⟩
  rw [← (by simpa using congrArg Prod.fst hk : (k : ZMod 2) = x.1),
    (by simpa using congrArg Prod.snd hk : k = x.2)]

private theorem sup_and_disjoint_of_isCompl_comap {E : Type*} [AddCommGroup E]
    {U D K : AddSubgroup E} (hUK : U ≤ K) (hDK : D ≤ K)
    (hc : IsCompl (U.comap K.subtype) (D.comap K.subtype)) : U ⊔ D = K ∧ Disjoint U D := by
  rcases isCompl_iff.mp hc with ⟨hdisj, hcodisj⟩
  refine ⟨le_antisymm (sup_le hUK hDK) fun x hxK ↦ ?_, disjoint_iff.mpr (le_antisymm ?_ bot_le)⟩
  · have hxtop : (⟨x, hxK⟩ : K) ∈ U.comap K.subtype ⊔ D.comap K.subtype := by
      rw [codisjoint_iff.mp hcodisj]; trivial
    rcases AddSubgroup.mem_sup.mp hxtop with ⟨u, hu, d, hd, hud⟩
    exact AddSubgroup.mem_sup.mpr ⟨u.1, hu, d.1, hd, congrArg Subtype.val hud⟩
  · intro x hx
    have hmem : (⟨x, hUK hx.1⟩ : K) ∈ U.comap K.subtype ⊓ D.comap K.subtype := hx
    rw [disjoint_iff.mp hdisj] at hmem
    exact congrArg Subtype.val hmem

private theorem not_cyclic_split_of_two_smul {E : Type*} [AddCommGroup E] {K D : AddSubgroup E}
    {g : E} (hK : K = AddSubgroup.zmultiples g) (hgD : g ∉ D) (h2gD : (2 : ℤ) • g ∈ D)
    (htf : ∀ n : ℤ, n • g = 0 → n = 0) :
    ¬ ∃ w ∈ K, AddSubgroup.zmultiples w ⊔ D = K ∧ Disjoint (AddSubgroup.zmultiples w) D := by
  rintro ⟨w, hwK, hwsup, hwdisj⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp (hK ▸ hwK) with ⟨m, rfl⟩
  by_cases hm : m = 0
  · rw [hm, zero_smul, AddSubgroup.zmultiples_zero_eq_bot, bot_sup_eq] at hwsup
    exact hgD (by rw [hwsup, hK]; exact AddSubgroup.mem_zmultiples g)
  · have h2mD : (2 : ℤ) • (m • g) ∈ D := by
      rw [← mul_zsmul, mul_comm, mul_zsmul]; exact D.zsmul_mem h2gD m
    have h0 : (2 : ℤ) • (m • g) = 0 := AddSubgroup.mem_bot.mp
      (hwdisj.le_bot ⟨AddSubgroup.zsmul_mem_zmultiples _ 2, h2mD⟩)
    exact mul_ne_zero (by decide : (2 : ℤ) ≠ 0) hm (htf (2 * m) (by rwa [mul_zsmul]))

/-- On $\mathbb{Z}_2 \times \mathbb{Z}$, `counterexampleA` and `counterexampleB` are isomorphic
finite cyclic complements of `counterexampleG` and `counterexampleH`, yet neither `counterexampleG`
nor `counterexampleH` splits internally as a cyclic subgroup plus
`counterexampleG ⊓ counterexampleH`. -/
theorem lemma_2_2_finite_cyclic_counterexample :
    IsCompl counterexampleA counterexampleG ∧
    IsCompl counterexampleB counterexampleH ∧
    (IsAddCyclic counterexampleA ∧ IsAddCyclic counterexampleB) ∧
    Nonempty (counterexampleA ≃+ counterexampleB) ∧
    (¬ ∃ u ∈ counterexampleG,
      IsCompl ((AddSubgroup.zmultiples u).comap counterexampleG.subtype)
        ((counterexampleG ⊓ counterexampleH).comap counterexampleG.subtype)) ∧
    (¬ ∃ u ∈ counterexampleG,
      AddSubgroup.zmultiples u ⊔ (counterexampleG ⊓ counterexampleH) = counterexampleG ∧
        Disjoint (AddSubgroup.zmultiples u) (counterexampleG ⊓ counterexampleH)) ∧
    (¬ ∃ v ∈ counterexampleH,
      IsCompl ((AddSubgroup.zmultiples v).comap counterexampleH.subtype)
        ((counterexampleG ⊓ counterexampleH).comap counterexampleH.subtype)) ∧
    (¬ ∃ v ∈ counterexampleH,
      AddSubgroup.zmultiples v ⊔ (counterexampleG ⊓ counterexampleH) = counterexampleH ∧
        Disjoint (AddSubgroup.zmultiples v) (counterexampleG ⊓ counterexampleH)) := by
  have hAG : IsCompl counterexampleA counterexampleG := by
    rw [isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨le_antisymm (fun x hx ↦ Prod.ext ((mem_counterexampleG_iff x).mp hx.2)
      ((mem_counterexampleA_iff x).mp hx.1)) bot_le, eq_top_iff.mpr fun x _ ↦
      AddSubgroup.mem_sup.mpr ⟨(x.1, 0), (mem_counterexampleA_iff _).mpr rfl,
        (0, x.2), (mem_counterexampleG_iff _).mpr rfl, by ext <;> simp⟩⟩
  have hBH : IsCompl counterexampleB counterexampleH := by
    rw [counterexampleB_def, isCompl_iff, disjoint_iff, codisjoint_iff]
    refine ⟨le_antisymm (fun x hx ↦ ?_) bot_le, eq_top_iff.mpr fun x _ ↦
      AddSubgroup.mem_sup.mpr ⟨(x.1 - (x.2 : ZMod 2), 0), (mem_counterexampleA_iff _).mpr rfl,
        ((x.2 : ZMod 2), x.2), (mem_counterexampleH_iff _).mpr rfl, by ext <;> simp⟩⟩
    have h2 := (mem_counterexampleA_iff x).mp hx.1
    exact Prod.ext (by simpa [h2] using (mem_counterexampleH_iff x).mp hx.2) h2
  have h20 : (2 : ZMod 2) = 0 := rfl
  have hnoG := not_cyclic_split_of_two_smul (D := counterexampleG ⊓ counterexampleH)
    counterexampleG_def (fun h ↦ one_ne_zero ((mem_counterexampleH_iff _).mp h.2).symm)
    ⟨(mem_counterexampleG_iff _).mpr rfl, (mem_counterexampleH_iff _).mpr (by simp [h20])⟩
    (fun _ hn ↦ by simpa using congrArg Prod.snd hn)
  have hnoH := not_cyclic_split_of_two_smul (D := counterexampleG ⊓ counterexampleH)
    counterexampleH_def (fun h ↦ one_ne_zero ((mem_counterexampleG_iff _).mp h.1))
    ⟨(mem_counterexampleG_iff _).mpr (by change (2 : ℤ) • (1 : ZMod 2) = 0; simp [h20]),
      counterexampleH.zsmul_mem (counterexampleH_def ▸ AddSubgroup.mem_zmultiples _) 2⟩
    (fun _ hn ↦ by simpa using congrArg Prod.snd hn)
  refine ⟨hAG, hBH, ⟨?_, ?_⟩, ⟨AddEquiv.refl _⟩, ?_, hnoG, ?_, hnoH⟩
  · rw [counterexampleA_def]; infer_instance
  · rw [counterexampleB_def, counterexampleA_def]; infer_instance
  · exact fun ⟨u, huG, hc⟩ ↦ hnoG ⟨u, huG,
      sup_and_disjoint_of_isCompl_comap (AddSubgroup.zmultiples_le.mpr huG) inf_le_left hc⟩
  · exact fun ⟨v, hvH, hc⟩ ↦ hnoH ⟨v, hvH,
      sup_and_disjoint_of_isCompl_comap (AddSubgroup.zmultiples_le.mpr hvH) inf_le_right hc⟩

/-! ### Complementary projections and torsion-free cyclic intersection splitting -/

private noncomputable def prodEquivOfIsCompl {E : Type*} [AddCommGroup E]
    {A G : AddSubgroup E} (hAG : IsCompl A G) : A × G ≃+ E :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun p : A × G ↦ p.1.1 + p.2.1) fun _ _ ↦ add_add_add_comm _ _ _ _)
    ⟨fun p q hpq ↦ by
      have hdiff : (p.1 - q.1).1 = (q.2 - p.2).1 :=
        sub_eq_sub_iff_add_eq_add.mpr (by simpa [add_comm q.1.1 q.2.1] using hpq)
      have h0 : (p.1 - q.1).1 = 0 := AddSubgroup.mem_bot.mp
        (hAG.disjoint.le_bot ⟨(p.1 - q.1).2, hdiff ▸ (q.2 - p.2).2⟩)
      exact Prod.ext (sub_eq_zero.mp (Subtype.ext h0))
        (sub_eq_zero.mp (Subtype.ext (hdiff.symm.trans h0))).symm,
    fun e ↦ by
      have he : e ∈ A ⊔ G := by rw [hAG.codisjoint.eq_top]; trivial
      rcases AddSubgroup.mem_sup.mp he with ⟨a, ha, g, hg, hag⟩
      exact ⟨(⟨a, ha⟩, ⟨g, hg⟩), hag⟩⟩

private noncomputable def fstOfIsCompl {E : Type*} [AddCommGroup E]
    {A G : AddSubgroup E} (hAG : IsCompl A G) : E →+ A :=
  (AddMonoidHom.fst A G).comp (prodEquivOfIsCompl hAG).symm.toAddMonoidHom

private noncomputable def sndOfIsCompl {E : Type*} [AddCommGroup E]
    {A G : AddSubgroup E} (hAG : IsCompl A G) : E →+ G :=
  (AddMonoidHom.snd A G).comp (prodEquivOfIsCompl hAG).symm.toAddMonoidHom

private theorem fstOfIsCompl_add_coe {E : Type*} [AddCommGroup E] {A G : AddSubgroup E}
    (hAG : IsCompl A G) (a : A) (g : G) : fstOfIsCompl hAG (a.1 + g.1) = a := by
  change ((prodEquivOfIsCompl hAG).symm (prodEquivOfIsCompl hAG (a, g))).1 = a; simp

private theorem sndOfIsCompl_add_coe {E : Type*} [AddCommGroup E] {A G : AddSubgroup E}
    (hAG : IsCompl A G) (a : A) (g : G) : sndOfIsCompl hAG (a.1 + g.1) = g := by
  change ((prodEquivOfIsCompl hAG).symm (prodEquivOfIsCompl hAG (a, g))).2 = g; simp

private theorem fstOfIsCompl_coe_self {E : Type*} [AddCommGroup E] {A G : AddSubgroup E}
    (hAG : IsCompl A G) (a : A) : fstOfIsCompl hAG a.1 = a := by
  simpa using fstOfIsCompl_add_coe hAG a 0

private theorem mem_ker_fstOfIsCompl_iff {E : Type*} [AddCommGroup E] {A G : AddSubgroup E}
    (hAG : IsCompl A G) (e : E) : e ∈ (fstOfIsCompl hAG).ker ↔ e ∈ G := by
  refine ⟨fun he ↦ ?_, fun he ↦ by
    change fstOfIsCompl hAG e = 0; simpa using fstOfIsCompl_add_coe hAG 0 ⟨e, he⟩⟩
  let p := (prodEquivOfIsCompl hAG).symm e
  have hp : p.1.1 + p.2.1 = e := (prodEquivOfIsCompl hAG).apply_symm_apply e
  have hp1 : p.1 = 0 := he
  rw [← hp, hp1]; simp

private theorem isOfFinAddOrder_map {M N : Type*} [AddCommGroup M] [AddCommGroup N]
    (f : M →+ N) {x : M} (hx : IsOfFinAddOrder x) : IsOfFinAddOrder (f x) := by
  rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hx with ⟨n, hn, hnx⟩
  exact isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, by rw [← map_nsmul, hnx, map_zero]⟩

private theorem zsmul_eq_zero_iff_addOrderOf_dvd {E : Type*} [AddCommGroup E] (u : E) (k : ℤ) :
    k • u = 0 ↔ (addOrderOf u : ℤ) ∣ k := by
  change k ∈ (zmultiplesHom E u).ker ↔ _; rw [zmultiplesHom_ker_eq, Int.mem_zmultiples_iff]

private noncomputable def quotInterEquivProdOfSplit {E : Type*} [AddCommGroup E]
    {A G D : AddSubgroup E} (hAG : IsCompl A G) {u : E}
    (hu_sup : AddSubgroup.zmultiples u ⊔ D = G)
    (hu_disj : Disjoint (AddSubgroup.zmultiples u) D) :
    A × AddSubgroup.zmultiples u ≃+ E ⧸ D :=
  AddEquiv.ofBijective
    (AddMonoidHom.mk' (fun p : A × AddSubgroup.zmultiples u ↦ QuotientAddGroup.mk (p.1.1 + p.2.1))
      fun _ _ ↦ by rw [← QuotientAddGroup.mk_add]; congr 1; exact add_add_add_comm _ _ _ _)
    ⟨by
      rintro ⟨p1, p2⟩ ⟨q1, q2⟩ hpq
      have hdiffD : -(p1.1 + p2.1) + (q1.1 + q2.1) ∈ D := QuotientAddGroup.eq.mp hpq
      have haG : (q1 - p1).1 ∈ G := by
        convert G.add_mem ((hu_sup ▸ le_sup_right) hdiffD) ((hu_sup ▸ le_sup_left) (p2 - q2).2)
          using 1
        change q1.1 - p1.1 = (-(p1.1 + p2.1) + (q1.1 + q2.1)) + (p2.1 - q2.1); abel
      have hp1 : p1 = q1 := (sub_eq_zero.mp (Subtype.ext (AddSubgroup.mem_bot.mp
        (hAG.disjoint.le_bot ⟨(q1 - p1).2, haG⟩)))).symm
      subst hp1
      have huD : (q2 - p2).1 ∈ D := by
        convert hdiffD using 1; change q2.1 - p2.1 = -(p1.1 + p2.1) + (p1.1 + q2.1); abel
      exact Prod.ext rfl (sub_eq_zero.mp (Subtype.ext (AddSubgroup.mem_bot.mp
        (hu_disj.le_bot ⟨(q2 - p2).2, huD⟩)))).symm,
    fun q ↦ QuotientAddGroup.induction_on q fun e ↦ by
      have he : e ∈ A ⊔ G := by rw [hAG.codisjoint.eq_top]; trivial
      rcases AddSubgroup.mem_sup.mp he with ⟨a, ha, g, hg, rfl⟩
      rcases AddSubgroup.mem_sup.mp (hu_sup ▸ hg) with ⟨x, hx, d, hd, rfl⟩
      exact ⟨(⟨a, ha⟩, ⟨x, hx⟩), QuotientAddGroup.eq.mpr (by convert hd using 1; abel)⟩⟩

private noncomputable def zmultiplesIntEquivOfTorsionFree {E : Type*} [AddCommGroup E] {w : E}
    (hw0 : w ≠ 0) (htf : ∀ x : AddSubgroup.zmultiples w, IsOfFinAddOrder x → x = 0) :
    (ℤ ≃+ AddSubgroup.zmultiples w) ×' (addOrderOf w = 0) := by
  have hw_inf : ¬ IsOfFinAddOrder w := fun hfin ↦ by
    rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hfin with ⟨n, hn, hnw⟩
    exact hw0 (congrArg Subtype.val (htf ⟨w, AddSubgroup.mem_zmultiples w⟩
      (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨n, hn, Subtype.ext hnw⟩)))
  have hord : addOrderOf w = 0 := addOrderOf_eq_zero_iff.mpr hw_inf
  have hinj : Function.Injective (zmultiplesHom E w).rangeRestrict := by
    rw [injective_iff_map_eq_zero]
    intro k hk
    have hker : k ∈ (zmultiplesHom E w).ker := congrArg Subtype.val hk
    rw [zmultiplesHom_ker_eq, hord, Nat.cast_zero, AddSubgroup.zmultiples_zero_eq_bot] at hker
    exact AddSubgroup.mem_bot.mp hker
  exact ⟨AddEquiv.ofBijective (zmultiplesHom E w).rangeRestrict
    ⟨hinj, fun ⟨_, hx⟩ ↦ by
      rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩; exact ⟨k, rfl⟩⟩, hord⟩

/-- In $E = A \oplus G = B \oplus H$ with $A \cong B$ cyclic, any elements $u \in G$ and $v \in H$
splitting $G = \langle u \rangle \oplus (G \cap H)$ and $H = \langle v \rangle \oplus (G \cap H)$
have equal additive order. -/
theorem addOrderOf_eq_of_cyclic_inter_split {E : Type*} [AddCommGroup E]
    {A B G H : AddSubgroup E} (hAG : IsCompl A G) (hBH : IsCompl B H)
    (hAB : Nonempty (A ≃+ B)) (hA_cyc : IsAddCyclic A) {u v : E}
    (hu_sup : AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G)
    (hu_disj : Disjoint (AddSubgroup.zmultiples u) (G ⊓ H))
    (hv_sup : AddSubgroup.zmultiples v ⊔ (G ⊓ H) = H)
    (hv_disj : Disjoint (AddSubgroup.zmultiples v) (G ⊓ H)) :
    addOrderOf u = addOrderOf v := by
  rcases hAB with ⟨eAB⟩
  let U := AddSubgroup.zmultiples u
  let V := AddSubgroup.zmultiples v
  have hv_sup' : V ⊔ (H ⊓ G) = H := by simpa [V, inf_comm] using hv_sup
  have hv_disj' : Disjoint V (H ⊓ G) := by simpa [V, inf_comm] using hv_disj
  let eProd : (A × U) ≃+ (B × V) := (quotInterEquivProdOfSplit hAG hu_sup hu_disj).trans
    ((quotInterEquivProdOfSplit hBH hv_sup' hv_disj').trans
      (QuotientAddGroup.congr (H ⊓ G) (G ⊓ H) (AddEquiv.refl E) (by simp [inf_comm]))).symm
  have hinjU : Function.Injective ((fstOfIsCompl hBH).comp U.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext (AddSubgroup.mem_bot.mp
      (hu_disj.le_bot
        ⟨x.2, ⟨(hu_sup ▸ le_sup_left) x.2, (mem_ker_fstOfIsCompl_iff hBH x.1).mp hx⟩⟩))
  have hinjV : Function.Injective ((fstOfIsCompl hAG).comp V.subtype) :=
    (injective_iff_map_eq_zero _).mpr fun x hx ↦ Subtype.ext (AddSubgroup.mem_bot.mp
      (hv_disj.le_bot
        ⟨x.2, ⟨(mem_ker_fstOfIsCompl_iff hAG x.1).mp hx, (hv_sup ▸ le_sup_left) x.2⟩⟩))
  rcases finite_or_infinite A with _ | _
  · have _ : Finite B := Finite.of_equiv A eAB.toEquiv
    have _ : Finite U := Finite.of_injective _ hinjU
    have _ : Finite V := Finite.of_injective _ hinjV
    have hcard : Nat.card (A × U) = Nat.card (B × V) := Nat.card_congr eProd.toEquiv
    rw [Nat.card_prod, Nat.card_prod, Nat.card_congr eAB.toEquiv] at hcard
    rw [← Nat.card_zmultiples u, ← Nat.card_zmultiples v]
    exact Nat.mul_left_cancel Nat.card_pos hcard
  · rcases hA_cyc.exists_generator with ⟨genA, hgenA⟩
    let eIntA : ℤ ≃+ A := intEquivOfZMultiplesEqTop genA (eq_top_iff.mpr fun x _ ↦ hgenA x)
    let eIntB : ℤ ≃+ B := eIntA.trans eAB
    have htfZ : ∀ z : ℤ, IsOfFinAddOrder z → z = 0 := fun z hz ↦ by
      rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp hz with ⟨n, hn, hnz⟩; simpa [hn.ne'] using hnz
    let fU : U →+ ℤ := eIntB.symm.toAddMonoidHom.comp ((fstOfIsCompl hBH).comp U.subtype)
    let fV : V →+ ℤ := eIntA.symm.toAddMonoidHom.comp ((fstOfIsCompl hAG).comp V.subtype)
    have htfU : ∀ x : U, IsOfFinAddOrder x → x = 0 := fun x hx ↦
      (injective_iff_map_eq_zero _).mp hinjU x <|
        (map_eq_zero_iff eIntB.symm eIntB.symm.injective).mp
          (htfZ (fU x) (isOfFinAddOrder_map fU hx))
    have htfV : ∀ x : V, IsOfFinAddOrder x → x = 0 := fun x hx ↦
      (injective_iff_map_eq_zero _).mp hinjV x <|
        (map_eq_zero_iff eIntA.symm eIntA.symm.injective).mp
          (htfZ (fV x) (isOfFinAddOrder_map fV hx))
    have hnot_int_prod (e : ℤ ≃+ ℤ × ℤ) : False := by
      have h := e.toIntLinearEquiv.finrank_eq
      simp [Module.finrank_prod, Module.finrank_self] at h
    by_cases hu0 : u = 0 <;> by_cases hv0 : v = 0
    · simp [hu0, hv0]
    · exfalso
      have _ : Unique U := ⟨⟨0⟩, fun ⟨val, hy⟩ ↦ Subtype.ext (AddSubgroup.mem_bot.mp (by
        change val ∈ AddSubgroup.zmultiples u at hy
        rwa [hu0, AddSubgroup.zmultiples_zero_eq_bot] at hy))⟩
      obtain ⟨eZV, _⟩ := zmultiplesIntEquivOfTorsionFree hv0 htfV
      exact hnot_int_prod ((eIntA.trans AddEquiv.prodUnique.symm).trans
        (eProd.trans (eIntB.prodCongr eZV).symm))
    · exfalso
      have _ : Unique V := ⟨⟨0⟩, fun ⟨val, hy⟩ ↦ Subtype.ext (AddSubgroup.mem_bot.mp (by
        change val ∈ AddSubgroup.zmultiples v at hy
        rwa [hv0, AddSubgroup.zmultiples_zero_eq_bot] at hy))⟩
      obtain ⟨eZU, _⟩ := zmultiplesIntEquivOfTorsionFree hu0 htfU
      exact hnot_int_prod (((eIntB.trans AddEquiv.prodUnique.symm).trans eProd.symm).trans
        (eIntA.prodCongr eZU).symm)
    · exact (zmultiplesIntEquivOfTorsionFree hu0 htfU).2.trans
        (zmultiplesIntEquivOfTorsionFree hv0 htfV).2.symm

private theorem exists_zsmul_sub_mem_inter {E : Type*} [AddCommGroup E] {G H : AddSubgroup E}
    {u : E} (hu_sup : AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G) (g : G) :
    ∃ k : ℤ, (g : E) - k • u ∈ G ⊓ H := by
  have hg_sup : (g : E) ∈ AddSubgroup.zmultiples u ⊔ (G ⊓ H) := by rw [hu_sup]; exact g.2
  rcases AddSubgroup.mem_sup.mp hg_sup with ⟨x, hx, d, hd, hxd⟩
  rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩
  exact ⟨k, by convert hd using 1; rw [← hxd]; abel⟩

private noncomputable def cyclicInterSplitFun {E : Type*} [AddCommGroup E] {G H : AddSubgroup E}
    {u v : E} (hu_sup : AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G)
    (hv_sup : AddSubgroup.zmultiples v ⊔ (G ⊓ H) = H) (g : G) : H :=
  let k := (exists_zsmul_sub_mem_inter hu_sup g).choose
  ⟨k • v + ((g : E) - k • u), H.add_mem
    (H.zsmul_mem (hv_sup ▸ AddSubgroup.mem_sup_left (AddSubgroup.mem_zmultiples v)) k)
    (exists_zsmul_sub_mem_inter hu_sup g).choose_spec.2⟩

private theorem coe_cyclicInterSplitFun_of_sub_mem {E : Type*} [AddCommGroup E]
    {G H : AddSubgroup E} {u v : E}
    (hu_sup : AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G)
    (hu_disj : Disjoint (AddSubgroup.zmultiples u) (G ⊓ H))
    (hv_sup : AddSubgroup.zmultiples v ⊔ (G ⊓ H) = H)
    (hord : addOrderOf u = addOrderOf v) (g : G) {k : ℤ}
    (hk : (g : E) - k • u ∈ G ⊓ H) :
    (cyclicInterSplitFun hu_sup hv_sup g : E) = k • v + ((g : E) - k • u) := by
  let k₀ := (exists_zsmul_sub_mem_inter hu_sup g).choose
  have hk₀ : (g : E) - k₀ • u ∈ G ⊓ H := (exists_zsmul_sub_mem_inter hu_sup g).choose_spec
  have hdiffD : (k₀ - k) • u ∈ G ⊓ H := by
    convert (G ⊓ H).sub_mem hk hk₀ using 1; rw [sub_zsmul]; abel
  have hdiff0 : (k₀ - k) • u = 0 := AddSubgroup.mem_bot.mp
    (hu_disj.le_bot ⟨AddSubgroup.zsmul_mem_zmultiples u (k₀ - k), hdiffD⟩)
  have hdiffv0 : (k₀ - k) • v = 0 := by
    rwa [zsmul_eq_zero_iff_addOrderOf_dvd, ← hord, ← zsmul_eq_zero_iff_addOrderOf_dvd]
  have hu_eq : k₀ • u = k • u := by rw [← zero_add (k • u), ← hdiff0, sub_zsmul]; abel
  have hv_eq : k₀ • v = k • v := by rw [← zero_add (k • v), ← hdiffv0, sub_zsmul]; abel
  change k₀ • v + ((g : E) - k₀ • u) = k • v + ((g : E) - k • u)
  rw [hu_eq, hv_eq]

/-- Explicit isomorphism $G \simeq_+ H$ induced by cyclic splittings
$G = \langle u \rangle \oplus (G \cap H)$ and $H = \langle v \rangle \oplus (G \cap H)$ with
$\mathrm{addOrderOf}(u) = \mathrm{addOrderOf}(v)$, sending $k \cdot u + d$ ($d \in G \cap H$) to
$k \cdot v + d$. -/
noncomputable def addEquivOfCyclicInterSplit {E : Type*} [AddCommGroup E] {G H : AddSubgroup E}
    {u v : E} (hu_sup : AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G)
    (hu_disj : Disjoint (AddSubgroup.zmultiples u) (G ⊓ H))
    (hv_sup : AddSubgroup.zmultiples v ⊔ (G ⊓ H) = H)
    (hv_disj : Disjoint (AddSubgroup.zmultiples v) (G ⊓ H))
    (hord : addOrderOf u = addOrderOf v) : G ≃+ H :=
  have hv_sup' : AddSubgroup.zmultiples v ⊔ (H ⊓ G) = H := by simpa [inf_comm] using hv_sup
  have hv_disj' : Disjoint (AddSubgroup.zmultiples v) (H ⊓ G) := by simpa [inf_comm] using hv_disj
  have hu_sup' : AddSubgroup.zmultiples u ⊔ (H ⊓ G) = G := by simpa [inf_comm] using hu_sup
  { toFun := cyclicInterSplitFun hu_sup hv_sup
    invFun := cyclicInterSplitFun hv_sup' hu_sup'
    left_inv := fun g ↦ by
      rcases exists_zsmul_sub_mem_inter hu_sup g with ⟨k, hk⟩
      have hφ := coe_cyclicInterSplitFun_of_sub_mem hu_sup hu_disj hv_sup hord g hk
      have hk' : (cyclicInterSplitFun hu_sup hv_sup g : E) - k • v ∈ H ⊓ G := by
        rw [hφ, add_sub_cancel_left, inf_comm]; exact hk
      exact Subtype.ext (by
        rw [coe_cyclicInterSplitFun_of_sub_mem hv_sup' hv_disj' hu_sup' hord.symm _ hk', hφ]; abel)
    right_inv := fun h ↦ by
      rcases exists_zsmul_sub_mem_inter hv_sup' h with ⟨k, hk⟩
      have hψ := coe_cyclicInterSplitFun_of_sub_mem hv_sup' hv_disj' hu_sup' hord.symm h hk
      have hk' : (cyclicInterSplitFun hv_sup' hu_sup' h : E) - k • u ∈ G ⊓ H := by
        rw [hψ, add_sub_cancel_left, inf_comm]; exact hk
      exact Subtype.ext (by
        rw [coe_cyclicInterSplitFun_of_sub_mem hu_sup hu_disj hv_sup hord _ hk', hψ]; abel)
    map_add' := fun g₁ g₂ ↦ by
      rcases exists_zsmul_sub_mem_inter hu_sup g₁ with ⟨k₁, hk₁⟩
      rcases exists_zsmul_sub_mem_inter hu_sup g₂ with ⟨k₂, hk₂⟩
      have hk12 : ((g₁ + g₂ : G) : E) - (k₁ + k₂) • u ∈ G ⊓ H := by
        convert (G ⊓ H).add_mem hk₁ hk₂ using 1; rw [AddSubgroup.coe_add, add_zsmul]; abel
      apply Subtype.ext
      change (cyclicInterSplitFun hu_sup hv_sup (g₁ + g₂) : E) =
        (cyclicInterSplitFun hu_sup hv_sup g₁ : E) + (cyclicInterSplitFun hu_sup hv_sup g₂ : E)
      rw [coe_cyclicInterSplitFun_of_sub_mem hu_sup hu_disj hv_sup hord (g₁ + g₂) hk12,
        coe_cyclicInterSplitFun_of_sub_mem hu_sup hu_disj hv_sup hord g₁ hk₁,
        coe_cyclicInterSplitFun_of_sub_mem hu_sup hu_disj hv_sup hord g₂ hk₂,
        AddSubgroup.coe_add, add_zsmul, add_zsmul]
      abel }

/-- Coordinate formula for `addEquivOfCyclicInterSplit`: if $(g : E) - k \cdot u \in G \cap H$,
then the image of $g$ is $k \cdot v + ((g : E) - k \cdot u)$. -/
theorem coe_addEquivOfCyclicInterSplit_of_sub_mem {E : Type*} [AddCommGroup E]
    {G H : AddSubgroup E} {u v : E}
    (hu_sup : AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G)
    (hu_disj : Disjoint (AddSubgroup.zmultiples u) (G ⊓ H))
    (hv_sup : AddSubgroup.zmultiples v ⊔ (G ⊓ H) = H)
    (hv_disj : Disjoint (AddSubgroup.zmultiples v) (G ⊓ H))
    (hord : addOrderOf u = addOrderOf v) (g : G) {k : ℤ}
    (hk : (g : E) - k • u ∈ G ⊓ H) :
    (addEquivOfCyclicInterSplit hu_sup hu_disj hv_sup hv_disj hord g : E) =
      k • v + ((g : E) - k • u) :=
  coe_cyclicInterSplitFun_of_sub_mem hu_sup hu_disj hv_sup hord g hk

private theorem exists_cyclic_inter_split_of_torsionFree {E : Type*} [AddCommGroup E]
    {B G H : AddSubgroup E} (hBH : IsCompl B H) (hB_cyc : IsAddCyclic B)
    (hB_tf : ∀ y : B, IsOfFinAddOrder y → y = 0) :
    ∃ u ∈ G, AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G ∧
      Disjoint (AddSubgroup.zmultiples u) (G ⊓ H) := by
  let fG : G →+ B := (fstOfIsCompl hBH).comp G.subtype
  rcases (AddSubgroup.isAddCyclic fG.range).exists_generator with ⟨y₀, hy₀⟩
  by_cases hy0 : y₀ = 0
  · refine ⟨0, G.zero_mem, ?_, by rw [AddSubgroup.zmultiples_zero_eq_bot]; exact disjoint_bot_left⟩
    rw [AddSubgroup.zmultiples_zero_eq_bot, bot_sup_eq]
    refine le_antisymm inf_le_left fun g hg ↦ ⟨hg, ?_⟩
    have hmem := hy₀ ⟨fG ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩
    rw [hy0, AddSubgroup.zmultiples_zero_eq_bot] at hmem
    exact (mem_ker_fstOfIsCompl_iff hBH g).mp (congrArg Subtype.val hmem)
  · rcases y₀.2 with ⟨u₀, hu₀⟩
    have hord_y0 : addOrderOf y₀.1 = 0 := addOrderOf_eq_zero_iff.mpr fun hfin ↦
      hy0 (Subtype.ext (hB_tf y₀.1 hfin))
    refine ⟨u₀.1, u₀.2, le_antisymm (sup_le (AddSubgroup.zmultiples_le.mpr u₀.2) inf_le_left)
      fun g hg ↦ ?_, disjoint_iff.mpr (le_antisymm (fun z hz ↦ ?_) bot_le)⟩
    · rcases AddSubgroup.mem_zmultiples_iff.mp (hy₀ ⟨fG ⟨g, hg⟩, ⟨⟨g, hg⟩, rfl⟩⟩) with ⟨k, hk⟩
      have hkval : k • y₀.1 = fG ⟨g, hg⟩ := by simpa using congrArg Subtype.val hk
      have hker : fstOfIsCompl hBH (g - k • u₀.1) = 0 := by
        rw [map_sub, map_zsmul]; change fG ⟨g, hg⟩ - k • fG u₀ = 0; rw [hu₀, hkval, sub_self]
      exact AddSubgroup.mem_sup.mpr ⟨k • u₀.1, AddSubgroup.zsmul_mem_zmultiples u₀.1 k,
        g - k • u₀.1, ⟨G.sub_mem hg (G.zsmul_mem u₀.2 k),
          (mem_ker_fstOfIsCompl_iff hBH _).mp hker⟩, by abel⟩
    · rcases AddSubgroup.mem_zmultiples_iff.mp hz.1 with ⟨k, rfl⟩
      have hky : k • y₀.1 = 0 := by
        rw [← hu₀]; change k • fstOfIsCompl hBH u₀.1 = 0
        rw [← map_zsmul, (mem_ker_fstOfIsCompl_iff hBH _).mpr hz.2.2]
      rw [zsmul_eq_zero_iff_addOrderOf_dvd, hord_y0, Nat.cast_zero, zero_dvd_iff] at hky
      simp [hky]

/-- Repaired cyclic intersection decomposition for torsion-free cyclic complements: if
$E = A \oplus G = B \oplus H$ with $A \cong B$ cyclic and torsion-free, then setting
$D = G \cap H$ yields $u \in G$ and $v \in H$ with $G = \langle u \rangle \oplus D$,
$H = \langle v \rangle \oplus D$, $\langle u \rangle \simeq_+ \langle v \rangle$, and
$G \simeq_+ H$. -/
theorem torsionFree_cyclic_inter_decomposition {E : Type*} [AddCommGroup E]
    {A B G H : AddSubgroup E} (hAG : IsCompl A G) (hBH : IsCompl B H)
    (hAB : Nonempty (A ≃+ B)) (hA_cyc : IsAddCyclic A) (hB_cyc : IsAddCyclic B)
    (hA_tf : ∀ x : A, IsOfFinAddOrder x → x = 0) :
    ∃ u ∈ G, ∃ v ∈ H,
      (AddSubgroup.zmultiples u ⊔ (G ⊓ H) = G ∧ Disjoint (AddSubgroup.zmultiples u) (G ⊓ H)) ∧
      (AddSubgroup.zmultiples v ⊔ (G ⊓ H) = H ∧ Disjoint (AddSubgroup.zmultiples v) (G ⊓ H)) ∧
      Nonempty (AddSubgroup.zmultiples u ≃+ AddSubgroup.zmultiples v) ∧
      Nonempty (G ≃+ H) := by
  have hB_tf : ∀ y : B, IsOfFinAddOrder y → y = 0 := by
    rcases hAB with ⟨eAB⟩
    exact fun y hy ↦ eAB.symm.injective (by
      simpa using hA_tf _ (isOfFinAddOrder_map eAB.symm.toAddMonoidHom hy))
  obtain ⟨u, huG, hu_sup, hu_disj⟩ := exists_cyclic_inter_split_of_torsionFree hBH hB_cyc hB_tf
  obtain ⟨v, hvH, hv_sup', hv_disj'⟩ := exists_cyclic_inter_split_of_torsionFree hAG hA_cyc hA_tf
  have hv_sup : AddSubgroup.zmultiples v ⊔ (G ⊓ H) = H := by simpa [inf_comm] using hv_sup'
  have hv_disj : Disjoint (AddSubgroup.zmultiples v) (G ⊓ H) := by simpa [inf_comm] using hv_disj'
  have hord := addOrderOf_eq_of_cyclic_inter_split hAG hBH hAB hA_cyc hu_sup hu_disj hv_sup hv_disj
  have hgen (w : E) : ∀ x : AddSubgroup.zmultiples w,
      x ∈ AddSubgroup.zmultiples (⟨w, AddSubgroup.mem_zmultiples w⟩ : AddSubgroup.zmultiples w) :=
    fun ⟨_, hx⟩ ↦ by rcases AddSubgroup.mem_zmultiples_iff.mp hx with ⟨k, rfl⟩; exact ⟨k, rfl⟩
  have hord_sub : addOrderOf (⟨u, AddSubgroup.mem_zmultiples u⟩ : AddSubgroup.zmultiples u) =
      addOrderOf (⟨v, AddSubgroup.mem_zmultiples v⟩ : AddSubgroup.zmultiples v) := by
    rwa [AddSubgroup.addOrderOf_mk, AddSubgroup.addOrderOf_mk]
  exact ⟨u, huG, v, hvH, ⟨hu_sup, hu_disj⟩, ⟨hv_sup, hv_disj⟩,
    ⟨addEquivOfAddOrderOfEq (hgen u) (hgen v) hord_sub⟩,
    ⟨addEquivOfCyclicInterSplit hu_sup hu_disj hv_sup hv_disj hord⟩⟩

/-! ### Prime-power cyclic common-complement exchange and classical Walker cancellation -/

/-- When $E = A \oplus G$ with $A$ finite, any finite subgroup $U \le E$ of the same cardinality as
$A$ is a complement of $G$ if and only if $U \cap G = \{0\}$. -/
theorem isCompl_iff_disjoint_of_natCard_eq {E : Type*} [AddCommGroup E]
    {A G U : AddSubgroup E} (hAG : IsCompl A G) [Finite A] [Finite U]
    (hcard : Nat.card U = Nat.card A) :
    IsCompl U G ↔ Disjoint U G := by
  refine ⟨IsCompl.disjoint, fun hdisj ↦ ⟨hdisj, codisjoint_iff.mpr (eq_top_iff.mpr fun e _ ↦ ?_)⟩⟩
  let φ : U →+ A := (fstOfIsCompl hAG).comp U.subtype
  have hinj : Function.Injective φ := (injective_iff_map_eq_zero _).mpr fun u hu ↦
    Subtype.ext (AddSubgroup.mem_bot.mp
      (hdisj.le_bot ⟨u.2, (mem_ker_fstOfIsCompl_iff hAG u.1).mp hu⟩))
  have _ : Fintype U := Fintype.ofFinite U
  have _ : Fintype A := Fintype.ofFinite A
  have hbij : Function.Bijective φ := (Fintype.bijective_iff_injective_and_card φ).mpr
    ⟨hinj, by rw [Fintype.card_eq_nat_card, Fintype.card_eq_nat_card, hcard]⟩
  have he : e ∈ A ⊔ G := by rw [hAG.codisjoint.eq_top]; trivial
  rcases AddSubgroup.mem_sup.mp he with ⟨a, ha, g, hg, rfl⟩
  obtain ⟨u, hu⟩ := hbij.surjective ⟨a, ha⟩
  have hug : u.1 - a ∈ G := (mem_ker_fstOfIsCompl_iff hAG _).mp (by
    rw [AddMonoidHom.mem_ker, map_sub, fstOfIsCompl_coe_self hAG ⟨a, ha⟩, sub_eq_zero]
    exact hu)
  exact AddSubgroup.mem_sup.mpr ⟨u.1, u.2, g - (u.1 - a), G.sub_mem hg hug, by abel⟩

/-- Diagonal cyclic subgroup $\langle e_A(1) + e_B(1) \rangle \le E$ associated to cyclic
parameterizations $e_A : \mathbb{Z}_n \simeq_+ A$ and $e_B : \mathbb{Z}_n \simeq_+ B$. -/
def diagSubgroup {E : Type*} [AddCommGroup E] {A B : AddSubgroup E} {n : ℕ}
    (eA : ZMod n ≃+ A) (eB : ZMod n ≃+ B) : AddSubgroup E :=
  AddSubgroup.zmultiples ((eA 1 : E) + (eB 1 : E))

theorem diagSubgroup_def {E : Type*} [AddCommGroup E] {A B : AddSubgroup E} {n : ℕ}
    (eA : ZMod n ≃+ A) (eB : ZMod n ≃+ B) :
    diagSubgroup eA eB = AddSubgroup.zmultiples ((eA 1 : E) + (eB 1 : E)) := by rfl

private theorem injective_zmultiples_proj {E : Type*} [AddCommGroup E] {u₀ : E} {n : ℕ}
    (hn0 : (n : ℤ) • u₀ = 0) (α : AddSubgroup.zmultiples u₀ →+ ZMod n)
    (hu : IsUnit (α ⟨u₀, AddSubgroup.mem_zmultiples u₀⟩)) : Function.Injective α := by
  rw [injective_iff_map_eq_zero]
  intro w hw
  rcases AddSubgroup.mem_zmultiples_iff.mp w.2 with ⟨m, hm⟩
  have hw' : w = m • ⟨u₀, AddSubgroup.mem_zmultiples u₀⟩ := Subtype.ext hm.symm
  rw [hw', map_zsmul, zsmul_eq_mul] at hw
  rcases hu with ⟨u, hu_eq⟩
  have hm0 : (m : ZMod n) = 0 := by
    rw [← hu_eq] at hw; simpa using congrArg (· * (↑u⁻¹ : ZMod n)) hw
  rcases (ZMod.intCast_zmod_eq_zero_iff_dvd m n).mp hm0 with ⟨q, hq⟩
  exact Subtype.ext (by change w.1 = 0; rw [← hm, hq, mul_comm, mul_zsmul, hn0, smul_zero])

private theorem isCompl_of_isUnit_proj {E : Type*} [AddCommGroup E] {A B H : AddSubgroup E}
    {n : ℕ} [NeZero n] (hBH : IsCompl B H) (eA : ZMod n ≃+ A) (eB : ZMod n ≃+ B)
    (hu : IsUnit (eB.symm (fstOfIsCompl hBH (eA 1 : E)))) : IsCompl A H := by
  have _ : Finite A := Finite.of_equiv (ZMod n) eA.toEquiv
  have _ : Finite B := Finite.of_equiv (ZMod n) eB.toEquiv
  have hcard : Nat.card A = Nat.card B := by
    rw [← Nat.card_congr eA.toEquiv, ← Nat.card_congr eB.toEquiv]
  rw [isCompl_iff_disjoint_of_natCard_eq hBH hcard, disjoint_iff]
  refine le_antisymm (fun x hx ↦ ?_) bot_le
  let ψ : ZMod n →+ ZMod n :=
    eB.symm.toAddMonoidHom.comp ((fstOfIsCompl hBH).comp (A.subtype.comp eA.toAddMonoidHom))
  have hψ (z : ZMod n) : ψ z = z * ψ 1 := by
    calc ψ z = ψ (z.val • (1 : ZMod n)) := by simp
      _ = z * ψ 1 := by rw [map_nsmul]; simp
  have hψ0 : ψ (eA.symm ⟨x, hx.1⟩) = 0 := by
    change eB.symm (fstOfIsCompl hBH (eA (eA.symm ⟨x, hx.1⟩) : E)) = 0
    rw [eA.apply_symm_apply, (mem_ker_fstOfIsCompl_iff hBH x).mpr hx.2, map_zero]
  rw [hψ] at hψ0
  rcases hu with ⟨u, hu_eq⟩
  have he0 : eA.symm ⟨x, hx.1⟩ = 0 := by
    change ↑u = ψ 1 at hu_eq; rw [← hu_eq] at hψ0
    simpa using congrArg (· * (↑u⁻¹ : ZMod n)) hψ0
  exact congrArg Subtype.val ((map_eq_zero_iff _ eA.symm.injective).mp he0)

/-- Cohn's three-candidate common-complement exchange for prime-power cyclic summands: if
$E = A \oplus G = B \oplus H$ with $A \simeq_+ \mathbb{Z}_{p^k} \simeq_+ B$ for a prime $p$, then
at least one subgroup $U \in [A, B, \mathrm{diagSubgroup}\;e_A\;e_B]$ has cardinality $p^k$ and is
simultaneously a complement of $G$ and of $H$. -/
theorem exists_common_complement_of_prime_pow_cyclic {E : Type*} [AddCommGroup E]
    {A B G H : AddSubgroup E} (hAG : IsCompl A G) (hBH : IsCompl B H) {p k : ℕ}
    (hp : p.Prime) (eA : ZMod (p ^ k) ≃+ A) (eB : ZMod (p ^ k) ≃+ B) :
    ∃ U ∈ ([A, B, diagSubgroup eA eB] : List (AddSubgroup E)),
      Nat.card U = p ^ k ∧ IsCompl U G ∧ IsCompl U H := by
  have _ : NeZero (p ^ k) := ⟨pow_ne_zero k hp.ne_zero⟩
  have _ : Finite A := Finite.of_equiv (ZMod (p ^ k)) eA.toEquiv
  have _ : Finite B := Finite.of_equiv (ZMod (p ^ k)) eB.toEquiv
  have hcardA : Nat.card A = p ^ k := by rw [← Nat.card_congr eA.toEquiv, Nat.card_zmod]
  have hcardB : Nat.card B = p ^ k := by rw [← Nat.card_congr eB.toEquiv, Nat.card_zmod]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · refine ⟨A, by simp, hcardA, hAG, ?_⟩
    rw [isCompl_iff_disjoint_of_natCard_eq hBH (hcardA.trans hcardB.symm), disjoint_iff]
    have hsub : Subsingleton A := (Nat.card_eq_one_iff_unique.mp hcardA).1
    exact le_antisymm (fun x hx ↦ congrArg Subtype.val (hsub.elim ⟨x, hx.1⟩ 0)) bot_le
  · let mB : ZMod (p ^ k) := eB.symm (fstOfIsCompl hBH (eA 1 : E))
    let mA : ZMod (p ^ k) := eA.symm (fstOfIsCompl hAG (eB 1 : E))
    by_cases huB : IsUnit mB
    · exact ⟨A, by simp, hcardA, hAG, isCompl_of_isUnit_proj hBH eA eB huB⟩
    · by_cases huA : IsUnit mA
      · exact ⟨B, by simp, hcardB, isCompl_of_isUnit_proj hAG eB eA huA, hBH⟩
      · have hpA : p ∣ mA.val := by
          by_contra hnd
          exact huA (by simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hnd)
        have hpB : p ∣ mB.val := by
          by_contra hnd
          exact huB (by simpa using (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hnd)
        have hu1A : IsUnit (1 + mA) := by
          have hnd : ¬ p ∣ (1 + mA.val) := fun hd ↦
            hp.not_dvd_one (by simpa using Nat.dvd_sub hd hpA)
          simpa [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using
            (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hnd
        have hu1B : IsUnit (mB + 1) := by
          have hnd : ¬ p ∣ (mB.val + 1) := fun hd ↦
            hp.not_dvd_one (by simpa using Nat.dvd_sub hd hpB)
          simpa [Nat.cast_add, Nat.cast_one, ZMod.natCast_zmod_val] using
            (ZMod.isUnit_natCast_iff_not_dvd_pow hp hk).mpr hnd
        let u₀ : E := (eA 1 : E) + (eB 1 : E)
        let U : AddSubgroup E := diagSubgroup eA eB
        have hpk_u0 : ((p ^ k : ℕ) : ℤ) • u₀ = 0 := by
          rw [natCast_zsmul, smul_add]
          have h1 : (p ^ k) • (eA 1 : E) = 0 := by rw [← AddSubgroup.coe_nsmul, ← map_nsmul]; simp
          have h2 : (p ^ k) • (eB 1 : E) = 0 := by rw [← AddSubgroup.coe_nsmul, ← map_nsmul]; simp
          simp [h1, h2]
        let α : U →+ ZMod (p ^ k) :=
          eA.symm.toAddMonoidHom.comp ((fstOfIsCompl hAG).comp U.subtype)
        let β : U →+ ZMod (p ^ k) :=
          eB.symm.toAddMonoidHom.comp ((fstOfIsCompl hBH).comp U.subtype)
        have hαu0 : α ⟨u₀, AddSubgroup.mem_zmultiples u₀⟩ = 1 + mA := by
          simp [α, u₀, mA, fstOfIsCompl_coe_self]
        have hβu0 : β ⟨u₀, AddSubgroup.mem_zmultiples u₀⟩ = mB + 1 := by
          simp [β, u₀, mB, fstOfIsCompl_coe_self]
        have hinjα := injective_zmultiples_proj hpk_u0 α (hαu0.symm ▸ hu1A)
        have hinjβ := injective_zmultiples_proj hpk_u0 β (hβu0.symm ▸ hu1B)
        have hsurjα : Function.Surjective α := fun z ↦ by
          rcases hu1A with ⟨uA, huA_eq⟩
          refine ⟨(((z * (↑uA⁻¹ : ZMod (p ^ k))).val : ℤ)) •
            ⟨u₀, AddSubgroup.mem_zmultiples u₀⟩, ?_⟩
          rw [map_zsmul, hαu0, zsmul_eq_mul, ← huA_eq]; simp
        have _ : Finite U := Finite.of_injective α hinjα
        have hcardU : Nat.card U = p ^ k := by
          rw [Nat.card_congr (Equiv.ofBijective α ⟨hinjα, hsurjα⟩), Nat.card_zmod]
        have hdisjUG : Disjoint U G := disjoint_iff.mpr <| le_antisymm (by
          intro x hx
          change x = 0
          have hαx : α ⟨x, hx.1⟩ = α 0 :=
            ((map_eq_zero_iff _ eA.symm.injective).mpr
              ((mem_ker_fstOfIsCompl_iff hAG x).mpr hx.2)).trans (map_zero α).symm
          exact congrArg Subtype.val (hinjα hαx)) bot_le
        have hdisjUH : Disjoint U H := disjoint_iff.mpr <| le_antisymm (by
          intro x hx
          change x = 0
          have hβx : β ⟨x, hx.1⟩ = β 0 :=
            ((map_eq_zero_iff _ eB.symm.injective).mpr
              ((mem_ker_fstOfIsCompl_iff hBH x).mpr hx.2)).trans (map_zero β).symm
          exact congrArg Subtype.val (hinjβ hβx)) bot_le
        exact ⟨U, by simp [U], hcardU,
          (isCompl_iff_disjoint_of_natCard_eq hAG (hcardU.trans hcardA.symm)).mpr hdisjUG,
          (isCompl_iff_disjoint_of_natCard_eq hBH (hcardU.trans hcardB.symm)).mpr hdisjUH⟩

/-- Isomorphism $G \simeq_+ H$ induced by a common complement $U$ satisfying
$E = U \oplus G = U \oplus H$, projecting $G$ onto $H$ along $U$. -/
noncomputable def addEquivOfCommonComplement {E : Type*} [AddCommGroup E]
    {U G H : AddSubgroup E} (hUG : IsCompl U G) (hUH : IsCompl U H) : G ≃+ H where
  toFun g := sndOfIsCompl hUH g.1
  invFun h := sndOfIsCompl hUG h.1
  left_inv g := by
    let p := (prodEquivOfIsCompl hUH).symm g.1
    have hp : p.1.1 + p.2.1 = g.1 := (prodEquivOfIsCompl hUH).apply_symm_apply g.1
    have hdecomp : (-p.1).1 + g.1 = p.2.1 := by change -p.1.1 + g.1 = p.2.1; rw [← hp]; abel
    change sndOfIsCompl hUG p.2.1 = g
    rw [← hdecomp]; exact sndOfIsCompl_add_coe hUG (-p.1) g
  right_inv h := by
    let p := (prodEquivOfIsCompl hUG).symm h.1
    have hp : p.1.1 + p.2.1 = h.1 := (prodEquivOfIsCompl hUG).apply_symm_apply h.1
    have hdecomp : (-p.1).1 + h.1 = p.2.1 := by change -p.1.1 + h.1 = p.2.1; rw [← hp]; abel
    change sndOfIsCompl hUH p.2.1 = h
    rw [← hdecomp]; exact sndOfIsCompl_add_coe hUH (-p.1) h
  map_add' g₁ g₂ := map_add (sndOfIsCompl hUH) g₁.1 g₂.1

/-- Explicit decomposition characterization of `addEquivOfCommonComplement`: if $(g : E) = u + h$
with $u \in U$ and $h \in H$, then `addEquivOfCommonComplement hUG hUH g` equals $h$. -/
theorem coe_addEquivOfCommonComplement_eq {E : Type*} [AddCommGroup E]
    {U G H : AddSubgroup E} (hUG : IsCompl U G) (hUH : IsCompl U H) (g : G) {u h : E}
    (hu : u ∈ U) (hh : h ∈ H) (hgh : (g : E) = u + h) :
    (addEquivOfCommonComplement hUG hUH g : E) = h := by
  change (sndOfIsCompl hUH (g : E) : E) = h
  rw [hgh]; exact congrArg Subtype.val (sndOfIsCompl_add_coe hUH ⟨u, hu⟩ ⟨h, hh⟩)

private theorem isCompl_inl_inr (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] :
    IsCompl (AddMonoidHom.inl X Y).range (AddMonoidHom.inr X Y).range := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨le_antisymm ?_ bot_le, eq_top_iff.mpr fun p _ ↦
    AddSubgroup.mem_sup.mpr ⟨(p.1, 0), ⟨p.1, rfl⟩, (0, p.2), ⟨p.2, rfl⟩, by ext <;> simp⟩⟩
  rintro ⟨x, y⟩ ⟨⟨_, hx'⟩, ⟨_, hy'⟩⟩
  exact Prod.ext (by simpa using (congrArg Prod.fst hy').symm)
    (by simpa using (congrArg Prod.snd hx').symm)

private theorem isCompl_map_addEquiv {E₁ E₂ : Type*} [AddCommGroup E₁] [AddCommGroup E₂]
    (e : E₁ ≃+ E₂) {A G : AddSubgroup E₁} (hAG : IsCompl A G) :
    IsCompl (A.map e.toAddMonoidHom) (G.map e.toAddMonoidHom) := by
  rw [isCompl_iff, disjoint_iff, codisjoint_iff]
  refine ⟨le_antisymm ?_ bot_le, eq_top_iff.mpr fun y _ ↦ ?_⟩
  · rintro _ ⟨⟨a, ha, rfl⟩, ⟨g, hg, hge⟩⟩
    simp [AddSubgroup.mem_bot.mp (hAG.disjoint.le_bot ⟨ha, e.injective hge.symm ▸ hg⟩)]
  · have hx : e.symm y ∈ A ⊔ G := by rw [hAG.codisjoint.eq_top]; trivial
    rcases AddSubgroup.mem_sup.mp hx with ⟨a, ha, g, hg, hag⟩
    exact AddSubgroup.mem_sup.mpr ⟨e a, ⟨a, ha, rfl⟩, e g, ⟨g, hg, rfl⟩,
      by rw [← map_add, hag, e.apply_symm_apply]⟩

private noncomputable def prodInlEquiv (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] :
    X ≃+ (AddMonoidHom.inl X Y).range :=
  AddEquiv.ofBijective (AddMonoidHom.inl X Y).rangeRestrict
    ⟨fun _ _ h ↦ congrArg (Prod.fst ∘ Subtype.val) h, fun ⟨_, x, rfl⟩ ↦ ⟨x, rfl⟩⟩

private noncomputable def prodInrEquiv (X Y : Type*) [AddCommGroup X] [AddCommGroup Y] :
    Y ≃+ (AddMonoidHom.inr X Y).range :=
  AddEquiv.ofBijective (AddMonoidHom.inr X Y).rangeRestrict
    ⟨fun _ _ h ↦ congrArg (Prod.snd ∘ Subtype.val) h, fun ⟨_, y, rfl⟩ ↦ ⟨y, rfl⟩⟩

private noncomputable def piZeroProdEquiv (X : Fin 0 → Type*) [∀ i, AddCommGroup (X i)]
    (K : Type*) [AddCommGroup K] : K ≃+ (∀ i, X i) × K where
  toFun k := (0, k)
  invFun := Prod.snd
  left_inv _ := rfl
  right_inv p := Prod.ext (Subsingleton.elim _ p.1) rfl
  map_add' _ _ := Prod.ext (Subsingleton.elim _ _) rfl

private theorem cancel_single {X G H : Type*} [AddCommGroup X] [AddCommGroup G] [AddCommGroup H]
    (e : (X × G) ≃+ (X × H))
    (hstep : ∀ (A₀ B₀ G₀ H₀ : AddSubgroup (X × G)), IsCompl A₀ G₀ → IsCompl B₀ H₀ →
      (X ≃+ A₀) → (X ≃+ B₀) → Nonempty (G₀ ≃+ H₀)) : Nonempty (G ≃+ H) := by
  obtain ⟨e₀⟩ := hstep (AddMonoidHom.inl X G).range
    ((AddMonoidHom.inl X H).range.map e.symm.toAddMonoidHom)
    (AddMonoidHom.inr X G).range ((AddMonoidHom.inr X H).range.map e.symm.toAddMonoidHom)
    (isCompl_inl_inr X G) (isCompl_map_addEquiv e.symm (isCompl_inl_inr X H))
    (prodInlEquiv X G) ((prodInlEquiv X H).trans (e.symm.addSubgroupMap _))
  exact ⟨(prodInrEquiv X G).trans
    (e₀.trans ((prodInrEquiv X H).trans (e.symm.addSubgroupMap _)).symm)⟩

private theorem cancel_int {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (e : (ℤ × G) ≃+ (ℤ × H)) : Nonempty (G ≃+ H) :=
  cancel_single e fun A₀ _ _ _ hAG hBH eZA eZB ↦ by
    have hA_tf : ∀ x : A₀, IsOfFinAddOrder x → x = 0 := fun x hx ↦ eZA.symm.injective <| by
      rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_map eZA.symm.toAddMonoidHom hx)
        with ⟨n, hn, hns⟩
      simpa [hn.ne'] using hns
    obtain ⟨_, _, _, _, _, _, _, hGH⟩ := torsionFree_cyclic_inter_decomposition hAG hBH
      ⟨eZA.symm.trans eZB⟩ (isAddCyclic_of_surjective eZA.toAddMonoidHom eZA.surjective)
      (isAddCyclic_of_surjective eZB.toAddMonoidHom eZB.surjective) hA_tf
    exact hGH

private theorem cancel_zmod_prime_pow {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    {p k : ℕ} (hp : p.Prime) (e : (ZMod (p ^ k) × G) ≃+ (ZMod (p ^ k) × H)) :
    Nonempty (G ≃+ H) :=
  cancel_single e fun _ _ _ _ hAG hBH eA eB ↦ by
    obtain ⟨_, _, _, hUG, hUH⟩ := exists_common_complement_of_prime_pow_cyclic hAG hBH hp eA eB
    exact ⟨addEquivOfCommonComplement hUG hUH⟩

private theorem cancel_pi_of_step.{v, w} :
    ∀ {m : ℕ} (X : Fin m → Type) [∀ i, AddCommGroup (X i)],
    (∀ (i : Fin m) {K₁ : Type v} {K₂ : Type w} [AddCommGroup K₁] [AddCommGroup K₂],
      ((X i × K₁) ≃+ (X i × K₂)) → Nonempty (K₁ ≃+ K₂)) →
    ∀ {G : Type v} {H : Type w} [AddCommGroup G] [AddCommGroup H],
      Nonempty (((∀ i, X i) × G) ≃+ ((∀ i, X i) × H)) → Nonempty (G ≃+ H)
  | 0, X, _, _, G, H, _, _, ⟨eqv⟩ =>
    ⟨(piZeroProdEquiv X G).trans (eqv.trans (piZeroProdEquiv X H).symm)⟩
  | m + 1, X, _, hstep, G, H, _, _, ⟨eqv⟩ => by
    let sp : (∀ i : Fin (m + 1), X i) ≃+ X 0 × ∀ j : Fin m, X j.succ :=
      { toFun := fun f ↦ (f 0, fun j ↦ f j.succ), invFun := fun p ↦ Fin.cons p.1 p.2
        left_inv := Fin.cons_self_tail, right_inv := fun _ ↦ rfl, map_add' := fun _ _ ↦ rfl }
    let spG := (sp.prodCongr (AddEquiv.refl G)).trans AddEquiv.prodAssoc
    let spH := (sp.prodCongr (AddEquiv.refl H)).trans AddEquiv.prodAssoc
    exact cancel_pi_of_step (fun j ↦ X j.succ) (fun j _ _ _ _ e ↦ hstep j.succ e)
      (hstep 0 (spG.symm.trans (eqv.trans spH)))

/-- Classical Walker Cancellation Theorem: if $A$ is a finitely generated abelian group and
$A \times G \simeq_+ A \times H$, then $G \simeq_+ H$. -/
theorem walker_cancellation_theorem (A G H : Type*) [AddCommGroup A] [AddCommGroup G]
    [AddCommGroup H] [AddGroup.FG A] (hiso : Nonempty ((A × G) ≃+ (A × H))) :
    Nonempty (G ≃+ H) := by
  classical
  rcases hiso with ⟨eAGH⟩
  obtain ⟨n, ι, _, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := A)
  obtain ⟨eFin⟩ := Trunc.nonempty (Fintype.truncEquivFin ι)
  let T : Fin (Fintype.card ι) → Type := fun j ↦ ZMod (p (eFin.symm j) ^ e (eFin.symm j))
  let eFree : (Fin n →₀ ℤ) ≃+ (Fin n → ℤ) :=
    (Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv
  let eTors : (⨁ i : ι, ZMod (p i ^ e i)) ≃+ ∀ j, T j :=
    (DirectSum.equivCongrLeft eFin).trans (DirectSum.addEquivProd _)
  let eA' : A ≃+ (Fin n → ℤ) × ∀ j, T j := eA.trans (eFree.prodCongr eTors)
  have h1 : Nonempty (((Fin n → ℤ) × ((∀ j, T j) × G)) ≃+ ((Fin n → ℤ) × ((∀ j, T j) × H))) :=
    ⟨AddEquiv.prodAssoc.symm.trans (((eA'.symm.prodCongr (AddEquiv.refl G)).trans
      (eAGH.trans (eA'.prodCongr (AddEquiv.refl H)))).trans AddEquiv.prodAssoc)⟩
  have h2 := cancel_pi_of_step (fun _ : Fin n ↦ ℤ) (fun _ _ _ _ _ eqv ↦ cancel_int eqv) h1
  exact cancel_pi_of_step T (fun j _ _ _ _ eqv ↦ cancel_zmod_prime_pow (hp (eFin.symm j)) eqv) h2

/-! ### Matrix determinant criterion modulo torsion and internal direct-sum assembly -/

private def stdVec (r : ℕ) (j : Fin r) : Fin r → ℤ := fun k ↦ if k = j then 1 else 0

private theorem mem_closure_range_iff_exists_sum_zsmul {A : Type*} [AddCommGroup A] {m : ℕ}
    (f : Fin m → A) (x : A) :
    x ∈ AddSubgroup.closure (Set.range f) ↔ ∃ c : Fin m → ℤ, ∑ i, c i • f i = x := by
  let S : AddSubgroup A :=
    { carrier := {y | ∃ c : Fin m → ℤ, ∑ i, c i • f i = y}
      zero_mem' := ⟨0, by simp⟩
      add_mem' := by
        rintro _ _ ⟨c₁, rfl⟩ ⟨c₂, rfl⟩
        exact ⟨c₁ + c₂, by simp [Pi.add_apply, add_zsmul, Finset.sum_add_distrib]⟩
      neg_mem' := by
        rintro _ ⟨c, rfl⟩; exact ⟨-c, by simp [Pi.neg_apply, Finset.sum_neg_distrib]⟩ }
  have hle1 : AddSubgroup.closure (Set.range f) ≤ S := (AddSubgroup.closure_le S).mpr <| by
    intro _ hx; rcases hx with ⟨i, rfl⟩; exact ⟨stdVec m i, by simp [stdVec]⟩
  have hle2 : S ≤ AddSubgroup.closure (Set.range f) := by
    rintro _ ⟨c, rfl⟩
    exact AddSubgroup.sum_mem _ fun i _ ↦
      AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) (c i)
  exact SetLike.ext_iff.mp (le_antisymm hle1 hle2) x

private noncomputable def quotientTorsionEquiv {A : Type*} [AddCommGroup A] [AddGroup.FG A] :
    (A ⧸ AddCommGroup.torsion A) ≃ₗ[ℤ] (Fin (Module.finrank ℤ A) → ℤ) := by
  classical
  have hchoice :
      Nonempty ((A ⧸ AddCommGroup.torsion A) ≃ₗ[ℤ] (Fin (Module.finrank ℤ A) → ℤ)) := by
    obtain ⟨n, ι, _, p, hp, e, ⟨eA⟩⟩ := AddCommGroup.equiv_free_prod_directSum_zmod (G := A)
    have _ : ∀ i, NeZero (p i ^ e i) := fun i ↦ ⟨pow_ne_zero (e i) (hp i).ne_zero⟩
    let T := ⨁ i : ι, ZMod (p i ^ e i)
    have _ : Finite T := Finite.of_equiv _ (DirectSum.addEquivProd _).symm.toEquiv
    let eqv : A ≃+ (Fin n → ℤ) × T :=
      eA.trans ((Finsupp.linearEquivFunOnFinite ℤ ℤ (Fin n)).toAddEquiv.prodCongr
        (AddEquiv.refl T))
    let πFree : A →+ (Fin n → ℤ) := (AddMonoidHom.fst _ T).comp eqv.toAddMonoidHom
    have hker : πFree.ker = AddCommGroup.torsion A := by
      ext x; rw [AddMonoidHom.mem_ker, AddCommGroup.mem_torsion]
      refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
      · rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_of_finite (eqv x).2)
          with ⟨m, hm, hmt⟩
        have hx1 : m • (eqv x).1 = 0 := by
          have h0 : (eqv x).1 = 0 := hx
          rw [h0, smul_zero]
        simpa using isOfFinAddOrder_map eqv.symm.toAddMonoidHom
          (isOfFinAddOrder_iff_nsmul_eq_zero.mpr ⟨m, hm, Prod.ext hx1 hmt⟩)
      · rcases isOfFinAddOrder_iff_nsmul_eq_zero.mp (isOfFinAddOrder_map πFree hx)
          with ⟨m, hm, hmx⟩
        ext j; simpa [hm.ne'] using congrFun hmx j
    have hsurj : Function.Surjective πFree := (Prod.fst_surjective (β := T)).comp eqv.surjective
    let eQ : (A ⧸ AddCommGroup.torsion A) ≃+ (Fin n → ℤ) :=
      (QuotientAddGroup.congr (AddCommGroup.torsion A) πFree.ker (AddEquiv.refl A)
        (by simp [hker])).trans (QuotientAddGroup.quotientKerEquivOfSurjective πFree hsurj)
    have hkerLin :
        LinearMap.ker πFree.toIntLinearMap = (AddCommGroup.torsion A).toIntSubmodule :=
      Submodule.ext fun x ↦ SetLike.ext_iff.mp hker x
    have hn : n = Module.finrank ℤ A := by
      have h := (LinearMap.quotKerEquivOfSurjective πFree.toIntLinearMap hsurj).finrank_eq
      rw [hkerLin, finrank_quotient_torsion_eq, Module.finrank_fin_fun] at h
      exact h.symm
    exact ⟨eQ.toIntLinearEquiv.trans (LinearEquiv.piCongrLeft ℤ (fun _ ↦ ℤ) (finCongr hn))⟩
  exact hchoice.some

private noncomputable def quotientTorsionProj {A : Type*} [AddCommGroup A] [AddGroup.FG A] :
    A →ₗ[ℤ] (Fin (Module.finrank ℤ A) → ℤ) :=
  quotientTorsionEquiv.toLinearMap.comp
    (QuotientAddGroup.mk' (AddCommGroup.torsion A)).toIntLinearMap

private theorem quotientTorsionProj_surjective {A : Type*} [AddCommGroup A] [AddGroup.FG A] :
    Function.Surjective (quotientTorsionProj (A := A)) :=
  quotientTorsionEquiv.surjective.comp (QuotientAddGroup.mk'_surjective (AddCommGroup.torsion A))

private theorem quotientTorsionProj_eq_zero_iff {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    (x : A) : quotientTorsionProj x = 0 ↔ x ∈ AddCommGroup.torsion A :=
  (LinearEquiv.map_eq_zero_iff quotientTorsionEquiv).trans (QuotientAddGroup.eq_zero_iff x)

private theorem closure_union_eq_top_iff_surjective_quotient_coords {A : Type*} [AddCommGroup A]
    [AddGroup.FG A] {k : ℕ} {af : Fin k → A}
    (haf_gen : AddSubgroup.closure (Set.range af) = AddCommGroup.torsion A)
    (a : Fin (Module.finrank ℤ A) → A) :
    AddSubgroup.closure (Set.range af ∪ Set.range a) = ⊤ ↔
      ∀ v : Fin (Module.finrank ℤ A) → ℤ, ∃ c : Fin (Module.finrank ℤ A) → ℤ,
        ∑ i, c i • quotientTorsionProj (a i) = v := by
  rw [AddSubgroup.closure_union, haf_gen]
  constructor
  · intro htop v
    obtain ⟨x, rfl⟩ := quotientTorsionProj_surjective (A := A) v
    have hx : x ∈ AddCommGroup.torsion A ⊔ AddSubgroup.closure (Set.range a) := by
      rw [htop]; trivial
    rcases AddSubgroup.mem_sup.mp hx with ⟨t, ht, y, hy, rfl⟩
    rcases (mem_closure_range_iff_exists_sum_zsmul a y).mp hy with ⟨c, rfl⟩
    refine ⟨c, ?_⟩
    rw [map_add, (quotientTorsionProj_eq_zero_iff t).mpr ht, zero_add, map_sum]
    exact Finset.sum_congr rfl fun i _ ↦ (map_zsmul quotientTorsionProj (c i) (a i)).symm
  · intro hsurj
    refine eq_top_iff.mpr fun x _ ↦ ?_
    obtain ⟨c, hc⟩ := hsurj (quotientTorsionProj x)
    have ht : x - ∑ i, c i • a i ∈ AddCommGroup.torsion A := by
      rw [← quotientTorsionProj_eq_zero_iff, map_sub, map_sum, sub_eq_zero]
      exact hc.symm.trans (Finset.sum_congr rfl fun i _ ↦
        (map_zsmul quotientTorsionProj (c i) (a i)).symm)
    exact AddSubgroup.mem_sup.mpr ⟨x - ∑ i, c i • a i, ht, ∑ i, c i • a i,
      (mem_closure_range_iff_exists_sum_zsmul a _).mpr ⟨c, rfl⟩, by abel⟩

private theorem exists_left_inv_of_surjective_coords {r : ℕ} {f : Fin r → Fin r → ℤ}
    (hsurj : ∀ v : Fin r → ℤ, ∃ c : Fin r → ℤ, ∑ i, c i • f i = v) :
    ∃ C : Matrix (Fin r) (Fin r) ℤ, C * Matrix.of f = 1 := by
  refine ⟨Matrix.of fun m ↦ (hsurj (stdVec r m)).choose, ?_⟩
  ext m l
  have hm := congrFun (hsurj (stdVec r m)).choose_spec l
  rw [Finset.sum_apply] at hm
  simp only [Pi.smul_apply, smul_eq_mul, stdVec] at hm
  rw [Matrix.mul_apply, Matrix.one_apply]
  change (∑ j, (hsurj (stdVec r m)).choose j * f j l) = if m = l then 1 else 0
  rw [hm]
  simp only [@eq_comm _ l m]

/-- Matrix determinant criterion for non-generation modulo torsion: for a finitely generated
abelian group $A$ of rank $r$ with torsion generators $a^f_1, \dots, a^f_k \in A_f$ and tuple
$a_1, \dots, a_r \in A \setminus A_f$, the combined set fails to generate $A$ if and only if
$\vec{a} = M \vec{a}^f + N \vec{\tilde{a}}$ for some $\tilde{a}_1, \dots, \tilde{a}_r \in A
\setminus A_f$, $M \in \mathcal{M}_{r \times k}(\mathbb{Z})$, and
$N \in \mathcal{M}_{r \times r}(\mathbb{Z})$ with $\det(N) \neq \pm 1$. -/
theorem claim_2_5_1_not_generates_iff_det_ne_unit {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    {k : ℕ} (af : Fin k → A) (haf_mem : ∀ i, af i ∈ AddCommGroup.torsion A)
    (haf_gen : AddSubgroup.closure (Set.range af) = AddCommGroup.torsion A)
    (a : Fin (Module.finrank ℤ A) → A) (ha_not_mem : ∀ i, a i ∉ AddCommGroup.torsion A) :
    AddSubgroup.closure (Set.range af ∪ Set.range a) ≠ ⊤ ↔
      ∃ (aTilde : Fin (Module.finrank ℤ A) → A)
        (M : Matrix (Fin (Module.finrank ℤ A)) (Fin k) ℤ)
        (N : Matrix (Fin (Module.finrank ℤ A)) (Fin (Module.finrank ℤ A)) ℤ),
        (∀ j, aTilde j ∉ AddCommGroup.torsion A) ∧
        (∀ i, a i = ∑ s, M i s • af s + ∑ j, N i j • aTilde j) ∧
        (N.det ≠ 1 ∧ N.det ≠ -1) := by
  let r := Module.finrank ℤ A
  let φ : A →ₗ[ℤ] (Fin r → ℤ) := quotientTorsionProj
  have hφ_ne : ∀ i, φ (a i) ≠ 0 := fun i h0 ↦
    ha_not_mem i ((quotientTorsionProj_eq_zero_iff (a i)).mp h0)
  rw [ne_eq, closure_union_eq_top_iff_surjective_quotient_coords haf_gen a]
  constructor
  · intro hnot_surj
    let aTilde : Fin r → A := fun j ↦ (quotientTorsionProj_surjective (stdVec r j)).choose
    have hφ_tilde : ∀ j, φ (aTilde j) = stdVec r j :=
      fun j ↦ (quotientTorsionProj_surjective (stdVec r j)).choose_spec
    have htilde_not_mem : ∀ j, aTilde j ∉ AddCommGroup.torsion A := fun j hj ↦
      (one_ne_zero (α := ℤ)) <| by
        have h0 : stdVec r j = 0 := by
          rw [← hφ_tilde j, (quotientTorsionProj_eq_zero_iff _).mpr hj]
        simpa [stdVec] using congrFun h0 j
    let N : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i j ↦ φ (a i) j
    have hdiff_mem : ∀ i, a i - ∑ j, N i j • aTilde j ∈ AddSubgroup.closure (Set.range af) := by
      intro i
      rw [haf_gen, ← quotientTorsionProj_eq_zero_iff, map_sub, map_sum]
      ext m; simp [N, φ, hφ_tilde, stdVec, Finset.sum_apply]
    let M : Matrix (Fin r) (Fin k) ℤ :=
      fun i ↦ ((mem_closure_range_iff_exists_sum_zsmul af _).mp (hdiff_mem i)).choose
    have hM : ∀ i, ∑ s, M i s • af s = a i - ∑ j, N i j • aTilde j := fun i ↦
      ((mem_closure_range_iff_exists_sum_zsmul af _).mp (hdiff_mem i)).choose_spec
    refine ⟨aTilde, M, N, htilde_not_mem, fun i ↦ by rw [hM i]; abel, ?_⟩
    have hnot_unit : ¬ IsUnit N.det := fun hunit ↦ hnot_surj fun v ↦ by
      rcases (Matrix.isUnit_iff_isUnit_det (Nᵀ)).mpr (by simpa [Matrix.det_transpose] using hunit)
        with ⟨U, hU⟩
      let c : Fin r → ℤ := (↑U⁻¹ : Matrix _ _ ℤ).mulVec v
      refine ⟨c, funext fun j ↦ ?_⟩
      have hmul : ((Nᵀ) * (↑U⁻¹ : Matrix _ _ ℤ)).mulVec v = v := by
        rw [← hU, Units.mul_inv, Matrix.one_mulVec]
      have hj : ((Nᵀ).mulVec c) j = v j := by
        simpa [c, Matrix.mulVec_mulVec] using congrFun hmul j
      simpa [Finset.sum_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, Matrix.of_apply,
        N, φ, mul_comm] using hj
    rwa [Int.isUnit_iff, not_or] at hnot_unit
  · rintro ⟨aTilde, M, N, _, heq, hdet1, hdet_neg1⟩ hsurj
    let P : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun i m ↦ φ (a i) m
    let Q : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun j m ↦ φ (aTilde j) m
    have hPQ : P = N * Q := by
      ext i m
      have hφi : φ (a i) = ∑ s, M i s • φ (af s) + ∑ j, N i j • φ (aTilde j) := by
        simpa [map_add, map_sum, map_zsmul] using congrArg φ (heq i)
      have h0 : ∑ s, M i s • φ (af s) = 0 := Finset.sum_eq_zero fun s _ ↦ by
        rw [(quotientTorsionProj_eq_zero_iff (af s)).mpr (haf_mem s), smul_zero]
      rw [h0, zero_add] at hφi
      simpa [P, Q, Matrix.mul_apply, Finset.sum_apply] using congrFun hφi m
    obtain ⟨C, hCP⟩ := exists_left_inv_of_surjective_coords (f := fun i m ↦ φ (a i) m) hsurj
    have hdet_one : C.det * (N.det * Q.det) = 1 := by
      calc C.det * (N.det * Q.det) = (C * (N * Q)).det := by rw [Matrix.det_mul, Matrix.det_mul]
        _ = (C * P).det := by rw [hPQ]
        _ = 1 := by rw [hCP, Matrix.det_one]
    exact (Int.isUnit_iff.mp (isUnit_iff_exists_inv.mpr ⟨C.det * Q.det, by linarith⟩)).elim
      hdet1 hdet_neg1

private theorem coeAddMonoidHom_eq_sum_univ {M : Type*} [AddCommGroup M] {n : ℕ}
    (S : Fin n → AddSubgroup M) (x : ⨁ i, S i) :
    DirectSum.coeAddMonoidHom S x = ∑ i, (x i : M) := by
  conv_lhs => rw [← DirectSum.sum_univ_of x, map_sum]
  exact Finset.sum_congr rfl fun i _ ↦ DirectSum.coeAddMonoidHom_of S i (x i)

/-- If $a^f_1, \dots, a^f_k \in A_f$ form an internal direct-sum decomposition of the torsion
subgroup $A_f$ of a finitely generated abelian group $A$ and combining them with
$a_1, \dots, a_r$ ($r = \mathrm{finrank}_{\mathbb{Z}}(A)$) generates $A$, then every $a_j$ has
infinite additive order and the $(k + r)$-tuple `Fin.append af a` of cyclic subgroups forms an
internal direct sum of $A$. -/
theorem isInternal_of_generates_modulo_torsion {A : Type*} [AddCommGroup A] [AddGroup.FG A]
    {k : ℕ} (af : Fin k → A) (haf_mem : ∀ i, af i ∈ AddCommGroup.torsion A)
    (haf_int : DirectSum.IsInternal
      (fun i : Fin k ↦ (AddSubgroup.zmultiples (af i)).comap (AddCommGroup.torsion A).subtype))
    (a : Fin (Module.finrank ℤ A) → A)
    (hgen : AddSubgroup.closure (Set.range af ∪ Set.range a) = ⊤) :
    (∀ j, ¬ IsOfFinAddOrder (a j)) ∧
      DirectSum.IsInternal (fun idx : Fin (k + Module.finrank ℤ A) ↦
        AddSubgroup.zmultiples (Fin.append af a idx)) := by
  let r := Module.finrank ℤ A
  let Af := AddCommGroup.torsion A
  let SubAf : Fin k → AddSubgroup Af := fun i ↦ (AddSubgroup.zmultiples (af i)).comap Af.subtype
  have haf_gen : AddSubgroup.closure (Set.range af) = Af := by
    refine le_antisymm ((AddSubgroup.closure_le Af).mpr ?_) fun t ht ↦ ?_
    · intro _ h; rcases h with ⟨i, rfl⟩; exact haf_mem i
    · obtain ⟨y, hy⟩ := haf_int.surjective ⟨t, ht⟩
      have hval : (∑ i : Fin k, (y i : Af).1) = t := by
        have h1 := congrArg Af.subtype ((coeAddMonoidHom_eq_sum_univ SubAf y).symm.trans hy)
        rwa [map_sum] at h1
      rw [← hval]
      refine AddSubgroup.sum_mem _ fun i _ ↦ ?_
      rcases AddSubgroup.mem_zmultiples_iff.mp (y i).2 with ⟨m, hm⟩
      have hm' : m • af i = (y i : Af).1 := hm
      rw [← hm']
      exact AddSubgroup.zsmul_mem _ (AddSubgroup.subset_closure (Set.mem_range_self i)) m
  let φ : A →ₗ[ℤ] (Fin r → ℤ) := quotientTorsionProj
  have hsurj_coords := (closure_union_eq_top_iff_surjective_quotient_coords haf_gen a).mp hgen
  let P : Matrix (Fin r) (Fin r) ℤ := Matrix.of fun j m ↦ φ (a j) m
  obtain ⟨C, hCP⟩ := exists_left_inv_of_surjective_coords (f := fun j m ↦ φ (a j) m) hsurj_coords
  have hPC : P * C = 1 := mul_eq_one_comm.mp hCP
  have hlin_ind : ∀ d : Fin r → ℤ, ∑ j, d j • φ (a j) = 0 → d = 0 := fun d hd ↦ by
    have hvec : Matrix.vecMul d P = 0 := funext fun m ↦ by
      simpa [Matrix.vecMul, dotProduct, P, Finset.sum_apply] using congrFun hd m
    calc d = Matrix.vecMul d 1 := (Matrix.vecMul_one d).symm
      _ = Matrix.vecMul d (P * C) := by rw [hPC]
      _ = Matrix.vecMul (Matrix.vecMul d P) C := (Matrix.vecMul_vecMul d P C).symm
      _ = 0 := by rw [hvec, Matrix.zero_vecMul]
  have hinf_ord : ∀ j, ¬ IsOfFinAddOrder (a j) := fun j hfin ↦ (one_ne_zero (α := ℤ)) <| by
    have hφj : φ (a j) = 0 := (quotientTorsionProj_eq_zero_iff (a j)).mpr hfin
    have hd0 : stdVec r j = 0 := hlin_ind (stdVec r j) (by simp [stdVec, hφj])
    simpa [stdVec] using congrFun hd0 j
  let F : Fin (k + r) → AddSubgroup A := fun idx ↦ AddSubgroup.zmultiples (Fin.append af a idx)
  refine ⟨hinf_ord, ?_, ?_⟩
  · rw [injective_iff_map_eq_zero]
    intro x hx
    have hsum0 : ∑ idx : Fin (k + r), (x idx : A) = 0 :=
      (coeAddMonoidHom_eq_sum_univ F x).symm.trans hx
    rw [Fin.sum_univ_add] at hsum0
    have hmem_left :
        ∀ i : Fin k, (x (Fin.castAdd r i) : A) ∈ AddSubgroup.zmultiples (af i) := fun i ↦ by
      have hxi := (x (Fin.castAdd r i)).2
      change (x (Fin.castAdd r i) : A) ∈
        AddSubgroup.zmultiples (Fin.append af a (Fin.castAdd r i)) at hxi
      rw [Fin.append_left] at hxi
      exact hxi
    have hmem_z : ∀ j : Fin r, ∃ d : ℤ, d • a j = (x (Fin.natAdd k j) : A) := fun j ↦ by
      simpa [F, Fin.append_right] using AddSubgroup.mem_zmultiples_iff.mp (x (Fin.natAdd k j)).2
    let d : Fin r → ℤ := fun j ↦ (hmem_z j).choose
    have hd_eq : ∀ j, d j • a j = (x (Fin.natAdd k j) : A) := fun j ↦ (hmem_z j).choose_spec
    have hφ_sum0 : ∑ j, d j • φ (a j) = 0 := by
      have hφ0 := congrArg φ hsum0
      rw [map_add, map_zero, map_sum, map_sum] at hφ0
      have hleft0 : ∑ i : Fin k, φ (x (Fin.castAdd r i) : A) = 0 :=
        Finset.sum_eq_zero fun i _ ↦ (quotientTorsionProj_eq_zero_iff _).mpr <|
          (AddSubgroup.zmultiples_le.mpr (haf_mem i)) (hmem_left i)
      rw [hleft0, zero_add] at hφ0
      simpa [← hd_eq, map_zsmul] using hφ0
    have hd0 : d = 0 := hlin_ind d hφ_sum0
    have hx_right : ∀ j : Fin r, x (Fin.natAdd k j) = 0 := fun j ↦ Subtype.ext <| by
      have hdj : d j = 0 := congrFun hd0 j
      change (x (Fin.natAdd k j) : A) = 0
      rw [← hd_eq j, hdj, zero_smul]
    have hleft_sum0 : ∑ i : Fin k, (x (Fin.castAdd r i) : A) = 0 := by
      have hr0 : ∑ j : Fin r, (x (Fin.natAdd k j) : A) = 0 :=
        Finset.sum_eq_zero fun j _ ↦ by simp [hx_right j]
      simpa [hr0] using hsum0
    let y : ⨁ i : Fin k, SubAf i := DirectSum.mk (fun i ↦ SubAf i) Finset.univ fun i ↦
      ⟨⟨(x (Fin.castAdd r i.1) : A),
        (AddSubgroup.zmultiples_le.mpr (haf_mem i.1)) (hmem_left i.1)⟩,
        hmem_left i.1⟩
    have hyi_val (i : Fin k) : (y i : Af).1 = (x (Fin.castAdd r i) : A) := by
      dsimp [y]
      rw [DirectSum.mk_apply_of_mem (Finset.mem_univ i)]
    have hy0 : DirectSum.coeAddMonoidHom SubAf y = 0 := Subtype.ext <| by
      have h1 := congrArg Af.subtype (coeAddMonoidHom_eq_sum_univ SubAf y)
      rw [map_sum] at h1
      refine h1.trans ?_
      calc ∑ i : Fin k, (y i : Af).1 = ∑ i : Fin k, (x (Fin.castAdd r i) : A) :=
            Finset.sum_congr rfl fun i _ ↦ hyi_val i
        _ = 0 := hleft_sum0
    have hy_eq0 : y = 0 := haf_int.injective (hy0.trans (map_zero _).symm)
    apply DirectSum.ext
    intro idx
    refine Fin.addCases (fun i ↦ Subtype.ext ?_)
      (fun j ↦ by rw [DirectSum.zero_apply]; exact hx_right j) idx
    have hyi : y i = 0 := by rw [hy_eq0]; rfl
    have hval : (y i : Af).1 = 0 := congrArg (fun z : SubAf i ↦ z.1.1) hyi
    rw [hyi_val i] at hval
    rw [DirectSum.zero_apply, ZeroMemClass.coe_zero]
    exact hval
  · rw [← AddMonoidHom.range_eq_top]
    refine eq_top_iff.mpr (hgen ▸ (AddSubgroup.closure_le _).mpr ?_)
    intro z hz
    rcases hz with ⟨i, rfl⟩ | ⟨j, rfl⟩
    · refine ⟨DirectSum.of (fun idx ↦ AddSubgroup.zmultiples (Fin.append af a idx))
        (Fin.castAdd (Module.finrank ℤ A) i) ⟨af i, ?_⟩, ?_⟩
      · rw [Fin.append_left]; exact AddSubgroup.mem_zmultiples (af i)
      · exact DirectSum.coeAddMonoidHom_of _ _ _
    · refine ⟨DirectSum.of (fun idx ↦ AddSubgroup.zmultiples (Fin.append af a idx))
        (Fin.natAdd k j) ⟨a j, ?_⟩, ?_⟩
      · rw [Fin.append_right]; exact AddSubgroup.mem_zmultiples (a j)
      · exact DirectSum.coeAddMonoidHom_of _ _ _

end Papers.arxiv_2309_01844
