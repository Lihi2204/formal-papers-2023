module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jennifer Elder, Pamela E. Harris, Jan
   Kretschmann, J. Carlos Mart\'inez Mori, "Parking functions, Fubini rankings, and Boolean
   intervals in the weak order of $\mathfrak{S}_n$", arXiv:2306.14734 (v2),
   https://arxiv.org/abs/2306.14734v2 (DOI: https://doi.org/10.4310/JOC.241216213152). Original
   paper copyright (c) 2023-2024 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2306_14734.PermWeakOrder

import Mathlib.Tactic.FinCases

/-!
# Boolean Intervals in the Right Weak Order of the Symmetric Group

Formalizes Tenner's characterization of Boolean intervals in the right weak order of
`Equiv.Perm (Fin n)`, interval enumeration bijections, and concrete rank-0, rank-1, and rank-2
examples in $\mathfrak{S}_4$.
-/

public section

namespace Papers.arxiv_2306_14734

open TauCeti TauCeti.BraidGroup

/-! ### Tenner's characterization of Boolean intervals in the right weak order -/

section BooleanIntervals

/-- Left multiplication by `v` induces an order isomorphism between `[1, v⁻¹ * w]_R` and
`[v, w]_R` whenever `v ≤_R w`. -/
noncomputable def rightWeakIccLeftMulIso {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {v w : W} (hvw : cs.RightWeakLE v w) :
    Set.Icc (⊥ : cs.RightWeak) (CoxeterSystem.RightWeak.ofElem (v⁻¹ * w)) ≃o
      Set.Icc (CoxeterSystem.RightWeak.ofElem (cs := cs) v) (CoxeterSystem.RightWeak.ofElem w) := by
  have hmul : ∀ x ∈ Set.Icc (⊥ : cs.RightWeak) (CoxeterSystem.RightWeak.ofElem (v⁻¹ * w)),
      cs.length (v * x.elem) = cs.length v + cs.length x.elem ∧
        cs.RightWeakLE v (v * x.elem) ∧ cs.RightWeakLE (v * x.elem) w := by
    intro x hx
    have h1 := cs.rightWeakLE_iff.mp hvw
    have h2 := cs.rightWeakLE_iff.mp (show cs.RightWeakLE x.elem (v⁻¹ * w) from hx.2)
    have htri1 := cs.length_mul_le v x.elem
    have htri2 : cs.length w ≤ cs.length (v * x.elem) + cs.length ((v * x.elem)⁻¹ * w) := by
      simpa [mul_assoc] using cs.length_mul_le (v * x.elem) ((v * x.elem)⁻¹ * w)
    have hinv : (v * x.elem)⁻¹ * w = x.elem⁻¹ * (v⁻¹ * w) := by rw [mul_inv_rev, mul_assoc]
    rw [hinv] at htri2
    have hlen : cs.length (v * x.elem) = cs.length v + cs.length x.elem := by omega
    exact ⟨hlen, cs.rightWeakLE_iff.mpr (by rw [inv_mul_cancel_left, hlen]),
      cs.rightWeakLE_iff.mpr (by rw [hinv]; omega)⟩
  refine
    { toFun := fun x ↦ ⟨CoxeterSystem.RightWeak.ofElem (v * x.1.elem),
        (hmul x.1 x.2).2.1, (hmul x.1 x.2).2.2⟩
      invFun := fun y ↦ ⟨CoxeterSystem.RightWeak.ofElem (v⁻¹ * y.1.elem), by
        refine ⟨bot_le, ?_⟩
        change cs.RightWeakLE (v⁻¹ * y.1.elem) (v⁻¹ * w)
        have h1 := cs.rightWeakLE_iff.mp hvw
        have h2 := cs.rightWeakLE_iff.mp (show cs.RightWeakLE v y.1.elem from y.2.1)
        have h3 := cs.rightWeakLE_iff.mp (show cs.RightWeakLE y.1.elem w from y.2.2)
        have hinv : (v⁻¹ * y.1.elem)⁻¹ * (v⁻¹ * w) = y.1.elem⁻¹ * w := by
          rw [mul_inv_rev, inv_inv, mul_assoc, ← mul_assoc v, mul_inv_cancel, one_mul]
        rw [cs.rightWeakLE_iff, hinv]; omega⟩
      left_inv := fun x ↦ by ext; simp
      right_inv := fun y ↦ by ext; simp
      map_rel_iff' := fun {x₁ x₂} ↦ by
        change cs.RightWeakLE (v * x₁.1.elem) (v * x₂.1.elem) ↔ cs.RightWeakLE x₁.1.elem x₂.1.elem
        have h1 := (hmul x₁.1 x₁.2).1; have h2 := (hmul x₂.1 x₂.2).1
        have hinv : (v * x₁.1.elem)⁻¹ * (v * x₂.1.elem) = x₁.1.elem⁻¹ * x₂.1.elem := by
          rw [mul_inv_rev, mul_assoc, ← mul_assoc v⁻¹, inv_mul_cancel, one_mul]
        rw [cs.rightWeakLE_iff, cs.rightWeakLE_iff, h1, h2, hinv]; omega }

/-- Evaluation of `rightWeakIccLeftMulIso`. -/
@[simp]
theorem rightWeakIccLeftMulIso_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {v w : W} (hvw : cs.RightWeakLE v w)
    (x : Set.Icc (⊥ : cs.RightWeak) (CoxeterSystem.RightWeak.ofElem (v⁻¹ * w))) :
    ((rightWeakIccLeftMulIso cs hvw x : cs.RightWeak).elem) = v * x.1.elem := (rfl)

/-- Evaluation of `(rightWeakIccLeftMulIso cs hvw).symm`. -/
@[simp]
theorem rightWeakIccLeftMulIso_symm_apply {B W : Type*} [Group W] {M : CoxeterMatrix B}
    (cs : CoxeterSystem M W) {v w : W} (hvw : cs.RightWeakLE v w)
    (y : Set.Icc (CoxeterSystem.RightWeak.ofElem (cs := cs) v) (CoxeterSystem.RightWeak.ofElem w)) :
    (((rightWeakIccLeftMulIso cs hvw).symm y : cs.RightWeak).elem) = v⁻¹ * y.1.elem := (rfl)

private lemma erase_not_adj_strand {n : ℕ} {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I)
    {i : Fin (n - 1)} (hi : i ∈ I) :
    (∀ j ∈ I.erase i, strand i ≠ strand j ∧ strand i ≠ strandSucc j) ∧
      (∀ j ∈ I.erase i, strandSucc i ≠ strand j ∧ strandSucc i ≠ strandSucc j) := by
  have helper : ∀ j ∈ I.erase i, (i : ℕ) + 1 ≠ (j : ℕ) ∧ (j : ℕ) + 1 ≠ (i : ℕ) ∧ i ≠ j := by
    intro j hj
    obtain ⟨hji, hjI⟩ := Finset.mem_erase.mp hj
    obtain ⟨h1, h2⟩ := isNonconsecutive_iff.mp hI hi hjI hji.symm
    exact ⟨h1, h2, hji.symm⟩
  refine ⟨fun j hj ↦ ?_, fun j hj ↦ ?_⟩ <;>
    · obtain ⟨h1, h2, hij⟩ := helper j hj
      simp only [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
      first
      | exact ⟨fun heq ↦ hij (Fin.ext heq), h2.symm⟩
      | exact ⟨h1, fun heq ↦ hij (Fin.ext (Nat.succ.inj heq))⟩

private lemma rightWeakLE_simpleSetProd_of_forall_rightWeakLE {n : ℕ}
    {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I) {w : Equiv.Perm (Fin n)}
    (hw : ∀ i ∈ I, (permCoxeterSystem n).RightWeakLE (transposition i) w) :
    (permCoxeterSystem n).RightWeakLE (simpleSetProd I) w := by
  let cs := permCoxeterSystem n
  induction I using Finset.induction with
  | empty => simp
  | insert i I hi ih =>
    have hsub : IsNonconsecutive I := hI.subset (Finset.subset_insert i I)
    have hIw := cs.rightWeakLE_iff.mp (ih hsub fun j hj ↦ hw j (Finset.mem_insert_of_mem hj))
    have hiw : cs.IsLeftDescent w i := by
      rw [← cs.simple_rightWeakLE_iff_isLeftDescent, permCoxeterSystem_simple]
      exact hw i (Finset.mem_insert_self i I)
    have hfix := erase_not_adj_strand hI (Finset.mem_insert_self i I)
    rw [Finset.erase_insert hi] at hfix
    have hdesc : cs.IsLeftDescent ((simpleSetProd I)⁻¹ * w) i := by
      rw [isLeftDescent_permCoxeterSystem_iff, mul_inv_rev, inv_inv, Equiv.Perm.mul_apply,
        Equiv.Perm.mul_apply, simpleSetProd_apply_of_not_adj hfix.1,
        simpleSetProd_apply_of_not_adj hfix.2]
      exact isLeftDescent_permCoxeterSystem_iff.mp hiw
    have hdescLen := cs.isLeftDescent_iff.mp hdesc
    rw [permCoxeterSystem_simple] at hdescLen
    have hlen_ins : cs.length (simpleSetProd I * transposition i) = I.card + 1 := by
      rw [← simpleSetProd_insert_right_of_isNonconsecutive hi hI,
        length_simpleSetProd_of_isNonconsecutive hI, Finset.card_insert_of_notMem hi]
    rw [cs.rightWeakLE_iff, simpleSetProd_insert_right_of_isNonconsecutive hi hI, hlen_ins,
      mul_inv_rev, transposition_eq_swap, Equiv.swap_inv, ← transposition_eq_swap, mul_assoc]
    rw [length_simpleSetProd_of_isNonconsecutive hsub] at hIw
    omega

private lemma rightWeakLE_simpleSetProd_of_subset {n : ℕ}
    {I J : Finset (Fin (n - 1))} (hJI : J ⊆ I) (hI : IsNonconsecutive I) :
    (permCoxeterSystem n).RightWeakLE (simpleSetProd J) (simpleSetProd I) := by
  rw [(permCoxeterSystem n).rightWeakLE_iff_leftInversions_subset,
    leftInversions_simpleSetProd (hI.subset hJI), leftInversions_simpleSetProd hI]
  exact Set.image_mono (Finset.coe_subset.mpr hJI)

private lemma eq_simpleSetProd_leftDescentFilter_of_rightWeakLE {n : ℕ}
    {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I) {x : Equiv.Perm (Fin n)}
    (hx : (permCoxeterSystem n).RightWeakLE x (simpleSetProd I)) :
    x = simpleSetProd (by
      classical
      exact I.filter fun i ↦ (permCoxeterSystem n).IsLeftDescent x i) := by
  classical
  let cs := permCoxeterSystem n
  refine cs.leftInversions_injective ?_
  rw [leftInversions_simpleSetProd (hI.subset (Finset.filter_subset _ _))]
  ext t
  constructor
  · intro ht
    have htI := cs.rightWeakLE_iff_leftInversions_subset.mp hx ht
    rw [leftInversions_simpleSetProd hI] at htI
    obtain ⟨i, hi, rfl⟩ := htI
    refine ⟨i, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨hi, ?_⟩), rfl⟩
    rw [← cs.isLeftInversion_simple_iff_isLeftDescent, permCoxeterSystem_simple]
    exact cs.mem_leftInversions.mp ht
  · rintro ⟨i, hi, rfl⟩
    rw [cs.mem_leftInversions, ← permCoxeterSystem_simple,
      cs.isLeftInversion_simple_iff_isLeftDescent]
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp hi)).2

/-- For any nonconsecutive `I`, the lower interval `[1, simpleSetProd I]_R` is a Boolean poset of
rank `I.card`. -/
theorem isBooleanPosetOfRank_icc_simpleSetProd {n : ℕ} {I : Finset (Fin (n - 1))}
    (hI : IsNonconsecutive I) :
    IsBooleanPosetOfRank
      (Set.Icc (⊥ : (permCoxeterSystem n).RightWeak)
        (CoxeterSystem.RightWeak.ofElem (simpleSetProd I)))
      I.card := by
  classical
  rw [isBooleanPosetOfRank_def]
  let cs := permCoxeterSystem n
  let emb : Fin I.card ↪o Fin (n - 1) := I.orderEmbOfFin rfl
  have hsub_map : ∀ S : Finset (Fin I.card), S.map emb.toEmbedding ⊆ I := by
    intro S i hi
    obtain ⟨a, _, rfl⟩ := Finset.mem_map.mp hi
    exact (I.orderIsoOfFin rfl a).2
  refine ⟨{
    toFun := fun x ↦ Finset.univ.filter fun a : Fin I.card ↦ cs.IsLeftDescent x.1.elem (emb a)
    invFun := fun S ↦ ⟨CoxeterSystem.RightWeak.ofElem (simpleSetProd (S.map emb.toEmbedding)),
      bot_le, rightWeakLE_simpleSetProd_of_subset (hsub_map S) hI⟩
    left_inv := fun x ↦ by
      refine Subtype.ext (CoxeterSystem.RightWeak.ext ?_)
      have hmap :
          (Finset.univ.filter fun a : Fin I.card ↦ cs.IsLeftDescent x.1.elem (emb a)).map
              emb.toEmbedding =
            I.filter fun i ↦ cs.IsLeftDescent x.1.elem i := by
        ext i
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          RelEmbedding.coe_toEmbedding]
        refine ⟨fun ⟨a, ha, h⟩ ↦ h ▸ ⟨(I.orderIsoOfFin rfl a).2, ha⟩,
          fun ⟨hi, hd⟩ ↦ ⟨(I.orderIsoOfFin rfl).symm ⟨i, hi⟩, ?_, ?_⟩⟩
        · rw [← Finset.coe_orderIsoOfFin_apply]; simpa using hd
        · rw [← Finset.coe_orderIsoOfFin_apply]; simp
      simp only [hmap]
      exact (eq_simpleSetProd_leftDescentFilter_of_rightWeakLE hI x.2.2).symm
    right_inv := fun S ↦ by
      ext a
      dsimp only [cs]
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      rw [← (permCoxeterSystem n).isLeftInversion_simple_iff_isLeftDescent,
        ← (permCoxeterSystem n).mem_leftInversions, permCoxeterSystem_simple,
        leftInversions_simpleSetProd (hI.subset (hsub_map S))]
      refine ⟨fun ⟨i, hi, hti⟩ ↦ ?_, fun ha ↦ ⟨emb a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, rfl⟩⟩
      obtain ⟨b, hb, hba⟩ := Finset.mem_map.mp hi
      exact (emb.injective (hba.trans (transposition_injective hti))) ▸ hb
    map_rel_iff' := fun {x y} ↦ by
      change (Finset.univ.filter fun a : Fin I.card ↦ cs.IsLeftDescent x.1.elem (emb a)) ⊆
          (Finset.univ.filter fun a : Fin I.card ↦ cs.IsLeftDescent y.1.elem (emb a)) ↔
        cs.RightWeakLE x.1.elem y.1.elem
      rw [cs.rightWeakLE_iff_leftInversions_subset]
      conv_rhs =>
        rw [eq_simpleSetProd_leftDescentFilter_of_rightWeakLE hI x.2.2,
          eq_simpleSetProd_leftDescentFilter_of_rightWeakLE hI y.2.2]
      rw [leftInversions_simpleSetProd (hI.subset (Finset.filter_subset _ _)),
        leftInversions_simpleSetProd (hI.subset (Finset.filter_subset _ _)),
        Set.image_subset_image_iff transposition_injective]
      simp only [Finset.coe_subset, Finset.subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨fun h i ⟨hi, hd⟩ ↦ ⟨hi, ?_⟩, fun h a ha ↦ (h ⟨(I.orderIsoOfFin rfl a).2, ha⟩).2⟩
      have ha : cs.IsLeftDescent y.1.elem (emb ((I.orderIsoOfFin rfl).symm ⟨i, hi⟩)) :=
        h (by rw [← Finset.coe_orderIsoOfFin_apply]; simpa using hd)
      rw [← Finset.coe_orderIsoOfFin_apply] at ha
      simpa using ha }⟩

private lemma covBy_orderIso {α β : Type*} [Preorder α] [Preorder β] (e : α ≃o β) {a b : α} :
    CovBy (e a) (e b) ↔ CovBy a b :=
  ⟨fun h ↦ ⟨e.lt_iff_lt.mp h.lt, fun _ hac hcb ↦ h.2 (e.lt_iff_lt.mpr hac) (e.lt_iff_lt.mpr hcb)⟩,
   fun h ↦ ⟨e.lt_iff_lt.mpr h.lt, fun c hac hcb ↦ by
     rw [← e.apply_symm_apply c] at hac hcb
     exact h.2 (e.lt_iff_lt.mp hac) (e.lt_iff_lt.mp hcb)⟩⟩

private lemma orderIso_bot_eq_empty {P : Type*} [PartialOrder P] {k : ℕ}
    (e : P ≃o Finset (Fin k)) {b : P} (hb : ∀ x : P, b ≤ x) : e b = ∅ := by
  ext a
  simp only [Finset.notMem_empty, iff_false]
  intro ha
  exact (Finset.notMem_empty a) ((by simpa using e.monotone (hb (e.symm ∅)) : e b ≤ ∅) ha)

private lemma covBy_empty_finset_iff {k : ℕ} {S : Finset (Fin k)} :
    CovBy ∅ S ↔ ∃ a : Fin k, S = {a} := by
  constructor
  · intro hcov
    obtain ⟨a, ha⟩ := Finset.nonempty_iff_ne_empty.mpr hcov.lt.ne'
    have hlt : (∅ : Finset (Fin k)) < {a} := Finset.empty_ssubset.mpr (Finset.singleton_nonempty a)
    exact ⟨a,
      ((hcov.eq_or_eq hlt.le (Finset.singleton_subset_iff.mpr ha)).resolve_left hlt.ne').symm⟩
  · rintro ⟨a, rfl⟩
    refine ⟨Finset.empty_ssubset.mpr (Finset.singleton_nonempty a), fun T h0T hTa ↦ ?_⟩
    obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr h0T.ne'
    obtain rfl : b = a := Finset.mem_singleton.mp (hTa.le hb)
    exact absurd (Finset.singleton_subset_iff.mpr hb) hTa.not_ge

private lemma covBy_bot_icc_iff {n : ℕ} {u : Equiv.Perm (Fin n)}
    {x : Set.Icc (⊥ : (permCoxeterSystem n).RightWeak) (CoxeterSystem.RightWeak.ofElem u)} :
    CovBy (⟨⊥, le_rfl, (permCoxeterSystem n).one_rightWeakLE u⟩ :
        Set.Icc (⊥ : (permCoxeterSystem n).RightWeak) (CoxeterSystem.RightWeak.ofElem u)) x ↔
      ∃ i : Fin (n - 1), (permCoxeterSystem n).IsLeftDescent u i ∧
        x.1 = CoxeterSystem.RightWeak.ofElem (transposition i) := by
  let cs := permCoxeterSystem n
  have hbot1 : (⊥ : cs.RightWeak) = CoxeterSystem.RightWeak.ofElem 1 :=
    CoxeterSystem.RightWeak.ext CoxeterSystem.RightWeak.bot_elem
  constructor
  · intro hcov
    let y : cs.RightWeak := x.1
    have hcov' : CovBy (⊥ : cs.RightWeak) y :=
      ⟨hcov.lt, fun c hbot hc ↦ hcov.2 (c := ⟨c, hbot.le, hc.le.trans x.2.2⟩) hbot hc⟩
    rw [hbot1, ← CoxeterSystem.RightWeak.ofElem_elem y] at hcov'
    obtain ⟨i, hi, _⟩ := cs.covBy_rightWeak_iff.mp hcov'
    rw [one_mul, permCoxeterSystem_simple] at hi
    refine ⟨i, (cs.simple_rightWeakLE_iff_isLeftDescent).mp ?_, CoxeterSystem.RightWeak.ext hi⟩
    rw [permCoxeterSystem_simple, ← hi]
    exact x.2.2
  · rintro ⟨i, _, hxi⟩
    have hcov' : CovBy (⊥ : cs.RightWeak) x.1 := by
      rw [hxi, hbot1]
      exact cs.covBy_rightWeak_iff.mpr ⟨i, by rw [one_mul, permCoxeterSystem_simple],
        by rw [← permCoxeterSystem_simple, cs.length_one, cs.length_simple]⟩
    exact ⟨hcov'.lt, fun c hbot hc ↦ hcov'.2 hbot hc⟩

private lemma not_isConsecutive_contradiction {n k : ℕ} {u : Equiv.Perm (Fin n)}
    (e : Set.Icc (⊥ : (permCoxeterSystem n).RightWeak) (CoxeterSystem.RightWeak.ofElem u) ≃o
      Finset (Fin k))
    {i j : Fin (n - 1)} (hi : (permCoxeterSystem n).IsLeftDescent u i)
    (hj : (permCoxeterSystem n).IsLeftDescent u j)
    (hij : i ≠ j) (hadj : (i : ℕ) + 1 = j ∨ (j : ℕ) + 1 = i) : False := by
  let cs := permCoxeterSystem n
  let P := Set.Icc (⊥ : cs.RightWeak) (CoxeterSystem.RightWeak.ofElem u)
  let botP : P := ⟨⊥, le_rfl, cs.one_rightWeakLE u⟩
  let xi : P := ⟨CoxeterSystem.RightWeak.ofElem (transposition i), bot_le,
    by rw [← permCoxeterSystem_simple]; exact cs.simple_rightWeakLE_iff_isLeftDescent.mpr hi⟩
  let xj : P := ⟨CoxeterSystem.RightWeak.ofElem (transposition j), bot_le,
    by rw [← permCoxeterSystem_simple]; exact cs.simple_rightWeakLE_iff_isLeftDescent.mpr hj⟩
  have hbot_eq : e botP = ∅ := orderIso_bot_eq_empty e fun _ ↦ Subtype.mk_le_mk.mpr bot_le
  have he_card_one : ∀ {x : P}, CovBy botP x → (e x).card = 1 := fun hcov ↦ by
    obtain ⟨a, ha⟩ := covBy_empty_finset_iff.mp (hbot_eq ▸ (covBy_orderIso e).mpr hcov)
    rw [ha, Finset.card_singleton]
  obtain ⟨a, ha⟩ := Finset.card_eq_one.mp
    (he_card_one (show CovBy botP xi from covBy_bot_icc_iff.mpr ⟨i, hi, rfl⟩))
  obtain ⟨b, hb⟩ := Finset.card_eq_one.mp
    (he_card_one (show CovBy botP xj from covBy_bot_icc_iff.mpr ⟨j, hj, rfl⟩))
  let z : P := e.symm {a, b}
  have hiz : cs.RightWeakLE (cs.simple i) z.1.elem := by
    have hxi_z : xi ≤ z := by rw [← e.le_iff_le]; simp [z, ha]
    change cs.RightWeakLE (transposition i) z.1.elem at hxi_z; rwa [permCoxeterSystem_simple]
  have hjz : cs.RightWeakLE (cs.simple j) z.1.elem := by
    have hxj_z : xj ≤ z := by rw [← e.le_iff_le]; simp [z, hb]
    change cs.RightWeakLE (transposition j) z.1.elem at hxj_z; rwa [permCoxeterSystem_simple]
  have hM : CoxeterMatrix.A (n - 1) i j = 3 := coxeterMatrixA_eq_three hadj
  have hdw : cs.wordProd (CoxeterSystem.alternatingWord i j (CoxeterMatrix.A (n - 1) i j)) =
      cs.wordProd [j, i, j] := by rw [hM]; rfl
  have hd_le : cs.RightWeakLE (cs.wordProd [j, i, j]) z.1.elem :=
    hdw ▸ cs.wordProd_alternatingWord_rightWeakLE hij hiz hjz
  have hd_len : cs.length (cs.wordProd [j, i, j]) = 3 := by
    have hlen := cs.length_wordProd_alternatingWord_of_simple_rightWeakLE_pair hij hiz hjz
    rwa [hM] at hlen
  have hred2 : cs.IsReduced [j, i] := by
    simpa using (show cs.IsReduced [j, i, j] from hd_len).take 2
  have hlen2 : cs.length (cs.simple j * cs.simple i) = 2 := by
    simpa [cs.wordProd_cons] using hred2.eq
  have h12 : cs.RightWeakLE (cs.simple j) (cs.simple j * cs.simple i) := by
    rw [cs.rightWeakLE_iff, cs.inv_simple, ← mul_assoc, cs.simple_mul_simple_self, one_mul,
      cs.length_simple, cs.length_simple, hlen2]
  have h23 : cs.RightWeakLE (cs.simple j * cs.simple i) (cs.wordProd [j, i, j]) := by
    have hprod : (cs.simple j * cs.simple i)⁻¹ * cs.wordProd [j, i, j] = cs.simple j := by
      simp only [mul_inv_rev, cs.inv_simple, cs.wordProd_cons, cs.wordProd_nil, mul_one,
        ← mul_assoc, cs.simple_mul_simple_cancel_right, cs.simple_mul_simple_self, one_mul]
    rw [cs.rightWeakLE_iff, hprod, hlen2, cs.length_simple, hd_len]
  let p1 : P := ⟨CoxeterSystem.RightWeak.ofElem (cs.simple j), bot_le, hjz.trans z.2.2⟩
  let p2 : P := ⟨CoxeterSystem.RightWeak.ofElem (cs.simple j * cs.simple i), bot_le,
    (h23.trans hd_le).trans z.2.2⟩
  let p3 : P := ⟨CoxeterSystem.RightWeak.ofElem (cs.wordProd [j, i, j]), bot_le, hd_le.trans z.2.2⟩
  have h01 : botP < p1 := Subtype.mk_lt_mk.mpr
    (CoxeterSystem.RightWeak.lt_iff.mpr ⟨cs.one_rightWeakLE _, (cs.simple_ne_one j).symm⟩)
  have h12' : p1 < p2 := Subtype.mk_lt_mk.mpr (CoxeterSystem.RightWeak.lt_iff.mpr
    ⟨h12, fun h ↦ by have hl := congrArg cs.length h; simp [hlen2] at hl⟩)
  have h23' : p2 < p3 := Subtype.mk_lt_mk.mpr (CoxeterSystem.RightWeak.lt_iff.mpr
    ⟨h23, fun h ↦ by have hl := congrArg cs.length h; simp [hlen2, hd_len] at hl⟩)
  have hc1 := Finset.card_lt_card (e.strictMono h01)
  have hc2 := Finset.card_lt_card (e.strictMono h12')
  have hc3 := Finset.card_lt_card (e.strictMono h23')
  have hc4 := Finset.card_le_card (e.monotone (show p3 ≤ z from hd_le))
  have hcz : (e z).card ≤ 2 := by simp only [z, OrderIso.apply_symm_apply]; exact Finset.card_le_two
  omega

/-- **Tenner's characterization (ranked form)**: `[v, w]_R` is a Boolean interval of rank `k` in
the right weak order on `Equiv.Perm (Fin n)` iff `w = v * simpleSetProd I` for some
nonconsecutive `I ⊆ ascentSet v` of cardinality `k`. -/
theorem isWeakBooleanIntervalOfRank_iff {n k : ℕ} {v w : Equiv.Perm (Fin n)} :
    IsWeakBooleanIntervalOfRank k v w ↔
      ∃ I : Finset (Fin (n - 1)),
        I ⊆ ascentSet v ∧ IsNonconsecutive I ∧ I.card = k ∧ w = v * simpleSetProd I := by
  let cs := permCoxeterSystem n
  rw [isWeakBooleanIntervalOfRank_def]
  constructor
  · rintro ⟨hvw, hrank⟩
    rw [isBooleanPosetOfRank_def] at hrank
    rcases hrank with ⟨e0⟩
    let u := v⁻¹ * w
    let P := Set.Icc (⊥ : cs.RightWeak) (CoxeterSystem.RightWeak.ofElem u)
    let e : P ≃o Finset (Fin k) := (rightWeakIccLeftMulIso cs hvw).trans e0
    let I : Finset (Fin (n - 1)) :=
      Finset.univ.filter fun i ↦ u⁻¹ (strandSucc i) < u⁻¹ (strand i)
    have hmem_I : ∀ {i}, i ∈ I ↔ cs.IsLeftDescent u i := fun {i} ↦ by
      simp [I, isLeftDescent_permCoxeterSystem_iff, cs]
    have hbot_eq : e ⟨⊥, le_rfl, cs.one_rightWeakLE u⟩ = ∅ :=
      orderIso_bot_eq_empty e fun _ ↦ Subtype.mk_le_mk.mpr bot_le
    have hcov_sing : ∀ a : Fin k, ∃ i ∈ I,
        (e.symm {a}).1 = CoxeterSystem.RightWeak.ofElem (transposition i) := fun a ↦ by
      have hcovP : CovBy ⟨⊥, le_rfl, cs.one_rightWeakLE u⟩ (e.symm {a}) := by
        rw [← (e.symm_apply_eq.mpr hbot_eq.symm)]
        exact (covBy_orderIso e.symm).mpr (covBy_empty_finset_iff.mpr ⟨a, rfl⟩)
      obtain ⟨i, hi, hxi⟩ := covBy_bot_icc_iff.mp hcovP
      exact ⟨i, hmem_I.mpr hi, hxi⟩
    have hcardI : I.card = k := by
      let xi (i : {i : Fin (n - 1) // i ∈ I}) : P :=
        ⟨CoxeterSystem.RightWeak.ofElem (transposition i.1), bot_le, by
          rw [← permCoxeterSystem_simple]
          exact cs.simple_rightWeakLE_iff_isLeftDescent.mpr (hmem_I.mp i.2)⟩
      have hcov (i : {i : Fin (n - 1) // i ∈ I}) : CovBy (∅ : Finset (Fin k)) (e (xi i)) :=
        hbot_eq ▸ (covBy_orderIso e).mpr (covBy_bot_icc_iff.mpr ⟨i.1, hmem_I.mp i.2, rfl⟩)
      let f : {i : Fin (n - 1) // i ∈ I} → Fin k := fun i ↦
        Classical.choose (covBy_empty_finset_iff.mp (hcov i))
      have hf_spec : ∀ i, e (xi i) = {f i} := fun i ↦
        Classical.choose_spec (covBy_empty_finset_iff.mp (hcov i))
      rw [← Fintype.card_coe I, Fintype.card_of_bijective (f := f) ⟨?_, ?_⟩, Fintype.card_fin]
      · intro i j hij
        have hxy : xi i = xi j := e.injective (by rw [hf_spec i, hf_spec j, hij])
        exact Subtype.ext (transposition_injective (congrArg (fun x : P ↦ x.1.elem) hxy))
      · intro a
        obtain ⟨i, hiI, hxi⟩ := hcov_sing a
        refine ⟨⟨i, hiI⟩, Finset.singleton_injective ?_⟩
        rw [← hf_spec ⟨i, hiI⟩, show xi ⟨i, hiI⟩ = e.symm {a} from Subtype.ext hxi.symm,
          OrderIso.apply_symm_apply]
    have hnc : IsNonconsecutive I := by
      rw [isNonconsecutive_iff]
      intro i j hi hj hij
      by_contra hcon
      exact not_isConsecutive_contradiction e (hmem_I.mp hi) (hmem_I.mp hj) hij (by tauto)
    have hle_u : cs.RightWeakLE (simpleSetProd I) u :=
      rightWeakLE_simpleSetProd_of_forall_rightWeakLE hnc fun i hi ↦ by
        rw [← permCoxeterSystem_simple, cs.simple_rightWeakLE_iff_isLeftDescent]
        exact hmem_I.mp hi
    have hu_eq : u = simpleSetProd I := by
      let pI : P := ⟨CoxeterSystem.RightWeak.ofElem (simpleSetProd I), bot_le, hle_u⟩
      let topP : P := ⟨CoxeterSystem.RightWeak.ofElem u, bot_le, cs.rightWeakLE_refl u⟩
      have he_pI : e pI = Finset.univ := by
        rw [Finset.eq_univ_iff_forall]
        intro a
        obtain ⟨i, hiI, hxi⟩ := hcov_sing a
        have hle_pI : e.symm {a} ≤ pI := by
          change cs.RightWeakLE (e.symm {a}).1.elem (simpleSetProd I)
          rw [congrArg CoxeterSystem.RightWeak.elem hxi, CoxeterSystem.RightWeak.elem_ofElem,
            ← simpleSetProd_singleton]
          exact rightWeakLE_simpleSetProd_of_subset (Finset.singleton_subset_iff.mpr hiI) hnc
        simpa using e.monotone hle_pI
      have he_top : e topP = Finset.univ := Finset.eq_univ_iff_forall.mpr fun a ↦
        e.monotone (Subtype.mk_le_mk.mpr hle_u) (he_pI ▸ Finset.mem_univ a)
      exact (congrArg (fun x : P ↦ x.1.elem) (e.injective (he_pI.trans he_top.symm))).symm
    have hw_eq : w = v * simpleSetProd I := by rw [← hu_eq]; simp [u]
    have hsubV : I ⊆ ascentSet v := fun i hi ↦ by
      have hsi_u : cs.RightWeakLE (transposition i) (simpleSetProd I) := by
        rw [← simpleSetProd_singleton]
        exact rightWeakLE_simpleSetProd_of_subset (Finset.singleton_subset_iff.mpr hi) hnc
      let siP : P := ⟨CoxeterSystem.RightWeak.ofElem (transposition i), bot_le, hu_eq ▸ hsi_u⟩
      have himg : cs.RightWeakLE v (v * transposition i) := by
        have hle := (rightWeakIccLeftMulIso cs hvw siP).2.1
        rw [CoxeterSystem.RightWeak.le_iff, rightWeakIccLeftMulIso_apply,
          CoxeterSystem.RightWeak.elem_ofElem] at hle
        exact hle
      rw [cs.rightWeakLE_iff, inv_mul_cancel_left, ← permCoxeterSystem_simple,
        cs.length_simple, permCoxeterSystem_simple] at himg
      rw [mem_ascentSet_iff_not_isRightDescent, cs.not_isRightDescent_iff,
        permCoxeterSystem_simple]
      exact himg.symm
    exact ⟨I, hsubV, hnc, hcardI, hw_eq⟩
  · rintro ⟨I, hsub, hnc, rfl, rfl⟩
    have hvw : cs.RightWeakLE v (v * simpleSetProd I) := by
      rw [cs.rightWeakLE_iff, inv_mul_cancel_left, length_simpleSetProd_of_isNonconsecutive hnc,
        length_mul_simpleSetProd_of_subset_ascentSet hsub hnc]
    refine ⟨hvw, ?_⟩
    rw [← isBooleanPosetOfRank_iff_of_orderIso (rightWeakIccLeftMulIso cs hvw), inv_mul_cancel_left]
    exact isBooleanPosetOfRank_icc_simpleSetProd hnc

/-- **Tenner's characterization (unranked form)**: `[v, w]_R` is a Boolean interval in the right
weak order on `Equiv.Perm (Fin n)` iff `w = v * simpleSetProd I` for some nonconsecutive
`I ⊆ ascentSet v`. -/
theorem isWeakBooleanInterval_iff {n : ℕ} {v w : Equiv.Perm (Fin n)} :
    IsWeakBooleanInterval v w ↔
      ∃ I : Finset (Fin (n - 1)),
        I ⊆ ascentSet v ∧ IsNonconsecutive I ∧ w = v * simpleSetProd I := by
  rw [isWeakBooleanInterval_def]
  constructor
  · rintro ⟨hvw, hbool⟩
    rw [isBooleanPoset_iff_exists_rank] at hbool
    obtain ⟨k, hk⟩ := hbool
    obtain ⟨I, hsub, hnc, _, hw⟩ :=
      isWeakBooleanIntervalOfRank_iff.mp ((isWeakBooleanIntervalOfRank_def k v w).mpr ⟨hvw, hk⟩)
    exact ⟨I, hsub, hnc, hw⟩
  · rintro ⟨I, hsub, hnc, hw⟩
    obtain ⟨hvw, hrank⟩ := (isWeakBooleanIntervalOfRank_def I.card v w).mp
      (isWeakBooleanIntervalOfRank_iff.mpr ⟨I, hsub, hnc, rfl, hw⟩)
    exact ⟨hvw, hrank.isBooleanPoset⟩

/-- Assuming `v ≤_R w`, `[v, w]_R` is a Boolean poset iff `v⁻¹ * w = simpleSetProd I` for some
nonconsecutive `I : Finset (Fin (n - 1))`. -/
theorem isBooleanPoset_rightWeakIcc_iff_of_le {n : ℕ} {v w : Equiv.Perm (Fin n)}
    (hvw : (permCoxeterSystem n).RightWeakLE v w) :
    IsBooleanPoset (Set.Icc
      (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) v)
      (CoxeterSystem.RightWeak.ofElem w)) ↔
      ∃ I : Finset (Fin (n - 1)), IsNonconsecutive I ∧ v⁻¹ * w = simpleSetProd I := by
  constructor
  · intro hbool
    obtain ⟨I, _, hnc, hw⟩ :=
      isWeakBooleanInterval_iff.mp ((isWeakBooleanInterval_def v w).mpr ⟨hvw, hbool⟩)
    exact ⟨I, hnc, by simp [hw]⟩
  · rintro ⟨I, hnc, hinv⟩
    have hbool : IsBooleanPoset
        (Set.Icc (⊥ : (permCoxeterSystem n).RightWeak)
          (CoxeterSystem.RightWeak.ofElem (v⁻¹ * w))) := by
      rw [hinv]
      exact (isBooleanPosetOfRank_icc_simpleSetProd hnc).isBooleanPoset
    exact (isBooleanPoset_iff_of_orderIso (rightWeakIccLeftMulIso (permCoxeterSystem n) hvw)).mp
      hbool

/-- Computable decidability of `IsWeakBooleanInterval`. -/
instance instDecidableIsWeakBooleanInterval {n : ℕ} (v w : Equiv.Perm (Fin n)) :
    Decidable (IsWeakBooleanInterval v w) :=
  decidable_of_iff
    (∃ I ∈ (ascentSet v).powerset, IsNonconsecutive I ∧ w = v * simpleSetProd I)
    (by simp [isWeakBooleanInterval_iff])

/-- Computable decidability of `IsWeakBooleanIntervalOfRank`. -/
instance instDecidableIsWeakBooleanIntervalOfRank {n : ℕ} (k : ℕ) (v w : Equiv.Perm (Fin n)) :
    Decidable (IsWeakBooleanIntervalOfRank k v w) :=
  decidable_of_iff
    (∃ I ∈ (ascentSet v).powerset, IsNonconsecutive I ∧ I.card = k ∧ w = v * simpleSetProd I)
    (by simp [isWeakBooleanIntervalOfRank_iff])

/-- The finset of all Boolean intervals `(v, w)` in the right weak order on `Equiv.Perm (Fin n)`. -/
def weakBooleanIntervals (n : ℕ) : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦ IsWeakBooleanInterval p.1 p.2

/-- The finset of all Boolean intervals `(v, w)` of rank `k` in the right weak order on
`Equiv.Perm (Fin n)`. -/
def weakBooleanIntervalsOfRank (n k : ℕ) : Finset (Equiv.Perm (Fin n) × Equiv.Perm (Fin n)) :=
  Finset.univ.filter fun p ↦ IsWeakBooleanIntervalOfRank k p.1 p.2

/-- The finset of upper endpoints `w` such that `[π, w]_R` is a Boolean interval in the right
weak order on `Equiv.Perm (Fin n)`. -/
def weakBooleanIntervalsFrom {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Equiv.Perm (Fin n)) :=
  Finset.univ.filter (IsWeakBooleanInterval π)

/-- Definitional unfolding of `weakBooleanIntervals`. -/
theorem weakBooleanIntervals_def (n : ℕ) :
    weakBooleanIntervals n = Finset.univ.filter fun p ↦ IsWeakBooleanInterval p.1 p.2 := (rfl)

/-- Definitional unfolding of `weakBooleanIntervalsOfRank`. -/
theorem weakBooleanIntervalsOfRank_def (n k : ℕ) :
    weakBooleanIntervalsOfRank n k =
      Finset.univ.filter fun p ↦ IsWeakBooleanIntervalOfRank k p.1 p.2 := (rfl)

/-- Definitional unfolding of `weakBooleanIntervalsFrom`. -/
theorem weakBooleanIntervalsFrom_def {n : ℕ} (π : Equiv.Perm (Fin n)) :
    weakBooleanIntervalsFrom π = Finset.univ.filter (IsWeakBooleanInterval π) := (rfl)

/-- Membership characterization for `weakBooleanIntervals n`. -/
@[simp, grind =]
theorem mem_weakBooleanIntervals {n : ℕ} {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)} :
    p ∈ weakBooleanIntervals n ↔ IsWeakBooleanInterval p.1 p.2 := by
  simp [weakBooleanIntervals_def]

/-- Membership characterization for `weakBooleanIntervalsOfRank n k`. -/
@[simp, grind =]
theorem mem_weakBooleanIntervalsOfRank {n k : ℕ}
    {p : Equiv.Perm (Fin n) × Equiv.Perm (Fin n)} :
    p ∈ weakBooleanIntervalsOfRank n k ↔ IsWeakBooleanIntervalOfRank k p.1 p.2 := by
  simp [weakBooleanIntervalsOfRank_def]

/-- Membership characterization for `weakBooleanIntervalsFrom π`. -/
@[simp, grind =]
theorem mem_weakBooleanIntervalsFrom {n : ℕ} {π w : Equiv.Perm (Fin n)} :
    w ∈ weakBooleanIntervalsFrom π ↔ IsWeakBooleanInterval π w := by
  simp [weakBooleanIntervalsFrom_def]

private lemma filter_leftDescent_inv_mul_simpleSetProd {n : ℕ} (π : Equiv.Perm (Fin n))
    {I : Finset (Fin (n - 1))} (hI : IsNonconsecutive I) :
    (Finset.univ.filter fun i : Fin (n - 1) ↦
      (π⁻¹ * (π * simpleSetProd I))⁻¹ (strandSucc i) <
        (π⁻¹ * (π * simpleSetProd I))⁻¹ (strand i)) = I := by
  ext i
  simp only [inv_mul_cancel_left, Finset.mem_filter, Finset.mem_univ, true_and,
    ← isLeftDescent_permCoxeterSystem_iff,
    ← (permCoxeterSystem n).isLeftInversion_simple_iff_isLeftDescent,
    permCoxeterSystem_simple, ← (permCoxeterSystem n).mem_leftInversions,
    leftInversions_simpleSetProd hI, Set.mem_image, Finset.mem_coe]
  exact ⟨fun ⟨j, hj, hji⟩ ↦ (transposition_injective hji) ▸ hj, fun hi ↦ ⟨i, hi, rfl⟩⟩

/-- Explicit bijection between `weakBooleanIntervalsFrom π` and nonconsecutive subsets of
`ascentSet π`. -/
def weakBooleanIntervalsFromEquivNonconsecutive {n : ℕ} (π : Equiv.Perm (Fin n)) :
    (weakBooleanIntervalsFrom π) ≃
      {I : Finset (Fin (n - 1)) // I ⊆ ascentSet π ∧ IsNonconsecutive I} where
  toFun w :=
    ⟨Finset.univ.filter fun i : Fin (n - 1) ↦
      (π⁻¹ * w.1)⁻¹ (strandSucc i) < (π⁻¹ * w.1)⁻¹ (strand i), by
      obtain ⟨I, hsub, hnc, hw⟩ :=
        isWeakBooleanInterval_iff.mp (mem_weakBooleanIntervalsFrom.mp w.2)
      rw [hw, filter_leftDescent_inv_mul_simpleSetProd π hnc]
      exact ⟨hsub, hnc⟩⟩
  invFun I := ⟨π * simpleSetProd I.1,
    mem_weakBooleanIntervalsFrom.mpr (isWeakBooleanInterval_iff.mpr ⟨I.1, I.2.1, I.2.2, rfl⟩)⟩
  left_inv w := by
    obtain ⟨I, _, hnc, hw⟩ := isWeakBooleanInterval_iff.mp (mem_weakBooleanIntervalsFrom.mp w.2)
    ext x
    dsimp only
    rw [hw, filter_leftDescent_inv_mul_simpleSetProd π hnc]
  right_inv I := Subtype.ext (filter_leftDescent_inv_mul_simpleSetProd π I.2.2)

/-- Evaluation of `weakBooleanIntervalsFromEquivNonconsecutive.symm`. -/
@[simp]
theorem weakBooleanIntervalsFromEquivNonconsecutive_symm_apply {n : ℕ} (π : Equiv.Perm (Fin n))
    (I : {I : Finset (Fin (n - 1)) // I ⊆ ascentSet π ∧ IsNonconsecutive I}) :
    ((weakBooleanIntervalsFromEquivNonconsecutive π).symm I : Equiv.Perm (Fin n)) =
      π * simpleSetProd I.1 := (rfl)

/-- Evaluation of `weakBooleanIntervalsFromEquivNonconsecutive` at `π * simpleSetProd I`. -/
@[simp]
theorem weakBooleanIntervalsFromEquivNonconsecutive_apply_mul {n : ℕ} (π : Equiv.Perm (Fin n))
    (I : {I : Finset (Fin (n - 1)) // I ⊆ ascentSet π ∧ IsNonconsecutive I}) :
    weakBooleanIntervalsFromEquivNonconsecutive π
        ⟨π * simpleSetProd I.1,
          mem_weakBooleanIntervalsFrom.mpr
            (isWeakBooleanInterval_iff.mpr ⟨I.1, I.2.1, I.2.2, rfl⟩)⟩ =
      I :=
  (weakBooleanIntervalsFromEquivNonconsecutive π).apply_symm_apply I

/-- Explicit bijection between `weakBooleanIntervalsOfRank n k` and closed intervals `Set.Icc a b`
in `(permCoxeterSystem n).RightWeak` that are Boolean posets of rank `k`. -/
noncomputable def weakBooleanIntervalsOfRankEquivInterval (n k : ℕ) :
    weakBooleanIntervalsOfRank n k ≃
      {S : Set (permCoxeterSystem n).RightWeak //
        (∃ a b, a ≤ b ∧ S = Set.Icc a b) ∧ IsBooleanPosetOfRank S k} where
  toFun p :=
    ⟨Set.Icc (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) p.1.1)
        (CoxeterSystem.RightWeak.ofElem p.1.2),
      ⟨⟨_, _, ((isWeakBooleanIntervalOfRank_def k p.1.1 p.1.2).mp
          (mem_weakBooleanIntervalsOfRank.mp p.2)).1, rfl⟩,
        ((isWeakBooleanIntervalOfRank_def k p.1.1 p.1.2).mp
          (mem_weakBooleanIntervalsOfRank.mp p.2)).2⟩⟩
  invFun S :=
    let a := S.2.1.choose
    let b := S.2.1.choose_spec.choose
    ⟨(a.elem, b.elem), mem_weakBooleanIntervalsOfRank.mpr
      ((isWeakBooleanIntervalOfRank_def k a.elem b.elem).mpr
        ⟨S.2.1.choose_spec.choose_spec.1, S.2.1.choose_spec.choose_spec.2 ▸ S.2.2⟩)⟩
  left_inv p := by
    obtain ⟨hp1, hp2⟩ :=
      (isWeakBooleanIntervalOfRank_def k p.1.1 p.1.2).mp (mem_weakBooleanIntervalsOfRank.mp p.2)
    let q : {S : Set (permCoxeterSystem n).RightWeak //
        (∃ a b, a ≤ b ∧ S = Set.Icc a b) ∧ IsBooleanPosetOfRank S k} :=
      ⟨Set.Icc (CoxeterSystem.RightWeak.ofElem p.1.1) (CoxeterSystem.RightWeak.ofElem p.1.2),
        ⟨⟨_, _, hp1, rfl⟩, hp2⟩⟩
    let a := q.2.1.choose; let b := q.2.1.choose_spec.choose
    have hab := q.2.1.choose_spec.choose_spec.1; have hS := q.2.1.choose_spec.choose_spec.2
    have ha : a = CoxeterSystem.RightWeak.ofElem p.1.1 := by
      have h1 : CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) p.1.1 ∈ Set.Icc a b :=
        hS ▸ (Set.left_mem_Icc.mpr hp1 : CoxeterSystem.RightWeak.ofElem p.1.1 ∈ q.1)
      have h2 : a ∈ Set.Icc (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) p.1.1)
          (CoxeterSystem.RightWeak.ofElem p.1.2) :=
        (hS ▸ Set.left_mem_Icc.mpr hab : a ∈ q.1)
      exact le_antisymm h1.1 h2.1
    have hb : b = CoxeterSystem.RightWeak.ofElem p.1.2 := by
      have h1 : b ∈ Set.Icc (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) p.1.1)
          (CoxeterSystem.RightWeak.ofElem p.1.2) :=
        (hS ▸ Set.right_mem_Icc.mpr hab : b ∈ q.1)
      have h2 : CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) p.1.2 ∈ Set.Icc a b :=
        hS ▸ (Set.right_mem_Icc.mpr hp1 : CoxeterSystem.RightWeak.ofElem p.1.2 ∈ q.1)
      exact le_antisymm h1.2 h2.2
    exact Subtype.ext (Prod.ext (congrArg CoxeterSystem.RightWeak.elem ha)
      (congrArg CoxeterSystem.RightWeak.elem hb))
  right_inv S := Subtype.ext S.2.1.choose_spec.choose_spec.2.symm

/-- Evaluation of `weakBooleanIntervalsOfRankEquivInterval`. -/
@[simp]
theorem weakBooleanIntervalsOfRankEquivInterval_apply (n k : ℕ)
    (p : weakBooleanIntervalsOfRank n k) :
    (weakBooleanIntervalsOfRankEquivInterval n k p).1 =
      Set.Icc (CoxeterSystem.RightWeak.ofElem (cs := permCoxeterSystem n) p.1.1)
        (CoxeterSystem.RightWeak.ofElem p.1.2) := (rfl)

end BooleanIntervals

/-! ### Concrete Boolean intervals of ranks 0, 1, and 2 in `S_4` -/

section Example23

/-- Every trivial interval `[π, π]_R` is a Boolean interval of rank `0`. -/
theorem isWeakBooleanIntervalOfRank_zero_self {n : ℕ} (π : Equiv.Perm (Fin n)) :
    IsWeakBooleanIntervalOfRank 0 π π :=
  isWeakBooleanIntervalOfRank_iff.mpr
    ⟨∅, Finset.empty_subset _, isNonconsecutive_empty _, rfl, by simp⟩

/-- For any ascent `i ∈ ascentSet π`, `[π, π * transposition i]_R` is a Boolean interval of rank
`1`. -/
theorem isWeakBooleanIntervalOfRank_one_mul_transposition {n : ℕ} (π : Equiv.Perm (Fin n))
    {i : Fin (n - 1)} (hi : i ∈ ascentSet π) :
    IsWeakBooleanIntervalOfRank 1 π (π * transposition i) :=
  isWeakBooleanIntervalOfRank_iff.mpr
    ⟨{i}, Finset.singleton_subset_iff.mpr hi, isNonconsecutive_singleton i,
      Finset.card_singleton i, by simp⟩

private lemma simpleSetProd_zero_two :
    simpleSetProd (n := 4) {0, 2} = transposition 0 * transposition 2 := by
  have hnc : IsNonconsecutive ({0, 2} : Finset (Fin 3)) := by decide
  have h02 : (0 : Fin 3) ∉ ({2} : Finset (Fin 3)) := by decide
  rw [show ({0, 2} : Finset (Fin 3)) = insert 0 {2} from rfl,
    simpleSetProd_insert_of_isNonconsecutive h02 hnc, simpleSetProd_singleton]

/-- In `Equiv.Perm (Fin 4)`, if `ascentSet π = {0, 2}`, then
`[π, π * transposition 0 * transposition 2]_R` is a Boolean interval of rank `2`. -/
theorem isWeakBooleanIntervalOfRank_two_fin_four (π : Equiv.Perm (Fin 4))
    (hπ : ascentSet π = ({0, 2} : Finset (Fin 3))) :
    IsWeakBooleanIntervalOfRank 2 π (π * transposition 0 * transposition 2) := by
  refine isWeakBooleanIntervalOfRank_iff.mpr ⟨{0, 2}, hπ ▸ le_rfl, by decide, by decide, ?_⟩
  rw [simpleSetProd_zero_two, mul_assoc]

/-- Concrete rank-2 Boolean interval `[2314, 3241]` in `Equiv.Perm (Fin 4)`. -/
theorem isWeakBooleanIntervalOfRank_two_2314_3241 :
    IsWeakBooleanIntervalOfRank 2
      (c[(0 : Fin 4), 1, 2] : Equiv.Perm (Fin 4))
      (c[(0 : Fin 4), 2, 3] : Equiv.Perm (Fin 4)) := by
  let p2314 : Equiv.Perm (Fin 4) := c[0, 1, 2]
  let p3241 : Equiv.Perm (Fin 4) := c[0, 2, 3]
  have hp2314 : p2314 = Equiv.swap (0 : Fin 4) 1 * Equiv.swap 1 2 := by
    rw [show p2314 = List.formPerm [0, 1, 2] from rfl, List.formPerm_cons_cons,
      List.formPerm_pair]
  have hp3241 : p3241 = Equiv.swap (0 : Fin 4) 2 * Equiv.swap 2 3 := by
    rw [show p3241 = List.formPerm [0, 2, 3] from rfl, List.formPerm_cons_cons,
      List.formPerm_pair]
  have hasc : ascentSet p2314 = ({0, 2} : Finset (Fin 3)) := by
    ext j
    simp only [mem_ascentSet, hp2314, Equiv.Perm.mul_apply, Finset.mem_insert, Finset.mem_singleton,
      Fin.lt_def]
    fin_cases j <;> simp [Equiv.swap_apply_def, Fin.ext_iff, val_strand, val_strandSucc]
  have hmul : p2314 * transposition 0 * transposition 2 = p3241 := by
    ext x
    simp only [hp2314, hp3241, Equiv.Perm.mul_apply, transposition_eq_swap,
      Equiv.swap_apply_def, Fin.ext_iff, val_strand, val_strandSucc]
    fin_cases x <;> simp
  change IsWeakBooleanIntervalOfRank 2 p2314 p3241
  rw [← hmul]
  exact isWeakBooleanIntervalOfRank_two_fin_four p2314 hasc

/-- In `Equiv.Perm (Fin 4)`, there are exactly `6` Boolean intervals of rank `2`. -/
theorem card_weakBooleanIntervalsOfRank_four_two :
    (weakBooleanIntervalsOfRank 4 2).card = 6 := by
  have huniq : ∀ I : Finset (Fin 3), IsNonconsecutive I → I.card = 2 → I = {0, 2} := by decide
  have hiff : ∀ v w : Equiv.Perm (Fin 4),
      IsWeakBooleanIntervalOfRank 2 v w ↔
        (0 : Fin 3) ∈ ascentSet v ∧ (2 : Fin 3) ∈ ascentSet v ∧
          w = v * (transposition 0 * transposition 2) := fun v w ↦ by
    rw [isWeakBooleanIntervalOfRank_iff]
    refine ⟨?_, fun ⟨h0, h2, hw⟩ ↦ ⟨{0, 2}, fun i hi ↦ ?_, by decide, by decide,
      by rw [simpleSetProd_zero_two, hw]⟩⟩
    · rintro ⟨I, hsub, hnc, hcard, rfl⟩
      obtain rfl := huniq I hnc hcard
      exact ⟨hsub (by simp), hsub (by simp), by rw [simpleSetProd_zero_two]⟩
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hi
      rcases hi with rfl | rfl <;> assumption
  let S : Finset (Equiv.Perm (Fin 4)) :=
    Finset.univ.filter fun v ↦ (0 : Fin 3) ∈ ascentSet v ∧ (2 : Fin 3) ∈ ascentSet v
  let f : Equiv.Perm (Fin 4) ↪ Equiv.Perm (Fin 4) × Equiv.Perm (Fin 4) :=
    ⟨fun v ↦ (v, v * (transposition 0 * transposition 2)), fun _ _ h ↦ (Prod.ext_iff.mp h).1⟩
  have hmap : weakBooleanIntervalsOfRank 4 2 = S.map f := by
    ext ⟨v, w⟩
    simp only [mem_weakBooleanIntervalsOfRank, hiff, Finset.mem_map, Finset.mem_filter,
      Finset.mem_univ, true_and, S]
    refine ⟨fun ⟨h0, h2, hw⟩ ↦ ⟨v, ⟨h0, h2⟩, Prod.ext rfl hw.symm⟩, fun ⟨v', hv', h⟩ ↦ ?_⟩
    dsimp only [f] at h; obtain ⟨rfl, rfl⟩ := Prod.mk.inj h; exact ⟨hv'.1, hv'.2, rfl⟩
  rw [hmap, Finset.card_map]
  let t0 : Equiv.Perm (Fin 4) := transposition (0 : Fin 3)
  let t2 : Equiv.Perm (Fin 4) := transposition (2 : Fin 3)
  let flip (b : Bool) (t : Equiv.Perm (Fin 4)) : Equiv.Perm (Fin 4) := if b then t else 1
  have ht02 : t0 * t2 = t2 * t0 := transposition_comm_of_nonconsecutive (by decide) (by decide)
  have hcancel : ∀ (w : Equiv.Perm (Fin 4)) (b0 b2 : Bool),
      (w * flip b0 t0 * flip b2 t2) * flip b0 t0 * flip b2 t2 = w := fun w b0 b2 ↦ by
    cases b0 <;> cases b2 <;> simp [flip, mul_assoc, ht02, t0, t2, transposition_mul_self]
  have hflip_eval0 : ∀ (v : Equiv.Perm (Fin 4)) (b0 b2 : Bool),
      (v * flip b0 t0 * flip b2 t2) (strand 0) = v (if b0 then strandSucc 0 else strand 0) ∧
      (v * flip b0 t0 * flip b2 t2) (strandSucc 0) = v (if b0 then strand 0 else strandSucc 0) := by
    intro v b0 b2
    have hfix20 : t2 (strand (0 : Fin 3)) = strand 0 := by
      dsimp only [t2]; rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
    have hfix21 : t2 (strandSucc (0 : Fin 3)) = strandSucc 0 := by
      dsimp only [t2]; rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
    cases b0 <;> cases b2 <;> simp [flip, Equiv.Perm.mul_apply, hfix20, hfix21, t0]
  have hflip_eval2 : ∀ (v : Equiv.Perm (Fin 4)) (b0 b2 : Bool),
      (v * flip b0 t0 * flip b2 t2) (strand 2) = v (if b2 then strandSucc 2 else strand 2) ∧
      (v * flip b0 t0 * flip b2 t2) (strandSucc 2) = v (if b2 then strand 2 else strandSucc 2) := by
    intro v b0 b2
    have hfix02 : t0 (strand (2 : Fin 3)) = strand 2 := by
      dsimp only [t0]; rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
    have hfix03 : t0 (strandSucc (2 : Fin 3)) = strandSucc 2 := by
      dsimp only [t0]; rw [transposition_eq_swap, Equiv.swap_apply_of_ne_of_ne] <;>
        simp [ne_eq, Fin.ext_iff, val_strand, val_strandSucc]
    cases b0 <;> cases b2 <;> simp [flip, Equiv.Perm.mul_apply, hfix02, hfix03, t2]
  let e : Equiv.Perm (Fin 4) ≃ {v : Equiv.Perm (Fin 4) // v ∈ S} × (Bool × Bool) :=
    { toFun := fun v ↦
        let b0 := decide (v (strandSucc (0 : Fin 3)) < v (strand (0 : Fin 3)))
        let b2 := decide (v (strandSucc (2 : Fin 3)) < v (strand (2 : Fin 3)))
        ⟨⟨v * flip b0 t0 * flip b2 t2, by
          dsimp only [S]
          simp only [Finset.mem_filter, Finset.mem_univ, true_and]
          rw [mem_ascentSet, mem_ascentSet]
          have h0 := hflip_eval0 v b0 b2; have h2 := hflip_eval2 v b0 b2
          refine ⟨?_, ?_⟩
          · rw [h0.1, h0.2]
            by_cases hlt0 : v (strandSucc (0 : Fin 3)) < v (strand (0 : Fin 3))
            · simp only [b0, hlt0, decide_true, ↓reduceIte]
            · simp only [b0, hlt0, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact lt_of_le_of_ne (not_lt.mp hlt0) (v.injective.ne (strand_ne_strandSucc 0))
          · rw [h2.1, h2.2]
            by_cases hlt2 : v (strandSucc (2 : Fin 3)) < v (strand (2 : Fin 3))
            · simp only [b2, hlt2, decide_true, ↓reduceIte]
            · simp only [b2, hlt2, decide_false, Bool.false_eq_true, ↓reduceIte]
              exact lt_of_le_of_ne (not_lt.mp hlt2) (v.injective.ne (strand_ne_strandSucc 2))⟩,
          (b0, b2)⟩
      invFun := fun ⟨v, b0, b2⟩ ↦ v.1 * flip b0 t0 * flip b2 t2
      left_inv := fun v ↦ hcancel v _ _
      right_inv := fun ⟨⟨v, hv⟩, b0, b2⟩ ↦ by
        dsimp only [S] at hv; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv
        have hv0 := mem_ascentSet.mp hv.1; have hv2 := mem_ascentSet.mp hv.2
        have h0 := hflip_eval0 v b0 b2; have h2 := hflip_eval2 v b0 b2
        have hb0 : decide ((v * flip b0 t0 * flip b2 t2) (strandSucc 0) <
            (v * flip b0 t0 * flip b2 t2) (strand 0)) = b0 := by
          rw [h0.1, h0.2]; cases b0 <;> simp [hv0, lt_asymm hv0]
        have hb2 : decide ((v * flip b0 t0 * flip b2 t2) (strandSucc 2) <
            (v * flip b0 t0 * flip b2 t2) (strand 2)) = b2 := by
          rw [h2.1, h2.2]; cases b2 <;> simp [hv2, lt_asymm hv2]
        simp only [hb0, hb2, Prod.mk.injEq, and_true]
        exact Subtype.ext (hcancel v b0 b2) }
  have hcard := Fintype.card_congr e
  simp only [Fintype.card_perm, Fintype.card_fin, Fintype.card_prod, Fintype.card_coe,
    Fintype.card_bool] at hcard
  have hfact : Nat.factorial 4 = 24 := by decide
  omega

end Example23

end Papers.arxiv_2306_14734
