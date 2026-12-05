module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raimundo Bastos, Csaba Schneider, Danilo
   Silveira, "Generalized torsion elements in groups", arXiv:2302.09589 (v1),
   https://arxiv.org/abs/2302.09589v1, DOI: https://doi.org/10.1007/s00013-023-01931-5. Original
   paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2302_09589.SuzukiOrder

import Mathlib.Tactic.Group

/-!
# Generalized Order in the Suzuki Simple Group $\mathrm{Sz}(8)$

This module completes the $\mathrm{Sz}(8)$ calculation built on `SuzukiOrder.lean`: using the
order-$4$ unipotent generator `suzukiEightElem` ($u(1, 0)$) and its conjugacy class
`suzukiEightOrderFourClass` ($|C| = 1{,}820$, $\alpha_{C, 1} = \alpha_{C, 2} = 0$), we compute
$\alpha_{C, 3} = 196{,}560$ via computable 3-bit $\mathbb{F}_8$-arithmetic on the $108$-element
intersection fiber $C \cap C u(1, 1)$, deduce $o_{\bullet}(g) = 3$ for every $g \in C$, and
conclude that the generalized order of an element in a finite group need not divide the group order
($3 \nmid 29{,}120$).

## Main declarations

* `Papers.arxiv_2302_09589.prodOneTupleCount_suzukiEightOrderFourClass_three`: exact evaluation
  $\alpha_{C, 3} = 196{,}560$.
* `Papers.arxiv_2302_09589.generalizedOrder_mem_suzukiEightOrderFourClass` and
  `Papers.arxiv_2302_09589.generalizedOrder_suzukiEightElem`: every $g \in C$ satisfies
  $o_{\bullet}(g) = 3$.
* `Papers.arxiv_2302_09589.not_generalizedOrder_dvd_natCard_suzukiGroup_one` and
  `Papers.arxiv_2302_09589.exists_finite_group_not_generalizedOrder_dvd_natCard`:
  $o_{\bullet}(u(1, 0)) = 3$ does not divide $|\mathrm{Sz}(8)| = 29{,}120$, witnessing a finite
  group containing an element whose generalized order does not divide the group order.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`):

* Section 2 (, line 145): remark that in a finite group $G$, $o_{\bullet}(x)$
  need not divide $|G|$ (`not_generalizedOrder_dvd_natCard_suzukiGroup_one`,
  `exists_finite_group_not_generalizedOrder_dvd_natCard`).
* Section 3,  (lines 283–291): in $G = \mathrm{Sz}(8)$,
  the conjugacy class $C$ satisfies $\alpha_{C, 1} = \alpha_{C, 2} = 0$,
  $\alpha_{C, 3} = 196{,}560$, and $o_{\bullet}(g) = 3$ for all $g \in C$
  (`prodOneTupleCount_suzukiEightOrderFourClass_three`,
  `generalizedOrder_mem_suzukiEightOrderFourClass`).
-/

public section

namespace Papers.arxiv_2302_09589

open PaperLib

noncomputable section

open TauCeti.Suzuki

/-! ### Explicit 3-bit coordinates on $\mathbb{F}_8$ -/

private abbrev GF8Field : Type := GaloisField 2 (2 * 1 + 1)

private abbrev Mat4 : Type := Matrix (Fin 4) (Fin 4) GF8Field

private abbrev Sz8 : Type := ↥(TauCeti.suzukiGroup 1)

private lemma natCard_gf8 : Nat.card GF8Field = 8 :=
  GaloisField.card 2 3 (by decide)

private lemma pow_eight_gf8 (x : GF8Field) : x ^ 8 = x := by
  cases nonempty_fintype GF8Field
  have hcard : Fintype.card GF8Field = 8 :=
    Nat.card_eq_fintype_card.symm.trans natCard_gf8
  simpa [hcard] using FiniteField.pow_card x

private lemma pow_seven_gf8 {x : GF8Field} (hx : x ≠ 0) : x ^ 7 = 1 := by
  apply mul_right_cancel₀ hx
  rw [← pow_succ, pow_eight_gf8, one_mul]

private lemma exists_omega_gf8 : ∃ ω : GF8Field, ω ^ 3 = ω + 1 := by
  classical
  cases nonempty_fintype GF8Field
  have hcard : Fintype.card GF8Field = 8 :=
    Nat.card_eq_fintype_card.symm.trans natCard_gf8
  have hex : ∃ z : GF8Field, z ≠ 0 ∧ z ≠ 1 := by
    by_contra! hall
    have hsub : (Finset.univ : Finset GF8Field) ⊆ {0, 1} := fun z _ ↦ by
      rcases Classical.em (z = 0) with rfl | hz0
      · simp
      · simp [hall z hz0]
    have hle : Fintype.card GF8Field ≤ 2 :=
      (Finset.card_le_card hsub).trans (Finset.card_insert_le 0 {1})
    omega
  obtain ⟨z, hz0, hz1⟩ := hex
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  have hz7 : (z + 1) * (z ^ 3 + z + 1) * (z ^ 3 + z ^ 2 + 1) = 0 := by
    calc
      (z + 1) * (z ^ 3 + z + 1) * (z ^ 3 + z ^ 2 + 1) = z ^ 7 + 1 := by
        linear_combination (z ^ 6 + z ^ 5 + 2 * z ^ 4 + 2 * z ^ 3 + z ^ 2 + z) * htwo
      _ = 0 := by rw [pow_seven_gf8 hz0, CharTwo.add_self_eq_zero]
  have hz1' : z + 1 ≠ 0 := fun h ↦ hz1 (by linear_combination h - htwo)
  rcases mul_eq_zero.mp hz7 with h12 | h3
  · have h2 : z ^ 3 + z + 1 = 0 := (mul_eq_zero.mp h12).resolve_left hz1'
    exact ⟨z, by linear_combination h2 - (z + 1) * htwo⟩
  · exact ⟨z + 1, by linear_combination h3 + (z ^ 2 + z - 1) * htwo⟩

private def gf8Omega : GF8Field := exists_omega_gf8.choose

private lemma gf8Omega_pow_three : gf8Omega ^ 3 = gf8Omega + 1 := exists_omega_gf8.choose_spec

private abbrev GF8 : Type := Bool × Bool × Bool

private def gf8Zero : GF8 := (false, false, false)

private def gf8One : GF8 := (true, false, false)

private def bitVal (b : Bool) : GF8Field := if b then 1 else 0

private lemma bitVal_bne (a b : Bool) : bitVal (a != b) = bitVal a + bitVal b := by
  cases a <;> cases b <;> simp [bitVal, CharTwo.add_self_eq_zero]

private lemma bitVal_and (a b : Bool) : bitVal (a && b) = bitVal a * bitVal b := by
  cases a <;> cases b <;> simp [bitVal]

private def gf8Add (x y : GF8) : GF8 :=
  (x.1 != y.1, x.2.1 != y.2.1, x.2.2 != y.2.2)

private def gf8Mul (x y : GF8) : GF8 :=
  let x0 := x.1; let x1 := x.2.1; let x2 := x.2.2
  let y0 := y.1; let y1 := y.2.1; let y2 := y.2.2
  ((x0 && y0) != ((x1 && y2) != (x2 && y1)),
    (x0 && y1) != ((x1 && y0) != ((x1 && y2) != ((x2 && y1) != (x2 && y2)))),
    (x0 && y2) != ((x1 && y1) != ((x2 && y0) != (x2 && y2))))

private def gf8Pow (x : GF8) : ℕ → GF8
  | 0 => gf8One
  | k + 1 => gf8Mul (gf8Pow x k) x

private def gf8Trace (x : GF8) : GF8 :=
  gf8Add (gf8Add x (gf8Pow x 2)) (gf8Pow x 4)

private def ofGF8 (x : GF8) : GF8Field :=
  bitVal x.1 + bitVal x.2.1 * gf8Omega + bitVal x.2.2 * gf8Omega ^ 2

private lemma ofGF8_zero : ofGF8 gf8Zero = 0 := by simp [ofGF8, gf8Zero, bitVal]

private lemma ofGF8_one : ofGF8 gf8One = 1 := by simp [ofGF8, gf8One, bitVal]

private lemma ofGF8_add (x y : GF8) : ofGF8 (gf8Add x y) = ofGF8 x + ofGF8 y := by
  simp only [ofGF8, gf8Add, bitVal_bne]; ring

private lemma ofGF8_mul (x y : GF8) : ofGF8 (gf8Mul x y) = ofGF8 x * ofGF8 y := by
  have hω : gf8Omega ^ 3 = gf8Omega + 1 := gf8Omega_pow_three
  simp only [ofGF8, gf8Mul, bitVal_bne, bitVal_and]
  linear_combination
    -(bitVal x.2.1 * bitVal y.2.2 + bitVal x.2.2 * bitVal y.2.1 +
      bitVal x.2.2 * bitVal y.2.2 * gf8Omega) * hω

private lemma ofGF8_pow (x : GF8) : ∀ k : ℕ, ofGF8 (gf8Pow x k) = (ofGF8 x) ^ k
  | 0 => by simp [gf8Pow, ofGF8_one]
  | k + 1 => by rw [gf8Pow, ofGF8_mul, ofGF8_pow x k, pow_succ]

private lemma ofGF8_trace (x : GF8) : ofGF8 (gf8Trace x) = suzukiEightTrace (ofGF8 x) := by
  rw [suzukiEightTrace_def]
  simp only [gf8Trace, ofGF8_add, ofGF8_pow]

private lemma gf8Omega_ne_zero : gf8Omega ≠ 0 := fun h ↦ by
  have h3 := gf8Omega_pow_three; rw [h] at h3; norm_num at h3

private lemma gf8Omega_ne_one : gf8Omega ≠ 1 := fun h ↦ by
  have h3 := gf8Omega_pow_three
  rw [h, one_pow, CharTwo.add_self_eq_zero] at h3
  exact one_ne_zero h3

private lemma ofGF8_eq_zero_iff (x : GF8) : ofGF8 x = 0 ↔ x = gf8Zero := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ ofGF8_zero⟩
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  have hω3 := gf8Omega_pow_three
  rcases x with ⟨b0, b1, b2⟩
  cases b0 <;> cases b1 <;> cases b2 <;>
    simp only [ofGF8, bitVal, Bool.false_eq_true, ↓reduceIte] at h
  · rfl
  · exact False.elim (gf8Omega_ne_zero
      (eq_zero_of_pow_eq_zero (n := 2) (by linear_combination h)))
  · exact False.elim (gf8Omega_ne_zero (by linear_combination h))
  · exfalso
    have hprod : gf8Omega * (gf8Omega + 1) = 0 := by linear_combination h
    rcases mul_eq_zero.mp hprod with h0 | h1
    · exact gf8Omega_ne_zero h0
    · exact gf8Omega_ne_one (by linear_combination h1 - htwo)
  · exact False.elim (one_ne_zero (by linear_combination h))
  · exfalso
    have hsq : (gf8Omega + 1) ^ 2 = 0 := by linear_combination h + gf8Omega * htwo
    exact gf8Omega_ne_one (by linear_combination eq_zero_of_pow_eq_zero hsq - htwo)
  · exact False.elim (gf8Omega_ne_one (by linear_combination h - htwo))
  · exfalso
    have hsq : (gf8Omega + 1) ^ 2 = 0 := by linear_combination gf8Omega * h - hω3
    exact gf8Omega_ne_one (by linear_combination eq_zero_of_pow_eq_zero hsq - htwo)

private lemma eq_of_gf8Add_eq_zero (x y : GF8) (h : gf8Add x y = gf8Zero) : x = y := by
  revert x y h; decide

private lemma bijective_ofGF8 : Function.Bijective ofGF8 := by
  cases nonempty_fintype GF8Field
  have hcard : Fintype.card GF8 = Fintype.card GF8Field := by
    rw [← Nat.card_eq_fintype_card (α := GF8Field), natCard_gf8]; decide
  refine (Fintype.bijective_iff_injective_and_card ofGF8).mpr ⟨fun x y h ↦ ?_, hcard⟩
  have hdiff : ofGF8 (gf8Add x y) = 0 := by rw [ofGF8_add, h, CharTwo.add_self_eq_zero]
  exact eq_of_gf8Add_eq_zero x y ((ofGF8_eq_zero_iff _).mp hdiff)

private def equivGF8 : GF8 ≃ GF8Field := Equiv.ofBijective ofGF8 bijective_ofGF8

/-! ### Computable `GF8` parameterizations of `suzukiEightClassInner` and `suzukiEightClassOuter` -/

private def nzGF8 : Fin 7 → GF8
  | 0 => (true, false, false)
  | 1 => (false, true, false)
  | 2 => (true, true, false)
  | 3 => (false, false, true)
  | 4 => (true, false, true)
  | 5 => (false, true, true)
  | 6 => (true, true, true)

private def idxOfNzGF8 : GF8 → Fin 7
  | (_, false, false) => 0
  | (false, true, false) => 1
  | (true, true, false) => 2
  | (false, false, true) => 3
  | (true, false, true) => 4
  | (false, true, true) => 5
  | (true, true, true) => 6

private def isInGF8 (p : GF8 × GF8) : Bool :=
  (p.1 != gf8Zero) && (gf8Trace (gf8Mul p.2 (gf8Pow p.1 2)) == gf8Zero)

private def inGF8OfIdx (jk : Fin 7 × (Bool × Bool)) : GF8 × GF8 :=
  let a := nzGF8 jk.1
  (a, gf8Mul (false, jk.2.1, jk.2.2) (gf8Pow a 5))

private def idxOfInGF8 (p : GF8 × GF8) : Fin 7 × (Bool × Bool) :=
  let z := gf8Mul p.2 (gf8Pow p.1 2)
  (idxOfNzGF8 p.1, (z.2.1, z.2.2))

private lemma isInGF8_inGF8OfIdx (jk : Fin 7 × (Bool × Bool)) :
    isInGF8 (inGF8OfIdx jk) = true := by revert jk; decide

private lemma idxOfInGF8_inGF8OfIdx (jk : Fin 7 × (Bool × Bool)) :
    idxOfInGF8 (inGF8OfIdx jk) = jk := by revert jk; decide

private lemma inGF8OfIdx_idxOfInGF8 (p : GF8 × GF8) (hp : isInGF8 p = true) :
    inGF8OfIdx (idxOfInGF8 p) = p := by revert p hp; decide

private lemma isInGF8_iff (p : GF8 × GF8) :
    isInGF8 p = true ↔ ofGF8 p.1 ≠ 0 ∧ suzukiEightTrace (ofGF8 p.2 * (ofGF8 p.1) ^ 2) = 0 := by
  simp only [isInGF8, Bool.and_eq_true, bne_iff_ne, beq_iff_eq, ne_eq]
  rw [← (ofGF8_eq_zero_iff p.1).not, ← ofGF8_eq_zero_iff (gf8Trace _),
    ofGF8_trace, ofGF8_mul, ofGF8_pow]

private def equivClassInSet : (Fin 7 × (Bool × Bool)) ≃ ↥suzukiEightClassInner :=
  Equiv.ofBijective
    (fun jk ↦
      let p := inGF8OfIdx jk
      have hp := (isInGF8_iff p).mp (isInGF8_inGF8OfIdx jk)
      ⟨suzukiEightUnip (ofGF8 p.1) (ofGF8 p.2), ⟨ofGF8 p.1, ofGF8 p.2, hp.1, hp.2, rfl⟩⟩)
    ⟨fun jk₁ jk₂ h ↦ by
      obtain ⟨h1, h2⟩ := suzukiEightUnip_inj.mp (Subtype.ext_iff.mp h)
      have hp : inGF8OfIdx jk₁ = inGF8OfIdx jk₂ :=
        Prod.ext (bijective_ofGF8.1 h1) (bijective_ofGF8.1 h2)
      rw [← idxOfInGF8_inGF8OfIdx jk₁, ← idxOfInGF8_inGF8OfIdx jk₂, hp],
      fun ⟨_, a, b, ha, htr, rfl⟩ ↦ by
        let p : GF8 × GF8 := (equivGF8.symm a, equivGF8.symm b)
        have ha' : ofGF8 p.1 = a := equivGF8.apply_symm_apply a
        have hb' : ofGF8 p.2 = b := equivGF8.apply_symm_apply b
        have hp_in : isInGF8 p = true := (isInGF8_iff p).mpr (by rw [ha', hb']; exact ⟨ha, htr⟩)
        refine ⟨idxOfInGF8 p, Subtype.ext ?_⟩
        dsimp only
        rw [inGF8OfIdx_idxOfInGF8 p hp_in, ha', hb']⟩

private def equivClassOutSet :
    ((GF8 × GF8) × (Fin 7 × (Bool × Bool))) ≃ ↥suzukiEightClassOuter :=
  Equiv.ofBijective
    (fun ⟨⟨x, y⟩, jk⟩ ↦
      let p := inGF8OfIdx jk
      have hp := (isInGF8_iff p).mp (isInGF8_inGF8OfIdx jk)
      ⟨suzukiEightOuterConj (ofGF8 x) (ofGF8 y) (ofGF8 p.1) (ofGF8 p.2),
        ⟨ofGF8 x, ofGF8 y, ofGF8 p.1, ofGF8 p.2, hp.1, hp.2, rfl⟩⟩)
    ⟨fun ⟨⟨x₁, y₁⟩, jk₁⟩ ⟨⟨x₂, y₂⟩, jk₂⟩ h ↦ by
      let p₁ := inGF8OfIdx jk₁
      let p₂ := inGF8OfIdx jk₂
      have hp₁ := (isInGF8_iff p₁).mp (isInGF8_inGF8OfIdx jk₁)
      have hp₂ := (isInGF8_iff p₂).mp (isInGF8_inGF8OfIdx jk₂)
      have hmat := congrArg (fun u : Sz8 ↦ ((u : GL (Fin 4) GF8Field) : Mat4))
        (Subtype.ext_iff.mp h)
      dsimp only at hmat
      obtain ⟨ha₁, hx₁, hb₁, hy₁⟩ :=
        suzukiEightOuterConj_recover_coords (x := ofGF8 x₁) (y := ofGF8 y₁) hp₁.1
      obtain ⟨ha₂, hx₂, hb₂, hy₂⟩ :=
        suzukiEightOuterConj_recover_coords (x := ofGF8 x₂) (y := ofGF8 y₂) hp₂.1
      have ha_eq : ofGF8 p₁.1 = ofGF8 p₂.1 := by rw [← ha₁, ← ha₂, hmat]
      have hx_eq : ofGF8 x₁ = ofGF8 x₂ := by rw [← hx₁, ← hx₂, hmat, ha_eq]
      have hb_eq : ofGF8 p₁.2 = ofGF8 p₂.2 := by rw [← hb₁, ← hb₂, hmat, hx_eq]
      have hy_eq : ofGF8 y₁ = ofGF8 y₂ := by rw [← hy₁, ← hy₂, hmat, hx_eq, ha_eq, hb_eq]
      have hp_eq : inGF8OfIdx jk₁ = inGF8OfIdx jk₂ :=
        Prod.ext (bijective_ofGF8.1 ha_eq) (bijective_ofGF8.1 hb_eq)
      have hjk_eq : jk₁ = jk₂ := by
        rw [← idxOfInGF8_inGF8OfIdx jk₁, ← idxOfInGF8_inGF8OfIdx jk₂, hp_eq]
      exact Prod.ext (Prod.ext (bijective_ofGF8.1 hx_eq) (bijective_ofGF8.1 hy_eq)) hjk_eq,
      fun ⟨_, x, y, a, b, ha, htr, rfl⟩ ↦ by
        let p : GF8 × GF8 := (equivGF8.symm a, equivGF8.symm b)
        have ha' : ofGF8 p.1 = a := equivGF8.apply_symm_apply a
        have hb' : ofGF8 p.2 = b := equivGF8.apply_symm_apply b
        have hp_in : isInGF8 p = true := (isInGF8_iff p).mpr (by rw [ha', hb']; exact ⟨ha, htr⟩)
        refine ⟨((equivGF8.symm x, equivGF8.symm y), idxOfInGF8 p), Subtype.ext ?_⟩
        dsimp only
        rw [inGF8OfIdx_idxOfInGF8 p hp_in, ha', hb']
        exact congrArg₂ (fun u v ↦ suzukiEightOuterConj u v a b)
          (equivGF8.apply_symm_apply x) (equivGF8.apply_symm_apply y)⟩

/-! ### Computable `GF8` evaluation of `fiberInSet` ($12$) and `fiberOutSet` ($96$) -/

private def fiberBaseSet : Set Sz8 :=
  {g | g ∈ suzukiEightOrderFourClass.carrier ∧
    g⁻¹ * suzukiEightUnip 1 1 ∈ suzukiEightOrderFourClass.carrier}

private def fiberInSet : Set Sz8 :=
  {g | g ∈ suzukiEightClassInner ∧ g⁻¹ * suzukiEightUnip 1 1 ∈ suzukiEightClassInner}

private def fiberOutSet : Set Sz8 :=
  {g | g ∈ suzukiEightClassOuter ∧ g⁻¹ * suzukiEightUnip 1 1 ∈ suzukiEightClassOuter}

private lemma classInSet_le_unipotent {g : Sz8} (hg : g ∈ suzukiEightClassInner) :
    g ∈ unipotentSubgroupOf 1 := by
  obtain ⟨a, b, _, _, rfl⟩ := hg
  exact Subgroup.mem_subgroupOf.mpr (mem_unipotentSubgroup.mpr ⟨a, b, rfl⟩)

private lemma notMem_unipotent_of_mem_classOutSet {g : Sz8} (hg : g ∈ suzukiEightClassOuter) :
    g ∉ unipotentSubgroupOf 1 := by
  obtain ⟨x, y, a, b, ha, _, rfl⟩ := hg
  intro hu
  obtain ⟨c, d, hcd⟩ := mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp hu)
  have h03 := congrArg (fun m : GL (Fin 4) GF8Field ↦ (m : Mat4) 0 3) hcd
  have hlhs : ((unipotent 1 c d : GL (Fin 4) GF8Field) : Mat4) 0 3 = 0 := by
    simp [coe_unipotent, unipotentMatrix_apply]
  have hrhs : ((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4) 0 3 =
      a ^ 6 + a * b + b ^ 4 := by
    rw [coe_suzukiEightOuterConj_gl, Units.val_mul, Units.val_mul, coe_unipotent, coe_unipotent,
      weyl_unip_weyl_suzukiEight_matrix]
    simp only [Matrix.mul_apply, Fin.sum_univ_four, unipotentMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    ring
  rw [hlhs, hrhs] at h03
  exact suzukiEightOuterConj_delta_ne_zero ha b h03.symm

private lemma fiberBaseSet_eq_union : fiberBaseSet = fiberInSet ∪ fiberOutSet := by
  ext g
  simp only [fiberBaseSet, fiberInSet, fiberOutSet, Set.mem_ofPred_eq, Set.mem_union,
    suzukiEightOrderFourClass_carrier_eq_union]
  have hu11 : suzukiEightUnip 1 1 ∈ unipotentSubgroupOf 1 :=
    Subgroup.mem_subgroupOf.mpr (mem_unipotentSubgroup.mpr ⟨1, 1, rfl⟩)
  refine ⟨?_, fun h ↦ h.elim (fun ⟨h1, h2⟩ ↦ ⟨Or.inl h1, Or.inl h2⟩)
    (fun ⟨h1, h2⟩ ↦ ⟨Or.inr h1, Or.inr h2⟩)⟩
  rintro ⟨hg1 | hg1, hg2 | hg2⟩
  · exact Or.inl ⟨hg1, hg2⟩
  · exact False.elim (notMem_unipotent_of_mem_classOutSet hg2
      ((unipotentSubgroupOf 1).mul_mem
        ((unipotentSubgroupOf 1).inv_mem (classInSet_le_unipotent hg1)) hu11))
  · exfalso
    have hg_eq : g = ((g⁻¹ * suzukiEightUnip 1 1) * (suzukiEightUnip 1 1)⁻¹)⁻¹ := by group
    exact notMem_unipotent_of_mem_classOutSet hg1 (hg_eq ▸ (unipotentSubgroupOf 1).inv_mem
      ((unipotentSubgroupOf 1).mul_mem (classInSet_le_unipotent hg2)
        ((unipotentSubgroupOf 1).inv_mem hu11)))
  · exact Or.inr ⟨hg1, hg2⟩

private lemma disjoint_fiberInSet_fiberOutSet : Disjoint fiberInSet fiberOutSet :=
  Disjoint.mono (fun _ h ↦ h.1) (fun _ h ↦ h.1) disjoint_suzukiEightClassInner_suzukiEightClassOuter

private def checkInIdx (jk : Fin 7 × (Bool × Bool)) : Bool :=
  let p := inGF8OfIdx jk
  isInGF8 (gf8Add p.1 gf8One,
    gf8Add (gf8Add (gf8Add p.2 (gf8Pow p.1 5)) p.1) gf8One)

private lemma checkInIdx_iff (jk : Fin 7 × (Bool × Bool)) :
    checkInIdx jk = true ↔ (equivClassInSet jk : Sz8)⁻¹ * suzukiEightUnip 1 1 ∈
      suzukiEightClassInner := by
  let p := inGF8OfIdx jk
  let q : GF8 × GF8 :=
    (gf8Add p.1 gf8One, gf8Add (gf8Add (gf8Add p.2 (gf8Pow p.1 5)) p.1) gf8One)
  have hprod : (equivClassInSet jk : Sz8)⁻¹ * suzukiEightUnip 1 1 =
      suzukiEightUnip (ofGF8 q.1) (ofGF8 q.2) := by
    change (suzukiEightUnip (ofGF8 p.1) (ofGF8 p.2))⁻¹ * suzukiEightUnip 1 1 =
      suzukiEightUnip (ofGF8 q.1) (ofGF8 q.2)
    rw [suzukiEightUnip_inv, suzukiEightUnip_mul]
    congr 1
    · simp [q, ofGF8_add, ofGF8_one]
    · simp only [q, ofGF8_add, ofGF8_pow, ofGF8_one, one_pow]; ring
  rw [hprod]
  have hmem : suzukiEightUnip (ofGF8 q.1) (ofGF8 q.2) ∈ suzukiEightClassInner ↔
      ofGF8 q.1 ≠ 0 ∧ suzukiEightTrace (ofGF8 q.2 * (ofGF8 q.1) ^ 2) = 0 := by
    refine ⟨fun ⟨c, d, hc, hd, heq⟩ ↦ ?_, fun ⟨h1, h2⟩ ↦ ⟨ofGF8 q.1, ofGF8 q.2, h1, h2, rfl⟩⟩
    obtain ⟨rfl, rfl⟩ := suzukiEightUnip_inj.mp heq; exact ⟨hc, hd⟩
  rw [hmem, ← isInGF8_iff]
  rfl

private lemma natCard_fiberInSet : Nat.card ↥fiberInSet = 12 := by
  let e : {jk : Fin 7 × (Bool × Bool) // checkInIdx jk = true} ≃ ↥fiberInSet :=
    { toFun := fun ⟨jk, hjk⟩ ↦ ⟨(equivClassInSet jk : Sz8),
        ⟨(equivClassInSet jk).2, (checkInIdx_iff jk).mp hjk⟩⟩
      invFun := fun ⟨g, hg1, hg2⟩ ↦
        let jk := equivClassInSet.symm ⟨g, hg1⟩
        ⟨jk, (checkInIdx_iff jk).mpr (by
          have hjk : (equivClassInSet jk : Sz8) = g :=
            congrArg Subtype.val (equivClassInSet.apply_symm_apply ⟨g, hg1⟩)
          rw [hjk]; exact hg2)⟩
      left_inv := fun ⟨jk, _⟩ ↦ Subtype.ext (equivClassInSet.symm_apply_apply jk)
      right_inv := fun ⟨g, hg1, _⟩ ↦ by
        apply Subtype.ext; dsimp only
        exact congrArg Subtype.val (equivClassInSet.apply_symm_apply ⟨g, hg1⟩) }
  rw [← Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_subtype]
  decide

private def gf8UnipMat (a b : GF8) : Fin 4 → Fin 4 → GF8 :=
  ![![gf8One, gf8Zero, gf8Zero, gf8Zero],
    ![a, gf8One, gf8Zero, gf8Zero],
    ![gf8Add (gf8Mul a (gf8Pow a 4)) b, gf8Pow a 4, gf8One, gf8Zero],
    ![gf8Add (gf8Add (gf8Mul (gf8Pow a 2) (gf8Pow a 4)) (gf8Mul a b)) (gf8Pow b 4), b, a, gf8One]]

private def gf8WeylUnipWeylMat (a b : GF8) : Fin 4 → Fin 4 → GF8 :=
  ![![gf8One, a, b, gf8Add (gf8Add (gf8Pow a 6) (gf8Mul a b)) (gf8Pow b 4)],
    ![gf8Zero, gf8One, gf8Pow a 4, gf8Add (gf8Pow a 5) b],
    ![gf8Zero, gf8Zero, gf8One, a],
    ![gf8Zero, gf8Zero, gf8Zero, gf8One]]

private def gf8MatMul (A B : Fin 4 → Fin 4 → GF8) (i j : Fin 4) : GF8 :=
  gf8Add (gf8Add (gf8Mul (A i 0) (B 0 j)) (gf8Mul (A i 1) (B 1 j)))
    (gf8Add (gf8Mul (A i 2) (B 2 j)) (gf8Mul (A i 3) (B 3 j)))

private def gf8OutMat (x y a b : GF8) : Fin 4 → Fin 4 → GF8 :=
  gf8MatMul (gf8MatMul (gf8UnipMat x y) (gf8WeylUnipWeylMat a b))
    (gf8UnipMat x (gf8Add y (gf8Pow x 5)))

private def gf8RowEq (A B : Fin 4 → Fin 4 → GF8) (i : Fin 4) : Bool :=
  (A i 0 == B i 0) && (A i 1 == B i 1) && (A i 2 == B i 2) && (A i 3 == B i 3)

private def gf8MatEq (A B : Fin 4 → Fin 4 → GF8) : Bool :=
  gf8RowEq A B 0 && gf8RowEq A B 1 && gf8RowEq A B 2 && gf8RowEq A B 3

private lemma gf8MatEq_iff (A B : Fin 4 → Fin 4 → GF8) :
    gf8MatEq A B = true ↔ ∀ i j : Fin 4, A i j = B i j := by
  refine ⟨fun h i j ↦ ?_, fun h ↦ by simp [gf8MatEq, gf8RowEq, h]⟩
  simp only [gf8MatEq, gf8RowEq, Bool.and_eq_true, beq_iff_eq] at h
  fin_cases i <;> fin_cases j <;> tauto

private lemma ofGF8_gf8UnipMat (a b : GF8) (i j : Fin 4) :
    ofGF8 (gf8UnipMat a b i j) = unipotentMatrix 1 (ofGF8 a) (ofGF8 b) i j := by
  fin_cases i <;> fin_cases j <;>
    simp [gf8UnipMat, unipotentMatrix_apply, ofGF8_zero, ofGF8_one, ofGF8_add, ofGF8_mul, ofGF8_pow]

private lemma ofGF8_gf8WeylUnipWeylMat (a b : GF8) (i j : Fin 4) :
    ofGF8 (gf8WeylUnipWeylMat a b i j) =
      ((weyl 1 * unipotent 1 (ofGF8 a) (ofGF8 b) * weyl 1 : GL (Fin 4) GF8Field) : Mat4) i j := by
  rw [weyl_unip_weyl_suzukiEight_matrix]
  fin_cases i <;> fin_cases j <;>
    simp [gf8WeylUnipWeylMat, ofGF8_zero, ofGF8_one, ofGF8_add, ofGF8_mul, ofGF8_pow]

private lemma ofGF8_gf8MatMul (A B : Fin 4 → Fin 4 → GF8) (i j : Fin 4) :
    ofGF8 (gf8MatMul A B i j) =
      (Matrix.of (fun r s ↦ ofGF8 (A r s)) * Matrix.of (fun r s ↦ ofGF8 (B r s))) i j := by
  simp only [gf8MatMul, ofGF8_add, ofGF8_mul, Matrix.mul_apply, Fin.sum_univ_four, Matrix.of_apply]
  ring

private lemma ofGF8_gf8OutMat (x y a b : GF8) (i j : Fin 4) :
    ofGF8 (gf8OutMat x y a b i j) =
      ((suzukiEightOuterConj (ofGF8 x) (ofGF8 y) (ofGF8 a) (ofGF8 b) :
        GL (Fin 4) GF8Field) : Mat4) i j := by
  rw [gf8OutMat, ofGF8_gf8MatMul, coe_suzukiEightOuterConj_gl, Units.val_mul, Units.val_mul,
    coe_unipotent, coe_unipotent, ← ofGF8_pow, ← ofGF8_add]
  have hL : Matrix.of (fun r s ↦
      ofGF8 (gf8MatMul (gf8UnipMat x y) (gf8WeylUnipWeylMat a b) r s)) =
      unipotentMatrix 1 (ofGF8 x) (ofGF8 y) *
        ((weyl 1 * unipotent 1 (ofGF8 a) (ofGF8 b) * weyl 1 : GL (Fin 4) GF8Field) : Mat4) := by
    ext r s
    rw [Matrix.of_apply, ofGF8_gf8MatMul]
    have h1 : Matrix.of (fun u v ↦ ofGF8 (gf8UnipMat x y u v)) =
        unipotentMatrix 1 (ofGF8 x) (ofGF8 y) := by ext u v; exact ofGF8_gf8UnipMat x y u v
    have h2 : Matrix.of (fun u v ↦ ofGF8 (gf8WeylUnipWeylMat a b u v)) =
        ((weyl 1 * unipotent 1 (ofGF8 a) (ofGF8 b) * weyl 1 : GL (Fin 4) GF8Field) : Mat4) := by
      ext u v; exact ofGF8_gf8WeylUnipWeylMat a b u v
    rw [h1, h2]
  have hR : Matrix.of (fun r s ↦ ofGF8 (gf8UnipMat x (gf8Add y (gf8Pow x 5)) r s)) =
      unipotentMatrix 1 (ofGF8 x) (ofGF8 (gf8Add y (gf8Pow x 5))) := by
    ext r s; exact ofGF8_gf8UnipMat x (gf8Add y (gf8Pow x 5)) r s
  rw [hL, hR]

private abbrev OutQuotIdx : Type := (Bool × Bool) × Fin 7 × (Bool × Bool)

private def outRep (q : OutQuotIdx) : Sz8 :=
  let p := inGF8OfIdx q.2
  suzukiEightOuterConj (ofGF8 (false, q.1.1, q.1.2)) 0 (ofGF8 p.1) (ofGF8 p.2)

private def checkOutTriple (q : OutQuotIdx) : Bool :=
  let x : GF8 := (false, q.1.1, q.1.2)
  let p := inGF8OfIdx q.2
  let M := gf8MatMul (gf8OutMat x gf8Zero p.1 (gf8Add p.2 (gf8Pow p.1 5)))
    (gf8UnipMat gf8One gf8One)
  let m03 := M 0 3
  let ar := gf8Pow (gf8Add (M 0 2) (M 1 3)) 3
  let xr := gf8Pow (gf8Mul (gf8Add (M 0 1) (M 2 3)) (gf8Pow ar 2)) 2
  let br := gf8Add (M 0 2) (gf8Mul m03 xr)
  let yr := gf8Mul (gf8Add (gf8Add (gf8Add (M 2 3) (gf8Mul (gf8Pow xr 5) m03))
    (gf8Mul (gf8Pow xr 4) (gf8Add (gf8Pow ar 5) br))) ar) (gf8Pow m03 6)
  isInGF8 (ar, br) && gf8MatEq M (gf8OutMat xr yr ar br)

private lemma checkOutTriple_iff (q : OutQuotIdx) :
    checkOutTriple q = true ↔ (outRep q)⁻¹ * suzukiEightUnip 1 1 ∈ suzukiEightClassOuter := by
  let x : GF8 := (false, q.1.1, q.1.2)
  let p := inGF8OfIdx q.2
  let bInv := gf8Add p.2 (gf8Pow p.1 5)
  let M := gf8MatMul (gf8OutMat x gf8Zero p.1 bInv) (gf8UnipMat gf8One gf8One)
  let m03 := M 0 3
  let ar := gf8Pow (gf8Add (M 0 2) (M 1 3)) 3
  let xr := gf8Pow (gf8Mul (gf8Add (M 0 1) (M 2 3)) (gf8Pow ar 2)) 2
  let br := gf8Add (M 0 2) (gf8Mul m03 xr)
  let yr := gf8Mul (gf8Add (gf8Add (gf8Add (M 2 3) (gf8Mul (gf8Pow xr 5) m03))
    (gf8Mul (gf8Pow xr 4) (gf8Add (gf8Pow ar 5) br))) ar) (gf8Pow m03 6)
  have hM_mat : ∀ i j : Fin 4, ofGF8 (M i j) =
      ((((outRep q)⁻¹ * suzukiEightUnip 1 1 : Sz8) : GL (Fin 4) GF8Field) : Mat4) i j :=
    fun i j ↦ by
      have hrep : (outRep q)⁻¹ =
          suzukiEightOuterConj (ofGF8 x) (ofGF8 gf8Zero) (ofGF8 p.1) (ofGF8 bInv) := by
        rw [outRep, suzukiEightOuterConj_inv, ofGF8_zero, ofGF8_add, ofGF8_pow]
      rw [hrep]
      simp only [M, ofGF8_gf8MatMul, Subgroup.coe_mul, Units.val_mul, coe_suzukiEightUnip,
        coe_unipotent]
      have hL : Matrix.of (fun r s ↦ ofGF8 (gf8OutMat x gf8Zero p.1 bInv r s)) =
          ((suzukiEightOuterConj (ofGF8 x) (ofGF8 gf8Zero) (ofGF8 p.1) (ofGF8 bInv) :
            GL (Fin 4) GF8Field) : Mat4) := by
        ext r s; exact ofGF8_gf8OutMat x gf8Zero p.1 bInv r s
      have hR : Matrix.of (fun r s ↦ ofGF8 (gf8UnipMat gf8One gf8One r s)) =
          unipotentMatrix 1 1 1 := by
        ext r s; rw [Matrix.of_apply, ofGF8_gf8UnipMat, ofGF8_one]
      rw [hL, hR]
  change (isInGF8 (ar, br) && gf8MatEq M (gf8OutMat xr yr ar br)) = true ↔ _
  rw [Bool.and_eq_true, isInGF8_iff, gf8MatEq_iff]
  refine ⟨fun ⟨⟨har, htr⟩, hmat⟩ ↦ ⟨ofGF8 xr, ofGF8 yr, ofGF8 ar, ofGF8 br, har, htr, ?_⟩,
    fun ⟨X, Y, A, B, hA, htr, hg⟩ ↦ ?_⟩
  · apply Subtype.ext; apply Matrix.GeneralLinearGroup.ext; intro i j
    rw [← hM_mat i j, hmat i j, ofGF8_gf8OutMat]
  · have hM_entry : ∀ i j : Fin 4, ofGF8 (M i j) =
        ((suzukiEightOuterConj X Y A B : GL (Fin 4) GF8Field) : Mat4) i j := fun i j ↦ by
      rw [hM_mat i j, hg]
    obtain ⟨hrec_a, hrec_x, hrec_b, hrec_y⟩ :=
      suzukiEightOuterConj_recover_coords (x := X) (y := Y) hA
    have har_eq : ofGF8 ar = A := by simp only [ar, ofGF8_pow, ofGF8_add, hM_entry]; exact hrec_a
    have hxr_eq : ofGF8 xr = X := by
      simp only [xr, ofGF8_pow, ofGF8_mul, ofGF8_add, har_eq, hM_entry]; exact hrec_x
    have hbr_eq : ofGF8 br = B := by
      simp only [br, m03, ofGF8_add, ofGF8_mul, hxr_eq, hM_entry]; exact hrec_b
    have hyr_eq : ofGF8 yr = Y := by
      simp only [yr, m03, ofGF8_mul, ofGF8_add, ofGF8_pow, har_eq, hxr_eq, hbr_eq, hM_entry]
      exact hrec_y
    refine ⟨⟨by rwa [har_eq], by rwa [har_eq, hbr_eq]⟩, fun i j ↦ bijective_ofGF8.1 ?_⟩
    rw [hM_entry i j, ofGF8_gf8OutMat, hxr_eq, hyr_eq, har_eq, hbr_eq]

private def centZ0 (z : Bool × GF8) : Sz8 := suzukiEightUnip (bitVal z.1) (ofGF8 z.2)

private lemma centZ0_conj_u11 (z : Bool × GF8) :
    centZ0 z * suzukiEightUnip 1 1 * (centZ0 z)⁻¹ = suzukiEightUnip 1 1 := by
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  rw [centZ0, suzukiEightUnip_inv, suzukiEightUnip_mul, suzukiEightUnip_mul]
  congr 1
  · cases z.1 <;> simp [bitVal, CharTwo.add_self_eq_zero]
  · cases z.1 <;> simp [bitVal, CharTwo.add_self_eq_zero]
    · linear_combination ofGF8 z.2 * htwo
    · linear_combination (ofGF8 z.2 + 1) * htwo

private lemma centZ0_conj_fiberOutSet_iff (z : Bool × GF8) (g : Sz8) :
    (centZ0 z * g * (centZ0 z)⁻¹)⁻¹ * suzukiEightUnip 1 1 ∈ suzukiEightClassOuter ↔
      g⁻¹ * suzukiEightUnip 1 1 ∈ suzukiEightClassOuter := by
  have h1 : (centZ0 z * g * (centZ0 z)⁻¹)⁻¹ * suzukiEightUnip 1 1 =
      centZ0 z * (g⁻¹ * suzukiEightUnip 1 1) * (centZ0 z)⁻¹ := by
    calc
      (centZ0 z * g * (centZ0 z)⁻¹)⁻¹ * suzukiEightUnip 1 1 =
          (centZ0 z * g⁻¹ * (centZ0 z)⁻¹) *
            (centZ0 z * suzukiEightUnip 1 1 * (centZ0 z)⁻¹) := by
            rw [centZ0_conj_u11]; group
      _ = centZ0 z * (g⁻¹ * suzukiEightUnip 1 1) * (centZ0 z)⁻¹ := by group
  rw [h1]
  refine ⟨fun ⟨x, y, a, b, ha, htr, hg⟩ ↦ ?_, fun ⟨x, y, a, b, ha, htr, hg⟩ ↦ ?_⟩
  · let c := bitVal z.1
    let d := ofGF8 z.2 + c ^ 5
    have hinv : (centZ0 z)⁻¹ = suzukiEightUnip c d := suzukiEightUnip_inv c (ofGF8 z.2)
    refine ⟨c + x, d + y + c * x ^ 4, a, b, ha, htr, ?_⟩
    calc
      g⁻¹ * suzukiEightUnip 1 1 =
          (centZ0 z)⁻¹ * (centZ0 z * (g⁻¹ * suzukiEightUnip 1 1) * (centZ0 z)⁻¹) *
            centZ0 z := by group
      _ = suzukiEightUnip c d * suzukiEightOuterConj x y a b *
            (suzukiEightUnip c d)⁻¹ := by rw [hg, ← hinv]; group
      _ = suzukiEightOuterConj (c + x) (d + y + c * x ^ 4) a b := by
            rw [suzukiEightOuterConj_def, suzukiEightOuterConj_def, ← suzukiEightUnip_mul]; group
  · refine ⟨bitVal z.1 + x, ofGF8 z.2 + y + bitVal z.1 * x ^ 4, a, b, ha, htr, ?_⟩
    rw [centZ0, hg, suzukiEightOuterConj_def, suzukiEightOuterConj_def, ← suzukiEightUnip_mul]
    group

private def shiftPairEquiv : ((Bool × GF8) × (Bool × Bool)) ≃ (GF8 × GF8) where
  toFun := fun ⟨⟨b, d⟩, u⟩ ↦
    let x' : GF8 := (false, u.1, u.2)
    let eps : GF8 := if b then gf8One else gf8Zero
    (gf8Add eps x', gf8Add d (gf8Mul eps (gf8Pow x' 4)))
  invFun := fun ⟨x, y⟩ ↦
    let x' : GF8 := (false, x.2.1, x.2.2)
    let eps : GF8 := if x.1 then gf8One else gf8Zero
    ((x.1, gf8Add y (gf8Mul eps (gf8Pow x' 4))), (x.2.1, x.2.2))
  left_inv := fun p ↦ by revert p; decide
  right_inv := fun p ↦ by revert p; decide

private lemma centZ0_conj_outRep (z : Bool × GF8) (q : OutQuotIdx) :
    centZ0 z * outRep q * (centZ0 z)⁻¹ =
      (equivClassOutSet ((shiftPairEquiv (z, q.1), q.2)) : Sz8) := by
  let eps : GF8 := if z.1 then gf8One else gf8Zero
  have heps : ofGF8 eps = bitVal z.1 := by
    rcases z with ⟨b, d⟩
    cases b <;> simp [eps, bitVal, ofGF8_zero, ofGF8_one]
  have hrhs : (equivClassOutSet ((shiftPairEquiv (z, q.1), q.2)) : Sz8) =
      suzukiEightOuterConj (ofGF8 (gf8Add eps (false, q.1.1, q.1.2)))
        (ofGF8 (gf8Add z.2 (gf8Mul eps (gf8Pow (false, q.1.1, q.1.2) 4))))
        (ofGF8 (inGF8OfIdx q.2).1) (ofGF8 (inGF8OfIdx q.2).2) := rfl
  rw [hrhs, centZ0, outRep, suzukiEightOuterConj_def, suzukiEightOuterConj_def]
  rw [← heps, ofGF8_add, ofGF8_add, ofGF8_mul, ofGF8_pow, ← ofGF8_zero]
  have hmul : suzukiEightUnip (ofGF8 eps) (ofGF8 z.2) *
      suzukiEightUnip (ofGF8 (false, q.1.1, q.1.2)) (ofGF8 gf8Zero) =
      suzukiEightUnip (ofGF8 eps + ofGF8 (false, q.1.1, q.1.2))
        (ofGF8 z.2 + ofGF8 eps * (ofGF8 (false, q.1.1, q.1.2)) ^ 4) := by
    rw [suzukiEightUnip_mul, ofGF8_zero, add_zero]
  rw [← hmul]; group

private lemma natCard_fiberOutSet : Nat.card ↥fiberOutSet = 96 := by
  let e : ((Bool × GF8) × {q : OutQuotIdx // checkOutTriple q = true}) ≃ ↥fiberOutSet :=
    { toFun := fun ⟨z, ⟨q, hq⟩⟩ ↦
        ⟨centZ0 z * outRep q * (centZ0 z)⁻¹, by
          have hmem : centZ0 z * outRep q * (centZ0 z)⁻¹ ∈ suzukiEightClassOuter := by
            rw [centZ0_conj_outRep]; exact (equivClassOutSet _).2
          exact ⟨hmem, (centZ0_conj_fiberOutSet_iff z (outRep q)).mpr
            ((checkOutTriple_iff q).mp hq)⟩⟩
      invFun := fun ⟨g, hg1, hg2⟩ ↦
        let pre := equivClassOutSet.symm ⟨g, hg1⟩
        let zi := shiftPairEquiv.symm pre.1
        let q : OutQuotIdx := (zi.2, pre.2)
        have hconj : centZ0 zi.1 * outRep q * (centZ0 zi.1)⁻¹ = g := by
          rw [centZ0_conj_outRep]
          change (equivClassOutSet (shiftPairEquiv (shiftPairEquiv.symm pre.1), pre.2) : Sz8) = g
          rw [shiftPairEquiv.apply_symm_apply]
          exact congrArg Subtype.val (equivClassOutSet.apply_symm_apply ⟨g, hg1⟩)
        ⟨zi.1, ⟨q, (checkOutTriple_iff q).mpr
          ((centZ0_conj_fiberOutSet_iff zi.1 (outRep q)).mp (by rw [hconj]; exact hg2))⟩⟩
      left_inv := fun ⟨z, ⟨q, _⟩⟩ ↦ by
        have h1 : equivClassOutSet.symm ⟨centZ0 z * outRep q * (centZ0 z)⁻¹,
            by rw [centZ0_conj_outRep]; exact (equivClassOutSet _).2⟩ =
            (shiftPairEquiv (z, q.1), q.2) :=
          equivClassOutSet.injective (Subtype.ext (by
            rw [equivClassOutSet.apply_symm_apply]
            exact centZ0_conj_outRep z q))
        ext1
        · dsimp only; rw [h1]
          exact congrArg Prod.fst (shiftPairEquiv.symm_apply_apply (z, q.1))
        · apply Subtype.ext; dsimp only; rw [h1]
          exact Prod.ext (congrArg Prod.snd (shiftPairEquiv.symm_apply_apply (z, q.1))) rfl
      right_inv := fun ⟨g, hg1, _⟩ ↦ by
        apply Subtype.ext; dsimp only; rw [centZ0_conj_outRep]
        let pre := equivClassOutSet.symm ⟨g, hg1⟩
        change (equivClassOutSet (shiftPairEquiv (shiftPairEquiv.symm pre.1), pre.2) : Sz8) = g
        rw [shiftPairEquiv.apply_symm_apply]
        exact congrArg Subtype.val (equivClassOutSet.apply_symm_apply ⟨g, hg1⟩) }
  have hquot : Nat.card {q : OutQuotIdx // checkOutTriple q = true} = 6 := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]; decide
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod, hquot]; simp

private lemma natCard_fiberBaseSet : Nat.card ↥fiberBaseSet = 108 := by
  classical
  rw [fiberBaseSet_eq_union, Nat.card_congr (Equiv.Set.union disjoint_fiberInSet_fiberOutSet),
    Nat.card_sum, natCard_fiberInSet, natCard_fiberOutSet]

private def mkFin3Tuple (a b c : Sz8) : Fin 3 → Sz8
  | 0 => a
  | 1 => b
  | 2 => c

/-- Exactly $196{,}560$ triples $(g_1, g_2, g_3)$ in `suzukiEightOrderFourClass` satisfy
$g_1 g_2 g_3 = 1$ ($\alpha_{C, 3} = 196{,}560$). -/
theorem prodOneTupleCount_suzukiEightOrderFourClass_three :
    prodOneTupleCount suzukiEightOrderFourClass 3 = 196560 := by
  rw [prodOneTupleCount_def]
  let hOf : ↥suzukiEightOrderFourClass.carrier → Sz8 := fun c ↦
    (mem_suzukiEightOrderFourClass_iff.mp c.2).choose
  have hhOf : ∀ c : ↥suzukiEightOrderFourClass.carrier,
      hOf c * suzukiEightElem * (hOf c)⁻¹ = c.1 :=
    fun c ↦ (mem_suzukiEightOrderFourClass_iff.mp c.2).choose_spec
  have hprod3 : ∀ t : Fin 3 → Sz8, (List.ofFn t).prod = 1 ↔ t 1 = (t 0)⁻¹ * (t 2)⁻¹ := fun t ↦ by
    have hl : (List.ofFn t).prod = t 0 * (t 1 * t 2) := by
      simp [List.ofFn_succ]
    rw [hl]
    exact ⟨fun h ↦ by
        calc
          t 1 = (t 0)⁻¹ * (t 0 * (t 1 * t 2)) * (t 2)⁻¹ := by group
          _ = (t 0)⁻¹ * 1 * (t 2)⁻¹ := by rw [h]
          _ = (t 0)⁻¹ * (t 2)⁻¹ := by group,
      fun h ↦ by rw [h]; group⟩
  have hfib : ∀ (c : ↥suzukiEightOrderFourClass.carrier) (x : Sz8),
      ((hOf c * x * (hOf c)⁻¹)⁻¹ * c.1⁻¹ ∈ suzukiEightOrderFourClass.carrier) ↔
        x⁻¹ * suzukiEightUnip 1 1 ∈ suzukiEightOrderFourClass.carrier := fun c x ↦ by
    have hc_inv : c.1⁻¹ = hOf c * suzukiEightUnip 1 1 * (hOf c)⁻¹ := by
      calc
        c.1⁻¹ = (hOf c * suzukiEightElem * (hOf c)⁻¹)⁻¹ := by rw [hhOf c]
        _ = hOf c * suzukiEightElem⁻¹ * (hOf c)⁻¹ := by group
        _ = hOf c * suzukiEightUnip 1 1 * (hOf c)⁻¹ := by rw [suzukiEightElem_inv]
    have hmul : (hOf c * x * (hOf c)⁻¹)⁻¹ * c.1⁻¹ =
        hOf c * (x⁻¹ * suzukiEightUnip 1 1) * (hOf c)⁻¹ := by
      rw [hc_inv]; group
    rw [hmul, conj_mem_suzukiEightOrderFourClass_iff]
  let e : (↥suzukiEightOrderFourClass.carrier × ↥fiberBaseSet) ≃
      {t : Fin 3 → Sz8 //
        (∀ i, t i ∈ suzukiEightOrderFourClass.carrier) ∧ (List.ofFn t).prod = 1} :=
    { toFun := fun ⟨c, ⟨x, hx1, hx2⟩⟩ ↦
        let g0 := hOf c * x * (hOf c)⁻¹
        ⟨mkFin3Tuple g0 (g0⁻¹ * c.1⁻¹) c.1, ⟨fun i ↦ by
          fin_cases i
          · exact (conj_mem_suzukiEightOrderFourClass_iff (hOf c) x).mpr hx1
          · exact (hfib c x).mpr hx2
          · exact c.2,
          (hprod3 _).mpr rfl⟩⟩
      invFun := fun ⟨t, htC, hp⟩ ↦
        let c : ↥suzukiEightOrderFourClass.carrier := ⟨t 2, htC 2⟩
        let x : Sz8 := (hOf c)⁻¹ * t 0 * hOf c
        ⟨c, ⟨x, by
          have hcx : hOf c * x * (hOf c)⁻¹ = t 0 := by simp only [x]; group
          refine ⟨(conj_mem_suzukiEightOrderFourClass_iff (hOf c) x).mp (by rw [hcx]; exact htC 0),
            (hfib c x).mp ?_⟩
          rw [hcx, ← (hprod3 t).mp hp]; exact htC 1⟩⟩
      left_inv := fun ⟨c, ⟨x, _, _⟩⟩ ↦ by
        refine Prod.ext rfl (Subtype.ext ?_)
        change (hOf c)⁻¹ * (hOf c * x * (hOf c)⁻¹) * hOf c = x
        group
      right_inv := fun ⟨t, htC, hp⟩ ↦ by
        apply Subtype.ext; funext i
        let c : ↥suzukiEightOrderFourClass.carrier := ⟨t 2, htC 2⟩
        have h0 : hOf c * ((hOf c)⁻¹ * t 0 * hOf c) * (hOf c)⁻¹ = t 0 := by group
        fin_cases i
        · exact h0
        · change (hOf c * ((hOf c)⁻¹ * t 0 * hOf c) * (hOf c)⁻¹)⁻¹ * (t 2)⁻¹ = t 1
          rw [h0, ← (hprod3 t).mp hp]
        · rfl }
  rw [← Nat.card_congr e, Nat.card_prod, natCard_suzukiEightOrderFourClass, natCard_fiberBaseSet]

/-! ### Generalized order $o_{\bullet}(g) = 3 \nmid |\mathrm{Sz}(8)|$ -/

/-- Every element $g$ in the conjugacy class `suzukiEightOrderFourClass` of $\mathrm{Sz}(8)$ has
generalized order $o_{\bullet}(g) = 3$. -/
theorem generalizedOrder_mem_suzukiEightOrderFourClass {g : ↥(TauCeti.suzukiGroup 1)}
    (hg : g ∈ suzukiEightOrderFourClass.carrier) : Group.generalizedOrder g = 3 := by
  have hleast := isLeast_prodOneTupleCount_pos_generalizedOrder hg
  refine le_antisymm (hleast.2 ⟨by decide, ?_⟩) ?_
  · rw [prodOneTupleCount_suzukiEightOrderFourClass_three]; decide
  · obtain ⟨h1, hpos⟩ := hleast.1
    by_contra! hlt
    rcases (by omega : Group.generalizedOrder g = 1 ∨ Group.generalizedOrder g = 2) with h_eq | h_eq
    · rw [h_eq, prodOneTupleCount_suzukiEightOrderFourClass_one] at hpos; exact lt_irrefl 0 hpos
    · rw [h_eq, prodOneTupleCount_suzukiEightOrderFourClass_two] at hpos; exact lt_irrefl 0 hpos

/-- The generalized order of `suzukiEightElem` in $\mathrm{Sz}(8)$ is $3$. -/
@[simp]
theorem generalizedOrder_suzukiEightElem : Group.generalizedOrder suzukiEightElem = 3 :=
  generalizedOrder_mem_suzukiEightOrderFourClass suzukiEightElem_mem_suzukiEightOrderFourClass

/-- In $\mathrm{Sz}(8)$, the generalized order of `suzukiEightElem` ($3$) does not divide the
group order ($29{,}120$). -/
theorem not_generalizedOrder_dvd_natCard_suzukiGroup_one :
    ¬ (Group.generalizedOrder suzukiEightElem ∣ Nat.card ↥(TauCeti.suzukiGroup 1)) := by
  rw [generalizedOrder_suzukiEightElem, natCard_suzukiGroup_one]; decide

/-- There exists a finite group $G$ and an element $x \in G$ whose generalized order
$o_{\bullet}(x)$ does not divide $|G|$. -/
theorem exists_finite_group_not_generalizedOrder_dvd_natCard :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (x : G),
      ¬ (Group.generalizedOrder x ∣ Nat.card G) :=
  ⟨↥(TauCeti.suzukiGroup 1), inferInstance, inferInstance, suzukiEightElem,
    not_generalizedOrder_dvd_natCard_suzukiGroup_one⟩

end

end Papers.arxiv_2302_09589
