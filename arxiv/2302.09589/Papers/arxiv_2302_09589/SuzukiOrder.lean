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

public import Papers.arxiv_2302_09589.Basic
public import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Generated

import Mathlib.Tactic.Group
import TauCeti.GroupTheory.SpecificGroups.CFSG.Suzuki.Simple

/-!
# Order, Conjugacy Class $C$, and Low-Degree Tuple Counts in $\mathrm{Sz}(8)$

This module establishes the group order $|\mathrm{Sz}(8)| = 29{,}120$ via the Bruhat decomposition
of `↥(TauCeti.suzukiGroup 1)`, constructs the order-$4$ unipotent element $u(1, 0)$
(`suzukiEightElem`) and its conjugacy class $C$ (`suzukiEightOrderFourClass`), decomposes $C$ into
its $28$ upper-triangular elements and $1{,}792$ double-coset elements ($|C| = 1{,}820$), and
proves $\alpha_{C, 1} = 0$ and $\alpha_{C, 2} = 0$.

## Main declarations

* `Papers.arxiv_2302_09589.natCard_suzukiGroup_one`: $|\mathrm{Sz}(8)| = 29{,}120$.
* `Papers.arxiv_2302_09589.suzukiEightElem`, `Papers.arxiv_2302_09589.orderOf_suzukiEightElem`:
  the unipotent element $u(1, 0) \in \mathrm{Sz}(8)$ of ordinary order $4$.
* `Papers.arxiv_2302_09589.suzukiEightOrderFourClass`,
  `Papers.arxiv_2302_09589.suzukiEightElem_mem_suzukiEightOrderFourClass`,
  `Papers.arxiv_2302_09589.natCard_suzukiEightOrderFourClass`: the conjugacy class $C$ of
  $u(1, 0)$ has cardinality $1{,}820$.
* `Papers.arxiv_2302_09589.prodOneTupleCount_suzukiEightOrderFourClass_one` and
  `Papers.arxiv_2302_09589.prodOneTupleCount_suzukiEightOrderFourClass_two`: $\alpha_{C, 1} = 0$
  and $\alpha_{C, 2} = 0$.

## Source correspondence

Citing `main.tex` (`arXiv:2302.09589v1`):

* Section 3,  (lines 283–291): conjugacy class $C$ in
  $\mathrm{Sz}(8)$ with $\alpha_{C, 1} = \alpha_{C, 2} = 0$.
-/

public section

namespace Papers.arxiv_2302_09589

noncomputable section

open TauCeti.Suzuki

/-! ### Field arithmetic over $\mathbb{F}_8$ and Bruhat order of $\mathrm{Sz}(8)$ -/

private abbrev GF8Field : Type := GaloisField 2 (2 * 1 + 1)
private abbrev Mat4 : Type := Matrix (Fin 4) (Fin 4) GF8Field
private abbrev Sz8 : Type := ↥(TauCeti.suzukiGroup 1)

private lemma natCard_galoisField_two_three : Nat.card (GaloisField 2 (2 * 1 + 1)) = 8 :=
  GaloisField.card 2 3 (by decide)

private lemma pow_eight_galoisField_two_three (x : GaloisField 2 (2 * 1 + 1)) : x ^ 8 = x := by
  cases nonempty_fintype GF8Field
  have hcard : Fintype.card GF8Field = 8 :=
    Nat.card_eq_fintype_card.symm.trans natCard_galoisField_two_three
  simpa [hcard] using FiniteField.pow_card x

private lemma pow_seven_of_ne_zero_galoisField_two_three {x : GaloisField 2 (2 * 1 + 1)}
    (hx : x ≠ 0) : x ^ 7 = 1 := by
  apply mul_right_cancel₀ hx; rw [← pow_succ, pow_eight_galoisField_two_three, one_mul]
private lemma natCard_gf8Units : Nat.card GF8Fieldˣ = 7 := by
  classical
  let e : Unit ⊕ GF8Fieldˣ ≃ GF8Field :=
    { toFun := Sum.elim (fun _ ↦ 0) (fun u ↦ (u : GF8Field))
      invFun := fun x ↦ if hx : x = 0 then Sum.inl () else Sum.inr (Units.mk0 x hx)
      left_inv := by rintro (_ | u) <;> simp [Units.ne_zero]
      right_inv := fun x ↦ by by_cases hx : x = 0 <;> simp [hx] }
  have hsum : Nat.card (Unit ⊕ GF8Fieldˣ) = 8 :=
    (Nat.card_congr e).trans natCard_galoisField_two_three
  rw [Nat.card_sum, Nat.card_unique] at hsum; omega

/-- The unipotent element $u(a, b) \in \mathrm{Sz}(8)$ for $a, b \in \mathbb{F}_8$. -/
@[expose] def suzukiEightUnip (a b : GaloisField 2 (2 * 1 + 1)) : ↥(TauCeti.suzukiGroup 1) :=
  ⟨unipotent 1 a b, unipotent_mem_suzukiGroup a b⟩
private def mkT (κ : GF8Fieldˣ) : Sz8 := ⟨torus 1 κ, torus_mem_suzukiGroup 1 κ⟩
/-- Coercion of `suzukiEightUnip a b` to $\mathrm{GL}_4(\mathbb{F}_8)$. -/
theorem coe_suzukiEightUnip (a b : GaloisField 2 (2 * 1 + 1)) :
    (suzukiEightUnip a b : GL (Fin 4) (GaloisField 2 (2 * 1 + 1))) = unipotent 1 a b := rfl
/-- The unipotent element $u(0, 0)$ is the identity in $\mathrm{Sz}(8)$. -/
theorem suzukiEightUnip_zero_zero : suzukiEightUnip 0 0 = 1 := Subtype.ext (unipotent_zero_zero 1)
/-- Multiplication law $u(a, b) u(c, d) = u(a + c, b + d + a c^4)$ in $\mathrm{Sz}(8)$. -/
theorem suzukiEightUnip_mul (a b c d : GaloisField 2 (2 * 1 + 1)) :
    suzukiEightUnip a b * suzukiEightUnip c d = suzukiEightUnip (a + c) (b + d + a * c ^ 4) :=
  Subtype.ext (unipotent_mul_unipotent 1 a b c d)
/-- Inversion formula $u(a, b)^{-1} = u(a, b + a^5)$ in $\mathrm{Sz}(8)$. -/
theorem suzukiEightUnip_inv (a b : GaloisField 2 (2 * 1 + 1)) :
    (suzukiEightUnip a b)⁻¹ = suzukiEightUnip a (b + a ^ 5) := by
  apply Subtype.ext; change (unipotent 1 a b)⁻¹ = unipotent 1 a (b + a ^ 5)
  rw [unipotent_inv]; congr 1; ring
/-- Injectivity of the unipotent parameterization $(a, b) \mapsto u(a, b)$ on $\mathrm{Sz}(8)$. -/
theorem suzukiEightUnip_inj {a b c d : GaloisField 2 (2 * 1 + 1)} :
    suzukiEightUnip a b = suzukiEightUnip c d ↔ a = c ∧ b = d := by
  rw [Subtype.ext_iff, coe_suzukiEightUnip, coe_suzukiEightUnip, unipotent_inj]

private lemma weylOf_one_inv : (weylOf 1)⁻¹ = weylOf 1 := Subtype.ext (weyl_inv 1)
private lemma weyl_mul_torus_mul_weyl_one (κ : GF8Fieldˣ) :
    weyl 1 * torus 1 κ * weyl 1 = torus 1 κ⁻¹ := by
  apply Matrix.GeneralLinearGroup.ext; intro i j
  simp only [Units.val_mul, coe_weyl, coe_torus]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, weylMatrix_apply, torusMatrix_apply,
      Matrix.diagonal_apply, inv_pow] <;> ring
private lemma natCard_unipotentSubgroupOf_one : Nat.card ↥(unipotentSubgroupOf 1) = 64 := by
  let f : GF8Field × GF8Field → ↥(unipotentSubgroupOf 1) := fun p ↦
    ⟨suzukiEightUnip p.1 p.2,
      Subgroup.mem_subgroupOf.mpr (mem_unipotentSubgroup.mpr ⟨p.1, p.2, rfl⟩)⟩
  have hf : Function.Bijective f := ⟨fun p q h ↦ by
      obtain ⟨h1, h2⟩ := suzukiEightUnip_inj.mp (Subtype.ext_iff.mp h); exact Prod.ext h1 h2,
    fun u ↦ by
      obtain ⟨a, b, hab⟩ := mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp u.2)
      exact ⟨(a, b), Subtype.ext (Subtype.ext hab)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, natCard_galoisField_two_three]
private lemma torus_mul_unipotent_entry_zero_zero (κ : GF8Fieldˣ) (a b : GF8Field) :
    ((torus 1 κ * unipotent 1 a b : GL (Fin 4) GF8Field) : Mat4) 0 0 = (κ : GF8Field) := by
  simp [Units.val_mul, coe_torus, coe_unipotent, Matrix.mul_apply, torusMatrix_apply,
    unipotentMatrix_apply, Matrix.diagonal_apply]
private lemma torus_mul_unipotent_entry_zero_three (κ : GF8Fieldˣ) (a b : GF8Field) :
    ((torus 1 κ * unipotent 1 a b : GL (Fin 4) GF8Field) : Mat4) 0 3 = 0 := by
  simp [Units.val_mul, coe_torus, coe_unipotent, Matrix.mul_apply, torusMatrix_apply,
    unipotentMatrix_apply, Matrix.diagonal_apply]
private lemma natCard_borelSubgroupOf_one : Nat.card ↥(borelSubgroupOf 1) = 448 := by
  let f : GF8Fieldˣ × GF8Field × GF8Field → ↥(borelSubgroupOf 1) := fun ⟨κ, a, b⟩ ↦
    ⟨mkT κ * suzukiEightUnip a b,
      Subgroup.mem_subgroupOf.mpr (mem_borelSubgroup.mpr ⟨κ, a, b, rfl⟩)⟩
  have hf : Function.Bijective f := ⟨fun ⟨κ₁, a₁, b₁⟩ ⟨κ₂, a₂, b₂⟩ h ↦ by
      have hgl : torus 1 κ₁ * unipotent 1 a₁ b₁ = torus 1 κ₂ * unipotent 1 a₂ b₂ :=
        Subtype.ext_iff.mp (Subtype.ext_iff.mp h)
      have h00 := congrArg (fun g : GL (Fin 4) GF8Field ↦ (g : Mat4) 0 0) hgl
      rw [torus_mul_unipotent_entry_zero_zero, torus_mul_unipotent_entry_zero_zero] at h00
      cases Units.ext h00; obtain ⟨rfl, rfl⟩ := (unipotent_inj 1).mp (mul_left_cancel hgl); rfl,
    fun x ↦ by
      obtain ⟨κ, a, b, hκ⟩ := mem_borelSubgroup.mp (Subgroup.mem_subgroupOf.mp x.2)
      exact ⟨(κ, a, b), Subtype.ext (Subtype.ext hκ)⟩⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_prod, Nat.card_prod,
    natCard_gf8Units, natCard_galoisField_two_three]
private lemma weylOf_one_notMem_borelSubgroupOf : weylOf 1 ∉ borelSubgroupOf 1 := by
  intro hw; obtain ⟨κ, a, b, hgl⟩ := mem_borelSubgroup.mp (Subgroup.mem_subgroupOf.mp hw)
  have h03 := congrArg (fun g : GL (Fin 4) GF8Field ↦ (g : Mat4) 0 3) hgl
  rw [torus_mul_unipotent_entry_zero_three] at h03; simp [coe_weyl, weylMatrix_apply] at h03
private lemma exists_unip_weyl_borel_of_mem_doubleCoset {g : Sz8}
    (hg : g ∈ DoubleCoset.doubleCoset (weylOf 1) (borelSubgroupOf 1) (borelSubgroupOf 1)) :
    ∃ (u : ↥(unipotentSubgroupOf 1)) (b : ↥(borelSubgroupOf 1)),
      (u : Sz8) * weylOf 1 * (b : Sz8) = g := by
  obtain ⟨b₁, hb₁, b₂, hb₂, rfl⟩ := DoubleCoset.mem_doubleCoset.mp hg
  obtain ⟨κ, a, c, h₁⟩ := mem_borelSubgroup.mp (Subgroup.mem_subgroupOf.mp hb₁)
  let a' : GF8Field := (κ : GF8Field) ^ 4 / (κ : GF8Field) ^ 2 * a
  let c' : GF8Field := c / (κ : GF8Field) ^ 4
  have hcomm : torus 1 κ * unipotent 1 a c = unipotent 1 a' c' * torus 1 κ := by
    calc
      torus 1 κ * unipotent 1 a c =
          (torus 1 κ * unipotent 1 a c * (torus 1 κ)⁻¹) * torus 1 κ := by group
      _ = unipotent 1 a' c' * torus 1 κ := by rw [torus_mul_unipotent_mul_torus_inv]; rfl
  have htw : torus 1 κ * weyl 1 = weyl 1 * torus 1 κ⁻¹ := by
    rw [← weyl_mul_torus_mul_weyl_one, ← mul_assoc, ← mul_assoc, weyl_mul_weyl]; simp
  refine ⟨⟨suzukiEightUnip a' c',
      Subgroup.mem_subgroupOf.mpr (mem_unipotentSubgroup.mpr ⟨a', c', rfl⟩)⟩,
    ⟨mkT κ⁻¹ * b₂, (borelSubgroupOf 1).mul_mem
      (Subgroup.mem_subgroupOf.mpr (mem_borelSubgroup.mpr
        ⟨κ⁻¹, 0, 0, by rw [unipotent_zero_zero]; exact mul_one (torus 1 κ⁻¹)⟩)) hb₂⟩,
    Subtype.ext ?_⟩
  change unipotent 1 a' c' * weyl 1 * (torus 1 κ⁻¹ * (b₂ : GL (Fin 4) GF8Field)) =
    (b₁ : GL (Fin 4) GF8Field) * weyl 1 * (b₂ : GL (Fin 4) GF8Field)
  rw [← h₁, hcomm]
  calc
    unipotent 1 a' c' * weyl 1 * (torus 1 κ⁻¹ * (b₂ : GL (Fin 4) GF8Field)) =
        unipotent 1 a' c' * (weyl 1 * torus 1 κ⁻¹) * (b₂ : GL (Fin 4) GF8Field) := by group
    _ = unipotent 1 a' c' * torus 1 κ * weyl 1 * (b₂ : GL (Fin 4) GF8Field) := by rw [← htw]; group

/-- The Suzuki simple group $\mathrm{Sz}(8)$, represented as `↥(TauCeti.suzukiGroup 1)`, has
cardinality $29{,}120$. -/
theorem natCard_suzukiGroup_one : Nat.card ↥(TauCeti.suzukiGroup 1) = 29120 := by
  let f : ↥(borelSubgroupOf 1) ⊕ (↥(unipotentSubgroupOf 1) × ↥(borelSubgroupOf 1)) → Sz8 :=
    Sum.elim (fun b ↦ (b : Sz8)) (fun p ↦ (p.1 : Sz8) * weylOf 1 * (p.2 : Sz8))
  have hu_le_b : ∀ u : ↥(unipotentSubgroupOf 1), (u : Sz8) ∈ borelSubgroupOf 1 := fun u ↦
    Subgroup.mem_subgroupOf.mpr
      (unipotentSubgroup_le_borelSubgroup 1 (Subgroup.mem_subgroupOf.mp u.2))
  have hdisj : ∀ (u : ↥(unipotentSubgroupOf 1)) (b₁ b₂ : ↥(borelSubgroupOf 1)),
      (u : Sz8) * weylOf 1 * (b₁ : Sz8) ≠ (b₂ : Sz8) := fun u b₁ b₂ h ↦ by
    have hw : weylOf 1 = (u : Sz8)⁻¹ * (b₂ : Sz8) * (b₁ : Sz8)⁻¹ := by rw [← h]; group
    exact weylOf_one_notMem_borelSubgroupOf (hw ▸ (borelSubgroupOf 1).mul_mem
      ((borelSubgroupOf 1).mul_mem ((borelSubgroupOf 1).inv_mem (hu_le_b u)) b₂.2)
      ((borelSubgroupOf 1).inv_mem b₁.2))
  have hf : Function.Bijective f := by
    refine ⟨?_, fun g ↦ ?_⟩
    · rintro (b₁ | ⟨u₁, b₁⟩) (b₂ | ⟨u₂, b₂⟩) h
      · exact congrArg Sum.inl (Subtype.ext h)
      · exact False.elim (hdisj u₂ b₂ b₁ h.symm)
      · exact False.elim (hdisj u₁ b₁ b₂ h)
      · change (u₁ : Sz8) * weylOf 1 * (b₁ : Sz8) = (u₂ : Sz8) * weylOf 1 * (b₂ : Sz8) at h
        have h1 : ((u₂ : Sz8)⁻¹ * (u₁ : Sz8)) * weylOf 1 =
            weylOf 1 * ((b₂ : Sz8) * (b₁ : Sz8)⁻¹) := by
          calc
            ((u₂ : Sz8)⁻¹ * (u₁ : Sz8)) * weylOf 1 =
                (u₂ : Sz8)⁻¹ * ((u₁ : Sz8) * weylOf 1 * (b₁ : Sz8)) * (b₁ : Sz8)⁻¹ := by group
            _ = (u₂ : Sz8)⁻¹ * ((u₂ : Sz8) * weylOf 1 * (b₂ : Sz8)) * (b₁ : Sz8)⁻¹ := by rw [h]
            _ = weylOf 1 * ((b₂ : Sz8) * (b₁ : Sz8)⁻¹) := by group
        have hconj : weylOf 1 * ((u₂ : Sz8)⁻¹ * (u₁ : Sz8)) * weylOf 1 =
            (b₂ : Sz8) * (b₁ : Sz8)⁻¹ := by
          rw [mul_assoc (weylOf 1), h1, ← mul_assoc, weylOf_mul_weylOf]; simp
        have hu_mem : (u₂ : Sz8)⁻¹ * (u₁ : Sz8) ∈ unipotentSubgroupOf 1 :=
          (unipotentSubgroupOf 1).mul_mem ((unipotentSubgroupOf 1).inv_mem u₂.2) u₁.2
        obtain ⟨a, c, hac⟩ := mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp hu_mem)
        have hb_mem : weylOf 1 * ((u₂ : Sz8)⁻¹ * (u₁ : Sz8)) * weylOf 1 ∈ borelSubgroupOf 1 := by
          rw [hconj]; exact (borelSubgroupOf 1).mul_mem b₂.2 ((borelSubgroupOf 1).inv_mem b₁.2)
        have hgl_mem : weyl 1 * unipotent 1 a c * weyl 1 ∈ borelSubgroup 1 := by
          simpa [hac] using Subgroup.mem_subgroupOf.mp hb_mem
        obtain ⟨rfl, rfl⟩ := (weyl_mul_unipotent_mul_weyl_mem_borelSubgroup_iff 1).mp hgl_mem
        have hu_one : (u₂ : Sz8)⁻¹ * (u₁ : Sz8) = 1 := Subtype.ext (by simpa using hac.symm)
        have hu_eq : u₁ = u₂ := Subtype.ext (eq_of_inv_mul_eq_one hu_one).symm
        subst hu_eq; rw [Subtype.ext (mul_left_cancel h)]
    · rcases mem_borelSubgroupOf_or_mem_doubleCoset 1 (by decide) g with hb | hdc
      · exact ⟨Sum.inl ⟨g, hb⟩, rfl⟩
      · obtain ⟨u, b, hub⟩ := exists_unip_weyl_borel_of_mem_doubleCoset hdc
        exact ⟨Sum.inr (u, b), hub⟩
  rw [← Nat.card_congr (Equiv.ofBijective f hf), Nat.card_sum, Nat.card_prod,
    natCard_borelSubgroupOf_one, natCard_unipotentSubgroupOf_one]

/-! ### Field trace and the conjugacy class $C$ of $u(1, 0)$ -/

/-- The absolute Frobenius trace $\mathrm{Tr}_{\mathbb{F}_8/\mathbb{F}_2}(x) = x + x^2 + x^4$. -/
@[expose] def suzukiEightTrace (x : GaloisField 2 (2 * 1 + 1)) : GaloisField 2 (2 * 1 + 1) :=
  x + x ^ 2 + x ^ 4
/-- Definitional formula for `suzukiEightTrace`. -/
theorem suzukiEightTrace_def (x : GaloisField 2 (2 * 1 + 1)) :
    suzukiEightTrace x = x + x ^ 2 + x ^ 4 := rfl
/-- Trace of $0$ in $\mathbb{F}_8$ is $0$. -/
theorem suzukiEightTrace_zero : suzukiEightTrace 0 = 0 := by simp [suzukiEightTrace]
/-- Trace of $1$ in $\mathbb{F}_8$ is $1$. -/
theorem suzukiEightTrace_one : suzukiEightTrace 1 = 1 := by
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  simp only [suzukiEightTrace, one_pow]; linear_combination htwo
/-- Additivity of the field trace on $\mathbb{F}_8$. -/
theorem suzukiEightTrace_add (x y : GaloisField 2 (2 * 1 + 1)) :
    suzukiEightTrace (x + y) = suzukiEightTrace x + suzukiEightTrace y := by
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  simp only [suzukiEightTrace]
  linear_combination (x * y + 2 * x ^ 3 * y + 3 * x ^ 2 * y ^ 2 + 2 * x * y ^ 3) * htwo
/-- Every element of the form $c + c^4$ in $\mathbb{F}_8$ has trace $0$. -/
theorem suzukiEightTrace_add_pow_four (c : GaloisField 2 (2 * 1 + 1)) :
    suzukiEightTrace (c + c ^ 4) = 0 := by
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  have hc8 : c ^ 8 = c := pow_eight_galoisField_two_three c
  have h1 : (c ^ 4) ^ 2 = c := by rw [← pow_mul, show 4 * 2 = 8 from rfl, hc8]
  have h2 : (c ^ 4) ^ 4 = c ^ 2 := by
    rw [← pow_mul, show 4 * 4 = 8 * 2 from rfl, pow_mul, hc8]
  rw [suzukiEightTrace_add]; simp only [suzukiEightTrace, h1, h2]
  linear_combination (c + c ^ 2 + c ^ 4) * htwo
private lemma pow_four_add_pow_four_of_trace_eq_zero {z : GF8Field} (hz : suzukiEightTrace z = 0) :
    z ^ 4 + (z ^ 4) ^ 4 = z := by
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  have hz16 : (z ^ 4) ^ 4 = z ^ 2 := by
    rw [← pow_mul, show 4 * 4 = 8 * 2 from rfl, pow_mul, pow_eight_galoisField_two_three]
  rw [hz16]; simp only [suzukiEightTrace] at hz; linear_combination hz - z * htwo

/-- The standard order-$4$ unipotent generator $u(1, 0)$ of $\mathrm{Sz}(8)$, viewed as an element
of `↥(TauCeti.suzukiGroup 1)`. -/
@[expose] def suzukiEightElem : ↥(TauCeti.suzukiGroup 1) :=
  ⟨unipotent 1 1 0, unipotent_mem_suzukiGroup 1 0⟩
/-- Definitional formula for `suzukiEightElem`. -/
theorem suzukiEightElem_def :
    suzukiEightElem = ⟨unipotent 1 1 0, unipotent_mem_suzukiGroup 1 0⟩ := rfl
/-- The underlying matrix group element of `suzukiEightElem` is `unipotent 1 1 0`. -/
@[simp] theorem coe_suzukiEightElem :
    (suzukiEightElem : GL (Fin 4) (GaloisField 2 (2 * 1 + 1))) = unipotent 1 1 0 := rfl
/-- The element `suzukiEightElem` has ordinary group order $4$ in $\mathrm{Sz}(8)$. -/
theorem orderOf_suzukiEightElem : orderOf suzukiEightElem = 4 := by
  have hdvd : orderOf suzukiEightElem ∣ 4 :=
    orderOf_dvd_iff_pow_eq_one.mpr (Subtype.ext (unipotent_pow_four 1 1 0))
  have hnot2 : ¬ (orderOf suzukiEightElem ∣ 2) := by
    rw [orderOf_dvd_iff_pow_eq_one]; intro hsq
    have h10 : suzukiEightElem ^ 2 = suzukiEightUnip 0 1 := by
      change suzukiEightUnip 1 0 ^ 2 = suzukiEightUnip 0 1
      rw [sq, suzukiEightUnip_mul, CharTwo.add_self_eq_zero]; simp
    rw [h10] at hsq
    exact one_ne_zero (suzukiEightUnip_inj.mp (hsq.trans suzukiEightUnip_zero_zero.symm)).2
  have hle : orderOf suzukiEightElem ≤ 4 := Nat.le_of_dvd (by decide) hdvd
  interval_cases orderOf suzukiEightElem <;> simp_all
/-- The conjugacy class of `suzukiEightElem` in $\mathrm{Sz}(8)$ (`↥(TauCeti.suzukiGroup 1)`). -/
@[expose] def suzukiEightOrderFourClass : ConjClasses ↥(TauCeti.suzukiGroup 1) :=
  ConjClasses.mk suzukiEightElem
/-- Definitional formula for `suzukiEightOrderFourClass`. -/
theorem suzukiEightOrderFourClass_def :
    suzukiEightOrderFourClass = ConjClasses.mk suzukiEightElem := rfl
/-- Membership characterization for `suzukiEightOrderFourClass`. -/
theorem mem_suzukiEightOrderFourClass_iff {g : ↥(TauCeti.suzukiGroup 1)} :
    g ∈ suzukiEightOrderFourClass.carrier ↔
      ∃ h : ↥(TauCeti.suzukiGroup 1), h * suzukiEightElem * h⁻¹ = g := by
  rw [suzukiEightOrderFourClass_def, ConjClasses.mem_carrier_iff_mk_eq,
    ConjClasses.mk_eq_mk_iff_isConj, isConj_comm, isConj_iff]
/-- `suzukiEightElem` belongs to the carrier of `suzukiEightOrderFourClass`. -/
theorem suzukiEightElem_mem_suzukiEightOrderFourClass :
    suzukiEightElem ∈ suzukiEightOrderFourClass.carrier :=
  mem_suzukiEightOrderFourClass_iff.mpr ⟨1, by simp⟩
/-- Conjugating an element of $\mathrm{Sz}(8)$ preserves membership in
`suzukiEightOrderFourClass`. -/
theorem conj_mem_suzukiEightOrderFourClass_iff (h g : ↥(TauCeti.suzukiGroup 1)) :
    h * g * h⁻¹ ∈ suzukiEightOrderFourClass.carrier ↔ g ∈ suzukiEightOrderFourClass.carrier := by
  simp only [mem_suzukiEightOrderFourClass_iff]
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨h⁻¹ * k, ?_⟩, fun ⟨k, hk⟩ ↦ ⟨h * k, ?_⟩⟩
  · calc
      (h⁻¹ * k) * suzukiEightElem * (h⁻¹ * k)⁻¹ = h⁻¹ * (k * suzukiEightElem * k⁻¹) * h := by group
      _ = g := by rw [hk]; group
  · calc
      (h * k) * suzukiEightElem * (h * k)⁻¹ = h * (k * suzukiEightElem * k⁻¹) * h⁻¹ := by group
      _ = h * g * h⁻¹ := by rw [hk]
/-- The inverse of $u(1, 0)$ in $\mathrm{Sz}(8)$ is $u(1, 1)$. -/
theorem suzukiEightElem_inv : suzukiEightElem⁻¹ = suzukiEightUnip 1 1 := by
  change (suzukiEightUnip 1 0)⁻¹ = suzukiEightUnip 1 1; rw [suzukiEightUnip_inv]; simp
/-- Double-coset conjugate element $u(x, y) w u(a, b) w u(x, y)^{-1}$ in $\mathrm{Sz}(8)$. -/
@[expose] def suzukiEightOuterConj (x y a b : GaloisField 2 (2 * 1 + 1)) :
    ↥(TauCeti.suzukiGroup 1) :=
  suzukiEightUnip x y * weylOf 1 * suzukiEightUnip a b * weylOf 1 * (suzukiEightUnip x y)⁻¹
/-- Definitional formula for `suzukiEightOuterConj`. -/
theorem suzukiEightOuterConj_def (x y a b : GaloisField 2 (2 * 1 + 1)) :
    suzukiEightOuterConj x y a b =
      suzukiEightUnip x y * weylOf 1 * suzukiEightUnip a b * weylOf 1 * (suzukiEightUnip x y)⁻¹ :=
  rfl
/-- Inversion formula for `suzukiEightOuterConj`. -/
theorem suzukiEightOuterConj_inv (x y a b : GaloisField 2 (2 * 1 + 1)) :
    (suzukiEightOuterConj x y a b)⁻¹ = suzukiEightOuterConj x y a (b + a ^ 5) := by
  simp only [suzukiEightOuterConj, ← suzukiEightUnip_inv a b, mul_inv_rev, weylOf_one_inv]; group
/-- Upper-triangular part $C_{\mathrm{in}}$ of the conjugacy class $C$ in $\mathrm{Sz}(8)$. -/
@[expose] def suzukiEightClassInner : Set ↥(TauCeti.suzukiGroup 1) :=
  {g | ∃ a b : GaloisField 2 (2 * 1 + 1),
    a ≠ 0 ∧ suzukiEightTrace (b * a ^ 2) = 0 ∧ g = suzukiEightUnip a b}
/-- Double-coset part $C_{\mathrm{out}}$ of the conjugacy class $C$ in $\mathrm{Sz}(8)$. -/
@[expose] def suzukiEightClassOuter : Set ↥(TauCeti.suzukiGroup 1) :=
  {g | ∃ x y a b : GaloisField 2 (2 * 1 + 1),
    a ≠ 0 ∧ suzukiEightTrace (b * a ^ 2) = 0 ∧ g = suzukiEightOuterConj x y a b}

private lemma unip_conj_unip (c d a b : GF8Field) :
    suzukiEightUnip c d * suzukiEightUnip a b * (suzukiEightUnip c d)⁻¹ =
      suzukiEightUnip a (b + c * a ^ 4 + a * c ^ 4) := by
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  rw [suzukiEightUnip_inv, suzukiEightUnip_mul, suzukiEightUnip_mul]; congr 1
  · linear_combination c * htwo
  · linear_combination (d + c ^ 5) * htwo
private lemma torus_conj_unip (κ : GF8Fieldˣ) (a b : GF8Field) :
    mkT κ * suzukiEightUnip a b * (mkT κ)⁻¹ =
      suzukiEightUnip ((κ : GF8Field) ^ 4 / (κ : GF8Field) ^ 2 * a) (b / (κ : GF8Field) ^ 4) :=
  Subtype.ext (torus_mul_unipotent_mul_torus_inv 1 κ a b)
private lemma unip_conj_mem_inner (c d : GF8Field) {g : Sz8} (hg : g ∈ suzukiEightClassInner) :
    suzukiEightUnip c d * g * (suzukiEightUnip c d)⁻¹ ∈ suzukiEightClassInner := by
  obtain ⟨a, b, ha, htr, rfl⟩ := hg
  refine ⟨a, b + c * a ^ 4 + a * c ^ 4, ha, ?_, unip_conj_unip c d a b⟩
  have hu4 : (c * a ^ 6) ^ 4 = a ^ 3 * c ^ 4 := by
    rw [mul_pow, ← pow_mul, show 6 * 4 = 8 * 3 from rfl, pow_mul,
      pow_eight_galoisField_two_three]; ring
  have hexp : (b + c * a ^ 4 + a * c ^ 4) * a ^ 2 =
      b * a ^ 2 + (c * a ^ 6 + (c * a ^ 6) ^ 4) := by rw [hu4]; ring
  rw [hexp, suzukiEightTrace_add, htr, suzukiEightTrace_add_pow_four, add_zero]
private lemma borel_conj_mem_inner {b : Sz8} (hb : b ∈ borelSubgroupOf 1)
    {g : Sz8} (hg : g ∈ suzukiEightClassInner) : b * g * b⁻¹ ∈ suzukiEightClassInner := by
  obtain ⟨κ, a, c, hgl⟩ := mem_borelSubgroup.mp (Subgroup.mem_subgroupOf.mp hb)
  have hb_eq : b = mkT κ * suzukiEightUnip a c := Subtype.ext hgl.symm
  rw [hb_eq, show (mkT κ * suzukiEightUnip a c) * g * (mkT κ * suzukiEightUnip a c)⁻¹ =
    mkT κ * (suzukiEightUnip a c * g * (suzukiEightUnip a c)⁻¹) * (mkT κ)⁻¹ by group]
  obtain ⟨a', b', ha', htr', hconj⟩ := unip_conj_mem_inner a c hg
  rw [hconj]; have hκ : (κ : GF8Field) ≠ 0 := κ.ne_zero
  refine ⟨(κ : GF8Field) ^ 4 / (κ : GF8Field) ^ 2 * a', b' / (κ : GF8Field) ^ 4,
    mul_ne_zero (div_ne_zero (pow_ne_zero 4 hκ) (pow_ne_zero 2 hκ)) ha', ?_,
    torus_conj_unip κ a' b'⟩
  have hprod : b' / (κ : GF8Field) ^ 4 * ((κ : GF8Field) ^ 4 / (κ : GF8Field) ^ 2 * a') ^ 2 =
      b' * a' ^ 2 := by field_simp
  rwa [hprod]
private lemma inner_subset_carrier : suzukiEightClassInner ⊆ suzukiEightOrderFourClass.carrier := by
  rintro _ ⟨a, b, ha, htr, rfl⟩
  rw [mem_suzukiEightOrderFourClass_iff]
  let κ : GF8Fieldˣ := Units.mk0 (a ^ 4) (pow_ne_zero 4 ha)
  let c : GF8Field := (b * a ^ 2) ^ 4
  refine ⟨suzukiEightUnip (a * c) 0 * mkT κ, ?_⟩
  have ha7 : a ^ 7 = 1 := pow_seven_of_ne_zero_galoisField_two_three ha
  have h1 : mkT κ * suzukiEightElem * (mkT κ)⁻¹ = suzukiEightUnip a 0 := by
    have hconj := torus_conj_unip κ 1 0
    have hparam : (κ : GF8Field) ^ 4 / (κ : GF8Field) ^ 2 * 1 = a := by
      change (a ^ 4) ^ 4 / (a ^ 4) ^ 2 * 1 = a
      have ha16 : (a ^ 4) ^ 4 = a ^ 2 * (a ^ 7) ^ 2 := by ring
      have ha8 : (a ^ 4) ^ 2 = a * a ^ 7 := by ring
      rw [ha16, ha8, ha7]; field_simp
    simpa [suzukiEightElem_def, suzukiEightUnip, hparam] using hconj
  have h2 : suzukiEightUnip (a * c) 0 * suzukiEightUnip a 0 * (suzukiEightUnip (a * c) 0)⁻¹ =
      suzukiEightUnip a b := by
    rw [unip_conj_unip]; congr 1
    calc
      0 + a * c * a ^ 4 + a * (a * c) ^ 4 = a ^ 5 * (c + c ^ 4) := by ring
      _ = a ^ 5 * (b * a ^ 2) := by rw [pow_four_add_pow_four_of_trace_eq_zero htr]
      _ = b * a ^ 7 := by ring
      _ = b := by rw [ha7]; ring
  calc
    (suzukiEightUnip (a * c) 0 * mkT κ) * suzukiEightElem *
        (suzukiEightUnip (a * c) 0 * mkT κ)⁻¹ =
      suzukiEightUnip (a * c) 0 * (mkT κ * suzukiEightElem * (mkT κ)⁻¹) *
        (suzukiEightUnip (a * c) 0)⁻¹ := by group
    _ = suzukiEightUnip a b := by rw [h1, h2]
private lemma outer_subset_carrier : suzukiEightClassOuter ⊆ suzukiEightOrderFourClass.carrier := by
  rintro _ ⟨x, y, a, b, ha, htr, rfl⟩
  obtain ⟨h, hh⟩ := mem_suzukiEightOrderFourClass_iff.mp
    (inner_subset_carrier ⟨a, b, ha, htr, rfl⟩)
  refine mem_suzukiEightOrderFourClass_iff.mpr ⟨suzukiEightUnip x y * weylOf 1 * h, ?_⟩
  rw [suzukiEightOuterConj_def, ← hh]
  calc
    (suzukiEightUnip x y * weylOf 1 * h) * suzukiEightElem *
        (suzukiEightUnip x y * weylOf 1 * h)⁻¹ =
      suzukiEightUnip x y * weylOf 1 * (h * suzukiEightElem * h⁻¹) * (weylOf 1)⁻¹ *
        (suzukiEightUnip x y)⁻¹ := by group
    _ = suzukiEightUnip x y * weylOf 1 * (h * suzukiEightElem * h⁻¹) * weylOf 1 *
        (suzukiEightUnip x y)⁻¹ := by rw [weylOf_one_inv]
private lemma weyl_conj_mem_union {g : Sz8} (hg : g ∈ suzukiEightClassInner ∪ suzukiEightClassOuter)
    :
    weylOf 1 * g * (weylOf 1)⁻¹ ∈ suzukiEightClassInner ∪ suzukiEightClassOuter := by
  have hw : (weylOf 1)⁻¹ = weylOf 1 := weylOf_one_inv
  rw [hw]
  rcases hg with ⟨a, b, ha, htr, rfl⟩ | ⟨x, y, a, b, ha, htr, rfl⟩
  · exact Or.inr ⟨0, 0, a, b, ha, htr, by simp [suzukiEightOuterConj, suzukiEightUnip_zero_zero]⟩
  · simp only [suzukiEightOuterConj]
    by_cases hxy : suzukiEightUnip x y = 1
    · rw [hxy]; refine Or.inl ⟨a, b, ha, htr, ?_⟩
      calc
        weylOf 1 * (1 * weylOf 1 * suzukiEightUnip a b * weylOf 1 * 1⁻¹) * weylOf 1 =
            (weylOf 1 * weylOf 1) * suzukiEightUnip a b * (weylOf 1 * weylOf 1) := by group
        _ = suzukiEightUnip a b := by simp [weylOf_mul_weylOf]
    · let q : Sz8 := weylOf 1 * suzukiEightUnip x y * weylOf 1
      have hq_not_b : q ∉ borelSubgroupOf 1 := fun hqb ↦ by
        obtain ⟨rfl, rfl⟩ := (weyl_mul_unipotent_mul_weyl_mem_borelSubgroup_iff 1).mp
          (Subgroup.mem_subgroupOf.mp hqb)
        exact hxy suzukiEightUnip_zero_zero
      have hq_dc := (mem_borelSubgroupOf_or_mem_doubleCoset 1 (by decide) q).resolve_left hq_not_b
      obtain ⟨u', b', hub⟩ := exists_unip_weyl_borel_of_mem_doubleCoset hq_dc
      obtain ⟨x', y', hxy'⟩ := mem_unipotentSubgroup.mp (Subgroup.mem_subgroupOf.mp u'.2)
      have hu'_eq : (u' : Sz8) = suzukiEightUnip x' y' := Subtype.ext hxy'.symm
      obtain ⟨a', b'', ha', htr', hv'_eq⟩ := borel_conj_mem_inner b'.2 ⟨a, b, ha, htr, rfl⟩
      refine Or.inr ⟨x', y', a', b'', ha', htr', ?_⟩
      have hcalc : weylOf 1 * (suzukiEightUnip x y * weylOf 1 * suzukiEightUnip a b *
          weylOf 1 * (suzukiEightUnip x y)⁻¹) * weylOf 1 = q * suzukiEightUnip a b * q⁻¹ := by
        simp only [q, mul_inv_rev, hw]; group
      rw [hcalc, ← hub, hu'_eq, suzukiEightOuterConj, ← hv'_eq]
      simp only [mul_inv_rev, hw]; group

/-- The conjugacy class `suzukiEightOrderFourClass` decomposes as $C_{\mathrm{in}} \cup
C_{\mathrm{out}}$. -/
theorem suzukiEightOrderFourClass_carrier_eq_union :
    suzukiEightOrderFourClass.carrier = suzukiEightClassInner ∪ suzukiEightClassOuter := by
  refine Set.Subset.antisymm ?_ (Set.union_subset inner_subset_carrier outer_subset_carrier)
  let S : Set Sz8 := suzukiEightClassInner ∪ suzukiEightClassOuter
  let N : Subgroup Sz8 :=
    { carrier := {h : Sz8 | ∀ g : Sz8, g ∈ S ↔ h * g * h⁻¹ ∈ S}
      one_mem' := fun g ↦ by simp
      mul_mem' := fun {h₁ h₂} hh₁ hh₂ g ↦ by
        rw [hh₂ g, hh₁ (h₂ * g * h₂⁻¹),
          show h₁ * (h₂ * g * h₂⁻¹) * h₁⁻¹ = (h₁ * h₂) * g * (h₁ * h₂)⁻¹ by group]
      inv_mem' := fun {h} hh g ↦ by
        rw [hh (h⁻¹ * g * (h⁻¹)⁻¹), show h * (h⁻¹ * g * (h⁻¹)⁻¹) * h⁻¹ = g by group] }
  have hconjU : ∀ c d : GF8Field, ∀ g ∈ S,
      suzukiEightUnip c d * g * (suzukiEightUnip c d)⁻¹ ∈ S := fun c d g hg ↦ by
    rcases hg with hin | ⟨x, y, a, b, ha, htr, rfl⟩
    · exact Or.inl (unip_conj_mem_inner c d hin)
    · refine Or.inr ⟨c + x, d + y + c * x ^ 4, a, b, ha, htr, ?_⟩
      simp only [suzukiEightOuterConj, ← suzukiEightUnip_mul]; group
  have hU : ∀ c d : GF8Field, suzukiEightUnip c d ∈ N := fun c d g ↦
    ⟨hconjU c d g, fun hg ↦ by
      have hinv := hconjU c (d + c ^ 5) _ hg
      rwa [← suzukiEightUnip_inv,
        show (suzukiEightUnip c d)⁻¹ * (suzukiEightUnip c d * g * (suzukiEightUnip c d)⁻¹) *
          ((suzukiEightUnip c d)⁻¹)⁻¹ = g by group] at hinv⟩
  have hw : weylOf 1 ∈ N := fun g ↦
    ⟨weyl_conj_mem_union, fun hg ↦ by
      have hinv := weyl_conj_mem_union hg
      rw [weylOf_one_inv] at hinv
      have heq : weylOf 1 * (weylOf 1 * g * weylOf 1) * weylOf 1 = g := by
        calc
          weylOf 1 * (weylOf 1 * g * weylOf 1) * weylOf 1 =
              (weylOf 1 * weylOf 1) * g * (weylOf 1 * weylOf 1) := by group
          _ = g := by simp [weylOf_mul_weylOf]
      rwa [heq] at hinv⟩
  have hle : TauCeti.suzukiGroup 1 ≤ N.map (TauCeti.suzukiGroup 1).subtype :=
    suzukiGroup_le_iff.mpr
      ⟨fun c d ↦ ⟨suzukiEightUnip c d, hU c d, rfl⟩, ⟨weylOf 1, hw, rfl⟩⟩
  have h0_mem : suzukiEightElem ∈ S :=
    Or.inl ⟨1, 0, one_ne_zero, by simp [suzukiEightTrace_zero], rfl⟩
  intro g hg; obtain ⟨h, rfl⟩ := mem_suzukiEightOrderFourClass_iff.mp hg
  obtain ⟨x, hx, hxh⟩ := hle h.2
  exact ((Subtype.ext hxh ▸ hx : h ∈ N) suzukiEightElem).mp h0_mem

/-! ### Coordinate recovery on `suzukiEightClassOuter` and $|C| = 1{,}820$ -/

/-- Explicit $4 \times 4$ matrix form of $w u(a, b) w$ over $\mathbb{F}_8$. -/
theorem weyl_unip_weyl_suzukiEight_matrix (a b : GaloisField 2 (2 * 1 + 1)) :
    ((weyl 1 * unipotent 1 a b * weyl 1 : GL (Fin 4) (GaloisField 2 (2 * 1 + 1))) :
        Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * 1 + 1))) =
      Matrix.of ![![1, a, b, a ^ 6 + a * b + b ^ 4],
        ![0, 1, a ^ 4, a ^ 5 + b],
        ![0, 0, 1, a],
        ![0, 0, 0, 1]] := by
  ext i j; simp only [Units.val_mul, coe_weyl, coe_unipotent]
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_four, weylMatrix_apply, unipotentMatrix_apply] <;> ring

/-- Decomposition of `suzukiEightOuterConj x y a b` in $\mathrm{GL}_4(\mathbb{F}_8)$. -/
theorem coe_suzukiEightOuterConj_gl (x y a b : GaloisField 2 (2 * 1 + 1)) :
    (suzukiEightOuterConj x y a b : GL (Fin 4) (GaloisField 2 (2 * 1 + 1))) =
      unipotent 1 x y * (weyl 1 * unipotent 1 a b * weyl 1) * unipotent 1 x (y + x ^ 5) := by
  have hinv : ((suzukiEightUnip x y)⁻¹ : GL (Fin 4) GF8Field) = unipotent 1 x (y + x ^ 5) :=
    congrArg Subtype.val (suzukiEightUnip_inv x y)
  change unipotent 1 x y * weyl 1 * unipotent 1 a b * weyl 1 *
      ((suzukiEightUnip x y)⁻¹ : GL (Fin 4) GF8Field) =
    unipotent 1 x y * (weyl 1 * unipotent 1 a b * weyl 1) * unipotent 1 x (y + x ^ 5)
  rw [hinv]; group

private lemma outerConj_matrix_entries (x y a b : GF8Field) :
    (((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4) 0 3 =
        a ^ 6 + a * b + b ^ 4) ∧
      (((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4) 1 3 =
        x * (a ^ 6 + a * b + b ^ 4) + a ^ 5 + b) ∧
      (((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4) 2 3 =
        (x ^ 5 + y) * (a ^ 6 + a * b + b ^ 4) + x ^ 4 * (a ^ 5 + b) + a) ∧
      (((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4) 0 2 =
        b + x * (a ^ 6 + a * b + b ^ 4)) ∧
      (((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4) 0 1 =
        a + x ^ 4 * b + (x ^ 5 + y) * (a ^ 6 + a * b + b ^ 4)) := by
  have hmat : ((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4) =
      unipotentMatrix 1 x y *
        Matrix.of ![![1, a, b, a ^ 6 + a * b + b ^ 4], ![0, 1, a ^ 4, a ^ 5 + b],
          ![0, 0, 1, a], ![0, 0, 0, 1]] * unipotentMatrix 1 x (y + x ^ 5) := by
    rw [coe_suzukiEightOuterConj_gl, Units.val_mul, Units.val_mul, coe_unipotent, coe_unipotent,
      weyl_unip_weyl_suzukiEight_matrix]
  rw [hmat]
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;>
    { simp only [Matrix.mul_apply, Fin.sum_univ_four, unipotentMatrix_apply, Matrix.of_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      ring }

/-- For $a \ne 0$ in $\mathbb{F}_8$, the $(0, 3)$-entry $a^6 + a b + b^4$ is nonzero. -/
theorem suzukiEightOuterConj_delta_ne_zero {a : GaloisField 2 (2 * 1 + 1)} (ha : a ≠ 0)
    (b : GaloisField 2 (2 * 1 + 1)) : a ^ 6 + a * b + b ^ 4 ≠ 0 := by
  intro h0
  have ha7 : a ^ 7 = 1 := pow_seven_of_ne_zero_galoisField_two_three ha
  have hb4 : b ^ 4 * a = (b * a ^ 2) ^ 4 := by
    rw [mul_pow, ← pow_mul, show 2 * 4 = 8 from rfl, pow_eight_galoisField_two_three]
  have hmul : 1 + (b * a ^ 2 + (b * a ^ 2) ^ 4) = 0 := by
    calc
      1 + (b * a ^ 2 + (b * a ^ 2) ^ 4) = a ^ 7 + b * a ^ 2 + b ^ 4 * a := by rw [ha7, hb4]; ring
      _ = (a ^ 6 + a * b + b ^ 4) * a := by ring
      _ = 0 := by rw [h0, zero_mul]
  have htr : suzukiEightTrace (1 + (b * a ^ 2 + (b * a ^ 2) ^ 4)) = 0 := by
    rw [hmul, suzukiEightTrace_zero]
  rw [suzukiEightTrace_add, suzukiEightTrace_one, suzukiEightTrace_add_pow_four, add_zero] at htr
  exact one_ne_zero htr

/-- Explicit rational recovery of $(a, x, b, y)$ from the matrix entries of
`suzukiEightOuterConj x y a b` for $a \ne 0$. -/
theorem suzukiEightOuterConj_recover_coords {x y a b : GaloisField 2 (2 * 1 + 1)} (ha : a ≠ 0) :
    let M : Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * 1 + 1)) :=
      ((suzukiEightOuterConj x y a b : GL (Fin 4) (GaloisField 2 (2 * 1 + 1))) :
        Matrix (Fin 4) (Fin 4) (GaloisField 2 (2 * 1 + 1)))
    ((M 0 2 + M 1 3) ^ 3 = a) ∧
      (((M 0 1 + M 2 3) * a ^ 2) ^ 2 = x) ∧
      (M 0 2 + M 0 3 * x = b) ∧
      ((M 2 3 + x ^ 5 * M 0 3 + x ^ 4 * (a ^ 5 + b) + a) * M 0 3 ^ 6 = y) := by
  dsimp only
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  obtain ⟨h03, h13, h23, h02, h01⟩ := outerConj_matrix_entries x y a b
  set M : Mat4 := ((suzukiEightOuterConj x y a b : GL (Fin 4) GF8Field) : Mat4)
  set δ := a ^ 6 + a * b + b ^ 4
  have ha7 : a ^ 7 = 1 := pow_seven_of_ne_zero_galoisField_two_three ha
  have hδ7 : δ ^ 7 = 1 :=
    pow_seven_of_ne_zero_galoisField_two_three (suzukiEightOuterConj_delta_ne_zero ha b)
  have hsum1 : M 0 2 + M 1 3 = a ^ 5 := by rw [h02, h13]; linear_combination (b + x * δ) * htwo
  have hsum2 : M 0 1 + M 2 3 = x ^ 4 * a ^ 5 := by
    rw [h01, h23]; linear_combination (a + x ^ 4 * b + (x ^ 5 + y) * δ) * htwo
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hsum1, ← pow_mul, show 5 * 3 = 8 + 7 from rfl, pow_add,
      pow_eight_galoisField_two_three, ha7]; ring
  · rw [hsum2]
    calc
      (x ^ 4 * a ^ 5 * a ^ 2) ^ 2 = x ^ 8 * (a ^ 7) ^ 2 := by ring
      _ = x := by rw [pow_eight_galoisField_two_three, ha7]; ring
  · rw [h02, h03]; linear_combination x * δ * htwo
  · rw [h23, h03]
    have hyδ : (x ^ 5 + y) * δ + x ^ 4 * (a ^ 5 + b) + a + x ^ 5 * δ +
        x ^ 4 * (a ^ 5 + b) + a = y * δ := by
      linear_combination (x ^ 5 * δ + x ^ 4 * (a ^ 5 + b) + a) * htwo
    rw [hyδ]
    calc
      y * δ * δ ^ 6 = y * δ ^ 7 := by ring
      _ = y := by rw [hδ7]; ring

/-- The upper-triangular and double-coset parts of $C$ are disjoint. -/
theorem disjoint_suzukiEightClassInner_suzukiEightClassOuter :
    Disjoint suzukiEightClassInner suzukiEightClassOuter := by
  rw [Set.disjoint_left]
  rintro g ⟨a, b, _, _, rfl⟩ ⟨x, y, a', b', ha', _, hg⟩
  have h03 := congrArg (fun u : Sz8 ↦ ((u : GL (Fin 4) GF8Field) : Mat4) 0 3) hg
  have hlhs : ((suzukiEightUnip a b : GL (Fin 4) GF8Field) : Mat4) 0 3 = 0 := by
    simp [coe_suzukiEightUnip, coe_unipotent, unipotentMatrix_apply]
  rw [hlhs, (outerConj_matrix_entries x y a' b').1] at h03
  exact suzukiEightOuterConj_delta_ne_zero ha' b' h03.symm

private lemma natCard_traceKer : Nat.card {z : GF8Field // suzukiEightTrace z = 0} = 4 := by
  classical
  have htwo : (2 : GF8Field) = 0 := CharTwo.two_eq_zero
  have hfour : ∀ w : GF8Field, (w + 1) ^ 4 = w ^ 4 + 1 := fun w ↦ by
    linear_combination (2 * w ^ 3 + 3 * w ^ 2 + 2 * w) * htwo
  have htr4 : ∀ w : GF8Field, suzukiEightTrace (w ^ 4) = suzukiEightTrace w := fun w ↦ by
    have hw8 := pow_eight_galoisField_two_three w
    have h42 : (w ^ 4) ^ 2 = w := by rw [← pow_mul, show 4 * 2 = 8 from rfl, hw8]
    have h44 : (w ^ 4) ^ 4 = w ^ 2 := by
      rw [← pow_mul, show 4 * 4 = 8 * 2 from rfl, pow_mul, hw8]
    simp only [suzukiEightTrace, h42, h44]; ring
  let e : {z : GF8Field // suzukiEightTrace z = 0} × Bool ≃ GF8Field :=
    { toFun := fun ⟨z, b⟩ ↦ z.1 ^ 4 + if b then 1 else 0
      invFun := fun y ↦
        (⟨y + y ^ 4, suzukiEightTrace_add_pow_four y⟩, decide (suzukiEightTrace y = 1))
      left_inv := fun ⟨z, b⟩ ↦ by
        have hz4 : z.1 ^ 4 + (z.1 ^ 4) ^ 4 = z.1 := pow_four_add_pow_four_of_trace_eq_zero z.2
        have htr : suzukiEightTrace (z.1 ^ 4 + if b then 1 else 0) = if b then 1 else 0 := by
          rw [suzukiEightTrace_add, htr4, z.2, zero_add]
          cases b <;> simp [suzukiEightTrace_zero, suzukiEightTrace_one]
        ext1
        · apply Subtype.ext; dsimp only; split_ifs at *
          · rw [hfour]; linear_combination hz4 + htwo
          · rw [add_zero]; exact hz4
        · dsimp only; rw [htr]; cases b <;> simp
      right_inv := fun y ↦ by
        dsimp only; have hy8 := pow_eight_galoisField_two_three y
        have htr_id : (y + y ^ 4) ^ 4 + suzukiEightTrace y = y := by
          have h1 : (y + y ^ 4) ^ 4 = y ^ 4 + (y ^ 8) ^ 2 +
              (2 * y ^ 7 + 3 * y ^ 10 + 2 * y ^ 13) * 2 := by ring
          rw [h1, hy8]; simp only [suzukiEightTrace]
          linear_combination (2 * y ^ 7 + 3 * y ^ 10 + 2 * y ^ 13 + y ^ 2 + y ^ 4) * htwo
        have htr01 : suzukiEightTrace y = 0 ∨ suzukiEightTrace y = 1 := by
          have hsq : suzukiEightTrace y * (suzukiEightTrace y + 1) = 0 := by
            have h1 : suzukiEightTrace y * (suzukiEightTrace y + 1) =
                (y ^ 8 + y) + (y ^ 2 + y ^ 4 + y ^ 3 + y ^ 5 + y ^ 6) * 2 := by
              simp only [suzukiEightTrace]; ring
            rw [h1, hy8]
            linear_combination (y + y ^ 2 + y ^ 4 + y ^ 3 + y ^ 5 + y ^ 6) * htwo
          rcases mul_eq_zero.mp hsq with h0 | h1
          · exact Or.inl h0
          · exact Or.inr (by linear_combination h1 - htwo)
        rcases htr01 with h0 | h1
        · simp [h0]; linear_combination htr_id - h0
        · simp [h1]; linear_combination htr_id - h1 }
  have hprod : Nat.card ({z : GF8Field // suzukiEightTrace z = 0} × Bool) = 8 :=
    (Nat.card_congr e).trans natCard_galoisField_two_three
  rw [Nat.card_prod, Nat.card_eq_fintype_card (α := Bool)] at hprod; simp at hprod; omega
private lemma natCard_suzukiEightClassInner : Nat.card ↥suzukiEightClassInner = 28 := by
  let e : (GF8Fieldˣ × {z : GF8Field // suzukiEightTrace z = 0}) ≃ ↥suzukiEightClassInner :=
    Equiv.ofBijective
      (fun ⟨κ, z⟩ ↦
        ⟨suzukiEightUnip (κ : GF8Field) (z.1 * (κ : GF8Field) ^ 5),
          ⟨κ, z.1 * (κ : GF8Field) ^ 5, κ.ne_zero, by
            have ha7 := pow_seven_of_ne_zero_galoisField_two_three κ.ne_zero
            have hz : z.1 * (κ : GF8Field) ^ 5 * (κ : GF8Field) ^ 2 = z.1 := by
              calc
                z.1 * (κ : GF8Field) ^ 5 * (κ : GF8Field) ^ 2 = z.1 * (κ : GF8Field) ^ 7 := by ring
                _ = z.1 := by rw [ha7]; ring
            rw [hz]; exact z.2, rfl⟩⟩)
      ⟨fun ⟨κ₁, z₁⟩ ⟨κ₂, z₂⟩ h ↦ by
        obtain ⟨ha, hb⟩ := suzukiEightUnip_inj.mp (Subtype.ext_iff.mp h)
        cases Units.ext ha
        exact Prod.ext rfl (Subtype.ext (mul_right_cancel₀ (pow_ne_zero 5 κ₁.ne_zero) hb)),
      fun ⟨_, a, b, ha, htr, rfl⟩ ↦ by
        have ha7 := pow_seven_of_ne_zero_galoisField_two_three ha
        refine ⟨⟨Units.mk0 a ha, ⟨b * a ^ 2, htr⟩⟩, Subtype.ext ?_⟩
        dsimp only; congr 1
        calc
          b * a ^ 2 * a ^ 5 = b * a ^ 7 := by ring
          _ = b := by rw [ha7]; ring⟩
  rw [← Nat.card_congr e, Nat.card_prod, natCard_gf8Units, natCard_traceKer]
private lemma natCard_suzukiEightClassOuter : Nat.card ↥suzukiEightClassOuter = 1792 := by
  let e : ((GF8Field × GF8Field) × ↥suzukiEightClassInner) ≃ ↥suzukiEightClassOuter :=
    Equiv.ofBijective
      (fun ⟨⟨x, y⟩, u⟩ ↦
        ⟨suzukiEightUnip x y * weylOf 1 * u.1 * weylOf 1 * (suzukiEightUnip x y)⁻¹, by
          obtain ⟨a, b, ha, htr, hu⟩ := u.2
          exact ⟨x, y, a, b, ha, htr, by rw [hu]; rfl⟩⟩)
      ⟨fun ⟨⟨x₁, y₁⟩, u₁⟩ ⟨⟨x₂, y₂⟩, u₂⟩ h ↦ by
        obtain ⟨a₁, b₁, ha₁, _, hu₁⟩ := u₁.2
        obtain ⟨a₂, b₂, ha₂, _, hu₂⟩ := u₂.2
        have hmat := congrArg (fun g : Sz8 ↦ ((g : GL (Fin 4) GF8Field) : Mat4))
          (Subtype.ext_iff.mp h)
        dsimp only at hmat; rw [hu₁, hu₂] at hmat
        change ((suzukiEightOuterConj x₁ y₁ a₁ b₁ : GL (Fin 4) GF8Field) : Mat4) =
          ((suzukiEightOuterConj x₂ y₂ a₂ b₂ : GL (Fin 4) GF8Field) : Mat4) at hmat
        obtain ⟨ha1, hx1, hb1, hy1⟩ :=
          suzukiEightOuterConj_recover_coords (x := x₁) (y := y₁) (b := b₁) ha₁
        obtain ⟨ha2, hx2, hb2, hy2⟩ :=
          suzukiEightOuterConj_recover_coords (x := x₂) (y := y₂) (b := b₂) ha₂
        have ha_eq : a₁ = a₂ := by rw [← ha1, ← ha2, hmat]
        have hx_eq : x₁ = x₂ := by rw [← hx1, ← hx2, hmat, ha_eq]
        have hb_eq : b₁ = b₂ := by rw [← hb1, ← hb2, hmat, hx_eq]
        have hy_eq : y₁ = y₂ := by rw [← hy1, ← hy2, hmat, hx_eq, ha_eq, hb_eq]
        exact Prod.ext (Prod.ext hx_eq hy_eq) (Subtype.ext (by rw [hu₁, hu₂, ha_eq, hb_eq])),
      fun ⟨_, x, y, a, b, ha, htr, rfl⟩ ↦
        ⟨⟨⟨x, y⟩, ⟨suzukiEightUnip a b, ⟨a, b, ha, htr, rfl⟩⟩⟩, rfl⟩⟩
  rw [← Nat.card_congr e, Nat.card_prod, Nat.card_prod,
    natCard_galoisField_two_three, natCard_suzukiEightClassInner]

/-- The conjugacy class `suzukiEightOrderFourClass` in $\mathrm{Sz}(8)$ has cardinality
$1{,}820$. -/
theorem natCard_suzukiEightOrderFourClass :
    Nat.card suzukiEightOrderFourClass.carrier = 1820 := by
  classical
  rw [suzukiEightOrderFourClass_carrier_eq_union,
    Nat.card_congr (Equiv.Set.union disjoint_suzukiEightClassInner_suzukiEightClassOuter),
    Nat.card_sum, natCard_suzukiEightClassInner, natCard_suzukiEightClassOuter]

/-! ### Low-degree product-one tuple counts $\alpha_{C, 1} = 0$ and $\alpha_{C, 2} = 0$ -/

/-- No $1$-tuple in `suzukiEightOrderFourClass` has product $1$ ($\alpha_{C, 1} = 0$). -/
theorem prodOneTupleCount_suzukiEightOrderFourClass_one :
    prodOneTupleCount suzukiEightOrderFourClass 1 = 0 := by
  rw [prodOneTupleCount_def]
  have : IsEmpty {t : Fin 1 → Sz8 //
      (∀ i, t i ∈ suzukiEightOrderFourClass.carrier) ∧ (List.ofFn t).prod = 1} :=
    ⟨fun ⟨t, htC, hprod⟩ ↦ by
      have ht0 : t 0 = 1 := by simpa [List.ofFn_succ] using hprod
      obtain ⟨h, hh⟩ := mem_suzukiEightOrderFourClass_iff.mp (ht0 ▸ htC 0)
      have h1 : suzukiEightElem = 1 := by
        calc
          suzukiEightElem = h⁻¹ * (h * suzukiEightElem * h⁻¹) * h := by group
          _ = 1 := by rw [hh]; group
      exact one_ne_zero ((unipotent_eq_one_iff 1).mp (Subtype.ext_iff.mp h1)).1⟩
  exact Nat.card_of_isEmpty

private lemma suzukiEightElem_inv_notMem_carrier :
    suzukiEightElem⁻¹ ∉ suzukiEightOrderFourClass.carrier := by
  rw [suzukiEightElem_inv, suzukiEightOrderFourClass_carrier_eq_union]
  rintro (⟨a, b, _, htr, heq⟩ | ⟨x, y, a, b, ha, _, heq⟩)
  · obtain ⟨rfl, rfl⟩ := suzukiEightUnip_inj.mp heq; simp [suzukiEightTrace_one] at htr
  · have h03 := congrArg (fun u : Sz8 ↦ ((u : GL (Fin 4) GF8Field) : Mat4) 0 3) heq
    have hlhs : ((suzukiEightUnip 1 1 : GL (Fin 4) GF8Field) : Mat4) 0 3 = 0 := by
      simp [coe_suzukiEightUnip, coe_unipotent, unipotentMatrix_apply]
    rw [hlhs, (outerConj_matrix_entries x y a b).1] at h03
    exact suzukiEightOuterConj_delta_ne_zero ha b h03.symm

/-- No $2$-tuple in `suzukiEightOrderFourClass` has product $1$ ($\alpha_{C, 2} = 0$). -/
theorem prodOneTupleCount_suzukiEightOrderFourClass_two :
    prodOneTupleCount suzukiEightOrderFourClass 2 = 0 := by
  rw [prodOneTupleCount_def]
  have : IsEmpty {t : Fin 2 → Sz8 //
      (∀ i, t i ∈ suzukiEightOrderFourClass.carrier) ∧ (List.ofFn t).prod = 1} :=
    ⟨fun ⟨t, htC, hprod⟩ ↦ by
      have ht1 : t 1 = (t 0)⁻¹ :=
        eq_inv_of_mul_eq_one_right (by simpa [List.ofFn_succ] using hprod)
      obtain ⟨h, hh⟩ := mem_suzukiEightOrderFourClass_iff.mp (htC 0)
      have hinv_mem : (t 0)⁻¹ ∈ suzukiEightOrderFourClass.carrier := ht1 ▸ htC 1
      have hinv_eq : (t 0)⁻¹ = h * suzukiEightElem⁻¹ * h⁻¹ := by rw [← hh]; group
      rw [hinv_eq, conj_mem_suzukiEightOrderFourClass_iff] at hinv_mem
      exact suzukiEightElem_inv_notMem_carrier hinv_mem⟩
  exact Nat.card_of_isEmpty

end

end Papers.arxiv_2302_09589
