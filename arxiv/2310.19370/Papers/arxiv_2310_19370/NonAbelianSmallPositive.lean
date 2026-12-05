module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Liao Qianfen, Liu Weijun, Zhang Pengli,
   "Some properties of generalized Cayley graphs", arXiv:2310.19370,
   https://arxiv.org/abs/2310.19370. Original paper copyright (c) 2023 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.GroupTheory.SpecificGroups.Dihedral
public import PaperLib.GroupTheory.SpecificGroups.Quaternion
public import Papers.arxiv_2310_19370.Bridges

/-!
# Positive Classifications of Cubic Generalized Cayley Graphs on $D_6$, $Q_8$, and $D_8$

This module establishes existence, graph-isomorphism rigidity, connectedness, and integrality for
cubic generalized Cayley graphs on the three small non-abelian groups `DihedralGroup 3` ($D_6$),
`QuaternionGroup 2` ($Q_8$), and `DihedralGroup 4` ($D_8$):

1. **`DihedralGroup 3` ($D_6$, order `6`)**: admits a cubic generalized Cayley graph, and every
   cubic generalized Cayley graph on `DihedralGroup 3` is isomorphic to
   `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$), hence connected and integral.
2. **`QuaternionGroup 2` ($Q_8$, order `8`)**: admits a cubic generalized Cayley graph, and every
   cubic generalized Cayley graph on `QuaternionGroup 2` is isomorphic to `hypercubeGraph 3`
   ($Q_3$), hence connected and integral.
3. **`DihedralGroup 4` ($D_8$, order `8`)**: admits a cubic generalized Cayley graph, and every
   cubic generalized Cayley graph on `DihedralGroup 4` is isomorphic to `hypercubeGraph 3`
   ($Q_3$), hence connected and integral.

## Main declarations

All declarations below reside in `namespace Papers.«arxiv-2310.19370»`:

* **`DihedralGroup 3` ($D_6$)**:
  `exists_cubic_genCayleyGraph_dihedralGroup_three`,
  `nonempty_iso_completeBipartite_of_cubic_genCayleyGraph_dihedralGroup_three`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_three`.
* **`QuaternionGroup 2` ($Q_8$)**:
  `exists_cubic_genCayleyGraph_quaternionGroup_two`,
  `nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_quaternionGroup_two`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_quaternionGroup_two`.
* **`DihedralGroup 4` ($D_8$)**:
  `exists_cubic_genCayleyGraph_dihedralGroup_four`,
  `nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_dihedralGroup_four`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_four`.

## Source correspondence

Corresponds to Q. Liao, W. Liu, and P.-L. Zhang, *Some properties of generalized Cayley graphs*,
`arXiv:2310.19370v1`, Section 4:

* Section 4, Lemma 4.8 (`\label{lem4.14}`, case $n = 2$) and Theorem 4.10, Case 2 ($D_8$):
  `exists_cubic_genCayleyGraph_dihedralGroup_four`,
  `nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_dihedralGroup_four`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_four`.
* Section 4, Theorem 4.10, Case 1 ($|G| = 6$, $D_6$):
  `exists_cubic_genCayleyGraph_dihedralGroup_three`,
  `nonempty_iso_completeBipartite_of_cubic_genCayleyGraph_dihedralGroup_three`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_three`.
* Section 4, Theorem 4.10, Case 2 ($Q_8$):
  `exists_cubic_genCayleyGraph_quaternionGroup_two`,
  `nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_quaternionGroup_two`,
  `connected_and_isIntegral_of_cubic_genCayleyGraph_quaternionGroup_two`.
-/

public section

namespace Papers.arxiv_2310_19370

open SimpleGraph

private lemma card_map_fin4_eq {V : Type*} (f : Fin 4 ↪ V) :
    ((Finset.univ : Finset (Fin 4)).map f).card = 4 := by
  rw [Finset.card_map, Finset.card_fin]

private lemma nonempty_iso_hypercube_three_of_bool_part {G : Type*} [Group G] [Fintype G]
    [DecidableEq G] {α : MulAut G} {S : Finset G} (hCardG : Fintype.card G = 8)
    (hS : IsGenCayleySet α (S : Set G))
    (hReg : (genCayleyGraph α (S : Set G)).IsRegularOfDegree 3)
    (P : G → Bool) (emb : Fin 4 ↪ G)
    (hm : ∀ x, x ∈ (Finset.univ : Finset (Fin 4)).map emb ↔ P x = true)
    (hsame : ∀ x y, P x = P y → P (α x⁻¹ * y) = true) (hS_P : ∀ s ∈ S, P s = false) :
    Nonempty (genCayleyGraph α (S : Set G) ≃g hypercubeGraph 3) :=
  nonempty_iso_hypercube_three_of_bipartite_four hCardG hReg
    ((Finset.univ : Finset (Fin 4)).map emb) (card_map_fin4_eq emb)
    (fun u hu v hv hadj ↦ Bool.false_ne_true
      (hS_P _ (Finset.mem_coe.mp (hS.genCayleyGraph_adj.mp hadj)) ▸
        hsame u v (((hm u).mp hu).trans ((hm v).mp hv).symm)))
    (fun u hu v hv hadj ↦ Bool.false_ne_true
      (hS_P _ (Finset.mem_coe.mp (hS.genCayleyGraph_adj.mp hadj)) ▸
        hsame u v ((Bool.eq_false_iff.mpr (mt (hm u).mpr hu)).trans
          (Bool.eq_false_iff.mpr (mt (hm v).mpr hv)).symm)))

/-! ### 1. Classification of Cubic Generalized Cayley Graphs on $D_6 = \mathrm{DihedralGroup}\ 3$ -/

section DihedralThree

private def d6InvolFun : DihedralGroup 3 → DihedralGroup 3
  | .r i => .r (-i)
  | .sr i => .sr (-i)

private def d6InvolAut : MulAut (DihedralGroup 3) where
  toFun := d6InvolFun
  invFun := d6InvolFun
  left_inv := by rintro (i | i) <;> simp [d6InvolFun]
  right_inv := by rintro (i | i) <;> simp [d6InvolFun]
  map_mul' := by rintro (i | i) (j | j) <;> simp [d6InvolFun] <;> ring

private def d6ReflFinset : Finset (DihedralGroup 3) :=
  {DihedralGroup.sr 0, DihedralGroup.sr 1, DihedralGroup.sr 2}

/-- The dihedral group `DihedralGroup 3` ($D_6$, order `6`) admits a cubic generalized Cayley
graph. -/
theorem exists_cubic_genCayleyGraph_dihedralGroup_three :
    ∃ (α : MulAut (DihedralGroup 3)) (S : Finset (DihedralGroup 3)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 3)) ∧
        (genCayleyGraph α (S : Set (DihedralGroup 3))).IsRegularOfDegree 3 := by
  have hS : IsGenCayleySet d6InvolAut (d6ReflFinset : Set (DihedralGroup 3)) := by
    refine ⟨MulEquiv.ext fun x ↦ ?_, ?_, ?_⟩
    · rcases x with i | i <;> exact congrArg _ (neg_neg i)
    · rintro (i | i) <;> fin_cases i <;> decide
    · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
  refine ⟨d6InvolAut, d6ReflFinset, ⟨hS.mul_self, fun h1 ↦ ?_⟩, hS,
    hS.isRegularOfDegree_coe_iff.mpr (by decide)⟩
  have h := DFunLike.congr_fun h1 (DihedralGroup.r 1)
  exact (by decide : d6InvolFun (.r 1) ≠ .r 1) h

/-- Every cubic generalized Cayley graph of `DihedralGroup 3` ($D_6$) is isomorphic to the complete
bipartite graph `completeBipartiteGraph (Fin 3) (Fin 3)` ($K_{3,3}$). -/
theorem nonempty_iso_completeBipartite_of_cubic_genCayleyGraph_dihedralGroup_three
    (α : MulAut (DihedralGroup 3)) (S : Finset (DihedralGroup 3)) (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (DihedralGroup 3)))
    (hReg : (genCayleyGraph α (S : Set (DihedralGroup 3))).IsRegularOfDegree 3) :
    Nonempty
      (genCayleyGraph α (S : Set (DihedralGroup 3)) ≃g completeBipartiteGraph (Fin 3) (Fin 3)) := by
  obtain ⟨⟨a, u⟩, hg⟩ :=
    (DihedralGroup.affineToMulAut_bijective (n := 3) (by decide) (by decide)).2 α
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 3, Multiplicative.ofAdd b = a :=
    ⟨Multiplicative.toAdd a, ofAdd_toAdd a⟩
  have hα_r_u (i : ZMod 3) : α (.r i) = .r ((u : ZMod 3) * i) := by
    rw [← hg, DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_r]
  have hα_sr_u (i : ZMod 3) : α (.sr i) = .sr ((u : ZMod 3) * i + b) := by
    rw [← hg, DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_sr]; rfl
  have hu : u = -1 := by
    fin_cases u
    · exfalso
      fin_cases b
      · apply hα.ne_one
        ext (i | i)
        · rw [hα_r_u, MulAut.one_apply, DihedralGroup.r.injEq]
          exact one_mul i
        · rw [hα_sr_u, MulAut.one_apply, DihedralGroup.sr.injEq]
          change (1 : ZMod 3) * i + 0 = i
          rw [one_mul, add_zero]
      · have hsq := hα.apply_apply (.sr 0)
        rw [hα_sr_u, hα_sr_u] at hsq
        exact (by decide : DihedralGroup.sr ((1 : ZMod 3) * (1 * 0 + 1) + 1) ≠ .sr 0) hsq
      · have hsq := hα.apply_apply (.sr 0)
        rw [hα_sr_u, hα_sr_u] at hsq
        exact (by decide : DihedralGroup.sr ((1 : ZMod 3) * (1 * 0 + 2) + 2) ≠ .sr 0) hsq
    · rfl
  subst hu
  have hr_notMem (i : ZMod 3) : DihedralGroup.r i ∉ S := fun hmem ↦ by
    refine Set.disjoint_left.mp hS.disjoint_genCayleyOmega (Finset.mem_coe.mpr hmem)
      ⟨DihedralGroup.r (2 * i), ?_⟩
    rw [omegaElem_def, DihedralGroup.inv_r, hα_r_u, Units.val_neg, Units.val_one,
      neg_one_mul, neg_neg, DihedralGroup.r_mul_r]
    congr 1
    calc (2 : ZMod 3) * i + 2 * i = (4 : ZMod 3) * i := by ring
      _ = 1 * i := by rw [show (4 : ZMod 3) = 1 by decide]
      _ = i := one_mul i
  have hSub : S ⊆ d6ReflFinset := fun x hx ↦ by
    rcases x with i | i
    · exact absurd hx (hr_notMem i)
    · fin_cases i <;> decide
  have hSeq : S = d6ReflFinset :=
    Finset.eq_of_subset_of_card_le hSub (by rw [hS.isRegularOfDegree_coe_iff.mp hReg]; decide)
  let e : DihedralGroup 3 ≃ Fin 3 ⊕ Fin 3 :=
    { toFun := fun | .r i => Sum.inl i | .sr j => Sum.inr j
      invFun := fun | Sum.inl i => .r i | Sum.inr j => .sr j
      left_inv := fun x ↦ by cases x <;> rfl
      right_inv := fun s ↦ by cases s <;> rfl }
  refine ⟨⟨e, ?_⟩⟩
  intro x y
  rw [hS.genCayleyGraph_adj, hSeq]
  have hk_mem (k : ZMod 3) : DihedralGroup.sr k ∈ d6ReflFinset := by
    fin_cases k <;> decide
  rcases x with i | i <;> rcases y with j | j
  · refine iff_of_false ?_ ?_
    · rintro (⟨hL, hR⟩ | ⟨hR, hL⟩) <;> cases hR
    · rw [DihedralGroup.inv_r, hα_r_u, Units.val_neg, Units.val_one, neg_one_mul, neg_neg,
        DihedralGroup.r_mul_r]
      simp [d6ReflFinset]
  · refine iff_of_true ?_ ?_
    · change (Sum.inl i : Fin 3 ⊕ Fin 3).isLeft = true ∧
          (Sum.inr j : Fin 3 ⊕ Fin 3).isRight = true ∨
        (Sum.inl i : Fin 3 ⊕ Fin 3).isRight = true ∧ (Sum.inr j : Fin 3 ⊕ Fin 3).isLeft = true
      exact Or.inl ⟨rfl, rfl⟩
    · rw [DihedralGroup.inv_r, hα_r_u, Units.val_neg, Units.val_one, neg_one_mul, neg_neg,
        DihedralGroup.r_mul_sr]
      exact hk_mem (j - i)
  · refine iff_of_true ?_ ?_
    · change (Sum.inr i : Fin 3 ⊕ Fin 3).isLeft = true ∧
          (Sum.inl j : Fin 3 ⊕ Fin 3).isRight = true ∨
        (Sum.inr i : Fin 3 ⊕ Fin 3).isRight = true ∧ (Sum.inl j : Fin 3 ⊕ Fin 3).isLeft = true
      exact Or.inr ⟨rfl, rfl⟩
    · rw [DihedralGroup.inv_sr, hα_sr_u, Units.val_neg, Units.val_one, neg_one_mul,
        DihedralGroup.sr_mul_r]
      exact hk_mem (-i + b + j)
  · refine iff_of_false ?_ ?_
    · rintro (⟨hL, hR⟩ | ⟨hR, hL⟩) <;> cases hL
    · rw [DihedralGroup.inv_sr, hα_sr_u, DihedralGroup.sr_mul_sr]
      simp [d6ReflFinset]

/-- Every cubic generalized Cayley graph of `DihedralGroup 3` ($D_6$) is connected and
integral. -/
theorem connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_three
    (α : MulAut (DihedralGroup 3)) (S : Finset (DihedralGroup 3)) (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (DihedralGroup 3)))
    (hReg : (genCayleyGraph α (S : Set (DihedralGroup 3))).IsRegularOfDegree 3) :
    (genCayleyGraph α (S : Set (DihedralGroup 3))).Connected ∧
      (genCayleyGraph α (S : Set (DihedralGroup 3))).IsIntegral := by
  classical
  obtain ⟨iso⟩ :=
    nonempty_iso_completeBipartite_of_cubic_genCayleyGraph_dihedralGroup_three α S hα hS hReg
  exact ⟨iso.connected_iff.mpr (connected_completeBipartiteGraph_same_succ 2),
    iso.isIntegral_iff.mpr (isIntegral_completeBipartiteGraph_same 3)⟩

end DihedralThree

/-! ### 2. Classification of Cubic Generalized Cayley Graphs on $Q_8$ (`QuaternionGroup 2`) -/

section QuaternionTwo

private def q8Eval (x y : QuaternionGroup 2) : QuaternionGroup 2 → QuaternionGroup 2
  | .a 0 => 1
  | .a 1 => x
  | .a 2 => x * x
  | .a 3 => x * x * x
  | .xa 0 => y
  | .xa 1 => y * x
  | .xa 2 => y * x * x
  | .xa 3 => y * x * x * x

private lemma mulAut_apply_eq_q8Eval (α : MulAut (QuaternionGroup 2)) (g : QuaternionGroup 2) :
    α g = q8Eval (α (.a 1)) (α (.xa 0)) g := by
  rcases g with i | i <;> fin_cases i
  · exact map_one α
  · rfl
  · change α (.a 1 * .a 1) = _; rw [map_mul]; rfl
  · change α (.a 1 * .a 1 * .a 1) = _; rw [map_mul, map_mul]; rfl
  · rfl
  · change α (.xa 0 * .a 1) = _; rw [map_mul]; rfl
  · change α (.xa 0 * .a 1 * .a 1) = _; rw [map_mul, map_mul]; rfl
  · change α (.xa 0 * .a 1 * .a 1 * .a 1) = _; rw [map_mul, map_mul, map_mul]; rfl

private def q8HasBigOmega (x y : QuaternionGroup 2) : Bool :=
  (TauCeti.quaternionElements 2).any fun s ↦
    decide (q8Eval x y s = s⁻¹) &&
      (TauCeti.quaternionElements 2).all fun g ↦ decide (q8Eval x y g⁻¹ * g ≠ s)

private def q8IsInvCand (x y : QuaternionGroup 2) : Bool :=
  decide (x * x = .a 2) && decide (y * y = .a 2) && decide (y * x = x⁻¹ * y) &&
    decide ¬(x = .a 1 ∧ y = .xa 0) &&
    (TauCeti.quaternionElements 2).all (fun g ↦ decide (q8Eval x y (q8Eval x y g) = g)) &&
    q8HasBigOmega x y

private lemma q8IsInvCand_cases (x y : QuaternionGroup 2) (h : q8IsInvCand x y = true) :
    (x = .a 1 ∧ y = .xa 2) ∨ (x = .a 3 ∧ y = .xa 0) ∨ (x = .a 3 ∧ y = .xa 2) := by
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;>
    revert h <;> decide

private def q8ConjXaZero : MulAut (QuaternionGroup 2) :=
  MulAut.conj (QuaternionGroup.xa 0)

private def q8CubicWitnessFinset : Finset (QuaternionGroup 2) :=
  {QuaternionGroup.a 1, QuaternionGroup.xa 0, QuaternionGroup.xa 2}

/-- The quaternion group `QuaternionGroup 2` ($Q_8$, order `8`) admits a cubic generalized Cayley
graph. -/
theorem exists_cubic_genCayleyGraph_quaternionGroup_two :
    ∃ (α : MulAut (QuaternionGroup 2)) (S : Finset (QuaternionGroup 2)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (QuaternionGroup 2)) ∧
        (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsRegularOfDegree 3 := by
  have hS : IsGenCayleySet q8ConjXaZero (q8CubicWitnessFinset : Set (QuaternionGroup 2)) := by
    refine ⟨?_, ?_, ?_⟩
    · ext (i | i) <;> fin_cases i <;> rfl
    · rintro (i | i) <;> fin_cases i <;> decide
    · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
  refine ⟨q8ConjXaZero, q8CubicWitnessFinset, ⟨hS.mul_self, fun h1 ↦ ?_⟩, hS,
    hS.isRegularOfDegree_coe_iff.mpr (by decide)⟩
  have h := DFunLike.congr_fun h1 (QuaternionGroup.a 1)
  exact (by decide : q8ConjXaZero (.a 1) ≠ .a 1) h

private def isQ8B1 : QuaternionGroup 2 → Bool
  | .a _ => true
  | .xa _ => false

private def isQ8B2 : QuaternionGroup 2 → Bool
  | .a i => decide (i = 0 ∨ i = 2)
  | .xa i => decide (i = 0 ∨ i = 2)

private def isQ8B3 : QuaternionGroup 2 → Bool
  | .a i => decide (i = 0 ∨ i = 2)
  | .xa i => decide (i = 1 ∨ i = 3)

private def q8B1Emb : Fin 4 ↪ QuaternionGroup 2 where
  toFun k := .a k
  inj' _ _ h := QuaternionGroup.a.inj h

private def q8B2Emb : Fin 4 ↪ QuaternionGroup 2 where
  toFun | 0 => .a 0 | 1 => .a 2 | 2 => .xa 0 | 3 => .xa 2
  inj' i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

private def q8B3Emb : Fin 4 ↪ QuaternionGroup 2 where
  toFun | 0 => .a 0 | 1 => .a 2 | 2 => .xa 1 | 3 => .xa 3
  inj' i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

private lemma mem_map_q8B1_iff (x : QuaternionGroup 2) :
    x ∈ (Finset.univ : Finset (Fin 4)).map q8B1Emb ↔ isQ8B1 x = true := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma mem_map_q8B2_iff (x : QuaternionGroup 2) :
    x ∈ (Finset.univ : Finset (Fin 4)).map q8B2Emb ↔ isQ8B2 x = true := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma mem_map_q8B3_iff (x : QuaternionGroup 2) :
    x ∈ (Finset.univ : Finset (Fin 4)).map q8B3Emb ↔ isQ8B3 x = true := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma q8_conj_same_part (g₀ x y : QuaternionGroup 2)
    (hg₀ : g₀ = .a 1 ∨ g₀ = .xa 0 ∨ g₀ = .xa 1) :
    (isQ8B1 x = isQ8B1 y → isQ8B1 (g₀ * x⁻¹ * g₀⁻¹ * y) = true) ∧
    (isQ8B2 x = isQ8B2 y → isQ8B2 (g₀ * x⁻¹ * g₀⁻¹ * y) = true) ∧
    (isQ8B3 x = isQ8B3 y → isQ8B3 (g₀ * x⁻¹ * g₀⁻¹ * y) = true) := by
  rcases hg₀ with rfl | rfl | rfl <;>
    rcases x with i | i <;> rcases y with j | j <;>
    fin_cases i <;> fin_cases j <;> decide

/-- Every cubic generalized Cayley graph of `QuaternionGroup 2` ($Q_8$) is isomorphic to the
`3`-dimensional hypercube graph `hypercubeGraph 3`. -/
theorem nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_quaternionGroup_two
    (α : MulAut (QuaternionGroup 2)) (S : Finset (QuaternionGroup 2)) (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (QuaternionGroup 2)))
    (hReg : (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsRegularOfDegree 3) :
    Nonempty (genCayleyGraph α (S : Set (QuaternionGroup 2)) ≃g hypercubeGraph 3) := by
  have hScard : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  have ha2_fix : α (.a 2) = .a 2 := by
    have hsq : α (.a 2) * α (.a 2) = 1 := by
      rw [← map_mul, show (QuaternionGroup.a 2 : QuaternionGroup 2) * .a 2 = 1 by decide, map_one]
    have hne : α (.a 2) ≠ 1 := fun h1 ↦
      (by decide : (QuaternionGroup.a 2 : QuaternionGroup 2) ≠ 1)
        (α.injective (h1.trans (map_one α).symm))
    rcases hz : α (.a 2) with i | i <;> fin_cases i <;> rw [hz] at hsq hne <;>
      first | rfl | exact absurd hsq (by decide) | exact absurd rfl hne
  have hx_sq : α (.a 1) * α (.a 1) = .a 2 := (map_mul α (.a 1) (.a 1)).symm.trans ha2_fix
  have hy_sq : α (.xa 0) * α (.xa 0) = .a 2 := (map_mul α (.xa 0) (.xa 0)).symm.trans ha2_fix
  have hyx : α (.xa 0) * α (.a 1) = (α (.a 1))⁻¹ * α (.xa 0) := by
    calc α (.xa 0) * α (.a 1) = α (.xa 0 * .a 1) := (map_mul α _ _).symm
      _ = α ((.a 1)⁻¹ * .xa 0) := rfl
      _ = (α (.a 1))⁻¹ * α (.xa 0) := by rw [map_mul, map_inv]
  have hne_id : ¬ (α (.a 1) = .a 1 ∧ α (.xa 0) = .xa 0) := by
    rintro ⟨hx1, hy0⟩; apply hα.ne_one; ext g
    rw [mulAut_apply_eq_q8Eval α g, hx1, hy0]; rcases g with i | i <;> fin_cases i <;> rfl
  obtain ⟨s₀, _, hs₀_big⟩ := hS.exists_mem_genCayleyBigOmega_of_odd (hScard ▸ ⟨1, rfl⟩)
  have hcand : q8IsInvCand (α (.a 1)) (α (.xa 0)) = true := by
    simp only [q8IsInvCand, q8HasBigOmega, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
      List.any_eq_true]
    refine ⟨⟨⟨⟨⟨hx_sq, hy_sq⟩, hyx⟩, hne_id⟩, fun g _ ↦ ?_⟩, s₀,
      TauCeti.mem_quaternionElements s₀, ?_, fun g _ ↦ ?_⟩
    · rw [← mulAut_apply_eq_q8Eval α g, ← mulAut_apply_eq_q8Eval α (α g)]
      exact hα.apply_apply g
    · rw [← mulAut_apply_eq_q8Eval α s₀]; exact hs₀_big.2
    · rw [← mulAut_apply_eq_q8Eval α g⁻¹]; exact fun hEq ↦ hs₀_big.1 ⟨g, hEq⟩
  have hα_conj : α = MulAut.conj (.a 1) ∨ α = MulAut.conj (.xa 0) ∨ α = MulAut.conj (.xa 1) := by
    rcases q8IsInvCand_cases (α (.a 1)) (α (.xa 0)) hcand with ⟨h1, h2⟩ | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl (MulEquiv.toMonoidHom_injective (QuaternionGroup.hom_ext h1 h2))
    · exact Or.inr (Or.inl (MulEquiv.toMonoidHom_injective (QuaternionGroup.hom_ext h1 h2)))
    · exact Or.inr (Or.inr (MulEquiv.toMonoidHom_injective (QuaternionGroup.hom_ext h1 h2)))
  have ha0 : (.a 0 : QuaternionGroup 2) ∉ S := fun h ↦ hS.one_notMem (Finset.mem_coe.mpr h)
  have hS_part :
      (∀ s ∈ S, isQ8B1 s = false) ∨ (∀ s ∈ S, isQ8B2 s = false) ∨ (∀ s ∈ S, isQ8B3 s = false) := by
    rcases hα_conj with rfl | rfl | rfl
    · have ha2 : (.a 2 : QuaternionGroup 2) ∉ S :=
        fun h ↦ hS.notMem_omega (.xa 0) (Finset.mem_coe.mpr h)
      have hp : (.a 1 : QuaternionGroup 2) ∈ S ↔ .a 3 ∈ S :=
        ⟨fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h)),
          fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h))⟩
      rcases exists_bool_part_disjoint_of_card_three S hScard (by decide) hp
          isQ8B2 isQ8B3 isQ8B1 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          (fun z hz h1 h3 ↦ by
            rcases z with i | i <;> fin_cases i
            · exact absurd hz ha0
            · exact absurd rfl h1
            · exact absurd hz ha2
            · exact absurd rfl h3
            all_goals decide) with hB2 | hB3 | hB1
      · exact Or.inr (Or.inl hB2)
      · exact Or.inr (Or.inr hB3)
      · exact Or.inl hB1
    · have ha2 : (.a 2 : QuaternionGroup 2) ∉ S :=
        fun h ↦ hS.notMem_omega (.a 1) (Finset.mem_coe.mpr h)
      have hp : (.xa 0 : QuaternionGroup 2) ∈ S ↔ .xa 2 ∈ S :=
        ⟨fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h)),
          fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h))⟩
      rcases exists_bool_part_disjoint_of_card_three S hScard (by decide) hp
          isQ8B1 isQ8B3 isQ8B2 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          (fun z hz h1 h3 ↦ by
            rcases z with i | i <;> fin_cases i
            · exact absurd hz ha0
            · decide
            · exact absurd hz ha2
            · decide
            · exact absurd rfl h1
            · decide
            · exact absurd rfl h3
            · decide) with hB1 | hB3 | hB2
      · exact Or.inl hB1
      · exact Or.inr (Or.inr hB3)
      · exact Or.inr (Or.inl hB2)
    · have ha2 : (.a 2 : QuaternionGroup 2) ∉ S :=
        fun h ↦ hS.notMem_omega (.a 1) (Finset.mem_coe.mpr h)
      have hp : (.xa 1 : QuaternionGroup 2) ∈ S ↔ .xa 3 ∈ S :=
        ⟨fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h)),
          fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h))⟩
      rcases exists_bool_part_disjoint_of_card_three S hScard (by decide) hp
          isQ8B1 isQ8B2 isQ8B3 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
          (fun z hz h1 h3 ↦ by
            rcases z with i | i <;> fin_cases i
            · exact absurd hz ha0
            · decide
            · exact absurd hz ha2
            · decide
            · decide
            · exact absurd rfl h1
            · decide
            · exact absurd rfl h3) with hB1 | hB2 | hB3
      · exact Or.inl hB1
      · exact Or.inr (Or.inl hB2)
      · exact Or.inr (Or.inr hB3)
  obtain ⟨g₀, hg₀, rfl⟩ :
      ∃ g₀ : QuaternionGroup 2, (g₀ = .a 1 ∨ g₀ = .xa 0 ∨ g₀ = .xa 1) ∧ α = MulAut.conj g₀ := by
    rcases hα_conj with h1 | h2 | h3
    exacts [⟨.a 1, Or.inl rfl, h1⟩, ⟨.xa 0, Or.inr (Or.inl rfl), h2⟩,
      ⟨.xa 1, Or.inr (Or.inr rfl), h3⟩]
  have hCardQ8 : Fintype.card (QuaternionGroup 2) = 8 := by
    rw [← Nat.card_eq_fintype_card, QuaternionGroup.nat_card]
  rcases hS_part with hB1 | hB2 | hB3
  · exact nonempty_iso_hypercube_three_of_bool_part hCardQ8 hS hReg isQ8B1 q8B1Emb mem_map_q8B1_iff
      (fun x y ↦ (q8_conj_same_part g₀ x y hg₀).1) hB1
  · exact nonempty_iso_hypercube_three_of_bool_part hCardQ8 hS hReg isQ8B2 q8B2Emb mem_map_q8B2_iff
      (fun x y ↦ (q8_conj_same_part g₀ x y hg₀).2.1) hB2
  · exact nonempty_iso_hypercube_three_of_bool_part hCardQ8 hS hReg isQ8B3 q8B3Emb mem_map_q8B3_iff
      (fun x y ↦ (q8_conj_same_part g₀ x y hg₀).2.2) hB3

/-- Every cubic generalized Cayley graph of `QuaternionGroup 2` ($Q_8$) is connected and
integral. -/
theorem connected_and_isIntegral_of_cubic_genCayleyGraph_quaternionGroup_two
    (α : MulAut (QuaternionGroup 2)) (S : Finset (QuaternionGroup 2)) (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (QuaternionGroup 2)))
    (hReg : (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsRegularOfDegree 3) :
    (genCayleyGraph α (S : Set (QuaternionGroup 2))).Connected ∧
      (genCayleyGraph α (S : Set (QuaternionGroup 2))).IsIntegral := by
  obtain ⟨iso⟩ :=
    nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_quaternionGroup_two α S hα hS hReg
  exact ⟨iso.connected_iff.mpr (connected_hypercubeGraph 3),
    iso.isIntegral_iff.mpr (isIntegral_hypercubeGraph 3)⟩

end QuaternionTwo

/-! ### 3. Classification of Cubic Generalized Cayley Graphs on $D_8 = \mathrm{DihedralGroup}\ 4$ -/

section DihedralFour

private def d8Beta1Fun : DihedralGroup 4 → DihedralGroup 4
  | .r i => .r (-i)
  | .sr i => .sr (-i)

private def d8Beta1 : MulAut (DihedralGroup 4) where
  toFun := d8Beta1Fun
  invFun := d8Beta1Fun
  left_inv := by rintro (i | i) <;> simp [d8Beta1Fun]
  right_inv := by rintro (i | i) <;> simp [d8Beta1Fun]
  map_mul' := by rintro (i | i) (j | j) <;> simp [d8Beta1Fun] <;> ring

private def d8CubicWitnessFinset : Finset (DihedralGroup 4) :=
  {DihedralGroup.r 1, DihedralGroup.r 3, DihedralGroup.sr 0}

/-- The dihedral group `DihedralGroup 4` ($D_8$, order `8`) admits a cubic generalized Cayley
graph. -/
theorem exists_cubic_genCayleyGraph_dihedralGroup_four :
    ∃ (α : MulAut (DihedralGroup 4)) (S : Finset (DihedralGroup 4)),
      IsInvolutory α ∧ IsGenCayleySet α (S : Set (DihedralGroup 4)) ∧
        (genCayleyGraph α (S : Set (DihedralGroup 4))).IsRegularOfDegree 3 := by
  have hS : IsGenCayleySet d8Beta1 (d8CubicWitnessFinset : Set (DihedralGroup 4)) := by
    refine ⟨MulEquiv.ext fun x ↦ ?_, ?_, ?_⟩
    · rcases x with i | i <;> exact congrArg _ (neg_neg i)
    · rintro (i | i) <;> fin_cases i <;> decide
    · rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> decide
  refine ⟨d8Beta1, d8CubicWitnessFinset, ⟨hS.mul_self, fun h1 ↦ ?_⟩, hS,
    hS.isRegularOfDegree_coe_iff.mpr (by decide)⟩
  have h := DFunLike.congr_fun h1 (DihedralGroup.r 1)
  exact (by decide : d8Beta1Fun (.r 1) ≠ .r 1) h

private def isD8K1 : DihedralGroup 4 → Bool
  | .r _ => true
  | .sr _ => false

private def isD8K2 : DihedralGroup 4 → Bool
  | .r i => decide (i = 0 ∨ i = 2)
  | .sr i => decide (i = 0 ∨ i = 2)

private def isD8K3 : DihedralGroup 4 → Bool
  | .r i => decide (i = 0 ∨ i = 2)
  | .sr i => decide (i = 1 ∨ i = 3)

private def d8K1Emb : Fin 4 ↪ DihedralGroup 4 where
  toFun k := .r k
  inj' _ _ h := DihedralGroup.r.inj h

private def d8K2Emb : Fin 4 ↪ DihedralGroup 4 where
  toFun | 0 => .r 0 | 1 => .r 2 | 2 => .sr 0 | 3 => .sr 2
  inj' i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

private def d8K3Emb : Fin 4 ↪ DihedralGroup 4 where
  toFun | 0 => .r 0 | 1 => .r 2 | 2 => .sr 1 | 3 => .sr 3
  inj' i j h := by fin_cases i <;> fin_cases j <;> revert h <;> decide

private lemma mem_map_d8K1_iff (x : DihedralGroup 4) :
    x ∈ (Finset.univ : Finset (Fin 4)).map d8K1Emb ↔ isD8K1 x = true := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma mem_map_d8K2_iff (x : DihedralGroup 4) :
    x ∈ (Finset.univ : Finset (Fin 4)).map d8K2Emb ↔ isD8K2 x = true := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma mem_map_d8K3_iff (x : DihedralGroup 4) :
    x ∈ (Finset.univ : Finset (Fin 4)).map d8K3Emb ↔ isD8K3 x = true := by
  rcases x with i | i <;> fin_cases i <;> decide

private lemma d8_beta1_same_part (x y : DihedralGroup 4) :
    (isD8K1 x = isD8K1 y → isD8K1 (d8Beta1Fun x⁻¹ * y) = true) ∧
    (isD8K2 x = isD8K2 y → isD8K2 (d8Beta1Fun x⁻¹ * y) = true) ∧
    (isD8K3 x = isD8K3 y → isD8K3 (d8Beta1Fun x⁻¹ * y) = true) := by
  rcases x with i | i <;> rcases y with j | j <;> fin_cases i <;> fin_cases j <;> decide

private lemma d8_cubic_beta1_iso_hypercube (S : Finset (DihedralGroup 4))
    (hS : IsGenCayleySet d8Beta1 (S : Set (DihedralGroup 4)))
    (hReg : (genCayleyGraph d8Beta1 (S : Set (DihedralGroup 4))).IsRegularOfDegree 3) :
    Nonempty (genCayleyGraph d8Beta1 (S : Set (DihedralGroup 4)) ≃g hypercubeGraph 3) := by
  have hScard : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  have hr0 : (.r 0 : DihedralGroup 4) ∉ S := fun h ↦ hS.one_notMem (Finset.mem_coe.mpr h)
  have hr2 : (.r 2 : DihedralGroup 4) ∉ S :=
    fun h ↦ hS.notMem_omega (.r 1) (Finset.mem_coe.mpr h)
  have hp : (.sr 1 : DihedralGroup 4) ∈ S ↔ .sr 3 ∈ S :=
    ⟨fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h)),
      fun h ↦ Finset.mem_coe.mp (hS.apply_inv_mem (Finset.mem_coe.mpr h))⟩
  have hCardD8 : Fintype.card (DihedralGroup 4) = 8 := by
    rw [← Nat.card_eq_fintype_card, DihedralGroup.nat_card]
  rcases exists_bool_part_disjoint_of_card_three S hScard (by decide) hp
      isD8K2 isD8K1 isD8K3 ⟨rfl, rfl⟩ ⟨rfl, rfl⟩
      (fun z hz h1 h3 ↦ by
        rcases z with i | i <;> fin_cases i
        · exact absurd hz hr0
        · decide
        · exact absurd hz hr2
        · decide
        · decide
        · exact absurd rfl h1
        · decide
        · exact absurd rfl h3) with hK2 | hK1 | hK3
  · exact nonempty_iso_hypercube_three_of_bool_part hCardD8 hS hReg isD8K2 d8K2Emb mem_map_d8K2_iff
      (fun x y ↦ (d8_beta1_same_part x y).2.1) hK2
  · exact nonempty_iso_hypercube_three_of_bool_part hCardD8 hS hReg isD8K1 d8K1Emb mem_map_d8K1_iff
      (fun x y ↦ (d8_beta1_same_part x y).1) hK1
  · exact nonempty_iso_hypercube_three_of_bool_part hCardD8 hS hReg isD8K3 d8K3Emb mem_map_d8K3_iff
      (fun x y ↦ (d8_beta1_same_part x y).2.2) hK3

private lemma d8_not_mem_bigOmega_of_affine (b : ZMod 4) (u : (ZMod 4)ˣ)
    (hcase : (u = 1 ∧ b = 2) ∨ (u = -1 ∧ b = 1) ∨ (u = -1 ∧ b = 3)) (s₀ : DihedralGroup 4) :
    s₀ ∉ genCayleyBigOmega (DihedralGroup.autOfAffine 4 ⟨Multiplicative.ofAdd b, u⟩) := by
  rintro ⟨hnotOm, hinv⟩
  apply hnotOm
  have hom_r (g : ZMod 4) :
      omegaElem (DihedralGroup.autOfAffine 4 ⟨Multiplicative.ofAdd b, u⟩) (.r g) =
        .r ((u : ZMod 4) * (-g) + g) := by
    simp [omegaElem_def]
  have hom_sr (g : ZMod 4) :
      omegaElem (DihedralGroup.autOfAffine 4 ⟨Multiplicative.ofAdd b, u⟩) (.sr g) =
        .r (g - ((u : ZMod 4) * g + b)) := by
    simp [omegaElem_def]
  rcases hcase with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · rcases s₀ with i | i <;> simp only [DihedralGroup.autOfAffine_r, DihedralGroup.autOfAffine_sr,
      Units.val_one, one_mul, toAdd_ofAdd, DihedralGroup.inv_r, DihedralGroup.inv_sr] at hinv
    · fin_cases i
      · exact ⟨.r 0, hom_r 0⟩
      · exact absurd hinv (by decide)
      · exact ⟨.sr 0, (hom_sr 0).trans (by decide)⟩
      · exact absurd hinv (by decide)
    · fin_cases i <;> exact absurd hinv (by decide)
  · rcases s₀ with i | i <;> simp only [DihedralGroup.autOfAffine_r, DihedralGroup.autOfAffine_sr,
      Units.val_neg, Units.val_one, neg_one_mul, toAdd_ofAdd, DihedralGroup.inv_r,
      DihedralGroup.inv_sr] at hinv
    · fin_cases i
      · exact ⟨.r 0, (hom_r 0).trans (by decide)⟩
      · exact ⟨.sr 1, (hom_sr 1).trans (by decide)⟩
      · exact ⟨.r 1, (hom_r 1).trans (by decide)⟩
      · exact ⟨.sr 0, (hom_sr 0).trans (by decide)⟩
    · fin_cases i <;> exact absurd hinv (by decide)
  · rcases s₀ with i | i <;> simp only [DihedralGroup.autOfAffine_r, DihedralGroup.autOfAffine_sr,
      Units.val_neg, Units.val_one, neg_one_mul, toAdd_ofAdd, DihedralGroup.inv_r,
      DihedralGroup.inv_sr] at hinv
    · fin_cases i
      · exact ⟨.r 0, (hom_r 0).trans (by decide)⟩
      · exact ⟨.sr 0, (hom_sr 0).trans (by decide)⟩
      · exact ⟨.r 1, (hom_r 1).trans (by decide)⟩
      · exact ⟨.sr 1, (hom_sr 1).trans (by decide)⟩
    · fin_cases i <;> exact absurd hinv (by decide)

private lemma units_zmod4_cases (u : (ZMod 4)ˣ) : u = 1 ∨ u = -1 := by
  have hinv : (u : ZMod 4) * ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) = 1 := Units.mul_inv u
  have hx : (u : ZMod 4) = 1 ∨ (u : ZMod 4) = -1 := by
    have hall : ∀ a b : ZMod 4, a * b = 1 → a = 1 ∨ a = -1 := by decide
    exact hall (u : ZMod 4) ((u⁻¹ : (ZMod 4)ˣ) : ZMod 4) hinv
  rcases hx with h1 | h3
  · exact Or.inl (Units.ext h1)
  · exact Or.inr (Units.ext h3)

private def d8GammaFun : DihedralGroup 4 → DihedralGroup 4
  | .r i => .r i
  | .sr i => .sr (i + 3)

private def d8GammaInvFun : DihedralGroup 4 → DihedralGroup 4
  | .r i => .r i
  | .sr i => .sr (i + 1)

private def d8Gamma : MulAut (DihedralGroup 4) where
  toFun := d8GammaFun
  invFun := d8GammaInvFun
  left_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  right_inv := by rintro (i | i) <;> fin_cases i <;> rfl
  map_mul' := by rintro (i | i) (j | j) <;> fin_cases i <;> fin_cases j <;> rfl

/-- Every cubic generalized Cayley graph of `DihedralGroup 4` ($D_8$) is isomorphic to the
`3`-dimensional hypercube graph `hypercubeGraph 3`. -/
theorem nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_dihedralGroup_four
    (α : MulAut (DihedralGroup 4)) (S : Finset (DihedralGroup 4)) (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (DihedralGroup 4)))
    (hReg : (genCayleyGraph α (S : Set (DihedralGroup 4))).IsRegularOfDegree 3) :
    Nonempty (genCayleyGraph α (S : Set (DihedralGroup 4)) ≃g hypercubeGraph 3) := by
  have hScard : S.card = 3 := hS.isRegularOfDegree_coe_iff.mp hReg
  obtain ⟨⟨a, u⟩, hg⟩ :=
    (DihedralGroup.affineToMulAut_bijective (n := 4) (by decide) (by decide)).2 α
  obtain ⟨b, rfl⟩ : ∃ b : ZMod 4, Multiplicative.ofAdd b = a :=
    ⟨Multiplicative.toAdd a, ofAdd_toAdd a⟩
  obtain ⟨s₀, _, hs₀⟩ := hS.exists_mem_genCayleyBigOmega_of_odd (hScard ▸ ⟨1, rfl⟩)
  rcases units_zmod4_cases u with rfl | rfl <;> fin_cases b
  · exfalso; apply hα.ne_one; rw [← hg]; ext (i | i)
    · rw [MulAut.one_apply, DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_r]
      simp
    · rw [MulAut.one_apply, DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_sr]
      change DihedralGroup.sr (1 * i + (0 : ZMod 4)) = .sr i
      rw [one_mul, add_zero]
  · have hsq := hα.apply_apply (.sr 0)
    rw [← hg, DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_sr,
      DihedralGroup.autOfAffine_sr] at hsq
    simp only [Units.val_one, one_mul] at hsq
    exact absurd hsq (by decide)
  · rw [← hg, DihedralGroup.affineToMulAut_apply] at hs₀
    exact absurd hs₀ (d8_not_mem_bigOmega_of_affine 2 1 (Or.inl ⟨rfl, rfl⟩) s₀)
  · have hsq := hα.apply_apply (.sr 0)
    rw [← hg, DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_sr,
      DihedralGroup.autOfAffine_sr] at hsq
    simp only [Units.val_one, one_mul] at hsq
    exact absurd hsq (by decide)
  · have hα_eq : α = d8Beta1 := by
      rw [← hg]; ext (i | i)
      · rw [DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_r]
        simp [d8Beta1, d8Beta1Fun]
      · rw [DihedralGroup.affineToMulAut_apply, DihedralGroup.autOfAffine_sr]
        change DihedralGroup.sr ((-1 : ZMod 4) * i + (0 : ZMod 4)) = .sr (-i)
        rw [neg_one_mul, add_zero]
    subst hα_eq
    exact d8_cubic_beta1_iso_hypercube S hS hReg
  · rw [← hg, DihedralGroup.affineToMulAut_apply] at hs₀
    exact absurd hs₀ (d8_not_mem_bigOmega_of_affine 1 (-1) (Or.inr (Or.inl ⟨rfl, rfl⟩)) s₀)
  · let γ : MulAut (DihedralGroup 4) := d8Gamma
    have hconj_eq : γ * α * γ⁻¹ = d8Beta1 := by
      rw [← hg]
      ext (i | i)
      · simp [γ, d8Gamma, d8GammaFun, d8GammaInvFun, d8Beta1, d8Beta1Fun]
      · have hsr :
            (d8Gamma * (DihedralGroup.affineToMulAut 4) ⟨Multiplicative.ofAdd 2, -1⟩ * d8Gamma⁻¹)
              (.sr i) = d8Beta1 (.sr i) := by
          simp only [MulAut.mul_apply, DihedralGroup.affineToMulAut_apply]
          change d8GammaFun (DihedralGroup.autOfAffine 4 ⟨Multiplicative.ofAdd 2, -1⟩
            (d8GammaInvFun (.sr i))) = d8Beta1 (.sr i)
          simp only [d8GammaInvFun, DihedralGroup.autOfAffine_sr, Units.val_neg, Units.val_one,
            neg_one_mul, toAdd_ofAdd, d8GammaFun, d8Beta1]
          fin_cases i <;> decide
        exact hsr
    let S' : Finset (DihedralGroup 4) := S.image γ
    have hS'_coe : (S' : Set (DihedralGroup 4)) = γ '' (S : Set (DihedralGroup 4)) :=
      Finset.coe_image
    have hS'_gen : IsGenCayleySet d8Beta1 (S' : Set (DihedralGroup 4)) := by
      rw [hS'_coe, ← hconj_eq]; exact hS.conj γ
    have hS'_reg : (genCayleyGraph d8Beta1 (S' : Set (DihedralGroup 4))).IsRegularOfDegree 3 :=
      hS'_gen.isRegularOfDegree_coe_iff.mpr
        ((Finset.card_image_of_injective S γ.injective).trans hScard)
    obtain ⟨iso'⟩ := d8_cubic_beta1_iso_hypercube S' hS'_gen hS'_reg
    have hiso_conj :
        genCayleyGraph α (S : Set (DihedralGroup 4)) ≃g
          genCayleyGraph d8Beta1 (S' : Set (DihedralGroup 4)) := by
      rw [hS'_coe, ← hconj_eq]; exact genCayleyConjIso α γ (S : Set (DihedralGroup 4))
    exact ⟨hiso_conj.trans iso'⟩
  · rw [← hg, DihedralGroup.affineToMulAut_apply] at hs₀
    exact absurd hs₀ (d8_not_mem_bigOmega_of_affine 3 (-1) (Or.inr (Or.inr ⟨rfl, rfl⟩)) s₀)

/-- Every cubic generalized Cayley graph of `DihedralGroup 4` ($D_8$) is connected and integral. -/
theorem connected_and_isIntegral_of_cubic_genCayleyGraph_dihedralGroup_four
    (α : MulAut (DihedralGroup 4)) (S : Finset (DihedralGroup 4)) (hα : IsInvolutory α)
    (hS : IsGenCayleySet α (S : Set (DihedralGroup 4)))
    (hReg : (genCayleyGraph α (S : Set (DihedralGroup 4))).IsRegularOfDegree 3) :
    (genCayleyGraph α (S : Set (DihedralGroup 4))).Connected ∧
      (genCayleyGraph α (S : Set (DihedralGroup 4))).IsIntegral := by
  obtain ⟨iso⟩ :=
    nonempty_iso_hypercube_three_of_cubic_genCayleyGraph_dihedralGroup_four α S hα hS hReg
  exact ⟨iso.connected_iff.mpr (connected_hypercubeGraph 3),
    iso.isIntegral_iff.mpr (isIntegral_hypercubeGraph 3)⟩

end DihedralFour

end Papers.arxiv_2310_19370
