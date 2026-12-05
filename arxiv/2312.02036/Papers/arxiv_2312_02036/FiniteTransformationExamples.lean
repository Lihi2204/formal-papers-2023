module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Minnumol P K, P G Romeo, "On bi-ideals of
   ordered full transformation semigroups", arXiv:2312.02036, https://arxiv.org/abs/2312.02036.
   Original paper copyright (c) 2023 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2312_02036.OrderedTransformationSemigroup

/-!
# Finite Transformation Semigroup Examples $\mathcal{T}_2$ and $\mathcal{T}_3$

This module formalizes Examples 3.7 and 3.8 of Minnumol P K and P G Romeo, *On bi-ideals of
ordered full transformation semigroups* (`arXiv:2312.02036`):

1. **Example 3.7 — Bi-ideals of $\mathcal{T}_2$**:
   - Under the natural partial order `OrdFullTrans (Fin 2)` (`T2`), we formalize the four
     elements `t11`, `t22`, `t12`, `t21`, complete classification `T2_eq_cases`, explicit
     characterization `T2_le_iff`, Cayley table `T2_cayley_table`, right multiplication
     compatibility `instMulRightMonoT2`, failure of left multiplication compatibility
     `errata_T2_not_mulLeftMono` ($t_{11} \le t_{21}$ while
     $t_{11} t_{11} = t_{11} \not\le t_{22} = t_{11} t_{21}$), $\mathscr{D}$-classes
     $\mathscr{D}_1 = \{t_{11}, t_{22}\}$ and $\mathscr{D}_2 = \{t_{12}, t_{21}\}$,
     classification of the four bi-ideal subsets `T2_isBiIdeal_iff_cases`, and ordered
     intra-regularity `isOrdIntraRegular_T2`.
   - Under the discrete partial order `DiscreteOrdFullTrans (Fin 2)` (`T2Disc`), where
     $(\mathcal{T}_2, =)$ is a genuine partially ordered regular semigroup, we formalize the
     four bi-ideals `T2Disc_B1`–`T2Disc_B4` (`T2Disc_biIdeal_eq_cases`), the $4 \times 4$
     Cayley table `T2Disc_biIdeal_cayley_table`, the band property `isBand_biIdeal_T2Disc`,
     ordered intra-regularity `isOrdIntraRegular_T2Disc`, and coincidence of Green's relations on
     $\mathcal{B}(\mathcal{T}_2)$ with $\mathscr{L}'$ and $\mathscr{R}'$
     (`T2Disc_greenL_iff_biIdealGreenLPrime` and `T2Disc_greenR_iff_biIdealGreenRPrime`).
2. **Example 3.8 — Bi-ideals of $\mathcal{T}_3$ and Propositions 2.2 & 2.4**:
   - The three $\mathscr{D}$-classes $\mathscr{D}_1$ (rank $1$, `T3_D1_rank1`), $\mathscr{D}_2$
     (rank $2$), and $\mathscr{D}_3 \cong S_3$ (rank $3$) of $\mathcal{T}_3$
     (`DiscreteOrdFullTrans (Fin 3)`).
   - Proofs of $\mathscr{L}' \subseteq \mathscr{L}_{\mathcal{B}(\mathcal{T}_X)}$ and
     $\mathscr{R}' \subseteq \mathscr{R}_{\mathcal{B}(\mathcal{T}_X)}$ on
     `DiscreteOrdFullTrans X` (`biIdealGreenLPrime_subset_greenL_discreteOrdFullTrans` and
     `biIdealGreenRPrime_subset_greenR_discreteOrdFullTrans`), specializing to $\mathcal{T}_3$ in
     `T3_biIdealGreenLPrime_subset_greenL` and `T3_biIdealGreenRPrime_subset_greenR`.
   - Rank-$2$ bi-ideals `T3_B1`, `T3_B2`, `T3_B3` on $\mathcal{T}_3$ illustrating
     `T3_B1_greenR_B2`
     ($B_1 \mathrel{\mathscr{R}_{\mathcal{B}(\mathcal{T}_3)}} B_2$ and
     $B_1 \mathrel{\mathscr{R}'} B_2$) and `T3_B1_greenL_B3`
     ($B_1 \mathrel{\mathscr{L}_{\mathcal{B}(\mathcal{T}_3)}} B_3$ and
     $B_1 \mathrel{\mathscr{L}'} B_3$).

## Main declarations

- `T2`, `t11`, `t22`, `t12`, `t21`, `T2_eq_cases`, `T2_le_iff`, `T2_cayley_table`,
  `instMulRightMonoT2`, `errata_T2_not_mulLeftMono`, `T2_D_classes`, `T2_isBiIdeal_iff_cases`,
  `isOrdIntraRegular_T2`.
- `T2Disc`, `d11`, `d22`, `d12`, `d21`, `T2Disc_B1`, `T2Disc_B2`, `T2Disc_B3`, `T2Disc_B4`,
  `T2Disc_biIdeal_eq_cases`, `T2Disc_biIdeal_cayley_table`, `isBand_biIdeal_T2Disc`,
  `isOrdIntraRegular_T2Disc`, `T2Disc_greenL_iff_biIdealGreenLPrime`,
  `T2Disc_greenR_iff_biIdealGreenRPrime`.
- `T3`, `T3_D1_rank1`, `biIdealGreenLPrime_subset_greenL_discreteOrdFullTrans`,
  `T3_biIdealGreenLPrime_subset_greenL`,
  `biIdealGreenRPrime_subset_greenR_discreteOrdFullTrans`,
  `T3_biIdealGreenRPrime_subset_greenR`, `T3_B1`, `T3_B2`, `T3_B3`,
  `T3_B1_greenR_B2`, `T3_B1_greenL_B3`.

## Source correspondence

- `main.tex` (`arXiv:2312.02036`):
  - Section 3: Example 3.7 (lines 303–388) and Example 3.8 (lines 390–433); see
    `README.md#formalization-notes` for `errata_T2_not_mulLeftMono` and the
    `DiscreteOrdFullTrans` resolution.
  - Section 2: Propositions 2.2 (`\label{2}`) and 2.4.
-/

@[expose] public section

namespace Papers.arxiv_2312_02036

open scoped Pointwise

/-! ### 1. Example 3.7: $(\mathcal{T}_2, \le)$ with Natural Partial Order -/

section Example37

/-- The ordered full transformation semigroup $(\mathcal{T}_2, \le)$ on $X = \{0, 1\}$ with
natural partial order (Example 3.7). -/
abbrev T2 : Type := OrdFullTrans (Fin 2)

/-- Transformation $(1, 1)$ sending $0 \mapsto 0, 1 \mapsto 0$. -/
def t11 : T2 := OrdFullTrans.ofFun ![0, 0]

/-- Transformation $(2, 2)$ sending $0 \mapsto 1, 1 \mapsto 1$. -/
def t22 : T2 := OrdFullTrans.ofFun ![1, 1]

/-- Identity transformation $(1, 2)$ sending $0 \mapsto 0, 1 \mapsto 1$. -/
def t12 : T2 := OrdFullTrans.ofFun ![0, 1]

/-- Transposition $(2, 1)$ sending $0 \mapsto 1, 1 \mapsto 0$. -/
def t21 : T2 := OrdFullTrans.ofFun ![1, 0]

private theorem T2_ext {f g : T2} (h : ∀ x : Fin 2, f.toFun x = g.toFun x) : f = g := by
  ext; apply MulOpposite.unop_injective; funext x; exact h x

/-- Every element of `T2` is one of `t11`, `t22`, `t12`, `t21`. -/
theorem T2_eq_cases (f : T2) : f = t11 ∨ f = t22 ∨ f = t12 ∨ f = t21 := by
  match h0 : f.toFun 0, h1 : f.toFun 1 with
  | 0, 0 => left; exact T2_ext fun x ↦ by fin_cases x <;> simp [t11, h0, h1]
  | 0, 1 => right; right; left; exact T2_ext fun x ↦ by fin_cases x <;> simp [t12, h0, h1]
  | 1, 0 => right; right; right; exact T2_ext fun x ↦ by fin_cases x <;> simp [t21, h0, h1]
  | 1, 1 => right; left; exact T2_ext fun x ↦ by fin_cases x <;> simp [t22, h0, h1]

/-- Verification of the $4 \times 4$ Cayley table of $\mathcal{T}_2$ (Example 3.7). -/
theorem T2_cayley_table :
    (t11 * t11 = t11 ∧ t11 * t22 = t22 ∧ t11 * t12 = t11 ∧ t11 * t21 = t22) ∧
    (t22 * t11 = t11 ∧ t22 * t22 = t22 ∧ t22 * t12 = t22 ∧ t22 * t21 = t11) ∧
    (t12 * t11 = t11 ∧ t12 * t22 = t22 ∧ t12 * t12 = t12 ∧ t12 * t21 = t21) ∧
    (t21 * t11 = t11 ∧ t21 * t22 = t22 ∧ t21 * t12 = t21 ∧ t21 * t21 = t12) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  · exact T2_ext fun x ↦ by fin_cases x <;> rfl

/-- Explicit description of the natural partial order on $(\mathcal{T}_2, \le)$:
$f \le g \iff f = g \lor (f \in \{t_{11}, t_{22}\} \land g \in \{t_{12}, t_{21}\})$. -/
theorem T2_le_iff (f g : T2) :
    f ≤ g ↔ f = g ∨ (f = t11 ∨ f = t22) ∧ (g = t12 ∨ g = t21) := by
  refine ⟨fun hfg ↦ ?_, fun h ↦ ?_⟩
  · rcases hfg with ⟨_, α, hfαf, hfαg⟩
    rcases T2_eq_cases f with rfl | rfl | rfl | rfl <;>
    rcases T2_eq_cases g with rfl | rfl | rfl | rfl <;>
    try exact Or.inl rfl
    all_goals
      try exact Or.inr ⟨Or.inl rfl, Or.inl rfl⟩
      try exact Or.inr ⟨Or.inl rfl, Or.inr rfl⟩
      try exact Or.inr ⟨Or.inr rfl, Or.inl rfl⟩
      try exact Or.inr ⟨Or.inr rfl, Or.inr rfl⟩
    all_goals
      exfalso
      rcases T2_eq_cases α with rfl | rfl | rfl | rfl
      all_goals
        have h0 := congrArg (fun k : T2 ↦ k.toFun 0) hfαg
        have h1 := congrArg (fun k : T2 ↦ k.toFun 1) hfαg
        have h0' := congrArg (fun k : T2 ↦ k.toFun 0) hfαf
        simp [t11, t22, t12, t21] at h0 h1 h0'
  · obtain ⟨⟨h11, h12, h13, h14⟩, ⟨h21, h22, h23, h24⟩,
      ⟨h31, h32, h33, h34⟩, ⟨h41, h42, h43, h44⟩⟩ := T2_cayley_table
    rcases h with rfl | ⟨rfl | rfl, rfl | rfl⟩
    · exact le_rfl
    · refine ⟨⟨t11.toEndOp, (WithOne.coe_mul _ _).symm.trans
          (congrArg WithOne.coe (congrArg OrdFullTrans.toEndOp h31))⟩,
        t11, h11.symm, h13.symm⟩
    · refine ⟨⟨t11.toEndOp, (WithOne.coe_mul _ _).symm.trans
          (congrArg WithOne.coe (congrArg OrdFullTrans.toEndOp h41))⟩,
        t22, h21.symm, h24.symm⟩
    · refine ⟨⟨t22.toEndOp, (WithOne.coe_mul _ _).symm.trans
          (congrArg WithOne.coe (congrArg OrdFullTrans.toEndOp h32))⟩,
        t22, h22.symm, h23.symm⟩
    · refine ⟨⟨t22.toEndOp, (WithOne.coe_mul _ _).symm.trans
          (congrArg WithOne.coe (congrArg OrdFullTrans.toEndOp h42))⟩,
        t11, h12.symm, h14.symm⟩

/-- On $(\mathcal{T}_2, \le)$, the natural partial order is right-multiplication compatible. -/
local instance instMulRightMonoT2 : MulRightMono T2 where
  elim c a b hab := by
    obtain ⟨⟨h11, h12, h13, h14⟩, ⟨h21, h22, h23, h24⟩,
      ⟨h31, h32, h33, h34⟩, ⟨h41, h42, h43, h44⟩⟩ := T2_cayley_table
    dsimp only [Function.swap] at hab ⊢
    rw [T2_le_iff] at hab ⊢
    rcases hab with rfl | ⟨ha, hb⟩
    · exact Or.inl rfl
    · rcases T2_eq_cases c with rfl | rfl | rfl | rfl <;>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      simp only [h11, h12, h13, h14, h21, h22, h23, h24,
        h31, h32, h33, h34, h41, h42, h43, h44] <;>
      simp

/-- Even on $(\mathcal{T}_2, \le)$, the natural partial order fails left-multiplication
compatibility: $t_{11} \le t_{21}$, yet $t_{11} t_{11} = t_{11} \not\le t_{22} = t_{11} t_{21}$. -/
theorem errata_T2_not_mulLeftMono :
    ∃ a b c : T2, b ≤ c ∧ ¬ (a * b ≤ a * c) := by
  refine ⟨t11, t11, t21, (T2_le_iff t11 t21).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩), ?_⟩
  rw [T2_cayley_table.1.1, T2_cayley_table.1.2.2.2, T2_le_iff]
  rintro (h | ⟨_, h⟩)
  · have := congrArg (fun k : T2 ↦ k.toFun 0) h; simp [t11, t22] at this
  · rcases h with h | h
    · have := congrArg (fun k : T2 ↦ k.toFun 0) h; simp [t22, t12] at this
    · have := congrArg (fun k : T2 ↦ k.toFun 1) h; simp [t22, t21] at this

private theorem T2_ne_11_22 : t11 ≠ t22 := fun h ↦ by
  have := congrArg (fun k : T2 ↦ k.toFun 0) h; simp [t11, t22] at this

private theorem T2_ne_11_12 : t11 ≠ t12 := fun h ↦ by
  have := congrArg (fun k : T2 ↦ k.toFun 1) h; simp [t11, t12] at this

private theorem T2_ne_11_21 : t11 ≠ t21 := fun h ↦ by
  have := congrArg (fun k : T2 ↦ k.toFun 0) h; simp [t11, t21] at this

private theorem T2_ne_22_12 : t22 ≠ t12 := fun h ↦ by
  have := congrArg (fun k : T2 ↦ k.toFun 0) h; simp [t22, t12] at this

private theorem T2_ne_22_21 : t22 ≠ t21 := fun h ↦ by
  have := congrArg (fun k : T2 ↦ k.toFun 1) h; simp [t22, t21] at this

/-- Verification of the two $\mathscr{D}$-classes of $(\mathcal{T}_2, \le)$:
$\mathscr{D}_1 = \{t_{11}, t_{22}\}$ (single $\mathscr{R}$-class, distinct $\mathscr{L}$-classes)
and $\mathscr{D}_2 = \{t_{12}, t_{21}\}$ (single $\mathscr{H}$-class). -/
theorem T2_D_classes :
    OrdGreenR t11 t22 ∧ ¬ OrdGreenL t11 t22 ∧
    OrdGreenL t12 t21 ∧ OrdGreenR t12 t21 ∧ ¬ OrdGreenD t11 t12 := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [ordFullTrans_ordGreenR_iff_ker_eq]
    ext x y; fin_cases x <;> fin_cases y <;> simp [Setoid.ker_def, t11, t22]
  · rw [ordFullTrans_ordGreenL_iff_range_eq]
    intro h
    have h0 : (0 : Fin 2) ∈ Set.range t22.toFun := h ▸ ⟨0, rfl⟩
    rcases h0 with ⟨x, hx⟩; fin_cases x <;> simp [t22] at hx
  · rw [ordFullTrans_ordGreenL_iff_range_eq]
    ext y
    refine ⟨fun _ ↦ ?_, fun _ ↦ ?_⟩
    · fin_cases y
      · exact ⟨1, rfl⟩
      · exact ⟨0, rfl⟩
    · exact ⟨y, by fin_cases y <;> rfl⟩
  · rw [ordFullTrans_ordGreenR_iff_ker_eq]
    ext x y; fin_cases x <;> fin_cases y <;> simp [Setoid.ker_def, t12, t21]
  · intro hD
    let P : T2 → Prop := fun f ↦ f.toFun 0 = f.toFun 1
    have hP : P t12 := by
      refine Relation.EqvGen.rec
        (motive := fun x y _ ↦ P x ↔ P y) ?_ ?_ ?_ ?_ hD |>.mp rfl
      · intro x y hxy
        rcases hxy with hL | hR
        · rw [ordFullTrans_ordGreenL_iff_range_eq] at hL
          rcases T2_eq_cases x with rfl | rfl | rfl | rfl <;>
          rcases T2_eq_cases y with rfl | rfl | rfl | rfl <;>
          simp only [P, t11, t22, t12, t21, OrdFullTrans.toFun_ofFun,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          all_goals
            first
            | decide
            | (exfalso
               have h0 := Set.ext_iff.mp hL 0
               have h1 := Set.ext_iff.mp hL 1
               simp only [Set.mem_range, Fin.exists_fin_two, t11, t22, t12, t21,
                 OrdFullTrans.toFun_ofFun, Matrix.cons_val_zero, Matrix.cons_val_one,
                 Matrix.cons_val_fin_one] at h0 h1
               simp at h0 h1)
        · rw [ordFullTrans_ordGreenR_iff_ker_eq] at hR
          rcases T2_eq_cases x with rfl | rfl | rfl | rfl <;>
          rcases T2_eq_cases y with rfl | rfl | rfl | rfl <;>
          simp only [P, t11, t22, t12, t21, OrdFullTrans.toFun_ofFun,
            Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
          all_goals
            first
            | decide
            | (exfalso
               have h01 := Setoid.ext_iff.mp hR 0 1
               simp [Setoid.ker_def, t11, t22, t12, t21] at h01)
      · intro _; exact Iff.rfl
      · intro _ _ _ ih; exact ih.symm
      · intro _ _ _ _ _ ih1 ih2; exact ih1.trans ih2
    simp [P, t12] at hP

/-- Complete classification of the four bi-ideal subsets of $(\mathcal{T}_2, \le_{\mathrm{nat}})$
(Example 3.7): $\{t_{11}\}$, $\{t_{22}\}$, $\{t_{11}, t_{22}\}$, and $\mathcal{T}_2$. -/
theorem T2_isBiIdeal_iff_cases (B : Set T2) :
    IsBiIdeal B ↔ B = {t11} ∨ B = {t22} ∨ B = {t11, t22} ∨ B = Set.univ := by
  have hlower : ∀ (hB : IsBiIdeal B) {x y : T2}, x ≤ y → y ∈ B → x ∈ B := by
    intro hB x y hxy hy
    rw [← hB.2.2]
    exact mem_lowerClosure.mpr ⟨y, hy, hxy⟩
  refine ⟨fun hB ↦ ?_, fun h ↦ ?_⟩
  · have hsub : t11 ∈ B ∨ t22 ∈ B := by
      obtain ⟨f, hf⟩ := hB.1
      rcases T2_eq_cases f with rfl | rfl | rfl | rfl
      · exact Or.inl hf
      · exact Or.inr hf
      · exact Or.inl (hlower hB ((T2_le_iff t11 t12).mpr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)) hf)
      · exact Or.inl (hlower hB ((T2_le_iff t11 t21).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)) hf)
    by_cases h12 : t12 ∈ B
    · have h11 : t11 ∈ B :=
        hlower hB ((T2_le_iff t11 t12).mpr (Or.inr ⟨Or.inl rfl, Or.inl rfl⟩)) h12
      have h22 : t22 ∈ B :=
        hlower hB ((T2_le_iff t22 t12).mpr (Or.inr ⟨Or.inr rfl, Or.inl rfl⟩)) h12
      have h21 : t21 ∈ B := by
        have heq : t12 * t21 * t12 = t21 := by simp [T2_cayley_table]
        exact heq ▸ hB.2.1 (Set.mul_mem_mul (Set.mul_mem_mul h12 (Set.mem_univ t21)) h12)
      right; right; right
      ext f; rcases T2_eq_cases f with rfl | rfl | rfl | rfl <;>
      simp [h11, h22, h12, h21]
    · by_cases h21 : t21 ∈ B
      · have h11 : t11 ∈ B :=
          hlower hB ((T2_le_iff t11 t21).mpr (Or.inr ⟨Or.inl rfl, Or.inr rfl⟩)) h21
        have h22 : t22 ∈ B :=
          hlower hB ((T2_le_iff t22 t21).mpr (Or.inr ⟨Or.inr rfl, Or.inr rfl⟩)) h21
        have h12' : t12 ∈ B := by
          have heq2 : t21 * t12 * t21 = t12 := by simp [T2_cayley_table]
          exact heq2 ▸ hB.2.1 (Set.mul_mem_mul (Set.mul_mem_mul h21 (Set.mem_univ t12)) h21)
        exact absurd h12' h12
      · by_cases h11 : t11 ∈ B
        · by_cases h22 : t22 ∈ B
          · right; right; left
            ext f; rcases T2_eq_cases f with rfl | rfl | rfl | rfl <;>
            simp [h11, h22, h12, h21, T2_ne_11_12.symm, T2_ne_11_21.symm,
              T2_ne_22_12.symm, T2_ne_22_21.symm]
          · left
            ext f; rcases T2_eq_cases f with rfl | rfl | rfl | rfl <;>
            simp [h11, h22, h12, h21, T2_ne_11_22.symm, T2_ne_11_12.symm, T2_ne_11_21.symm]
        · have h22 : t22 ∈ B := hsub.resolve_left h11
          right; left
          ext f; rcases T2_eq_cases f with rfl | rfl | rfl | rfl <;>
          simp [h11, h22, h12, h21, T2_ne_11_22, T2_ne_22_12.symm, T2_ne_22_21.symm]
  · rcases h with rfl | rfl | rfl | rfl
    · refine ⟨⟨t11, rfl⟩, ?_, Set.Subset.antisymm ?_ subset_lowerClosure⟩
      · rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
        rw [Set.mem_singleton_iff] at hu hv; subst hu hv
        rcases T2_eq_cases s with rfl | rfl | rfl | rfl <;> simp [T2_cayley_table]
      · intro x hx
        rcases mem_lowerClosure.mp hx with ⟨y, hy, hxy⟩
        rw [Set.mem_singleton_iff] at hy; subst hy
        rw [T2_le_iff] at hxy
        rcases hxy with rfl | ⟨_, h2⟩
        · rfl
        · exfalso; rcases h2 with h2 | h2
          · exact T2_ne_11_12 h2
          · exact T2_ne_11_21 h2
    · refine ⟨⟨t22, rfl⟩, ?_, Set.Subset.antisymm ?_ subset_lowerClosure⟩
      · rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
        rw [Set.mem_singleton_iff] at hu hv; subst hu hv
        rcases T2_eq_cases s with rfl | rfl | rfl | rfl <;> simp [T2_cayley_table]
      · intro x hx
        rcases mem_lowerClosure.mp hx with ⟨y, hy, hxy⟩
        rw [Set.mem_singleton_iff] at hy; subst hy
        rw [T2_le_iff] at hxy
        rcases hxy with rfl | ⟨_, h2⟩
        · rfl
        · exfalso; rcases h2 with h2 | h2
          · exact T2_ne_22_12 h2
          · exact T2_ne_22_21 h2
    · refine ⟨⟨t11, Or.inl rfl⟩, ?_, Set.Subset.antisymm ?_ subset_lowerClosure⟩
      · rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
        rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
        rcases T2_eq_cases s with rfl | rfl | rfl | rfl <;> simp [T2_cayley_table]
      · intro x hx
        rcases mem_lowerClosure.mp hx with ⟨y, hy, hxy⟩
        rw [T2_le_iff] at hxy
        rcases hxy with rfl | ⟨hx', _⟩
        · exact hy
        · exact hx'
    · exact ⟨⟨t11, Set.mem_univ _⟩, fun _ _ ↦ Set.mem_univ _,
        Set.Subset.antisymm (fun _ _ ↦ Set.mem_univ _) subset_lowerClosure⟩

/-- $(\mathcal{T}_2, \le)$ is ordered intra-regular (Example 3.7). -/
theorem isOrdIntraRegular_T2 : IsOrdIntraRegular T2 := by
  intro f
  rcases T2_eq_cases f with rfl | rfl | rfl | rfl
  · exact ⟨t11, t11, by simp [T2_cayley_table]⟩
  · exact ⟨t22, t22, by simp [T2_cayley_table]⟩
  · exact ⟨t12, t12, by simp [T2_cayley_table]⟩
  · exact ⟨t12, t21, by simp [T2_cayley_table]⟩

/-- The ordered regular full transformation semigroup $\mathcal{T}_2$ with the discrete order
(`DiscreteOrdFullTrans (Fin 2)`), on which $\mathcal{B}(\mathcal{T}_2)$ is a semigroup. -/
abbrev T2Disc : Type := DiscreteOrdFullTrans (Fin 2)

/-- Transformation $(1, 1)$ in `T2Disc`. -/
def d11 : T2Disc := DiscreteOrdFullTrans.ofFun ![0, 0]

/-- Transformation $(2, 2)$ in `T2Disc`. -/
def d22 : T2Disc := DiscreteOrdFullTrans.ofFun ![1, 1]

/-- Identity transformation $(1, 2)$ in `T2Disc`. -/
def d12 : T2Disc := DiscreteOrdFullTrans.ofFun ![0, 1]

/-- Transposition $(2, 1)$ in `T2Disc`. -/
def d21 : T2Disc := DiscreteOrdFullTrans.ofFun ![1, 0]

private theorem T2Disc_ext {f g : T2Disc} (h : ∀ x : Fin 2, f.toFun x = g.toFun x) : f = g := by
  ext; apply MulOpposite.unop_injective; funext x; exact h x

/-- Every element of `T2Disc` is one of `d11`, `d22`, `d12`, `d21`. -/
theorem T2Disc_eq_cases (f : T2Disc) : f = d11 ∨ f = d22 ∨ f = d12 ∨ f = d21 := by
  match h0 : f.toFun 0, h1 : f.toFun 1 with
  | 0, 0 => left; exact T2Disc_ext fun x ↦ by fin_cases x <;> simp [d11, h0, h1]
  | 0, 1 => right; right; left; exact T2Disc_ext fun x ↦ by fin_cases x <;> simp [d12, h0, h1]
  | 1, 0 => right; right; right; exact T2Disc_ext fun x ↦ by fin_cases x <;> simp [d21, h0, h1]
  | 1, 1 => right; left; exact T2Disc_ext fun x ↦ by fin_cases x <;> simp [d22, h0, h1]

private theorem T2Disc_ne_11_22 : d11 ≠ d22 := fun h ↦ by
  have := congrArg (fun k : T2Disc ↦ k.toFun 0) h; simp [d11, d22] at this

private theorem T2Disc_ne_11_12 : d11 ≠ d12 := fun h ↦ by
  have := congrArg (fun k : T2Disc ↦ k.toFun 1) h; simp [d11, d12] at this

private theorem T2Disc_ne_11_21 : d11 ≠ d21 := fun h ↦ by
  have := congrArg (fun k : T2Disc ↦ k.toFun 0) h; simp [d11, d21] at this

private theorem T2Disc_ne_22_12 : d22 ≠ d12 := fun h ↦ by
  have := congrArg (fun k : T2Disc ↦ k.toFun 0) h; simp [d22, d12] at this

private theorem T2Disc_ne_22_21 : d22 ≠ d21 := fun h ↦ by
  have := congrArg (fun k : T2Disc ↦ k.toFun 1) h; simp [d22, d21] at this

/-- Verification of the $4 \times 4$ Cayley table on `T2Disc`. -/
theorem T2Disc_cayley_table :
    (d11 * d11 = d11 ∧ d11 * d22 = d22 ∧ d11 * d12 = d11 ∧ d11 * d21 = d22) ∧
    (d22 * d11 = d11 ∧ d22 * d22 = d22 ∧ d22 * d12 = d22 ∧ d22 * d21 = d11) ∧
    (d12 * d11 = d11 ∧ d12 * d22 = d22 ∧ d12 * d12 = d12 ∧ d12 * d21 = d21) ∧
    (d21 * d11 = d11 ∧ d21 * d22 = d22 ∧ d21 * d12 = d21 ∧ d21 * d21 = d12) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩ <;>
  · exact T2Disc_ext fun x ↦ by fin_cases x <;> rfl

attribute [local simp] T2Disc_ne_11_22 T2Disc_ne_11_12 T2Disc_ne_11_21
  T2Disc_ne_22_12 T2Disc_ne_22_21 T2Disc_cayley_table

private theorem T2Disc_ne_22_11 : d22 ≠ d11 := T2Disc_ne_11_22.symm
private theorem T2Disc_ne_12_11 : d12 ≠ d11 := T2Disc_ne_11_12.symm
private theorem T2Disc_ne_21_11 : d21 ≠ d11 := T2Disc_ne_11_21.symm
private theorem T2Disc_ne_12_22 : d12 ≠ d22 := T2Disc_ne_22_12.symm
private theorem T2Disc_ne_21_22 : d21 ≠ d22 := T2Disc_ne_22_21.symm

attribute [local simp] T2Disc_ne_22_11 T2Disc_ne_12_11 T2Disc_ne_21_11
  T2Disc_ne_12_22 T2Disc_ne_21_22

/-- Bi-ideal $B_1 = \{d_{11}\}$ of `T2Disc`. -/
def T2Disc_B1 : BiIdeal T2Disc where
  carrier := {d11}
  nonempty' := ⟨d11, rfl⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    rw [Set.mem_singleton_iff] at hu hv; subst hu hv
    rcases T2Disc_eq_cases s with rfl | rfl | rfl | rfl <;> simp
  isLowerSet' := fun _ _ h hy ↦ h ▸ hy

/-- Bi-ideal $B_2 = \{d_{22}\}$ of `T2Disc`. -/
def T2Disc_B2 : BiIdeal T2Disc where
  carrier := {d22}
  nonempty' := ⟨d22, rfl⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    rw [Set.mem_singleton_iff] at hu hv; subst hu hv
    rcases T2Disc_eq_cases s with rfl | rfl | rfl | rfl <;> simp
  isLowerSet' := fun _ _ h hy ↦ h ▸ hy

/-- Bi-ideal $B_3 = \{d_{11}, d_{22}\}$ of `T2Disc`. -/
def T2Disc_B3 : BiIdeal T2Disc where
  carrier := {d11, d22}
  nonempty' := ⟨d11, Or.inl rfl⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    rcases hu with rfl | rfl <;> rcases hv with rfl | rfl <;>
    rcases T2Disc_eq_cases s with rfl | rfl | rfl | rfl <;> simp
  isLowerSet' := fun _ _ h hy ↦ h ▸ hy

/-- Bi-ideal $B_4 = \mathcal{T}_2$ of `T2Disc`. -/
def T2Disc_B4 : BiIdeal T2Disc := BiIdeal.topOfNonempty

@[local simp] private theorem T2Disc_mem_B1 (f : T2Disc) : f ∈ T2Disc_B1 ↔ f = d11 := Iff.rfl
@[local simp] private theorem T2Disc_mem_B2 (f : T2Disc) : f ∈ T2Disc_B2 ↔ f = d22 := Iff.rfl
@[local simp] private theorem T2Disc_mem_B3 (f : T2Disc) :
    f ∈ T2Disc_B3 ↔ f = d11 ∨ f = d22 := Iff.rfl
@[local simp] private theorem T2Disc_mem_B4 (f : T2Disc) : f ∈ T2Disc_B4 ↔ True := Iff.rfl

/-- Complete classification of the four bi-ideals of `T2Disc` (Example 3.7). -/
theorem T2Disc_biIdeal_eq_cases (B : BiIdeal T2Disc) :
    B = T2Disc_B1 ∨ B = T2Disc_B2 ∨ B = T2Disc_B3 ∨ B = T2Disc_B4 := by
  have hsub : d11 ∈ B ∨ d22 ∈ B := by
    obtain ⟨f, hf⟩ := B.nonempty
    rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl
    · exact Or.inl hf
    · exact Or.inr hf
    · left
      have heq : d12 * d11 * d12 = d11 := by simp
      exact heq ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hf (Set.mem_univ d11)) hf)
    · right
      have heq : d21 * d11 * d21 = d22 := by simp
      exact heq ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hf (Set.mem_univ d11)) hf)
  by_cases h12 : d12 ∈ B
  · have h11 : d11 ∈ B := by
      have heq : d12 * d11 * d12 = d11 := by simp
      exact heq ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h12 (Set.mem_univ d11)) h12)
    have h22 : d22 ∈ B := by
      have heq : d12 * d22 * d12 = d22 := by simp
      exact heq ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h12 (Set.mem_univ d22)) h12)
    have h21 : d21 ∈ B := by
      have heq : d12 * d21 * d12 = d21 := by simp
      exact heq ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h12 (Set.mem_univ d21)) h12)
    right; right; right
    ext f; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp [h11, h22, h12, h21]
  · by_cases h21 : d21 ∈ B
    · have h12' : d12 ∈ B := by
        have heq2 : d21 * d12 * d21 = d12 := by simp
        exact heq2 ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h21 (Set.mem_univ d12)) h21)
      exact absurd h12' h12
    · by_cases h11 : d11 ∈ B
      · by_cases h22 : d22 ∈ B
        · right; right; left
          ext f; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp [h11, h22, h12, h21]
        · left
          ext f; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp [h11, h22, h12, h21]
      · have h22 : d22 ∈ B := hsub.resolve_left h11
        right; left
        ext f; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp [h11, h22, h12, h21]

/-- Verification of all $16$ entries of the Cayley table of $\mathcal{B}(\mathcal{T}_2)$
(Example 3.7). -/
@[local simp] theorem T2Disc_biIdeal_cayley_table :
    (T2Disc_B1 * T2Disc_B1 = T2Disc_B1 ∧ T2Disc_B1 * T2Disc_B2 = T2Disc_B2 ∧
     T2Disc_B1 * T2Disc_B3 = T2Disc_B3 ∧ T2Disc_B1 * T2Disc_B4 = T2Disc_B3) ∧
    (T2Disc_B2 * T2Disc_B1 = T2Disc_B1 ∧ T2Disc_B2 * T2Disc_B2 = T2Disc_B2 ∧
     T2Disc_B2 * T2Disc_B3 = T2Disc_B3 ∧ T2Disc_B2 * T2Disc_B4 = T2Disc_B3) ∧
    (T2Disc_B3 * T2Disc_B1 = T2Disc_B1 ∧ T2Disc_B3 * T2Disc_B2 = T2Disc_B2 ∧
     T2Disc_B3 * T2Disc_B3 = T2Disc_B3 ∧ T2Disc_B3 * T2Disc_B4 = T2Disc_B3) ∧
    (T2Disc_B4 * T2Disc_B1 = T2Disc_B1 ∧ T2Disc_B4 * T2Disc_B2 = T2Disc_B2 ∧
     T2Disc_B4 * T2Disc_B3 = T2Disc_B3 ∧ T2Disc_B4 * T2Disc_B4 = T2Disc_B4) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d22, by simp, d11, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d22, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d22, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d22, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d22, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d22, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
  · ext f; rw [BiIdeal.mem_mul_iff]; refine ⟨?_, ?_⟩
    · rintro ⟨u, hu, v, hv, huv⟩; change _ = _ at huv
      rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases u with rfl | rfl | rfl | rfl <;>
      rcases T2Disc_eq_cases v with rfl | rfl | rfl | rfl <;> simp at hu hv huv ⊢
    · intro hf; rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl <;> simp at hf
      · exact ⟨d11, by simp, d11, by simp, by change _ = _; simp⟩
      · exact ⟨d11, by simp, d22, by simp, by change _ = _; simp⟩
      · exact ⟨d12, by simp, d12, by simp, by change _ = _; simp⟩
      · exact ⟨d12, by simp, d21, by simp, by change _ = _; simp⟩

/-- From the Cayley table of $\mathcal{B}(\mathcal{T}_2)$, $\mathcal{B}(\mathcal{T}_2)$ is a
band (every bi-ideal is idempotent). -/
theorem isBand_biIdeal_T2Disc : Semigroup.IsBand (BiIdeal T2Disc) := by
  intro B
  rcases T2Disc_biIdeal_eq_cases B with rfl | rfl | rfl | rfl <;> simp

/-- By Theorem 1.6, since $\mathcal{B}(\mathcal{T}_2)$ is a band, $\mathcal{T}_2$ is both
ordered regular and ordered intra-regular (Example 3.7). -/
theorem isOrdIntraRegular_T2Disc : IsOrdIntraRegular T2Disc :=
  (isOrdRegular_and_isOrdIntraRegular_iff_isBand_biIdeal.mpr isBand_biIdeal_T2Disc).2

private theorem T2Disc_not_ordGreenL_d11_d22 : ¬ OrdGreenL d11 d22 := by
  rw [DiscreteOrdFullTrans.ordGreenL_iff_range_eq]
  intro h
  have h0 : (0 : Fin 2) ∈ Set.range d22.toFun := h ▸ ⟨0, rfl⟩
  rcases h0 with ⟨x, hx⟩; fin_cases x <;> simp [d22] at hx

private theorem T2Disc_ordGreenR_d11_d22 : OrdGreenR d11 d22 := by
  rw [DiscreteOrdFullTrans.ordGreenR_iff_ker_eq]
  ext x y; fin_cases x <;> fin_cases y <;> simp [Setoid.ker_def, d11, d22]

private theorem T2Disc_not_ordGreenD_d11_d12 : ¬ OrdGreenD d11 d12 := by
  intro hD
  let P : T2Disc → Prop := fun f ↦ f.toFun 0 = f.toFun 1
  have hP : P d12 := by
    refine Relation.EqvGen.rec
      (motive := fun x y _ ↦ P x ↔ P y) ?_ ?_ ?_ ?_ hD |>.mp rfl
    · intro x y hxy
      rcases hxy with hL | hR
      · rw [DiscreteOrdFullTrans.ordGreenL_iff_range_eq] at hL
        rcases T2Disc_eq_cases x with rfl | rfl | rfl | rfl <;>
        rcases T2Disc_eq_cases y with rfl | rfl | rfl | rfl <;>
        simp only [P, d11, d22, d12, d21, DiscreteOrdFullTrans.toFun_ofFun,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        all_goals
          first
          | decide
          | (exfalso
             have h0 := Set.ext_iff.mp hL 0
             have h1 := Set.ext_iff.mp hL 1
             simp only [Set.mem_range, Fin.exists_fin_two, d11, d22, d12, d21,
               DiscreteOrdFullTrans.toFun_ofFun, Matrix.cons_val_zero, Matrix.cons_val_one,
               Matrix.cons_val_fin_one] at h0 h1
             simp at h0 h1)
      · rw [DiscreteOrdFullTrans.ordGreenR_iff_ker_eq] at hR
        rcases T2Disc_eq_cases x with rfl | rfl | rfl | rfl <;>
        rcases T2Disc_eq_cases y with rfl | rfl | rfl | rfl <;>
        simp only [P, d11, d22, d12, d21, DiscreteOrdFullTrans.toFun_ofFun,
          Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
        all_goals
          first
          | decide
          | (exfalso
             have h01 := Setoid.ext_iff.mp hR 0 1
             simp [Setoid.ker_def, d11, d22, d12, d21] at h01)
    · intro _; exact Iff.rfl
    · intro _ _ _ ih; exact ih.symm
    · intro _ _ _ _ _ ih1 ih2; exact ih1.trans ih2
  simp [P, d12] at hP

private theorem T2Disc_not_ordGreenD_d22_d12 : ¬ OrdGreenD d22 d12 := fun h ↦
  T2Disc_not_ordGreenD_d11_d12
    (Relation.EqvGen.trans _ _ _ (Relation.EqvGen.rel _ _ (Or.inr T2Disc_ordGreenR_d11_d22)) h)

private theorem T2Disc_biIdeal_eq_iff (A B : BiIdeal T2Disc) :
    A = B ↔ (d11 ∈ A ↔ d11 ∈ B) ∧ (d22 ∈ A ↔ d22 ∈ B) ∧ (d12 ∈ A ↔ d12 ∈ B) := by
  refine ⟨fun h ↦ h ▸ ⟨Iff.rfl, Iff.rfl, Iff.rfl⟩, fun ⟨h11, h22, h12⟩ ↦ ?_⟩
  ext f
  rcases T2Disc_eq_cases f with rfl | rfl | rfl | rfl
  · exact h11
  · exact h22
  · exact h12
  · have h21A : d21 ∈ A ↔ d12 ∈ A := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have heq : d21 * d12 * d21 = d12 := by simp
        exact heq ▸ A.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h (Set.mem_univ d12)) h)
      · have heq : d12 * d21 * d12 = d21 := by simp
        exact heq ▸ A.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h (Set.mem_univ d21)) h)
    have h21B : d21 ∈ B ↔ d12 ∈ B := by
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have heq : d21 * d12 * d21 = d12 := by simp
        exact heq ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h (Set.mem_univ d12)) h)
      · have heq : d12 * d21 * d12 = d21 := by simp
        exact heq ▸ B.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul h (Set.mem_univ d21)) h)
    exact h21A.trans (h12.trans h21B.symm)

/-- On $\mathcal{B}(\mathcal{T}_2)$, $\mathscr{L}_{\mathcal{B}(\mathcal{T}_2)}$ coincides with
$\mathscr{L}'$ (Example 3.7). -/
theorem T2Disc_greenL_iff_biIdealGreenLPrime (A B : BiIdeal T2Disc) :
    Semigroup.GreenL A B ↔ BiIdealGreenLPrime A B := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases T2Disc_biIdeal_eq_cases A with rfl | rfl | rfl | rfl <;>
    rcases T2Disc_biIdeal_eq_cases B with rfl | rfl | rfl | rfl <;>
    try exact (biIdealGreenLPrime_equivalence (S := T2Disc)).refl _
    all_goals
      exfalso
      rcases h with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
      cases u with
      | one => rw [one_mul, WithOne.coe_inj, T2Disc_biIdeal_eq_iff] at hu; simp at hu
      | coe X =>
        rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
        cases v with
        | one => rw [one_mul, WithOne.coe_inj, T2Disc_biIdeal_eq_iff] at hv; simp at hv
        | coe Y =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
          rcases T2Disc_biIdeal_eq_cases X with rfl | rfl | rfl | rfl <;>
          rcases T2Disc_biIdeal_eq_cases Y with rfl | rfl | rfl | rfl <;>
          rw [T2Disc_biIdeal_eq_iff] at hu hv <;> simp at hu hv
  · have hnotL12 : ∀ {w : T2Disc}, (w = d11 ∨ w = d22) → ¬ OrdGreenL w d12 := by
      rintro w (rfl | rfl) hL
      · exact T2Disc_not_ordGreenD_d11_d12 (Relation.EqvGen.rel _ _ (Or.inl hL))
      · exact T2Disc_not_ordGreenD_d22_d12 (Relation.EqvGen.rel _ _ (Or.inl hL))
    rcases T2Disc_biIdeal_eq_cases A with rfl | rfl | rfl | rfl <;>
    rcases T2Disc_biIdeal_eq_cases B with rfl | rfl | rfl | rfl
    · exact (Semigroup.greenL_equivalence).refl _
    · obtain ⟨y, hy, hL⟩ := h.1 d11 (by simp)
      simp only [T2Disc_B2] at hy; subst hy
      exact False.elim (T2Disc_not_ordGreenL_d11_d22 hL)
    · obtain ⟨x, hx, hL⟩ := h.2 d22 (by simp)
      simp only [T2Disc_B1] at hx; subst hx
      exact False.elim (T2Disc_not_ordGreenL_d11_d22 hL)
    · obtain ⟨x, hx, hL⟩ := h.2 d12 (by simp)
      simp only [T2Disc_B1] at hx; subst hx
      exact False.elim (hnotL12 (Or.inl rfl) hL)
    · obtain ⟨y, hy, hL⟩ := h.1 d22 (by simp)
      simp only [T2Disc_B1] at hy; subst hy
      exact False.elim (T2Disc_not_ordGreenL_d11_d22 hL.symm)
    · exact (Semigroup.greenL_equivalence).refl _
    · obtain ⟨x, hx, hL⟩ := h.2 d11 (by simp)
      simp only [T2Disc_B2] at hx; subst hx
      exact False.elim (T2Disc_not_ordGreenL_d11_d22 hL.symm)
    · obtain ⟨x, hx, hL⟩ := h.2 d12 (by simp)
      simp only [T2Disc_B2] at hx; subst hx
      exact False.elim (hnotL12 (Or.inr rfl) hL)
    · obtain ⟨y, hy, hL⟩ := h.1 d22 (by simp)
      simp only [T2Disc_B1] at hy; subst hy
      exact False.elim (T2Disc_not_ordGreenL_d11_d22 hL.symm)
    · obtain ⟨y, hy, hL⟩ := h.1 d11 (by simp)
      simp only [T2Disc_B2] at hy; subst hy
      exact False.elim (T2Disc_not_ordGreenL_d11_d22 hL)
    · exact (Semigroup.greenL_equivalence).refl _
    · obtain ⟨x, hx, hL⟩ := h.2 d12 (by simp)
      simp only [T2Disc_B3] at hx
      exact False.elim (hnotL12 hx hL)
    · obtain ⟨y, hy, hL⟩ := h.1 d12 (by simp)
      simp only [T2Disc_B1] at hy; subst hy
      exact False.elim (hnotL12 (Or.inl rfl) (ordGreenL_equivalence.symm hL))
    · obtain ⟨y, hy, hL⟩ := h.1 d12 (by simp)
      simp only [T2Disc_B2] at hy; subst hy
      exact False.elim (hnotL12 (Or.inr rfl) (ordGreenL_equivalence.symm hL))
    · obtain ⟨y, hy, hL⟩ := h.1 d12 (by simp)
      simp only [T2Disc_B3] at hy
      exact False.elim (hnotL12 hy (ordGreenL_equivalence.symm hL))
    · exact (Semigroup.greenL_equivalence).refl _

/-- On $\mathcal{B}(\mathcal{T}_2)$, $\mathscr{R}_{\mathcal{B}(\mathcal{T}_2)}$ coincides with
$\mathscr{R}'$ (Example 3.7). -/
theorem T2Disc_greenR_iff_biIdealGreenRPrime (A B : BiIdeal T2Disc) :
    Semigroup.GreenR A B ↔ BiIdealGreenRPrime A B := by
  have h12 : Semigroup.GreenR T2Disc_B1 T2Disc_B2 :=
    ⟨⟨T2Disc_B1, (WithOne.coe_mul _ _).symm.trans (congrArg _ (by simp))⟩,
     ⟨T2Disc_B2, (WithOne.coe_mul _ _).symm.trans (congrArg _ (by simp))⟩⟩
  have h13 : Semigroup.GreenR T2Disc_B1 T2Disc_B3 :=
    ⟨⟨T2Disc_B1, (WithOne.coe_mul _ _).symm.trans (congrArg _ (by simp))⟩,
     ⟨T2Disc_B3, (WithOne.coe_mul _ _).symm.trans (congrArg _ (by simp))⟩⟩
  have h23 : Semigroup.GreenR T2Disc_B2 T2Disc_B3 :=
    (Semigroup.greenR_equivalence).symm h12 |>.trans h13
  have hR12 : BiIdealGreenRPrime T2Disc_B1 T2Disc_B2 :=
    ⟨fun x hx ↦ ⟨d22, rfl, (show x = d11 from hx) ▸ T2Disc_ordGreenR_d11_d22⟩,
     fun y hy ↦ ⟨d11, rfl, (show y = d22 from hy) ▸ T2Disc_ordGreenR_d11_d22⟩⟩
  have hR13 : BiIdealGreenRPrime T2Disc_B1 T2Disc_B3 :=
    ⟨fun x hx ↦ ⟨d11, Or.inl rfl, (show x = d11 from hx) ▸ rfl⟩,
     fun y hy ↦ by rcases hy with rfl | rfl
                   · exact ⟨d11, rfl, rfl⟩
                   · exact ⟨d11, rfl, T2Disc_ordGreenR_d11_d22⟩⟩
  have hR23 : BiIdealGreenRPrime T2Disc_B2 T2Disc_B3 :=
    (biIdealGreenRPrime_equivalence (S := T2Disc)).symm hR12 |>.trans hR13
  have hnotR12 : ∀ {w : T2Disc}, (w = d11 ∨ w = d22) → ¬ OrdGreenR w d12 := by
    rintro w (rfl | rfl) hR
    · exact T2Disc_not_ordGreenD_d11_d12 (Relation.EqvGen.rel _ _ (Or.inr hR))
    · exact T2Disc_not_ordGreenD_d22_d12 (Relation.EqvGen.rel _ _ (Or.inr hR))
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rcases T2Disc_biIdeal_eq_cases A with rfl | rfl | rfl | rfl <;>
    rcases T2Disc_biIdeal_eq_cases B with rfl | rfl | rfl | rfl <;>
    first
    | exact (biIdealGreenRPrime_equivalence (S := T2Disc)).refl _
    | exact hR12
    | exact hR12.symm
    | exact hR13
    | exact hR13.symm
    | exact hR23
    | exact hR23.symm
    | (exfalso
       rcases h with ⟨⟨u, hu⟩, ⟨v, hv⟩⟩
       cases u with
       | one => rw [mul_one, WithOne.coe_inj, T2Disc_biIdeal_eq_iff] at hu; simp at hu
       | coe X =>
         rw [← WithOne.coe_mul, WithOne.coe_inj] at hu
         cases v with
         | one => rw [mul_one, WithOne.coe_inj, T2Disc_biIdeal_eq_iff] at hv; simp at hv
         | coe Y =>
           rw [← WithOne.coe_mul, WithOne.coe_inj] at hv
           rcases T2Disc_biIdeal_eq_cases X with rfl | rfl | rfl | rfl <;>
           rcases T2Disc_biIdeal_eq_cases Y with rfl | rfl | rfl | rfl <;>
           rw [T2Disc_biIdeal_eq_iff] at hu hv <;> simp at hu hv)
  · rcases T2Disc_biIdeal_eq_cases A with rfl | rfl | rfl | rfl <;>
    rcases T2Disc_biIdeal_eq_cases B with rfl | rfl | rfl | rfl <;>
    first
    | exact (Semigroup.greenR_equivalence).refl _
    | exact h12
    | exact h12.symm
    | exact h13
    | exact h13.symm
    | exact h23
    | exact h23.symm
    | (exfalso
       rcases h with ⟨h1, h2⟩
       first
       | (obtain ⟨w, hw, hR⟩ := h2 d12 (by simp)
          exact hnotR12 (by simp at hw; tauto) hR)
       | (obtain ⟨w, hw, hR⟩ := h1 d12 (by simp)
          exact hnotR12 (by simp at hw; tauto) (ordGreenR_equivalence.symm hR)))

end Example37

/-! ### 2. Example 3.8 ($\mathcal{T}_3$) and Rank-$2$ Bi-Ideal Examples -/

section Example38

/-- The ordered full transformation semigroup $\mathcal{T}_3$ on $X = \{0, 1, 2\}$. -/
abbrev T3 : Type := DiscreteOrdFullTrans (Fin 3)

/-- General inclusion $\mathscr{L}' \subseteq \mathscr{L}_{\mathcal{B}(\mathcal{T}_X)}$ on
`DiscreteOrdFullTrans X` for every type `X : Type*`, specializing to $\mathcal{T}_3$ in
Example 3.8. -/
theorem biIdealGreenLPrime_subset_greenL_discreteOrdFullTrans {X : Type*}
    {A B : BiIdeal (DiscreteOrdFullTrans X)} (hAB : BiIdealGreenLPrime A B) :
    Semigroup.GreenL A B := by
  classical
  have hside : ∀ {U V : BiIdeal (DiscreteOrdFullTrans X)},
      BiIdealGreenLPrime U V → ∃ Z : BiIdeal (DiscreteOrdFullTrans X), U = Z * V := by
    intro U V hUV
    let Z : BiIdeal (DiscreteOrdFullTrans X) :=
      { carrier := (lowerClosure ((U : Set (DiscreteOrdFullTrans X)) * Set.univ) :
          Set (DiscreteOrdFullTrans X))
        nonempty' := by
          obtain ⟨u₀, hu₀⟩ := U.nonempty
          exact ⟨u₀ * u₀, subset_lowerClosure ⟨u₀, hu₀, u₀, Set.mem_univ _, rfl⟩⟩
        mul_subset' := by
          rintro _ ⟨_, ⟨x, hx, s, _, rfl⟩, y, _, rfl⟩
          rcases hx with ⟨_, ⟨u, hu, t, _, rfl⟩, hxu⟩
          have hxu' : x = u * t := hxu
          dsimp only
          refine ⟨u * (t * s * y), ⟨u, hu, t * s * y, Set.mem_univ _, rfl⟩, ?_⟩
          rw [hxu']
          simp only [mul_assoc]
          exact le_rfl
        isLowerSet' := (lowerClosure _).lower }
    refine ⟨Z, ?_⟩
    ext w
    rw [BiIdeal.mem_mul_iff]
    refine ⟨fun hwU ↦ ?_, fun ⟨z, hz, v, hv, hwzv⟩ ↦ ?_⟩
    · obtain ⟨v, hvV, hwLv⟩ := hUV.1 w hwU
      have hrange : Set.range w.toFun = Set.range v.toFun :=
        DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mp hwLv
      let pre : X → X := fun y ↦
        if hy : y ∈ Set.range v.toFun then Classical.choose hy else y
      have hpre : ∀ i : X, v.toFun (pre (w.toFun i)) = w.toFun i := by
        intro i
        have hi : w.toFun i ∈ Set.range v.toFun := hrange ▸ ⟨i, rfl⟩
        simp only [pre, hi, ↓reduceDIte]
        exact Classical.choose_spec hi
      let x : DiscreteOrdFullTrans X :=
        DiscreteOrdFullTrans.ofFun fun i ↦ pre (w.toFun i)
      have hxv : x * v = w := by
        apply DiscreteOrdFullTrans.ext
        apply MulOpposite.unop_injective
        funext i
        exact hpre i
      have hker : Setoid.ker x.toFun = Setoid.ker w.toFun := by
        ext i₁ i₂
        change x.toFun i₁ = x.toFun i₂ ↔ w.toFun i₁ = w.toFun i₂
        refine ⟨fun hEq ↦ ?_, fun hEq ↦ ?_⟩
        · have := congrArg v.toFun hEq
          simpa [x] using (hpre i₁).symm.trans (this.trans (hpre i₂))
        · simp only [x, DiscreteOrdFullTrans.toFun_ofFun, hEq]
      have hxR : Semigroup.GreenR x.toEndOp w.toEndOp :=
        Semigroup.endOp_greenR_iff_ker_eq.mpr hker
      obtain ⟨⟨s, hs⟩, _⟩ := hxR
      have hxZ : x ∈ Z := by
        cases s with
        | one =>
          rw [mul_one, WithOne.coe_inj] at hs
          have hxw : x = w := DiscreteOrdFullTrans.ext hs.symm
          obtain ⟨t, ht⟩ := DiscreteOrdFullTrans.isOrdRegular X w
          refine ⟨w * (t * w), ⟨w, hwU, t * w, Set.mem_univ _, rfl⟩, ?_⟩
          rw [← mul_assoc]
          exact hxw ▸ ht
        | coe s =>
          rw [← WithOne.coe_mul, WithOne.coe_inj] at hs
          have hxw : x = w * ⟨s⟩ := DiscreteOrdFullTrans.ext hs.symm
          exact ⟨w * ⟨s⟩, ⟨w, hwU, ⟨s⟩, Set.mem_univ _, rfl⟩, hxw⟩
      exact ⟨x, hxZ, v, hvV, hxv.symm⟩
    · rcases hz with ⟨_, ⟨u, huU, t, _, rfl⟩, hzut⟩
      have hzut' : z = u * t := hzut
      obtain ⟨u', hu'U, hvLu'⟩ := hUV.2 v hv
      have hrange : Set.range v.toFun = Set.range u'.toFun :=
        DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mp hvLu'.symm
      let pre : X → X := fun y ↦
        if hy : y ∈ Set.range u'.toFun then Classical.choose hy else y
      have hpre : ∀ i : X, u'.toFun (pre (v.toFun i)) = v.toFun i := by
        intro i
        have hi : v.toFun i ∈ Set.range u'.toFun := hrange ▸ ⟨i, rfl⟩
        simp only [pre, hi, ↓reduceDIte]
        exact Classical.choose_spec hi
      let s : DiscreteOrdFullTrans X :=
        DiscreteOrdFullTrans.ofFun fun i ↦ pre (v.toFun i)
      have hvsu' : v = s * u' := by
        apply DiscreteOrdFullTrans.ext
        apply MulOpposite.unop_injective
        funext i
        exact (hpre i).symm
      have hw_eq : w = u * (t * s) * u' := by
        rw [hwzv, hzut', hvsu', ← mul_assoc, ← mul_assoc]
      exact hw_eq ▸ U.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul huU (Set.mem_univ _)) hu'U)
  obtain ⟨X₁, hX₁⟩ := hside hAB
  obtain ⟨X₂, hX₂⟩ := hside hAB.symm
  exact ⟨⟨X₁, (WithOne.coe_mul _ _).symm.trans (congrArg _ hX₁.symm)⟩,
    ⟨X₂, (WithOne.coe_mul _ _).symm.trans (congrArg _ hX₂.symm)⟩⟩

/-- Example 3.8: on $\mathcal{T}_3$, $\mathscr{L}' \subseteq
\mathscr{L}_{\mathcal{B}(\mathcal{T}_3)}$. -/
theorem T3_biIdealGreenLPrime_subset_greenL {A B : BiIdeal T3} (hAB : BiIdealGreenLPrime A B) :
    Semigroup.GreenL A B :=
  biIdealGreenLPrime_subset_greenL_discreteOrdFullTrans hAB

/-- Constant transformation $c_0 = (1, 1, 1)$ in $\mathcal{T}_3$. -/
def T3_c0 : T3 := DiscreteOrdFullTrans.ofFun fun _ ↦ 0

/-- Constant transformation $c_1 = (2, 2, 2)$ in $\mathcal{T}_3$. -/
def T3_c1 : T3 := DiscreteOrdFullTrans.ofFun fun _ ↦ 1

/-- Constant transformation $c_2 = (3, 3, 3)$ in $\mathcal{T}_3$. -/
def T3_c2 : T3 := DiscreteOrdFullTrans.ofFun fun _ ↦ 2

/-- General inclusion $\mathscr{R}' \subseteq \mathscr{R}_{\mathcal{B}(\mathcal{T}_X)}$ on
`DiscreteOrdFullTrans X` for every type `X : Type*`, specializing to $\mathcal{T}_3$ in
Example 3.8. -/
theorem biIdealGreenRPrime_subset_greenR_discreteOrdFullTrans {X : Type*}
    {A B : BiIdeal (DiscreteOrdFullTrans X)} (hAB : BiIdealGreenRPrime A B) :
    Semigroup.GreenR A B := by
  classical
  by_cases hX : Nonempty X
  · obtain ⟨i₀⟩ := hX
    have hside : ∀ {U V : BiIdeal (DiscreteOrdFullTrans X)},
        BiIdealGreenRPrime U V → ∃ Z : BiIdeal (DiscreteOrdFullTrans X), U = V * Z := by
      intro U V hUV
      let Z : BiIdeal (DiscreteOrdFullTrans X) :=
        { carrier := (lowerClosure (Set.univ * (U : Set (DiscreteOrdFullTrans X))) :
            Set (DiscreteOrdFullTrans X))
          nonempty' := by
            obtain ⟨u₀, hu₀⟩ := U.nonempty
            exact ⟨u₀ * u₀, subset_lowerClosure ⟨u₀, Set.mem_univ _, u₀, hu₀, rfl⟩⟩
          mul_subset' := by
            rintro _ ⟨_, ⟨x, _, s, _, rfl⟩, y, hy, rfl⟩
            rcases hy with ⟨_, ⟨t, _, u, hu, rfl⟩, hyu⟩
            have hyu' : y = t * u := hyu
            dsimp only
            refine ⟨x * s * t * u, ⟨x * s * t, Set.mem_univ _, u, hu, rfl⟩, ?_⟩
            rw [hyu']
            simp only [mul_assoc]
            exact le_rfl
          isLowerSet' := (lowerClosure _).lower }
      refine ⟨Z, ?_⟩
      ext w
      rw [BiIdeal.mem_mul_iff]
      refine ⟨fun hwU ↦ ?_, fun ⟨v, hv, z, hz, hwvz⟩ ↦ ?_⟩
      · obtain ⟨v, hvV, hwRv⟩ := hUV.1 w hwU
        have hker : Setoid.ker w.toFun = Setoid.ker v.toFun :=
          DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mp hwRv
        let y : DiscreteOrdFullTrans X := DiscreteOrdFullTrans.ofFun fun q ↦
          if hq : ∃ i : X, v.toFun i = q then w.toFun (Classical.choose hq) else w.toFun i₀
        have hvy : v * y = w := by
          apply DiscreteOrdFullTrans.ext
          apply MulOpposite.unop_injective
          funext i
          have hi : ∃ j : X, v.toFun j = v.toFun i := ⟨i, rfl⟩
          change y.toFun (v.toFun i) = w.toFun i
          simp only [y, DiscreteOrdFullTrans.toFun_ofFun, hi, ↓reduceDIte]
          have hkeri : Setoid.ker w.toFun (Classical.choose hi) i ↔
              Setoid.ker v.toFun (Classical.choose hi) i := Setoid.ext_iff.mp hker _ _
          exact hkeri.mpr (Classical.choose_spec hi)
        have hy_range : ∀ q : X, ∃ i : X, w.toFun i = y.toFun q := by
          intro q
          by_cases hq : ∃ i : X, v.toFun i = q
          · exact ⟨Classical.choose hq, by simp [y, hq]⟩
          · exact ⟨i₀, by simp [y, hq]⟩
        let s : DiscreteOrdFullTrans X := DiscreteOrdFullTrans.ofFun fun q ↦
          Classical.choose (hy_range q)
        have hsw : s * w = y := by
          apply DiscreteOrdFullTrans.ext
          apply MulOpposite.unop_injective
          funext q
          change w.toFun (s.toFun q) = y.toFun q
          simp only [s, DiscreteOrdFullTrans.toFun_ofFun]
          exact Classical.choose_spec (hy_range q)
        have hyZ : y ∈ Z :=
          subset_lowerClosure ⟨s, Set.mem_univ _, w, hwU, hsw⟩
        exact ⟨v, hvV, y, hyZ, hvy.symm⟩
      · rcases hz with ⟨_, ⟨t, _, u, huU, rfl⟩, hztu⟩
        have hztu' : z = t * u := hztu
        obtain ⟨u', hu'U, hvRu'⟩ := hUV.2 v hv
        have hker : Setoid.ker v.toFun = Setoid.ker u'.toFun :=
          DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mp hvRu'.symm
        let s : DiscreteOrdFullTrans X := DiscreteOrdFullTrans.ofFun fun q ↦
          if hq : ∃ i : X, u'.toFun i = q then v.toFun (Classical.choose hq) else v.toFun i₀
        have hu's : u' * s = v := by
          apply DiscreteOrdFullTrans.ext
          apply MulOpposite.unop_injective
          funext i
          have hi : ∃ j : X, u'.toFun j = u'.toFun i := ⟨i, rfl⟩
          change s.toFun (u'.toFun i) = v.toFun i
          simp only [s, DiscreteOrdFullTrans.toFun_ofFun, hi, ↓reduceDIte]
          have hkeri : Setoid.ker v.toFun (Classical.choose hi) i ↔
              Setoid.ker u'.toFun (Classical.choose hi) i := Setoid.ext_iff.mp hker _ _
          exact hkeri.mpr (Classical.choose_spec hi)
        have hw_eq : w = u' * (s * t) * u := by
          rw [hwvz, hztu', ← hu's]
          simp only [mul_assoc]
        exact hw_eq ▸ U.mul_subset' (Set.mul_mem_mul (Set.mul_mem_mul hu'U (Set.mem_univ _)) huU)
    obtain ⟨Y₁, hY₁⟩ := hside hAB
    obtain ⟨Y₂, hY₂⟩ := hside hAB.symm
    exact ⟨⟨Y₁, (WithOne.coe_mul _ _).symm.trans (congrArg _ hY₁.symm)⟩,
      ⟨Y₂, (WithOne.coe_mul _ _).symm.trans (congrArg _ hY₂.symm)⟩⟩
  · have hEq : A = B := by
      ext f
      obtain ⟨a₀, ha₀⟩ := A.nonempty
      obtain ⟨b₀, hb₀⟩ := B.nonempty
      have hfa : f = a₀ := DiscreteOrdFullTrans.ext
        (MulOpposite.unop_injective (funext fun i ↦ False.elim (hX ⟨i⟩)))
      have hfb : f = b₀ := DiscreteOrdFullTrans.ext
        (MulOpposite.unop_injective (funext fun i ↦ False.elim (hX ⟨i⟩)))
      have hab₀ : a₀ = b₀ := hfa.symm.trans hfb
      subst hab₀
      simp only [hfa]
      exact ⟨fun _ ↦ hb₀, fun _ ↦ ha₀⟩
    subst hEq
    exact (Semigroup.greenR_equivalence).refl _

/-- Example 3.8: on $\mathcal{T}_3$, $\mathscr{R}' \subseteq
\mathscr{R}_{\mathcal{B}(\mathcal{T}_3)}$. -/
theorem T3_biIdealGreenRPrime_subset_greenR {A B : BiIdeal T3} (hAB : BiIdealGreenRPrime A B) :
    Semigroup.GreenR A B :=
  biIdealGreenRPrime_subset_greenR_discreteOrdFullTrans hAB

private theorem T3_ext {f g : T3} (h : ∀ x : Fin 3, f.toFun x = g.toFun x) : f = g :=
  DiscreteOrdFullTrans.ext (MulOpposite.unop_injective (funext h))

/-- Example 3.8: the rank-$1$ $\mathscr{D}$-class $\mathscr{D}_1 = \{c_0, c_1, c_2\}$ of
$\mathcal{T}_3$ forms a single $\mathscr{R}$-class of three distinct $\mathscr{L}$-classes. -/
theorem T3_D1_rank1 :
    OrdGreenR T3_c0 T3_c1 ∧ OrdGreenR T3_c1 T3_c2 ∧ ¬ OrdGreenL T3_c0 T3_c1 := by
  refine ⟨?_, ?_, ?_⟩
  · exact DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
      (by ext i j; simp [Setoid.ker_def, T3_c0, T3_c1])
  · exact DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
      (by ext i j; simp [Setoid.ker_def, T3_c1, T3_c2])
  · intro hL
    have h0 := Set.ext_iff.mp (DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mp hL) 0
    simp [T3_c0, T3_c1] at h0

/-- Rank-$2$ transformation $(0, 1, 1) \in \mathcal{T}_3$. -/
def T3_f011 : T3 := DiscreteOrdFullTrans.ofFun ![0, 1, 1]

/-- Rank-$2$ transformation $(1, 0, 0) \in \mathcal{T}_3$. -/
def T3_f100 : T3 := DiscreteOrdFullTrans.ofFun ![1, 0, 0]

/-- Rank-$2$ transformation $(0, 2, 2) \in \mathcal{T}_3$. -/
def T3_f022 : T3 := DiscreteOrdFullTrans.ofFun ![0, 2, 2]

/-- Rank-$2$ transformation $(2, 0, 0) \in \mathcal{T}_3$. -/
def T3_f200 : T3 := DiscreteOrdFullTrans.ofFun ![2, 0, 0]

/-- Rank-$2$ transformation $(0, 1, 0) \in \mathcal{T}_3$. -/
def T3_f010 : T3 := DiscreteOrdFullTrans.ofFun ![0, 1, 0]

/-- Rank-$2$ transformation $(1, 0, 1) \in \mathcal{T}_3$. -/
def T3_f101 : T3 := DiscreteOrdFullTrans.ofFun ![1, 0, 1]

private theorem T3_B1_mem_iff (w : T3) :
    (w = T3_c0 ∨ w = T3_c1 ∨ w = T3_f011 ∨ w = T3_f100) ↔
      (w.toFun 0 = 0 ∨ w.toFun 0 = 1) ∧
      (w.toFun 1 = 0 ∨ w.toFun 1 = 1) ∧
      w.toFun 1 = w.toFun 2 := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl) <;> simp [T3_c0, T3_c1, T3_f011, T3_f100]
  · rintro ⟨h0, h1, h12⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_c0, h0, h1, ← h12]
    · right; right; left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_f011, h0, h1, ← h12]
    · right; right; right; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_f100, h0, h1, ← h12]
    · right; left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_c1, h0, h1, ← h12]

private theorem T3_B2_mem_iff (w : T3) :
    (w = T3_c0 ∨ w = T3_c2 ∨ w = T3_f022 ∨ w = T3_f200) ↔
      (w.toFun 0 = 0 ∨ w.toFun 0 = 2) ∧
      (w.toFun 1 = 0 ∨ w.toFun 1 = 2) ∧
      w.toFun 1 = w.toFun 2 := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl) <;> simp [T3_c0, T3_c2, T3_f022, T3_f200]
  · rintro ⟨h0, h1, h12⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_c0, h0, h1, ← h12]
    · right; right; left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_f022, h0, h1, ← h12]
    · right; right; right; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_f200, h0, h1, ← h12]
    · right; left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_c2, h0, h1, ← h12]

private theorem T3_B3_mem_iff (w : T3) :
    (w = T3_c0 ∨ w = T3_c1 ∨ w = T3_f010 ∨ w = T3_f101) ↔
      (w.toFun 0 = 0 ∨ w.toFun 0 = 1) ∧
      (w.toFun 1 = 0 ∨ w.toFun 1 = 1) ∧
      w.toFun 0 = w.toFun 2 := by
  refine ⟨?_, ?_⟩
  · rintro (rfl | rfl | rfl | rfl) <;> simp [T3_c0, T3_c1, T3_f010, T3_f101]
  · rintro ⟨h0, h1, h02⟩
    rcases h0 with h0 | h0 <;> rcases h1 with h1 | h1
    · left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_c0, h0, h1, ← h02]
    · right; right; left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_f010, h0, h1, ← h02]
    · right; right; right; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_f101, h0, h1, ← h02]
    · right; left; exact T3_ext fun x ↦ by fin_cases x <;> simp [T3_c1, h0, h1, ← h02]

/-- Rank-$2$ bi-ideal $B_1 = \{c_0, c_1, (0,1,1), (1,0,0)\}$ of $\mathcal{T}_3$. -/
def T3_B1 : BiIdeal T3 where
  carrier := {w | w = T3_c0 ∨ w = T3_c1 ∨ w = T3_f011 ∨ w = T3_f100}
  nonempty' := ⟨T3_c0, Or.inl rfl⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    obtain ⟨_, _, hu12⟩ := (T3_B1_mem_iff u).mp hu
    obtain ⟨hv0, hv1, hv12⟩ := (T3_B1_mem_iff v).mp hv
    have hv_all : ∀ y : Fin 3, v.toFun y = 0 ∨ v.toFun y = 1 := fun y ↦ by
      fin_cases y <;> simp [hv0, hv1, ← hv12]
    exact (T3_B1_mem_iff (u * s * v)).mpr
      ⟨hv_all _, hv_all _, congrArg (fun x ↦ v.toFun (s.toFun x)) hu12⟩
  isLowerSet' _ _ h hy := h ▸ hy

/-- Rank-$2$ bi-ideal $B_2 = \{c_0, c_2, (0,2,2), (2,0,0)\}$ of $\mathcal{T}_3$. -/
def T3_B2 : BiIdeal T3 where
  carrier := {w | w = T3_c0 ∨ w = T3_c2 ∨ w = T3_f022 ∨ w = T3_f200}
  nonempty' := ⟨T3_c0, Or.inl rfl⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    obtain ⟨_, _, hu12⟩ := (T3_B2_mem_iff u).mp hu
    obtain ⟨hv0, hv1, hv12⟩ := (T3_B2_mem_iff v).mp hv
    have hv_all : ∀ y : Fin 3, v.toFun y = 0 ∨ v.toFun y = 2 := fun y ↦ by
      fin_cases y <;> simp [hv0, hv1, ← hv12]
    exact (T3_B2_mem_iff (u * s * v)).mpr
      ⟨hv_all _, hv_all _, congrArg (fun x ↦ v.toFun (s.toFun x)) hu12⟩
  isLowerSet' _ _ h hy := h ▸ hy

/-- Rank-$2$ bi-ideal $B_3 = \{c_0, c_1, (0,1,0), (1,0,1)\}$ of $\mathcal{T}_3$. -/
def T3_B3 : BiIdeal T3 where
  carrier := {w | w = T3_c0 ∨ w = T3_c1 ∨ w = T3_f010 ∨ w = T3_f101}
  nonempty' := ⟨T3_c0, Or.inl rfl⟩
  mul_subset' := by
    rintro _ ⟨_, ⟨u, hu, s, _, rfl⟩, v, hv, rfl⟩
    obtain ⟨_, _, hu02⟩ := (T3_B3_mem_iff u).mp hu
    obtain ⟨hv0, hv1, hv02⟩ := (T3_B3_mem_iff v).mp hv
    have hv_all : ∀ y : Fin 3, v.toFun y = 0 ∨ v.toFun y = 1 := fun y ↦ by
      fin_cases y <;> simp [hv0, hv1, ← hv02]
    exact (T3_B3_mem_iff (u * s * v)).mpr
      ⟨hv_all _, hv_all _, congrArg (fun x ↦ v.toFun (s.toFun x)) hu02⟩
  isLowerSet' _ _ h hy := h ▸ hy

private theorem T3_B1_mul_B2 : T3_B1 * T3_B2 = T3_B2 := by
  ext w
  rw [BiIdeal.mem_mul_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, hwuv⟩
    change w = u * v at hwuv
    subst hwuv
    obtain ⟨_, _, hu12⟩ := (T3_B1_mem_iff u).mp hu
    obtain ⟨hv0, hv1, hv12⟩ := (T3_B2_mem_iff v).mp hv
    have hv_all : ∀ y : Fin 3, v.toFun y = 0 ∨ v.toFun y = 2 := fun y ↦ by
      fin_cases y <;> simp [hv0, hv1, ← hv12]
    exact (T3_B2_mem_iff (u * v)).mpr ⟨hv_all _, hv_all _, congrArg v.toFun hu12⟩
  · intro hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨T3_c0, Or.inl rfl, T3_c0, Or.inl rfl,
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩
    · exact ⟨T3_c0, Or.inl rfl, T3_c2, Or.inr (Or.inl rfl),
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩
    · exact ⟨T3_f011, Or.inr (Or.inr (Or.inl rfl)), T3_f022, Or.inr (Or.inr (Or.inl rfl)),
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩
    · exact ⟨T3_f011, Or.inr (Or.inr (Or.inl rfl)), T3_f200, Or.inr (Or.inr (Or.inr rfl)),
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩

private theorem T3_B2_mul_B1 : T3_B2 * T3_B1 = T3_B1 := by
  ext w
  rw [BiIdeal.mem_mul_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, hwuv⟩
    change w = u * v at hwuv
    subst hwuv
    obtain ⟨_, _, hu12⟩ := (T3_B2_mem_iff u).mp hu
    obtain ⟨hv0, hv1, hv12⟩ := (T3_B1_mem_iff v).mp hv
    have hv_all : ∀ y : Fin 3, v.toFun y = 0 ∨ v.toFun y = 1 := fun y ↦ by
      fin_cases y <;> simp [hv0, hv1, ← hv12]
    exact (T3_B1_mem_iff (u * v)).mpr ⟨hv_all _, hv_all _, congrArg v.toFun hu12⟩
  · intro hw
    rcases hw with rfl | rfl | rfl | rfl
    · exact ⟨T3_c0, Or.inl rfl, T3_c0, Or.inl rfl,
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩
    · exact ⟨T3_c0, Or.inl rfl, T3_c1, Or.inr (Or.inl rfl),
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩
    · exact ⟨T3_f022, Or.inr (Or.inr (Or.inl rfl)), T3_f011, Or.inr (Or.inr (Or.inl rfl)),
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩
    · exact ⟨T3_f022, Or.inr (Or.inr (Or.inl rfl)), T3_f100, Or.inr (Or.inr (Or.inr rfl)),
        T3_ext fun x ↦ by fin_cases x <;> rfl⟩

private theorem T3_B1_mul_B3 : T3_B1 * T3_B3 = T3_B1 := by
  ext w
  rw [BiIdeal.mem_mul_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, hwuv⟩
    change w = u * v at hwuv
    subst hwuv
    obtain ⟨_, _, hu12⟩ := (T3_B1_mem_iff u).mp hu
    obtain ⟨hv0, hv1, hv02⟩ := (T3_B3_mem_iff v).mp hv
    have hv_all : ∀ y : Fin 3, v.toFun y = 0 ∨ v.toFun y = 1 := fun y ↦ by
      fin_cases y <;> simp [hv0, hv1, ← hv02]
    exact (T3_B1_mem_iff (u * v)).mpr ⟨hv_all _, hv_all _, congrArg v.toFun hu12⟩
  · intro hw
    refine ⟨w, hw, T3_f010, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rcases hw with rfl | rfl | rfl | rfl <;> exact T3_ext fun x ↦ by fin_cases x <;> rfl

private theorem T3_B3_mul_B1 : T3_B3 * T3_B1 = T3_B3 := by
  ext w
  rw [BiIdeal.mem_mul_iff]
  refine ⟨?_, ?_⟩
  · rintro ⟨u, hu, v, hv, hwuv⟩
    change w = u * v at hwuv
    subst hwuv
    obtain ⟨_, _, hu02⟩ := (T3_B3_mem_iff u).mp hu
    obtain ⟨hv0, hv1, hv12⟩ := (T3_B1_mem_iff v).mp hv
    have hv_all : ∀ y : Fin 3, v.toFun y = 0 ∨ v.toFun y = 1 := fun y ↦ by
      fin_cases y <;> simp [hv0, hv1, ← hv12]
    exact (T3_B3_mem_iff (u * v)).mpr ⟨hv_all _, hv_all _, congrArg v.toFun hu02⟩
  · intro hw
    refine ⟨w, hw, T3_f011, Or.inr (Or.inr (Or.inl rfl)), ?_⟩
    rcases hw with rfl | rfl | rfl | rfl <;> exact T3_ext fun x ↦ by fin_cases x <;> rfl

/-- Example 3.8: the rank-$2$ bi-ideals `T3_B1` and `T3_B2` of $\mathcal{T}_3$ are
$\mathscr{R}_{\mathcal{B}(\mathcal{T}_3)}$-related (and hence $\mathscr{R}'$-related). -/
theorem T3_B1_greenR_B2 :
    Semigroup.GreenR T3_B1 T3_B2 ∧ BiIdealGreenRPrime T3_B1 T3_B2 := by
  refine ⟨⟨⟨T3_B1, (WithOne.coe_mul _ _).symm.trans (congrArg _ T3_B2_mul_B1)⟩,
      ⟨T3_B2, (WithOne.coe_mul _ _).symm.trans (congrArg _ T3_B1_mul_B2)⟩⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨T3_c0, Or.inl rfl, ordGreenR_equivalence.refl _⟩
    · exact ⟨T3_c2, Or.inr (Or.inl rfl),
        DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
          (by ext i j; simp [Setoid.ker_def, T3_c1, T3_c2])⟩
    · exact ⟨T3_f022, Or.inr (Or.inr (Or.inl rfl)),
        DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
          (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Setoid.ker_def, T3_f011, T3_f022])⟩
    · exact ⟨T3_f200, Or.inr (Or.inr (Or.inr rfl)),
        DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
          (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Setoid.ker_def, T3_f100, T3_f200])⟩
  · rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨T3_c0, Or.inl rfl, ordGreenR_equivalence.refl _⟩
    · exact ⟨T3_c1, Or.inr (Or.inl rfl),
        DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
          (by ext i j; simp [Setoid.ker_def, T3_c2, T3_c1])⟩
    · exact ⟨T3_f011, Or.inr (Or.inr (Or.inl rfl)),
        DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
          (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Setoid.ker_def, T3_f011, T3_f022])⟩
    · exact ⟨T3_f100, Or.inr (Or.inr (Or.inr rfl)),
        DiscreteOrdFullTrans.ordGreenR_iff_ker_eq.mpr
          (by ext i j; fin_cases i <;> fin_cases j <;>
            simp [Setoid.ker_def, T3_f100, T3_f200])⟩

/-- Example 3.8: the rank-$2$ bi-ideals `T3_B1` and `T3_B3` of $\mathcal{T}_3$ are
$\mathscr{L}_{\mathcal{B}(\mathcal{T}_3)}$-related (and hence $\mathscr{L}'$-related). -/
theorem T3_B1_greenL_B3 :
    Semigroup.GreenL T3_B1 T3_B3 ∧ BiIdealGreenLPrime T3_B1 T3_B3 := by
  refine ⟨⟨⟨T3_B1, (WithOne.coe_mul _ _).symm.trans (congrArg _ T3_B1_mul_B3)⟩,
      ⟨T3_B3, (WithOne.coe_mul _ _).symm.trans (congrArg _ T3_B3_mul_B1)⟩⟩, ?_⟩
  refine ⟨?_, ?_⟩
  · rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨T3_c0, Or.inl rfl, ordGreenL_equivalence.refl _⟩
    · exact ⟨T3_c1, Or.inr (Or.inl rfl), ordGreenL_equivalence.refl _⟩
    · exact ⟨T3_f010, Or.inr (Or.inr (Or.inl rfl)),
        DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mpr
          (by ext x; fin_cases x <;> simp [T3_f011, T3_f010])⟩
    · exact ⟨T3_f101, Or.inr (Or.inr (Or.inr rfl)),
        DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mpr
          (by ext x; fin_cases x <;> simp [T3_f100, T3_f101])⟩
  · rintro w (rfl | rfl | rfl | rfl)
    · exact ⟨T3_c0, Or.inl rfl, ordGreenL_equivalence.refl _⟩
    · exact ⟨T3_c1, Or.inr (Or.inl rfl), ordGreenL_equivalence.refl _⟩
    · exact ⟨T3_f011, Or.inr (Or.inr (Or.inl rfl)),
        DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mpr
          (by ext x; fin_cases x <;> simp [T3_f010, T3_f011])⟩
    · exact ⟨T3_f100, Or.inr (Or.inr (Or.inr rfl)),
        DiscreteOrdFullTrans.ordGreenL_iff_range_eq.mpr
          (by ext x; fin_cases x <;> simp [T3_f101, T3_f100])⟩

end Example38

end Papers.arxiv_2312_02036
