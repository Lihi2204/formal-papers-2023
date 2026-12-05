module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Clontz, "Non-Hausdorff $T_1$
   Properties", arXiv:2312.08328 (v1), https://arxiv.org/abs/2312.08328. Original paper copyright
   (c) 2023 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2312_08328.Defs
public import Papers.arxiv_2312_08328.K2Hausdorff
public import Papers.arxiv_2312_08328.KHausdorff
public import Papers.arxiv_2312_08328.LocallyHausdorff
public import Papers.arxiv_2312_08328.RetractClosed
public import Papers.arxiv_2312_08328.SemiHausdorff
public import Papers.arxiv_2312_08328.WeakHausdorff

/-!
# Summary Diagram and Complete Separation Table for Non-Hausdorff $T_1$ Properties

This module formalizes the concluding summary diagram (`\label{fig-summary}`, `content.tex:886-916`)
of Steven Clontz, *Non-Hausdorff $T_1$ Properties* (`arXiv:2312.08328v1`), proved under standard
Lean axioms.

Figure 1 displays ten topological separation axioms—$T_2$, $k_1\mathrm{H}$, $\mathrm{KC}$,
$\mathrm{wH}$, $k_2\mathrm{H}$, $\mathrm{US}$, $T_1$, $\mathrm{RC}$, $\mathrm{sH}$, and
$\mathrm{lH}$—connected by twelve direct implication arrows:
- the linear chain $T_2 \Rightarrow k_1\mathrm{H} \Rightarrow \mathrm{KC} \Rightarrow \mathrm{wH}
  \Rightarrow k_2\mathrm{H} \Rightarrow \mathrm{US} \Rightarrow T_1$, and
- the three incomparable branches $T_2 \Rightarrow \mathrm{RC} \Rightarrow T_1$,
  $T_2 \Rightarrow \mathrm{sH} \Rightarrow T_1$, and
  $T_2 \Rightarrow \mathrm{lH} \Rightarrow T_1$.

Combining the positive implication theorems and the eight concrete counterexamples (`SpaceS17`,
`SpaceS29`, `SpaceS31`, `SpaceS165`, `SpaceS37`, `SpaceS192`, `SpaceS185`, and `SpaceS186`)
established across the preceding modules, we prove that an implication $P \Rightarrow Q$ holds
across topological spaces (or across nontrivial topological spaces) if and only if $(P, Q)$ lies in
the reflexive-transitive closure of the twelve arrows drawn in Figure 1.

## Main declarations

- `Papers.arxiv_2312_08328.PropertyTag`, `Papers.arxiv_2312_08328.PropertyTag.Holds`:
  enumeration of the ten separation axioms in Figure 1 and interpretation via canonical `Mathlib`
  and `PaperLib` typeclasses.
- `Papers.arxiv_2312_08328.PropertyTag.DirectArrow`,
  `Papers.arxiv_2312_08328.PropertyTag.DiagramImplies`,
  `Papers.arxiv_2312_08328.PropertyTag.diagramImplies_iff`:
  the twelve direct arrows of Figure 1 and their reflexive-transitive closure.
- `Papers.arxiv_2312_08328.PropertyTag.holds_of_diagramImplies`:
  universe-polymorphic soundness of every arrow chain in Figure 1.
- `Papers.arxiv_2312_08328.exists_nontrivial_counterexample_of_not_diagramImplies`:
  existence of a nontrivial counterexample space refuting $P \Rightarrow Q$ for every pair $(P, Q)$
  not connected by a directed path in Figure 1.
- `Papers.arxiv_2312_08328.figure_summary_iff`,
  `Papers.arxiv_2312_08328.figure_summary_nontrivial_iff`:
  exact equivalence between universal implication and reachability in Figure 1.

## Source correspondence

- `content.tex:888-890`, `content.tex:904-916`:
  `PropertyTag`, `PropertyTag.Holds`, `PropertyTag.DirectArrow`, `PropertyTag.DiagramImplies`,
  `PropertyTag.holds_of_diagramImplies`, `exists_nontrivial_counterexample_of_not_diagramImplies`,
  `figure_summary_iff`, `figure_summary_nontrivial_iff`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2312_08328

open TopologicalSpace

universe u

/-! ### 1. The Ten Separation Properties of Figure 1 and Their Canonical Interpretations -/

/-- Enumeration of the ten topological separation axioms displayed in the summary diagram of
`arXiv:2312.08328v1`. -/
inductive PropertyTag : Type
  /-- Hausdorff ($T_2$). -/
  | t2 : PropertyTag
  /-- $k_1$-Hausdorff ($k_1\mathrm{H}$, P170). -/
  | k1H : PropertyTag
  /-- Kompacts are Closed ($\mathrm{KC}$, P100). -/
  | kc : PropertyTag
  /-- Weakly Hausdorff ($\mathrm{wH}$, P143). -/
  | wH : PropertyTag
  /-- $k_2$-Hausdorff ($k_2\mathrm{H}$). -/
  | k2H : PropertyTag
  /-- Unique Sequential limits ($\mathrm{US}$, P99). -/
  | us : PropertyTag
  /-- $T_1$ separation ($T_1$). -/
  | t1 : PropertyTag
  /-- Retracts are Closed ($\mathrm{RC}$, P101). -/
  | rc : PropertyTag
  /-- Semi-Hausdorff ($\mathrm{sH}$, P169). -/
  | sH : PropertyTag
  /-- Locally Hausdorff ($\mathrm{lH}$, P84). -/
  | lH : PropertyTag
  deriving DecidableEq

/-- Interpretation of each `PropertyTag` on a topological space `X : Type u` via its canonical
`Mathlib` or `PaperLib` separation typeclass. -/
def PropertyTag.Holds (P : PropertyTag) (X : Type u) [TopologicalSpace X] : Prop :=
  match P with
  | .t2 => T2Space X
  | .k1H => K1HausdorffSpace X
  | .kc => KCSpace X
  | .wH => WeakHausdorffSpace X
  | .k2H => K2HausdorffSpace X
  | .us => USSpace X
  | .t1 => T1Space X
  | .rc => IsRCSpace X
  | .sH => IsSemiHausdorffSpace X
  | .lH => IsLocallyHausdorff X

/-- Definitional unfolding of `PropertyTag.Holds`. -/
theorem PropertyTag.holds_def (P : PropertyTag) (X : Type u) [TopologicalSpace X] :
    P.Holds X =
      match P with
      | .t2 => T2Space X
      | .k1H => K1HausdorffSpace X
      | .kc => KCSpace X
      | .wH => WeakHausdorffSpace X
      | .k2H => K2HausdorffSpace X
      | .us => USSpace X
      | .t1 => T1Space X
      | .rc => IsRCSpace X
      | .sH => IsSemiHausdorffSpace X
      | .lH => IsLocallyHausdorff X := by
  rfl

@[simp]
theorem PropertyTag.holds_t2_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.t2.Holds X ↔ T2Space X := Iff.rfl

@[simp]
theorem PropertyTag.holds_k1H_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.k1H.Holds X ↔ K1HausdorffSpace X := Iff.rfl

@[simp]
theorem PropertyTag.holds_kc_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.kc.Holds X ↔ KCSpace X := Iff.rfl

@[simp]
theorem PropertyTag.holds_wH_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.wH.Holds X ↔ WeakHausdorffSpace X := Iff.rfl

@[simp]
theorem PropertyTag.holds_k2H_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.k2H.Holds X ↔ K2HausdorffSpace X := Iff.rfl

@[simp]
theorem PropertyTag.holds_us_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.us.Holds X ↔ USSpace X := Iff.rfl

@[simp]
theorem PropertyTag.holds_t1_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.t1.Holds X ↔ T1Space X := Iff.rfl

@[simp]
theorem PropertyTag.holds_rc_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.rc.Holds X ↔ IsRCSpace X := Iff.rfl

@[simp]
theorem PropertyTag.holds_sH_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.sH.Holds X ↔ IsSemiHausdorffSpace X := Iff.rfl

@[simp]
theorem PropertyTag.holds_lH_iff (X : Type u) [TopologicalSpace X] :
    PropertyTag.lH.Holds X ↔ IsLocallyHausdorff X := Iff.rfl

/-! ### 2. The Twelve Direct Arrows of Figure 1 and Their Reflexive-Transitive Closure -/

/-- The twelve direct implication arrows drawn in the TikZ diagram of Figure 1
(`content.tex:910-914`). -/
def PropertyTag.DirectArrow : PropertyTag → PropertyTag → Prop
  | .t2, .k1H => True
  | .k1H, .kc => True
  | .kc, .wH => True
  | .wH, .k2H => True
  | .k2H, .us => True
  | .us, .t1 => True
  | .t2, .rc => True
  | .rc, .t1 => True
  | .t2, .sH => True
  | .sH, .t1 => True
  | .t2, .lH => True
  | .lH, .t1 => True
  | _, _ => False

/-- Explicit disjunction characterization of `PropertyTag.DirectArrow`. -/
theorem PropertyTag.directArrow_iff (P Q : PropertyTag) :
    P.DirectArrow Q ↔
      (P = .t2 ∧ Q = .k1H) ∨ (P = .k1H ∧ Q = .kc) ∨ (P = .kc ∧ Q = .wH) ∨
        (P = .wH ∧ Q = .k2H) ∨ (P = .k2H ∧ Q = .us) ∨ (P = .us ∧ Q = .t1) ∨
        (P = .t2 ∧ Q = .rc) ∨ (P = .rc ∧ Q = .t1) ∨
        (P = .t2 ∧ Q = .sH) ∨ (P = .sH ∧ Q = .t1) ∨
        (P = .t2 ∧ Q = .lH) ∨ (P = .lH ∧ Q = .t1) := by
  cases P <;> cases Q <;> simp [PropertyTag.DirectArrow]

/-- Reachability relation `P ⇒* Q` in the summary diagram (reflexive-transitive closure of
`PropertyTag.DirectArrow`). -/
def PropertyTag.DiagramImplies (P Q : PropertyTag) : Prop :=
  Relation.ReflTransGen PropertyTag.DirectArrow P Q

/-- Definitional unfolding of `PropertyTag.DiagramImplies`. -/
theorem PropertyTag.diagramImplies_def (P Q : PropertyTag) :
    P.DiagramImplies Q = Relation.ReflTransGen PropertyTag.DirectArrow P Q := by
  rfl

private def chainRank : PropertyTag → Option ℕ
  | .k1H => some 0
  | .kc => some 1
  | .wH => some 2
  | .k2H => some 3
  | .us => some 4
  | _ => none

private def diagramOrder (P Q : PropertyTag) : Prop :=
  P = Q ∨ P = .t2 ∨ Q = .t1 ∨
    ∃ m n : ℕ, chainRank P = some m ∧ chainRank Q = some n ∧ m ≤ n

/-- Explicit characterization of path reachability in Figure 1: `P.DiagramImplies Q` holds if and
only if `P = Q`, `P = .t2`, `Q = .t1`, or both `P` and `Q` belong to the central chain
$(k_1\mathrm{H}, \mathrm{KC}, \mathrm{wH}, k_2\mathrm{H}, \mathrm{US})$ in non-decreasing order. -/
theorem PropertyTag.diagramImplies_iff (P Q : PropertyTag) :
    P.DiagramImplies Q ↔
      P = Q ∨ P = .t2 ∨ Q = .t1 ∨
        ∃ m n : ℕ,
          (match P with
            | .k1H => some 0 | .kc => some 1 | .wH => some 2 | .k2H => some 3 | .us => some 4
            | _ => none) = some m ∧
            (match Q with
              | .k1H => some 0 | .kc => some 1 | .wH => some 2 | .k2H => some 3 | .us => some 4
              | _ => none) = some n ∧
            m ≤ n := by
  change Relation.ReflTransGen PropertyTag.DirectArrow P Q ↔ diagramOrder P Q
  constructor
  · intro h
    induction h with
    | refl => exact Or.inl rfl
    | tail _ hstep ih =>
      rcases (PropertyTag.directArrow_iff _ _).mp hstep with
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      · cases P <;> simp_all [diagramOrder, chainRank]
  · have step1 : ∀ A B : PropertyTag, A.DirectArrow B → A.DiagramImplies B :=
      fun _ _ h ↦ Relation.ReflTransGen.single h
    have tr : ∀ {A B C : PropertyTag}, A.DiagramImplies B → B.DiagramImplies C →
        A.DiagramImplies C :=
      fun h₁ h₂ ↦ Relation.ReflTransGen.trans h₁ h₂
    have hk1_kc : PropertyTag.k1H.DiagramImplies .kc := step1 _ _ trivial
    have hkc_wh : PropertyTag.kc.DiagramImplies .wH := step1 _ _ trivial
    have hwh_k2 : PropertyTag.wH.DiagramImplies .k2H := step1 _ _ trivial
    have hk2_us : PropertyTag.k2H.DiagramImplies .us := step1 _ _ trivial
    have hus_t1 : PropertyTag.us.DiagramImplies .t1 := step1 _ _ trivial
    have ht2_k1 : PropertyTag.t2.DiagramImplies .k1H := step1 _ _ trivial
    intro hord
    cases P <;> cases Q
    all_goals
      first
      | exact Relation.ReflTransGen.refl
      | exact ht2_k1
      | exact tr ht2_k1 hk1_kc
      | exact tr ht2_k1 (tr hk1_kc hkc_wh)
      | exact tr ht2_k1 (tr hk1_kc (tr hkc_wh hwh_k2))
      | exact tr ht2_k1 (tr hk1_kc (tr hkc_wh (tr hwh_k2 hk2_us)))
      | exact tr ht2_k1 (tr hk1_kc (tr hkc_wh (tr hwh_k2 (tr hk2_us hus_t1))))
      | exact step1 .t2 .rc trivial
      | exact step1 .t2 .sH trivial
      | exact step1 .t2 .lH trivial
      | exact hk1_kc
      | exact tr hk1_kc hkc_wh
      | exact tr hk1_kc (tr hkc_wh hwh_k2)
      | exact tr hk1_kc (tr hkc_wh (tr hwh_k2 hk2_us))
      | exact tr hk1_kc (tr hkc_wh (tr hwh_k2 (tr hk2_us hus_t1)))
      | exact hkc_wh
      | exact tr hkc_wh hwh_k2
      | exact tr hkc_wh (tr hwh_k2 hk2_us)
      | exact tr hkc_wh (tr hwh_k2 (tr hk2_us hus_t1))
      | exact hwh_k2
      | exact tr hwh_k2 hk2_us
      | exact tr hwh_k2 (tr hk2_us hus_t1)
      | exact hk2_us
      | exact tr hk2_us hus_t1
      | exact hus_t1
      | exact step1 .rc .t1 trivial
      | exact step1 .sH .t1 trivial
      | exact step1 .lH .t1 trivial
      | (exfalso; simp [diagramOrder, chainRank] at hord)

/-! ### 3. Soundness of Every Arrow Chain in Figure 1 -/

/-- Every direct arrow in Figure 1 is a valid implication on topological spaces in any universe. -/
theorem PropertyTag.holds_of_directArrow {P Q : PropertyTag} (h : P.DirectArrow Q)
    (X : Type u) [TopologicalSpace X] (hP : P.Holds X) : Q.Holds X := by
  cases P <;> cases Q <;> simp [PropertyTag.DirectArrow] at h
  · have : T2Space X := hP; exact k1HausdorffSpace_of_t2Space X
  · have : T2Space X := hP; exact isRCSpace_of_t2Space
  · have : T2Space X := hP; exact isSemiHausdorffSpace_of_t2Space X
  · have : T2Space X := hP; exact isLocallyHausdorff_of_t2Space
  · have : K1HausdorffSpace X := hP; exact kcSpace_of_k1HausdorffSpace X
  · have : KCSpace X := hP; exact weakHausdorffSpace_of_kcSpace
  · have : WeakHausdorffSpace X := hP; exact k2HausdorffSpace_of_weakHausdorffSpace
  · have : K2HausdorffSpace X := hP; exact usSpace_of_k2HausdorffSpace
  · have : USSpace X := hP; exact t1Space_of_usSpace X
  · have : IsRCSpace X := hP; exact t1Space_of_isRCSpace
  · have : IsSemiHausdorffSpace X := hP; exact t1Space_of_isSemiHausdorffSpace X
  · have : IsLocallyHausdorff X := hP; exact t1Space_of_isLocallyHausdorff

/-- Soundness of Figure 1: whenever `P.DiagramImplies Q`, every topological space satisfying `P`
also satisfies `Q`. -/
theorem PropertyTag.holds_of_diagramImplies {P Q : PropertyTag} (h : P.DiagramImplies Q)
    (X : Type u) [TopologicalSpace X] (hP : P.Holds X) : Q.Holds X := by
  induction h with
  | refl => exact hP
  | tail _ hstep ih => exact PropertyTag.holds_of_directArrow hstep X ih

/-! ### 4. Complete Counterexample Coverage and Exact Equivalence -/

/-- Every pair $(P, Q)$ of separation properties NOT connected by a directed path in Figure 1 is
refuted by one of the eight nontrivial counterexample spaces constructed in the paper (`SpaceS17`,
`SpaceS29`, `SpaceS31`, `SpaceS165`, `SpaceS37`, `SpaceS192`, `SpaceS185`, or `SpaceS186`). -/
theorem exists_nontrivial_counterexample_of_not_diagramImplies {P Q : PropertyTag}
    (h : ¬ P.DiagramImplies Q) :
    ∃ (X : Type) (t : TopologicalSpace X),
      Nontrivial X ∧ @PropertyTag.Holds P X t ∧ ¬ @PropertyTag.Holds Q X t := by
  have hS17_k1 : K1HausdorffSpace SpaceS17 := CocountableSpace.k1HausdorffSpace ℝ
  have hS17_kc : KCSpace SpaceS17 := @kcSpace_of_k1HausdorffSpace SpaceS17 _ hS17_k1
  have hS17_wh : WeakHausdorffSpace SpaceS17 := @weakHausdorffSpace_of_kcSpace SpaceS17 _ hS17_kc
  have hS17_k2 : K2HausdorffSpace SpaceS17 :=
    @k2HausdorffSpace_of_weakHausdorffSpace SpaceS17 _ hS17_wh
  have hS17_us : USSpace SpaceS17 := @usSpace_of_k2HausdorffSpace SpaceS17 _ hS17_k2
  have hS17_t1 : T1Space SpaceS17 := CocountableSpace.t1Space ℝ
  have hS17_not_t2 : ¬ T2Space SpaceS17 := CocountableSpace.not_t2Space ℝ
  have hS17_not_rc : ¬ IsRCSpace SpaceS17 := SpaceS17.not_isRCSpace
  have hS17_not_sh : ¬ IsSemiHausdorffSpace SpaceS17 := SpaceS17.not_isSemiHausdorffSpace
  have hS17_not_lh : ¬ IsLocallyHausdorff SpaceS17 := SpaceS17.not_isLocallyHausdorff
  have hS29_kc : KCSpace SpaceS29 := inferInstance
  have hS29_rc : IsRCSpace SpaceS29 := inferInstance
  have hS29_not_k1 : ¬ K1HausdorffSpace SpaceS29 := SpaceS29.not_k1HausdorffSpace
  have hS29_not_t2 : ¬ T2Space SpaceS29 := SpaceS29.not_t2Space
  have hS29_not_sh : ¬ IsSemiHausdorffSpace SpaceS29 := SpaceS29.not_isSemiHausdorffSpace
  have hS29_not_lh : ¬ IsLocallyHausdorff SpaceS29 := SpaceS29.not_isLocallyHausdorff
  have hS31_wh : WeakHausdorffSpace SpaceS31 := weakHausdorffSpace_spaceS31
  have hS31_not_kc : ¬ KCSpace SpaceS31 := not_kcSpace_spaceS31
  have hS31_not_k1 : ¬ K1HausdorffSpace SpaceS31 := fun hk ↦
    hS31_not_kc (@kcSpace_of_k1HausdorffSpace SpaceS31 _ hk)
  have hS31_not_t2 : ¬ T2Space SpaceS31 := fun ht ↦
    hS31_not_kc (@kcSpace_of_t2Space SpaceS31 _ ht)
  have hS165_nt : Nontrivial SpaceS165 :=
    ⟨⟨some ArensFort.z, none, fun h ↦ by cases h⟩⟩
  have hS165_k2 : K2HausdorffSpace SpaceS165 := k2HausdorffSpace_spaceS165
  have hS165_not_wh : ¬ WeakHausdorffSpace SpaceS165 := not_weakHausdorffSpace_spaceS165
  have hS165_not_kc : ¬ KCSpace SpaceS165 := fun hkc ↦
    hS165_not_wh (@weakHausdorffSpace_of_kcSpace SpaceS165 _ hkc)
  have hS165_not_k1 : ¬ K1HausdorffSpace SpaceS165 := fun hk ↦
    hS165_not_kc (@kcSpace_of_k1HausdorffSpace SpaceS165 _ hk)
  have hS165_not_t2 : ¬ T2Space SpaceS165 := fun ht ↦
    hS165_not_kc (@kcSpace_of_t2Space SpaceS165 _ ht)
  have hS37_us : USSpace SpaceS37 := inferInstance
  have hS37_lh : IsLocallyHausdorff SpaceS37 := SpaceS37.isLocallyHausdorff
  have hS37_not_k2 : ¬ K2HausdorffSpace SpaceS37 := not_k2HausdorffSpace_spaceS37
  have hS37_not_wh : ¬ WeakHausdorffSpace SpaceS37 := fun hw ↦
    hS37_not_k2 (@k2HausdorffSpace_of_weakHausdorffSpace SpaceS37 _ hw)
  have hS37_not_kc : ¬ KCSpace SpaceS37 := fun hkc ↦
    hS37_not_wh (@weakHausdorffSpace_of_kcSpace SpaceS37 _ hkc)
  have hS37_not_k1 : ¬ K1HausdorffSpace SpaceS37 := fun hk ↦
    hS37_not_kc (@kcSpace_of_k1HausdorffSpace SpaceS37 _ hk)
  have hS37_not_t2 : ¬ T2Space SpaceS37 := SpaceS37.not_t2Space
  have hS37_not_sh : ¬ IsSemiHausdorffSpace SpaceS37 := SpaceS37.not_isSemiHausdorffSpace
  have hS192_rc : IsRCSpace SpaceS192 := inferInstance
  have hS192_not_us : ¬ USSpace SpaceS192 := SpaceS192.not_usSpace
  have hS192_not_k2 : ¬ K2HausdorffSpace SpaceS192 := fun hk2 ↦
    hS192_not_us (@usSpace_of_k2HausdorffSpace SpaceS192 _ hk2)
  have hS192_not_wh : ¬ WeakHausdorffSpace SpaceS192 := fun hw ↦
    hS192_not_k2 (@k2HausdorffSpace_of_weakHausdorffSpace SpaceS192 _ hw)
  have hS192_not_kc : ¬ KCSpace SpaceS192 := SpaceS192.not_kcSpace
  have hS192_not_k1 : ¬ K1HausdorffSpace SpaceS192 := fun hk ↦
    hS192_not_kc (@kcSpace_of_k1HausdorffSpace SpaceS192 _ hk)
  have hS192_not_t2 : ¬ T2Space SpaceS192 := SpaceS192.not_t2Space
  have hS185_sh : IsSemiHausdorffSpace SpaceS185 := inferInstance
  have hS185_lh : IsLocallyHausdorff SpaceS185 := inferInstance
  have hS185_t1 : T1Space SpaceS185 := inferInstance
  have hS185_not_us : ¬ USSpace SpaceS185 := SpaceS185.not_usSpace
  have hS185_not_k2 : ¬ K2HausdorffSpace SpaceS185 := fun hk2 ↦
    hS185_not_us (@usSpace_of_k2HausdorffSpace SpaceS185 _ hk2)
  have hS185_not_wh : ¬ WeakHausdorffSpace SpaceS185 := fun hw ↦
    hS185_not_k2 (@k2HausdorffSpace_of_weakHausdorffSpace SpaceS185 _ hw)
  have hS185_not_kc : ¬ KCSpace SpaceS185 := fun hkc ↦
    hS185_not_us (@usSpace_of_kcSpace SpaceS185 _ hkc)
  have hS185_not_k1 : ¬ K1HausdorffSpace SpaceS185 := fun hk ↦
    hS185_not_kc (@kcSpace_of_k1HausdorffSpace SpaceS185 _ hk)
  have hS185_not_t2 : ¬ T2Space SpaceS185 := fun ht ↦
    hS185_not_kc (@kcSpace_of_t2Space SpaceS185 _ ht)
  have hS185_not_rc : ¬ IsRCSpace SpaceS185 := SpaceS185.not_isRCSpace
  have hS186_nt : Nontrivial SpaceS186 := inferInstance
  have hS186_sh : IsSemiHausdorffSpace SpaceS186 := SpaceS186.isSemiHausdorffSpace
  have hS186_not_lh : ¬ IsLocallyHausdorff SpaceS186 := SpaceS186.not_isLocallyHausdorff
  rw [PropertyTag.diagramImplies_iff] at h
  cases P <;> cases Q <;> simp at h
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_k1, hS17_not_t2⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_k1, hS17_not_rc⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_k1, hS17_not_sh⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_k1, hS17_not_lh⟩
  · exact ⟨SpaceS29, inferInstance, inferInstance, hS29_kc, hS29_not_t2⟩
  · exact ⟨SpaceS29, inferInstance, inferInstance, hS29_kc, hS29_not_k1⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_kc, hS17_not_rc⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_kc, hS17_not_sh⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_kc, hS17_not_lh⟩
  · exact ⟨SpaceS31, inferInstance, inferInstance, hS31_wh, hS31_not_t2⟩
  · exact ⟨SpaceS31, inferInstance, inferInstance, hS31_wh, hS31_not_k1⟩
  · exact ⟨SpaceS31, inferInstance, inferInstance, hS31_wh, hS31_not_kc⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_wh, hS17_not_rc⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_wh, hS17_not_sh⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_wh, hS17_not_lh⟩
  · exact ⟨SpaceS165, inferInstance, hS165_nt, hS165_k2, hS165_not_t2⟩
  · exact ⟨SpaceS165, inferInstance, hS165_nt, hS165_k2, hS165_not_k1⟩
  · exact ⟨SpaceS165, inferInstance, hS165_nt, hS165_k2, hS165_not_kc⟩
  · exact ⟨SpaceS165, inferInstance, hS165_nt, hS165_k2, hS165_not_wh⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_k2, hS17_not_rc⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_k2, hS17_not_sh⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_k2, hS17_not_lh⟩
  · exact ⟨SpaceS37, inferInstance, inferInstance, hS37_us, hS37_not_t2⟩
  · exact ⟨SpaceS37, inferInstance, inferInstance, hS37_us, hS37_not_k1⟩
  · exact ⟨SpaceS37, inferInstance, inferInstance, hS37_us, hS37_not_kc⟩
  · exact ⟨SpaceS37, inferInstance, inferInstance, hS37_us, hS37_not_wh⟩
  · exact ⟨SpaceS37, inferInstance, inferInstance, hS37_us, hS37_not_k2⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_us, hS17_not_rc⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_us, hS17_not_sh⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_us, hS17_not_lh⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_t1, hS185_not_t2⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_t1, hS185_not_k1⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_t1, hS185_not_kc⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_t1, hS185_not_wh⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_t1, hS185_not_k2⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_t1, hS185_not_us⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_t1, hS185_not_rc⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_t1, hS17_not_sh⟩
  · exact ⟨SpaceS17, inferInstance, inferInstance, hS17_t1, hS17_not_lh⟩
  · exact ⟨SpaceS192, inferInstance, inferInstance, hS192_rc, hS192_not_t2⟩
  · exact ⟨SpaceS192, inferInstance, inferInstance, hS192_rc, hS192_not_k1⟩
  · exact ⟨SpaceS192, inferInstance, inferInstance, hS192_rc, hS192_not_kc⟩
  · exact ⟨SpaceS192, inferInstance, inferInstance, hS192_rc, hS192_not_wh⟩
  · exact ⟨SpaceS192, inferInstance, inferInstance, hS192_rc, hS192_not_k2⟩
  · exact ⟨SpaceS192, inferInstance, inferInstance, hS192_rc, hS192_not_us⟩
  · exact ⟨SpaceS29, inferInstance, inferInstance, hS29_rc, hS29_not_sh⟩
  · exact ⟨SpaceS29, inferInstance, inferInstance, hS29_rc, hS29_not_lh⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_sh, hS185_not_t2⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_sh, hS185_not_k1⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_sh, hS185_not_kc⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_sh, hS185_not_wh⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_sh, hS185_not_k2⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_sh, hS185_not_us⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_sh, hS185_not_rc⟩
  · exact ⟨SpaceS186, inferInstance, hS186_nt, hS186_sh, hS186_not_lh⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_lh, hS185_not_t2⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_lh, hS185_not_k1⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_lh, hS185_not_kc⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_lh, hS185_not_wh⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_lh, hS185_not_k2⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_lh, hS185_not_us⟩
  · exact ⟨SpaceS185, inferInstance, inferInstance, hS185_lh, hS185_not_rc⟩
  · exact ⟨SpaceS37, inferInstance, inferInstance, hS37_lh, hS37_not_sh⟩

/-- **Main Summary Theorem (Figure 1)**: across nontrivial topological spaces, property `P` implies
property `Q` if and only if $(P, Q)$ is connected by a chain of arrows in Figure 1. -/
theorem figure_summary_nontrivial_iff (P Q : PropertyTag) :
    (∀ (X : Type) [TopologicalSpace X] [Nontrivial X], P.Holds X → Q.Holds X) ↔
      P.DiagramImplies Q := by
  constructor
  · intro himp
    by_contra hnot
    obtain ⟨X, t, hnt, hP, hnotQ⟩ := exists_nontrivial_counterexample_of_not_diagramImplies hnot
    exact hnotQ (@himp X t hnt hP)
  · intro hdiag X _ _ hP
    exact PropertyTag.holds_of_diagramImplies hdiag X hP

/-- **Main Summary Theorem (Figure 1)**: across all topological spaces, property `P` implies
property `Q` if and only if $(P, Q)$ is connected by a chain of arrows in Figure 1. -/
theorem figure_summary_iff (P Q : PropertyTag) :
    (∀ (X : Type) [TopologicalSpace X], P.Holds X → Q.Holds X) ↔ P.DiagramImplies Q := by
  constructor
  · intro himp
    exact (figure_summary_nontrivial_iff P Q).mp fun X _ _ hP ↦ himp X hP
  · intro hdiag X _ hP
    exact PropertyTag.holds_of_diagramImplies hdiag X hP

end Papers.arxiv_2312_08328
