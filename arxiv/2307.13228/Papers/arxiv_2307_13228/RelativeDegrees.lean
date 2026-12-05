module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.DegreesAndBounds

/-!
# Variations of Rigidity: Relative Degrees over Parameter Sets and Cardinality Bounds

Relative degrees of rigidity over parameter sets (`Proposition 2.11`), cardinality bounds for
structures of finite existential rigidity degree (`Proposition 2.12` and `Corollary 2.13`),
formalizing Section 2 (`main.tex:586-720`) of S. V. Sudoplatov, *Variations of rigidity*,
`arXiv:2307.13228v1`.

## Main declarations

- Proposition 2.11: `rigidityDegOver_eq_of_subset_dcl_empty`,
  `rigidityDegOver_existsQ_eq_zero_of_witness_subset`, `isRigiditization_of_witness_subset`,
  `rigidityDegOver_anti`, `rigidityDeg_existsQ_eq_add_rigidityDegOver_sdiff`,
  `degExistsSemOver_lt_top_of_cofinite`, `degExistsSyntOver_lt_top_of_cofinite`,
  `exists_minimal_finite_extension_isRigid`.
- Proposition 2.12 and Corollary 2.13: `card_le_of_degExistsSynt_lt_top`,
  `card_le_of_degExistsSynt_lt_top_sameUniv`, `card_le_of_degExistsSyntOver_lt_top`,
  `card_le_of_degExistsSyntOver_lt_top_sameUniv`, `card_le_two_pow_of_degExistsSem_lt_top`,
  `card_le_two_pow_of_degExistsSem_lt_top_sameUniv`,
  `card_le_two_pow_of_degExistsSem_lt_top_of_mk`,
  `card_le_two_pow_of_degExistsSem_lt_top_of_mk_sameUniv`,
  `card_le_two_pow_of_degExistsSemOver_lt_top`,
  `card_le_two_pow_of_degExistsSemOver_lt_top_sameUniv`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Proposition 2.11, Proposition 2.12, and Corollary 2.13.

## Formalization Notes

None (note: Proposition 2.12(2) and Corollary 2.13(2) formalize homogeneity as
`IsStronglyElementarilyHomogeneous`).
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Proposition 2.11: Relative Degrees over Parameter Sets -/

section Prop211

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Preservation of degrees: if `A ⊆ L.dcl M ∅`, then relative `(q, A)` and absolute
`q`-degrees coincide. -/
theorem rigidityDegOver_eq_of_subset_dcl_empty {A : Set M} (hA : A ⊆ L.dcl M ∅)
    (q : RigidityQuantifier) (s : RigidityMode) :
    rigidityDeg L M q s = rigidityDegOver L M q s A := by
  have hrig : ∀ B : Set M, IsRigidOver L M s B ↔ IsRigidOver L[[A]] M s B := fun B ↦ by
    rw [isRigidOver_withConstants_iff]
    cases s
    · simp only [isRigidOver_sem, isSemanticallyRigidOver_iff]
      refine ⟨fun h f hf x ↦ h f (fun b hb ↦ hf b (Set.mem_union_right A hb)) x,
        fun h f hf x ↦ h f (fun y hy ↦ hy.elim (fun hyA ↦ f.dcl_pointwise_fixpoint (by simp)
          (hA hyA)) (hf y)) x⟩
    · simp only [isRigidOver_synt, isSyntacticallyRigidOver_iff]
      have hsub : A ∪ B ⊆ L.dcl M B := Set.union_subset
        (hA.trans ((L.dcl M).monotone (Set.empty_subset B))) ((L.dcl M).le_closure B)
      rw [Subset.antisymm (((L.dcl M).monotone hsub).trans_eq ((L.dcl M).idempotent B))
        ((L.dcl M).monotone Set.subset_union_right)]
  have hn : ∀ n : ℕ, IsNRigid L M q s n ↔ IsNRigid L[[A]] M q s n := fun n ↦ by
    cases q
    · simp only [isNRigid_forallQ]; exact forall₂_congr fun B _ ↦ hrig B
    · simp only [isNRigid_existsQ]; exact exists_congr fun B ↦ and_congr_right fun _ ↦ hrig B
  simp_rw [rigidityDegOver_def, rigidityDeg_def, hn]

/-- Rigiditization: if `A` contains a witness for `rigidityDeg L M .existsQ s`, then
`rigidityDegOver L M .existsQ s A = 0`. -/
theorem rigidityDegOver_existsQ_eq_zero_of_witness_subset {W A : Set M} {s : RigidityMode}
    (hW : WitnessesRigidityDeg L M .existsQ s W) (hWA : W ⊆ A) :
    rigidityDegOver L M .existsQ s A = 0 := by
  rw [← isRigiditization_iff, isRigiditization_iff_isRigidOver]; exact hW.isRigidOver.mono hWA

theorem isRigiditization_of_witness_subset {W A : Set M} {s : RigidityMode}
    (hW : WitnessesRigidityDeg L M .existsQ s W) (hWA : W ⊆ A) : IsRigiditization L M s A :=
  isRigiditization_iff.mpr (rigidityDegOver_existsQ_eq_zero_of_witness_subset hW hWA)

/-- Monotonicity of relative degrees: if `A ⊆ B`, then
`rigidityDegOver L M q s B ≤ rigidityDegOver L M q s A`. -/
theorem rigidityDegOver_anti {A B : Set M} (hAB : A ⊆ B) (q : RigidityQuantifier)
    (s : RigidityMode) : rigidityDegOver L M q s B ≤ rigidityDegOver L M q s A := by
  rw [rigidityDegOver_def, rigidityDegOver_def, rigidityDeg_def, rigidityDeg_def, le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩; refine sInf_le ⟨n, ?_, rfl⟩
  have hrig : ∀ C : Set M, IsRigidOver L[[A]] M s C → IsRigidOver L[[B]] M s C := fun C hC ↦ by
    rw [isRigidOver_withConstants_iff] at hC ⊢; exact hC.mono (Set.union_subset_union_left C hAB)
  change IsNRigid L[[A]] M q s n at hn; change IsNRigid L[[B]] M q s n
  cases q
  · rw [isNRigid_forallQ] at hn ⊢; exact fun C hC ↦ hrig C (hn C hC)
  · rw [isNRigid_existsQ] at hn ⊢; obtain ⟨C, hC, hCrig⟩ := hn; exact ⟨C, hC, hrig C hCrig⟩

private lemma rigidityDegOver_existsQ_eq_sdiff_encard {A A' : Set M} {s : RigidityMode}
    (hA : WitnessesRigidityDeg L M .existsQ s A) (hA' : A' ⊆ A) :
    rigidityDegOver L M .existsQ s A' = (A \ A').encard := by
  obtain ⟨hAfin, hArig, hAcard⟩ := witnessesRigidityDeg_iff.mp hA
  have hA'fin : A'.Finite := hAfin.subset hA'
  obtain ⟨m, hm⟩ := hAfin.sdiff.exists_encard_eq_coe
  have hrig_sdiff : IsRigidOver L[[A']] M s (A \ A') := by
    rw [isRigidOver_withConstants_iff, Set.union_sdiff_cancel hA']; exact hArig
  refine le_antisymm ?_ ?_
  · rw [rigidityDegOver_def, hm]
    exact rigidityDeg_le_of_isNRigid (q := .existsQ) (s := s)
      ((isNRigid_existsQ s m).mpr ⟨A \ A', hm, hrig_sdiff⟩)
  · rw [rigidityDegOver_def, rigidityDeg_def, le_sInf_iff]; rintro _ ⟨k, hk, rfl⟩
    obtain ⟨B, hB, hBrig⟩ := (isNRigid_existsQ s k).mp hk
    rw [isRigidOver_withConstants_iff] at hBrig
    have hAB_le : A.encard ≤ A'.encard + B.encard := by
      obtain ⟨r, hr⟩ := (hA'fin.union (Set.finite_of_encard_eq_coe hB)).exists_encard_eq_coe
      have hmin : rigidityDeg L M .existsQ s ≤ r :=
        rigidityDeg_le_of_isNRigid (q := .existsQ) (s := s)
          ((isNRigid_existsQ s r).mpr ⟨A' ∪ B, hr, hBrig⟩)
      exact (hAcard ▸ hr ▸ hmin).trans (Set.encard_union_le A' B)
    rw [← Set.encard_sdiff_add_encard_of_subset hA', add_comm _ A'.encard] at hAB_le
    exact (WithTop.add_le_add_iff_left hA'fin.encard_lt_top.ne).mp hAB_le |>.trans_eq hB

/-- Additivity: if `A` witnesses `rigidityDeg L M .existsQ s` and `A' ⊆ A`, then
`rigidityDeg L M .existsQ s = rigidityDegOver L M .existsQ s A' +
rigidityDegOver L M .existsQ s (A \ A')`. -/
theorem rigidityDeg_existsQ_eq_add_rigidityDegOver_sdiff {A A' : Set M} {s : RigidityMode}
    (hA : WitnessesRigidityDeg L M .existsQ s A) (hA' : A' ⊆ A) :
    rigidityDeg L M .existsQ s =
      rigidityDegOver L M .existsQ s A' + rigidityDegOver L M .existsQ s (A \ A') := by
  have hdd : A \ (A \ A') = A' := by
    ext x; exact ⟨fun ⟨hxA, hxn⟩ ↦ by by_contra hx; exact hxn ⟨hxA, hx⟩,
      fun hx ↦ ⟨hA' hx, fun h ↦ h.2 hx⟩⟩
  rw [rigidityDegOver_existsQ_eq_sdiff_encard hA hA',
    rigidityDegOver_existsQ_eq_sdiff_encard hA Set.sdiff_subset,
    hdd, Set.encard_sdiff_add_encard_of_subset hA', (witnessesRigidityDeg_iff.mp hA).2.2]

private theorem rigidityDegOver_existsQ_lt_top_of_cofinite {A : Set M} (hA : Aᶜ.Finite)
    (s : RigidityMode) : rigidityDegOver L M .existsQ s A < ⊤ := by
  obtain ⟨n, hn⟩ := hA.exists_encard_eq_coe
  have hrig : IsRigidOver L[[A]] M s Aᶜ := by
    rw [isRigidOver_withConstants_iff, Set.union_compl_self]
    cases s with
    | sem =>
      rw [isRigidOver_sem, isSemanticallyRigidOver_iff]; exact fun f hf x ↦ hf x trivial
    | synt =>
      rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]
      exact Set.eq_univ_of_univ_subset ((L.dcl M).le_closure Set.univ)
  rw [rigidityDegOver_def]
  exact (rigidityDeg_le_of_isNRigid (q := .existsQ) (s := s)
    ((isNRigid_existsQ s n).mpr ⟨Aᶜ, hn, hrig⟩)).trans_lt (ENat.natCast_lt_top n)

theorem degExistsSemOver_lt_top_of_cofinite {A : Set M} (hA : Aᶜ.Finite) :
    degExistsSemOver L M A < ⊤ := by
  rw [degExistsSemOver_eq]; exact rigidityDegOver_existsQ_lt_top_of_cofinite hA .sem
theorem degExistsSyntOver_lt_top_of_cofinite {A : Set M} (hA : Aᶜ.Finite) :
    degExistsSyntOver L M A < ⊤ := by
  rw [degExistsSyntOver_eq]; exact rigidityDegOver_existsQ_lt_top_of_cofinite hA .synt

/-- Finite rigiditization: every cofinite subset `A ⊆ M` admits a minimal extension `A'`
with `A' \ A` finite such that `M` is `s`-rigid over `A'`. -/
theorem exists_minimal_finite_extension_isRigid {A : Set M} (hA : Aᶜ.Finite) (s : RigidityMode) :
    ∃ A' : Set M, A ⊆ A' ∧ (A' \ A).Finite ∧
      Minimal (fun B : Set M ↦ A ⊆ B ∧ IsRigidOver L M s B) A' := by
  have hlt : rigidityDeg L[[A]] M .existsQ s < ⊤ :=
    rigidityDegOver_def (L := L) (M := M) .existsQ s A ▸
      rigidityDegOver_existsQ_lt_top_of_cofinite (L := L) (M := M) hA s
  obtain ⟨W, hW⟩ := exists_witnessesRigidityDeg_of_lt_top hlt
  obtain ⟨hWfin, hWrig, hWcard⟩ := witnessesRigidityDeg_iff.mp hW
  have hsubW : (A ∪ W) \ A ⊆ W := fun x ⟨hx, hxA⟩ ↦ hx.resolve_left hxA
  refine ⟨A ∪ W, Set.subset_union_left, hWfin.subset hsubW,
    ⟨⟨Set.subset_union_left, (isRigidOver_withConstants_iff s A W).mp hWrig⟩,
      fun B ⟨hAB, hBrig⟩ hBAW ↦ ?_⟩⟩
  have hBW_sub : B \ A ⊆ W := fun x ⟨hxB, hxA⟩ ↦ (hBAW hxB).resolve_left hxA
  have hBW_rig : IsRigidOver L[[A]] M s (B \ A) := by
    rw [isRigidOver_withConstants_iff, Set.union_sdiff_cancel hAB]; exact hBrig
  obtain ⟨m, hm⟩ := (hWfin.subset hBW_sub).exists_encard_eq_coe
  have hW_le : W.encard ≤ (B \ A).encard :=
    hWcard ▸ hm ▸ rigidityDeg_le_of_isNRigid (q := .existsQ) (s := s)
      ((isNRigid_existsQ s m).mpr ⟨B \ A, hm, hBW_rig⟩)
  rw [← hWfin.eq_of_subset_of_encard_le' hBW_sub hW_le, Set.union_sdiff_cancel hAB]

end Prop211

/-! ### 2. Proposition 2.12 and Corollary 2.13: Cardinality Bounds -/

section Prop212AndCor213

universe u v w

private lemma card_boundedFormula_sum_le {L : Language.{u, v}} {M : Type w} {S : Set M}
    {ι : Type} [Fintype ι] (h1 : Fintype.card ι = 1) :
    #(Σ n : ℕ, L.BoundedFormula (↥S ⊕ ι) n) ≤
      max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #S)) ℵ₀ := by
  let B : Cardinal.{max u v w} :=
    max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #S)) ℵ₀
  have hS_le : Cardinal.lift.{max u v} #S ≤ B := (le_max_right _ _).trans (le_max_left _ _)
  have h1_le : (1 : Cardinal.{max u v w}) ≤ B := Cardinal.one_lt_aleph0.le.trans (le_max_right _ _)
  have hL_le : Cardinal.lift.{w} L.card ≤ B := (le_max_left _ _).trans (le_max_left _ _)
  have hfin : Cardinal.lift.{max u v} #(↥S ⊕ ι) = Cardinal.lift.{max u v} #S + 1 := by
    simp [Cardinal.mk_sum, Cardinal.lift_add, Cardinal.mk_fintype, h1]
  have hsum : Cardinal.lift.{max u v} #(↥S ⊕ ι) + Cardinal.lift.{w} L.card ≤ B := by
    rw [hfin]; have htot := add_le_add (add_le_add hS_le h1_le) hL_le
    rwa [Cardinal.add_eq_self (le_max_right _ _), Cardinal.add_eq_self (le_max_right _ _)] at htot
  exact BoundedFormula.card_le.trans (max_le (le_max_right _ _) hsum)

private lemma card_lift_union_finite_le {L : Language.{u, v}} {M : Type w}
    {A B : Set M} (hBfin : B.Finite) :
    Cardinal.lift.{max u v} #(↥(A ∪ B)) ≤
      max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #A)) ℵ₀ := by
  have : Finite B := hBfin.to_subtype
  have hB_lt : Cardinal.lift.{max u v} #B < ℵ₀ := by simp [Cardinal.lift_lt_aleph0]
  have hun : Cardinal.lift.{max u v} #(↥(A ∪ B)) ≤
      Cardinal.lift.{max u v} #A + Cardinal.lift.{max u v} #B := by
    simpa [Cardinal.lift_add] using Cardinal.lift_le.mpr (Cardinal.mk_union_le A B)
  exact hun.trans ((add_le_add ((le_max_right _ _).trans (le_max_left _ _))
    (hB_lt.le.trans (le_max_right _ _))).trans_eq (Cardinal.add_eq_self (le_max_right _ _)))

private lemma card_lift_le_of_dcl_eq_univ {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {S : Set M} (hS : L.dcl M S = Set.univ) :
    Cardinal.lift.{max u v} #M ≤
      max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #S)) ℵ₀ := by
  classical
  have hdef : ∀ x : M, ∃ φ : L.Formula (↥S ⊕ Fin 1),
      ∀ y : M, φ.Realize (Sum.elim Subtype.val ![y]) ↔ y = x := fun x ↦ by
    have hx := mem_dcl_iff.mp (hS.symm ▸ Set.mem_univ x)
    rw [Set.Definable₁, Set.definable_iff_exists_formula_sum] at hx; obtain ⟨φ, hφ⟩ := hx
    exact ⟨φ, fun y ↦ by simpa [Set.mem_ofPred_eq] using (congr_arg (![y] ∈ ·) hφ).symm.to_iff⟩
  let f : ULift.{max u v} M → Σ n : ℕ, L.BoundedFormula (↥S ⊕ Fin 1) n :=
    fun x ↦ ⟨0, (hdef x.down).choose⟩
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have heq : (hdef x.down).choose = (hdef y.down).choose := eq_of_heq (Sigma.mk.inj hxy).2
    exact ULift.ext ((hdef y.down).choose_spec x.down |>.mp
      (heq ▸ ((hdef x.down).choose_spec x.down).mpr rfl))
  exact (Cardinal.mk_uLift M ▸ Cardinal.mk_le_of_injective hinj).trans
    (card_boundedFormula_sum_le (Fintype.card_fin 1))

/-- Lifted cardinality bound: `#M` (lifted) ≤ `max (lift L.card) ℵ₀` when `degExistsSynt < ⊤`. -/
theorem card_le_of_degExistsSynt_lt_top {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (h : degExistsSynt L M < ⊤) :
    Cardinal.lift.{max u v} #M ≤ max (Cardinal.lift.{w} L.card) ℵ₀ := by
  have hlt : rigidityDeg L M .existsQ .synt < ⊤ := by simpa [degExistsSynt_eq] using h
  obtain ⟨B, hW⟩ := exists_witnessesRigidityDeg_of_lt_top hlt
  obtain ⟨hBfin, hBrig, -⟩ := witnessesRigidityDeg_iff.mp hW
  have : Finite B := hBfin.to_subtype
  have hB_lt : Cardinal.lift.{max u v} #B < ℵ₀ := by simp [Cardinal.lift_lt_aleph0]
  rw [isRigidOver_synt, isSyntacticallyRigidOver_iff] at hBrig
  exact (card_lift_le_of_dcl_eq_univ hBrig).trans
    (max_le (max_le (le_max_left _ _) (hB_lt.le.trans (le_max_right _ _))) (le_max_right _ _))

theorem card_le_of_degExistsSynt_lt_top_sameUniv {L : Language.{w, w}} {M : Type w} [L.Structure M]
    (h : degExistsSynt L M < ⊤) : #M ≤ max L.card ℵ₀ := by
  simpa [Cardinal.lift_id] using card_le_of_degExistsSynt_lt_top h

/-- Relative lifted cardinality bound: `#M` (lifted) ≤ `max (max (lift L.card) (lift #A)) ℵ₀`
when `degExistsSyntOver L M A < ⊤`. -/
theorem card_le_of_degExistsSyntOver_lt_top {L : Language.{u, v}} {M : Type w} [L.Structure M]
    {A : Set M} (h : degExistsSyntOver L M A < ⊤) :
    Cardinal.lift.{max u v} #M ≤
      max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #A)) ℵ₀ := by
  rw [degExistsSyntOver_eq, rigidityDegOver_def] at h
  obtain ⟨B, hW⟩ := exists_witnessesRigidityDeg_of_lt_top h
  obtain ⟨hBfin, hBrig, -⟩ := witnessesRigidityDeg_iff.mp hW
  rw [isRigidOver_synt, isSyntacticallyRigidOver_withConstants_iff,
    isSyntacticallyRigidOver_iff] at hBrig
  exact (card_lift_le_of_dcl_eq_univ hBrig).trans (max_le (max_le ((le_max_left _ _).trans
    (le_max_left _ _)) (card_lift_union_finite_le (L := L) hBfin)) (le_max_right _ _))

theorem card_le_of_degExistsSyntOver_lt_top_sameUniv {L : Language.{w, w}} {M : Type w}
    [L.Structure M] {A : Set M} (h : degExistsSyntOver L M A < ⊤) :
    #M ≤ max (max L.card #A) ℵ₀ := by
  simpa [Cardinal.lift_id] using card_le_of_degExistsSyntOver_lt_top h

private lemma card_lift_le_two_pow_of_sem_rigid_over {L : Language.{u, v}} {M : Type w}
    [L.Structure M] {lam : Cardinal.{w}} (hhom : L.IsStronglyElementarilyHomogeneous M lam)
    {S : Set M} (hS_card : #(S ⊕ Unit) < lam) (hS : IsSemanticallyRigidOver L M S) :
    Cardinal.lift.{max u v} #M ≤
      (2 : Cardinal) ^ max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #S)) ℵ₀ := by
  rw [isSemanticallyRigidOver_iff] at hS
  let f : ULift.{max u v} M → Set (L.Formula (S ⊕ Unit)) :=
    fun x ↦ {φ : L.Formula (S ⊕ Unit) | φ.Realize (Sum.elim Subtype.val (fun _ ↦ x.down))}
  have hinj : Function.Injective f := fun x y hxy ↦ by
    have hee : L.ElementarilyEquivalentOnTuples
        (Sum.elim (Subtype.val : ↥S → M) (fun _ : Unit ↦ x.down))
        (Sum.elim (Subtype.val : ↥S → M) (fun _ : Unit ↦ y.down)) := by
      rw [elementarilyEquivalentOnTuples_iff]; intro φ; simpa [f] using Set.ext_iff.mp hxy φ
    obtain ⟨σ, hσ⟩ := hhom hS_card _ _ hee
    exact ULift.ext ((hS σ (fun a ha ↦ congr_fun hσ (Sum.inl ⟨a, ha⟩)) x.down).symm.trans
      (congr_fun hσ (Sum.inr ())))
  have hmk := Cardinal.mk_uLift M ▸ Cardinal.mk_le_of_injective hinj
  rw [Cardinal.mk_set] at hmk
  refine hmk.trans (Cardinal.power_le_power_left (by norm_num) ?_)
  have hinj_form : Function.Injective
      (fun φ : L.Formula (S ⊕ Unit) ↦ (⟨0, φ⟩ : Σ n : ℕ, L.BoundedFormula (S ⊕ Unit) n)) :=
    fun _ _ h ↦ eq_of_heq (Sigma.mk.inj h).2
  exact (Cardinal.mk_le_of_injective hinj_form).trans
    (card_boundedFormula_sum_le Fintype.card_unique)

/-- Exponential lifted cardinality bound for `IsStronglyElementarilyHomogeneous M ℵ₀` when
`degExistsSem L M < ⊤`. -/
theorem card_le_two_pow_of_degExistsSem_lt_top {L : Language.{u, v}} {M : Type w} [L.Structure M]
    (hhom : L.IsStronglyElementarilyHomogeneous M ℵ₀) (h : degExistsSem L M < ⊤) :
    Cardinal.lift.{max u v} #M ≤ (2 : Cardinal) ^ max (Cardinal.lift.{w} L.card) ℵ₀ := by
  have hlt : rigidityDeg L M .existsQ .sem < ⊤ := by simpa [degExistsSem_eq] using h
  obtain ⟨B, hW⟩ := exists_witnessesRigidityDeg_of_lt_top hlt
  obtain ⟨hBfin, hBrig, -⟩ := witnessesRigidityDeg_iff.mp hW
  have : Finite B := hBfin.to_subtype
  have hB_lt : #(↥B ⊕ Unit) < (ℵ₀ : Cardinal.{w}) := Cardinal.lt_aleph0_of_finite _
  have hB_lift : Cardinal.lift.{max u v} #B < ℵ₀ := by simp [Cardinal.lift_lt_aleph0]
  exact (card_lift_le_two_pow_of_sem_rigid_over hhom hB_lt ((isRigidOver_sem B).mp hBrig)).trans
    (Cardinal.power_le_power_left (by norm_num)
      (max_le (max_le (le_max_left _ _) (hB_lift.le.trans (le_max_right _ _))) (le_max_right _ _)))

theorem card_le_two_pow_of_degExistsSem_lt_top_sameUniv {L : Language.{w, w}} {M : Type w}
    [L.Structure M] (hhom : L.IsStronglyElementarilyHomogeneous M ℵ₀)
    (h : degExistsSem L M < ⊤) : #M ≤ (2 : Cardinal) ^ max L.card ℵ₀ := by
  simpa [Cardinal.lift_id] using card_le_two_pow_of_degExistsSem_lt_top hhom h

/-- Exponential lifted cardinality bound for `IsStronglyElementarilyHomogeneous M (#M)` when
`degExistsSem L M < ⊤`. -/
theorem card_le_two_pow_of_degExistsSem_lt_top_of_mk {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hhom : L.IsStronglyElementarilyHomogeneous M (#M))
    (h : degExistsSem L M < ⊤) :
    Cardinal.lift.{max u v} #M ≤ (2 : Cardinal) ^ max (Cardinal.lift.{w} L.card) ℵ₀ := by
  by_cases hfin : Finite M
  · have hM_lt : Cardinal.lift.{max u v} #M < ℵ₀ := by simp [Cardinal.lift_lt_aleph0]
    exact (hM_lt.le.trans (le_max_right _ _)).trans
      (Cardinal.cantor (max (Cardinal.lift.{w} L.card) ℵ₀)).le
  · have : Infinite M := not_finite_iff_infinite.mp hfin
    exact card_le_two_pow_of_degExistsSem_lt_top (hhom.mono (Cardinal.aleph0_le_mk M)) h

theorem card_le_two_pow_of_degExistsSem_lt_top_of_mk_sameUniv {L : Language.{w, w}} {M : Type w}
    [L.Structure M] (hhom : L.IsStronglyElementarilyHomogeneous M (#M))
    (h : degExistsSem L M < ⊤) : #M ≤ (2 : Cardinal) ^ max L.card ℵ₀ := by
  simpa [Cardinal.lift_id] using card_le_two_pow_of_degExistsSem_lt_top_of_mk hhom h

/-- Relative exponential lifted cardinality bound: `#M` (lifted) ≤
`2 ^ max (max (lift L.card) (lift #A)) ℵ₀` when `IsStronglyElementarilyHomogeneous M (#M)` and
`degExistsSemOver L M A < ⊤`. -/
theorem card_le_two_pow_of_degExistsSemOver_lt_top {L : Language.{u, v}} {M : Type w}
    [L.Structure M] (hhom : L.IsStronglyElementarilyHomogeneous M (#M)) {A : Set M}
    (h : degExistsSemOver L M A < ⊤) :
    Cardinal.lift.{max u v} #M ≤
      (2 : Cardinal) ^ max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #A)) ℵ₀ := by
  rw [degExistsSemOver_eq, rigidityDegOver_def] at h
  obtain ⟨B, hW⟩ := exists_witnessesRigidityDeg_of_lt_top h
  obtain ⟨hBfin, hBrig, -⟩ := witnessesRigidityDeg_iff.mp hW
  rw [isRigidOver_sem, isSemanticallyRigidOver_withConstants_iff] at hBrig
  by_cases hfinM : Finite M
  · have hM_lt : Cardinal.lift.{max u v} #M < ℵ₀ := by simp [Cardinal.lift_lt_aleph0]
    exact (hM_lt.le.trans (le_max_right _ _)).trans
      (Cardinal.cantor (max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #A)) ℵ₀)).le
  have : Infinite M := not_finite_iff_infinite.mp hfinM
  by_cases hAM : #A < #M
  · have : Finite B := hBfin.to_subtype
    have hAB_lt : #(↥(A ∪ B) ⊕ Unit) < #M := by
      have hsum_fin : #B + 1 < ℵ₀ :=
        Cardinal.add_lt_aleph0 (Cardinal.lt_aleph0_of_finite B) Cardinal.one_lt_aleph0
      refine lt_of_le_of_lt ?_ (Cardinal.add_lt_of_lt (Cardinal.aleph0_le_mk M) hAM
        (hsum_fin.trans_le (Cardinal.aleph0_le_mk M)))
      have hun : #(↥(A ∪ B) ⊕ Unit) = #(↥(A ∪ B)) + 1 := by simp [Cardinal.mk_sum]
      rw [hun, ← add_assoc]
      exact add_le_add_left (Cardinal.mk_union_le A B) 1
    exact (card_lift_le_two_pow_of_sem_rigid_over hhom hAB_lt hBrig).trans
      (Cardinal.power_le_power_left (by norm_num) (max_le (max_le ((le_max_left _ _).trans
        (le_max_left _ _)) (card_lift_union_finite_le (L := L) hBfin)) (le_max_right _ _)))
  · have hMA : Cardinal.lift.{max u v} #M ≤ Cardinal.lift.{max u v} #A :=
      Cardinal.lift_le.mpr (not_lt.mp hAM)
    exact (hMA.trans ((le_max_right _ _).trans (le_max_left _ _))).trans
      (Cardinal.cantor (max (max (Cardinal.lift.{w} L.card) (Cardinal.lift.{max u v} #A)) ℵ₀)).le

theorem card_le_two_pow_of_degExistsSemOver_lt_top_sameUniv {L : Language.{w, w}} {M : Type w}
    [L.Structure M] (hhom : L.IsStronglyElementarilyHomogeneous M (#M)) {A : Set M}
    (h : degExistsSemOver L M A < ⊤) : #M ≤ (2 : Cardinal) ^ max (max L.card #A) ℵ₀ := by
  simpa [Cardinal.lift_id] using card_le_two_pow_of_degExistsSemOver_lt_top hhom h

end Prop212AndCor213

end Papers.arxiv_2307_13228
