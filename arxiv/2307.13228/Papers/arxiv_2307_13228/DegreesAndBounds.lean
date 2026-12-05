module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sergey V. Sudoplatov, "Variations of
   rigidity", arXiv:2307.13228, https://arxiv.org/abs/2307.13228v1. Public domain dedication under
   CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties
   (see https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized
   in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2307_13228/README.md.
-/

public import Papers.arxiv_2307_13228.Defs

/-!
# Variations of Rigidity: Basic Properties, Proposition 2.1, and Equations (1)-(4)

Syntactic-to-semantic rigidity implications, finite equivalence, monotonicity, cardinality upper
bounds, Proposition 2.1, Equations (1)-(4), and statement-discrepancy counterexamples on
`(ℕ, Language.empty[[{0}ᶜ]])` and `(Fin 3, constantsOn {0})`, formalizing Section 2
(`main.tex:100-216`) of S. V. Sudoplatov, *Variations of rigidity*, `arXiv:2307.13228v1`.

## Main declarations

- Finite equivalence, monotonicity, and cardinality bounds:
  `isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite`,
  `isRigidOver_sem_iff_synt_of_finite`,
  `isNRigid_sem_iff_synt_of_finite`, `rigidityDeg_sem_eq_synt_of_finite`,
  `IsNRigid.mono_forallQ`, `IsNRigid.mono_existsQ`, `rigidityDeg_le_card_sub_one`,
  `succ_le_encard_univ_of_rigidityDeg_eq_nat`, `degExistsSem_le_ncard_compl_dcl_sub_one`,
  `degExistsSynt_le_ncard_compl_dcl`, `degExistsSynt_le_ncard_compl_dcl_sub_one_of_finite`,
  `exists_degExistsSynt_gt_ncard_compl_dcl_sub_one`.
- Proposition 2.1 and Equations (1)-(4): `degForallSem_eq_zero_iff`, `degExistsSem_eq_zero_iff`,
  `degForallSem_eq_zero_iff_degExistsSem_eq_zero`, `degForallSynt_eq_zero_iff`,
  `degExistsSynt_eq_zero_iff`, `degForallSynt_eq_zero_iff_degExistsSynt_eq_zero`,
  `degExistsSem_eq_nat_iff_minimal`, `degExistsSynt_eq_nat_iff_minimal`,
  `rigidityDeg_forallQ_eq_nat_iff`, `degForallSem_eq_nat_iff`, `degForallSynt_eq_nat_iff`,
  `prop_rig_sem_synt_forallQ_literal_iff`, `degForallSem_le_degForallSynt`,
  `degExistsSem_le_degExistsSynt`, `degExistsSem_le_degForallSem`,
  `degExistsSynt_le_degForallSynt`, `degForallSem_eq_degForallSynt_iff`,
  `degExistsSem_eq_degExistsSynt_iff`, `degExistsSem_eq_degForallSem_iff`,
  `degExistsSynt_eq_degForallSynt_iff`.
- Counterexamples: `finThreeConstZeroLang`, `degExistsSem_finThreeConstZero`,
  `degExistsSynt_finThreeConstZero`, `degForallSem_finThreeConstZero`,
  `degForallSynt_finThreeConstZero`, `not_prop_rig_sem_synt_item3_finThreeConstZero`,
  `not_prop_rig_sem_synt_item5_finThreeConstZero`,
  `not_eq_sud1_literal_disjuncts_finThreeConstZero`.

## Source correspondence

- Source: `main.tex` (`arXiv:2307.13228v1`), Section 2
  (`main.tex:100-216`), Proposition 2.1, and Equations (1)-(4)
  (`\label{eq_sud1}`-`\label{eq_sud4}`).

## Formalization Notes

- `main.tex:122-127`: `|(dcl ∅)ᶜ| - 1` bounds `degExistsSem` in general and `degExistsSynt` on
  finite structures, whereas on infinite structures `degExistsSynt ≤ |(dcl ∅)ᶜ|` is sharp
  (witnessed by `(ℕ, Language.empty[[({(0 : ℕ)}ᶜ : Set ℕ)]])`).
- Proposition 2.1 Items 3 and 5 (`main.tex:143-150, 158-164`): the printed "no rigid sets of size
  `n' < n`" clause characterizes `degExists = n ∧ degForall = n`, whereas `degForall = n` requires
  a non-rigid set of every size `n' < n`; refuted on `Fin 3` over `constantsOn {0}` (`deg4 =
  (1, 1, 2, 2)`), which also falsifies all three printed disjuncts after Equation (1).
-/

public section

namespace Papers.arxiv_2307_13228

open Set FirstOrder FirstOrder.Language Cardinal

/-! ### 1. Syntactic vs Semantic Rigidity, Monotonicity, and Upper Bounds -/

section BasicProperties

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

/-- Syntactic `A`-rigidity implies semantic `A`-rigidity. -/
theorem IsSyntacticallyRigidOver.isSemanticallyRigidOver {A : Set M}
    (h : IsSyntacticallyRigidOver L M A) : IsSemanticallyRigidOver L M A := by
  rw [isSyntacticallyRigidOver_iff] at h
  rw [isSemanticallyRigidOver_iff]
  exact fun f hf x ↦ f.dcl_pointwise_fixpoint hf (h.symm ▸ Set.mem_univ x)

theorem IsSyntacticallyRigid.isSemanticallyRigid (h : IsSyntacticallyRigid L M) :
    IsSemanticallyRigid L M :=
  isSemanticallyRigid_iff.mpr
    (IsSyntacticallyRigidOver.isSemanticallyRigidOver (isSyntacticallyRigid_iff.mp h))

theorem IsRigidOver.sem_of_synt {A : Set M} (h : IsRigidOver L M .synt A) :
    IsRigidOver L M .sem A :=
  (isRigidOver_sem A).mpr
    (IsSyntacticallyRigidOver.isSemanticallyRigidOver ((isRigidOver_synt A).mp h))

theorem IsSemanticallyRigidOver.mono {A B : Set M} (h : IsSemanticallyRigidOver L M A)
    (hAB : A ⊆ B) : IsSemanticallyRigidOver L M B := by
  rw [isSemanticallyRigidOver_iff] at h ⊢
  exact fun f hf x ↦ h f (fun a ha ↦ hf a (hAB ha)) x

theorem IsSyntacticallyRigidOver.mono {A B : Set M} (h : IsSyntacticallyRigidOver L M A)
    (hAB : A ⊆ B) : IsSyntacticallyRigidOver L M B := by
  rw [isSyntacticallyRigidOver_iff] at h ⊢
  exact Set.eq_univ_of_univ_subset (h.symm.subset.trans ((L.dcl M).monotone hAB))

theorem IsRigidOver.mono {s : RigidityMode} {A B : Set M} (h : IsRigidOver L M s A)
    (hAB : A ⊆ B) : IsRigidOver L M s B := by
  cases s with
  | sem =>
    exact (isRigidOver_sem B).mpr (IsSemanticallyRigidOver.mono ((isRigidOver_sem A).mp h) hAB)
  | synt =>
    exact (isRigidOver_synt B).mpr (IsSyntacticallyRigidOver.mono ((isRigidOver_synt A).mp h) hAB)

private lemma exists_nonAutWitnessFormula (σ : _root_.Equiv.Perm M) :
    ∃ φ : L.Formula M, φ.Realize id ∧ ((¬ ∃ g : M ≃[L] M, g.toEquiv = σ) → ¬ φ.Realize σ) := by
  classical
  by_cases h : ∃ g : M ≃[L] M, g.toEquiv = σ; · exact ⟨⊤, by simp, fun hno ↦ absurd h hno⟩
  have hnot : ¬ ((∀ {n} (f : L.Functions n) (u : Fin n → M),
      σ (Structure.funMap f u) = Structure.funMap f (σ ∘ u)) ∧
      (∀ {n} (r : L.Relations n) (u : Fin n → M),
      Structure.RelMap r (σ ∘ u) ↔ Structure.RelMap r u)) := fun ⟨hf, hr⟩ ↦ h ⟨⟨σ, hf, hr⟩, rfl⟩
  rw [not_and_or] at hnot
  rcases hnot with hf | hr
  · push Not at hf; obtain ⟨n, f, u, hne⟩ := hf
    exact ⟨(Term.var (Structure.funMap f u)).equal (Term.func f fun i ↦ Term.var (u i)),
      by simp, fun _ hreal ↦ hne (by simpa [Formula.realize_equal, Function.comp_def] using hreal)⟩
  · push Not at hr; obtain ⟨n, r, u, hne⟩ := hr
    by_cases hru : Structure.RelMap r u
    · refine ⟨r.formula (fun i ↦ Term.var (u i)), by simpa using hru, fun _ hreal ↦ ?_⟩
      have hsr : Structure.RelMap r (σ ∘ u) := by
        simpa [Function.comp_def] using hreal
      rcases hne with ⟨_, hn⟩ | ⟨hn, _⟩
      · exact hn hru
      · exact hn hsr
    · refine ⟨(r.formula (fun i ↦ Term.var (u i))).not, by simpa using hru, fun _ hreal ↦ ?_⟩
      have hsr : ¬ Structure.RelMap r (σ ∘ u) := by
        simpa [Function.comp_def] using hreal
      rcases hne with ⟨h1, _⟩ | ⟨_, h2⟩
      · exact hsr h1
      · exact hru h2

/-- On any finite `L`-structure `M`, semantic `A`-rigidity and syntactic `A`-rigidity coincide. -/
theorem isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite [Finite M] (A : Set M) :
    IsSemanticallyRigidOver L M A ↔ IsSyntacticallyRigidOver L M A := by
  classical
  rw [isSemanticallyRigidOver_iff, isSyntacticallyRigidOver_iff]
  refine ⟨fun hsem ↦ Set.eq_univ_of_forall fun x ↦ ?_,
    fun hdcl ↦ (isSemanticallyRigidOver_iff.mp
      (IsSyntacticallyRigidOver.isSemanticallyRigidOver
        (isSyntacticallyRigidOver_iff.mpr hdcl)))⟩
  by_cases hxA : x ∈ A; · exact (L.dcl M).le_closure A hxA
  let injForm : L.Formula M :=
    Formula.iInf fun p : {p : M × M // p.1 ≠ p.2} ↦ ((Term.var p.1.1).equal (Term.var p.1.2)).not
  let autForm : L.Formula M :=
    Formula.iInf fun σ : _root_.Equiv.Perm M ↦ (exists_nonAutWitnessFormula (L := L) σ).choose
  let fullForm : L.Formula M := injForm ⊓ autForm
  have hfull_id : fullForm.Realize id := by
    simp only [fullForm, injForm, autForm, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_not, Formula.realize_equal, Term.realize_var, id_eq]
    exact ⟨fun p ↦ p.2, fun σ ↦ (exists_nonAutWitnessFormula σ).choose_spec.1⟩
  have hfull_aut : ∀ v : M → M, fullForm.Realize v → ∃ g : M ≃[L] M, ∀ m, g m = v m := by
    intro v hv; simp only [fullForm, injForm, autForm, Formula.realize_inf, Formula.realize_iInf,
      Formula.realize_not, Formula.realize_equal, Term.realize_var] at hv
    have hinj : Function.Injective v := fun m₁ m₂ hm ↦ by
      by_contra hne; exact hv.1 ⟨(m₁, m₂), hne⟩ hm
    let σ : _root_.Equiv.Perm M :=
      _root_.Equiv.ofBijective v (Finite.injective_iff_bijective.mp hinj)
    by_contra hno
    refine (exists_nonAutWitnessFormula (L := L) σ).choose_spec.2 (fun ⟨g, hg⟩ ↦ ?_) (hv.2 σ)
    exact hno ⟨g, fun m ↦ by change g.toEquiv m = v m; exact DFunLike.congr_fun hg m⟩
  let B := {y : M // y ∉ A ∧ y ≠ x}
  let reIdx : M → ↥A ⊕ (Fin 1 ⊕ B) := fun m ↦ if hm : m ∈ A then Sum.inl ⟨m, hm⟩
    else if hx : m = x then Sum.inr (Sum.inl 0) else Sum.inr (Sum.inr ⟨m, hm, hx⟩)
  let ψ : L.Formula (↥A ⊕ (Fin 1 ⊕ B)) := fullForm.relabel reIdx
  have hproj : A.Definable L {u : Fin 1 → M | ∃ w' : B → M,
      ψ.Realize (Sum.elim Subtype.val (Sum.elim u w'))} :=
    (Set.definable_iff_exists_formula_sum.mpr ⟨ψ, rfl⟩).exists_of_finite
  rw [mem_dcl_iff, Set.Definable₁]; convert hproj using 1; ext u
  refine ⟨fun hu ↦ ⟨Subtype.val, ?_⟩, fun ⟨w', hw'⟩ ↦ ?_⟩
  · have hid : Sum.elim (Subtype.val : ↥A → M) (Sum.elim u Subtype.val) ∘ reIdx = id := by
      ext m; simp only [Function.comp_apply, id_eq, reIdx]
      split_ifs with hm hx
      · rfl
      · simpa [hx] using hu
      · rfl
    simpa [ψ, Formula.realize_relabel, hid] using hfull_id
  · simp only [ψ, Formula.realize_relabel] at hw'
    obtain ⟨g, hg⟩ := hfull_aut _ hw'
    have hgx := hsem g (fun a ha ↦ by rw [hg a, Function.comp_apply]; simp [reIdx, ha]) x
    rw [hg x, Function.comp_apply] at hgx; simpa [reIdx, hxA] using hgx

theorem isRigidOver_sem_iff_synt_of_finite [Finite M] (A : Set M) :
    IsRigidOver L M .sem A ↔ IsRigidOver L M .synt A := by
  rw [isRigidOver_sem, isRigidOver_synt]
  exact isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite A

theorem isNRigid_sem_iff_synt_of_finite [Finite M] (q : RigidityQuantifier) (n : ℕ) :
    IsNRigid L M q .sem n ↔ IsNRigid L M q .synt n := by
  cases q
  · simp only [isNRigid_forallQ]
    exact forall₂_congr fun A _ ↦ isRigidOver_sem_iff_synt_of_finite A
  · simp only [isNRigid_existsQ]
    exact exists_congr fun A ↦ and_congr_right fun _ ↦ isRigidOver_sem_iff_synt_of_finite A

theorem rigidityDeg_sem_eq_synt_of_finite [Finite M] (q : RigidityQuantifier) :
    rigidityDeg L M q .sem = rigidityDeg L M q .synt := by
  simp only [rigidityDeg_def, isNRigid_sem_iff_synt_of_finite]

/-- Monotonicity of `∀`-`n`-rigidity in `n`. -/
theorem IsNRigid.mono_forallQ {s : RigidityMode} {n m : ℕ} (hnm : n ≤ m)
    (h : IsNRigid L M .forallQ s n) : IsNRigid L M .forallQ s m := by
  rw [isNRigid_forallQ] at h ⊢; intro _ hA
  obtain ⟨B, hBA, hB⟩ := Set.exists_subset_encard_eq (hA ▸ Nat.cast_le.mpr hnm)
  exact (h B hB).mono hBA

/-- Monotonicity of `∃`-`n`-rigidity in `n`, provided `M` has at least `m` elements. -/
theorem IsNRigid.mono_existsQ {s : RigidityMode} {n m : ℕ} (hnm : n ≤ m)
    (hm : (m : ℕ∞) ≤ (Set.univ : Set M).encard) (h : IsNRigid L M .existsQ s n) :
    IsNRigid L M .existsQ s m := by
  rw [isNRigid_existsQ] at h ⊢; obtain ⟨A, hA, hrig⟩ := h
  obtain ⟨B, hAB, _, hB⟩ := Set.exists_superset_subset_encard_eq (Set.subset_univ A)
    (hA ▸ Nat.cast_le.mpr hnm) hm
  exact ⟨B, hB, hrig.mono hAB⟩

private lemma isSemanticallyRigidOver_of_compl_subsingleton {A : Set M} (hsub : Aᶜ.Subsingleton) :
    IsSemanticallyRigidOver L M A := by
  rw [isSemanticallyRigidOver_iff]
  intro f hf x
  by_cases hx : x ∈ A; · exact hf x hx
  · by_contra hfx
    exact hfx (hsub (fun h ↦ hfx (f.injective (hf (f x) h))) hx)

private lemma enatCard_eq_natCard [Finite M] : ENat.card M = (Nat.card M : ℕ∞) := by
  let _ : Fintype M := Fintype.ofFinite M
  rw [ENat.card_eq_coe_fintype_card, Nat.card_eq_fintype_card]

/-- On a finite structure `M`, every degree of rigidity is at most `Nat.card M - 1`. -/
theorem rigidityDeg_le_card_sub_one [Finite M] (q : RigidityQuantifier)
    (s : RigidityMode) : rigidityDeg L M q s ≤ ((Nat.card M - 1 : ℕ) : ℕ∞) := by
  rcases isEmpty_or_nonempty M with hemp | _
  · have h0 : IsRigidOver L M s ∅ := by
      cases s with
      | sem => rw [isRigidOver_sem, isSemanticallyRigidOver_iff]; exact fun _ _ x ↦ isEmptyElim x
      | synt =>
        rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]
        exact Set.eq_univ_of_forall fun x ↦ isEmptyElim x
    refine rigidityDeg_le_of_isNRigid ?_
    cases q with
    | forallQ =>
      rw [isNRigid_forallQ]; intro A hA
      have hA0 : A = ∅ := Set.eq_empty_of_isEmpty A
      simpa [hA0] using h0
    | existsQ => rw [isNRigid_existsQ]; exact ⟨∅, by simp, h0⟩
  · refine rigidityDeg_le_of_isNRigid ?_
    have hall : IsNRigid L M .forallQ s (Nat.card M - 1) := by
      rw [isNRigid_forallQ]
      intro A hA
      have hsem : IsSemanticallyRigidOver L M A := by
        refine isSemanticallyRigidOver_of_compl_subsingleton
          (Set.encard_le_one_iff_subsingleton.mp ?_)
        have hsum : A.encard + Aᶜ.encard = (Nat.card M : ℕ∞) := by
          simpa [enatCard_eq_natCard] using Set.encard_add_encard_compl A
        have hpos : 1 ≤ Nat.card M := Nat.card_pos
        have h1 : ((Nat.card M - 1 : ℕ) : ℕ∞) + 1 = (Nat.card M : ℕ∞) := by norm_cast; omega
        exact ((WithTop.add_left_cancel (ENat.natCast_ne_top _)) ((hA ▸ hsum).trans h1.symm)).le
      cases s with
      | sem => exact (isRigidOver_sem A).mpr hsem
      | synt =>
        exact (isRigidOver_synt A).mpr
          ((isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite A).mp hsem)
    cases q
    · exact hall
    · have hle : ((Nat.card M - 1 : ℕ) : ℕ∞) ≤ (Set.univ : Set M).encard := by
        rw [Set.encard_univ, enatCard_eq_natCard]; exact Nat.cast_le.mpr (Nat.sub_le _ _)
      obtain ⟨A, -, hA⟩ := Set.exists_subset_encard_eq hle
      rw [isNRigid_existsQ]
      exact ⟨A, hA, (isNRigid_forallQ s _).mp hall A hA⟩

/-- If `M` is nonempty and `rigidityDeg L M q s = n`, then
`n + 1 ≤ (Set.univ : Set M).encard`. -/
theorem succ_le_encard_univ_of_rigidityDeg_eq_nat [Nonempty M] {q : RigidityQuantifier}
    {s : RigidityMode} {n : ℕ} (h : rigidityDeg L M q s = n) :
    ((n + 1 : ℕ) : ℕ∞) ≤ (Set.univ : Set M).encard := by
  by_cases hfin : Finite M
  · have hle := Nat.cast_le.mp (h ▸ rigidityDeg_le_card_sub_one (L := L) (M := M) q s)
    have hpos : 1 ≤ Nat.card M := Nat.card_pos
    rw [Set.encard_univ, enatCard_eq_natCard]
    exact Nat.cast_le.mpr (by omega)
  · have : Infinite M := not_finite_iff_infinite.mp hfin
    rw [Set.encard_univ, ENat.card_eq_top_of_infinite]; exact le_top

/-- If `(L.dcl M ∅)ᶜ` is finite, then `degExistsSem L M ≤ ((L.dcl M ∅)ᶜ.ncard - 1 : ℕ)`. -/
theorem degExistsSem_le_ncard_compl_dcl_sub_one (hfin : (L.dcl M ∅)ᶜ.Finite) :
    degExistsSem L M ≤ (((L.dcl M ∅)ᶜ.ncard - 1 : ℕ) : ℕ∞) := by
  rw [degExistsSem_eq]; refine rigidityDeg_le_of_isNRigid ?_; rw [isNRigid_existsQ]
  by_cases hemp : (L.dcl M ∅)ᶜ = ∅
  · refine ⟨∅, by simp [hemp], (isRigidOver_sem ∅).mpr ?_⟩
    rw [isSemanticallyRigidOver_iff]
    intro f _ x
    exact f.dcl_pointwise_fixpoint (A := ∅) (by simp)
      ((by simpa [Set.compl_empty_iff] using hemp : L.dcl M ∅ = Set.univ).symm ▸ Set.mem_univ x)
  · obtain ⟨y, hy⟩ := Set.nonempty_iff_ne_empty.mpr hemp; let A := (L.dcl M ∅)ᶜ \ {y}
    have h1 : A.encard + 1 = ((L.dcl M ∅)ᶜ.ncard : ℕ∞) := by
      simpa [A, hfin.cast_ncard_eq] using Set.encard_sdiff_singleton_add_one hy
    have hpos : 1 ≤ (L.dcl M ∅)ᶜ.ncard := (Set.ncard_pos hfin).mpr ⟨y, hy⟩
    have h2 : (((L.dcl M ∅)ᶜ.ncard - 1 : ℕ) : ℕ∞) + 1 = ((L.dcl M ∅)ᶜ.ncard : ℕ∞) := by
      norm_cast; omega
    refine ⟨A, WithTop.add_right_cancel (ENat.natCast_ne_top 1) (h1.trans h2.symm),
      (isRigidOver_sem A).mpr ?_⟩
    rw [isSemanticallyRigidOver_iff]; intro f hf x
    have hfix : ∀ z ≠ y, f z = z := fun z hz ↦ by
      by_cases hzA : z ∈ A
      · exact hf z hzA
      · exact f.dcl_pointwise_fixpoint (A := ∅) (by simp)
          (by by_contra hzc; exact hzA ⟨hzc, hz⟩)
    by_cases hxy : x = y
    · subst hxy; by_contra hfx; exact hfx (f.injective (hfix (f x) hfx))
    · exact hfix x hxy

/-- If `(L.dcl M ∅)ᶜ` is finite, then `degExistsSynt L M ≤ (L.dcl M ∅)ᶜ.ncard`. -/
theorem degExistsSynt_le_ncard_compl_dcl (hfin : (L.dcl M ∅)ᶜ.Finite) :
    degExistsSynt L M ≤ ((L.dcl M ∅)ᶜ.ncard : ℕ∞) := by
  rw [degExistsSynt_eq]
  refine rigidityDeg_le_of_isNRigid ?_; rw [isNRigid_existsQ]
  refine ⟨(L.dcl M ∅)ᶜ, hfin.cast_ncard_eq.symm, ?_⟩
  rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]; refine Set.eq_univ_of_forall fun x ↦ ?_
  by_cases hx : x ∈ L.dcl M ∅
  · exact (L.dcl M).monotone (Set.empty_subset _) hx
  · exact (L.dcl M).le_closure _ hx

/-- On a finite structure `M`, `degExistsSynt L M ≤ ((L.dcl M ∅)ᶜ.ncard - 1 : ℕ)`. -/
theorem degExistsSynt_le_ncard_compl_dcl_sub_one_of_finite [Finite M] :
    degExistsSynt L M ≤ (((L.dcl M ∅)ᶜ.ncard - 1 : ℕ) : ℕ∞) := by
  rw [degExistsSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degExistsSem_eq]
  exact degExistsSem_le_ncard_compl_dcl_sub_one (Set.toFinite (L.dcl M ∅)ᶜ)

/-- Counterexample showing `degExistsSynt L M` need not satisfy the `- 1` bound on infinite `M`. -/
theorem exists_degExistsSynt_gt_ncard_compl_dcl_sub_one :
    ∃ (L : Language.{0, 0}) (M : Type) (_ : L.Structure M),
      (L.dcl M ∅)ᶜ.Finite ∧ (((L.dcl M ∅)ᶜ.ncard - 1 : ℕ) : ℕ∞) < degExistsSynt L M := by
  let _ : Language.empty.Structure ℕ := Language.emptyStructure
  let S : Set ℕ := ({0} : Set ℕ)ᶜ; let L : Language.{0, 0} := Language.empty[[S]]
  have hdcl : L.dcl ℕ ∅ = S := by
    ext x
    refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
    · rw [dcl_withConstants_eq, Set.union_empty, mem_dcl_iff] at hx
      obtain ⟨A₀, hA₀S, hA₀⟩ := Set.definable_iff_finitely_definable.mp hx
      by_contra hxS
      have hx0 : x = 0 := by simpa [S] using hxS
      subst hx0
      obtain ⟨k, hk⟩ := Infinite.exists_notMem_finset (insert 0 A₀)
      have hk0 : k ≠ 0 := fun h ↦ hk (by simp [h])
      let sw : ℕ ≃[Language.empty] ℕ := StrongHomClass.toEquiv (_root_.Equiv.swap 0 k)
      have hfix : sw 0 = 0 := sw.dcl_pointwise_fixpoint (fun a ha ↦
        _root_.Equiv.swap_apply_of_ne_of_ne (by simpa [S] using hA₀S ha)
          (fun h ↦ hk (Finset.mem_insert_of_mem (h ▸ ha)))) (mem_dcl_iff.mpr hA₀)
      exact hk0 (by simpa [sw] using hfix)
    · rw [dcl_withConstants_eq, Set.union_empty]
      exact (Language.empty.dcl ℕ).le_closure S hx
  have hcompl : (L.dcl ℕ ∅)ᶜ = {0} := by simp [hdcl, S]
  refine ⟨L, ℕ, inferInstance, by simp [hcompl], ?_⟩
  have hne : degExistsSynt L ℕ ≠ 0 := by
    rw [degExistsSynt_eq, ne_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_synt,
      isSyntacticallyRigidOver_iff, hdcl]
    intro h; exact (h.symm ▸ Set.mem_univ 0 : (0 : ℕ) ∈ S) rfl
  simpa [hcompl] using pos_iff_ne_zero.mpr hne

end BasicProperties

/-! ### 2. Proposition 2.1, Equations (1)-(4), and Errata Counterexamples -/

section Prop21AndEquations

universe u v w

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

theorem degForallSem_eq_zero_iff : degForallSem L M = 0 ↔ IsSemanticallyRigid L M := by
  rw [degForallSem_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem,
    isSemanticallyRigid_iff]
theorem degExistsSem_eq_zero_iff : degExistsSem L M = 0 ↔ IsSemanticallyRigid L M := by
  rw [degExistsSem_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_sem,
    isSemanticallyRigid_iff]
theorem degForallSem_eq_zero_iff_degExistsSem_eq_zero :
    degForallSem L M = 0 ↔ degExistsSem L M = 0 :=
  degForallSem_eq_zero_iff.trans degExistsSem_eq_zero_iff.symm
theorem degForallSynt_eq_zero_iff : degForallSynt L M = 0 ↔ IsSyntacticallyRigid L M := by
  rw [degForallSynt_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_synt,
    isSyntacticallyRigid_iff]
theorem degExistsSynt_eq_zero_iff : degExistsSynt L M = 0 ↔ IsSyntacticallyRigid L M := by
  rw [degExistsSynt_eq, rigidityDeg_eq_zero_iff, isRigid_iff, isRigidOver_synt,
    isSyntacticallyRigid_iff]
theorem degForallSynt_eq_zero_iff_degExistsSynt_eq_zero :
    degForallSynt L M = 0 ↔ degExistsSynt L M = 0 :=
  degForallSynt_eq_zero_iff.trans degExistsSynt_eq_zero_iff.symm

private theorem existsQ_eq_nat_iff_minimal (s : RigidityMode) (n : ℕ) :
    rigidityDeg L M .existsQ s = n ↔
      (∃ A : Set M, (n : ℕ∞) ≤ A.encard ∧
        ∃ B : Set M, Minimal (fun C : Set M ↦ C ⊆ A ∧ IsRigidOver L M s C) B ∧ B.encard = n) ∧
      ∀ n' < n, ¬ ∃ B : Set M, B.encard = n' ∧ IsRigidOver L M s B := by
  rw [rigidityDeg_eq_nat_iff]; simp only [isNRigid_existsQ]
  refine ⟨fun ⟨⟨B, hB, hrig⟩, hmin⟩ ↦ ⟨⟨B, hB.symm.le, B, ⟨⟨Subset.rfl, hrig⟩,
    fun C ⟨_, hCrig⟩ hCB ↦ ?_⟩, hB⟩, hmin⟩, fun ⟨⟨_, _, B, ⟨⟨_, hrig⟩, _⟩, hB⟩, hmin⟩ ↦
      ⟨⟨B, hB, hrig⟩, hmin⟩⟩
  by_contra hnot
  have hCfin : C.Finite := (Set.finite_of_encard_eq_coe hB).subset hCB
  have hlt : C.encard < (n : ℕ∞) := hB ▸ hCfin.encard_lt_encard (lt_of_le_not_ge hCB hnot)
  obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
  exact hmin n' (Nat.cast_lt.mp (hn' ▸ hlt)) ⟨C, hn'.symm, hCrig⟩

/-- Minimal-subset characterization of `degExistsSem L M = n`. -/
theorem degExistsSem_eq_nat_iff_minimal (n : ℕ) : degExistsSem L M = n ↔
    (∃ A : Set M, (n : ℕ∞) ≤ A.encard ∧
      ∃ B : Set M, Minimal (fun C : Set M ↦ C ⊆ A ∧ IsSemanticallyRigidOver L M C) B ∧
        B.encard = n) ∧
    ∀ n' < n, ¬ ∃ B : Set M, B.encard = n' ∧ IsSemanticallyRigidOver L M B := by
  simpa [degExistsSem_eq] using existsQ_eq_nat_iff_minimal (L := L) (M := M) .sem n

/-- Minimal-subset characterization of `degExistsSynt L M = n`. -/
theorem degExistsSynt_eq_nat_iff_minimal (n : ℕ) : degExistsSynt L M = n ↔
    (∃ A : Set M, (n : ℕ∞) ≤ A.encard ∧
      ∃ B : Set M, Minimal (fun C : Set M ↦ C ⊆ A ∧ IsSyntacticallyRigidOver L M C) B ∧
        B.encard = n) ∧
    ∀ n' < n, ¬ ∃ B : Set M, B.encard = n' ∧ IsSyntacticallyRigidOver L M B := by
  simpa [degExistsSynt_eq] using existsQ_eq_nat_iff_minimal (L := L) (M := M) .synt n

/-- Sharp repaired characterization of `rigidityDeg L M .forallQ s = n`. -/
theorem rigidityDeg_forallQ_eq_nat_iff (s : RigidityMode) (n : ℕ) :
    rigidityDeg L M .forallQ s = n ↔
      IsNRigid L M .forallQ s n ∧ ∀ n' < n, ∃ B : Set M, B.encard = n' ∧ ¬ IsRigidOver L M s B := by
  rw [rigidityDeg_eq_nat_iff]; simp only [isNRigid_forallQ]; push Not; rfl

/-- Sharp repaired characterization of `degForallSem L M = n`. -/
theorem degForallSem_eq_nat_iff (n : ℕ) :
    degForallSem L M = n ↔ IsNRigid L M .forallQ .sem n ∧
      ∀ n' < n, ∃ B : Set M, B.encard = n' ∧ ¬ IsSemanticallyRigidOver L M B := by
  simpa [degForallSem_eq, isRigidOver_sem] using rigidityDeg_forallQ_eq_nat_iff .sem n

/-- Sharp repaired characterization of `degForallSynt L M = n`. -/
theorem degForallSynt_eq_nat_iff (n : ℕ) :
    degForallSynt L M = n ↔ IsNRigid L M .forallQ .synt n ∧
      ∀ n' < n, ∃ B : Set M, B.encard = n' ∧ ¬ IsSyntacticallyRigidOver L M B := by
  simpa [degForallSynt_eq, isRigidOver_synt] using rigidityDeg_forallQ_eq_nat_iff .synt n

private lemma finite_and_card_lt_of_not_le_univ {m : ℕ}
    (hle : ¬ (m : ℕ∞) ≤ (Set.univ : Set M).encard) : Finite M ∧ Nat.card M < m := by
  have hfin : Finite M := by
    by_contra hinf
    have : Infinite M := not_finite_iff_infinite.mp hinf
    exact hle (by rw [Set.encard_univ, ENat.card_eq_top_of_infinite]; exact le_top)
  refine ⟨hfin, (Nat.cast_lt (α := ℕ∞)).mp ?_⟩
  simpa [Set.encard_univ, enatCard_eq_natCard] using not_le.mp hle

private lemma rigidityDeg_existsQ_le_forallQ (s : RigidityMode) :
    rigidityDeg L M .existsQ s ≤ rigidityDeg L M .forallQ s := by
  nth_rw 2 [rigidityDeg_def]; rw [le_sInf_iff]; rintro _ ⟨n, hn, rfl⟩
  change IsNRigid L M .forallQ s n at hn
  rw [isNRigid_forallQ] at hn
  by_cases hle : (n : ℕ∞) ≤ (Set.univ : Set M).encard
  · obtain ⟨A, -, hA⟩ := Set.exists_subset_encard_eq hle
    exact rigidityDeg_le_of_isNRigid ((isNRigid_existsQ s n).mpr ⟨A, hA, hn A hA⟩)
  · obtain ⟨_, hlt_card⟩ := finite_and_card_lt_of_not_le_univ hle
    rcases isEmpty_or_nonempty M with _ | _
    · have h0 : IsRigidOver L M s ∅ := by
        cases s with
        | sem =>
          rw [isRigidOver_sem, isSemanticallyRigidOver_iff]
          intro f _ x; exact isEmptyElim x
        | synt =>
          rw [isRigidOver_synt, isSyntacticallyRigidOver_iff]
          exact Set.eq_univ_of_forall fun x ↦ isEmptyElim x
      exact (rigidityDeg_le_of_isNRigid (q := .existsQ) (s := s) (n := 0)
        ((isNRigid_existsQ s 0).mpr ⟨∅, by simp, h0⟩)).trans (by simp)
    · exact (rigidityDeg_le_card_sub_one .existsQ s).trans (Nat.cast_le.mpr (by omega))

/-- Literal conjunction of the printed universal-rigidity conditions (every set of size at least
`n` has a minimal rigid subset of size `n`, every `n`-subset of such a set is rigid, and no rigid
set of size `< n` exists) is equivalent to
`rigidityDeg L M .existsQ s = n ∧ rigidityDeg L M .forallQ s = n`. -/
theorem prop_rig_sem_synt_forallQ_literal_iff (s : RigidityMode) (n : ℕ) :
    ((∀ A : Set M, (n : ℕ∞) ≤ A.encard →
        (∃ B : Set M, Minimal (fun C : Set M ↦ C ⊆ A ∧ IsRigidOver L M s C) B ∧ B.encard = n) ∧
        (∀ B ⊆ A, B.encard = n → IsRigidOver L M s B)) ∧
      ∀ n' < n, ¬ ∃ B : Set M, B.encard = n' ∧ IsRigidOver L M s B) ↔
      rigidityDeg L M .existsQ s = n ∧ rigidityDeg L M .forallQ s = n := by
  constructor
  · rintro ⟨hall, hno⟩
    have hfa : IsNRigid L M .forallQ s n :=
      (isNRigid_forallQ s n).mpr fun B hB ↦ (hall B hB.symm.le).2 B Subset.rfl hB
    have hdeg_fa : rigidityDeg L M .forallQ s = n := by
      refine le_antisymm (rigidityDeg_le_of_isNRigid hfa) ?_
      rw [rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩; by_contra! hlt
      change IsNRigid L M .forallQ s m at hm
      rw [isNRigid_forallQ] at hm
      by_cases hle : (m : ℕ∞) ≤ (Set.univ : Set M).encard
      · obtain ⟨B, -, hB⟩ := Set.exists_subset_encard_eq hle
        exact hno m (Nat.cast_lt.mp hlt) ⟨B, hB, hm B hB⟩
      · obtain ⟨_, hcm⟩ := finite_and_card_lt_of_not_le_univ hle
        have hmn : m < n := Nat.cast_lt.mp hlt
        obtain ⟨k, hk_le, hkex⟩ :=
          rigidityDeg_le_coe_iff.mp (rigidityDeg_le_card_sub_one (L := L) (M := M) .existsQ s)
        obtain ⟨B, hB, hr⟩ := (isNRigid_existsQ s k).mp hkex
        exact hno k (by omega) ⟨B, hB, hr⟩
    refine ⟨le_antisymm (hdeg_fa ▸ rigidityDeg_existsQ_le_forallQ s) ?_, hdeg_fa⟩
    rw [rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩
    obtain ⟨B, hB, hr⟩ := (isNRigid_existsQ s m).mp hm
    by_contra! hlt; exact hno m (Nat.cast_lt.mp hlt) ⟨B, hB, hr⟩
  · rintro ⟨hex, hfa⟩
    have hno := ((existsQ_eq_nat_iff_minimal (L := L) (M := M) s n).mp hex).2
    refine ⟨fun A hA ↦ ?_, hno⟩
    have hall_n := (isNRigid_forallQ s n).mp (isNRigid_of_rigidityDeg_eq_nat hfa)
    obtain ⟨B, hBA, hB⟩ := Set.exists_subset_encard_eq hA
    refine ⟨⟨B, ⟨⟨hBA, hall_n B hB⟩, fun C ⟨_, hCrig⟩ hCB ↦ ?_⟩, hB⟩, fun C _ hC ↦ hall_n C hC⟩
    by_contra hnot
    have hCfin : C.Finite := (Set.finite_of_encard_eq_coe hB).subset hCB
    have hlt : C.encard < (n : ℕ∞) := hB ▸ hCfin.encard_lt_encard (lt_of_le_not_ge hCB hnot)
    obtain ⟨n', hn'⟩ := ENat.ne_top_iff_exists.mp hlt.ne_top
    exact hno n' (Nat.cast_lt.mp (hn' ▸ hlt)) ⟨C, hn'.symm, hCrig⟩

/-- Universal semantic degree never exceeds universal syntactic degree. -/
theorem degForallSem_le_degForallSynt : degForallSem L M ≤ degForallSynt L M := by
  rw [degForallSem_eq, degForallSynt_eq, rigidityDeg_def, rigidityDeg_def, le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩; change IsNRigid L M .forallQ .synt n at hn; rw [isNRigid_forallQ] at hn
  exact sInf_le ⟨n, (isNRigid_forallQ .sem n).mpr fun A hA ↦ (hn A hA).sem_of_synt, rfl⟩

/-- Existential semantic degree never exceeds existential syntactic degree. -/
theorem degExistsSem_le_degExistsSynt : degExistsSem L M ≤ degExistsSynt L M := by
  rw [degExistsSem_eq, degExistsSynt_eq, rigidityDeg_def, rigidityDeg_def, le_sInf_iff]
  rintro _ ⟨n, hn, rfl⟩; obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ .synt n).mp hn
  exact sInf_le ⟨n, (isNRigid_existsQ .sem n).mpr ⟨A, hA, hrig.sem_of_synt⟩, rfl⟩

/-- Existential semantic degree never exceeds universal semantic degree. -/
theorem degExistsSem_le_degForallSem : degExistsSem L M ≤ degForallSem L M := by
  rw [degExistsSem_eq, degForallSem_eq]; exact rigidityDeg_existsQ_le_forallQ .sem

/-- Existential syntactic degree never exceeds universal syntactic degree. -/
theorem degExistsSynt_le_degForallSynt : degExistsSynt L M ≤ degForallSynt L M := by
  rw [degExistsSynt_eq, degForallSynt_eq]; exact rigidityDeg_existsQ_le_forallQ .synt

/-- Sharp repaired characterization of equality `degForallSem L M = degForallSynt L M`. -/
theorem degForallSem_eq_degForallSynt_iff :
    degForallSem L M = degForallSynt L M ↔
      (∀ n : ℕ, ∃ B : Set M, B.encard = n ∧ ¬ IsSemanticallyRigidOver L M B) ∨
      ∃ n : ℕ, (∀ A : Set M, A.encard = n → IsSyntacticallyRigidOver L M A) ∧
        (∀ n' < n, ∃ B : Set M, B.encard = n' ∧ ¬ IsSemanticallyRigidOver L M B) := by
  constructor
  · intro heq; by_cases htop : degForallSem L M = ⊤
    · refine Or.inl fun n ↦ ?_
      have htop' : rigidityDeg L M .forallQ .sem = ⊤ := by simpa [degForallSem_eq] using htop
      simpa [isNRigid_forallQ] using (rigidityDeg_eq_top_iff.mp htop') n
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      have hsynt_eq : rigidityDeg L M .forallQ .synt = n :=
        degForallSynt_eq.symm.trans (heq.symm.trans hn.symm)
      have hsynt' := (isNRigid_forallQ .synt n).mp (isNRigid_of_rigidityDeg_eq_nat hsynt_eq)
      simp_rw [isRigidOver_synt] at hsynt'
      exact Or.inr ⟨n, hsynt', ((degForallSem_eq_nat_iff n).mp hn.symm).2⟩
  · rintro (htop | ⟨n, hsynt, hsem⟩)
    · have h1 : degForallSem L M = ⊤ := by
        rw [degForallSem_eq, rigidityDeg_eq_top_iff]; intro n; simpa [isNRigid_forallQ] using htop n
      exact h1.trans (top_unique (h1 ▸ degForallSem_le_degForallSynt)).symm
    · have hsynt' : ∀ A : Set M, A.encard = (n : ℕ∞) → IsRigidOver L M .synt A := by
        simpa [isRigidOver_synt] using hsynt
      have hle : degForallSynt L M ≤ n :=
        (degForallSynt_eq (L := L) (M := M)).trans_le
          (rigidityDeg_le_of_isNRigid ((isNRigid_forallQ .synt n).mpr hsynt'))
      have hge : (n : ℕ∞) ≤ degForallSem L M := by
        rw [degForallSem_eq, rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩; by_contra! hlt
        obtain ⟨B, hB, hnot⟩ := hsem m (Nat.cast_lt.mp hlt)
        exact hnot ((isRigidOver_sem B).mp ((isNRigid_forallQ .sem m).mp hm B hB))
      exact le_antisymm degForallSem_le_degForallSynt (hle.trans hge)

/-- Characterization of equality `degExistsSem L M = degExistsSynt L M`. -/
theorem degExistsSem_eq_degExistsSynt_iff :
    degExistsSem L M = degExistsSynt L M ↔
      (∀ A : Set M, A.Finite → ¬ IsSemanticallyRigidOver L M A) ∨
      ∃ A : Set M, A.Finite ∧ IsSyntacticallyRigidOver L M A ∧
        ∀ A' : Set M, A'.encard < A.encard → ¬ IsSemanticallyRigidOver L M A' := by
  constructor
  · intro heq; by_cases htop : degExistsSem L M = ⊤
    · refine Or.inl fun A hAfin hrig ↦ ?_
      obtain ⟨n, hn⟩ := hAfin.exists_encard_eq_coe
      have htop' : rigidityDeg L M .existsQ .sem = ⊤ := by simpa [degExistsSem_eq] using htop
      exact (rigidityDeg_eq_top_iff.mp htop') n
        ((isNRigid_existsQ .sem n).mpr ⟨A, hn, (isRigidOver_sem A).mpr hrig⟩)
    · have hlt_synt : rigidityDeg L M .existsQ .synt < ⊤ :=
        lt_top_iff_ne_top.mpr (by rw [← degExistsSynt_eq, ← heq]; exact htop)
      obtain ⟨A, hW⟩ := exists_witnessesRigidityDeg_of_lt_top hlt_synt
      obtain ⟨hAfin, hrig, hcard⟩ := witnessesRigidityDeg_iff.mp hW
      refine Or.inr ⟨A, hAfin, (isRigidOver_synt A).mp hrig, fun A' hlt hrig' ↦ ?_⟩
      have hlt' : A'.encard < rigidityDeg L M .existsQ .sem := by
        have heq' : rigidityDeg L M .existsQ .sem = rigidityDeg L M .existsQ .synt := by
          simpa [degExistsSem_eq, degExistsSynt_eq] using heq
        rw [heq', ← hcard]; exact hlt
      obtain ⟨n', hn'⟩ := (Set.encard_lt_top_iff.mp (hlt'.trans_le le_top)).exists_encard_eq_coe
      have hle : rigidityDeg L M .existsQ .sem ≤ n' :=
        rigidityDeg_le_of_isNRigid (q := .existsQ) (s := .sem)
          ((isNRigid_existsQ .sem n').mpr ⟨A', hn', (isRigidOver_sem A').mpr hrig'⟩)
      exact not_lt_of_ge hle (hn' ▸ hlt')
  · rintro (hnone | ⟨A, hAfin, hrig, hmin⟩)
    · have h1 : degExistsSem L M = ⊤ := by
        rw [degExistsSem_eq, rigidityDeg_eq_top_iff]; rintro n hn
        obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ .sem n).mp hn
        exact hnone A (Set.finite_of_encard_eq_coe hA) ((isRigidOver_sem A).mp hrig)
      exact h1.trans (top_unique (h1 ▸ degExistsSem_le_degExistsSynt)).symm
    · obtain ⟨n, hn⟩ := hAfin.exists_encard_eq_coe
      have hle : degExistsSynt L M ≤ n := (degExistsSynt_eq (L := L) (M := M)).trans_le
        (rigidityDeg_le_of_isNRigid (q := .existsQ) (s := .synt)
          ((isNRigid_existsQ .synt n).mpr ⟨A, hn, (isRigidOver_synt A).mpr hrig⟩))
      have hge : (n : ℕ∞) ≤ degExistsSem L M := by
        rw [degExistsSem_eq, rigidityDeg_def, le_sInf_iff]
        rintro _ ⟨m, hm, rfl⟩
        obtain ⟨A', hA', hrig'⟩ := (isNRigid_existsQ .sem m).mp hm
        by_contra! hlt
        exact hmin A' (hn.symm ▸ hA'.symm ▸ hlt) ((isRigidOver_sem A').mp hrig')
      exact le_antisymm degExistsSem_le_degExistsSynt (hle.trans hge)

private lemma existsQ_eq_forallQ_iff (s : RigidityMode) :
    rigidityDeg L M .existsQ s = rigidityDeg L M .forallQ s ↔
      (∀ A : Set M, A.Finite → ¬ IsRigidOver L M s A) ∨
      ∃ A : Set M, A.Finite ∧ IsRigidOver L M s A ∧
        ∀ A' : Set M, A'.Finite → A.encard ≤ A'.encard →
          ∃ A'' : Set M, Minimal (fun C : Set M ↦ C ⊆ A' ∧ IsRigidOver L M s C) A'' ∧
            A''.encard = A.encard := by
  have hle_deg := rigidityDeg_existsQ_le_forallQ (L := L) (M := M) s
  constructor
  · intro heq; by_cases htop : rigidityDeg L M .existsQ s = ⊤
    · refine Or.inl fun A hAfin hrig ↦ ?_
      obtain ⟨n, hn⟩ := hAfin.exists_encard_eq_coe
      exact (rigidityDeg_eq_top_iff.mp htop) n ((isNRigid_existsQ s n).mpr ⟨A, hn, hrig⟩)
    · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp htop
      obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ s n).mp (isNRigid_of_rigidityDeg_eq_nat hn.symm)
      have hfa := (isNRigid_forallQ s n).mp (isNRigid_of_rigidityDeg_eq_nat (heq ▸ hn.symm))
      refine Or.inr ⟨A, Set.finite_of_encard_eq_coe hA, hrig, fun A' _ hAA' ↦ ?_⟩
      obtain ⟨A'', hA''A', hA''⟩ := Set.exists_subset_encard_eq (hA ▸ hAA')
      refine ⟨A'', ⟨⟨hA''A', hfa A'' hA''⟩, fun C ⟨_, hCrig⟩ hCA'' ↦ ?_⟩, hA'' ▸ hA.symm⟩
      by_contra hnot
      have hCfin : C.Finite := (Set.finite_of_encard_eq_coe hA'').subset hCA''
      have hlt : C.encard < (n : ℕ∞) := hA'' ▸ hCfin.encard_lt_encard (lt_of_le_not_ge hCA'' hnot)
      obtain ⟨m, hm⟩ := (Set.encard_lt_top_iff.mp (hlt.trans_le le_top)).exists_encard_eq_coe
      have hle : rigidityDeg L M .existsQ s ≤ m :=
        rigidityDeg_le_of_isNRigid (q := .existsQ) (s := s)
          ((isNRigid_existsQ s m).mpr ⟨C, hm, hCrig⟩)
      exact not_lt_of_ge (hn ▸ hle) (hm ▸ hlt)
  · rintro (hnone | ⟨A, hAfin, hrig, hall⟩)
    · have h1 : rigidityDeg L M .existsQ s = ⊤ := by
        rw [rigidityDeg_eq_top_iff]; rintro n hn
        obtain ⟨A, hA, hrig⟩ := (isNRigid_existsQ s n).mp hn
        exact hnone A (Set.finite_of_encard_eq_coe hA) hrig
      exact h1.trans (top_unique (h1 ▸ hle_deg)).symm
    · obtain ⟨n, hn⟩ := hAfin.exists_encard_eq_coe
      have hfa : IsNRigid L M .forallQ s n := by
        rw [isNRigid_forallQ]
        intro A' hA'
        obtain ⟨A'', hmin, hA''⟩ := hall A' (Set.finite_of_encard_eq_coe hA') (hn ▸ hA'.symm.le)
        have heq : A'' = A' := (Set.finite_of_encard_eq_coe hA').eq_of_subset_of_encard_le'
          hmin.prop.1 (by rw [hA'', hn, hA'])
        exact heq ▸ hmin.prop.2
      have hge : (n : ℕ∞) ≤ rigidityDeg L M .existsQ s := by
        rw [rigidityDeg_def, le_sInf_iff]; rintro _ ⟨m, hm, rfl⟩; by_contra! hlt
        obtain ⟨B, hB, hBr⟩ := (isNRigid_existsQ s m).mp hm
        obtain ⟨A', hBA', -, hA'⟩ := Set.exists_superset_subset_encard_eq (Set.subset_univ B)
          (hB ▸ Nat.cast_le.mpr (Nat.cast_lt.mp hlt).le)
          (hn ▸ Set.encard_le_encard (Set.subset_univ A))
        obtain ⟨A'', hmin, hA''⟩ := hall A' (Set.finite_of_encard_eq_coe hA') (hn ▸ hA'.symm.le)
        have heq : A'' = A' := (Set.finite_of_encard_eq_coe hA').eq_of_subset_of_encard_le'
          hmin.prop.1 (by rw [hA'', hn, hA'])
        have hsub : A' ⊆ B := heq ▸ hmin.le_of_le ⟨hBA', hBr⟩ (heq.symm ▸ hBA')
        have hlt' : A'.encard ≤ B.encard := Set.encard_le_encard hsub
        rw [hA', hB, Nat.cast_le] at hlt'; exact not_lt_of_ge hlt' (Nat.cast_lt.mp hlt)
      exact le_antisymm hle_deg ((rigidityDeg_le_of_isNRigid hfa).trans hge)

/-- Characterization of equality `degExistsSem L M = degForallSem L M`. -/
theorem degExistsSem_eq_degForallSem_iff :
    degExistsSem L M = degForallSem L M ↔
      (∀ A : Set M, A.Finite → ¬ IsSemanticallyRigidOver L M A) ∨
      ∃ A : Set M, A.Finite ∧ IsSemanticallyRigidOver L M A ∧
        ∀ A' : Set M, A'.Finite → A.encard ≤ A'.encard →
          ∃ A'' : Set M, Minimal (fun C : Set M ↦ C ⊆ A' ∧ IsSemanticallyRigidOver L M C) A'' ∧
            A''.encard = A.encard := by
  simpa [degExistsSem_eq, degForallSem_eq] using existsQ_eq_forallQ_iff (L := L) (M := M) .sem

/-- Characterization of equality `degExistsSynt L M = degForallSynt L M`. -/
theorem degExistsSynt_eq_degForallSynt_iff :
    degExistsSynt L M = degForallSynt L M ↔
      (∀ A : Set M, A.Finite → ¬ IsSyntacticallyRigidOver L M A) ∨
      ∃ A : Set M, A.Finite ∧ IsSyntacticallyRigidOver L M A ∧
        ∀ A' : Set M, A'.Finite → A.encard ≤ A'.encard →
          ∃ A'' : Set M, Minimal (fun C : Set M ↦ C ⊆ A' ∧ IsSyntacticallyRigidOver L M C) A'' ∧
            A''.encard = A.encard := by
  simpa [degExistsSynt_eq, degForallSynt_eq] using existsQ_eq_forallQ_iff (L := L) (M := M) .synt

section FinThreeCounterexample

/-- Constant language naming `0` inside `Fin 3`, with rigidity tetrad `(1, 1, 2, 2)`. -/
abbrev finThreeConstZeroLang : Language.{0, 0} :=
  Language.constantsOn ({(0 : Fin 3)} : Set (Fin 3))

private def swapOneTwo : Fin 3 ≃[finThreeConstZeroLang] Fin 3 where
  toEquiv := _root_.Equiv.swap 1 2
  map_fun' := fun {n} f _ ↦ match n, f with
    | 0, c => by
      have hc : c.1 = 0 := Set.mem_singleton_iff.mp c.2
      change _root_.Equiv.swap (1 : Fin 3) 2 c.1 = c.1; rw [hc]; decide
    | _ + 1, f => isEmptyElim f
  map_rel' := fun {_} r _ ↦ Empty.elim r

private lemma not_isSemRigid_fin3_of_subset_singleton_zero {A : Set (Fin 3)}
    (hA : A ⊆ ({0} : Set (Fin 3))) :
    ¬ IsSemanticallyRigidOver finThreeConstZeroLang (Fin 3) A := by
  rw [isSemanticallyRigidOver_iff]; intro h
  exact absurd (h swapOneTwo (fun a ha ↦ by
    have ha0 : a = 0 := Set.mem_singleton_iff.mp (hA ha); subst ha0; rfl) 1) (by decide)

private lemma isSemRigid_fin3_singleton_ne_zero {a : Fin 3} (ha : a ≠ 0) :
    IsSemanticallyRigidOver finThreeConstZeroLang (Fin 3) ({a} : Set (Fin 3)) := by
  rw [isSemanticallyRigidOver_iff]; intro f hf x
  have h0 : f 0 = 0 := f.map_constants (⟨0, rfl⟩ : finThreeConstZeroLang.Constants)
  have ha_eq : f a = a := hf a rfl
  have hfix3 : ∀ u v w : Fin 3, u ≠ v → u ≠ w → v ≠ w → f u = u → f v = v → f w = w := by
    intro u v w huv huw hvw hu hv
    have h1 : u.1 ≠ v.1 := fun h ↦ huv (Fin.ext h)
    have h2 : u.1 ≠ w.1 := fun h ↦ huw (Fin.ext h)
    have h3 : v.1 ≠ w.1 := fun h ↦ hvw (Fin.ext h)
    have hwu : (f w).1 ≠ u.1 := fun h ↦ huw.symm (f.injective (by rw [hu]; exact Fin.ext h))
    have hwv : (f w).1 ≠ v.1 := fun h ↦ hvw.symm (f.injective (by rw [hv]; exact Fin.ext h))
    exact Fin.ext (by omega)
  by_cases hx0 : x = 0
  · exact hx0 ▸ h0
  · by_cases hxa : x = a
    · exact hxa ▸ ha_eq
    · exact hfix3 0 a x ha.symm (Ne.symm hx0) (Ne.symm hxa) h0 ha_eq

/-- In `Fin 3` with a single constant naming `0`, `degExistsSem = 1`. -/
theorem degExistsSem_finThreeConstZero :
    degExistsSem finThreeConstZeroLang (Fin 3) = 1 := by
  rw [degExistsSem_eq, ← Nat.cast_one, rigidityDeg_eq_nat_iff]
  simp only [isNRigid_existsQ, isRigidOver_sem]
  refine ⟨⟨{1}, by simp, isSemRigid_fin3_singleton_ne_zero (by decide)⟩, fun n' hn' ⟨B, hB, hr⟩ ↦
    not_isSemRigid_fin3_of_subset_singleton_zero
      ((Set.encard_eq_zero.mp (Nat.lt_one_iff.mp hn' ▸ hB)) ▸ Set.empty_subset _) hr⟩

/-- In `Fin 3` with a single constant naming `0`, `degExistsSynt = 1`. -/
theorem degExistsSynt_finThreeConstZero :
    degExistsSynt finThreeConstZeroLang (Fin 3) = 1 := by
  rw [degExistsSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degExistsSem_eq]
  exact degExistsSem_finThreeConstZero

/-- In `Fin 3` with a single constant naming `0`, `degForallSem = 2`. -/
theorem degForallSem_finThreeConstZero :
    degForallSem finThreeConstZeroLang (Fin 3) = 2 := by
  rw [degForallSem_eq, ← Nat.cast_two, rigidityDeg_eq_nat_iff]
  have hnot_lt2 : ∀ k < 2, ¬ IsNRigid finThreeConstZeroLang (Fin 3) .forallQ .sem k :=
    fun k hk h ↦ by
      rw [isNRigid_forallQ] at h
      exact (by omega : k = 0 ∨ k = 1).elim
        (fun h0 ↦ not_isSemRigid_fin3_of_subset_singleton_zero (Set.empty_subset _)
          ((isRigidOver_sem ∅).mp (h ∅ (by simp [h0]))))
        (fun h1 ↦ not_isSemRigid_fin3_of_subset_singleton_zero Subset.rfl
          ((isRigidOver_sem {0}).mp (h {0} (by simp [h1]))))
  refine ⟨?_, hnot_lt2⟩
  rw [isNRigid_forallQ]; intro A hA
  have hle : rigidityDeg finThreeConstZeroLang (Fin 3) .forallQ .sem ≤ (2 : ℕ) := by
    have h := rigidityDeg_le_card_sub_one (L := finThreeConstZeroLang) (M := Fin 3) .forallQ .sem
    have hcard : Nat.card (Fin 3) - 1 = 2 := by simp
    rwa [hcard] at h
  by_contra hnot
  have h01 : rigidityDeg finThreeConstZeroLang (Fin 3) .forallQ .sem < (2 : ℕ) :=
    lt_of_le_of_ne hle fun heq ↦
      hnot ((isNRigid_forallQ .sem 2).mp (isNRigid_of_rigidityDeg_eq_nat heq) A hA)
  obtain ⟨m, hm⟩ := ENat.ne_top_iff_exists.mp h01.ne_top
  exact hnot_lt2 m (Nat.cast_lt.mp (hm ▸ h01)) (isNRigid_of_rigidityDeg_eq_nat hm.symm)

/-- In `Fin 3` with a single constant naming `0`, `degForallSynt = 2`. -/
theorem degForallSynt_finThreeConstZero :
    degForallSynt finThreeConstZeroLang (Fin 3) = 2 := by
  rw [degForallSynt_eq, ← rigidityDeg_sem_eq_synt_of_finite, ← degForallSem_eq]
  exact degForallSem_finThreeConstZero

/-- `Fin 3` with constant `0` has `degForallSem = 2` while admitting a semantically rigid
singleton `{1}`. -/
theorem not_prop_rig_sem_synt_item3_finThreeConstZero :
    degForallSem finThreeConstZeroLang (Fin 3) = 2 ∧ ¬ ∀ n' < 2, ¬ ∃ B : Set (Fin 3),
      B.encard = n' ∧ IsSemanticallyRigidOver finThreeConstZeroLang (Fin 3) B :=
  ⟨degForallSem_finThreeConstZero, fun h ↦
    h 1 (by norm_num) ⟨{1}, by simp, isSemRigid_fin3_singleton_ne_zero (by decide)⟩⟩

/-- `Fin 3` with constant `0` has `degForallSynt = 2` while admitting a syntactically rigid
singleton `{1}`. -/
theorem not_prop_rig_sem_synt_item5_finThreeConstZero :
    degForallSynt finThreeConstZeroLang (Fin 3) = 2 ∧ ¬ ∀ n' < 2, ¬ ∃ B : Set (Fin 3),
      B.encard = n' ∧ IsSyntacticallyRigidOver finThreeConstZeroLang (Fin 3) B :=
  ⟨degForallSynt_finThreeConstZero, fun h ↦ h 1 (by norm_num) ⟨{1}, by simp,
    (isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite {1}).mp
      (isSemRigid_fin3_singleton_ne_zero (by decide))⟩⟩

/-- `Fin 3` with constant `0` satisfies `degForallSem = degForallSynt` while falsifying all
three disjuncts requiring no semantically rigid proper subsets inside `n`-element sets. -/
theorem not_eq_sud1_literal_disjuncts_finThreeConstZero :
    degForallSem finThreeConstZeroLang (Fin 3) = degForallSynt finThreeConstZeroLang (Fin 3) ∧
      ¬ ((∀ A : Set (Fin 3), A.Finite →
            ¬ IsSemanticallyRigidOver finThreeConstZeroLang (Fin 3) A) ∨
        (∀ n : ℕ, ∃ A : Set (Fin 3), A.Finite ∧
          Minimal (fun C : Set (Fin 3) ↦
            IsSemanticallyRigidOver finThreeConstZeroLang (Fin 3) C) A ∧
          (n : ℕ∞) ≤ A.encard) ∨
        ∃ n : ℕ, (∀ A : Set (Fin 3), A.Finite → A.encard = n →
            IsSyntacticallyRigidOver finThreeConstZeroLang (Fin 3) A) ∧
          ∃ A : Set (Fin 3), A.Finite ∧ A.encard = n ∧
            ¬ ∃ A' ⊂ A, IsSemanticallyRigidOver finThreeConstZeroLang (Fin 3) A') := by
  refine ⟨degForallSem_finThreeConstZero.trans degForallSynt_finThreeConstZero.symm, ?_⟩
  rintro (h1 | h2 | ⟨n, hall, A, -, hAn, hno⟩)
  · exact h1 {1} (Set.finite_singleton 1) (isSemRigid_fin3_singleton_ne_zero (by decide))
  · obtain ⟨A, -, -, hA⟩ := h2 4
    have hle : A.encard ≤ (3 : ℕ∞) := by
      simpa [Set.encard_univ] using Set.encard_le_encard (Set.subset_univ A)
    exact not_le_of_gt (by decide : (3 : ℕ∞) < (4 : ℕ)) (hA.trans hle)
  · have hge2 : 2 ≤ n := by
      by_contra! hlt
      rcases (by omega : n = 0 ∨ n = 1) with rfl | rfl
      · exact not_isSemRigid_fin3_of_subset_singleton_zero (Set.empty_subset _)
          ((isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite ∅).mpr
            (hall ∅ Set.finite_empty (by simp)))
      · exact not_isSemRigid_fin3_of_subset_singleton_zero Subset.rfl
          ((isSemanticallyRigidOver_iff_isSyntacticallyRigidOver_of_finite {0}).mpr
            (hall {0} (Set.finite_singleton 0) (by simp)))
    have h12 : (1 : Fin 3) ∈ A ∨ (2 : Fin 3) ∈ A := by
      by_contra hno12; push Not at hno12
      have hsub : A ⊆ ({0} : Set (Fin 3)) := fun ⟨x, hx3⟩ hx ↦ match x, hx3 with
        | 0, _ => rfl | 1, _ => absurd hx hno12.1 | 2, _ => absurd hx hno12.2
      have hn1 : n ≤ 1 := Nat.cast_le.mp (hAn ▸ (Set.encard_le_encard hsub).trans (by simp)); omega
    rcases h12 with hmem | hmem
    · refine hno ⟨{1}, Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hmem, fun heq ↦
        absurd (Nat.cast_inj.mp (hAn ▸ heq ▸ Set.encard_singleton (1 : Fin 3))) (by omega)⟩,
        isSemRigid_fin3_singleton_ne_zero (by decide)⟩
    · refine hno ⟨{2}, Set.ssubset_iff_subset_ne.mpr ⟨Set.singleton_subset_iff.mpr hmem, fun heq ↦
        absurd (Nat.cast_inj.mp (hAn ▸ heq ▸ Set.encard_singleton (2 : Fin 3))) (by omega)⟩,
        isSemRigid_fin3_singleton_ne_zero (by decide)⟩

end FinThreeCounterexample

end Prop21AndEquations

end Papers.arxiv_2307_13228
